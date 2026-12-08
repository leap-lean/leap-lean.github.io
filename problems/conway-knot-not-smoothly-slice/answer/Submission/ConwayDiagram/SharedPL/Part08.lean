import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem moment_curve_crossed_grid_vertices : ∀ (m : ℕ) (ρ_gp : ℝ)
      (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (richPlanes : List (R3 × ℝ)),
      2 ≤ m →
      0 < ρ_gp →
      ρ_gp ≤ (1 / (m : ℝ)) / 16 →
      (∀ P ∈ cleanPieces, Function.Bijective P.2) →
      (∀ h ∈ richPlanes, h.1 ≠ 0) →
      ∃ (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3),
        IsValidCrossedGridPerturb m ρ_gp gv cv ∧
        IsGeneralPositionGridLift m cleanPieces richPlanes gv cv :=
by
  intro m ρ_gp cleanPieces richPlanes hm hρ_pos hρ_le hBij hNz
  obtain ⟨hAvoid, hAlg, hBuildSys⟩ := moment_curve_avoidance_and_cofactor_toolkit
  obtain ⟨allMaps, extPlanes₁, extPlanes₂, hSys⟩ :=
    hBuildSys cleanPieces richPlanes hBij hNz
  obtain ⟨gv, hSkel⟩ :=
    crossed_grid_one_skeleton_perturbation m ρ_gp cleanPieces richPlanes
      allMaps extPlanes₁ extPlanes₂ hm hρ_pos hρ_le hAvoid hAlg hSys
  obtain ⟨cv, hOrd⟩ :=
    square_center_sequential_perturbation m ρ_gp cleanPieces richPlanes
      allMaps extPlanes₁ extPlanes₂ gv hm hρ_pos hρ_le hAvoid hAlg hSys hSkel
  rcases hSys with ⟨_, hPiecesMem, hMapInv, hRichIn₁, _, hExt₁In₂, hExt₂Nz, hPullRich₁, _, _⟩
  rcases hAlg with ⟨hPullChar, hCopIff, _, _, _, _, _, hCofactor⟩
  have hRichIn₂ : ∀ h ∈ richPlanes, h ∈ extPlanes₂ := fun h hh => hExt₁In₂ h (hRichIn₁ h hh)
  have hDetCross : ∀ u v w : R3,
      det3Vec u v w = (crossR3 u v) 0 * w 0 + (crossR3 u v) 1 * w 1 + (crossR3 u v) 2 * w 2 := by
    intro u v w
    have h0 : (crossR3 u v) 0 = u 1 * v 2 - u 2 * v 1 := rfl
    have h1 : (crossR3 u v) 1 = u 2 * v 0 - u 0 * v 2 := rfl
    have h2 : (crossR3 u v) 2 = u 0 * v 1 - u 1 * v 0 := rfl
    rw [h0, h1, h2]
    unfold det3Vec
    ring
  have hSqIdxInj : ∀ c₁ c₂ : Fin (2 * m) × Fin (2 * m),
      mcSqLinIdx m c₁ = mcSqLinIdx m c₂ → c₁ = c₂ := by
    intro c₁ c₂ hEq
    dsimp only [mcSqLinIdx] at hEq
    have hc₁y : c₁.2.val < 2 * m := c₁.2.isLt
    have hc₂y : c₂.2.val < 2 * m := c₂.2.isLt
    have hx_eq : c₁.1.val = c₂.1.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (c₁.1.val + 1) * (2 * m) ≤ c₂.1.val * (2 * m) :=
          Nat.mul_le_mul_right (2 * m) hlt
        nlinarith
      · have hle : (c₂.1.val + 1) * (2 * m) ≤ c₁.1.val * (2 * m) :=
          Nat.mul_le_mul_right (2 * m) hgt
        nlinarith
    have hy_eq : c₁.2.val = c₂.2.val := by
      rw [hx_eq] at hEq
      omega
    exact Prod.ext (Fin.ext hx_eq) (Fin.ext hy_eq)
  have hSegAffLine : ∀ {A B x : R3}, x ∈ segment ℝ A B → ∃ θ : ℝ, x = A + θ • (B - A) := by
    intro A B x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨θ, _, rfl⟩
    refine ⟨θ, ?_⟩
    dsimp only
    rw [sub_smul, one_smul, smul_sub]
    abel
  refine ⟨gv, cv, ⟨hSkel.1, fun c => (hOrd.1 c).1⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c h hh
    exact (hOrd.1 c).2 h (hRichIn₂ h hh)
  · intro u hu h hh
    exact hSkel.2.1 u hu h (hRichIn₂ h hh)
  · intro u h_wall hwall hw_prop h hh hncop
    exact hSkel.2.2.1 u h_wall hwall hw_prop h (hRichIn₂ h hh) hncop
  · intro u hu1 hu2 h hh hnz2
    exact hSkel.2.2.2.1 u hu1 hu2 h (hRichIn₂ h hh) hnz2
  · intro τ
    refine ⟨(hOrd.2.1 τ).1, fun h hh => ?_⟩
    have hO := (hOrd.2.1 τ).2 h (hRichIn₂ h hh)
    exact ⟨hO.1, hO.2.1, hO.2.2, fun hNB => (hSkel.2.2.2.2.1 τ).2 hNB h (hRichIn₂ h hh)⟩
  · intro τ₁ τ₂ hDisj P hP
    let M : R3 →ᵃ[ℝ] R3 := P.2
    have hM_mem : M ∈ allMaps := hPiecesMem P hP
    let Δ₁ := crossLiftTri3D m gv cv τ₁
    let Δ₂ := crossLiftTri3D m gv cv τ₂
    let n₁ := crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1)
    let n₂' := crossR3 (M Δ₂.2.1 - M Δ₂.1) (M Δ₂.2.2 - M Δ₂.1)
    let aff₁ : Set R3 := {y : R3 | inner ℝ n₁ (y - Δ₁.1) = 0}
    let aff₂' : Set R3 := {y : R3 | inner ℝ n₂' (y - M Δ₂.1) = 0}
    have hSkelPair := hSkel.2.2.2.2.2.2 τ₁ τ₂ hDisj.2 M hM_mem
    have hGP6_6 : (¬ isBdryCrossTri m τ₁ ∨ ¬ isBdryCrossTri m τ₂) →
        Disjoint (segment ℝ Δ₁.2.1 Δ₁.2.2) (segment ℝ (M Δ₂.2.1) (M Δ₂.2.2)) := by
      intro hNB
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨s, hs⟩ := hSegAffLine hx₁
      obtain ⟨t, ht⟩ := hSegAffLine hx₂
      exact hSkelPair.2.1 hNB s t (hs.symm.trans ht)
    have hGP6_7 : isBdryCrossTri m τ₁ → isBdryCrossTri m τ₂ →
        ∀ x ∈ segment ℝ Δ₁.2.1 Δ₁.2.2 ∩ segment ℝ (M Δ₂.2.1) (M Δ₂.2.2),
          crossR3 (Δ₁.2.2 - Δ₁.2.1) (M Δ₂.2.2 - M Δ₂.2.1) ≠ 0 ∧
          ∀ h_wall ∈ pullbackCubePlanes 1,
            (h_wall.1 2 = 0 ∧ inner ℝ h_wall.1 x = 1) →
            ∀ h ∈ richPlanes, ¬ IsCoplanarPlanePair h_wall h → inner ℝ h.1 x ≠ h.2 := by
      intro hb₁ hb₂ x hx
      have hB := hSkelPair.2.2.2 hb₁ hb₂ x hx
      exact ⟨hB.1, fun h_wall hw hwp h hh hnc => hB.2 h_wall hw hwp h (hRichIn₁ h hh) hnc⟩
    have hIdxNe : mcSqLinIdx m τ₁.1 ≠ mcSqLinIdx m τ₂.1 :=
      fun hEq => hDisj.1 (hSqIdxInj τ₁.1 τ₂.1 hEq)
    rcases lt_or_gt_of_ne hIdxNe with hRevLt | hFwdLt
    · have hDisjSymm : DisjointCrossTri m τ₂ τ₁ := ⟨hDisj.1.symm, hDisj.2.symm⟩
      obtain ⟨M_inv, hMinv_mem, hLeft, hRight⟩ := (hMapInv M hM_mem).2
      obtain ⟨c_det, hc_ne, hCof_aff, hCof_det⟩ := hCofactor M M_inv hLeft hRight
      obtain ⟨c_det_inv, hc_inv_ne, hCof_aff_inv, _⟩ := hCofactor M_inv M hRight hLeft
      have hFwd := hOrd.2.2 τ₂ τ₁ hDisjSymm hRevLt M_inv hMinv_mem
      rcases hFwd with ⟨hCrossFwd, hV₂NotAff₁'', hV₁''NotAff₂, hDisjRad₂All₁'',
        hDisjAll₂Rad₁'', hCut₂, hCut₁, hArrFwd, hDetFwd⟩
      let n₂ := crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1)
      let n₁'' := crossR3 (M_inv Δ₁.2.1 - M_inv Δ₁.1) (M_inv Δ₁.2.2 - M_inv Δ₁.1)
      let aff₂ : Set R3 := {z : R3 | inner ℝ n₂ (z - Δ₂.1) = 0}
      let aff₁'' : Set R3 := {z : R3 | inner ℝ n₁'' (z - M_inv Δ₁.1) = 0}
      have hAff₂Iff : ∀ y : R3, y ∈ aff₂' ↔ M_inv y ∈ aff₂ := by
        intro y
        change inner ℝ n₂' (y - M Δ₂.1) = 0 ↔ inner ℝ n₂ (M_inv y - Δ₂.1) = 0
        rw [hCof_aff Δ₂.1 Δ₂.2.1 Δ₂.2.2 y, mul_eq_zero]
        exact ⟨fun h => h.resolve_left hc_ne, fun h => Or.inr h⟩
      have hAff₁Iff : ∀ z : R3, M z ∈ aff₁ ↔ z ∈ aff₁'' := by
        intro z
        change inner ℝ n₁ (M z - Δ₁.1) = 0 ↔ inner ℝ n₁'' (z - M_inv Δ₁.1) = 0
        have hEq : inner ℝ n₁'' (z - M_inv Δ₁.1) = c_det_inv * inner ℝ n₁ (M z - Δ₁.1) :=
          hCof_aff_inv Δ₁.1 Δ₁.2.1 Δ₁.2.2 z
        rw [hEq, mul_eq_zero]
        exact ⟨fun h0 => Or.inr h0, fun h => h.resolve_left hc_inv_ne⟩
      have hLinLeft : ∀ v : R3, M_inv.linear (M.linear v) = v := by
        intro v
        have h1 : M.linear v = M v - M 0 := by
          simpa only [vsub_eq_sub, sub_zero] using M.linear_apply_vsub v 0
        have h2 : M_inv.linear (M v - M 0) = M_inv (M v) - M_inv (M 0) := by
          simpa only [vsub_eq_sub] using M_inv.linear_apply_vsub (M v) (M 0)
        rw [h1, h2, hLeft v, hLeft 0, sub_zero]
      have hAdjCancel : ∀ d : R3, LinearMap.adjoint M.linear (LinearMap.adjoint M_inv.linear d) = d := by
        intro d
        apply ext_inner_right ℝ
        intro v
        rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, hLinLeft v]
      have hDisjMap : ∀ {s₁ s₂ : Set R3}, Disjoint (M_inv '' s₁) (M_inv '' s₂) → Disjoint s₁ s₂ := by
        intro s₁ s₂ hD
        rw [Set.disjoint_left] at hD ⊢
        intro x hx₁ hx₂
        exact hD (Set.mem_image_of_mem M_inv hx₁) (Set.mem_image_of_mem M_inv hx₂)
      refine ⟨?_, ?_, ?_, ?_, ?_, hGP6_6, hGP6_7, ?_, ?_, ?_, ?_⟩
      · intro hc0
        let d := crossR3 n₂ n₁''
        let w := LinearMap.adjoint M_inv.linear d
        have hw_det : det3Vec n₁ n₂' w = 0 := by
          rw [hDetCross n₁ n₂' w, hc0]
          simp
        have hRel := hCof_det Δ₁.1 Δ₁.2.1 Δ₁.2.2 Δ₂.1 Δ₂.2.1 Δ₂.2.2 w
        change det3Vec n₁ n₂' w = -c_det * det3Vec n₂ n₁'' (LinearMap.adjoint M.linear w) at hRel
        rw [hw_det, hAdjCancel d] at hRel
        have hd_det : det3Vec n₂ n₁'' d = 0 := by
          have hmul : (-c_det) * det3Vec n₂ n₁'' d = 0 := hRel.symm
          exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hc_ne)
        rw [hDetCross n₂ n₁'' d] at hd_det
        change d 0 * d 0 + d 1 * d 1 + d 2 * d 2 = 0 at hd_det
        have hd0 : d 0 = 0 := by nlinarith
        have hd1 : d 1 = 0 := by nlinarith
        have hd2 : d 2 = 0 := by nlinarith
        have hd_zero : d = 0 := by
          ext i
          fin_cases i
          · exact hd0
          · exact hd1
          · exact hd2
        exact hCrossFwd hd_zero
      · intro v₁ hv₁ hv_aff
        have hv_in : M_inv v₁ ∈ ({M_inv Δ₁.1, M_inv Δ₁.2.1, M_inv Δ₁.2.2} : Set R3) := by
          rcases hv₁ with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        exact hV₁''NotAff₂ (M_inv v₁) hv_in ((hAff₂Iff v₁).mp hv_aff)
      · intro v₂ hv₂ hv_aff
        rcases hv₂ with rfl | rfl | rfl
        · exact hV₂NotAff₁'' Δ₂.1 (Or.inl rfl) ((hAff₁Iff Δ₂.1).mp hv_aff)
        · exact hV₂NotAff₁'' Δ₂.2.1 (Or.inr (Or.inl rfl)) ((hAff₁Iff Δ₂.2.1).mp hv_aff)
        · exact hV₂NotAff₁'' Δ₂.2.2 (Or.inr (Or.inr rfl)) ((hAff₁Iff Δ₂.2.2).mp hv_aff)
      · intro e₁ he₁ e₂ he₂
        apply hDisjMap
        have he₁' : M_inv '' e₁ ∈ ([segment ℝ (M_inv Δ₁.1) (M_inv Δ₁.2.1),
            segment ℝ (M_inv Δ₁.1) (M_inv Δ₁.2.2)] : List (Set R3)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ ⊢
          rcases he₁ with rfl | rfl
          · left; exact image_segment ℝ M_inv Δ₁.1 Δ₁.2.1
          · right; exact image_segment ℝ M_inv Δ₁.1 Δ₁.2.2
        have he₂' : M_inv '' e₂ ∈ ([segment ℝ Δ₂.1 Δ₂.2.1, segment ℝ Δ₂.1 Δ₂.2.2,
            segment ℝ Δ₂.2.1 Δ₂.2.2] : List (Set R3)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he₂ ⊢
          rcases he₂ with rfl | rfl | rfl
          · left; rw [image_segment ℝ M_inv, hLeft, hLeft]
          · right; left; rw [image_segment ℝ M_inv, hLeft, hLeft]
          · right; right; rw [image_segment ℝ M_inv, hLeft, hLeft]
        exact (hDisjAll₂Rad₁'' (M_inv '' e₂) he₂' (M_inv '' e₁) he₁').symm
      · intro e₁ he₁ e₂ he₂
        apply hDisjMap
        have he₁' : M_inv '' e₁ ∈ ([segment ℝ (M_inv Δ₁.1) (M_inv Δ₁.2.1),
            segment ℝ (M_inv Δ₁.1) (M_inv Δ₁.2.2),
            segment ℝ (M_inv Δ₁.2.1) (M_inv Δ₁.2.2)] : List (Set R3)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ ⊢
          rcases he₁ with rfl | rfl | rfl
          · left; exact image_segment ℝ M_inv Δ₁.1 Δ₁.2.1
          · right; left; exact image_segment ℝ M_inv Δ₁.1 Δ₁.2.2
          · right; right; exact image_segment ℝ M_inv Δ₁.2.1 Δ₁.2.2
        have he₂' : M_inv '' e₂ ∈ ([segment ℝ Δ₂.1 Δ₂.2.1,
            segment ℝ Δ₂.1 Δ₂.2.2] : List (Set R3)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he₂ ⊢
          rcases he₂ with rfl | rfl
          · left; rw [image_segment ℝ M_inv, hLeft, hLeft]
          · right; rw [image_segment ℝ M_inv, hLeft, hLeft]
        exact (hDisjRad₂All₁'' (M_inv '' e₂) he₂' (M_inv '' e₁) he₁').symm
      · intro e₁ he₁ h hh x hx hhx hx_aff₂'
        exact hCut₁ e₁ he₁ h (hRichIn₁ h hh) x hx hhx ((hAff₂Iff x).mp hx_aff₂')
      · intro e₂ he₂ h hh y hy hhy hMy_aff₁
        exact hCut₂ e₂ he₂ h (hRichIn₁ h hh) y hy hhy ((hAff₁Iff y).mp hMy_aff₁)
      · intro h₁ hh₁ h₂ hh₂ hncop x hx ⟨hx₁, hx₂⟩
        let h₁' := pullbackPlane3 M h₁
        let h₂' := pullbackPlane3 M h₂
        have hh₁'_mem : h₁' ∈ extPlanes₁ := hPullRich₁ M hM_mem h₁ hh₁
        have hh₂'_mem : h₂' ∈ extPlanes₁ := hPullRich₁ M hM_mem h₂ hh₂
        have hh₁'_nz : h₁'.1 ≠ 0 := hExt₂Nz h₁' (hExt₁In₂ h₁' hh₁'_mem)
        have hh₂'_nz : h₂'.1 ≠ 0 := hExt₂Nz h₂' (hExt₁In₂ h₂' hh₂'_mem)
        have hncop' : ¬ IsCoplanarPlanePair h₁' h₂' := by
          intro hcop'
          have hSetEq' := (hCopIff h₁' h₂' hh₁'_nz hh₂'_nz).mp hcop'
          have hSetEq : {y : R3 | inner ℝ h₁.1 y = h₁.2} = {y : R3 | inner ℝ h₂.1 y = h₂.2} := by
            ext y
            simp only [Set.mem_ofPred_eq]
            have hc1 := (hPullChar M h₁ (M_inv y) 0).2
            have hc2 := (hPullChar M h₂ (M_inv y) 0).2
            rw [hRight y] at hc1 hc2
            have hmemIff : (M_inv y ∈ {z : R3 | inner ℝ h₁'.1 z = h₁'.2}) ↔
                (M_inv y ∈ {z : R3 | inner ℝ h₂'.1 z = h₂'.2}) := by
              rw [hSetEq']
            simp only [Set.mem_ofPred_eq] at hmemIff
            exact hc1.symm.trans (hmemIff.trans hc2)
          exact hncop ((hCopIff h₁ h₂ (hNz h₁ hh₁) (hNz h₂ hh₂)).mpr hSetEq)
        have hy_inter : M_inv x ∈ aff₂ ∩ aff₁'' :=
          ⟨(hAff₂Iff x).mp hx.2, (hAff₁Iff (M_inv x)).mp (by rw [hRight x]; exact hx.1)⟩
        have hy₁ : inner ℝ h₁'.1 (M_inv x) = h₁'.2 := by
          rw [(hPullChar M h₁ (M_inv x) 0).2, hRight x]; exact hx₁
        have hy₂ : inner ℝ h₂'.1 (M_inv x) = h₂'.2 := by
          rw [(hPullChar M h₂ (M_inv x) 0).2, hRight x]; exact hx₂
        exact hArrFwd h₁' hh₁'_mem h₂' hh₂'_mem hncop' (M_inv x) hy_inter ⟨hy₁, hy₂⟩
      · intro h hh
        let h' := pullbackPlane3 M h
        have hh'_mem : h' ∈ extPlanes₁ := hPullRich₁ M hM_mem h hh
        have hDet' : det3Vec n₂ n₁'' h'.1 ≠ 0 := hDetFwd h' hh'_mem
        have hRel := hCof_det Δ₁.1 Δ₁.2.1 Δ₁.2.2 Δ₂.1 Δ₂.2.1 Δ₂.2.2 h.1
        change det3Vec n₁ n₂' h.1 = -c_det * det3Vec n₂ n₁'' h'.1 at hRel
        rw [hRel]
        exact mul_ne_zero (neg_ne_zero.mpr hc_ne) hDet'
    · have hFwd := hOrd.2.2 τ₁ τ₂ hDisj hFwdLt M hM_mem
      rcases hFwd with ⟨h1, h2, h3, h4, h5, h8, h9, h10, h11⟩
      refine ⟨h1, h2, h3, h4, h5, hGP6_6, hGP6_7, ?_, ?_, ?_, ?_⟩
      · intro e₁ he₁ h hh x hx hhx
        exact h8 e₁ he₁ h (hRichIn₁ h hh) x hx hhx
      · intro e₂ he₂ h hh y hy hhy
        exact h9 e₂ he₂ h (hRichIn₁ h hh) y hy hhy
      · intro h₁ hh₁ h₂ hh₂ hncop x hx
        exact h10 h₁ (hRichIn₁ h₁ hh₁) h₂ (hRichIn₁ h₂ hh₂) hncop x hx
      · intro h hh
        exact h11 h (hRichIn₁ h hh)


theorem crossed_grid_mesh_and_bicollar_contraction : ∀ (m : ℕ) (ε_bic ρ_gp : ℝ)
      (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3),
      2 ≤ m →
      0 < ε_bic →
      ε_bic < 1 / 8 →
      0 < ρ_gp →
      ρ_gp ≤ (1 / (m : ℝ)) / 16 →
      ρ_gp ≤ ε_bic / 4 →
      IsValidCrossedGridPerturb m ρ_gp gv cv →
      IsCrossedGridBicollarCore m ε_bic gv cv :=
by
  classical
  intro m ε_bic ρ_gp gv cv hm2 hε_pos hε_lt hρ_pos hρ_le1 hρ_le2 hPert
  let Ψ := crossedGridBicollar m ε_bic gv cv
  have hm1 : 1 ≤ m := by omega
  have hm_pos_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hm_ρ : (m : ℝ) * ρ_gp ≤ 1 / 16 := by
    calc (m : ℝ) * ρ_gp ≤ (m : ℝ) * ((1 / (m : ℝ)) / 16) :=
          mul_le_mul_of_nonneg_left hρ_le1 (le_of_lt hm_pos)
      _ = 1 / 16 := by field_simp [hm_ne]

  have hmk_self : ∀ x : R3, mkCubePt (x 0, x 1) (x 2) = x := by
    intro x
    ext i
    fin_cases i <;> rfl

  
  have hTriHull_iff : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ triHull2D T ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          p = α • T.1 + β • T.2.1 + γ • T.2.2 := by
    rintro ⟨A, B, C⟩ p
    unfold triHull2D
    dsimp only
    constructor
    · intro hp
      rw [convexHull_insert (Set.insert_nonempty B {C}), convexHull_pair B C, mem_convexJoin] at hp
      rcases hp with ⟨a, ha, q, hq, hp_seg⟩
      rw [Set.mem_singleton_iff] at ha
      subst ha
      rw [segment_eq_image] at hq hp_seg
      rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rcases hp_seg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨1 - s, s * (1 - t), s * t, by linarith, mul_nonneg hs0 (by linarith),
        mul_nonneg hs0 ht0, by ring, ?_⟩
      ext <;> simp [smul_eq_mul] <;> ring
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hA : A ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hB : B ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hC : C ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hConv := convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
      rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hzero | hpos
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        subst hβ0; subst hγ0; subst hα1
        simpa using hA
      · have hpos' : 0 < β + γ := hpos
        have hne' : β + γ ≠ 0 := ne_of_gt hpos'
        let q : ℝ × ℝ := (β / (β + γ)) • B + (γ / (β + γ)) • C
        have hq : q ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := by
          refine hConv hB hC (div_nonneg hβ (le_of_lt hpos')) (div_nonneg hγ (le_of_lt hpos')) ?_
          field_simp [hne']
        have hp_eq : α • A + β • B + γ • C = α • A + (β + γ) • q := by
          dsimp only [q]
          ext <;> simp [smul_eq_mul] <;> field_simp [hne'] <;> ring
        rw [hp_eq]
        exact hConv hA hq hα (le_of_lt hpos') (by linarith)

  
  have hSide_ne : ∀ (c : Fin (2 * m) × Fin (2 * m)) (q : Fin 4),
      (sqSideVerts m c q).1 ≠ (sqSideVerts m c q).2 := by
    intro c q hEq
    have h1 : (sqSideVerts m c q).1.1.val = (sqSideVerts m c q).2.1.val :=
      congrArg (fun u : GridVert m => u.1.val) hEq
    have h2 : (sqSideVerts m c q).1.2.val = (sqSideVerts m c q).2.2.val :=
      congrArg (fun u : GridVert m => u.2.val) hEq
    fin_cases q <;> simp [sqSideVerts] at h1 h2

  have hDet_pos : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      let T := crossDomTri2D m τ
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
    rintro ⟨c, q⟩
    have heq : det2D ((crossDomTri2D m (c, q)).2.1 - (crossDomTri2D m (c, q)).1)
        ((crossDomTri2D m (c, q)).2.2 - (crossDomTri2D m (c, q)).1) =
        1 / (2 * (m : ℝ) ^ 2) := by
      fin_cases q <;>
        simp [crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D, det2D] <;>
        field_simp [hm_ne] <;> ring
    dsimp only
    rw [heq]
    positivity

  
  have hTriVert_in_cell : ∀ (c : Fin (2 * m) × Fin (2 * m)) (q : Fin 4),
      let T := crossDomTri2D m (c, q)
      ∀ w ∈ ([T.1, T.2.1, T.2.2] : List (ℝ × ℝ)),
        (c.1.val : ℝ) ≤ (m : ℝ) * (w.1 + 1) ∧ (m : ℝ) * (w.1 + 1) ≤ (c.1.val : ℝ) + 1 ∧
        (c.2.val : ℝ) ≤ (m : ℝ) * (w.2 + 1) ∧ (m : ℝ) * (w.2 + 1) ≤ (c.2.val : ℝ) + 1 := by
    intro c q
    dsimp only
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · simp only [crossDomTri2D, sqCenterNom2D]
      have h1 : (m : ℝ) * (-1 + ((c.1.val : ℝ) + 1 / 2) / (m : ℝ) + 1) = (c.1.val : ℝ) + 1 / 2 := by
        field_simp [hm_ne]; ring
      have h2 : (m : ℝ) * (-1 + ((c.2.val : ℝ) + 1 / 2) / (m : ℝ) + 1) = (c.2.val : ℝ) + 1 / 2 := by
        field_simp [hm_ne]; ring
      rw [h1, h2]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · fin_cases q <;> simp only [crossDomTri2D, sqSideVerts, gridVertNom2D, Nat.cast_add, Nat.cast_one] <;>
      · have h1 : ∀ a : ℝ, (m : ℝ) * (-1 + a / (m : ℝ) + 1) = a := fun a => by field_simp [hm_ne]; ring
        rw [h1, h1]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · fin_cases q <;> simp only [crossDomTri2D, sqSideVerts, gridVertNom2D, Nat.cast_add, Nat.cast_one] <;>
      · have h1 : ∀ a : ℝ, (m : ℝ) * (-1 + a / (m : ℝ) + 1) = a := fun a => by field_simp [hm_ne]; ring
        rw [h1, h1]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  have hTriHull_sub_sq : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      triHull2D (crossDomTri2D m τ) ⊆ closedSquare2 1 := by
    rintro ⟨c, q⟩ p hp
    rcases (hTriHull_iff _ p).mp hp with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    have hc1_lo : (0 : ℝ) ≤ (c.1.val : ℝ) := Nat.cast_nonneg _
    have hc1_hi : (c.1.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast c.1.isLt
    have hc2_lo : (0 : ℝ) ≤ (c.2.val : ℝ) := Nat.cast_nonneg _
    have hc2_hi : (c.2.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast c.2.isLt
    have hwBounds : ∀ w ∈ ([ (crossDomTri2D m (c, q)).1,
        (crossDomTri2D m (c, q)).2.1, (crossDomTri2D m (c, q)).2.2 ] : List (ℝ × ℝ)),
        -1 ≤ w.1 ∧ w.1 ≤ 1 ∧ -1 ≤ w.2 ∧ w.2 ≤ 1 := by
      intro w hw
      obtain ⟨hx1, hx2, hy1, hy2⟩ := hTriVert_in_cell c q w hw
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
    have h0 := hwBounds (crossDomTri2D m (c, q)).1 (by simp)
    have h1 := hwBounds (crossDomTri2D m (c, q)).2.1 (by simp)
    have h2 := hwBounds (crossDomTri2D m (c, q)).2.2 (by simp)
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      nlinarith

  
  have hFloorClamp : ∀ t : ℝ, |t| ≤ 1 →
      let ut : ℝ := (m : ℝ) * (t + 1)
      let it : ℕ := min (2 * m - 1) (Int.floor ut).toNat
      |(t - (-1 + ((it : ℝ) + 1 / 2) / (m : ℝ))) * (2 * (m : ℝ))| ≤ 1 := by
    intro t ht
    rcases abs_le.mp ht with ⟨ht_lo, ht_hi⟩
    dsimp only
    set ut : ℝ := (m : ℝ) * (t + 1)
    set it : ℕ := min (2 * m - 1) (Int.floor ut).toNat
    have hut0 : 0 ≤ ut := mul_nonneg (le_of_lt hm_pos) (by linarith)
    have hut2m : ut ≤ 2 * (m : ℝ) := by dsimp [ut]; nlinarith
    have hfl_nonneg : 0 ≤ Int.floor ut := Int.floor_nonneg.mpr hut0
    have htoNat_int : ((Int.floor ut).toNat : ℤ) = Int.floor ut := Int.toNat_of_nonneg hfl_nonneg
    have htoNat_real : (((Int.floor ut).toNat : ℕ) : ℝ) = (Int.floor ut : ℝ) := by
      exact_mod_cast htoNat_int
    have hexpr : (t - (-1 + ((it : ℝ) + 1 / 2) / (m : ℝ))) * (2 * (m : ℝ)) =
        2 * (ut - (it : ℝ)) - 1 := by
      dsimp [ut]; field_simp [hm_ne]; ring
    rw [hexpr]
    by_cases hle : (Int.floor ut).toNat ≤ 2 * m - 1
    · have hit_eq : it = (Int.floor ut).toNat := Nat.min_eq_right hle
      have hit_r : (it : ℝ) = (Int.floor ut : ℝ) := by rw [hit_eq, htoNat_real]
      rw [hit_r]
      have h1 : (Int.floor ut : ℝ) ≤ ut := Int.floor_le ut
      have h2 : ut < (Int.floor ut : ℝ) + 1 := Int.lt_floor_add_one ut
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hgt : 2 * m ≤ (Int.floor ut).toNat := by omega
      have h2m_le_fl : (2 * m : ℝ) ≤ (Int.floor ut : ℝ) := by
        rw [← htoNat_real]; exact_mod_cast hgt
      have hfl_le : (Int.floor ut : ℝ) ≤ ut := Int.floor_le ut
      have hut_eq : ut = 2 * (m : ℝ) := by linarith
      have hit_eq : it = 2 * m - 1 := Nat.min_eq_left (by omega)
      have hit_r : (it : ℝ) = 2 * (m : ℝ) - 1 := by
        rw [hit_eq, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hut_eq, hit_r]
      norm_num

  have hSectorBary : ∀ (c : Fin (2 * m) × Fin (2 * m)) (p : ℝ × ℝ),
      let pc := sqCenterNom2D m c
      let u : ℝ := (p.1 - pc.1) * (2 * (m : ℝ))
      let v : ℝ := (p.2 - pc.2) * (2 * (m : ℝ))
      |u| ≤ 1 → |v| ≤ 1 →
      let q : Fin 4 :=
        if |v| ≤ |u| then (if 0 ≤ u then ⟨1, by decide⟩ else ⟨3, by decide⟩)
        else (if 0 ≤ v then ⟨2, by decide⟩ else ⟨0, by decide⟩)
      let lams : ℝ × ℝ × ℝ :=
        match q.val with
        | 0 => (1 + v, (-v - u) / 2, (-v + u) / 2)
        | 1 => (1 - u, (u - v) / 2, (u + v) / 2)
        | 2 => (1 - v, (v + u) / 2, (v - u) / 2)
        | _ => (1 + u, (-u + v) / 2, (-u - v) / 2)
      let T := crossDomTri2D m (c, q)
      0 ≤ lams.1 ∧ 0 ≤ lams.2.1 ∧ 0 ≤ lams.2.2 ∧
      lams.1 + lams.2.1 + lams.2.2 = 1 ∧
      p = lams.1 • T.1 + lams.2.1 • T.2.1 + lams.2.2 • T.2.2 := by
    intro c p pc u v hu hv
    rcases abs_le.mp hu with ⟨hu_lo, hu_hi⟩
    rcases abs_le.mp hv with ⟨hv_lo, hv_hi⟩
    dsimp only
    split_ifs with hvu hu0 hv0
    · have hv_u : |v| ≤ u := by rwa [abs_of_nonneg hu0] at hvu
      rcases abs_le.mp hv_u with ⟨hvu1, hvu2⟩
      change 0 ≤ 1 - u ∧ 0 ≤ (u - v) / 2 ∧ 0 ≤ (u + v) / 2 ∧
        (1 - u) + (u - v) / 2 + (u + v) / 2 = 1 ∧ _
      refine ⟨by linarith, by linarith, by linarith, by ring, ?_⟩
      ext <;> simp [crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D, u, v, pc] <;>
        field_simp [hm_ne] <;> ring
    · have hv_u : |v| ≤ -u := by rwa [abs_of_neg (not_le.mp hu0)] at hvu
      rcases abs_le.mp hv_u with ⟨hvu1, hvu2⟩
      change 0 ≤ 1 + u ∧ 0 ≤ (-u + v) / 2 ∧ 0 ≤ (-u - v) / 2 ∧
        (1 + u) + (-u + v) / 2 + (-u - v) / 2 = 1 ∧ _
      refine ⟨by linarith, by linarith, by linarith, by ring, ?_⟩
      ext <;> simp [crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D, u, v, pc] <;>
        field_simp [hm_ne] <;> ring
    · have hu_v : |u| ≤ v := by
        have hlt : |u| < |v| := not_le.mp hvu
        rw [abs_of_nonneg hv0] at hlt
        linarith
      rcases abs_le.mp hu_v with ⟨huv1, huv2⟩
      change 0 ≤ 1 - v ∧ 0 ≤ (v + u) / 2 ∧ 0 ≤ (v - u) / 2 ∧
        (1 - v) + (v + u) / 2 + (v - u) / 2 = 1 ∧ _
      refine ⟨by linarith, by linarith, by linarith, by ring, ?_⟩
      ext <;> simp [crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D, u, v, pc] <;>
        field_simp [hm_ne] <;> ring
    · have hu_v : |u| ≤ -v := by
        have hlt : |u| < |v| := not_le.mp hvu
        rw [abs_of_neg (not_le.mp hv0)] at hlt
        linarith
      rcases abs_le.mp hu_v with ⟨huv1, huv2⟩
      change 0 ≤ 1 + v ∧ 0 ≤ (-v - u) / 2 ∧ 0 ≤ (-v + u) / 2 ∧
        (1 + v) + (-v - u) / 2 + (-v + u) / 2 = 1 ∧ _
      refine ⟨by linarith, by linarith, by linarith, by ring, ?_⟩
      ext <;> simp [crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D, u, v, pc] <;>
        field_simp [hm_ne] <;> ring

  
  let phiHat : Fin (2 * m) × Fin (2 * m) → ℝ × ℝ → ℝ := fun c p =>
    max 0 (1 - (2 * (m : ℝ)) * max |p.1 - (sqCenterNom2D m c).1| |p.2 - (sqCenterNom2D m c).2|)
  let psiHat : GridVert m → ℝ × ℝ → ℝ := fun u p =>
    max 0 (1 - (m : ℝ) * (|p.1 - (gridVertNom2D m u).1| + |p.2 - (gridVertNom2D m u).2|))

  have hPhi_eval : ∀ (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      let T := crossDomTri2D m τ
      let p := α • T.1 + β • T.2.1 + γ • T.2.2
      ∀ c' : Fin (2 * m) × Fin (2 * m),
        phiHat c' p = if c' = τ.1 then α else 0 := by
    rintro ⟨c, q⟩ α β γ hα hβ hγ hsum
    dsimp only
    set T := crossDomTri2D m (c, q)
    set p := α • T.1 + β • T.2.1 + γ • T.2.2
    have hLocalMax : (2 * (m : ℝ)) *
        max |p.1 - (sqCenterNom2D m c).1| |p.2 - (sqCenterNom2D m c).2| = 1 - α := by
      rw [mul_max_of_nonneg _ _ (le_of_lt h2m_pos), ← abs_of_pos h2m_pos, ← abs_mul, ← abs_mul]
      have hα_sub : α = 1 - β - γ := by linarith
      fin_cases q
      · have hx : 2 * (m : ℝ) * (p.1 - (sqCenterNom2D m c).1) = -β + γ := by
          dsimp [p, T, crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D]
          rw [hα_sub]; push_cast; field_simp [hm_ne]; ring
        have hy : 2 * (m : ℝ) * (p.2 - (sqCenterNom2D m c).2) = -(β + γ) := by
          dsimp [p, T, crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D]
          rw [hα_sub]; push_cast; field_simp [hm_ne]; ring
        rw [hx, hy, abs_neg, abs_of_nonneg (show 0 ≤ β + γ by linarith)]
        have hle : |-β + γ| ≤ β + γ := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [max_eq_right hle]; linarith
      · have hx : 2 * (m : ℝ) * (p.1 - (sqCenterNom2D m c).1) = β + γ := by
          dsimp [p, T, crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D]
          rw [hα_sub]; push_cast; field_simp [hm_ne]; ring
        have hy : 2 * (m : ℝ) * (p.2 - (sqCenterNom2D m c).2) = -β + γ := by
          dsimp [p, T, crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D]
          rw [hα_sub]; push_cast; field_simp [hm_ne]; ring
        rw [hx, hy, abs_of_nonneg (show 0 ≤ β + γ by linarith)]
        have hle : |-β + γ| ≤ β + γ := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [max_eq_left hle]; linarith
      · have hx : 2 * (m : ℝ) * (p.1 - (sqCenterNom2D m c).1) = β - γ := by
          dsimp [p, T, crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D]
          rw [hα_sub]; push_cast; field_simp [hm_ne]; ring
        have hy : 2 * (m : ℝ) * (p.2 - (sqCenterNom2D m c).2) = β + γ := by
          dsimp [p, T, crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D]
          rw [hα_sub]; push_cast; field_simp [hm_ne]; ring
        rw [hx, hy, abs_of_nonneg (show 0 ≤ β + γ by linarith)]
        have hle : |β - γ| ≤ β + γ := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [max_eq_right hle]; linarith
      · have hx : 2 * (m : ℝ) * (p.1 - (sqCenterNom2D m c).1) = -(β + γ) := by
          dsimp [p, T, crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D]
          rw [hα_sub]; push_cast; field_simp [hm_ne]; ring
        have hy : 2 * (m : ℝ) * (p.2 - (sqCenterNom2D m c).2) = β - γ := by
          dsimp [p, T, crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D]
          rw [hα_sub]; push_cast; field_simp [hm_ne]; ring
        rw [hx, hy, abs_neg, abs_of_nonneg (show 0 ≤ β + γ by linarith)]
        have hle : |β - γ| ≤ β + γ := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [max_eq_left hle]; linarith
    intro c'
    by_cases hcc : c' = c
    · subst hcc
      simp only [↓reduceIte, phiHat, hLocalMax, show 1 - (1 - α) = α by ring, max_eq_right hα]
    · simp only [hcc, ↓reduceIte, phiHat]
      have hge1 : 1 ≤ (2 * (m : ℝ)) *
          max |p.1 - (sqCenterNom2D m c').1| |p.2 - (sqCenterNom2D m c').2| := by
        have hp_c1 : (2 * (m : ℝ)) * |p.1 - (sqCenterNom2D m c).1| ≤ 1 := by
          have := le_max_left |p.1 - (sqCenterNom2D m c).1| |p.2 - (sqCenterNom2D m c).2|
          nlinarith [hLocalMax]
        have hp_c2 : (2 * (m : ℝ)) * |p.2 - (sqCenterNom2D m c).2| ≤ 1 := by
          have := le_max_right |p.1 - (sqCenterNom2D m c).1| |p.2 - (sqCenterNom2D m c).2|
          nlinarith [hLocalMax]
        by_cases hc1 : c'.1 = c.1
        · have hc2 : c'.2 ≠ c.2 := fun h2 => hcc (Prod.ext hc1 h2)
          have hval_ne : c'.2.val ≠ c.2.val := fun hv => hc2 (Fin.ext hv)
          have hdiff_ge : (1 : ℝ) ≤ |(c.2.val : ℝ) - (c'.2.val : ℝ)| := by
            rcases lt_or_gt_of_ne hval_ne with hlt | hgt
            · have : (c'.2.val : ℝ) + 1 ≤ (c.2.val : ℝ) := by exact_mod_cast hlt
              rw [abs_of_nonneg (by linarith)]; linarith
            · have : (c.2.val : ℝ) + 1 ≤ (c'.2.val : ℝ) := by exact_mod_cast hgt
              rw [abs_of_nonpos (by linarith)]; linarith
          have hcent : (2 * (m : ℝ)) * |(sqCenterNom2D m c).2 - (sqCenterNom2D m c').2| =
              2 * |(c.2.val : ℝ) - (c'.2.val : ℝ)| := by
            rw [← abs_of_pos h2m_pos, ← abs_mul]
            have : 2 * (m : ℝ) * ((sqCenterNom2D m c).2 - (sqCenterNom2D m c').2) =
                2 * ((c.2.val : ℝ) - (c'.2.val : ℝ)) := by
              dsimp [sqCenterNom2D]; field_simp [hm_ne]; ring
            rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have htri : |(sqCenterNom2D m c).2 - (sqCenterNom2D m c').2| ≤
              |p.2 - (sqCenterNom2D m c').2| + |p.2 - (sqCenterNom2D m c).2| := by
            have := abs_add_le ((sqCenterNom2D m c).2 - p.2) (p.2 - (sqCenterNom2D m c').2)
            rw [show (sqCenterNom2D m c).2 - p.2 + (p.2 - (sqCenterNom2D m c').2) =
              (sqCenterNom2D m c).2 - (sqCenterNom2D m c').2 by ring,
              abs_sub_comm (sqCenterNom2D m c).2 p.2] at this
            linarith
          have h2_ge : 1 ≤ (2 * (m : ℝ)) * |p.2 - (sqCenterNom2D m c').2| := by nlinarith
          exact le_trans h2_ge
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt h2m_pos))
        · have hval_ne : c'.1.val ≠ c.1.val := fun hv => hc1 (Fin.ext hv)
          have hdiff_ge : (1 : ℝ) ≤ |(c.1.val : ℝ) - (c'.1.val : ℝ)| := by
            rcases lt_or_gt_of_ne hval_ne with hlt | hgt
            · have : (c'.1.val : ℝ) + 1 ≤ (c.1.val : ℝ) := by exact_mod_cast hlt
              rw [abs_of_nonneg (by linarith)]; linarith
            · have : (c.1.val : ℝ) + 1 ≤ (c'.1.val : ℝ) := by exact_mod_cast hgt
              rw [abs_of_nonpos (by linarith)]; linarith
          have hcent : (2 * (m : ℝ)) * |(sqCenterNom2D m c).1 - (sqCenterNom2D m c').1| =
              2 * |(c.1.val : ℝ) - (c'.1.val : ℝ)| := by
            rw [← abs_of_pos h2m_pos, ← abs_mul]
            have : 2 * (m : ℝ) * ((sqCenterNom2D m c).1 - (sqCenterNom2D m c').1) =
                2 * ((c.1.val : ℝ) - (c'.1.val : ℝ)) := by
              dsimp [sqCenterNom2D]; field_simp [hm_ne]; ring
            rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have htri : |(sqCenterNom2D m c).1 - (sqCenterNom2D m c').1| ≤
              |p.1 - (sqCenterNom2D m c').1| + |p.1 - (sqCenterNom2D m c).1| := by
            have := abs_add_le ((sqCenterNom2D m c).1 - p.1) (p.1 - (sqCenterNom2D m c').1)
            rw [show (sqCenterNom2D m c).1 - p.1 + (p.1 - (sqCenterNom2D m c').1) =
              (sqCenterNom2D m c).1 - (sqCenterNom2D m c').1 by ring,
              abs_sub_comm (sqCenterNom2D m c).1 p.1] at this
            linarith
          have h1_ge : 1 ≤ (2 * (m : ℝ)) * |p.1 - (sqCenterNom2D m c').1| := by nlinarith
          exact le_trans h1_ge
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt h2m_pos))
      exact max_eq_left (by linarith)

  have hPsi_eval : ∀ (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      let T := crossDomTri2D m τ
      let sv := sqSideVerts m τ.1 τ.2
      let p := α • T.1 + β • T.2.1 + γ • T.2.2
      ∀ u' : GridVert m,
        psiHat u' p = if u' = sv.1 then β else if u' = sv.2 then γ else 0 := by
    rintro ⟨c, q⟩ α β γ hα hβ hγ hsum
    dsimp only
    set T := crossDomTri2D m (c, q)
    set sv := sqSideVerts m c q
    set p := α • T.1 + β • T.2.1 + γ • T.2.2
    intro u'
    let g' := gridVertNom2D m u'
    let L : ℝ × ℝ → ℝ := fun w => (m : ℝ) * (|w.1 - g'.1| + |w.2 - g'.2|)
    have hV0_in := hTriVert_in_cell c q T.1 (by simp [T])
    have hV1_in := hTriVert_in_cell c q T.2.1 (by simp [T])
    have hV2_in := hTriVert_in_cell c q T.2.2 (by simp [T])
    have hg'1 : (m : ℝ) * (g'.1 + 1) = (u'.1.val : ℝ) := by
      dsimp [g', gridVertNom2D]; field_simp [hm_ne]; ring
    have hg'2 : (m : ℝ) * (g'.2 + 1) = (u'.2.val : ℝ) := by
      dsimp [g', gridVertNom2D]; field_simp [hm_ne]; ring
    have hAbs1 : |p.1 - g'.1| =
        α * |T.1.1 - g'.1| + β * |T.2.1.1 - g'.1| + γ * |T.2.2.1 - g'.1| := by
      have hp1_sub : p.1 - g'.1 =
          α * (T.1.1 - g'.1) + β * (T.2.1.1 - g'.1) + γ * (T.2.2.1 - g'.1) := by
        have hpx : p.1 = α * T.1.1 + β * T.2.1.1 + γ * T.2.2.1 := rfl
        rw [hpx, show α = 1 - β - γ by linarith]; ring
      by_cases hx_le : u'.1.val ≤ c.1.val
      · have hx_r : (u'.1.val : ℝ) ≤ (c.1.val : ℝ) := by exact_mod_cast hx_le
        have hd0 : 0 ≤ T.1.1 - g'.1 := by nlinarith [hV0_in.1]
        have hd1 : 0 ≤ T.2.1.1 - g'.1 := by nlinarith [hV1_in.1]
        have hd2 : 0 ≤ T.2.2.1 - g'.1 := by nlinarith [hV2_in.1]
        rw [hp1_sub, abs_of_nonneg (by nlinarith), abs_of_nonneg hd0,
          abs_of_nonneg hd1, abs_of_nonneg hd2]
      · have hx_ge : c.1.val + 1 ≤ u'.1.val := by omega
        have hx_r : (c.1.val : ℝ) + 1 ≤ (u'.1.val : ℝ) := by exact_mod_cast hx_ge
        have hd0 : T.1.1 - g'.1 ≤ 0 := by nlinarith [hV0_in.2.1]
        have hd1 : T.2.1.1 - g'.1 ≤ 0 := by nlinarith [hV1_in.2.1]
        have hd2 : T.2.2.1 - g'.1 ≤ 0 := by nlinarith [hV2_in.2.1]
        rw [hp1_sub, abs_of_nonpos (by nlinarith), abs_of_nonpos hd0,
          abs_of_nonpos hd1, abs_of_nonpos hd2]
        ring
    have hAbs2 : |p.2 - g'.2| =
        α * |T.1.2 - g'.2| + β * |T.2.1.2 - g'.2| + γ * |T.2.2.2 - g'.2| := by
      have hp2_sub : p.2 - g'.2 =
          α * (T.1.2 - g'.2) + β * (T.2.1.2 - g'.2) + γ * (T.2.2.2 - g'.2) := by
        have hpy : p.2 = α * T.1.2 + β * T.2.1.2 + γ * T.2.2.2 := rfl
        rw [hpy, show α = 1 - β - γ by linarith]; ring
      by_cases hy_le : u'.2.val ≤ c.2.val
      · have hy_r : (u'.2.val : ℝ) ≤ (c.2.val : ℝ) := by exact_mod_cast hy_le
        have hd0 : 0 ≤ T.1.2 - g'.2 := by nlinarith [hV0_in.2.2.1]
        have hd1 : 0 ≤ T.2.1.2 - g'.2 := by nlinarith [hV1_in.2.2.1]
        have hd2 : 0 ≤ T.2.2.2 - g'.2 := by nlinarith [hV2_in.2.2.1]
        rw [hp2_sub, abs_of_nonneg (by nlinarith), abs_of_nonneg hd0,
          abs_of_nonneg hd1, abs_of_nonneg hd2]
      · have hy_ge : c.2.val + 1 ≤ u'.2.val := by omega
        have hy_r : (c.2.val : ℝ) + 1 ≤ (u'.2.val : ℝ) := by exact_mod_cast hy_ge
        have hd0 : T.1.2 - g'.2 ≤ 0 := by nlinarith [hV0_in.2.2.2]
        have hd1 : T.2.1.2 - g'.2 ≤ 0 := by nlinarith [hV1_in.2.2.2]
        have hd2 : T.2.2.2 - g'.2 ≤ 0 := by nlinarith [hV2_in.2.2.2]
        rw [hp2_sub, abs_of_nonpos (by nlinarith), abs_of_nonpos hd0,
          abs_of_nonpos hd1, abs_of_nonpos hd2]
        ring
    have hL_aff : L p = α * L T.1 + β * L T.2.1 + γ * L T.2.2 := by
      dsimp only [L]
      rw [hAbs1, hAbs2]
      ring
    have hL_cent : 1 ≤ L T.1 ∧
        ((u'.1.val = c.1.val ∨ u'.1.val = c.1.val + 1) →
         (u'.2.val = c.2.val ∨ u'.2.val = c.2.val + 1) → L T.1 = 1) := by
      have hc1_eq : (m : ℝ) * |T.1.1 - g'.1| = |(c.1.val : ℝ) + 1 / 2 - (u'.1.val : ℝ)| := by
        rw [← abs_of_pos hm_pos, ← abs_mul]
        congr 1
        dsimp [T, crossDomTri2D, sqCenterNom2D, g', gridVertNom2D]
        field_simp [hm_ne]; ring
      have hc2_eq : (m : ℝ) * |T.1.2 - g'.2| = |(c.2.val : ℝ) + 1 / 2 - (u'.2.val : ℝ)| := by
        rw [← abs_of_pos hm_pos, ← abs_mul]
        congr 1
        dsimp [T, crossDomTri2D, sqCenterNom2D, g', gridVertNom2D]
        field_simp [hm_ne]; ring
      have hL0_eq : L T.1 = |(c.1.val : ℝ) + 1 / 2 - (u'.1.val : ℝ)| +
          |(c.2.val : ℝ) + 1 / 2 - (u'.2.val : ℝ)| := by
        dsimp [L]; rw [mul_add, hc1_eq, hc2_eq]
      rw [hL0_eq]
      have hhalf : ∀ (a b : ℕ), (1 / 2 : ℝ) ≤ |(a : ℝ) + 1 / 2 - (b : ℝ)| ∧
          ((b = a ∨ b = a + 1) → |(a : ℝ) + 1 / 2 - (b : ℝ)| = 1 / 2) := by
        intro a b
        refine ⟨?_, ?_⟩
        · by_cases hab : b ≤ a
          · have hr : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
            rw [abs_of_nonneg (by linarith)]; linarith
          · have hr : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
            rw [abs_of_nonpos (by linarith)]; linarith
        · rintro (rfl | rfl)
          · norm_num
          · push_cast; rw [show (a : ℝ) + 1 / 2 - ((a : ℝ) + 1) = -(1 / 2) by ring, abs_neg]; norm_num
      exact ⟨by linarith [(hhalf c.1.val u'.1.val).1, (hhalf c.2.val u'.2.val).1],
        fun hx hy => by rw [(hhalf c.1.val u'.1.val).2 hx, (hhalf c.2.val u'.2.val).2 hy]; norm_num⟩
    have hL_gv : ∀ v : GridVert m,
        L (gridVertNom2D m v) = |(v.1.val : ℝ) - (u'.1.val : ℝ)| + |(v.2.val : ℝ) - (u'.2.val : ℝ)| := by
      intro v
      dsimp [L]
      rw [mul_add, ← abs_of_pos hm_pos, ← abs_mul, ← abs_mul]
      have h1 : (m : ℝ) * ((gridVertNom2D m v).1 - g'.1) = (v.1.val : ℝ) - (u'.1.val : ℝ) := by
        dsimp [gridVertNom2D, g']; field_simp [hm_ne]; ring
      have h2 : (m : ℝ) * ((gridVertNom2D m v).2 - g'.2) = (v.2.val : ℝ) - (u'.2.val : ℝ) := by
        dsimp [gridVertNom2D, g']; field_simp [hm_ne]; ring
      rw [h1, h2]
    have hL_gv_ge1 : ∀ v : GridVert m, v ≠ u' → 1 ≤ L (gridVertNom2D m v) := by
      intro v hne
      rw [hL_gv v]
      have habs_nn1 : 0 ≤ |(v.1.val : ℝ) - (u'.1.val : ℝ)| := abs_nonneg _
      have habs_nn2 : 0 ≤ |(v.2.val : ℝ) - (u'.2.val : ℝ)| := abs_nonneg _
      by_cases hv1 : v.1 = u'.1
      · have hv2 : v.2 ≠ u'.2 := fun h2 => hne (Prod.ext hv1 h2)
        have hval : v.2.val ≠ u'.2.val := fun hv => hv2 (Fin.ext hv)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · have : (v.2.val : ℝ) + 1 ≤ (u'.2.val : ℝ) := by exact_mod_cast hlt
          have : 1 ≤ |(v.2.val : ℝ) - (u'.2.val : ℝ)| := by rw [abs_of_nonpos (by linarith)]; linarith
          linarith
        · have : (u'.2.val : ℝ) + 1 ≤ (v.2.val : ℝ) := by exact_mod_cast hgt
          have : 1 ≤ |(v.2.val : ℝ) - (u'.2.val : ℝ)| := by rw [abs_of_nonneg (by linarith)]; linarith
          linarith
      · have hval : v.1.val ≠ u'.1.val := fun hv => hv1 (Fin.ext hv)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · have : (v.1.val : ℝ) + 1 ≤ (u'.1.val : ℝ) := by exact_mod_cast hlt
          have : 1 ≤ |(v.1.val : ℝ) - (u'.1.val : ℝ)| := by rw [abs_of_nonpos (by linarith)]; linarith
          linarith
        · have : (u'.1.val : ℝ) + 1 ≤ (v.1.val : ℝ) := by exact_mod_cast hgt
          have : 1 ≤ |(v.1.val : ℝ) - (u'.1.val : ℝ)| := by rw [abs_of_nonneg (by linarith)]; linarith
          linarith
    have hsv_props : (sv.1.1.val = c.1.val ∨ sv.1.1.val = c.1.val + 1) ∧
        (sv.1.2.val = c.2.val ∨ sv.1.2.val = c.2.val + 1) ∧
        (sv.2.1.val = c.1.val ∨ sv.2.1.val = c.1.val + 1) ∧
        (sv.2.2.val = c.2.val ∨ sv.2.2.val = c.2.val + 1) ∧
        |(sv.1.1.val : ℝ) - (sv.2.1.val : ℝ)| + |(sv.1.2.val : ℝ) - (sv.2.2.val : ℝ)| = 1 := by
      dsimp [sv]
      fin_cases q <;> simp [sqSideVerts]
    by_cases hu1 : u' = sv.1
    · subst hu1
      have hne12 : sv.1 ≠ sv.2 := hSide_ne c q
      simp only [↓reduceIte, psiHat]
      change max 0 (1 - L p) = β
      have hL0 : L T.1 = 1 := hL_cent.2 hsv_props.1 hsv_props.2.1
      have hL1 : L T.2.1 = 0 := by dsimp [T, crossDomTri2D]; rw [hL_gv sv.1]; norm_num
      have hL2 : L T.2.2 = 1 := by
        dsimp [T, crossDomTri2D]
        rw [hL_gv sv.2, abs_sub_comm (sv.2.1.val : ℝ), abs_sub_comm (sv.2.2.val : ℝ),
          hsv_props.2.2.2.2]
      rw [hL_aff, hL0, hL1, hL2, show 1 - (α * 1 + β * 0 + γ * 1) = β by linarith, max_eq_right hβ]
    · by_cases hu2 : u' = sv.2
      · subst hu2
        simp only [hu1, ↓reduceIte, psiHat]
        change max 0 (1 - L p) = γ
        have hL0 : L T.1 = 1 := hL_cent.2 hsv_props.2.2.1 hsv_props.2.2.2.1
        have hL1 : L T.2.1 = 1 := by
          dsimp [T, crossDomTri2D]; rw [hL_gv sv.1, hsv_props.2.2.2.2]
        have hL2 : L T.2.2 = 0 := by dsimp [T, crossDomTri2D]; rw [hL_gv sv.2]; norm_num
        rw [hL_aff, hL0, hL1, hL2, show 1 - (α * 1 + β * 1 + γ * 0) = γ by linarith, max_eq_right hγ]
      · simp only [hu1, hu2, ↓reduceIte, psiHat]
        change max 0 (1 - L p) = 0
        have hL0 : 1 ≤ L T.1 := hL_cent.1
        have hL1 : 1 ≤ L T.2.1 := hL_gv_ge1 sv.1 (Ne.symm hu1)
        have hL2 : 1 ≤ L T.2.2 := hL_gv_ge1 sv.2 (Ne.symm hu2)
        rw [hL_aff]
        exact max_eq_left (by nlinarith)

  
  have hNodup_idx : (allCrossTriIndices m).Nodup := by
    unfold allCrossTriIndices
    rw [List.nodup_flatMap]
    refine ⟨?_, (List.nodup_finRange (2 * m)).imp ?_⟩
    · intro ix _
      rw [List.nodup_flatMap]
      refine ⟨?_, (List.nodup_finRange (2 * m)).imp ?_⟩
      · intro iy _
        exact (List.nodup_finRange 4).map (fun q₁ q₂ h => by injection h with h1 h2)
      · intro iy₁ iy₂ hne τ h1 h2
        rcases List.mem_map.mp h1 with ⟨q₁, _, rfl⟩
        rcases List.mem_map.mp h2 with ⟨q₂, _, hEq⟩
        exact hne (congrArg (fun x => x.1.2) hEq).symm
    · intro ix₁ ix₂ hne τ h1 h2
      rcases List.mem_flatMap.mp h1 with ⟨iy₁, _, h1'⟩
      rcases List.mem_map.mp h1' with ⟨q₁, _, rfl⟩
      rcases List.mem_flatMap.mp h2 with ⟨iy₂, _, h2'⟩
      rcases List.mem_map.mp h2' with ⟨q₂, _, hEq⟩
      exact hne (congrArg (fun x => x.1.1) hEq).symm

  
  have hSqTri : IsSquareTri2 (crossedGridTris m) := by
    refine ⟨?_, ?_, ?_⟩
    · intro T hT
      rcases List.mem_map.mp hT with ⟨τ, _, rfl⟩
      exact hDet_pos τ
    · intro i j hij
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      have hi_idx : i.val < (allCrossTriIndices m).length := by
        simpa [crossedGridTris] using i.isLt
      have hj_idx : j.val < (allCrossTriIndices m).length := by
        simpa [crossedGridTris] using j.isLt
      let τ₁ := (allCrossTriIndices m)[i.val]'hi_idx
      let τ₂ := (allCrossTriIndices m)[j.val]'hj_idx
      have hτ_ne : τ₁ ≠ τ₂ := by
        intro hEq
        have hIdxEq : (⟨i.val, hi_idx⟩ : Fin (allCrossTriIndices m).length) = ⟨j.val, hj_idx⟩ :=
          (List.nodup_iff_injective_get.mp hNodup_idx) hEq
        exact hij (Fin.ext (Fin.mk.inj hIdxEq))
      have hp₁' : p ∈ interior (triHull2D (crossDomTri2D m τ₁)) := by
        change p ∈ interior (triHull2D ((crossedGridTris m)[i.val]'i.isLt)) at hp₁
        simpa only [crossedGridTris, List.getElem_map, τ₁] using hp₁
      have hp₂' : p ∈ triHull2D (crossDomTri2D m τ₂) := by
        change p ∈ interior (triHull2D ((crossedGridTris m)[j.val]'j.isLt)) at hp₂
        exact interior_subset (by simpa only [crossedGridTris, List.getElem_map, τ₂] using hp₂)
      let T₁ := crossDomTri2D m τ₁
      let p_hat : ℝ × ℝ := (1 / 3 : ℝ) • T₁.1 + (1 / 3 : ℝ) • T₁.2.1 + (1 / 3 : ℝ) • T₁.2.2
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp₁'
      let t : ℝ := ε / (2 * (‖p - p_hat‖ + 1))
      have ht_pos : 0 < t := div_pos hε (by positivity)
      have hp'_ball : p + t • (p - p_hat) ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hden : 0 < 2 * (‖p - p_hat‖ + 1) := by positivity
        have hnn : 0 ≤ ‖p - p_hat‖ := norm_nonneg (p - p_hat)
        calc t * ‖p - p_hat‖
            ≤ t * (‖p - p_hat‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht_pos)
          _ = ε / 2 := by dsimp [t]; field_simp [ne_of_gt hden]
          _ < ε := by linarith
      rcases (hTriHull_iff T₁ _).mp (interior_subset (hBall hp'_ball)) with
        ⟨α', β', γ', hα', hβ', hγ', hsum', hp'_eq⟩
      let α₁ : ℝ := (α' + t / 3) / (1 + t)
      let β₁ : ℝ := (β' + t / 3) / (1 + t)
      let γ₁ : ℝ := (γ' + t / 3) / (1 + t)
      have h1t_pos : 0 < 1 + t := by linarith
      have h1t_ne : 1 + t ≠ 0 := ne_of_gt h1t_pos
      have hα₁_pos : 0 < α₁ := div_pos (by linarith) h1t_pos
      have hβ₁_pos : 0 < β₁ := div_pos (by linarith) h1t_pos
      have hγ₁_pos : 0 < γ₁ := div_pos (by linarith) h1t_pos
      have hsum₁ : α₁ + β₁ + γ₁ = 1 := by
        dsimp [α₁, β₁, γ₁]; field_simp [h1t_ne]; linarith
      have hp_eq₁ : p = α₁ • T₁.1 + β₁ • T₁.2.1 + γ₁ • T₁.2.2 := by
        have hp1_1 : p.1 + t * (p.1 - p_hat.1) = α' * T₁.1.1 + β' * T₁.2.1.1 + γ' * T₁.2.2.1 :=
          congrArg Prod.fst hp'_eq
        have hp1_2 : p.2 + t * (p.2 - p_hat.2) = α' * T₁.1.2 + β' * T₁.2.1.2 + γ' * T₁.2.2.2 :=
          congrArg Prod.snd hp'_eq
        ext
        · change p.1 = α₁ * T₁.1.1 + β₁ * T₁.2.1.1 + γ₁ * T₁.2.2.1
          have hp_hat1 : p_hat.1 = (1 / 3 : ℝ) * T₁.1.1 + (1 / 3 : ℝ) * T₁.2.1.1 + (1 / 3 : ℝ) * T₁.2.2.1 := rfl
          rw [hp_hat1] at hp1_1
          dsimp only [α₁, β₁, γ₁]
          field_simp [h1t_ne]
          linarith
        · change p.2 = α₁ * T₁.1.2 + β₁ * T₁.2.1.2 + γ₁ * T₁.2.2.2
          have hp_hat2 : p_hat.2 = (1 / 3 : ℝ) * T₁.1.2 + (1 / 3 : ℝ) * T₁.2.1.2 + (1 / 3 : ℝ) * T₁.2.2.2 := rfl
          rw [hp_hat2] at hp1_2
          dsimp only [α₁, β₁, γ₁]
          field_simp [h1t_ne]
          linarith
      rcases (hTriHull_iff (crossDomTri2D m τ₂) p).mp hp₂' with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hp_eq₂⟩
      have hPhi₁ := hPhi_eval τ₁ α₁ β₁ γ₁ (le_of_lt hα₁_pos) (le_of_lt hβ₁_pos) (le_of_lt hγ₁_pos) hsum₁ τ₁.1
      have hPhi₂ := hPhi_eval τ₂ α₂ β₂ γ₂ hα₂ hβ₂ hγ₂ hsum₂ τ₁.1
      rw [← hp_eq₁] at hPhi₁
      rw [← hp_eq₂] at hPhi₂
      simp only [↓reduceIte] at hPhi₁
      have hc_eq : τ₁.1 = τ₂.1 := by
        by_contra hne
        simp only [hne, ↓reduceIte] at hPhi₂
        linarith
      have hPsi1_1 := hPsi_eval τ₁ α₁ β₁ γ₁ (le_of_lt hα₁_pos) (le_of_lt hβ₁_pos) (le_of_lt hγ₁_pos) hsum₁ (sqSideVerts m τ₁.1 τ₁.2).1
      have hPsi2_1 := hPsi_eval τ₂ α₂ β₂ γ₂ hα₂ hβ₂ hγ₂ hsum₂ (sqSideVerts m τ₁.1 τ₁.2).1
      rw [← hp_eq₁] at hPsi1_1
      rw [← hp_eq₂] at hPsi2_1
      simp only [↓reduceIte] at hPsi1_1
      have hsv1_in : (sqSideVerts m τ₁.1 τ₁.2).1 = (sqSideVerts m τ₂.1 τ₂.2).1 ∨
          (sqSideVerts m τ₁.1 τ₁.2).1 = (sqSideVerts m τ₂.1 τ₂.2).2 := by
        by_contra hnot
        rw [not_or] at hnot
        simp only [hnot.1, hnot.2, ↓reduceIte] at hPsi2_1
        linarith
      have hPsi1_2 := hPsi_eval τ₁ α₁ β₁ γ₁ (le_of_lt hα₁_pos) (le_of_lt hβ₁_pos) (le_of_lt hγ₁_pos) hsum₁ (sqSideVerts m τ₁.1 τ₁.2).2
      have hPsi2_2 := hPsi_eval τ₂ α₂ β₂ γ₂ hα₂ hβ₂ hγ₂ hsum₂ (sqSideVerts m τ₁.1 τ₁.2).2
      rw [← hp_eq₁] at hPsi1_2
      rw [← hp_eq₂] at hPsi2_2
      simp only [ne_comm.mp (hSide_ne τ₁.1 τ₁.2), ↓reduceIte] at hPsi1_2
      have hsv2_in : (sqSideVerts m τ₁.1 τ₁.2).2 = (sqSideVerts m τ₂.1 τ₂.2).1 ∨
          (sqSideVerts m τ₁.1 τ₁.2).2 = (sqSideVerts m τ₂.1 τ₂.2).2 := by
        by_contra hnot
        rw [not_or] at hnot
        simp only [hnot.1, hnot.2, ↓reduceIte] at hPsi2_2
        linarith
      rcases τ₁ with ⟨c₁, q₁⟩
      rcases τ₂ with ⟨c₂, q₂⟩
      dsimp only at hc_eq hsv1_in hsv2_in
      subst hc_eq
      have hq_eq : q₁ = q₂ := by
        fin_cases q₁ <;> fin_cases q₂
        all_goals first | rfl | (
          exfalso
          rcases hsv1_in with h1 | h1 <;> rcases hsv2_in with h2 | h2 <;>
          · have hx1 := congrArg (fun u : GridVert m => u.1.val) h1
            have hy1 := congrArg (fun u : GridVert m => u.2.val) h1
            have hx2 := congrArg (fun u : GridVert m => u.1.val) h2
            have hy2 := congrArg (fun u : GridVert m => u.2.val) h2
            simp [sqSideVerts] at hx1 hy1 hx2 hy2)
      exact hτ_ne (Prod.ext rfl hq_eq)
    · ext p
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hp
        let ux : ℝ := (m : ℝ) * (p.1 + 1)
        let uy : ℝ := (m : ℝ) * (p.2 + 1)
        let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
        let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
        have hix : ix < 2 * m := by omega
        have hiy : iy < 2 * m := by omega
        let c : Fin (2 * m) × Fin (2 * m) := (⟨ix, hix⟩, ⟨iy, hiy⟩)
        let pc := sqCenterNom2D m c
        let u : ℝ := (p.1 - pc.1) * (2 * (m : ℝ))
        let v : ℝ := (p.2 - pc.2) * (2 * (m : ℝ))
        have hu : |u| ≤ 1 := hFloorClamp p.1 hp.1
        have hv : |v| ≤ 1 := hFloorClamp p.2 hp.2
        let q : Fin 4 :=
          if |v| ≤ |u| then (if 0 ≤ u then ⟨1, by decide⟩ else ⟨3, by decide⟩)
          else (if 0 ≤ v then ⟨2, by decide⟩ else ⟨0, by decide⟩)
        obtain ⟨hα, hβ, hγ, hsum, hp_eq⟩ := hSectorBary c p hu hv
        have hmem_idx : (c, q) ∈ allCrossTriIndices m := by
          unfold allCrossTriIndices
          rw [List.mem_flatMap]
          refine ⟨c.1, List.mem_finRange _, ?_⟩
          rw [List.mem_flatMap]
          refine ⟨c.2, List.mem_finRange _, ?_⟩
          exact List.mem_map.mpr ⟨q, List.mem_finRange _, rfl⟩
        exact ⟨crossDomTri2D m (c, q), List.mem_map.mpr ⟨(c, q), hmem_idx, rfl⟩,
          (hTriHull_iff _ p).mpr ⟨_, _, _, hα, hβ, hγ, hsum, hp_eq⟩⟩
      · rintro ⟨T, hT, hp⟩
        rcases List.mem_map.mp hT with ⟨τ, _, rfl⟩
        exact hTriHull_sub_sq τ hp

  have hSqCov : ∀ p ∈ closedSquare2 1, ∃ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        p = α • (crossDomTri2D m τ).1 + β • (crossDomTri2D m τ).2.1 + γ • (crossDomTri2D m τ).2.2 := by
    intro p hp
    have hp' : p ∈ {q : ℝ × ℝ | ∃ T ∈ crossedGridTris m, q ∈ triHull2D T} := hSqTri.2.2 ▸ hp
    rcases hp' with ⟨T, hT, hpT⟩
    rcases List.mem_map.mp hT with ⟨τ, _, rfl⟩
    rcases (hTriHull_iff (crossDomTri2D m τ) p).mp hpT with ⟨α, β, γ, hα, hβ, hγ, hsum, hp_eq⟩
    exact ⟨τ, α, β, γ, hα, hβ, hγ, hsum, hp_eq⟩

  
  have hMemConv_of_pos : ∀ (A B C : ℝ × ℝ) (S : Set (ℝ × ℝ)) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      (0 < α → A ∈ S) → (0 < β → B ∈ S) → (0 < γ → C ∈ S) →
      α • A + β • B + γ • C ∈ convexHull ℝ S := by
    intro A B C S α β γ hα hβ hγ hsum hA hB hC
    have hConv := convex_convexHull ℝ S
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp only [zero_smul, zero_add] at hsum ⊢
      rcases eq_or_lt_of_le hβ with rfl | hβ_pos
      · have hγ1 : γ = 1 := by linarith
        subst hγ1; simp only [zero_smul, zero_add, one_smul]
        exact subset_convexHull ℝ S (hC one_pos)
      · rcases eq_or_lt_of_le hγ with rfl | hγ_pos
        · have hβ1 : β = 1 := by linarith
          subst hβ1; simp only [zero_smul, add_zero, one_smul]
          exact subset_convexHull ℝ S (hB one_pos)
        · exact hConv (subset_convexHull ℝ S (hB hβ_pos))
            (subset_convexHull ℝ S (hC hγ_pos)) hβ hγ hsum
    · rcases eq_or_lt_of_le (add_nonneg hβ hγ) with hbg0 | hbg_pos
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        subst hβ0; subst hγ0; subst hα1
        simpa using subset_convexHull ℝ S (hA one_pos)
      · have hbg_pos' : 0 < β + γ := hbg_pos
        have hbg_ne : β + γ ≠ 0 := ne_of_gt hbg_pos'
        have hq : (β / (β + γ)) • B + (γ / (β + γ)) • C ∈ convexHull ℝ S := by
          rcases eq_or_lt_of_le hβ with rfl | hβ_pos
          · have hγ_pos : 0 < γ := by linarith
            rw [zero_div, zero_smul, zero_add, zero_add, div_self (ne_of_gt hγ_pos), one_smul]
            exact subset_convexHull ℝ S (hC hγ_pos)
          · rcases eq_or_lt_of_le hγ with rfl | hγ_pos
            · rw [add_zero, div_self (ne_of_gt hβ_pos), one_smul, zero_div, zero_smul, add_zero]
              exact subset_convexHull ℝ S (hB hβ_pos)
            · exact hConv (subset_convexHull ℝ S (hB hβ_pos))
                (subset_convexHull ℝ S (hC hγ_pos))
                (div_nonneg hβ (le_of_lt hbg_pos')) (div_nonneg hγ (le_of_lt hbg_pos'))
                (by field_simp [hbg_ne])
        have hp_eq : α • A + β • B + γ • C =
            α • A + (β + γ) • ((β / (β + γ)) • B + (γ / (β + γ)) • C) := by
          ext <;> simp [smul_eq_mul] <;> field_simp [hbg_ne] <;> ring
        rw [hp_eq]
        exact hConv (subset_convexHull ℝ S (hA hα_pos)) hq hα (le_of_lt hbg_pos') (by linarith)

  have hConf : ∀ τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      let T₁ := crossDomTri2D m τ₁
      let T₂ := crossDomTri2D m τ₂
      triHull2D T₁ ∩ triHull2D T₂ =
        convexHull ℝ (({T₁.1, T₁.2.1, T₁.2.2} : Set (ℝ × ℝ)) ∩ {T₂.1, T₂.2.1, T₂.2.2}) := by
    intro τ₁ τ₂
    dsimp only
    set T₁ := crossDomTri2D m τ₁
    set T₂ := crossDomTri2D m τ₂
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right))
    rintro p ⟨hp₁, hp₂⟩
    rcases (hTriHull_iff T₁ p).mp hp₁ with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hp_eq₁⟩
    rcases (hTriHull_iff T₂ p).mp hp₂ with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hp_eq₂⟩
    rw [hp_eq₁]
    refine hMemConv_of_pos T₁.1 T₁.2.1 T₁.2.2 _ α₁ β₁ γ₁ hα₁ hβ₁ hγ₁ hsum₁ ?_ ?_ ?_
    · intro hpos
      refine ⟨by simp, ?_⟩
      have h1 := hPhi_eval τ₁ α₁ β₁ γ₁ hα₁ hβ₁ hγ₁ hsum₁ τ₁.1
      have h2 := hPhi_eval τ₂ α₂ β₂ γ₂ hα₂ hβ₂ hγ₂ hsum₂ τ₁.1
      rw [← hp_eq₁] at h1; rw [← hp_eq₂] at h2
      simp only [↓reduceIte] at h1
      have hc : τ₁.1 = τ₂.1 := by
        by_contra hne; simp only [hne, ↓reduceIte] at h2; linarith
      simp [T₁, T₂, crossDomTri2D, hc]
    · intro hpos
      refine ⟨by simp, ?_⟩
      have h1 := hPsi_eval τ₁ α₁ β₁ γ₁ hα₁ hβ₁ hγ₁ hsum₁ (sqSideVerts m τ₁.1 τ₁.2).1
      have h2 := hPsi_eval τ₂ α₂ β₂ γ₂ hα₂ hβ₂ hγ₂ hsum₂ (sqSideVerts m τ₁.1 τ₁.2).1
      rw [← hp_eq₁] at h1; rw [← hp_eq₂] at h2
      simp only [↓reduceIte] at h1
      by_cases heq1 : (sqSideVerts m τ₁.1 τ₁.2).1 = (sqSideVerts m τ₂.1 τ₂.2).1
      · simp [T₁, T₂, crossDomTri2D, heq1]
      · by_cases heq2 : (sqSideVerts m τ₁.1 τ₁.2).1 = (sqSideVerts m τ₂.1 τ₂.2).2
        · simp [T₁, T₂, crossDomTri2D, heq2]
        · simp only [heq1, heq2, ↓reduceIte] at h2; linarith
    · intro hpos
      refine ⟨by simp, ?_⟩
      have h1 := hPsi_eval τ₁ α₁ β₁ γ₁ hα₁ hβ₁ hγ₁ hsum₁ (sqSideVerts m τ₁.1 τ₁.2).2
      have h2 := hPsi_eval τ₂ α₂ β₂ γ₂ hα₂ hβ₂ hγ₂ hsum₂ (sqSideVerts m τ₁.1 τ₁.2).2
      rw [← hp_eq₁] at h1; rw [← hp_eq₂] at h2
      simp only [ne_comm.mp (hSide_ne τ₁.1 τ₁.2), ↓reduceIte] at h1
      by_cases heq1 : (sqSideVerts m τ₁.1 τ₁.2).2 = (sqSideVerts m τ₂.1 τ₂.2).1
      · simp [T₁, T₂, crossDomTri2D, heq1]
      · by_cases heq2 : (sqSideVerts m τ₁.1 τ₁.2).2 = (sqSideVerts m τ₂.1 τ₂.2).2
        · simp [T₁, T₂, crossDomTri2D, heq2]
        · simp only [heq1, heq2, ↓reduceIte] at h2; linarith

  
  let Ψ_hat : R3 → R3 := fun x =>
    (∑ c' : Fin (2 * m) × Fin (2 * m), phiHat c' (x 0, x 1) • cv c') +
    (∑ u' : GridVert m, psiHat u' (x 0, x 1) • gv u') +
    BraidClosure.mkR3 0 0 (ε_bic * x 2)

  have hΨhat_bary : ∀ (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      let T := crossDomTri2D m τ
      let Δ := crossLiftTri3D m gv cv τ
      ∀ x : R3, (x 0, x 1) = α • T.1 + β • T.2.1 + γ • T.2.2 →
        Ψ_hat x = α • Δ.1 + β • Δ.2.1 + γ • Δ.2.2 + BraidClosure.mkR3 0 0 (ε_bic * x 2) := by
    intro τ α β γ hα hβ hγ hsum T Δ x hx_xy
    dsimp only [Ψ_hat]
    have hsum_c : (∑ c' : Fin (2 * m) × Fin (2 * m), phiHat c' (x 0, x 1) • cv c') = α • Δ.1 := by
      rw [Finset.sum_eq_single τ.1]
      · rw [hx_xy, hPhi_eval τ α β γ hα hβ hγ hsum τ.1]; simp; rfl
      · intro c' _ hc'
        rw [hx_xy, hPhi_eval τ α β γ hα hβ hγ hsum c']; simp [hc']
      · intro hnot; exact absurd (Finset.mem_univ τ.1) hnot
    have hsum_u : (∑ u' : GridVert m, psiHat u' (x 0, x 1) • gv u') = β • Δ.2.1 + γ • Δ.2.2 := by
      let sv := sqSideVerts m τ.1 τ.2
      have hne : sv.1 ≠ sv.2 := hSide_ne τ.1 τ.2
      have hsub : ({sv.1, sv.2} : Finset (GridVert m)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne, hx_xy, hPsi_eval τ α β γ hα hβ hγ hsum sv.1,
          hPsi_eval τ α β γ hα hβ hγ hsum sv.2]
        dsimp only [sv] at hne ⊢
        simp [hne.symm]
        rfl
      · intro u' _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hx_xy, hPsi_eval τ α β γ hα hβ hγ hsum u']
        dsimp only [sv] at hnot
        simp [hnot.1, hnot.2]
    rw [hsum_c, hsum_u]
    abel

  have hΨ_eq_hat : ∀ x : R3, (x 0, x 1) ∈ closedSquare2 1 → Ψ x = Ψ_hat x := by
    intro x hx
    dsimp only [Ψ]
    unfold crossedGridBicollar
    simp only [hm1, ↓reduceDIte]
    let ux : ℝ := (m : ℝ) * (x 0 + 1)
    let uy : ℝ := (m : ℝ) * (x 1 + 1)
    let ix : ℕ := min (2 * m - 1) (Int.floor ux).toNat
    let iy : ℕ := min (2 * m - 1) (Int.floor uy).toNat
    have hix : ix < 2 * m := by omega
    have hiy : iy < 2 * m := by omega
    let c : Fin (2 * m) × Fin (2 * m) := (⟨ix, hix⟩, ⟨iy, hiy⟩)
    let pc := sqCenterNom2D m c
    let u : ℝ := (x 0 - pc.1) * (2 * (m : ℝ))
    let v : ℝ := (x 1 - pc.2) * (2 * (m : ℝ))
    have hu : |u| ≤ 1 := hFloorClamp (x 0) hx.1
    have hv : |v| ≤ 1 := hFloorClamp (x 1) hx.2
    let q : Fin 4 :=
      if |v| ≤ |u| then (if 0 ≤ u then ⟨1, by decide⟩ else ⟨3, by decide⟩)
      else (if 0 ≤ v then ⟨2, by decide⟩ else ⟨0, by decide⟩)
    obtain ⟨hα, hβ, hγ, hsum, hp_eq⟩ := hSectorBary c (x 0, x 1) hu hv
    exact (hΨhat_bary (c, q) _ _ _ hα hβ hγ hsum x hp_eq).symm

  have hBary : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      let T := crossDomTri2D m τ
      let Δ := crossLiftTri3D m gv cv τ
      ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 → ∀ z : ℝ,
        Ψ (mkCubePt (α • T.1 + β • T.2.1 + γ • T.2.2) z) =
          α • Δ.1 + β • Δ.2.1 + γ • Δ.2.2 + BraidClosure.mkR3 0 0 (ε_bic * z) := by
    intro τ T Δ α β γ hα hβ hγ hsum z
    let p := α • T.1 + β • T.2.1 + γ • T.2.2
    have hp_sq : p ∈ closedSquare2 1 :=
      hTriHull_sub_sq τ ((hTriHull_iff T p).mpr ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩)
    have hmk_xy : ((mkCubePt p z) 0, (mkCubePt p z) 1) = p := rfl
    have hmk_z : (mkCubePt p z) 2 = z := rfl
    rw [hΨ_eq_hat (mkCubePt p z) (hmk_xy ▸ hp_sq),
      hΨhat_bary τ α β γ hα hβ hγ hsum (mkCubePt p z) hmk_xy, hmk_z]

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_phi : ∀ c' : Fin (2 * m) × Fin (2 * m), Continuous (fun x : R3 => phiHat c' (x 0, x 1)) := by
    intro c'
    dsimp only [phiHat]
    exact continuous_const.max (continuous_const.sub (continuous_const.mul
      (((hCont_coord 0).sub continuous_const).abs.max ((hCont_coord 1).sub continuous_const).abs)))
  have hCont_psi : ∀ u' : GridVert m, Continuous (fun x : R3 => psiHat u' (x 0, x 1)) := by
    intro u'
    dsimp only [psiHat]
    exact continuous_const.max (continuous_const.sub (continuous_const.mul
      (((hCont_coord 0).sub continuous_const).abs.add ((hCont_coord 1).sub continuous_const).abs)))
  have hCont_mkZ : Continuous (fun x : R3 => BraidClosure.mkR3 0 0 (ε_bic * x 2)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul (hCont_coord 2)
  have hCont_hat : Continuous Ψ_hat := by
    dsimp only [Ψ_hat]
    exact ((continuous_finsetSum Finset.univ fun c' _ => (hCont_phi c').smul continuous_const).add
      (continuous_finsetSum Finset.univ fun u' _ => (hCont_psi u').smul continuous_const)).add hCont_mkZ
  have hContΨ : ContinuousOn Ψ (closedCube3 1) := by
    refine hCont_hat.continuousOn.congr ?_
    intro x hx
    exact hΨ_eq_hat x ⟨hx 0, hx 1⟩

  
  have hCentBounds : ∀ c : Fin (2 * m) × Fin (2 * m),
      |(sqCenterNom2D m c).1| < 1 ∧ |(sqCenterNom2D m c).2| < 1 ∧
      |cv c 0| < 1 ∧ |cv c 1| < 1 ∧ |cv c 2| < ρ_gp := by
    intro c
    have hc1_lo : (0 : ℝ) ≤ (c.1.val : ℝ) := Nat.cast_nonneg _
    have hc1_hi : (c.1.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast c.1.isLt
    have hc2_lo : (0 : ℝ) ≤ (c.2.val : ℝ) := Nat.cast_nonneg _
    have hc2_hi : (c.2.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast c.2.isLt
    have hnom1 : (m : ℝ) * |(sqCenterNom2D m c).1| ≤ (m : ℝ) - 1 / 2 := by
      have hmul : (m : ℝ) * |(sqCenterNom2D m c).1| = |(m : ℝ) * (sqCenterNom2D m c).1| := by
        rw [abs_mul, abs_of_pos hm_pos]
      have hexp : (m : ℝ) * (sqCenterNom2D m c).1 = -(m : ℝ) + (c.1.val : ℝ) + 1 / 2 := by
        dsimp [sqCenterNom2D]; field_simp [hm_ne]; ring
      rw [hmul, hexp]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hnom2 : (m : ℝ) * |(sqCenterNom2D m c).2| ≤ (m : ℝ) - 1 / 2 := by
      have hmul : (m : ℝ) * |(sqCenterNom2D m c).2| = |(m : ℝ) * (sqCenterNom2D m c).2| := by
        rw [abs_mul, abs_of_pos hm_pos]
      have hexp : (m : ℝ) * (sqCenterNom2D m c).2 = -(m : ℝ) + (c.2.val : ℝ) + 1 / 2 := by
        dsimp [sqCenterNom2D]; field_simp [hm_ne]; ring
      rw [hmul, hexp]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hp0 : |cv c 0 - (sqCenterNom2D m c).1| < ρ_gp := hPert.2 c 0
    have hp1 : |cv c 1 - (sqCenterNom2D m c).2| < ρ_gp := hPert.2 c 1
    have hp2 : |cv c 2| < ρ_gp := by
      simpa [mkCubePt, BraidClosure.mkR3] using hPert.2 c 2
    have htri0 : |cv c 0| ≤ |(sqCenterNom2D m c).1| + |cv c 0 - (sqCenterNom2D m c).1| := by
      simpa using abs_add_le (sqCenterNom2D m c).1 (cv c 0 - (sqCenterNom2D m c).1)
    have htri1 : |cv c 1| ≤ |(sqCenterNom2D m c).2| + |cv c 1 - (sqCenterNom2D m c).2| := by
      simpa using abs_add_le (sqCenterNom2D m c).2 (cv c 1 - (sqCenterNom2D m c).2)
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, hp2⟩

  have hGridBounds : ∀ u : GridVert m,
      |(gridVertNom2D m u).1| ≤ 1 ∧ |(gridVertNom2D m u).2| ≤ 1 ∧
      |gv u 0| ≤ 1 ∧ |gv u 1| ≤ 1 ∧ |gv u 2| < ρ_gp ∧
      (gv u 0 = 1 ↔ (gridVertNom2D m u).1 = 1) ∧
      (gv u 0 = -1 ↔ (gridVertNom2D m u).1 = -1) ∧
      (gv u 1 = 1 ↔ (gridVertNom2D m u).2 = 1) ∧
      (gv u 1 = -1 ↔ (gridVertNom2D m u).2 = -1) := by
    intro u
    obtain ⟨hpu, hu1_0, hu1_2m, hu2_0, hu2_2m⟩ := hPert.1 u
    have hp2 : |gv u 2| < ρ_gp := by simpa [mkCubePt, BraidClosure.mkR3] using hpu 2
    have hCoordX : |(gridVertNom2D m u).1| ≤ 1 ∧ |gv u 0| ≤ 1 ∧
        (gv u 0 = 1 ↔ (gridVertNom2D m u).1 = 1) ∧
        (gv u 0 = -1 ↔ (gridVertNom2D m u).1 = -1) := by
      by_cases h0 : u.1.val = 0
      · have hnom : (gridVertNom2D m u).1 = -1 := by simp [gridVertNom2D, h0]
        have hgv : gv u 0 = -1 := hu1_0 h0
        rw [hnom, hgv]; norm_num
      · by_cases h2m : u.1.val = 2 * m
        · have hnom : (gridVertNom2D m u).1 = 1 := by
            dsimp [gridVertNom2D]; rw [h2m]; push_cast; field_simp [hm_ne]; norm_num
          have hgv : gv u 0 = 1 := hu1_2m h2m
          rw [hnom, hgv]; norm_num
        · have hlo : 1 ≤ u.1.val := by omega
          have hhi : u.1.val + 1 ≤ 2 * m := by have := u.1.isLt; omega
          have hlo_r : (1 : ℝ) ≤ (u.1.val : ℝ) := by exact_mod_cast hlo
          have hhi_r : (u.1.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast hhi
          have hnom_le : (m : ℝ) * |(gridVertNom2D m u).1| ≤ (m : ℝ) - 1 := by
            have hmul : (m : ℝ) * |(gridVertNom2D m u).1| = |(m : ℝ) * (gridVertNom2D m u).1| := by
              rw [abs_mul, abs_of_pos hm_pos]
            have hexp : (m : ℝ) * (gridVertNom2D m u).1 = -(m : ℝ) + (u.1.val : ℝ) := by
              dsimp [gridVertNom2D]; field_simp [hm_ne]
            rw [hmul, hexp]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hnom_lt : |(gridVertNom2D m u).1| < 1 := by nlinarith
          have hp0 : |gv u 0 - (gridVertNom2D m u).1| < ρ_gp := hpu 0
          have htri : |gv u 0| ≤ |(gridVertNom2D m u).1| + |gv u 0 - (gridVertNom2D m u).1| := by
            simpa using abs_add_le (gridVertNom2D m u).1 (gv u 0 - (gridVertNom2D m u).1)
          have hgv_lt : |gv u 0| < 1 := by nlinarith
          rcases abs_lt.mp hnom_lt with ⟨hn1, hn2⟩
          rcases abs_lt.mp hgv_lt with ⟨hg1, hg2⟩
          exact ⟨le_of_lt hnom_lt, le_of_lt hgv_lt,
            ⟨fun h => by linarith, fun h => by linarith⟩,
            ⟨fun h => by linarith, fun h => by linarith⟩⟩
    have hCoordY : |(gridVertNom2D m u).2| ≤ 1 ∧ |gv u 1| ≤ 1 ∧
        (gv u 1 = 1 ↔ (gridVertNom2D m u).2 = 1) ∧
        (gv u 1 = -1 ↔ (gridVertNom2D m u).2 = -1) := by
      by_cases h0 : u.2.val = 0
      · have hnom : (gridVertNom2D m u).2 = -1 := by simp [gridVertNom2D, h0]
        have hgv : gv u 1 = -1 := hu2_0 h0
        rw [hnom, hgv]; norm_num
      · by_cases h2m : u.2.val = 2 * m
        · have hnom : (gridVertNom2D m u).2 = 1 := by
            dsimp [gridVertNom2D]; rw [h2m]; push_cast; field_simp [hm_ne]; norm_num
          have hgv : gv u 1 = 1 := hu2_2m h2m
          rw [hnom, hgv]; norm_num
        · have hlo : 1 ≤ u.2.val := by omega
          have hhi : u.2.val + 1 ≤ 2 * m := by have := u.2.isLt; omega
          have hlo_r : (1 : ℝ) ≤ (u.2.val : ℝ) := by exact_mod_cast hlo
          have hhi_r : (u.2.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast hhi
          have hnom_le : (m : ℝ) * |(gridVertNom2D m u).2| ≤ (m : ℝ) - 1 := by
            have hmul : (m : ℝ) * |(gridVertNom2D m u).2| = |(m : ℝ) * (gridVertNom2D m u).2| := by
              rw [abs_mul, abs_of_pos hm_pos]
            have hexp : (m : ℝ) * (gridVertNom2D m u).2 = -(m : ℝ) + (u.2.val : ℝ) := by
              dsimp [gridVertNom2D]; field_simp [hm_ne]
            rw [hmul, hexp]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hnom_lt : |(gridVertNom2D m u).2| < 1 := by nlinarith
          have hp1 : |gv u 1 - (gridVertNom2D m u).2| < ρ_gp := hpu 1
          have htri : |gv u 1| ≤ |(gridVertNom2D m u).2| + |gv u 1 - (gridVertNom2D m u).2| := by
            simpa using abs_add_le (gridVertNom2D m u).2 (gv u 1 - (gridVertNom2D m u).2)
          have hgv_lt : |gv u 1| < 1 := by nlinarith
          rcases abs_lt.mp hnom_lt with ⟨hn1, hn2⟩
          rcases abs_lt.mp hgv_lt with ⟨hg1, hg2⟩
          exact ⟨le_of_lt hnom_lt, le_of_lt hgv_lt,
            ⟨fun h => by linarith, fun h => by linarith⟩,
            ⟨fun h => by linarith, fun h => by linarith⟩⟩
    exact ⟨hCoordX.1, hCoordY.1, hCoordX.2.1, hCoordY.2.1, hp2,
      hCoordX.2.2.1, hCoordX.2.2.2, hCoordY.2.2.1, hCoordY.2.2.2⟩

  have hConvEqOne_iff : ∀ (a₀ a₁ a₂ b₀ b₁ b₂ α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      a₀ < 1 → a₁ ≤ 1 → a₂ ≤ 1 →
      b₀ < 1 → b₁ ≤ 1 → b₂ ≤ 1 →
      (a₁ = 1 ↔ b₁ = 1) → (a₂ = 1 ↔ b₂ = 1) →
      (α * a₀ + β * a₁ + γ * a₂ = 1 ↔ α * b₀ + β * b₁ + γ * b₂ = 1) := by
    intro a₀ a₁ a₂ b₀ b₁ b₂ α β γ hα hβ hγ hsum ha₀ ha₁ ha₂ hb₀ hb₁ hb₂ h1 h2
    have hChar : ∀ (x₀ x₁ x₂ : ℝ), x₀ < 1 → x₁ ≤ 1 → x₂ ≤ 1 →
        (α * x₀ + β * x₁ + γ * x₂ = 1 ↔ (α = 0 ∧ (β = 0 ∨ x₁ = 1) ∧ (γ = 0 ∨ x₂ = 1))) := by
      intro x₀ x₁ x₂ hx₀ hx₁ hx₂
      constructor
      · intro heq
        have hdiff : α * (1 - x₀) + β * (1 - x₁) + γ * (1 - x₂) = 0 := by linarith
        have hα0 : α = 0 := by nlinarith
        have hβ0 : β * (1 - x₁) = 0 := by nlinarith
        have hγ0 : γ * (1 - x₂) = 0 := by nlinarith
        refine ⟨hα0, ?_, ?_⟩
        · rcases mul_eq_zero.mp hβ0 with hb | hx; exact Or.inl hb; exact Or.inr (by linarith)
        · rcases mul_eq_zero.mp hγ0 with hg | hx; exact Or.inl hg; exact Or.inr (by linarith)
      · rintro ⟨rfl, hβx, hγx⟩
        have hb' : β * x₁ = β := by rcases hβx with rfl | rfl <;> ring
        have hg' : γ * x₂ = γ := by rcases hγx with rfl | rfl <;> ring
        linarith
    rw [hChar a₀ a₁ a₂ ha₀ ha₁ ha₂, hChar b₀ b₁ b₂ hb₀ hb₁ hb₂, h1, h2]

  
  have hMaps_and_Side :
      Set.MapsTo Ψ (closedCube3 1) {y : R3 | y ∈ closedCube3 1 ∧ |y 2| ≤ 1 / 2} ∧
      (∀ x ∈ closedCube3 1,
        (x 0 = 1 → Ψ x 0 = 1) ∧ (x 0 = -1 → Ψ x 0 = -1) ∧
        (x 1 = 1 → Ψ x 1 = 1) ∧ (x 1 = -1 → Ψ x 1 = -1) ∧
        (max (|Ψ x 0|) (|Ψ x 1|) = 1 ↔ max (|x 0|) (|x 1|) = 1)) := by
    have hPerX : ∀ x ∈ closedCube3 1,
        (|Ψ x 0| ≤ 1 ∧ |Ψ x 1| ≤ 1 ∧ |Ψ x 2| ≤ 1 / 2) ∧
        (Ψ x 0 = 1 ↔ x 0 = 1) ∧ (Ψ x 0 = -1 ↔ x 0 = -1) ∧
        (Ψ x 1 = 1 ↔ x 1 = 1) ∧ (Ψ x 1 = -1 ↔ x 1 = -1) := by
      intro x hx
      obtain ⟨⟨c, q⟩, α, β, γ, hα, hβ, hγ, hsum, hp_eq⟩ := hSqCov (x 0, x 1) ⟨hx 0, hx 1⟩
      let sv := sqSideVerts m c q
      have hΨ_eq : Ψ x = α • cv c + β • gv sv.1 + γ • gv sv.2 + BraidClosure.mkR3 0 0 (ε_bic * x 2) := by
        have hx' : x = mkCubePt (α • (crossDomTri2D m (c, q)).1 +
            β • (crossDomTri2D m (c, q)).2.1 + γ • (crossDomTri2D m (c, q)).2.2) (x 2) := by
          rw [← hp_eq, hmk_self]
        rw [hx']
        exact hBary (c, q) α β γ hα hβ hγ hsum (x 2)
      have hΨ0 : Ψ x 0 = α * cv c 0 + β * gv sv.1 0 + γ * gv sv.2 0 := by
        rw [hΨ_eq]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3]
      have hΨ1 : Ψ x 1 = α * cv c 1 + β * gv sv.1 1 + γ * gv sv.2 1 := by
        rw [hΨ_eq]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3]
      have hΨ2 : Ψ x 2 = α * cv c 2 + β * gv sv.1 2 + γ * gv sv.2 2 + ε_bic * x 2 := by
        rw [hΨ_eq]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3]
      have hx0_eq : x 0 = α * (sqCenterNom2D m c).1 + β * (gridVertNom2D m sv.1).1 +
          γ * (gridVertNom2D m sv.2).1 := by
        simpa [crossDomTri2D, sv] using congrArg Prod.fst hp_eq
      have hx1_eq : x 1 = α * (sqCenterNom2D m c).2 + β * (gridVertNom2D m sv.1).2 +
          γ * (gridVertNom2D m sv.2).2 := by
        simpa [crossDomTri2D, sv] using congrArg Prod.snd hp_eq
      obtain ⟨hcn1, hcn2, hcv0, hcv1, hcv2⟩ := hCentBounds c
      obtain ⟨hgn1_1, hgn2_1, hgv0_1, hgv1_1, hgv2_1, heq1_p1, heq1_m1, heq1_p2, heq1_m2⟩ := hGridBounds sv.1
      obtain ⟨hgn1_2, hgn2_2, hgv0_2, hgv1_2, hgv2_2, heq2_p1, heq2_m1, heq2_p2, heq2_m2⟩ := hGridBounds sv.2
      have hBnd0 : |Ψ x 0| ≤ 1 := by
        rw [hΨ0]
        rcases abs_lt.mp hcv0 with ⟨c_lo, c_hi⟩
        rcases abs_le.mp hgv0_1 with ⟨g1_lo, g1_hi⟩
        rcases abs_le.mp hgv0_2 with ⟨g2_lo, g2_hi⟩
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hBnd1 : |Ψ x 1| ≤ 1 := by
        rw [hΨ1]
        rcases abs_lt.mp hcv1 with ⟨c_lo, c_hi⟩
        rcases abs_le.mp hgv1_1 with ⟨g1_lo, g1_hi⟩
        rcases abs_le.mp hgv1_2 with ⟨g2_lo, g2_hi⟩
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hBnd2 : |Ψ x 2| ≤ 1 / 2 := by
        rw [hΨ2]
        rcases abs_lt.mp hcv2 with ⟨c_lo, c_hi⟩
        rcases abs_lt.mp hgv2_1 with ⟨g1_lo, g1_hi⟩
        rcases abs_lt.mp hgv2_2 with ⟨g2_lo, g2_hi⟩
        rcases abs_le.mp (hx 2) with ⟨z_lo, z_hi⟩
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hIff0_p : Ψ x 0 = 1 ↔ x 0 = 1 := by
        rw [hΨ0, hx0_eq]
        exact hConvEqOne_iff _ _ _ _ _ _ α β γ hα hβ hγ hsum
          (abs_lt.mp hcv0).2 (abs_le.mp hgv0_1).2 (abs_le.mp hgv0_2).2
          (abs_lt.mp hcn1).2 (abs_le.mp hgn1_1).2 (abs_le.mp hgn1_2).2
          heq1_p1 heq2_p1
      have hIff0_m : Ψ x 0 = -1 ↔ x 0 = -1 := by
        have hneg : ∀ u : ℝ, (u = -1 ↔ -u = 1) := fun u => ⟨fun h => by linarith, fun h => by linarith⟩
        rw [hneg (Ψ x 0), hneg (x 0), hΨ0, hx0_eq]
        rw [show -(α * cv c 0 + β * gv sv.1 0 + γ * gv sv.2 0) =
            α * (-cv c 0) + β * (-gv sv.1 0) + γ * (-gv sv.2 0) by ring,
          show -(α * (sqCenterNom2D m c).1 + β * (gridVertNom2D m sv.1).1 + γ * (gridVertNom2D m sv.2).1) =
            α * (-(sqCenterNom2D m c).1) + β * (-(gridVertNom2D m sv.1).1) + γ * (-(gridVertNom2D m sv.2).1) by ring]
        exact hConvEqOne_iff _ _ _ _ _ _ α β γ hα hβ hγ hsum
          (by linarith [(abs_lt.mp hcv0).1]) (by linarith [(abs_le.mp hgv0_1).1]) (by linarith [(abs_le.mp hgv0_2).1])
          (by linarith [(abs_lt.mp hcn1).1]) (by linarith [(abs_le.mp hgn1_1).1]) (by linarith [(abs_le.mp hgn1_2).1])
          ⟨fun h => by linarith [heq1_m1.mp (by linarith)], fun h => by linarith [heq1_m1.mpr (by linarith)]⟩
          ⟨fun h => by linarith [heq2_m1.mp (by linarith)], fun h => by linarith [heq2_m1.mpr (by linarith)]⟩
      have hIff1_p : Ψ x 1 = 1 ↔ x 1 = 1 := by
        rw [hΨ1, hx1_eq]
        exact hConvEqOne_iff _ _ _ _ _ _ α β γ hα hβ hγ hsum
          (abs_lt.mp hcv1).2 (abs_le.mp hgv1_1).2 (abs_le.mp hgv1_2).2
          (abs_lt.mp hcn2).2 (abs_le.mp hgn2_1).2 (abs_le.mp hgn2_2).2
          heq1_p2 heq2_p2
      have hIff1_m : Ψ x 1 = -1 ↔ x 1 = -1 := by
        have hneg : ∀ u : ℝ, (u = -1 ↔ -u = 1) := fun u => ⟨fun h => by linarith, fun h => by linarith⟩
        rw [hneg (Ψ x 1), hneg (x 1), hΨ1, hx1_eq]
        rw [show -(α * cv c 1 + β * gv sv.1 1 + γ * gv sv.2 1) =
            α * (-cv c 1) + β * (-gv sv.1 1) + γ * (-gv sv.2 1) by ring,
          show -(α * (sqCenterNom2D m c).2 + β * (gridVertNom2D m sv.1).2 + γ * (gridVertNom2D m sv.2).2) =
            α * (-(sqCenterNom2D m c).2) + β * (-(gridVertNom2D m sv.1).2) + γ * (-(gridVertNom2D m sv.2).2) by ring]
        exact hConvEqOne_iff _ _ _ _ _ _ α β γ hα hβ hγ hsum
          (by linarith [(abs_lt.mp hcv1).1]) (by linarith [(abs_le.mp hgv1_1).1]) (by linarith [(abs_le.mp hgv1_2).1])
          (by linarith [(abs_lt.mp hcn2).1]) (by linarith [(abs_le.mp hgn2_1).1]) (by linarith [(abs_le.mp hgn2_2).1])
          ⟨fun h => by linarith [heq1_m2.mp (by linarith)], fun h => by linarith [heq1_m2.mpr (by linarith)]⟩
          ⟨fun h => by linarith [heq2_m2.mp (by linarith)], fun h => by linarith [heq2_m2.mpr (by linarith)]⟩
      exact ⟨⟨hBnd0, hBnd1, hBnd2⟩, hIff0_p, hIff0_m, hIff1_p, hIff1_m⟩
    have hMaxEqOne : ∀ (u v : ℝ), |u| ≤ 1 → |v| ≤ 1 →
        (max |u| |v| = 1 ↔ (u = 1 ∨ u = -1 ∨ v = 1 ∨ v = -1)) := by
      intro u v hu hv
      constructor
      · intro hm
        rcases max_choice |u| |v| with h1 | h2
        · rw [h1] at hm
          rcases eq_or_eq_neg_of_abs_eq hm with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rw [h2] at hm
          rcases eq_or_eq_neg_of_abs_eq hm with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · norm_num; exact hv
        · norm_num; exact hv
        · norm_num; exact hu
        · norm_num; exact hu
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨⟨hb0, hb1, hb2⟩, _⟩ := hPerX x hx
      refine ⟨?_, hb2⟩
      intro i
      fin_cases i
      · exact hb0
      · exact hb1
      · change |Ψ x 2| ≤ 1; linarith
    · intro x hx
      obtain ⟨⟨hb0, hb1, _⟩, hi0p, hi0m, hi1p, hi1m⟩ := hPerX x hx
      refine ⟨hi0p.mpr, hi0m.mpr, hi1p.mpr, hi1m.mpr, ?_⟩
      rw [hMaxEqOne (Ψ x 0) (Ψ x 1) hb0 hb1, hMaxEqOne (x 0) (x 1) (hx 0) (hx 1),
        hi0p, hi0m, hi1p, hi1m]

  
  have hAffΨ : ∀ T ∈ crossedGridTris m, ∃ A_T : R3 →ᵃ[ℝ] R3,
      Function.Bijective A_T ∧
      Set.EqOn Ψ A_T {x : R3 | (x 0, x 1) ∈ triHull2D T ∧ |x 2| ≤ 1} := by
    intro T hT
    rcases List.mem_map.mp hT with ⟨⟨c, q⟩, _, rfl⟩
    let T_dom := crossDomTri2D m (c, q)
    let Δ := crossLiftTri3D m gv cv (c, q)
    let pc := sqCenterNom2D m c
    let coeffs : ℝ × ℝ × ℝ × ℝ :=
      match q.val with
      | 0 => (-(m : ℝ), -(m : ℝ), (m : ℝ), -(m : ℝ))
      | 1 => ((m : ℝ), -(m : ℝ), (m : ℝ), (m : ℝ))
      | 2 => ((m : ℝ), (m : ℝ), -(m : ℝ), (m : ℝ))
      | _ => (-(m : ℝ), (m : ℝ), -(m : ℝ), -(m : ℝ))
    let d1x := coeffs.1
    let d1y := coeffs.2.1
    let d2x := coeffs.2.2.1
    let d2y := coeffs.2.2.2
    let L_τ : R3 →ₗ[ℝ] R3 := {
      toFun := fun h =>
        (d1x * h 0 + d1y * h 1) • (Δ.2.1 - Δ.1) +
        (d2x * h 0 + d2y * h 1) • (Δ.2.2 - Δ.1) +
        (ε_bic * h 2) • BraidClosure.mkR3 0 0 1
      map_add' := fun x y => by
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r x => by
        ext i
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, RingHom.id_apply]
        ring
    }
    let x_base : R3 := mkCubePt pc 0
    let A_τ : R3 →ᵃ[ℝ] R3 := L_τ.toAffineMap + AffineMap.const ℝ R3 (Δ.1 - L_τ x_base)
    have hA_eval : ∀ x : R3, A_τ x = Δ.1 + L_τ (x - x_base) := by
      intro x
      change L_τ x + (Δ.1 - L_τ x_base) = Δ.1 + L_τ (x - x_base)
      rw [map_sub]
      abel
    have hNomLin : ∀ h : R3,
        (d1x * h 0 + d1y * h 1) • (mkCubePt T_dom.2.1 0 - mkCubePt T_dom.1 0) +
        (d2x * h 0 + d2y * h 1) • (mkCubePt T_dom.2.2 0 - mkCubePt T_dom.1 0) +
        (ε_bic * h 2) • BraidClosure.mkR3 0 0 1 =
        BraidClosure.mkR3 (h 0) (h 1) (ε_bic * h 2) := by
      intro h
      ext i
      fin_cases i <;> fin_cases q <;>
        simp [d1x, d1y, d2x, d2y, coeffs, T_dom, crossDomTri2D, sqSideVerts, sqCenterNom2D,
          gridVertNom2D, mkCubePt, BraidClosure.mkR3] <;>
        field_simp [hm_ne] <;> ring
    have hd_abs : |d1x| = (m : ℝ) ∧ |d1y| = (m : ℝ) ∧ |d2x| = (m : ℝ) ∧ |d2y| = (m : ℝ) := by
      fin_cases q <;> simp [d1x, d1y, d2x, d2y, coeffs, abs_of_pos hm_pos]
    have hInjL : Function.Injective L_τ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro h hh
      rw [LinearMap.mem_ker] at hh
      let δ₀ : R3 := Δ.1 - mkCubePt T_dom.1 0
      let δ₁ : R3 := Δ.2.1 - mkCubePt T_dom.2.1 0
      let δ₂ : R3 := Δ.2.2 - mkCubePt T_dom.2.2 0
      let w_p : R3 := (d1x * h 0 + d1y * h 1) • (δ₁ - δ₀) + (d2x * h 0 + d2y * h 1) • (δ₂ - δ₀)
      have hSplit : L_τ h = BraidClosure.mkR3 (h 0) (h 1) (ε_bic * h 2) + w_p := by
        calc L_τ h
            = ((d1x * h 0 + d1y * h 1) • (mkCubePt T_dom.2.1 0 - mkCubePt T_dom.1 0) +
               (d2x * h 0 + d2y * h 1) • (mkCubePt T_dom.2.2 0 - mkCubePt T_dom.1 0) +
               (ε_bic * h 2) • BraidClosure.mkR3 0 0 1) + w_p := by
                dsimp [L_τ, δ₀, δ₁, δ₂, w_p]
                ext i
                simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                ring
          _ = _ := by rw [hNomLin h]
      let sv := sqSideVerts m c q
      have hδ₀_b : ∀ k : Fin 3, |δ₀ k| ≤ ρ_gp := fun k => le_of_lt (hPert.2 c k)
      have hδ₁_b : ∀ k : Fin 3, |δ₁ k| ≤ ρ_gp := fun k => le_of_lt ((hPert.1 sv.1).1 k)
      have hδ₂_b : ∀ k : Fin 3, |δ₂ k| ≤ ρ_gp := fun k => le_of_lt ((hPert.1 sv.2).1 k)
      have hPertBound : ∀ k : Fin 3, |w_p k| ≤ (1 / 4 : ℝ) * (|h 0| + |h 1|) := by
        intro k
        dsimp only [w_p]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have hc1 : |d1x * h 0 + d1y * h 1| ≤ (m : ℝ) * (|h 0| + |h 1|) := by
          calc |d1x * h 0 + d1y * h 1|
              ≤ |d1x * h 0| + |d1y * h 1| := abs_add_le _ _
            _ = |d1x| * |h 0| + |d1y| * |h 1| := by rw [abs_mul, abs_mul]
            _ = (m : ℝ) * (|h 0| + |h 1|) := by rw [hd_abs.1, hd_abs.2.1]; ring
        have hc2 : |d2x * h 0 + d2y * h 1| ≤ (m : ℝ) * (|h 0| + |h 1|) := by
          calc |d2x * h 0 + d2y * h 1|
              ≤ |d2x * h 0| + |d2y * h 1| := abs_add_le _ _
            _ = |d2x| * |h 0| + |d2y| * |h 1| := by rw [abs_mul, abs_mul]
            _ = (m : ℝ) * (|h 0| + |h 1|) := by rw [hd_abs.2.2.1, hd_abs.2.2.2]; ring
        have hd10 : |δ₁ k - δ₀ k| ≤ 2 * ρ_gp := by
          have := abs_sub (δ₁ k) (δ₀ k)
          linarith [hδ₁_b k, hδ₀_b k]
        have hd20 : |δ₂ k - δ₀ k| ≤ 2 * ρ_gp := by
          have := abs_sub (δ₂ k) (δ₀ k)
          linarith [hδ₂_b k, hδ₀_b k]
        have hsum_le : |(d1x * h 0 + d1y * h 1) * (δ₁ k - δ₀ k) +
            (d2x * h 0 + d2y * h 1) * (δ₂ k - δ₀ k)| ≤
            4 * ((m : ℝ) * ρ_gp) * (|h 0| + |h 1|) := by
          calc |(d1x * h 0 + d1y * h 1) * (δ₁ k - δ₀ k) +
                (d2x * h 0 + d2y * h 1) * (δ₂ k - δ₀ k)|
              ≤ |d1x * h 0 + d1y * h 1| * |δ₁ k - δ₀ k| +
                |d2x * h 0 + d2y * h 1| * |δ₂ k - δ₀ k| := by
                simpa only [abs_mul] using abs_add_le
                  ((d1x * h 0 + d1y * h 1) * (δ₁ k - δ₀ k))
                  ((d2x * h 0 + d2y * h 1) * (δ₂ k - δ₀ k))
            _ ≤ ((m : ℝ) * (|h 0| + |h 1|)) * (2 * ρ_gp) +
                ((m : ℝ) * (|h 0| + |h 1|)) * (2 * ρ_gp) :=
                add_le_add (mul_le_mul hc1 hd10 (abs_nonneg _) (by positivity))
                  (mul_le_mul hc2 hd20 (abs_nonneg _) (by positivity))
            _ = 4 * ((m : ℝ) * ρ_gp) * (|h 0| + |h 1|) := by ring
        have h4 : 4 * ((m : ℝ) * ρ_gp) * (|h 0| + |h 1|) ≤ (1 / 4) * (|h 0| + |h 1|) :=
          mul_le_mul_of_nonneg_right (by linarith [hm_ρ]) (by positivity)
        linarith
      have hh0 : (L_τ h) 0 = 0 := by rw [hh]; rfl
      have hh1 : (L_τ h) 1 = 0 := by rw [hh]; rfl
      have hh2 : (L_τ h) 2 = 0 := by rw [hh]; rfl
      rw [hSplit] at hh0 hh1 hh2
      have hh0' : h 0 + w_p 0 = 0 := hh0
      have hh1' : h 1 + w_p 1 = 0 := hh1
      have hh2' : ε_bic * h 2 + w_p 2 = 0 := hh2
      have hb0 := hPertBound 0
      have hb1 := hPertBound 1
      have heq0 : |h 0| = |w_p 0| := by
        rw [show h 0 = -w_p 0 by linarith, abs_neg]
      have heq1 : |h 1| = |w_p 1| := by
        rw [show h 1 = -w_p 1 by linarith, abs_neg]
      have h0_zero : h 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (h 0), abs_nonneg (h 1)])
      have h1_zero : h 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (h 0), abs_nonneg (h 1)])
      have hwp2_zero : w_p 2 = 0 := by
        dsimp only [w_p]
        simp [h0_zero, h1_zero]
      have h2_zero : h 2 = 0 := by
        rw [hwp2_zero, add_zero] at hh2'
        exact (mul_eq_zero.mp hh2').resolve_left (ne_of_gt hε_pos)
      ext i
      fin_cases i
      · exact h0_zero
      · exact h1_zero
      · exact h2_zero
    have hSurjL : Function.Surjective L_τ := LinearMap.injective_iff_surjective.mp hInjL
    have hBijA : Function.Bijective A_τ := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        have hLxy : L_τ (x - y) = 0 := by
          have h1 : Δ.1 + L_τ (x - x_base) = Δ.1 + L_τ (y - x_base) := by
            rwa [← hA_eval x, ← hA_eval y]
          have h2 : L_τ (x - x_base) = L_τ (y - x_base) := add_left_cancel h1
          rw [show x - y = (x - x_base) - (y - x_base) by abel, map_sub, h2, sub_self]
        exact sub_eq_zero.mp (hInjL (hLxy.trans L_τ.map_zero.symm))
      · intro w
        obtain ⟨u, hu⟩ := hSurjL (w - Δ.1)
        refine ⟨x_base + u, ?_⟩
        rw [hA_eval, add_sub_cancel_left, hu, add_sub_cancel]
    refine ⟨A_τ, hBijA, ?_⟩
    rintro x ⟨hx_tri, _⟩
    rcases (hTriHull_iff T_dom (x 0, x 1)).mp hx_tri with ⟨α, β, γ, hα, hβ, hγ, hsum, hp_eq⟩
    have hx_mk : x = mkCubePt (α • T_dom.1 + β • T_dom.2.1 + γ • T_dom.2.2) (x 2) := by
      rw [← hp_eq, hmk_self]
    have hΨx : Ψ x = α • Δ.1 + β • Δ.2.1 + γ • Δ.2.2 + BraidClosure.mkR3 0 0 (ε_bic * x 2) := by
      rw [hx_mk]; exact hBary (c, q) α β γ hα hβ hγ hsum (x 2)
    have hx0 : x 0 = (α • T_dom.1 + β • T_dom.2.1 + γ • T_dom.2.2).1 := congrArg Prod.fst hp_eq
    have hx1 : x 1 = (α • T_dom.1 + β • T_dom.2.1 + γ • T_dom.2.2).2 := congrArg Prod.snd hp_eq
    have hα_elim : α = 1 - β - γ := by linarith
    have hβ_eq : d1x * ((x - x_base) 0) + d1y * ((x - x_base) 1) = β := by
      change d1x * (x 0 - pc.1) + d1y * (x 1 - pc.2) = β
      rw [hx0, hx1]
      fin_cases q <;>
        simp [d1x, d1y, coeffs, T_dom, pc, crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D] <;>
        rw [hα_elim] <;> push_cast <;> field_simp [hm_ne] <;> ring
    have hγ_eq : d2x * ((x - x_base) 0) + d2y * ((x - x_base) 1) = γ := by
      change d2x * (x 0 - pc.1) + d2y * (x 1 - pc.2) = γ
      rw [hx0, hx1]
      fin_cases q <;>
        simp [d2x, d2y, coeffs, T_dom, pc, crossDomTri2D, sqSideVerts, sqCenterNom2D, gridVertNom2D] <;>
        rw [hα_elim] <;> push_cast <;> field_simp [hm_ne] <;> ring
    have hz_eq : (x - x_base) 2 = x 2 := by
      change x 2 - 0 = x 2; ring
    rw [hΨx, hA_eval]
    dsimp only [L_τ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hβ_eq, hγ_eq, hz_eq, hα_elim]
    ext i
    fin_cases i <;>
      simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3] <;>
      ring

  
  let E : ℝ × ℝ → R3 := fun p => Ψ (mkCubePt p 0) - mkCubePt p 0
  let δ_c : Fin (2 * m) × Fin (2 * m) → R3 := fun c => cv c - mkCubePt (sqCenterNom2D m c) 0
  let η_u : GridVert m → R3 := fun u => gv u - mkCubePt (gridVertNom2D m u) 0

  have hVertShift_and_Ez : ∀ p ∈ closedSquare2 1,
      (∀ s : ℝ, Ψ (mkCubePt p s) = mkCubePt p 0 + E p + BraidClosure.mkR3 0 0 (ε_bic * s)) ∧
      |E p 2| < ρ_gp ∧
      E p = (∑ c' : Fin (2 * m) × Fin (2 * m), phiHat c' p • δ_c c') +
            (∑ u' : GridVert m, psiHat u' p • η_u u') := by
    intro p hp
    obtain ⟨τ, α, β, γ, hα, hβ, hγ, hsum, hp_eq⟩ := hSqCov p hp
    let T := crossDomTri2D m τ
    let Δ := crossLiftTri3D m gv cv τ
    let sv := sqSideVerts m τ.1 τ.2
    have hΨ0 : Ψ (mkCubePt p 0) = α • Δ.1 + β • Δ.2.1 + γ • Δ.2.2 := by
      have h0 := hBary τ α β γ hα hβ hγ hsum 0
      rw [← hp_eq] at h0
      have hmk0 : BraidClosure.mkR3 0 0 (ε_bic * 0) = 0 := by
        ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      rw [hmk0, add_zero] at h0
      exact h0
    refine ⟨?_, ?_, ?_⟩
    · intro s
      have hs := hBary τ α β γ hα hβ hγ hsum s
      rw [← hp_eq] at hs
      dsimp only [E]
      rw [hs, hΨ0]
      abel
    · have hEz : E p 2 = α * Δ.1 2 + β * Δ.2.1 2 + γ * Δ.2.2 2 := by
        dsimp only [E]
        rw [hΨ0]
        simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkCubePt, BraidClosure.mkR3]
      rw [hEz]
      have hc2 : |Δ.1 2| < ρ_gp := (hCentBounds τ.1).2.2.2.2
      have hg1 : |Δ.2.1 2| < ρ_gp := (hGridBounds sv.1).2.2.2.2.1
      have hg2 : |Δ.2.2 2| < ρ_gp := (hGridBounds sv.2).2.2.2.2.1
      rcases abs_lt.mp hc2 with ⟨c_lo, c_hi⟩
      rcases abs_lt.mp hg1 with ⟨g1_lo, g1_hi⟩
      rcases abs_lt.mp hg2 with ⟨g2_lo, g2_hi⟩
      refine abs_lt.mpr ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hα with rfl | hα_p
        · rcases eq_or_lt_of_le hβ with rfl | hβ_p
          · have hγ1 : γ = 1 := by linarith
            subst hγ1; linarith
          · nlinarith
        · nlinarith
      · rcases eq_or_lt_of_le hα with rfl | hα_p
        · rcases eq_or_lt_of_le hβ with rfl | hβ_p
          · have hγ1 : γ = 1 := by linarith
            subst hγ1; linarith
          · nlinarith
        · nlinarith
    · have hmk_bary : mkCubePt p 0 =
          α • mkCubePt T.1 0 + β • mkCubePt T.2.1 0 + γ • mkCubePt T.2.2 0 := by
        have hx : p.1 = (α • T.1 + β • T.2.1 + γ • T.2.2).1 := congrArg Prod.fst hp_eq
        have hy : p.2 = (α • T.1 + β • T.2.1 + γ • T.2.2).2 := congrArg Prod.snd hp_eq
        ext i
        fin_cases i
        · simpa [mkCubePt, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hx
        · simpa [mkCubePt, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hy
        · simp [mkCubePt, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hEp_lin : E p = α • δ_c τ.1 + β • η_u sv.1 + γ • η_u sv.2 := by
        dsimp only [E, δ_c, η_u]
        rw [hΨ0, hmk_bary]
        dsimp only [T, Δ, crossDomTri2D, crossLiftTri3D, sv]
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hsum_c : (∑ c' : Fin (2 * m) × Fin (2 * m), phiHat c' p • δ_c c') = α • δ_c τ.1 := by
        rw [Finset.sum_eq_single τ.1]
        · rw [hp_eq, hPhi_eval τ α β γ hα hβ hγ hsum τ.1]; simp
        · intro c' _ hc'
          rw [hp_eq, hPhi_eval τ α β γ hα hβ hγ hsum c']; simp [hc']
        · intro hnot; exact absurd (Finset.mem_univ τ.1) hnot
      have hsum_u : (∑ u' : GridVert m, psiHat u' p • η_u u') = β • η_u sv.1 + γ • η_u sv.2 := by
        have hne : sv.1 ≠ sv.2 := hSide_ne τ.1 τ.2
        have hsub : ({sv.1, sv.2} : Finset (GridVert m)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hne, hp_eq, hPsi_eval τ α β γ hα hβ hγ hsum sv.1,
            hPsi_eval τ α β γ hα hβ hγ hsum sv.2]
          dsimp only [sv] at hne ⊢
          simp [hne.symm]
        · intro u' _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [hp_eq, hPsi_eval τ α β γ hα hβ hγ hsum u']
          dsimp only [sv] at hnot
          simp [hnot.1, hnot.2]
      rw [hEp_lin, hsum_c, hsum_u]
      abel

  have hAbsMax0 : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : max 0 b ≤ max 0 a + |a - b| :=
        max_le (by linarith [le_max_left 0 a, abs_nonneg (a - b)])
          (by linarith [le_max_right 0 a, le_abs_self (b - a), abs_sub_comm a b])
      linarith
    · have : max 0 a ≤ max 0 b + |a - b| :=
        max_le (by linarith [le_max_left 0 b, abs_nonneg (a - b)])
          (by linarith [le_max_right 0 b, le_abs_self (a - b)])
      linarith

  have hAbsMax2 : ∀ a₁ b₁ a₂ b₂ : ℝ, |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
    intro a₁ b₁ a₂ b₂
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : max a₂ b₂ ≤ max a₁ b₁ + max |a₁ - a₂| |b₁ - b₂| :=
        max_le (by linarith [le_max_left a₁ b₁, le_max_left |a₁ - a₂| |b₁ - b₂|, neg_le_abs (a₁ - a₂)])
          (by linarith [le_max_right a₁ b₁, le_max_right |a₁ - a₂| |b₁ - b₂|, neg_le_abs (b₁ - b₂)])
      linarith
    · have : max a₁ b₁ ≤ max a₂ b₂ + max |a₁ - a₂| |b₁ - b₂| :=
        max_le (by linarith [le_max_left a₂ b₂, le_max_left |a₁ - a₂| |b₁ - b₂|, le_abs_self (a₁ - a₂)])
          (by linarith [le_max_right a₂ b₂, le_max_right |a₁ - a₂| |b₁ - b₂|, le_abs_self (b₁ - b₂)])
      linarith

  have hPhi_lip : ∀ (c' : Fin (2 * m) × Fin (2 * m)) (p₁ p₂ : ℝ × ℝ),
      |phiHat c' p₁ - phiHat c' p₂| ≤ 2 * (m : ℝ) * ‖p₁ - p₂‖ := by
    intro c' p₁ p₂
    dsimp only [phiHat]
    let x₀ := (sqCenterNom2D m c').1
    let y₀ := (sqCenterNom2D m c').2
    have h1 := hAbsMax0 (1 - 2 * (m : ℝ) * max |p₁.1 - x₀| |p₁.2 - y₀|)
      (1 - 2 * (m : ℝ) * max |p₂.1 - x₀| |p₂.2 - y₀|)
    rw [show (1 - 2 * (m : ℝ) * max |p₁.1 - x₀| |p₁.2 - y₀|) -
        (1 - 2 * (m : ℝ) * max |p₂.1 - x₀| |p₂.2 - y₀|) =
        -(2 * (m : ℝ) * (max |p₁.1 - x₀| |p₁.2 - y₀| - max |p₂.1 - x₀| |p₂.2 - y₀|)) by ring,
      abs_neg, abs_mul, abs_of_pos h2m_pos] at h1
    have h2 := hAbsMax2 |p₁.1 - x₀| |p₁.2 - y₀| |p₂.1 - x₀| |p₂.2 - y₀|
    have hx : |(|p₁.1 - x₀| - |p₂.1 - x₀|)| ≤ |p₁.1 - p₂.1| := by
      simpa [show (p₁.1 - x₀) - (p₂.1 - x₀) = p₁.1 - p₂.1 by ring] using
        abs_abs_sub_abs_le_abs_sub (p₁.1 - x₀) (p₂.1 - x₀)
    have hy : |(|p₁.2 - y₀| - |p₂.2 - y₀|)| ≤ |p₁.2 - p₂.2| := by
      simpa [show (p₁.2 - y₀) - (p₂.2 - y₀) = p₁.2 - p₂.2 by ring] using
        abs_abs_sub_abs_le_abs_sub (p₁.2 - y₀) (p₂.2 - y₀)
    have hnorm : max |p₁.1 - p₂.1| |p₁.2 - p₂.2| = ‖p₁ - p₂‖ := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    have hmax_le : max |(|p₁.1 - x₀| - |p₂.1 - x₀|)| |(|p₁.2 - y₀| - |p₂.2 - y₀|)| ≤ ‖p₁ - p₂‖ := by
      rw [← hnorm]; exact max_le_max hx hy
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 hmax_le) (le_of_lt h2m_pos))

  have hPsi_lip : ∀ (u' : GridVert m) (p₁ p₂ : ℝ × ℝ),
      |psiHat u' p₁ - psiHat u' p₂| ≤ 2 * (m : ℝ) * ‖p₁ - p₂‖ := by
    intro u' p₁ p₂
    dsimp only [psiHat]
    let x₀ := (gridVertNom2D m u').1
    let y₀ := (gridVertNom2D m u').2
    have h1 := hAbsMax0 (1 - (m : ℝ) * (|p₁.1 - x₀| + |p₁.2 - y₀|))
      (1 - (m : ℝ) * (|p₂.1 - x₀| + |p₂.2 - y₀|))
    rw [show (1 - (m : ℝ) * (|p₁.1 - x₀| + |p₁.2 - y₀|)) -
        (1 - (m : ℝ) * (|p₂.1 - x₀| + |p₂.2 - y₀|)) =
        -((m : ℝ) * ((|p₁.1 - x₀| - |p₂.1 - x₀|) + (|p₁.2 - y₀| - |p₂.2 - y₀|))) by ring,
      abs_neg, abs_mul, abs_of_pos hm_pos] at h1
    have hx : |(|p₁.1 - x₀| - |p₂.1 - x₀|)| ≤ |p₁.1 - p₂.1| := by
      simpa [show (p₁.1 - x₀) - (p₂.1 - x₀) = p₁.1 - p₂.1 by ring] using
        abs_abs_sub_abs_le_abs_sub (p₁.1 - x₀) (p₂.1 - x₀)
    have hy : |(|p₁.2 - y₀| - |p₂.2 - y₀|)| ≤ |p₁.2 - p₂.2| := by
      simpa [show (p₁.2 - y₀) - (p₂.2 - y₀) = p₁.2 - p₂.2 by ring] using
        abs_abs_sub_abs_le_abs_sub (p₁.2 - y₀) (p₂.2 - y₀)
    have hnorm : max |p₁.1 - p₂.1| |p₁.2 - p₂.2| = ‖p₁ - p₂‖ := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    have hsum_le : |(|p₁.1 - x₀| - |p₂.1 - x₀|) + (|p₁.2 - y₀| - |p₂.2 - y₀|)| ≤ 2 * ‖p₁ - p₂‖ := by
      calc |(|p₁.1 - x₀| - |p₂.1 - x₀|) + (|p₁.2 - y₀| - |p₂.2 - y₀|)|
          ≤ |(|p₁.1 - x₀| - |p₂.1 - x₀|)| + |(|p₁.2 - y₀| - |p₂.2 - y₀|)| := abs_add_le _ _
        _ ≤ |p₁.1 - p₂.1| + |p₁.2 - p₂.2| := add_le_add hx hy
        _ ≤ ‖p₁ - p₂‖ + ‖p₁ - p₂‖ := by
            rw [← hnorm]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * ‖p₁ - p₂‖ := by ring
    calc |max 0 (1 - (m : ℝ) * (|p₁.1 - x₀| + |p₁.2 - y₀|)) -
          max 0 (1 - (m : ℝ) * (|p₂.1 - x₀| + |p₂.2 - y₀|))|
        ≤ (m : ℝ) * (2 * ‖p₁ - p₂‖) := le_trans h1 (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hm_pos))
      _ = 2 * (m : ℝ) * ‖p₁ - p₂‖ := by ring

  have hSumR3_apply : ∀ {α : Type} (s : Finset α) (f : α → R3) (k : Fin 3),
      (∑ a ∈ s, f a) k = ∑ a ∈ s, (f a) k := by
    intro α s f k
    refine Finset.induction_on s (by simp) fun a s' ha ih => ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

  have hE_lip : ∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1, ∀ i : Fin 3,
      |E p₁ i - E p₂ i| ≤ (3 / 4 : ℝ) * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂ i
    obtain ⟨τ₁, α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hp₁_eq⟩ := hSqCov p₁ hp₁
    obtain ⟨τ₂, α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hp₂_eq⟩ := hSqCov p₂ hp₂
    have hE1 := (hVertShift_and_Ez p₁ hp₁).2.2
    have hE2 := (hVertShift_and_Ez p₂ hp₂).2.2
    let S_c : Finset (Fin (2 * m) × Fin (2 * m)) := {τ₁.1, τ₂.1}
    let sv₁ := sqSideVerts m τ₁.1 τ₁.2
    let sv₂ := sqSideVerts m τ₂.1 τ₂.2
    let S_u : Finset (GridVert m) := ({sv₁.1, sv₁.2} : Finset (GridVert m)) ∪ {sv₂.1, sv₂.2}
    have hSub_c : (∑ c' : Fin (2 * m) × Fin (2 * m), (phiHat c' p₁ - phiHat c' p₂) * (δ_c c' i)) =
        ∑ c' ∈ S_c, (phiHat c' p₁ - phiHat c' p₂) * (δ_c c' i) := by
      refine (Finset.sum_subset (Finset.subset_univ S_c) ?_).symm
      intro c' _ hnot
      simp only [S_c, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have z1 : phiHat c' p₁ = 0 := by
        rw [hp₁_eq, hPhi_eval τ₁ α₁ β₁ γ₁ hα₁ hβ₁ hγ₁ hsum₁ c']; simp [hnot.1]
      have z2 : phiHat c' p₂ = 0 := by
        rw [hp₂_eq, hPhi_eval τ₂ α₂ β₂ γ₂ hα₂ hβ₂ hγ₂ hsum₂ c']; simp [hnot.2]
      rw [z1, z2, sub_self, zero_mul]
    have hSub_u : (∑ u' : GridVert m, (psiHat u' p₁ - psiHat u' p₂) * (η_u u' i)) =
        ∑ u' ∈ S_u, (psiHat u' p₁ - psiHat u' p₂) * (η_u u' i) := by
      refine (Finset.sum_subset (Finset.subset_univ S_u) ?_).symm
      intro u' _ hnot
      simp only [S_u, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have z1 : psiHat u' p₁ = 0 := by
        rw [hp₁_eq, hPsi_eval τ₁ α₁ β₁ γ₁ hα₁ hβ₁ hγ₁ hsum₁ u']
        dsimp only [sv₁] at hnot
        simp [hnot.1.1, hnot.1.2]
      have z2 : psiHat u' p₂ = 0 := by
        rw [hp₂_eq, hPsi_eval τ₂ α₂ β₂ γ₂ hα₂ hβ₂ hγ₂ hsum₂ u']
        dsimp only [sv₂] at hnot
        simp [hnot.2.1, hnot.2.2]
      rw [z1, z2, sub_self, zero_mul]
    have hDiff_eq : E p₁ i - E p₂ i =
        (∑ c' ∈ S_c, (phiHat c' p₁ - phiHat c' p₂) * (δ_c c' i)) +
        (∑ u' ∈ S_u, (psiHat u' p₁ - psiHat u' p₂) * (η_u u' i)) := by
      have he1_i : E p₁ i = (∑ c', phiHat c' p₁ * δ_c c' i) + (∑ u', psiHat u' p₁ * η_u u' i) := by
        rw [hE1, PiLp.add_apply,
          hSumR3_apply Finset.univ (fun c' => phiHat c' p₁ • δ_c c') i,
          hSumR3_apply Finset.univ (fun u' => psiHat u' p₁ • η_u u') i]
        simp only [PiLp.smul_apply, smul_eq_mul]
      have he2_i : E p₂ i = (∑ c', phiHat c' p₂ * δ_c c' i) + (∑ u', psiHat u' p₂ * η_u u' i) := by
        rw [hE2, PiLp.add_apply,
          hSumR3_apply Finset.univ (fun c' => phiHat c' p₂ • δ_c c') i,
          hSumR3_apply Finset.univ (fun u' => psiHat u' p₂ • η_u u') i]
        simp only [PiLp.smul_apply, smul_eq_mul]
      rw [he1_i, he2_i, ← hSub_c, ← hSub_u]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    have hCard_c : (S_c.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    have hCard_u : (S_u.card : ℝ) ≤ 4 := by
      have hc : S_u.card ≤ 4 :=
        le_trans (Finset.card_union_le _ _) (add_le_add Finset.card_le_two Finset.card_le_two)
      exact_mod_cast hc
    have hBnd_c : |∑ c' ∈ S_c, (phiHat c' p₁ - phiHat c' p₂) * (δ_c c' i)| ≤
        4 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖ := by
      calc |∑ c' ∈ S_c, (phiHat c' p₁ - phiHat c' p₂) * (δ_c c' i)|
          ≤ ∑ c' ∈ S_c, |(phiHat c' p₁ - phiHat c' p₂) * (δ_c c' i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c' ∈ S_c, (2 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖) := by
            refine Finset.sum_le_sum fun c' _ => ?_
            rw [abs_mul]
            have h1 := hPhi_lip c' p₁ p₂
            have h2 : |δ_c c' i| ≤ ρ_gp := le_of_lt (hPert.2 c' i)
            calc |phiHat c' p₁ - phiHat c' p₂| * |δ_c c' i|
                ≤ (2 * (m : ℝ) * ‖p₁ - p₂‖) * ρ_gp :=
                  mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = 2 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖ := by ring
        _ = (S_c.card : ℝ) * (2 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖) := by simp
        _ ≤ 2 * (2 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖) :=
            mul_le_mul_of_nonneg_right hCard_c (by positivity)
        _ = 4 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖ := by ring
    have hBnd_u : |∑ u' ∈ S_u, (psiHat u' p₁ - psiHat u' p₂) * (η_u u' i)| ≤
        8 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖ := by
      calc |∑ u' ∈ S_u, (psiHat u' p₁ - psiHat u' p₂) * (η_u u' i)|
          ≤ ∑ u' ∈ S_u, |(psiHat u' p₁ - psiHat u' p₂) * (η_u u' i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u' ∈ S_u, (2 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖) := by
            refine Finset.sum_le_sum fun u' _ => ?_
            rw [abs_mul]
            have h1 := hPsi_lip u' p₁ p₂
            have h2 : |η_u u' i| ≤ ρ_gp := le_of_lt ((hPert.1 u').1 i)
            calc |psiHat u' p₁ - psiHat u' p₂| * |η_u u' i|
                ≤ (2 * (m : ℝ) * ‖p₁ - p₂‖) * ρ_gp :=
                  mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = 2 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖ := by ring
        _ = (S_u.card : ℝ) * (2 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖) := by simp
        _ ≤ 4 * (2 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖) :=
            mul_le_mul_of_nonneg_right hCard_u (by positivity)
        _ = 8 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖ := by ring
    rw [hDiff_eq]
    calc |(∑ c' ∈ S_c, (phiHat c' p₁ - phiHat c' p₂) * (δ_c c' i)) +
          (∑ u' ∈ S_u, (psiHat u' p₁ - psiHat u' p₂) * (η_u u' i))|
        ≤ 12 * ((m : ℝ) * ρ_gp) * ‖p₁ - p₂‖ := by
          linarith [abs_add_le (∑ c' ∈ S_c, (phiHat c' p₁ - phiHat c' p₂) * (δ_c c' i))
            (∑ u' ∈ S_u, (psiHat u' p₁ - psiHat u' p₂) * (η_u u' i)), hBnd_c, hBnd_u]
      _ ≤ (3 / 4 : ℝ) * ‖p₁ - p₂‖ :=
          mul_le_mul_of_nonneg_right (by linarith [hm_ρ]) (norm_nonneg _)

  
  let clamp1 : ℝ → ℝ := fun t => max (-1) (min 1 t)
  let clampSq : ℝ × ℝ → ℝ × ℝ := fun p => (clamp1 p.1, clamp1 p.2)
  have hClamp1_props : ∀ t : ℝ, |clamp1 t| ≤ 1 ∧ (|t| ≤ 1 → clamp1 t = t) ∧
      (1 < t → clamp1 t = 1) ∧ (t < -1 → clamp1 t = -1) := by
    intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [clamp1]
      exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · intro ht
      rcases abs_le.mp ht with ⟨h1, h2⟩
      dsimp [clamp1]; rw [min_eq_right h2, max_eq_right h1]
    · intro ht
      dsimp [clamp1]; rw [min_eq_left (le_of_lt ht), max_eq_right (by norm_num)]
    · intro ht
      dsimp [clamp1]; rw [min_eq_right (by linarith), max_eq_left (le_of_lt ht)]
  have hClamp1_lip : ∀ a b : ℝ, |clamp1 a - clamp1 b| ≤ |a - b| := by
    intro a b
    dsimp [clamp1]
    have hmin : |min 1 a - min 1 b| ≤ |a - b| := by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right ha, min_eq_right hb]
    have hmax := hAbsMax2 (-1) (min 1 a) (-1) (min 1 b)
    refine le_trans hmax ?_
    simp [hmin]
  have hClampSq_mem : ∀ p : ℝ × ℝ, clampSq p ∈ closedSquare2 1 :=
    fun p => ⟨(hClamp1_props p.1).1, (hClamp1_props p.2).1⟩
  have hClampSq_lip : ∀ p₁ p₂ : ℝ × ℝ, ‖clampSq p₁ - clampSq p₂‖ ≤ ‖p₁ - p₂‖ := by
    intro p₁ p₂
    simp only [clampSq, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_le_max (hClamp1_lip p₁.1 p₂.1) (hClamp1_lip p₁.2 p₂.2)

  have hHorizSurj : ∀ w ∈ closedSquare2 1, ∃ pStar ∈ closedSquare2 1,
      pStar.1 + E pStar 0 = w.1 ∧ pStar.2 + E pStar 1 = w.2 := by
    intro w hw
    let ξ : ℝ × ℝ → ℝ × ℝ := fun q => (E q 0, E q 1)
    let F_w : ℝ × ℝ → ℝ × ℝ := fun p => w - ξ (clampSq p)
    have hLipF : LipschitzWith (3 / 4 : NNReal) F_w := by
      refine LipschitzWith.of_dist_le_mul fun p₁ p₂ => ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : F_w p₁ - F_w p₂ = ξ (clampSq p₂) - ξ (clampSq p₁) := by
        dsimp [F_w]; abel
      rw [hsub]
      have hq1 := hClampSq_mem p₁
      have hq2 := hClampSq_mem p₂
      have he0 := hE_lip (clampSq p₂) hq2 (clampSq p₁) hq1 0
      have he1 := hE_lip (clampSq p₂) hq2 (clampSq p₁) hq1 1
      have hξ_le : ‖ξ (clampSq p₂) - ξ (clampSq p₁)‖ ≤ (3 / 4 : ℝ) * ‖clampSq p₂ - clampSq p₁‖ := by
        simp only [ξ, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        exact max_le he0 he1
      rw [norm_sub_rev (clampSq p₂) (clampSq p₁)] at hξ_le
      have hcoe : ((3 / 4 : NNReal) : ℝ) = 3 / 4 := by norm_num
      rw [hcoe]
      exact le_trans hξ_le (mul_le_mul_of_nonneg_left (hClampSq_lip p₁ p₂) (by norm_num))
    have hContr : ContractingWith (3 / 4 : NNReal) F_w := ⟨by norm_num, hLipF⟩
    let pStar : ℝ × ℝ := ContractingWith.fixedPoint F_w hContr
    have hFix : F_w pStar = pStar := ContractingWith.fixedPoint_isFixedPt hContr
    let qStar : ℝ × ℝ := clampSq pStar
    have hq_sq : qStar ∈ closedSquare2 1 := hClampSq_mem pStar
    have hmk_q : mkCubePt qStar 0 ∈ closedCube3 1 := by
      intro i; fin_cases i
      · exact hq_sq.1
      · exact hq_sq.2
      · change |(0 : ℝ)| ≤ 1; norm_num
    have hSide_q := hMaps_and_Side.2 (mkCubePt qStar 0) hmk_q
    have hp1_le : |pStar.1| ≤ 1 := by
      rcases abs_le.mp hw.1 with ⟨hw_lo, hw_hi⟩
      have hfx1 : w.1 - E qStar 0 = pStar.1 := congrArg Prod.fst hFix
      refine abs_le.mpr ⟨?_, ?_⟩
      · by_contra hlt
        have hq_m1 : qStar.1 = -1 := (hClamp1_props pStar.1).2.2.2 (not_le.mp hlt)
        have hΨ_m1 : Ψ (mkCubePt qStar 0) 0 = -1 := hSide_q.2.1 hq_m1
        have hE0 : E qStar 0 = 0 := by
          change Ψ (mkCubePt qStar 0) 0 - qStar.1 = 0
          rw [hΨ_m1, hq_m1]; ring
        linarith
      · by_contra hgt
        have hq_p1 : qStar.1 = 1 := (hClamp1_props pStar.1).2.2.1 (not_le.mp hgt)
        have hΨ_p1 : Ψ (mkCubePt qStar 0) 0 = 1 := hSide_q.1 hq_p1
        have hE0 : E qStar 0 = 0 := by
          change Ψ (mkCubePt qStar 0) 0 - qStar.1 = 0
          rw [hΨ_p1, hq_p1]; ring
        linarith
    have hp2_le : |pStar.2| ≤ 1 := by
      rcases abs_le.mp hw.2 with ⟨hw_lo, hw_hi⟩
      have hfx2 : w.2 - E qStar 1 = pStar.2 := congrArg Prod.snd hFix
      refine abs_le.mpr ⟨?_, ?_⟩
      · by_contra hlt
        have hq_m1 : qStar.2 = -1 := (hClamp1_props pStar.2).2.2.2 (not_le.mp hlt)
        have hΨ_m1 : Ψ (mkCubePt qStar 0) 1 = -1 := hSide_q.2.2.2.1 hq_m1
        have hE1 : E qStar 1 = 0 := by
          change Ψ (mkCubePt qStar 0) 1 - qStar.2 = 0
          rw [hΨ_m1, hq_m1]; ring
        linarith
      · by_contra hgt
        have hq_p1 : qStar.2 = 1 := (hClamp1_props pStar.2).2.2.1 (not_le.mp hgt)
        have hΨ_p1 : Ψ (mkCubePt qStar 0) 1 = 1 := hSide_q.2.2.1 hq_p1
        have hE1 : E qStar 1 = 0 := by
          change Ψ (mkCubePt qStar 0) 1 - qStar.2 = 0
          rw [hΨ_p1, hq_p1]; ring
        linarith
    have hqp_eq : qStar = pStar :=
      Prod.ext ((hClamp1_props pStar.1).2.1 hp1_le) ((hClamp1_props pStar.2).2.1 hp2_le)
    have hfx1 : w.1 - E qStar 0 = pStar.1 := congrArg Prod.fst hFix
    have hfx2 : w.2 - E qStar 1 = pStar.2 := congrArg Prod.snd hFix
    rw [hqp_eq] at hfx1 hfx2
    exact ⟨pStar, ⟨hp1_le, hp2_le⟩, by linarith, by linarith⟩

  have hSlabΨ : ∃ ε_slab : ℝ, 0 < ε_slab ∧
      (∀ p ∈ closedSquare2 1, |Ψ (mkCubePt p 0) 2| < ε_slab / 2) ∧
      {y : R3 | y ∈ closedCube3 1 ∧ |y 2| ≤ ε_slab} ⊆ Ψ '' closedCube3 1 := by
    refine ⟨ε_bic / 2, by linarith, ?_, ?_⟩
    · intro p hp
      have hEz := (hVertShift_and_Ez p hp).2.1
      have hEq : Ψ (mkCubePt p 0) 2 = E p 2 := by
        change Ψ (mkCubePt p 0) 2 = Ψ (mkCubePt p 0) 2 - 0; ring
      rw [hEq]
      linarith
    · rintro y ⟨hy_cube, hy_z⟩
      obtain ⟨pStar, hp_sq, hp0, hp1⟩ := hHorizSurj (y 0, y 1) ⟨hy_cube 0, hy_cube 1⟩
      let s : ℝ := (y 2 - E pStar 2) / ε_bic
      have hEz_lt : |E pStar 2| < ρ_gp := (hVertShift_and_Ez pStar hp_sq).2.1
      have hs_le : |s| ≤ 1 := by
        dsimp [s]
        rw [abs_div, abs_of_pos hε_pos, div_le_one hε_pos]
        have htri : |y 2 - E pStar 2| ≤ |y 2| + |E pStar 2| := abs_sub _ _
        linarith
      have hx_cube : mkCubePt pStar s ∈ closedCube3 1 := by
        intro i; fin_cases i
        · exact hp_sq.1
        · exact hp_sq.2
        · exact hs_le
      refine ⟨mkCubePt pStar s, hx_cube, ?_⟩
      rw [(hVertShift_and_Ez pStar hp_sq).1 s]
      have hε_ne : ε_bic ≠ 0 := ne_of_gt hε_pos
      have hs_mul : ε_bic * s = y 2 - E pStar 2 := mul_div_cancel₀ _ hε_ne
      rw [hs_mul]
      dsimp only at hp0 hp1
      ext i
      fin_cases i
      · change pStar.1 + E pStar 0 + 0 = y 0; linarith
      · change pStar.2 + E pStar 1 + 0 = y 1; linarith
      · change 0 + E pStar 2 + (y 2 - E pStar 2) = y 2; ring

  
  have hLipΨ : ∃ c_lip : ℝ, 0 < c_lip ∧
      ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
        c_lip * ‖x₁ - x₂‖ ≤ ‖Ψ x₁ - Ψ x₂‖ := by
    refine ⟨ε_bic / 5, by linarith, ?_⟩
    intro x₁ hx₁ x₂ hx₂
    let p₁ : ℝ × ℝ := (x₁ 0, x₁ 1)
    let p₂ : ℝ × ℝ := (x₂ 0, x₂ 1)
    have hp₁ : p₁ ∈ closedSquare2 1 := ⟨hx₁ 0, hx₁ 1⟩
    have hp₂ : p₂ ∈ closedSquare2 1 := ⟨hx₂ 0, hx₂ 1⟩
    let M_xy : ℝ := ‖p₁ - p₂‖
    let M_z : ℝ := |x₁ 2 - x₂ 2|
    have hMxy_eq : M_xy = max |x₁ 0 - x₂ 0| |x₁ 1 - x₂ 1| := by
      simp [M_xy, p₁, p₂, Prod.norm_def, Real.norm_eq_abs]
    have hMxy_nn : 0 ≤ M_xy := norm_nonneg _
    have hMz_nn : 0 ≤ M_z := abs_nonneg _
    have hNormX_le : ‖x₁ - x₂‖ ≤ 2 * M_xy + M_z := by
      have hsq : ‖x₁ - x₂‖ ^ 2 = ∑ i : Fin 3, ‖(x₁ - x₂).ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x₁ - x₂)
      rw [Fin.sum_univ_three] at hsq
      have h0 : ‖(x₁ - x₂).ofLp 0‖ ^ 2 = |x₁ 0 - x₂ 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1 : ‖(x₁ - x₂).ofLp 1‖ ^ 2 = |x₁ 1 - x₂ 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2 : ‖(x₁ - x₂).ofLp 2‖ ^ 2 = M_z ^ 2 := by simp [M_z, Real.norm_eq_abs]
      rw [h0, h1, h2] at hsq
      have hx0_le : |x₁ 0 - x₂ 0| ≤ M_xy := by rw [hMxy_eq]; exact le_max_left _ _
      have hx1_le : |x₁ 1 - x₂ 1| ≤ M_xy := by rw [hMxy_eq]; exact le_max_right _ _
      have ha0 : 0 ≤ |x₁ 0 - x₂ 0| := abs_nonneg _
      have ha1 : 0 ≤ |x₁ 1 - x₂ 1| := abs_nonneg _
      have hsq_le : ‖x₁ - x₂‖ ^ 2 ≤ (2 * M_xy + M_z) ^ 2 := by nlinarith
      nlinarith [norm_nonneg (x₁ - x₂)]
    have hΨ_diff : Ψ x₁ - Ψ x₂ =
        (mkCubePt p₁ 0 - mkCubePt p₂ 0) + (E p₁ - E p₂) +
        BraidClosure.mkR3 0 0 (ε_bic * (x₁ 2 - x₂ 2)) := by
      have hs1 := (hVertShift_and_Ez p₁ hp₁).1 (x₁ 2)
      have hs2 := (hVertShift_and_Ez p₂ hp₂).1 (x₂ 2)
      rw [hmk_self x₁] at hs1
      rw [hmk_self x₂] at hs2
      rw [hs1, hs2]
      ext i
      fin_cases i <;>
        simp [PiLp.add_apply, PiLp.sub_apply, BraidClosure.mkR3] <;> ring
    have hCoord_le_norm : ∀ i : Fin 3, |(Ψ x₁ - Ψ x₂) i| ≤ ‖Ψ x₁ - Ψ x₂‖ := by
      intro i
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Ψ x₁ - Ψ x₂) i
    have hE0_le := hE_lip p₁ hp₁ p₂ hp₂ 0
    have hE1_le := hE_lip p₁ hp₁ p₂ hp₂ 1
    have hE2_le := hE_lip p₁ hp₁ p₂ hp₂ 2
    have hLow_xy : (1 / 4 : ℝ) * M_xy ≤ ‖Ψ x₁ - Ψ x₂‖ := by
      have hc0 : |x₁ 0 - x₂ 0| - (3 / 4 : ℝ) * M_xy ≤ ‖Ψ x₁ - Ψ x₂‖ := by
        have hval0 : (Ψ x₁ - Ψ x₂) 0 = (x₁ 0 - x₂ 0) + (E p₁ 0 - E p₂ 0) := by
          rw [hΨ_diff]; simp [PiLp.add_apply, PiLp.sub_apply, mkCubePt, BraidClosure.mkR3, p₁, p₂]
        have htri : |x₁ 0 - x₂ 0| ≤ |(Ψ x₁ - Ψ x₂) 0| + |E p₁ 0 - E p₂ 0| := by
          calc |x₁ 0 - x₂ 0|
              = |((Ψ x₁ - Ψ x₂) 0) - (E p₁ 0 - E p₂ 0)| := by
                congr 1; linarith
            _ ≤ |(Ψ x₁ - Ψ x₂) 0| + |E p₁ 0 - E p₂ 0| := abs_sub _ _
        linarith [hCoord_le_norm 0]
      have hc1 : |x₁ 1 - x₂ 1| - (3 / 4 : ℝ) * M_xy ≤ ‖Ψ x₁ - Ψ x₂‖ := by
        have hval1 : (Ψ x₁ - Ψ x₂) 1 = (x₁ 1 - x₂ 1) + (E p₁ 1 - E p₂ 1) := by
          rw [hΨ_diff]
          simp [PiLp.add_apply, PiLp.sub_apply, mkCubePt, BraidClosure.mkR3, p₁, p₂]
        have htri : |x₁ 1 - x₂ 1| ≤ |(Ψ x₁ - Ψ x₂) 1| + |E p₁ 1 - E p₂ 1| := by
          calc |x₁ 1 - x₂ 1|
              = |((Ψ x₁ - Ψ x₂) 1) - (E p₁ 1 - E p₂ 1)| := by
                congr 1; linarith
            _ ≤ |(Ψ x₁ - Ψ x₂) 1| + |E p₁ 1 - E p₂ 1| := abs_sub _ _
        linarith [hCoord_le_norm 1]
      rcases max_choice |x₁ 0 - x₂ 0| |x₁ 1 - x₂ 1| with hm0 | hm1
      · have hm : M_xy = |x₁ 0 - x₂ 0| := hMxy_eq.trans hm0
        linarith
      · have hm : M_xy = |x₁ 1 - x₂ 1| := hMxy_eq.trans hm1
        linarith
    have hLow_z : ε_bic * M_z - (3 / 4 : ℝ) * M_xy ≤ ‖Ψ x₁ - Ψ x₂‖ := by
      have hval2 : (Ψ x₁ - Ψ x₂) 2 = ε_bic * (x₁ 2 - x₂ 2) + (E p₁ 2 - E p₂ 2) := by
        rw [hΨ_diff]
        simp [PiLp.add_apply, PiLp.sub_apply, mkCubePt, BraidClosure.mkR3]
        ring
      have htri : ε_bic * M_z ≤ |(Ψ x₁ - Ψ x₂) 2| + |E p₁ 2 - E p₂ 2| := by
        calc ε_bic * M_z
            = |ε_bic * (x₁ 2 - x₂ 2)| := by
              dsimp [M_z]; rw [abs_mul, abs_of_pos hε_pos]
          _ = |((Ψ x₁ - Ψ x₂) 2) - (E p₁ 2 - E p₂ 2)| := by
              congr 1; linarith
          _ ≤ |(Ψ x₁ - Ψ x₂) 2| + |E p₁ 2 - E p₂ 2| := abs_sub _ _
      linarith [hCoord_le_norm 2]
    have h5 : ε_bic * (2 * M_xy + M_z) ≤ 5 * ‖Ψ x₁ - Ψ x₂‖ := by
      have h2ε : 2 * ε_bic * M_xy ≤ (1 / 4 : ℝ) * M_xy :=
        mul_le_mul_of_nonneg_right (by linarith) hMxy_nn
      linarith
    have hNorm_mul : ε_bic * ‖x₁ - x₂‖ ≤ ε_bic * (2 * M_xy + M_z) :=
      mul_le_mul_of_nonneg_left hNormX_le (le_of_lt hε_pos)
    linarith

  exact ⟨hSqTri, hConf, hBary, hContΨ, hMaps_and_Side.1, hAffΨ, hLipΨ, hMaps_and_Side.2, hSlabΨ⟩


theorem crossed_grid_point_classification_and_disjoint_lift : ∀ (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
      (m : ℕ) (ε_bic ρ_gp : ℝ)
      (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3),
      2 ≤ m →
      0 < d₀ →
      2 / (m : ℝ) < d₀ / 4 →
      0 < ρ_gp →
      ρ_gp ≤ (1 / (m : ℝ)) / 16 →
      ρ_gp ≤ d₀ / 16 →
      (∀ x ∈ D_til, ∃ i : Fin 3, d₀ ≤ |Θ x i - x i|) →
      IsValidCrossedGridPerturb m ρ_gp gv cv →
      IsCrossedGridBicollarCore m ε_bic gv cv →
      HasCrossedGridMeshProps d₀ D_til Θ m ε_bic ρ_gp gv cv :=
by
  intro d₀ D_til Θ m ε_bic ρ_gp gv cv hm _hd₀ hmesh hρ_pos hρ_le1 hρ_d₀ hSep hBox hCore
  rcases hCore with ⟨hSqTri, hHullInter, hBaryΨ, _, hMapsΨ, _, hLipΨ, hSideΨ, _⟩
  
  have hTriBary : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      (∀ p : ℝ × ℝ, p ∈ triHull2D T ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          p = α • T.1 + β • T.2.1 + γ • T.2.2) ∧
      interior (triHull2D T) = triInt2D T ∧
      (triHull2D T ⊆ closedSquare2 1 → ∀ p ∈ interior (triHull2D T), max (|p.1|) (|p.2|) < 1) ∧
      interior (triHull2D T) =
        {p : ℝ × ℝ | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
          p = α • T.1 + β • T.2.1 + γ • T.2.2} ∧
      (∀ p ∈ triHull2D T, p ∉ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) →
        p ∈ interior (triHull2D T) ∨
        p ∈ openSegment ℝ T.1 T.2.1 ∨
        p ∈ openSegment ℝ T.1 T.2.2 ∨
        p ∈ openSegment ℝ T.2.1 T.2.2) ∧
      (∀ p ∈ interior (triHull2D T), ∀ S : Set (ℝ × ℝ),
        S ⊆ {T.1, T.2.1, T.2.2} → p ∈ convexHull ℝ S → ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ S) ∧
      (∀ e_X ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)),
       ∀ e_Y ∈ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)),
        e_X ≠ e_Y → ∀ p ∈ openSegment ℝ e_X e_Y, ∀ S : Set (ℝ × ℝ),
          S ⊆ {T.1, T.2.1, T.2.2} → p ∈ convexHull ℝ S → e_X ∈ S ∧ e_Y ∈ S) ∧
      (∀ Δ : R3 × R3 × R3, crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) ≠ 0 →
        ∃ (L_T : (ℝ × ℝ) →ᵃ[ℝ] R3) (π_T : R3 →ᵃ[ℝ] (ℝ × ℝ)),
          (∀ p : ℝ × ℝ, π_T (L_T p) = p) ∧
          (∀ α β γ : ℝ, α + β + γ = 1 →
            L_T (α • T.1 + β • T.2.1 + γ • T.2.2) = α • Δ.1 + β • Δ.2.1 + γ • Δ.2.2) ∧
          L_T T.1 = Δ.1 ∧ L_T T.2.1 = Δ.2.1 ∧ L_T T.2.2 = Δ.2.2 ∧
          Set.range L_T = {y : R3 | inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)) (y - Δ.1) = 0}) := by
    intro T hD
    let A : ℝ × ℝ := T.1
    let B : ℝ × ℝ := T.2.1
    let C : ℝ × ℝ := T.2.2
    let D : ℝ := det2D (B - A) (C - A)
    have hD_pos : 0 < D := hD
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let β_fn : ℝ × ℝ → ℝ := fun p => det2D (p - A) (C - A) / D
    let γ_fn : ℝ × ℝ → ℝ := fun p => det2D (B - A) (p - A) / D
    let α_fn : ℝ × ℝ → ℝ := fun p => 1 - β_fn p - γ_fn p
    have hRecon : ∀ p : ℝ × ℝ, α_fn p • A + β_fn p • B + γ_fn p • C = p := by
      intro p
      ext <;> {
        dsimp [α_fn, β_fn, γ_fn]
        field_simp [hD_ne]
        dsimp [D, det2D]
        ring
      }
    have hUniq : ∀ (p : ℝ × ℝ) (α β γ : ℝ),
        α + β + γ = 1 → p = α • A + β • B + γ • C →
        α_fn p = α ∧ β_fn p = β ∧ γ_fn p = γ := by
      intro p α β γ hsum hp
      have hα_eq : α = 1 - β - γ := by linarith
      have hβ : β_fn p = β := by
        rw [hp, hα_eq]
        dsimp [β_fn]
        field_simp [hD_ne]
        dsimp [D, det2D]
        ring
      have hγ : γ_fn p = γ := by
        rw [hp, hα_eq]
        dsimp [γ_fn]
        field_simp [hD_ne]
        dsimp [D, det2D]
        ring
      have hα : α_fn p = α := by
        dsimp [α_fn]
        linarith
      exact ⟨hα, hβ, hγ⟩
    have hHullFn : ∀ p : ℝ × ℝ, p ∈ triHull2D T ↔ 0 ≤ α_fn p ∧ 0 ≤ β_fn p ∧ 0 ≤ γ_fn p := by
      intro p
      change p ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) ↔ _
      rw [← @convexJoin_singleton_segment ℝ (ℝ × ℝ) _ _ _ _ _ A B C, mem_convexJoin]
      constructor
      · rintro ⟨x, hx, y, ⟨s, t, hs, ht, hst, rfl⟩, u, v, hu, hv, huv, hxy⟩
        rw [Set.mem_singleton_iff] at hx
        subst hx
        have hp_eq : p = u • A + (v * s) • B + (v * t) • C := by
          rw [← hxy]
          ext <;> dsimp <;> ring
        have hsum : u + v * s + v * t = 1 := by
          calc u + v * s + v * t = u + v * (s + t) := by ring
            _ = 1 := by rw [hst, mul_one, huv]
        obtain ⟨h1, h2, h3⟩ := hUniq p u (v * s) (v * t) hsum hp_eq
        exact ⟨h1 ▸ hu, h2 ▸ mul_nonneg hv hs, h3 ▸ mul_nonneg hv ht⟩
      · rintro ⟨hα, hβ, hγ⟩
        by_cases hbg : β_fn p + γ_fn p = 0
        · have hβ0 : β_fn p = 0 := by linarith
          have hγ0 : γ_fn p = 0 := by linarith
          have hα1 : α_fn p = 1 := by dsimp [α_fn]; linarith
          refine ⟨A, rfl, B, left_mem_segment ℝ B C, 1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
          have hp := (hRecon p).symm
          rw [hα1, hβ0, hγ0] at hp
          simpa using hp.symm
        · have hv_pos : 0 < β_fn p + γ_fn p := lt_of_le_of_ne (add_nonneg hβ hγ) (Ne.symm hbg)
          have hv_ne : β_fn p + γ_fn p ≠ 0 := ne_of_gt hv_pos
          let v : ℝ := β_fn p + γ_fn p
          let y : ℝ × ℝ := (β_fn p / v) • B + (γ_fn p / v) • C
          have hy : y ∈ segment ℝ B C :=
            ⟨β_fn p / v, γ_fn p / v, div_nonneg hβ (le_of_lt hv_pos),
              div_nonneg hγ (le_of_lt hv_pos), by dsimp [v]; field_simp [hv_ne], rfl⟩
          refine ⟨A, rfl, y, hy, α_fn p, v, hα, le_of_lt hv_pos,
            by dsimp [α_fn, v]; ring, ?_⟩
          calc α_fn p • A + v • y
              = α_fn p • A + β_fn p • B + γ_fn p • C := by
                  dsimp [y, v]
                  ext <;> dsimp <;> field_simp [hv_ne] <;> ring
            _ = p := hRecon p
    have hHullEx : ∀ p : ℝ × ℝ, p ∈ triHull2D T ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ p = α • A + β • B + γ • C := by
      intro p
      rw [hHullFn p]
      constructor
      · rintro ⟨hα, hβ, hγ⟩
        exact ⟨α_fn p, β_fn p, γ_fn p, hα, hβ, hγ, by dsimp [α_fn]; ring, (hRecon p).symm⟩
      · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩
        obtain ⟨eα, eβ, eγ⟩ := hUniq p α β γ hsum hp
        exact ⟨eα ▸ hα, eβ ▸ hβ, eγ ▸ hγ⟩
    have hSegAB : ∀ p : ℝ × ℝ, p ∈ segment ℝ A B ↔ 0 ≤ α_fn p ∧ 0 ≤ β_fn p ∧ γ_fn p = 0 := by
      intro p
      constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        obtain ⟨eα, eβ, eγ⟩ := hUniq (a • A + b • B) a b 0 (by linarith) (by simp)
        exact ⟨by linarith, by linarith, eγ⟩
      · rintro ⟨hα, hβ, hγ0⟩
        refine ⟨α_fn p, β_fn p, hα, hβ, by dsimp [α_fn]; linarith, ?_⟩
        have hp := hRecon p
        rw [hγ0, zero_smul, add_zero] at hp
        exact hp
    have hSegBC : ∀ p : ℝ × ℝ, p ∈ segment ℝ B C ↔ α_fn p = 0 ∧ 0 ≤ β_fn p ∧ 0 ≤ γ_fn p := by
      intro p
      constructor
      · rintro ⟨b, c, hb, hc, hbc, rfl⟩
        obtain ⟨eα, eβ, eγ⟩ := hUniq (b • B + c • C) 0 b c (by linarith) (by simp)
        exact ⟨eα, by linarith, by linarith⟩
      · rintro ⟨hα0, hβ, hγ⟩
        refine ⟨β_fn p, γ_fn p, hβ, hγ, by dsimp [α_fn] at hα0; linarith, ?_⟩
        have hp := hRecon p
        rw [hα0, zero_smul, zero_add] at hp
        exact hp
    have hSegCA : ∀ p : ℝ × ℝ, p ∈ segment ℝ C A ↔ 0 ≤ α_fn p ∧ β_fn p = 0 ∧ 0 ≤ γ_fn p := by
      intro p
      constructor
      · rintro ⟨c, a, hc, ha, hca, rfl⟩
        have hp_eq : c • C + a • A = a • A + (0 : ℝ) • B + c • C := by
          ext <;> dsimp <;> ring
        obtain ⟨eα, eβ, eγ⟩ := hUniq (c • C + a • A) a 0 c (by linarith) hp_eq
        exact ⟨by linarith, eβ, by linarith⟩
      · rintro ⟨hα, hβ0, hγ⟩
        refine ⟨γ_fn p, α_fn p, hγ, hα, by dsimp [α_fn]; linarith, ?_⟩
        have hp := hRecon p
        rw [hβ0, zero_smul, add_zero, add_comm] at hp
        exact hp
    have hIntFn : ∀ p : ℝ × ℝ, p ∈ triInt2D T ↔ 0 < α_fn p ∧ 0 < β_fn p ∧ 0 < γ_fn p := by
      intro p
      change p ∈ triHull2D T ∧ p ∉ (segment ℝ A B ∪ segment ℝ B C) ∪ segment ℝ C A ↔ _
      rw [hHullFn p, Set.mem_union, Set.mem_union, hSegAB p, hSegBC p, hSegCA p]
      constructor
      · rintro ⟨⟨hα, hβ, hγ⟩, hnot⟩
        refine ⟨lt_of_le_of_ne hα fun h0 => hnot (Or.inl (Or.inr ⟨h0.symm, hβ, hγ⟩)),
          lt_of_le_of_ne hβ fun h0 => hnot (Or.inr ⟨hα, h0.symm, hγ⟩),
          lt_of_le_of_ne hγ fun h0 => hnot (Or.inl (Or.inl ⟨hα, hβ, h0.symm⟩))⟩
      · rintro ⟨hα, hβ, hγ⟩
        refine ⟨⟨le_of_lt hα, le_of_lt hβ, le_of_lt hγ⟩, ?_⟩
        rintro ((⟨_, _, hγ0⟩ | ⟨hα0, _, _⟩) | ⟨_, hβ0, _⟩) <;> linarith
    have hContβ : Continuous β_fn := by
      dsimp [β_fn, det2D]
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D
    have hContγ : Continuous γ_fn := by
      dsimp [γ_fn, det2D]
      exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const D
    have hContα : Continuous α_fn :=
      (continuous_const.sub hContβ).sub hContγ
    have hOpenTriInt : IsOpen (triInt2D T) := by
      have hEq : triInt2D T = {p | 0 < α_fn p} ∩ ({p | 0 < β_fn p} ∩ {p | 0 < γ_fn p}) := by
        ext p
        exact hIntFn p
      rw [hEq]
      exact (isOpen_lt continuous_const hContα).inter
        ((isOpen_lt continuous_const hContβ).inter (isOpen_lt continuous_const hContγ))
    have hRayStep : ∀ (p w : ℝ × ℝ), p ∈ interior (triHull2D T) →
        ∃ t : ℝ, 0 < t ∧ p + t • w ∈ triHull2D T := by
      intro p w hp
      have hContR : Continuous (fun t : ℝ => p + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hNhds : (fun t : ℝ => p + t • w) ⁻¹' interior (triHull2D T) ∈ nhds (0 : ℝ) := by
        refine hContR.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
        simpa using hp
      obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
      refine ⟨δ / 2, by linarith, interior_subset (hBall ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have hIntEq : interior (triHull2D T) = triInt2D T := by
      refine Set.Subset.antisymm ?_ (interior_maximal Set.sdiff_subset hOpenTriInt)
      intro p hp
      rw [hIntFn p]
      obtain ⟨t₁, ht₁_pos, ht₁_mem⟩ := hRayStep p (B - A) hp
      obtain ⟨t₂, ht₂_pos, ht₂_mem⟩ := hRayStep p (A - B) hp
      obtain ⟨t₃, ht₃_pos, ht₃_mem⟩ := hRayStep p (A - C) hp
      have heq₁ : p + t₁ • (B - A) = (α_fn p - t₁) • A + (β_fn p + t₁) • B + γ_fn p • C := by
        calc p + t₁ • (B - A)
            = (α_fn p • A + β_fn p • B + γ_fn p • C) + t₁ • (B - A) := by rw [hRecon p]
          _ = (α_fn p - t₁) • A + (β_fn p + t₁) • B + γ_fn p • C := by ext <;> dsimp <;> ring
      have heq₂ : p + t₂ • (A - B) = (α_fn p + t₂) • A + (β_fn p - t₂) • B + γ_fn p • C := by
        calc p + t₂ • (A - B)
            = (α_fn p • A + β_fn p • B + γ_fn p • C) + t₂ • (A - B) := by rw [hRecon p]
          _ = (α_fn p + t₂) • A + (β_fn p - t₂) • B + γ_fn p • C := by ext <;> dsimp <;> ring
      have heq₃ : p + t₃ • (A - C) = (α_fn p + t₃) • A + β_fn p • B + (γ_fn p - t₃) • C := by
        calc p + t₃ • (A - C)
            = (α_fn p • A + β_fn p • B + γ_fn p • C) + t₃ • (A - C) := by rw [hRecon p]
          _ = (α_fn p + t₃) • A + β_fn p • B + (γ_fn p - t₃) • C := by ext <;> dsimp <;> ring
      have h1 := (hUniq _ (α_fn p - t₁) (β_fn p + t₁) (γ_fn p) (by dsimp [α_fn]; ring) heq₁).1
      have h2 := (hUniq _ (α_fn p + t₂) (β_fn p - t₂) (γ_fn p) (by dsimp [α_fn]; ring) heq₂).2.1
      have h3 := (hUniq _ (α_fn p + t₃) (β_fn p) (γ_fn p - t₃) (by dsimp [α_fn]; ring) heq₃).2.2
      have hm1 := (hHullFn _).mp ht₁_mem
      have hm2 := (hHullFn _).mp ht₂_mem
      have hm3 := (hHullFn _).mp ht₃_mem
      exact ⟨by linarith [hm1.1], by linarith [hm2.2.1], by linarith [hm3.2.2]⟩
    have hSqInt : triHull2D T ⊆ closedSquare2 1 →
        ∀ p ∈ interior (triHull2D T), max (|p.1|) (|p.2|) < 1 := by
      intro hSub p hp
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
      have hMemSq : ∀ q : ℝ × ℝ, dist q p < ε → q ∈ closedSquare2 1 :=
        fun q hq => hSub (interior_subset (hBall hq))
      have hε2 : 0 < ε / 2 := by linarith
      have hd1p : dist (p.1 + ε / 2, p.2) p < ε := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp [abs_of_pos hε2]
        linarith
      have hd1m : dist (p.1 - ε / 2, p.2) p < ε := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hsub : p.1 - ε / 2 - p.1 = -(ε / 2) := by ring
        rw [hsub, abs_neg, abs_of_pos hε2]
        simp [le_of_lt hε2]
        linarith
      have hd2p : dist (p.1, p.2 + ε / 2) p < ε := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp [abs_of_pos hε2]
        linarith
      have hd2m : dist (p.1, p.2 - ε / 2) p < ε := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hsub : p.2 - ε / 2 - p.2 = -(ε / 2) := by ring
        rw [hsub, abs_neg, abs_of_pos hε2]
        simp [le_of_lt hε2]
        linarith
      have hq1p := (abs_le.mp (hMemSq _ hd1p).1).2
      have hq1m := (abs_le.mp (hMemSq _ hd1m).1).1
      have hq2p := (abs_le.mp (hMemSq _ hd2p).2).2
      have hq2m := (abs_le.mp (hMemSq _ hd2m).2).1
      exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
        (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hIntEx : interior (triHull2D T) =
        {p : ℝ × ℝ | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
          p = α • A + β • B + γ • C} := by
      rw [hIntEq]
      ext p
      rw [hIntFn p]
      constructor
      · rintro ⟨hα, hβ, hγ⟩
        exact ⟨α_fn p, β_fn p, γ_fn p, hα, hβ, hγ, by dsimp [α_fn]; ring, (hRecon p).symm⟩
      · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩
        obtain ⟨eα, eβ, eγ⟩ := hUniq p α β γ hsum hp
        exact ⟨eα ▸ hα, eβ ▸ hβ, eγ ▸ hγ⟩
    have hPart4 : ∀ p ∈ triHull2D T, p ∉ ({A, B, C} : Set (ℝ × ℝ)) →
        p ∈ interior (triHull2D T) ∨
        p ∈ openSegment ℝ A B ∨
        p ∈ openSegment ℝ A C ∨
        p ∈ openSegment ℝ B C := by
      intro p hp hnotV
      obtain ⟨hα, hβ, hγ⟩ := (hHullFn p).mp hp
      have hsum : α_fn p + β_fn p + γ_fn p = 1 := by dsimp [α_fn]; ring
      rcases lt_or_eq_of_le hα with hα_pos | hα0
      · rcases lt_or_eq_of_le hβ with hβ_pos | hβ0
        · rcases lt_or_eq_of_le hγ with hγ_pos | hγ0
          · left
            rw [hIntEq, hIntFn p]
            exact ⟨hα_pos, hβ_pos, hγ_pos⟩
          · right; left
            refine ⟨α_fn p, β_fn p, hα_pos, hβ_pos, by linarith, ?_⟩
            have hr := hRecon p
            rw [← hγ0, zero_smul, add_zero] at hr
            exact hr
        · rcases lt_or_eq_of_le hγ with hγ_pos | hγ0
          · right; right; left
            refine ⟨α_fn p, γ_fn p, hα_pos, hγ_pos, by linarith, ?_⟩
            have hr := hRecon p
            rw [← hβ0, zero_smul, add_zero] at hr
            exact hr
          · exfalso
            have hα1 : α_fn p = 1 := by linarith
            have hr := (hRecon p).symm
            rw [hα1, ← hβ0, ← hγ0] at hr
            simp at hr
            exact hnotV (Or.inl hr)
      · rcases lt_or_eq_of_le hβ with hβ_pos | hβ0
        · rcases lt_or_eq_of_le hγ with hγ_pos | hγ0
          · right; right; right
            refine ⟨β_fn p, γ_fn p, hβ_pos, hγ_pos, by linarith, ?_⟩
            have hr := hRecon p
            rw [← hα0, zero_smul, zero_add] at hr
            exact hr
          · exfalso
            have hβ1 : β_fn p = 1 := by linarith
            have hr := (hRecon p).symm
            rw [← hα0, hβ1, ← hγ0] at hr
            simp at hr
            exact hnotV (Or.inr (Or.inl hr))
        · exfalso
          have hγ1 : γ_fn p = 1 := by linarith
          have hr := (hRecon p).symm
          rw [← hα0, ← hβ0, hγ1] at hr
          simp at hr
          exact hnotV (Or.inr (Or.inr hr))
    have hPosSupp : ∀ (p : ℝ × ℝ) (S : Set (ℝ × ℝ)),
        S ⊆ {A, B, C} → p ∈ convexHull ℝ S →
        (0 < α_fn p → A ∈ S) ∧ (0 < β_fn p → B ∈ S) ∧ (0 < γ_fn p → C ∈ S) := by
      intro p S hS hpS
      refine ⟨?_, ?_, ?_⟩
      · intro hα_pos
        by_contra hnotA
        have hSubBC : S ⊆ {B, C} := by
          intro x hx
          rcases hS hx with rfl | hBC
          · exact absurd hx hnotA
          · exact hBC
        have hpBC : p ∈ segment ℝ B C := by
          rw [← @convexHull_pair ℝ (ℝ × ℝ) _ _ _ _ _ B C]
          exact convexHull_mono hSubBC hpS
        have hα0 := ((hSegBC p).mp hpBC).1
        linarith
      · intro hβ_pos
        by_contra hnotB
        have hSubCA : S ⊆ {C, A} := by
          intro x hx
          rcases hS hx with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd hx hnotB
          · exact Or.inl rfl
        have hpCA : p ∈ segment ℝ C A := by
          rw [← @convexHull_pair ℝ (ℝ × ℝ) _ _ _ _ _ C A]
          exact convexHull_mono hSubCA hpS
        have hβ0 := ((hSegCA p).mp hpCA).2.1
        linarith
      · intro hγ_pos
        by_contra hnotC
        have hSubAB : S ⊆ {A, B} := by
          intro x hx
          rcases hS hx with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hx hnotC
        have hpAB : p ∈ segment ℝ A B := by
          rw [← @convexHull_pair ℝ (ℝ × ℝ) _ _ _ _ _ A B]
          exact convexHull_mono hSubAB hpS
        have hγ0 := ((hSegAB p).mp hpAB).2.2
        linarith
    have hSuppInt : ∀ p ∈ interior (triHull2D T), ∀ S : Set (ℝ × ℝ),
        S ⊆ {A, B, C} → p ∈ convexHull ℝ S → ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
      intro p hp S hS hpS x hx
      rw [hIntEq, hIntFn p] at hp
      obtain ⟨sA, sB, sC⟩ := hPosSupp p S hS hpS
      rcases hx with rfl | rfl | rfl
      · exact sA hp.1
      · exact sB hp.2.1
      · exact sC hp.2.2
    have hSuppEdge : ∀ e_X ∈ ({A, B, C} : Set (ℝ × ℝ)),
        ∀ e_Y ∈ ({A, B, C} : Set (ℝ × ℝ)),
        e_X ≠ e_Y → ∀ p ∈ openSegment ℝ e_X e_Y, ∀ S : Set (ℝ × ℝ),
          S ⊆ {A, B, C} → p ∈ convexHull ℝ S → e_X ∈ S ∧ e_Y ∈ S := by
      intro e_X hX e_Y hY hXY p hp S hS hpS
      rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
      obtain ⟨sA, sB, sC⟩ := hPosSupp (a • e_X + b • e_Y) S hS hpS
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact absurd rfl hXY
      · obtain ⟨eα, eβ, _⟩ := hUniq (a • A + b • B) a b 0 (by linarith) (by simp)
        exact ⟨sA (by linarith), sB (by linarith)⟩
      · obtain ⟨eα, _, eγ⟩ := hUniq (a • A + b • C) a 0 b (by linarith) (by ext <;> dsimp <;> ring)
        exact ⟨sA (by linarith), sC (by linarith)⟩
      · obtain ⟨eα, eβ, _⟩ := hUniq (a • B + b • A) b a 0 (by linarith) (by ext <;> dsimp <;> ring)
        exact ⟨sB (by linarith), sA (by linarith)⟩
      · exact absurd rfl hXY
      · obtain ⟨_, eβ, eγ⟩ := hUniq (a • B + b • C) 0 a b (by linarith) (by simp)
        exact ⟨sB (by linarith), sC (by linarith)⟩
      · obtain ⟨eα, _, eγ⟩ := hUniq (a • C + b • A) b 0 a (by linarith) (by ext <;> dsimp <;> ring)
        exact ⟨sC (by linarith), sA (by linarith)⟩
      · obtain ⟨_, eβ, eγ⟩ := hUniq (a • C + b • B) 0 b a (by linarith) (by ext <;> dsimp <;> ring)
        exact ⟨sC (by linarith), sB (by linarith)⟩
      · exact absurd rfl hXY
    have hAffRet : ∀ Δ : R3 × R3 × R3, crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) ≠ 0 →
        ∃ (L_T : (ℝ × ℝ) →ᵃ[ℝ] R3) (π_T : R3 →ᵃ[ℝ] (ℝ × ℝ)),
          (∀ p : ℝ × ℝ, π_T (L_T p) = p) ∧
          (∀ α β γ : ℝ, α + β + γ = 1 →
            L_T (α • A + β • B + γ • C) = α • Δ.1 + β • Δ.2.1 + γ • Δ.2.2) ∧
          L_T A = Δ.1 ∧ L_T B = Δ.2.1 ∧ L_T C = Δ.2.2 ∧
          Set.range L_T = {y : R3 | inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)) (y - Δ.1) = 0} := by
      intro Δ hn_ne
      let u : R3 := Δ.2.1 - Δ.1
      let v : R3 := Δ.2.2 - Δ.1
      let n_Δ : R3 := crossR3 u v
      let N : ℝ := inner ℝ n_Δ n_Δ
      have hN_ne : N ≠ 0 := by
        dsimp [N]
        exact inner_self_eq_zero.not.mpr hn_ne
      let φ_L : (ℝ × ℝ) →ₗ[ℝ] R3 := {
        toFun := fun h => (det2D h (C - A) / D) • u + (det2D (B - A) h / D) • v
        map_add' := fun h₁ h₂ => by
          have d1 : det2D (h₁ + h₂) (C - A) = det2D h₁ (C - A) + det2D h₂ (C - A) := by
            dsimp [det2D]; ring
          have d2 : det2D (B - A) (h₁ + h₂) = det2D (B - A) h₁ + det2D (B - A) h₂ := by
            dsimp [det2D]; ring
          rw [d1, d2, add_div, add_div, add_smul, add_smul]
          abel
        map_smul' := fun r h => by
          have d1 : det2D (r • h) (C - A) = r * det2D h (C - A) := by dsimp [det2D]; ring
          have d2 : det2D (B - A) (r • h) = r * det2D (B - A) h := by dsimp [det2D]; ring
          simp only [d1, d2, RingHom.id_apply, mul_div_assoc, mul_smul, smul_add]
      }
      let L_T : (ℝ × ℝ) →ᵃ[ℝ] R3 := {
        toFun := fun p => Δ.1 + φ_L (p - A)
        linear := φ_L
        map_vadd' := fun p h => by
          dsimp
          rw [show h + p - A = h + (p - A) by abel, map_add]
          abel
      }
      let φ_π : R3 →ₗ[ℝ] (ℝ × ℝ) := {
        toFun := fun w =>
          (inner ℝ (crossR3 w v) n_Δ / N) • (B - A) +
          (inner ℝ (crossR3 u w) n_Δ / N) • (C - A)
        map_add' := fun w₁ w₂ => by
          have hc1 : crossR3 (w₁ + w₂) v = crossR3 w₁ v + crossR3 w₂ v := by
            ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
          have hc2 : crossR3 u (w₁ + w₂) = crossR3 u w₁ + crossR3 u w₂ := by
            ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
          rw [hc1, hc2, inner_add_left, inner_add_left, add_div, add_div, add_smul, add_smul]
          abel
        map_smul' := fun r w => by
          have hc1 : crossR3 (r • w) v = r • crossR3 w v := by
            ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
          have hc2 : crossR3 u (r • w) = r • crossR3 u w := by
            ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
          simp only [hc1, hc2, real_inner_smul_left, RingHom.id_apply, mul_div_assoc,
            mul_smul, smul_add]
      }
      let π_T : R3 →ᵃ[ℝ] (ℝ × ℝ) := {
        toFun := fun y => A + φ_π (y - Δ.1)
        linear := φ_π
        map_vadd' := fun y w => by
          dsimp
          rw [show w + y - Δ.1 = w + (y - Δ.1) by abel, map_add]
          abel
      }
      have hL_formula : ∀ p : ℝ × ℝ, L_T p = α_fn p • Δ.1 + β_fn p • Δ.2.1 + γ_fn p • Δ.2.2 := by
        intro p
        change Δ.1 + (β_fn p • (Δ.2.1 - Δ.1) + γ_fn p • (Δ.2.2 - Δ.1)) =
          (1 - β_fn p - γ_fn p) • Δ.1 + β_fn p • Δ.2.1 + γ_fn p • Δ.2.2
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hL_bary : ∀ α β γ : ℝ, α + β + γ = 1 →
          L_T (α • A + β • B + γ • C) = α • Δ.1 + β • Δ.2.1 + γ • Δ.2.2 := by
        intro α β γ hsum
        obtain ⟨eα, eβ, eγ⟩ := hUniq (α • A + β • B + γ • C) α β γ hsum rfl
        rw [hL_formula, eα, eβ, eγ]
      have hLA : L_T A = Δ.1 := by
        simpa using hL_bary 1 0 0 (by norm_num)
      have hLB : L_T B = Δ.2.1 := by
        simpa using hL_bary 0 1 0 (by norm_num)
      have hLC : L_T C = Δ.2.2 := by
        simpa using hL_bary 0 0 1 (by norm_num)
      have hLeftInv : ∀ p : ℝ × ℝ, π_T (L_T p) = p := by
        intro p
        change A + φ_π ((Δ.1 + φ_L (p - A)) - Δ.1) = p
        rw [add_sub_cancel_left]
        have hw : φ_L (p - A) = β_fn p • u + γ_fn p • v := rfl
        rw [hw]
        have hc1 : crossR3 (β_fn p • u + γ_fn p • v) v = β_fn p • n_Δ := by
          ext i; fin_cases i <;> simp [n_Δ, crossR3, BraidClosure.mkR3] <;> ring
        have hc2 : crossR3 u (β_fn p • u + γ_fn p • v) = γ_fn p • n_Δ := by
          ext i; fin_cases i <;> simp [n_Δ, crossR3, BraidClosure.mkR3] <;> ring
        change A + ((inner ℝ (crossR3 (β_fn p • u + γ_fn p • v) v) n_Δ / N) • (B - A) +
          (inner ℝ (crossR3 u (β_fn p • u + γ_fn p • v)) n_Δ / N) • (C - A)) = p
        rw [hc1, hc2, real_inner_smul_left, real_inner_smul_left]
        change A + ((β_fn p * N / N) • (B - A) + (γ_fn p * N / N) • (C - A)) = p
        rw [mul_div_cancel_right₀ _ hN_ne, mul_div_cancel_right₀ _ hN_ne]
        calc A + (β_fn p • (B - A) + γ_fn p • (C - A))
            = α_fn p • A + β_fn p • B + γ_fn p • C := by
                dsimp [α_fn]; ext <;> dsimp <;> ring
          _ = p := hRecon p
      have hRange : Set.range L_T = {y : R3 | inner ℝ n_Δ (y - Δ.1) = 0} := by
        ext y
        constructor
        · rintro ⟨p, rfl⟩
          change inner ℝ n_Δ ((Δ.1 + (β_fn p • u + γ_fn p • v)) - Δ.1) = 0
          rw [add_sub_cancel_left, inner_add_right, real_inner_smul_right, real_inner_smul_right]
          have hnu : inner ℝ n_Δ u = 0 := by
            rw [PiLp.inner_apply, Fin.sum_univ_three]
            simp [n_Δ, crossR3, BraidClosure.mkR3]
            ring
          have hnv : inner ℝ n_Δ v = 0 := by
            rw [PiLp.inner_apply, Fin.sum_univ_three]
            simp [n_Δ, crossR3, BraidClosure.mkR3]
            ring
          rw [hnu, hnv]
          ring
        · intro hy
          change inner ℝ n_Δ (y - Δ.1) = 0 at hy
          refine ⟨π_T y, ?_⟩
          let w : R3 := y - Δ.1
          let s₁ : ℝ := inner ℝ (crossR3 w v) n_Δ / N
          let s₂ : ℝ := inner ℝ (crossR3 u w) n_Δ / N
          have hπ_eq : π_T y = (1 - s₁ - s₂) • A + s₁ • B + s₂ • C := by
            change A + (s₁ • (B - A) + s₂ • (C - A)) = _
            ext <;> dsimp <;> ring
          rw [hπ_eq, hL_bary (1 - s₁ - s₂) s₁ s₂ (by ring)]
          have hLagrange : N • w =
              inner ℝ (crossR3 w v) n_Δ • u +
              inner ℝ (crossR3 u w) n_Δ • v +
              inner ℝ n_Δ w • n_Δ := by
            ext i
            fin_cases i <;> {
              simp only [N, n_Δ, crossR3, BraidClosure.mkR3, PiLp.inner_apply, Fin.sum_univ_three,
                PiLp.add_apply, PiLp.smul_apply, Real.inner_apply, smul_eq_mul]
              simp
              ring
            }
          have hw_span : w = s₁ • u + s₂ • v := by
            have hy' : inner ℝ n_Δ w = 0 := hy
            rw [hy', zero_smul, add_zero] at hLagrange
            calc w = N⁻¹ • (N • w) := by rw [inv_smul_smul₀ hN_ne]
              _ = N⁻¹ • (inner ℝ (crossR3 w v) n_Δ • u + inner ℝ (crossR3 u w) n_Δ • v) := by
                  rw [hLagrange]
              _ = s₁ • u + s₂ • v := by
                  dsimp [s₁, s₂]
                  rw [smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]
          calc (1 - s₁ - s₂) • Δ.1 + s₁ • Δ.2.1 + s₂ • Δ.2.2
              = Δ.1 + (s₁ • u + s₂ • v) := by
                  dsimp [u, v]
                  ext i
                  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                  ring
            _ = Δ.1 + (y - Δ.1) := by rw [← hw_span]
            _ = y := add_sub_cancel _ _
      exact ⟨L_T, π_T, hLeftInv, hL_bary, hLA, hLB, hLC, hRange⟩
    exact ⟨hHullEx, hIntEq, hSqInt, hIntEx, hPart4, hSuppInt, hSuppEdge, hAffRet⟩
  
  have hMemAll : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4, τ ∈ allCrossTriIndices m := by
    rintro ⟨⟨ix, iy⟩, q⟩
    simp only [allCrossTriIndices, List.mem_flatMap, List.mem_map]
    exact ⟨ix, List.mem_finRange ix, iy, List.mem_finRange iy, q, List.mem_finRange q, rfl⟩
  have hT_mem : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      crossDomTri2D m τ ∈ crossedGridTris m :=
    fun τ => List.mem_map_of_mem (hMemAll τ)
  have hDetPos : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      0 < det2D ((crossDomTri2D m τ).2.1 - (crossDomTri2D m τ).1)
                ((crossDomTri2D m τ).2.2 - (crossDomTri2D m τ).1) :=
    fun τ => hSqTri.1 _ (hT_mem τ)
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
  have hGridComb :
      (allCrossTriIndices m).Nodup ∧
      (∀ τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        ({(crossDomTri2D m τ₁).1, (crossDomTri2D m τ₁).2.1, (crossDomTri2D m τ₁).2.2} : Set (ℝ × ℝ)) ⊆
          {(crossDomTri2D m τ₂).1, (crossDomTri2D m τ₂).2.1, (crossDomTri2D m τ₂).2.2} →
        τ₁ = τ₂) ∧
      (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        |(crossDomTri2D m τ).1.1| < 1 ∧ |(crossDomTri2D m τ).1.2| < 1) ∧
      (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        (crossDomTri2D m τ).2.1 ≠ (crossDomTri2D m τ).2.2) ∧
      (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        ∀ p₀ ∈ openSegment ℝ (crossDomTri2D m τ).2.1 (crossDomTri2D m τ).2.2,
          (max (|p₀.1|) (|p₀.2|) = 1 ↔ isBdryCrossTri m τ) ∧
          (isBdryCrossTri m τ →
            |p₀.1| ≠ |p₀.2| ∧
            ∀ τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
              ({(crossDomTri2D m τ).2.1, (crossDomTri2D m τ).2.2} : Set (ℝ × ℝ)) ⊆
                {(crossDomTri2D m τ').1, (crossDomTri2D m τ').2.1, (crossDomTri2D m τ').2.2} →
              τ' = τ)) ∧
      (∀ τ₀ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        let T₀ := crossDomTri2D m τ₀
        ∀ p₀ : ℝ × ℝ,
          (p₀ ∈ openSegment ℝ T₀.1 T₀.2.1 ∨
           p₀ ∈ openSegment ℝ T₀.1 T₀.2.2 ∨
           (¬ isBdryCrossTri m τ₀ ∧ p₀ ∈ openSegment ℝ T₀.2.1 T₀.2.2)) →
          ∃ τ_a τ_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
            τ_a ≠ τ_b ∧
            ∃ e_X e_Y p_Za p_Zb : ℝ × ℝ,
              let T_a := crossDomTri2D m τ_a
              let T_b := crossDomTri2D m τ_b
              e_X ≠ e_Y ∧
              p₀ ∈ openSegment ℝ e_X e_Y ∧
              ({T_a.1, T_a.2.1, T_a.2.2} : Set (ℝ × ℝ)) = {e_X, e_Y, p_Za} ∧
              ({T_b.1, T_b.2.1, T_b.2.2} : Set (ℝ × ℝ)) = {e_X, e_Y, p_Zb} ∧
              (¬ isBdryCrossTri m τ_a ∨ e_X = T_a.1 ∨ e_Y = T_a.1) ∧
              (¬ isBdryCrossTri m τ_b ∨ e_X = T_b.1 ∨ e_Y = T_b.1) ∧
              0 < det2D (e_Y - e_X) (p_Za - e_X) ∧
              det2D (e_Y - e_X) (p_Zb - e_X) < 0 ∧
              (∀ τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
                ({e_X, e_Y} : Set (ℝ × ℝ)) ⊆
                  {(crossDomTri2D m τ').1, (crossDomTri2D m τ').2.1, (crossDomTri2D m τ').2.2} ↔
                  τ' = τ_a ∨ τ' = τ_b)) := by
    have hNodup : (allCrossTriIndices m).Nodup := by
      dsimp only [allCrossTriIndices]
      rw [List.nodup_flatMap]
      refine ⟨fun ix _ => ?_,
        (List.nodup_finRange (2 * m)).pairwise_of_forall_ne fun ix₁ _ ix₂ _ hne => ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun iy _ => (List.nodup_finRange 4).map fun q₁ q₂ h => (Prod.ext_iff.mp h).2,
          (List.nodup_finRange (2 * m)).pairwise_of_forall_ne fun iy₁ _ iy₂ _ hne => ?_⟩
        rw [Function.onFun, List.disjoint_left]
        intro τ h₁ h₂
        rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩
        rcases List.mem_map.mp h₂ with ⟨_, _, hEq⟩
        exact hne (congrArg (fun x => x.1.2) hEq).symm
      · rw [Function.onFun, List.disjoint_left]
        intro τ h₁ h₂
        simp only [List.mem_flatMap, List.mem_map] at h₁ h₂
        rcases h₁ with ⟨_, _, _, _, rfl⟩
        rcases h₂ with ⟨_, _, _, _, hEq⟩
        exact hne (congrArg (fun x => x.1.1) hEq).symm
    have hScaleC : ∀ c : Fin (2 * m) × Fin (2 * m),
        (2 * (m : ℝ)) * ((sqCenterNom2D m c).1 + 1) = ((2 * c.1.val + 1 : ℕ) : ℝ) ∧
        (2 * (m : ℝ)) * ((sqCenterNom2D m c).2 + 1) = ((2 * c.2.val + 1 : ℕ) : ℝ) := by
      intro c
      constructor <;> {
        dsimp [sqCenterNom2D]
        push_cast
        field_simp [hm_ne]
        ring
      }
    have hScaleG : ∀ u : GridVert m,
        (2 * (m : ℝ)) * ((gridVertNom2D m u).1 + 1) = ((2 * u.1.val : ℕ) : ℝ) ∧
        (2 * (m : ℝ)) * ((gridVertNom2D m u).2 + 1) = ((2 * u.2.val : ℕ) : ℝ) := by
      intro u
      constructor <;> {
        dsimp [gridVertNom2D]
        push_cast
        field_simp [hm_ne]
        ring
      }
    have hNeCG : ∀ (c : Fin (2 * m) × Fin (2 * m)) (u : GridVert m),
        sqCenterNom2D m c ≠ gridVertNom2D m u := by
      intro c u hEq
      have h1 : ((2 * c.1.val + 1 : ℕ) : ℝ) = ((2 * u.1.val : ℕ) : ℝ) := by
        rw [← (hScaleC c).1, ← (hScaleG u).1, hEq]
      have h1n : 2 * c.1.val + 1 = 2 * u.1.val := Nat.cast_inj.mp h1
      omega
    have hInjC : Function.Injective (sqCenterNom2D m) := by
      intro c₁ c₂ hEq
      have h1 : 2 * c₁.1.val + 1 = 2 * c₂.1.val + 1 :=
        Nat.cast_inj.mp (by rw [← (hScaleC c₁).1, ← (hScaleC c₂).1, hEq])
      have h2 : 2 * c₁.2.val + 1 = 2 * c₂.2.val + 1 :=
        Nat.cast_inj.mp (by rw [← (hScaleC c₁).2, ← (hScaleC c₂).2, hEq])
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hInjG : Function.Injective (gridVertNom2D m) := by
      intro u₁ u₂ hEq
      have h1 : 2 * u₁.1.val = 2 * u₂.1.val :=
        Nat.cast_inj.mp (by rw [← (hScaleG u₁).1, ← (hScaleG u₂).1, hEq])
      have h2 : 2 * u₁.2.val = 2 * u₂.2.val :=
        Nat.cast_inj.mp (by rw [← (hScaleG u₁).2, ← (hScaleG u₂).2, hEq])
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hCenterCoord : ∀ i : Fin (2 * m), |-1 + ((i.val : ℝ) + 1 / 2) / (m : ℝ)| < 1 := by
      intro i
      have hi_lo : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have hi_hi : (i.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast i.isLt
      have hdiv_pos : 0 < ((i.val : ℝ) + 1 / 2) / (m : ℝ) :=
        div_pos (by linarith) hm_rpos
      have hdiv_lt : ((i.val : ℝ) + 1 / 2) / (m : ℝ) < 2 :=
        (div_lt_iff₀ hm_rpos).mpr (by linarith)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hCenterInt : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        |(crossDomTri2D m τ).1.1| < 1 ∧ |(crossDomTri2D m τ).1.2| < 1 :=
      fun τ => ⟨hCenterCoord τ.1.1, hCenterCoord τ.1.2⟩
    have hSVNe : ∀ (c : Fin (2 * m) × Fin (2 * m)) (q : Fin 4),
        (sqSideVerts m c q).1 ≠ (sqSideVerts m c q).2 := by
      intro c ⟨qv, hq⟩
      interval_cases qv <;> simp [sqSideVerts, Prod.ext_iff, Fin.ext_iff]
    have hBaseNe : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        (crossDomTri2D m τ).2.1 ≠ (crossDomTri2D m τ).2.2 :=
      fun τ hEq => hSVNe τ.1 τ.2 (hInjG hEq)
    have hPairSub : ∀ {α : Type} {a b c d : α},
        a ≠ b → ({a, b} : Set α) ⊆ {c, d} → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
      intro α a b c d hab hsub
      have ha := hsub (Or.inl rfl)
      have hb := hsub (Or.inr rfl)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hab
    have hGridEdgeClass : ∀ τ τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        ({(crossDomTri2D m τ).2.1, (crossDomTri2D m τ).2.2} : Set (ℝ × ℝ)) ⊆
          {(crossDomTri2D m τ').1, (crossDomTri2D m τ').2.1, (crossDomTri2D m τ').2.2} →
        τ' = τ ∨
          ((τ.2.val = 0 ∧ τ'.2.val = 2 ∧ τ'.1.1 = τ.1.1 ∧ τ'.1.2.val + 1 = τ.1.2.val) ∨
           (τ.2.val = 1 ∧ τ'.2.val = 3 ∧ τ'.1.1.val = τ.1.1.val + 1 ∧ τ'.1.2 = τ.1.2) ∨
           (τ.2.val = 2 ∧ τ'.2.val = 0 ∧ τ'.1.1 = τ.1.1 ∧ τ'.1.2.val = τ.1.2.val + 1) ∨
           (τ.2.val = 3 ∧ τ'.2.val = 1 ∧ τ'.1.1.val + 1 = τ.1.1.val ∧ τ'.1.2 = τ.1.2)) := by
      rintro ⟨⟨ix, iy⟩, ⟨qv, hq⟩⟩ ⟨⟨ix', iy'⟩, ⟨q'v, hq'⟩⟩ hsub
      let sv := sqSideVerts m (ix, iy) ⟨qv, hq⟩
      let sv' := sqSideVerts m (ix', iy') ⟨q'v, hq'⟩
      have h1 := hsub (Or.inl rfl)
      have h2 := hsub (Or.inr rfl)
      have h1' : sv.1 ∈ ({sv'.1, sv'.2} : Set (GridVert m)) := by
        rcases h1 with hC | hG1 | hG2
        · exact absurd hC.symm (hNeCG (ix', iy') sv.1)
        · exact Or.inl (hInjG hG1)
        · exact Or.inr (hInjG hG2)
      have h2' : sv.2 ∈ ({sv'.1, sv'.2} : Set (GridVert m)) := by
        rcases h2 with hC | hG1 | hG2
        · exact absurd hC.symm (hNeCG (ix', iy') sv.2)
        · exact Or.inl (hInjG hG1)
        · exact Or.inr (hInjG hG2)
      have hSubSV : ({sv.1, sv.2} : Set (GridVert m)) ⊆ {sv'.1, sv'.2} := by
        rintro x (rfl | rfl)
        · exact h1'
        · exact h2'
      rcases hPairSub (hSVNe (ix, iy) ⟨qv, hq⟩) hSubSV with ⟨heq1, heq2⟩ | ⟨hrev1, hrev2⟩
      · left
        dsimp only [sv, sv'] at heq1 heq2
        interval_cases qv <;> interval_cases q'v <;>
          simp [sqSideVerts, Prod.ext_iff, Fin.ext_iff] at heq1 heq2 ⊢ <;> omega
      · right
        dsimp only [sv, sv'] at hrev1 hrev2
        interval_cases qv <;> interval_cases q'v <;>
          simp [sqSideVerts, Prod.ext_iff, Fin.ext_iff] at hrev1 hrev2 ⊢ <;> omega
    have hVertSubInj : ∀ τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        ({(crossDomTri2D m τ₁).1, (crossDomTri2D m τ₁).2.1, (crossDomTri2D m τ₁).2.2} : Set (ℝ × ℝ)) ⊆
          {(crossDomTri2D m τ₂).1, (crossDomTri2D m τ₂).2.1, (crossDomTri2D m τ₂).2.2} →
        τ₁ = τ₂ := by
      intro τ₁ τ₂ hsub
      have hc_mem := hsub (Or.inl rfl)
      have hc_eq : τ₁.1 = τ₂.1 := by
        rcases hc_mem with hC | hG1 | hG2
        · exact hInjC hC
        · exact absurd hG1 (hNeCG τ₁.1 _)
        · exact absurd hG2 (hNeCG τ₁.1 _)
      have hsub23 : ({(crossDomTri2D m τ₁).2.1, (crossDomTri2D m τ₁).2.2} : Set (ℝ × ℝ)) ⊆
          {(crossDomTri2D m τ₂).1, (crossDomTri2D m τ₂).2.1, (crossDomTri2D m τ₂).2.2} := by
        rintro x (rfl | rfl)
        · exact hsub (Or.inr (Or.inl rfl))
        · exact hsub (Or.inr (Or.inr rfl))
      rcases hGridEdgeClass τ₁ τ₂ hsub23 with hEq | hAdj
      · exact hEq.symm
      · exfalso
        have hx : τ₂.1.1.val = τ₁.1.1.val := by rw [hc_eq]
        have hy : τ₂.1.2.val = τ₁.1.2.val := by rw [hc_eq]
        rcases hAdj with ⟨_, _, _, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h, _⟩ <;> omega
    have hGridCoordBounds : ∀ k : Fin (2 * m + 1),
        -1 ≤ -1 + (k.val : ℝ) / (m : ℝ) ∧
        -1 + (k.val : ℝ) / (m : ℝ) ≤ 1 ∧
        (-1 + (k.val : ℝ) / (m : ℝ) = -1 ↔ k.val = 0) ∧
        (-1 + (k.val : ℝ) / (m : ℝ) = 1 ↔ k.val = 2 * m) := by
      intro k
      have hk_lo : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
      have hk_le_nat : k.val ≤ 2 * m := Nat.le_of_lt_succ k.isLt
      have hk_hi : (k.val : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk_le_nat
      have hd_lo : 0 ≤ (k.val : ℝ) / (m : ℝ) := div_nonneg hk_lo (le_of_lt hm_rpos)
      have hd_hi : (k.val : ℝ) / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_rpos).mpr (by linarith)
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · constructor
        · intro h
          have h0 : (k.val : ℝ) / (m : ℝ) = 0 := by linarith
          have hk0 : (k.val : ℝ) = 0 := by
            rcases div_eq_zero_iff.mp h0 with h1 | h2
            · exact h1
            · exact absurd h2 hm_ne
          exact Nat.cast_eq_zero.mp hk0
        · intro hk0
          rw [hk0]; simp
      · constructor
        · intro h
          have h2 : (k.val : ℝ) / (m : ℝ) = 2 := by linarith
          have hk2 : (k.val : ℝ) = ((2 * m : ℕ) : ℝ) := by
            have hm2 := (div_eq_iff hm_ne).mp h2
            push_cast; linarith
          exact Nat.cast_inj.mp hk2
        · intro hk2
          rw [hk2]; push_cast; field_simp [hm_ne]; ring
    have hConvExt : ∀ {a b x₁ x₂ : ℝ},
        0 < a → 0 < b → a + b = 1 → -1 ≤ x₁ → x₁ ≤ 1 → -1 ≤ x₂ → x₂ ≤ 1 →
        |(a * x₁ + b * x₂)| ≤ 1 ∧
        (a * x₁ + b * x₂ = -1 ↔ x₁ = -1 ∧ x₂ = -1) ∧
        (a * x₁ + b * x₂ = 1 ↔ x₁ = 1 ∧ x₂ = 1) := by
      intro a b x₁ x₂ ha hb hab hx1_lo hx1_hi hx2_lo hx2_hi
      have hlo : -1 ≤ a * x₁ + b * x₂ := by
        have h1 : 0 ≤ a * (x₁ + 1) := mul_nonneg (le_of_lt ha) (by linarith)
        have h2 : 0 ≤ b * (x₂ + 1) := mul_nonneg (le_of_lt hb) (by linarith)
        linarith
      have hhi : a * x₁ + b * x₂ ≤ 1 := by
        have h1 : 0 ≤ a * (1 - x₁) := mul_nonneg (le_of_lt ha) (by linarith)
        have h2 : 0 ≤ b * (1 - x₂) := mul_nonneg (le_of_lt hb) (by linarith)
        linarith
      refine ⟨abs_le.mpr ⟨hlo, hhi⟩, ?_, ?_⟩
      · constructor
        · intro heq
          have h1 : 0 ≤ a * (x₁ + 1) := mul_nonneg (le_of_lt ha) (by linarith)
          have h2 : 0 ≤ b * (x₂ + 1) := mul_nonneg (le_of_lt hb) (by linarith)
          have hsum0 : a * (x₁ + 1) + b * (x₂ + 1) = 0 := by linarith
          have ha0 : a * (x₁ + 1) = 0 := by linarith
          have hb0 : b * (x₂ + 1) = 0 := by linarith
          have hx1 : x₁ + 1 = 0 := (mul_eq_zero.mp ha0).resolve_left (ne_of_gt ha)
          have hx2 : x₂ + 1 = 0 := (mul_eq_zero.mp hb0).resolve_left (ne_of_gt hb)
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨rfl, rfl⟩; linarith
      · constructor
        · intro heq
          have h1 : 0 ≤ a * (1 - x₁) := mul_nonneg (le_of_lt ha) (by linarith)
          have h2 : 0 ≤ b * (1 - x₂) := mul_nonneg (le_of_lt hb) (by linarith)
          have hsum0 : a * (1 - x₁) + b * (1 - x₂) = 0 := by linarith
          have ha0 : a * (1 - x₁) = 0 := by linarith
          have hb0 : b * (1 - x₂) = 0 := by linarith
          have hx1 : 1 - x₁ = 0 := (mul_eq_zero.mp ha0).resolve_left (ne_of_gt ha)
          have hx2 : 1 - x₂ = 0 := (mul_eq_zero.mp hb0).resolve_left (ne_of_gt hb)
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨rfl, rfl⟩; linarith
    have hBdryUniq : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        isBdryCrossTri m τ →
        ∀ τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
          ({(crossDomTri2D m τ).2.1, (crossDomTri2D m τ).2.2} : Set (ℝ × ℝ)) ⊆
            {(crossDomTri2D m τ').1, (crossDomTri2D m τ').2.1, (crossDomTri2D m τ').2.2} →
          τ' = τ := by
      rintro ⟨⟨ix, iy⟩, ⟨qv, hq⟩⟩ hBdry τ' hsub'
      rcases hGridEdgeClass ((ix, iy), ⟨qv, hq⟩) τ' hsub' with hEq | hAdj
      · exact hEq
      · exfalso
        have hix_lt := ix.isLt
        have hiy_lt := iy.isLt
        have hix'_lt := τ'.1.1.isLt
        have hiy'_lt := τ'.1.2.isLt
        interval_cases qv <;>
          simp [isBdryCrossTri, sqSideVerts] at hBdry hAdj <;> omega
    have hBdryOpenEdge : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        ∀ p₀ ∈ openSegment ℝ (crossDomTri2D m τ).2.1 (crossDomTri2D m τ).2.2,
          (max (|p₀.1|) (|p₀.2|) = 1 ↔ isBdryCrossTri m τ) ∧
          (isBdryCrossTri m τ →
            |p₀.1| ≠ |p₀.2| ∧
            ∀ τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
              ({(crossDomTri2D m τ).2.1, (crossDomTri2D m τ).2.2} : Set (ℝ × ℝ)) ⊆
                {(crossDomTri2D m τ').1, (crossDomTri2D m τ').2.1, (crossDomTri2D m τ').2.2} →
              τ' = τ) := by
      intro τ p₀ hp₀
      rcases hp₀ with ⟨a, b, ha, hb, hab, rfl⟩
      let sv := sqSideVerts m τ.1 τ.2
      let p := a • (crossDomTri2D m τ).2.1 + b • (crossDomTri2D m τ).2.2
      obtain ⟨b11_lo, b11_hi, b11_m1, b11_p1⟩ := hGridCoordBounds sv.1.1
      obtain ⟨b21_lo, b21_hi, b21_m1, b21_p1⟩ := hGridCoordBounds sv.2.1
      obtain ⟨b12_lo, b12_hi, b12_m1, b12_p1⟩ := hGridCoordBounds sv.1.2
      obtain ⟨b22_lo, b22_hi, b22_m1, b22_p1⟩ := hGridCoordBounds sv.2.2
      obtain ⟨habs1, hm1_1, hp1_1⟩ := hConvExt ha hb hab b11_lo b11_hi b21_lo b21_hi
      obtain ⟨habs2, hm1_2, hp1_2⟩ := hConvExt ha hb hab b12_lo b12_hi b22_lo b22_hi
      have hp1_eq : p.1 = a * (-1 + (sv.1.1.val : ℝ) / (m : ℝ)) +
          b * (-1 + (sv.2.1.val : ℝ) / (m : ℝ)) := rfl
      have hp2_eq : p.2 = a * (-1 + (sv.1.2.val : ℝ) / (m : ℝ)) +
          b * (-1 + (sv.2.2.val : ℝ) / (m : ℝ)) := rfl
      have hiff1 : |p.1| = 1 ↔
          (sv.1.1.val = 0 ∧ sv.2.1.val = 0) ∨ (sv.1.1.val = 2 * m ∧ sv.2.1.val = 2 * m) := by
        rw [hp1_eq, abs_eq (by norm_num : (0 : ℝ) ≤ 1), or_comm, hm1_1, hp1_1,
          b11_m1, b21_m1, b11_p1, b21_p1]
      have hiff2 : |p.2| = 1 ↔
          (sv.1.2.val = 0 ∧ sv.2.2.val = 0) ∨ (sv.1.2.val = 2 * m ∧ sv.2.2.val = 2 * m) := by
        rw [hp2_eq, abs_eq (by norm_num : (0 : ℝ) ≤ 1), or_comm, hm1_2, hp1_2,
          b12_m1, b22_m1, b12_p1, b22_p1]
      have hmax_iff : max (|p.1|) (|p.2|) = 1 ↔ |p.1| = 1 ∨ |p.2| = 1 := by
        constructor
        · intro hmax
          rcases max_choice (|p.1|) (|p.2|) with h1 | h2
          · exact Or.inl (h1.symm.trans hmax)
          · exact Or.inr (h2.symm.trans hmax)
        · rintro (h1 | h2)
          · exact le_antisymm (max_le habs1 habs2) (h1 ▸ le_max_left _ _)
          · exact le_antisymm (max_le habs1 habs2) (h2 ▸ le_max_right _ _)
      have hMainIff : max (|p.1|) (|p.2|) = 1 ↔ isBdryCrossTri m τ := by
        rw [hmax_iff, hiff1, hiff2]
        exact or_assoc
      refine ⟨hMainIff, ?_⟩
      intro hBdry
      refine ⟨?_, ?_⟩
      · intro hAbsEq
        have hmax1 : max (|p.1|) (|p.2|) = 1 := hMainIff.mpr hBdry
        have hp1_1' : |p.1| = 1 := by
          rw [hAbsEq, max_self] at hmax1
          exact hAbsEq.trans hmax1
        have hp2_1' : |p.2| = 1 := hAbsEq.symm.trans hp1_1'
        have hx_eq : sv.1.1 = sv.2.1 := by
          rcases hiff1.mp hp1_1' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Fin.ext (by omega)
        have hy_eq : sv.1.2 = sv.2.2 := by
          rcases hiff2.mp hp2_1' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact Fin.ext (by omega)
        exact hSVNe τ.1 τ.2 (Prod.ext hx_eq hy_eq)
      · exact hBdryUniq τ hBdry
    have hDetSwap : ∀ A B C : ℝ × ℝ, det2D (C - A) (B - A) = - det2D (B - A) (C - A) := by
      intro A B C; dsimp [det2D]; ring
    have hDetCyc1 : ∀ A B C : ℝ × ℝ, det2D (C - B) (A - B) = det2D (B - A) (C - A) := by
      intro A B C; dsimp [det2D]; ring
    have hDetCyc2 : ∀ A B C : ℝ × ℝ, det2D (B - C) (A - C) = - det2D (B - A) (C - A) := by
      intro A B C; dsimp [det2D]; ring
    have hIntPartner : ∀ τ₀ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
        let T₀ := crossDomTri2D m τ₀
        ∀ p₀ : ℝ × ℝ,
          (p₀ ∈ openSegment ℝ T₀.1 T₀.2.1 ∨
           p₀ ∈ openSegment ℝ T₀.1 T₀.2.2 ∨
           (¬ isBdryCrossTri m τ₀ ∧ p₀ ∈ openSegment ℝ T₀.2.1 T₀.2.2)) →
          ∃ τ_a τ_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
            τ_a ≠ τ_b ∧
            ∃ e_X e_Y p_Za p_Zb : ℝ × ℝ,
              let T_a := crossDomTri2D m τ_a
              let T_b := crossDomTri2D m τ_b
              e_X ≠ e_Y ∧
              p₀ ∈ openSegment ℝ e_X e_Y ∧
              ({T_a.1, T_a.2.1, T_a.2.2} : Set (ℝ × ℝ)) = {e_X, e_Y, p_Za} ∧
              ({T_b.1, T_b.2.1, T_b.2.2} : Set (ℝ × ℝ)) = {e_X, e_Y, p_Zb} ∧
              (¬ isBdryCrossTri m τ_a ∨ e_X = T_a.1 ∨ e_Y = T_a.1) ∧
              (¬ isBdryCrossTri m τ_b ∨ e_X = T_b.1 ∨ e_Y = T_b.1) ∧
              0 < det2D (e_Y - e_X) (p_Za - e_X) ∧
              det2D (e_Y - e_X) (p_Zb - e_X) < 0 ∧
              (∀ τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
                ({e_X, e_Y} : Set (ℝ × ℝ)) ⊆
                  {(crossDomTri2D m τ').1, (crossDomTri2D m τ').2.1, (crossDomTri2D m τ').2.2} ↔
                  τ' = τ_a ∨ τ' = τ_b) := by
      intro τ₀ T₀ p₀ hCases
      rcases hCases with hpR1 | hpR2 | ⟨hNotBdry, hpGrid⟩
      · rcases τ₀ with ⟨c, q⟩
        let q_prev : Fin 4 := ⟨(q.val + 3) % 4, by omega⟩
        let τ_a : (Fin (2 * m) × Fin (2 * m)) × Fin 4 := (c, q)
        let τ_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4 := (c, q_prev)
        have hne_ab : τ_a ≠ τ_b := by
          intro hEq
          have hq_eq : q.val = (q.val + 3) % 4 := congrArg (fun x => x.2.val) hEq
          omega
        let T_a := crossDomTri2D m τ_a
        let T_b := crossDomTri2D m τ_b
        have hTb_match : T_b.1 = T_a.1 ∧ T_b.2.2 = T_a.2.1 := by
          refine ⟨rfl, ?_⟩
          dsimp [T_a, T_b, τ_a, τ_b, q_prev, crossDomTri2D]
          rcases q with ⟨qv, hqv⟩
          interval_cases qv <;> simp [sqSideVerts]
        refine ⟨τ_a, τ_b, hne_ab, T_a.1, T_a.2.1, T_a.2.2, T_b.2.1, ?_, hpR1, rfl, ?_,
          Or.inr (Or.inl rfl), Or.inr (Or.inl hTb_match.1.symm), hDetPos τ_a, ?_, ?_⟩
        · exact hNeCG c _
        · ext x
          rw [hTb_match.1, hTb_match.2]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h => h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)),
            fun h => h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))⟩
        · rw [← hTb_match.1, ← hTb_match.2, hDetSwap]
          linarith [hDetPos τ_b]
        · intro τ'
          constructor
          · intro hsub
            have h1 := hsub (Or.inl rfl)
            have h2 := hsub (Or.inr rfl)
            have hc' : τ'.1 = c := by
              rcases h1 with hC | hG1 | hG2
              · exact (hInjC hC).symm
              · exact absurd hG1 (hNeCG c _)
              · exact absurd hG2 (hNeCG c _)
            have hsv' : (sqSideVerts m c q).1 = (sqSideVerts m τ'.1 τ'.2).1 ∨
                (sqSideVerts m c q).1 = (sqSideVerts m τ'.1 τ'.2).2 := by
              rcases h2 with hC | hG1 | hG2
              · exact absurd hC.symm (hNeCG τ'.1 _)
              · exact Or.inl (hInjG hG1)
              · exact Or.inr (hInjG hG2)
            rcases τ' with ⟨c', ⟨q'v, hq'⟩⟩
            dsimp at hc' hsv'
            subst hc'
            rcases q with ⟨qv, hqv⟩
            dsimp [τ_a, τ_b, q_prev]
            interval_cases qv <;> interval_cases q'v <;>
              simp [sqSideVerts, Prod.ext_iff, Fin.ext_iff] at hsv' ⊢
          · rintro (rfl | rfl)
            · rintro x (rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · rintro x (rfl | rfl)
              · exact Or.inl hTb_match.1.symm
              · exact Or.inr (Or.inr hTb_match.2.symm)
      · rcases τ₀ with ⟨c, q⟩
        let q_next : Fin 4 := ⟨(q.val + 1) % 4, by omega⟩
        let τ_a : (Fin (2 * m) × Fin (2 * m)) × Fin 4 := (c, q_next)
        let τ_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4 := (c, q)
        have hne_ab : τ_a ≠ τ_b := by
          intro hEq
          have hq_eq : (q.val + 1) % 4 = q.val := congrArg (fun x => x.2.val) hEq
          omega
        let T_a := crossDomTri2D m τ_a
        let T_b := crossDomTri2D m τ_b
        have hTa_match : T_a.1 = T_b.1 ∧ T_a.2.1 = T_b.2.2 := by
          refine ⟨rfl, ?_⟩
          dsimp [T_a, T_b, τ_a, τ_b, q_next, crossDomTri2D]
          rcases q with ⟨qv, hqv⟩
          interval_cases qv <;> simp [sqSideVerts]
        refine ⟨τ_a, τ_b, hne_ab, T_b.1, T_b.2.2, T_a.2.2, T_b.2.1, ?_, hpR2, ?_, ?_,
          Or.inr (Or.inl hTa_match.1.symm), Or.inr (Or.inl rfl), ?_, ?_, ?_⟩
        · exact hNeCG c _
        · rw [hTa_match.1, hTa_match.2]
        · ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h => h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)),
            fun h => h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))⟩
        · rw [← hTa_match.1, ← hTa_match.2]
          exact hDetPos τ_a
        · rw [hDetSwap]
          linarith [hDetPos τ_b]
        · intro τ'
          constructor
          · intro hsub
            have h1 := hsub (Or.inl rfl)
            have h2 := hsub (Or.inr rfl)
            have hc' : τ'.1 = c := by
              rcases h1 with hC | hG1 | hG2
              · exact (hInjC hC).symm
              · exact absurd hG1 (hNeCG c _)
              · exact absurd hG2 (hNeCG c _)
            have hsv' : (sqSideVerts m c q).2 = (sqSideVerts m τ'.1 τ'.2).1 ∨
                (sqSideVerts m c q).2 = (sqSideVerts m τ'.1 τ'.2).2 := by
              rcases h2 with hC | hG1 | hG2
              · exact absurd hC.symm (hNeCG τ'.1 _)
              · exact Or.inl (hInjG hG1)
              · exact Or.inr (hInjG hG2)
            rcases τ' with ⟨c', ⟨q'v, hq'⟩⟩
            dsimp at hc' hsv'
            subst hc'
            rcases q with ⟨qv, hqv⟩
            dsimp [τ_a, τ_b, q_next]
            interval_cases qv <;> interval_cases q'v <;>
              simp [sqSideVerts, Prod.ext_iff, Fin.ext_iff] at hsv' ⊢
          · rintro (rfl | rfl)
            · rintro x (rfl | rfl)
              · exact Or.inl hTa_match.1.symm
              · exact Or.inr (Or.inl hTa_match.2.symm)
            · rintro x (rfl | rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
      · have hPartnerEx : ∃ τ_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
            τ₀ ≠ τ_b ∧
            sqSideVerts m τ_b.1 τ_b.2 = ((sqSideVerts m τ₀.1 τ₀.2).2, (sqSideVerts m τ₀.1 τ₀.2).1) ∧
            ∀ τ' : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
              ({(crossDomTri2D m τ₀).2.1, (crossDomTri2D m τ₀).2.2} : Set (ℝ × ℝ)) ⊆
                {(crossDomTri2D m τ').1, (crossDomTri2D m τ').2.1, (crossDomTri2D m τ').2.2} →
              τ' = τ₀ ∨ τ' = τ_b := by
          rcases τ₀ with ⟨⟨ix, iy⟩, ⟨qv, hq⟩⟩
          have hix_lt := ix.isLt
          have hiy_lt := iy.isLt
          interval_cases qv
          · have hiy_pos : 0 < iy.val := by
              by_contra h0
              have hiy0 : iy.val = 0 := by omega
              exact hNotBdry (Or.inr (Or.inr (Or.inl ⟨hiy0, hiy0⟩)))
            let τ_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4 :=
              ((ix, ⟨iy.val - 1, by omega⟩), ⟨2, by decide⟩)
            refine ⟨τ_b, ?_, ?_, ?_⟩
            · intro hEq; have h := congrArg (fun x => x.2.val) hEq; dsimp [τ_b] at h; omega
            · ext <;> simp [τ_b, sqSideVerts] <;> omega
            · intro τ' hsub
              rcases hGridEdgeClass ((ix, iy), ⟨0, hq⟩) τ' hsub with hEq | hAdj
              · exact Or.inl hEq
              · right
                rcases τ' with ⟨⟨ix', iy'⟩, ⟨q'v, hq'⟩⟩
                simp [τ_b, Prod.ext_iff, Fin.ext_iff] at hAdj ⊢
                omega
          · have hix1_lt : ix.val + 1 < 2 * m := by
              by_contra hge
              have hix_eq : ix.val + 1 = 2 * m := by omega
              exact hNotBdry (Or.inr (Or.inl ⟨hix_eq, hix_eq⟩))
            let τ_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4 :=
              ((⟨ix.val + 1, hix1_lt⟩, iy), ⟨3, by decide⟩)
            refine ⟨τ_b, ?_, ?_, ?_⟩
            · intro hEq; have h := congrArg (fun x => x.2.val) hEq; dsimp [τ_b] at h; omega
            · ext <;> simp [τ_b, sqSideVerts]
            · intro τ' hsub
              rcases hGridEdgeClass ((ix, iy), ⟨1, hq⟩) τ' hsub with hEq | hAdj
              · exact Or.inl hEq
              · right
                rcases τ' with ⟨⟨ix', iy'⟩, ⟨q'v, hq'⟩⟩
                simp [τ_b, Prod.ext_iff, Fin.ext_iff] at hAdj ⊢
                omega
          · have hiy1_lt : iy.val + 1 < 2 * m := by
              by_contra hge
              have hiy_eq : iy.val + 1 = 2 * m := by omega
              exact hNotBdry (Or.inr (Or.inr (Or.inr ⟨hiy_eq, hiy_eq⟩)))
            let τ_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4 :=
              ((ix, ⟨iy.val + 1, hiy1_lt⟩), ⟨0, by decide⟩)
            refine ⟨τ_b, ?_, ?_, ?_⟩
            · intro hEq; have h := congrArg (fun x => x.2.val) hEq; dsimp [τ_b] at h; omega
            · ext <;> simp [τ_b, sqSideVerts]
            · intro τ' hsub
              rcases hGridEdgeClass ((ix, iy), ⟨2, hq⟩) τ' hsub with hEq | hAdj
              · exact Or.inl hEq
              · right
                rcases τ' with ⟨⟨ix', iy'⟩, ⟨q'v, hq'⟩⟩
                simp [τ_b, Prod.ext_iff, Fin.ext_iff] at hAdj ⊢
                omega
          · have hix_pos : 0 < ix.val := by
              by_contra h0
              have hix0 : ix.val = 0 := by omega
              exact hNotBdry (Or.inl ⟨hix0, hix0⟩)
            let τ_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4 :=
              ((⟨ix.val - 1, by omega⟩, iy), ⟨1, by decide⟩)
            refine ⟨τ_b, ?_, ?_, ?_⟩
            · intro hEq; have h := congrArg (fun x => x.2.val) hEq; dsimp [τ_b] at h; omega
            · ext <;> simp [τ_b, sqSideVerts] <;> omega
            · intro τ' hsub
              rcases hGridEdgeClass ((ix, iy), ⟨3, hq⟩) τ' hsub with hEq | hAdj
              · exact Or.inl hEq
              · right
                rcases τ' with ⟨⟨ix', iy'⟩, ⟨q'v, hq'⟩⟩
                simp [τ_b, Prod.ext_iff, Fin.ext_iff] at hAdj ⊢
                omega
        obtain ⟨τ_b, hne_ab, hsv_b, hUniqGrid⟩ := hPartnerEx
        let T_b := crossDomTri2D m τ_b
        have hTb_21 : T_b.2.1 = T₀.2.2 := by
          dsimp [T_b, T₀, crossDomTri2D]; rw [hsv_b]
        have hTb_22 : T_b.2.2 = T₀.2.1 := by
          dsimp [T_b, T₀, crossDomTri2D]; rw [hsv_b]
        have hNotBdry_b : ¬ isBdryCrossTri m τ_b := by
          intro hb
          dsimp only [isBdryCrossTri] at hb
          rw [hsv_b] at hb
          apply hNotBdry
          rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h2, h1⟩
          · exact Or.inr (Or.inl ⟨h2, h1⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
        refine ⟨τ₀, τ_b, hne_ab, T₀.2.1, T₀.2.2, T₀.1, T_b.1, hBaseNe τ₀, hpGrid, ?_, ?_,
          Or.inl hNotBdry, Or.inl hNotBdry_b, ?_, ?_, ?_⟩
        · ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h => h.elim (Or.inr ∘ Or.inr) (fun h => h.elim Or.inl (Or.inr ∘ Or.inl)),
            fun h => h.elim (Or.inr ∘ Or.inl) (fun h => h.elim (Or.inr ∘ Or.inr) Or.inl)⟩
        · rw [hTb_21, hTb_22]
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h => h.elim (Or.inr ∘ Or.inr) (fun h => h.elim (Or.inr ∘ Or.inl) Or.inl),
            fun h => h.elim (Or.inr ∘ Or.inr) (fun h => h.elim (Or.inr ∘ Or.inl) Or.inl)⟩
        · rw [hDetCyc1]; exact hDetPos τ₀
        · rw [← hTb_21, ← hTb_22, hDetCyc2]; linarith [hDetPos τ_b]
        · intro τ'
          constructor
          · exact hUniqGrid τ'
          · rintro (rfl | rfl)
            · rintro x (rfl | rfl)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · rintro x (rfl | rfl)
              · exact Or.inr (Or.inr hTb_22.symm)
              · exact Or.inr (Or.inl hTb_21.symm)
    exact ⟨hNodup, hVertSubInj, hCenterInt, hBaseNe, hBdryOpenEdge, hIntPartner⟩
  
  let Ψ := crossedGridBicollar m ε_bic gv cv
  let ψ₀ : ℝ × ℝ → R3 := fun p => Ψ (mkCubePt p 0)
  rcases hGridComb with
    ⟨hNodup, hVertSubInj, hCenterInt, hBaseNe, hBdryOpenEdge, hIntPartner⟩
  have hTriSubSq : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      triHull2D (crossDomTri2D m τ) ⊆ closedSquare2 1 := by
    intro τ p hp
    rw [hSqTri.2.2]
    exact ⟨_, hT_mem τ, hp⟩
  have hmk0 : BraidClosure.mkR3 0 0 0 = 0 := by
    ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  have hBaryΨ₀ : ∀ (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      ψ₀ (α • (crossDomTri2D m τ).1 + β • (crossDomTri2D m τ).2.1 + γ • (crossDomTri2D m τ).2.2) =
        α • (crossLiftTri3D m gv cv τ).1 +
        β • (crossLiftTri3D m gv cv τ).2.1 +
        γ • (crossLiftTri3D m gv cv τ).2.2 := by
    intro τ α β γ hα hβ hγ hsum
    have h := hBaryΨ τ α β γ hα hβ hγ hsum 0
    rw [mul_zero, hmk0, add_zero] at h
    exact h
  have hmkCube : ∀ p ∈ closedSquare2 1, mkCubePt p 0 ∈ closedCube3 1 := by
    intro p hp i
    fin_cases i
    · change |p.1| ≤ 1; exact hp.1
    · change |p.2| ≤ 1; exact hp.2
    · change |(0 : ℝ)| ≤ 1; norm_num
  have hInjΨ₀ : Set.InjOn ψ₀ (closedSquare2 1) := by
    obtain ⟨c_lip, hc_pos, hLip⟩ := hLipΨ
    intro p₁ hp₁ p₂ hp₂ hEq
    have hle : c_lip * ‖mkCubePt p₁ 0 - mkCubePt p₂ 0‖ ≤ 0 := by
      calc c_lip * ‖mkCubePt p₁ 0 - mkCubePt p₂ 0‖
          ≤ ‖ψ₀ p₁ - ψ₀ p₂‖ := hLip _ (hmkCube p₁ hp₁) _ (hmkCube p₂ hp₂)
        _ = 0 := by rw [hEq, sub_self, norm_zero]
    have hnorm0 : ‖mkCubePt p₁ 0 - mkCubePt p₂ 0‖ = 0 := by
      have hnn := norm_nonneg (mkCubePt p₁ 0 - mkCubePt p₂ 0)
      nlinarith
    have hmk_eq : mkCubePt p₁ 0 = mkCubePt p₂ 0 := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have h0 : (mkCubePt p₁ 0) 0 = (mkCubePt p₂ 0) 0 := congrArg (fun x : R3 => x 0) hmk_eq
    have h1 : (mkCubePt p₁ 0) 1 = (mkCubePt p₂ 0) 1 := congrArg (fun x : R3 => x 1) hmk_eq
    exact Prod.ext h0 h1
  have hSlicePert : ∀ p ∈ closedSquare2 1,
      |ψ₀ p 2| < 1 ∧ ∀ k : Fin 3, |ψ₀ p k - (mkCubePt p 0) k| < ρ_gp := by
    intro p hp
    refine ⟨by linarith [(hMapsΨ (hmkCube p hp)).2], ?_⟩
    intro k
    have hp_ex : p ∈ {p : ℝ × ℝ | ∃ T ∈ crossedGridTris m, p ∈ triHull2D T} :=
      hSqTri.2.2 ▸ hp
    rcases hp_ex with ⟨_, hTm, hpT⟩
    rcases List.mem_map.mp hTm with ⟨τ, _, rfl⟩
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := ((hTriBary _ (hDetPos τ)).1 p).mp hpT
    let T := crossDomTri2D m τ
    let Δ := crossLiftTri3D m gv cv τ
    have hψ_eq : ψ₀ (α • T.1 + β • T.2.1 + γ • T.2.2) =
        α • Δ.1 + β • Δ.2.1 + γ • Δ.2.2 := hBaryΨ₀ τ α β γ hα hβ hγ hsum
    have hmk_lin : (mkCubePt (α • T.1 + β • T.2.1 + γ • T.2.2) 0) k =
        α * (mkCubePt T.1 0) k + β * (mkCubePt T.2.1 0) k + γ * (mkCubePt T.2.2 0) k := by
      fin_cases k <;> simp [mkCubePt, BraidClosure.mkR3]
    have hdiff : ψ₀ (α • T.1 + β • T.2.1 + γ • T.2.2) k -
          (mkCubePt (α • T.1 + β • T.2.1 + γ • T.2.2) 0) k =
        α * (Δ.1 k - (mkCubePt T.1 0) k) +
        β * (Δ.2.1 k - (mkCubePt T.2.1 0) k) +
        γ * (Δ.2.2 k - (mkCubePt T.2.2 0) k) := by
      rw [hψ_eq, hmk_lin]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    let e₁ := |Δ.1 k - (mkCubePt T.1 0) k|
    let e₂ := |Δ.2.1 k - (mkCubePt T.2.1 0) k|
    let e₃ := |Δ.2.2 k - (mkCubePt T.2.2 0) k|
    have he₁ : e₁ < ρ_gp := hBox.2 τ.1 k
    have he₂ : e₂ < ρ_gp := (hBox.1 (sqSideVerts m τ.1 τ.2).1).1 k
    have he₃ : e₃ < ρ_gp := (hBox.1 (sqSideVerts m τ.1 τ.2).2).1 k
    have htri : |α * (Δ.1 k - (mkCubePt T.1 0) k) +
          β * (Δ.2.1 k - (mkCubePt T.2.1 0) k) +
          γ * (Δ.2.2 k - (mkCubePt T.2.2 0) k)| ≤
        α * e₁ + β * e₂ + γ * e₃ := by
      calc |α * (Δ.1 k - (mkCubePt T.1 0) k) +
              β * (Δ.2.1 k - (mkCubePt T.2.1 0) k) +
              γ * (Δ.2.2 k - (mkCubePt T.2.2 0) k)|
          ≤ |α * (Δ.1 k - (mkCubePt T.1 0) k) + β * (Δ.2.1 k - (mkCubePt T.2.1 0) k)| +
              |γ * (Δ.2.2 k - (mkCubePt T.2.2 0) k)| := abs_add_le _ _
        _ ≤ |α * (Δ.1 k - (mkCubePt T.1 0) k)| + |β * (Δ.2.1 k - (mkCubePt T.2.1 0) k)| +
              |γ * (Δ.2.2 k - (mkCubePt T.2.2 0) k)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = α * e₁ + β * e₂ + γ * e₃ := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ, abs_of_nonneg hγ]
    have hlt_comb : α * e₁ + β * e₂ + γ * e₃ < ρ_gp := by
      have hsum_ρ : α * (ρ_gp - e₁) + β * (ρ_gp - e₂) + γ * (ρ_gp - e₃) =
          ρ_gp - (α * e₁ + β * e₂ + γ * e₃) := by
        calc α * (ρ_gp - e₁) + β * (ρ_gp - e₂) + γ * (ρ_gp - e₃)
            = (α + β + γ) * ρ_gp - (α * e₁ + β * e₂ + γ * e₃) := by ring
          _ = ρ_gp - (α * e₁ + β * e₂ + γ * e₃) := by rw [hsum, one_mul]
      have d1 : 0 ≤ α * (ρ_gp - e₁) := mul_nonneg hα (by linarith)
      have d2 : 0 ≤ β * (ρ_gp - e₂) := mul_nonneg hβ (by linarith)
      have d3 : 0 ≤ γ * (ρ_gp - e₃) := mul_nonneg hγ (by linarith)
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · have hγ1 : γ = 1 := by linarith
          rw [hγ1]; linarith
        · have p2 : 0 < β * (ρ_gp - e₂) := mul_pos hβ_pos (by linarith)
          linarith
      · have p1 : 0 < α * (ρ_gp - e₁) := mul_pos hα_pos (by linarith)
        linarith
    rw [hdiff]
    exact lt_of_le_of_lt htri hlt_comb
  have hConv3 : ∀ {α β γ a b x₁ x₂ x₃ : ℝ},
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      a ≤ x₁ → x₁ ≤ b → a ≤ x₂ → x₂ ≤ b → a ≤ x₃ → x₃ ≤ b →
      a ≤ α * x₁ + β * x₂ + γ * x₃ ∧ α * x₁ + β * x₂ + γ * x₃ ≤ b := by
    intro α β γ a b x₁ x₂ x₃ hα hβ hγ hsum hx1a hx1b hx2a hx2b hx3a hx3b
    refine ⟨?_, ?_⟩
    · calc a = (α + β + γ) * a := by rw [hsum, one_mul]
        _ = α * a + β * a + γ * a := by ring
        _ ≤ α * x₁ + β * x₂ + γ * x₃ :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx1a hα)
            (mul_le_mul_of_nonneg_left hx2a hβ)) (mul_le_mul_of_nonneg_left hx3a hγ)
    · calc α * x₁ + β * x₂ + γ * x₃
          ≤ α * b + β * b + γ * b :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx1b hα)
              (mul_le_mul_of_nonneg_left hx2b hβ)) (mul_le_mul_of_nonneg_left hx3b hγ)
        _ = (α + β + γ) * b := by ring
        _ = b := by rw [hsum, one_mul]
  have hSqBox : ∀ (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4)
      (p : ℝ × ℝ), p ∈ triHull2D (crossDomTri2D m τ) →
      let x₀ : ℝ := -1 + (τ.1.1.val : ℝ) / (m : ℝ)
      let y₀ : ℝ := -1 + (τ.1.2.val : ℝ) / (m : ℝ)
      x₀ ≤ p.1 ∧ p.1 ≤ x₀ + 1 / (m : ℝ) ∧
      y₀ ≤ p.2 ∧ p.2 ≤ y₀ + 1 / (m : ℝ) := by
    intro τ p hp x₀ y₀
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := ((hTriBary _ (hDetPos τ)).1 p).mp hp
    have h1m_pos : 0 < 1 / (m : ℝ) := div_pos zero_lt_one hm_rpos
    have hhalf_eq : ∀ k : ℕ, -1 + ((k : ℝ) + 1 / 2) / (m : ℝ) =
        (-1 + (k : ℝ) / (m : ℝ)) + (1 / 2) * (1 / (m : ℝ)) := by
      intro k; ring
    have hsucc_eq : ∀ k : ℕ, -1 + ((k + 1 : ℕ) : ℝ) / (m : ℝ) =
        (-1 + (k : ℝ) / (m : ℝ)) + 1 / (m : ℝ) := by
      intro k; push_cast; ring
    let T := crossDomTri2D m τ
    have hVertBox :
        (x₀ ≤ T.1.1 ∧ T.1.1 ≤ x₀ + 1 / (m : ℝ) ∧ y₀ ≤ T.1.2 ∧ T.1.2 ≤ y₀ + 1 / (m : ℝ)) ∧
        (x₀ ≤ T.2.1.1 ∧ T.2.1.1 ≤ x₀ + 1 / (m : ℝ) ∧ y₀ ≤ T.2.1.2 ∧ T.2.1.2 ≤ y₀ + 1 / (m : ℝ)) ∧
        (x₀ ≤ T.2.2.1 ∧ T.2.2.1 ≤ x₀ + 1 / (m : ℝ) ∧ y₀ ≤ T.2.2.2 ∧ T.2.2.2 ≤ y₀ + 1 / (m : ℝ)) := by
      rcases τ with ⟨⟨ix, iy⟩, ⟨qv, hqv⟩⟩
      dsimp only [T, x₀, y₀, crossDomTri2D, sqCenterNom2D, gridVertNom2D]
      interval_cases qv <;> {
        dsimp only [sqSideVerts]
        simp only [hhalf_eq, hsucc_eq]
        refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
      }
    obtain ⟨⟨v1xa, v1xb, v1ya, v1yb⟩, ⟨v2xa, v2xb, v2ya, v2yb⟩, ⟨v3xa, v3xb, v3ya, v3yb⟩⟩ :=
      hVertBox
    obtain ⟨pxa, pxb⟩ := hConv3 hα hβ hγ hsum v1xa v1xb v2xa v2xb v3xa v3xb
    obtain ⟨pya, pyb⟩ := hConv3 hα hβ hγ hsum v1ya v1yb v2ya v2yb v3ya v3yb
    exact ⟨pxa, pxb, pya, pyb⟩
  have hTriDiam : ∀ (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (p p' : ℝ × ℝ),
      p ∈ triHull2D (crossDomTri2D m τ) → p' ∈ triHull2D (crossDomTri2D m τ) →
      |p.1 - p'.1| ≤ 1 / (m : ℝ) ∧ |p.2 - p'.2| ≤ 1 / (m : ℝ) := by
    intro τ p p' hp hp'
    obtain ⟨pxa, pxb, pya, pyb⟩ := hSqBox τ p hp
    obtain ⟨p'xa, p'xb, p'ya, p'yb⟩ := hSqBox τ p' hp'
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hNonDisjDiam : ∀ τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      ¬ DisjointCrossTri m τ₁ τ₂ →
      ∀ p ∈ triHull2D (crossDomTri2D m τ₁),
      ∀ q ∈ triHull2D (crossDomTri2D m τ₂),
      |q.1 - p.1| ≤ 2 / (m : ℝ) ∧ |q.2 - p.2| ≤ 2 / (m : ℝ) := by
    intro τ₁ τ₂ hNotDisj p hp q hq
    have h1m_pos : 0 < 1 / (m : ℝ) := div_pos zero_lt_one hm_rpos
    have h2m_eq : 1 / (m : ℝ) + 1 / (m : ℝ) = 2 / (m : ℝ) := by ring
    by_cases hc_eq : τ₁.1 = τ₂.1
    · obtain ⟨pxa, pxb, pya, pyb⟩ := hSqBox τ₁ p hp
      obtain ⟨qxa, qxb, qya, qyb⟩ := hSqBox τ₂ q hq
      have h1x : -1 + (τ₂.1.1.val : ℝ) / (m : ℝ) = -1 + (τ₁.1.1.val : ℝ) / (m : ℝ) := by
        rw [hc_eq]
      have h1y : -1 + (τ₂.1.2.val : ℝ) / (m : ℝ) = -1 + (τ₁.1.2.val : ℝ) / (m : ℝ) := by
        rw [hc_eq]
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · have hNotDisjV : ¬ Disjoint ({(sqSideVerts m τ₁.1 τ₁.2).1, (sqSideVerts m τ₁.1 τ₁.2).2} :
          Set (GridVert m)) {(sqSideVerts m τ₂.1 τ₂.2).1, (sqSideVerts m τ₂.1 τ₂.2).2} :=
        fun hDisjV => hNotDisj ⟨hc_eq, hDisjV⟩
      obtain ⟨w, hw₁, hw₂⟩ := Set.not_disjoint_iff.mp hNotDisjV
      let r : ℝ × ℝ := gridVertNom2D m w
      have hr₁ : r ∈ triHull2D (crossDomTri2D m τ₁) := by
        apply subset_convexHull ℝ
        rcases hw₁ with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hr₂ : r ∈ triHull2D (crossDomTri2D m τ₂) := by
        apply subset_convexHull ℝ
        rcases hw₂ with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      obtain ⟨dpr1, dpr2⟩ := hTriDiam τ₁ r p hr₁ hp
      obtain ⟨dqr1, dqr2⟩ := hTriDiam τ₂ q r hq hr₂
      refine ⟨?_, ?_⟩
      · calc |q.1 - p.1| = |(q.1 - r.1) + (r.1 - p.1)| := by ring_nf
          _ ≤ |q.1 - r.1| + |r.1 - p.1| := abs_add_le _ _
          _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) := add_le_add dqr1 dpr1
          _ = 2 / (m : ℝ) := h2m_eq
      · calc |q.2 - p.2| = |(q.2 - r.2) + (r.2 - p.2)| := by ring_nf
          _ ≤ |q.2 - r.2| + |r.2 - p.2| := abs_add_le _ _
          _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) := add_le_add dqr2 dpr2
          _ = 2 / (m : ℝ) := h2m_eq
  have hDisjPair : ∀ τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      ∀ p ∈ triHull2D (crossDomTri2D m τ₁),
      ∀ q ∈ triHull2D (crossDomTri2D m τ₂),
      ψ₀ p ∈ D_til → Θ (ψ₀ p) = ψ₀ q →
      q ≠ p ∧ DisjointCrossTri m τ₁ τ₂ := by
    intro τ₁ τ₂ p hp q hq hpD hΘ
    have hp_sq : p ∈ closedSquare2 1 := hTriSubSq τ₁ hp
    have hq_sq : q ∈ closedSquare2 1 := hTriSubSq τ₂ hq
    obtain ⟨i, hi_sep⟩ := hSep (ψ₀ p) hpD
    rw [hΘ] at hi_sep
    have he_p : |ψ₀ p i - (mkCubePt p 0) i| < ρ_gp := (hSlicePert p hp_sq).2 i
    have he_q : |ψ₀ q i - (mkCubePt q 0) i| < ρ_gp := (hSlicePert q hq_sq).2 i
    have htri_sep : |ψ₀ q i - ψ₀ p i| ≤
        |ψ₀ q i - (mkCubePt q 0) i| + |(mkCubePt q 0) i - (mkCubePt p 0) i| +
          |(mkCubePt p 0) i - ψ₀ p i| := by
      calc |ψ₀ q i - ψ₀ p i|
          = |(ψ₀ q i - (mkCubePt q 0) i) + ((mkCubePt q 0) i - (mkCubePt p 0) i) +
              ((mkCubePt p 0) i - ψ₀ p i)| := by ring_nf
        _ ≤ |(ψ₀ q i - (mkCubePt q 0) i) + ((mkCubePt q 0) i - (mkCubePt p 0) i)| +
              |(mkCubePt p 0) i - ψ₀ p i| := abs_add_le _ _
        _ ≤ |ψ₀ q i - (mkCubePt q 0) i| + |(mkCubePt q 0) i - (mkCubePt p 0) i| +
              |(mkCubePt p 0) i - ψ₀ p i| := add_le_add (abs_add_le _ _) le_rfl
    rw [abs_sub_comm ((mkCubePt p 0) i) (ψ₀ p i)] at htri_sep
    have hmk_sep : d₀ / 4 < |(mkCubePt q 0) i - (mkCubePt p 0) i| := by linarith
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [sub_self, abs_zero] at hmk_sep
      linarith
    · by_contra hNotDisj
      obtain ⟨hd1, hd2⟩ := hNonDisjDiam τ₁ τ₂ hNotDisj p hp q hq
      fin_cases i
      · change d₀ / 4 < |q.1 - p.1| at hmk_sep; linarith
      · change d₀ / 4 < |q.2 - p.2| at hmk_sep; linarith
      · change d₀ / 4 < |(0 : ℝ) - 0| at hmk_sep; rw [sub_self, abs_zero] at hmk_sep; linarith
  have hOpenCubeΨ₀ : ∀ p₀ ∈ closedSquare2 1, max (|p₀.1|) (|p₀.2|) < 1 →
      ψ₀ p₀ ∈ openCube3 1 := by
    intro p₀ hp₀ hmax_lt
    obtain ⟨hCube, hZ⟩ := hMapsΨ (hmkCube p₀ hp₀)
    have hSideIff := (hSideΨ (mkCubePt p₀ 0) (hmkCube p₀ hp₀)).2.2.2.2
    change max (|ψ₀ p₀ 0|) (|ψ₀ p₀ 1|) = 1 ↔ max (|p₀.1|) (|p₀.2|) = 1 at hSideIff
    have hmax_le : max (|ψ₀ p₀ 0|) (|ψ₀ p₀ 1|) ≤ 1 := max_le (hCube 0) (hCube 1)
    have hmax_ne : max (|ψ₀ p₀ 0|) (|ψ₀ p₀ 1|) ≠ 1 := fun h1 => by
      have hp1 := hSideIff.mp h1; linarith
    have hmax_ψ_lt : max (|ψ₀ p₀ 0|) (|ψ₀ p₀ 1|) < 1 := lt_of_le_of_ne hmax_le hmax_ne
    intro i
    fin_cases i
    · exact lt_of_le_of_lt (le_max_left _ _) hmax_ψ_lt
    · exact lt_of_le_of_lt (le_max_right _ _) hmax_ψ_lt
    · change |ψ₀ p₀ 2| < 1
      have hZ' : |ψ₀ p₀ 2| ≤ 1 / 2 := hZ
      linarith
  have hNonCornerGV : ∀ u : GridVert m,
      (0 < u.1.val ∧ u.1.val < 2 * m → |gv u 0| < 1) ∧
      (0 < u.2.val ∧ u.2.val < 2 * m → |gv u 1| < 1) := by
    intro u
    have h1m_pos : 0 < 1 / (m : ℝ) := div_pos zero_lt_one hm_rpos
    have hIntBound : ∀ k : ℕ, 0 < k → k < 2 * m →
        |-1 + (k : ℝ) / (m : ℝ)| ≤ 1 - 1 / (m : ℝ) := by
      intro k hk0 hk2m
      have hk_lo : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      have hk_hi : (k : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast hk2m
      have hd_lo : 1 / (m : ℝ) ≤ (k : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right hk_lo (le_of_lt hm_rpos)
      have hd_hi : (k : ℝ) / (m : ℝ) ≤ 2 - 1 / (m : ℝ) := by
        rw [show 2 - 1 / (m : ℝ) = (2 * (m : ℝ) - 1) / (m : ℝ) by field_simp [hm_ne]]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_rpos)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨hu0, hu2m⟩
      have hnom := hIntBound u.1.val hu0 hu2m
      have hpert := (hBox.1 u).1 0
      change |gv u 0 - (-1 + (u.1.val : ℝ) / (m : ℝ))| < ρ_gp at hpert
      have htri : |gv u 0| ≤ |gv u 0 - (-1 + (u.1.val : ℝ) / (m : ℝ))| +
          |-1 + (u.1.val : ℝ) / (m : ℝ)| := by
        calc |gv u 0| = |(gv u 0 - (-1 + (u.1.val : ℝ) / (m : ℝ))) +
              (-1 + (u.1.val : ℝ) / (m : ℝ))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
    · rintro ⟨hu0, hu2m⟩
      have hnom := hIntBound u.2.val hu0 hu2m
      have hpert := (hBox.1 u).1 1
      change |gv u 1 - (-1 + (u.2.val : ℝ) / (m : ℝ))| < ρ_gp at hpert
      have htri : |gv u 1| ≤ |gv u 1 - (-1 + (u.2.val : ℝ) / (m : ℝ))| +
          |-1 + (u.2.val : ℝ) / (m : ℝ)| := by
        calc |gv u 1| = |(gv u 1 - (-1 + (u.2.val : ℝ) / (m : ℝ))) +
              (-1 + (u.2.val : ℝ) / (m : ℝ))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
  have hGV_le1 : ∀ (τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (k : Fin 3),
      |gv (sqSideVerts m τ.1 τ.2).1 k| ≤ 1 ∧ |gv (sqSideVerts m τ.1 τ.2).2 k| ≤ 1 := by
    intro τ k
    have h1_mem : (crossDomTri2D m τ).2.1 ∈ closedSquare2 1 :=
      hTriSubSq τ (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
    have h2_mem : (crossDomTri2D m τ).2.2 ∈ closedSquare2 1 :=
      hTriSubSq τ (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
    have heq1 : ψ₀ (crossDomTri2D m τ).2.1 = gv (sqSideVerts m τ.1 τ.2).1 := by
      simpa [crossLiftTri3D] using hBaryΨ₀ τ 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
    have heq2 : ψ₀ (crossDomTri2D m τ).2.2 = gv (sqSideVerts m τ.1 τ.2).2 := by
      simpa [crossLiftTri3D] using hBaryΨ₀ τ 0 0 1 le_rfl le_rfl zero_le_one (by norm_num)
    exact ⟨heq1 ▸ (hMapsΨ (hmkCube _ h1_mem)).1 k,
      heq2 ▸ (hMapsΨ (hmkCube _ h2_mem)).1 k⟩
  have hBdryNeΨ₀ : ∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
      isBdryCrossTri m τ →
      ∀ p₀ ∈ openSegment ℝ (crossDomTri2D m τ).2.1 (crossDomTri2D m τ).2.2,
      |ψ₀ p₀ 0| ≠ |ψ₀ p₀ 1| := by
    intro τ hBdry p₀ hp₀
    rcases hp₀ with ⟨a, b, ha, hb, hab, rfl⟩
    let sv := sqSideVerts m τ.1 τ.2
    let p := a • (crossDomTri2D m τ).2.1 + b • (crossDomTri2D m τ).2.2
    have hψ_ab : ψ₀ p = a • gv sv.1 + b • gv sv.2 := by
      have h0 : p = (0 : ℝ) • (crossDomTri2D m τ).1 + a • (crossDomTri2D m τ).2.1 +
          b • (crossDomTri2D m τ).2.2 := by simp [p]
      rw [h0, hBaryΨ₀ τ 0 a b le_rfl (le_of_lt ha) (le_of_lt hb) (by linarith)]
      simp [crossLiftTri3D, sv]
    have hψ0 : ψ₀ p 0 = a * gv sv.1 0 + b * gv sv.2 0 := by
      rw [hψ_ab]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hψ1 : ψ₀ p 1 = a * gv sv.1 1 + b * gv sv.2 1 := by
      rw [hψ_ab]; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    obtain ⟨hg1_0, hg2_0⟩ := hGV_le1 τ 0
    obtain ⟨hg1_1, hg2_1⟩ := hGV_le1 τ 1
    have hConvLt1 : ∀ {x₁ x₂ : ℝ}, |x₁| ≤ 1 → |x₂| ≤ 1 → (|x₁| < 1 ∨ |x₂| < 1) →
        |a * x₁ + b * x₂| < 1 := by
      intro x₁ x₂ hx₁ hx₂ hlt
      have htri : |a * x₁ + b * x₂| ≤ a * |x₁| + b * |x₂| := by
        calc |a * x₁ + b * x₂| ≤ |a * x₁| + |b * x₂| := abs_add_le _ _
          _ = a * |x₁| + b * |x₂| := by
            rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
      rcases hlt with hx₁_lt | hx₂_lt
      · have h1 : a * |x₁| < a * 1 := mul_lt_mul_of_pos_left hx₁_lt ha
        have h2 : b * |x₂| ≤ b * 1 := mul_le_mul_of_nonneg_left hx₂ (le_of_lt hb)
        linarith
      · have h1 : a * |x₁| ≤ a * 1 := mul_le_mul_of_nonneg_left hx₁ (le_of_lt ha)
        have h2 : b * |x₂| < b * 1 := mul_lt_mul_of_pos_left hx₂_lt hb
        linarith
    rcases τ with ⟨⟨ix, iy⟩, ⟨qv, hqv⟩⟩
    have hix_lt := ix.isLt
    have hiy_lt := iy.isLt
    rcases hBdry with ⟨hW1, hW2⟩ | ⟨hE1, hE2⟩ | ⟨hS1, hS2⟩ | ⟨hN1, hN2⟩
    · have hp0_eq : |ψ₀ p 0| = 1 := by
        rw [hψ0, (hBox.1 sv.1).2.1 hW1, (hBox.1 sv.2).2.1 hW2]
        rw [show a * (-1) + b * (-1) = -(a + b) by ring, hab, abs_neg, abs_one]
      have hy_int : (0 < sv.1.2.val ∧ sv.1.2.val < 2 * m) ∨
          (0 < sv.2.2.val ∧ sv.2.2.val < 2 * m) := by
        dsimp only [sv] at hW1 hW2 ⊢
        interval_cases qv <;> (simp [sqSideVerts] at hW1 hW2 ⊢; try omega)
      have hp1_lt : |ψ₀ p 1| < 1 := by
        rw [hψ1]
        rcases hy_int with h1 | h2
        · exact hConvLt1 hg1_1 hg2_1 (Or.inl ((hNonCornerGV sv.1).2 h1))
        · exact hConvLt1 hg1_1 hg2_1 (Or.inr ((hNonCornerGV sv.2).2 h2))
      linarith
    · have hp0_eq : |ψ₀ p 0| = 1 := by
        rw [hψ0, (hBox.1 sv.1).2.2.1 hE1, (hBox.1 sv.2).2.2.1 hE2]
        rw [show a * 1 + b * 1 = a + b by ring, hab, abs_one]
      have hy_int : (0 < sv.1.2.val ∧ sv.1.2.val < 2 * m) ∨
          (0 < sv.2.2.val ∧ sv.2.2.val < 2 * m) := by
        dsimp only [sv] at hE1 hE2 ⊢
        interval_cases qv <;> (simp [sqSideVerts] at hE1 hE2 ⊢; try omega)
      have hp1_lt : |ψ₀ p 1| < 1 := by
        rw [hψ1]
        rcases hy_int with h1 | h2
        · exact hConvLt1 hg1_1 hg2_1 (Or.inl ((hNonCornerGV sv.1).2 h1))
        · exact hConvLt1 hg1_1 hg2_1 (Or.inr ((hNonCornerGV sv.2).2 h2))
      linarith
    · have hp1_eq : |ψ₀ p 1| = 1 := by
        rw [hψ1, (hBox.1 sv.1).2.2.2.1 hS1, (hBox.1 sv.2).2.2.2.1 hS2]
        rw [show a * (-1) + b * (-1) = -(a + b) by ring, hab, abs_neg, abs_one]
      have hx_int : (0 < sv.1.1.val ∧ sv.1.1.val < 2 * m) ∨
          (0 < sv.2.1.val ∧ sv.2.1.val < 2 * m) := by
        dsimp only [sv] at hS1 hS2 ⊢
        interval_cases qv <;> (simp [sqSideVerts] at hS1 hS2 ⊢; try omega)
      have hp0_lt : |ψ₀ p 0| < 1 := by
        rw [hψ0]
        rcases hx_int with h1 | h2
        · exact hConvLt1 hg1_0 hg2_0 (Or.inl ((hNonCornerGV sv.1).1 h1))
        · exact hConvLt1 hg1_0 hg2_0 (Or.inr ((hNonCornerGV sv.2).1 h2))
      linarith
    · have hp1_eq : |ψ₀ p 1| = 1 := by
        rw [hψ1, (hBox.1 sv.1).2.2.2.2 hN1, (hBox.1 sv.2).2.2.2.2 hN2]
        rw [show a * 1 + b * 1 = a + b by ring, hab, abs_one]
      have hx_int : (0 < sv.1.1.val ∧ sv.1.1.val < 2 * m) ∨
          (0 < sv.2.1.val ∧ sv.2.1.val < 2 * m) := by
        dsimp only [sv] at hN1 hN2 ⊢
        interval_cases qv <;> (simp [sqSideVerts] at hN1 hN2 ⊢; try omega)
      have hp0_lt : |ψ₀ p 0| < 1 := by
        rw [hψ0]
        rcases hx_int with h1 | h2
        · exact hConvLt1 hg1_0 hg2_0 (Or.inl ((hNonCornerGV sv.1).1 h1))
        · exact hConvLt1 hg1_0 hg2_0 (Or.inr ((hNonCornerGV sv.2).1 h2))
      linarith
  refine ⟨hNodup, hMemAll, fun τ₁ τ₂ hEq => hVertSubInj τ₁ τ₂ (le_of_eq hEq),
    ?_, hInjΨ₀, hSlicePert, hDisjPair, ?_⟩
  · intro τ
    let T := crossDomTri2D m τ
    let Δ := crossLiftTri3D m gv cv τ
    obtain ⟨hHullEx, hIntEq, hSqInt, hIntEx, _, _, _, hAffRet⟩ := hTriBary T (hDetPos τ)
    refine ⟨hT_mem τ, hIntEq, hSqInt (hTriSubSq τ), hIntEx, ?_⟩
    intro hn_ne
    obtain ⟨L_τ, π_τ, hLeftInv, hL_bary, hLA, hLB, hLC, hRange⟩ := hAffRet Δ hn_ne
    refine ⟨L_τ, π_τ, hLeftInv, ?_, hLA, hLB, hLC, hRange⟩
    intro p hp
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hHullEx p).mp hp
    change ψ₀ (α • T.1 + β • T.2.1 + γ • T.2.2) = L_τ (α • T.1 + β • T.2.1 + γ • T.2.2)
    rw [hBaryΨ₀ τ α β γ hα hβ hγ hsum, hL_bary α β γ hsum]
  · intro p₀ hp₀_sq hNotVert
    have hp₀_ex : p₀ ∈ {p : ℝ × ℝ | ∃ T ∈ crossedGridTris m, p ∈ triHull2D T} :=
      hSqTri.2.2 ▸ hp₀_sq
    rcases hp₀_ex with ⟨_, hT₀_mem, hp₀_T₀⟩
    rcases List.mem_map.mp hT₀_mem with ⟨τ₀, _, rfl⟩
    let T₀ := crossDomTri2D m τ₀
    obtain ⟨_, _, hSqInt₀, _, hPart4_₀, hSuppInt₀, hSuppEdge₀, _⟩ :=
      hTriBary T₀ (hDetPos τ₀)
    have hp₀_cases := hPart4_₀ p₀ hp₀_T₀ (hNotVert τ₀)
    have hRadMaxLt : ∀ {V : ℝ × ℝ}, V ∈ closedSquare2 1 →
        p₀ ∈ openSegment ℝ T₀.1 V → max (|p₀.1|) (|p₀.2|) < 1 := by
      intro V hV_sq ⟨a, b, ha, hb, hab, hp_eq⟩
      rw [← hp_eq]
      obtain ⟨hc1, hc2⟩ := hCenterInt τ₀
      have h1 : |(a • T₀.1 + b • V).1| < 1 := by
        calc |a * T₀.1.1 + b * V.1| ≤ |a * T₀.1.1| + |b * V.1| := abs_add_le _ _
          _ = a * |T₀.1.1| + b * |V.1| := by
            rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
          _ < a * 1 + b * 1 := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc1 ha)
            (mul_le_mul_of_nonneg_left hV_sq.1 (le_of_lt hb))
          _ = 1 := by linarith
      have h2 : |(a • T₀.1 + b • V).2| < 1 := by
        calc |a * T₀.1.2 + b * V.2| ≤ |a * T₀.1.2| + |b * V.2| := abs_add_le _ _
          _ = a * |T₀.1.2| + b * |V.2| := by
            rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
          _ < a * 1 + b * 1 := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hc2 ha)
            (mul_le_mul_of_nonneg_left hV_sq.2 (le_of_lt hb))
          _ = 1 := by linarith
      exact max_lt h1 h2
    refine ⟨?_, ?_⟩
    · intro hmax1
      have hp₀_grid : p₀ ∈ openSegment ℝ T₀.2.1 T₀.2.2 := by
        rcases hp₀_cases with hp_int | hp_r1 | hp_r2 | hp_g
        · exfalso
          have hlt := hSqInt₀ (hTriSubSq τ₀) p₀ hp_int
          linarith
        · exfalso
          have hV : T₀.2.1 ∈ closedSquare2 1 :=
            hTriSubSq τ₀ (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
          have hlt := hRadMaxLt hV hp_r1
          linarith
        · exfalso
          have hV : T₀.2.2 ∈ closedSquare2 1 :=
            hTriSubSq τ₀ (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
          have hlt := hRadMaxLt hV hp_r2
          linarith
        · exact hp_g
      obtain ⟨hBdryIff, hBdryProps⟩ := hBdryOpenEdge τ₀ p₀ hp₀_grid
      have hBdry₀ : isBdryCrossTri m τ₀ := hBdryIff.mp hmax1
      obtain ⟨hNeCoord, hUniqBdry⟩ := hBdryProps hBdry₀
      refine ⟨hNeCoord, hBdryNeΨ₀ τ₀ hBdry₀ p₀ hp₀_grid, τ₀, hBdry₀, hp₀_grid, ?_⟩
      intro τ'
      constructor
      · intro hp₀_T'
        have hp_inter : p₀ ∈ triHull2D T₀ ∩ triHull2D (crossDomTri2D m τ') := ⟨hp₀_T₀, hp₀_T'⟩
        rw [hHullInter τ₀ τ'] at hp_inter
        obtain ⟨h21_in, h22_in⟩ := hSuppEdge₀ T₀.2.1 (Or.inr (Or.inl rfl))
          T₀.2.2 (Or.inr (Or.inr rfl)) (hBaseNe τ₀) p₀ hp₀_grid _ Set.inter_subset_left hp_inter
        apply hUniqBdry τ'
        rintro x (rfl | rfl)
        · exact h21_in.2
        · exact h22_in.2
      · rintro rfl
        exact hp₀_T₀
    · intro hmax_lt
      refine ⟨hOpenCubeΨ₀ p₀ hp₀_sq hmax_lt, ?_⟩
      have hEdgeBranch :
          (p₀ ∈ openSegment ℝ T₀.1 T₀.2.1 ∨
           p₀ ∈ openSegment ℝ T₀.1 T₀.2.2 ∨
           (¬ isBdryCrossTri m τ₀ ∧ p₀ ∈ openSegment ℝ T₀.2.1 T₀.2.2)) →
          ∃ τ_a τ_b : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
            IsSharedInteriorCrossEdgePt m p₀ τ_a τ_b := by
        intro hInEdge
        obtain ⟨τ_a, τ_b, hne_ab, e_X, e_Y, p_Za, p_Zb, hXY_ne, hp₀_seg,
          hVa_eq, hVb_eq, hGuard_a, hGuard_b, hDet_a, hDet_b, hUniq_ab⟩ :=
          hIntPartner τ₀ p₀ hInEdge
        let T_a := crossDomTri2D m τ_a
        have hX_in_Va : e_X ∈ ({T_a.1, T_a.2.1, T_a.2.2} : Set (ℝ × ℝ)) := by
          rw [hVa_eq]; exact Or.inl rfl
        have hY_in_Va : e_Y ∈ ({T_a.1, T_a.2.1, T_a.2.2} : Set (ℝ × ℝ)) := by
          rw [hVa_eq]; exact Or.inr (Or.inl rfl)
        have hp₀_Ta : p₀ ∈ triHull2D T_a :=
          segment_subset_convexHull hX_in_Va hY_in_Va (openSegment_subset_segment ℝ e_X e_Y hp₀_seg)
        obtain ⟨_, _, _, _, _, _, hSuppEdge_a, _⟩ := hTriBary T_a (hDetPos τ_a)
        refine ⟨τ_a, τ_b, hne_ab, ?_, e_X, e_Y, p_Za, p_Zb, hXY_ne, hp₀_seg,
          hVa_eq, hVb_eq, hGuard_a, hGuard_b, hDet_a, hDet_b⟩
        intro τ'
        constructor
        · intro hp₀_T'
          have hp_inter : p₀ ∈ triHull2D T_a ∩ triHull2D (crossDomTri2D m τ') := ⟨hp₀_Ta, hp₀_T'⟩
          rw [hHullInter τ_a τ'] at hp_inter
          obtain ⟨hX_inter, hY_inter⟩ := hSuppEdge_a e_X hX_in_Va e_Y hY_in_Va hXY_ne
            p₀ hp₀_seg _ Set.inter_subset_left hp_inter
          apply (hUniq_ab τ').mp
          rintro x (rfl | rfl)
          · exact hX_inter.2
          · exact hY_inter.2
        · intro h_or
          have hsub := (hUniq_ab τ').mpr h_or
          exact segment_subset_convexHull (hsub (Or.inl rfl)) (hsub (Or.inr rfl))
            (openSegment_subset_segment ℝ e_X e_Y hp₀_seg)
      rcases hp₀_cases with hp_int | hp_r1 | hp_r2 | hp_g
      · left
        refine ⟨τ₀, hp_int, ?_⟩
        intro τ'
        constructor
        · intro hp₀_T'
          have hp_inter : p₀ ∈ triHull2D T₀ ∩ triHull2D (crossDomTri2D m τ') := ⟨hp₀_T₀, hp₀_T'⟩
          rw [hHullInter τ₀ τ'] at hp_inter
          have hSubV := hSuppInt₀ p₀ hp_int _ Set.inter_subset_left hp_inter
          exact (hVertSubInj τ₀ τ' fun x hx => (hSubV hx).2).symm
        · rintro rfl
          exact hp₀_T₀
      · exact Or.inr (hEdgeBranch (Or.inl hp_r1))
      · exact Or.inr (hEdgeBranch (Or.inr (Or.inl hp_r2)))
      · have hNotBdry₀ : ¬ isBdryCrossTri m τ₀ := fun hb => by
          have hmax1 := ((hBdryOpenEdge τ₀ p₀ hp_g).1).mpr hb
          linarith
        exact Or.inr (hEdgeBranch (Or.inr (Or.inr ⟨hNotBdry₀, hp_g⟩)))


theorem cell_pair_segment_extraction_and_interior_smoothness : ∀ (d₀ : ℝ) (D_til : Set R3) (Θ : R3 → R3)
      (planes_til : List (R3 × ℝ))
      (cleanPieces : List (PolyCell3 × (R3 →ᵃ[ℝ] R3)))
      (deckPlanes richPlanes : List (R3 × ℝ))
      (m : ℕ) (ε_bic ρ_gp : ℝ)
      (gv : GridVert m → R3) (cv : Fin (2 * m) × Fin (2 * m) → R3),
      IsCleanDeckChamberSystem d₀ D_til Θ planes_til cleanPieces deckPlanes richPlanes →
      IsGeneralPositionGridLift m cleanPieces richPlanes gv cv →
      IsCrossedGridBicollarCore m ε_bic gv cv →
      HasCrossedGridMeshProps d₀ D_til Θ m ε_bic ρ_gp gv cv →
      let Ψ := crossedGridBicollar m ε_bic gv cv
      let ψ₀ : ℝ × ℝ → R3 := fun p => Ψ (mkCubePt p 0)
      let S_sing := doubleSingSet2D D_til Θ m ε_bic gv cv
      let C_set := cellPairDoubleSet cleanPieces m ε_bic gv cv
      (∀ p₀ ∈ S_sing,
        (∀ τ : (Fin (2 * m) × Fin (2 * m)) × Fin 4,
          p₀ ∉ ({(crossDomTri2D m τ).1, (crossDomTri2D m τ).2.1, (crossDomTri2D m τ).2.2} : Set (ℝ × ℝ))) ∧
        ∃ q₀ ∈ S_sing, q₀ ≠ p₀ ∧ Θ (ψ₀ p₀) = ψ₀ q₀ ∧
          (∀ q' ∈ closedSquare2 1, Θ (ψ₀ p₀) = ψ₀ q' → q' = q₀) ∧
          ∀ (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (i₁ i₂ : Fin cleanPieces.length),
            (p₀ ∈ C_set τ₁ τ₂ i₁ i₂ ↔ q₀ ∈ C_set τ₂ τ₁ i₂ i₁)) ∧
      (∀ (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (i₁ i₂ : Fin cleanPieces.length),
        C_set τ₁ τ₂ i₁ i₂ ⊆ S_sing ∧
        ((C_set τ₁ τ₂ i₁ i₂).Nontrivial ↔ (C_set τ₂ τ₁ i₂ i₁).Nontrivial) ∧
        (DisjointCrossTri m τ₁ τ₂ →
          (C_set τ₁ τ₂ i₁ i₂).Nontrivial →
          ∃ u v : ℝ × ℝ,
            u ≠ v ∧
            u ∈ closedSquare2 1 ∧
            v ∈ closedSquare2 1 ∧
            C_set τ₁ τ₂ i₁ i₂ = segment ℝ u v ∧
            (∀ α ∈ Set.Ioo (0 : ℝ) 1,
              let p_α := (1 - α) • u + α • v
              max (|p_α.1|) (|p_α.2|) < 1 ∧
              p_α ∈ interior (triHull2D (crossDomTri2D m τ₁)) ∧
              (∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ p_α) ≠ h.2) ∧
              (∃ q_α ∈ interior (triHull2D (crossDomTri2D m τ₂)),
                Θ (ψ₀ p_α) = ψ₀ q_α ∧
                ∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ q_α) ≠ h.2)) ∧
            (∀ p ∈ planes_til, p.1 ≠ 0 →
              ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1, inner ℝ p.1 (ψ₀ ((1 - α) • u + α • v)) = p.2))) ∧
      (∀ (p₀ q₀ : ℝ × ℝ) (τ₁ τ₂ : (Fin (2 * m) × Fin (2 * m)) × Fin 4),
        p₀ ∈ S_sing →
        q₀ ∈ closedSquare2 1 →
        Θ (ψ₀ p₀) = ψ₀ q₀ →
        p₀ ∈ interior (triHull2D (crossDomTri2D m τ₁)) →
        q₀ ∈ interior (triHull2D (crossDomTri2D m τ₂)) →
        (∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ p₀) ≠ h.2) →
        (∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ q₀) ≠ h.2) →
        ∃ i₁ i₂ : Fin cleanPieces.length,
          p₀ ∈ C_set τ₁ τ₂ i₁ i₂ ∧
          (C_set τ₁ τ₂ i₁ i₂).Nontrivial ∧
          (∀ u v : ℝ × ℝ, C_set τ₁ τ₂ i₁ i₂ = segment ℝ u v → p₀ ∈ openSegment ℝ u v) ∧
          (∀ (τ₁' τ₂' : (Fin (2 * m) × Fin (2 * m)) × Fin 4) (j₁ j₂ : Fin cleanPieces.length),
            p₀ ∈ C_set τ₁' τ₂' j₁ j₂ →
            τ₁' = τ₁ ∧ τ₂' = τ₂ ∧ j₁ = i₁ ∧ j₂ = i₂)) :=
by
  classical
  intro d₀ D_til Θ planes_til cleanPieces deckPlanes richPlanes m ε_bic ρ_gp gv cv
    hClean hGP hCore hMesh Ψ ψ₀ S_sing C_set
  rcases hClean with
    ⟨_, _, hD_sub_cube, hMaps_Θ, hInvSep_Θ, _, _, hDeckInRich, hPlanesInRich, _,
      hCleanPieces, hDisjCleanInt, hCleanCover, hCleanUniqueSmooth, hCleanSingleCrease, _⟩
  rcases hGP with ⟨_, _, _, _, hGP_tri, hGP_pair⟩
  rcases hCore with ⟨hSqTri, hTriInter, _, _, hMapsΨ, _, _, hSideΨ, _⟩
  rcases hMesh with ⟨_, _, hTriVertInj, hTriProps, hInjΨ₀, hΨ₀ZBound, hDisjPair, _⟩

  
  have hInnerEq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [mul_comm]
  have hCrossDet : ∀ u v w : R3, inner ℝ (crossR3 u v) w = det3Vec u v w := by
    intro u v w
    rw [hInnerEq]
    change (u 1 * v 2 - u 2 * v 1) * w 0 + (u 2 * v 0 - u 0 * v 2) * w 1 +
      (u 0 * v 1 - u 1 * v 0) * w 2 = det3Vec u v w
    dsimp only [det3Vec]
    ring
  have hCrossSelfL : ∀ u v : R3, inner ℝ (crossR3 u v) u = 0 := by
    intro u v; rw [hCrossDet]; dsimp only [det3Vec]; ring
  have hCrossSelfR : ∀ u v : R3, inner ℝ (crossR3 u v) v = 0 := by
    intro u v; rw [hCrossDet]; dsimp only [det3Vec]; ring
  have hBacCab : ∀ a b w : R3,
      crossR3 (crossR3 a b) w = (inner ℝ a w) • b - (inner ℝ b w) • a := by
    intro a b w
    ext i
    rw [hInnerEq, hInnerEq]
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hOrthLine : ∀ {n₁ n₂' w p_n : R3},
      crossR3 n₁ n₂' ≠ 0 → w ≠ 0 →
      inner ℝ n₁ w = 0 → inner ℝ n₂' w = 0 → inner ℝ p_n w = 0 →
      det3Vec n₁ n₂' p_n = 0 := by
    intro n₁ n₂' w p_n hd hw h1 h2 hp
    let d := crossR3 n₁ n₂'
    have hcw : crossR3 d w = 0 := by
      dsimp only [d]
      rw [hBacCab, h1, h2, zero_smul, zero_smul, sub_self]
    have hcol : (inner ℝ d d) • w = (inner ℝ w d) • d := by
      have h0 : crossR3 (crossR3 d w) d = 0 := by
        rw [hcw]
        ext i; fin_cases i <;> simp [crossR3, BraidClosure.mkR3]
      rw [hBacCab, sub_eq_zero] at h0
      exact h0
    have hdd_ne : inner ℝ d d ≠ 0 := inner_self_eq_zero.not.mpr hd
    have hwd_ne : inner ℝ w d ≠ 0 := by
      intro hwd0
      have hdw0 : (inner ℝ d d) • w = 0 := by rw [hcol, hwd0, zero_smul]
      rcases smul_eq_zero.mp hdw0 with h1' | h2'
      · exact hdd_ne h1'
      · exact hw h2'
    have hinner_eq : (inner ℝ d d) * inner ℝ p_n w = (inner ℝ w d) * inner ℝ p_n d := by
      calc (inner ℝ d d) * inner ℝ p_n w
          = inner ℝ p_n ((inner ℝ d d) • w) := (inner_smul_right _ _ _).symm
        _ = inner ℝ p_n ((inner ℝ w d) • d) := by rw [hcol]
        _ = (inner ℝ w d) * inner ℝ p_n d := inner_smul_right _ _ _
    rw [hp, mul_zero] at hinner_eq
    have hpd0 : inner ℝ p_n d = 0 := by
      rcases mul_eq_zero.mp hinner_eq.symm with h1' | h2'
      · exact absurd h1' hwd_ne
      · exact h2'
    rw [← hCrossDet, real_inner_comm]
    exact hpd0
  have hDet3Linear : ∀ (f : R3 →ₗ[ℝ] R3) (a b c : R3),
      det3Vec (f a) (f b) (f c) =
        det3Vec (f (BraidClosure.mkR3 1 0 0))
                (f (BraidClosure.mkR3 0 1 0))
                (f (BraidClosure.mkR3 0 0 1)) * det3Vec a b c := by
    intro f a b c
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    have hBasis : ∀ v : R3, v = v 0 • e₀ + v 1 • e₁ + v 2 • e₂ := by
      intro v
      ext i
      fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
    have hfa : f a = a 0 • f e₀ + a 1 • f e₁ + a 2 • f e₂ := by
      conv_lhs => rw [hBasis a]
      simp only [map_add, map_smul]
    have hfb : f b = b 0 • f e₀ + b 1 • f e₁ + b 2 • f e₂ := by
      conv_lhs => rw [hBasis b]
      simp only [map_add, map_smul]
    have hfc : f c = c 0 • f e₀ + c 1 • f e₁ + c 2 • f e₂ := by
      conv_lhs => rw [hBasis c]
      simp only [map_add, map_smul]
    rw [hfa, hfb, hfc]
    dsimp only [det3Vec]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hAffComb2to3 : ∀ (A : (ℝ × ℝ) →ᵃ[ℝ] R3) (x y : ℝ × ℝ) (t : ℝ),
      A ((1 - t) • x + t • y) = (1 - t) • A x + t • A y := by
    intro A x y t
    rw [← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  have hAffComb3to3 : ∀ (A : R3 →ᵃ[ℝ] R3) (x y : R3) (t : ℝ),
      A ((1 - t) • x + t • y) = (1 - t) • A x + t • A y := by
    intro A x y t
    rw [← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  have hAffComb3to2 : ∀ (A : R3 →ᵃ[ℝ] (ℝ × ℝ)) (x y : R3) (t : ℝ),
      A ((1 - t) • x + t • y) = (1 - t) • A x + t • A y := by
    intro A x y t
    rw [← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  have hAff2DDecomp : ∀ (L : (ℝ × ℝ) →ᵃ[ℝ] R3) (p : ℝ × ℝ),
      L p = p.1 • L.linear (1, 0) + p.2 • L.linear (0, 1) + L (0, 0) := by
    intro L p
    have hp : p = (p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ))) +ᵥ ((0 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hp]
    rw [AffineMap.map_vadd, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, vadd_eq_add]

  
  let TriIdx := (Fin (2 * m) × Fin (2 * m)) × Fin 4
  have hTriSubSq : ∀ τ : TriIdx, triHull2D (crossDomTri2D m τ) ⊆ closedSquare2 1 := by
    intro τ p hp
    rw [hSqTri.2.2]
    exact ⟨crossDomTri2D m τ, (hTriProps τ).1, hp⟩
  have hmkCubeMem : ∀ p ∈ closedSquare2 1, mkCubePt p 0 ∈ closedCube3 1 := by
    intro p hp i
    fin_cases i
    · change |p.1| ≤ 1; exact hp.1
    · change |p.2| ≤ 1; exact hp.2
    · change |(0 : ℝ)| ≤ 1; norm_num
  have hPsiOpenCube : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) < 1 → ψ₀ p ∈ openCube3 1 := by
    intro p hp hmax
    have hmk : mkCubePt p 0 ∈ closedCube3 1 := hmkCubeMem p hp
    have hΨ_mem := hMapsΨ hmk
    have hSide := (hSideΨ (mkCubePt p 0) hmk).2.2.2.2
    have hmk_xy : max (|(mkCubePt p 0) 0|) (|(mkCubePt p 0) 1|) = max (|p.1|) (|p.2|) := rfl
    have hΨ_ne1 : max (|ψ₀ p 0|) (|ψ₀ p 1|) ≠ 1 := by
      intro hEq
      have h1 : max (|p.1|) (|p.2|) = 1 := hmk_xy ▸ hSide.mp hEq
      linarith
    have hΨ_le1 : max (|ψ₀ p 0|) (|ψ₀ p 1|) ≤ 1 := max_le (hΨ_mem.1 0) (hΨ_mem.1 1)
    have hΨ_lt1 : max (|ψ₀ p 0|) (|ψ₀ p 1|) < 1 := lt_of_le_of_ne hΨ_le1 hΨ_ne1
    intro i
    fin_cases i
    · exact lt_of_le_of_lt (le_max_left _ _) hΨ_lt1
    · exact lt_of_le_of_lt (le_max_right _ _) hΨ_lt1
    · exact lt_of_le_of_lt hΨ_mem.2 (by norm_num)

  have hLiftChart : ∀ τ : TriIdx,
      let T := crossDomTri2D m τ
      let Δ := crossLiftTri3D m gv cv τ
      ∃ (L_τ : (ℝ × ℝ) →ᵃ[ℝ] R3) (π_τ : R3 →ᵃ[ℝ] (ℝ × ℝ)),
        (∀ p : ℝ × ℝ, π_τ (L_τ p) = p) ∧
        Set.EqOn ψ₀ L_τ (triHull2D T) ∧
        L_τ T.1 = Δ.1 ∧ L_τ T.2.1 = Δ.2.1 ∧ L_τ T.2.2 = Δ.2.2 ∧
        Set.range L_τ = {y : R3 | inner ℝ (crossR3 (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1)) (y - Δ.1) = 0} :=
    fun τ => (hTriProps τ).2.2.2.2 (hGP_tri τ).1

  have hConvAffPlane : ∀ (n y₀ : R3), Convex ℝ {y : R3 | inner ℝ n (y - y₀) = 0} := by
    intro n y₀ x hx y hy a b _ _ hab
    change inner ℝ n ((a • x + b • y) - y₀) = 0
    have hsub : (a • x + b • y) - y₀ = a • (x - y₀) + b • (y - y₀) := by
      calc (a • x + b • y) - y₀ = (a • x + b • y) - (a + b) • y₀ := by rw [hab, one_smul]
        _ = a • (x - y₀) + b • (y - y₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, hx, hy]
    ring

  have hMapInAff : ∀ (τ₂ : TriIdx) (M₂ : R3 →ᵃ[ℝ] R3),
      let Δ₂ := crossLiftTri3D m gv cv τ₂
      let n₂' := crossR3 (M₂ Δ₂.2.1 - M₂ Δ₂.1) (M₂ Δ₂.2.2 - M₂ Δ₂.1)
      ∀ q ∈ triHull2D (crossDomTri2D m τ₂),
        inner ℝ n₂' (M₂ (ψ₀ q) - M₂ Δ₂.1) = 0 := by
    intro τ₂ M₂ Δ₂ n₂' q hq
    let T₂ := crossDomTri2D m τ₂
    obtain ⟨L₂, _, _, hEq₂, hL2_1, hL2_2, hL2_3, _⟩ := hLiftChart τ₂
    let aff₂' : Set R3 := {y : R3 | inner ℝ n₂' (y - M₂ Δ₂.1) = 0}
    have hConvPre : Convex ℝ ((M₂.comp L₂) ⁻¹' aff₂') :=
      (hConvAffPlane n₂' (M₂ Δ₂.1)).affine_preimage (M₂.comp L₂)
    have hSubHull : triHull2D T₂ ⊆ (M₂.comp L₂) ⁻¹' aff₂' := by
      refine convexHull_min ?_ hConvPre
      intro p hp
      rcases hp with rfl | rfl | rfl
      · change inner ℝ n₂' (M₂ (L₂ T₂.1) - M₂ Δ₂.1) = 0
        rw [hL2_1, sub_self, inner_zero_right]
      · change inner ℝ n₂' (M₂ (L₂ T₂.2.1) - M₂ Δ₂.1) = 0
        rw [hL2_2]; exact hCrossSelfL _ _
      · change inner ℝ n₂' (M₂ (L₂ T₂.2.2) - M₂ Δ₂.1) = 0
        rw [hL2_3]; exact hCrossSelfR _ _
    have hMem := hSubHull hq
    change inner ℝ n₂' (M₂ (L₂ q) - M₂ Δ₂.1) = 0 at hMem
    rwa [← hEq₂ hq] at hMem

  have hClosedPolyCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons g gs ih =>
      have hEq : polyCellSet (g :: gs) = {x : R3 | inner ℝ g.1 x ≤ g.2} ∩ polyCellSet gs := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hConvPolyCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hOpenStrictCell : ∀ H : PolyCell3, IsOpen {x : R3 | ∀ g ∈ H, inner ℝ g.1 x < g.2} := by
    intro H
    induction H with
    | nil =>
      have hEq : {x : R3 | ∀ g ∈ ([] : PolyCell3), inner ℝ g.1 x < g.2} = Set.univ := by
        ext x; simp
      rw [hEq]; exact isOpen_univ
    | cons g gs ih =>
      have hEq : {x : R3 | ∀ h ∈ g :: gs, inner ℝ h.1 x < h.2} =
          {x : R3 | inner ℝ g.1 x < g.2} ∩ {x : R3 | ∀ h ∈ gs, inner ℝ h.1 x < h.2} := by
        ext x; simp
      rw [hEq]
      exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih

  have hCompTriHull : ∀ τ : TriIdx, IsCompact (triHull2D (crossDomTri2D m τ)) := by
    intro τ
    let T := crossDomTri2D m τ
    let D : ℝ := det2D (T.2.1 - T.1) (T.2.2 - T.1)
    have hD_pos : 0 < D := hSqTri.1 T (hTriProps τ).1
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let b_f : ℝ × ℝ → ℝ := fun p => det2D (p - T.1) (T.2.2 - T.1) / D
    let c_f : ℝ × ℝ → ℝ := fun p => det2D (T.2.1 - T.1) (p - T.1) / D
    let a_f : ℝ × ℝ → ℝ := fun p => 1 - b_f p - c_f p
    have hContB : Continuous b_f := by
      dsimp only [b_f, det2D]
      fun_prop
    have hContC : Continuous c_f := by
      dsimp only [c_f, det2D]
      fun_prop
    have hContA : Continuous a_f := (continuous_const.sub hContB).sub hContC
    let S_bary : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ a_f p ∧ 0 ≤ b_f p ∧ 0 ≤ c_f p}
    have hClosedBary : IsClosed S_bary :=
      (isClosed_le continuous_const hContA).inter
        ((isClosed_le continuous_const hContB).inter (isClosed_le continuous_const hContC))
    have hEqHull : triHull2D T = S_bary := by
      refine Set.Subset.antisymm ?_ ?_
      · refine convexHull_min ?_ ?_
        · intro p hp
          rcases hp with rfl | rfl | rfl
          · have hb0 : b_f T.1 = 0 := by dsimp [b_f, det2D]; ring
            have hc0 : c_f T.1 = 0 := by dsimp [c_f, det2D]; ring
            exact ⟨by dsimp [a_f]; linarith, le_of_eq hb0.symm, le_of_eq hc0.symm⟩
          · have hb1 : b_f T.2.1 = 1 := div_self hD_ne
            have hc0 : c_f T.2.1 = 0 := by dsimp [c_f, det2D]; ring
            exact ⟨by dsimp [a_f]; linarith, by linarith, le_of_eq hc0.symm⟩
          · have hb0 : b_f T.2.2 = 0 := by dsimp [b_f, det2D]; ring
            have hc1 : c_f T.2.2 = 1 := div_self hD_ne
            exact ⟨by dsimp [a_f]; linarith, le_of_eq hb0.symm, by linarith⟩
        · intro x hx y hy r s hr hs hrs
          have hs_eq : s = 1 - r := by linarith
          have hb : b_f (r • x + s • y) = r * b_f x + s * b_f y := by
            apply mul_right_cancel₀ hD_ne
            rw [div_mul_cancel₀ _ hD_ne, add_mul, mul_assoc, mul_assoc,
              div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne, hs_eq]
            dsimp only [det2D]
            simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          have hc : c_f (r • x + s • y) = r * c_f x + s * c_f y := by
            apply mul_right_cancel₀ hD_ne
            rw [div_mul_cancel₀ _ hD_ne, add_mul, mul_assoc, mul_assoc,
              div_mul_cancel₀ _ hD_ne, div_mul_cancel₀ _ hD_ne, hs_eq]
            dsimp only [det2D]
            simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          have ha : a_f (r • x + s • y) = r * a_f x + s * a_f y := by
            dsimp only [a_f]; rw [hb, hc, hs_eq]; ring
          exact ⟨by rw [ha]; exact add_nonneg (mul_nonneg hr hx.1) (mul_nonneg hs hy.1),
                 by rw [hb]; exact add_nonneg (mul_nonneg hr hx.2.1) (mul_nonneg hs hy.2.1),
                 by rw [hc]; exact add_nonneg (mul_nonneg hr hx.2.2) (mul_nonneg hs hy.2.2)⟩
      · intro p ⟨ha0, hb0, hc0⟩
        have hRecon : p = a_f p • T.1 + b_f p • T.2.1 + c_f p • T.2.2 := by
          have hbD : b_f p * D = det2D (p - T.1) (T.2.2 - T.1) := div_mul_cancel₀ _ hD_ne
          have hcD : c_f p * D = det2D (T.2.1 - T.1) (p - T.1) := div_mul_cancel₀ _ hD_ne
          ext
          · apply mul_right_cancel₀ hD_ne
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            calc p.1 * D
                = T.1.1 * D + det2D (p - T.1) (T.2.2 - T.1) * (T.2.1.1 - T.1.1) +
                    det2D (T.2.1 - T.1) (p - T.1) * (T.2.2.1 - T.1.1) := by
                  dsimp only [D, det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
              _ = T.1.1 * D + (b_f p * D) * (T.2.1.1 - T.1.1) +
                    (c_f p * D) * (T.2.2.1 - T.1.1) := by rw [hbD, hcD]
              _ = (a_f p * T.1.1 + b_f p * T.2.1.1 + c_f p * T.2.2.1) * D := by
                  dsimp only [a_f]; ring
          · apply mul_right_cancel₀ hD_ne
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            calc p.2 * D
                = T.1.2 * D + det2D (p - T.1) (T.2.2 - T.1) * (T.2.1.2 - T.1.2) +
                    det2D (T.2.1 - T.1) (p - T.1) * (T.2.2.2 - T.1.2) := by
                  dsimp only [D, det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
              _ = T.1.2 * D + (b_f p * D) * (T.2.1.2 - T.1.2) +
                    (c_f p * D) * (T.2.2.2 - T.1.2) := by rw [hbD, hcD]
              _ = (a_f p * T.1.2 + b_f p * T.2.1.2 + c_f p * T.2.2.2) * D := by
                  dsimp only [a_f]; ring
        have h1_mem : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inl rfl)
        have h2_mem : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
        have h3_mem : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
        have hSum : a_f p + b_f p + c_f p = 1 := by dsimp only [a_f]; ring
        by_cases hab0 : a_f p + b_f p = 0
        · have ha_z : a_f p = 0 := by linarith
          have hb_z : b_f p = 0 := by linarith
          have hc_o : c_f p = 1 := by linarith
          rw [hRecon, ha_z, hb_z, hc_o, zero_smul, zero_smul, one_smul, add_zero, zero_add]
          exact h3_mem
        · have hab_pos : 0 < a_f p + b_f p := lt_of_le_of_ne (add_nonneg ha0 hb0) (Ne.symm hab0)
          let q : ℝ × ℝ := (a_f p / (a_f p + b_f p)) • T.1 + (b_f p / (a_f p + b_f p)) • T.2.1
          have hq_mem : q ∈ triHull2D T :=
            (convex_convexHull ℝ _) h1_mem h2_mem (div_nonneg ha0 (le_of_lt hab_pos))
              (div_nonneg hb0 (le_of_lt hab_pos))
              (by rw [← add_div, div_self hab0])
          have hp_q : p = (a_f p + b_f p) • q + c_f p • T.2.2 := by
            conv_lhs => rw [hRecon]
            dsimp only [q]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab0, mul_div_cancel₀ _ hab0]
          rw [hp_q]
          exact (convex_convexHull ℝ _) hq_mem h3_mem (le_of_lt hab_pos) hc0 hSum
    have hCompSq : IsCompact (closedSquare2 1) := by
      have hSqEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
        ext p
        simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
      rw [hSqEq]
      exact isCompact_Icc.prod isCompact_Icc
    exact IsCompact.of_isClosed_subset hCompSq (hEqHull ▸ hClosedBary) (hTriSubSq τ)

  
  
  
  have hCFwd : ∀ (p q : ℝ × ℝ) (τ₁ τ₂ : TriIdx) (i₁ i₂ : Fin cleanPieces.length),
      p ∈ C_set τ₁ τ₂ i₁ i₂ → q ∈ closedSquare2 1 → Θ (ψ₀ p) = ψ₀ q →
      q ∈ C_set τ₂ τ₁ i₂ i₁ := by
    intro p q τ₁ τ₂ i₁ i₂ hp hq_sq hΘ_pq
    rcases hp with ⟨hp_tri, hp_P1, hq_P2, ⟨q', hq'_tri, hq'_eq⟩⟩
    let P₁ := cleanPieces[i₁.val]'i₁.isLt
    let P₂ := cleanPieces[i₂.val]'i₂.isLt
    have hP₁_props := hCleanPieces P₁ (List.getElem_mem _)
    have hP₂_props := hCleanPieces P₂ (List.getElem_mem _)
    have hp_D : ψ₀ p ∈ D_til := hP₁_props.2.2.1 hp_P1
    have hP₁_eq : P₁.2 (ψ₀ p) = ψ₀ q := by
      rw [← hP₁_props.2.2.2.2.1 hp_P1, hΘ_pq]
    rw [hP₁_eq] at hq_P2 hq'_eq
    have hq'_sq : q' ∈ closedSquare2 1 := hTriSubSq τ₂ hq'_tri
    have hq'_eq_q : q' = q := hInjΨ₀ hq'_sq hq_sq hq'_eq
    rw [hq'_eq_q] at hq'_tri
    have hΘ_qp : Θ (ψ₀ q) = ψ₀ p := by
      rw [← hΘ_pq, (hInvSep_Θ (ψ₀ p) hp_D).1]
    have hP₂_eq : P₂.2 (ψ₀ q) = ψ₀ p := by
      rw [← hP₂_props.2.2.2.2.1 hq_P2, hΘ_qp]
    exact ⟨hq'_tri, hq_P2, hP₂_eq.symm ▸ hp_P1, ⟨p, hp_tri, hP₂_eq.symm⟩⟩

  have hCSubSing : ∀ (τ₁ τ₂ : TriIdx) (i₁ i₂ : Fin cleanPieces.length),
      C_set τ₁ τ₂ i₁ i₂ ⊆ S_sing := by
    intro τ₁ τ₂ i₁ i₂ p hp
    rcases hp with ⟨hp_tri, hp_P1, _, ⟨q, hq_tri, hq_eq⟩⟩
    let P₁ := cleanPieces[i₁.val]'i₁.isLt
    have hP₁_props := hCleanPieces P₁ (List.getElem_mem _)
    have hp_D : ψ₀ p ∈ D_til := hP₁_props.2.2.1 hp_P1
    have hΘ_pq : Θ (ψ₀ p) = ψ₀ q := by
      rw [hP₁_props.2.2.2.2.1 hp_P1]
      exact hq_eq.symm
    have hqp_ne : q ≠ p := (hDisjPair τ₁ τ₂ p hp_tri q hq_tri hp_D hΘ_pq).1
    exact ⟨hTriSubSq τ₁ hp_tri, q, hTriSubSq τ₂ hq_tri, hqp_ne, hp_D, hΘ_pq⟩

  have hPartnerMain : ∀ p₀ ∈ S_sing,
      (∀ τ : TriIdx,
        p₀ ∉ ({(crossDomTri2D m τ).1, (crossDomTri2D m τ).2.1, (crossDomTri2D m τ).2.2} : Set (ℝ × ℝ))) ∧
      ∃ q₀ ∈ S_sing, q₀ ≠ p₀ ∧ Θ (ψ₀ p₀) = ψ₀ q₀ ∧
        (∀ q' ∈ closedSquare2 1, Θ (ψ₀ p₀) = ψ₀ q' → q' = q₀) ∧
        ∀ (τ₁ τ₂ : TriIdx) (i₁ i₂ : Fin cleanPieces.length),
          (p₀ ∈ C_set τ₁ τ₂ i₁ i₂ ↔ q₀ ∈ C_set τ₂ τ₁ i₂ i₁) := by
    intro p₀ hp₀
    rcases hp₀ with ⟨hp₀_sq, q₀, hq₀_sq, hqp_ne, hp₀_D, hΘ_pq⟩
    change ψ₀ p₀ ∈ D_til at hp₀_D
    change Θ (ψ₀ p₀) = ψ₀ q₀ at hΘ_pq
    have hq₀_D : ψ₀ q₀ ∈ D_til := hΘ_pq ▸ hMaps_Θ hp₀_D
    have hΘ_qp : Θ (ψ₀ q₀) = ψ₀ p₀ := by
      rw [← hΘ_pq, (hInvSep_Θ (ψ₀ p₀) hp₀_D).1]
    have hq₀_sing : q₀ ∈ S_sing :=
      ⟨hq₀_sq, p₀, hp₀_sq, hqp_ne.symm, hq₀_D, hΘ_qp⟩
    have hUniq : ∀ q' ∈ closedSquare2 1, Θ (ψ₀ p₀) = ψ₀ q' → q' = q₀ := by
      intro q' hq'_sq hΘ_q'
      exact hInjΨ₀ hq'_sq hq₀_sq (hΘ_q'.symm.trans hΘ_pq)
    refine ⟨?_, q₀, hq₀_sing, hqp_ne, hΘ_pq, hUniq, fun τ₁ τ₂ i₁ i₂ =>
      ⟨fun hp => hCFwd p₀ q₀ τ₁ τ₂ i₁ i₂ hp hq₀_sq hΘ_pq,
       fun hq => hCFwd q₀ p₀ τ₂ τ₁ i₂ i₁ hq hp₀_sq hΘ_qp⟩⟩
    intro τ₁ hp_vert
    let T₁ := crossDomTri2D m τ₁
    let Δ₁ := crossLiftTri3D m gv cv τ₁
    obtain ⟨L₁, _, _, hEq₁, hL1_1, hL1_2, hL1_3, _⟩ := hLiftChart τ₁
    have hp₀_tri : p₀ ∈ triHull2D T₁ := subset_convexHull ℝ _ hp_vert
    have hy₁_vert : ψ₀ p₀ ∈ ({Δ₁.1, Δ₁.2.1, Δ₁.2.2} : Set R3) := by
      rw [hEq₁ hp₀_tri]
      rcases hp_vert with rfl | rfl | rfl
      · exact Or.inl hL1_1
      · exact Or.inr (Or.inl hL1_2)
      · exact Or.inr (Or.inr hL1_3)
    have hq₀_in_union : q₀ ∈ {p : ℝ × ℝ | ∃ T ∈ crossedGridTris m, p ∈ triHull2D T} := by
      rwa [← hSqTri.2.2]
    rcases hq₀_in_union with ⟨T_q, hTq_mem, hq₀_Tq⟩
    rcases List.mem_map.mp hTq_mem with ⟨τ₂, _, rfl⟩
    have hDisj₁₂ : DisjointCrossTri m τ₁ τ₂ :=
      (hDisjPair τ₁ τ₂ p₀ hp₀_tri q₀ hq₀_Tq hp₀_D hΘ_pq).2
    have hq₀_z : |ψ₀ q₀ 2| < 1 := (hΨ₀ZBound q₀ hq₀_sq).1
    have hΘq₀_z : |Θ (ψ₀ q₀) 2| < 1 := by
      rw [hΘ_qp]
      exact (hΨ₀ZBound p₀ hp₀_sq).1
    obtain ⟨δ, hδ_pos, hBallCover⟩ := hCleanCover (ψ₀ q₀) hq₀_D hq₀_z hΘq₀_z
    have hq₀_cube : ψ₀ q₀ ∈ closedCube3 1 := hD_sub_cube hq₀_D
    have hnorm0 : ‖ψ₀ q₀ - ψ₀ q₀‖ < δ := by rw [sub_self, norm_zero]; exact hδ_pos
    obtain ⟨⟨P₂, hP₂_mem, hq₀_P2⟩, _⟩ := hBallCover (ψ₀ q₀) hq₀_cube hnorm0
    have hP₂_eq : P₂.2 (ψ₀ q₀) = ψ₀ p₀ := by
      rw [← (hCleanPieces P₂ hP₂_mem).2.2.2.2.1 hq₀_P2, hΘ_qp]
    have hInAff₂ := hMapInAff τ₂ P₂.2 q₀ hq₀_Tq
    rw [hP₂_eq] at hInAff₂
    exact (hGP_pair τ₁ τ₂ hDisj₁₂ P₂ hP₂_mem).2.1 (ψ₀ p₀) hy₁_vert hInAff₂

  have hCNontrivFwd : ∀ (τ₁ τ₂ : TriIdx) (i₁ i₂ : Fin cleanPieces.length),
      (C_set τ₁ τ₂ i₁ i₂).Nontrivial → (C_set τ₂ τ₁ i₂ i₁).Nontrivial := by
    intro τ₁ τ₂ i₁ i₂ ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩
    obtain ⟨_, q₁, _, _, hΘ₁, _, hBij₁⟩ := hPartnerMain p₁ (hCSubSing τ₁ τ₂ i₁ i₂ hp₁)
    obtain ⟨_, q₂, _, _, hΘ₂, _, hBij₂⟩ := hPartnerMain p₂ (hCSubSing τ₁ τ₂ i₁ i₂ hp₂)
    refine ⟨q₁, (hBij₁ τ₁ τ₂ i₁ i₂).mp hp₁, q₂, (hBij₂ τ₁ τ₂ i₁ i₂).mp hp₂, ?_⟩
    intro hq_eq
    have hp₁_sing := hCSubSing τ₁ τ₂ i₁ i₂ hp₁
    have hp₂_sing := hCSubSing τ₁ τ₂ i₁ i₂ hp₂
    have hψ_eq : ψ₀ p₁ = ψ₀ p₂ := by
      calc ψ₀ p₁ = Θ (Θ (ψ₀ p₁)) := ((hInvSep_Θ _ hp₁_sing.2.choose_spec.2.2.1).1).symm
        _ = Θ (ψ₀ q₁) := by rw [hΘ₁]
        _ = Θ (ψ₀ q₂) := by rw [hq_eq]
        _ = Θ (Θ (ψ₀ p₂)) := by rw [← hΘ₂]
        _ = ψ₀ p₂ := (hInvSep_Θ _ hp₂_sing.2.choose_spec.2.2.1).1
    exact hp_ne (hInjΨ₀ hp₁_sing.1 hp₂_sing.1 hψ_eq)

  
  
  
  have hSegExtract : ∀ (τ₁ τ₂ : TriIdx) (i₁ i₂ : Fin cleanPieces.length),
      DisjointCrossTri m τ₁ τ₂ →
      (C_set τ₁ τ₂ i₁ i₂).Nontrivial →
      ∃ u v : ℝ × ℝ,
        u ≠ v ∧
        u ∈ closedSquare2 1 ∧
        v ∈ closedSquare2 1 ∧
        C_set τ₁ τ₂ i₁ i₂ = segment ℝ u v ∧
        (∀ α ∈ Set.Ioo (0 : ℝ) 1,
          let p_α := (1 - α) • u + α • v
          max (|p_α.1|) (|p_α.2|) < 1 ∧
          p_α ∈ interior (triHull2D (crossDomTri2D m τ₁))) ∧
        (∀ p ∈ planes_til, p.1 ≠ 0 →
          ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1, inner ℝ p.1 (ψ₀ ((1 - α) • u + α • v)) = p.2) := by
    intro τ₁ τ₂ i₁ i₂ hDisj hNontriv
    let T₁ := crossDomTri2D m τ₁
    let T₂ := crossDomTri2D m τ₂
    let Δ₁ := crossLiftTri3D m gv cv τ₁
    let Δ₂ := crossLiftTri3D m gv cv τ₂
    let P₁ := cleanPieces[i₁.val]'i₁.isLt
    let P₂ := cleanPieces[i₂.val]'i₂.isLt
    let M₁ := P₁.2
    let M₂ := P₂.2
    have hP₁_props := hCleanPieces P₁ (List.getElem_mem _)
    have hP₂_props := hCleanPieces P₂ (List.getElem_mem _)
    obtain ⟨L₁, π₁, hLeft₁, hEq₁, hL1_1, hL1_2, hL1_3, hRange₁⟩ := hLiftChart τ₁
    obtain ⟨L₂, _, _, hEq₂, _, _, _, _⟩ := hLiftChart τ₂
    let n₁ := crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1)
    let n₂' := crossR3 (M₂ Δ₂.2.1 - M₂ Δ₂.1) (M₂ Δ₂.2.2 - M₂ Δ₂.1)
    obtain ⟨hCrossNe, hVert1Avoid, _, _, _, _, _, _, _, _, hDetRichNe⟩ :=
      hGP_pair τ₁ τ₂ hDisj P₂ (List.getElem_mem _)

    
    have hImgEq₂ : (fun q => crossedGridBicollar m ε_bic gv cv (mkCubePt q 0)) '' triHull2D T₂ =
        L₂ '' triHull2D T₂ := hEq₂.image_eq
    let S_rhs : Set (ℝ × ℝ) :=
      L₁ ⁻¹' polyCellSet P₁.1 ∩ (M₁.comp L₁) ⁻¹' (polyCellSet P₂.1 ∩ L₂ '' triHull2D T₂)
    have hCset_eq : C_set τ₁ τ₂ i₁ i₂ = triHull2D T₁ ∩ S_rhs := by
      ext p
      simp only [C_set, cellPairDoubleSet, S_rhs, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_preimage, AffineMap.comp_apply]
      constructor
      · rintro ⟨hp_tri, hp_P1, hp_M1⟩
        have hψ : crossedGridBicollar m ε_bic gv cv (mkCubePt p 0) = L₁ p := hEq₁ hp_tri
        rw [hψ] at hp_P1 hp_M1
        rw [hImgEq₂] at hp_M1
        exact ⟨hp_tri, hp_P1, hp_M1⟩
      · rintro ⟨hp_tri, hp_P1, hp_M1⟩
        have hψ : crossedGridBicollar m ε_bic gv cv (mkCubePt p 0) = L₁ p := hEq₁ hp_tri
        rw [hψ, hImgEq₂]
        exact ⟨hp_tri, hp_P1, hp_M1⟩
    have hCompT₁ : IsCompact (triHull2D T₁) := hCompTriHull τ₁
    have hCompT₂ : IsCompact (triHull2D T₂) := hCompTriHull τ₂
    have hCompImg₂ : IsCompact (L₂ '' triHull2D T₂) :=
      hCompT₂.image L₂.continuous_of_finiteDimensional
    have hClosedSrhs : IsClosed S_rhs :=
      ((hClosedPolyCell P₁.1).preimage L₁.continuous_of_finiteDimensional).inter
        (((hClosedPolyCell P₂.1).inter hCompImg₂.isClosed).preimage
          (M₁.comp L₁).continuous_of_finiteDimensional)
    have hCompC : IsCompact (C_set τ₁ τ₂ i₁ i₂) := by
      rw [hCset_eq]
      exact hCompT₁.inter_right hClosedSrhs
    have hConvC : Convex ℝ (C_set τ₁ τ₂ i₁ i₂) := by
      rw [hCset_eq]
      exact (convex_convexHull ℝ _).inter
        (((hConvPolyCell P₁.1).affine_preimage L₁).inter
          (((hConvPolyCell P₂.1).inter ((convex_convexHull ℝ _).affine_image L₂)).affine_preimage
            (M₁.comp L₁)))

    
    let f_lin : ℝ × ℝ → ℝ := fun p => inner ℝ n₂' (L₁ p - M₂ Δ₂.1)
    have hf_zero_on_C : ∀ p ∈ C_set τ₁ τ₂ i₁ i₂, f_lin p = 0 := by
      intro p hp
      rcases hp with ⟨hp_tri, hp_P1, hq_P2, ⟨q, hq_tri, hq_eq⟩⟩
      have hp_D : ψ₀ p ∈ D_til := hP₁_props.2.2.1 hp_P1
      have hP₁_eq : M₁ (ψ₀ p) = Θ (ψ₀ p) := (hP₁_props.2.2.2.2.1 hp_P1).symm
      have hΘ_pq : Θ (ψ₀ p) = ψ₀ q := by rw [← hP₁_eq]; exact hq_eq.symm
      rw [← hq_eq] at hq_P2
      have hΘ_qp : Θ (ψ₀ q) = ψ₀ p := by rw [← hΘ_pq, (hInvSep_Θ (ψ₀ p) hp_D).1]
      have hM₂_eq : M₂ (ψ₀ q) = L₁ p := by
        rw [← hP₂_props.2.2.2.2.1 hq_P2, hΘ_qp, hEq₁ hp_tri]
      have hIn := hMapInAff τ₂ M₂ q hq_tri
      rwa [hM₂_eq] at hIn

    let g₁ : ℝ := inner ℝ n₂' (L₁.linear (1, 0))
    let g₂ : ℝ := inner ℝ n₂' (L₁.linear (0, 1))
    let c₀ : ℝ := inner ℝ n₂' (L₁ (0, 0) - M₂ Δ₂.1)
    have hf_formula : ∀ p : ℝ × ℝ, f_lin p = g₁ * p.1 + g₂ * p.2 + c₀ := by
      intro p
      dsimp only [f_lin, g₁, g₂, c₀]
      have hsub : L₁ p - M₂ Δ₂.1 =
          p.1 • L₁.linear (1, 0) + p.2 • L₁.linear (0, 1) + (L₁ (0, 0) - M₂ Δ₂.1) := by
        rw [hAff2DDecomp L₁ p, add_sub_assoc]
      rw [hsub, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
      ring
    have hg_pos : 0 < g₁ ^ 2 + g₂ ^ 2 := by
      by_contra hle
      have hg1_0 : g₁ = 0 := by nlinarith [sq_nonneg g₁, sq_nonneg g₂]
      have hg2_0 : g₂ = 0 := by nlinarith [sq_nonneg g₁, sq_nonneg g₂]
      have hf_const : ∀ p : ℝ × ℝ, f_lin p = c₀ := by
        intro p; rw [hf_formula, hg1_0, hg2_0]; ring
      have hd1 : inner ℝ (Δ₁.2.1 - Δ₁.1) n₂' = 0 := by
        rw [real_inner_comm]
        have hsub : Δ₁.2.1 - Δ₁.1 = (L₁ T₁.2.1 - M₂ Δ₂.1) - (L₁ T₁.1 - M₂ Δ₂.1) := by
          rw [hL1_2, hL1_1]; abel
        rw [hsub, inner_sub_right]
        change f_lin T₁.2.1 - f_lin T₁.1 = 0
        rw [hf_const, hf_const, sub_self]
      have hd2 : inner ℝ (Δ₁.2.2 - Δ₁.1) n₂' = 0 := by
        rw [real_inner_comm]
        have hsub : Δ₁.2.2 - Δ₁.1 = (L₁ T₁.2.2 - M₂ Δ₂.1) - (L₁ T₁.1 - M₂ Δ₂.1) := by
          rw [hL1_3, hL1_1]; abel
        rw [hsub, inner_sub_right]
        change f_lin T₁.2.2 - f_lin T₁.1 = 0
        rw [hf_const, hf_const, sub_self]
      have hCrossZero : crossR3 n₁ n₂' = 0 := by
        dsimp only [n₁]
        rw [hBacCab, hd1, hd2, zero_smul, zero_smul, sub_self]
      exact hCrossNe hCrossZero

    
    let t_proj : ℝ × ℝ → ℝ := fun p => -g₂ * p.1 + g₁ * p.2
    have ht_cont : Continuous t_proj :=
      (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
    have hInjFT : ∀ {p₁ p₂ : ℝ × ℝ}, f_lin p₁ = f_lin p₂ → t_proj p₁ = t_proj p₂ → p₁ = p₂ := by
      intro p₁ p₂ hf_eq ht_eq
      rw [hf_formula, hf_formula] at hf_eq
      dsimp only [t_proj] at ht_eq
      have hdx : (g₁ ^ 2 + g₂ ^ 2) * (p₁.1 - p₂.1) = 0 := by linear_combination g₁ * hf_eq - g₂ * ht_eq
      have hdy : (g₁ ^ 2 + g₂ ^ 2) * (p₁.2 - p₂.2) = 0 := by linear_combination g₂ * hf_eq + g₁ * ht_eq
      have hx : p₁.1 = p₂.1 := by
        rcases mul_eq_zero.mp hdx with h0 | h1
        · linarith
        · linarith
      have hy : p₁.2 = p₂.2 := by
        rcases mul_eq_zero.mp hdy with h0 | h1
        · linarith
        · linarith
      exact Prod.ext hx hy

    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀_ne⟩ := hNontriv
    obtain ⟨u, hu_C, hu_min⟩ := hCompC.exists_isMinOn ⟨a₀, ha₀⟩ ht_cont.continuousOn
    obtain ⟨v, hv_C, hv_max⟩ := hCompC.exists_isMaxOn ⟨a₀, ha₀⟩ ht_cont.continuousOn
    have hu_le : ∀ p ∈ C_set τ₁ τ₂ i₁ i₂, t_proj u ≤ t_proj p := isMinOn_iff.mp hu_min
    have hv_ge : ∀ p ∈ C_set τ₁ τ₂ i₁ i₂, t_proj p ≤ t_proj v := isMaxOn_iff.mp hv_max
    have hab_t_ne : t_proj a₀ ≠ t_proj b₀ := fun ht_eq =>
      hab₀_ne (hInjFT ((hf_zero_on_C a₀ ha₀).trans (hf_zero_on_C b₀ hb₀).symm) ht_eq)
    have ht_uv_lt : t_proj u < t_proj v := by
      have h1 := hu_le a₀ ha₀
      have h2 := hv_ge a₀ ha₀
      have h3 := hu_le b₀ hb₀
      have h4 := hv_ge b₀ hb₀
      by_contra hnot
      exact hab_t_ne (by linarith)
    have huv_ne : u ≠ v := fun heq => by rw [heq] at ht_uv_lt; linarith
    have hu_sq : u ∈ closedSquare2 1 := hTriSubSq τ₁ hu_C.1
    have hv_sq : v ∈ closedSquare2 1 := hTriSubSq τ₁ hv_C.1
    have hSegSub : segment ℝ u v ⊆ C_set τ₁ τ₂ i₁ i₂ := hConvC.segment_subset hu_C hv_C
    have hC_eq_seg : C_set τ₁ τ₂ i₁ i₂ = segment ℝ u v := by
      refine Set.Subset.antisymm ?_ hSegSub
      intro p hp
      have h_lo := hu_le p hp
      have h_hi := hv_ge p hp
      have hden_pos : 0 < t_proj v - t_proj u := by linarith
      have hden_ne : t_proj v - t_proj u ≠ 0 := ne_of_gt hden_pos
      let θ : ℝ := (t_proj p - t_proj u) / (t_proj v - t_proj u)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hden_pos)
      have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      let q_θ : ℝ × ℝ := (1 - θ) • u + θ • v
      have hq_seg : q_θ ∈ segment ℝ u v := ⟨1 - θ, θ, by linarith, hθ0, by ring, rfl⟩
      have hq_C : q_θ ∈ C_set τ₁ τ₂ i₁ i₂ := hSegSub hq_seg
      have ht_q : t_proj q_θ = t_proj p := by
        have ht_comb : t_proj q_θ = t_proj u + θ * (t_proj v - t_proj u) := by
          dsimp only [t_proj, q_θ]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [ht_comb]
        dsimp only [θ]
        rw [div_mul_cancel₀ _ hden_ne]
        ring
      have hp_eq : p = q_θ :=
        hInjFT ((hf_zero_on_C p hp).trans (hf_zero_on_C q_θ hq_C).symm) ht_q.symm
      rwa [hp_eq]

    
    let D : ℝ := det2D (T₁.2.1 - T₁.1) (T₁.2.2 - T₁.1)
    have hD_pos : 0 < D := hSqTri.1 T₁ (hTriProps τ₁).1
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let b_T : ℝ × ℝ → ℝ := fun p => det2D (p - T₁.1) (T₁.2.2 - T₁.1) / D
    let c_T : ℝ × ℝ → ℝ := fun p => det2D (T₁.2.1 - T₁.1) (p - T₁.1) / D
    let a_T : ℝ × ℝ → ℝ := fun p => 1 - b_T p - c_T p
    have hBarySum : ∀ p : ℝ × ℝ, a_T p + b_T p + c_T p = 1 := fun _ => by dsimp only [a_T]; ring
    have hBaryRecon : ∀ p : ℝ × ℝ, p = a_T p • T₁.1 + b_T p • T₁.2.1 + c_T p • T₁.2.2 := by
      intro p
      have hbD : b_T p * D = det2D (p - T₁.1) (T₁.2.2 - T₁.1) := div_mul_cancel₀ _ hD_ne
      have hcD : c_T p * D = det2D (T₁.2.1 - T₁.1) (p - T₁.1) := div_mul_cancel₀ _ hD_ne
      ext
      · apply mul_right_cancel₀ hD_ne
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc p.1 * D
            = T₁.1.1 * D + det2D (p - T₁.1) (T₁.2.2 - T₁.1) * (T₁.2.1.1 - T₁.1.1) +
                det2D (T₁.2.1 - T₁.1) (p - T₁.1) * (T₁.2.2.1 - T₁.1.1) := by
              dsimp only [D, det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
          _ = T₁.1.1 * D + (b_T p * D) * (T₁.2.1.1 - T₁.1.1) +
                (c_T p * D) * (T₁.2.2.1 - T₁.1.1) := by rw [hbD, hcD]
          _ = (a_T p * T₁.1.1 + b_T p * T₁.2.1.1 + c_T p * T₁.2.2.1) * D := by
              dsimp only [a_T]; ring
      · apply mul_right_cancel₀ hD_ne
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc p.2 * D
            = T₁.1.2 * D + det2D (p - T₁.1) (T₁.2.2 - T₁.1) * (T₁.2.1.2 - T₁.1.2) +
                det2D (T₁.2.1 - T₁.1) (p - T₁.1) * (T₁.2.2.2 - T₁.1.2) := by
              dsimp only [D, det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
          _ = T₁.1.2 * D + (b_T p * D) * (T₁.2.1.2 - T₁.1.2) +
                (c_T p * D) * (T₁.2.2.2 - T₁.1.2) := by rw [hbD, hcD]
          _ = (a_T p * T₁.1.2 + b_T p * T₁.2.1.2 + c_T p * T₁.2.2.2) * D := by
              dsimp only [a_T]; ring
    have hBaryAff : ∀ (x y : ℝ × ℝ) {r s : ℝ}, r + s = 1 →
        a_T (r • x + s • y) = r * a_T x + s * a_T y ∧
        b_T (r • x + s • y) = r * b_T x + s * b_T y ∧
        c_T (r • x + s • y) = r * c_T x + s * c_T y := by
      intro x y r s hrs
      have hs_eq : s = 1 - r := by linarith
      have hb : b_T (r • x + s • y) = r * b_T x + s * b_T y := by
        apply mul_right_cancel₀ hD_ne
        have h1 : b_T (r • x + s • y) * D = det2D ((r • x + s • y) - T₁.1) (T₁.2.2 - T₁.1) :=
          div_mul_cancel₀ _ hD_ne
        have h2 : b_T x * D = det2D (x - T₁.1) (T₁.2.2 - T₁.1) := div_mul_cancel₀ _ hD_ne
        have h3 : b_T y * D = det2D (y - T₁.1) (T₁.2.2 - T₁.1) := div_mul_cancel₀ _ hD_ne
        rw [h1, add_mul, mul_assoc, mul_assoc, h2, h3, hs_eq]
        dsimp only [det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hc : c_T (r • x + s • y) = r * c_T x + s * c_T y := by
        apply mul_right_cancel₀ hD_ne
        have h1 : c_T (r • x + s • y) * D = det2D (T₁.2.1 - T₁.1) ((r • x + s • y) - T₁.1) :=
          div_mul_cancel₀ _ hD_ne
        have h2 : c_T x * D = det2D (T₁.2.1 - T₁.1) (x - T₁.1) := div_mul_cancel₀ _ hD_ne
        have h3 : c_T y * D = det2D (T₁.2.1 - T₁.1) (y - T₁.1) := div_mul_cancel₀ _ hD_ne
        rw [h1, add_mul, mul_assoc, mul_assoc, h2, h3, hs_eq]
        dsimp only [det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      refine ⟨?_, hb, hc⟩
      dsimp only [a_T]
      rw [hb, hc, hs_eq]
      ring
    have hBaryNonneg : ∀ p ∈ triHull2D T₁, 0 ≤ a_T p ∧ 0 ≤ b_T p ∧ 0 ≤ c_T p := by
      have hSub : triHull2D T₁ ⊆ {p : ℝ × ℝ | 0 ≤ a_T p ∧ 0 ≤ b_T p ∧ 0 ≤ c_T p} := by
        refine convexHull_min ?_ ?_
        · intro p hp
          rcases hp with rfl | rfl | rfl
          · have hb0 : b_T T₁.1 = 0 := by dsimp [b_T, det2D]; ring
            have hc0 : c_T T₁.1 = 0 := by dsimp [c_T, det2D]; ring
            exact ⟨by dsimp [a_T]; linarith, le_of_eq hb0.symm, le_of_eq hc0.symm⟩
          · have hb1 : b_T T₁.2.1 = 1 := div_self hD_ne
            have hc0 : c_T T₁.2.1 = 0 := by dsimp [c_T, det2D]; ring
            exact ⟨by dsimp [a_T]; linarith, by linarith, le_of_eq hc0.symm⟩
          · have hb0 : b_T T₁.2.2 = 0 := by dsimp [b_T, det2D]; ring
            have hc1 : c_T T₁.2.2 = 1 := div_self hD_ne
            exact ⟨by dsimp [a_T]; linarith, le_of_eq hb0.symm, by linarith⟩
        · intro x hx y hy r s hr hs hrs
          obtain ⟨ha, hb, hc⟩ := hBaryAff x y hrs
          exact ⟨by rw [ha]; exact add_nonneg (mul_nonneg hr hx.1) (mul_nonneg hs hy.1),
                 by rw [hb]; exact add_nonneg (mul_nonneg hr hx.2.1) (mul_nonneg hs hy.2.1),
                 by rw [hc]; exact add_nonneg (mul_nonneg hr hx.2.2) (mul_nonneg hs hy.2.2)⟩
      exact fun p hp => hSub hp

    have hEdgeExclude : ∀ (p_A p_B : ℝ × ℝ) (t₁ t₂ : ℝ),
        L₁ p_A ∈ ({Δ₁.1, Δ₁.2.1, Δ₁.2.2} : Set R3) →
        u = t₁ • p_A + (1 - t₁) • p_B →
        v = t₂ • p_A + (1 - t₂) • p_B → False := by
      intro p_A p_B t₁ t₂ hpA_vert hu_eq hv_eq
      have ht_ne : t₁ ≠ t₂ := by
        intro hteq; rw [hteq] at hu_eq; exact huv_ne (hu_eq.trans hv_eq.symm)
      have hf_line : ∀ t : ℝ, f_lin (t • p_A + (1 - t) • p_B) = t * f_lin p_A + (1 - t) * f_lin p_B := by
        intro t; rw [hf_formula, hf_formula, hf_formula]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hfu0 : t₁ * f_lin p_A + (1 - t₁) * f_lin p_B = 0 := by
        rw [← hf_line t₁, ← hu_eq]; exact hf_zero_on_C u hu_C
      have hfv0 : t₂ * f_lin p_A + (1 - t₂) * f_lin p_B = 0 := by
        rw [← hf_line t₂, ← hv_eq]; exact hf_zero_on_C v hv_C
      have hdiff : (t₁ - t₂) * (f_lin p_A - f_lin p_B) = 0 := by linear_combination hfu0 - hfv0
      have hfpAB : f_lin p_A = f_lin p_B := by
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · exact absurd (sub_eq_zero.mp h1) ht_ne
        · exact sub_eq_zero.mp h2
      have hfpA0 : f_lin p_A = 0 := by rw [← hfpAB] at hfu0; linarith
      exact hVert1Avoid (L₁ p_A) hpA_vert hfpA0

    have hu_bary := hBaryNonneg u hu_C.1
    have hv_bary := hBaryNonneg v hv_C.1

    refine ⟨u, v, huv_ne, hu_sq, hv_sq, hC_eq_seg, ?_, ?_⟩
    · intro α hα
      let p_α := (1 - α) • u + α • v
      have hα_pos : 0 < α := hα.1
      have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
      obtain ⟨ha_α, hb_α, hc_α⟩ := hBaryAff u v (show (1 - α) + α = 1 by ring)
      have ha_pos : 0 < a_T p_α := by
        by_contra hle
        have hau0 : a_T u = 0 := by dsimp only [p_α] at hle; rw [ha_α] at hle; nlinarith [hu_bary.1, hv_bary.1]
        have hav0 : a_T v = 0 := by dsimp only [p_α] at hle; rw [ha_α] at hle; nlinarith [hu_bary.1, hv_bary.1]
        have hcu : c_T u = 1 - b_T u := by linarith [hBarySum u]
        have hcv : c_T v = 1 - b_T v := by linarith [hBarySum v]
        have hu_edge : u = b_T u • T₁.2.1 + (1 - b_T u) • T₁.2.2 := by
          have hr := hBaryRecon u; rw [hau0, hcu, zero_smul, zero_add] at hr; exact hr
        have hv_edge : v = b_T v • T₁.2.1 + (1 - b_T v) • T₁.2.2 := by
          have hr := hBaryRecon v; rw [hav0, hcv, zero_smul, zero_add] at hr; exact hr
        exact hEdgeExclude T₁.2.1 T₁.2.2 (b_T u) (b_T v) (Or.inr (Or.inl hL1_2)) hu_edge hv_edge
      have hb_pos : 0 < b_T p_α := by
        by_contra hle
        have hbu0 : b_T u = 0 := by dsimp only [p_α] at hle; rw [hb_α] at hle; nlinarith [hu_bary.2.1, hv_bary.2.1]
        have hbv0 : b_T v = 0 := by dsimp only [p_α] at hle; rw [hb_α] at hle; nlinarith [hu_bary.2.1, hv_bary.2.1]
        have hcu : c_T u = 1 - a_T u := by linarith [hBarySum u]
        have hcv : c_T v = 1 - a_T v := by linarith [hBarySum v]
        have hu_edge : u = a_T u • T₁.1 + (1 - a_T u) • T₁.2.2 := by
          have hr := hBaryRecon u; rw [hbu0, hcu, zero_smul, add_zero] at hr; exact hr
        have hv_edge : v = a_T v • T₁.1 + (1 - a_T v) • T₁.2.2 := by
          have hr := hBaryRecon v; rw [hbv0, hcv, zero_smul, add_zero] at hr; exact hr
        exact hEdgeExclude T₁.1 T₁.2.2 (a_T u) (a_T v) (Or.inl hL1_1) hu_edge hv_edge
      have hc_pos : 0 < c_T p_α := by
        by_contra hle
        have hcu0 : c_T u = 0 := by dsimp only [p_α] at hle; rw [hc_α] at hle; nlinarith [hu_bary.2.2, hv_bary.2.2]
        have hcv0 : c_T v = 0 := by dsimp only [p_α] at hle; rw [hc_α] at hle; nlinarith [hu_bary.2.2, hv_bary.2.2]
        have hbu : b_T u = 1 - a_T u := by linarith [hBarySum u]
        have hbv : b_T v = 1 - a_T v := by linarith [hBarySum v]
        have hu_edge : u = a_T u • T₁.1 + (1 - a_T u) • T₁.2.1 := by
          have hr := hBaryRecon u; rw [hcu0, hbu, zero_smul, add_zero] at hr; exact hr
        have hv_edge : v = a_T v • T₁.1 + (1 - a_T v) • T₁.2.1 := by
          have hr := hBaryRecon v; rw [hcv0, hbv, zero_smul, add_zero] at hr; exact hr
        exact hEdgeExclude T₁.1 T₁.2.1 (a_T u) (a_T v) (Or.inl hL1_1) hu_edge hv_edge
      have hp_int : p_α ∈ interior (triHull2D T₁) := by
        rw [(hTriProps τ₁).2.2.2.1]
        exact ⟨a_T p_α, b_T p_α, c_T p_α, ha_pos, hb_pos, hc_pos, hBarySum p_α, hBaryRecon p_α⟩
      exact ⟨(hTriProps τ₁).2.2.1 p_α hp_int, hp_int⟩
    · intro p hp_mem hp_ne hAll
      have h13 : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h23 : (2 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hp13_tri : (1 - (1 / 3 : ℝ)) • u + (1 / 3 : ℝ) • v ∈ triHull2D T₁ :=
        (convex_convexHull ℝ _) hu_C.1 hv_C.1 (by norm_num) (by norm_num) (by norm_num)
      have hp23_tri : (1 - (2 / 3 : ℝ)) • u + (2 / 3 : ℝ) • v ∈ triHull2D T₁ :=
        (convex_convexHull ℝ _) hu_C.1 hv_C.1 (by norm_num) (by norm_num) (by norm_num)
      have heq1 := hAll (1 / 3) h13
      have heq2 := hAll (2 / 3) h23
      rw [hEq₁ hp13_tri, hAffComb2to3 L₁ u v (1 / 3), inner_add_right, inner_smul_right, inner_smul_right] at heq1
      rw [hEq₁ hp23_tri, hAffComb2to3 L₁ u v (2 / 3), inner_add_right, inner_smul_right, inner_smul_right] at heq2
      let w : R3 := L₁ v - L₁ u
      have hpw : inner ℝ p.1 w = 0 := by
        dsimp only [w]; rw [inner_sub_right]; linarith
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hLuLv : L₁ v = L₁ u := sub_eq_zero.mp hw0
        have hv_eq_u : v = u := by rw [← hLeft₁ v, hLuLv, hLeft₁ u]
        exact huv_ne hv_eq_u.symm
      have hn1w : inner ℝ n₁ w = 0 := by
        have hru : L₁ u ∈ Set.range L₁ := ⟨u, rfl⟩
        have hrv : L₁ v ∈ Set.range L₁ := ⟨v, rfl⟩
        rw [hRange₁] at hru hrv
        have hsub : w = (L₁ v - Δ₁.1) - (L₁ u - Δ₁.1) := by dsimp only [w]; abel
        rw [hsub, inner_sub_right]; exact sub_eq_zero.mpr (hrv.trans hru.symm)
      have hn2w : inner ℝ n₂' w = 0 := by
        have hsub : w = (L₁ v - M₂ Δ₂.1) - (L₁ u - M₂ Δ₂.1) := by dsimp only [w]; abel
        rw [hsub, inner_sub_right]
        exact sub_eq_zero.mpr ((hf_zero_on_C v hv_C).trans (hf_zero_on_C u hu_C).symm)
      have hdet0 : det3Vec n₁ n₂' p.1 = 0 := hOrthLine hCrossNe hw_ne hn1w hn2w hpw
      exact hDetRichNe p (hPlanesInRich p hp_mem hp_ne) hdet0

  
  
  
  have hGlobalHalfSpace : ∀ {C₁ C₂ : Set R3} {y₁ n : R3} {r c : ℝ},
      Convex ℝ C₁ → (interior C₁).Nonempty → Disjoint (interior C₁) (interior C₂) →
      0 < r → inner ℝ n y₁ = c →
      {x ∈ Metric.ball y₁ r | inner ℝ n x ≤ c} ⊆ C₁ →
      {x ∈ Metric.ball y₁ r | c ≤ inner ℝ n x} ⊆ C₂ →
      ∀ x ∈ C₁, inner ℝ n x ≤ c := by
    intro C₁ C₂ y₁ n r c hConv₁ hIntNe₁ hDisjInt hr hy₁_eq hSub₁ hSub₂ x_star hx_star
    by_contra hgt
    have hc_lt : c < inner ℝ n x_star := not_le.mp hgt
    have hy₁_C₁ : y₁ ∈ C₁ := hSub₁ ⟨Metric.mem_ball_self hr, le_of_eq hy₁_eq⟩
    let denom₁ : ℝ := 2 * (‖x_star - y₁‖ + 1)
    have hden₁_pos : 0 < denom₁ := by dsimp only [denom₁]; linarith [norm_nonneg (x_star - y₁)]
    let lam : ℝ := min (1 / 2) (r / denom₁)
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr hden₁_pos)
    have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
    have hlam_le_div : lam ≤ r / denom₁ := min_le_right _ _
    have hlam_prod_le : lam * denom₁ ≤ r := (le_div_iff₀ hden₁_pos).mp hlam_le_div
    let x_lam : R3 := (1 - lam) • y₁ + lam • x_star
    have hx_lam_C₁ : x_lam ∈ C₁ :=
      hConv₁ hy₁_C₁ hx_star (by linarith) (le_of_lt hlam_pos) (by ring)
    have hx_lam_ball : x_lam ∈ Metric.ball y₁ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : x_lam - y₁ = lam • (x_star - y₁) := by
        dsimp only [x_lam]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
      dsimp only [denom₁] at hlam_prod_le
      nlinarith [norm_nonneg (x_star - y₁)]
    have hx_lam_gt : c < inner ℝ n x_lam := by
      dsimp only [x_lam]
      rw [inner_add_right, inner_smul_right, inner_smul_right, hy₁_eq]
      nlinarith
    let V_open : Set R3 := Metric.ball y₁ r ∩ {x : R3 | c < inner ℝ n x}
    have hV_open : IsOpen V_open :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
    have hV_sub_C₂ : V_open ⊆ C₂ := fun x hx => hSub₂ ⟨hx.1, le_of_lt hx.2⟩
    have hx_lam_int₂ : x_lam ∈ interior C₂ :=
      interior_maximal hV_sub_C₂ hV_open ⟨hx_lam_ball, hx_lam_gt⟩
    obtain ⟨z₀, hz₀_int₁⟩ := hIntNe₁
    obtain ⟨ρ, hρ_pos, hBall_z₀⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀_int₁
    obtain ⟨ε', hε'_pos, hBall_xlam⟩ := Metric.isOpen_iff.mp isOpen_interior x_lam hx_lam_int₂
    let denom₂ : ℝ := 2 * (‖z₀ - x_lam‖ + 1)
    have hden₂_pos : 0 < denom₂ := by dsimp only [denom₂]; linarith [norm_nonneg (z₀ - x_lam)]
    let t : ℝ := min (1 / 2) (ε' / denom₂)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε'_pos hden₂_pos)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_prod_le : t * denom₂ ≤ ε' := (le_div_iff₀ hden₂_pos).mp (min_le_right _ _)
    let w_t : R3 := (1 - t) • x_lam + t • z₀
    have hwt_ball₂ : w_t ∈ Metric.ball x_lam ε' := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : w_t - x_lam = t • (z₀ - x_lam) := by
        dsimp only [w_t]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      dsimp only [denom₂] at ht_prod_le
      nlinarith [norm_nonneg (z₀ - x_lam)]
    have hwt_int₂ : w_t ∈ interior C₂ := hBall_xlam hwt_ball₂
    have hwt_int₁ : w_t ∈ interior C₁ := by
      refine mem_interior.mpr ⟨Metric.ball w_t (t * ρ), ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (mul_pos ht_pos hρ_pos)⟩
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      let z' : R3 := z₀ + t⁻¹ • (w - w_t)
      have hz'_ball : z' ∈ Metric.ball z₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : z' - z₀ = t⁻¹ • (w - w_t) := add_sub_cancel_left _ _
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
        calc t⁻¹ * ‖w - w_t‖ < t⁻¹ * (t * ρ) :=
              mul_lt_mul_of_pos_left hw (inv_pos.mpr ht_pos)
          _ = ρ := inv_mul_cancel_left₀ (ne_of_gt ht_pos) ρ
      have hw_comb : (1 - t) • x_lam + t • z' = w := by
        calc (1 - t) • x_lam + t • z'
            = (1 - t) • x_lam + (t • z₀ + t • (t⁻¹ • (w - w_t))) := by
              dsimp only [z']; rw [smul_add t z₀]
          _ = ((1 - t) • x_lam + t • z₀) + (t * t⁻¹) • (w - w_t) := by
              rw [← add_assoc, smul_smul]
          _ = w_t + (1 : ℝ) • (w - w_t) := by
              rw [mul_inv_cancel₀ (ne_of_gt ht_pos)]
          _ = w := by rw [one_smul, add_sub_cancel]
      rw [← hw_comb]
      exact hConv₁ hx_lam_C₁ (interior_subset (hBall_z₀ hz'_ball)) (by linarith)
        (le_of_lt ht_pos) (by ring)
    exact Set.disjoint_left.mp hDisjInt hwt_int₁ hwt_int₂

  have hOpenAvoidDeck : ∀ (τ₁ τ₂ : TriIdx) (i₁ i₂ : Fin cleanPieces.length)
      (u v : ℝ × ℝ) (α : ℝ),
      DisjointCrossTri m τ₁ τ₂ →
      u ≠ v →
      C_set τ₁ τ₂ i₁ i₂ = segment ℝ u v →
      α ∈ Set.Ioo (0 : ℝ) 1 →
      (1 - α) • u + α • v ∈ interior (triHull2D (crossDomTri2D m τ₁)) →
      ∀ h₀ ∈ deckPlanes, inner ℝ h₀.1 (ψ₀ ((1 - α) • u + α • v)) ≠ h₀.2 := by
    intro τ₁ τ₂ i₁ i₂ u v α hDisj huv_ne hSegEq hα hp_int h₀ hh₀_deck hh₀_hit
    let p_α : ℝ × ℝ := (1 - α) • u + α • v
    let y₁ : R3 := ψ₀ p_α
    let T₁ := crossDomTri2D m τ₁
    let T₂ := crossDomTri2D m τ₂
    let Δ₁ := crossLiftTri3D m gv cv τ₁
    let Δ₂ := crossLiftTri3D m gv cv τ₂
    let P₁ := cleanPieces[i₁.val]'i₁.isLt
    let P₂ := cleanPieces[i₂.val]'i₂.isLt
    let M₂ := P₂.2
    have hP₁_props := hCleanPieces P₁ (List.getElem_mem _)
    have hP₂_props := hCleanPieces P₂ (List.getElem_mem _)
    obtain ⟨L₁, π₁, hLeft₁, hEq₁, _, _, _, hRange₁⟩ := hLiftChart τ₁
    let n₁ := crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1)
    let n₂' := crossR3 (M₂ Δ₂.2.1 - M₂ Δ₂.1) (M₂ Δ₂.2.2 - M₂ Δ₂.1)
    obtain ⟨hCrossNe, _, _, _, _, _, _, _, _, hCopOnLine, hDetRichNe⟩ :=
      hGP_pair τ₁ τ₂ hDisj P₂ (List.getElem_mem _)

    have hu_C : u ∈ C_set τ₁ τ₂ i₁ i₂ := by rw [hSegEq]; exact left_mem_segment ℝ u v
    have hv_C : v ∈ C_set τ₁ τ₂ i₁ i₂ := by rw [hSegEq]; exact right_mem_segment ℝ u v
    have hpα_C : p_α ∈ C_set τ₁ τ₂ i₁ i₂ := by
      rw [hSegEq]; exact ⟨1 - α, α, le_of_lt (sub_pos.mpr hα.2), le_of_lt hα.1, by ring, rfl⟩
    have hInAffBoth : ∀ p ∈ C_set τ₁ τ₂ i₁ i₂,
        inner ℝ n₁ (L₁ p - Δ₁.1) = 0 ∧ inner ℝ n₂' (L₁ p - M₂ Δ₂.1) = 0 := by
      intro p hp
      have h1 : L₁ p ∈ Set.range L₁ := ⟨p, rfl⟩
      rw [hRange₁] at h1
      rcases hp with ⟨hp_tri, hp_P1, hq_P2, ⟨q, hq_tri, hq_eq⟩⟩
      have hp_D : ψ₀ p ∈ D_til := hP₁_props.2.2.1 hp_P1
      have hΘ_pq : Θ (ψ₀ p) = ψ₀ q := by rw [hP₁_props.2.2.2.2.1 hp_P1]; exact hq_eq.symm
      rw [← hq_eq] at hq_P2
      change ψ₀ q ∈ polyCellSet P₂.1 at hq_P2
      have hM₂_eq : M₂ (ψ₀ q) = L₁ p := by
        rw [← hP₂_props.2.2.2.2.1 hq_P2, ← hΘ_pq, (hInvSep_Θ (ψ₀ p) hp_D).1, hEq₁ hp_tri]
      have h2 := hMapInAff τ₂ M₂ q hq_tri
      rw [hM₂_eq] at h2
      exact ⟨h1, h2⟩

    rcases hpα_C with ⟨hpα_tri, hy₁_P1, _, ⟨q_α, hqα_tri, hqα_eq⟩⟩
    have hy₁_D : y₁ ∈ D_til := hP₁_props.2.2.1 hy₁_P1
    have hpα_max : max (|p_α.1|) (|p_α.2|) < 1 := (hTriProps τ₁).2.2.1 p_α hp_int
    have hy₁_open : y₁ ∈ openCube3 1 := hPsiOpenCube p_α (hTriSubSq τ₁ hpα_tri) hpα_max
    have hΘy₁_z : |Θ y₁ 2| < 1 := by
      have hΘ_eq : Θ y₁ = ψ₀ q_α := by rw [hP₁_props.2.2.2.2.1 hy₁_P1]; exact hqα_eq.symm
      rw [hΘ_eq]
      exact (hΨ₀ZBound q_α (hTriSubSq τ₂ hqα_tri)).1
    have hy₁_L1 : y₁ = L₁ p_α := hEq₁ hpα_tri
    have hy₁_aff : y₁ ∈ {y : R3 | inner ℝ n₁ (y - Δ₁.1) = 0} ∩
        {y : R3 | inner ℝ n₂' (y - M₂ Δ₂.1) = 0} := by
      rw [hy₁_L1]
      exact hInAffBoth p_α ⟨hpα_tri, hy₁_P1, by
        rcases (show p_α ∈ C_set τ₁ τ₂ i₁ i₂ by
          rw [hSegEq]; exact ⟨1 - α, α, le_of_lt (sub_pos.mpr hα.2), le_of_lt hα.1, by ring, rfl⟩)
          with ⟨_, _, h3⟩
        exact h3⟩
    have hCop_y₁ : ∀ h ∈ deckPlanes, inner ℝ h.1 y₁ = h.2 → IsCoplanarPlanePair h₀ h := by
      intro h hh_deck hh_hit
      by_contra hNotCop
      exact hCopOnLine h₀ (hDeckInRich h₀ hh₀_deck).2 h (hDeckInRich h hh_deck).2
        hNotCop y₁ hy₁_aff ⟨hh₀_hit, hh_hit⟩

    obtain ⟨r, i_pos, i_neg, hr_pos, hipn_ne, _, hSub_pos, hSub_neg, hOnlyTwo, _⟩ :=
      hCleanSingleCrease y₁ ⟨hy₁_D, hy₁_open⟩ hΘy₁_z h₀ hh₀_deck hh₀_hit hCop_y₁
    let C_pos := polyCellSet cleanPieces[i_pos].1
    let C_neg := polyCellSet cleanPieces[i_neg].1
    have hIntNe_pos : (interior C_pos).Nonempty :=
      (hCleanPieces cleanPieces[i_pos] (List.getElem_mem _)).1
    have hIntNe_neg : (interior C_neg).Nonempty :=
      (hCleanPieces cleanPieces[i_neg] (List.getElem_mem _)).1
    have hDisj_pn : Disjoint (interior C_pos) (interior C_neg) :=
      hDisjCleanInt i_pos i_neg hipn_ne
    have hBound_pos : ∀ x ∈ C_pos, inner ℝ h₀.1 x ≤ h₀.2 :=
      hGlobalHalfSpace (hConvPolyCell _) hIntNe_pos hDisj_pn hr_pos hh₀_hit hSub_pos hSub_neg
    have hBound_neg : ∀ x ∈ C_neg, h₀.2 ≤ inner ℝ h₀.1 x := by
      have hNeg := hGlobalHalfSpace (C₁ := C_neg) (C₂ := C_pos) (y₁ := y₁) (n := -h₀.1)
        (r := r) (c := -h₀.2) (hConvPolyCell _) hIntNe_neg hDisj_pn.symm hr_pos
        (by rw [inner_neg_left, hh₀_hit])
        (fun x hx => hSub_neg ⟨hx.1, by have h := hx.2; rw [inner_neg_left] at h; linarith⟩)
        (fun x hx => hSub_pos ⟨hx.1, by have h := hx.2; rw [inner_neg_left] at h; linarith⟩)
      intro x hx
      have h := hNeg x hx
      rw [inner_neg_left] at h
      linarith

    have hi₁_cases : i₁ = i_pos ∨ i₁ = i_neg :=
      hOnlyTwo i₁ ⟨y₁, Metric.mem_ball_self hr_pos, hy₁_P1⟩
    have hLu_P1 : L₁ u ∈ polyCellSet cleanPieces[i₁].1 := by
      have h : ψ₀ u ∈ polyCellSet cleanPieces[i₁].1 := hu_C.2.1
      rwa [hEq₁ hu_C.1] at h
    have hLv_P1 : L₁ v ∈ polyCellSet cleanPieces[i₁].1 := by
      have h : ψ₀ v ∈ polyCellSet cleanPieces[i₁].1 := hv_C.2.1
      rwa [hEq₁ hv_C.1] at h
    have hCombHit : (1 - α) * inner ℝ h₀.1 (L₁ u) + α * inner ℝ h₀.1 (L₁ v) = h₀.2 := by
      have hy₁_comb : y₁ = (1 - α) • L₁ u + α • L₁ v := by
        rw [hy₁_L1]; exact hAffComb2to3 L₁ u v α
      have hh := hh₀_hit
      change inner ℝ h₀.1 y₁ = h₀.2 at hh
      rwa [hy₁_comb, inner_add_right, inner_smul_right, inner_smul_right] at hh
    have hα_pos : 0 < α := hα.1
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
    have hEqUV : inner ℝ h₀.1 (L₁ v) = inner ℝ h₀.1 (L₁ u) := by
      rcases hi₁_cases with rfl | rfl
      · have h1 := hBound_pos (L₁ u) hLu_P1
        have h2 := hBound_pos (L₁ v) hLv_P1
        nlinarith
      · have h1 := hBound_neg (L₁ u) hLu_P1
        have h2 := hBound_neg (L₁ v) hLv_P1
        nlinarith
    let w : R3 := L₁ v - L₁ u
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hLuLv : L₁ v = L₁ u := sub_eq_zero.mp hw0
      exact huv_ne (by rw [← hLeft₁ v, hLuLv, hLeft₁ u] : v = u).symm
    have hhw : inner ℝ h₀.1 w = 0 := by dsimp only [w]; rw [inner_sub_right, hEqUV, sub_self]
    obtain ⟨hn1u, hn2u⟩ := hInAffBoth u hu_C
    obtain ⟨hn1v, hn2v⟩ := hInAffBoth v hv_C
    have hn1w : inner ℝ n₁ w = 0 := by
      have hsub : w = (L₁ v - Δ₁.1) - (L₁ u - Δ₁.1) := by dsimp only [w]; abel
      rw [hsub, inner_sub_right, hn1v, hn1u, sub_self]
    have hn2w : inner ℝ n₂' w = 0 := by
      have hsub : w = (L₁ v - M₂ Δ₂.1) - (L₁ u - M₂ Δ₂.1) := by dsimp only [w]; abel
      rw [hsub, inner_sub_right, hn2v, hn2u, sub_self]
    exact hDetRichNe h₀ (hDeckInRich h₀ hh₀_deck).2 (hOrthLine hCrossNe hw_ne hn1w hn2w hhw)

  
  
  
  have hThreeSetEq : ∀ {a b c x y z : ℝ × ℝ},
      a ≠ b → a ≠ c → b ≠ c →
      a ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      b ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      c ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      ({a, b, c} : Set (ℝ × ℝ)) = {x, y, z} := by
    intro a b c x y z hab hac hbc ha hb hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc
    all_goals try exact absurd (ha.trans hb.symm) hab
    all_goals try exact absurd (ha.trans hc.symm) hac
    all_goals try exact absurd (hb.trans hc.symm) hbc
    all_goals
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ha, hb, hc]
      try tauto

  have hTriUniq : ∀ (τ τ' : TriIdx) {p : ℝ × ℝ},
      p ∈ interior (triHull2D (crossDomTri2D m τ)) →
      p ∈ triHull2D (crossDomTri2D m τ') → τ' = τ := by
    intro τ τ' p hp_int hp_hull'
    let T := crossDomTri2D m τ
    let T' := crossDomTri2D m τ'
    have hp_hull : p ∈ triHull2D T := interior_subset hp_int
    have hp_not_edge : p ∉ triEdges2D T := by
      have hp_ti : p ∈ triInt2D T := by rwa [← (hTriProps τ).2.1]
      exact hp_ti.2
    have hp_inter : p ∈ convexHull ℝ
        (({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T'.1, T'.2.1, T'.2.2}) := by
      rw [← hTriInter τ τ']
      exact ⟨hp_hull, hp_hull'⟩
    by_cases h1 : T.1 ∈ ({T'.1, T'.2.1, T'.2.2} : Set (ℝ × ℝ))
    · by_cases h2 : T.2.1 ∈ ({T'.1, T'.2.1, T'.2.2} : Set (ℝ × ℝ))
      · by_cases h3 : T.2.2 ∈ ({T'.1, T'.2.1, T'.2.2} : Set (ℝ × ℝ))
        · have hD_pos : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hSqTri.1 T (hTriProps τ).1
          have hne12 : T.1 ≠ T.2.1 := fun heq => by
            rw [heq, sub_self] at hD_pos; dsimp [det2D] at hD_pos; linarith
          have hne13 : T.1 ≠ T.2.2 := fun heq => by
            rw [heq, sub_self] at hD_pos; dsimp [det2D] at hD_pos; linarith
          have hne23 : T.2.1 ≠ T.2.2 := fun heq => by
            rw [heq] at hD_pos; dsimp [det2D] at hD_pos; linarith
          exact (hTriVertInj τ τ' (hThreeSetEq hne12 hne13 hne23 h1 h2 h3)).symm
        · exfalso
          have hSub : (({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T'.1, T'.2.1, T'.2.2}) ⊆ {T.1, T.2.1} := by
            rintro w ⟨hwT, hwT'⟩
            rcases hwT with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hwT' h3
          have hp_seg : p ∈ segment ℝ T.1 T.2.1 := by
            rw [← convexHull_pair]; exact convexHull_mono hSub hp_inter
          exact hp_not_edge (Or.inl (Or.inl hp_seg))
      · exfalso
        have hSub : (({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T'.1, T'.2.1, T'.2.2}) ⊆ {T.2.2, T.1} := by
          rintro w ⟨hwT, hwT'⟩
          rcases hwT with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd hwT' h2
          · exact Or.inl rfl
        have hp_seg : p ∈ segment ℝ T.2.2 T.1 := by
          rw [← convexHull_pair]; exact convexHull_mono hSub hp_inter
        exact hp_not_edge (Or.inr hp_seg)
    · exfalso
      have hSub : (({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ∩ {T'.1, T'.2.1, T'.2.2}) ⊆ {T.2.1, T.2.2} := by
        rintro w ⟨hwT, hwT'⟩
        rcases hwT with rfl | rfl | rfl
        · exact absurd hwT' h1
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hp_seg : p ∈ segment ℝ T.2.1 T.2.2 := by
        rw [← convexHull_pair]; exact convexHull_mono hSub hp_inter
      exact hp_not_edge (Or.inl (Or.inr hp_seg))

  have hOpenChamberBall : ∀ {P : PolyCell3 × (R3 →ᵃ[ℝ] R3)} {y : R3},
      P ∈ cleanPieces → y ∈ polyCellSet P.1 →
      (∀ h ∈ deckPlanes, inner ℝ h.1 y ≠ h.2) →
      ∃ r : ℝ, 0 < r ∧ Metric.ball y r ⊆ polyCellSet P.1 := by
    intro P y hP_mem hy_cell hNoDeck
    let U : Set R3 := {x : R3 | ∀ g ∈ P.1, inner ℝ g.1 x < g.2}
    have hy_U : y ∈ U := by
      intro g hg
      have hle : inner ℝ g.1 y ≤ g.2 := hy_cell g hg
      have hne : inner ℝ g.1 y ≠ g.2 := by
        rcases ((hCleanPieces P hP_mem).2.1 g hg).2 with hg_in | hg_neg
        · exact hNoDeck g hg_in
        · intro heq
          apply hNoDeck (-g.1, -g.2) hg_neg
          change inner ℝ (-g.1) y = -g.2
          rw [inner_neg_left, heq]
      exact lt_of_le_of_ne hle hne
    obtain ⟨r, hr_pos, hBall_U⟩ := Metric.isOpen_iff.mp (hOpenStrictCell P.1) y hy_U
    exact ⟨r, hr_pos, fun x hx g hg => le_of_lt (hBall_U hx g hg)⟩

  have hSmoothGerm : ∀ (p₀ q₀ : ℝ × ℝ) (τ₁ τ₂ : TriIdx),
      p₀ ∈ S_sing →
      q₀ ∈ closedSquare2 1 →
      Θ (ψ₀ p₀) = ψ₀ q₀ →
      p₀ ∈ interior (triHull2D (crossDomTri2D m τ₁)) →
      q₀ ∈ interior (triHull2D (crossDomTri2D m τ₂)) →
      (∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ p₀) ≠ h.2) →
      (∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ q₀) ≠ h.2) →
      ∃ i₁ i₂ : Fin cleanPieces.length,
        p₀ ∈ C_set τ₁ τ₂ i₁ i₂ ∧
        (C_set τ₁ τ₂ i₁ i₂).Nontrivial ∧
        (∀ u v : ℝ × ℝ, C_set τ₁ τ₂ i₁ i₂ = segment ℝ u v → p₀ ∈ openSegment ℝ u v) ∧
        (∀ (τ₁' τ₂' : TriIdx) (j₁ j₂ : Fin cleanPieces.length),
          p₀ ∈ C_set τ₁' τ₂' j₁ j₂ →
          τ₁' = τ₁ ∧ τ₂' = τ₂ ∧ j₁ = i₁ ∧ j₂ = i₂) := by
    intro p₀ q₀ τ₁ τ₂ hp₀_sing hq₀_sq hΘ_pq hp₀_int hq₀_int hNoDeck₁ hNoDeck₂
    let T₁ := crossDomTri2D m τ₁
    let T₂ := crossDomTri2D m τ₂
    let Δ₁ := crossLiftTri3D m gv cv τ₁
    let Δ₂ := crossLiftTri3D m gv cv τ₂
    let y₁ : R3 := ψ₀ p₀
    let y₂ : R3 := ψ₀ q₀
    have hp₀_tri : p₀ ∈ triHull2D T₁ := interior_subset hp₀_int
    have hq₀_tri : q₀ ∈ triHull2D T₂ := interior_subset hq₀_int
    have hy₁_D : y₁ ∈ D_til := hp₀_sing.2.choose_spec.2.2.1
    have hy₂_D : y₂ ∈ D_til := by dsimp only [y₂]; rw [← hΘ_pq]; exact hMaps_Θ hy₁_D
    have hΘ_qp : Θ y₂ = y₁ := by change Θ (ψ₀ q₀) = ψ₀ p₀; rw [← hΘ_pq, (hInvSep_Θ y₁ hy₁_D).1]
    have hDisj : DisjointCrossTri m τ₁ τ₂ := (hDisjPair τ₁ τ₂ p₀ hp₀_tri q₀ hq₀_tri hy₁_D hΘ_pq).2
    have hy₁_open : y₁ ∈ openCube3 1 :=
      hPsiOpenCube p₀ hp₀_sing.1 ((hTriProps τ₁).2.2.1 p₀ hp₀_int)
    have hy₂_open : y₂ ∈ openCube3 1 :=
      hPsiOpenCube q₀ hq₀_sq ((hTriProps τ₂).2.2.1 q₀ hq₀_int)
    have hΘy₁_z : |Θ y₁ 2| < 1 := by dsimp only [y₁]; rw [hΘ_pq]; exact hy₂_open 2
    have hΘy₂_z : |Θ y₂ 2| < 1 := by rw [hΘ_qp]; exact hy₁_open 2
    obtain ⟨i₁, hy₁_P1, hUniq_i1⟩ := hCleanUniqueSmooth y₁ ⟨hy₁_D, hy₁_open⟩ hΘy₁_z hNoDeck₁
    obtain ⟨i₂, hy₂_P2, hUniq_i2⟩ := hCleanUniqueSmooth y₂ ⟨hy₂_D, hy₂_open⟩ hΘy₂_z hNoDeck₂
    let P₁ := cleanPieces[i₁.val]'i₁.isLt
    let P₂ := cleanPieces[i₂.val]'i₂.isLt
    have hP₁_props := hCleanPieces P₁ (List.getElem_mem _)
    have hP₂_props := hCleanPieces P₂ (List.getElem_mem _)
    have hp₀_C : p₀ ∈ C_set τ₁ τ₂ i₁ i₂ := by
      refine ⟨hp₀_tri, hy₁_P1, ?_, ⟨q₀, hq₀_tri, ?_⟩⟩
      · change P₁.2 y₁ ∈ polyCellSet P₂.1
        rw [← hP₁_props.2.2.2.2.1 hy₁_P1, show Θ y₁ = y₂ from hΘ_pq]
        exact hy₂_P2
      · change ψ₀ q₀ = P₁.2 y₁
        rw [← hP₁_props.2.2.2.2.1 hy₁_P1]
        exact hΘ_pq.symm
    have hUniqAll : ∀ (τ₁' τ₂' : TriIdx) (j₁ j₂ : Fin cleanPieces.length),
        p₀ ∈ C_set τ₁' τ₂' j₁ j₂ → τ₁' = τ₁ ∧ τ₂' = τ₂ ∧ j₁ = i₁ ∧ j₂ = i₂ := by
      intro τ₁' τ₂' j₁ j₂ hp₀_C'
      rcases hp₀_C' with ⟨hp₀_tri', hy₁_Pj1, hy₂_Pj2, ⟨q', hq'_tri', hq'_eq⟩⟩
      have hτ₁_eq : τ₁' = τ₁ := hTriUniq τ₁ τ₁' hp₀_int hp₀_tri'
      have hj₁_eq : j₁ = i₁ := hUniq_i1 j₁ hy₁_Pj1
      have hPj1_eq : (cleanPieces[j₁.val]'j₁.isLt).2 y₁ = y₂ := by
        rw [← (hCleanPieces _ (List.getElem_mem _)).2.2.2.2.1 hy₁_Pj1]
        exact hΘ_pq
      rw [hPj1_eq] at hy₂_Pj2 hq'_eq
      have hj₂_eq : j₂ = i₂ := hUniq_i2 j₂ hy₂_Pj2
      have hq'_eq_q₀ : q' = q₀ := hInjΨ₀ (hTriSubSq τ₂' hq'_tri') hq₀_sq hq'_eq
      rw [hq'_eq_q₀] at hq'_tri'
      have hτ₂_eq : τ₂' = τ₂ := hTriUniq τ₂ τ₂' hq₀_int hq'_tri'
      exact ⟨hτ₁_eq, hτ₂_eq, hj₁_eq, hj₂_eq⟩

    obtain ⟨r₁, hr₁_pos, hBall₁⟩ := hOpenChamberBall (List.getElem_mem _) hy₁_P1 hNoDeck₁
    obtain ⟨r₂, hr₂_pos, hBall₂⟩ := hOpenChamberBall (List.getElem_mem _) hy₂_P2 hNoDeck₂
    obtain ⟨L₁, π₁, hLeft₁, hEq₁, _, _, _, hRange₁⟩ := hLiftChart τ₁
    obtain ⟨L₂, π₂, hLeft₂, hEq₂, _, _, _, hRange₂⟩ := hLiftChart τ₂
    let M₂ := P₂.2
    let e₂ := AffineEquiv.ofBijective hP₂_props.2.2.2.1
    let M₂_inv : R3 →ᵃ[ℝ] R3 := e₂.symm.toAffineMap
    have hM₂_left : ∀ x : R3, M₂_inv (M₂ x) = x := by
      intro x
      change e₂.symm (M₂ x) = x
      rw [← AffineEquiv.ofBijective_apply hP₂_props.2.2.2.1 x]
      exact e₂.symm_apply_apply x
    have hM₂_right : ∀ y : R3, M₂ (M₂_inv y) = y := by
      intro y
      rw [← AffineEquiv.ofBijective_apply hP₂_props.2.2.2.1 (M₂_inv y)]
      exact e₂.apply_symm_apply y
    let n₁ := crossR3 (Δ₁.2.1 - Δ₁.1) (Δ₁.2.2 - Δ₁.1)
    let n₂ := crossR3 (Δ₂.2.1 - Δ₂.1) (Δ₂.2.2 - Δ₂.1)
    let n₂' := crossR3 (M₂ Δ₂.2.1 - M₂ Δ₂.1) (M₂ Δ₂.2.2 - M₂ Δ₂.1)
    let d_3d := crossR3 n₁ n₂'
    have hd_ne : d_3d ≠ 0 := (hGP_pair τ₁ τ₂ hDisj P₂ (List.getElem_mem _)).1

    let y_fn : ℝ → R3 := fun s => y₁ + s • d_3d
    let p_fn : ℝ → ℝ × ℝ := fun s => π₁ (y_fn s)
    let q_fn : ℝ → ℝ × ℝ := fun s => π₂ (M₂_inv (y_fn s))
    have hy₁_L1 : y₁ = L₁ p₀ := hEq₁ hp₀_tri
    have hy₂_L2 : y₂ = L₂ q₀ := hEq₂ hq₀_tri
    have hM₂_y₂ : M₂ y₂ = y₁ := by rw [← hP₂_props.2.2.2.2.1 hy₂_P2]; exact hΘ_qp
    have hL₁_pfn : ∀ s : ℝ, L₁ (p_fn s) = y_fn s := by
      intro s
      have hy_range : y_fn s ∈ Set.range L₁ := by
        rw [hRange₁]
        have hy₁_in : y₁ ∈ Set.range L₁ := ⟨p₀, hy₁_L1.symm⟩
        rw [hRange₁] at hy₁_in
        change inner ℝ n₁ ((y₁ + s • d_3d) - Δ₁.1) = 0
        rw [show (y₁ + s • d_3d) - Δ₁.1 = (y₁ - Δ₁.1) + s • d_3d by abel,
          inner_add_right, inner_smul_right, hy₁_in, real_inner_comm d_3d n₁,
          hCrossSelfL n₁ n₂', mul_zero, add_zero]
      rcases hy_range with ⟨p', hp'⟩
      dsimp only [p_fn]
      rw [← hp', hLeft₁ p']
    have hpfn_0 : p_fn 0 = p₀ := by
      dsimp only [p_fn, y_fn]; rw [zero_smul, add_zero, hy₁_L1, hLeft₁ p₀]
    have hLinSub : ∀ x y : R3, M₂_inv.linear (x - y) = M₂_inv x - M₂_inv y := by
      intro x y
      have hv : M₂_inv ((x - y) +ᵥ y) = M₂_inv.linear (x - y) +ᵥ M₂_inv y :=
        AffineMap.map_vadd M₂_inv y (x - y)
      simp only [vadd_eq_add, sub_add_cancel] at hv
      exact eq_sub_of_add_eq hv.symm
    have hL₂_qfn : ∀ s : ℝ, L₂ (q_fn s) = M₂_inv (y_fn s) := by
      intro s
      have hy₁_aff2 : inner ℝ n₂' (y₁ - M₂ Δ₂.1) = 0 := by
        rw [← hM₂_y₂]
        exact hMapInAff τ₂ M₂ q₀ hq₀_tri
      have hys_aff2 : inner ℝ n₂' (y_fn s - M₂ Δ₂.1) = 0 := by
        change inner ℝ n₂' ((y₁ + s • d_3d) - M₂ Δ₂.1) = 0
        rw [show (y₁ + s • d_3d) - M₂ Δ₂.1 = (y₁ - M₂ Δ₂.1) + s • d_3d by abel,
          inner_add_right, inner_smul_right, hy₁_aff2, real_inner_comm d_3d n₂',
          hCrossSelfR n₁ n₂', mul_zero, add_zero]
      have hf1 : M₂_inv.linear (M₂ Δ₂.2.1 - M₂ Δ₂.1) = Δ₂.2.1 - Δ₂.1 := by
        rw [hLinSub, hM₂_left, hM₂_left]
      have hf2 : M₂_inv.linear (M₂ Δ₂.2.2 - M₂ Δ₂.1) = Δ₂.2.2 - Δ₂.1 := by
        rw [hLinSub, hM₂_left, hM₂_left]
      have hf3 : M₂_inv.linear (y_fn s - M₂ Δ₂.1) = M₂_inv (y_fn s) - Δ₂.1 := by
        rw [hLinSub, hM₂_left]
      have hPull : inner ℝ n₂ (M₂_inv (y_fn s) - Δ₂.1) = 0 := by
        rw [hCrossDet, ← hf1, ← hf2, ← hf3, hDet3Linear M₂_inv.linear]
        have hdet2 : det3Vec (M₂ Δ₂.2.1 - M₂ Δ₂.1) (M₂ Δ₂.2.2 - M₂ Δ₂.1)
            (y_fn s - M₂ Δ₂.1) = 0 := by
          rw [← hCrossDet]
          exact hys_aff2
        rw [hdet2, mul_zero]
      have hw_range : M₂_inv (y_fn s) ∈ Set.range L₂ := by
        rw [hRange₂]; exact hPull
      rcases hw_range with ⟨q', hq'⟩
      dsimp only [q_fn]
      rw [← hq', hLeft₂ q']
    have hM₂y_0 : M₂_inv (y_fn 0) = y₂ := by
      dsimp only [y_fn]; rw [zero_smul, add_zero, ← hM₂_y₂, hM₂_left]
    have hqfn_0 : q_fn 0 = q₀ := by
      dsimp only [q_fn]; rw [hM₂y_0, hy₂_L2, hLeft₂ q₀]

    have hy_cont : Continuous y_fn :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hp_cont : Continuous p_fn := π₁.continuous_of_finiteDimensional.comp hy_cont
    have hMy_cont : Continuous (fun s => M₂_inv (y_fn s)) :=
      M₂_inv.continuous_of_finiteDimensional.comp hy_cont
    have hq_cont : Continuous q_fn := π₂.continuous_of_finiteDimensional.comp hMy_cont
    let Ω_s : Set ℝ :=
      y_fn ⁻¹' Metric.ball y₁ r₁ ∩
      (p_fn ⁻¹' interior (triHull2D T₁) ∩
        (q_fn ⁻¹' interior (triHull2D T₂) ∩
          (fun s => M₂_inv (y_fn s)) ⁻¹' Metric.ball y₂ r₂))
    have hΩ_open : IsOpen Ω_s :=
      (Metric.isOpen_ball.preimage hy_cont).inter
        ((isOpen_interior.preimage hp_cont).inter
          ((isOpen_interior.preimage hq_cont).inter
            (Metric.isOpen_ball.preimage hMy_cont)))
    have h0_Ω : (0 : ℝ) ∈ Ω_s := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change y_fn 0 ∈ Metric.ball y₁ r₁
        dsimp only [y_fn]; rw [zero_smul, add_zero]; exact Metric.mem_ball_self hr₁_pos
      · change p_fn 0 ∈ interior (triHull2D T₁); rwa [hpfn_0]
      · change q_fn 0 ∈ interior (triHull2D T₂); rwa [hqfn_0]
      · change M₂_inv (y_fn 0) ∈ Metric.ball y₂ r₂; rw [hM₂y_0]; exact Metric.mem_ball_self hr₂_pos
    obtain ⟨δ_s, hδs_pos, hBall_Ω⟩ := Metric.isOpen_iff.mp hΩ_open 0 h0_Ω
    let ε : ℝ := δ_s / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hInC_of_Ω : ∀ {s : ℝ}, s ∈ Ω_s → p_fn s ∈ C_set τ₁ τ₂ i₁ i₂ := by
      intro s ⟨hys_b1, hps_int1, hqs_int2, hMys_b2⟩
      have hps_tri1 : p_fn s ∈ triHull2D T₁ := interior_subset hps_int1
      have hqs_tri2 : q_fn s ∈ triHull2D T₂ := interior_subset hqs_int2
      have hψ_ps : ψ₀ (p_fn s) = y_fn s := (hEq₁ hps_tri1).trans (hL₁_pfn s)
      have hψ_qs : ψ₀ (q_fn s) = M₂_inv (y_fn s) := (hEq₂ hqs_tri2).trans (hL₂_qfn s)
      have hys_P1 : y_fn s ∈ polyCellSet P₁.1 := hBall₁ hys_b1
      have hMys_P2 : M₂_inv (y_fn s) ∈ polyCellSet P₂.1 := hBall₂ hMys_b2
      have hMys_D : M₂_inv (y_fn s) ∈ D_til := hP₂_props.2.2.1 hMys_P2
      have hΘ_Mys : Θ (M₂_inv (y_fn s)) = y_fn s :=
        (hP₂_props.2.2.2.2.1 hMys_P2).trans (hM₂_right (y_fn s))
      have hP₁_ys : P₁.2 (y_fn s) = M₂_inv (y_fn s) := by
        calc P₁.2 (y_fn s) = Θ (y_fn s) := (hP₁_props.2.2.2.2.1 hys_P1).symm
          _ = Θ (Θ (M₂_inv (y_fn s))) := congrArg Θ hΘ_Mys.symm
          _ = M₂_inv (y_fn s) := (hInvSep_Θ _ hMys_D).1
      refine ⟨hps_tri1, ?_, ?_, ⟨q_fn s, hqs_tri2, ?_⟩⟩
      · change ψ₀ (p_fn s) ∈ polyCellSet P₁.1
        rwa [hψ_ps]
      · change P₁.2 (ψ₀ (p_fn s)) ∈ polyCellSet P₂.1
        rw [hψ_ps, hP₁_ys]; exact hMys_P2
      · change ψ₀ (q_fn s) = P₁.2 (ψ₀ (p_fn s))
        rw [hψ_ps, hP₁_ys]; exact hψ_qs
    have hneg_Ω : -ε ∈ Ω_s := by
      apply hBall_Ω
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]
      dsimp only [ε]; linarith
    have hpos_Ω : ε ∈ Ω_s := by
      apply hBall_Ω
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      dsimp only [ε]; linarith
    have hp_neg_C : p_fn (-ε) ∈ C_set τ₁ τ₂ i₁ i₂ := hInC_of_Ω hneg_Ω
    have hp_pos_C : p_fn ε ∈ C_set τ₁ τ₂ i₁ i₂ := hInC_of_Ω hpos_Ω
    have hp_neg_ne_pos : p_fn (-ε) ≠ p_fn ε := by
      intro heq
      have hy_eq : y_fn (-ε) = y_fn ε := by rw [← hL₁_pfn (-ε), heq, hL₁_pfn ε]
      have hd0 : (2 * ε) • d_3d = 0 := by
        have hsub : y_fn ε - y_fn (-ε) = 0 := sub_eq_zero.mpr hy_eq.symm
        dsimp only [y_fn] at hsub
        have h2 : (y₁ + ε • d_3d) - (y₁ + (-ε) • d_3d) = (2 * ε) • d_3d := by
          ext k; simp; ring
        rwa [h2] at hsub
      rcases smul_eq_zero.mp hd0 with h2ε0 | hd0'
      · linarith
      · exact hd_ne hd0'
    have hMid_p : (1 / 2 : ℝ) • p_fn (-ε) + (1 / 2 : ℝ) • p_fn ε = p₀ := by
      have hMid_y : (1 - (1 / 2 : ℝ)) • y_fn (-ε) + (1 / 2 : ℝ) • y_fn ε = y₁ := by
        ext k; simp [y_fn]; ring
      calc (1 / 2 : ℝ) • p_fn (-ε) + (1 / 2 : ℝ) • p_fn ε
          = (1 - (1 / 2 : ℝ)) • π₁ (y_fn (-ε)) + (1 / 2 : ℝ) • π₁ (y_fn ε) := by
            dsimp only [p_fn]; norm_num
        _ = π₁ ((1 - (1 / 2 : ℝ)) • y_fn (-ε) + (1 / 2 : ℝ) • y_fn ε) :=
            (hAffComb3to2 π₁ (y_fn (-ε)) (y_fn ε) (1 / 2)).symm
        _ = π₁ y₁ := by rw [hMid_y]
        _ = p₀ := by rw [hy₁_L1, hLeft₁ p₀]

    refine ⟨i₁, i₂, hp₀_C, ⟨p_fn (-ε), hp_neg_C, p_fn ε, hp_pos_C, hp_neg_ne_pos⟩, ?_, hUniqAll⟩
    intro u v hSegEq
    have hp1_seg : p_fn (-ε) ∈ segment ℝ u v := hSegEq ▸ hp_neg_C
    have hp2_seg : p_fn ε ∈ segment ℝ u v := hSegEq ▸ hp_pos_C
    rcases hp1_seg with ⟨a₁, b₁, ha₁, hb₁, hab₁, hp1_eq⟩
    rcases hp2_seg with ⟨a₂, b₂, ha₂, hb₂, hab₂, hp2_eq⟩
    have hb_ne : b₁ ≠ b₂ := by
      intro hbeq
      have haeq : a₁ = a₂ := by linarith
      exact hp_neg_ne_pos (by rw [← hp1_eq, ← hp2_eq, haeq, hbeq])
    let a₀ : ℝ := (a₁ + a₂) / 2
    let b₀ : ℝ := (b₁ + b₂) / 2
    have ha₀_pos : 0 < a₀ := by
      dsimp only [a₀]; rcases lt_or_gt_of_ne hb_ne with hlt | hgt <;> linarith
    have hb₀_pos : 0 < b₀ := by
      dsimp only [b₀]; rcases lt_or_gt_of_ne hb_ne with hlt | hgt <;> linarith
    refine ⟨a₀, b₀, ha₀_pos, hb₀_pos, by dsimp [a₀, b₀]; linarith, ?_⟩
    rw [← hMid_p, ← hp1_eq, ← hp2_eq]
    ext <;> simp [a₀, b₀] <;> ring

  
  
  
  refine ⟨hPartnerMain, ?_, hSmoothGerm⟩
  intro τ₁ τ₂ i₁ i₂
  refine ⟨hCSubSing τ₁ τ₂ i₁ i₂,
    ⟨hCNontrivFwd τ₁ τ₂ i₁ i₂, hCNontrivFwd τ₂ τ₁ i₂ i₁⟩, ?_⟩
  intro hDisj hNontriv
  obtain ⟨u, v, huv_ne, hu_sq, hv_sq, hSeg₁, hInt₁, hPlanes₁⟩ :=
    hSegExtract τ₁ τ₂ i₁ i₂ hDisj hNontriv
  have hDisj₂ : DisjointCrossTri m τ₂ τ₁ := ⟨hDisj.1.symm, hDisj.2.symm⟩
  have hNontriv₂ : (C_set τ₂ τ₁ i₂ i₁).Nontrivial := hCNontrivFwd τ₁ τ₂ i₁ i₂ hNontriv
  obtain ⟨u₂, v₂, hu₂v₂_ne, _, _, hSeg₂, hInt₂, _⟩ :=
    hSegExtract τ₂ τ₁ i₂ i₁ hDisj₂ hNontriv₂
  have hu_C : u ∈ C_set τ₁ τ₂ i₁ i₂ := hSeg₁ ▸ left_mem_segment ℝ u v
  have hv_C : v ∈ C_set τ₁ τ₂ i₁ i₂ := hSeg₁ ▸ right_mem_segment ℝ u v
  obtain ⟨_, q_u, hqu_sing, _, hΘ_u, _, hBij_u⟩ := hPartnerMain u (hCSubSing τ₁ τ₂ i₁ i₂ hu_C)
  obtain ⟨_, q_v, hqv_sing, _, hΘ_v, _, hBij_v⟩ := hPartnerMain v (hCSubSing τ₁ τ₂ i₁ i₂ hv_C)
  have hqu_C : q_u ∈ C_set τ₂ τ₁ i₂ i₁ := (hBij_u τ₁ τ₂ i₁ i₂).mp hu_C
  have hqv_C : q_v ∈ C_set τ₂ τ₁ i₂ i₁ := (hBij_v τ₁ τ₂ i₁ i₂).mp hv_C
  have hqu_seg : q_u ∈ segment ℝ u₂ v₂ := hSeg₂ ▸ hqu_C
  have hqv_seg : q_v ∈ segment ℝ u₂ v₂ := hSeg₂ ▸ hqv_C
  have hquv_ne : q_u ≠ q_v := by
    intro hq_eq
    have hu_D := (hCSubSing τ₁ τ₂ i₁ i₂ hu_C).2.choose_spec.2.2.1
    have hv_D := (hCSubSing τ₁ τ₂ i₁ i₂ hv_C).2.choose_spec.2.2.1
    have hψ_eq : ψ₀ u = ψ₀ v := by
      calc ψ₀ u = Θ (Θ (ψ₀ u)) := ((hInvSep_Θ _ hu_D).1).symm
        _ = Θ (ψ₀ q_u) := by rw [hΘ_u]
        _ = Θ (ψ₀ q_v) := by rw [hq_eq]
        _ = Θ (Θ (ψ₀ v)) := by rw [← hΘ_v]
        _ = ψ₀ v := (hInvSep_Θ _ hv_D).1
    exact huv_ne (hInjΨ₀ hu_sq hv_sq hψ_eq)
  rcases hqu_seg with ⟨a₁, t₁, ha₁, ht₁, hat₁, hqu_eq⟩
  rcases hqv_seg with ⟨a₂, t₂, ha₂, ht₂, hat₂, hqv_eq⟩
  have ht_ne : t₁ ≠ t₂ := by
    intro hteq
    have haeq : a₁ = a₂ := by linarith
    exact hquv_ne (by rw [← hqu_eq, ← hqv_eq, haeq, hteq])
  obtain ⟨L₁, _, _, hEq₁, _, _, _, _⟩ := hLiftChart τ₁
  obtain ⟨L₂, _, _, hEq₂, _, _, _, _⟩ := hLiftChart τ₂
  let P₁ := cleanPieces[i₁.val]'i₁.isLt
  have hP₁_props := hCleanPieces P₁ (List.getElem_mem _)

  refine ⟨u, v, huv_ne, hu_sq, hv_sq, hSeg₁, ?_, hPlanes₁⟩
  intro α hα
  let p_α := (1 - α) • u + α • v
  obtain ⟨hmax_pα, hpα_int⟩ := hInt₁ α hα
  have hpα_noDeck := hOpenAvoidDeck τ₁ τ₂ i₁ i₂ u v α hDisj huv_ne hSeg₁ hα hpα_int
  let q_α : ℝ × ℝ := (1 - α) • q_u + α • q_v
  let β : ℝ := (1 - α) * t₁ + α * t₂
  have hqα_eq_β : q_α = (1 - β) • u₂ + β • v₂ := by
    have ha₁_eq : a₁ = 1 - t₁ := by linarith
    have ha₂_eq : a₂ = 1 - t₂ := by linarith
    dsimp only [q_α, β]
    rw [← hqu_eq, ← hqv_eq, ha₁_eq, ha₂_eq]
    ext <;> simp <;> ring
  have hβ_Ioo : β ∈ Set.Ioo (0 : ℝ) 1 := by
    have hα_pos : 0 < α := hα.1
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
    have ht₁_le1 : t₁ ≤ 1 := by linarith
    have ht₂_le1 : t₂ ≤ 1 := by linarith
    dsimp only [β]
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have hqα_int : q_α ∈ interior (triHull2D (crossDomTri2D m τ₂)) := by
    rw [hqα_eq_β]
    exact (hInt₂ β hβ_Ioo).2
  have hqα_noDeck : ∀ h ∈ deckPlanes, inner ℝ h.1 (ψ₀ q_α) ≠ h.2 := by
    rw [hqα_eq_β]
    exact hOpenAvoidDeck τ₂ τ₁ i₂ i₁ u₂ v₂ β hDisj₂ hu₂v₂_ne hSeg₂ hβ_Ioo
      (hqα_eq_β ▸ hqα_int)
  have hpα_C : p_α ∈ C_set τ₁ τ₂ i₁ i₂ := by
    rw [hSeg₁]; exact ⟨1 - α, α, le_of_lt (sub_pos.mpr hα.2), le_of_lt hα.1, by ring, rfl⟩
  have hΘ_pα : Θ (ψ₀ p_α) = ψ₀ q_α := by
    have hP₁_pα : Θ (ψ₀ p_α) = P₁.2 (ψ₀ p_α) := hP₁_props.2.2.2.2.1 hpα_C.2.1
    have hP₁_u : P₁.2 (ψ₀ u) = ψ₀ q_u := by rw [← hP₁_props.2.2.2.2.1 hu_C.2.1]; exact hΘ_u
    have hP₁_v : P₁.2 (ψ₀ v) = ψ₀ q_v := by rw [← hP₁_props.2.2.2.2.1 hv_C.2.1]; exact hΘ_v
    rw [hP₁_pα, hEq₁ hpα_C.1, hAffComb2to3 L₁ u v α, hAffComb3to3 P₁.2 (L₁ u) (L₁ v) α,
      ← hEq₁ hu_C.1, ← hEq₁ hv_C.1, hP₁_u, hP₁_v,
      hEq₂ hqu_C.1, hEq₂ hqv_C.1, ← hAffComb2to3 L₂ q_u q_v α,
      ← hEq₂ (interior_subset hqα_int)]
  exact ⟨hmax_pα, hpα_int, hpα_noDeck, q_α, hqα_int, hΘ_pα, hqα_noDeck⟩

