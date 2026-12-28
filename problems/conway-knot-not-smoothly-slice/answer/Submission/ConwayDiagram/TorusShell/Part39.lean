import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part99
import Submission.ConwayDiagram.TorusShell.Part06
import Submission.ConwayDiagram.TorusShell.Part38

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem core_clamping_retraction_and_strip_essentiality (hCont_lon : ContinuousOn modelLonProj (plSolidTorus (1 / 2)))
    (hProj_param : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : Torus2, modelTorusProj (modelTorusParam r z) = z)
    (V_out O_sub : Set R3)
    (b_out b_in G_ann β_tube β_tube_inv Θ_disk : R3 → R3)
    (r_in r_out : ℝ)
    (M_core : Set R3)
    (hr_in : r_in ∈ Set.Ioo (1 / 4 : ℝ) (9 / 32))
    (hr_out : r_out ∈ Set.Ioo (15 / 32 : ℝ) (1 / 2))
    (hComp_Ccol : IsCompact (tubeCollarSet r_in r_out))
    (hComp_Mcore : IsCompact M_core)
    (hPL_βtube : IsPLHomeoOn (tubeCollarSet r_in r_out) (β_tube '' tubeCollarSet r_in r_out) β_tube β_tube_inv)
    (hImg_βtube : β_tube '' tubeCollarSet r_in r_out ⊆
      (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4}))
    (hMcore_eq : M_core =
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) \
        (β_tube '' (shellPieceTube \ tubeModelCore ((1 / 4 + r_in) / 2) ((r_out + 1 / 2) / 2))))
    (hFr_Mcore : M_core \ interior M_core =
      β_tube '' tubeModelCoreRelBdry ((1 / 4 + r_in) / 2) ((r_out + 1 / 2) / 2))
    (hβ_out : ∀ u ∈ tubeCollarSet r_in r_out ∩ plTorusBdry (1 / 2), β_tube u = b_out u)
    (hβ_in : ∀ v ∈ tubeCollarSet r_in r_out ∩ plTorusBdry (1 / 4), β_tube v = b_in v)
    (hβ_ann : ∀ u ∈ shellPieceAnnWide ∩ tubeCollarSet r_in r_out, β_tube u = G_ann u)
    (hStrip_model :
      {u : R3 | u ∈ tubeModelCoreRelBdry ((1 / 4 + r_in) / 2) ((r_out + 1 / 2) / 2) ∧
        |max (|u 0|) (|u 1|) - 2| < 1 / 16 ∧ 0 < u 2} =
      (fun z : R3 => Θ_disk (BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2))) '' cylStrip116) :
    let W_tube : Set R3 :=
      (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})
    ∃ (R_core : R3 → R3) (O_B_core : Set R3),
      ContinuousOn R_core W_tube ∧
      Set.MapsTo R_core W_tube M_core ∧
      IsOpen O_B_core ∧
      ContinuousOn (R_core ∘ meridionalLoop2 b_out b_in G_ann) (Set.Icc (0 : ℝ) 1) ∧
      (R_core ∘ meridionalLoop2 b_out b_in G_ann) 0 =
        (R_core ∘ meridionalLoop2 b_out b_in G_ann) 1 ∧
      Set.MapsTo (R_core ∘ meridionalLoop2 b_out b_in G_ann) (Set.Icc (0 : ℝ) 1)
        (O_B_core ∩ (M_core \ interior M_core)) ∧
      ¬ IsNullhomotopicLoopIn (O_B_core ∩ (M_core \ interior M_core))
          (R_core ∘ meridionalLoop2 b_out b_in G_ann) ∧
      O_B_core ∩ (M_core \ interior M_core) =
        (fun z : R3 => β_tube (Θ_disk (BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2)))) ''
          cylStrip116 :=
by
  classical
  dsimp only
  let W_tube : Set R3 :=
    (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})
  let r_in' : ℝ := (1 / 4 + r_in) / 2
  let r_out' : ℝ := (r_out + 1 / 2) / 2
  let z_mid : ℝ := (r_in' + r_out') / 2
  let Δ_z : ℝ := (r_out' - r_in') / 2
  let C_col : Set R3 := tubeCollarSet r_in r_out
  let T_core : Set R3 := tubeModelCore r_in' r_out'
  let B_rel : Set R3 := tubeModelCoreRelBdry r_in' r_out'
  let U_strip : Set R3 := {u : R3 | |max (|u 0|) (|u 1|) - 2| < 1 / 16 ∧ 0 < u 2}
  let S_strip : Set R3 :=
    {u : R3 | u ∈ B_rel ∧ |max (|u 0|) (|u 1|) - 2| < 1 / 16 ∧ 0 < u 2}

  
  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_maxXY : Continuous (fun x : R3 => max (|x 0|) (|x 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs
  have hCont_rad : Continuous (fun x : R3 => |max (|x 0|) (|x 1|) - 2|) :=
    (hCont_maxXY.sub continuous_const).abs
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact hCont_rad.max (hCont_coord 2).abs
  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hc0
    · exact hc1
    · exact hc2
  have hContOn_mkR3 : ∀ {α : Type} [TopologicalSpace α] {S : Set α} {f₀ f₁ f₂ : α → ℝ},
      ContinuousOn f₀ S → ContinuousOn f₁ S → ContinuousOn f₂ S →
      ContinuousOn (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) S := by
    intro α _ S f₀ f₁ f₂ hc0 hc1 hc2
    have he0 : Continuous (fun r : ℝ => BraidClosure.mkR3 r 0 0) :=
      hCont_mkR3 continuous_id continuous_const continuous_const
    have he1 : Continuous (fun r : ℝ => BraidClosure.mkR3 0 r 0) :=
      hCont_mkR3 continuous_const continuous_id continuous_const
    have he2 : Continuous (fun r : ℝ => BraidClosure.mkR3 0 0 r) :=
      hCont_mkR3 continuous_const continuous_const continuous_id
    refine ((he0.comp_continuousOn hc0).add
      ((he1.comp_continuousOn hc1).add (he2.comp_continuousOn hc2))).congr ?_
    intro a _
    apply hR3_ext <;> simp [hmk0, hmk1, hmk2]
  have hIcc_union : ∀ {a b c : ℝ}, a ≤ b → b ≤ c →
      Set.Icc a b ∪ Set.Icc b c = Set.Icc a c := by
    intro a b c hab hbc
    ext x
    simp only [Set.mem_union, Set.mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      rcases le_total x b with hxb | hbx
      · exact Or.inl ⟨h1, hxb⟩
      · exact Or.inr ⟨hbx, h2⟩

  
  have hr_in_lo : 1 / 4 < r_in := hr_in.1
  have hr_in_hi : r_in < 9 / 32 := hr_in.2
  have hr_out_lo : 15 / 32 < r_out := hr_out.1
  have hr_out_hi : r_out < 1 / 2 := hr_out.2
  have hrin'_bounds : 1 / 4 < r_in' ∧ r_in' < r_in := by
    dsimp only [r_in']; constructor <;> linarith
  have hrout'_bounds : r_out < r_out' ∧ r_out' < 1 / 2 := by
    dsimp only [r_out']; constructor <;> linarith
  have hrin'_lt_rout' : r_in' < r_out' := by linarith
  have hΔz_pos : 0 < Δ_z := by dsimp only [Δ_z]; linarith
  have hΔz_lt : Δ_z < 9 / 32 := by dsimp only [Δ_z]; linarith

  have hCcol_sub_tube : C_col ⊆ shellPieceTube := by
    intro u hu
    rcases hu with (h_out | h_in) | h_lat
    · exact h_out.1
    · exact h_in.1
    · exact h_lat.2.1

  have hSub_diff : shellPieceTube \ T_core ⊆ C_col := by
    rintro u ⟨hu_tube, hu_not_core⟩
    rcases le_total r_out (plTorusDist u) with h_out | h_lt_out
    · exact Or.inl (Or.inl ⟨hu_tube, h_out⟩)
    · rcases le_total (plTorusDist u) r_in with h_in | h_gt_in
      · exact Or.inl (Or.inr ⟨hu_tube, h_in⟩)
      · refine Or.inr ⟨?_, hu_tube, h_gt_in, h_lt_out⟩
        have hnot_or : ¬ (u 0 ≤ 0 ∨ 9 / 32 ≤ |u 1|) := fun hor =>
          hu_not_core ⟨by linarith, by linarith, hor⟩
        push_neg at hnot_or
        exact ⟨hu_tube.1, le_of_lt hnot_or.1, by linarith [hnot_or.2]⟩

  have hBrel_sub : B_rel ⊆ C_col := by
    intro u hu
    rcases hu with ⟨⟨hd_lo, hd_hi, hor⟩, hbdry⟩
    have hu_tube : u ∈ shellPieceTube := by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rcases hor with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    rcases le_total r_out (plTorusDist u) with h_out | h_lt_out
    · exact Or.inl (Or.inl ⟨hu_tube, h_out⟩)
    · rcases le_total (plTorusDist u) r_in with h_in | h_gt_in
      · exact Or.inl (Or.inr ⟨hu_tube, h_in⟩)
      · rcases hbdry with hd_in | hd_out | ⟨hu0_pos, hu1_eq⟩
        · linarith
        · linarith
        · refine Or.inr ⟨⟨hu_tube.1, le_of_lt hu0_pos, by linarith⟩,
            hu_tube, h_gt_in, h_lt_out⟩

  have hClosed_Brel : IsClosed B_rel := by
    have hEq : B_rel =
        {u : R3 | r_in' ≤ plTorusDist u ∧ plTorusDist u ≤ r_out' ∧
          (u 0 ≤ 0 ∨ 9 / 32 ≤ |u 1|) ∧
          (plTorusDist u = r_in' ∨ plTorusDist u = r_out' ∨
            (0 ≤ u 0 ∧ |u 1| = 9 / 32))} := by
      ext u
      simp only [B_rel, tubeModelCoreRelBdry, tubeModelCore, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨h1, h2, h3, ?_⟩
        rcases h4 with h4a | h4b | ⟨h4c, h4d⟩
        · exact Or.inl h4a
        · exact Or.inr (Or.inl h4b)
        · exact Or.inr (Or.inr ⟨le_of_lt h4c, h4d⟩)
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨⟨h1, h2, h3⟩, ?_⟩
        rcases h4 with h4a | h4b | ⟨hu0_nn, hu1_eq⟩
        · exact Or.inl h4a
        · exact Or.inr (Or.inl h4b)
        · refine Or.inr (Or.inr ⟨?_, hu1_eq⟩)
          have hrad_le : |max (|u 0|) (|u 1|) - 2| ≤ r_out' :=
            le_trans (le_max_left _ _) h2
          have hmax_lo : 3 / 2 < max (|u 0|) (|u 1|) := by
            linarith [(abs_le.mp hrad_le).1]
          rcases lt_max_iff.mp hmax_lo with hu0_big | hu1_big
          · rw [abs_of_nonneg hu0_nn] at hu0_big
            linarith
          · linarith
    rw [hEq]
    exact (isClosed_le continuous_const hCont_dist).inter
      ((isClosed_le hCont_dist continuous_const).inter
        (((isClosed_le (hCont_coord 0) continuous_const).union
          (isClosed_le continuous_const (hCont_coord 1).abs)).inter
          ((isClosed_eq hCont_dist continuous_const).union
            ((isClosed_eq hCont_dist continuous_const).union
              ((isClosed_le continuous_const (hCont_coord 0)).inter
                (isClosed_eq (hCont_coord 1).abs continuous_const))))))

  have hStrip_lb : ∀ u ∈ S_strip, Δ_z ≤ max (|u 1|) (|u 2 - z_mid|) := by
    rintro u ⟨⟨⟨hd_lo, _, _⟩, hbdry⟩, hrad_lt, hu2_pos⟩
    have hd_eq_u2 : plTorusDist u = u 2 := by
      dsimp only [plTorusDist]
      have hu2_abs : |u 2| = u 2 := abs_of_pos hu2_pos
      rw [hu2_abs]
      refine max_eq_right ?_
      by_contra hnot
      have hlt : u 2 < |max (|u 0|) (|u 1|) - 2| := not_le.mp hnot
      have hd_max : plTorusDist u = |max (|u 0|) (|u 1|) - 2| := by
        dsimp only [plTorusDist]
        rw [hu2_abs]
        exact max_eq_left (le_of_lt hlt)
      linarith
    rcases hbdry with hd_in | hd_out | ⟨_, hu1_eq⟩
    · have hu2_eq : u 2 = r_in' := by linarith
      have hdiff : u 2 - z_mid = -Δ_z := by
        rw [hu2_eq]; dsimp only [z_mid, Δ_z]; ring
      have habs : |u 2 - z_mid| = Δ_z := by
        rw [hdiff, abs_neg, abs_of_pos hΔz_pos]
      exact le_trans (le_of_eq habs.symm) (le_max_right _ _)
    · have hu2_eq : u 2 = r_out' := by linarith
      have hdiff : u 2 - z_mid = Δ_z := by
        rw [hu2_eq]; dsimp only [z_mid, Δ_z]; ring
      have habs : |u 2 - z_mid| = Δ_z := by
        rw [hdiff, abs_of_pos hΔz_pos]
      exact le_trans (le_of_eq habs.symm) (le_max_right _ _)
    · exact le_trans (by linarith : Δ_z ≤ |u 1|) (le_max_left _ _)

  
  let M_safe : R3 → ℝ := fun u => max 1 (max (|u 0|) (|u 1|))
  let d_safe : R3 → ℝ := fun u => max (1 / 8) (plTorusDist u)
  let r_star : R3 → ℝ := fun u => max r_in' (min r_out' (d_safe u))
  let lam_fn : R3 → ℝ := fun u => r_star u / d_safe u
  let c_fn : R3 → ℝ := fun u => (2 + lam_fn u * (M_safe u - 2)) / M_safe u
  let ρ_rad : R3 → R3 := fun u =>
    BraidClosure.mkR3 (c_fn u * u 0) (c_fn u * u 1) (lam_fn u * u 2)
  let s_lat : R3 → ℝ := fun v => (9 / 32 : ℝ) * max 0 (min 1 (v 0))
  let ψ1_aux : ℝ → ℝ → ℝ := fun s y =>
    y + max 0 (min (2 * y) s - y) - max 0 (y - max (2 * y) (-s))
  let ρ_lat : R3 → R3 := fun v =>
    BraidClosure.mkR3 (v 0) (ψ1_aux (s_lat v) (v 1)) (v 2)
  let ρ_peel : R3 → R3 := fun u => ρ_lat (ρ_rad u)

  have hCont_Msafe : Continuous M_safe := continuous_const.max hCont_maxXY
  have hCont_dsafe : Continuous d_safe := continuous_const.max hCont_dist
  have hCont_rstar : Continuous r_star :=
    continuous_const.max (continuous_const.min hCont_dsafe)
  have hdsafe_ne : ∀ u : R3, d_safe u ≠ 0 := by
    intro u
    have h : (1 / 8 : ℝ) ≤ d_safe u := le_max_left _ _
    linarith
  have hMsafe_ne : ∀ u : R3, M_safe u ≠ 0 := by
    intro u
    have h : (1 : ℝ) ≤ M_safe u := le_max_left _ _
    linarith
  have hCont_lam : Continuous lam_fn := hCont_rstar.div hCont_dsafe hdsafe_ne
  have hCont_cfn : Continuous c_fn :=
    (continuous_const.add (hCont_lam.mul (hCont_Msafe.sub continuous_const))).div
      hCont_Msafe hMsafe_ne
  have hCont_ρrad : Continuous ρ_rad :=
    hCont_mkR3 (hCont_cfn.mul (hCont_coord 0))
      (hCont_cfn.mul (hCont_coord 1)) (hCont_lam.mul (hCont_coord 2))
  have hCont_slat : Continuous s_lat :=
    continuous_const.mul (continuous_const.max (continuous_const.min (hCont_coord 0)))
  have hCont_ψ1v : Continuous (fun v : R3 => ψ1_aux (s_lat v) (v 1)) := by
    dsimp only [ψ1_aux]
    exact ((hCont_coord 1).add
      (continuous_const.max
        (((continuous_const.mul (hCont_coord 1)).min hCont_slat).sub (hCont_coord 1)))).sub
      (continuous_const.max
        ((hCont_coord 1).sub ((continuous_const.mul (hCont_coord 1)).max hCont_slat.neg)))
  have hCont_ρlat : Continuous ρ_lat :=
    hCont_mkR3 (hCont_coord 0) hCont_ψ1v (hCont_coord 2)
  have hCont_ρ : Continuous ρ_peel := hCont_ρlat.comp hCont_ρrad

  have hψ1_ge : ∀ s y : ℝ, 0 ≤ s → s ≤ |y| → ψ1_aux s y = y := by
    intro s y hs hsy
    dsimp only [ψ1_aux]
    rcases le_or_gt 0 y with hy | hy
    · have hy_ge : s ≤ y := by rwa [abs_of_nonneg hy] at hsy
      have hmin : min (2 * y) s = s := min_eq_right (by linarith)
      have hmax : max (2 * y) (-s) = 2 * y := max_eq_left (by linarith)
      rw [hmin, hmax, max_eq_left (by linarith : s - y ≤ 0),
        max_eq_left (by linarith : y - 2 * y ≤ 0)]
      ring
    · have hy_le : y ≤ -s := by
        have h : s ≤ -y := by rwa [abs_of_neg hy] at hsy
        linarith
      have hmin : min (2 * y) s = 2 * y := min_eq_left (by linarith)
      have hmax : max (2 * y) (-s) = -s := max_eq_right (by linarith)
      rw [hmin, hmax, max_eq_left (by linarith : 2 * y - y ≤ 0),
        max_eq_left (by linarith : y - -s ≤ 0)]
      ring

  have hψ1_clamp : ∀ s y : ℝ, 0 ≤ s → |y| ≤ s → s ≤ 2 * |y| →
      (0 ≤ y → ψ1_aux s y = s) ∧ (y < 0 → ψ1_aux s y = -s) ∧ |ψ1_aux s y| = s := by
    intro s y hs hys h2y
    have hpos : 0 ≤ y → ψ1_aux s y = s := by
      intro hy
      have hy1 : y ≤ s := by rwa [abs_of_nonneg hy] at hys
      have hy2 : s ≤ 2 * y := by rwa [abs_of_nonneg hy] at h2y
      dsimp only [ψ1_aux]
      rw [min_eq_right hy2, max_eq_left (by linarith : -s ≤ 2 * y),
        max_eq_right (by linarith : 0 ≤ s - y),
        max_eq_left (by linarith : y - 2 * y ≤ 0)]
      ring
    have hneg : y < 0 → ψ1_aux s y = -s := by
      intro hy
      have hy1 : -y ≤ s := by rwa [abs_of_neg hy] at hys
      have hy2 : s ≤ 2 * (-y) := by rwa [abs_of_neg hy] at h2y
      dsimp only [ψ1_aux]
      rw [min_eq_left (by linarith : 2 * y ≤ s),
        max_eq_right (by linarith : 2 * y ≤ -s),
        max_eq_left (by linarith : 2 * y - y ≤ 0),
        max_eq_right (by linarith : 0 ≤ y - -s)]
      ring
    refine ⟨hpos, hneg, ?_⟩
    rcases le_or_gt 0 y with hy | hy
    · rw [hpos hy, abs_of_nonneg hs]
    · rw [hneg hy, abs_neg, abs_of_nonneg hs]

  have hslat_bounds : ∀ v : R3, 0 ≤ s_lat v ∧ s_lat v ≤ 9 / 32 := by
    intro v
    dsimp only [s_lat]
    have h0 : 0 ≤ max 0 (min 1 (v 0)) := le_max_left _ _
    have h1 : max 0 (min 1 (v 0)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    constructor <;> linarith

  have hrstar_bounds : ∀ u : R3, r_in' ≤ r_star u ∧ r_star u ≤ r_out' := by
    intro u
    dsimp only [r_star]
    exact ⟨le_max_left _ _, max_le (le_of_lt hrin'_lt_rout') (min_le_left _ _)⟩

  have hMaps_ρ : Set.MapsTo ρ_peel C_col (C_col ∩ T_core) := by
    intro u hu
    have hu_tube : u ∈ shellPieceTube := hCcol_sub_tube hu
    have hd_lo : 1 / 4 ≤ plTorusDist u := hu_tube.1.1
    have hd_hi : plTorusDist u ≤ 1 / 2 := hu_tube.1.2
    let M : ℝ := max (|u 0|) (|u 1|)
    let d : ℝ := plTorusDist u
    have hM_rad : |M - 2| ≤ d := le_max_left _ _
    have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp hM_rad).1]
    have hM_hi : M ≤ 5 / 2 := by linarith [(abs_le.mp hM_rad).2]
    have hMsafe_eq : M_safe u = M := max_eq_right (by linarith)
    have hdsafe_eq : d_safe u = d := max_eq_right (by linarith)
    have hrs_lo : r_in' ≤ r_star u := (hrstar_bounds u).1
    have hrs_hi : r_star u ≤ r_out' := (hrstar_bounds u).2
    have hd_pos : 0 < d := by linarith
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have hlam_eq : lam_fn u = r_star u / d := by dsimp only [lam_fn]; rw [hdsafe_eq]
    have hlam_pos : 0 < lam_fn u := by rw [hlam_eq]; exact div_pos (by linarith) hd_pos
    have hlam_nn : 0 ≤ lam_fn u := le_of_lt hlam_pos
    have hlam_M2 : |lam_fn u * (M - 2)| ≤ r_star u := by
      rw [abs_mul, abs_of_pos hlam_pos, hlam_eq]
      calc (r_star u / d) * |M - 2|
          ≤ (r_star u / d) * d :=
            mul_le_mul_of_nonneg_left hM_rad (le_of_lt (div_pos (by linarith) hd_pos))
        _ = r_star u := div_mul_cancel₀ _ hd_ne
    have h2lam_lo : 3 / 2 ≤ 2 + lam_fn u * (M - 2) := by
      linarith [(abs_le.mp hlam_M2).1]
    have hcfn_eq : c_fn u = (2 + lam_fn u * (M - 2)) / M := by
      dsimp only [c_fn]; rw [hMsafe_eq]
    have hc_pos : 0 < c_fn u := by rw [hcfn_eq]; exact div_pos (by linarith) hM_pos
    have hc_nn : 0 ≤ c_fn u := le_of_lt hc_pos
    have hc_mul_M : c_fn u * M = 2 + lam_fn u * (M - 2) := by
      rw [hcfn_eq]; exact div_mul_cancel₀ _ hM_ne
    have hc_ge_35 : 3 / 5 ≤ c_fn u := by nlinarith
    let v : R3 := ρ_rad u
    have hv0 : v 0 = c_fn u * u 0 := rfl
    have hv1 : v 1 = c_fn u * u 1 := rfl
    have hv2 : v 2 = lam_fn u * u 2 := rfl
    have hv_max : max (|v 0|) (|v 1|) = 2 + lam_fn u * (M - 2) := by
      rw [hv0, hv1, abs_mul, abs_mul, abs_of_pos hc_pos,
        ← mul_max_of_nonneg _ _ hc_nn]
      exact hc_mul_M
    have hv_dist : plTorusDist v = r_star u := by
      dsimp only [plTorusDist]
      rw [hv_max, hv2, show 2 + lam_fn u * (M - 2) - 2 = lam_fn u * (M - 2) by ring,
        abs_mul, abs_mul, abs_of_pos hlam_pos, ← mul_max_of_nonneg _ _ hlam_nn]
      change lam_fn u * d = r_star u
      rw [hlam_eq, div_mul_cancel₀ _ hd_ne]
    let w : R3 := ρ_peel u
    have hw0 : w 0 = v 0 := rfl
    have hw1 : w 1 = ψ1_aux (s_lat v) (v 1) := rfl
    have hw2 : w 2 = v 2 := rfl
    rcases le_or_gt (s_lat v) (|v 1|) with hge_s | hlt_s
    · have hψ_eq : ψ1_aux (s_lat v) (v 1) = v 1 :=
        hψ1_ge (s_lat v) (v 1) (hslat_bounds v).1 hge_s
      have hw_eq_v : w = v := hR3_ext hw0 (hw1.trans hψ_eq) hw2
      have hv_or : v 0 ≤ 0 ∨ 9 / 32 ≤ |v 1| := by
        rcases le_or_gt (v 0) 0 with hv0_le | hv0_pos
        · exact Or.inl hv0_le
        · right
          rcases le_or_gt (v 0) 1 with hv0_le1 | hv0_gt1
          · have hv0_abs : |v 0| ≤ 1 := abs_le.mpr ⟨by linarith, hv0_le1⟩
            have hmax32 : 3 / 2 ≤ max (|v 0|) (|v 1|) := by linarith [hv_max, h2lam_lo]
            rcases le_max_iff.mp hmax32 with h0_big | h1_big
            · linarith
            · linarith
          · have hslat_eq : s_lat v = 9 / 32 := by
              dsimp only [s_lat]
              rw [min_eq_left (le_of_lt hv0_gt1), max_eq_right zero_le_one, mul_one]
            linarith
      have hv_core : v ∈ T_core := by
        refine ⟨?_, ?_, hv_or⟩ <;> linarith [hv_dist]
      have hv_tube : v ∈ shellPieceTube := by
        refine ⟨⟨by linarith [hv_dist], by linarith [hv_dist]⟩, ?_⟩
        rcases hv_or with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (by linarith)
      have hv_col : v ∈ C_col := by
        rcases hu with (h_out | h_in) | h_lat
        · left; left
          refine ⟨hv_tube, ?_⟩
          have hd_ge : r_out ≤ d := h_out.2
          have hmin_ge : r_out ≤ min r_out' (d_safe u) := by
            rw [hdsafe_eq]; exact le_min (le_of_lt hrout'_bounds.1) hd_ge
          have hrs_ge : r_out ≤ r_star u := le_trans hmin_ge (le_max_right _ _)
          linarith [hv_dist]
        · left; right
          refine ⟨hv_tube, ?_⟩
          have hd_le : d ≤ r_in := h_in.2
          have hmin_le : min r_out' (d_safe u) ≤ r_in :=
            le_trans (min_le_right _ _) (by rw [hdsafe_eq]; exact hd_le)
          have hrs_le : r_star u ≤ r_in :=
            max_le (le_of_lt hrin'_bounds.2) hmin_le
          linarith [hv_dist]
        · have hd_mid1 : r_in ≤ d := h_lat.2.2.1
          have hd_mid2 : d ≤ r_out := h_lat.2.2.2
          have hrs_mid : r_star u = d := by
            dsimp only [r_star]
            rw [hdsafe_eq, min_eq_right (by linarith), max_eq_right (by linarith)]
          have hlam1 : lam_fn u = 1 := by rw [hlam_eq, hrs_mid, div_self hd_ne]
          have hc1 : c_fn u = 1 := by
            rw [hcfn_eq, hlam1, show 2 + 1 * (M - 2) = M by ring, div_self hM_ne]
          have hv_eq_u : v = u := by
            apply hR3_ext
            · rw [hv0, hc1, one_mul]
            · rw [hv1, hc1, one_mul]
            · rw [hv2, hlam1, one_mul]
          rw [hv_eq_u]
          exact Or.inr h_lat
      change w ∈ C_col ∩ T_core
      rw [hw_eq_v]
      exact ⟨hv_col, hv_core⟩
    · have hslat_pos : 0 < s_lat v := lt_of_le_of_lt (abs_nonneg _) hlt_s
      have hv0_pos : 0 < v 0 := by
        by_contra hle
        push_neg at hle
        have hmin0 : min 1 (v 0) ≤ 0 := le_trans (min_le_right _ _) hle
        have hmax0 : max 0 (min 1 (v 0)) = 0 := max_eq_left hmin0
        have hs0 : s_lat v = 0 := by dsimp only [s_lat]; rw [hmax0, mul_zero]
        linarith
      have hu0_pos : 0 < u 0 := by
        by_contra hle
        push_neg at hle
        have : v 0 ≤ 0 := by rw [hv0]; exact mul_nonpos_of_nonneg_of_nonpos hc_nn hle
        linarith
      have hu1_ge : 1 / 4 ≤ |u 1| := by
        rcases hu_tube.2 with h0 | h1
        · linarith
        · exact h1
      have hv1_ge : 3 / 20 ≤ |v 1| := by
        rw [hv1, abs_mul, abs_of_pos hc_pos]
        nlinarith
      have h2v1_ge : s_lat v ≤ 2 * |v 1| := by linarith [(hslat_bounds v).2]
      have hv0_eq_max : |v 0| = max (|v 0|) (|v 1|) := by
        refine (max_eq_left ?_).symm
        have hmax32 : 3 / 2 ≤ max (|v 0|) (|v 1|) := by linarith [hv_max, h2lam_lo]
        have hv1_lt : |v 1| < 9 / 32 := lt_of_lt_of_le hlt_s (hslat_bounds v).2
        rcases le_max_iff.mp hmax32 with h0_big | h1_big
        · linarith
        · linarith
      have hv0_ge_32 : 3 / 2 ≤ v 0 := by
        have h : 3 / 2 ≤ |v 0| := by linarith [hv0_eq_max, hv_max, h2lam_lo]
        rwa [abs_of_pos hv0_pos] at h
      have hslat_eq : s_lat v = 9 / 32 := by
        dsimp only [s_lat]
        rw [min_eq_left (by linarith : (1 : ℝ) ≤ v 0), max_eq_right zero_le_one, mul_one]
      have hw1_abs : |w 1| = 9 / 32 := by
        rw [hw1, (hψ1_clamp (s_lat v) (v 1) (hslat_bounds v).1 (le_of_lt hlt_s) h2v1_ge).2.2,
          hslat_eq]
      have hw_max : max (|w 0|) (|w 1|) = max (|v 0|) (|v 1|) := by
        rw [hw0, hw1_abs, ← hv0_eq_max, abs_of_pos hv0_pos]
        exact max_eq_left (by linarith)
      have hw_dist : plTorusDist w = r_star u := by
        dsimp only [plTorusDist]
        rw [hw_max, hw2]
        exact hv_dist
      have hw_core : w ∈ T_core :=
        ⟨by linarith [hw_dist], by linarith [hw_dist], Or.inr (by linarith [hw1_abs])⟩
      have hw_tube : w ∈ shellPieceTube :=
        ⟨⟨by linarith [hw_dist], by linarith [hw_dist]⟩, Or.inr (by linarith [hw1_abs])⟩
      have hw_col : w ∈ C_col := by
        rcases hu with (h_out | h_in) | h_lat
        · left; left
          refine ⟨hw_tube, ?_⟩
          have hmin_ge : r_out ≤ min r_out' (d_safe u) := by
            rw [hdsafe_eq]; exact le_min (le_of_lt hrout'_bounds.1) h_out.2
          have hrs_ge : r_out ≤ r_star u := le_trans hmin_ge (le_max_right _ _)
          linarith [hw_dist]
        · left; right
          refine ⟨hw_tube, ?_⟩
          have hmin_le : min r_out' (d_safe u) ≤ r_in :=
            le_trans (min_le_right _ _) (by rw [hdsafe_eq]; exact h_in.2)
          have hrs_le : r_star u ≤ r_in := max_le (le_of_lt hrin'_bounds.2) hmin_le
          linarith [hw_dist]
        · right
          have hrs_mid : r_star u = d := by
            dsimp only [r_star]
            rw [hdsafe_eq, min_eq_right (by linarith [h_lat.2.2.2]),
              max_eq_right (by linarith [h_lat.2.2.1])]
          refine ⟨⟨hw_tube.1, by linarith [hw0, hv0_pos], by linarith [hw1_abs]⟩,
            hw_tube, ?_, ?_⟩
          · linarith [hw_dist, hrs_mid, h_lat.2.2.1]
          · linarith [hw_dist, hrs_mid, h_lat.2.2.2]
      exact ⟨hw_col, hw_core⟩

  have hFix_ρ : ∀ u ∈ C_col ∩ T_core, ρ_peel u = u := by
    rintro u ⟨hu_col, hd_lo, hd_hi, hor⟩
    have hu_tube : u ∈ shellPieceTube := hCcol_sub_tube hu_col
    let M : ℝ := max (|u 0|) (|u 1|)
    have hM_rad : |M - 2| ≤ plTorusDist u := le_max_left _ _
    have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp hM_rad).1, hu_tube.1.2]
    have hM_ne : M ≠ 0 := by linarith
    have hd_pos : 0 < plTorusDist u := by linarith
    have hd_ne : plTorusDist u ≠ 0 := ne_of_gt hd_pos
    have hdsafe_eq : d_safe u = plTorusDist u := max_eq_right (by linarith)
    have hMsafe_eq : M_safe u = M := max_eq_right (by linarith)
    have hrs_eq : r_star u = plTorusDist u := by
      dsimp only [r_star]
      rw [hdsafe_eq, min_eq_right hd_hi, max_eq_right hd_lo]
    have hlam1 : lam_fn u = 1 := by
      dsimp only [lam_fn]; rw [hrs_eq, hdsafe_eq, div_self hd_ne]
    have hc1 : c_fn u = 1 := by
      dsimp only [c_fn]
      rw [hMsafe_eq, hlam1, show 2 + 1 * (M - 2) = M by ring, div_self hM_ne]
    have hrad_id : ρ_rad u = u := by
      apply hR3_ext <;> dsimp only [ρ_rad] <;> simp [hmk0, hmk1, hmk2, hc1, hlam1]
    have hslat_le : s_lat u ≤ |u 1| := by
      rcases hor with h0 | h1
      · have hmin0 : min 1 (u 0) ≤ 0 := le_trans (min_le_right _ _) h0
        have hs0 : s_lat u = 0 := by
          dsimp only [s_lat]; rw [max_eq_left hmin0, mul_zero]
        rw [hs0]; exact abs_nonneg _
      · exact le_trans (hslat_bounds u).2 h1
    dsimp only [ρ_peel]
    rw [hrad_id]
    apply hR3_ext
    · rfl
    · exact hψ1_ge (s_lat u) (u 1) (hslat_bounds u).1 hslat_le
    · rfl

  
  have hr2_not_le : ¬ ((2 : ℝ) ≤ 0) := by norm_num
  have hFloor0_16 : ∀ {s : ℝ}, 0 ≤ s → s < 16 → Int.floor (s / (8 * (2 : ℝ))) = 0 := by
    intro s hs0 hs16
    rw [Int.floor_eq_iff]
    norm_num
    exact ⟨by linarith, by linarith⟩
  have hFloor1_16 : ∀ {s : ℝ}, 16 ≤ s → s < 32 → Int.floor (s / (8 * (2 : ℝ))) = 1 := by
    intro s hs16 hs32
    rw [Int.floor_eq_iff]
    norm_num
    exact ⟨by linarith, by linarith⟩

  have hSq2_seg1 : ∀ s ∈ Set.Icc (9 / 4 : ℝ) 4, sqPerimParam 2 s = (2, s - 2) := by
    intro s hs
    have hfl : Int.floor (s / (8 * (2 : ℝ))) = 0 :=
      hFloor0_16 (by linarith [hs.1]) (by linarith [hs.2])
    unfold sqPerimParam
    rw [if_neg hr2_not_le]
    dsimp only
    rw [hfl, Int.cast_zero, mul_zero, sub_zero]
    split_ifs <;> (ext <;> dsimp only <;> linarith [hs.1, hs.2])

  have hSq2_seg2 : ∀ s ∈ Set.Icc (4 : ℝ) 8, sqPerimParam 2 s = (6 - s, 2) := by
    intro s hs
    have hfl : Int.floor (s / (8 * (2 : ℝ))) = 0 :=
      hFloor0_16 (by linarith [hs.1]) (by linarith [hs.2])
    unfold sqPerimParam
    rw [if_neg hr2_not_le]
    dsimp only
    rw [hfl, Int.cast_zero, mul_zero, sub_zero]
    split_ifs <;> (ext <;> dsimp only <;> linarith [hs.1, hs.2])

  have hSq2_seg3 : ∀ s ∈ Set.Icc (8 : ℝ) 12, sqPerimParam 2 s = (-2, 10 - s) := by
    intro s hs
    have hfl : Int.floor (s / (8 * (2 : ℝ))) = 0 :=
      hFloor0_16 (by linarith [hs.1]) (by linarith [hs.2])
    unfold sqPerimParam
    rw [if_neg hr2_not_le]
    dsimp only
    rw [hfl, Int.cast_zero, mul_zero, sub_zero]
    split_ifs <;> (ext <;> dsimp only <;> linarith [hs.1, hs.2])

  have hSq2_seg4 : ∀ s ∈ Set.Icc (12 : ℝ) 16, sqPerimParam 2 s = (s - 14, -2) := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | rfl
    · have hfl : Int.floor (s / (8 * (2 : ℝ))) = 0 :=
        hFloor0_16 (by linarith [hs.1]) hlt
      unfold sqPerimParam
      rw [if_neg hr2_not_le]
      dsimp only
      rw [hfl, Int.cast_zero, mul_zero, sub_zero]
      split_ifs <;> (ext <;> dsimp only <;> linarith [hs.1])
    · have hfl : Int.floor ((16 : ℝ) / (8 * (2 : ℝ))) = 1 :=
        hFloor1_16 le_rfl (by norm_num)
      unfold sqPerimParam
      rw [if_neg hr2_not_le]
      dsimp only
      rw [hfl, Int.cast_one]
      split_ifs <;> (ext <;> dsimp only <;> linarith)

  have hSq2_seg5 : ∀ s ∈ Set.Icc (16 : ℝ) (71 / 4), sqPerimParam 2 s = (2, s - 18) := by
    intro s hs
    have hfl : Int.floor (s / (8 * (2 : ℝ))) = 1 :=
      hFloor1_16 hs.1 (by linarith [hs.2])
    unfold sqPerimParam
    rw [if_neg hr2_not_le]
    dsimp only
    rw [hfl, Int.cast_one]
    split_ifs <;> (ext <;> dsimp only <;> linarith [hs.1, hs.2])

  have hCont_sq2 : ContinuousOn (sqPerimParam 2) (Set.Icc (9 / 4 : ℝ) (71 / 4)) := by
    have hc1 : ContinuousOn (sqPerimParam 2) (Set.Icc (9 / 4 : ℝ) 4) :=
      (continuous_const.prodMk (continuous_id.sub continuous_const)).continuousOn.congr hSq2_seg1
    have hc2 : ContinuousOn (sqPerimParam 2) (Set.Icc (4 : ℝ) 8) :=
      ((continuous_const.sub continuous_id).prodMk continuous_const).continuousOn.congr hSq2_seg2
    have hc3 : ContinuousOn (sqPerimParam 2) (Set.Icc (8 : ℝ) 12) :=
      (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn.congr hSq2_seg3
    have hc4 : ContinuousOn (sqPerimParam 2) (Set.Icc (12 : ℝ) 16) :=
      ((continuous_id.sub continuous_const).prodMk continuous_const).continuousOn.congr hSq2_seg4
    have hc5 : ContinuousOn (sqPerimParam 2) (Set.Icc (16 : ℝ) (71 / 4)) :=
      (continuous_const.prodMk (continuous_id.sub continuous_const)).continuousOn.congr hSq2_seg5
    have hc12 : ContinuousOn (sqPerimParam 2) (Set.Icc (9 / 4 : ℝ) 8) := by
      rw [← hIcc_union (by norm_num : (9 / 4 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 8)]
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    have hc123 : ContinuousOn (sqPerimParam 2) (Set.Icc (9 / 4 : ℝ) 12) := by
      rw [← hIcc_union (by norm_num : (9 / 4 : ℝ) ≤ 8) (by norm_num : (8 : ℝ) ≤ 12)]
      exact hc12.union_of_isClosed hc3 isClosed_Icc isClosed_Icc
    have hc1234 : ContinuousOn (sqPerimParam 2) (Set.Icc (9 / 4 : ℝ) 16) := by
      rw [← hIcc_union (by norm_num : (9 / 4 : ℝ) ≤ 12) (by norm_num : (12 : ℝ) ≤ 16)]
      exact hc123.union_of_isClosed hc4 isClosed_Icc isClosed_Icc
    rw [← hIcc_union (by norm_num : (9 / 4 : ℝ) ≤ 16) (by norm_num : (16 : ℝ) ≤ 71 / 4)]
    exact hc1234.union_of_isClosed hc5 isClosed_Icc isClosed_Icc

  have hSq2_props : ∀ s ∈ Set.Icc (9 / 4 : ℝ) (71 / 4),
      max (|(sqPerimParam 2 s).1|) (|(sqPerimParam 2 s).2|) = 2 ∧
      ((sqPerimParam 2 s).1 ≤ 0 ∨ 1 / 4 ≤ |(sqPerimParam 2 s).2|) := by
    intro s hs
    rcases le_total s 4 with h4 | h4
    · rw [hSq2_seg1 s ⟨hs.1, h4⟩]
      dsimp only
      refine ⟨?_, Or.inr ?_⟩
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact max_eq_left (abs_le.mpr ⟨by linarith [hs.1], by linarith⟩)
      · rw [abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.1]
    · rcases le_total s 8 with h8 | h8
      · rw [hSq2_seg2 s ⟨h4, h8⟩]
        dsimp only
        refine ⟨?_, Or.inr (by norm_num)⟩
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rcases le_total s 12 with h12 | h12
        · rw [hSq2_seg3 s ⟨h8, h12⟩]
          dsimp only
          refine ⟨?_, Or.inl (by norm_num)⟩
          rw [show |(-2 : ℝ)| = 2 by norm_num]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rcases le_total s 16 with h16 | h16
          · rw [hSq2_seg4 s ⟨h12, h16⟩]
            dsimp only
            rw [show |(-2 : ℝ)| = 2 by norm_num]
            exact ⟨max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩), Or.inr (by norm_num)⟩
          · rw [hSq2_seg5 s ⟨h16, hs.2⟩]
            dsimp only
            refine ⟨?_, Or.inr ?_⟩
            · rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith [hs.2]⟩)
            · rw [abs_of_neg (by linarith [hs.2])]
              linarith [hs.2]

  have hSq2_94 : sqPerimParam 2 (9 / 4) = (2, 1 / 4) := by
    rw [hSq2_seg1 (9 / 4) ⟨le_rfl, by norm_num⟩]; norm_num
  have hSq2_714 : sqPerimParam 2 (71 / 4) = (2, -(1 / 4)) := by
    rw [hSq2_seg5 (71 / 4) ⟨by norm_num, le_rfl⟩]; norm_num

  have hm0_q1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      meridionalModelLoop t =
        BraidClosure.mkR3 (sqPerimParam 2 (9 / 4 + 62 * t)).1
          (sqPerimParam 2 (9 / 4 + 62 * t)).2 (1 / 2) := by
    intro t ht
    unfold meridionalModelLoop
    rw [if_pos ht.2]
  have hm0_q2 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
      meridionalModelLoop t = BraidClosure.mkR3 2 (-(1 / 4)) (3 / 4 - t) := by
    intro t ht
    unfold meridionalModelLoop
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [if_pos le_rfl]
      dsimp only
      rw [show (9 / 4 : ℝ) + 62 * (1 / 4) = 71 / 4 by ring, hSq2_714]
      norm_num
    · rw [if_neg (not_le.mpr hgt), if_pos ht.2]
  have hm0_q3 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4),
      meridionalModelLoop t =
        BraidClosure.mkR3 (sqPerimParam 2 (71 / 4 - 62 * (t - 1 / 2))).1
          (sqPerimParam 2 (71 / 4 - 62 * (t - 1 / 2))).2 (1 / 4) := by
    intro t ht
    unfold meridionalModelLoop
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [if_neg (by norm_num : ¬ ((1 / 2 : ℝ) ≤ 1 / 4)), if_pos le_rfl]
      rw [show (71 / 4 : ℝ) - 62 * (1 / 2 - 1 / 2) = 71 / 4 by ring, hSq2_714]
      norm_num
    · rw [if_neg (by linarith : ¬ (t ≤ 1 / 4)), if_neg (not_le.mpr hgt), if_pos ht.2]
  have hm0_q4 : ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1,
      meridionalModelLoop t = BraidClosure.mkR3 2 (1 / 4) (t - 1 / 2) := by
    intro t ht
    unfold meridionalModelLoop
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [if_neg (by norm_num : ¬ ((3 / 4 : ℝ) ≤ 1 / 4)),
        if_neg (by norm_num : ¬ ((3 / 4 : ℝ) ≤ 1 / 2)), if_pos le_rfl]
      dsimp only
      rw [show (71 / 4 : ℝ) - 62 * (3 / 4 - 1 / 2) = 9 / 4 by ring, hSq2_94]
      norm_num
    · rw [if_neg (by linarith : ¬ (t ≤ 1 / 4)), if_neg (by linarith : ¬ (t ≤ 1 / 2)),
        if_neg (not_le.mpr hgt)]

  have hCont_m0 : ContinuousOn meridionalModelLoop (Set.Icc (0 : ℝ) 1) := by
    have hc_aff1 : ContinuousOn (fun t : ℝ => sqPerimParam 2 (9 / 4 + 62 * t))
        (Set.Icc (0 : ℝ) (1 / 4)) :=
      hCont_sq2.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hc_aff3 : ContinuousOn (fun t : ℝ => sqPerimParam 2 (71 / 4 - 62 * (t - 1 / 2)))
        (Set.Icc (1 / 2 : ℝ) (3 / 4)) :=
      hCont_sq2.comp
        (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hc1 : ContinuousOn meridionalModelLoop (Set.Icc (0 : ℝ) (1 / 4)) :=
      (hContOn_mkR3 (continuous_fst.comp_continuousOn hc_aff1)
        (continuous_snd.comp_continuousOn hc_aff1) continuousOn_const).congr hm0_q1
    have hc2 : ContinuousOn meridionalModelLoop (Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
      (hCont_mkR3 continuous_const continuous_const
        (continuous_const.sub continuous_id)).continuousOn.congr hm0_q2
    have hc3 : ContinuousOn meridionalModelLoop (Set.Icc (1 / 2 : ℝ) (3 / 4)) :=
      (hContOn_mkR3 (continuous_fst.comp_continuousOn hc_aff3)
        (continuous_snd.comp_continuousOn hc_aff3) continuousOn_const).congr hm0_q3
    have hc4 : ContinuousOn meridionalModelLoop (Set.Icc (3 / 4 : ℝ) 1) :=
      (hCont_mkR3 continuous_const continuous_const
        (continuous_id.sub continuous_const)).continuousOn.congr hm0_q4
    have hc12 : ContinuousOn meridionalModelLoop (Set.Icc (0 : ℝ) (1 / 2)) := by
      rw [← hIcc_union (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
      exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
    have hc123 : ContinuousOn meridionalModelLoop (Set.Icc (0 : ℝ) (3 / 4)) := by
      rw [← hIcc_union (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
      exact hc12.union_of_isClosed hc3 isClosed_Icc isClosed_Icc
    rw [← hIcc_union (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)]
    exact hc123.union_of_isClosed hc4 isClosed_Icc isClosed_Icc

  have hPer_m0 : meridionalModelLoop 0 = meridionalModelLoop 1 := by
    rw [hm0_q1 0 ⟨le_rfl, by norm_num⟩, hm0_q4 1 ⟨by norm_num, le_rfl⟩,
      show (9 / 4 : ℝ) + 62 * 0 = 9 / 4 by ring, hSq2_94]
    norm_num

  have hm0_geom : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let u := meridionalModelLoop t
      max (|u 0|) (|u 1|) = 2 ∧
      (u 0 ≤ 0 ∨ 1 / 4 ≤ |u 1|) ∧
      1 / 4 ≤ u 2 ∧ u 2 ≤ 1 / 2 ∧
      plTorusDist u = u 2 := by
    intro t ht
    have hcore : max (|(meridionalModelLoop t) 0|) (|(meridionalModelLoop t) 1|) = 2 ∧
        ((meridionalModelLoop t) 0 ≤ 0 ∨ 1 / 4 ≤ |(meridionalModelLoop t) 1|) ∧
        1 / 4 ≤ (meridionalModelLoop t) 2 ∧ (meridionalModelLoop t) 2 ≤ 1 / 2 := by
      rcases le_total t (1 / 4) with h14 | h14
      · rw [hm0_q1 t ⟨ht.1, h14⟩, hmk0, hmk1, hmk2]
        obtain ⟨hm, hor⟩ := hSq2_props (9 / 4 + 62 * t) ⟨by linarith [ht.1], by linarith⟩
        exact ⟨hm, hor, by norm_num, by norm_num⟩
      · rcases le_total t (1 / 2) with h12 | h12
        · rw [hm0_q2 t ⟨h14, h12⟩, hmk0, hmk1, hmk2]
          refine ⟨by norm_num, Or.inr (by norm_num), by linarith, by linarith⟩
        · rcases le_total t (3 / 4) with h34 | h34
          · rw [hm0_q3 t ⟨h12, h34⟩, hmk0, hmk1, hmk2]
            obtain ⟨hm, hor⟩ := hSq2_props (71 / 4 - 62 * (t - 1 / 2))
              ⟨by linarith, by linarith⟩
            exact ⟨hm, hor, by norm_num, by norm_num⟩
          · rw [hm0_q4 t ⟨h34, ht.2⟩, hmk0, hmk1, hmk2]
            refine ⟨by norm_num, Or.inr (by norm_num), by linarith, by linarith [ht.2]⟩
    refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2, ?_⟩
    dsimp only [plTorusDist]
    rw [hcore.1, show |(2 : ℝ) - 2| = 0 by norm_num,
      abs_of_nonneg (by linarith [hcore.2.2.1]),
      max_eq_right (by linarith [hcore.2.2.1])]

  have hPlace_m0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t ≤ 1 / 4 → meridionalModelLoop t ∈ C_col ∩ plTorusBdry (1 / 2)) ∧
      (1 / 4 < t → t ≤ 1 / 2 → meridionalModelLoop t ∈ shellPieceAnnWide ∩ C_col) ∧
      (1 / 2 < t → t ≤ 3 / 4 → meridionalModelLoop t ∈ C_col ∩ plTorusBdry (1 / 4)) ∧
      (3 / 4 < t → meridionalModelLoop t ∈ shellPieceAnnWide ∩ C_col) := by
    intro t ht
    obtain ⟨hm, hor, hz_lo, hz_hi, hd_eq⟩ := hm0_geom t ht
    have hu_tube : meridionalModelLoop t ∈ shellPieceTube :=
      ⟨⟨by linarith, by linarith⟩, hor⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h14
      have hz : (meridionalModelLoop t) 2 = 1 / 2 := by
        rw [hm0_q1 t ⟨ht.1, h14⟩, hmk2]
      have hbdry : meridionalModelLoop t ∈ plTorusBdry (1 / 2) :=
        show plTorusDist (meridionalModelLoop t) = 1 / 2 by linarith
      exact ⟨Or.inl (Or.inl ⟨hu_tube, by linarith⟩), hbdry⟩
    · intro hgt hle
      have hq2 := hm0_q2 t ⟨le_of_lt hgt, hle⟩
      have hu_wide : meridionalModelLoop t ∈ shellPieceAnnWide := by
        refine ⟨hu_tube.1, ?_, ?_⟩
        · rw [hq2, hmk0]; norm_num
        · rw [hq2, hmk1]; norm_num
      refine ⟨hu_wide, ?_⟩
      rcases le_total r_out (plTorusDist (meridionalModelLoop t)) with hout | hout
      · exact Or.inl (Or.inl ⟨hu_tube, hout⟩)
      · rcases le_total (plTorusDist (meridionalModelLoop t)) r_in with hin | hin
        · exact Or.inl (Or.inr ⟨hu_tube, hin⟩)
        · exact Or.inr ⟨hu_wide, hu_tube, hin, hout⟩
    · intro hgt hle
      have hz : (meridionalModelLoop t) 2 = 1 / 4 := by
        rw [hm0_q3 t ⟨le_of_lt hgt, hle⟩, hmk2]
      have hbdry : meridionalModelLoop t ∈ plTorusBdry (1 / 4) :=
        show plTorusDist (meridionalModelLoop t) = 1 / 4 by linarith
      exact ⟨Or.inl (Or.inr ⟨hu_tube, by linarith⟩), hbdry⟩
    · intro hgt
      have hq4 := hm0_q4 t ⟨le_of_lt hgt, ht.2⟩
      have hu_wide : meridionalModelLoop t ∈ shellPieceAnnWide := by
        refine ⟨hu_tube.1, ?_, ?_⟩
        · rw [hq4, hmk0]; norm_num
        · rw [hq4, hmk1]; norm_num
      refine ⟨hu_wide, ?_⟩
      rcases le_total r_out (plTorusDist (meridionalModelLoop t)) with hout | hout
      · exact Or.inl (Or.inl ⟨hu_tube, hout⟩)
      · rcases le_total (plTorusDist (meridionalModelLoop t)) r_in with hin | hin
        · exact Or.inl (Or.inr ⟨hu_tube, hin⟩)
        · exact Or.inr ⟨hu_wide, hu_tube, hin, hout⟩

  have hm0_in_Ccol : ∀ t ∈ Set.Icc (0 : ℝ) 1, meridionalModelLoop t ∈ C_col := by
    intro t ht
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hPlace_m0 t ht
    by_cases h1 : t ≤ 1 / 4
    · exact (hp1 h1).1
    · by_cases h2 : t ≤ 1 / 2
      · exact (hp2 (not_le.mp h1) h2).2
      · by_cases h3 : t ≤ 3 / 4
        · exact (hp3 (not_le.mp h2) h3).1
        · exact (hp4 (not_le.mp h3)).2

  have hm0_ρrad : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ρ_rad (meridionalModelLoop t) =
        BraidClosure.mkR3 ((meridionalModelLoop t) 0) ((meridionalModelLoop t) 1)
          (r_star (meridionalModelLoop t)) := by
    intro t ht
    let u := meridionalModelLoop t
    obtain ⟨hm, _, hz_lo, _, hd_eq⟩ := hm0_geom t ht
    have hMs : M_safe u = 2 := by
      dsimp only [M_safe]; rw [hm]; norm_num
    have hcf : c_fn u = 1 := by
      dsimp only [c_fn]; rw [hMs]; norm_num
    have hds : d_safe u = u 2 := by
      dsimp only [d_safe]; rw [hd_eq]; exact max_eq_right (by linarith)
    have hu2_ne : u 2 ≠ 0 := by linarith
    have hlam_z : lam_fn u * u 2 = r_star u := by
      dsimp only [lam_fn]; rw [hds, div_mul_cancel₀ _ hu2_ne]
    apply hR3_ext
    · change c_fn u * u 0 = u 0; rw [hcf, one_mul]
    · change c_fn u * u 1 = u 1; rw [hcf, one_mul]
    · change lam_fn u * u 2 = r_star u; exact hlam_z

  have hTrace_q1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      (ρ_peel (meridionalModelLoop t)) 2 - z_mid = Δ_z := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have hz : (meridionalModelLoop t) 2 = 1 / 2 := by rw [hm0_q1 t ht, hmk2]
    obtain ⟨_, _, _, _, hd_eq⟩ := hm0_geom t ht01
    have hrs : r_star (meridionalModelLoop t) = r_out' := by
      dsimp only [r_star, d_safe]
      rw [hd_eq, hz, max_eq_right (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2),
        min_eq_left (le_of_lt hrout'_bounds.2), max_eq_right (le_of_lt hrin'_lt_rout')]
    have hw2 : (ρ_peel (meridionalModelLoop t)) 2 = r_out' := by
      dsimp only [ρ_peel]
      rw [hm0_ρrad t ht01]
      dsimp only [ρ_lat]
      rw [hmk2, hmk2, hrs]
    rw [hw2]
    dsimp only [z_mid, Δ_z]
    ring

  have hTrace_q2 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
      (ρ_peel (meridionalModelLoop t)) 1 = -(9 / 32) := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hq2 := hm0_q2 t ht
    dsimp only [ρ_peel]
    rw [hm0_ρrad t ht01]
    dsimp only [ρ_lat]
    rw [hmk1]
    have hv0 : (BraidClosure.mkR3 ((meridionalModelLoop t) 0) ((meridionalModelLoop t) 1)
        (r_star (meridionalModelLoop t))) 0 = 2 := by
      rw [hmk0, hq2, hmk0]
    have hv1 : (BraidClosure.mkR3 ((meridionalModelLoop t) 0) ((meridionalModelLoop t) 1)
        (r_star (meridionalModelLoop t))) 1 = -(1 / 4) := by
      rw [hmk1, hq2, hmk1]
    have hsl : s_lat (BraidClosure.mkR3 ((meridionalModelLoop t) 0) ((meridionalModelLoop t) 1)
        (r_star (meridionalModelLoop t))) = 9 / 32 := by
      dsimp only [s_lat]; rw [hv0]; norm_num
    rw [hsl, hv1]
    exact (hψ1_clamp (9 / 32) (-(1 / 4)) (by norm_num) (by norm_num) (by norm_num)).2.1
      (by norm_num)

  have hTrace_q3 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4),
      (ρ_peel (meridionalModelLoop t)) 2 - z_mid = -Δ_z := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hz : (meridionalModelLoop t) 2 = 1 / 4 := by rw [hm0_q3 t ht, hmk2]
    obtain ⟨_, _, _, _, hd_eq⟩ := hm0_geom t ht01
    have hrs : r_star (meridionalModelLoop t) = r_in' := by
      dsimp only [r_star, d_safe]
      rw [hd_eq, hz, max_eq_right (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4),
        min_eq_right (by linarith : (1 / 4 : ℝ) ≤ r_out'),
        max_eq_left (le_of_lt hrin'_bounds.1)]
    have hw2 : (ρ_peel (meridionalModelLoop t)) 2 = r_in' := by
      dsimp only [ρ_peel]
      rw [hm0_ρrad t ht01]
      dsimp only [ρ_lat]
      rw [hmk2, hmk2, hrs]
    rw [hw2]
    dsimp only [z_mid, Δ_z]
    ring

  have hTrace_q4 : ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1,
      (ρ_peel (meridionalModelLoop t)) 1 = 9 / 32 := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hq4 := hm0_q4 t ht
    dsimp only [ρ_peel]
    rw [hm0_ρrad t ht01]
    dsimp only [ρ_lat]
    rw [hmk1]
    have hv0 : (BraidClosure.mkR3 ((meridionalModelLoop t) 0) ((meridionalModelLoop t) 1)
        (r_star (meridionalModelLoop t))) 0 = 2 := by
      rw [hmk0, hq4, hmk0]
    have hv1 : (BraidClosure.mkR3 ((meridionalModelLoop t) 0) ((meridionalModelLoop t) 1)
        (r_star (meridionalModelLoop t))) 1 = 1 / 4 := by
      rw [hmk1, hq4, hmk1]
    have hsl : s_lat (BraidClosure.mkR3 ((meridionalModelLoop t) 0) ((meridionalModelLoop t) 1)
        (r_star (meridionalModelLoop t))) = 9 / 32 := by
      dsimp only [s_lat]; rw [hv0]; norm_num
    rw [hsl, hv1]
    exact (hψ1_clamp (9 / 32) (1 / 4) (by norm_num) (by norm_num) (by norm_num)).1
      (by norm_num)

  have hMaps_γm : Set.MapsTo (ρ_peel ∘ meridionalModelLoop) (Set.Icc (0 : ℝ) 1) S_strip := by
    intro t ht
    dsimp only [Function.comp_apply]
    let u := meridionalModelLoop t
    let w := ρ_peel u
    have hw_CT : w ∈ C_col ∩ T_core := hMaps_ρ (hm0_in_Ccol t ht)
    obtain ⟨hm, hor, _, _, _⟩ := hm0_geom t ht
    let v := BraidClosure.mkR3 (u 0) (u 1) (r_star u)
    have hv_eq : ρ_rad u = v := hm0_ρrad t ht
    have hw0 : w 0 = u 0 := by dsimp only [w, ρ_peel]; rw [hv_eq]; rfl
    have hw1 : w 1 = ψ1_aux (s_lat v) (u 1) := by
      dsimp only [w, ρ_peel]; rw [hv_eq]; rfl
    have hw2 : w 2 = r_star u := by dsimp only [w, ρ_peel]; rw [hv_eq]; rfl
    have hw_max : max (|w 0|) (|w 1|) = 2 := by
      rcases le_or_gt (s_lat v) (|u 1|) with hge | hlt
      · rw [hw0, hw1, hψ1_ge (s_lat v) (u 1) (hslat_bounds v).1 hge]
        exact hm
      · have hs_pos : 0 < s_lat v := lt_of_le_of_lt (abs_nonneg _) hlt
        have hu0_pos : 0 < u 0 := by
          by_contra hle
          push_neg at hle
          have hmin0 : min 1 (v 0) ≤ 0 := le_trans (min_le_right _ _) (by rw [hmk0]; exact hle)
          have hs0 : s_lat v = 0 := by
            dsimp only [s_lat]; rw [max_eq_left hmin0, mul_zero]
          linarith
        have hu1_ge : 1 / 4 ≤ |u 1| := by
          rcases hor with h0 | h1
          · linarith
          · exact h1
        have hu1_lt : |u 1| < 9 / 32 := lt_of_lt_of_le hlt (hslat_bounds v).2
        have hu0_eq : u 0 = 2 := by
          rcases le_max_iff.mp (le_of_eq hm.symm) with h0_ge | h1_ge
          · have h0_le : |u 0| ≤ 2 := le_trans (le_max_left _ _) (le_of_eq hm)
            have habs : |u 0| = 2 := le_antisymm h0_le h0_ge
            rwa [abs_of_pos hu0_pos] at habs
          · linarith
        have hw1_abs : |w 1| = s_lat v := by
          rw [hw1]
          exact (hψ1_clamp (s_lat v) (u 1) (hslat_bounds v).1 (le_of_lt hlt)
            (by linarith [(hslat_bounds v).2])).2.2
        rw [hw0, hu0_eq, hw1_abs, show |(2 : ℝ)| = 2 by norm_num]
        exact max_eq_left (by linarith [(hslat_bounds v).2])
    have hw_dist : plTorusDist w = w 2 := by
      dsimp only [plTorusDist]
      rw [hw_max, show |(2 : ℝ) - 2| = 0 by norm_num, hw2,
        abs_of_pos (by linarith [(hrstar_bounds u).1])]
      exact max_eq_right (by linarith [(hrstar_bounds u).1])
    have hw_pos2 : 0 < w 2 := by rw [hw2]; linarith [(hrstar_bounds u).1]
    refine ⟨⟨hw_CT.2, ?_⟩, ?_, hw_pos2⟩
    · rcases le_total t (1 / 4) with h14 | h14
      · right; left
        have hq := hTrace_q1 t ⟨ht.1, h14⟩
        rw [hw_dist]
        dsimp only [z_mid, Δ_z] at hq
        linarith
      · rcases le_total t (1 / 2) with h12 | h12
        · right; right
          have hq := hTrace_q2 t ⟨h14, h12⟩
          refine ⟨?_, ?_⟩
          · rw [hw0]; dsimp only [u]; rw [hm0_q2 t ⟨h14, h12⟩, hmk0]; norm_num
          · change |w 1| = 9 / 32
            rw [show w 1 = -(9 / 32) from hq]; norm_num
        · rcases le_total t (3 / 4) with h34 | h34
          · left
            have hq := hTrace_q3 t ⟨h12, h34⟩
            rw [hw_dist]
            dsimp only [z_mid, Δ_z] at hq
            linarith
          · right; right
            have hq := hTrace_q4 t ⟨h34, ht.2⟩
            refine ⟨?_, ?_⟩
            · rw [hw0]; dsimp only [u]; rw [hm0_q4 t ⟨h34, ht.2⟩, hmk0]; norm_num
            · change |w 1| = 9 / 32
              rw [show w 1 = 9 / 32 from hq]; norm_num
    · rw [hw_max]; norm_num

  
  have hPunc_obs : ∀ w : ℝ × ℝ → ℝ × ℝ,
      ContinuousOn w (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 < max (|(w (s, t)).1|) (|(w (s, t)).2|)) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, w (s, 0) = w (s, 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, w (1, t) = w (1, 0)) →
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), 0 < (w (0, t)).2) →
      (∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), (w (0, t)).1 < 0) →
      (∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), (w (0, t)).2 < 0) →
      (∀ t ∈ Set.Icc (3 / 4 : ℝ) 1, 0 < (w (0, t)).1) →
      False := by
    intro w hCont_w hPos_w hPer_w hConst_w hQ1 hQ2 hQ3 hQ4
    let q_0 : ℝ → ℝ × ℝ := fun t => sqPerimParam 1 (8 * t + 2)
    have hr1_not_le : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hFloor0_8 : ∀ {s : ℝ}, 0 ≤ s → s < 8 → Int.floor (s / (8 * (1 : ℝ))) = 0 := by
      intro s hs0 hs8
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨by linarith, by linarith⟩
    have hFloor1_8 : ∀ {s : ℝ}, 8 ≤ s → s < 16 → Int.floor (s / (8 * (1 : ℝ))) = 1 := by
      intro s hs8 hs16
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨by linarith, by linarith⟩

    have hq0_seg1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), q_0 t = (1 - 8 * t, 1) := by
      intro t ht
      have hfl : Int.floor ((8 * t + 2) / (8 * (1 : ℝ))) = 0 :=
        hFloor0_8 (by linarith [ht.1]) (by linarith [ht.2])
      dsimp only [q_0]
      unfold sqPerimParam
      rw [if_neg hr1_not_le]
      dsimp only
      rw [hfl, Int.cast_zero, mul_zero, sub_zero]
      split_ifs <;> (ext <;> dsimp only <;> linarith [ht.1, ht.2])

    have hq0_seg2 : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), q_0 t = (-1, 3 - 8 * t) := by
      intro t ht
      have hfl : Int.floor ((8 * t + 2) / (8 * (1 : ℝ))) = 0 :=
        hFloor0_8 (by linarith [ht.1]) (by linarith [ht.2])
      dsimp only [q_0]
      unfold sqPerimParam
      rw [if_neg hr1_not_le]
      dsimp only
      rw [hfl, Int.cast_zero, mul_zero, sub_zero]
      split_ifs <;> (ext <;> dsimp only <;> linarith [ht.1, ht.2])

    have hq0_seg3 : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4), q_0 t = (8 * t - 5, -1) := by
      intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have hfl : Int.floor ((8 * t + 2) / (8 * (1 : ℝ))) = 0 :=
          hFloor0_8 (by linarith [ht.1]) (by linarith)
        dsimp only [q_0]
        unfold sqPerimParam
        rw [if_neg hr1_not_le]
        dsimp only
        rw [hfl, Int.cast_zero, mul_zero, sub_zero]
        split_ifs <;> (ext <;> dsimp only <;> linarith [ht.1])
      · have hfl : Int.floor ((8 * (3 / 4 : ℝ) + 2) / (8 * (1 : ℝ))) = 1 :=
          hFloor1_8 (by norm_num) (by norm_num)
        dsimp only [q_0]
        unfold sqPerimParam
        rw [if_neg hr1_not_le]
        dsimp only
        rw [hfl, Int.cast_one]
        split_ifs <;> (ext <;> dsimp only <;> linarith)

    have hq0_seg4 : ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1, q_0 t = (1, 8 * t - 7) := by
      intro t ht
      have hfl : Int.floor ((8 * t + 2) / (8 * (1 : ℝ))) = 1 :=
        hFloor1_8 (by linarith [ht.1]) (by linarith [ht.2])
      dsimp only [q_0]
      unfold sqPerimParam
      rw [if_neg hr1_not_le]
      dsimp only
      rw [hfl, Int.cast_one]
      split_ifs <;> (ext <;> dsimp only <;> linarith [ht.1, ht.2])

    have hCont_q0 : ContinuousOn q_0 (Set.Icc (0 : ℝ) 1) := by
      have hc1 : ContinuousOn q_0 (Set.Icc (0 : ℝ) (1 / 4)) :=
        ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
          continuous_const).continuousOn.congr hq0_seg1
      have hc2 : ContinuousOn q_0 (Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
        (continuous_const.prodMk
          (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn.congr hq0_seg2
      have hc3 : ContinuousOn q_0 (Set.Icc (1 / 2 : ℝ) (3 / 4)) :=
        (((continuous_const.mul continuous_id).sub continuous_const).prodMk
          continuous_const).continuousOn.congr hq0_seg3
      have hc4 : ContinuousOn q_0 (Set.Icc (3 / 4 : ℝ) 1) :=
        (continuous_const.prodMk
          ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn.congr hq0_seg4
      have hc12 : ContinuousOn q_0 (Set.Icc (0 : ℝ) (1 / 2)) := by
        rw [← hIcc_union (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
        exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
      have hc123 : ContinuousOn q_0 (Set.Icc (0 : ℝ) (3 / 4)) := by
        rw [← hIcc_union (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
        exact hc12.union_of_isClosed hc3 isClosed_Icc isClosed_Icc
      rw [← hIcc_union (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)]
      exact hc123.union_of_isClosed hc4 isClosed_Icc isClosed_Icc

    have hq0_per : q_0 0 = q_0 1 := by
      rw [hq0_seg1 0 ⟨le_rfl, by norm_num⟩, hq0_seg4 1 ⟨by norm_num, le_rfl⟩]; norm_num

    have hq0_max : ∀ t ∈ Set.Icc (0 : ℝ) 1, max (|(q_0 t).1|) (|(q_0 t).2|) = 1 := by
      intro t ht
      rcases le_total t (1 / 4) with h14 | h14
      · rw [hq0_seg1 t ⟨ht.1, h14⟩]; dsimp only
        rw [abs_one]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith [ht.1]⟩)
      · rcases le_total t (1 / 2) with h12 | h12
        · rw [hq0_seg2 t ⟨h14, h12⟩]; dsimp only
          rw [abs_neg, abs_one]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        · rcases le_total t (3 / 4) with h34 | h34
          · rw [hq0_seg3 t ⟨h12, h34⟩]; dsimp only
            rw [abs_neg, abs_one]; exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
          · rw [hq0_seg4 t ⟨h34, ht.2⟩]; dsimp only
            rw [abs_one]; exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith [ht.2]⟩)

    
    haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    have hSq1_add8 : ∀ s : ℝ, sqPerimParam 1 (s + 8) = sqPerimParam 1 s := by
      intro s
      have hdiv : (s + 8) / (8 * (1 : ℝ)) = s / (8 * (1 : ℝ)) + 1 := by ring
      have hfl : Int.floor ((s + 8) / (8 * (1 : ℝ))) = Int.floor (s / (8 * (1 : ℝ))) + 1 := by
        rw [hdiv, Int.floor_add_one]
      have hu : (s + 8) - (8 * (1 : ℝ)) * (Int.floor ((s + 8) / (8 * (1 : ℝ))) : ℝ) =
          s - (8 * (1 : ℝ)) * (Int.floor (s / (8 * (1 : ℝ))) : ℝ) := by
        rw [hfl, Int.cast_add, Int.cast_one]
        ring
      unfold sqPerimParam
      simp only [hr1_not_le, ↓reduceIte, hu]

    have hSqCircle_q0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        sqCircleMap (QuotientAddGroup.mk (t + 1 / 4)) = q_0 t := by
      intro t ht
      by_cases hlt : t < 3 / 4
      · have ht_Ico : t + 1 / 4 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
        unfold sqCircleMap
        rw [AddCircle.liftIco_zero_coe_apply ht_Ico]
        dsimp only [q_0]
        rw [show 8 * (t + 1 / 4) = 8 * t + 2 by ring]
      · have ht'_Ico : t - 3 / 4 ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨by linarith, by linarith [ht.2]⟩
        have hmk_eq : (QuotientAddGroup.mk (t + 1 / 4) : AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk (t - 3 / 4) := by
          rw [show t + 1 / 4 = (t - 3 / 4) + 1 by ring]
          exact AddCircle.coe_add_period (1 : ℝ) (t - 3 / 4)
        rw [hmk_eq]
        unfold sqCircleMap
        rw [AddCircle.liftIco_zero_coe_apply ht'_Ico]
        dsimp only [q_0]
        rw [← hSq1_add8 (8 * (t - 3 / 4)), show 8 * (t - 3 / 4) + 8 = 8 * t + 2 by ring]

    have hSqCircle_zero : sqCircleMap 0 = (1, -1) := by
      have h0_eq : (0 : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (0 : ℝ) :=
        (QuotientAddGroup.mk_zero (AddSubgroup.zmultiples (1 : ℝ))).symm
      rw [h0_eq]
      unfold sqCircleMap
      rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, zero_lt_one⟩]
      rw [show (8 : ℝ) * 0 = 0 by ring]
      have hfl0 : Int.floor ((0 : ℝ) / (8 * (1 : ℝ))) = 0 :=
        hFloor0_8 le_rfl (by norm_num)
      unfold sqPerimParam
      rw [if_neg hr1_not_le]
      dsimp only
      rw [hfl0, Int.cast_zero, mul_zero, sub_zero]
      norm_num

    have hLon_q0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        modelLonProj (BraidClosure.mkR3 (2 * (q_0 t).1) (2 * (q_0 t).2) 0) =
          QuotientAddGroup.mk (t + 1 / 4) := by
      intro t ht
      let z_t : Torus2 := (QuotientAddGroup.mk (t + 1 / 4), 0)
      have hProj := congrArg Prod.fst
        (hProj_param (1 / 4) ⟨by norm_num, by norm_num⟩ z_t)
      change modelLonProj (modelTorusParam (1 / 4) z_t) = QuotientAddGroup.mk (t + 1 / 4) at hProj
      let u_a : R3 := modelTorusParam (1 / 4) z_t
      let u_b : R3 := BraidClosure.mkR3 (2 * (q_0 t).1) (2 * (q_0 t).2) 0
      have hua0 : u_a 0 = (9 / 4 : ℝ) * (q_0 t).1 := by
        dsimp only [u_a, modelTorusParam, z_t]
        rw [hmk0, hSqCircle_zero, hSqCircle_q0 t ht]
        dsimp only
        ring
      have hua1 : u_a 1 = (9 / 4 : ℝ) * (q_0 t).2 := by
        dsimp only [u_a, modelTorusParam, z_t]
        rw [hmk1, hSqCircle_zero, hSqCircle_q0 t ht]
        dsimp only
        ring
      have hMa : max (|u_a 0|) (|u_a 1|) = 9 / 4 := by
        rw [hua0, hua1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4),
          ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 9 / 4), hq0_max t ht, mul_one]
      have hMb : max (|u_b 0|) (|u_b 1|) = 2 := by
        dsimp only [u_b]
        rw [hmk0, hmk1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hq0_max t ht, mul_one]
      have hEq_lon : modelLonProj u_b = modelLonProj u_a := by
        unfold modelLonProj
        dsimp only
        rw [hMb, hMa, hua0, hua1]
        dsimp only [u_b]
        rw [hmk0, hmk1]
        congr 1
        ext <;> dsimp only <;> ring
      exact hEq_lon.trans hProj

    
    let W : ℝ × ℝ → ℝ × ℝ := fun p =>
      if p.1 ≤ 1 / 2 then
        ((1 - 2 * p.1) * (q_0 p.2).1 + (2 * p.1) * (w (0, p.2)).1,
         (1 - 2 * p.1) * (q_0 p.2).2 + (2 * p.1) * (w (0, p.2)).2)
      else
        w (2 * p.1 - 1, p.2)

    let D₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let D₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hD_union : D₁ ∪ D₂ = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext p
      simp only [D₁, D₂, Set.mem_union, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨h1, by linarith⟩, h3⟩
        · exact ⟨⟨by linarith, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases le_total p.1 (1 / 2) with hle | hge
        · exact Or.inl ⟨⟨h1, hle⟩, h3⟩
        · exact Or.inr ⟨⟨hge, h2⟩, h3⟩

    have hCont_W : ContinuousOn W (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hc_q0p : ContinuousOn (fun p : ℝ × ℝ => q_0 p.2) D₁ :=
        hCont_q0.comp continuous_snd.continuousOn (fun _ hp => hp.2)
      have hc_w0p : ContinuousOn (fun p : ℝ × ℝ => w (0, p.2)) D₁ :=
        hCont_w.comp (continuous_const.prodMk continuous_snd).continuousOn
          (fun _ hp => ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩)
      have hc_lin1 : ContinuousOn (fun p : ℝ × ℝ => 1 - 2 * p.1) D₁ :=
        (continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn
      have hc_lin2 : ContinuousOn (fun p : ℝ × ℝ => 2 * p.1) D₁ :=
        (continuous_const.mul continuous_fst).continuousOn
      have hc_f1 : ContinuousOn
          (fun p : ℝ × ℝ => (1 - 2 * p.1) * (q_0 p.2).1 + (2 * p.1) * (w (0, p.2)).1) D₁ :=
        (hc_lin1.mul (continuous_fst.comp_continuousOn hc_q0p)).add
          (hc_lin2.mul (continuous_fst.comp_continuousOn hc_w0p))
      have hc_f2 : ContinuousOn
          (fun p : ℝ × ℝ => (1 - 2 * p.1) * (q_0 p.2).2 + (2 * p.1) * (w (0, p.2)).2) D₁ :=
        (hc_lin1.mul (continuous_snd.comp_continuousOn hc_q0p)).add
          (hc_lin2.mul (continuous_snd.comp_continuousOn hc_w0p))
      have hc_D1 : ContinuousOn W D₁ := by
        refine (hc_f1.prodMk hc_f2).congr ?_
        intro p hp
        dsimp only [W]
        rw [if_pos hp.1.2]
      have hc_affD2 : Continuous (fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) :=
        ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
      have hc_D2 : ContinuousOn W D₂ := by
        refine (hCont_w.comp hc_affD2.continuousOn
          (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)).congr ?_
        intro p hp
        dsimp only [W, Function.comp_apply]
        rcases eq_or_lt_of_le hp.1.1 with hEq | hgt
        · rw [if_pos (le_of_eq hEq.symm), ← hEq, show (2 : ℝ) * (1 / 2) - 1 = 0 by ring]
          ext <;> dsimp only <;> ring
        · rw [if_neg (not_le.mpr hgt)]
      rw [← hD_union]
      exact hc_D1.union_of_isClosed hc_D2
        (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)

    let b_W : ℝ × ℝ → ℝ := fun p => max (|(W p).1|) (|(W p).2|)
    have hCont_bW : ContinuousOn b_W (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((continuous_abs.comp continuous_fst).max
        (continuous_abs.comp continuous_snd)).comp_continuousOn hCont_W

    have hConvPos : ∀ {τ a b : ℝ}, 0 ≤ τ → τ ≤ 1 → 0 < a → 0 < b →
        0 < (1 - τ) * a + τ * b := by
      intro τ a b hτ0 hτ1 ha hb
      rcases eq_or_lt_of_le hτ0 with rfl | hpos
      · linarith
      · have h1 : 0 ≤ (1 - τ) * a := mul_nonneg (by linarith) (le_of_lt ha)
        have h2 : 0 < τ * b := mul_pos hpos hb
        linarith
    have hConvNeg : ∀ {τ a b : ℝ}, 0 ≤ τ → τ ≤ 1 → a < 0 → b < 0 →
        (1 - τ) * a + τ * b < 0 := by
      intro τ a b hτ0 hτ1 ha hb
      have h := hConvPos hτ0 hτ1 (neg_pos.mpr ha) (neg_pos.mpr hb)
      linarith

    have hbW_pos : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, 0 < b_W p := by
      rintro ⟨σ, t⟩ ⟨hσ, ht⟩
      dsimp only [b_W, W]
      by_cases hle : σ ≤ 1 / 2
      · rw [if_pos hle]
        dsimp only
        have hτ0 : 0 ≤ 2 * σ := by linarith [hσ.1]
        have hτ1 : 2 * σ ≤ 1 := by linarith
        rcases le_total t (1 / 4) with h14 | h14
        · have hq : (q_0 t).2 = 1 := by rw [hq0_seg1 t ⟨ht.1, h14⟩]
          have hw2 : 0 < (w (0, t)).2 := hQ1 t ⟨ht.1, h14⟩
          have hpos2 : 0 < (1 - 2 * σ) * (q_0 t).2 + 2 * σ * (w (0, t)).2 := by
            rw [hq]; exact hConvPos hτ0 hτ1 zero_lt_one hw2
          exact lt_of_lt_of_le hpos2 (le_trans (le_abs_self _) (le_max_right _ _))
        · rcases le_total t (1 / 2) with h12 | h12
          · have hq : (q_0 t).1 = -1 := by rw [hq0_seg2 t ⟨h14, h12⟩]
            have hw1 : (w (0, t)).1 < 0 := hQ2 t ⟨h14, h12⟩
            have hneg1 : (1 - 2 * σ) * (q_0 t).1 + 2 * σ * (w (0, t)).1 < 0 := by
              rw [hq]; exact hConvNeg hτ0 hτ1 (by norm_num) hw1
            exact lt_of_lt_of_le (neg_pos.mpr hneg1) (le_trans (neg_le_abs _) (le_max_left _ _))
          · rcases le_total t (3 / 4) with h34 | h34
            · have hq : (q_0 t).2 = -1 := by rw [hq0_seg3 t ⟨h12, h34⟩]
              have hw2 : (w (0, t)).2 < 0 := hQ3 t ⟨h12, h34⟩
              have hneg2 : (1 - 2 * σ) * (q_0 t).2 + 2 * σ * (w (0, t)).2 < 0 := by
                rw [hq]; exact hConvNeg hτ0 hτ1 (by norm_num) hw2
              exact lt_of_lt_of_le (neg_pos.mpr hneg2)
                (le_trans (neg_le_abs _) (le_max_right _ _))
            · have hq : (q_0 t).1 = 1 := by rw [hq0_seg4 t ⟨h34, ht.2⟩]
              have hw1 : 0 < (w (0, t)).1 := hQ4 t ⟨h34, ht.2⟩
              have hpos1 : 0 < (1 - 2 * σ) * (q_0 t).1 + 2 * σ * (w (0, t)).1 := by
                rw [hq]; exact hConvPos hτ0 hτ1 zero_lt_one hw1
              exact lt_of_lt_of_le hpos1 (le_trans (le_abs_self _) (le_max_left _ _))
      · rw [if_neg hle]
        exact hPos_w (2 * σ - 1) ⟨by linarith, by linarith [hσ.2]⟩ t ht

    let Φ_sq : ℝ × ℝ → R3 := fun p =>
      BraidClosure.mkR3 (2 * (W p).1 / b_W p) (2 * (W p).2 / b_W p) 0
    have hCont_Φsq : ContinuousOn Φ_sq (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      refine hContOn_mkR3 ?_ ?_ continuousOn_const
      · exact ((continuousOn_const.mul (continuous_fst.comp_continuousOn hCont_W)).div
          hCont_bW (fun p hp => ne_of_gt (hbW_pos p hp)))
      · exact ((continuousOn_const.mul (continuous_snd.comp_continuousOn hCont_W)).div
          hCont_bW (fun p hp => ne_of_gt (hbW_pos p hp)))

    have hMaps_Φsq : Set.MapsTo Φ_sq (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
        (plSolidTorus (1 / 2)) := by
      intro p hp
      have hb_pos : 0 < b_W p := hbW_pos p hp
      have hb_ne : b_W p ≠ 0 := ne_of_gt hb_pos
      have hc_pos : 0 < 2 / b_W p := div_pos (by norm_num) hb_pos
      have hmax2 : max (|(Φ_sq p) 0|) (|(Φ_sq p) 1|) = 2 := by
        dsimp only [Φ_sq]
        rw [hmk0, hmk1,
          show 2 * (W p).1 / b_W p = (2 / b_W p) * (W p).1 by ring,
          show 2 * (W p).2 / b_W p = (2 / b_W p) * (W p).2 by ring,
          abs_mul, abs_mul, abs_of_pos hc_pos,
          ← mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
        exact div_mul_cancel₀ 2 hb_ne
      change max (|max (|(Φ_sq p) 0|) (|(Φ_sq p) 1|) - 2|) (|(Φ_sq p) 2|) ≤ 1 / 2
      rw [hmax2, show (Φ_sq p) 2 = 0 from rfl]
      norm_num

    let g : ℝ × ℝ → AddCircle (1 : ℝ) := fun p => modelLonProj (Φ_sq p)
    have hCont_g : ContinuousOn g (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hCont_lon.comp hCont_Φsq hMaps_Φsq

    have hW_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, W (s, 0) = W (s, 1) := by
      intro s hs
      dsimp only [W]
      by_cases hle : s ≤ 1 / 2
      · rw [if_pos hle, if_pos hle, hq0_per, hPer_w 0 ⟨le_rfl, zero_le_one⟩]
      · rw [if_neg hle, if_neg hle, hPer_w (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩]

    have hPer_g : ∀ s ∈ Set.Icc (0 : ℝ) 1, g (s, 0) = g (s, 1) := by
      intro s hs
      dsimp only [g, Φ_sq, b_W]
      rw [hW_per s hs]

    have hConst_g : ∀ t ∈ Set.Icc (0 : ℝ) 1, g (1, t) = g (1, 0) := by
      intro t ht
      have hW1 : W (1, t) = W (1, 0) := by
        dsimp only [W]
        rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2)),
          if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2)),
          show (2 : ℝ) * 1 - 1 = 1 by ring, hConst_w t ht]
      dsimp only [g, Φ_sq, b_W]
      rw [hW1]

    have hInit_g : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g (0, t) = QuotientAddGroup.mk (t + 1 / 4) := by
      intro t ht
      have hW0 : W (0, t) = q_0 t := by
        dsimp only [W]
        rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ext <;> dsimp only <;> ring
      have hb0 : b_W (0, t) = 1 := by
        dsimp only [b_W]; rw [hW0]; exact hq0_max t ht
      have hΦ0 : Φ_sq (0, t) = BraidClosure.mkR3 (2 * (q_0 t).1) (2 * (q_0 t).2) 0 := by
        dsimp only [Φ_sq]; rw [hW0, hb0, div_one, div_one]
      dsimp only [g]
      rw [hΦ0]
      exact hLon_q0 t ht

    
    let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
    have cov : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
    let toR2 : ↥unitInterval × ↥unitInterval → ℝ × ℝ := fun p => ((p.1 : ℝ), (p.2 : ℝ))
    have hCont_toR2 : Continuous toR2 := continuous_subtype_val.prodMap continuous_subtype_val
    let H_map : C(↥unitInterval × ↥unitInterval, AddCircle (1 : ℝ)) :=
      ⟨fun p => g (toR2 p), hCont_g.comp_continuous hCont_toR2 (fun p => ⟨p.1.2, p.2.2⟩)⟩
    let f0_map : C(↥unitInterval, ℝ) :=
      ⟨fun t => (t : ℝ) + 1 / 4, continuous_subtype_val.add continuous_const⟩
    have hH0 : ∀ x : ↥unitInterval, H_map (0, x) = q1 (f0_map x) := by
      intro x
      change g (((0 : ↥unitInterval) : ℝ), (x : ℝ)) = QuotientAddGroup.mk ((x : ℝ) + 1 / 4)
      rw [Set.Icc.coe_zero]
      exact hInit_g (x : ℝ) x.2
    let G_lift := cov.liftHomotopy H_map f0_map hH0
    have hLifts : q1 ∘ G_lift = H_map := cov.liftHomotopy_lifts H_map f0_map hH0
    have hZero : ∀ x : ↥unitInterval, G_lift (0, x) = f0_map x :=
      cov.liftHomotopy_zero H_map f0_map hH0
    have hLifts_pt : ∀ p : ↥unitInterval × ↥unitInterval, q1 (G_lift p) = H_map p :=
      fun p => congrFun hLifts p

    let δ : ↥unitInterval → ℝ := fun σ => G_lift (σ, 1) - G_lift (σ, 0)
    have hCont_δ : Continuous δ :=
      (G_lift.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (G_lift.continuous.comp (continuous_id.prodMk continuous_const))
    have hComp_δ : ∀ x y : ↥unitInterval, (q1 ∘ δ) x = (q1 ∘ δ) y := by
      intro x y
      have hZero_δ : ∀ z : ↥unitInterval, q1 (δ z) = 0 := by
        intro z
        dsimp only [δ, q1]
        rw [QuotientAddGroup.mk_sub]
        change q1 (G_lift (z, 1)) - q1 (G_lift (z, 0)) = 0
        rw [hLifts_pt (z, 1), hLifts_pt (z, 0)]
        change g ((z : ℝ), ((1 : ↥unitInterval) : ℝ)) -
          g ((z : ℝ), ((0 : ↥unitInterval) : ℝ)) = 0
        rw [Set.Icc.coe_one, Set.Icc.coe_zero, hPer_g (z : ℝ) z.2, sub_self]
      dsimp only [Function.comp_apply]
      rw [hZero_δ x, hZero_δ y]
    have hConst_δ : ∀ σ₁ σ₂ : ↥unitInterval, δ σ₁ = δ σ₂ :=
      cov.const_of_comp hCont_δ hComp_δ

    let μ : ↥unitInterval → ℝ := fun t => G_lift (1, t) - G_lift (1, 0)
    have hCont_μ : Continuous μ :=
      (G_lift.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const
    have hComp_μ : ∀ x y : ↥unitInterval, (q1 ∘ μ) x = (q1 ∘ μ) y := by
      intro x y
      have hZero_μ : ∀ z : ↥unitInterval, q1 (μ z) = 0 := by
        intro z
        dsimp only [μ, q1]
        rw [QuotientAddGroup.mk_sub]
        change q1 (G_lift (1, z)) - q1 (G_lift (1, 0)) = 0
        rw [hLifts_pt (1, z), hLifts_pt (1, 0)]
        change g (((1 : ↥unitInterval) : ℝ), (z : ℝ)) -
          g (((1 : ↥unitInterval) : ℝ), ((0 : ↥unitInterval) : ℝ)) = 0
        rw [Set.Icc.coe_one, Set.Icc.coe_zero, hConst_g (z : ℝ) z.2, sub_self]
      dsimp only [Function.comp_apply]
      rw [hZero_μ x, hZero_μ y]
    have hConst_μ : ∀ t₁ t₂ : ↥unitInterval, μ t₁ = μ t₂ :=
      cov.const_of_comp hCont_μ hComp_μ

    have hδ1_eq_δ0 : δ 1 = δ 0 := hConst_δ 1 0
    have hμ1_eq_μ0 : μ 1 = μ 0 := hConst_μ 1 0
    have hμ0 : μ 0 = 0 := by dsimp only [μ]; ring
    have hδ1 : δ 1 = 0 := by
      change μ 1 = 0
      rw [hμ1_eq_μ0, hμ0]
    have hδ0 : δ 0 = 1 := by
      dsimp only [δ]
      rw [hZero 1, hZero 0]
      change (((1 : ↥unitInterval) : ℝ) + 1 / 4) - (((0 : ↥unitInterval) : ℝ) + 1 / 4) = 1
      rw [Set.Icc.coe_one, Set.Icc.coe_zero]
      norm_num
    linarith

  
  let X_col : Set R3 := β_tube '' C_col
  have hMcore_sub : M_core ⊆ W_tube := by
    rw [hMcore_eq]; exact Set.sdiff_subset
  have hCover_Wtube : X_col ∪ M_core = W_tube := by
    refine Set.Subset.antisymm (Set.union_subset hImg_βtube hMcore_sub) ?_
    intro y hy
    by_cases hdiff : y ∈ β_tube '' (shellPieceTube \ T_core)
    · exact Or.inl (Set.image_mono hSub_diff hdiff)
    · rw [hMcore_eq]; exact Or.inr ⟨hy, hdiff⟩

  have hβ_in_Mcore : ∀ u ∈ C_col, β_tube u ∈ M_core ↔ u ∈ T_core := by
    intro u hu
    have hu_tube : u ∈ shellPieceTube := hCcol_sub_tube hu
    have hy_W : β_tube u ∈ W_tube := hImg_βtube (Set.mem_image_of_mem β_tube hu)
    rw [hMcore_eq]
    constructor
    · intro hy_M
      by_contra hnot
      exact hy_M.2 (Set.mem_image_of_mem β_tube ⟨hu_tube, hnot⟩)
    · intro hu_core
      refine ⟨hy_W, ?_⟩
      rintro ⟨u', hu'_diff, hEq⟩
      have hu'_col : u' ∈ C_col := hSub_diff hu'_diff
      have hu'_eq : u' = u := by
        calc u' = β_tube_inv (β_tube u') := (hPL_βtube.2.2.2.2.1 u' hu'_col).symm
          _ = β_tube_inv (β_tube u) := congrArg β_tube_inv hEq
          _ = u := hPL_βtube.2.2.2.2.1 u hu
      exact hu'_diff.2 (hu'_eq ▸ hu_core)

  let R_core : R3 → R3 := fun y =>
    if y ∈ X_col then β_tube (ρ_peel (β_tube_inv y)) else y

  have hEq_R_Xcol : Set.EqOn R_core (fun y => β_tube (ρ_peel (β_tube_inv y))) X_col :=
    fun _ hy => if_pos hy

  have hEq_R_Mcore : Set.EqOn R_core id M_core := by
    intro y hy
    dsimp only [R_core, id]
    by_cases hy_col : y ∈ X_col
    · rw [if_pos hy_col]
      have hu_col : β_tube_inv y ∈ C_col := hPL_βtube.2.2.2.1 hy_col
      have hβu : β_tube (β_tube_inv y) = y := hPL_βtube.2.2.2.2.2 y hy_col
      have hu_core : β_tube_inv y ∈ T_core :=
        (hβ_in_Mcore (β_tube_inv y) hu_col).mp (hβu.symm ▸ hy)
      rw [hFix_ρ (β_tube_inv y) ⟨hu_col, hu_core⟩, hβu]
    · exact if_neg hy_col

  have hClosed_Xcol : IsClosed X_col :=
    (hComp_Ccol.image_of_continuousOn hPL_βtube.1.1).isClosed
  have hClosed_Mcore : IsClosed M_core := hComp_Mcore.isClosed

  have hCont_R_Xcol : ContinuousOn R_core X_col := by
    have hc_ρinv : ContinuousOn (fun y => ρ_peel (β_tube_inv y)) X_col :=
      hCont_ρ.comp_continuousOn hPL_βtube.2.1.1
    have hmaps_ρinv : Set.MapsTo (fun y => ρ_peel (β_tube_inv y)) X_col C_col :=
      fun _ hy => (hMaps_ρ (hPL_βtube.2.2.2.1 hy)).1
    exact (hPL_βtube.1.1.comp hc_ρinv hmaps_ρinv).congr hEq_R_Xcol

  have hCont_Rcore : ContinuousOn R_core W_tube := by
    rw [← hCover_Wtube]
    exact hCont_R_Xcol.union_of_isClosed (continuousOn_id.congr hEq_R_Mcore)
      hClosed_Xcol hClosed_Mcore

  have hMaps_Rcore : Set.MapsTo R_core W_tube M_core := by
    intro y hy
    rw [← hCover_Wtube] at hy
    rcases hy with hy_col | hy_core
    · rw [hEq_R_Xcol hy_col]
      have hu' : ρ_peel (β_tube_inv y) ∈ C_col ∩ T_core :=
        hMaps_ρ (hPL_βtube.2.2.2.1 hy_col)
      exact (hβ_in_Mcore _ hu'.1).mpr hu'.2
    · rw [hEq_R_Mcore hy_core]
      exact hy_core

  have hOpen_Ustrip : IsOpen U_strip :=
    (isOpen_lt hCont_rad continuous_const).inter
      (isOpen_lt continuous_const (hCont_coord 2))
  have hComp_Brel : IsCompact B_rel :=
    IsCompact.of_isClosed_subset hComp_Ccol hClosed_Brel hBrel_sub
  let K_bad : Set R3 := β_tube '' (B_rel \ U_strip)
  have hComp_Kbad : IsCompact K_bad :=
    (hComp_Brel.diff hOpen_Ustrip).image_of_continuousOn
      (hPL_βtube.1.1.mono (Set.Subset.trans Set.sdiff_subset hBrel_sub))
  let O_B_core : Set R3 := K_badᶜ
  have hOpen_OBcore : IsOpen O_B_core := isOpen_compl_iff.mpr hComp_Kbad.isClosed

  have hOB_inter_eq : O_B_core ∩ (M_core \ interior M_core) = β_tube '' S_strip := by
    rw [hFr_Mcore]
    ext y
    constructor
    · rintro ⟨hy_not_bad, u, hu_Brel, rfl⟩
      have hu_U : u ∈ U_strip := by
        by_contra hnot
        exact hy_not_bad (Set.mem_image_of_mem β_tube ⟨hu_Brel, hnot⟩)
      exact Set.mem_image_of_mem β_tube ⟨hu_Brel, hu_U.1, hu_U.2⟩
    · rintro ⟨u, ⟨hu_Brel, hrad, hz⟩, rfl⟩
      refine ⟨?_, Set.mem_image_of_mem β_tube hu_Brel⟩
      rintro ⟨u', ⟨hu'_Brel, hu'_notU⟩, hEq⟩
      have hu'_eq : u' = u := by
        calc u' = β_tube_inv (β_tube u') := (hPL_βtube.2.2.2.2.1 u' (hBrel_sub hu'_Brel)).symm
          _ = β_tube_inv (β_tube u) := congrArg β_tube_inv hEq
          _ = u := hPL_βtube.2.2.2.2.1 u (hBrel_sub hu_Brel)
      exact hu'_notU (hu'_eq ▸ ⟨hrad, hz⟩)

  have hStrip_eq_cyl : O_B_core ∩ (M_core \ interior M_core) =
      (fun z : R3 => β_tube (Θ_disk (BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2)))) ''
        cylStrip116 := by
    rw [hOB_inter_eq]
    change β_tube ''
        {u : R3 | u ∈ tubeModelCoreRelBdry ((1 / 4 + r_in) / 2) ((r_out + 1 / 2) / 2) ∧
          |max (|u 0|) (|u 1|) - 2| < 1 / 16 ∧ 0 < u 2} = _
    rw [hStrip_model, Set.image_image]

  have hMerLoop_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      meridionalLoop2 b_out b_in G_ann t = β_tube (meridionalModelLoop t) := by
    intro t ht
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hPlace_m0 t ht
    unfold meridionalLoop2
    split_ifs with h1 h2 h3
    · exact (hβ_out _ (hp1 h1)).symm
    · exact (hβ_ann _ (hp2 (not_le.mp h1) h2)).symm
    · exact (hβ_in _ (hp3 (not_le.mp h2) h3)).symm
    · exact (hβ_ann _ (hp4 (not_le.mp h3))).symm

  have hRetLoop_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (R_core ∘ meridionalLoop2 b_out b_in G_ann) t =
        β_tube (ρ_peel (meridionalModelLoop t)) := by
    intro t ht
    dsimp only [Function.comp_apply]
    rw [hMerLoop_eq t ht]
    have hu_col : meridionalModelLoop t ∈ C_col := hm0_in_Ccol t ht
    have hy_col : β_tube (meridionalModelLoop t) ∈ X_col :=
      Set.mem_image_of_mem β_tube hu_col
    rw [hEq_R_Xcol hy_col]
    dsimp only
    rw [hPL_βtube.2.2.2.2.1 _ hu_col]

  have hCont_γcore : ContinuousOn (R_core ∘ meridionalLoop2 b_out b_in G_ann)
      (Set.Icc (0 : ℝ) 1) := by
    have hc_ρm : ContinuousOn (fun t => ρ_peel (meridionalModelLoop t)) (Set.Icc (0 : ℝ) 1) :=
      hCont_ρ.comp_continuousOn hCont_m0
    have hmaps_ρm : Set.MapsTo (fun t => ρ_peel (meridionalModelLoop t))
        (Set.Icc (0 : ℝ) 1) C_col :=
      fun t ht => hBrel_sub (hMaps_γm ht).1
    exact (hPL_βtube.1.1.comp hc_ρm hmaps_ρm).congr hRetLoop_eq

  have hPer_γcore : (R_core ∘ meridionalLoop2 b_out b_in G_ann) 0 =
      (R_core ∘ meridionalLoop2 b_out b_in G_ann) 1 := by
    rw [hRetLoop_eq 0 ⟨le_rfl, zero_le_one⟩, hRetLoop_eq 1 ⟨zero_le_one, le_rfl⟩, hPer_m0]

  have hMaps_γcore : Set.MapsTo (R_core ∘ meridionalLoop2 b_out b_in G_ann)
      (Set.Icc (0 : ℝ) 1) (O_B_core ∩ (M_core \ interior M_core)) := by
    intro t ht
    rw [hRetLoop_eq t ht, hOB_inter_eq]
    exact Set.mem_image_of_mem β_tube (hMaps_γm ht)

  have hNotNull_γcore : ¬ IsNullhomotopicLoopIn (O_B_core ∩ (M_core \ interior M_core))
      (R_core ∘ meridionalLoop2 b_out b_in G_ann) := by
    rintro ⟨H, hCont_H, hMaps_H, hEnd_H, hPer_H⟩
    have hH_strip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        H (s, t) ∈ X_col ∧ β_tube_inv (H (s, t)) ∈ S_strip := by
      intro s hs t ht
      have hmem : H (s, t) ∈ β_tube '' S_strip := by
        rw [← hOB_inter_eq]; exact hMaps_H s hs t ht
      rcases hmem with ⟨u, hu_strip, hEq⟩
      have hu_col : u ∈ C_col := hBrel_sub hu_strip.1
      refine ⟨hEq ▸ Set.mem_image_of_mem β_tube hu_col, ?_⟩
      rw [← hEq, hPL_βtube.2.2.2.2.1 u hu_col]
      exact hu_strip
    let U_mod : ℝ × ℝ → R3 := fun p => β_tube_inv (H p)
    have hCont_U : ContinuousOn U_mod (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hPL_βtube.2.1.1.comp hCont_H (fun p hp => (hH_strip p.1 hp.1 p.2 hp.2).1)
    have hU0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, U_mod (0, t) = ρ_peel (meridionalModelLoop t) := by
      intro t ht
      dsimp only [U_mod]
      rw [(hEnd_H t ht).1, hRetLoop_eq t ht]
      exact hPL_βtube.2.2.2.2.1 _ (hBrel_sub (hMaps_γm ht).1)
    let w_2d : ℝ × ℝ → ℝ × ℝ := fun p => ((U_mod p) 1, (U_mod p) 2 - z_mid)
    have hCont_w2d : ContinuousOn w_2d (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((hCont_coord 1).prodMk ((hCont_coord 2).sub continuous_const)).comp_continuousOn hCont_U
    refine hPunc_obs w_2d hCont_w2d ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s hs t ht
      exact lt_of_lt_of_le hΔz_pos (hStrip_lb (U_mod (s, t)) (hH_strip s hs t ht).2)
    · intro s hs
      dsimp only [w_2d, U_mod]
      rw [hPer_H s hs]
    · intro t ht
      dsimp only [w_2d, U_mod]
      rw [(hEnd_H t ht).2, (hEnd_H 0 ⟨le_rfl, zero_le_one⟩).2]
    · intro t ht
      dsimp only [w_2d]
      rw [hU0 t ⟨ht.1, by linarith [ht.2]⟩, hTrace_q1 t ht]
      exact hΔz_pos
    · intro t ht
      dsimp only [w_2d]
      rw [hU0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hTrace_q2 t ht]
      norm_num
    · intro t ht
      dsimp only [w_2d]
      rw [hU0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hTrace_q3 t ht]
      linarith
    · intro t ht
      dsimp only [w_2d]
      rw [hU0 t ⟨by linarith [ht.1], ht.2⟩, hTrace_q4 t ht]
      norm_num

  exact ⟨R_core, O_B_core, hCont_Rcore, hMaps_Rcore, hOpen_OBcore,
    hCont_γcore, hPer_γcore, hMaps_γcore, hNotNull_γcore, hStrip_eq_cyl⟩


theorem post_disk_cut_ball_partition_and_frontier (hPAOpen : PAOpenAndSubPartitionProp)
    (hStaticPoly : StaticDiskCutPolyProp)
    (V_out O_in N_in O_sub : Set R3)
    (b_out b_in : R3 → R3)
    (σ_ori : ℝ)
    (β_out β_in G_ann : R3 → R3)
    (cells_tube : List PolyCell3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hSub_Nin : N_in ⊆ O_in)
    (hPA_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hInj_out : Set.InjOn b_out (plTorusShell (1 / 2) (3 / 4)))
    (hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2))
    (hDisj_out : Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))))
    (hPA_in : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b_in)
    (hInj_in : Set.InjOn b_in (plSolidTorus (1 / 4)))
    (hImg_in : b_in '' plSolidTorus (1 / 4) = N_in)
    (hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4))
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hEq_βout : ∀ u ∈ plTorusBdry (1 / 2), β_out u = b_out u)
    (hProp_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hAvoid_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∉ N_in)
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hEq_βin : ∀ v ∈ plTorusBdry (1 / 4), β_in v = b_in v)
    (hProp_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ N_in \ O_sub ↔ v ∈ plTorusBdry (1 / 4))
    (hInOin_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ O_in)
    (hPA_ann : IsPiecewiseAffineMapOn shellPieceAnn G_ann)
    (hOri_ann : HasOrientedPAOn σ_ori shellPieceAnnWide G_ann)
    (hInj_ann_wide : Set.InjOn G_ann shellPieceAnnWide)
    (hImg_ann_wide : G_ann '' shellPieceAnnWide ⊆ V_out \ O_sub)
    (hProp_ann_out : ∀ u ∈ shellPieceAnnWide, G_ann u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hProp_ann_in : ∀ u ∈ shellPieceAnnWide, G_ann u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4))
    (hCol_ann_out : ∀ u ∈ shellPieceAnnWide, 15 / 32 ≤ plTorusDist u → G_ann u = β_out u)
    (hCol_ann_in : ∀ v ∈ shellPieceAnnWide, plTorusDist v ≤ 9 / 32 → G_ann v = β_in v)
    (hComp_tube : IsCompact
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})))
    (hPart_tube : IsPolyCellPartition
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) cells_tube)
    (hInt_tube : interior
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) =
      (O_in \ N_in) \ (G_ann '' shellPieceAnn))
    (hFr_tube :
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) \
        interior ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) =
      ((b_out '' (shellPieceTube ∩ plTorusBdry (1 / 2))) ∪
        (b_in '' (shellPieceTube ∩ plTorusBdry (1 / 4)))) ∪
      (G_ann '' (shellPieceAnn ∩ shellPieceTube)))
    (G_disk_wide : R3 → R3)
    (hPA_Gwide : IsPiecewiseAffineMapOn shellPieceDiskWide G_disk_wide)
    (hInj_Gwide : Set.InjOn G_disk_wide shellPieceDiskWide)
    (hImg_Gwide : G_disk_wide '' shellPieceDiskWide ⊆
      (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4}))
    (hProp_Gwide_out : ∀ u ∈ shellPieceDiskWide, G_disk_wide u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hProp_Gwide_in : ∀ u ∈ shellPieceDiskWide, G_disk_wide u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4))
    (hProp_Gwide_lat : ∀ u ∈ shellPieceDiskWide,
      G_disk_wide u ∈ G_ann '' (shellPieceAnn ∩ shellPieceTube) →
      u ∈ shellPieceAnn ∩ shellPieceDiskWide)
    (hBdry_Gwide_out : ∀ u ∈ shellPieceDiskWide ∩ plTorusBdry (1 / 2), G_disk_wide u = b_out u)
    (hBdry_Gwide_in : ∀ v ∈ shellPieceDiskWide ∩ plTorusBdry (1 / 4), G_disk_wide v = b_in v)
    (hBdry_Gwide_ann : ∀ u ∈ shellPieceAnn ∩ shellPieceDiskWide, G_disk_wide u = G_ann u) :
    let W_tube : Set R3 :=
      (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})
    IsPiecewiseAffineMapOn shellPieceDisk G_disk_wide ∧
    ∃ cells_ball : List PolyCell3,
      let W_ball :=
        W_tube \ (G_disk_wide '' {u : R3 | u ∈ shellPieceDisk ∧ |max (|u 0|) (|u 1|) - 2| < 1 / 8})
      IsCompact W_ball ∧
      IsPolyCellPartition W_ball cells_ball ∧
      W_ball \ interior W_ball =
        ((b_out '' (shellPieceBall ∩ plTorusBdry (1 / 2))) ∪
          (b_in '' (shellPieceBall ∩ plTorusBdry (1 / 4)))) ∪
        ((G_ann '' (shellPieceAnn ∩ shellPieceBall)) ∪
          (G_disk_wide '' (shellPieceDisk ∩ shellPieceBall))) :=
by
  classical
  
  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hCont_mkR3 : ∀ {f₀ f₁ f₂ : ℝ → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun t : ℝ => BraidClosure.mkR3 (f₀ t) (f₁ t) (f₂ t)) := by
    intro f₀ f₁ f₂ hc₀ hc₁ hc₂
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hc₀
    · exact hc₁
    · exact hc₂

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_maxXY : Continuous (fun x : R3 => max (|x 0|) (|x 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs
  have hCont_rad : Continuous (fun x : R3 => |max (|x 0|) (|x 1|) - 2|) :=
    (hCont_maxXY.sub continuous_const).abs
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact hCont_rad.max (hCont_coord 2).abs

  have hCompactOfCubeBound : ∀ {S : Set R3}, IsClosed S →
      (∀ x ∈ S, |x 0| ≤ 5 / 2 ∧ |x 1| ≤ 5 / 2 ∧ |x 2| ≤ 5 / 2) → IsCompact S := by
    intro S hClosed hBound
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hBound x hx with ⟨h0, h1, h2⟩
    have hsq0 : |x 0| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx
      rw [hP₁.2.2]
      exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx
      rw [hP₂.2.2]
      exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi_len : i.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using i.isLt
        have hj_len : j.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using j.isLt
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hPastePA : ∀ {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
      IsClosed X₁ →
      IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ F₁ →
      IsPiecewiseAffineMapOn X₂ F₂ →
      Set.EqOn F F₁ X₁ →
      Set.EqOn F F₂ X₂ →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
    intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj hPA₁ hPA₂ hEq₁ hEq₂
    have hCont : ContinuousOn F (X₁ ∪ X₂) :=
      (hPA₁.1.congr hEq₁).union_of_isClosed (hPA₂.1.congr hEq₂) hCl₁ hCl₂
    obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
    obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
    refine ⟨hCont, L₁ ++ L₂, hAppendPart hP₁ hP₂ hDisj, ?_⟩
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨A, hA⟩ := hA₁ H h1
      refine ⟨A, (hEq₁.mono ?_).trans hA⟩
      intro x hx
      rw [hP₁.2.2]
      exact ⟨H, h1, hx⟩
    · obtain ⟨A, hA⟩ := hA₂ H h2
      refine ⟨A, (hEq₂.mono ?_).trans hA⟩
      intro x hx
      rw [hP₂.2.2]
      exact ⟨H, h2, hx⟩

  
  have hCurveNotOpen : ∀ {U : Set R3} {γ : ℝ → R3} {T : ℝ},
      IsOpen U → 0 < T → ContinuousOn γ (Set.Icc 0 T) →
      (∀ t ∈ Set.Ioc 0 T, γ t ∉ U) → γ 0 ∉ U := by
    intro U γ T hOpen hT hCont hOut hIn0
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen (γ 0) hIn0
    obtain ⟨δ, hδ, hCont_δ⟩ :=
      Metric.continuousOn_iff.mp hCont 0 ⟨le_rfl, le_of_lt hT⟩ ε hε
    let t₁ : ℝ := min (δ / 2) T
    have ht₁_pos : 0 < t₁ := lt_min (by linarith) hT
    have ht₁_le1 : t₁ ≤ δ / 2 := min_le_left _ _
    have ht₁_le2 : t₁ ≤ T := min_le_right _ _
    have hdist : dist t₁ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
      linarith
    exact hOut t₁ ⟨ht₁_pos, ht₁_le2⟩ (hBall (hCont_δ t₁ ⟨le_of_lt ht₁_pos, ht₁_le2⟩ hdist))

  have hCurveClosure : ∀ {S : Set R3} {γ : ℝ → R3} {T : ℝ},
      0 < T → ContinuousOn γ (Set.Icc 0 T) →
      (∀ t ∈ Set.Ioc 0 T, γ t ∈ S) → γ 0 ∈ closure S := by
    intro S γ T hT hCont hMem
    rw [mem_closure_iff]
    intro O hOpen_O hyO
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen_O (γ 0) hyO
    obtain ⟨δ, hδ, hCont_δ⟩ :=
      Metric.continuousOn_iff.mp hCont 0 ⟨le_rfl, le_of_lt hT⟩ ε hε
    let t₁ : ℝ := min (δ / 2) T
    have ht₁_pos : 0 < t₁ := lt_min (by linarith) hT
    have ht₁_le1 : t₁ ≤ δ / 2 := min_le_left _ _
    have ht₁_le2 : t₁ ≤ T := min_le_right _ _
    have hdist : dist t₁ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
      linarith
    exact ⟨γ t₁, hBall (hCont_δ t₁ ⟨le_of_lt ht₁_pos, ht₁_le2⟩ hdist),
      hMem t₁ ⟨ht₁_pos, ht₁_le2⟩⟩

  have hClosureDiffClosed : ∀ {S K : Set R3} {y : R3},
      y ∈ closure S → IsClosed K → y ∉ K → y ∈ closure (S \ K) := by
    intro S K y hy hClosed hyK
    rw [mem_closure_iff] at hy ⊢
    intro O hOpen_O hyO
    obtain ⟨z, hzOK, hzS⟩ :=
      hy (O ∩ Kᶜ) (hOpen_O.inter hClosed.isOpen_compl) ⟨hyO, hyK⟩
    exact ⟨z, hzOK.1, hzS, hzOK.2⟩

  have hAbsShiftOut : ∀ (b t : ℝ), 0 ≤ t →
      let y := b + (if 0 ≤ b then (1 : ℝ) else -1) * t
      (t = 0 → y = b) ∧ (0 < |b| → |y| = |b| + t) := by
    intro b t ht
    dsimp only
    refine ⟨fun ht0 => by subst ht0; simp, fun hb => ?_⟩
    by_cases h0 : 0 ≤ b
    · rw [if_pos h0, one_mul]
      have hb_pos : 0 < b := by rwa [abs_of_nonneg h0] at hb
      rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    · rw [if_neg h0]
      have hb_neg : b < 0 := not_le.mp h0
      rw [abs_of_neg hb_neg, abs_of_neg (by linarith)]
      ring

  have hDomCoord0 : ∀ {x : R3}, 0 ≤ x 0 → |x 1| ≤ 1 → 3 / 2 ≤ max (|x 0|) (|x 1|) →
      x 0 = max (|x 0|) (|x 1|) := by
    intro x hx0 hx1 hM
    rcases le_max_iff.mp hM with h0 | h1
    · have hmax : max (|x 0|) (|x 1|) = |x 0| := max_eq_left (by linarith)
      rw [hmax, abs_of_nonneg hx0]
    · linarith

  
  let W_tube : Set R3 :=
    (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})
  let E_exc : Set R3 :=
    G_disk_wide '' {u : R3 | u ∈ shellPieceDisk ∧ |max (|u 0|) (|u 1|) - 2| < 1 / 8}
  let W_ball : Set R3 := W_tube \ E_exc
  let K_disk : Set R3 := G_disk_wide '' shellPieceDisk

  let Ω_out : Set R3 := {u : R3 | u ∈ diskCutFatBox ∧ 1 / 2 ≤ u 2}
  let Ω_in : Set R3 := {u : R3 | u ∈ diskCutFatBox ∧ u 2 ≤ 1 / 4}
  let Ω_ann : Set R3 := {u : R3 | u ∈ diskCutFatBox ∧ 1 / 4 ≤ u 2 ∧ u 2 ≤ 1 / 2 ∧
    0 ≤ u 0 ∧ |u 1| ≤ 1 / 4}

  obtain ⟨hComp_fat, hComp_slab0, hSub_slab0, hEq_fat_union,
      hDisj_O1, hDisj_O2, hDisj_O3,
      ⟨L_out, hPart_out⟩, ⟨L_in, hPart_in⟩, ⟨L_ann, hPart_ann⟩,
      ⟨L_disk, hPart_disk⟩, _, ⟨L_slab0, hPart_slab0⟩, _, _, _⟩ := hStaticPoly

  have hSub_disk_wide : shellPieceDisk ⊆ shellPieceDiskWide :=
    fun _ hu => ⟨hu.1, by linarith [hu.2.1], hu.2.2⟩
  have hSub_ann_wide : shellPieceAnn ⊆ shellPieceAnnWide :=
    fun _ hu => ⟨hu.1, hu.2.1, by linarith [hu.2.2]⟩

  have hPA_disk : IsPiecewiseAffineMapOn shellPieceDisk G_disk_wide :=
    hPAOpen.2.2.1 shellPieceDiskWide shellPieceDisk L_disk G_disk_wide
      hPA_Gwide hSub_disk_wide hPart_disk

  have hSub_wide_fat : shellPieceDiskWide ⊆ diskCutFatBox := by
    intro u hu
    rw [hEq_fat_union]
    exact Or.inr hu

  have hDist_fat : ∀ u ∈ diskCutFatBox, plTorusDist u = u 2 := by
    intro u hu
    unfold plTorusDist
    have hrad : |max (|u 0|) (|u 1|) - 2| ≤ 5 / 32 := hu.1
    have hz_lo : 3 / 16 ≤ u 2 := hu.2.1
    rw [abs_of_nonneg (by linarith : 0 ≤ u 2)]
    exact max_eq_right (by linarith)

  have hClosed_shell1412 : IsClosed (plTorusShell (1 / 4) (1 / 2)) :=
    (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
  have hClosed_ann : IsClosed shellPieceAnn :=
    hClosed_shell1412.inter
      ((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le (hCont_coord 1).abs continuous_const))
  have hClosed_tube : IsClosed shellPieceTube :=
    hClosed_shell1412.inter
      ((isClosed_le (hCont_coord 0) continuous_const).union
        (isClosed_le continuous_const (hCont_coord 1).abs))
  have hClosed_disk : IsClosed shellPieceDisk :=
    hClosed_tube.inter
      ((isClosed_le hCont_rad continuous_const).inter
        (isClosed_le continuous_const (hCont_coord 2)))
  have hClosed_diskWide : IsClosed shellPieceDiskWide :=
    hClosed_tube.inter
      ((isClosed_le hCont_rad continuous_const).inter
        (isClosed_le continuous_const (hCont_coord 2)))
  have hClosed_fat : IsClosed diskCutFatBox := hComp_fat.isClosed
  have hClosed_Ωout : IsClosed Ω_out :=
    hClosed_fat.inter (isClosed_le continuous_const (hCont_coord 2))
  have hClosed_Ωin : IsClosed Ω_in :=
    hClosed_fat.inter (isClosed_le (hCont_coord 2) continuous_const)
  have hClosed_Ωann : IsClosed Ω_ann :=
    hClosed_fat.inter
      ((isClosed_le continuous_const (hCont_coord 2)).inter
        ((isClosed_le (hCont_coord 2) continuous_const).inter
          ((isClosed_le continuous_const (hCont_coord 0)).inter
            (isClosed_le (hCont_coord 1).abs continuous_const))))

  have hSub_Ωout : Ω_out ⊆ plTorusShell (1 / 2) (3 / 4) := by
    intro u hu
    have hd := hDist_fat u hu.1
    exact ⟨by linarith [hu.2], by linarith [hu.1.2.2]⟩
  have hSub_Ωin : Ω_in ⊆ plSolidTorus (1 / 4) := by
    intro u hu
    change plTorusDist u ≤ 1 / 4
    rw [hDist_fat u hu.1]
    exact hu.2
  have hSub_Ωann : Ω_ann ⊆ shellPieceAnn := by
    intro u hu
    have hd := hDist_fat u hu.1
    exact ⟨⟨by linarith [hu.2.1], by linarith [hu.2.2.1]⟩, hu.2.2.2.1, hu.2.2.2.2⟩

  have hPA_Ωout : IsPiecewiseAffineMapOn Ω_out b_out :=
    hPAOpen.2.2.1 (plTorusShell (1 / 2) (3 / 4)) Ω_out L_out b_out hPA_out hSub_Ωout hPart_out
  have hPA_Ωin : IsPiecewiseAffineMapOn Ω_in b_in :=
    hPAOpen.2.2.1 (plSolidTorus (1 / 4)) Ω_in L_in b_in hPA_in hSub_Ωin hPart_in
  have hPA_Ωann : IsPiecewiseAffineMapOn Ω_ann G_ann :=
    hPAOpen.2.2.1 shellPieceAnn Ω_ann L_ann G_ann hPA_ann hSub_Ωann hPart_ann

  let F_fat : R3 → R3 := fun u =>
    if 1 / 2 ≤ u 2 then b_out u
    else if u 2 ≤ 1 / 4 then b_in u
    else if 0 ≤ u 0 ∧ |u 1| ≤ 1 / 4 then G_ann u
    else G_disk_wide u

  have hEq_F_out : Set.EqOn F_fat b_out Ω_out := by
    intro u hu
    dsimp only [F_fat]
    exact if_pos hu.2
  have hEq_F_in : Set.EqOn F_fat b_in Ω_in := by
    intro u hu
    have hnot : ¬ (1 / 2 ≤ u 2) := by linarith [hu.2]
    dsimp only [F_fat]
    rw [if_neg hnot, if_pos hu.2]
  have hEq_F_ann : Set.EqOn F_fat G_ann Ω_ann := by
    intro u hu
    have hu_ann : u ∈ shellPieceAnn := hSub_Ωann hu
    have hu_wide : u ∈ shellPieceAnnWide := hSub_ann_wide hu_ann
    have hd : plTorusDist u = u 2 := hDist_fat u hu.1
    dsimp only [F_fat]
    by_cases h1 : 1 / 2 ≤ u 2
    · rw [if_pos h1]
      have hu2_eq : u 2 = 1 / 2 := le_antisymm hu.2.2.1 h1
      have hbdry : u ∈ plTorusBdry (1 / 2) := show plTorusDist u = 1 / 2 by linarith
      rw [← hEq_βout u hbdry, ← hCol_ann_out u hu_wide (by linarith)]
    · rw [if_neg h1]
      by_cases h2 : u 2 ≤ 1 / 4
      · rw [if_pos h2]
        have hu2_eq : u 2 = 1 / 4 := le_antisymm h2 hu.2.1
        have hbdry : u ∈ plTorusBdry (1 / 4) := show plTorusDist u = 1 / 4 by linarith
        rw [← hEq_βin u hbdry, ← hCol_ann_in u hu_wide (by linarith)]
      · rw [if_neg h2, if_pos ⟨hu.2.2.2.1, hu.2.2.2.2⟩]
  have hEq_F_wide : Set.EqOn F_fat G_disk_wide shellPieceDiskWide := by
    intro u hu
    have hd : plTorusDist u = u 2 := hDist_fat u (hSub_wide_fat hu)
    have hd_lo : 1 / 4 ≤ plTorusDist u := hu.1.1.1
    have hd_hi : plTorusDist u ≤ 1 / 2 := hu.1.1.2
    dsimp only [F_fat]
    by_cases h1 : 1 / 2 ≤ u 2
    · rw [if_pos h1]
      have hbdry : u ∈ plTorusBdry (1 / 2) := show plTorusDist u = 1 / 2 by linarith
      exact (hBdry_Gwide_out u ⟨hu, hbdry⟩).symm
    · rw [if_neg h1]
      by_cases h2 : u 2 ≤ 1 / 4
      · rw [if_pos h2]
        have hbdry : u ∈ plTorusBdry (1 / 4) := show plTorusDist u = 1 / 4 by linarith
        exact (hBdry_Gwide_in u ⟨hu, hbdry⟩).symm
      · rw [if_neg h2]
        by_cases h3 : 0 ≤ u 0 ∧ |u 1| ≤ 1 / 4
        · rw [if_pos h3]
          have hu_ann : u ∈ shellPieceAnn := ⟨hu.1.1, h3.1, h3.2⟩
          exact (hBdry_Gwide_ann u ⟨hu_ann, hu⟩).symm
        · exact if_neg h3

  have hPA_F1 : IsPiecewiseAffineMapOn (Ω_out ∪ Ω_in) F_fat :=
    hPastePA hClosed_Ωout hClosed_Ωin hDisj_O1 hPA_Ωout hPA_Ωin hEq_F_out hEq_F_in
  have hPA_F2 : IsPiecewiseAffineMapOn ((Ω_out ∪ Ω_in) ∪ Ω_ann) F_fat :=
    hPastePA (hClosed_Ωout.union hClosed_Ωin) hClosed_Ωann hDisj_O2
      hPA_F1 hPA_Ωann (Set.eqOn_refl _ _) hEq_F_ann
  have hPA_fat : IsPiecewiseAffineMapOn diskCutFatBox F_fat := by
    rw [hEq_fat_union]
    exact hPastePA ((hClosed_Ωout.union hClosed_Ωin).union hClosed_Ωann) hClosed_diskWide hDisj_O3
      hPA_F2 hPA_Gwide (Set.eqOn_refl _ _) hEq_F_wide

  
  have hOpenTorus_in : b_in '' plOpenSolidTorus (1 / 4) ⊆ O_sub := by
    rintro y ⟨w, hw, rfl⟩
    have hd_lt : plTorusDist w < 1 / 4 := hw
    have hw_sol : w ∈ plSolidTorus (1 / 4) := show plTorusDist w ≤ 1 / 4 from le_of_lt hd_lt
    have hy_Nin : b_in w ∈ N_in := by
      rw [← hImg_in]
      exact Set.mem_image_of_mem _ hw_sol
    by_contra hy_not_sub
    have hy_bdry : b_in w ∈ N_in \ O_sub := ⟨hy_Nin, hy_not_sub⟩
    rw [hBdry_in] at hy_bdry
    rcases hy_bdry with ⟨v, hv, hEq⟩
    have hd_eq : plTorusDist v = 1 / 4 := hv
    have hv_sol : v ∈ plSolidTorus (1 / 4) := show plTorusDist v ≤ 1 / 4 from le_of_eq hd_eq
    have hwv : w = v := hInj_in hw_sol hv_sol hEq.symm
    rw [hwv, hd_eq] at hd_lt
    linarith

  have hOsub_sub_Vout : O_sub ⊆ V_out :=
    fun _ hy => hSub_Oin (hSub_Nin (hSub_Osub hy))

  have hFatStrata : ∀ u ∈ diskCutFatBox,
      (1 / 2 < u 2 →
        u ∈ plTorusShell (1 / 2) (3 / 4) ∧ F_fat u = b_out u ∧ F_fat u ∉ V_out) ∧
      (u 2 < 1 / 4 →
        u ∈ plSolidTorus (1 / 4) ∧ F_fat u = b_in u ∧ F_fat u ∈ O_sub) ∧
      (1 / 4 ≤ u 2 → u 2 ≤ 1 / 2 → 0 < u 0 ∧ |u 1| < 1 / 4 →
        u ∈ shellPieceAnnWide ∧ F_fat u = G_ann u ∧
        F_fat u ∈ V_out \ O_sub ∧ F_fat u ∉ W_tube) ∧
      (1 / 4 ≤ u 2 → u 2 ≤ 1 / 2 → ¬ (0 < u 0 ∧ |u 1| < 1 / 4) →
        u ∈ shellPieceDiskWide ∧ F_fat u = G_disk_wide u ∧ F_fat u ∈ W_tube) := by
    intro u hu
    have hd : plTorusDist u = u 2 := hDist_fat u hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hgt
      have hu_Ωout : u ∈ Ω_out := ⟨hu, le_of_lt hgt⟩
      have hu_sh : u ∈ plTorusShell (1 / 2) (3 / 4) := hSub_Ωout hu_Ωout
      have hnot_bdry : u ∉ plTorusBdry (1 / 2) := by
        change plTorusDist u ≠ 1 / 2
        linarith
      have hEq : F_fat u = b_out u := hEq_F_out hu_Ωout
      refine ⟨hu_sh, hEq, fun hyV => ?_⟩
      exact Set.disjoint_left.mp hDisj_out hyV
        (hEq ▸ Set.mem_image_of_mem b_out ⟨hu_sh, hnot_bdry⟩)
    · intro hlt
      have hu_Ωin : u ∈ Ω_in := ⟨hu, le_of_lt hlt⟩
      have hu_sol : u ∈ plSolidTorus (1 / 4) := hSub_Ωin hu_Ωin
      have hu_open : u ∈ plOpenSolidTorus (1 / 4) := show plTorusDist u < 1 / 4 by linarith
      have hEq : F_fat u = b_in u := hEq_F_in hu_Ωin
      exact ⟨hu_sol, hEq, hEq ▸ hOpenTorus_in (Set.mem_image_of_mem b_in hu_open)⟩
    · intro hlo hhi hMid
      have hu_Ωann : u ∈ Ω_ann := ⟨hu, hlo, hhi, le_of_lt hMid.1, le_of_lt hMid.2⟩
      have hu_ann : u ∈ shellPieceAnn := hSub_Ωann hu_Ωann
      have hu_annW : u ∈ shellPieceAnnWide := hSub_ann_wide hu_ann
      have hEq : F_fat u = G_ann u := hEq_F_ann hu_Ωann
      refine ⟨hu_annW, hEq, hEq ▸ hImg_ann_wide (Set.mem_image_of_mem G_ann hu_annW), ?_⟩
      intro hy_tube
      exact hy_tube.2 (hEq ▸ Set.mem_image_of_mem G_ann ⟨hu_ann, hMid.2⟩)
    · intro hlo hhi hNotMid
      have hTubeCond : u 0 ≤ 0 ∨ 1 / 4 ≤ |u 1| := by
        by_cases h0 : u 0 ≤ 0
        · exact Or.inl h0
        · exact Or.inr (not_lt.mp fun hlt1 => hNotMid ⟨not_le.mp h0, hlt1⟩)
      have hu_wide : u ∈ shellPieceDiskWide :=
        ⟨⟨⟨by linarith, by linarith⟩, hTubeCond⟩, hu.1, by linarith⟩
      have hEq : F_fat u = G_disk_wide u := hEq_F_wide hu_wide
      exact ⟨hu_wide, hEq, hEq ▸ hImg_Gwide (Set.mem_image_of_mem G_disk_wide hu_wide)⟩

  have hInj_fat : Set.InjOn F_fat diskCutFatBox := by
    intro u₁ hu₁ u₂ hu₂ hFeq
    obtain ⟨hS1_1, hS2_1, hS3_1, hS4_1⟩ := hFatStrata u₁ hu₁
    obtain ⟨hS1_2, hS2_2, hS3_2, hS4_2⟩ := hFatStrata u₂ hu₂
    by_cases ha₁ : 1 / 2 < u₁ 2
    · obtain ⟨hsh₁, heq₁, hnotV₁⟩ := hS1_1 ha₁
      by_cases ha₂ : 1 / 2 < u₂ 2
      · obtain ⟨hsh₂, heq₂, _⟩ := hS1_2 ha₂
        rw [heq₁, heq₂] at hFeq
        exact hInj_out hsh₁ hsh₂ hFeq
      · exfalso
        by_cases hb₂ : u₂ 2 < 1 / 4
        · exact hnotV₁ (hFeq.symm ▸ hOsub_sub_Vout (hS2_2 hb₂).2.2)
        · have hlo₂ : 1 / 4 ≤ u₂ 2 := not_lt.mp hb₂
          have hhi₂ : u₂ 2 ≤ 1 / 2 := not_lt.mp ha₂
          by_cases hc₂ : 0 < u₂ 0 ∧ |u₂ 1| < 1 / 4
          · exact hnotV₁ (hFeq.symm ▸ (hS3_2 hlo₂ hhi₂ hc₂).2.2.1.1)
          · exact hnotV₁ (hFeq.symm ▸ (hS4_2 hlo₂ hhi₂ hc₂).2.2.1.1)
    · by_cases hb₁ : u₁ 2 < 1 / 4
      · obtain ⟨hsol₁, heq₁, hsub₁⟩ := hS2_1 hb₁
        by_cases ha₂ : 1 / 2 < u₂ 2
        · exfalso; exact (hS1_2 ha₂).2.2 (hFeq ▸ hOsub_sub_Vout hsub₁)
        · by_cases hb₂ : u₂ 2 < 1 / 4
          · obtain ⟨hsol₂, heq₂, _⟩ := hS2_2 hb₂
            rw [heq₁, heq₂] at hFeq
            exact hInj_in hsol₁ hsol₂ hFeq
          · exfalso
            have hlo₂ : 1 / 4 ≤ u₂ 2 := not_lt.mp hb₂
            have hhi₂ : u₂ 2 ≤ 1 / 2 := not_lt.mp ha₂
            by_cases hc₂ : 0 < u₂ 0 ∧ |u₂ 1| < 1 / 4
            · exact (hS3_2 hlo₂ hhi₂ hc₂).2.2.1.2 (hFeq ▸ hsub₁)
            · exact (hS4_2 hlo₂ hhi₂ hc₂).2.2.1.2 (hFeq ▸ hsub₁)
      · have hlo₁ : 1 / 4 ≤ u₁ 2 := not_lt.mp hb₁
        have hhi₁ : u₁ 2 ≤ 1 / 2 := not_lt.mp ha₁
        by_cases hc₁ : 0 < u₁ 0 ∧ |u₁ 1| < 1 / 4
        · obtain ⟨hann₁, heq₁, hVO₁, hnotT₁⟩ := hS3_1 hlo₁ hhi₁ hc₁
          by_cases ha₂ : 1 / 2 < u₂ 2
          · exfalso; exact (hS1_2 ha₂).2.2 (hFeq ▸ hVO₁.1)
          · by_cases hb₂ : u₂ 2 < 1 / 4
            · exfalso; exact hVO₁.2 (hFeq.symm ▸ (hS2_2 hb₂).2.2)
            · have hlo₂ : 1 / 4 ≤ u₂ 2 := not_lt.mp hb₂
              have hhi₂ : u₂ 2 ≤ 1 / 2 := not_lt.mp ha₂
              by_cases hc₂ : 0 < u₂ 0 ∧ |u₂ 1| < 1 / 4
              · obtain ⟨hann₂, heq₂, _, _⟩ := hS3_2 hlo₂ hhi₂ hc₂
                rw [heq₁, heq₂] at hFeq
                exact hInj_ann_wide hann₁ hann₂ hFeq
              · exfalso
                exact hnotT₁ (hFeq.symm ▸ (hS4_2 hlo₂ hhi₂ hc₂).2.2)
        · obtain ⟨hwide₁, heq₁, hT₁⟩ := hS4_1 hlo₁ hhi₁ hc₁
          by_cases ha₂ : 1 / 2 < u₂ 2
          · exfalso; exact (hS1_2 ha₂).2.2 (hFeq ▸ hT₁.1.1)
          · by_cases hb₂ : u₂ 2 < 1 / 4
            · exfalso; exact hT₁.1.2 (hFeq.symm ▸ (hS2_2 hb₂).2.2)
            · have hlo₂ : 1 / 4 ≤ u₂ 2 := not_lt.mp hb₂
              have hhi₂ : u₂ 2 ≤ 1 / 2 := not_lt.mp ha₂
              by_cases hc₂ : 0 < u₂ 0 ∧ |u₂ 1| < 1 / 4
              · exfalso; exact (hS3_2 hlo₂ hhi₂ hc₂).2.2.2 (hFeq ▸ hT₁)
              · obtain ⟨hwide₂, heq₂, _⟩ := hS4_2 hlo₂ hhi₂ hc₂
                rw [heq₁, heq₂] at hFeq
                exact hInj_Gwide hwide₁ hwide₂ hFeq

  
  let U_slab0 : Set R3 :=
    {u : R3 | |max (|u 0|) (|u 1|) - 2| < 1 / 8 ∧ 7 / 32 < u 2 ∧ u 2 < 17 / 32}
  have hInt_slab0 : interior diskCutSlab0 = U_slab0 := by
    refine Set.Subset.antisymm ?_ ?_
    · intro u hu_int
      have hu : u ∈ diskCutSlab0 := interior_subset hu_int
      let M : ℝ := max (|u 0|) (|u 1|)
      have hM_rad : |M - 2| ≤ 1 / 8 := hu.1
      have hM_lo : 15 / 8 ≤ M := by linarith [(abs_le.mp hM_rad).1]
      refine ⟨?_, ?_, ?_⟩
      · rcases lt_or_eq_of_le hM_rad with hlt | heq
        · exact hlt
        · exfalso
          let g : ℝ → R3 := fun s => BraidClosure.mkR3 (s * u 0) (s * u 1) (u 2)
          have hg1 : g 1 = u :=
            hR3_ext (by change 1 * u 0 = u 0; ring) (by change 1 * u 1 = u 1; ring) rfl
          have hCont_g : Continuous g :=
            hCont_mkR3 (continuous_id.mul continuous_const)
              (continuous_id.mul continuous_const) continuous_const
          have hNhds : g ⁻¹' interior diskCutSlab0 ∈ nhds (1 : ℝ) :=
            hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hg1.symm ▸ hu_int))
          obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
          let δ : ℝ := min (ε / 2) (1 / 2)
          have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
          have hδ1 : δ ≤ ε / 2 := min_le_left _ _
          have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
          have hmax_scale : ∀ s : ℝ, 0 < s → max (|(g s) 0|) (|(g s) 1|) = s * M := by
            intro s hs
            change max (|s * u 0|) (|s * u 1|) = s * M
            rw [abs_mul, abs_mul, abs_of_pos hs, ← mul_max_of_nonneg _ _ (le_of_lt hs)]
          rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
          · have hInB : (1 : ℝ) + δ ∈ Metric.ball (1 : ℝ) ε := by
              rw [Metric.mem_ball, Real.dist_eq, show (1 : ℝ) + δ - 1 = δ by ring, abs_of_pos hδ]
              linarith
            have hMem : g (1 + δ) ∈ diskCutSlab0 := interior_subset (hBall hInB)
            have h1 : |max (|(g (1 + δ)) 0|) (|(g (1 + δ)) 1|) - 2| ≤ 1 / 8 := hMem.1
            rw [hmax_scale (1 + δ) (by linarith), show M = 17 / 8 by linarith] at h1
            linarith [(abs_le.mp h1).2]
          · have hInB : (1 : ℝ) - δ ∈ Metric.ball (1 : ℝ) ε := by
              rw [Metric.mem_ball, Real.dist_eq, show (1 : ℝ) - δ - 1 = -δ by ring,
                abs_neg, abs_of_pos hδ]
              linarith
            have hMem : g (1 - δ) ∈ diskCutSlab0 := interior_subset (hBall hInB)
            have h1 : |max (|(g (1 - δ)) 0|) (|(g (1 - δ)) 1|) - 2| ≤ 1 / 8 := hMem.1
            rw [hmax_scale (1 - δ) (by linarith), show M = 15 / 8 by linarith] at h1
            linarith [(abs_le.mp h1).1]
      · rcases lt_or_eq_of_le hu.2.1 with hlt | heq
        · exact hlt
        · exfalso
          let g : ℝ → R3 := fun t => BraidClosure.mkR3 (u 0) (u 1) (u 2 - t)
          have hg0 : g 0 = u :=
            hR3_ext rfl rfl (by change u 2 - 0 = u 2; ring)
          have hCont_g : Continuous g :=
            hCont_mkR3 continuous_const continuous_const (continuous_const.sub continuous_id)
          have hNhds : g ⁻¹' interior diskCutSlab0 ∈ nhds (0 : ℝ) :=
            hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hg0.symm ▸ hu_int))
          obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
          have hInB : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
            linarith
          have hMem : g (ε / 2) ∈ diskCutSlab0 := interior_subset (hBall hInB)
          have hz_ge : 7 / 32 ≤ u 2 - ε / 2 := hMem.2.1
          linarith
      · rcases lt_or_eq_of_le hu.2.2 with hlt | heq
        · exact hlt
        · exfalso
          let g : ℝ → R3 := fun t => BraidClosure.mkR3 (u 0) (u 1) (u 2 + t)
          have hg0 : g 0 = u :=
            hR3_ext rfl rfl (by change u 2 + 0 = u 2; ring)
          have hCont_g : Continuous g :=
            hCont_mkR3 continuous_const continuous_const (continuous_const.add continuous_id)
          have hNhds : g ⁻¹' interior diskCutSlab0 ∈ nhds (0 : ℝ) :=
            hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hg0.symm ▸ hu_int))
          obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
          have hInB : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
            linarith
          have hMem : g (ε / 2) ∈ diskCutSlab0 := interior_subset (hBall hInB)
          have hz_le : u 2 + ε / 2 ≤ 17 / 32 := hMem.2.2
          linarith
    · refine interior_maximal (fun u hu => ⟨le_of_lt hu.1, le_of_lt hu.2.1, le_of_lt hu.2.2⟩) ?_
      exact (isOpen_lt hCont_rad continuous_const).inter
        ((isOpen_lt continuous_const (hCont_coord 2)).inter
          (isOpen_lt (hCont_coord 2) continuous_const))

  have hExc_eq : W_tube \ (F_fat '' interior diskCutSlab0) = W_ball := by
    rw [hInt_slab0]
    ext y
    constructor
    · rintro ⟨hy_tube, hnot_fat⟩
      refine ⟨hy_tube, ?_⟩
      rintro ⟨u, ⟨hu_disk, hrad_lt⟩, rfl⟩
      have hu_wide : u ∈ shellPieceDiskWide := hSub_disk_wide hu_disk
      have hd : plTorusDist u = u 2 := hDist_fat u (hSub_wide_fat hu_wide)
      have hu2_lo : 1 / 4 ≤ u 2 := by linarith [hu_disk.1.1.1]
      have hu2_hi : u 2 ≤ 1 / 2 := by linarith [hu_disk.1.1.2]
      have hu_U : u ∈ U_slab0 := ⟨hrad_lt, by linarith, by linarith⟩
      exact hnot_fat ⟨u, hu_U, hEq_F_wide hu_wide⟩
    · rintro ⟨hy_tube, hnot_exc⟩
      refine ⟨hy_tube, ?_⟩
      rintro ⟨u, hu_U, hEq⟩
      have hu_fat : u ∈ diskCutFatBox :=
        hSub_slab0 ⟨le_of_lt hu_U.1, le_of_lt hu_U.2.1, le_of_lt hu_U.2.2⟩
      obtain ⟨hS1, hS2, hS3, hS4⟩ := hFatStrata u hu_fat
      have hnot_gt : ¬ (1 / 2 < u 2) := fun hgt =>
        (hS1 hgt).2.2 (hEq.symm ▸ hy_tube.1.1)
      have hnot_lt : ¬ (u 2 < 1 / 4) := fun hlt =>
        hy_tube.1.2 (hEq ▸ (hS2 hlt).2.2)
      have hlo : 1 / 4 ≤ u 2 := not_lt.mp hnot_lt
      have hhi : u 2 ≤ 1 / 2 := not_lt.mp hnot_gt
      have hnot_mid : ¬ (0 < u 0 ∧ |u 1| < 1 / 4) := fun hmid =>
        (hS3 hlo hhi hmid).2.2.2 (hEq.symm ▸ hy_tube)
      obtain ⟨hu_wide, hFeq, _⟩ := hS4 hlo hhi hnot_mid
      have hu_disk : u ∈ shellPieceDisk := ⟨hu_wide.1, le_of_lt hu_U.1, hu_wide.2.2⟩
      exact hnot_exc ⟨u, ⟨hu_disk, hu_U.1⟩, hFeq.symm.trans hEq⟩

  
  have hComp_disk : IsCompact shellPieceDisk :=
    IsCompact.of_isClosed_subset hComp_fat hClosed_disk
      (Set.Subset.trans hSub_disk_wide hSub_wide_fat)
  have hComp_Kdisk : IsCompact K_disk :=
    hComp_disk.image_of_continuousOn hPA_disk.1
  have hClosed_Kdisk : IsClosed K_disk := hComp_Kdisk.isClosed

  let U_int : Set R3 := interior W_tube \ K_disk

  have hInt_ball : interior W_ball = U_int := by
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy_int
      refine ⟨interior_mono Set.sdiff_subset hy_int, ?_⟩
      rintro ⟨u, hu_disk, rfl⟩
      have hy_ball : G_disk_wide u ∈ W_ball := interior_subset hy_int
      let M : ℝ := max (|u 0|) (|u 1|)
      have hrad_le : |M - 2| ≤ 1 / 8 := hu_disk.2.1
      have hrad_not_lt : ¬ (|M - 2| < 1 / 8) := fun hlt =>
        hy_ball.2 ⟨u, ⟨hu_disk, hlt⟩, rfl⟩
      have hrad_eq : |M - 2| = 1 / 8 := le_antisymm hrad_le (not_lt.mp hrad_not_lt)
      have hM_lo : 15 / 8 ≤ M := by linarith [(abs_le.mp hrad_le).1]
      have hM_hi : M ≤ 17 / 8 := by linarith [(abs_le.mp hrad_le).2]
      have hM_pos : 0 < M := by linarith
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      have hd : plTorusDist u = u 2 :=
        hDist_fat u (hSub_wide_fat (hSub_disk_wide hu_disk))
      have hu2_lo : 1 / 4 ≤ u 2 := by linarith [hu_disk.1.1.1]
      have hu2_hi : u 2 ≤ 1 / 2 := by linarith [hu_disk.1.1.2]
      by_cases hEast : 0 < u 0 ∧ |u 1| ≤ 1
      · have hu1_ge : 1 / 4 ≤ |u 1| := by
          rcases hu_disk.1.2 with h0_le | h1_ge
          · linarith [hEast.1]
          · exact h1_ge
        have hu0_eq_M : u 0 = M := hDomCoord0 (le_of_lt hEast.1) hEast.2 (by linarith)
        have hu0_rad : |u 0 - 2| = 1 / 8 := by rwa [hu0_eq_M]
        let u_con : ℝ → R3 := fun t =>
          BraidClosure.mkR3 (2 + (1 - t) * (u 0 - 2)) (u 1) (u 2)
        have hu_con0 : u_con 0 = u :=
          hR3_ext (by change 2 + (1 - 0) * (u 0 - 2) = u 0; ring) rfl rfl
        have hCont_ucon : Continuous u_con :=
          hCont_mkR3
            (continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const))
            continuous_const continuous_const
        have hu_con_props : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
            u_con t ∈ shellPieceDisk ∧
            |max (|(u_con t) 0|) (|(u_con t) 1|) - 2| = (1 - t) * (1 / 8) := by
          intro t ht
          have h1t_nonneg : 0 ≤ 1 - t := by linarith [ht.2]
          have hterm_abs : |(1 - t) * (u 0 - 2)| = (1 - t) * (1 / 8) := by
            rw [abs_mul, abs_of_nonneg h1t_nonneg, hu0_rad]
          have hterm_le : |(1 - t) * (u 0 - 2)| ≤ 1 / 8 := by linarith [ht.1]
          have hc0_lo : 15 / 8 ≤ 2 + (1 - t) * (u 0 - 2) := by
            linarith [(abs_le.mp hterm_le).1]
          have hmax_t : max (|(u_con t) 0|) (|(u_con t) 1|) = 2 + (1 - t) * (u 0 - 2) := by
            change max (|2 + (1 - t) * (u 0 - 2)|) (|u 1|) = 2 + (1 - t) * (u 0 - 2)
            rw [abs_of_nonneg (by linarith)]
            exact max_eq_left (by linarith [hEast.2])
          have hrad_t : |max (|(u_con t) 0|) (|(u_con t) 1|) - 2| = (1 - t) * (1 / 8) := by
            rw [hmax_t, show 2 + (1 - t) * (u 0 - 2) - 2 = (1 - t) * (u 0 - 2) by ring,
              hterm_abs]
          have hdist_t : plTorusDist (u_con t) = u 2 := by
            unfold plTorusDist
            rw [hrad_t]
            change max ((1 - t) * (1 / 8)) (|u 2|) = u 2
            rw [abs_of_nonneg (by linarith : 0 ≤ u 2)]
            exact max_eq_right (by linarith [ht.1])
          refine ⟨⟨⟨⟨by linarith, by linarith⟩, Or.inr hu1_ge⟩,
            by rw [hrad_t]; linarith [ht.1], by change 0 ≤ u 2; linarith⟩, hrad_t⟩
        have hCont_γ : ContinuousOn (fun t => G_disk_wide (u_con t)) (Set.Icc 0 (1 / 2)) :=
          hPA_disk.1.comp hCont_ucon.continuousOn (fun t ht => (hu_con_props t ht).1)
        refine hCurveNotOpen isOpen_interior (by norm_num : (0 : ℝ) < 1 / 2) hCont_γ ?_
          (hu_con0.symm ▸ hy_int)
        intro t ht hInInt
        obtain ⟨hu_d, hrad_t⟩ := hu_con_props t ⟨le_of_lt ht.1, ht.2⟩
        exact (interior_subset hInInt).2 ⟨u_con t, ⟨hu_d, by rw [hrad_t]; linarith [ht.1]⟩, rfl⟩
      · let c : ℝ → ℝ := fun t => (2 + (1 - t) * (M - 2)) / M
        let u_con : ℝ → R3 := fun t =>
          BraidClosure.mkR3 (c t * u 0) (c t * u 1) (u 2)
        have hc0 : c 0 = 1 := by
          dsimp only [c]
          rw [show 2 + (1 - (0 : ℝ)) * (M - 2) = M by ring, div_self hM_ne]
        have hu_con0 : u_con 0 = u :=
          hR3_ext (by change c 0 * u 0 = u 0; rw [hc0, one_mul])
            (by change c 0 * u 1 = u 1; rw [hc0, one_mul]) rfl
        have hCont_c : Continuous c :=
          ((continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const))).div_const M
        have hCont_ucon : Continuous u_con :=
          hCont_mkR3 (hCont_c.mul continuous_const) (hCont_c.mul continuous_const) continuous_const
        have hu_con_props : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
            u_con t ∈ shellPieceDisk ∧
            |max (|(u_con t) 0|) (|(u_con t) 1|) - 2| = (1 - t) * (1 / 8) := by
          intro t ht
          have h1t_nonneg : 0 ≤ 1 - t := by linarith [ht.2]
          have hterm_abs : |(1 - t) * (M - 2)| = (1 - t) * (1 / 8) := by
            rw [abs_mul, abs_of_nonneg h1t_nonneg, hrad_eq]
          have hterm_le : |(1 - t) * (M - 2)| ≤ 1 / 8 := by linarith [ht.1]
          have hnum_lo : 15 / 8 ≤ 2 + (1 - t) * (M - 2) := by
            linarith [(abs_le.mp hterm_le).1]
          have hc_gt_half : 1 / 2 < c t := by
            dsimp only [c]
            rw [lt_div_iff₀ hM_pos]
            linarith
          have hc_pos : 0 < c t := by linarith
          have hmax_t : max (|(u_con t) 0|) (|(u_con t) 1|) = 2 + (1 - t) * (M - 2) := by
            change max (|c t * u 0|) (|c t * u 1|) = 2 + (1 - t) * (M - 2)
            rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
            exact div_mul_cancel₀ _ hM_ne
          have hrad_t : |max (|(u_con t) 0|) (|(u_con t) 1|) - 2| = (1 - t) * (1 / 8) := by
            rw [hmax_t, show 2 + (1 - t) * (M - 2) - 2 = (1 - t) * (M - 2) by ring, hterm_abs]
          have hdist_t : plTorusDist (u_con t) = u 2 := by
            unfold plTorusDist
            rw [hrad_t]
            change max ((1 - t) * (1 / 8)) (|u 2|) = u 2
            rw [abs_of_nonneg (by linarith : 0 ≤ u 2)]
            exact max_eq_right (by linarith [ht.1])
          have hTube_t : (u_con t) 0 ≤ 0 ∨ 1 / 4 ≤ |(u_con t) 1| := by
            by_cases hu0_le : u 0 ≤ 0
            · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc_pos) hu0_le)
            · have hu1_gt1 : 1 < |u 1| := not_le.mp fun hle => hEast ⟨not_le.mp hu0_le, hle⟩
              refine Or.inr ?_
              change 1 / 4 ≤ |c t * u 1|
              rw [abs_mul, abs_of_pos hc_pos]
              nlinarith
          refine ⟨⟨⟨⟨by linarith, by linarith⟩, hTube_t⟩,
            by rw [hrad_t]; linarith [ht.1], by change 0 ≤ u 2; linarith⟩, hrad_t⟩
        have hCont_γ : ContinuousOn (fun t => G_disk_wide (u_con t)) (Set.Icc 0 (1 / 2)) :=
          hPA_disk.1.comp hCont_ucon.continuousOn (fun t ht => (hu_con_props t ht).1)
        refine hCurveNotOpen isOpen_interior (by norm_num : (0 : ℝ) < 1 / 2) hCont_γ ?_
          (hu_con0.symm ▸ hy_int)
        intro t ht hInInt
        obtain ⟨hu_d, hrad_t⟩ := hu_con_props t ⟨le_of_lt ht.1, ht.2⟩
        exact (interior_subset hInInt).2 ⟨u_con t, ⟨hu_d, by rw [hrad_t]; linarith [ht.1]⟩, rfl⟩
    · refine interior_maximal ?_ (isOpen_interior.sdiff hClosed_Kdisk)
      intro y hy
      exact ⟨interior_subset hy.1, fun hy_exc =>
        hy.2 (Set.image_mono (fun _ hu => hu.1) hy_exc)⟩

  have hBall_iff_not_exc : ∀ {u : R3}, u ∈ shellPieceTube →
      (u ∈ shellPieceBall ↔ ¬ (u ∈ shellPieceDisk ∧ |max (|u 0|) (|u 1|) - 2| < 1 / 8)) := by
    intro u hu
    constructor
    · rintro ⟨_, hball⟩ ⟨⟨_, _, hu2_nonneg⟩, hrad_lt⟩
      rcases hball with hrad_ge | hu2_nonpos
      · linarith
      · have hu2_zero : u 2 = 0 := le_antisymm hu2_nonpos hu2_nonneg
        have hd_ge : 1 / 4 ≤ plTorusDist u := hu.1.1
        unfold plTorusDist at hd_ge
        rw [hu2_zero, abs_zero, max_eq_left (abs_nonneg _)] at hd_ge
        linarith
    · intro hnot
      refine ⟨hu, ?_⟩
      by_contra hneither
      rcases not_or.mp hneither with ⟨h1, h2⟩
      exact hnot ⟨⟨hu, le_of_lt (not_le.mp h1), le_of_lt (not_le.mp h2)⟩, not_le.mp h1⟩

  have hSub_ball_tube : shellPieceBall ⊆ shellPieceTube := fun _ hu => hu.1
  have hSub_bdry12_34 : plTorusBdry (1 / 2) ⊆ plTorusShell (1 / 2) (3 / 4) := by
    intro u hu
    have hd : plTorusDist u = 1 / 2 := hu
    exact ⟨by linarith, by linarith⟩
  have hSub_bdry14_14 : plTorusBdry (1 / 4) ⊆ plSolidTorus (1 / 4) :=
    fun _ hu => le_of_eq hu

  have hFr_piece1 :
      (b_out '' (shellPieceTube ∩ plTorusBdry (1 / 2))) ∩ W_ball =
        b_out '' (shellPieceBall ∩ plTorusBdry (1 / 2)) := by
    ext y
    constructor
    · rintro ⟨⟨u, ⟨hu_tube, hu_bdry⟩, rfl⟩, hy_ball⟩
      refine ⟨u, ⟨?_, hu_bdry⟩, rfl⟩
      rw [hBall_iff_not_exc hu_tube]
      rintro ⟨hu_disk, hrad_lt⟩
      have hEq : G_disk_wide u = b_out u :=
        hBdry_Gwide_out u ⟨hSub_disk_wide hu_disk, hu_bdry⟩
      exact hy_ball.2 ⟨u, ⟨hu_disk, hrad_lt⟩, hEq⟩
    · rintro ⟨u, ⟨hu_ball, hu_bdry⟩, rfl⟩
      have hu_tube : u ∈ shellPieceTube := hu_ball.1
      have hy_in_fr : b_out u ∈ W_tube \ interior W_tube := by
        rw [hFr_tube]
        exact Or.inl (Or.inl (Set.mem_image_of_mem b_out ⟨hu_tube, hu_bdry⟩))
      refine ⟨Set.mem_image_of_mem b_out ⟨hu_tube, hu_bdry⟩, hy_in_fr.1, ?_⟩
      rintro ⟨w, ⟨hw_disk, hrad_lt⟩, hEq⟩
      have hw_wide : w ∈ shellPieceDiskWide := hSub_disk_wide hw_disk
      have hy_out : b_out u ∈ V_out \ O_in := by
        rw [hBdry_out]
        exact Set.mem_image_of_mem b_out hu_bdry
      have hw_bdry : w ∈ plTorusBdry (1 / 2) :=
        (hProp_Gwide_out w hw_wide).mp (hEq.symm ▸ hy_out)
      have hbw : b_out w = b_out u := by
        rw [← hBdry_Gwide_out w ⟨hw_wide, hw_bdry⟩, hEq]
      have hwu : w = u :=
        hInj_out (hSub_bdry12_34 hw_bdry) (hSub_bdry12_34 hu_bdry) hbw
      exact (hBall_iff_not_exc hu_tube).mp hu_ball ⟨hwu ▸ hw_disk, hwu ▸ hrad_lt⟩

  have hFr_piece2 :
      (b_in '' (shellPieceTube ∩ plTorusBdry (1 / 4))) ∩ W_ball =
        b_in '' (shellPieceBall ∩ plTorusBdry (1 / 4)) := by
    ext y
    constructor
    · rintro ⟨⟨v, ⟨hv_tube, hv_bdry⟩, rfl⟩, hy_ball⟩
      refine ⟨v, ⟨?_, hv_bdry⟩, rfl⟩
      rw [hBall_iff_not_exc hv_tube]
      rintro ⟨hv_disk, hrad_lt⟩
      have hEq : G_disk_wide v = b_in v :=
        hBdry_Gwide_in v ⟨hSub_disk_wide hv_disk, hv_bdry⟩
      exact hy_ball.2 ⟨v, ⟨hv_disk, hrad_lt⟩, hEq⟩
    · rintro ⟨v, ⟨hv_ball, hv_bdry⟩, rfl⟩
      have hv_tube : v ∈ shellPieceTube := hv_ball.1
      have hy_in_fr : b_in v ∈ W_tube \ interior W_tube := by
        rw [hFr_tube]
        exact Or.inl (Or.inr (Set.mem_image_of_mem b_in ⟨hv_tube, hv_bdry⟩))
      refine ⟨Set.mem_image_of_mem b_in ⟨hv_tube, hv_bdry⟩, hy_in_fr.1, ?_⟩
      rintro ⟨w, ⟨hw_disk, hrad_lt⟩, hEq⟩
      have hw_wide : w ∈ shellPieceDiskWide := hSub_disk_wide hw_disk
      have hy_in : b_in v ∈ N_in \ O_sub := by
        rw [hBdry_in]
        exact Set.mem_image_of_mem b_in hv_bdry
      have hw_bdry : w ∈ plTorusBdry (1 / 4) :=
        (hProp_Gwide_in w hw_wide).mp (hEq.symm ▸ hy_in)
      have hbw : b_in w = b_in v := by
        rw [← hBdry_Gwide_in w ⟨hw_wide, hw_bdry⟩, hEq]
      have hwv : w = v :=
        hInj_in (hSub_bdry14_14 hw_bdry) (hSub_bdry14_14 hv_bdry) hbw
      exact (hBall_iff_not_exc hv_tube).mp hv_ball ⟨hwv ▸ hw_disk, hwv ▸ hrad_lt⟩

  have hFr_piece3 :
      (G_ann '' (shellPieceAnn ∩ shellPieceTube)) ∩ W_ball =
        G_ann '' (shellPieceAnn ∩ shellPieceBall) := by
    ext y
    constructor
    · rintro ⟨⟨u, ⟨hu_ann, hu_tube⟩, rfl⟩, hy_ball⟩
      refine ⟨u, ⟨hu_ann, ?_⟩, rfl⟩
      rw [hBall_iff_not_exc hu_tube]
      rintro ⟨hu_disk, hrad_lt⟩
      have hEq : G_disk_wide u = G_ann u :=
        hBdry_Gwide_ann u ⟨hu_ann, hSub_disk_wide hu_disk⟩
      exact hy_ball.2 ⟨u, ⟨hu_disk, hrad_lt⟩, hEq⟩
    · rintro ⟨u, ⟨hu_ann, hu_ball⟩, rfl⟩
      have hu_tube : u ∈ shellPieceTube := hu_ball.1
      have hy_in_fr : G_ann u ∈ W_tube \ interior W_tube := by
        rw [hFr_tube]
        exact Or.inr (Set.mem_image_of_mem G_ann ⟨hu_ann, hu_tube⟩)
      refine ⟨Set.mem_image_of_mem G_ann ⟨hu_ann, hu_tube⟩, hy_in_fr.1, ?_⟩
      rintro ⟨w, ⟨hw_disk, hrad_lt⟩, hEq⟩
      have hw_wide : w ∈ shellPieceDiskWide := hSub_disk_wide hw_disk
      have hw_AD : w ∈ shellPieceAnn ∩ shellPieceDiskWide :=
        hProp_Gwide_lat w hw_wide (hEq.symm ▸ Set.mem_image_of_mem G_ann ⟨hu_ann, hu_tube⟩)
      have hGw : G_ann w = G_ann u := by
        rw [← hBdry_Gwide_ann w hw_AD, hEq]
      have hwu : w = u := hInj_ann_wide (hSub_ann_wide hw_AD.1) (hSub_ann_wide hu_ann) hGw
      exact (hBall_iff_not_exc hu_tube).mp hu_ball ⟨hwu ▸ hw_disk, hwu ▸ hrad_lt⟩

  have hFr_piece4 :
      K_disk ∩ W_ball = G_disk_wide '' (shellPieceDisk ∩ shellPieceBall) := by
    ext y
    constructor
    · rintro ⟨⟨u, hu_disk, rfl⟩, hy_ball⟩
      refine ⟨u, ⟨hu_disk, ?_⟩, rfl⟩
      rw [hBall_iff_not_exc hu_disk.1]
      rintro ⟨_, hrad_lt⟩
      exact hy_ball.2 ⟨u, ⟨hu_disk, hrad_lt⟩, rfl⟩
    · rintro ⟨u, ⟨hu_disk, hu_ball⟩, rfl⟩
      have hu_wide : u ∈ shellPieceDiskWide := hSub_disk_wide hu_disk
      refine ⟨Set.mem_image_of_mem G_disk_wide hu_disk,
        hImg_Gwide (Set.mem_image_of_mem G_disk_wide hu_wide), ?_⟩
      rintro ⟨w, ⟨hw_disk, hrad_lt⟩, hEq⟩
      have hwu : w = u := hInj_Gwide (hSub_disk_wide hw_disk) hu_wide hEq
      exact (hBall_iff_not_exc hu_disk.1).mp hu_ball ⟨hu_disk, hwu ▸ hrad_lt⟩

  have hFr_ball :
      W_ball \ interior W_ball =
        ((b_out '' (shellPieceBall ∩ plTorusBdry (1 / 2))) ∪
          (b_in '' (shellPieceBall ∩ plTorusBdry (1 / 4)))) ∪
        ((G_ann '' (shellPieceAnn ∩ shellPieceBall)) ∪
          (G_disk_wide '' (shellPieceDisk ∩ shellPieceBall))) := by
    have hSplit : W_ball \ interior W_ball =
        ((W_tube \ interior W_tube) ∩ W_ball) ∪ (K_disk ∩ W_ball) := by
      rw [hInt_ball]
      ext y
      constructor
      · rintro ⟨hy_ball, hnot_U⟩
        by_cases hK : y ∈ K_disk
        · exact Or.inr ⟨hK, hy_ball⟩
        · exact Or.inl ⟨⟨hy_ball.1, fun hint => hnot_U ⟨hint, hK⟩⟩, hy_ball⟩
      · rintro (⟨⟨_, hnot_int⟩, hy_ball⟩ | ⟨hK, hy_ball⟩)
        · exact ⟨hy_ball, fun hU => hnot_int hU.1⟩
        · exact ⟨hy_ball, fun hU => hU.2 hK⟩
    rw [hSplit, hFr_tube, Set.union_inter_distrib_right, Set.union_inter_distrib_right,
      hFr_piece1, hFr_piece2, hFr_piece3, hFr_piece4, Set.union_assoc]

  
  have hAnnBounded : ∀ w ∈ shellPieceAnn, |w 0| ≤ 5 / 2 ∧ |w 1| ≤ 5 / 2 ∧ |w 2| ≤ 5 / 2 := by
    intro w hw
    have hd : plTorusDist w ≤ 1 / 2 := hw.1.2
    have h1 : |max (|w 0|) (|w 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hd
    have h2 : |w 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hd
    have hm : max (|w 0|) (|w 1|) ≤ 5 / 2 := by linarith [(abs_le.mp h1).2]
    exact ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm, by linarith⟩

  have hHelper_out : ∀ u ∈ shellPieceTube ∩ plTorusBdry (1 / 2),
      b_out u ∉ K_disk → b_out u ∈ closure U_int := by
    intro u ⟨hu_tube, hu_bdry⟩ hnot_Kdisk
    let D_ann_out : Set R3 := {w : R3 | w ∈ shellPieceAnn ∧ plTorusDist w ≤ 15 / 32}
    let K_ann_out : Set R3 := G_ann '' D_ann_out
    let S_out : Set R3 :=
      (O_in \ N_in) \ (G_ann '' {w : R3 | w ∈ shellPieceAnn ∧ 15 / 32 ≤ plTorusDist w})
    have hClosed_Dann_out : IsClosed D_ann_out :=
      hClosed_ann.inter (isClosed_le hCont_dist continuous_const)
    have hComp_Dann_out : IsCompact D_ann_out :=
      hCompactOfCubeBound hClosed_Dann_out (fun w hw => hAnnBounded w hw.1)
    have hClosed_Kann_out : IsClosed K_ann_out :=
      (hComp_Dann_out.image_of_continuousOn (hPA_ann.1.mono (fun _ hw => hw.1))).isClosed
    have hnot_Kann_out : b_out u ∉ K_ann_out := by
      rintro ⟨w, ⟨hw_ann, hw_le⟩, hEq⟩
      have hy_out : b_out u ∈ V_out \ O_in := by
        rw [hBdry_out]
        exact Set.mem_image_of_mem b_out hu_bdry
      have hw_bdry : w ∈ plTorusBdry (1 / 2) :=
        (hProp_ann_out w (hSub_ann_wide hw_ann)).mp (hEq.symm ▸ hy_out)
      have hd_eq : plTorusDist w = 1 / 2 := hw_bdry
      linarith
    have hSub_Sout : (S_out \ K_ann_out) \ K_disk ⊆ U_int := by
      intro z ⟨⟨⟨hz_ON, hz_not_ge⟩, hz_not_le⟩, hz_not_K⟩
      refine ⟨?_, hz_not_K⟩
      rw [hInt_tube]
      refine ⟨hz_ON, ?_⟩
      rintro ⟨w, hw_ann, rfl⟩
      rcases le_total (plTorusDist w) (15 / 32) with hle | hge
      · exact hz_not_le ⟨w, ⟨hw_ann, hle⟩, rfl⟩
      · exact hz_not_ge ⟨w, ⟨hw_ann, hge⟩, rfl⟩
    refine closure_mono hSub_Sout
      (hClosureDiffClosed (hClosureDiffClosed ?_ hClosed_Kann_out hnot_Kann_out)
        hClosed_Kdisk hnot_Kdisk)
    
    have hd_u : plTorusDist u = 1 / 2 := hu_bdry
    let M : ℝ := max (|u 0|) (|u 1|)
    have hM_rad : |M - 2| ≤ 1 / 2 :=
      le_trans (le_max_left (|M - 2|) (|u 2|)) (le_of_eq hd_u)
    have hu2_abs : |u 2| ≤ 1 / 2 :=
      le_trans (le_max_right (|M - 2|) (|u 2|)) (le_of_eq hd_u)
    have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp hM_rad).1]
    have hM_hi : M ≤ 5 / 2 := by linarith [(abs_le.mp hM_rad).2]
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have hβ_in_Sout : ∀ q : R3,
        15 / 32 ≤ plTorusDist q → plTorusDist q < 1 / 2 → q ∉ shellPieceAnn →
        β_out q ∈ S_out := by
      intro q hq_ge hq_lt hq_not_ann
      have hq_sh : q ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, le_of_lt hq_lt⟩
      have hβ_VO : β_out q ∈ V_out \ O_sub := hMaps_βout hq_sh
      have hβ_Oin : β_out q ∈ O_in := by
        by_contra hnot
        have hbdry : q ∈ plTorusBdry (1 / 2) := (hProp_βout q hq_sh).mp ⟨hβ_VO.1, hnot⟩
        have hd_q : plTorusDist q = 1 / 2 := hbdry
        linarith
      refine ⟨⟨hβ_Oin, hAvoid_βout q hq_sh⟩, ?_⟩
      rintro ⟨w, ⟨hw_ann, hw_ge⟩, hEq⟩
      have hw_sh : w ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, hw_ann.1.2⟩
      have hGw : G_ann w = β_out w := hCol_ann_out w (hSub_ann_wide hw_ann) hw_ge
      have hqw : q = w := hInj_βout hq_sh hw_sh (hGw ▸ hEq).symm
      exact hq_not_ann (hqw ▸ hw_ann)
    by_cases hEast : 0 ≤ u 0 ∧ |u 1| ≤ 1
    · have hu0_eq_M : u 0 = M := hDomCoord0 hEast.1 hEast.2 hM_lo
      have hu0_pos : 0 < u 0 := by linarith
      have hu1_ge : 1 / 4 ≤ |u 1| := by
        rcases hu_tube.2 with h0_le | h1_ge
        · linarith
        · exact h1_ge
      let s₁ : ℝ := if 0 ≤ u 1 then 1 else -1
      let u_out : ℝ → R3 := fun t =>
        BraidClosure.mkR3 (2 + (1 - t) * (u 0 - 2)) (u 1 + s₁ * t) ((1 - t) * u 2)
      have hu_out0 : u_out 0 = u :=
        hR3_ext (by change 2 + (1 - 0) * (u 0 - 2) = u 0; ring)
          ((hAbsShiftOut (u 1) 0 le_rfl).1 rfl)
          (by change (1 - 0) * u 2 = u 2; ring)
      have hCont_uout : Continuous u_out :=
        hCont_mkR3
          (continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const))
          (continuous_const.add (continuous_const.mul continuous_id))
          ((continuous_const.sub continuous_id).mul continuous_const)
      have hu_out_dist : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 32),
          plTorusDist (u_out t) = (1 - t) * (1 / 2) ∧
          |(u_out t) 1| = |u 1| + t := by
        intro t ht
        have h1t_nonneg : 0 ≤ 1 - t := by linarith [ht.2]
        have hy1_abs : |(u_out t) 1| = |u 1| + t :=
          (hAbsShiftOut (u 1) t ht.1).2 (by linarith)
        have hterm_le : |(1 - t) * (u 0 - 2)| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg h1t_nonneg, hu0_eq_M]
          nlinarith [ht.1]
        have hc0_lo : 3 / 2 ≤ 2 + (1 - t) * (u 0 - 2) := by
          linarith [(abs_le.mp hterm_le).1]
        have hmax_t : max (|(u_out t) 0|) (|(u_out t) 1|) = 2 + (1 - t) * (u 0 - 2) := by
          change max (|2 + (1 - t) * (u 0 - 2)|) (|(u_out t) 1|) = 2 + (1 - t) * (u 0 - 2)
          rw [abs_of_nonneg (by linarith), hy1_abs]
          exact max_eq_left (by linarith [hEast.2, ht.2])
        have hd_t : plTorusDist (u_out t) = (1 - t) * (1 / 2) := by
          unfold plTorusDist
          rw [hmax_t, show 2 + (1 - t) * (u 0 - 2) - 2 = (1 - t) * (u 0 - 2) by ring]
          change max (|(1 - t) * (u 0 - 2)|) (|(1 - t) * u 2|) = (1 - t) * (1 / 2)
          rw [abs_mul, abs_mul, abs_of_nonneg h1t_nonneg, hu0_eq_M,
            ← mul_max_of_nonneg _ _ h1t_nonneg]
          change (1 - t) * plTorusDist u = (1 - t) * (1 / 2)
          rw [hd_u]
        exact ⟨hd_t, hy1_abs⟩
      have hCont_γ : ContinuousOn (fun t => β_out (u_out t)) (Set.Icc 0 (1 / 32)) :=
        hOri_βout.1.comp hCont_uout.continuousOn (fun t ht => by
          obtain ⟨hd_t, _⟩ := hu_out_dist t ht
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      have hγ0 : β_out (u_out 0) = b_out u := by rw [hu_out0, hEq_βout u hu_bdry]
      rw [← hγ0]
      refine hCurveClosure (by norm_num : (0 : ℝ) < 1 / 32) hCont_γ ?_
      intro t ht
      obtain ⟨hd_t, hy1_abs⟩ := hu_out_dist t ⟨le_of_lt ht.1, ht.2⟩
      refine hβ_in_Sout (u_out t) (by linarith [ht.2]) (by linarith [ht.1]) ?_
      intro hann
      have hle14 : |(u_out t) 1| ≤ 1 / 4 := hann.2.2
      linarith [hu1_ge, ht.1]
    · let c : ℝ → ℝ := fun t => (2 + (1 - t) * (M - 2)) / M
      let u_out : ℝ → R3 := fun t =>
        BraidClosure.mkR3 (c t * u 0) (c t * u 1) ((1 - t) * u 2)
      have hc0 : c 0 = 1 := by
        dsimp only [c]
        rw [show 2 + (1 - (0 : ℝ)) * (M - 2) = M by ring, div_self hM_ne]
      have hu_out0 : u_out 0 = u :=
        hR3_ext (by change c 0 * u 0 = u 0; rw [hc0, one_mul])
          (by change c 0 * u 1 = u 1; rw [hc0, one_mul])
          (by change (1 - 0) * u 2 = u 2; ring)
      have hCont_c : Continuous c :=
        ((continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const))).div_const M
      have hCont_uout : Continuous u_out :=
        hCont_mkR3 (hCont_c.mul continuous_const) (hCont_c.mul continuous_const)
          ((continuous_const.sub continuous_id).mul continuous_const)
      have hu_out_props : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 32),
          plTorusDist (u_out t) = (1 - t) * (1 / 2) ∧ 1 / 2 < c t := by
        intro t ht
        have h1t_nonneg : 0 ≤ 1 - t := by linarith [ht.2]
        have hterm_le : |(1 - t) * (M - 2)| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg h1t_nonneg]
          nlinarith [ht.1]
        have hnum_lo : 3 / 2 ≤ 2 + (1 - t) * (M - 2) := by
          linarith [(abs_le.mp hterm_le).1]
        have hc_gt_half : 1 / 2 < c t := by
          dsimp only [c]
          rw [lt_div_iff₀ hM_pos]
          linarith
        have hc_pos : 0 < c t := by linarith
        have hmax_t : max (|(u_out t) 0|) (|(u_out t) 1|) = 2 + (1 - t) * (M - 2) := by
          change max (|c t * u 0|) (|c t * u 1|) = 2 + (1 - t) * (M - 2)
          rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
          exact div_mul_cancel₀ _ hM_ne
        have hd_t : plTorusDist (u_out t) = (1 - t) * (1 / 2) := by
          unfold plTorusDist
          rw [hmax_t, show 2 + (1 - t) * (M - 2) - 2 = (1 - t) * (M - 2) by ring]
          change max (|(1 - t) * (M - 2)|) (|(1 - t) * u 2|) = (1 - t) * (1 / 2)
          rw [abs_mul, abs_mul, abs_of_nonneg h1t_nonneg, ← mul_max_of_nonneg _ _ h1t_nonneg]
          change (1 - t) * plTorusDist u = (1 - t) * (1 / 2)
          rw [hd_u]
        exact ⟨hd_t, hc_gt_half⟩
      have hCont_γ : ContinuousOn (fun t => β_out (u_out t)) (Set.Icc 0 (1 / 32)) :=
        hOri_βout.1.comp hCont_uout.continuousOn (fun t ht => by
          obtain ⟨hd_t, _⟩ := hu_out_props t ht
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      have hγ0 : β_out (u_out 0) = b_out u := by rw [hu_out0, hEq_βout u hu_bdry]
      rw [← hγ0]
      refine hCurveClosure (by norm_num : (0 : ℝ) < 1 / 32) hCont_γ ?_
      intro t ht
      obtain ⟨hd_t, hc_gt⟩ := hu_out_props t ⟨le_of_lt ht.1, ht.2⟩
      have hc_pos : 0 < c t := by linarith
      refine hβ_in_Sout (u_out t) (by linarith [ht.2]) (by linarith [ht.1]) ?_
      intro hann
      by_cases hu0_nonneg : 0 ≤ u 0
      · have hu1_gt1 : 1 < |u 1| := not_le.mp fun hle => hEast ⟨hu0_nonneg, hle⟩
        have hle14 : |c t * u 1| ≤ 1 / 4 := hann.2.2
        rw [abs_mul, abs_of_pos hc_pos] at hle14
        nlinarith
      · have hu0_neg : u 0 < 0 := not_le.mp hu0_nonneg
        have hge0 : 0 ≤ c t * u 0 := hann.2.1
        nlinarith

  have hHelper_in : ∀ v ∈ shellPieceTube ∩ plTorusBdry (1 / 4),
      b_in v ∉ K_disk → b_in v ∈ closure U_int := by
    intro v ⟨hv_tube, hv_bdry⟩ hnot_Kdisk
    let D_ann_in : Set R3 := {w : R3 | w ∈ shellPieceAnn ∧ 9 / 32 ≤ plTorusDist w}
    let K_ann_in : Set R3 := G_ann '' D_ann_in
    let S_in : Set R3 :=
      (O_in \ N_in) \ (G_ann '' {w : R3 | w ∈ shellPieceAnn ∧ plTorusDist w ≤ 9 / 32})
    have hClosed_Dann_in : IsClosed D_ann_in :=
      hClosed_ann.inter (isClosed_le continuous_const hCont_dist)
    have hComp_Dann_in : IsCompact D_ann_in :=
      hCompactOfCubeBound hClosed_Dann_in (fun w hw => hAnnBounded w hw.1)
    have hClosed_Kann_in : IsClosed K_ann_in :=
      (hComp_Dann_in.image_of_continuousOn (hPA_ann.1.mono (fun _ hw => hw.1))).isClosed
    have hnot_Kann_in : b_in v ∉ K_ann_in := by
      rintro ⟨w, ⟨hw_ann, hw_ge⟩, hEq⟩
      have hy_in : b_in v ∈ N_in \ O_sub := by
        rw [hBdry_in]
        exact Set.mem_image_of_mem b_in hv_bdry
      have hw_bdry : w ∈ plTorusBdry (1 / 4) :=
        (hProp_ann_in w (hSub_ann_wide hw_ann)).mp (hEq.symm ▸ hy_in)
      have hd_eq : plTorusDist w = 1 / 4 := hw_bdry
      linarith
    have hSub_Sin : (S_in \ K_ann_in) \ K_disk ⊆ U_int := by
      intro z ⟨⟨⟨hz_ON, hz_not_le⟩, hz_not_ge⟩, hz_not_K⟩
      refine ⟨?_, hz_not_K⟩
      rw [hInt_tube]
      refine ⟨hz_ON, ?_⟩
      rintro ⟨w, hw_ann, rfl⟩
      rcases le_total (plTorusDist w) (9 / 32) with hle | hge
      · exact hz_not_le ⟨w, ⟨hw_ann, hle⟩, rfl⟩
      · exact hz_not_ge ⟨w, ⟨hw_ann, hge⟩, rfl⟩
    refine closure_mono hSub_Sin
      (hClosureDiffClosed (hClosureDiffClosed ?_ hClosed_Kann_in hnot_Kann_in)
        hClosed_Kdisk hnot_Kdisk)
    
    have hd_v : plTorusDist v = 1 / 4 := hv_bdry
    let M : ℝ := max (|v 0|) (|v 1|)
    have hM_rad : |M - 2| ≤ 1 / 4 :=
      le_trans (le_max_left (|M - 2|) (|v 2|)) (le_of_eq hd_v)
    have hM_lo : 7 / 4 ≤ M := by linarith [(abs_le.mp hM_rad).1]
    have hM_hi : M ≤ 9 / 4 := by linarith [(abs_le.mp hM_rad).2]
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have hβ_in_Sin : ∀ q : R3,
        1 / 4 < plTorusDist q → plTorusDist q ≤ 9 / 32 → q ∉ shellPieceAnn →
        β_in q ∈ S_in := by
      intro q hq_gt hq_le hq_not_ann
      have hq_sh : q ∈ plTorusShell (1 / 4) (5 / 16) := ⟨le_of_lt hq_gt, by linarith⟩
      have hβ_VO : β_in q ∈ V_out \ O_sub := hMaps_βin hq_sh
      have hβ_not_Nin : β_in q ∉ N_in := by
        intro hNin
        have hbdry : q ∈ plTorusBdry (1 / 4) := (hProp_βin q hq_sh).mp ⟨hNin, hβ_VO.2⟩
        have hd_q : plTorusDist q = 1 / 4 := hbdry
        linarith
      refine ⟨⟨hInOin_βin q hq_sh, hβ_not_Nin⟩, ?_⟩
      rintro ⟨w, ⟨hw_ann, hw_le⟩, hEq⟩
      have hw_sh : w ∈ plTorusShell (1 / 4) (5 / 16) := ⟨hw_ann.1.1, by linarith⟩
      have hGw : G_ann w = β_in w := hCol_ann_in w (hSub_ann_wide hw_ann) hw_le
      have hqw : q = w := hInj_βin hq_sh hw_sh (hGw ▸ hEq).symm
      exact hq_not_ann (hqw ▸ hw_ann)
    by_cases hEast : 0 ≤ v 0 ∧ |v 1| ≤ 1
    · have hv0_eq_M : v 0 = M := hDomCoord0 hEast.1 hEast.2 (by linarith)
      have hv0_pos : 0 < v 0 := by linarith
      have hv1_ge : 1 / 4 ≤ |v 1| := by
        rcases hv_tube.2 with h0_le | h1_ge
        · linarith
        · exact h1_ge
      let s₁ : ℝ := if 0 ≤ v 1 then 1 else -1
      let v_in : ℝ → R3 := fun t =>
        BraidClosure.mkR3 (2 + (1 + t) * (v 0 - 2)) (v 1 + s₁ * t) ((1 + t) * v 2)
      have hv_in0 : v_in 0 = v :=
        hR3_ext (by change 2 + (1 + 0) * (v 0 - 2) = v 0; ring)
          ((hAbsShiftOut (v 1) 0 le_rfl).1 rfl)
          (by change (1 + 0) * v 2 = v 2; ring)
      have hCont_vin : Continuous v_in :=
        hCont_mkR3
          (continuous_const.add ((continuous_const.add continuous_id).mul continuous_const))
          (continuous_const.add (continuous_const.mul continuous_id))
          ((continuous_const.add continuous_id).mul continuous_const)
      have hv_in_dist : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8),
          plTorusDist (v_in t) = (1 + t) * (1 / 4) ∧
          |(v_in t) 1| = |v 1| + t := by
        intro t ht
        have h1t_nonneg : 0 ≤ 1 + t := by linarith [ht.1]
        have hy1_abs : |(v_in t) 1| = |v 1| + t :=
          (hAbsShiftOut (v 1) t ht.1).2 (by linarith)
        have hterm_le : |(1 + t) * (v 0 - 2)| ≤ 9 / 32 := by
          rw [abs_mul, abs_of_nonneg h1t_nonneg, hv0_eq_M]
          nlinarith [ht.2]
        have hc0_lo : 55 / 32 ≤ 2 + (1 + t) * (v 0 - 2) := by
          linarith [(abs_le.mp hterm_le).1]
        have hmax_t : max (|(v_in t) 0|) (|(v_in t) 1|) = 2 + (1 + t) * (v 0 - 2) := by
          change max (|2 + (1 + t) * (v 0 - 2)|) (|(v_in t) 1|) = 2 + (1 + t) * (v 0 - 2)
          rw [abs_of_nonneg (by linarith), hy1_abs]
          exact max_eq_left (by linarith [hEast.2, ht.2])
        have hd_t : plTorusDist (v_in t) = (1 + t) * (1 / 4) := by
          unfold plTorusDist
          rw [hmax_t, show 2 + (1 + t) * (v 0 - 2) - 2 = (1 + t) * (v 0 - 2) by ring]
          change max (|(1 + t) * (v 0 - 2)|) (|(1 + t) * v 2|) = (1 + t) * (1 / 4)
          rw [abs_mul, abs_mul, abs_of_nonneg h1t_nonneg, hv0_eq_M,
            ← mul_max_of_nonneg _ _ h1t_nonneg]
          change (1 + t) * plTorusDist v = (1 + t) * (1 / 4)
          rw [hd_v]
        exact ⟨hd_t, hy1_abs⟩
      have hCont_γ : ContinuousOn (fun t => β_in (v_in t)) (Set.Icc 0 (1 / 8)) :=
        hOri_βin.1.comp hCont_vin.continuousOn (fun t ht => by
          obtain ⟨hd_t, _⟩ := hv_in_dist t ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hγ0 : β_in (v_in 0) = b_in v := by rw [hv_in0, hEq_βin v hv_bdry]
      rw [← hγ0]
      refine hCurveClosure (by norm_num : (0 : ℝ) < 1 / 8) hCont_γ ?_
      intro t ht
      obtain ⟨hd_t, hy1_abs⟩ := hv_in_dist t ⟨le_of_lt ht.1, ht.2⟩
      refine hβ_in_Sin (v_in t) (by linarith [ht.1]) (by linarith [ht.2]) ?_
      intro hann
      have hle14 : |(v_in t) 1| ≤ 1 / 4 := hann.2.2
      linarith [hv1_ge, ht.1]
    · let c : ℝ → ℝ := fun t => (2 + (1 + t) * (M - 2)) / M
      let v_in : ℝ → R3 := fun t =>
        BraidClosure.mkR3 (c t * v 0) (c t * v 1) ((1 + t) * v 2)
      have hc0 : c 0 = 1 := by
        dsimp only [c]
        rw [show 2 + (1 + (0 : ℝ)) * (M - 2) = M by ring, div_self hM_ne]
      have hv_in0 : v_in 0 = v :=
        hR3_ext (by change c 0 * v 0 = v 0; rw [hc0, one_mul])
          (by change c 0 * v 1 = v 1; rw [hc0, one_mul])
          (by change (1 + 0) * v 2 = v 2; ring)
      have hCont_c : Continuous c :=
        ((continuous_const.add ((continuous_const.add continuous_id).mul continuous_const))).div_const M
      have hCont_vin : Continuous v_in :=
        hCont_mkR3 (hCont_c.mul continuous_const) (hCont_c.mul continuous_const)
          ((continuous_const.add continuous_id).mul continuous_const)
      have hv_in_props : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8),
          plTorusDist (v_in t) = (1 + t) * (1 / 4) ∧ 1 / 2 < c t := by
        intro t ht
        have h1t_nonneg : 0 ≤ 1 + t := by linarith [ht.1]
        have hterm_le : |(1 + t) * (M - 2)| ≤ 9 / 32 := by
          rw [abs_mul, abs_of_nonneg h1t_nonneg]
          nlinarith [ht.2]
        have hnum_lo : 55 / 32 ≤ 2 + (1 + t) * (M - 2) := by
          linarith [(abs_le.mp hterm_le).1]
        have hc_gt_half : 1 / 2 < c t := by
          dsimp only [c]
          rw [lt_div_iff₀ hM_pos]
          linarith
        have hc_pos : 0 < c t := by linarith
        have hmax_t : max (|(v_in t) 0|) (|(v_in t) 1|) = 2 + (1 + t) * (M - 2) := by
          change max (|c t * v 0|) (|c t * v 1|) = 2 + (1 + t) * (M - 2)
          rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
          exact div_mul_cancel₀ _ hM_ne
        have hd_t : plTorusDist (v_in t) = (1 + t) * (1 / 4) := by
          unfold plTorusDist
          rw [hmax_t, show 2 + (1 + t) * (M - 2) - 2 = (1 + t) * (M - 2) by ring]
          change max (|(1 + t) * (M - 2)|) (|(1 + t) * v 2|) = (1 + t) * (1 / 4)
          rw [abs_mul, abs_mul, abs_of_nonneg h1t_nonneg, ← mul_max_of_nonneg _ _ h1t_nonneg]
          change (1 + t) * plTorusDist v = (1 + t) * (1 / 4)
          rw [hd_v]
        exact ⟨hd_t, hc_gt_half⟩
      have hCont_γ : ContinuousOn (fun t => β_in (v_in t)) (Set.Icc 0 (1 / 8)) :=
        hOri_βin.1.comp hCont_vin.continuousOn (fun t ht => by
          obtain ⟨hd_t, _⟩ := hv_in_props t ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hγ0 : β_in (v_in 0) = b_in v := by rw [hv_in0, hEq_βin v hv_bdry]
      rw [← hγ0]
      refine hCurveClosure (by norm_num : (0 : ℝ) < 1 / 8) hCont_γ ?_
      intro t ht
      obtain ⟨hd_t, hc_gt⟩ := hv_in_props t ⟨le_of_lt ht.1, ht.2⟩
      have hc_pos : 0 < c t := by linarith
      refine hβ_in_Sin (v_in t) (by linarith [ht.1]) (by linarith [ht.2]) ?_
      intro hann
      by_cases hv0_nonneg : 0 ≤ v 0
      · have hv1_gt1 : 1 < |v 1| := not_le.mp fun hle => hEast ⟨hv0_nonneg, hle⟩
        have hle14 : |c t * v 1| ≤ 1 / 4 := hann.2.2
        rw [abs_mul, abs_of_pos hc_pos] at hle14
        nlinarith
      · have hv0_neg : v 0 < 0 := not_le.mp hv0_nonneg
        have hge0 : 0 ≤ c t * v 0 := hann.2.1
        nlinarith

  have hReg_ball : W_ball ⊆ closure (interior W_ball) := by
    rw [hInt_ball]
    intro y hy_ball
    by_cases hy_disk : y ∈ K_disk
    · 
      rcases hy_disk with ⟨u, hu_disk, rfl⟩
      let M : ℝ := max (|u 0|) (|u 1|)
      have hrad_le : |M - 2| ≤ 1 / 8 := hu_disk.2.1
      have hrad_not_lt : ¬ (|M - 2| < 1 / 8) := fun hlt =>
        hy_ball.2 ⟨u, ⟨hu_disk, hlt⟩, rfl⟩
      have hrad_eq : |M - 2| = 1 / 8 := le_antisymm hrad_le (not_lt.mp hrad_not_lt)
      have hM_lo : 15 / 8 ≤ M := by linarith [(abs_le.mp hrad_le).1]
      have hM_hi : M ≤ 17 / 8 := by linarith [(abs_le.mp hrad_le).2]
      have hM_pos : 0 < M := by linarith
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      have hd_u : plTorusDist u = u 2 :=
        hDist_fat u (hSub_wide_fat (hSub_disk_wide hu_disk))
      have hu2_lo : 1 / 4 ≤ u 2 := by linarith [hu_disk.1.1.1]
      have hu2_hi : u 2 ≤ 1 / 2 := by linarith [hu_disk.1.1.2]
      let z_cush : ℝ → ℝ := fun t => (1 - t) * u 2 + (3 / 8) * t
      have hz_bounds : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 128),
          1 / 4 + t / 8 ≤ z_cush t ∧ z_cush t ≤ 1 / 2 - t / 8 := by
        intro t ht
        have h1t : 0 ≤ 1 - t := by linarith [ht.2]
        dsimp only [z_cush]
        exact ⟨by nlinarith [ht.1], by nlinarith [ht.1]⟩
      have hGwide_in_Uint : ∀ q ∈ shellPieceDiskWide,
          1 / 4 < plTorusDist q → plTorusDist q < 1 / 2 →
          q ∉ shellPieceAnn → 1 / 8 < |max (|q 0|) (|q 1|) - 2| →
          G_disk_wide q ∈ U_int := by
        intro q hq_wide hq_gt hq_lt hq_not_ann hq_rad_gt
        have hGq_tube : G_disk_wide q ∈ W_tube :=
          hImg_Gwide (Set.mem_image_of_mem G_disk_wide hq_wide)
        have hGq_Oin : G_disk_wide q ∈ O_in := by
          by_contra hnot
          have hbdry : q ∈ plTorusBdry (1 / 2) :=
            (hProp_Gwide_out q hq_wide).mp ⟨hGq_tube.1.1, hnot⟩
          have hd_q : plTorusDist q = 1 / 2 := hbdry
          linarith
        have hGq_not_Nin : G_disk_wide q ∉ N_in := by
          intro hNin
          have hbdry : q ∈ plTorusBdry (1 / 4) :=
            (hProp_Gwide_in q hq_wide).mp ⟨hNin, hGq_tube.1.2⟩
          have hd_q : plTorusDist q = 1 / 4 := hbdry
          linarith
        have hGq_not_ann : G_disk_wide q ∉ G_ann '' shellPieceAnn := by
          rintro ⟨v, hv_ann, hEq⟩
          by_cases hv_lt : |v 1| < 1 / 4
          · exact hGq_tube.2 ⟨v, ⟨hv_ann, hv_lt⟩, hEq⟩
          · have hv_AT : v ∈ shellPieceAnn ∩ shellPieceTube :=
              ⟨hv_ann, hv_ann.1, Or.inr (not_lt.mp hv_lt)⟩
            have hq_AD : q ∈ shellPieceAnn ∩ shellPieceDiskWide :=
              hProp_Gwide_lat q hq_wide (hEq ▸ Set.mem_image_of_mem G_ann hv_AT)
            exact hq_not_ann hq_AD.1
        have hGq_int : G_disk_wide q ∈ interior W_tube := by
          rw [hInt_tube]
          exact ⟨⟨hGq_Oin, hGq_not_Nin⟩, hGq_not_ann⟩
        refine ⟨hGq_int, ?_⟩
        rintro ⟨v, hv_disk, hEq⟩
        have hqv : q = v := hInj_Gwide hq_wide (hSub_disk_wide hv_disk) hEq.symm
        have hrad_v : |max (|v 0|) (|v 1|) - 2| ≤ 1 / 8 := hv_disk.2.1
        rw [← hqv] at hrad_v
        linarith
      by_cases hEast : 0 ≤ u 0 ∧ |u 1| ≤ 1
      · have hu0_eq_M : u 0 = M := hDomCoord0 hEast.1 hEast.2 (by linarith)
        have hu0_pos : 0 < u 0 := by linarith
        have hu0_rad : |u 0 - 2| = 1 / 8 := by rwa [hu0_eq_M]
        have hu1_ge : 1 / 4 ≤ |u 1| := by
          rcases hu_disk.1.2 with h0_le | h1_ge
          · linarith
          · exact h1_ge
        let s₁ : ℝ := if 0 ≤ u 1 then 1 else -1
        let w : ℝ → R3 := fun t =>
          BraidClosure.mkR3 (2 + (1 + 8 * t) * (u 0 - 2)) (u 1 + s₁ * t) (z_cush t)
        have hw0 : w 0 = u :=
          hR3_ext (by change 2 + (1 + 8 * 0) * (u 0 - 2) = u 0; ring)
            ((hAbsShiftOut (u 1) 0 le_rfl).1 rfl)
            (by change (1 - 0) * u 2 + (3 / 8) * 0 = u 2; ring)
        have hCont_w : Continuous w :=
          hCont_mkR3
            (continuous_const.add
              ((continuous_const.add (continuous_const.mul continuous_id)).mul continuous_const))
            (continuous_const.add (continuous_const.mul continuous_id))
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_const.mul continuous_id))
        have hw_props : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 128),
            w t ∈ shellPieceDiskWide ∧
            plTorusDist (w t) = z_cush t ∧
            |max (|(w t) 0|) (|(w t) 1|) - 2| = 1 / 8 + t ∧
            |(w t) 1| = |u 1| + t := by
          intro t ht
          obtain ⟨hz_lo, hz_hi⟩ := hz_bounds t ht
          have h18t_pos : 0 < 1 + 8 * t := by linarith [ht.1]
          have hy1_abs : |(w t) 1| = |u 1| + t :=
            (hAbsShiftOut (u 1) t ht.1).2 (by linarith)
          have hterm_abs : |(1 + 8 * t) * (u 0 - 2)| = 1 / 8 + t := by
            rw [abs_mul, abs_of_pos h18t_pos, hu0_rad]
            ring
          have hterm_le : |(1 + 8 * t) * (u 0 - 2)| ≤ 17 / 128 := by
            rw [hterm_abs]
            linarith [ht.2]
          have hc0_lo : 239 / 128 ≤ 2 + (1 + 8 * t) * (u 0 - 2) := by
            linarith [(abs_le.mp hterm_le).1]
          have hmax_t : max (|(w t) 0|) (|(w t) 1|) = 2 + (1 + 8 * t) * (u 0 - 2) := by
            change max (|2 + (1 + 8 * t) * (u 0 - 2)|) (|(w t) 1|) = 2 + (1 + 8 * t) * (u 0 - 2)
            rw [abs_of_nonneg (by linarith), hy1_abs]
            exact max_eq_left (by linarith [hEast.2, ht.2])
          have hrad_t : |max (|(w t) 0|) (|(w t) 1|) - 2| = 1 / 8 + t := by
            rw [hmax_t, show 2 + (1 + 8 * t) * (u 0 - 2) - 2 = (1 + 8 * t) * (u 0 - 2) by ring,
              hterm_abs]
          have hd_t : plTorusDist (w t) = z_cush t := by
            unfold plTorusDist
            rw [hrad_t]
            change max (1 / 8 + t) (|z_cush t|) = z_cush t
            rw [abs_of_nonneg (by linarith : 0 ≤ z_cush t)]
            exact max_eq_right (by linarith [ht.2])
          have hw_wide : w t ∈ shellPieceDiskWide :=
            ⟨⟨⟨by linarith [ht.1], by linarith [ht.1]⟩,
              Or.inr (by rw [hy1_abs]; linarith [ht.1])⟩,
              by rw [hrad_t]; linarith [ht.2],
              by change 0 ≤ z_cush t; linarith [ht.1]⟩
          exact ⟨hw_wide, hd_t, hrad_t, hy1_abs⟩
        have hCont_γ : ContinuousOn (fun t => G_disk_wide (w t)) (Set.Icc 0 (1 / 128)) :=
          hPA_Gwide.1.comp hCont_w.continuousOn (fun t ht => (hw_props t ht).1)
        have hγ0 : G_disk_wide (w 0) = G_disk_wide u := by rw [hw0]
        rw [← hγ0]
        refine hCurveClosure (by norm_num : (0 : ℝ) < 1 / 128) hCont_γ ?_
        intro t ht
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) (1 / 128) := ⟨le_of_lt ht.1, ht.2⟩
        obtain ⟨hw_wide, hd_t, hrad_t, hy1_abs⟩ := hw_props t ht_Icc
        obtain ⟨hz_lo, hz_hi⟩ := hz_bounds t ht_Icc
        refine hGwide_in_Uint (w t) hw_wide (by linarith [ht.1]) (by linarith [ht.1]) ?_
          (by rw [hrad_t]; linarith [ht.1])
        intro hann
        have hle14 : |(w t) 1| ≤ 1 / 4 := hann.2.2
        linarith [hu1_ge, ht.1]
      · let c : ℝ → ℝ := fun t => (2 + (1 + 8 * t) * (M - 2)) / M
        let w : ℝ → R3 := fun t =>
          BraidClosure.mkR3 (c t * u 0) (c t * u 1) (z_cush t)
        have hc0 : c 0 = 1 := by
          dsimp only [c]
          rw [show 2 + (1 + 8 * (0 : ℝ)) * (M - 2) = M by ring, div_self hM_ne]
        have hw0 : w 0 = u :=
          hR3_ext (by change c 0 * u 0 = u 0; rw [hc0, one_mul])
            (by change c 0 * u 1 = u 1; rw [hc0, one_mul])
            (by change (1 - 0) * u 2 + (3 / 8) * 0 = u 2; ring)
        have hCont_c : Continuous c :=
          ((continuous_const.add
            ((continuous_const.add (continuous_const.mul continuous_id)).mul
              continuous_const))).div_const M
        have hCont_w : Continuous w :=
          hCont_mkR3 (hCont_c.mul continuous_const) (hCont_c.mul continuous_const)
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_const.mul continuous_id))
        have hw_props : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 128),
            w t ∈ shellPieceDiskWide ∧
            plTorusDist (w t) = z_cush t ∧
            |max (|(w t) 0|) (|(w t) 1|) - 2| = 1 / 8 + t ∧
            w t ∉ shellPieceAnn := by
          intro t ht
          obtain ⟨hz_lo, hz_hi⟩ := hz_bounds t ht
          have h18t_pos : 0 < 1 + 8 * t := by linarith [ht.1]
          have hterm_abs : |(1 + 8 * t) * (M - 2)| = 1 / 8 + t := by
            rw [abs_mul, abs_of_pos h18t_pos, hrad_eq]
            ring
          have hterm_le : |(1 + 8 * t) * (M - 2)| ≤ 17 / 128 := by
            rw [hterm_abs]
            linarith [ht.2]
          have hnum_lo : 239 / 128 ≤ 2 + (1 + 8 * t) * (M - 2) := by
            linarith [(abs_le.mp hterm_le).1]
          have hc_gt_half : 1 / 2 < c t := by
            dsimp only [c]
            rw [lt_div_iff₀ hM_pos]
            linarith
          have hc_pos : 0 < c t := by linarith
          have hmax_t : max (|(w t) 0|) (|(w t) 1|) = 2 + (1 + 8 * t) * (M - 2) := by
            change max (|c t * u 0|) (|c t * u 1|) = 2 + (1 + 8 * t) * (M - 2)
            rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ (le_of_lt hc_pos)]
            exact div_mul_cancel₀ _ hM_ne
          have hrad_t : |max (|(w t) 0|) (|(w t) 1|) - 2| = 1 / 8 + t := by
            rw [hmax_t, show 2 + (1 + 8 * t) * (M - 2) - 2 = (1 + 8 * t) * (M - 2) by ring,
              hterm_abs]
          have hd_t : plTorusDist (w t) = z_cush t := by
            unfold plTorusDist
            rw [hrad_t]
            change max (1 / 8 + t) (|z_cush t|) = z_cush t
            rw [abs_of_nonneg (by linarith : 0 ≤ z_cush t)]
            exact max_eq_right (by linarith [ht.2])
          have hTube_not_ann : ((w t) 0 ≤ 0 ∨ 1 / 4 ≤ |(w t) 1|) ∧ w t ∉ shellPieceAnn := by
            by_cases hu0_nonneg : 0 ≤ u 0
            · have hu1_gt1 : 1 < |u 1| := not_le.mp fun hle => hEast ⟨hu0_nonneg, hle⟩
              have hy1_gt : 1 / 2 < |(w t) 1| := by
                change 1 / 2 < |c t * u 1|
                rw [abs_mul, abs_of_pos hc_pos]
                nlinarith
              exact ⟨Or.inr (by linarith), fun hann => by linarith [hann.2.2]⟩
            · have hu0_neg : u 0 < 0 := not_le.mp hu0_nonneg
              have hx0_neg : (w t) 0 < 0 := mul_neg_of_pos_of_neg hc_pos hu0_neg
              exact ⟨Or.inl (le_of_lt hx0_neg), fun hann => by linarith [hann.2.1]⟩
          have hw_wide : w t ∈ shellPieceDiskWide :=
            ⟨⟨⟨by linarith [ht.1], by linarith [ht.1]⟩, hTube_not_ann.1⟩,
              by rw [hrad_t]; linarith [ht.2],
              by change 0 ≤ z_cush t; linarith [ht.1]⟩
          exact ⟨hw_wide, hd_t, hrad_t, hTube_not_ann.2⟩
        have hCont_γ : ContinuousOn (fun t => G_disk_wide (w t)) (Set.Icc 0 (1 / 128)) :=
          hPA_Gwide.1.comp hCont_w.continuousOn (fun t ht => (hw_props t ht).1)
        have hγ0 : G_disk_wide (w 0) = G_disk_wide u := by rw [hw0]
        rw [← hγ0]
        refine hCurveClosure (by norm_num : (0 : ℝ) < 1 / 128) hCont_γ ?_
        intro t ht
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) (1 / 128) := ⟨le_of_lt ht.1, ht.2⟩
        obtain ⟨hw_wide, hd_t, hrad_t, hnot_ann⟩ := hw_props t ht_Icc
        obtain ⟨hz_lo, hz_hi⟩ := hz_bounds t ht_Icc
        exact hGwide_in_Uint (w t) hw_wide (by linarith [ht.1]) (by linarith [ht.1])
          hnot_ann (by rw [hrad_t]; linarith [ht.1])
    · 
      by_cases hy_int_tube : y ∈ interior W_tube
      · exact subset_closure ⟨hy_int_tube, hy_disk⟩
      · have hy_fr_tube : y ∈ W_tube \ interior W_tube := ⟨hy_ball.1, hy_int_tube⟩
        rw [hFr_tube] at hy_fr_tube
        rcases hy_fr_tube with ((⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨u, ⟨hu_ann, hu_tube⟩, rfl⟩)
        · exact hHelper_out u hu hy_disk
        · exact hHelper_in v hv hy_disk
        · 
          have hu_annW : u ∈ shellPieceAnnWide := hSub_ann_wide hu_ann
          rcases eq_or_lt_of_le hu_ann.1.2 with hd_half | hd_lt_half
          · have hbdry : u ∈ plTorusBdry (1 / 2) := hd_half
            have hEq : G_ann u = b_out u := by
              rw [hCol_ann_out u hu_annW (by linarith), hEq_βout u hbdry]
            rw [hEq] at hy_disk ⊢
            exact hHelper_out u ⟨hu_tube, hbdry⟩ hy_disk
          · rcases eq_or_lt_of_le hu_ann.1.1 with hd_quarter | hd_gt_quarter
            · have hbdry : u ∈ plTorusBdry (1 / 4) := hd_quarter.symm
              have hEq : G_ann u = b_in u := by
                rw [hCol_ann_in u hu_annW (by linarith), hEq_βin u hbdry]
              rw [hEq] at hy_disk ⊢
              exact hHelper_in u ⟨hu_tube, hbdry⟩ hy_disk
            · refine hClosureDiffClosed ?_ hClosed_Kdisk hy_disk
              let M : ℝ := max (|u 0|) (|u 1|)
              have hM_rad : |M - 2| ≤ 1 / 2 :=
                le_trans (le_max_left _ _) (le_of_lt hd_lt_half)
              have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp hM_rad).1]
              have hu0_eq_M : u 0 = M :=
                hDomCoord0 hu_ann.2.1 (by linarith [hu_ann.2.2]) hM_lo
              have hu0_ge : 3 / 2 ≤ u 0 := by linarith
              have hu1_ge : 1 / 4 ≤ |u 1| := by
                rcases hu_tube.2 with h0_le | h1_ge
                · linarith
                · exact h1_ge
              have hu1_eq : |u 1| = 1 / 4 := le_antisymm hu_ann.2.2 hu1_ge
              let s₁ : ℝ := if 0 ≤ u 1 then 1 else -1
              let u_lat : ℝ → R3 := fun t =>
                BraidClosure.mkR3 (u 0) (u 1 + s₁ * t) (u 2)
              have hu_lat0 : u_lat 0 = u :=
                hR3_ext rfl ((hAbsShiftOut (u 1) 0 le_rfl).1 rfl) rfl
              have hCont_ulat : Continuous u_lat :=
                hCont_mkR3 continuous_const
                  (continuous_const.add (continuous_const.mul continuous_id))
                  continuous_const
              have hu_lat_props : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 16),
                  u_lat t ∈ shellPieceAnnWide ∧
                  plTorusDist (u_lat t) = plTorusDist u ∧
                  |(u_lat t) 1| = 1 / 4 + t := by
                intro t ht
                have hy1_abs : |(u_lat t) 1| = 1 / 4 + t := by
                  change |u 1 + (if 0 ≤ u 1 then (1 : ℝ) else -1) * t| = 1 / 4 + t
                  rw [(hAbsShiftOut (u 1) t ht.1).2 (by linarith), hu1_eq]
                have hmax_t : max (|(u_lat t) 0|) (|(u_lat t) 1|) = M := by
                  change max (|u 0|) (|(u_lat t) 1|) = M
                  rw [abs_of_nonneg (by linarith : 0 ≤ u 0), hy1_abs, ← hu0_eq_M]
                  exact max_eq_left (by linarith [ht.2])
                have hd_t : plTorusDist (u_lat t) = plTorusDist u := by
                  unfold plTorusDist
                  rw [hmax_t]
                  rfl
                have hWide : u_lat t ∈ shellPieceAnnWide :=
                  ⟨⟨by linarith, by linarith⟩, by change 0 ≤ u 0; linarith,
                    by rw [hy1_abs]; linarith [ht.2]⟩
                exact ⟨hWide, hd_t, hy1_abs⟩
              have hCont_γ : ContinuousOn (fun t => G_ann (u_lat t)) (Set.Icc 0 (1 / 16)) :=
                hOri_ann.1.comp hCont_ulat.continuousOn (fun t ht => (hu_lat_props t ht).1)
              have hγ0 : G_ann (u_lat 0) = G_ann u := by rw [hu_lat0]
              rw [← hγ0]
              refine hCurveClosure (by norm_num : (0 : ℝ) < 1 / 16) hCont_γ ?_
              intro t ht
              obtain ⟨hWide, hd_t, hy1_abs⟩ := hu_lat_props t ⟨le_of_lt ht.1, ht.2⟩
              rw [hInt_tube]
              have hGt_VO : G_ann (u_lat t) ∈ V_out \ O_sub :=
                hImg_ann_wide (Set.mem_image_of_mem G_ann hWide)
              have hGt_Oin : G_ann (u_lat t) ∈ O_in := by
                by_contra hnot
                have hbdry : u_lat t ∈ plTorusBdry (1 / 2) :=
                  (hProp_ann_out (u_lat t) hWide).mp ⟨hGt_VO.1, hnot⟩
                have hd_eq : plTorusDist (u_lat t) = 1 / 2 := hbdry
                linarith
              have hGt_not_Nin : G_ann (u_lat t) ∉ N_in := by
                intro hNin
                have hbdry : u_lat t ∈ plTorusBdry (1 / 4) :=
                  (hProp_ann_in (u_lat t) hWide).mp ⟨hNin, hGt_VO.2⟩
                have hd_eq : plTorusDist (u_lat t) = 1 / 4 := hbdry
                linarith
              refine ⟨⟨hGt_Oin, hGt_not_Nin⟩, ?_⟩
              rintro ⟨w, hw_ann, hEq⟩
              have htw : u_lat t = w :=
                hInj_ann_wide hWide (hSub_ann_wide hw_ann) hEq.symm
              have hle14 : |(u_lat t) 1| ≤ 1 / 4 := htw ▸ hw_ann.2.2
              linarith [ht.1]

  
  have hReg_exc :
      W_tube \ (F_fat '' interior diskCutSlab0) ⊆
        closure (interior (W_tube \ (F_fat '' interior diskCutSlab0))) := by
    rwa [hExc_eq]
  obtain ⟨hComp_ball_raw, cells_ball, hPart_ball_raw⟩ :=
    hPAOpen.2.2.2 W_tube diskCutFatBox diskCutSlab0 cells_tube L_slab0 F_fat
      hComp_tube hPart_tube hComp_fat hPA_fat hInj_fat
      hComp_slab0 hSub_slab0 hPart_slab0 hReg_exc
  rw [hExc_eq] at hComp_ball_raw hPart_ball_raw
  exact ⟨hPA_disk, cells_ball, hComp_ball_raw, hPart_ball_raw, hFr_ball⟩


theorem tube_collar_peel_and_disk_cut_assembly (hPAOpen : PAOpenAndSubPartitionProp)
    (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (b_out b_in : R3 → R3)
    (σ_ori : ℝ)
    (β_out β_in G_ann : R3 → R3)
    (cells_tube : List PolyCell3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hFr_W : (V_out \ O_sub) \ interior (V_out \ O_sub) = (V_out \ O_in) ∪ (N_in \ O_sub))
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hPA_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hInj_out : Set.InjOn b_out (plTorusShell (1 / 2) (3 / 4)))
    (hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2))
    (hDisj_out : Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))))
    (hPA_in : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b_in)
    (hInj_in : Set.InjOn b_in (plSolidTorus (1 / 4)))
    (hImg_in : b_in '' plSolidTorus (1 / 4) = N_in)
    (hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4))
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hEq_βout : ∀ u ∈ plTorusBdry (1 / 2), β_out u = b_out u)
    (hProp_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hAvoid_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∉ N_in)
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hEq_βin : ∀ v ∈ plTorusBdry (1 / 4), β_in v = b_in v)
    (hProp_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ N_in \ O_sub ↔ v ∈ plTorusBdry (1 / 4))
    (hInOin_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ O_in)
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hPA_ann : IsPiecewiseAffineMapOn shellPieceAnn G_ann)
    (hOri_ann : HasOrientedPAOn σ_ori shellPieceAnnWide G_ann)
    (hInj_ann_wide : Set.InjOn G_ann shellPieceAnnWide)
    (hImg_ann_wide : G_ann '' shellPieceAnnWide ⊆ V_out \ O_sub)
    (hProp_ann_out : ∀ u ∈ shellPieceAnnWide, G_ann u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hProp_ann_in : ∀ u ∈ shellPieceAnnWide, G_ann u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4))
    (hCol_ann_out : ∀ u ∈ shellPieceAnnWide, 15 / 32 ≤ plTorusDist u → G_ann u = β_out u)
    (hCol_ann_in : ∀ v ∈ shellPieceAnnWide, plTorusDist v ≤ 9 / 32 → G_ann v = β_in v)
    (hComp_tube : IsCompact
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})))
    (hPart_tube : IsPolyCellPartition
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) cells_tube)
    (hMan_tube : IsPLManifoldWithBdry3
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})))
    (hInt_tube : interior
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) =
      (O_in \ N_in) \ (G_ann '' shellPieceAnn))
    (hFr_tube :
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) \
        interior ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) =
      ((b_out '' (shellPieceTube ∩ plTorusBdry (1 / 2))) ∪
        (b_in '' (shellPieceTube ∩ plTorusBdry (1 / 4)))) ∪
      (G_ann '' (shellPieceAnn ∩ shellPieceTube))) :
    let W_tube : Set R3 :=
      (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})
    ∃ (β_tube β_tube_inv Θ_disk Θ_disk_inv R_core : R3 → R3)
      (C_col M_core O_B_core : Set R3) (cells_core : List PolyCell3),
      IsCompact C_col ∧
      IsPLHomeoOn C_col (β_tube '' C_col) β_tube β_tube_inv ∧
      β_tube '' C_col ⊆ W_tube ∧
      IsPLHomeoOn cubeBox316 shellPieceDiskWide316 Θ_disk Θ_disk_inv ∧
      IsPiecewiseAffineMapOn shellPieceDiskWide Θ_disk_inv ∧
      (∀ w ∈ cubeBox316, max (|(Θ_disk w) 0|) (|(Θ_disk w) 1|) - 2 = w 2) ∧
      (∀ w ∈ cubeBox316, 3 / 8 ≤ max (|w 0|) (|w 1|) → Θ_disk w ∈ C_col) ∧
      (∃ U_trough : Set R3,
        IsOpen U_trough ∧
        (∀ w ∈ cubeBox316, max (|w 0|) (|w 1|) = 1 / 2 → |w 2| < 1 / 16 →
          β_tube (Θ_disk w) ∈ U_trough) ∧
        U_trough ⊆ (fun w => β_tube (Θ_disk w)) ''
          {w : R3 | w ∈ cubeBox316 ∧ 3 / 8 ≤ max (|w 0|) (|w 1|)}) ∧
      (∀ u ∈ shellPieceDiskWide316,
        max (|(Θ_disk_inv u) 0|) (|(Θ_disk_inv u) 1|) = 1 ↔
          u ∈ (plTorusBdry (1 / 2) ∪ plTorusBdry (1 / 4)) ∪ shellPieceAnn) ∧
      (∀ u ∈ shellPieceDiskWide316 ∩ plTorusBdry (1 / 2), β_tube u = b_out u) ∧
      (∀ v ∈ shellPieceDiskWide316 ∩ plTorusBdry (1 / 4), β_tube v = b_in v) ∧
      (∀ u ∈ shellPieceAnn ∩ shellPieceDiskWide316, β_tube u = G_ann u) ∧
      (∀ w ∈ cubeFrame316, β_tube (Θ_disk w) ∈ V_out \ O_in ↔ Θ_disk w ∈ plTorusBdry (1 / 2)) ∧
      (∀ w ∈ cubeFrame316, β_tube (Θ_disk w) ∈ N_in \ O_sub ↔ Θ_disk w ∈ plTorusBdry (1 / 4)) ∧
      (∀ w ∈ cubeFrame316,
        β_tube (Θ_disk w) ∈ G_ann '' (shellPieceAnn ∩ shellPieceTube) ↔
          Θ_disk w ∈ shellPieceAnn) ∧
      IsCompact M_core ∧
      IsPolyCellPartition M_core cells_core ∧
      IsPLManifoldWithBdry3 M_core ∧
      M_core ⊆ W_tube ∧
      (∀ y ∈ M_core,
        y ∉ V_out \ O_in ∧
        y ∉ N_in \ O_sub ∧
        y ∉ G_ann '' (shellPieceAnn ∩ shellPieceTube)) ∧
      (∀ w ∈ cubeFrame316, β_tube (Θ_disk w) ∈ M_core ↔ max (|w 0|) (|w 1|) = 1 / 2) ∧
      ContinuousOn R_core W_tube ∧
      Set.MapsTo R_core W_tube M_core ∧
      IsOpen O_B_core ∧
      ContinuousOn (R_core ∘ meridionalLoop2 b_out b_in G_ann) (Set.Icc (0 : ℝ) 1) ∧
      (R_core ∘ meridionalLoop2 b_out b_in G_ann) 0 =
        (R_core ∘ meridionalLoop2 b_out b_in G_ann) 1 ∧
      Set.MapsTo (R_core ∘ meridionalLoop2 b_out b_in G_ann) (Set.Icc (0 : ℝ) 1)
        (O_B_core ∩ (M_core \ interior M_core)) ∧
      ¬ IsNullhomotopicLoopIn (O_B_core ∩ (M_core \ interior M_core))
          (R_core ∘ meridionalLoop2 b_out b_in G_ann) ∧
      O_B_core ∩ (M_core \ interior M_core) =
        (fun z : R3 => β_tube (Θ_disk (BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2)))) ''
          cylStrip116 ∧
      (∀ η ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∃ cells_rim : List PolyCell3, IsPolyCellPartition (cubeRimShell η) cells_rim) ∧
      (∃ cells_in532 : List PolyCell3,
        IsPolyCellPartition {w : R3 | w ∈ cubeBox532 ∧ max (|w 0|) (|w 1|) ≤ 1 / 2} cells_in532) ∧
      (∀ G_disk_wide : R3 → R3,
        IsPiecewiseAffineMapOn shellPieceDiskWide G_disk_wide →
        Set.InjOn G_disk_wide shellPieceDiskWide →
        G_disk_wide '' shellPieceDiskWide ⊆ W_tube →
        (∀ u ∈ shellPieceDiskWide, G_disk_wide u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2)) →
        (∀ u ∈ shellPieceDiskWide, G_disk_wide u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4)) →
        (∀ u ∈ shellPieceDiskWide,
          G_disk_wide u ∈ G_ann '' (shellPieceAnn ∩ shellPieceTube) →
          u ∈ shellPieceAnn ∩ shellPieceDiskWide) →
        (∀ u ∈ shellPieceDiskWide ∩ plTorusBdry (1 / 2), G_disk_wide u = b_out u) →
        (∀ v ∈ shellPieceDiskWide ∩ plTorusBdry (1 / 4), G_disk_wide v = b_in v) →
        (∀ u ∈ shellPieceAnn ∩ shellPieceDiskWide, G_disk_wide u = G_ann u) →
        IsPiecewiseAffineMapOn shellPieceDisk G_disk_wide ∧
        ∃ cells_ball : List PolyCell3,
          let W_ball :=
            W_tube \ (G_disk_wide '' {u : R3 | u ∈ shellPieceDisk ∧ |max (|u 0|) (|u 1|) - 2| < 1 / 8})
          IsCompact W_ball ∧
          IsPolyCellPartition W_ball cells_ball ∧
          W_ball \ interior W_ball =
            ((b_out '' (shellPieceBall ∩ plTorusBdry (1 / 2))) ∪
              (b_in '' (shellPieceBall ∩ plTorusBdry (1 / 4)))) ∪
            ((G_ann '' (shellPieceAnn ∩ shellPieceBall)) ∪
              (G_disk_wide '' (shellPieceDisk ∩ shellPieceBall)))) :=
by
  obtain ⟨hGPA_aff, hGPA_smul, hGPA_ops, hGPA_mk, _⟩ :=
    global_pa_lattice_and_mcshane_approx
  obtain ⟨hPeelGeom, hStaticPoly, hChartBuilder⟩ :=
    model_tube_trough_chart_and_poly_partitions hPAOpen hGPA_aff hGPA_smul hGPA_ops hGPA_mk
  obtain ⟨r_in, r_out, β_tube, β_tube_inv, M_core, cells_core,
      hr_in, hr_out, hPL_βtube, hImg_βtube,
      hβ_out, hβ_in, hβ_ann,
      hProp_C_out, hProp_C_in, hProp_C_ann,
      hMcore_eq, hComp_Mcore, hPart_Mcore, hMan_Mcore,
      hSub_Mcore, hAvoid_Mcore, hFr_Mcore⟩ :=
    shrunk_tube_collar_and_peeled_core_manifold hPAOpen hPeelGeom
      V_out O_in N_in O_sub b_out b_in σ_ori β_out β_in G_ann cells_tube
      hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
      hPA_out hInj_out hBdry_out hDisj_out
      hPA_in hInj_in hImg_in hBdry_in
      hOri_βout hInj_βout hMaps_βout hEq_βout hProp_βout hAvoid_βout
      hOri_βin hInj_βin hMaps_βin hEq_βin hProp_βin hInOin_βin
      hDisj_β
      hPA_ann hOri_ann hInj_ann_wide hImg_ann_wide
      hProp_ann_out hProp_ann_in hCol_ann_out hCol_ann_in
      hComp_tube hPart_tube hInt_tube hFr_tube
  obtain ⟨hComp_Ccol, _, _, _, hDiff_sub_Ccol, _⟩ := hPeelGeom r_in r_out hr_in hr_out
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
      hCells_rim, hCells_in532, ⟨cells_fr38, hPart_fr38⟩⟩ := hStaticPoly
  obtain ⟨Θ_disk, Θ_disk_inv, hPL_Θ, hPA_Θinv_wide, hΘ_rad,
      hΘ_in_Ccol, hΘ_in_Tcore, hΘinv_max1, hStrip_model⟩ :=
    hChartBuilder r_in r_out hr_in hr_out
  obtain ⟨_, hCont_lon, _, _, hProj_param, _, _, _⟩ :=
    model_torus_polar_coords_and_core_noncontractible
  obtain ⟨R_core, O_B_core, hCont_Rcore, hMaps_Rcore, hOpen_OBcore,
      hCont_γ, hPeriod_γ, hMaps_γ, hEss_γ, hStrip_eq⟩ :=
    core_clamping_retraction_and_strip_essentiality
      hCont_lon hProj_param V_out O_sub b_out b_in G_ann β_tube β_tube_inv Θ_disk
      r_in r_out M_core hr_in hr_out
      hComp_Ccol hComp_Mcore hPL_βtube hImg_βtube
      hMcore_eq hFr_Mcore hβ_out hβ_in hβ_ann hStrip_model
  let X_fr38 : Set R3 := {w : R3 | w ∈ cubeBox316 ∧ 3 / 8 ≤ max (|w 0|) (|w 1|)}
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_maxXY : Continuous (fun x : R3 => max (|x 0|) (|x 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs
  have hClosed_box316 : IsClosed cubeBox316 :=
    (isClosed_le hCont_maxXY continuous_const).inter
      (isClosed_le (hCont_coord 2).abs continuous_const)
  have hComp_box316 : IsCompact cubeBox316 := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hClosed_box316 ?_
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have hm : max (|w 0|) (|w 1|) ≤ 1 := hw.1
    have h0 : |w 0| ≤ 1 := le_trans (le_max_left _ _) hm
    have h1 : |w 1| ≤ 1 := le_trans (le_max_right _ _) hm
    have h2 : |w 2| ≤ 3 / 16 := hw.2
    have hsq0 : |w 0| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (w 0)]
    have hsq1 : |w 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (w 1)]
    have hsq2 : |w 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (w 2)]
    have hnorm_sq : ‖w‖ ^ 2 = ∑ i : Fin 3, ‖w.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) w
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖w.ofLp 0‖ ^ 2 = |w 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖w.ofLp 1‖ ^ 2 = |w 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖w.ofLp 2‖ ^ 2 = |w 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg w]
  have hClosed_fr38 : IsClosed X_fr38 :=
    hClosed_box316.inter (isClosed_le continuous_const hCont_maxXY)
  have hComp_fr38 : IsCompact X_fr38 :=
    IsCompact.of_isClosed_subset hComp_box316 hClosed_fr38 (fun _ hw => hw.1)
  have hPA_Θ_fr38 : IsPiecewiseAffineMapOn X_fr38 Θ_disk :=
    hPAOpen.2.2.1 cubeBox316 X_fr38 cells_fr38 Θ_disk hPL_Θ.1 (fun _ hw => hw.1) hPart_fr38
  have hMaps_Θ_fr38 : Set.MapsTo Θ_disk X_fr38 (tubeCollarSet r_in r_out) :=
    fun w hw => hΘ_in_Ccol w hw.1 hw.2
  have hPA_comp_fr38 : IsPiecewiseAffineMapOn X_fr38 (fun w => β_tube (Θ_disk w)) :=
    hPAOpen.2.1 X_fr38 (tubeCollarSet r_in r_out) Θ_disk β_tube
      hComp_fr38 hComp_Ccol hMaps_Θ_fr38 hPA_Θ_fr38 hPL_βtube.1
  have hInj_comp_fr38 : Set.InjOn (fun w => β_tube (Θ_disk w)) X_fr38 := by
    intro w₁ hw₁ w₂ hw₂ hEq
    dsimp only at hEq
    have hΘ_eq : Θ_disk w₁ = Θ_disk w₂ := by
      calc Θ_disk w₁
          = β_tube_inv (β_tube (Θ_disk w₁)) :=
              (hPL_βtube.2.2.2.2.1 _ (hMaps_Θ_fr38 hw₁)).symm
        _ = β_tube_inv (β_tube (Θ_disk w₂)) := congrArg β_tube_inv hEq
        _ = Θ_disk w₂ := hPL_βtube.2.2.2.2.1 _ (hMaps_Θ_fr38 hw₂)
    calc w₁
        = Θ_disk_inv (Θ_disk w₁) := (hPL_Θ.2.2.2.2.1 w₁ hw₁.1).symm
      _ = Θ_disk_inv (Θ_disk w₂) := congrArg Θ_disk_inv hΘ_eq
      _ = w₂ := hPL_Θ.2.2.2.2.1 w₂ hw₂.1
  have hOpen_Utrough : IsOpen ((fun w => β_tube (Θ_disk w)) '' interior X_fr38) :=
    (hPAOpen.1 X_fr38 (fun w => β_tube (Θ_disk w)) hComp_fr38 hPA_comp_fr38 hInj_comp_fr38).1
  have hMem_Utrough : ∀ w ∈ cubeBox316, max (|w 0|) (|w 1|) = 1 / 2 → |w 2| < 1 / 16 →
      β_tube (Θ_disk w) ∈ (fun w => β_tube (Θ_disk w)) '' interior X_fr38 := by
    intro w _ hmax hz
    let V_open : Set R3 :=
      {v : R3 | 3 / 8 < max (|v 0|) (|v 1|) ∧ max (|v 0|) (|v 1|) < 1 ∧ |v 2| < 3 / 16}
    have hOpen_V : IsOpen V_open :=
      (isOpen_lt continuous_const hCont_maxXY).inter
        ((isOpen_lt hCont_maxXY continuous_const).inter
          (isOpen_lt (hCont_coord 2).abs continuous_const))
    have hSub_V : V_open ⊆ X_fr38 :=
      fun _ hv => ⟨⟨le_of_lt hv.2.1, le_of_lt hv.2.2⟩, le_of_lt hv.1⟩
    have hw_V : w ∈ V_open := ⟨by linarith, by linarith, by linarith⟩
    exact Set.mem_image_of_mem (fun w => β_tube (Θ_disk w))
      (interior_maximal hSub_V hOpen_V hw_V)
  refine ⟨β_tube, β_tube_inv, Θ_disk, Θ_disk_inv, R_core,
    tubeCollarSet r_in r_out, M_core, O_B_core, cells_core,
    hComp_Ccol, hPL_βtube, hImg_βtube,
    hPL_Θ, hPA_Θinv_wide, hΘ_rad, hΘ_in_Ccol,
    ⟨(fun w => β_tube (Θ_disk w)) '' interior X_fr38,
      hOpen_Utrough, hMem_Utrough, Set.image_mono interior_subset⟩,
    hΘinv_max1,
    ?_, ?_, ?_, ?_, ?_, ?_,
    hComp_Mcore, hPart_Mcore, hMan_Mcore, hSub_Mcore, hAvoid_Mcore,
    ?_,
    hCont_Rcore, hMaps_Rcore, hOpen_OBcore,
    hCont_γ, hPeriod_γ, hMaps_γ, hEss_γ, hStrip_eq,
    hCells_rim, hCells_in532, ?_⟩
  · intro u hu
    have hu_col : u ∈ tubeCollarSet r_in r_out := by
      left; left
      refine ⟨hu.1.1, ?_⟩
      have hd : plTorusDist u = 1 / 2 := hu.2
      linarith [hr_out.2]
    exact hβ_out u ⟨hu_col, hu.2⟩
  · intro v hv
    have hv_col : v ∈ tubeCollarSet r_in r_out := by
      left; right
      refine ⟨hv.1.1, ?_⟩
      have hd : plTorusDist v = 1 / 4 := hv.2
      linarith [hr_in.1]
    exact hβ_in v ⟨hv_col, hv.2⟩
  · intro u hu
    have hu_wide : u ∈ shellPieceAnnWide :=
      ⟨hu.1.1, hu.1.2.1, by linarith [hu.1.2.2]⟩
    have hu_tube : u ∈ shellPieceTube := hu.2.1
    have hu_col : u ∈ tubeCollarSet r_in r_out := by
      rcases le_total r_out (plTorusDist u) with h_out | h_lt_out
      · exact Or.inl (Or.inl ⟨hu_tube, h_out⟩)
      · rcases le_total (plTorusDist u) r_in with h_in | h_gt_in
        · exact Or.inl (Or.inr ⟨hu_tube, h_in⟩)
        · exact Or.inr ⟨hu_wide, hu_tube, h_gt_in, h_lt_out⟩
    exact hβ_ann u ⟨hu_wide, hu_col⟩
  · intro w hw
    exact hProp_C_out (Θ_disk w) (hΘ_in_Ccol w ⟨hw.2.1, hw.2.2⟩ (by linarith [hw.1]))
  · intro w hw
    exact hProp_C_in (Θ_disk w) (hΘ_in_Ccol w ⟨hw.2.1, hw.2.2⟩ (by linarith [hw.1]))
  · intro w hw
    exact hProp_C_ann (Θ_disk w) (hΘ_in_Ccol w ⟨hw.2.1, hw.2.2⟩ (by linarith [hw.1]))
  · intro w hw
    have hw_box : w ∈ cubeBox316 := ⟨hw.2.1, hw.2.2⟩
    have hu_col : Θ_disk w ∈ tubeCollarSet r_in r_out :=
      hΘ_in_Ccol w hw_box (by linarith [hw.1])
    have hu_tube : Θ_disk w ∈ shellPieceTube := (hPL_Θ.2.2.1 hw_box).1
    have hy_Wtube : β_tube (Θ_disk w) ∈
        (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4}) :=
      hImg_βtube (Set.mem_image_of_mem β_tube hu_col)
    rw [hMcore_eq]
    constructor
    · intro hy_M
      have hu_not_diff :
          Θ_disk w ∉ shellPieceTube \ tubeModelCore ((1 / 4 + r_in) / 2) ((r_out + 1 / 2) / 2) :=
        fun hdiff => hy_M.2 (Set.mem_image_of_mem β_tube hdiff)
      have hu_core :
          Θ_disk w ∈ tubeModelCore ((1 / 4 + r_in) / 2) ((r_out + 1 / 2) / 2) := by
        by_contra hnot
        exact hu_not_diff ⟨hu_tube, hnot⟩
      exact le_antisymm ((hΘ_in_Tcore w hw_box).mpr hu_core) hw.1
    · intro hmax_eq
      refine ⟨hy_Wtube, ?_⟩
      rintro ⟨u', hu'_diff, hEq⟩
      have hu'_col : u' ∈ tubeCollarSet r_in r_out := hDiff_sub_Ccol hu'_diff
      have hu'_eq : u' = Θ_disk w := by
        calc u' = β_tube_inv (β_tube u') := (hPL_βtube.2.2.2.2.1 u' hu'_col).symm
          _ = β_tube_inv (β_tube (Θ_disk w)) := by rw [hEq]
          _ = Θ_disk w := hPL_βtube.2.2.2.2.1 (Θ_disk w) hu_col
      have hu_core :
          Θ_disk w ∈ tubeModelCore ((1 / 4 + r_in) / 2) ((r_out + 1 / 2) / 2) :=
        (hΘ_in_Tcore w hw_box).mp (le_of_eq hmax_eq)
      exact hu'_diff.2 (hu'_eq ▸ hu_core)
  · intro G_disk_wide hPA_Gw hInj_Gw hImg_Gw hProp_Gw_out hProp_Gw_in hProp_Gw_lat
        hBdry_Gw_out hBdry_Gw_in hBdry_Gw_ann
    exact post_disk_cut_ball_partition_and_frontier hPAOpen hStaticPoly
      V_out O_in N_in O_sub b_out b_in σ_ori β_out β_in G_ann cells_tube
      hComp_V hOpen_Oin hSub_Oin hOpen_Osub hSub_Osub hSub_Nin
      hPA_out hInj_out hBdry_out hDisj_out
      hPA_in hInj_in hImg_in hBdry_in
      hOri_βout hInj_βout hMaps_βout hEq_βout hProp_βout hAvoid_βout
      hOri_βin hInj_βin hMaps_βin hEq_βin hProp_βin hInOin_βin
      hPA_ann hOri_ann hInj_ann_wide hImg_ann_wide
      hProp_ann_out hProp_ann_in hCol_ann_out hCol_ann_in
      hComp_tube hPart_tube hInt_tube hFr_tube
      G_disk_wide hPA_Gw hInj_Gw hImg_Gw hProp_Gw_out hProp_Gw_in hProp_Gw_lat
      hBdry_Gw_out hBdry_Gw_in hBdry_Gw_ann


theorem meridional_loop_nullhomotopic_in_tube (hCont_param : Continuous (Function.uncurry modelTorusParam))
    (hCont_proj : ContinuousOn modelTorusProj (plSolidTorus (1 / 2) \ plCoreSquare))
    (hDist_param : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ z : Torus2, plTorusDist (modelTorusParam r z) = r)
    (hProj_param : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : Torus2, modelTorusProj (modelTorusParam r z) = z)
    (hParam_proj : ∀ u ∈ plSolidTorus (1 / 2) \ plCoreSquare,
      0 < plTorusDist u ∧ modelTorusParam (plTorusDist u) (modelTorusProj u) = u)
    (V_out O_in N_in O_sub : Set R3)
    (b_out b_in : R3 → R3)
    (σ_ori : ℝ)
    (β_out β_in Φ_col G_ann : R3 → R3)
    (hComp_V : IsCompact V_out)
    (hSub_Oin : O_in ⊆ V_out)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hSub_Nin : N_in ⊆ O_in)
    (hPA_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hPA_in : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b_in)
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hEq_βout : ∀ u ∈ plTorusBdry (1 / 2), β_out u = b_out u)
    (hProp_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hEq_βin : ∀ v ∈ plTorusBdry (1 / 4), β_in v = b_in v)
    (hProp_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ N_in \ O_sub ↔ v ∈ plTorusBdry (1 / 4))
    (hPA_Φcol : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col)
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hLoopReflect_col : ∀ γ : ℝ → R3,
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (V_out \ O_sub) →
      IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ_col ∘ γ) →
      IsNullhomotopicLoopIn (V_out \ O_sub) γ)
    (hPA_ann : IsPiecewiseAffineMapOn shellPieceAnn G_ann)
    (hInj_ann_wide : Set.InjOn G_ann shellPieceAnnWide)
    (hImg_ann_wide : G_ann '' shellPieceAnnWide ⊆ V_out \ O_sub)
    (hProp_ann_out : ∀ u ∈ shellPieceAnnWide, G_ann u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hProp_ann_in : ∀ u ∈ shellPieceAnnWide, G_ann u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4))
    (hCol_ann_out : ∀ u ∈ shellPieceAnnWide, 15 / 32 ≤ plTorusDist u → G_ann u = β_out u)
    (hCol_ann_in : ∀ v ∈ shellPieceAnnWide, plTorusDist v ≤ 9 / 32 → G_ann v = β_in v)
    (hComp_tube : IsCompact
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4}))) :
    IsNullhomotopicLoopIn
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4}))
      (meridionalLoop2 b_out b_in G_ann) :=
by
  classical
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let W : Set R3 := V_out \ O_sub
  let A_open : Set R3 := G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4}
  let W_tube : Set R3 := W \ A_open
  let γ₂ : ℝ → R3 := meridionalLoop2 b_out b_in G_ann

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] {f₀ f₁ f₂ : α → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ hc0 hc1 hc2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hc0
    · exact hc1
    · exact hc2

  have hCont_maxXY : Continuous (fun x : R3 => max (|x 0|) (|x 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs

  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact ((hCont_maxXY.sub continuous_const).abs).max (hCont_coord 2).abs

  
  have hCoe_one : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by simp

  have hCoe_int : ∀ n : ℤ, ((n : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    intro n
    have hns : (n : ℝ) = n • (1 : ℝ) := by simp [zsmul_eq_mul]
    rw [hns, AddCircle.coe_zsmul, hCoe_one, smul_zero]

  have hCoe_sub_int : ∀ (θ : ℝ) (n : ℤ),
      ((θ - (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (θ : AddCircle (1 : ℝ)) := by
    intro θ n
    change QuotientAddGroup.mk' _ (θ - (n : ℝ)) = QuotientAddGroup.mk' _ θ
    rw [map_sub]
    change (θ : AddCircle (1 : ℝ)) - ((n : ℝ) : AddCircle (1 : ℝ)) = (θ : AddCircle (1 : ℝ))
    rw [hCoe_int n, sub_zero]

  have hCoe_one_add : ∀ x : ℝ, ((1 + x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
    intro x
    rw [add_comm]
    exact AddCircle.coe_add_period (1 : ℝ) x

  have hCont_sqCircle : Continuous sqCircleMap := by
    have hCont0 : Continuous (fun z₁ : AddCircle (1 : ℝ) => modelTorusParam 0 (z₁, 0)) := by
      change Continuous ((Function.uncurry modelTorusParam) ∘
        fun z₁ : AddCircle (1 : ℝ) => ((0 : ℝ), (z₁, (0 : AddCircle (1 : ℝ)))))
      exact hCont_param.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have hEq : sqCircleMap = fun z₁ : AddCircle (1 : ℝ) =>
        ((1 / 2 : ℝ) * (modelTorusParam 0 (z₁, 0)) 0,
         (1 / 2 : ℝ) * (modelTorusParam 0 (z₁, 0)) 1) := by
      funext z₁
      ext <;>
        change _ = (1 / 2 : ℝ) * ((2 + (0 : ℝ) * (sqCircleMap 0).1) * _) <;>
        ring
    rw [hEq]
    exact (continuous_const.mul ((hCont_coord 0).comp hCont0)).prodMk
      (continuous_const.mul ((hCont_coord 1).comp hCont0))

  have hSqPerim_eq : ∀ {r : ℝ}, 0 < r → ∀ s : ℝ,
      sqPerimParam r s =
        (r * (sqCircleMap ((s / (8 * r) : ℝ) : AddCircle (1 : ℝ))).1,
         r * (sqCircleMap ((s / (8 * r) : ℝ) : AddCircle (1 : ℝ))).2) := by
    intro r hr s
    let θ : ℝ := s / (8 * r)
    let x : ℝ := θ - (Int.floor θ : ℝ)
    have hx0 : 0 ≤ x := by
      dsimp only [x]
      linarith [Int.floor_le θ]
    have hx1 : x < 1 := by
      dsimp only [x]
      linarith [Int.lt_floor_add_one θ]
    have hx_mem : x ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hx0, by linarith⟩
    have hMap_eq : sqCircleMap ((θ : ℝ) : AddCircle (1 : ℝ)) = sqPerimParam 1 (8 * x) := by
      rw [← hCoe_sub_int θ (Int.floor θ)]
      exact AddCircle.liftIco_coe_apply hx_mem
    dsimp only [θ] at hMap_eq
    rw [hMap_eq]
    have hr_nle : ¬ (r ≤ 0) := by linarith
    have h1_nle : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hfl_x : Int.floor ((8 * x) / (8 * 1)) = 0 := by
      rw [show (8 * x) / (8 * 1) = x by ring]
      exact Int.floor_eq_iff.mpr ⟨by simpa using hx0, by simpa using hx1⟩
    have hu_r : s - (8 * r) * (Int.floor (s / (8 * r)) : ℝ) = r * (8 * x) := by
      calc s - (8 * r) * (Int.floor (s / (8 * r)) : ℝ)
          = (8 * r) * (s / (8 * r)) - (8 * r) * (Int.floor (s / (8 * r)) : ℝ) := by
              rw [mul_div_cancel₀ _ (by linarith : (8 * r : ℝ) ≠ 0)]
        _ = r * (8 * x) := by dsimp only [x, θ]; ring
    have hu_1 : 8 * x - (8 * 1) * (Int.floor ((8 * x) / (8 * 1)) : ℝ) = 8 * x := by
      rw [hfl_x]
      ring
    unfold sqPerimParam
    rw [ite_eq_right_iff.mpr (fun h => absurd h hr_nle),
      ite_eq_right_iff.mpr (fun h => absurd h h1_nle)]
    dsimp only
    rw [hu_r, hu_1]
    have hiff2 : (r * (8 * x) < 2 * r) ↔ (8 * x < 2 * 1) := by
      constructor <;> intro h <;> nlinarith
    have hiff4 : (r * (8 * x) < 4 * r) ↔ (8 * x < 4 * 1) := by
      constructor <;> intro h <;> nlinarith
    have hiff6 : (r * (8 * x) < 6 * r) ↔ (8 * x < 6 * 1) := by
      constructor <;> intro h <;> nlinarith
    simp only [hiff2, hiff4, hiff6]
    split_ifs <;> ext <;> dsimp <;> ring

  have hSqCircle_coe : ∀ θ : ℝ,
      sqCircleMap (θ : AddCircle (1 : ℝ)) = sqPerimParam 1 (8 * θ) := by
    intro θ
    rw [hSqPerim_eq (by norm_num : (0 : ℝ) < 1) (8 * θ)]
    have hdiv : (8 * θ) / (8 * (1 : ℝ)) = θ := by ring
    rw [hdiv]
    ext <;> dsimp <;> ring

  have hCont_sq1 : Continuous (sqPerimParam 1) := by
    have hEq : sqPerimParam 1 = fun s : ℝ => sqCircleMap ((s / 8 : ℝ) : AddCircle (1 : ℝ)) := by
      funext s
      rw [hSqPerim_eq (by norm_num : (0 : ℝ) < 1) s]
      have hdiv : s / (8 * (1 : ℝ)) = s / 8 := by ring
      rw [hdiv]
      ext <;> dsimp <;> ring
    rw [hEq]
    exact hCont_sqCircle.comp (continuous_quotient_mk'.comp (continuous_id.div_const 8))

  have hCont_sq2 : Continuous (sqPerimParam 2) := by
    have hEq : sqPerimParam 2 = fun s : ℝ =>
        (2 * (sqCircleMap ((s / 16 : ℝ) : AddCircle (1 : ℝ))).1,
         2 * (sqCircleMap ((s / 16 : ℝ) : AddCircle (1 : ℝ))).2) := by
      funext s
      rw [hSqPerim_eq (by norm_num : (0 : ℝ) < 2) s]
      have hdiv : s / (8 * (2 : ℝ)) = s / 16 := by ring
      rw [hdiv]
    rw [hEq]
    have hc := hCont_sqCircle.comp (continuous_quotient_mk'.comp (continuous_id.div_const 16))
    exact (continuous_const.mul hc.fst).prodMk (continuous_const.mul hc.snd)

  have hSq1_eval : ∀ u ∈ Set.Ico (0 : ℝ) 8,
      sqPerimParam 1 u =
        if u < 2 then (1, -1 + u)
        else if u < 4 then (3 - u, 1)
        else if u < 6 then (-1, 5 - u)
        else (-7 + u, -1) := by
    intro u hu
    have hfl : Int.floor (u / (8 * (1 : ℝ))) = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using (show (0 : ℝ) ≤ u / (8 * 1) by linarith [hu.1]),
        by simpa using (show u / (8 * (1 : ℝ)) < 1 by linarith [hu.2])⟩
    unfold sqPerimParam
    rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
    dsimp only
    rw [hfl]
    simp only [Int.cast_zero, mul_zero, sub_zero, mul_one]

  have hSq1_zero : sqPerimParam 1 0 = (1, -1) := by
    rw [hSq1_eval 0 ⟨by norm_num, by norm_num⟩]
    norm_num

  have hSq1_eight : sqPerimParam 1 8 = (1, -1) := by
    rw [show (8 : ℝ) = 8 * 1 by ring, ← hSqCircle_coe 1,
      show ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) by simp,
      hSqCircle_coe 0, mul_zero, hSq1_zero]

  have hSqCircle_18 : sqCircleMap ((1 / 8 : ℝ) : AddCircle (1 : ℝ)) = (1, 0) := by
    rw [hSqCircle_coe (1 / 8), show (8 : ℝ) * (1 / 8) = 1 by ring,
      hSq1_eval 1 ⟨by norm_num, by norm_num⟩]
    norm_num

  have hSqCircle_38 : sqCircleMap ((3 / 8 : ℝ) : AddCircle (1 : ℝ)) = (0, 1) := by
    rw [hSqCircle_coe (3 / 8), show (8 : ℝ) * (3 / 8) = 3 by ring,
      hSq1_eval 3 ⟨by norm_num, by norm_num⟩]
    norm_num

  have hSqPerim1_max : ∀ s : ℝ,
      max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    let u : ℝ := s - 8 * (Int.floor (s / 8) : ℝ)
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith [Int.floor_le (s / 8)]
    have hu8 : u < 8 := by dsimp only [u]; linarith [Int.lt_floor_add_one (s / 8)]
    have hdef : sqPerimParam 1 s = sqPerimParam 1 u := by
      have hs_eq : sqPerimParam 1 s = sqCircleMap ((s / 8 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [hSqCircle_coe (s / 8), show (8 : ℝ) * (s / 8) = s by ring]
      have hu_eq : sqPerimParam 1 u = sqCircleMap ((u / 8 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [hSqCircle_coe (u / 8), show (8 : ℝ) * (u / 8) = u by ring]
      rw [hs_eq, hu_eq]
      congr 1
      dsimp only [u]
      rw [show (s - 8 * (Int.floor (s / 8) : ℝ)) / 8 = s / 8 - (Int.floor (s / 8) : ℝ) by ring]
      exact (hCoe_sub_int (s / 8) (Int.floor (s / 8))).symm
    rw [hdef, hSq1_eval u ⟨hu0, hu8⟩]
    split_ifs with h2 h4 h6 <;> dsimp only <;> simp only [abs_one, abs_neg]
    · exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  have hParam_38 : ∀ r s : ℝ,
      modelTorusParam r (((s / 16 : ℝ) : AddCircle (1 : ℝ)), ((3 / 8 : ℝ) : AddCircle (1 : ℝ))) =
        BraidClosure.mkR3 (sqPerimParam 2 s).1 (sqPerimParam 2 s).2 r := by
    intro r s
    have h2s := hSqPerim_eq (by norm_num : (0 : ℝ) < 2) s
    rw [show s / (8 * (2 : ℝ)) = s / 16 by ring] at h2s
    apply hR3_ext
    · change (2 + r * (sqCircleMap ((3 / 8 : ℝ) : AddCircle (1 : ℝ))).1) *
        (sqCircleMap ((s / 16 : ℝ) : AddCircle (1 : ℝ))).1 = (sqPerimParam 2 s).1
      rw [hSqCircle_38, h2s]; dsimp; ring
    · change (2 + r * (sqCircleMap ((3 / 8 : ℝ) : AddCircle (1 : ℝ))).1) *
        (sqCircleMap ((s / 16 : ℝ) : AddCircle (1 : ℝ))).2 = (sqPerimParam 2 s).2
      rw [hSqCircle_38, h2s]; dsimp; ring
    · change r * (sqCircleMap ((3 / 8 : ℝ) : AddCircle (1 : ℝ))).2 = r
      rw [hSqCircle_38]; dsimp; ring

  have hSq2_east : ∀ y₁ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
      sqPerimParam 2 (2 + y₁) = (2, y₁) := by
    intro y₁ hy₁
    have hfl : Int.floor ((2 + y₁) / (8 * (2 : ℝ))) = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using (show (0 : ℝ) ≤ (2 + y₁) / (8 * 2) by linarith [hy₁.1]),
        by simpa using (show (2 + y₁) / (8 * (2 : ℝ)) < 1 by linarith [hy₁.2])⟩
    unfold sqPerimParam
    rw [if_neg (by norm_num : ¬ ((2 : ℝ) ≤ 0))]
    dsimp only
    rw [hfl]
    simp only [Int.cast_zero, mul_zero, sub_zero]
    rw [if_pos (by linarith [hy₁.2] : 2 + y₁ < 2 * 2)]
    ext <;> dsimp <;> ring

  have hParam_east : ∀ r : ℝ, ∀ y₁ ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
      modelTorusParam r
        (((1 / 8 + y₁ / 16 : ℝ) : AddCircle (1 : ℝ)), ((3 / 8 : ℝ) : AddCircle (1 : ℝ))) =
        BraidClosure.mkR3 2 y₁ r := by
    intro r y₁ hy₁
    have hdiv : (2 + y₁) / 16 = 1 / 8 + y₁ / 16 := by ring
    rw [← hdiv, hParam_38 r (2 + y₁), hSq2_east y₁ hy₁]

  have hSq2_94 : sqPerimParam 2 (9 / 4) = (2, 1 / 4) := by
    have h := hSq2_east (1 / 4) ⟨by norm_num, by norm_num⟩
    rwa [show (2 : ℝ) + 1 / 4 = 9 / 4 by ring] at h

  have hSq2_714 : sqPerimParam 2 (71 / 4) = (2, -(1 / 4)) := by
    have h1 : sqPerimParam 2 (71 / 4) =
        (2 * (sqCircleMap (((71 / 4 : ℝ) / 16 : ℝ) : AddCircle (1 : ℝ))).1,
         2 * (sqCircleMap (((71 / 4 : ℝ) / 16 : ℝ) : AddCircle (1 : ℝ))).2) := by
      simpa [show (71 / 4 : ℝ) / (8 * 2) = (71 / 4 : ℝ) / 16 by ring] using
        hSqPerim_eq (by norm_num : (0 : ℝ) < 2) (71 / 4)
    have h2 : sqPerimParam 2 (7 / 4) =
        (2 * (sqCircleMap (((7 / 4 : ℝ) / 16 : ℝ) : AddCircle (1 : ℝ))).1,
         2 * (sqCircleMap (((7 / 4 : ℝ) / 16 : ℝ) : AddCircle (1 : ℝ))).2) := by
      simpa [show (7 / 4 : ℝ) / (8 * 2) = (7 / 4 : ℝ) / 16 by ring] using
        hSqPerim_eq (by norm_num : (0 : ℝ) < 2) (7 / 4)
    have hEqCoe : (((71 / 4 : ℝ) / 16 : ℝ) : AddCircle (1 : ℝ)) =
        (((7 / 4 : ℝ) / 16 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [show ((71 / 4 : ℝ) / 16 : ℝ) = 1 + (7 / 4 : ℝ) / 16 by ring]
      exact hCoe_one_add _
    rw [h1, hEqCoe, ← h2]
    have h := hSq2_east (-(1 / 4)) ⟨by norm_num, by norm_num⟩
    rwa [show (2 : ℝ) + -(1 / 4) = 7 / 4 by ring] at h

  
  have hAnn_iff : ∀ u : R3,
      u ∈ shellPieceAnn ↔
        (1 / 4 ≤ max (|u 0 - 2|) (|u 2|) ∧ max (|u 0 - 2|) (|u 2|) ≤ 1 / 2 ∧ |u 1| ≤ 1 / 4) := by
    intro u
    constructor
    · rintro ⟨⟨hd_lo, hd_hi⟩, hu0, hu1⟩
      have hM_dist : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 :=
        le_trans (le_max_left _ _) hd_hi
      have hM_lo : 3 / 2 ≤ max (|u 0|) (|u 1|) := by linarith [(abs_le.mp hM_dist).1]
      have hMax_eq : max (|u 0|) (|u 1|) = u 0 := by
        rcases le_total (|u 0|) (|u 1|) with hle | hge
        · exfalso; rw [max_eq_right hle] at hM_lo; linarith
        · rw [max_eq_left hge, abs_of_nonneg hu0]
      have hd_eq : plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
        unfold plTorusDist
        rw [hMax_eq]
      rw [← hd_eq]
      exact ⟨hd_lo, hd_hi, hu1⟩
    · rintro ⟨hd_lo, hd_hi, hu1⟩
      have h1 : |u 0 - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hd_hi
      have hu0_lo : 3 / 2 ≤ u 0 := by linarith [(abs_le.mp h1).1]
      have hu0_nonneg : 0 ≤ u 0 := by linarith
      have hMax_eq : max (|u 0|) (|u 1|) = u 0 := by
        rw [abs_of_nonneg hu0_nonneg, max_eq_left (by linarith)]
      have hd_eq : plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
        unfold plTorusDist
        rw [hMax_eq]
      exact ⟨⟨by linarith [hd_eq], by linarith [hd_eq]⟩, hu0_nonneg, hu1⟩

  have hAnn_u0_max : ∀ u ∈ shellPieceAnn,
      3 / 2 ≤ u 0 ∧ max (|u 0|) (|u 1|) = u 0 ∧ plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
    intro u hu
    obtain ⟨_, hd_hi, hu1⟩ := (hAnn_iff u).mp hu
    have h1 : |u 0 - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hd_hi
    have hu0_lo : 3 / 2 ≤ u 0 := by linarith [(abs_le.mp h1).1]
    have hMax : max (|u 0|) (|u 1|) = u 0 := by
      rw [abs_of_nonneg (by linarith : 0 ≤ u 0), max_eq_left (by linarith)]
    exact ⟨hu0_lo, hMax, by unfold plTorusDist; rw [hMax]⟩

  have hAnn_slice : ∀ u ∈ shellPieceAnn, ∀ y₁ : ℝ, |y₁| ≤ 1 / 4 →
      BraidClosure.mkR3 (u 0) y₁ (u 2) ∈ shellPieceAnn := by
    intro u hu y₁ hy₁
    obtain ⟨hlo, hhi, _⟩ := (hAnn_iff u).mp hu
    exact (hAnn_iff _).mpr ⟨hlo, hhi, hy₁⟩

  have hSub_Ann_Wide : shellPieceAnn ⊆ shellPieceAnnWide :=
    fun u hu => ⟨hu.1, hu.2.1, by linarith [hu.2.2]⟩

  have hInj_ann : Set.InjOn G_ann shellPieceAnn :=
    hInj_ann_wide.mono hSub_Ann_Wide

  have hImg_ann : G_ann '' shellPieceAnn ⊆ W :=
    Set.Subset.trans (Set.image_mono hSub_Ann_Wide) hImg_ann_wide

  have hShell_sub_punc : plTorusShell (1 / 4) (1 / 2) ⊆ plSolidTorus (1 / 2) \ plCoreSquare := by
    intro u hu
    refine ⟨hu.2, ?_⟩
    rintro ⟨hM, hz⟩
    have hd0 : plTorusDist u = 0 := by
      unfold plTorusDist
      simp [hM, hz]
    linarith [hu.1]

  have hSq2_tube_sector : ∀ s ∈ Set.Icc (9 / 4 : ℝ) (71 / 4),
      (sqPerimParam 2 s).1 ≤ 0 ∨ 1 / 4 ≤ |(sqPerimParam 2 s).2| := by
    intro s hs
    unfold sqPerimParam
    rw [if_neg (by norm_num : ¬ ((2 : ℝ) ≤ 0))]
    dsimp only
    by_cases hs16 : s < 16
    · have hfl : Int.floor (s / (8 * 2)) = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using (show (0 : ℝ) ≤ s / (8 * 2) by linarith [hs.1]),
          by simpa using (show s / (8 * (2 : ℝ)) < 1 by linarith)⟩
      rw [hfl]
      simp only [Int.cast_zero, mul_zero, sub_zero]
      split_ifs with h4 h8 h12 <;> dsimp only
      · right; exact le_trans (by linarith [hs.1]) (le_abs_self _)
      · right; norm_num
      · left; norm_num
      · right; norm_num
    · have hfl : Int.floor (s / (8 * 2)) = 1 :=
        Int.floor_eq_iff.mpr ⟨by simpa using (show (1 : ℝ) ≤ s / (8 * 2) by linarith),
          by simpa using (show s / (8 * (2 : ℝ)) < 1 + 1 by linarith [hs.2])⟩
      rw [hfl]
      simp only [Int.cast_one, mul_one]
      rw [if_pos (by linarith [hs.2] : s - 8 * 2 < 2 * 2)]
      dsimp only
      right
      exact le_trans (by linarith [hs.2]) (neg_le_abs _)

  have hAnn_open_not_tube : ∀ w ∈ shellPieceAnn, |w 1| < 1 / 4 → w ∉ shellPieceTube := by
    intro w hw hw1 htube
    have hw0 : 3 / 2 ≤ w 0 := (hAnn_u0_max w hw).1
    rcases htube.2 with hle0 | hge14 <;> linarith

  let p_NE_out : R3 := BraidClosure.mkR3 2 (1 / 4) (1 / 2)
  let p_SE_out : R3 := BraidClosure.mkR3 2 (-(1 / 4)) (1 / 2)
  let p_SE_in : R3 := BraidClosure.mkR3 2 (-(1 / 4)) (1 / 4)
  let p_NE_in : R3 := BraidClosure.mkR3 2 (1 / 4) (1 / 4)

  have hp_NE_out_ann : p_NE_out ∈ shellPieceAnn :=
    (hAnn_iff p_NE_out).mpr ⟨by simp [p_NE_out, BraidClosure.mkR3]; norm_num,
      by simp [p_NE_out, BraidClosure.mkR3],
      by simp [p_NE_out, BraidClosure.mkR3]⟩
  have hp_SE_out_ann : p_SE_out ∈ shellPieceAnn :=
    (hAnn_iff p_SE_out).mpr ⟨by simp [p_SE_out, BraidClosure.mkR3]; norm_num,
      by simp [p_SE_out, BraidClosure.mkR3],
      by simp [p_SE_out, BraidClosure.mkR3]⟩
  have hp_SE_in_ann : p_SE_in ∈ shellPieceAnn :=
    (hAnn_iff p_SE_in).mpr ⟨by simp [p_SE_in, BraidClosure.mkR3],
      by simp [p_SE_in, BraidClosure.mkR3]; norm_num,
      by simp [p_SE_in, BraidClosure.mkR3]⟩
  have hp_NE_in_ann : p_NE_in ∈ shellPieceAnn :=
    (hAnn_iff p_NE_in).mpr ⟨by simp [p_NE_in, BraidClosure.mkR3],
      by simp [p_NE_in, BraidClosure.mkR3]; norm_num,
      by simp [p_NE_in, BraidClosure.mkR3]⟩

  have hp_NE_out_bdry : p_NE_out ∈ plTorusBdry (1 / 2) := by
    change plTorusDist p_NE_out = 1 / 2
    rw [(hAnn_u0_max p_NE_out hp_NE_out_ann).2.2]
    simp [p_NE_out, BraidClosure.mkR3]
  have hp_SE_out_bdry : p_SE_out ∈ plTorusBdry (1 / 2) := by
    change plTorusDist p_SE_out = 1 / 2
    rw [(hAnn_u0_max p_SE_out hp_SE_out_ann).2.2]
    simp [p_SE_out, BraidClosure.mkR3]
  have hp_SE_in_bdry : p_SE_in ∈ plTorusBdry (1 / 4) := by
    change plTorusDist p_SE_in = 1 / 4
    rw [(hAnn_u0_max p_SE_in hp_SE_in_ann).2.2]
    simp [p_SE_in, BraidClosure.mkR3]
  have hp_NE_in_bdry : p_NE_in ∈ plTorusBdry (1 / 4) := by
    change plTorusDist p_NE_in = 1 / 4
    rw [(hAnn_u0_max p_NE_in hp_NE_in_ann).2.2]
    simp [p_NE_in, BraidClosure.mkR3]

  have hCorner_G_eq_bout : ∀ u ∈ shellPieceAnn, u ∈ plTorusBdry (1 / 2) → G_ann u = b_out u := by
    intro u hu hbdry
    have hd : plTorusDist u = 1 / 2 := hbdry
    rw [hCol_ann_out u (hSub_Ann_Wide hu) (by linarith), hEq_βout u hbdry]

  have hCorner_G_eq_bin : ∀ v ∈ shellPieceAnn, v ∈ plTorusBdry (1 / 4) → G_ann v = b_in v := by
    intro v hv hbdry
    have hd : plTorusDist v = 1 / 4 := hbdry
    rw [hCol_ann_in v (hSub_Ann_Wide hv) (by linarith), hEq_βin v hbdry]

  let γ_m1 : ℝ → R3 := fun t =>
    let p := sqPerimParam 2 (9 / 4 + 62 * t)
    BraidClosure.mkR3 p.1 p.2 (1 / 2)
  let γ_m2 : ℝ → R3 := fun t => BraidClosure.mkR3 2 (-(1 / 4)) (3 / 4 - t)
  let γ_m3 : ℝ → R3 := fun t =>
    let p := sqPerimParam 2 (71 / 4 - 62 * (t - 1 / 2))
    BraidClosure.mkR3 p.1 p.2 (1 / 4)
  let γ_m4 : ℝ → R3 := fun t => BraidClosure.mkR3 2 (1 / 4) (t - 1 / 2)

  have hγm1_bdry_tube : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      γ_m1 t ∈ shellPieceTube ∧ γ_m1 t ∈ plTorusBdry (1 / 2) := by
    intro t ht
    have hEqParam : γ_m1 t = modelTorusParam (1 / 2)
        ((((9 / 4 + 62 * t) / 16 : ℝ) : AddCircle (1 : ℝ)), ((3 / 8 : ℝ) : AddCircle (1 : ℝ))) :=
      (hParam_38 (1 / 2) (9 / 4 + 62 * t)).symm
    have hd : plTorusDist (γ_m1 t) = 1 / 2 := by
      rw [hEqParam]
      exact hDist_param (1 / 2) ⟨by norm_num, by norm_num⟩ _
    refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, hd⟩
    exact hSq2_tube_sector (9 / 4 + 62 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩

  have hγm3_bdry_tube : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4),
      γ_m3 t ∈ shellPieceTube ∧ γ_m3 t ∈ plTorusBdry (1 / 4) := by
    intro t ht
    have hEqParam : γ_m3 t = modelTorusParam (1 / 4)
        ((((71 / 4 - 62 * (t - 1 / 2)) / 16 : ℝ) : AddCircle (1 : ℝ)),
         ((3 / 8 : ℝ) : AddCircle (1 : ℝ))) :=
      (hParam_38 (1 / 4) (71 / 4 - 62 * (t - 1 / 2))).symm
    have hd : plTorusDist (γ_m3 t) = 1 / 4 := by
      rw [hEqParam]
      exact hDist_param (1 / 4) ⟨by norm_num, by norm_num⟩ _
    refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, hd⟩
    exact hSq2_tube_sector (71 / 4 - 62 * (t - 1 / 2)) ⟨by linarith [ht.2], by linarith [ht.1]⟩

  have hγm2_ann : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), γ_m2 t ∈ shellPieceAnn := by
    intro t ht
    rw [hAnn_iff]
    refine ⟨?_, ?_, ?_⟩
    · change 1 / 4 ≤ max (|(2 : ℝ) - 2|) (|3 / 4 - t|)
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_of_nonneg (by linarith [ht.2])]
      linarith [ht.2]
    · change max (|(2 : ℝ) - 2|) (|3 / 4 - t|) ≤ 1 / 2
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_of_nonneg (by linarith [ht.2])]
      linarith [ht.1]
    · change |-(1 / 4 : ℝ)| ≤ 1 / 4; norm_num

  have hγm4_ann : ∀ t ∈ Set.Icc (3 / 4 : ℝ) 1, γ_m4 t ∈ shellPieceAnn := by
    intro t ht
    rw [hAnn_iff]
    refine ⟨?_, ?_, ?_⟩
    · change 1 / 4 ≤ max (|(2 : ℝ) - 2|) (|t - 1 / 2|)
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.1]
    · change max (|(2 : ℝ) - 2|) (|t - 1 / 2|) ≤ 1 / 2
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    · change |(1 / 4 : ℝ)| ≤ 1 / 4; norm_num

  have hEq_γ2_1 : Set.EqOn γ₂ (fun t => b_out (γ_m1 t)) (Set.Icc (0 : ℝ) (1 / 4)) := by
    intro t ht
    dsimp only [γ₂, meridionalLoop2, meridionalModelLoop, γ_m1]
    rw [if_pos ht.2, if_pos ht.2]

  have hEq_γ2_2 : Set.EqOn γ₂ (fun t => G_ann (γ_m2 t)) (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    intro t ht
    rcases lt_or_eq_of_le ht.1 with hlt | rfl
    · have hnot1 : ¬ (t ≤ 1 / 4) := not_le.mpr hlt
      dsimp only [γ₂, meridionalLoop2, meridionalModelLoop, γ_m2]
      rw [if_neg hnot1, if_pos ht.2, if_neg hnot1, if_pos ht.2]
    · dsimp only [γ₂, meridionalLoop2, meridionalModelLoop, γ_m2]
      rw [if_pos le_rfl, if_pos le_rfl]
      have h14 : γ_m1 (1 / 4) = p_SE_out := by
        dsimp [γ_m1, p_SE_out]
        rw [show (9 / 4 : ℝ) + 62 * (1 / 4) = 71 / 4 by ring, hSq2_714]
      have h24 : BraidClosure.mkR3 2 (-(1 / 4)) (3 / 4 - 1 / 4) = p_SE_out := by
        apply hR3_ext <;> dsimp [p_SE_out, BraidClosure.mkR3] <;> ring
      change b_out (γ_m1 (1 / 4)) = G_ann (BraidClosure.mkR3 2 (-(1 / 4)) (3 / 4 - 1 / 4))
      rw [h14, h24, hCorner_G_eq_bout p_SE_out hp_SE_out_ann hp_SE_out_bdry]

  have hEq_γ2_3 : Set.EqOn γ₂ (fun t => b_in (γ_m3 t)) (Set.Icc (1 / 2 : ℝ) (3 / 4)) := by
    intro t ht
    rcases lt_or_eq_of_le ht.1 with hlt | rfl
    · have hnot1 : ¬ (t ≤ 1 / 4) := by linarith
      have hnot2 : ¬ (t ≤ 1 / 2) := not_le.mpr hlt
      dsimp only [γ₂, meridionalLoop2, meridionalModelLoop, γ_m3]
      rw [if_neg hnot1, if_neg hnot2, if_pos ht.2, if_neg hnot1, if_neg hnot2, if_pos ht.2]
    · dsimp only [γ₂, meridionalLoop2, meridionalModelLoop, γ_m3]
      rw [if_neg (by norm_num : ¬ ((1 / 2 : ℝ) ≤ 1 / 4)), if_pos le_rfl,
        if_neg (by norm_num : ¬ ((1 / 2 : ℝ) ≤ 1 / 4)), if_pos le_rfl]
      have h22 : BraidClosure.mkR3 2 (-(1 / 4)) (3 / 4 - 1 / 2) = p_SE_in := by
        apply hR3_ext <;> dsimp [p_SE_in, BraidClosure.mkR3] <;> ring
      have h32 : γ_m3 (1 / 2) = p_SE_in := by
        dsimp [γ_m3, p_SE_in]
        rw [show (71 / 4 : ℝ) - 62 * (1 / 2 - 1 / 2) = 71 / 4 by ring, hSq2_714]
      change G_ann (BraidClosure.mkR3 2 (-(1 / 4)) (3 / 4 - 1 / 2)) = b_in (γ_m3 (1 / 2))
      rw [h22, h32, hCorner_G_eq_bin p_SE_in hp_SE_in_ann hp_SE_in_bdry]

  have hEq_γ2_4 : Set.EqOn γ₂ (fun t => G_ann (γ_m4 t)) (Set.Icc (3 / 4 : ℝ) 1) := by
    intro t ht
    rcases lt_or_eq_of_le ht.1 with hlt | rfl
    · have hnot1 : ¬ (t ≤ 1 / 4) := by linarith
      have hnot2 : ¬ (t ≤ 1 / 2) := by linarith
      have hnot3 : ¬ (t ≤ 3 / 4) := not_le.mpr hlt
      dsimp only [γ₂, meridionalLoop2, meridionalModelLoop, γ_m4]
      rw [if_neg hnot1, if_neg hnot2, if_neg hnot3, if_neg hnot1, if_neg hnot2, if_neg hnot3]
    · dsimp only [γ₂, meridionalLoop2, meridionalModelLoop, γ_m4]
      rw [if_neg (by norm_num : ¬ ((3 / 4 : ℝ) ≤ 1 / 4)),
        if_neg (by norm_num : ¬ ((3 / 4 : ℝ) ≤ 1 / 2)), if_pos le_rfl,
        if_neg (by norm_num : ¬ ((3 / 4 : ℝ) ≤ 1 / 4)),
        if_neg (by norm_num : ¬ ((3 / 4 : ℝ) ≤ 1 / 2)), if_pos le_rfl]
      have h34 : γ_m3 (3 / 4) = p_NE_in := by
        dsimp [γ_m3, p_NE_in]
        rw [show (71 / 4 : ℝ) - 62 * (3 / 4 - 1 / 2) = 9 / 4 by ring, hSq2_94]
      have h44 : γ_m4 (3 / 4) = p_NE_in := by
        apply hR3_ext <;> dsimp [γ_m4, p_NE_in, BraidClosure.mkR3] <;> ring
      change b_in (γ_m3 (3 / 4)) = G_ann (γ_m4 (3 / 4))
      rw [h34, h44, hCorner_G_eq_bin p_NE_in hp_NE_in_ann hp_NE_in_bdry]

  have hCont_γm1 : Continuous γ_m1 := by
    have hc : Continuous (fun t : ℝ => sqPerimParam 2 (9 / 4 + 62 * t)) :=
      hCont_sq2.comp (continuous_const.add (continuous_const.mul continuous_id))
    exact hCont_mkR3 hc.fst hc.snd continuous_const

  have hCont_γm2 : Continuous γ_m2 :=
    hCont_mkR3 continuous_const continuous_const (continuous_const.sub continuous_id)

  have hCont_γm3 : Continuous γ_m3 := by
    have hc : Continuous (fun t : ℝ => sqPerimParam 2 (71 / 4 - 62 * (t - 1 / 2))) :=
      hCont_sq2.comp
        (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))
    exact hCont_mkR3 hc.fst hc.snd continuous_const

  have hCont_γm4 : Continuous γ_m4 :=
    hCont_mkR3 continuous_const continuous_const (continuous_id.sub continuous_const)

  have hPaste4_Icc : ∀ {α : Type} [TopologicalSpace α] {f : ℝ → α},
      ContinuousOn f (Set.Icc (0 : ℝ) (1 / 4)) →
      ContinuousOn f (Set.Icc (1 / 4 : ℝ) (1 / 2)) →
      ContinuousOn f (Set.Icc (1 / 2 : ℝ) (3 / 4)) →
      ContinuousOn f (Set.Icc (3 / 4 : ℝ) 1) →
      ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    intro α _ f h1 h2 h3 h4
    have h12 : ContinuousOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
      have hU : Set.Icc (0 : ℝ) (1 / 4) ∪ Set.Icc (1 / 4 : ℝ) (1 / 2) = Set.Icc 0 (1 / 2) :=
        Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
      rw [← hU]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    have h123 : ContinuousOn f (Set.Icc (0 : ℝ) (3 / 4)) := by
      have hU : Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 / 2 : ℝ) (3 / 4) = Set.Icc 0 (3 / 4) :=
        Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
      rw [← hU]
      exact h12.union_of_isClosed h3 isClosed_Icc isClosed_Icc
    have hU : Set.Icc (0 : ℝ) (3 / 4) ∪ Set.Icc (3 / 4 : ℝ) 1 = Set.Icc 0 1 :=
      Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
    rw [← hU]
    exact h123.union_of_isClosed h4 isClosed_Icc isClosed_Icc

  have hCont_γ₂ : ContinuousOn γ₂ (Set.Icc (0 : ℝ) 1) := by
    refine hPaste4_Icc ?_ ?_ ?_ ?_
    · refine (hPA_out.1.comp hCont_γm1.continuousOn ?_).congr hEq_γ2_1
      intro t ht
      have hd : plTorusDist (γ_m1 t) = 1 / 2 := (hγm1_bdry_tube t ht).2
      exact ⟨by linarith, by linarith⟩
    · exact (hPA_ann.1.comp hCont_γm2.continuousOn hγm2_ann).congr hEq_γ2_2
    · refine (hPA_in.1.comp hCont_γm3.continuousOn ?_).congr hEq_γ2_3
      intro t ht
      have hd : plTorusDist (γ_m3 t) = 1 / 4 := (hγm3_bdry_tube t ht).2
      exact le_of_eq hd
    · exact (hPA_ann.1.comp hCont_γm4.continuousOn hγm4_ann).congr hEq_γ2_4

  have hClose_γ₂ : γ₂ 0 = γ₂ 1 := by
    rw [hEq_γ2_1 ⟨by norm_num, by norm_num⟩, hEq_γ2_4 ⟨by norm_num, by norm_num⟩]
    dsimp only
    have h10 : γ_m1 0 = p_NE_out := by
      dsimp [γ_m1, p_NE_out]
      rw [show (9 / 4 : ℝ) + 62 * 0 = 9 / 4 by ring, hSq2_94]
    have h41 : γ_m4 1 = p_NE_out := by
      apply hR3_ext <;> dsimp [γ_m4, p_NE_out, BraidClosure.mkR3] <;> ring
    rw [h10, h41, hCorner_G_eq_bout p_NE_out hp_NE_out_ann hp_NE_out_bdry]

  have hMaps_γ₂_tube : Set.MapsTo γ₂ (Set.Icc (0 : ℝ) 1) W_tube := by
    intro t ht
    by_cases h1 : t ≤ 1 / 4
    · have ht1 : t ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨ht.1, h1⟩
      rw [hEq_γ2_1 ht1]
      dsimp only
      obtain ⟨hu_tube, hu_bdry⟩ := hγm1_bdry_tube t ht1
      have hd : plTorusDist (γ_m1 t) = 1 / 2 := hu_bdry
      have hu_col : γ_m1 t ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, le_of_eq hd⟩
      rw [← hEq_βout (γ_m1 t) hu_bdry]
      refine ⟨hMaps_βout hu_col, ?_⟩
      rintro ⟨w, ⟨hw_ann, hw1⟩, hEq⟩
      have hw_wide : w ∈ shellPieceAnnWide := hSub_Ann_Wide hw_ann
      have hw_out_mem : G_ann w ∈ V_out \ O_in :=
        hEq ▸ (hProp_βout (γ_m1 t) hu_col).mpr hu_bdry
      have hw_bdry : w ∈ plTorusBdry (1 / 2) := (hProp_ann_out w hw_wide).mp hw_out_mem
      have hwd : plTorusDist w = 1 / 2 := hw_bdry
      have hw_col : w ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, le_of_eq hwd⟩
      rw [hCol_ann_out w hw_wide (by linarith)] at hEq
      have huw : w = γ_m1 t := hInj_βout hw_col hu_col hEq
      exact hAnn_open_not_tube w hw_ann hw1 (huw ▸ hu_tube)
    · by_cases h2 : t ≤ 1 / 2
      · have ht2 : t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, h2⟩
        rw [hEq_γ2_2 ht2]
        dsimp only
        have hu_ann : γ_m2 t ∈ shellPieceAnn := hγm2_ann t ht2
        refine ⟨hImg_ann (Set.mem_image_of_mem G_ann hu_ann), ?_⟩
        rintro ⟨w, ⟨hw_ann, hw1⟩, hEq⟩
        have hw_eq : w = γ_m2 t := hInj_ann hw_ann hu_ann hEq
        have h14 : |(γ_m2 t) 1| = 1 / 4 := by
          change |-(1 / 4 : ℝ)| = 1 / 4; norm_num
        rw [hw_eq, h14] at hw1
        linarith
      · by_cases h3 : t ≤ 3 / 4
        · have ht3 : t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := ⟨by linarith, h3⟩
          rw [hEq_γ2_3 ht3]
          dsimp only
          obtain ⟨hv_tube, hv_bdry⟩ := hγm3_bdry_tube t ht3
          have hd : plTorusDist (γ_m3 t) = 1 / 4 := hv_bdry
          have hv_col : γ_m3 t ∈ plTorusShell (1 / 4) (5 / 16) := ⟨le_of_eq hd.symm, by linarith⟩
          rw [← hEq_βin (γ_m3 t) hv_bdry]
          refine ⟨hMaps_βin hv_col, ?_⟩
          rintro ⟨w, ⟨hw_ann, hw1⟩, hEq⟩
          have hw_wide : w ∈ shellPieceAnnWide := hSub_Ann_Wide hw_ann
          have hw_in_mem : G_ann w ∈ N_in \ O_sub :=
            hEq ▸ (hProp_βin (γ_m3 t) hv_col).mpr hv_bdry
          have hw_bdry : w ∈ plTorusBdry (1 / 4) := (hProp_ann_in w hw_wide).mp hw_in_mem
          have hwd : plTorusDist w = 1 / 4 := hw_bdry
          have hw_col : w ∈ plTorusShell (1 / 4) (5 / 16) := ⟨le_of_eq hwd.symm, by linarith⟩
          rw [hCol_ann_in w hw_wide (by linarith)] at hEq
          have hvw : w = γ_m3 t := hInj_βin hw_col hv_col hEq
          exact hAnn_open_not_tube w hw_ann hw1 (hvw ▸ hv_tube)
        · have ht4 : t ∈ Set.Icc (3 / 4 : ℝ) 1 := ⟨by linarith, ht.2⟩
          rw [hEq_γ2_4 ht4]
          dsimp only
          have hu_ann : γ_m4 t ∈ shellPieceAnn := hγm4_ann t ht4
          refine ⟨hImg_ann (Set.mem_image_of_mem G_ann hu_ann), ?_⟩
          rintro ⟨w, ⟨hw_ann, hw1⟩, hEq⟩
          have hw_eq : w = γ_m4 t := hInj_ann hw_ann hu_ann hEq
          have h14 : |(γ_m4 t) 1| = 1 / 4 := by
            change |(1 / 4 : ℝ)| = 1 / 4; norm_num
          rw [hw_eq, h14] at hw1
          linarith

  
  have hc_cov : IsCoveringMap (fun x : ℝ => (x : AddCircle (1 : ℝ))) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)

  have hUI0 : ((0 : ↥unitInterval) : ℝ) = 0 := rfl
  have hUI1 : ((1 : ↥unitInterval) : ℝ) = 1 := rfl

  let I_q : Set ℝ := Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
  let B_br : ↥unitInterval × ↥I_q → R3 :=
    fun p => BraidClosure.mkR3 2 p.2.1 (1 / 4 + (1 / 4) * p.1.1)

  have hCont_Bbr : Continuous B_br :=
    hCont_mkR3 continuous_const (continuous_subtype_val.comp continuous_snd)
      (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))

  have hBbr_param : ∀ p : ↥unitInterval × ↥I_q,
      B_br p = modelTorusParam (1 / 4 + (1 / 4) * p.1.1)
        (((1 / 8 + p.2.1 / 16 : ℝ) : AddCircle (1 : ℝ)), ((3 / 8 : ℝ) : AddCircle (1 : ℝ))) :=
    fun p => (hParam_east (1 / 4 + (1 / 4) * p.1.1) p.2.1 ⟨by linarith [p.2.2.1], p.2.2.2⟩).symm

  have hBbr_dist : ∀ p : ↥unitInterval × ↥I_q,
      plTorusDist (B_br p) = 1 / 4 + (1 / 4) * p.1.1 := by
    intro p
    rw [hBbr_param p]
    exact hDist_param _ ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩ _

  have hBbr_ann : ∀ p : ↥unitInterval × ↥I_q, B_br p ∈ shellPieceAnn := by
    intro p
    refine ⟨⟨by linarith [hBbr_dist p, p.1.2.1], by linarith [hBbr_dist p, p.1.2.2]⟩,
      by change (0 : ℝ) ≤ 2; norm_num,
      by change |p.2.1| ≤ 1 / 4; exact abs_le.mpr ⟨p.2.2.1, p.2.2.2⟩⟩

  have hCont_G_Bbr : Continuous (fun p : ↥unitInterval × ↥I_q => G_ann (B_br p)) :=
    hPA_ann.1.comp_continuous hCont_Bbr hBbr_ann

  have hMem_G_Bbr : ∀ p : ↥unitInterval × ↥I_q, G_ann (B_br p) ∈ W :=
    fun p => hImg_ann (Set.mem_image_of_mem G_ann (hBbr_ann p))

  have hCont_Φ_G_Bbr : Continuous (fun p : ↥unitInterval × ↥I_q => Φ_col (G_ann (B_br p))) :=
    hPA_Φcol.1.comp_continuous hCont_G_Bbr hMem_G_Bbr

  have hCont_Fbr : Continuous
      (fun p : ↥unitInterval × ↥I_q => modelTorusProj (Φ_col (G_ann (B_br p)))) :=
    (hCont_proj.mono hShell_sub_punc).comp_continuous hCont_Φ_G_Bbr
      (fun p => hMaps_Φcol (hMem_G_Bbr p))

  let F_br1 : C(↥unitInterval × ↥I_q, AddCircle (1 : ℝ)) :=
    ⟨fun p => (modelTorusProj (Φ_col (G_ann (B_br p)))).1, hCont_Fbr.fst⟩
  let F_br2 : C(↥unitInterval × ↥I_q, AddCircle (1 : ℝ)) :=
    ⟨fun p => (modelTorusProj (Φ_col (G_ann (B_br p)))).2, hCont_Fbr.snd⟩

  have hFbr_0 : ∀ y : ↥I_q,
      modelTorusProj (Φ_col (G_ann (B_br (0, y)))) =
        (((1 / 8 + y.1 / 16 : ℝ) : AddCircle (1 : ℝ)), ((3 / 8 : ℝ) : AddCircle (1 : ℝ))) := by
    intro y
    have hd : plTorusDist (B_br (0, y)) = 1 / 4 := by
      rw [hBbr_dist (0, y), hUI0]; ring
    have hwide : B_br (0, y) ∈ shellPieceAnnWide := hSub_Ann_Wide (hBbr_ann (0, y))
    have hcol : B_br (0, y) ∈ plTorusShell (1 / 4) (5 / 16) := ⟨by linarith, by linarith⟩
    rw [hCol_ann_in _ hwide (by linarith), hInv_βin _ hcol, hBbr_param (0, y), hUI0]
    simpa using hProj_param (1 / 4) ⟨by norm_num, by norm_num⟩
      (((1 / 8 + y.1 / 16 : ℝ) : AddCircle (1 : ℝ)), ((3 / 8 : ℝ) : AddCircle (1 : ℝ)))

  have hFbr_1 : ∀ y : ↥I_q,
      modelTorusProj (Φ_col (G_ann (B_br (1, y)))) =
        (((1 / 8 + y.1 / 16 : ℝ) : AddCircle (1 : ℝ)), ((3 / 8 : ℝ) : AddCircle (1 : ℝ))) := by
    intro y
    have hd : plTorusDist (B_br (1, y)) = 1 / 2 := by
      rw [hBbr_dist (1, y), hUI1]; ring
    have hwide : B_br (1, y) ∈ shellPieceAnnWide := hSub_Ann_Wide (hBbr_ann (1, y))
    have hcol : B_br (1, y) ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, by linarith⟩
    rw [hCol_ann_out _ hwide (by linarith), hInv_βout _ hcol, hBbr_param (1, y), hUI1]
    have h12 : (1 / 4 : ℝ) + (1 / 4) * 1 = 1 / 2 := by ring
    rw [h12]
    exact hProj_param (1 / 2) ⟨by norm_num, by norm_num⟩
      (((1 / 8 + y.1 / 16 : ℝ) : AddCircle (1 : ℝ)), ((3 / 8 : ℝ) : AddCircle (1 : ℝ)))

  let g1_0 : C(↥I_q, ℝ) :=
    ⟨fun y => 1 / 8 + y.1 / 16,
     continuous_const.add (continuous_subtype_val.div_const 16)⟩
  let g2_0 : C(↥I_q, ℝ) := ContinuousMap.const ↥I_q (3 / 8)

  have hLift1_init : ∀ y : ↥I_q, F_br1 (0, y) = (g1_0 y : AddCircle (1 : ℝ)) :=
    fun y => congrArg Prod.fst (hFbr_0 y)
  have hLift2_init : ∀ y : ↥I_q, F_br2 (0, y) = (g2_0 y : AddCircle (1 : ℝ)) :=
    fun y => congrArg Prod.snd (hFbr_0 y)

  let F1_til : C(↥unitInterval × ↥I_q, ℝ) := hc_cov.liftHomotopy F_br1 g1_0 hLift1_init
  let F2_til : C(↥unitInterval × ↥I_q, ℝ) := hc_cov.liftHomotopy F_br2 g2_0 hLift2_init

  have hF1_zero : ∀ y : ↥I_q, F1_til (0, y) = 1 / 8 + y.1 / 16 :=
    fun y => hc_cov.liftHomotopy_zero F_br1 g1_0 hLift1_init y
  have hF2_zero : ∀ y : ↥I_q, F2_til (0, y) = 3 / 8 :=
    fun y => hc_cov.liftHomotopy_zero F_br2 g2_0 hLift2_init y

  have hF1_lifts : ∀ p : ↥unitInterval × ↥I_q,
      ((F1_til p : ℝ) : AddCircle (1 : ℝ)) = F_br1 p :=
    fun p => congrFun (hc_cov.liftHomotopy_lifts F_br1 g1_0 hLift1_init) p
  have hF2_lifts : ∀ p : ↥unitInterval × ↥I_q,
      ((F2_til p : ℝ) : AddCircle (1 : ℝ)) = F_br2 p :=
    fun p => congrFun (hc_cov.liftHomotopy_lifts F_br2 g2_0 hLift2_init) p

  have hConst_of_proj_zero : ∀ {a b : ℝ} (hab : a ≤ b)
      (δ : ↥(Set.Icc a b) → ℝ), Continuous δ →
      (∀ x, ((δ x : ℝ) : AddCircle (1 : ℝ)) = 0) →
      ∀ x, δ x = δ ⟨a, ⟨le_rfl, hab⟩⟩ := by
    intro a b hab δ hCont hProj x
    haveI : PreconnectedSpace ↥(Set.Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
    have hEq := hc_cov.eq_of_comp_eq hCont continuous_const
      (by
        ext y
        change ((δ y : ℝ) : AddCircle (1 : ℝ)) = ((δ ⟨a, ⟨le_rfl, hab⟩⟩ : ℝ) : AddCircle (1 : ℝ))
        rw [hProj y, hProj ⟨a, ⟨le_rfl, hab⟩⟩])
      ⟨a, ⟨le_rfl, hab⟩⟩ rfl
    exact congrFun hEq x

  let y_lo : ↥I_q := ⟨-(1 / 4), ⟨by norm_num, by norm_num⟩⟩
  let y_hi : ↥I_q := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩
  let Δ₁ : ℝ := F1_til (1, y_lo) - (1 / 8 + y_lo.1 / 16)
  let Δ₂ : ℝ := F2_til (1, y_lo) - 3 / 8

  have hδ1_proj : ∀ y : ↥I_q,
      (((F1_til (1, y) - (1 / 8 + y.1 / 16) : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
    intro y
    change QuotientAddGroup.mk' _ (F1_til (1, y) - (1 / 8 + y.1 / 16)) = 0
    rw [map_sub]
    change ((F1_til (1, y) : ℝ) : AddCircle (1 : ℝ)) -
      ((1 / 8 + y.1 / 16 : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [hF1_lifts (1, y), show F_br1 (1, y) = ((1 / 8 + y.1 / 16 : ℝ) : AddCircle (1 : ℝ)) from
      congrArg Prod.fst (hFbr_1 y), sub_self]

  have hδ2_proj : ∀ y : ↥I_q,
      (((F2_til (1, y) - 3 / 8 : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
    intro y
    change QuotientAddGroup.mk' _ (F2_til (1, y) - 3 / 8) = 0
    rw [map_sub]
    change ((F2_til (1, y) : ℝ) : AddCircle (1 : ℝ)) - ((3 / 8 : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [hF2_lifts (1, y), show F_br2 (1, y) = ((3 / 8 : ℝ) : AddCircle (1 : ℝ)) from
      congrArg Prod.snd (hFbr_1 y), sub_self]

  have hF1_one : ∀ y : ↥I_q, F1_til (1, y) = 1 / 8 + y.1 / 16 + Δ₁ := by
    intro y
    have hEq := hConst_of_proj_zero (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4)
      (fun z : ↥I_q => F1_til (1, z) - (1 / 8 + z.1 / 16))
      ((F1_til.continuous.comp (continuous_const.prodMk continuous_id)).sub
        (continuous_const.add (continuous_subtype_val.div_const 16)))
      hδ1_proj y
    dsimp [Δ₁, y_lo] at hEq ⊢
    linarith

  have hF2_one : ∀ y : ↥I_q, F2_til (1, y) = 3 / 8 + Δ₂ := by
    intro y
    have hEq := hConst_of_proj_zero (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4)
      (fun z : ↥I_q => F2_til (1, z) - 3 / 8)
      ((F2_til.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const)
      hδ2_proj y
    dsimp [Δ₂, y_lo] at hEq ⊢
    linarith

  have hΔ1_coe : ((Δ₁ : ℝ) : AddCircle (1 : ℝ)) = 0 := hδ1_proj y_lo
  have hΔ2_coe : ((Δ₂ : ℝ) : AddCircle (1 : ℝ)) = 0 := hδ2_proj y_lo

  let clampUI : ℝ → ↥unitInterval := fun x =>
    ⟨max 0 (min 1 x),
     ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

  have hCont_clampUI : Continuous clampUI :=
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

  have hClampUI_eq : ∀ {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1), clampUI x = ⟨x, hx⟩ := by
    intro x hx
    ext
    change max 0 (min 1 x) = x
    rw [min_eq_right hx.2, max_eq_right hx.1]

  let γ_til : ℝ → ℝ × ℝ := fun t =>
    if t ≤ 1 / 4 then (Δ₁ + 9 / 64 + (31 / 8) * t, Δ₂ + 3 / 8)
    else if t ≤ 1 / 2 then
      (1 + F1_til (clampUI (2 - 4 * t), y_lo), F2_til (clampUI (2 - 4 * t), y_lo))
    else if t ≤ 3 / 4 then (71 / 64 - (31 / 8) * (t - 1 / 2), 3 / 8)
    else (F1_til (clampUI (4 * t - 3), y_hi), F2_til (clampUI (4 * t - 3), y_hi))

  have hEq_γtil_1 : Set.EqOn γ_til
      (fun t => (Δ₁ + 9 / 64 + (31 / 8) * t, Δ₂ + 3 / 8)) (Set.Icc (0 : ℝ) (1 / 4)) := by
    intro t ht; dsimp only [γ_til]; rw [if_pos ht.2]

  have hEq_γtil_2 : Set.EqOn γ_til
      (fun t => (1 + F1_til (clampUI (2 - 4 * t), y_lo), F2_til (clampUI (2 - 4 * t), y_lo)))
      (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    intro t ht
    rcases lt_or_eq_of_le ht.1 with hlt | rfl
    · dsimp only [γ_til]; rw [if_neg (not_le.mpr hlt), if_pos ht.2]
    · dsimp only [γ_til]; rw [if_pos le_rfl]
      have hc1 : clampUI (2 - 4 * (1 / 4 : ℝ)) = (1 : ↥unitInterval) := by
        ext; change max (0 : ℝ) (min 1 (2 - 4 * (1 / 4))) = 1; norm_num
      rw [hc1, hF1_one y_lo, hF2_one y_lo]
      dsimp [y_lo]; ext <;> dsimp <;> ring

  have hEq_γtil_3 : Set.EqOn γ_til
      (fun t => (71 / 64 - (31 / 8) * (t - 1 / 2), (3 / 8 : ℝ)))
      (Set.Icc (1 / 2 : ℝ) (3 / 4)) := by
    intro t ht
    rcases lt_or_eq_of_le ht.1 with hlt | rfl
    · dsimp only [γ_til]
      rw [if_neg (by linarith : ¬ (t ≤ 1 / 4)), if_neg (not_le.mpr hlt), if_pos ht.2]
    · dsimp only [γ_til]
      rw [if_neg (by norm_num : ¬ ((1 / 2 : ℝ) ≤ 1 / 4)), if_pos le_rfl]
      have hc0 : clampUI (2 - 4 * (1 / 2 : ℝ)) = (0 : ↥unitInterval) := by
        ext; change max (0 : ℝ) (min 1 (2 - 4 * (1 / 2))) = 0; norm_num
      rw [hc0, hF1_zero y_lo, hF2_zero y_lo]
      dsimp [y_lo]; ext <;> dsimp <;> ring

  have hEq_γtil_4 : Set.EqOn γ_til
      (fun t => (F1_til (clampUI (4 * t - 3), y_hi), F2_til (clampUI (4 * t - 3), y_hi)))
      (Set.Icc (3 / 4 : ℝ) 1) := by
    intro t ht
    rcases lt_or_eq_of_le ht.1 with hlt | rfl
    · dsimp only [γ_til]
      rw [if_neg (by linarith : ¬ (t ≤ 1 / 4)), if_neg (by linarith : ¬ (t ≤ 1 / 2)),
        if_neg (not_le.mpr hlt)]
    · dsimp only [γ_til]
      rw [if_neg (by norm_num : ¬ ((3 / 4 : ℝ) ≤ 1 / 4)),
        if_neg (by norm_num : ¬ ((3 / 4 : ℝ) ≤ 1 / 2)), if_pos le_rfl]
      have hc0 : clampUI (4 * (3 / 4 : ℝ) - 3) = (0 : ↥unitInterval) := by
        ext; change max (0 : ℝ) (min 1 (4 * (3 / 4) - 3)) = 0; norm_num
      rw [hc0, hF1_zero y_hi, hF2_zero y_hi]
      dsimp [y_hi]; ext <;> dsimp <;> ring

  have hCont_γtil : ContinuousOn γ_til (Set.Icc (0 : ℝ) 1) := by
    refine hPaste4_Icc ?_ ?_ ?_ ?_
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
        continuous_const).continuousOn.congr hEq_γtil_1
    · have hc : Continuous (fun t : ℝ => (clampUI (2 - 4 * t), y_lo)) :=
        (hCont_clampUI.comp (continuous_const.sub (continuous_const.mul continuous_id))).prodMk
          continuous_const
      exact ((continuous_const.add (F1_til.continuous.comp hc)).prodMk
        (F2_til.continuous.comp hc)).continuousOn.congr hEq_γtil_2
    · exact ((continuous_const.sub
        (continuous_const.mul (continuous_id.sub continuous_const))).prodMk
        continuous_const).continuousOn.congr hEq_γtil_3
    · have hc : Continuous (fun t : ℝ => (clampUI (4 * t - 3), y_hi)) :=
        (hCont_clampUI.comp ((continuous_const.mul continuous_id).sub continuous_const)).prodMk
          continuous_const
      exact ((F1_til.continuous.comp hc).prodMk
        (F2_til.continuous.comp hc)).continuousOn.congr hEq_γtil_4

  have hClose_γtil : γ_til 0 = γ_til 1 := by
    rw [hEq_γtil_1 ⟨by norm_num, by norm_num⟩, hEq_γtil_4 ⟨by norm_num, by norm_num⟩]
    dsimp only
    have hc1 : clampUI (4 * (1 : ℝ) - 3) = (1 : ↥unitInterval) := by
      ext; change max (0 : ℝ) (min 1 (4 * 1 - 3)) = 1; norm_num
    rw [hc1, hF1_one y_hi, hF2_one y_hi]
    dsimp [y_hi]; ext <;> dsimp <;> ring

  have hProj_γtil : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (((γ_til t).1 : AddCircle (1 : ℝ)), ((γ_til t).2 : AddCircle (1 : ℝ))) =
        modelTorusProj (Φ_col (γ₂ t)) := by
    intro t ht
    by_cases h1 : t ≤ 1 / 4
    · have ht1 : t ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨ht.1, h1⟩
      rw [hEq_γtil_1 ht1, hEq_γ2_1 ht1]
      dsimp only
      have hu_bdry : γ_m1 t ∈ plTorusBdry (1 / 2) := (hγm1_bdry_tube t ht1).2
      have hd : plTorusDist (γ_m1 t) = 1 / 2 := hu_bdry
      have hu_col : γ_m1 t ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, le_of_eq hd⟩
      rw [← hEq_βout (γ_m1 t) hu_bdry, hInv_βout (γ_m1 t) hu_col]
      have hEqP : γ_m1 t = modelTorusParam (1 / 2)
          (((9 / 64 + (31 / 8) * t : ℝ) : AddCircle (1 : ℝ)), ((3 / 8 : ℝ) : AddCircle (1 : ℝ))) := by
        dsimp only [γ_m1]
        rw [← hParam_38 (1 / 2) (9 / 4 + 62 * t),
          show (9 / 4 + 62 * t) / 16 = 9 / 64 + (31 / 8) * t by ring]
      rw [hEqP, hProj_param (1 / 2) ⟨by norm_num, by norm_num⟩]
      have hc1 : ((Δ₁ + 9 / 64 + (31 / 8) * t : ℝ) : AddCircle (1 : ℝ)) =
          ((9 / 64 + (31 / 8) * t : ℝ) : AddCircle (1 : ℝ)) := by
        rw [add_assoc]
        change QuotientAddGroup.mk' _ (Δ₁ + (9 / 64 + (31 / 8) * t)) = _
        rw [map_add]
        change ((Δ₁ : ℝ) : AddCircle (1 : ℝ)) + ((9 / 64 + (31 / 8) * t : ℝ) : AddCircle (1 : ℝ)) = _
        rw [hΔ1_coe, zero_add]
      have hc2 : ((Δ₂ + 3 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((3 / 8 : ℝ) : AddCircle (1 : ℝ)) := by
        change QuotientAddGroup.mk' _ (Δ₂ + 3 / 8) = _
        rw [map_add]
        change ((Δ₂ : ℝ) : AddCircle (1 : ℝ)) + ((3 / 8 : ℝ) : AddCircle (1 : ℝ)) = _
        rw [hΔ2_coe, zero_add]
      rw [hc1, hc2]
    · by_cases h2 : t ≤ 1 / 2
      · have ht2 : t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith, h2⟩
        rw [hEq_γtil_2 ht2, hEq_γ2_2 ht2]
        dsimp only
        have hs : 2 - 4 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht2.2], by linarith [ht2.1]⟩
        rw [hClampUI_eq hs, hCoe_one_add, hF1_lifts, hF2_lifts]
        have hBeq : B_br (⟨2 - 4 * t, hs⟩, y_lo) = γ_m2 t := by
          apply hR3_ext <;> dsimp [B_br, γ_m2, y_lo, BraidClosure.mkR3] <;> ring
        change (F_br1 (⟨2 - 4 * t, hs⟩, y_lo), F_br2 (⟨2 - 4 * t, hs⟩, y_lo)) = _
        dsimp [F_br1, F_br2]
        rw [hBeq]
      · by_cases h3 : t ≤ 3 / 4
        · have ht3 : t ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := ⟨by linarith, h3⟩
          rw [hEq_γtil_3 ht3, hEq_γ2_3 ht3]
          dsimp only
          have hv_bdry : γ_m3 t ∈ plTorusBdry (1 / 4) := (hγm3_bdry_tube t ht3).2
          have hd : plTorusDist (γ_m3 t) = 1 / 4 := hv_bdry
          have hv_col : γ_m3 t ∈ plTorusShell (1 / 4) (5 / 16) := ⟨le_of_eq hd.symm, by linarith⟩
          rw [← hEq_βin (γ_m3 t) hv_bdry, hInv_βin (γ_m3 t) hv_col]
          have hEqP : γ_m3 t = modelTorusParam (1 / 4)
              (((71 / 64 - (31 / 8) * (t - 1 / 2) : ℝ) : AddCircle (1 : ℝ)),
               ((3 / 8 : ℝ) : AddCircle (1 : ℝ))) := by
            dsimp only [γ_m3]
            rw [← hParam_38 (1 / 4) (71 / 4 - 62 * (t - 1 / 2)),
              show (71 / 4 - 62 * (t - 1 / 2)) / 16 = 71 / 64 - (31 / 8) * (t - 1 / 2) by ring]
          rw [hEqP, hProj_param (1 / 4) ⟨by norm_num, by norm_num⟩]
        · have ht4 : t ∈ Set.Icc (3 / 4 : ℝ) 1 := ⟨by linarith, ht.2⟩
          rw [hEq_γtil_4 ht4, hEq_γ2_4 ht4]
          dsimp only
          have hs : 4 * t - 3 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht4.1], by linarith [ht4.2]⟩
          rw [hClampUI_eq hs, hF1_lifts, hF2_lifts]
          have hBeq : B_br (⟨4 * t - 3, hs⟩, y_hi) = γ_m4 t := by
            apply hR3_ext <;> dsimp [B_br, γ_m4, y_hi, BraidClosure.mkR3] <;> ring
          change (F_br1 (⟨4 * t - 3, hs⟩, y_hi), F_br2 (⟨4 * t - 3, hs⟩, y_hi)) = _
          dsimp [F_br1, F_br2]
          rw [hBeq]

  have hMaps_γ₂_W : Set.MapsTo γ₂ (Set.Icc (0 : ℝ) 1) W :=
    hMaps_γ₂_tube.mono_right Set.sdiff_subset

  have hNull_shell : IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ_col ∘ γ₂) := by
    let r_fn : ℝ → ℝ := fun t => plTorusDist (Φ_col (γ₂ t))
    let H_sh : ℝ × ℝ → R3 := fun p =>
      modelTorusParam ((1 - p.1) * r_fn p.2 + p.1 * r_fn 0)
        ((((1 - p.1) * (γ_til p.2).1 + p.1 * (γ_til 0).1 : ℝ) : AddCircle (1 : ℝ)),
         (((1 - p.1) * (γ_til p.2).2 + p.1 * (γ_til 0).2 : ℝ) : AddCircle (1 : ℝ)))
    have hCont_r : ContinuousOn r_fn (Set.Icc (0 : ℝ) 1) :=
      hCont_dist.comp_continuousOn (hPA_Φcol.1.comp hCont_γ₂ hMaps_γ₂_W)
    refine ⟨H_sh, ?_, ?_, ?_, ?_⟩
    · have hArg : ContinuousOn
          (fun p : ℝ × ℝ =>
            ((1 - p.1) * r_fn p.2 + p.1 * r_fn 0,
             ((((1 - p.1) * (γ_til p.2).1 + p.1 * (γ_til 0).1 : ℝ) : AddCircle (1 : ℝ)),
              (((1 - p.1) * (γ_til p.2).2 + p.1 * (γ_til 0).2 : ℝ) : AddCircle (1 : ℝ)))))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        have hc_s : ContinuousOn Prod.fst (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          continuous_fst.continuousOn
        have hc_r2 : ContinuousOn (fun p : ℝ × ℝ => r_fn p.2)
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          hCont_r.comp continuous_snd.continuousOn (fun _ hp => hp.2)
        have hc_g1 : ContinuousOn (fun p : ℝ × ℝ => (γ_til p.2).1)
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          continuous_fst.comp_continuousOn
            (hCont_γtil.comp continuous_snd.continuousOn (fun _ hp => hp.2))
        have hc_g2 : ContinuousOn (fun p : ℝ × ℝ => (γ_til p.2).2)
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          continuous_snd.comp_continuousOn
            (hCont_γtil.comp continuous_snd.continuousOn (fun _ hp => hp.2))
        exact (((continuousOn_const.sub hc_s).mul hc_r2).add (hc_s.mul continuousOn_const)).prodMk
          ((continuous_quotient_mk'.comp_continuousOn
              (((continuousOn_const.sub hc_s).mul hc_g1).add (hc_s.mul continuousOn_const))).prodMk
            (continuous_quotient_mk'.comp_continuousOn
              (((continuousOn_const.sub hc_s).mul hc_g2).add (hc_s.mul continuousOn_const))))
      exact hCont_param.comp_continuousOn hArg
    · intro s hs t ht
      have hr_t : Φ_col (γ₂ t) ∈ plTorusShell (1 / 4) (1 / 2) := hMaps_Φcol (hMaps_γ₂_W ht)
      have hr_0 : Φ_col (γ₂ 0) ∈ plTorusShell (1 / 4) (1 / 2) :=
        hMaps_Φcol (hMaps_γ₂_W ⟨by norm_num, by norm_num⟩)
      have hlo : 1 / 4 ≤ (1 - s) * r_fn t + s * r_fn 0 := by
        dsimp [r_fn]
        calc (1 / 4 : ℝ) = (1 - s) * (1 / 4) + s * (1 / 4) := by ring
          _ ≤ (1 - s) * plTorusDist (Φ_col (γ₂ t)) + s * plTorusDist (Φ_col (γ₂ 0)) :=
              add_le_add (mul_le_mul_of_nonneg_left hr_t.1 (by linarith [hs.2]))
                (mul_le_mul_of_nonneg_left hr_0.1 hs.1)
      have hhi : (1 - s) * r_fn t + s * r_fn 0 ≤ 1 / 2 := by
        dsimp [r_fn]
        calc (1 - s) * plTorusDist (Φ_col (γ₂ t)) + s * plTorusDist (Φ_col (γ₂ 0))
            ≤ (1 - s) * (1 / 2) + s * (1 / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hr_t.2 (by linarith [hs.2]))
                (mul_le_mul_of_nonneg_left hr_0.2 hs.1)
          _ = 1 / 2 := by ring
      have hd : plTorusDist (H_sh (s, t)) = (1 - s) * r_fn t + s * r_fn 0 :=
        hDist_param _ ⟨by linarith, by linarith⟩ _
      exact ⟨by linarith, by linarith⟩
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp only [H_sh, r_fn, Function.comp_apply]
        simp only [sub_zero, one_mul, zero_mul, add_zero]
        rw [hProj_γtil t ht]
        exact (hParam_proj (Φ_col (γ₂ t))
          (hShell_sub_punc (hMaps_Φcol (hMaps_γ₂_W ht)))).2
      · dsimp only [H_sh, r_fn, Function.comp_apply]
        simp only [sub_self, zero_mul, one_mul, zero_add]
        rw [hProj_γtil 0 ⟨by norm_num, by norm_num⟩]
        exact (hParam_proj (Φ_col (γ₂ 0))
          (hShell_sub_punc (hMaps_Φcol (hMaps_γ₂_W ⟨by norm_num, by norm_num⟩)))).2
    · intro s _
      dsimp only [H_sh, r_fn]
      rw [← hClose_γ₂, ← hClose_γtil]

  have hNull_W : IsNullhomotopicLoopIn W γ₂ :=
    hLoopReflect_col γ₂ hCont_γ₂ hClose_γ₂ hMaps_γ₂_W hNull_shell

  
  obtain ⟨H₀, hCont_H₀, hMaps_H₀, hEnd_H₀, hLoop_H₀⟩ := hNull_W

  let I₂ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let Q : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1

  have hSq1_inj_Ico : Set.InjOn (sqPerimParam 1) (Set.Ico (0 : ℝ) 8) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    rw [hSq1_eval u₁ hu₁, hSq1_eval u₂ hu₂] at hEq
    split_ifs at hEq <;>
      (rcases Prod.mk.inj hEq with ⟨he1, he2⟩; linarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2])

  have hSq1_surj_unit : ∀ w₁ w₂ : ℝ, max (|w₁|) (|w₂|) = 1 →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * t) = (w₁, w₂) := by
    intro w₁ w₂ hmax
    have hw1_abs : |w₁| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hmax)
    have hw2_abs : |w₂| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hmax)
    rcases abs_le.mp hw1_abs with ⟨hw1_lo, hw1_hi⟩
    rcases abs_le.mp hw2_abs with ⟨hw2_lo, hw2_hi⟩
    rcases le_total (|w₁|) (|w₂|) with hle | hge
    · have hw2_eq1 : |w₂| = 1 := by rw [max_eq_right hle] at hmax; exact hmax
      rcases eq_or_eq_neg_of_abs_eq hw2_eq1 with rfl | rfl
      · refine ⟨(3 - w₁) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [show (8 : ℝ) * ((3 - w₁) / 8) = 3 - w₁ by ring,
          hSq1_eval (3 - w₁) ⟨by linarith, by linarith⟩]
        split_ifs <;> ext <;> dsimp <;> linarith
      · rcases lt_or_eq_of_le hw1_hi with hw1_lt | rfl
        · refine ⟨(7 + w₁) / 8, ⟨by linarith, by linarith⟩, ?_⟩
          rw [show (8 : ℝ) * ((7 + w₁) / 8) = 7 + w₁ by ring,
            hSq1_eval (7 + w₁) ⟨by linarith, by linarith⟩]
          split_ifs <;> ext <;> dsimp <;> linarith
        · exact ⟨1, ⟨by norm_num, by norm_num⟩, by simpa using hSq1_eight⟩
    · have hw1_eq1 : |w₁| = 1 := by rw [max_eq_left hge] at hmax; exact hmax
      rcases eq_or_eq_neg_of_abs_eq hw1_eq1 with rfl | rfl
      · refine ⟨(1 + w₂) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [show (8 : ℝ) * ((1 + w₂) / 8) = 1 + w₂ by ring,
          hSq1_eval (1 + w₂) ⟨by linarith, by linarith⟩]
        split_ifs <;> ext <;> dsimp <;> linarith
      · refine ⟨(5 - w₂) / 8, ⟨by linarith, by linarith⟩, ?_⟩
        rw [show (8 : ℝ) * ((5 - w₂) / 8) = 5 - w₂ by ring,
          hSq1_eval (5 - w₂) ⟨by linarith, by linarith⟩]
        split_ifs <;> ext <;> dsimp <;> linarith

  let Ψ_sq : ℝ × ℝ → ℝ × ℝ := fun p =>
    let w := sqPerimParam 1 (8 * p.2)
    ((1 - p.1) * w.1, (1 - p.1) * w.2)

  have hCont_Ψsq : Continuous Ψ_sq := by
    have hw : Continuous (fun p : ℝ × ℝ => sqPerimParam 1 (8 * p.2)) :=
      hCont_sq1.comp (continuous_const.mul continuous_snd)
    exact ((continuous_const.sub continuous_fst).mul hw.fst).prodMk
      ((continuous_const.sub continuous_fst).mul hw.snd)

  have hΨsq_max : ∀ p ∈ I₂, max (|(Ψ_sq p).1|) (|(Ψ_sq p).2|) = 1 - p.1 := by
    intro p hp
    have h1s : 0 ≤ 1 - p.1 := by linarith [hp.1.2]
    dsimp only [Ψ_sq]
    rw [abs_mul, abs_mul, abs_of_nonneg h1s, ← mul_max_of_nonneg _ _ h1s,
      hSqPerim1_max (8 * p.2), mul_one]

  have hMaps_Ψsq : Set.MapsTo Ψ_sq I₂ Q := by
    intro p hp
    have hmax := hΨsq_max p hp
    have h1 : |(Ψ_sq p).1| ≤ 1 := le_trans (le_max_left _ _) (by linarith [hp.1.1])
    have h2 : |(Ψ_sq p).2| ≤ 1 := le_trans (le_max_right _ _) (by linarith [hp.1.1])
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩

  let Ψ_res : ↥I₂ → ↥Q := fun p => ⟨Ψ_sq p.1, hMaps_Ψsq p.2⟩

  have hCont_Ψres : Continuous Ψ_res :=
    (hCont_Ψsq.comp continuous_subtype_val).subtype_mk _

  have hSurj_Ψres : Function.Surjective Ψ_res := by
    rintro ⟨⟨x₁, x₂⟩, hq⟩
    let r : ℝ := max (|x₁|) (|x₂|)
    have hr_nonneg : 0 ≤ r := le_trans (abs_nonneg _) (le_max_left _ _)
    have hr_le1 : r ≤ 1 := max_le (abs_le.mpr hq.1) (abs_le.mpr hq.2)
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
    · have hx1 : x₁ = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) (le_of_eq hr0.symm)) (abs_nonneg _))
      have hx2 : x₂ = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) (le_of_eq hr0.symm)) (abs_nonneg _))
      refine ⟨⟨(1, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩, ?_⟩
      ext <;> simp [Ψ_res, Ψ_sq, hx1, hx2]
    · have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hw_max : max (|x₁ / r|) (|x₂ / r|) = 1 := by
        rw [abs_div, abs_div, abs_of_pos hr_pos, div_eq_mul_inv, div_eq_mul_inv,
          mul_comm (|x₁|), mul_comm (|x₂|), ← mul_max_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hr_pos))]
        exact inv_mul_cancel₀ hr_ne
      obtain ⟨t, ht, hwt⟩ := hSq1_surj_unit (x₁ / r) (x₂ / r) hw_max
      refine ⟨⟨(1 - r, t), ⟨⟨by linarith, by linarith⟩, ht⟩⟩, ?_⟩
      ext <;> dsimp [Ψ_res, Ψ_sq] <;> rw [hwt] <;> dsimp <;> field_simp [hr_ne] <;> ring

  haveI : CompactSpace ↥I₂ := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hQuot_Ψ : Topology.IsQuotientMap Ψ_res :=
    Topology.IsQuotientMap.of_surjective_continuous hSurj_Ψres hCont_Ψres

  have hFiber_H₀ : ∀ p₁ p₂ : ↥I₂, Ψ_res p₁ = Ψ_res p₂ → H₀ p₁.1 = H₀ p₂.1 := by
    rintro ⟨⟨s₁, t₁⟩, hp₁⟩ ⟨⟨s₂, t₂⟩, hp₂⟩ hEq
    have hEq_val : Ψ_sq (s₁, t₁) = Ψ_sq (s₂, t₂) := congrArg Subtype.val hEq
    have hs_eq : s₁ = s₂ := by
      have hm1 := hΨsq_max (s₁, t₁) hp₁
      have hm2 := hΨsq_max (s₂, t₂) hp₂
      rw [hEq_val] at hm1
      dsimp at hm1 hm2
      linarith
    subst hs_eq
    rcases eq_or_lt_of_le hp₁.1.2 with rfl | hs_lt
    · rw [(hEnd_H₀ t₁ hp₁.2).2, (hEnd_H₀ t₂ hp₂.2).2]
    · have h1s_ne : (1 - s₁ : ℝ) ≠ 0 := by linarith
      have hw_eq : sqPerimParam 1 (8 * t₁) = sqPerimParam 1 (8 * t₂) := by
        rcases Prod.mk.inj hEq_val with ⟨h1, h2⟩
        dsimp [Ψ_sq] at h1 h2
        exact Prod.ext (mul_left_cancel₀ h1s_ne h1) (mul_left_cancel₀ h1s_ne h2)
      let wrap : ℝ → ℝ := fun t => if t = 1 then 0 else t
      have hWrap_mem : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → 8 * wrap t ∈ Set.Ico (0 : ℝ) 8 := by
        intro t ht
        dsimp [wrap]
        split_ifs with h
        · norm_num
        · exact ⟨by linarith [ht.1], by linarith [lt_of_le_of_ne ht.2 h]⟩
      have hWrap_sq : ∀ t : ℝ, sqPerimParam 1 (8 * wrap t) = sqPerimParam 1 (8 * t) := by
        intro t
        dsimp [wrap]
        split_ifs with h
        · rw [h, mul_zero, mul_one, hSq1_zero, hSq1_eight]
        · rfl
      have hWrap_H : ∀ t : ℝ, H₀ (s₁, wrap t) = H₀ (s₁, t) := by
        intro t
        dsimp [wrap]
        split_ifs with h
        · rw [h, hLoop_H₀ s₁ hp₁.1]
        · rfl
      have h8_eq : 8 * wrap t₁ = 8 * wrap t₂ := by
        refine hSq1_inj_Ico (hWrap_mem hp₁.2) (hWrap_mem hp₂.2) ?_
        rw [hWrap_sq, hWrap_sq, hw_eq]
      have hw_t_eq : wrap t₁ = wrap t₂ := by linarith
      rw [← hWrap_H t₁, ← hWrap_H t₂, hw_t_eq]

  let f₀_sub : ↥Q → R3 := fun q => H₀ (Function.surjInv hSurj_Ψres q).1

  have hf₀_factor : ∀ p : ↥I₂, f₀_sub (Ψ_res p) = H₀ p.1 := by
    intro p
    exact hFiber_H₀ _ p (Function.surjInv_eq hSurj_Ψres (Ψ_res p))

  have hCont_f₀ : Continuous f₀_sub := by
    rw [hQuot_Ψ.continuous_iff]
    have hEq : f₀_sub ∘ Ψ_res = I₂.restrict H₀ := by
      funext p
      exact hf₀_factor p
    rw [hEq]
    exact continuousOn_iff_continuous_restrict.mp hCont_H₀

  have hMem_f₀_W : ∀ q : ↥Q, f₀_sub q ∈ W := by
    intro q
    let p := Function.surjInv hSurj_Ψres q
    exact hMaps_H₀ p.1.1 p.2.1 p.1.2 p.2.2

  have hMem_f₀_bdry : ∀ q : ↥Q, max (|q.1.1|) (|q.1.2|) = 1 → f₀_sub q ∈ W_tube := by
    intro q hmax
    obtain ⟨p, rfl⟩ := hSurj_Ψres q
    rw [hf₀_factor p]
    have hm := hΨsq_max p.1 p.2
    have hs0 : p.1.1 = 0 := by
      change max (|(Ψ_sq p.1).1|) (|(Ψ_sq p.1).2|) = 1 at hmax
      linarith
    rcases p with ⟨⟨s, t⟩, hp⟩
    dsimp at hs0
    subst hs0
    rw [(hEnd_H₀ t hp.2).1]
    exact hMaps_γ₂_tube hp.2

  
  have hClosed_ann : IsClosed shellPieceAnn := by
    have hEq : shellPieceAnn =
        ({u : R3 | 1 / 4 ≤ plTorusDist u} ∩ {u : R3 | plTorusDist u ≤ 1 / 2}) ∩
        ({u : R3 | 0 ≤ u 0} ∩ {u : R3 | |u 1| ≤ 1 / 4}) := by
      ext u
      simp [shellPieceAnn, plTorusShell]
    rw [hEq]
    exact ((isClosed_le continuous_const hCont_dist).inter
      (isClosed_le hCont_dist continuous_const)).inter
      ((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le (hCont_coord 1).abs continuous_const))

  have hComp_ann : IsCompact shellPieceAnn := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hClosed_ann ?_
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨_, hd_hi, hu1⟩ := (hAnn_iff u).mp hu
    have h0_le : |u 0 - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hd_hi
    have h2_le : |u 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hd_hi
    have hu0_abs : |u 0| ≤ 5 / 2 := abs_le.mpr ⟨by linarith [(abs_le.mp h0_le).1],
      by linarith [(abs_le.mp h0_le).2]⟩
    have hsq0 : |u 0| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (u 0)]
    have hsq1 : |u 1| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (u 1)]
    have hsq2 : |u 2| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (u 2)]
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg u]

  let K_ann : Set R3 := G_ann '' shellPieceAnn
  have hComp_Kann : IsCompact K_ann := hComp_ann.image_of_continuousOn hPA_ann.1
  have hClosed_Kann : IsClosed K_ann := hComp_Kann.isClosed
  have hClosed_Wtube : IsClosed W_tube := hComp_tube.isClosed

  haveI : CompactSpace ↥shellPieceAnn := isCompact_iff_compactSpace.mp hComp_ann
  let e_ann : ↥shellPieceAnn ≃ ↥K_ann := Equiv.Set.imageOfInjOn G_ann shellPieceAnn hInj_ann
  have hCont_e_ann : Continuous e_ann :=
    (hPA_ann.1.comp_continuous continuous_subtype_val (fun u => u.2)).subtype_mk _
  have hCont_e_symm : Continuous e_ann.symm :=
    hCont_e_ann.continuous_symm_of_equiv_compact_to_t2

  let G_ann_inv : R3 → R3 := fun y =>
    if hy : y ∈ K_ann then (e_ann.symm ⟨y, hy⟩).1 else 0

  have hCont_Ginv : ContinuousOn G_ann_inv K_ann := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : K_ann.domRestrict G_ann_inv = fun z : ↥K_ann => (e_ann.symm z).1 := by
      funext z
      dsimp [Set.domRestrict, G_ann_inv]
      rw [dif_pos z.2]
    rw [hEq]
    exact continuous_subtype_val.comp hCont_e_symm

  have hGinv_left : ∀ u ∈ shellPieceAnn, G_ann_inv (G_ann u) = u := by
    intro u hu
    have hy : G_ann u ∈ K_ann := Set.mem_image_of_mem G_ann hu
    dsimp [G_ann_inv]
    rw [dif_pos hy]
    have hSub : (⟨G_ann u, hy⟩ : ↥K_ann) = e_ann ⟨u, hu⟩ := by ext; rfl
    rw [hSub, e_ann.symm_apply_apply]

  have hGinv_mem : ∀ y ∈ K_ann, G_ann_inv y ∈ shellPieceAnn ∧ G_ann (G_ann_inv y) = y := by
    intro y hy
    dsimp [G_ann_inv]
    rw [dif_pos hy]
    exact ⟨(e_ann.symm ⟨y, hy⟩).2, congrArg Subtype.val (e_ann.apply_symm_apply ⟨y, hy⟩)⟩

  have hW_union : W_tube ∪ K_ann = W := by
    refine Set.Subset.antisymm (Set.union_subset Set.sdiff_subset hImg_ann) ?_
    intro y hy
    by_cases hA : y ∈ A_open
    · exact Or.inr (Set.image_mono (fun u hu => hu.1) hA)
    · exact Or.inl ⟨hy, hA⟩

  let τ_PT : R3 → AddCircle (1 : ℝ) := fun y =>
    if y ∈ W_tube then ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    else ((2 * (G_ann_inv y) 1 : ℝ) : AddCircle (1 : ℝ))

  have hEq_τPT_tube : Set.EqOn τ_PT (fun _ => ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) W_tube := by
    intro y hy; dsimp [τ_PT]; rw [if_pos hy]

  have hEq_τPT_ann : Set.EqOn τ_PT
      (fun y => ((2 * (G_ann_inv y) 1 : ℝ) : AddCircle (1 : ℝ))) K_ann := by
    intro y hy
    by_cases hyt : y ∈ W_tube
    · dsimp [τ_PT]
      rw [if_pos hyt]
      obtain ⟨hu_ann, hu_eq⟩ := hGinv_mem y hy
      have hnot_lt : ¬ (|(G_ann_inv y) 1| < 1 / 4) := fun hlt =>
        hyt.2 ⟨G_ann_inv y, ⟨hu_ann, hlt⟩, hu_eq⟩
      have habs_eq : |(G_ann_inv y) 1| = 1 / 4 :=
        le_antisymm hu_ann.2.2 (not_lt.mp hnot_lt)
      rcases eq_or_eq_neg_of_abs_eq habs_eq with hpos | hneg
      · rw [hpos, show (2 : ℝ) * (1 / 4) = 1 / 2 by ring]
      · rw [hneg, show (2 : ℝ) * -(1 / 4) = -(1 / 2) by ring]
        symm
        rw [← hCoe_one_add (-(1 / 2))]
        congr 1; ring
    · dsimp [τ_PT]; rw [if_neg hyt]

  have hCont_τPT : ContinuousOn τ_PT W := by
    rw [← hW_union]
    refine (continuousOn_const.congr hEq_τPT_tube).union_of_isClosed ?_ hClosed_Wtube hClosed_Kann
    exact (continuous_quotient_mk'.comp_continuousOn
      (continuousOn_const.mul ((hCont_coord 1).comp_continuousOn hCont_Ginv))).congr hEq_τPT_ann

  
  let q_SW : ↥Q := ⟨(-1, -1), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩

  have hLiftSq : ∀ (φ : C(↥Q, AddCircle (1 : ℝ))) (e₀ : ℝ),
      ((e₀ : ℝ) : AddCircle (1 : ℝ)) = φ q_SW →
      ∃ φ_til : C(↥Q, ℝ),
        φ_til q_SW = e₀ ∧ ∀ q : ↥Q, ((φ_til q : ℝ) : AddCircle (1 : ℝ)) = φ q := by
    intro φ e₀ he₀
    let emb_bot : ↥unitInterval × Unit → ↥Q := fun p =>
      ⟨(-1 + 2 * p.1.1, -1),
       ⟨⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩, ⟨by norm_num, by norm_num⟩⟩⟩
    have hCont_ebot : Continuous emb_bot :=
      ((continuous_const.add (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).prodMk continuous_const).subtype_mk _
    let H_bot : C(↥unitInterval × Unit, AddCircle (1 : ℝ)) :=
      ⟨fun p => φ (emb_bot p), φ.continuous.comp hCont_ebot⟩
    have hInit_bot : ∀ u : Unit,
        H_bot (0, u) = ((ContinuousMap.const Unit e₀ u : ℝ) : AddCircle (1 : ℝ)) := by
      intro u
      have hSW : emb_bot (0, u) = q_SW := by
        ext <;> dsimp [emb_bot, q_SW] <;> norm_num
      change φ (emb_bot (0, u)) = ((e₀ : ℝ) : AddCircle (1 : ℝ))
      rw [hSW, he₀]
    let H_bot_til := hc_cov.liftHomotopy H_bot (ContinuousMap.const Unit e₀) hInit_bot
    let I₁ : Set ℝ := Set.Icc (-1 : ℝ) 1
    let toUI : ↥I₁ → ↥unitInterval := fun x =>
      ⟨(x.1 + 1) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
    have hCont_toUI : Continuous toUI :=
      ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _
    let g_bot : C(↥I₁, ℝ) :=
      ⟨fun x => H_bot_til (toUI x, ()),
       H_bot_til.continuous.comp (hCont_toUI.prodMk continuous_const)⟩
    let emb_sq : ↥unitInterval × ↥I₁ → ↥Q := fun p =>
      ⟨(p.2.1, -1 + 2 * p.1.1),
       ⟨p.2.2, ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩⟩⟩
    have hCont_esq : Continuous emb_sq :=
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_const.add (continuous_const.mul
          (continuous_subtype_val.comp continuous_fst)))).subtype_mk _
    let H_sq : C(↥unitInterval × ↥I₁, AddCircle (1 : ℝ)) :=
      ⟨fun p => φ (emb_sq p), φ.continuous.comp hCont_esq⟩
    have hInit_sq : ∀ x : ↥I₁, H_sq (0, x) = ((g_bot x : ℝ) : AddCircle (1 : ℝ)) := by
      intro x
      have hlifts : ((H_bot_til (toUI x, ()) : ℝ) : AddCircle (1 : ℝ)) = H_bot (toUI x, ()) :=
        congrFun
          (hc_cov.liftHomotopy_lifts H_bot (ContinuousMap.const Unit e₀) hInit_bot)
          (toUI x, ())
      change φ (emb_sq (0, x)) = ((H_bot_til (toUI x, ()) : ℝ) : AddCircle (1 : ℝ))
      rw [hlifts]
      change φ (emb_sq (0, x)) = φ (emb_bot (toUI x, ()))
      congr 1
      ext <;> dsimp [emb_sq, emb_bot, toUI] <;> ring
    let H_sq_til := hc_cov.liftHomotopy H_sq g_bot hInit_sq
    let q_to_pair : ↥Q → ↥unitInterval × ↥I₁ := fun q =>
      (⟨(q.1.2 + 1) / 2, ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩⟩,
       ⟨q.1.1, q.2.1⟩)
    have hCont_qp : Continuous q_to_pair :=
      ((((continuous_snd.comp continuous_subtype_val).add continuous_const).div_const 2).subtype_mk
        _).prodMk ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    refine ⟨⟨fun q => H_sq_til (q_to_pair q), H_sq_til.continuous.comp hCont_qp⟩, ?_, ?_⟩
    · have hqp_SW : q_to_pair q_SW = (0, ⟨-1, ⟨by norm_num, by norm_num⟩⟩) := by
        ext <;> dsimp [q_to_pair, q_SW] <;> norm_num
      change H_sq_til (q_to_pair q_SW) = e₀
      rw [hqp_SW, hc_cov.liftHomotopy_zero H_sq g_bot hInit_sq]
      have hto0 : toUI ⟨-1, ⟨by norm_num, by norm_num⟩⟩ = 0 := by
        ext; dsimp [toUI]; norm_num
      change H_bot_til (toUI ⟨-1, _⟩, ()) = e₀
      rw [hto0, hc_cov.liftHomotopy_zero H_bot (ContinuousMap.const Unit e₀) hInit_bot]
      rfl
    · intro q
      have hlifts : ((H_sq_til (q_to_pair q) : ℝ) : AddCircle (1 : ℝ)) = H_sq (q_to_pair q) :=
        congrFun (hc_cov.liftHomotopy_lifts H_sq g_bot hInit_sq) (q_to_pair q)
      change ((H_sq_til (q_to_pair q) : ℝ) : AddCircle (1 : ℝ)) = φ q
      rw [hlifts]
      change φ (emb_sq (q_to_pair q)) = φ q
      congr 1
      ext <;> dsimp [emb_sq, q_to_pair] <;> ring

  
  let φ_τ : C(↥Q, AddCircle (1 : ℝ)) :=
    ⟨fun q => τ_PT (f₀_sub q), hCont_τPT.comp_continuous hCont_f₀ hMem_f₀_W⟩

  have hSW_tube : f₀_sub q_SW ∈ W_tube :=
    hMem_f₀_bdry q_SW (by dsimp [q_SW]; norm_num)

  obtain ⟨τ_til, hτ_SW, hτ_lifts⟩ := hLiftSq φ_τ (1 / 2)
    (by change _ = τ_PT (f₀_sub q_SW); rw [hEq_τPT_tube hSW_tube])

  have hEdge_τ_const : ∀ γ_e : C(↥(Set.Icc (-1 : ℝ) 1), ↥Q),
      (∀ t, max (|(γ_e t).1.1|) (|(γ_e t).1.2|) = 1) →
      τ_til (γ_e ⟨-1, ⟨by norm_num, by norm_num⟩⟩) = 1 / 2 →
      ∀ t, τ_til (γ_e t) = 1 / 2 := by
    intro γ_e hBdry hStart t
    have hProj0 : ∀ s : ↥(Set.Icc (-1 : ℝ) 1),
        (((τ_til (γ_e s) - 1 / 2 : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
      intro s
      change QuotientAddGroup.mk' _ (τ_til (γ_e s) - 1 / 2) = 0
      rw [map_sub]
      change ((τ_til (γ_e s) : ℝ) : AddCircle (1 : ℝ)) - ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [hτ_lifts (γ_e s)]
      change τ_PT (f₀_sub (γ_e s)) - ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [hEq_τPT_tube (hMem_f₀_bdry (γ_e s) (hBdry s)), sub_self]
    have hEq : τ_til (γ_e t) - 1 / 2 = τ_til (γ_e ⟨-1, ⟨by norm_num, by norm_num⟩⟩) - 1 / 2 :=
      hConst_of_proj_zero (by norm_num : (-1 : ℝ) ≤ 1)
        (fun s => τ_til (γ_e s) - 1 / 2)
        ((τ_til.continuous.comp γ_e.continuous).sub continuous_const)
        hProj0 t
    linarith

  have hτ_bdry : ∀ q : ↥Q, max (|q.1.1|) (|q.1.2|) = 1 → τ_til q = 1 / 2 := by
    let e_bot : C(↥(Set.Icc (-1 : ℝ) 1), ↥Q) :=
      ⟨fun t => ⟨(t.1, -1), ⟨t.2, ⟨by norm_num, by norm_num⟩⟩⟩,
       (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
    let e_left : C(↥(Set.Icc (-1 : ℝ) 1), ↥Q) :=
      ⟨fun t => ⟨(-1, t.1), ⟨⟨by norm_num, by norm_num⟩, t.2⟩⟩,
       (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
    let e_right : C(↥(Set.Icc (-1 : ℝ) 1), ↥Q) :=
      ⟨fun t => ⟨(1, t.1), ⟨⟨by norm_num, by norm_num⟩, t.2⟩⟩,
       (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
    let e_top : C(↥(Set.Icc (-1 : ℝ) 1), ↥Q) :=
      ⟨fun t => ⟨(t.1, 1), ⟨t.2, ⟨by norm_num, by norm_num⟩⟩⟩,
       (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
    have h_bot : ∀ t, τ_til (e_bot t) = 1 / 2 := hEdge_τ_const e_bot
      (fun t => by dsimp [e_bot]; simp [abs_of_nonpos, abs_le.mpr t.2])
      (by
        have h : e_bot ⟨-1, ⟨by norm_num, by norm_num⟩⟩ = q_SW := by ext <;> rfl
        rw [h, hτ_SW])
    have h_left : ∀ t, τ_til (e_left t) = 1 / 2 := hEdge_τ_const e_left
      (fun t => by dsimp [e_left]; simp [abs_le.mpr t.2])
      (by
        have h : e_left ⟨-1, ⟨by norm_num, by norm_num⟩⟩ = q_SW := by ext <;> rfl
        rw [h, hτ_SW])
    have h_right : ∀ t, τ_til (e_right t) = 1 / 2 := hEdge_τ_const e_right
      (fun t => by dsimp [e_right]; simp [abs_le.mpr t.2])
      (by
        have h : e_right ⟨-1, ⟨by norm_num, by norm_num⟩⟩ =
            e_bot ⟨1, ⟨by norm_num, by norm_num⟩⟩ := by ext <;> rfl
        rw [h]; exact h_bot _)
    have h_top : ∀ t, τ_til (e_top t) = 1 / 2 := hEdge_τ_const e_top
      (fun t => by dsimp [e_top]; simp [abs_le.mpr t.2])
      (by
        have h : e_top ⟨-1, ⟨by norm_num, by norm_num⟩⟩ =
            e_left ⟨1, ⟨by norm_num, by norm_num⟩⟩ := by ext <;> rfl
        rw [h]; exact h_left _)
    rintro ⟨⟨x₁, x₂⟩, hq⟩ hmax
    dsimp at hmax
    rcases le_total (|x₁|) (|x₂|) with hle | hge
    · have hx2 : |x₂| = 1 := by rw [max_eq_right hle] at hmax; exact hmax
      rcases eq_or_eq_neg_of_abs_eq hx2 with rfl | rfl
      · exact h_top ⟨x₁, hq.1⟩
      · exact h_bot ⟨x₁, hq.1⟩
    · have hx1 : |x₁| = 1 := by rw [max_eq_left hge] at hmax; exact hmax
      rcases eq_or_eq_neg_of_abs_eq hx1 with rfl | rfl
      · exact h_right ⟨x₂, hq.2⟩
      · exact h_left ⟨x₂, hq.2⟩

  
  have hCont_ΘQ : Continuous (fun q : ↥Q => (modelTorusProj (Φ_col (f₀_sub q))).2) := by
    have hcΦ : Continuous (fun q : ↥Q => Φ_col (f₀_sub q)) :=
      hPA_Φcol.1.comp_continuous hCont_f₀ hMem_f₀_W
    exact ((hCont_proj.mono hShell_sub_punc).comp_continuous hcΦ
      (fun q => hMaps_Φcol (hMem_f₀_W q))).snd

  let φ_Θ : C(↥Q, AddCircle (1 : ℝ)) := ⟨_, hCont_ΘQ⟩
  obtain ⟨e_Θ0, he_Θ0⟩ := Quotient.exists_rep (φ_Θ q_SW)
  obtain ⟨Θ_glob, _, hΘ_lifts⟩ := hLiftSq φ_Θ e_Θ0 he_Θ0

  
  let ρ_ann : ↥unitInterval × ↥shellPieceAnn → R3 := fun p =>
    let s := p.1.1
    let u := p.2.1
    let r := plTorusDist u
    let r_s := s * r + (1 - s) * (1 / 2)
    BraidClosure.mkR3 (2 + (r_s / r) * (u 0 - 2)) (s * u 1) ((r_s / r) * u 2)

  have hCont_ρ : Continuous ρ_ann := by
    have hc_s : Continuous (fun p : ↥unitInterval × ↥shellPieceAnn => p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hc_u : Continuous (fun p : ↥unitInterval × ↥shellPieceAnn => p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hc_r : Continuous (fun p : ↥unitInterval × ↥shellPieceAnn => plTorusDist p.2.1) :=
      hCont_dist.comp hc_u
    have hr_ne : ∀ p : ↥unitInterval × ↥shellPieceAnn, plTorusDist p.2.1 ≠ 0 :=
      fun p => by linarith [p.2.2.1.1]
    have hc_rs : Continuous (fun p : ↥unitInterval × ↥shellPieceAnn =>
        p.1.1 * plTorusDist p.2.1 + (1 - p.1.1) * (1 / 2)) :=
      (hc_s.mul hc_r).add ((continuous_const.sub hc_s).mul continuous_const)
    have hc_rat : Continuous (fun p : ↥unitInterval × ↥shellPieceAnn =>
        (p.1.1 * plTorusDist p.2.1 + (1 - p.1.1) * (1 / 2)) / plTorusDist p.2.1) :=
      hc_rs.div hc_r hr_ne
    exact hCont_mkR3
      (continuous_const.add (hc_rat.mul (((hCont_coord 0).comp hc_u).sub continuous_const)))
      (hc_s.mul ((hCont_coord 1).comp hc_u))
      (hc_rat.mul ((hCont_coord 2).comp hc_u))

  have hρ_props : ∀ p : ↥unitInterval × ↥shellPieceAnn,
      ρ_ann p ∈ shellPieceAnn ∧
      plTorusDist (ρ_ann p) = p.1.1 * plTorusDist p.2.1 + (1 - p.1.1) * (1 / 2) := by
    intro p
    let s := p.1.1
    let u := p.2.1
    let r := plTorusDist u
    let r_s := s * r + (1 - s) * (1 / 2)
    have hs0 : 0 ≤ s := p.1.2.1
    have hs1 : s ≤ 1 := p.1.2.2
    have hr_lo : 1 / 4 ≤ r := p.2.2.1.1
    have hr_hi : r ≤ 1 / 2 := p.2.2.1.2
    have hr_pos : 0 < r := by linarith
    have hrs_lo : 1 / 4 ≤ r_s := by
      dsimp [r_s]
      calc (1 / 4 : ℝ) = s * (1 / 4) + (1 - s) * (1 / 4) := by ring
        _ ≤ s * r + (1 - s) * (1 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hr_lo hs0)
              (mul_le_mul_of_nonneg_left (by norm_num) (by linarith))
    have hrs_hi : r_s ≤ 1 / 2 := by
      dsimp [r_s]
      calc s * r + (1 - s) * (1 / 2) ≤ s * (1 / 2) + (1 - s) * (1 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hr_hi hs0)
              (mul_le_mul_of_nonneg_left le_rfl (by linarith))
        _ = 1 / 2 := by ring
    have hrat_nonneg : 0 ≤ r_s / r := div_nonneg (by linarith) (le_of_lt hr_pos)
    have hmax_rs : max (|(ρ_ann p) 0 - 2|) (|(ρ_ann p) 2|) = r_s := by
      change max (|2 + (r_s / r) * (u 0 - 2) - 2|) (|(r_s / r) * u 2|) = r_s
      rw [show 2 + (r_s / r) * (u 0 - 2) - 2 = (r_s / r) * (u 0 - 2) by ring,
        abs_mul, abs_mul, abs_of_nonneg hrat_nonneg,
        ← mul_max_of_nonneg _ _ hrat_nonneg,
        ← (hAnn_u0_max u p.2.2).2.2]
      exact div_mul_cancel₀ r_s (ne_of_gt hr_pos)
    have hy1_le : |(ρ_ann p) 1| ≤ 1 / 4 := by
      change |s * u 1| ≤ 1 / 4
      rw [abs_mul, abs_of_nonneg hs0]
      calc s * |u 1| ≤ 1 * (1 / 4) :=
            mul_le_mul hs1 p.2.2.2.2 (abs_nonneg _) (by norm_num)
        _ = 1 / 4 := one_mul _
    have hmem : ρ_ann p ∈ shellPieceAnn :=
      (hAnn_iff _).mpr ⟨by linarith [hmax_rs], by linarith [hmax_rs], hy1_le⟩
    exact ⟨hmem, by rw [(hAnn_u0_max _ hmem).2.2, hmax_rs]⟩

  have hρ_zero : ∀ u : ↥shellPieceAnn, Φ_col (G_ann (ρ_ann (0, u))) = ρ_ann (0, u) := by
    intro u
    obtain ⟨hmem, hd⟩ := hρ_props (0, u)
    rw [hUI0] at hd
    have hd12 : plTorusDist (ρ_ann (0, u)) = 1 / 2 := by linarith
    rw [hCol_ann_out _ (hSub_Ann_Wide hmem) (by linarith),
      hInv_βout _ ⟨by linarith, le_of_eq hd12⟩]

  have hρ_one : ∀ u : ↥shellPieceAnn, ρ_ann (1, u) = u.1 := by
    intro u
    have hr_ne : plTorusDist u.1 ≠ 0 := by linarith [u.2.1.1]
    apply hR3_ext <;> dsimp [ρ_ann, BraidClosure.mkR3]
    · rw [show (1 : ℝ) * plTorusDist u.1 + (1 - 1) * (1 / 2) = plTorusDist u.1 by ring,
        div_self hr_ne]; ring
    · ring
    · rw [show (1 : ℝ) * plTorusDist u.1 + (1 - 1) * (1 / 2) = plTorusDist u.1 by ring,
        div_self hr_ne]; ring

  have hCont_Hdiff : Continuous (fun p : ↥unitInterval × ↥shellPieceAnn =>
      (modelTorusProj (Φ_col (G_ann (ρ_ann p)))).2 - (modelTorusProj (ρ_ann p)).2) := by
    have hcG : Continuous (fun p : ↥unitInterval × ↥shellPieceAnn => G_ann (ρ_ann p)) :=
      hPA_ann.1.comp_continuous hCont_ρ (fun p => (hρ_props p).1)
    have hcΦ : Continuous (fun p : ↥unitInterval × ↥shellPieceAnn => Φ_col (G_ann (ρ_ann p))) :=
      hPA_Φcol.1.comp_continuous hcG
        (fun p => hImg_ann (Set.mem_image_of_mem G_ann (hρ_props p).1))
    have hc1 := ((hCont_proj.mono hShell_sub_punc).comp_continuous hcΦ
      (fun p => hMaps_Φcol (hImg_ann (Set.mem_image_of_mem G_ann (hρ_props p).1)))).snd
    have hc2 := ((hCont_proj.mono hShell_sub_punc).comp_continuous hCont_ρ
      (fun p => (hρ_props p).1.1)).snd
    exact hc1.sub hc2

  let H_diff : C(↥unitInterval × ↥shellPieceAnn, AddCircle (1 : ℝ)) := ⟨_, hCont_Hdiff⟩
  have hInit_diff : ∀ u : ↥shellPieceAnn,
      H_diff (0, u) = ((ContinuousMap.const ↥shellPieceAnn (0 : ℝ) u : ℝ) : AddCircle (1 : ℝ)) := by
    intro u
    change (modelTorusProj (Φ_col (G_ann (ρ_ann (0, u))))).2 -
      (modelTorusProj (ρ_ann (0, u))).2 = ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [hρ_zero u, sub_self]
    simp

  let H_diff_til := hc_cov.liftHomotopy H_diff (ContinuousMap.const ↥shellPieceAnn 0) hInit_diff
  let Δ_til : C(↥shellPieceAnn, ℝ) :=
    ⟨fun u => H_diff_til (1, u),
     H_diff_til.continuous.comp (continuous_const.prodMk continuous_id)⟩

  have hΔ_lifts : ∀ u : ↥shellPieceAnn,
      ((Δ_til u : ℝ) : AddCircle (1 : ℝ)) =
        (modelTorusProj (Φ_col (G_ann u.1))).2 - (modelTorusProj u.1).2 := by
    intro u
    have hl : ((H_diff_til (1, u) : ℝ) : AddCircle (1 : ℝ)) = H_diff (1, u) :=
      congrFun
        (hc_cov.liftHomotopy_lifts H_diff (ContinuousMap.const ↥shellPieceAnn 0) hInit_diff) (1, u)
    change ((H_diff_til (1, u) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [hl]
    change (modelTorusProj (Φ_col (G_ann (ρ_ann (1, u))))).2 -
      (modelTorusProj (ρ_ann (1, u))).2 = _
    rw [hρ_one u]

  
  let eastSlice : ℝ → ℝ → ℝ → R3 := fun r θ y₁ =>
    let v := modelTorusParam r (((1 / 8 : ℝ) : AddCircle (1 : ℝ)), ((θ : ℝ) : AddCircle (1 : ℝ)))
    BraidClosure.mkR3 (v 0) y₁ (v 2)

  have hCont_eastSlice : ∀ y₁ : ℝ, Continuous (fun p : ℝ × ℝ => eastSlice p.1 p.2 y₁) := by
    intro y₁
    have hc_v : Continuous (fun p : ℝ × ℝ =>
        modelTorusParam p.1 (((1 / 8 : ℝ) : AddCircle (1 : ℝ)), ((p.2 : ℝ) : AddCircle (1 : ℝ)))) :=
      hCont_param.comp (continuous_fst.prodMk
        (continuous_const.prodMk (continuous_quotient_mk'.comp continuous_snd)))
    exact hCont_mkR3 ((hCont_coord 0).comp hc_v) continuous_const ((hCont_coord 2).comp hc_v)

  have hEastSlice_mem : ∀ r ∈ Set.Icc (1 / 4 : ℝ) (1 / 2), ∀ θ y₁ : ℝ, |y₁| ≤ 1 / 4 →
      eastSlice r θ y₁ ∈ shellPieceAnn := by
    intro r hr θ y₁ hy₁
    let v := modelTorusParam r (((1 / 8 : ℝ) : AddCircle (1 : ℝ)), ((θ : ℝ) : AddCircle (1 : ℝ)))
    have hv_dist : plTorusDist v = r := hDist_param r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _
    have hq_max : max (|(sqCircleMap ((θ : ℝ) : AddCircle (1 : ℝ))).1|)
        (|(sqCircleMap ((θ : ℝ) : AddCircle (1 : ℝ))).2|) = 1 := by
      rw [hSqCircle_coe θ]
      exact hSqPerim1_max (8 * θ)
    have hq1_abs : |(sqCircleMap ((θ : ℝ) : AddCircle (1 : ℝ))).1| ≤ 1 :=
      le_trans (le_max_left _ _) (le_of_eq hq_max)
    have hv0 : 0 ≤ v 0 := by
      change 0 ≤ (2 + r * (sqCircleMap ((θ : ℝ) : AddCircle (1 : ℝ))).1) *
        (sqCircleMap ((1 / 8 : ℝ) : AddCircle (1 : ℝ))).1
      rw [hSqCircle_18]
      dsimp
      have hq1_lo : -1 ≤ (sqCircleMap ((θ : ℝ) : AddCircle (1 : ℝ))).1 := (abs_le.mp hq1_abs).1
      nlinarith [hr.1, hr.2]
    have hv1 : |v 1| ≤ 1 / 4 := by
      change |(2 + r * (sqCircleMap ((θ : ℝ) : AddCircle (1 : ℝ))).1) *
        (sqCircleMap ((1 / 8 : ℝ) : AddCircle (1 : ℝ))).2| ≤ 1 / 4
      rw [hSqCircle_18]
      dsimp
      norm_num
    have hv_ann : v ∈ shellPieceAnn :=
      ⟨⟨by linarith [hv_dist, hr.1], by linarith [hv_dist, hr.2]⟩, hv0, hv1⟩
    exact hAnn_slice v hv_ann y₁ hy₁

  have hEastSlice_eq : ∀ u ∈ shellPieceAnn, ∀ θ : ℝ,
      ((θ : ℝ) : AddCircle (1 : ℝ)) = (modelTorusProj u).2 →
      eastSlice (plTorusDist u) θ (u 1) = u := by
    intro u hu θ hθ
    let u₀ : R3 := BraidClosure.mkR3 (u 0) 0 (u 2)
    have hu₀_ann : u₀ ∈ shellPieceAnn := hAnn_slice u hu 0 (by norm_num)
    obtain ⟨hu0_lo, hMax_u, hd_u⟩ := hAnn_u0_max u hu
    obtain ⟨_, hMax_u0, hd_u0⟩ := hAnn_u0_max u₀ hu₀_ann
    have hd_eq : plTorusDist u₀ = plTorusDist u := by
      rw [hd_u0, hd_u]; rfl
    have hu0_ne : u 0 ≠ 0 := by linarith
    have hSqInv_10 : sqCircleInv (1, 0) = ((1 / 8 : ℝ) : AddCircle (1 : ℝ)) := by
      unfold sqCircleInv sqPerimCoord
      dsimp only
      have hm : max (|(1 : ℝ)|) (|(0 : ℝ)|) = 1 := by norm_num
      simp only [hm, one_ne_zero, ↓reduceIte, true_and]
      rw [if_pos (by norm_num : (0 : ℝ) < 1)]
      dsimp
      congr 1; ring
    have hLon_u0 : modelLonProj u₀ = ((1 / 8 : ℝ) : AddCircle (1 : ℝ)) := by
      unfold modelLonProj
      dsimp only
      rw [hMax_u0]
      change sqCircleInv (u 0 / u 0, 0 / u 0) = _
      rw [div_self hu0_ne, zero_div, hSqInv_10]
    have hProj2_eq : (modelTorusProj u₀).2 = (modelTorusProj u).2 := by
      unfold modelTorusProj
      dsimp only
      rw [hMax_u0, hMax_u, hd_eq]
      rfl
    have hProj_u0 : modelTorusProj u₀ =
        (((1 / 8 : ℝ) : AddCircle (1 : ℝ)), ((θ : ℝ) : AddCircle (1 : ℝ))) :=
      Prod.ext hLon_u0 (hProj2_eq.trans hθ.symm)
    have hParam_u0 :
        modelTorusParam (plTorusDist u)
          (((1 / 8 : ℝ) : AddCircle (1 : ℝ)), ((θ : ℝ) : AddCircle (1 : ℝ))) = u₀ := by
      rw [← hd_eq, ← hProj_u0]
      exact (hParam_proj u₀ (hShell_sub_punc hu₀_ann.1)).2
    dsimp only [eastSlice]
    rw [hParam_u0]
    exact hR3_ext rfl rfl rfl

  
  have hCoe_inj_Ico : ∀ {a x y : ℝ},
      x ∈ Set.Ico a (a + 1) → y ∈ Set.Ico a (a + 1) →
      ((x : ℝ) : AddCircle (1 : ℝ)) = ((y : ℝ) : AddCircle (1 : ℝ)) → x = y :=
    fun hx hy h => (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp h

  let B_low : Set ↥Q := {q : ↥Q | τ_til q = 1 / 4}
  let B_high : Set ↥Q := {q : ↥Q | τ_til q = 3 / 4}
  have hClosed_Blow : IsClosed B_low := isClosed_eq τ_til.continuous continuous_const
  have hClosed_Bhigh : IsClosed B_high := isClosed_eq τ_til.continuous continuous_const

  have hBlow_props : ∀ q ∈ B_low,
      f₀_sub q ∈ K_ann ∧ (G_ann_inv (f₀_sub q)) 1 = 1 / 8 := by
    intro q hq
    have hnot_tube : f₀_sub q ∉ W_tube := by
      intro htube
      have hEq : ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
        calc ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = ((τ_til q : ℝ) : AddCircle (1 : ℝ)) := by rw [hq]
          _ = τ_PT (f₀_sub q) := hτ_lifts q
          _ = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := hEq_τPT_tube htube
      have h14_12 := hCoe_inj_Ico (a := 0) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hEq
      norm_num at h14_12
    have hInKann : f₀_sub q ∈ K_ann := by
      rcases (hW_union.symm ▸ hMem_f₀_W q) with ht | hk
      · exact absurd ht hnot_tube
      · exact hk
    obtain ⟨hu_ann, hu_eq⟩ := hGinv_mem (f₀_sub q) hInKann
    have hu1_lt : |(G_ann_inv (f₀_sub q)) 1| < 1 / 4 := by
      by_contra hge
      have hnot_A : f₀_sub q ∉ A_open := by
        rintro ⟨w, ⟨hw_ann, hw1⟩, hw_eq⟩
        have hwu : w = G_ann_inv (f₀_sub q) := hInj_ann hw_ann hu_ann (hw_eq.trans hu_eq.symm)
        rw [hwu] at hw1
        exact hge hw1
      exact hnot_tube ⟨hMem_f₀_W q, hnot_A⟩
    have hCoe_eq : ((2 * (G_ann_inv (f₀_sub q)) 1 : ℝ) : AddCircle (1 : ℝ)) =
        ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
      calc ((2 * (G_ann_inv (f₀_sub q)) 1 : ℝ) : AddCircle (1 : ℝ))
          = τ_PT (f₀_sub q) := (hEq_τPT_ann hInKann).symm
        _ = ((τ_til q : ℝ) : AddCircle (1 : ℝ)) := (hτ_lifts q).symm
        _ = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by rw [hq]
    rcases abs_lt.mp hu1_lt with ⟨hu1_lo, hu1_hi⟩
    have h2u_eq : 2 * (G_ann_inv (f₀_sub q)) 1 = 1 / 4 :=
      hCoe_inj_Ico (a := -(1 / 2)) ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hCoe_eq
    exact ⟨hInKann, by linarith⟩

  have hBhigh_props : ∀ q ∈ B_high,
      f₀_sub q ∈ K_ann ∧ (G_ann_inv (f₀_sub q)) 1 = -(1 / 8) := by
    intro q hq
    have hnot_tube : f₀_sub q ∉ W_tube := by
      intro htube
      have hEq : ((3 / 4 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
        calc ((3 / 4 : ℝ) : AddCircle (1 : ℝ)) = ((τ_til q : ℝ) : AddCircle (1 : ℝ)) := by rw [hq]
          _ = τ_PT (f₀_sub q) := hτ_lifts q
          _ = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := hEq_τPT_tube htube
      have h34_12 := hCoe_inj_Ico (a := 0) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hEq
      norm_num at h34_12
    have hInKann : f₀_sub q ∈ K_ann := by
      rcases (hW_union.symm ▸ hMem_f₀_W q) with ht | hk
      · exact absurd ht hnot_tube
      · exact hk
    obtain ⟨hu_ann, hu_eq⟩ := hGinv_mem (f₀_sub q) hInKann
    have hu1_lt : |(G_ann_inv (f₀_sub q)) 1| < 1 / 4 := by
      by_contra hge
      have hnot_A : f₀_sub q ∉ A_open := by
        rintro ⟨w, ⟨hw_ann, hw1⟩, hw_eq⟩
        have hwu : w = G_ann_inv (f₀_sub q) := hInj_ann hw_ann hu_ann (hw_eq.trans hu_eq.symm)
        rw [hwu] at hw1
        exact hge hw1
      exact hnot_tube ⟨hMem_f₀_W q, hnot_A⟩
    have hCoe_eq : ((2 * (G_ann_inv (f₀_sub q)) 1 : ℝ) : AddCircle (1 : ℝ)) =
        ((-(1 / 4) : ℝ) : AddCircle (1 : ℝ)) := by
      calc ((2 * (G_ann_inv (f₀_sub q)) 1 : ℝ) : AddCircle (1 : ℝ))
          = τ_PT (f₀_sub q) := (hEq_τPT_ann hInKann).symm
        _ = ((τ_til q : ℝ) : AddCircle (1 : ℝ)) := (hτ_lifts q).symm
        _ = ((3 / 4 : ℝ) : AddCircle (1 : ℝ)) := by rw [hq]
        _ = ((1 + -(1 / 4) : ℝ) : AddCircle (1 : ℝ)) := by congr 1; ring
        _ = ((-(1 / 4) : ℝ) : AddCircle (1 : ℝ)) := hCoe_one_add _
    rcases abs_lt.mp hu1_lt with ⟨hu1_lo, hu1_hi⟩
    have h2u_eq : 2 * (G_ann_inv (f₀_sub q)) 1 = -(1 / 4) :=
      hCoe_inj_Ico (a := -(1 / 2)) ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hCoe_eq
    exact ⟨hInKann, by linarith⟩

  let u_Blow : ↥B_low → ↥shellPieceAnn := fun x =>
    ⟨G_ann_inv (f₀_sub x.1), (hGinv_mem _ (hBlow_props x.1 x.2).1).1⟩
  have hCont_uBlow : Continuous u_Blow :=
    (hCont_Ginv.comp_continuous (hCont_f₀.comp continuous_subtype_val)
      (fun x => (hBlow_props x.1 x.2).1)).subtype_mk _

  let r_Blow0 : C(↥B_low, ℝ) :=
    ⟨fun x => plTorusDist (u_Blow x).1, hCont_dist.comp (continuous_subtype_val.comp hCont_uBlow)⟩
  let θ_Blow0 : C(↥B_low, ℝ) :=
    ⟨fun x => Θ_glob x.1 - Δ_til (u_Blow x),
     (Θ_glob.continuous.comp continuous_subtype_val).sub (Δ_til.continuous.comp hCont_uBlow)⟩

  obtain ⟨r_low_raw, hr_low_ext⟩ := ContinuousMap.exists_restrict_eq hClosed_Blow r_Blow0
  obtain ⟨θ_low_hat, hθ_low_ext⟩ := ContinuousMap.exists_restrict_eq hClosed_Blow θ_Blow0
  let r_low_hat : ↥Q → ℝ := fun q => max (1 / 4) (min (1 / 2) (r_low_raw q))
  have hCont_rlow : Continuous r_low_hat :=
    continuous_const.max (continuous_const.min r_low_raw.continuous)

  let u_Bhigh : ↥B_high → ↥shellPieceAnn := fun x =>
    ⟨G_ann_inv (f₀_sub x.1), (hGinv_mem _ (hBhigh_props x.1 x.2).1).1⟩
  have hCont_uBhigh : Continuous u_Bhigh :=
    (hCont_Ginv.comp_continuous (hCont_f₀.comp continuous_subtype_val)
      (fun x => (hBhigh_props x.1 x.2).1)).subtype_mk _

  let r_Bhigh0 : C(↥B_high, ℝ) :=
    ⟨fun x => plTorusDist (u_Bhigh x).1, hCont_dist.comp (continuous_subtype_val.comp hCont_uBhigh)⟩
  let θ_Bhigh0 : C(↥B_high, ℝ) :=
    ⟨fun x => Θ_glob x.1 - Δ_til (u_Bhigh x),
     (Θ_glob.continuous.comp continuous_subtype_val).sub (Δ_til.continuous.comp hCont_uBhigh)⟩

  obtain ⟨r_high_raw, hr_high_ext⟩ := ContinuousMap.exists_restrict_eq hClosed_Bhigh r_Bhigh0
  obtain ⟨θ_high_hat, hθ_high_ext⟩ := ContinuousMap.exists_restrict_eq hClosed_Bhigh θ_Bhigh0
  let r_high_hat : ↥Q → ℝ := fun q => max (1 / 4) (min (1 / 2) (r_high_raw q))
  have hCont_rhigh : Continuous r_high_hat :=
    continuous_const.max (continuous_const.min r_high_raw.continuous)

  have hCap_Blow : ∀ q ∈ B_low,
      G_ann (eastSlice (r_low_hat q) (θ_low_hat q) (1 / 8)) = f₀_sub q := by
    intro q hq
    obtain ⟨hInK, hu1_eq⟩ := hBlow_props q hq
    obtain ⟨hu_ann, hu_G⟩ := hGinv_mem (f₀_sub q) hInK
    have hr_raw_eq : r_low_raw q = plTorusDist (G_ann_inv (f₀_sub q)) :=
      ContinuousMap.congr_fun hr_low_ext ⟨q, hq⟩
    have hr_eq : r_low_hat q = plTorusDist (G_ann_inv (f₀_sub q)) := by
      dsimp [r_low_hat]
      rw [hr_raw_eq, min_eq_right hu_ann.1.2, max_eq_right hu_ann.1.1]
    have hθ_eq : θ_low_hat q = Θ_glob q - Δ_til ⟨G_ann_inv (f₀_sub q), hu_ann⟩ :=
      ContinuousMap.congr_fun hθ_low_ext ⟨q, hq⟩
    have hθ_coe : ((θ_low_hat q : ℝ) : AddCircle (1 : ℝ)) =
        (modelTorusProj (G_ann_inv (f₀_sub q))).2 := by
      rw [hθ_eq]
      change QuotientAddGroup.mk' _ (Θ_glob q - Δ_til ⟨G_ann_inv (f₀_sub q), hu_ann⟩) = _
      rw [map_sub]
      change ((Θ_glob q : ℝ) : AddCircle (1 : ℝ)) -
        ((Δ_til ⟨G_ann_inv (f₀_sub q), hu_ann⟩ : ℝ) : AddCircle (1 : ℝ)) = _
      rw [hΘ_lifts q, hΔ_lifts ⟨G_ann_inv (f₀_sub q), hu_ann⟩]
      change (modelTorusProj (Φ_col (f₀_sub q))).2 -
        ((modelTorusProj (Φ_col (G_ann (G_ann_inv (f₀_sub q))))).2 -
          (modelTorusProj (G_ann_inv (f₀_sub q))).2) = _
      rw [hu_G, sub_sub_cancel]
    rw [hr_eq, ← hu1_eq, hEastSlice_eq _ hu_ann _ hθ_coe, hu_G]

  have hCap_Bhigh : ∀ q ∈ B_high,
      G_ann (eastSlice (r_high_hat q) (θ_high_hat q) (-(1 / 8))) = f₀_sub q := by
    intro q hq
    obtain ⟨hInK, hu1_eq⟩ := hBhigh_props q hq
    obtain ⟨hu_ann, hu_G⟩ := hGinv_mem (f₀_sub q) hInK
    have hr_raw_eq : r_high_raw q = plTorusDist (G_ann_inv (f₀_sub q)) :=
      ContinuousMap.congr_fun hr_high_ext ⟨q, hq⟩
    have hr_eq : r_high_hat q = plTorusDist (G_ann_inv (f₀_sub q)) := by
      dsimp [r_high_hat]
      rw [hr_raw_eq, min_eq_right hu_ann.1.2, max_eq_right hu_ann.1.1]
    have hθ_eq : θ_high_hat q = Θ_glob q - Δ_til ⟨G_ann_inv (f₀_sub q), hu_ann⟩ :=
      ContinuousMap.congr_fun hθ_high_ext ⟨q, hq⟩
    have hθ_coe : ((θ_high_hat q : ℝ) : AddCircle (1 : ℝ)) =
        (modelTorusProj (G_ann_inv (f₀_sub q))).2 := by
      rw [hθ_eq]
      change QuotientAddGroup.mk' _ (Θ_glob q - Δ_til ⟨G_ann_inv (f₀_sub q), hu_ann⟩) = _
      rw [map_sub]
      change ((Θ_glob q : ℝ) : AddCircle (1 : ℝ)) -
        ((Δ_til ⟨G_ann_inv (f₀_sub q), hu_ann⟩ : ℝ) : AddCircle (1 : ℝ)) = _
      rw [hΘ_lifts q, hΔ_lifts ⟨G_ann_inv (f₀_sub q), hu_ann⟩]
      change (modelTorusProj (Φ_col (f₀_sub q))).2 -
        ((modelTorusProj (Φ_col (G_ann (G_ann_inv (f₀_sub q))))).2 -
          (modelTorusProj (G_ann_inv (f₀_sub q))).2) = _
      rw [hu_G, sub_sub_cancel]
    rw [hr_eq, ← hu1_eq, hEastSlice_eq _ hu_ann _ hθ_coe, hu_G]

  
  let A₁ : Set R3 := G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ u 1 = 0}
  let D_low : Set ↥Q := {q : ↥Q | τ_til q ≤ 1 / 4}
  let D_mid : Set ↥Q := {q : ↥Q | 1 / 4 ≤ τ_til q ∧ τ_til q ≤ 3 / 4}
  let D_high : Set ↥Q := {q : ↥Q | 3 / 4 ≤ τ_til q}

  have hClosed_Dlow : IsClosed D_low := isClosed_le τ_til.continuous continuous_const
  have hClosed_Dmid : IsClosed D_mid :=
    (isClosed_le continuous_const τ_til.continuous).inter
      (isClosed_le τ_til.continuous continuous_const)
  have hClosed_Dhigh : IsClosed D_high := isClosed_le continuous_const τ_til.continuous

  let f₁ : ↥Q → R3 := fun q =>
    if τ_til q ≤ 1 / 4 then G_ann (eastSlice (r_low_hat q) (θ_low_hat q) (1 / 8))
    else if τ_til q ≤ 3 / 4 then f₀_sub q
    else G_ann (eastSlice (r_high_hat q) (θ_high_hat q) (-(1 / 8)))

  have hr_low_Icc : ∀ q : ↥Q, r_low_hat q ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) :=
    fun _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hr_high_Icc : ∀ q : ↥Q, r_high_hat q ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) :=
    fun _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

  have hEq_f₁_low : Set.EqOn f₁
      (fun q => G_ann (eastSlice (r_low_hat q) (θ_low_hat q) (1 / 8))) D_low := by
    intro q hq
    change τ_til q ≤ 1 / 4 at hq
    dsimp [f₁]; rw [if_pos hq]

  have hEq_f₁_mid : Set.EqOn f₁ f₀_sub D_mid := by
    intro q hq
    dsimp [f₁]
    by_cases hle : τ_til q ≤ 1 / 4
    · rw [if_pos hle]
      exact hCap_Blow q (le_antisymm hle hq.1)
    · rw [if_neg hle, if_pos hq.2]

  have hEq_f₁_high : Set.EqOn f₁
      (fun q => G_ann (eastSlice (r_high_hat q) (θ_high_hat q) (-(1 / 8)))) D_high := by
    intro q hq
    change 3 / 4 ≤ τ_til q at hq
    dsimp [f₁]
    rw [if_neg (by linarith [hq] : ¬ (τ_til q ≤ 1 / 4))]
    by_cases hle : τ_til q ≤ 3 / 4
    · rw [if_pos hle]
      exact (hCap_Bhigh q (le_antisymm hle hq)).symm
    · rw [if_neg hle]

  have hCont_f₁ : Continuous f₁ := by
    rw [← continuousOn_univ]
    have hU12 : D_low ∪ D_mid = {q : ↥Q | τ_til q ≤ 3 / 4} := by
      ext q
      simp only [D_low, D_mid, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (h | h)
        · linarith
        · exact h.2
      · intro h
        rcases le_total (τ_til q) (1 / 4) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h⟩
    have hU123 : (D_low ∪ D_mid) ∪ D_high = Set.univ := by
      rw [hU12]
      ext q
      simp only [D_high, Set.mem_union, Set.mem_univ, iff_true, Set.mem_ofPred_eq]
      exact le_total (τ_til q) (3 / 4)
    rw [← hU123]
    have hc_low : Continuous (fun q : ↥Q => G_ann (eastSlice (r_low_hat q) (θ_low_hat q) (1 / 8))) :=
      hPA_ann.1.comp_continuous
        ((hCont_eastSlice (1 / 8)).comp (hCont_rlow.prodMk θ_low_hat.continuous))
        (fun q => hEastSlice_mem _ (hr_low_Icc q) _ _ (by norm_num))
    have hc_high : Continuous (fun q : ↥Q => G_ann (eastSlice (r_high_hat q) (θ_high_hat q) (-(1 / 8)))) :=
      hPA_ann.1.comp_continuous
        ((hCont_eastSlice (-(1 / 8))).comp (hCont_rhigh.prodMk θ_high_hat.continuous))
        (fun q => hEastSlice_mem _ (hr_high_Icc q) _ _ (by norm_num))
    exact ((hc_low.continuousOn.congr hEq_f₁_low).union_of_isClosed
      (hCont_f₀.continuousOn.congr hEq_f₁_mid) hClosed_Dlow hClosed_Dmid).union_of_isClosed
      (hc_high.continuousOn.congr hEq_f₁_high) (hClosed_Dlow.union hClosed_Dmid) hClosed_Dhigh

  have hf₁_mem : ∀ q : ↥Q, f₁ q ∈ W \ A₁ := by
    intro q
    by_cases h1 : τ_til q ≤ 1 / 4
    · rw [hEq_f₁_low h1]
      have hmem := hEastSlice_mem _ (hr_low_Icc q) (θ_low_hat q) (1 / 8) (by norm_num)
      refine ⟨hImg_ann (Set.mem_image_of_mem G_ann hmem), ?_⟩
      rintro ⟨w, ⟨hw_ann, hw0⟩, hEq⟩
      have hweq := hInj_ann hw_ann hmem hEq
      have h18 : (eastSlice (r_low_hat q) (θ_low_hat q) (1 / 8)) 1 = 1 / 8 := rfl
      rw [hweq, h18] at hw0
      norm_num at hw0
    · by_cases h2 : τ_til q ≤ 3 / 4
      · have hmid : q ∈ D_mid := ⟨by linarith, h2⟩
        rw [hEq_f₁_mid hmid]
        refine ⟨hMem_f₀_W q, ?_⟩
        rintro ⟨w, ⟨hw_ann, hw0⟩, hEq⟩
        have hInK : f₀_sub q ∈ K_ann := ⟨w, hw_ann, hEq⟩
        have hinv_w : G_ann_inv (f₀_sub q) = w := by rw [← hEq, hGinv_left w hw_ann]
        have hCoe0 : ((τ_til q : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
          rw [hτ_lifts q]
          change τ_PT (f₀_sub q) = _
          rw [hEq_τPT_ann hInK]
          dsimp only
          rw [hinv_w, hw0, mul_zero]
        have hτ0 := hCoe_inj_Ico (a := 0) ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
          ⟨by norm_num, by norm_num⟩ hCoe0
        linarith [hmid.1]
      · have hhigh : q ∈ D_high := show 3 / 4 ≤ τ_til q by linarith
        rw [hEq_f₁_high hhigh]
        have hmem := hEastSlice_mem _ (hr_high_Icc q) (θ_high_hat q) (-(1 / 8)) (by norm_num)
        refine ⟨hImg_ann (Set.mem_image_of_mem G_ann hmem), ?_⟩
        rintro ⟨w, ⟨hw_ann, hw0⟩, hEq⟩
        have hweq := hInj_ann hw_ann hmem hEq
        have h18 : (eastSlice (r_high_hat q) (θ_high_hat q) (-(1 / 8))) 1 = -(1 / 8) := rfl
        rw [hweq, h18] at hw0
        norm_num at hw0

  have hf₁_bdry : ∀ q : ↥Q, max (|q.1.1|) (|q.1.2|) = 1 → f₁ q = f₀_sub q := by
    intro q hmax
    have hτ := hτ_bdry q hmax
    exact hEq_f₁_mid ⟨by linarith, by linarith⟩

  
  let Y_punc : Type := ↥(W \ A₁)
  let K_pos : Set R3 := G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ 0 ≤ u 1}
  let K_neg : Set R3 := G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ u 1 ≤ 0}

  have hClosed_Kpos : IsClosed K_pos := by
    have hCl : IsClosed {u : R3 | u ∈ shellPieceAnn ∧ 0 ≤ u 1} :=
      hClosed_ann.inter (isClosed_le continuous_const (hCont_coord 1))
    exact ((IsCompact.of_isClosed_subset hComp_ann hCl (fun _ hu => hu.1)).image_of_continuousOn
      (hPA_ann.1.mono (fun _ hu => hu.1))).isClosed

  have hClosed_Kneg : IsClosed K_neg := by
    have hCl : IsClosed {u : R3 | u ∈ shellPieceAnn ∧ u 1 ≤ 0} :=
      hClosed_ann.inter (isClosed_le (hCont_coord 1) continuous_const)
    exact ((IsCompact.of_isClosed_subset hComp_ann hCl (fun _ hu => hu.1)).image_of_continuousOn
      (hPA_ann.1.mono (fun _ hu => hu.1))).isClosed

  let S_tube : Set Y_punc := {y : Y_punc | y.1 ∈ W_tube}
  let S_pos : Set Y_punc := {y : Y_punc | y.1 ∈ K_pos}
  let S_neg : Set Y_punc := {y : Y_punc | y.1 ∈ K_neg}

  have hClosed_Stube : IsClosed S_tube := hClosed_Wtube.preimage continuous_subtype_val
  have hClosed_Spos : IsClosed S_pos := hClosed_Kpos.preimage continuous_subtype_val
  have hClosed_Sneg : IsClosed S_neg := hClosed_Kneg.preimage continuous_subtype_val

  let ret_sub : Y_punc → R3 := fun y =>
    if y.1 ∈ W_tube then y.1
    else if 0 ≤ (G_ann_inv y.1) 1 then
      G_ann (BraidClosure.mkR3 ((G_ann_inv y.1) 0) (1 / 4) ((G_ann_inv y.1) 2))
    else
      G_ann (BraidClosure.mkR3 ((G_ann_inv y.1) 0) (-(1 / 4)) ((G_ann_inv y.1) 2))

  have hEq_ret_tube : Set.EqOn ret_sub Subtype.val S_tube := by
    intro y hy
    change y.1 ∈ W_tube at hy
    dsimp [ret_sub]; rw [if_pos hy]

  have hEq_ret_pos : Set.EqOn ret_sub
      (fun y : Y_punc =>
        G_ann (BraidClosure.mkR3 ((G_ann_inv y.1) 0) (1 / 4) ((G_ann_inv y.1) 2))) S_pos := by
    rintro y ⟨u, ⟨hu_ann, hu_nonneg⟩, hy_eq⟩
    have hinv_u : G_ann_inv y.1 = u := by rw [← hy_eq, hGinv_left u hu_ann]
    dsimp [ret_sub]
    by_cases hyt : y.1 ∈ W_tube
    · rw [if_pos hyt, hinv_u, ← hy_eq]
      have hnot_lt : ¬ (|u 1| < 1 / 4) := fun hlt => hyt.2 ⟨u, ⟨hu_ann, hlt⟩, hy_eq⟩
      have hu1_eq : u 1 = 1 / 4 := by
        have habs := le_antisymm hu_ann.2.2 (not_lt.mp hnot_lt)
        rw [abs_of_nonneg hu_nonneg] at habs
        exact habs
      congr 1
      apply hR3_ext
      · rfl
      · exact hu1_eq
      · rfl
    · rw [if_neg hyt, hinv_u, if_pos hu_nonneg]

  have hEq_ret_neg : Set.EqOn ret_sub
      (fun y : Y_punc =>
        G_ann (BraidClosure.mkR3 ((G_ann_inv y.1) 0) (-(1 / 4)) ((G_ann_inv y.1) 2))) S_neg := by
    rintro y ⟨u, ⟨hu_ann, hu_nonpos⟩, hy_eq⟩
    have hinv_u : G_ann_inv y.1 = u := by rw [← hy_eq, hGinv_left u hu_ann]
    have hu_ne0 : u 1 ≠ 0 := fun h0 => y.2.2 ⟨u, ⟨hu_ann, h0⟩, hy_eq⟩
    have hu_neg : u 1 < 0 := lt_of_le_of_ne hu_nonpos hu_ne0
    dsimp [ret_sub]
    by_cases hyt : y.1 ∈ W_tube
    · rw [if_pos hyt, hinv_u, ← hy_eq]
      have hnot_lt : ¬ (|u 1| < 1 / 4) := fun hlt => hyt.2 ⟨u, ⟨hu_ann, hlt⟩, hy_eq⟩
      have hu1_eq : u 1 = -(1 / 4) := by
        have habs := le_antisymm hu_ann.2.2 (not_lt.mp hnot_lt)
        rw [abs_of_neg hu_neg] at habs
        linarith
      congr 1
      apply hR3_ext
      · rfl
      · exact hu1_eq
      · rfl
    · rw [if_neg hyt, hinv_u, if_neg (not_le.mpr hu_neg)]

  have hCont_ret : Continuous ret_sub := by
    rw [← continuousOn_univ]
    have hUniv : (S_tube ∪ S_pos) ∪ S_neg = Set.univ := by
      ext y
      simp only [Set.mem_union, Set.mem_univ, iff_true, S_tube, S_pos, S_neg, Set.mem_ofPred_eq]
      have hy_union : y.1 ∈ W_tube ∪ K_ann := by rw [hW_union]; exact y.2.1
      rcases hy_union with ht | ⟨u, hu_ann, hy_eq⟩
      · exact Or.inl (Or.inl ht)
      · rcases le_total 0 (u 1) with hpos | hneg
        · exact Or.inl (Or.inr ⟨u, ⟨hu_ann, hpos⟩, hy_eq⟩)
        · exact Or.inr ⟨u, ⟨hu_ann, hneg⟩, hy_eq⟩
    rw [← hUniv]
    have hc_gpos : ContinuousOn (fun y : Y_punc => G_ann_inv y.1) S_pos :=
      hCont_Ginv.comp continuous_subtype_val.continuousOn
        (fun _ hy => Set.image_mono (fun _ hu => hu.1) hy)
    have hc_pos : ContinuousOn (fun y : Y_punc =>
        G_ann (BraidClosure.mkR3 ((G_ann_inv y.1) 0) (1 / 4) ((G_ann_inv y.1) 2))) S_pos := by
      have hc_mk : ContinuousOn (fun y : Y_punc =>
          BraidClosure.mkR3 ((G_ann_inv y.1) 0) (1 / 4) ((G_ann_inv y.1) 2)) S_pos := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hCont_mkR3 ?_ continuous_const ?_
        · exact (hCont_coord 0).comp (continuousOn_iff_continuous_domRestrict.mp hc_gpos)
        · exact (hCont_coord 2).comp (continuousOn_iff_continuous_domRestrict.mp hc_gpos)
      refine hPA_ann.1.comp hc_mk ?_
      intro y hy
      have hyK : y.1 ∈ K_ann := Set.image_mono (fun _ hu => hu.1) hy
      exact hAnn_slice _ (hGinv_mem y.1 hyK).1 (1 / 4) (by norm_num)
    have hc_gneg : ContinuousOn (fun y : Y_punc => G_ann_inv y.1) S_neg :=
      hCont_Ginv.comp continuous_subtype_val.continuousOn
        (fun _ hy => Set.image_mono (fun _ hu => hu.1) hy)
    have hc_neg : ContinuousOn (fun y : Y_punc =>
        G_ann (BraidClosure.mkR3 ((G_ann_inv y.1) 0) (-(1 / 4)) ((G_ann_inv y.1) 2))) S_neg := by
      have hc_mk : ContinuousOn (fun y : Y_punc =>
          BraidClosure.mkR3 ((G_ann_inv y.1) 0) (-(1 / 4)) ((G_ann_inv y.1) 2)) S_neg := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hCont_mkR3 ?_ continuous_const ?_
        · exact (hCont_coord 0).comp (continuousOn_iff_continuous_domRestrict.mp hc_gneg)
        · exact (hCont_coord 2).comp (continuousOn_iff_continuous_domRestrict.mp hc_gneg)
      refine hPA_ann.1.comp hc_mk ?_
      intro y hy
      have hyK : y.1 ∈ K_ann := Set.image_mono (fun _ hu => hu.1) hy
      exact hAnn_slice _ (hGinv_mem y.1 hyK).1 (-(1 / 4)) (by norm_num)
    exact ((continuous_subtype_val.continuousOn.congr hEq_ret_tube).union_of_isClosed
      (hc_pos.congr hEq_ret_pos) hClosed_Stube hClosed_Spos).union_of_isClosed
      (hc_neg.congr hEq_ret_neg) (hClosed_Stube.union hClosed_Spos) hClosed_Sneg

  have hret_mem_tube : ∀ y : Y_punc, ret_sub y ∈ W_tube := by
    intro y
    dsimp [ret_sub]
    split_ifs with hyt hpos
    · exact hyt
    · have hy_union : y.1 ∈ W_tube ∪ K_ann := by rw [hW_union]; exact y.2.1
      have hyK : y.1 ∈ K_ann := by
        rcases hy_union with ht | hk
        · exact absurd ht hyt
        · exact hk
      have hu' : BraidClosure.mkR3 ((G_ann_inv y.1) 0) (1 / 4) ((G_ann_inv y.1) 2) ∈
          shellPieceAnn := hAnn_slice _ (hGinv_mem y.1 hyK).1 (1 / 4) (by norm_num)
      refine ⟨hImg_ann (Set.mem_image_of_mem G_ann hu'), ?_⟩
      rintro ⟨w, ⟨hw_ann, hw1⟩, hEq⟩
      have hweq := hInj_ann hw_ann hu' hEq
      have h14 : |(BraidClosure.mkR3 ((G_ann_inv y.1) 0) (1 / 4) ((G_ann_inv y.1) 2)) 1| = 1 / 4 := by
        change |(1 / 4 : ℝ)| = 1 / 4; norm_num
      rw [hweq, h14] at hw1
      linarith
    · have hy_union : y.1 ∈ W_tube ∪ K_ann := by rw [hW_union]; exact y.2.1
      have hyK : y.1 ∈ K_ann := by
        rcases hy_union with ht | hk
        · exact absurd ht hyt
        · exact hk
      have hu' : BraidClosure.mkR3 ((G_ann_inv y.1) 0) (-(1 / 4)) ((G_ann_inv y.1) 2) ∈
          shellPieceAnn := hAnn_slice _ (hGinv_mem y.1 hyK).1 (-(1 / 4)) (by norm_num)
      refine ⟨hImg_ann (Set.mem_image_of_mem G_ann hu'), ?_⟩
      rintro ⟨w, ⟨hw_ann, hw1⟩, hEq⟩
      have hweq := hInj_ann hw_ann hu' hEq
      have h14 : |(BraidClosure.mkR3 ((G_ann_inv y.1) 0) (-(1 / 4)) ((G_ann_inv y.1) 2)) 1| = 1 / 4 := by
        change |-(1 / 4 : ℝ)| = 1 / 4; norm_num
      rw [hweq, h14] at hw1
      linarith

  let g_sub : ↥Q → R3 := fun q => ret_sub ⟨f₁ q, hf₁_mem q⟩
  have hCont_gsub : Continuous g_sub := hCont_ret.comp (hCont_f₁.subtype_mk _)
  have hg_mem_tube : ∀ q : ↥Q, g_sub q ∈ W_tube := fun q => hret_mem_tube _
  have hg_bdry : ∀ q : ↥Q, max (|q.1.1|) (|q.1.2|) = 1 → g_sub q = f₀_sub q := by
    intro q hmax
    have hf1_eq := hf₁_bdry q hmax
    have htube : f₁ q ∈ W_tube := hf1_eq ▸ hMem_f₀_bdry q hmax
    change ret_sub ⟨f₁ q, hf₁_mem q⟩ = f₀_sub q
    rw [hEq_ret_tube htube]
    exact hf1_eq

  
  let clampR : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hCont_clampR : Continuous clampR :=
    continuous_const.max (continuous_const.min continuous_id)
  have hClampR_mem : ∀ x : ℝ, clampR x ∈ Set.Icc (0 : ℝ) 1 :=
    fun _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hClampR_eq : ∀ (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → clampR x = x := by
    intro x hx; dsimp [clampR]; rw [min_eq_right hx.2, max_eq_right hx.1]

  let H_tube : ℝ × ℝ → R3 := fun p =>
    if p.1 ≤ 1 / 2 then
      g_sub (Ψ_res ⟨(clampR (2 * p.1), clampR p.2), ⟨hClampR_mem _, hClampR_mem _⟩⟩)
    else
      g_sub (Ψ_res ⟨(clampR (2 - 2 * p.1), 0), ⟨hClampR_mem _, ⟨by norm_num, by norm_num⟩⟩⟩)

  have hCont_Htube : ContinuousOn H_tube I₂ := by
    let I₂_lo : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let I₂_hi : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hU : I₂_lo ∪ I₂_hi = I₂ := by
      ext ⟨s, t⟩
      simp only [I₂_lo, I₂_hi, I₂, Set.mem_union, Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro (⟨⟨hs0, hs12⟩, ht⟩ | ⟨⟨hs12, hs1⟩, ht⟩)
        · exact ⟨⟨hs0, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, hs1⟩, ht⟩
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        rcases le_total s (1 / 2) with hle | hge
        · exact Or.inl ⟨⟨hs0, hle⟩, ht⟩
        · exact Or.inr ⟨⟨hge, hs1⟩, ht⟩
    rw [← hU]
    have hCl_lo : IsClosed I₂_lo := isClosed_Icc.prod isClosed_Icc
    have hCl_hi : IsClosed I₂_hi := isClosed_Icc.prod isClosed_Icc
    have hc1 : Continuous (fun p : ℝ × ℝ =>
        g_sub (Ψ_res ⟨(clampR (2 * p.1), clampR p.2), ⟨hClampR_mem _, hClampR_mem _⟩⟩)) :=
      hCont_gsub.comp (hCont_Ψres.comp
        (((hCont_clampR.comp (continuous_const.mul continuous_fst)).prodMk
          (hCont_clampR.comp continuous_snd)).subtype_mk _))
    have hc2 : Continuous (fun p : ℝ × ℝ =>
        g_sub (Ψ_res ⟨(clampR (2 - 2 * p.1), 0), ⟨hClampR_mem _, ⟨by norm_num, by norm_num⟩⟩⟩)) :=
      hCont_gsub.comp (hCont_Ψres.comp
        (((hCont_clampR.comp (continuous_const.sub (continuous_const.mul continuous_fst))).prodMk
          continuous_const).subtype_mk _))
    have hEq_lo : Set.EqOn H_tube
        (fun p => g_sub (Ψ_res ⟨(clampR (2 * p.1), clampR p.2), ⟨hClampR_mem _, hClampR_mem _⟩⟩))
        I₂_lo := by
      intro p hp; dsimp [H_tube]; rw [if_pos hp.1.2]
    have hEq_hi : Set.EqOn H_tube
        (fun p => g_sub (Ψ_res ⟨(clampR (2 - 2 * p.1), 0), ⟨hClampR_mem _, ⟨by norm_num, by norm_num⟩⟩⟩))
        I₂_hi := by
      intro p hp
      dsimp [H_tube]
      rcases lt_or_eq_of_le hp.1.1 with hlt | heq
      · rw [if_neg (not_le.mpr hlt)]
      · rw [← heq, if_pos le_rfl]
        have hc_1 : clampR (1 : ℝ) = 1 := by dsimp [clampR]; norm_num
        have hc_2 : clampR ((2 : ℝ) - 1) = 1 := by dsimp [clampR]; norm_num
        congr 1
        ext <;> simp [Ψ_res, Ψ_sq, hc_1, hc_2]
    exact (hc1.continuousOn.congr hEq_lo).union_of_isClosed
      (hc2.continuousOn.congr hEq_hi) hCl_lo hCl_hi

  refine ⟨H_tube, hCont_Htube, ?_, ?_, ?_⟩
  · intro s _ t _
    dsimp [H_tube]
    split_ifs <;> exact hg_mem_tube _
  · intro t ht
    have hc0 : clampR (0 : ℝ) = 0 := by dsimp [clampR]; norm_num
    refine ⟨?_, ?_⟩
    · dsimp [H_tube]
      rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hct : clampR t = t := hClampR_eq t ht
      have hSub : (⟨(clampR (2 * (0 : ℝ)), clampR t), ⟨hClampR_mem _, hClampR_mem _⟩⟩ : ↥I₂) =
          ⟨(0, t), ⟨⟨by norm_num, by norm_num⟩, ht⟩⟩ := by
        ext <;> simp [hc0, hct]
      rw [hSub, hg_bdry _ (by simpa [Ψ_res] using hΨsq_max (0, t) ⟨⟨by norm_num, by norm_num⟩, ht⟩),
        hf₀_factor, (hEnd_H₀ t ht).1]
    · dsimp [H_tube]
      rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
      have hSub : (⟨(clampR (2 - 2 * (1 : ℝ)), (0 : ℝ)),
            ⟨hClampR_mem _, ⟨by norm_num, by norm_num⟩⟩⟩ : ↥I₂) =
          ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩ := by
        ext <;> simp [hc0]
      rw [hSub,
        hg_bdry _ (by simpa [Ψ_res] using hΨsq_max (0, 0) ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩),
        hf₀_factor, (hEnd_H₀ 0 ⟨by norm_num, by norm_num⟩).1]
  · intro s _
    dsimp [H_tube]
    split_ifs with hs
    · congr 1
      have hc0 : clampR (0 : ℝ) = 0 := by dsimp [clampR]; norm_num
      have hc1 : clampR (1 : ℝ) = 1 := by dsimp [clampR]; norm_num
      ext <;> simp [Ψ_res, Ψ_sq, hc0, hc1, hSq1_zero, hSq1_eight]
    · rfl


theorem waldhausen_meridional_disk_slab_cut (hLoop : StallingsLoopDiskProp)
    (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (b_out b_in : R3 → R3)
    (σ_ori : ℝ)
    (β_out β_in Φ_col G_ann : R3 → R3)
    (cells_tube : List PolyCell3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hFr_W : (V_out \ O_sub) \ interior (V_out \ O_sub) = (V_out \ O_in) ∪ (N_in \ O_sub))
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hNoBallSep : ∀ B : Set R3, ContractibleSpace B → B ⊆ V_out → ¬ (N_in ⊆ B))
    (hPreconn_W : IsPreconnected (V_out \ O_sub))
    (hPA_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hInj_out : Set.InjOn b_out (plTorusShell (1 / 2) (3 / 4)))
    (hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2))
    (hDisj_out : Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))))
    (hPA_in : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b_in)
    (hInj_in : Set.InjOn b_in (plSolidTorus (1 / 4)))
    (hImg_in : b_in '' plSolidTorus (1 / 4) = N_in)
    (hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4))
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hEq_βout : ∀ u ∈ plTorusBdry (1 / 2), β_out u = b_out u)
    (hProp_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hAvoid_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), β_out u ∉ N_in)
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hEq_βin : ∀ v ∈ plTorusBdry (1 / 4), β_in v = b_in v)
    (hProp_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ N_in \ O_sub ↔ v ∈ plTorusBdry (1 / 4))
    (hInOin_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), β_in v ∈ O_in)
    (hDisj_β : Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)))
    (hPA_Φcol : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col)
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hLoopReflect_col : ∀ γ : ℝ → R3,
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (V_out \ O_sub) →
      IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ_col ∘ γ) →
      IsNullhomotopicLoopIn (V_out \ O_sub) γ)
    (hPA_ann : IsPiecewiseAffineMapOn shellPieceAnn G_ann)
    (hOri_ann : HasOrientedPAOn σ_ori shellPieceAnnWide G_ann)
    (hInj_ann_wide : Set.InjOn G_ann shellPieceAnnWide)
    (hImg_ann_wide : G_ann '' shellPieceAnnWide ⊆ V_out \ O_sub)
    (hProp_ann_out : ∀ u ∈ shellPieceAnnWide, G_ann u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2))
    (hProp_ann_in : ∀ u ∈ shellPieceAnnWide, G_ann u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4))
    (hCol_ann_out : ∀ u ∈ shellPieceAnnWide, 15 / 32 ≤ plTorusDist u → G_ann u = β_out u)
    (hCol_ann_in : ∀ v ∈ shellPieceAnnWide, plTorusDist v ≤ 9 / 32 → G_ann v = β_in v)
    (hComp_tube : IsCompact
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})))
    (hPart_tube : IsPolyCellPartition
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) cells_tube)
    (hMan_tube : IsPLManifoldWithBdry3
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})))
    (hInt_tube : interior
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) =
      (O_in \ N_in) \ (G_ann '' shellPieceAnn))
    (hFr_tube :
      ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) \
        interior ((V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})) =
      ((b_out '' (shellPieceTube ∩ plTorusBdry (1 / 2))) ∪
        (b_in '' (shellPieceTube ∩ plTorusBdry (1 / 4)))) ∪
      (G_ann '' (shellPieceAnn ∩ shellPieceTube))) :
    ∃ (G_disk : R3 → R3) (cells_ball : List PolyCell3),
      let W_tube : Set R3 :=
        (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})
      let W_ball : Set R3 :=
        W_tube \ (G_disk '' {u : R3 | u ∈ shellPieceDisk ∧ |max (|u 0|) (|u 1|) - 2| < 1 / 8})
      IsPiecewiseAffineMapOn shellPieceDisk G_disk ∧
      Set.InjOn G_disk shellPieceDisk ∧
      G_disk '' shellPieceDisk ⊆ W_tube ∧
      (∀ u ∈ shellPieceDisk, G_disk u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2)) ∧
      (∀ u ∈ shellPieceDisk, G_disk u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4)) ∧
      (∀ u ∈ shellPieceDisk,
        G_disk u ∈ G_ann '' (shellPieceAnn ∩ shellPieceTube) →
        u ∈ shellPieceAnn ∩ shellPieceDisk) ∧
      (∀ u ∈ shellPieceDisk ∩ plTorusBdry (1 / 2), G_disk u = b_out u) ∧
      (∀ v ∈ shellPieceDisk ∩ plTorusBdry (1 / 4), G_disk v = b_in v) ∧
      (∀ u ∈ shellPieceAnn ∩ shellPieceDisk, G_disk u = G_ann u) ∧
      IsCompact W_ball ∧
      IsPolyCellPartition W_ball cells_ball ∧
      W_ball \ interior W_ball =
        ((b_out '' (shellPieceBall ∩ plTorusBdry (1 / 2))) ∪
          (b_in '' (shellPieceBall ∩ plTorusBdry (1 / 4)))) ∪
        ((G_ann '' (shellPieceAnn ∩ shellPieceBall)) ∪
          (G_disk '' (shellPieceDisk ∩ shellPieceBall))) :=
by
  classical
  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_maxXY : Continuous (fun x : R3 => max (|x 0|) (|x 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs
  have hCont_rad : Continuous (fun x : R3 => |max (|x 0|) (|x 1|) - 2|) :=
    (hCont_maxXY.sub continuous_const).abs
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact hCont_rad.max (hCont_coord 2).abs

  have hCompactOfCubeBound : ∀ {S : Set R3}, IsClosed S →
      (∀ x ∈ S, |x 0| ≤ 5 / 2 ∧ |x 1| ≤ 5 / 2 ∧ |x 2| ≤ 5 / 2) → IsCompact S := by
    intro S hClosed hBound
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hBound x hx with ⟨h0, h1, h2⟩
    have hsq0 : |x 0| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]

  have hClosed_cube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hComp_cube1 : IsCompact (closedCube3 1) := by
    refine hCompactOfCubeBound hClosed_cube1 ?_
    intro x hx
    exact ⟨by linarith [hx 0], by linarith [hx 1], by linarith [hx 2]⟩

  have hClosed_box316 : IsClosed cubeBox316 :=
    (isClosed_le hCont_maxXY continuous_const).inter
      (isClosed_le (hCont_coord 2).abs continuous_const)
  have hComp_box316 : IsCompact cubeBox316 := by
    refine hCompactOfCubeBound hClosed_box316 ?_
    intro w hw
    have hm : max (|w 0|) (|w 1|) ≤ 5 / 2 := by linarith [hw.1]
    exact ⟨le_trans (le_max_left _ _) hm,
      le_trans (le_max_right _ _) hm,
      by linarith [hw.2]⟩

  have hClosed_box532 : IsClosed cubeBox532 :=
    (isClosed_le hCont_maxXY continuous_const).inter
      (isClosed_le (hCont_coord 2).abs continuous_const)
  have hComp_box532 : IsCompact cubeBox532 :=
    IsCompact.of_isClosed_subset hComp_box316 hClosed_box532
      (fun _ hw => ⟨hw.1, by linarith [hw.2]⟩)

  have hClosed_frame316 : IsClosed cubeFrame316 :=
    (isClosed_le continuous_const hCont_maxXY).inter
      ((isClosed_le hCont_maxXY continuous_const).inter
        (isClosed_le (hCont_coord 2).abs continuous_const))
  have hComp_frame316 : IsCompact cubeFrame316 :=
    IsCompact.of_isClosed_subset hComp_box316 hClosed_frame316
      (fun _ hw => ⟨hw.2.1, hw.2.2⟩)

  have hClosed_rimShell : ∀ η : ℝ, IsClosed (cubeRimShell η) := fun _ =>
    hClosed_cube1.inter (isClosed_le continuous_const hCont_maxXY)
  have hComp_rimShell : ∀ η : ℝ, IsCompact (cubeRimShell η) := fun η =>
    IsCompact.of_isClosed_subset hComp_cube1 (hClosed_rimShell η) (fun _ hx => hx.1)

  have hClosed_shell1412 : IsClosed (plTorusShell (1 / 4) (1 / 2)) :=
    (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
  have hClosed_tube : IsClosed shellPieceTube :=
    hClosed_shell1412.inter
      ((isClosed_le (hCont_coord 0) continuous_const).union
        (isClosed_le continuous_const (hCont_coord 1).abs))
  have hClosed_diskWide316 : IsClosed shellPieceDiskWide316 :=
    hClosed_tube.inter
      ((isClosed_le hCont_rad continuous_const).inter
        (isClosed_le continuous_const (hCont_coord 2)))
  have hComp_diskWide316 : IsCompact shellPieceDiskWide316 := by
    refine hCompactOfCubeBound hClosed_diskWide316 ?_
    intro u hu
    have hdist : plTorusDist u ≤ 1 / 2 := hu.1.1.2
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hdist
    have h2 : |u 2| ≤ 1 / 2 := le_trans (le_max_right _ _) hdist
    have hm : max (|u 0|) (|u 1|) ≤ 5 / 2 := by linarith [(abs_le.mp h1).2]
    exact ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hm, by linarith⟩

  have hClosed_diskWide : IsClosed shellPieceDiskWide :=
    hClosed_tube.inter
      ((isClosed_le hCont_rad continuous_const).inter
        (isClosed_le continuous_const (hCont_coord 2)))
  have hSub_wide_316 : shellPieceDiskWide ⊆ shellPieceDiskWide316 :=
    fun _ hu => ⟨hu.1, by linarith [hu.2.1], hu.2.2⟩
  have hComp_diskWide : IsCompact shellPieceDiskWide :=
    IsCompact.of_isClosed_subset hComp_diskWide316 hClosed_diskWide hSub_wide_316

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx
      rw [hP₁.2.2]
      exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx
      rw [hP₂.2.2]
      exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi_len : i.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using i.isLt
        have hj_len : j.val < L₁.length + L₂.length := by
          simpa only [List.length_append] using j.isLt
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hPastePA : ∀ {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
      IsClosed X₁ →
      IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ F₁ →
      IsPiecewiseAffineMapOn X₂ F₂ →
      Set.EqOn F F₁ X₁ →
      Set.EqOn F F₂ X₂ →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
    intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj hPA₁ hPA₂ hEq₁ hEq₂
    have hCont : ContinuousOn F (X₁ ∪ X₂) :=
      (hPA₁.1.congr hEq₁).union_of_isClosed (hPA₂.1.congr hEq₂) hCl₁ hCl₂
    obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
    obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
    refine ⟨hCont, L₁ ++ L₂, hAppendPart hP₁ hP₂ hDisj, ?_⟩
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨A, hA⟩ := hA₁ H h1
      refine ⟨A, (hEq₁.mono ?_).trans hA⟩
      intro x hx
      rw [hP₁.2.2]
      exact ⟨H, h1, hx⟩
    · obtain ⟨A, hA⟩ := hA₂ H h2
      refine ⟨A, (hEq₂.mono ?_).trans hA⟩
      intro x hx
      rw [hP₂.2.2]
      exact ⟨H, h2, hx⟩

  let mkDiagLin : ℝ → ℝ → ℝ → (R3 →ₗ[ℝ] R3) := fun c₀ c₁ c₂ =>
    { toFun := fun x => BraidClosure.mkR3 (c₀ * x 0) (c₁ * x 1) (c₂ * x 2)
      map_add' := fun x y => by
        apply hR3_ext
        · change c₀ * (x 0 + y 0) = c₀ * x 0 + c₀ * y 0; ring
        · change c₁ * (x 1 + y 1) = c₁ * x 1 + c₁ * y 1; ring
        · change c₂ * (x 2 + y 2) = c₂ * x 2 + c₂ * y 2; ring
      map_smul' := fun r x => by
        apply hR3_ext
        · change c₀ * (r * x 0) = r * (c₀ * x 0); ring
        · change c₁ * (r * x 1) = r * (c₁ * x 1); ring
        · change c₂ * (r * x 2) = r * (c₂ * x 2); ring }

  have hCompAffLeft : ∀ {X : Set R3} {F : R3 → R3} (L : R3 →ᵃ[ℝ] R3),
      IsPiecewiseAffineMapOn X F → IsPiecewiseAffineMapOn X (fun x => L (F x)) := by
    intro X F L hPA
    obtain ⟨cells, hPart, hAff⟩ := hPA.2
    refine ⟨L.continuous_of_finiteDimensional.comp_continuousOn hPA.1, cells, hPart, ?_⟩
    intro H hH
    obtain ⟨A, hA⟩ := hAff H hH
    exact ⟨L.comp A, fun x hx => congrArg L (hA hx)⟩

  have hSingleAffPA : ∀ {X : Set R3} {cells_X : List PolyCell3} (L : R3 →ᵃ[ℝ] R3),
      IsPolyCellPartition X cells_X → IsPiecewiseAffineMapOn X L := by
    intro X cells_X L hPart
    exact ⟨L.continuous_of_finiteDimensional.continuousOn,
      cells_X, hPart, fun _ _ => ⟨L, Set.eqOn_refl L _⟩⟩

  have hSqPerim1 : ∀ s : ℝ,
      max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    let u : ℝ := s - (8 * 1) * (Int.floor (s / (8 * 1)) : ℝ)
    have hfl_le : (Int.floor (s / 8) : ℝ) ≤ s / 8 := Int.floor_le (s / 8)
    have hlt_fl : s / 8 < (Int.floor (s / 8) : ℝ) + 1 := Int.lt_floor_add_one (s / 8)
    have hu_eq : u = s - 8 * (Int.floor (s / 8) : ℝ) := by dsimp only [u]; norm_num
    have hu0 : 0 ≤ u := by rw [hu_eq]; linarith
    have hu8 : u < 8 := by rw [hu_eq]; linarith
    have hdef : sqPerimParam 1 s =
        if u < 2 * 1 then (1, -1 + u)
        else if u < 4 * 1 then (3 * 1 - u, 1)
        else if u < 6 * 1 then (-1, 5 * 1 - u)
        else (-7 * 1 + u, -1) := by
      unfold sqPerimParam
      rw [if_neg hr]
    rw [hdef]
    split_ifs with h2 h4 h6 <;> dsimp only <;> simp only [abs_one, abs_neg]
    · exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  
  let W_tube : Set R3 :=
    (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})
  have hPAOpen : PAOpenAndSubPartitionProp := pa_open_image_and_sub_partition

  obtain ⟨β_tube, β_tube_inv, Θ_disk, Θ_disk_inv, R_core,
      C_col, M_core, O_B_core, cells_core,
      hComp_Ccol, hPL_βtube, hImg_βtube,
      hPL_Θ, hPA_Θinv_wide, hΘ_rad, hΘ_in_Ccol,
      ⟨U_trough, hOpen_Utrough, hMem_Utrough, hSub_Utrough⟩,
      hΘinv_max1, hβ_eq_out, hβ_eq_in, hβ_eq_ann,
      hProp_frame_out, hProp_frame_in, hProp_frame_ann,
      hComp_Mcore, hPart_Mcore, hMan_Mcore, hSub_Mcore_tube,
      hAvoid_Mcore, hFrame_in_Mcore,
      hCont_Rcore, hMaps_Rcore, hOpen_OBcore,
      hCont_γcore, hPeriod_γcore, hMaps_γcore, hEss_γcore,
      hStrip_eq, hCells_rimShell, ⟨cells_in532, hPart_in532⟩,
      hFinishBall⟩ :=
    tube_collar_peel_and_disk_cut_assembly hPAOpen
      V_out O_in N_in O_sub cells_W b_out b_in σ_ori β_out β_in G_ann cells_tube
      hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
      hInt_W hFr_W hPart_W
      hPA_out hInj_out hBdry_out hDisj_out
      hPA_in hInj_in hImg_in hBdry_in
      hσ_ori
      hOri_βout hInj_βout hMaps_βout hEq_βout hProp_βout hAvoid_βout
      hOri_βin hInj_βin hMaps_βin hEq_βin hProp_βin hInOin_βin
      hDisj_β
      hPA_ann hOri_ann hInj_ann_wide hImg_ann_wide
      hProp_ann_out hProp_ann_in hCol_ann_out hCol_ann_in
      hComp_tube hPart_tube hMan_tube hInt_tube hFr_tube

  obtain ⟨hCont_param, _, hCont_proj, hDist_param, hProj_param, hParam_proj, _, _⟩ :=
    model_torus_polar_coords_and_core_noncontractible

  have hNull_tube : IsNullhomotopicLoopIn W_tube (meridionalLoop2 b_out b_in G_ann) :=
    meridional_loop_nullhomotopic_in_tube
      hCont_param hCont_proj hDist_param hProj_param hParam_proj
      V_out O_in N_in O_sub b_out b_in σ_ori β_out β_in Φ_col G_ann
      hComp_V hSub_Oin hOpen_Osub hSub_Osub hSub_Nin
      hPA_out hPA_in
      hOri_βout hInj_βout hMaps_βout hEq_βout hProp_βout
      hOri_βin hInj_βin hMaps_βin hEq_βin hProp_βin
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hLoopReflect_col
      hPA_ann hInj_ann_wide hImg_ann_wide
      hProp_ann_out hProp_ann_in hCol_ann_out hCol_ann_in
      hComp_tube

  have hNull_core : IsNullhomotopicLoopIn M_core (R_core ∘ meridionalLoop2 b_out b_in G_ann) := by
    obtain ⟨H_t, hCont_Ht, hMaps_Ht, hEnd_Ht, hLoop_Ht⟩ := hNull_tube
    refine ⟨fun p => R_core (H_t p),
      hCont_Rcore.comp hCont_Ht (fun p hp => hMaps_Ht p.1 hp.1 p.2 hp.2),
      fun s hs t ht => hMaps_Rcore (hMaps_Ht s hs t ht),
      fun t ht => ⟨congrArg R_core (hEnd_Ht t ht).1, congrArg R_core (hEnd_Ht t ht).2⟩,
      fun s hs => congrArg R_core (hLoop_Ht s hs)⟩

  obtain ⟨E_Δ, hPA_E, hInj_E, hImg_E, hProp_E, hRim_E, hEss_E⟩ :=
    hLoop M_core cells_core O_B_core (R_core ∘ meridionalLoop2 b_out b_in G_ann)
      hComp_Mcore hPart_Mcore hMan_Mcore hOpen_OBcore
      hCont_γcore hPeriod_γcore hMaps_γcore hNull_core hEss_γcore

  
  let doubleAff : R3 →ᵃ[ℝ] R3 := (mkDiagLin 2 2 1).toAffineMap
  let halfAff : R3 →ᵃ[ℝ] R3 := (mkDiagLin (1 / 2) (1 / 2) 1).toAffineMap
  have hHalf_double : ∀ w : R3, halfAff (doubleAff w) = w := by
    intro w
    apply hR3_ext
    · change (1 / 2 : ℝ) * (2 * w 0) = w 0; ring
    · change (1 / 2 : ℝ) * (2 * w 1) = w 1; ring
    · change (1 : ℝ) * (1 * w 2) = w 2; ring
  have hDouble_half : ∀ z : R3, doubleAff (halfAff z) = z := by
    intro z
    apply hR3_ext
    · change (2 : ℝ) * ((1 / 2) * z 0) = z 0; ring
    · change (2 : ℝ) * ((1 / 2) * z 1) = z 1; ring
    · change (1 : ℝ) * (1 * z 2) = z 2; ring
  have hHalf_eq_mk : ∀ z : R3,
      BraidClosure.mkR3 (z 0 / 2) (z 1 / 2) (z 2) = halfAff z := by
    intro z
    apply hR3_ext
    · change z 0 / 2 = (1 / 2) * z 0; ring
    · change z 1 / 2 = (1 / 2) * z 1; ring
    · change z 2 = 1 * z 2; ring

  have hHalf_strip_props : ∀ z ∈ cylStrip116,
      halfAff z ∈ cubeBox316 ∧
      max (|(halfAff z) 0|) (|(halfAff z) 1|) = 1 / 2 ∧
      |(halfAff z) 2| < 1 / 16 := by
    intro z hz
    have h0 : (halfAff z) 0 = (1 / 2) * z 0 := rfl
    have h1 : (halfAff z) 1 = (1 / 2) * z 1 := rfl
    have h2 : (halfAff z) 2 = 1 * z 2 := rfl
    have hmax : max (|(halfAff z) 0|) (|(halfAff z) 1|) = 1 / 2 := by
      rw [h0, h1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hz.1]
      ring
    have hz2 : |(halfAff z) 2| < 1 / 16 := by
      rw [h2, one_mul]
      exact hz.2
    exact ⟨⟨by linarith, by linarith⟩, hmax, hz2⟩

  have hRim_in_Utrough : ∀ x ∈ cubeRim, E_Δ x ∈ U_trough := by
    intro x hx
    have hmem : E_Δ x ∈ O_B_core ∩ (M_core \ interior M_core) := hRim_E x hx.1 hx.2
    rw [hStrip_eq] at hmem
    rcases hmem with ⟨z, hz, hEq⟩
    dsimp only at hEq
    rw [hHalf_eq_mk z] at hEq
    obtain ⟨hw_box, hw_max, hw_z⟩ := hHalf_strip_props z hz
    rw [← hEq]
    exact hMem_Utrough (halfAff z) hw_box hw_max hw_z

  let K_bad : Set R3 := closedCube3 1 ∩ E_Δ ⁻¹' U_troughᶜ
  have hClosed_Kbad : IsClosed K_bad :=
    hPA_E.1.preimage_isClosed_of_isClosed hClosed_cube1 hOpen_Utrough.isClosed_compl
  have hComp_Kbad : IsCompact K_bad :=
    IsCompact.of_isClosed_subset hComp_cube1 hClosed_Kbad Set.inter_subset_left

  have hExists_η : ∃ η_rim ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ x ∈ cubeRimShell η_rim, E_Δ x ∈ U_trough := by
    by_cases hne : K_bad.Nonempty
    · obtain ⟨x_m, hx_m, hMax⟩ := hComp_Kbad.exists_isMaxOn hne hCont_maxXY.continuousOn
      have hMax' : ∀ x ∈ K_bad, max (|x 0|) (|x 1|) ≤ max (|x_m 0|) (|x_m 1|) :=
        isMaxOn_iff.mp hMax
      have hm_le : max (|x_m 0|) (|x_m 1|) ≤ 1 := max_le (hx_m.1 0) (hx_m.1 1)
      have hm_lt : max (|x_m 0|) (|x_m 1|) < 1 := by
        rcases lt_or_eq_of_le hm_le with hlt | heq
        · exact hlt
        · exfalso
          exact hx_m.2 (hRim_in_Utrough x_m ⟨hx_m.1, heq⟩)
      let η : ℝ := min (1 / 4) ((1 - max (|x_m 0|) (|x_m 1|)) / 2)
      have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
      have hη_le1 : η ≤ 1 / 4 := min_le_left _ _
      have hη_le2 : η ≤ (1 - max (|x_m 0|) (|x_m 1|)) / 2 := min_le_right _ _
      refine ⟨η, ⟨hη_pos, by linarith⟩, ?_⟩
      intro x hx
      by_contra hnot
      have hx_bad : x ∈ K_bad := ⟨hx.1, hnot⟩
      have hle_m := hMax' x hx_bad
      have hge_η : 1 - η ≤ max (|x 0|) (|x 1|) := hx.2
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      intro x hx
      by_contra hnot
      have hx_bad : x ∈ K_bad := ⟨hx.1, hnot⟩
      rw [hne] at hx_bad
      exact hx_bad

  obtain ⟨η_rim, hη_rim, hRimShell_Utrough⟩ := hExists_η
  obtain ⟨cells_rim, hPart_rim⟩ := hCells_rimShell η_rim hη_rim

  have hRimShell_props : ∀ x ∈ cubeRimShell η_rim,
      E_Δ x ∈ β_tube '' C_col ∧
      β_tube_inv (E_Δ x) ∈ shellPieceDiskWide316 := by
    intro x hx
    rcases hSub_Utrough (hRimShell_Utrough x hx) with ⟨w, ⟨hw_box, hw_38⟩, hEq⟩
    have hu_Ccol : Θ_disk w ∈ C_col := hΘ_in_Ccol w hw_box hw_38
    have hu_wide316 : Θ_disk w ∈ shellPieceDiskWide316 := hPL_Θ.2.2.1 hw_box
    refine ⟨hEq ▸ Set.mem_image_of_mem β_tube hu_Ccol, ?_⟩
    rw [← hEq, hPL_βtube.2.2.2.2.1 (Θ_disk w) hu_Ccol]
    exact hu_wide316

  let α_rim : R3 → R3 := fun x => doubleAff (Θ_disk_inv (β_tube_inv (E_Δ x)))

  have hComp_imgCcol : IsCompact (β_tube '' C_col) :=
    hComp_Ccol.image_of_continuousOn hPL_βtube.1.1
  have hPA_E_rim : IsPiecewiseAffineMapOn (cubeRimShell η_rim) E_Δ :=
    hPAOpen.2.2.1 (closedCube3 1) (cubeRimShell η_rim) cells_rim E_Δ
      hPA_E (fun _ hx => hx.1) hPart_rim
  have hPA_step1 : IsPiecewiseAffineMapOn (cubeRimShell η_rim) (fun x => β_tube_inv (E_Δ x)) :=
    hPAOpen.2.1 (cubeRimShell η_rim) (β_tube '' C_col) E_Δ β_tube_inv
      (hComp_rimShell η_rim) hComp_imgCcol
      (fun x hx => (hRimShell_props x hx).1) hPA_E_rim hPL_βtube.2.1
  have hPA_step2 : IsPiecewiseAffineMapOn (cubeRimShell η_rim)
      (fun x => Θ_disk_inv (β_tube_inv (E_Δ x))) :=
    hPAOpen.2.1 (cubeRimShell η_rim) shellPieceDiskWide316
      (fun x => β_tube_inv (E_Δ x)) Θ_disk_inv
      (hComp_rimShell η_rim) hComp_diskWide316
      (fun x hx => (hRimShell_props x hx).2) hPA_step1 hPL_Θ.2.1
  have hPA_αrim : IsPiecewiseAffineMapOn (cubeRimShell η_rim) α_rim :=
    hCompAffLeft doubleAff hPA_step2

  have hSub_rim_shell : cubeRim ⊆ cubeRimShell η_rim := by
    intro x hx
    exact ⟨hx.1, by linarith [hx.2, hη_rim.1]⟩

  have hInj_αrim : Set.InjOn α_rim (cubeRimShell η_rim) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hEq1 : Θ_disk_inv (β_tube_inv (E_Δ x₁)) = Θ_disk_inv (β_tube_inv (E_Δ x₂)) := by
      simpa only [α_rim, hHalf_double] using congrArg halfAff hEq
    have hEq2 : β_tube_inv (E_Δ x₁) = β_tube_inv (E_Δ x₂) := by
      calc β_tube_inv (E_Δ x₁)
          = Θ_disk (Θ_disk_inv (β_tube_inv (E_Δ x₁))) :=
              (hPL_Θ.2.2.2.2.2 _ (hRimShell_props x₁ hx₁).2).symm
        _ = Θ_disk (Θ_disk_inv (β_tube_inv (E_Δ x₂))) := by rw [hEq1]
        _ = β_tube_inv (E_Δ x₂) :=
              hPL_Θ.2.2.2.2.2 _ (hRimShell_props x₂ hx₂).2
    have hEq3 : E_Δ x₁ = E_Δ x₂ := by
      calc E_Δ x₁
          = β_tube (β_tube_inv (E_Δ x₁)) :=
              (hPL_βtube.2.2.2.2.2 _ (hRimShell_props x₁ hx₁).1).symm
        _ = β_tube (β_tube_inv (E_Δ x₂)) := by rw [hEq2]
        _ = E_Δ x₂ :=
              hPL_βtube.2.2.2.2.2 _ (hRimShell_props x₂ hx₂).1
    exact hInj_E hx₁.1 hx₂.1 hEq3

  have hMaps_αrim : Set.MapsTo α_rim cubeRim cylStrip116 := by
    intro x hx
    have hmem : E_Δ x ∈ O_B_core ∩ (M_core \ interior M_core) := hRim_E x hx.1 hx.2
    rw [hStrip_eq] at hmem
    rcases hmem with ⟨z, hz, hEq⟩
    dsimp only at hEq
    rw [hHalf_eq_mk z] at hEq
    obtain ⟨hw_box, hw_max, _⟩ := hHalf_strip_props z hz
    have hu_Ccol : Θ_disk (halfAff z) ∈ C_col :=
      hΘ_in_Ccol (halfAff z) hw_box (by linarith)
    have hα_eq : α_rim x = z := by
      dsimp only [α_rim]
      rw [← hEq, hPL_βtube.2.2.2.2.1 _ hu_Ccol,
        hPL_Θ.2.2.2.2.1 (halfAff z) hw_box, hDouble_half z]
    rwa [hα_eq]

  have hRim_recover : ∀ x ∈ cubeRimShell η_rim,
      β_tube (Θ_disk (halfAff (α_rim x))) = E_Δ x := by
    intro x hx
    dsimp only [α_rim]
    rw [hHalf_double,
      hPL_Θ.2.2.2.2.2 _ (hRimShell_props x hx).2,
      hPL_βtube.2.2.2.2.2 _ (hRimShell_props x hx).1]

  have hEss_αrim : ¬ IsNullhomotopicLoopIn cylStrip116 (cubeRimLoop α_rim) := by
    rintro ⟨H_cyl, hCont_Hcyl, hMaps_Hcyl, hEnd_Hcyl, hLoop_Hcyl⟩
    let ι_strip : R3 → R3 := fun z => β_tube (Θ_disk (halfAff z))
    have hMaps_half_box : Set.MapsTo halfAff cylStrip116 cubeBox316 :=
      fun z hz => (hHalf_strip_props z hz).1
    have hMaps_Θhalf_Ccol : Set.MapsTo (fun z => Θ_disk (halfAff z)) cylStrip116 C_col := by
      intro z hz
      obtain ⟨hw_box, hw_max, _⟩ := hHalf_strip_props z hz
      exact hΘ_in_Ccol (halfAff z) hw_box (by linarith)
    have hCont_Θhalf : ContinuousOn (fun z => Θ_disk (halfAff z)) cylStrip116 :=
      hPL_Θ.1.1.comp halfAff.continuous_of_finiteDimensional.continuousOn hMaps_half_box
    have hCont_ι : ContinuousOn ι_strip cylStrip116 :=
      hPL_βtube.1.1.comp hCont_Θhalf hMaps_Θhalf_Ccol
    have hMaps_ι : Set.MapsTo ι_strip cylStrip116 (O_B_core ∩ (M_core \ interior M_core)) := by
      intro z hz
      rw [hStrip_eq]
      refine ⟨z, hz, ?_⟩
      dsimp only [ι_strip]
      rw [hHalf_eq_mk z]
    have hRimPt_mem : ∀ t : ℝ,
        BraidClosure.mkR3 (sqPerimParam 1 (8 * t)).1 (sqPerimParam 1 (8 * t)).2 0 ∈ cubeRim := by
      intro t
      let pt : R3 := BraidClosure.mkR3 (sqPerimParam 1 (8 * t)).1 (sqPerimParam 1 (8 * t)).2 0
      have hmax : max (|pt 0|) (|pt 1|) = 1 := hSqPerim1 (8 * t)
      refine ⟨?_, hmax⟩
      intro i
      fin_cases i
      · change |pt 0| ≤ 1; exact le_trans (le_max_left _ _) (le_of_eq hmax)
      · change |pt 1| ≤ 1; exact le_trans (le_max_right _ _) (le_of_eq hmax)
      · change |(0 : ℝ)| ≤ 1; norm_num
    have hLoop_eq : ∀ t : ℝ, ι_strip (cubeRimLoop α_rim t) = cubeRimLoop E_Δ t := by
      intro t
      exact hRim_recover _ (hSub_rim_shell (hRimPt_mem t))
    apply hEss_E
    refine ⟨fun p => ι_strip (H_cyl p),
      hCont_ι.comp hCont_Hcyl (fun p hp => hMaps_Hcyl p.1 hp.1 p.2 hp.2),
      fun s hs t ht => hMaps_ι (hMaps_Hcyl s hs t ht),
      ?_, fun s hs => congrArg ι_strip (hLoop_Hcyl s hs)⟩
    intro t ht
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [congrArg ι_strip (hEnd_Hcyl t ht).1, hLoop_eq t]
    · dsimp only
      rw [congrArg ι_strip (hEnd_Hcyl t ht).2, hLoop_eq 0]

  obtain ⟨ε₀, ε₂, Ψ_frame, Ψ_frame_inv,
      hε₀, hε₂, hPL_Ψframe, hPA_Ψframe532,
      hΨ_outer, hΨ_topbot, hΨ_iff_half, hΨ_iff_one, hΨ_waist⟩ :=
    cylinder_essential_band_pl_concordance hPAOpen η_rim α_rim
      hη_rim hPA_αrim hInj_αrim hMaps_αrim hEss_αrim

  
  let scaleInAff : R3 →ᵃ[ℝ] R3 := (mkDiagLin (ε₀ * 2) 2 (ε₂ * (32 / 5))).toAffineMap
  let X_out : Set R3 := cubeFrame316 ∩ cubeBox532
  let X_in : Set R3 := {w : R3 | w ∈ cubeBox532 ∧ max (|w 0|) (|w 1|) ≤ 1 / 2}
  let H_wide : R3 → R3 := fun w =>
    if 1 / 2 ≤ max (|w 0|) (|w 1|) then β_tube (Θ_disk (Ψ_frame w))
    else E_Δ (scaleInAff w)
  let G_disk : R3 → R3 := fun u => H_wide (Θ_disk_inv u)

  have hAbs_ε₀ : |ε₀| = 1 := by rcases hε₀ with rfl | rfl <;> norm_num
  have hAbs_ε₂ : |ε₂| = 1 := by rcases hε₂ with rfl | rfl <;> norm_num

  have hScaleIn_max : ∀ w : R3,
      max (|(scaleInAff w) 0|) (|(scaleInAff w) 1|) = 2 * max (|w 0|) (|w 1|) := by
    intro w
    have h0 : |(scaleInAff w) 0| = 2 * |w 0| := by
      change |ε₀ * 2 * w 0| = 2 * |w 0|
      rw [mul_assoc, abs_mul, hAbs_ε₀, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |(scaleInAff w) 1| = 2 * |w 1| := by
      change |2 * w 1| = 2 * |w 1|
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h0, h1, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]

  have hScaleIn_z : ∀ w : R3, |(scaleInAff w) 2| = (32 / 5) * |w 2| := by
    intro w
    change |ε₂ * (32 / 5) * w 2| = (32 / 5) * |w 2|
    rw [mul_assoc, abs_mul, hAbs_ε₂, one_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 32 / 5)]

  have hMaps_scaleIn : Set.MapsTo scaleInAff X_in (closedCube3 1) := by
    intro w hw i
    have hmax : max (|(scaleInAff w) 0|) (|(scaleInAff w) 1|) ≤ 1 := by
      rw [hScaleIn_max w]
      linarith [hw.2]
    have hz : |(scaleInAff w) 2| ≤ 1 := by
      rw [hScaleIn_z w]
      linarith [hw.1.2]
    fin_cases i
    · exact le_trans (le_max_left _ _) hmax
    · exact le_trans (le_max_right _ _) hmax
    · exact hz

  have hClosed_Xout : IsClosed X_out := hClosed_frame316.inter hClosed_box532
  have hComp_Xout : IsCompact X_out :=
    IsCompact.of_isClosed_subset hComp_box532 hClosed_Xout Set.inter_subset_right
  have hClosed_Xin : IsClosed X_in :=
    hClosed_box532.inter (isClosed_le hCont_maxXY continuous_const)
  have hComp_Xin : IsCompact X_in :=
    IsCompact.of_isClosed_subset hComp_box532 hClosed_Xin (fun _ hw => hw.1)

  have hUnion_box532 : X_out ∪ X_in = cubeBox532 := by
    ext w
    constructor
    · rintro (hw | hw)
      · exact hw.2
      · exact hw.1
    · intro hw
      rcases le_total (1 / 2) (max (|w 0|) (|w 1|)) with hge | hle
      · exact Or.inl ⟨⟨hge, hw.1, by linarith [hw.2]⟩, hw⟩
      · exact Or.inr ⟨hw, hle⟩

  have hDisj_intX : Disjoint (interior X_out) (interior X_in) := by
    rw [Set.disjoint_left]
    intro w hw_out hw_in
    have hw_o : w ∈ X_out := interior_subset hw_out
    have hw_i : w ∈ X_in := interior_subset hw_in
    have hw_eq : max (|w 0|) (|w 1|) = 1 / 2 := le_antisymm hw_i.2 hw_o.1.1
    let g : ℝ → R3 := fun t => BraidClosure.mkR3 (t * w 0) (t * w 1) (w 2)
    have hg1 : g 1 = w := by
      apply hR3_ext
      · change (1 : ℝ) * w 0 = w 0; ring
      · change (1 : ℝ) * w 1 = w 1; ring
      · rfl
    have hCont_g : Continuous g := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [g, BraidClosure.mkR3]
      · exact continuous_id.mul continuous_const
      · exact continuous_id.mul continuous_const
      · exact continuous_const
    have hNhds : g ⁻¹' (interior X_in) ∈ nhds (1 : ℝ) :=
      hCont_g.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hg1.symm ▸ hw_in))
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNhds
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hInBall : (1 : ℝ) + δ ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, show (1 : ℝ) + δ - 1 = δ by ring, abs_of_pos hδ]
      dsimp [δ]
      linarith
    have hMem_in : g (1 + δ) ∈ X_in := interior_subset (hBall hInBall)
    have hPos1δ : 0 < 1 + δ := by linarith
    have hMax_gt : max (|(g (1 + δ)) 0|) (|(g (1 + δ)) 1|) = (1 + δ) * (1 / 2) := by
      change max (|(1 + δ) * w 0|) (|(1 + δ) * w 1|) = (1 + δ) * (1 / 2)
      rw [abs_mul, abs_mul, abs_of_pos hPos1δ,
        ← mul_max_of_nonneg _ _ (le_of_lt hPos1δ), hw_eq]
    linarith [hMem_in.2, hMax_gt]

  have hEq_H_out : Set.EqOn H_wide (fun w => β_tube (Θ_disk (Ψ_frame w))) X_out := by
    intro w hw
    dsimp only [H_wide]
    exact if_pos hw.1.1

  have hEq_H_in : Set.EqOn H_wide (fun w => E_Δ (scaleInAff w)) X_in := by
    intro w hw
    by_cases hge : 1 / 2 ≤ max (|w 0|) (|w 1|)
    · have hw_eq : max (|w 0|) (|w 1|) = 1 / 2 := le_antisymm hw.2 hge
      have hw_frame : w ∈ cubeFrame316 := ⟨hge, hw.1.1, by linarith [hw.1.2]⟩
      have hx_cube : scaleInAff w ∈ closedCube3 1 := hMaps_scaleIn hw
      have hx_rim : scaleInAff w ∈ cubeRim := by
        refine ⟨hx_cube, ?_⟩
        rw [hScaleIn_max w, hw_eq]
        ring
      have hWaist := hΨ_waist w hw_frame hw_eq hw.1.2
      have hScale_eq :
          BraidClosure.mkR3 (ε₀ * 2 * w 0) (2 * w 1) (ε₂ * (32 / 5) * w 2) = scaleInAff w := rfl
      rw [hScale_eq, hHalf_eq_mk] at hWaist
      dsimp only [H_wide]
      rw [if_pos hge, hWaist]
      exact hRim_recover (scaleInAff w) (hSub_rim_shell hx_rim)
    · dsimp only [H_wide]
      exact if_neg hge

  have hMaps_Ψ_box : Set.MapsTo Ψ_frame X_out cubeBox316 := by
    intro w hw
    have hw' : Ψ_frame w ∈ cubeFrame316 := hPL_Ψframe.2.2.1 hw.1
    exact ⟨hw'.2.1, hw'.2.2⟩
  have hMaps_ΘΨ_Ccol : Set.MapsTo (fun w => Θ_disk (Ψ_frame w)) X_out C_col := by
    intro w hw
    have hw' : Ψ_frame w ∈ cubeFrame316 := hPL_Ψframe.2.2.1 hw.1
    exact hΘ_in_Ccol (Ψ_frame w) ⟨hw'.2.1, hw'.2.2⟩ (by linarith [hw'.1])

  have hPA_ΘΨ : IsPiecewiseAffineMapOn X_out (fun w => Θ_disk (Ψ_frame w)) :=
    hPAOpen.2.1 X_out cubeBox316 Ψ_frame Θ_disk
      hComp_Xout hComp_box316 hMaps_Ψ_box hPA_Ψframe532 hPL_Θ.1
  have hPA_H_out : IsPiecewiseAffineMapOn X_out (fun w => β_tube (Θ_disk (Ψ_frame w))) :=
    hPAOpen.2.1 X_out C_col (fun w => Θ_disk (Ψ_frame w)) β_tube
      hComp_Xout hComp_Ccol hMaps_ΘΨ_Ccol hPA_ΘΨ hPL_βtube.1

  have hPA_scaleIn : IsPiecewiseAffineMapOn X_in scaleInAff :=
    hSingleAffPA scaleInAff hPart_in532
  have hPA_H_in : IsPiecewiseAffineMapOn X_in (fun w => E_Δ (scaleInAff w)) :=
    hPAOpen.2.1 X_in (closedCube3 1) scaleInAff E_Δ
      hComp_Xin hComp_cube1 hMaps_scaleIn hPA_scaleIn hPA_E

  have hPA_Hwide : IsPiecewiseAffineMapOn cubeBox532 H_wide := by
    rw [← hUnion_box532]
    exact hPastePA hClosed_Xout hClosed_Xin hDisj_intX hPA_H_out hPA_H_in hEq_H_out hEq_H_in

  have hMaps_Θinv_532 : Set.MapsTo Θ_disk_inv shellPieceDiskWide cubeBox532 := by
    intro u hu
    have hu316 : u ∈ shellPieceDiskWide316 := hSub_wide_316 hu
    have hw_box : Θ_disk_inv u ∈ cubeBox316 := hPL_Θ.2.2.2.1 hu316
    have hΘw : Θ_disk (Θ_disk_inv u) = u := hPL_Θ.2.2.2.2.2 u hu316
    have hw2 : (Θ_disk_inv u) 2 = max (|u 0|) (|u 1|) - 2 := by
      have h := hΘ_rad (Θ_disk_inv u) hw_box
      rw [hΘw] at h
      exact h.symm
    exact ⟨hw_box.1, by rw [hw2]; exact hu.2.1⟩

  have hPA_Gwide : IsPiecewiseAffineMapOn shellPieceDiskWide G_disk :=
    hPAOpen.2.1 shellPieceDiskWide cubeBox532 Θ_disk_inv H_wide
      hComp_diskWide hComp_box532 hMaps_Θinv_532 hPA_Θinv_wide hPA_Hwide

  have hH_gt_not_Mcore : ∀ w ∈ cubeBox532, 1 / 2 < max (|w 0|) (|w 1|) →
      H_wide w ∉ M_core := by
    intro w hw hgt hInM
    have hw_frame : w ∈ cubeFrame316 := ⟨le_of_lt hgt, hw.1, by linarith [hw.2]⟩
    have hw' : Ψ_frame w ∈ cubeFrame316 := hPL_Ψframe.2.2.1 hw_frame
    dsimp only [H_wide] at hInM
    rw [if_pos (le_of_lt hgt)] at hInM
    have hEqHalf : max (|(Ψ_frame w) 0|) (|(Ψ_frame w) 1|) = 1 / 2 :=
      (hFrame_in_Mcore (Ψ_frame w) hw').mp hInM
    have hw_half : max (|w 0|) (|w 1|) = 1 / 2 := (hΨ_iff_half w hw_frame).mp hEqHalf
    linarith

  have hH_le_in_Mcore : ∀ w ∈ X_in, H_wide w ∈ M_core := by
    intro w hw
    rw [hEq_H_in hw]
    exact hImg_E (Set.mem_image_of_mem E_Δ (hMaps_scaleIn hw))

  have hInj_scaleIn : Function.Injective scaleInAff := by
    intro w₁ w₂ hEq
    have h0 : ε₀ * 2 * w₁ 0 = ε₀ * 2 * w₂ 0 := congrArg (fun x : R3 => x 0) hEq
    have h1 : 2 * w₁ 1 = 2 * w₂ 1 := congrArg (fun x : R3 => x 1) hEq
    have h2 : ε₂ * (32 / 5) * w₁ 2 = ε₂ * (32 / 5) * w₂ 2 := congrArg (fun x : R3 => x 2) hEq
    have hε₀_ne : ε₀ * 2 ≠ 0 := by rcases hε₀ with rfl | rfl <;> norm_num
    have hε₂_ne : ε₂ * (32 / 5) ≠ 0 := by rcases hε₂ with rfl | rfl <;> norm_num
    exact hR3_ext (mul_left_cancel₀ hε₀_ne h0)
      (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h1)
      (mul_left_cancel₀ hε₂_ne h2)

  have hInj_Hwide : Set.InjOn H_wide cubeBox532 := by
    intro w₁ hw₁ w₂ hw₂ hEq
    by_cases h1 : max (|w₁ 0|) (|w₁ 1|) ≤ 1 / 2 <;>
      by_cases h2 : max (|w₂ 0|) (|w₂ 1|) ≤ 1 / 2
    · rw [hEq_H_in ⟨hw₁, h1⟩, hEq_H_in ⟨hw₂, h2⟩] at hEq
      exact hInj_scaleIn (hInj_E (hMaps_scaleIn ⟨hw₁, h1⟩) (hMaps_scaleIn ⟨hw₂, h2⟩) hEq)
    · exfalso
      exact hH_gt_not_Mcore w₂ hw₂ (not_le.mp h2) (hEq ▸ hH_le_in_Mcore w₁ ⟨hw₁, h1⟩)
    · exfalso
      exact hH_gt_not_Mcore w₁ hw₁ (not_le.mp h1) (hEq.symm ▸ hH_le_in_Mcore w₂ ⟨hw₂, h2⟩)
    · have hw₁_out : w₁ ∈ X_out := ⟨⟨le_of_lt (not_le.mp h1), hw₁.1, by linarith [hw₁.2]⟩, hw₁⟩
      have hw₂_out : w₂ ∈ X_out := ⟨⟨le_of_lt (not_le.mp h2), hw₂.1, by linarith [hw₂.2]⟩, hw₂⟩
      rw [hEq_H_out hw₁_out, hEq_H_out hw₂_out] at hEq
      dsimp only at hEq
      have hΘ_eq : Θ_disk (Ψ_frame w₁) = Θ_disk (Ψ_frame w₂) := by
        calc Θ_disk (Ψ_frame w₁)
            = β_tube_inv (β_tube (Θ_disk (Ψ_frame w₁))) :=
                (hPL_βtube.2.2.2.2.1 _ (hMaps_ΘΨ_Ccol hw₁_out)).symm
          _ = β_tube_inv (β_tube (Θ_disk (Ψ_frame w₂))) := by rw [hEq]
          _ = Θ_disk (Ψ_frame w₂) :=
                hPL_βtube.2.2.2.2.1 _ (hMaps_ΘΨ_Ccol hw₂_out)
      have hΨ_eq : Ψ_frame w₁ = Ψ_frame w₂ := by
        calc Ψ_frame w₁
            = Θ_disk_inv (Θ_disk (Ψ_frame w₁)) :=
                (hPL_Θ.2.2.2.2.1 _ (hMaps_Ψ_box hw₁_out)).symm
          _ = Θ_disk_inv (Θ_disk (Ψ_frame w₂)) := by rw [hΘ_eq]
          _ = Ψ_frame w₂ :=
                hPL_Θ.2.2.2.2.1 _ (hMaps_Ψ_box hw₂_out)
      calc w₁
          = Ψ_frame_inv (Ψ_frame w₁) := (hPL_Ψframe.2.2.2.2.1 w₁ hw₁_out.1).symm
        _ = Ψ_frame_inv (Ψ_frame w₂) := by rw [hΨ_eq]
        _ = w₂ := hPL_Ψframe.2.2.2.2.1 w₂ hw₂_out.1

  have hInj_Gwide : Set.InjOn G_disk shellPieceDiskWide := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hw_eq : Θ_disk_inv u₁ = Θ_disk_inv u₂ :=
      hInj_Hwide (hMaps_Θinv_532 hu₁) (hMaps_Θinv_532 hu₂) hEq
    calc u₁
        = Θ_disk (Θ_disk_inv u₁) := (hPL_Θ.2.2.2.2.2 u₁ (hSub_wide_316 hu₁)).symm
      _ = Θ_disk (Θ_disk_inv u₂) := by rw [hw_eq]
      _ = u₂ := hPL_Θ.2.2.2.2.2 u₂ (hSub_wide_316 hu₂)

  have hImg_Gwide : G_disk '' shellPieceDiskWide ⊆ W_tube := by
    rintro _ ⟨u, hu, rfl⟩
    have hw : Θ_disk_inv u ∈ cubeBox532 := hMaps_Θinv_532 hu
    rcases (hUnion_box532.symm ▸ hw) with hw_out | hw_in
    · change H_wide (Θ_disk_inv u) ∈ W_tube
      rw [hEq_H_out hw_out]
      exact hImg_βtube (Set.mem_image_of_mem β_tube (hMaps_ΘΨ_Ccol hw_out))
    · exact hSub_Mcore_tube (hH_le_in_Mcore (Θ_disk_inv u) hw_in)

  have hGwide_eq_β : ∀ u ∈ shellPieceDiskWide,
      u ∈ (plTorusBdry (1 / 2) ∪ plTorusBdry (1 / 4)) ∪ shellPieceAnn →
      G_disk u = β_tube u := by
    intro u hu hbdry
    have hu316 : u ∈ shellPieceDiskWide316 := hSub_wide_316 hu
    have hw532 : Θ_disk_inv u ∈ cubeBox532 := hMaps_Θinv_532 hu
    have hmax1 : max (|(Θ_disk_inv u) 0|) (|(Θ_disk_inv u) 1|) = 1 :=
      (hΘinv_max1 u hu316).mpr hbdry
    have hw_frame : Θ_disk_inv u ∈ cubeFrame316 :=
      ⟨by linarith, le_of_eq hmax1, by linarith [hw532.2]⟩
    dsimp only [G_disk, H_wide]
    rw [if_pos (by linarith : (1 / 2 : ℝ) ≤ max (|(Θ_disk_inv u) 0|) (|(Θ_disk_inv u) 1|)),
      hΨ_outer (Θ_disk_inv u) hw_frame hmax1,
      hPL_Θ.2.2.2.2.2 u hu316]

  have hBdry_Gwide_out : ∀ u ∈ shellPieceDiskWide ∩ plTorusBdry (1 / 2),
      G_disk u = b_out u := by
    intro u hu
    rw [hGwide_eq_β u hu.1 (Or.inl (Or.inl hu.2))]
    exact hβ_eq_out u ⟨hSub_wide_316 hu.1, hu.2⟩

  have hBdry_Gwide_in : ∀ v ∈ shellPieceDiskWide ∩ plTorusBdry (1 / 4),
      G_disk v = b_in v := by
    intro v hv
    rw [hGwide_eq_β v hv.1 (Or.inl (Or.inr hv.2))]
    exact hβ_eq_in v ⟨hSub_wide_316 hv.1, hv.2⟩

  have hBdry_Gwide_ann : ∀ u ∈ shellPieceAnn ∩ shellPieceDiskWide,
      G_disk u = G_ann u := by
    intro u hu
    rw [hGwide_eq_β u hu.2 (Or.inr hu.1)]
    exact hβ_eq_ann u ⟨hu.1, hSub_wide_316 hu.2⟩

  have hProp_Gwide_out : ∀ u ∈ shellPieceDiskWide,
      G_disk u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2) := by
    intro u hu
    constructor
    · intro hy
      have hu316 : u ∈ shellPieceDiskWide316 := hSub_wide_316 hu
      let w : R3 := Θ_disk_inv u
      have hw532 : w ∈ cubeBox532 := hMaps_Θinv_532 hu
      have hnot_in : ¬ (max (|w 0|) (|w 1|) ≤ 1 / 2) := fun hle =>
        (hAvoid_Mcore (H_wide w) (hH_le_in_Mcore w ⟨hw532, hle⟩)).1 hy
      have hw_out : w ∈ X_out :=
        ⟨⟨le_of_lt (not_le.mp hnot_in), hw532.1, by linarith [hw532.2]⟩, hw532⟩
      change H_wide w ∈ V_out \ O_in at hy
      rw [hEq_H_out hw_out] at hy
      have hw' : Ψ_frame w ∈ cubeFrame316 := hPL_Ψframe.2.2.1 hw_out.1
      have hΘΨ_bdry : Θ_disk (Ψ_frame w) ∈ plTorusBdry (1 / 2) :=
        (hProp_frame_out (Ψ_frame w) hw').mp hy
      have hΘΨ_316 : Θ_disk (Ψ_frame w) ∈ shellPieceDiskWide316 :=
        hPL_Θ.2.2.1 ⟨hw'.2.1, hw'.2.2⟩
      have hΨ_max1 : max (|(Ψ_frame w) 0|) (|(Ψ_frame w) 1|) = 1 := by
        have h := (hΘinv_max1 (Θ_disk (Ψ_frame w)) hΘΨ_316).mpr (Or.inl (Or.inl hΘΨ_bdry))
        rwa [hPL_Θ.2.2.2.2.1 (Ψ_frame w) ⟨hw'.2.1, hw'.2.2⟩] at h
      have hw_max1 : max (|w 0|) (|w 1|) = 1 := (hΨ_iff_one w hw_out.1).mp hΨ_max1
      rw [hΨ_outer w hw_out.1 hw_max1, hPL_Θ.2.2.2.2.2 u hu316] at hΘΨ_bdry
      exact hΘΨ_bdry
    · intro hbdry
      rw [hBdry_Gwide_out u ⟨hu, hbdry⟩, hBdry_out]
      exact Set.mem_image_of_mem b_out hbdry

  have hProp_Gwide_in : ∀ u ∈ shellPieceDiskWide,
      G_disk u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4) := by
    intro u hu
    constructor
    · intro hy
      have hu316 : u ∈ shellPieceDiskWide316 := hSub_wide_316 hu
      let w : R3 := Θ_disk_inv u
      have hw532 : w ∈ cubeBox532 := hMaps_Θinv_532 hu
      have hnot_in : ¬ (max (|w 0|) (|w 1|) ≤ 1 / 2) := fun hle =>
        (hAvoid_Mcore (H_wide w) (hH_le_in_Mcore w ⟨hw532, hle⟩)).2.1 hy
      have hw_out : w ∈ X_out :=
        ⟨⟨le_of_lt (not_le.mp hnot_in), hw532.1, by linarith [hw532.2]⟩, hw532⟩
      change H_wide w ∈ N_in \ O_sub at hy
      rw [hEq_H_out hw_out] at hy
      have hw' : Ψ_frame w ∈ cubeFrame316 := hPL_Ψframe.2.2.1 hw_out.1
      have hΘΨ_bdry : Θ_disk (Ψ_frame w) ∈ plTorusBdry (1 / 4) :=
        (hProp_frame_in (Ψ_frame w) hw').mp hy
      have hΘΨ_316 : Θ_disk (Ψ_frame w) ∈ shellPieceDiskWide316 :=
        hPL_Θ.2.2.1 ⟨hw'.2.1, hw'.2.2⟩
      have hΨ_max1 : max (|(Ψ_frame w) 0|) (|(Ψ_frame w) 1|) = 1 := by
        have h := (hΘinv_max1 (Θ_disk (Ψ_frame w)) hΘΨ_316).mpr (Or.inl (Or.inr hΘΨ_bdry))
        rwa [hPL_Θ.2.2.2.2.1 (Ψ_frame w) ⟨hw'.2.1, hw'.2.2⟩] at h
      have hw_max1 : max (|w 0|) (|w 1|) = 1 := (hΨ_iff_one w hw_out.1).mp hΨ_max1
      rw [hΨ_outer w hw_out.1 hw_max1, hPL_Θ.2.2.2.2.2 u hu316] at hΘΨ_bdry
      exact hΘΨ_bdry
    · intro hbdry
      rw [hBdry_Gwide_in u ⟨hu, hbdry⟩, hBdry_in]
      exact Set.mem_image_of_mem b_in hbdry

  have hProp_Gwide_lat : ∀ u ∈ shellPieceDiskWide,
      G_disk u ∈ G_ann '' (shellPieceAnn ∩ shellPieceTube) →
      u ∈ shellPieceAnn ∩ shellPieceDiskWide := by
    intro u hu hy
    have hu316 : u ∈ shellPieceDiskWide316 := hSub_wide_316 hu
    let w : R3 := Θ_disk_inv u
    have hw532 : w ∈ cubeBox532 := hMaps_Θinv_532 hu
    have hnot_in : ¬ (max (|w 0|) (|w 1|) ≤ 1 / 2) := fun hle =>
      (hAvoid_Mcore (H_wide w) (hH_le_in_Mcore w ⟨hw532, hle⟩)).2.2 hy
    have hw_out : w ∈ X_out :=
      ⟨⟨le_of_lt (not_le.mp hnot_in), hw532.1, by linarith [hw532.2]⟩, hw532⟩
    change H_wide w ∈ G_ann '' (shellPieceAnn ∩ shellPieceTube) at hy
    rw [hEq_H_out hw_out] at hy
    have hw' : Ψ_frame w ∈ cubeFrame316 := hPL_Ψframe.2.2.1 hw_out.1
    have hΘΨ_ann : Θ_disk (Ψ_frame w) ∈ shellPieceAnn :=
      (hProp_frame_ann (Ψ_frame w) hw').mp hy
    have hΘΨ_316 : Θ_disk (Ψ_frame w) ∈ shellPieceDiskWide316 :=
      hPL_Θ.2.2.1 ⟨hw'.2.1, hw'.2.2⟩
    have hΨ_max1 : max (|(Ψ_frame w) 0|) (|(Ψ_frame w) 1|) = 1 := by
      have h := (hΘinv_max1 (Θ_disk (Ψ_frame w)) hΘΨ_316).mpr (Or.inr hΘΨ_ann)
      rwa [hPL_Θ.2.2.2.2.1 (Ψ_frame w) ⟨hw'.2.1, hw'.2.2⟩] at h
    have hw_max1 : max (|w 0|) (|w 1|) = 1 := (hΨ_iff_one w hw_out.1).mp hΨ_max1
    rw [hΨ_outer w hw_out.1 hw_max1, hPL_Θ.2.2.2.2.2 u hu316] at hΘΨ_ann
    exact ⟨hΘΨ_ann, hu⟩

  have hSub_disk_wide : shellPieceDisk ⊆ shellPieceDiskWide :=
    fun _ hu => ⟨hu.1, by linarith [hu.2.1], hu.2.2⟩

  obtain ⟨hPA_Gdisk, cells_ball, hComp_ball, hPart_ball, hFr_ball⟩ :=
    hFinishBall G_disk hPA_Gwide hInj_Gwide hImg_Gwide
      hProp_Gwide_out hProp_Gwide_in hProp_Gwide_lat
      hBdry_Gwide_out hBdry_Gwide_in hBdry_Gwide_ann

  exact ⟨G_disk, cells_ball,
    hPA_Gdisk,
    hInj_Gwide.mono hSub_disk_wide,
    Set.Subset.trans (Set.image_mono hSub_disk_wide) hImg_Gwide,
    fun u hu => hProp_Gwide_out u (hSub_disk_wide hu),
    fun u hu => hProp_Gwide_in u (hSub_disk_wide hu),
    fun u hu hy => ⟨(hProp_Gwide_lat u (hSub_disk_wide hu) hy).1, hu⟩,
    fun u hu => hBdry_Gwide_out u ⟨hSub_disk_wide hu.1, hu.2⟩,
    fun v hv => hBdry_Gwide_in v ⟨hSub_disk_wide hv.1, hv.2⟩,
    fun u hu => hBdry_Gwide_ann u ⟨hu.1, hSub_disk_wide hu.2⟩,
    hComp_ball,
    hPart_ball,
    hFr_ball⟩


theorem waldhausen_two_cut_annulus_and_disk_slabs (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (b_out b_in Φ_PA : R3 → R3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hNoBallSep : ∀ B : Set R3, ContractibleSpace B → B ⊆ V_out → ¬ (N_in ⊆ B))
    (hPA_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hInj_out : Set.InjOn b_out (plTorusShell (1 / 2) (3 / 4)))
    (hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2))
    (hDisj_out : Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))))
    (hPA_in : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b_in)
    (hInj_in : Set.InjOn b_in (plSolidTorus (1 / 4)))
    (hImg_in : b_in '' plSolidTorus (1 / 4) = N_in)
    (hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4))
    (hPA_Φ : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_PA)
    (hMaps_Φ : Set.MapsTo Φ_PA (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hProp_out_Φ : ∀ y ∈ V_out \ O_sub, Φ_PA y ∈ plTorusBdry (1 / 2) ↔ y ∈ V_out \ O_in)
    (hProp_in_Φ : ∀ y ∈ V_out \ O_sub, Φ_PA y ∈ plTorusBdry (1 / 4) ↔ y ∈ N_in \ O_sub)
    (hInv_out_Φ : ∀ u ∈ plTorusBdry (1 / 2), Φ_PA (b_out u) = u)
    (hInv_in_Φ : ∀ v ∈ plTorusBdry (1 / 4), Φ_PA (b_in v) = v)
    (hPreconn_W : IsPreconnected (V_out \ O_sub))
    (hLoopReflect : ∀ γ : ℝ → R3,
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (V_out \ O_sub) →
      IsNullhomotopicLoopIn (plTorusShell (1 / 4) (1 / 2)) (Φ_PA ∘ γ) →
      IsNullhomotopicLoopIn (V_out \ O_sub) γ) :
    ∃ (G_ann G_disk : R3 → R3) (W_ball : Set R3) (cells_ball : List PolyCell3),
      IsPiecewiseAffineMapOn shellPieceAnn G_ann ∧
      Set.InjOn G_ann shellPieceAnn ∧
      G_ann '' shellPieceAnn ⊆ V_out \ O_sub ∧
      (∀ u ∈ shellPieceAnn, G_ann u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2)) ∧
      (∀ u ∈ shellPieceAnn, G_ann u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4)) ∧
      (∀ u ∈ shellPieceAnn ∩ plTorusBdry (1 / 2), G_ann u = b_out u) ∧
      (∀ v ∈ shellPieceAnn ∩ plTorusBdry (1 / 4), G_ann v = b_in v) ∧
      IsPiecewiseAffineMapOn shellPieceDisk G_disk ∧
      Set.InjOn G_disk shellPieceDisk ∧
      G_disk '' shellPieceDisk ⊆ V_out \ O_sub ∧
      (∀ u ∈ shellPieceDisk, G_disk u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2)) ∧
      (∀ u ∈ shellPieceDisk, G_disk u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4)) ∧
      (∀ u ∈ shellPieceDisk ∩ plTorusBdry (1 / 2), G_disk u = b_out u) ∧
      (∀ v ∈ shellPieceDisk ∩ plTorusBdry (1 / 4), G_disk v = b_in v) ∧
      (∀ u ∈ shellPieceAnn ∩ shellPieceDisk, G_disk u = G_ann u) ∧
      IsCompact W_ball ∧
      IsPolyCellPartition W_ball cells_ball ∧
      (G_ann '' shellPieceAnn) ∪ ((G_disk '' shellPieceDisk) ∪ W_ball) = V_out \ O_sub ∧
      (G_ann '' shellPieceAnn) ∩ (G_disk '' shellPieceDisk) ⊆
        G_ann '' (shellPieceAnn ∩ shellPieceDisk) ∧
      (G_ann '' shellPieceAnn) ∩ W_ball ⊆
        G_ann '' (shellPieceAnn ∩ shellPieceBall) ∧
      (G_disk '' shellPieceDisk) ∩ W_ball ⊆
        G_disk '' (shellPieceDisk ∩ shellPieceBall) ∧
      W_ball \ interior W_ball =
        ((b_out '' (shellPieceBall ∩ plTorusBdry (1 / 2))) ∪
          (b_in '' (shellPieceBall ∩ plTorusBdry (1 / 4)))) ∪
        ((G_ann '' (shellPieceAnn ∩ shellPieceBall)) ∪
          (G_disk '' (shellPieceDisk ∩ shellPieceBall))) :=
by
  classical
  have hOpenTorus_in : b_in '' plOpenSolidTorus (1 / 4) ⊆ O_sub := by
    rintro y ⟨w, hw, rfl⟩
    have hd_lt : plTorusDist w < 1 / 4 := hw
    have hw_sol : w ∈ plSolidTorus (1 / 4) := show plTorusDist w ≤ 1 / 4 from le_of_lt hd_lt
    have hy_Nin : b_in w ∈ N_in := by
      rw [← hImg_in]
      exact Set.mem_image_of_mem _ hw_sol
    by_contra hy_not_sub
    have hy_bdry : b_in w ∈ N_in \ O_sub := ⟨hy_Nin, hy_not_sub⟩
    rw [hBdry_in] at hy_bdry
    rcases hy_bdry with ⟨v, hv, hEq⟩
    have hd_eq : plTorusDist v = 1 / 4 := hv
    have hv_sol : v ∈ plSolidTorus (1 / 4) := show plTorusDist v ≤ 1 / 4 from le_of_eq hd_eq
    have hwv : w = v := hInj_in hw_sol hv_sol hEq.symm
    rw [hwv, hd_eq] at hd_lt
    linarith

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hComp_Torus14 : IsCompact (plSolidTorus (1 / 4)) := by
    have hClosed : IsClosed (plSolidTorus (1 / 4)) :=
      isClosed_le hCont_dist continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 5) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_dist : max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ 1 / 4 := hx
    have h1 : |max (|x 0|) (|x 1|) - 2| ≤ 1 / 4 := le_trans (le_max_left _ _) hx_dist
    have h2 : |x 2| ≤ 1 / 4 := le_trans (le_max_right _ _) hx_dist
    have hm : max (|x 0|) (|x 1|) ≤ 9 / 4 := by linarith [(abs_le.mp h1).2]
    have hx0 : |x 0| ≤ 9 / 4 := le_trans (le_max_left _ _) hm
    have hx1 : |x 1| ≤ 9 / 4 := le_trans (le_max_right _ _) hm
    have hsq0 : |x 0| ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]
  have hClosed_Nin : IsClosed N_in := by
    rw [← hImg_in]
    exact (hComp_Torus14.image_of_continuousOn hPA_in.1).isClosed

  have hClos_Osub : closure O_sub = N_in := by
    refine Set.Subset.antisymm (closure_minimal hSub_Osub hClosed_Nin) ?_
    intro y hy
    rw [← hImg_in] at hy
    rcases hy with ⟨v, hv, rfl⟩
    have hv_le : plTorusDist v ≤ 1 / 4 := hv
    rcases lt_or_eq_of_le hv_le with hlt | heq
    · exact subset_closure
        (hOpenTorus_in (Set.mem_image_of_mem _ (show v ∈ plOpenSolidTorus (1 / 4) from hlt)))
    · rw [mem_closure_iff]
      intro U hOpen_U hbv_U
      let M : ℝ := max (|v 0|) (|v 1|)
      have h1 : |M - 2| ≤ 1 / 4 := by
        have hd : max (|M - 2|) (|v 2|) = 1 / 4 := heq
        linarith [le_max_left (|M - 2|) (|v 2|)]
      have hM_lo : 7 / 4 ≤ M := by linarith [(abs_le.mp h1).1]
      have hM_pos : 0 < M := by linarith
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      let g : ℝ → R3 := fun lam =>
        let c : ℝ := (2 + lam * (M - 2)) / M
        BraidClosure.mkR3 (c * v 0) (c * v 1) (lam * v 2)
      have hg1 : g 1 = v := by
        ext i
        have hc1 : (2 + (1 : ℝ) * (M - 2)) / M = 1 := by
          rw [show 2 + (1 : ℝ) * (M - 2) = M by ring, div_self hM_ne]
        fin_cases i
        · change ((2 + (1 : ℝ) * (M - 2)) / M) * v 0 = v 0; rw [hc1, one_mul]
        · change ((2 + (1 : ℝ) * (M - 2)) / M) * v 1 = v 1; rw [hc1, one_mul]
        · change (1 : ℝ) * v 2 = v 2; rw [one_mul]
      have hg_cont : Continuous g := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp [g, BraidClosure.mkR3]
        · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
            continuous_const)
        · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
            continuous_const)
        · exact continuous_id.mul continuous_const
      have hg_dist : ∀ lam ∈ Set.Icc (1 / 2 : ℝ) 1,
          plTorusDist (g lam) = lam * (1 / 4) := by
        intro lam hlam
        rcases hlam with ⟨hlam_lo, hlam_hi⟩
        have hlam_nonneg : 0 ≤ lam := by linarith
        have hnum_pos : 0 < 2 + lam * (M - 2) := by
          have hM2_lo : -(1 / 4 : ℝ) ≤ M - 2 := by linarith [(abs_le.mp h1).1]
          nlinarith
        have hc_pos : 0 < (2 + lam * (M - 2)) / M := div_pos hnum_pos hM_pos
        have hc_nonneg : 0 ≤ (2 + lam * (M - 2)) / M := le_of_lt hc_pos
        let c : ℝ := (2 + lam * (M - 2)) / M
        have hr0 : (g lam) 0 = c * v 0 := rfl
        have hr1 : (g lam) 1 = c * v 1 := rfl
        have hr2 : (g lam) 2 = lam * v 2 := rfl
        have hmax_c : max (|c * v 0|) (|c * v 1|) = 2 + lam * (M - 2) := by
          rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nonneg]
          dsimp only [c, M]
          exact div_mul_cancel₀ _ hM_ne
        dsimp only [plTorusDist]
        rw [hr0, hr1, hr2, hmax_c]
        rw [show 2 + lam * (M - 2) - 2 = lam * (M - 2) by ring,
          abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
          ← mul_max_of_nonneg _ _ hlam_nonneg]
        have hv_eq' : max (|M - 2|) (|v 2|) = 1 / 4 := heq
        rw [hv_eq']
      have hg_maps : Set.MapsTo g (Set.Icc (1 / 2 : ℝ) 1) (plSolidTorus (1 / 4)) := by
        intro lam hlam
        change plTorusDist (g lam) ≤ 1 / 4
        rw [hg_dist lam hlam]
        linarith [hlam.2]
      have hCont_bg : ContinuousOn (fun lam : ℝ => b_in (g lam)) (Set.Icc (1 / 2 : ℝ) 1) :=
        hPA_in.1.comp hg_cont.continuousOn hg_maps
      obtain ⟨ε, hε, hBall_U⟩ := Metric.isOpen_iff.mp hOpen_U (b_in v) hbv_U
      obtain ⟨δ, hδ, hCont_δ⟩ :=
        Metric.continuousOn_iff.mp hCont_bg 1 ⟨by norm_num, le_rfl⟩ ε hε
      let step : ℝ := min (δ / 2) (1 / 4)
      have hstep_pos : 0 < step := lt_min (by linarith) (by norm_num)
      have hstep_le1 : step ≤ δ / 2 := min_le_left _ _
      have hstep_le2 : step ≤ 1 / 4 := min_le_right _ _
      let lam₀ : ℝ := 1 - step
      have hlam₀_mem : lam₀ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by dsimp [lam₀]; linarith, by dsimp [lam₀]; linarith⟩
      have hdist_lam₀ : dist lam₀ 1 < δ := by
        rw [Real.dist_eq, show lam₀ - 1 = -step by dsimp [lam₀]; ring, abs_neg, abs_of_pos hstep_pos]
        linarith
      have hInBall : b_in (g lam₀) ∈ Metric.ball (b_in v) ε := by
        rw [← hg1]
        exact hCont_δ lam₀ hlam₀_mem hdist_lam₀
      have hInSub : b_in (g lam₀) ∈ O_sub := by
        apply hOpenTorus_in
        refine Set.mem_image_of_mem _ ?_
        change plTorusDist (g lam₀) < 1 / 4
        rw [hg_dist lam₀ hlam₀_mem]
        dsimp only [lam₀]
        linarith
      exact ⟨b_in (g lam₀), hBall_U hInBall, hInSub⟩

  have hInt_W : interior (V_out \ O_sub) = O_in \ N_in := by
    ext y
    constructor
    · intro hy
      have hy_Oin : y ∈ O_in := hInt_V ▸ interior_mono Set.sdiff_subset hy
      refine ⟨hy_Oin, fun hy_Nin => ?_⟩
      rw [← hClos_Osub] at hy_Nin
      obtain ⟨z, hz_int, hz_sub⟩ :=
        mem_closure_iff.mp hy_Nin (interior (V_out \ O_sub)) isOpen_interior hy
      exact (interior_subset hz_int).2 hz_sub
    · intro hy
      exact mem_interior.mpr ⟨O_in \ N_in,
        fun z hz => ⟨hSub_Oin hz.1, fun hz_sub => hz.2 (hSub_Osub hz_sub)⟩,
        by rw [Set.sdiff_eq]; exact hOpen_Oin.inter hClosed_Nin.isOpen_compl, hy⟩

  have hFr_W : (V_out \ O_sub) \ interior (V_out \ O_sub) = (V_out \ O_in) ∪ (N_in \ O_sub) := by
    rw [hInt_W]
    ext y
    simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨⟨hyV, hyNotSub⟩, hNotInt⟩
      by_cases hyOin : y ∈ O_in
      · refine Or.inr ⟨?_, hyNotSub⟩
        by_contra hNotNin
        exact hNotInt ⟨hyOin, hNotNin⟩
      · exact Or.inl ⟨hyV, hyOin⟩
    · rintro (⟨hyV, hyNotOin⟩ | ⟨hyNin, hyNotSub⟩)
      · exact ⟨⟨hyV, fun hySub => hyNotOin (hSub_Nin (hSub_Osub hySub))⟩, fun h => hyNotOin h.1⟩
      · exact ⟨⟨hSub_Oin (hSub_Nin hyNin), hyNotSub⟩, fun h => h.2 hyNin⟩

  have hSub_Ann_Wide : shellPieceAnn ⊆ shellPieceAnnWide := by
    intro u hu
    exact ⟨hu.1, hu.2.1, by linarith [hu.2.2]⟩

  have hAnn_not_lt_quarter : ∀ {u : R3}, u ∈ shellPieceAnn → ¬ (|u 1| < 1 / 4) →
      u ∈ shellPieceAnn ∩ shellPieceTube := by
    intro u hu hnot
    exact ⟨hu, hu.1, Or.inr (not_lt.mp hnot)⟩

  have hTube_not_ball : ∀ {u : R3}, u ∈ shellPieceTube → u ∉ shellPieceBall →
      u ∈ shellPieceDisk ∧ |max (|u 0|) (|u 1|) - 2| < 1 / 8 := by
    intro u hu hnot
    have h1 : ¬ (1 / 8 ≤ |max (|u 0|) (|u 1|) - 2|) := fun h => hnot ⟨hu, Or.inl h⟩
    have h2 : ¬ (u 2 ≤ 0) := fun h => hnot ⟨hu, Or.inr h⟩
    have hlt1 : |max (|u 0|) (|u 1|) - 2| < 1 / 8 := not_le.mp h1
    have hlt2 : 0 < u 2 := not_le.mp h2
    exact ⟨⟨hu, le_of_lt hlt1, le_of_lt hlt2⟩, hlt1⟩

  obtain ⟨σ_ori, β_out, β_in, Φ_col, hσ_ori, hMan_W,
      hOri_βout, hInj_βout, hMaps_βout, hEq_βout, hProp_βout, hAvoid_βout,
      hOri_βin, hInj_βin, hMaps_βin, hEq_βin, hProp_βin, hInOin_βin,
      hDisj_β, hPA_Φcol, hMaps_Φcol, hInv_βout, hInv_βin, hMid_Φcol, hLoopReflect_col⟩ :=
    shell_internal_collars_and_orientation_match V_out O_in N_in O_sub cells_W b_out b_in Φ_PA
      hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
      hInt_W hFr_W hPart_W hPreconn_W
      hPA_out hInj_out hBdry_out hDisj_out
      hPA_in hInj_in hImg_in hBdry_in
      hPA_Φ hMaps_Φ hProp_out_Φ hProp_in_Φ hInv_out_Φ hInv_in_Φ hLoopReflect

  have hLoop : StallingsLoopDiskProp := stallings_pl_loop_thickened_disk

  obtain ⟨G_ann, cells_tube,
      hPA_ann, hOri_ann, hInj_ann_wide, hImg_ann_wide,
      hProp_ann_out, hProp_ann_in, hCol_ann_out, hCol_ann_in,
      hComp_tube, hPart_tube, hMan_tube, hInt_tube, hFr_tube⟩ :=
    waldhausen_meridional_annulus_slab_cut hLoop
      V_out O_in N_in O_sub cells_W b_out b_in σ_ori β_out β_in Φ_col
      hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
      hInt_W hFr_W hPart_W hNoBallSep hPreconn_W
      hPA_out hInj_out hBdry_out hDisj_out
      hPA_in hInj_in hImg_in hBdry_in
      hσ_ori hMan_W
      hOri_βout hInj_βout hMaps_βout hEq_βout hProp_βout hAvoid_βout
      hOri_βin hInj_βin hMaps_βin hEq_βin hProp_βin hInOin_βin
      hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol hLoopReflect_col

  obtain ⟨G_disk, cells_ball,
      hPA_disk, hInj_disk, hImg_disk_tube,
      hProp_disk_out, hProp_disk_in, hProp_disk_lat,
      hBdry_disk_out, hBdry_disk_in, hAgree_AD,
      hComp_ball, hPart_ball, hFr_ball⟩ :=
    waldhausen_meridional_disk_slab_cut hLoop
      V_out O_in N_in O_sub cells_W b_out b_in σ_ori β_out β_in Φ_col G_ann cells_tube
      hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
      hInt_W hFr_W hPart_W hNoBallSep hPreconn_W
      hPA_out hInj_out hBdry_out hDisj_out
      hPA_in hInj_in hImg_in hBdry_in
      hσ_ori
      hOri_βout hInj_βout hMaps_βout hEq_βout hProp_βout hAvoid_βout
      hOri_βin hInj_βin hMaps_βin hEq_βin hProp_βin hInOin_βin
      hDisj_β hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hLoopReflect_col
      hPA_ann hOri_ann hInj_ann_wide hImg_ann_wide
      hProp_ann_out hProp_ann_in hCol_ann_out hCol_ann_in
      hComp_tube hPart_tube hMan_tube hInt_tube hFr_tube

  let W_tube : Set R3 :=
    (V_out \ O_sub) \ (G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4})
  let W_ball : Set R3 :=
    W_tube \ (G_disk '' {u : R3 | u ∈ shellPieceDisk ∧ |max (|u 0|) (|u 1|) - 2| < 1 / 8})

  have hImg_ann : G_ann '' shellPieceAnn ⊆ V_out \ O_sub :=
    Set.Subset.trans (Set.image_mono hSub_Ann_Wide) hImg_ann_wide
  have hImg_disk : G_disk '' shellPieceDisk ⊆ V_out \ O_sub :=
    Set.Subset.trans hImg_disk_tube Set.sdiff_subset

  refine ⟨G_ann, G_disk, W_ball, cells_ball,
    hPA_ann,
    hInj_ann_wide.mono hSub_Ann_Wide,
    hImg_ann,
    fun u hu => hProp_ann_out u (hSub_Ann_Wide hu),
    fun u hu => hProp_ann_in u (hSub_Ann_Wide hu),
    ?_, ?_,
    hPA_disk,
    hInj_disk,
    hImg_disk,
    hProp_disk_out,
    hProp_disk_in,
    hBdry_disk_out,
    hBdry_disk_in,
    hAgree_AD,
    hComp_ball,
    hPart_ball,
    ?_, ?_, ?_, ?_,
    hFr_ball⟩
  · intro u hu
    have hd : plTorusDist u = 1 / 2 := hu.2
    rw [hCol_ann_out u (hSub_Ann_Wide hu.1) (by linarith), hEq_βout u hu.2]
  · intro v hv
    have hd : plTorusDist v = 1 / 4 := hv.2
    rw [hCol_ann_in v (hSub_Ann_Wide hv.1) (by linarith), hEq_βin v hv.2]
  · refine Set.Subset.antisymm ?_ ?_
    · refine Set.union_subset hImg_ann (Set.union_subset hImg_disk ?_)
      exact Set.Subset.trans Set.sdiff_subset Set.sdiff_subset
    · intro y hy
      by_cases h1 : y ∈ G_ann '' {u : R3 | u ∈ shellPieceAnn ∧ |u 1| < 1 / 4}
      · exact Or.inl (Set.image_mono (by intro u hu; exact hu.1) h1)
      · by_cases h2 : y ∈ G_disk '' {u : R3 | u ∈ shellPieceDisk ∧ |max (|u 0|) (|u 1|) - 2| < 1 / 8}
        · exact Or.inr (Or.inl (Set.image_mono (by intro u hu; exact hu.1) h2))
        · exact Or.inr (Or.inr ⟨⟨hy, h1⟩, h2⟩)
  · rintro y ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hEq⟩⟩
    have hy_tube : G_ann u₁ ∈ W_tube := hEq ▸ hImg_disk_tube (Set.mem_image_of_mem _ hu₂)
    have hnot_lt : ¬ (|u₁ 1| < 1 / 4) := fun hlt =>
      hy_tube.2 (Set.mem_image_of_mem _ ⟨hu₁, hlt⟩)
    have hu₁_AT : u₁ ∈ shellPieceAnn ∩ shellPieceTube := hAnn_not_lt_quarter hu₁ hnot_lt
    have hu₂_AD : u₂ ∈ shellPieceAnn ∩ shellPieceDisk :=
      hProp_disk_lat u₂ hu₂ (hEq.symm ▸ Set.mem_image_of_mem _ hu₁_AT)
    refine ⟨u₂, hu₂_AD, ?_⟩
    rw [← hAgree_AD u₂ hu₂_AD, hEq]
  · rintro y ⟨⟨u, hu_ann, rfl⟩, hy_ball⟩
    have hnot_lt : ¬ (|u 1| < 1 / 4) := fun hlt =>
      hy_ball.1.2 (Set.mem_image_of_mem _ ⟨hu_ann, hlt⟩)
    have hu_AT : u ∈ shellPieceAnn ∩ shellPieceTube := hAnn_not_lt_quarter hu_ann hnot_lt
    refine Set.mem_image_of_mem _ ⟨hu_ann, ?_⟩
    by_contra hu_not_ball
    obtain ⟨hu_disk, hM_lt⟩ := hTube_not_ball hu_AT.2 hu_not_ball
    have hEq_DA : G_disk u = G_ann u := hAgree_AD u ⟨hu_ann, hu_disk⟩
    exact hy_ball.2 (hEq_DA ▸ Set.mem_image_of_mem _ ⟨hu_disk, hM_lt⟩)
  · rintro y ⟨⟨u, hu_disk, rfl⟩, hy_ball⟩
    have hnot_lt : ¬ (|max (|u 0|) (|u 1|) - 2| < 1 / 8) := fun hlt =>
      hy_ball.2 (Set.mem_image_of_mem _ ⟨hu_disk, hlt⟩)
    exact Set.mem_image_of_mem _ ⟨hu_disk, hu_disk.1, Or.inl (not_lt.mp hnot_lt)⟩


theorem waldhausen_pl_torus_shell_straightening (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (b_out b_in Φ_ret J_inc : R3 → R3)
    (K₁ K₂ : ℝ × R3 → R3)
    (hComp_V : IsCompact V_out)
    (hOpen_Oin : IsOpen O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_V : interior V_out = O_in)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hInt_N : interior N_in = O_sub)
    (hSub_Nin : N_in ⊆ O_in)
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hNoBallSep : ∀ B : Set R3, ContractibleSpace B → B ⊆ V_out → ¬ (N_in ⊆ B))
    (hPA_out : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4)) b_out)
    (hInj_out : Set.InjOn b_out (plTorusShell (1 / 2) (3 / 4)))
    (hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2))
    (hDisj_out : Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))))
    (hPA_in : IsPiecewiseAffineMapOn (plSolidTorus (1 / 4)) b_in)
    (hInj_in : Set.InjOn b_in (plSolidTorus (1 / 4)))
    (hImg_in : b_in '' plSolidTorus (1 / 4) = N_in)
    (hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4))
    (hCont_ret : ContinuousOn Φ_ret (V_out \ O_sub))
    (hMaps_ret : Set.MapsTo Φ_ret (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hProp_out : ∀ y ∈ V_out \ O_sub, Φ_ret y ∈ plTorusBdry (1 / 2) ↔ y ∈ V_out \ O_in)
    (hProp_in : ∀ y ∈ V_out \ O_sub, Φ_ret y ∈ plTorusBdry (1 / 4) ↔ y ∈ N_in \ O_sub)
    (hInv_out : ∀ u ∈ plTorusBdry (1 / 2), Φ_ret (b_out u) = u)
    (hInv_in : ∀ v ∈ plTorusBdry (1 / 4), Φ_ret (b_in v) = v)
    (hCont_inc : ContinuousOn J_inc (plTorusShell (1 / 4) (1 / 2)))
    (hMaps_inc : Set.MapsTo J_inc (plTorusShell (1 / 4) (1 / 2)) (V_out \ O_sub))
    (hCont_K1 : ContinuousOn K₁ (Set.Icc (0 : ℝ) 1 ×ˢ plTorusShell (1 / 4) (1 / 2)))
    (hMaps_K1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
      K₁ (t, u) ∈ plTorusShell (1 / 4) (1 / 2))
    (hEnd_K1 : ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
      K₁ (0, u) = Φ_ret (J_inc u) ∧ K₁ (1, u) = u)
    (hCont_K2 : ContinuousOn K₂ (Set.Icc (0 : ℝ) 1 ×ˢ (V_out \ O_sub)))
    (hMaps_K2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ V_out \ O_sub, K₂ (t, y) ∈ V_out \ O_sub)
    (hEnd_K2 : ∀ y ∈ V_out \ O_sub, K₂ (0, y) = J_inc (Φ_ret y) ∧ K₂ (1, y) = y) :
    ∃ G : R3 → R3,
      IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (1 / 2)) G ∧
      Set.InjOn G (plTorusShell (1 / 4) (1 / 2)) ∧
      G '' plTorusShell (1 / 4) (1 / 2) = V_out \ O_sub ∧
      (∀ u ∈ plTorusBdry (1 / 2), G u = b_out u) ∧
      (∀ v ∈ plTorusBdry (1 / 4), G v = b_in v) :=
by
  classical
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_rad : Continuous (fun x : R3 => |max (|x 0|) (|x 1|) - 2|) :=
    (((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact hCont_rad.max (hCont_coord 2).abs
  have hClosed_shell : ∀ r₁ r₂ : ℝ, IsClosed (plTorusShell r₁ r₂) :=
    fun r₁ r₂ =>
      (isClosed_le continuous_const hCont_dist).inter (isClosed_le hCont_dist continuous_const)
  have hClosed_out34 : IsClosed (plTorusShell (1 / 2) (3 / 4)) :=
    hClosed_shell (1 / 2) (3 / 4)
  have hClosed_in14 : IsClosed (plSolidTorus (1 / 4)) :=
    isClosed_le hCont_dist continuous_const
  have hClosed_ann : IsClosed shellPieceAnn :=
    (hClosed_shell (1 / 4) (1 / 2)).inter
      ((isClosed_le continuous_const (hCont_coord 0)).inter
        (isClosed_le (hCont_coord 1).abs continuous_const))
  have hClosed_tube : IsClosed shellPieceTube :=
    (hClosed_shell (1 / 4) (1 / 2)).inter
      ((isClosed_le (hCont_coord 0) continuous_const).union
        (isClosed_le continuous_const (hCont_coord 1).abs))
  have hClosed_disk : IsClosed shellPieceDisk :=
    hClosed_tube.inter
      ((isClosed_le hCont_rad continuous_const).inter
        (isClosed_le continuous_const (hCont_coord 2)))
  have hClosed_ball : IsClosed shellPieceBall :=
    hClosed_tube.inter
      ((isClosed_le continuous_const hCont_rad).union
        (isClosed_le (hCont_coord 2) continuous_const))

  have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition X₁ L₁ →
      IsPolyCellPartition X₂ L₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
    intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
    have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ := by
      intro H hH x hx
      rw [hP₁.2.2]
      exact ⟨H, hH, hx⟩
    have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ := by
      intro H hH x hx
      rw [hP₂.2.2]
      exact ⟨H, hH, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      have hi_len : i.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using i.isLt
      have hj_len : j.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using j.isLt
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_
        intro h
        exact hij (Fin.ext (Fin.mk.inj h))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
          (interior_mono (hSub₂ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
          (interior_mono (hSub₁ _ (List.getElem_mem _)))
      · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
          (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
        refine hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
        intro h
        have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
        exact hij (Fin.ext (by omega))
    · ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
      constructor
      · rintro (⟨H, hH, hx⟩ | ⟨H, hH, hx⟩)
        · exact ⟨H, Or.inl hH, hx⟩
        · exact ⟨H, Or.inr hH, hx⟩
      · rintro ⟨H, hH | hH, hx⟩
        · exact Or.inl ⟨H, hH, hx⟩
        · exact Or.inr ⟨H, hH, hx⟩

  have hPastePA : ∀ {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
      IsClosed X₁ →
      IsClosed X₂ →
      Disjoint (interior X₁) (interior X₂) →
      IsPiecewiseAffineMapOn X₁ F₁ →
      IsPiecewiseAffineMapOn X₂ F₂ →
      Set.EqOn F F₁ X₁ →
      Set.EqOn F F₂ X₂ →
      IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
    intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj hPA₁ hPA₂ hEq₁ hEq₂
    have hCont : ContinuousOn F (X₁ ∪ X₂) :=
      (hPA₁.1.congr hEq₁).union_of_isClosed (hPA₂.1.congr hEq₂) hCl₁ hCl₂
    obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
    obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
    refine ⟨hCont, L₁ ++ L₂, hAppendPart hP₁ hP₂ hDisj, ?_⟩
    intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · obtain ⟨A, hA⟩ := hA₁ H h1
      refine ⟨A, (hEq₁.mono ?_).trans hA⟩
      intro x hx
      rw [hP₁.2.2]
      exact ⟨H, h1, hx⟩
    · obtain ⟨A, hA⟩ := hA₂ H h2
      refine ⟨A, (hEq₂.mono ?_).trans hA⟩
      intro x hx
      rw [hP₂.2.2]
      exact ⟨H, h2, hx⟩

  
  obtain ⟨hUnion_ST, hUnion_TB, hDisj_AT, hDisj_DB, hDisj_E1, hDisj_E2, hDisj_E3,
      hEq_Eext, hEq_FrBall, Ψ_ball, Ψ_ball_inv, hPL_ball, hBdry_Ψ,
      hPull_collar, hPush_ball⟩ := model_shell_three_piece_charts

  obtain ⟨Φ_PA, hPA_Φ, hMaps_Φ, hProp_out_Φ, hProp_in_Φ, hInv_out_Φ, hInv_in_Φ,
      hPreconn_W, hLoopReflect_Φ⟩ :=
    proper_piecewise_affine_retraction_approximation V_out O_in N_in O_sub cells_W
      b_out b_in Φ_ret J_inc K₂
      hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin hPart_W
      hPA_out hInj_out hBdry_out hDisj_out hPA_in hInj_in hImg_in hBdry_in
      hCont_ret hMaps_ret hProp_out hProp_in hInv_out hInv_in
      hCont_inc hMaps_inc hCont_K2 hMaps_K2 hEnd_K2

  obtain ⟨G_ann, G_disk, W_ball, cells_ball,
      hPA_ann, hInj_ann, _, hProp_ann_out, hProp_ann_in, hBdry_ann_out, hBdry_ann_in,
      hPA_disk, hInj_disk, _, hProp_disk_out, hProp_disk_in, hBdry_disk_out, hBdry_disk_in,
      hAgree_AD, hComp_Wball, hPart_Wball, hUnion_W, hInter_AD, hInter_AB, hInter_DB,
      hFr_Wball⟩ :=
    waldhausen_two_cut_annulus_and_disk_slabs V_out O_in N_in O_sub cells_W
      b_out b_in Φ_PA
      hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
      hPart_W hNoBallSep hPA_out hInj_out hBdry_out hDisj_out
      hPA_in hInj_in hImg_in hBdry_in
      hPA_Φ hMaps_Φ hProp_out_Φ hProp_in_Φ hInv_out_Φ hInv_in_Φ
      hPreconn_W hLoopReflect_Φ

  have hSub_bdry12_34 : plTorusBdry (1 / 2) ⊆ plTorusShell (1 / 2) (3 / 4) := by
    intro u hu
    have hd : plTorusDist u = 1 / 2 := hu
    exact ⟨le_of_eq hd.symm, by linarith⟩
  have hSub_bdry14_14 : plTorusBdry (1 / 4) ⊆ plSolidTorus (1 / 4) :=
    fun _ hu => le_of_eq hu
  have hSub_bdry12_12 : plTorusBdry (1 / 2) ⊆ plTorusShell (1 / 4) (1 / 2) := by
    intro u hu
    have hd : plTorusDist u = 1 / 2 := hu
    exact ⟨by linarith, le_of_eq hd⟩
  have hSub_bdry14_12 : plTorusBdry (1 / 4) ⊆ plTorusShell (1 / 4) (1 / 2) := by
    intro v hv
    have hd : plTorusDist v = 1 / 4 := hv
    exact ⟨le_of_eq hd.symm, by linarith⟩
  have hDisj_Vout_Nin : Disjoint (V_out \ O_in) (N_in \ O_sub) := by
    rw [Set.disjoint_left]
    intro y hy_out hy_in
    exact hy_out.2 (hSub_Nin hy_in.1)

  let B_ext : R3 → R3 := fun u =>
    if u ∈ plTorusShell (1 / 2) (3 / 4) then b_out u
    else if u ∈ plSolidTorus (1 / 4) then b_in u
    else if u ∈ shellPieceAnn then G_ann u
    else G_disk u

  have hEq_Bext_out : Set.EqOn B_ext b_out (plTorusShell (1 / 2) (3 / 4)) := by
    intro u hu
    dsimp only [B_ext]
    simp only [hu, ↓reduceIte]
  have hEq_Bext_in : Set.EqOn B_ext b_in (plSolidTorus (1 / 4)) := by
    intro u hu
    have hnot : u ∉ plTorusShell (1 / 2) (3 / 4) := by
      intro h34
      have h1 : plTorusDist u ≤ 1 / 4 := hu
      have h2 : 1 / 2 ≤ plTorusDist u := h34.1
      linarith
    dsimp only [B_ext]
    simp only [hnot, hu, ↓reduceIte]
  have hEq_Bext_ann : Set.EqOn B_ext G_ann shellPieceAnn := by
    intro u hu
    by_cases h1 : u ∈ plTorusShell (1 / 2) (3 / 4)
    · dsimp only [B_ext]
      simp only [h1, ↓reduceIte]
      have hu_bdry : u ∈ plTorusBdry (1 / 2) := le_antisymm hu.1.2 h1.1
      exact (hBdry_ann_out u ⟨hu, hu_bdry⟩).symm
    · by_cases h2 : u ∈ plSolidTorus (1 / 4)
      · dsimp only [B_ext]
        simp only [h1, h2, ↓reduceIte]
        have hu_bdry : u ∈ plTorusBdry (1 / 4) := le_antisymm h2 hu.1.1
        exact (hBdry_ann_in u ⟨hu, hu_bdry⟩).symm
      · dsimp only [B_ext]
        simp only [h1, h2, hu, ↓reduceIte]
  have hEq_Bext_disk : Set.EqOn B_ext G_disk shellPieceDisk := by
    intro u hu
    by_cases h1 : u ∈ plTorusShell (1 / 2) (3 / 4)
    · dsimp only [B_ext]
      simp only [h1, ↓reduceIte]
      have hu_bdry : u ∈ plTorusBdry (1 / 2) := le_antisymm hu.1.1.2 h1.1
      exact (hBdry_disk_out u ⟨hu, hu_bdry⟩).symm
    · by_cases h2 : u ∈ plSolidTorus (1 / 4)
      · dsimp only [B_ext]
        simp only [h1, h2, ↓reduceIte]
        have hu_bdry : u ∈ plTorusBdry (1 / 4) := le_antisymm h2 hu.1.1.1
        exact (hBdry_disk_in u ⟨hu, hu_bdry⟩).symm
      · by_cases h3 : u ∈ shellPieceAnn
        · dsimp only [B_ext]
          simp only [h1, h2, h3, ↓reduceIte]
          exact (hAgree_AD u ⟨h3, hu⟩).symm
        · dsimp only [B_ext]
          simp only [h1, h2, h3, ↓reduceIte]

  have hPA_E1 : IsPiecewiseAffineMapOn (plTorusShell (1 / 2) (3 / 4) ∪ plSolidTorus (1 / 4))
      B_ext :=
    hPastePA hClosed_out34 hClosed_in14 hDisj_E1 hPA_out hPA_in hEq_Bext_out hEq_Bext_in
  have hPA_E2 : IsPiecewiseAffineMapOn
      ((plTorusShell (1 / 2) (3 / 4) ∪ plSolidTorus (1 / 4)) ∪ shellPieceAnn) B_ext :=
    hPastePA (hClosed_out34.union hClosed_in14) hClosed_ann hDisj_E2
      hPA_E1 hPA_ann (Set.eqOn_refl _ _) hEq_Bext_ann
  have hPA_E3 : IsPiecewiseAffineMapOn
      (((plTorusShell (1 / 2) (3 / 4) ∪ plSolidTorus (1 / 4)) ∪ shellPieceAnn) ∪ shellPieceDisk)
      B_ext :=
    hPastePA ((hClosed_out34.union hClosed_in14).union hClosed_ann) hClosed_disk hDisj_E3
      hPA_E2 hPA_disk (Set.eqOn_refl _ _) hEq_Bext_disk
  have hPA_Bext : IsPiecewiseAffineMapOn (plSolidTorus (3 / 4) \ interior shellPieceBall) B_ext := by
    rwa [hEq_Eext]
  have hPA_collar : IsPiecewiseAffineMapOn (closedCube3 (9 / 8) \ openCube3 1)
      (fun x => B_ext (Ψ_ball x)) :=
    hPull_collar B_ext hPA_Bext

  have hBext_out_iff : ∀ u ∈ shellPieceBall \ interior shellPieceBall,
      B_ext u ∈ V_out \ O_in ↔ u ∈ plTorusBdry (1 / 2) := by
    intro u hu
    constructor
    · intro hy
      rw [hEq_FrBall] at hu
      rcases hu with ((h12 | h14) | (hA | hD))
      · exact h12.2
      · exfalso
        have hy_in : B_ext u ∈ N_in \ O_sub := by
          rw [hEq_Bext_in (hSub_bdry14_14 h14.2), hBdry_in]
          exact Set.mem_image_of_mem _ h14.2
        exact Set.disjoint_left.mp hDisj_Vout_Nin hy hy_in
      · rw [hEq_Bext_ann hA.1] at hy
        exact (hProp_ann_out u hA.1).mp hy
      · rw [hEq_Bext_disk hD.1] at hy
        exact (hProp_disk_out u hD.1).mp hy
    · intro hbdry
      rw [hEq_Bext_out (hSub_bdry12_34 hbdry), hBdry_out]
      exact Set.mem_image_of_mem _ hbdry

  have hBext_in_iff : ∀ u ∈ shellPieceBall \ interior shellPieceBall,
      B_ext u ∈ N_in \ O_sub ↔ u ∈ plTorusBdry (1 / 4) := by
    intro u hu
    constructor
    · intro hy
      rw [hEq_FrBall] at hu
      rcases hu with ((h12 | h14) | (hA | hD))
      · exfalso
        have hy_out : B_ext u ∈ V_out \ O_in := by
          rw [hEq_Bext_out (hSub_bdry12_34 h12.2), hBdry_out]
          exact Set.mem_image_of_mem _ h12.2
        exact Set.disjoint_left.mp hDisj_Vout_Nin hy_out hy
      · exact h14.2
      · rw [hEq_Bext_ann hA.1] at hy
        exact (hProp_ann_in u hA.1).mp hy
      · rw [hEq_Bext_disk hD.1] at hy
        exact (hProp_disk_in u hD.1).mp hy
    · intro hbdry
      rw [hEq_Bext_in (hSub_bdry14_14 hbdry), hBdry_in]
      exact Set.mem_image_of_mem _ hbdry

  have hInj_Bext_fr : Set.InjOn B_ext (shellPieceBall \ interior shellPieceBall) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    by_cases h12_1 : u₁ ∈ plTorusBdry (1 / 2)
    · have hy₁ : B_ext u₁ ∈ V_out \ O_in := (hBext_out_iff u₁ hu₁).mpr h12_1
      have h12_2 : u₂ ∈ plTorusBdry (1 / 2) := (hBext_out_iff u₂ hu₂).mp (hEq ▸ hy₁)
      rw [hEq_Bext_out (hSub_bdry12_34 h12_1), hEq_Bext_out (hSub_bdry12_34 h12_2)] at hEq
      exact hInj_out (hSub_bdry12_34 h12_1) (hSub_bdry12_34 h12_2) hEq
    · by_cases h14_1 : u₁ ∈ plTorusBdry (1 / 4)
      · have hy₁ : B_ext u₁ ∈ N_in \ O_sub := (hBext_in_iff u₁ hu₁).mpr h14_1
        have h14_2 : u₂ ∈ plTorusBdry (1 / 4) := (hBext_in_iff u₂ hu₂).mp (hEq ▸ hy₁)
        rw [hEq_Bext_in (hSub_bdry14_14 h14_1), hEq_Bext_in (hSub_bdry14_14 h14_2)] at hEq
        exact hInj_in (hSub_bdry14_14 h14_1) (hSub_bdry14_14 h14_2) hEq
      · have hnot12_2 : u₂ ∉ plTorusBdry (1 / 2) := fun h12_2 =>
          h12_1 ((hBext_out_iff u₁ hu₁).mp (hEq.symm ▸ (hBext_out_iff u₂ hu₂).mpr h12_2))
        have hnot14_2 : u₂ ∉ plTorusBdry (1 / 4) := fun h14_2 =>
          h14_1 ((hBext_in_iff u₁ hu₁).mp (hEq.symm ▸ (hBext_in_iff u₂ hu₂).mpr h14_2))
        have hu₁_AD : u₁ ∈ shellPieceAnn ∨ u₁ ∈ shellPieceDisk := by
          rw [hEq_FrBall] at hu₁
          rcases hu₁ with ((h12 | h14) | (hA | hD))
          · exact absurd h12.2 h12_1
          · exact absurd h14.2 h14_1
          · exact Or.inl hA.1
          · exact Or.inr hD.1
        have hu₂_AD : u₂ ∈ shellPieceAnn ∨ u₂ ∈ shellPieceDisk := by
          rw [hEq_FrBall] at hu₂
          rcases hu₂ with ((h12 | h14) | (hA | hD))
          · exact absurd h12.2 hnot12_2
          · exact absurd h14.2 hnot14_2
          · exact Or.inl hA.1
          · exact Or.inr hD.1
        rcases hu₁_AD with hA₁ | hD₁ <;> rcases hu₂_AD with hA₂ | hD₂
        · rw [hEq_Bext_ann hA₁, hEq_Bext_ann hA₂] at hEq
          exact hInj_ann hA₁ hA₂ hEq
        · rw [hEq_Bext_ann hA₁, hEq_Bext_disk hD₂] at hEq
          have hmem : G_ann u₁ ∈ (G_ann '' shellPieceAnn) ∩ (G_disk '' shellPieceDisk) :=
            ⟨Set.mem_image_of_mem _ hA₁, hEq ▸ Set.mem_image_of_mem _ hD₂⟩
          rcases hInter_AD hmem with ⟨w, hw, hw_eq⟩
          have hu₁w : u₁ = w := hInj_ann hA₁ hw.1 hw_eq.symm
          have hGw : G_disk w = G_disk u₂ := by
            rw [hAgree_AD w hw, hw_eq, hEq]
          have hu₂w : u₂ = w := hInj_disk hD₂ hw.2 hGw.symm
          exact hu₁w.trans hu₂w.symm
        · rw [hEq_Bext_disk hD₁, hEq_Bext_ann hA₂] at hEq
          have hmem : G_ann u₂ ∈ (G_ann '' shellPieceAnn) ∩ (G_disk '' shellPieceDisk) :=
            ⟨Set.mem_image_of_mem _ hA₂, hEq.symm ▸ Set.mem_image_of_mem _ hD₁⟩
          rcases hInter_AD hmem with ⟨w, hw, hw_eq⟩
          have hu₂w : u₂ = w := hInj_ann hA₂ hw.1 hw_eq.symm
          have hGw : G_disk w = G_disk u₁ := by
            rw [hAgree_AD w hw, hw_eq, ← hEq]
          have hu₁w : u₁ = w := hInj_disk hD₁ hw.2 hGw.symm
          exact hu₁w.trans hu₂w.symm
        · rw [hEq_Bext_disk hD₁, hEq_Bext_disk hD₂] at hEq
          exact hInj_disk hD₁ hD₂ hEq

  have hMaps_Ψ : Set.MapsTo Ψ_ball (closedCube3 1) shellPieceBall := hPL_ball.2.2.1
  have hMaps_Ψinv : Set.MapsTo Ψ_ball_inv shellPieceBall (closedCube3 1) := hPL_ball.2.2.2.1
  have hLeft_Ψ : ∀ x ∈ closedCube3 1, Ψ_ball_inv (Ψ_ball x) = x := hPL_ball.2.2.2.2.1
  have hRight_Ψ : ∀ u ∈ shellPieceBall, Ψ_ball (Ψ_ball_inv u) = u := hPL_ball.2.2.2.2.2

  have hInj_collar : Set.InjOn (fun x => B_ext (Ψ_ball x)) (plCubeBdry 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hu₁ : Ψ_ball x₁ ∈ shellPieceBall \ interior shellPieceBall := by
      rw [← hBdry_Ψ]
      exact Set.mem_image_of_mem _ hx₁
    have hu₂ : Ψ_ball x₂ ∈ shellPieceBall \ interior shellPieceBall := by
      rw [← hBdry_Ψ]
      exact Set.mem_image_of_mem _ hx₂
    have hΨeq : Ψ_ball x₁ = Ψ_ball x₂ := hInj_Bext_fr hu₁ hu₂ hEq
    calc x₁ = Ψ_ball_inv (Ψ_ball x₁) := (hLeft_Ψ x₁ hx₁.1).symm
      _ = Ψ_ball_inv (Ψ_ball x₂) := by rw [hΨeq]
      _ = x₂ := hLeft_Ψ x₂ hx₂.1

  have hImg_collar :
      (fun x => B_ext (Ψ_ball x)) '' plCubeBdry 1 = W_ball \ interior W_ball := by
    rw [← Set.image_image, hBdry_Ψ, hEq_FrBall,
      Set.image_union, Set.image_union, Set.image_union,
      (hEq_Bext_out.mono (Set.Subset.trans Set.inter_subset_right hSub_bdry12_34)).image_eq,
      (hEq_Bext_in.mono (Set.Subset.trans Set.inter_subset_right hSub_bdry14_14)).image_eq,
      (hEq_Bext_ann.mono Set.inter_subset_left).image_eq,
      (hEq_Bext_disk.mono Set.inter_subset_left).image_eq,
      ← hFr_Wball]

  obtain ⟨G_cube, hPA_cube, hInj_cube, hImg_cube, hBdry_cube⟩ :=
    alexander_pl_schoenflies_ball_fill W_ball cells_ball (fun x => B_ext (Ψ_ball x))
      hComp_Wball hPart_Wball hPA_collar hInj_collar hImg_collar

  let G_ball : R3 → R3 := fun u => G_cube (Ψ_ball_inv u)
  have hPA_ball : IsPiecewiseAffineMapOn shellPieceBall G_ball :=
    hPush_ball G_cube hPA_cube
  have hInj_ball : Set.InjOn G_ball shellPieceBall := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hinv_eq : Ψ_ball_inv u₁ = Ψ_ball_inv u₂ :=
      hInj_cube (hMaps_Ψinv hu₁) (hMaps_Ψinv hu₂) hEq
    calc u₁ = Ψ_ball (Ψ_ball_inv u₁) := (hRight_Ψ u₁ hu₁).symm
      _ = Ψ_ball (Ψ_ball_inv u₂) := by rw [hinv_eq]
      _ = u₂ := hRight_Ψ u₂ hu₂
  have hImg_Ψinv : Ψ_ball_inv '' shellPieceBall = closedCube3 1 := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hMaps_Ψinv hu
    · intro hx
      exact ⟨Ψ_ball x, hMaps_Ψ hx, hLeft_Ψ x hx⟩
  have hImg_ball : G_ball '' shellPieceBall = W_ball := by
    dsimp only [G_ball]
    rw [← Set.image_image, hImg_Ψinv, hImg_cube]
  have hGball_fr : ∀ u ∈ shellPieceBall \ interior shellPieceBall, G_ball u = B_ext u := by
    intro u hu
    rw [← hBdry_Ψ] at hu
    rcases hu with ⟨x, hx, rfl⟩
    dsimp only [G_ball]
    rw [hLeft_Ψ x hx.1, hBdry_cube x hx]
  have hGball_out : ∀ u ∈ shellPieceBall ∩ plTorusBdry (1 / 2), G_ball u = b_out u := by
    intro u hu
    have hfr : u ∈ shellPieceBall \ interior shellPieceBall := by
      rw [hEq_FrBall]
      exact Or.inl (Or.inl hu)
    rw [hGball_fr u hfr, hEq_Bext_out (hSub_bdry12_34 hu.2)]
  have hGball_in : ∀ v ∈ shellPieceBall ∩ plTorusBdry (1 / 4), G_ball v = b_in v := by
    intro v hv
    have hfr : v ∈ shellPieceBall \ interior shellPieceBall := by
      rw [hEq_FrBall]
      exact Or.inl (Or.inr hv)
    rw [hGball_fr v hfr, hEq_Bext_in (hSub_bdry14_14 hv.2)]
  have hGball_ann : ∀ u ∈ shellPieceAnn ∩ shellPieceBall, G_ball u = G_ann u := by
    intro u hu
    have hfr : u ∈ shellPieceBall \ interior shellPieceBall := by
      rw [hEq_FrBall]
      exact Or.inr (Or.inl hu)
    rw [hGball_fr u hfr, hEq_Bext_ann hu.1]
  have hGball_disk : ∀ u ∈ shellPieceDisk ∩ shellPieceBall, G_ball u = G_disk u := by
    intro u hu
    have hfr : u ∈ shellPieceBall \ interior shellPieceBall := by
      rw [hEq_FrBall]
      exact Or.inr (Or.inr hu)
    rw [hGball_fr u hfr, hEq_Bext_disk hu.1]

  let G : R3 → R3 := fun u =>
    if u ∈ shellPieceAnn then G_ann u
    else if u ∈ shellPieceDisk then G_disk u
    else G_ball u

  have hEq_G_ann : Set.EqOn G G_ann shellPieceAnn := by
    intro u hu
    dsimp only [G]
    simp only [hu, ↓reduceIte]
  have hEq_G_disk : Set.EqOn G G_disk shellPieceDisk := by
    intro u hu
    by_cases ha : u ∈ shellPieceAnn
    · dsimp only [G]
      simp only [ha, ↓reduceIte]
      exact (hAgree_AD u ⟨ha, hu⟩).symm
    · dsimp only [G]
      simp only [ha, hu, ↓reduceIte]
  have hEq_G_ball : Set.EqOn G G_ball shellPieceBall := by
    intro u hu
    by_cases ha : u ∈ shellPieceAnn
    · dsimp only [G]
      simp only [ha, ↓reduceIte]
      exact (hGball_ann u ⟨ha, hu⟩).symm
    · by_cases hd : u ∈ shellPieceDisk
      · dsimp only [G]
        simp only [ha, hd, ↓reduceIte]
        exact (hGball_disk u ⟨hd, hu⟩).symm
      · dsimp only [G]
        simp only [ha, hd, ↓reduceIte]

  have hPA_G_tube : IsPiecewiseAffineMapOn shellPieceTube G := by
    rw [hUnion_TB]
    exact hPastePA hClosed_disk hClosed_ball hDisj_DB hPA_disk hPA_ball hEq_G_disk hEq_G_ball
  have hPA_G : IsPiecewiseAffineMapOn (plTorusShell (1 / 4) (1 / 2)) G := by
    rw [hUnion_ST]
    exact hPastePA hClosed_ann hClosed_tube hDisj_AT hPA_ann hPA_G_tube hEq_G_ann
      (Set.eqOn_refl _ _)

  refine ⟨G, hPA_G, ?_, ?_, ?_, ?_⟩
  · 
    intro u₁ hu₁ u₂ hu₂ hGeq
    rw [hUnion_ST, hUnion_TB] at hu₁ hu₂
    rcases hu₁ with hA₁ | (hD₁ | hB₁) <;> rcases hu₂ with hA₂ | (hD₂ | hB₂)
    · rw [hEq_G_ann hA₁, hEq_G_ann hA₂] at hGeq
      exact hInj_ann hA₁ hA₂ hGeq
    · rw [hEq_G_ann hA₁, hEq_G_disk hD₂] at hGeq
      have hmem : G_ann u₁ ∈ (G_ann '' shellPieceAnn) ∩ (G_disk '' shellPieceDisk) :=
        ⟨Set.mem_image_of_mem _ hA₁, hGeq ▸ Set.mem_image_of_mem _ hD₂⟩
      rcases hInter_AD hmem with ⟨w, hw, hw_eq⟩
      have hu₁w : u₁ = w := hInj_ann hA₁ hw.1 hw_eq.symm
      have hGw : G_disk w = G_disk u₂ := by
        rw [hAgree_AD w hw, hw_eq, hGeq]
      have hu₂w : u₂ = w := hInj_disk hD₂ hw.2 hGw.symm
      exact hu₁w.trans hu₂w.symm
    · rw [hEq_G_ann hA₁, hEq_G_ball hB₂] at hGeq
      have hy_Wball : G_ball u₂ ∈ W_ball := by
        rw [← hImg_ball]
        exact Set.mem_image_of_mem _ hB₂
      have hmem : G_ann u₁ ∈ (G_ann '' shellPieceAnn) ∩ W_ball :=
        ⟨Set.mem_image_of_mem _ hA₁, hGeq ▸ hy_Wball⟩
      rcases hInter_AB hmem with ⟨w, hw, hw_eq⟩
      have hu₁w : u₁ = w := hInj_ann hA₁ hw.1 hw_eq.symm
      have hGw : G_ball w = G_ball u₂ := by
        rw [hGball_ann w hw, hw_eq, hGeq]
      have hu₂w : u₂ = w := hInj_ball hB₂ hw.2 hGw.symm
      exact hu₁w.trans hu₂w.symm
    · rw [hEq_G_disk hD₁, hEq_G_ann hA₂] at hGeq
      have hmem : G_ann u₂ ∈ (G_ann '' shellPieceAnn) ∩ (G_disk '' shellPieceDisk) :=
        ⟨Set.mem_image_of_mem _ hA₂, hGeq.symm ▸ Set.mem_image_of_mem _ hD₁⟩
      rcases hInter_AD hmem with ⟨w, hw, hw_eq⟩
      have hu₂w : u₂ = w := hInj_ann hA₂ hw.1 hw_eq.symm
      have hGw : G_disk w = G_disk u₁ := by
        rw [hAgree_AD w hw, hw_eq, ← hGeq]
      have hu₁w : u₁ = w := hInj_disk hD₁ hw.2 hGw.symm
      exact hu₁w.trans hu₂w.symm
    · rw [hEq_G_disk hD₁, hEq_G_disk hD₂] at hGeq
      exact hInj_disk hD₁ hD₂ hGeq
    · rw [hEq_G_disk hD₁, hEq_G_ball hB₂] at hGeq
      have hy_Wball : G_ball u₂ ∈ W_ball := by
        rw [← hImg_ball]
        exact Set.mem_image_of_mem _ hB₂
      have hmem : G_disk u₁ ∈ (G_disk '' shellPieceDisk) ∩ W_ball :=
        ⟨Set.mem_image_of_mem _ hD₁, hGeq ▸ hy_Wball⟩
      rcases hInter_DB hmem with ⟨w, hw, hw_eq⟩
      have hu₁w : u₁ = w := hInj_disk hD₁ hw.1 hw_eq.symm
      have hGw : G_ball w = G_ball u₂ := by
        rw [hGball_disk w hw, hw_eq, hGeq]
      have hu₂w : u₂ = w := hInj_ball hB₂ hw.2 hGw.symm
      exact hu₁w.trans hu₂w.symm
    · rw [hEq_G_ball hB₁, hEq_G_ann hA₂] at hGeq
      have hy_Wball : G_ball u₁ ∈ W_ball := by
        rw [← hImg_ball]
        exact Set.mem_image_of_mem _ hB₁
      have hmem : G_ann u₂ ∈ (G_ann '' shellPieceAnn) ∩ W_ball :=
        ⟨Set.mem_image_of_mem _ hA₂, hGeq.symm ▸ hy_Wball⟩
      rcases hInter_AB hmem with ⟨w, hw, hw_eq⟩
      have hu₂w : u₂ = w := hInj_ann hA₂ hw.1 hw_eq.symm
      have hGw : G_ball w = G_ball u₁ := by
        rw [hGball_ann w hw, hw_eq, ← hGeq]
      have hu₁w : u₁ = w := hInj_ball hB₁ hw.2 hGw.symm
      exact hu₁w.trans hu₂w.symm
    · rw [hEq_G_ball hB₁, hEq_G_disk hD₂] at hGeq
      have hy_Wball : G_ball u₁ ∈ W_ball := by
        rw [← hImg_ball]
        exact Set.mem_image_of_mem _ hB₁
      have hmem : G_disk u₂ ∈ (G_disk '' shellPieceDisk) ∩ W_ball :=
        ⟨Set.mem_image_of_mem _ hD₂, hGeq.symm ▸ hy_Wball⟩
      rcases hInter_DB hmem with ⟨w, hw, hw_eq⟩
      have hu₂w : u₂ = w := hInj_disk hD₂ hw.1 hw_eq.symm
      have hGw : G_ball w = G_ball u₁ := by
        rw [hGball_disk w hw, hw_eq, ← hGeq]
      have hu₁w : u₁ = w := hInj_ball hB₁ hw.2 hGw.symm
      exact hu₁w.trans hu₂w.symm
    · rw [hEq_G_ball hB₁, hEq_G_ball hB₂] at hGeq
      exact hInj_ball hB₁ hB₂ hGeq
  · 
    rw [hUnion_ST, hUnion_TB, Set.image_union, Set.image_union,
      hEq_G_ann.image_eq, hEq_G_disk.image_eq, hEq_G_ball.image_eq,
      hImg_ball, hUnion_W]
  · 
    intro u hu
    have hu_shell : u ∈ plTorusShell (1 / 4) (1 / 2) := hSub_bdry12_12 hu
    rw [hUnion_ST, hUnion_TB] at hu_shell
    rcases hu_shell with hA | (hD | hB)
    · rw [hEq_G_ann hA, hBdry_ann_out u ⟨hA, hu⟩]
    · rw [hEq_G_disk hD, hBdry_disk_out u ⟨hD, hu⟩]
    · rw [hEq_G_ball hB, hGball_out u ⟨hB, hu⟩]
  · 
    intro v hv
    have hv_shell : v ∈ plTorusShell (1 / 4) (1 / 2) := hSub_bdry14_12 hv
    rw [hUnion_ST, hUnion_TB] at hv_shell
    rcases hv_shell with hA | (hD | hB)
    · rw [hEq_G_ann hA, hBdry_ann_in v ⟨hA, hv⟩]
    · rw [hEq_G_disk hD, hBdry_disk_in v ⟨hD, hv⟩]
    · rw [hEq_G_ball hB, hGball_in v ⟨hB, hv⟩]


theorem pl_torus_shell_core_alignment (R : ℝ) (hR : 0 < R)
    (Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv : R3 → R3)
    (hPL₁ : IsPLHomeoOn (plSolidTorus 1) (Ψ₁ '' plSolidTorus 1) Ψ₁ Ψ₁_inv)
    (hSubCube₁ : Ψ₁ '' plSolidTorus 1 ⊆ openCube3 R)
    (hOpen₁ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, IsOpen (Ψ₁ '' plOpenSolidTorus r))
    (hPL₂ : IsPLHomeoOn (plSolidTorus 1) (Ψ₂ '' plSolidTorus 1) Ψ₂ Ψ₂_inv)
    (hOpen₂ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, IsOpen (Ψ₂ '' plOpenSolidTorus r))
    (δ₀ : ℝ) (hδ₀ : δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (H_mid H_mid_inv : R3 → R3)
    (hCont_H : Continuous H_mid)
    (hCont_Hinv : Continuous H_mid_inv)
    (hLeft_H : ∀ x : R3, H_mid_inv (H_mid x) = x)
    (hRight_H : ∀ y : R3, H_mid (H_mid_inv y) = y)
    (hCore_H : H_mid '' (Ψ₁ '' plCoreSquare) = Ψ₂ '' plCoreSquare)
    (hNest_in : H_mid '' (Ψ₁ '' plSolidTorus δ₀) ⊆ Ψ₂ '' plOpenSolidTorus (1 / 4))
    (hNest_out : Ψ₂ '' plSolidTorus (1 / 4) ⊆ H_mid '' (Ψ₁ '' plOpenSolidTorus (1 / 2)))
    (hPA_ext : IsPiecewiseAffineMapOn (closedCube3 R \ (Ψ₁ '' plOpenSolidTorus (1 / 2))) H_mid) :
    ∃ (ε₁ ε₂ m : ℤ) (F_shell : R3 → R3),
      (ε₁ = 1 ∨ ε₁ = -1) ∧
      (ε₂ = 1 ∨ ε₂ = -1) ∧
      IsPiecewiseAffineMapOn (Ψ₁ '' plTorusShell (1 / 4) (1 / 2)) F_shell ∧
      Set.InjOn F_shell (Ψ₁ '' plTorusShell (1 / 4) (1 / 2)) ∧
      F_shell '' (Ψ₁ '' plTorusShell (1 / 4) (1 / 2)) =
        (H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))) \ (Ψ₂ '' plOpenSolidTorus (1 / 4)) ∧
      (∀ x ∈ Ψ₁ '' plTorusBdry (1 / 2), F_shell x = H_mid x) ∧
      (∀ x ∈ Ψ₁ '' plTorusBdry (1 / 4),
        F_shell x = Ψ₂ (modelTorusTwist ε₁ ε₂ m (Ψ₁_inv x))) :=
by
  
  let V_out : Set R3 := H_mid '' (Ψ₁ '' plSolidTorus (1 / 2))
  let O_in : Set R3 := H_mid '' (Ψ₁ '' plOpenSolidTorus (1 / 2))
  let N_in : Set R3 := Ψ₂ '' plSolidTorus (1 / 4)
  let O_sub : Set R3 := Ψ₂ '' plOpenSolidTorus (1 / 4)
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x
      simp [closedCube3]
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
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hCompactTorus : ∀ r : ℝ, 0 ≤ r → IsCompact (plSolidTorus r) := by
    intro r hr
    have hClosed : IsClosed (plSolidTorus r) :=
      isClosed_le hCont_dist continuous_const
    refine IsCompact.of_isClosed_subset (hCompactCube (2 + r)) hClosed ?_
    intro x hx i
    have hx_dist : max (|max (|x 0|) (|x 1|) - 2|) (|x 2|) ≤ r := hx
    have h1 : |max (|x 0|) (|x 1|) - 2| ≤ r := le_trans (le_max_left _ _) hx_dist
    have h2 : |x 2| ≤ r := le_trans (le_max_right _ _) hx_dist
    have hm : max (|x 0|) (|x 1|) ≤ 2 + r := by linarith [(abs_le.mp h1).2]
    fin_cases i
    · change |x 0| ≤ 2 + r; exact le_trans (le_max_left _ _) hm
    · change |x 1| ≤ 2 + r; exact le_trans (le_max_right _ _) hm
    · change |x 2| ≤ 2 + r; linarith
  have hTorusMono : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → plSolidTorus r₁ ⊆ plSolidTorus r₂ :=
    fun hle _ hu => le_trans hu hle
  have hOpenSubTorus : ∀ {r₁ r₂ : ℝ}, r₁ ≤ r₂ → plOpenSolidTorus r₁ ⊆ plSolidTorus r₂ :=
    fun hle _ hu => le_trans (le_of_lt hu) hle
  have hSub_12_1 : plSolidTorus (1 / 2) ⊆ plSolidTorus 1 := hTorusMono (by norm_num)
  have hSub_14_1 : plSolidTorus (1 / 4) ⊆ plSolidTorus 1 := hTorusMono (by norm_num)
  have hSub_shell12_1 : plTorusShell (1 / 4) (1 / 2) ⊆ plSolidTorus 1 :=
    fun _ hu => le_trans hu.2 (by norm_num)
  have hSub_shell34_1 : plTorusShell (1 / 2) (3 / 4) ⊆ plSolidTorus 1 :=
    fun _ hu => le_trans hu.2 (by norm_num)
  have hSub_bdry12_1 : plTorusBdry (1 / 2) ⊆ plSolidTorus 1 := by
    intro u hu
    change plTorusDist u ≤ 1
    have hEq : plTorusDist u = 1 / 2 := hu
    linarith
  have hSub_bdry14_14 : plTorusBdry (1 / 4) ⊆ plSolidTorus (1 / 4) :=
    fun _ hu => le_of_eq hu
  have hSub_bdry14_1 : plTorusBdry (1 / 4) ⊆ plSolidTorus 1 :=
    Set.Subset.trans hSub_bdry14_14 hSub_14_1
  have hComp_V : IsCompact V_out :=
    ((hCompactTorus (1 / 2) (by norm_num)).image_of_continuousOn
      (hPL₁.1.1.mono hSub_12_1)).image hCont_H
  have hOin_eq : O_in = H_mid_inv ⁻¹' (Ψ₁ '' plOpenSolidTorus (1 / 2)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_preimage, hLeft_H x]
      exact hx
    · intro hy
      exact ⟨H_mid_inv y, hy, hRight_H y⟩
  have hOpen_Oin : IsOpen O_in := by
    rw [hOin_eq]
    exact (hOpen₁ (1 / 2) ⟨by norm_num, by norm_num⟩).preimage hCont_Hinv
  have hOpen_Osub : IsOpen O_sub := hOpen₂ (1 / 4) ⟨by norm_num, by norm_num⟩
  have hSub_Oin : O_in ⊆ V_out :=
    Set.image_mono (Set.image_mono (hOpenSubTorus le_rfl))
  have hSub_Osub : O_sub ⊆ N_in :=
    Set.image_mono (hOpenSubTorus le_rfl)
  have hSub_Nin : N_in ⊆ O_in := hNest_out
  have hInj_H : Function.Injective H_mid := Function.LeftInverse.injective hLeft_H
  have hInj_Ψ₁ : Set.InjOn Ψ₁ (plSolidTorus 1) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    calc u₁ = Ψ₁_inv (Ψ₁ u₁) := (hPL₁.2.2.2.2.1 u₁ hu₁).symm
      _ = Ψ₁_inv (Ψ₁ u₂) := by rw [hEq]
      _ = u₂ := hPL₁.2.2.2.2.1 u₂ hu₂
  have hInj_Ψ₂ : Set.InjOn Ψ₂ (plSolidTorus 1) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    calc u₁ = Ψ₂_inv (Ψ₂ u₁) := (hPL₂.2.2.2.2.1 u₁ hu₁).symm
      _ = Ψ₂_inv (Ψ₂ u₂) := by rw [hEq]
      _ = u₂ := hPL₂.2.2.2.2.1 u₂ hu₂

  
  obtain ⟨ε₁, ε₂, m, Φ_ret, J_inc, K₁, K₂, hε₁, hε₂, hNoBallSep,
      hCont_ret, hMaps_ret, hProp_out₀, hProp_in₀, hInv_out₀, hInv_in₀,
      hCont_inc, hMaps_inc, hCont_K1, hMaps_K1, hEnd_K1,
      hCont_K2, hMaps_K2, hEnd_K2⟩ :=
    shell_framing_twist_homotopy_alignment Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv hPL₁ hOpen₁ hPL₂ hOpen₂
      δ₀ hδ₀ H_mid H_mid_inv hCont_H hCont_Hinv hLeft_H hRight_H hCore_H hNest_in hNest_out
  obtain ⟨hPL_id, hPA_out, hInj_out, hInt_V, hInt_N, ⟨cells_W, hPart_W⟩, hPullback⟩ :=
    shell_poly_partition_and_collar_pullback R hR Ψ₁ Ψ₁_inv Ψ₂ Ψ₂_inv
      hPL₁ hSubCube₁ hOpen₁ hPL₂ hOpen₂ H_mid H_mid_inv
      hCont_H hCont_Hinv hLeft_H hRight_H hNest_out hPA_ext
  obtain ⟨b_in, hb_in_raw, hPA_in_raw, hInj_in_raw, hImg_in_raw, hBdry_in_raw, _⟩ :=
    pl_solid_torus_framing_twists (fun x => x) (fun x => x) Ψ₂ Ψ₂_inv
      hPL_id hPL₂ ε₁ ε₂ m hε₁ hε₂
  simp only [Set.image_id'] at hb_in_raw hPA_in_raw hInj_in_raw hImg_in_raw hBdry_in_raw

  let b_out : R3 → R3 := fun u => H_mid (Ψ₁ u)
  have hDiff_out : V_out \ O_in = H_mid '' (Ψ₁ '' plTorusBdry (1 / 2)) := by
    ext y
    constructor
    · rintro ⟨⟨_, ⟨u, hu, rfl⟩, rfl⟩, hy_not_in⟩
      have hu_le : plTorusDist u ≤ 1 / 2 := hu
      rcases lt_or_eq_of_le hu_le with hlt | heq
      · exfalso
        exact hy_not_in (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hlt))
      · exact Set.mem_image_of_mem _ (Set.mem_image_of_mem _ heq)
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hu_eq : plTorusDist u = 1 / 2 := hu
      refine ⟨Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (le_of_eq hu_eq)), ?_⟩
      rintro ⟨_, ⟨w, hw, rfl⟩, hEq⟩
      have hΨ_eq : Ψ₁ w = Ψ₁ u := hInj_H hEq
      have hwu : w = u := hInj_Ψ₁ (hOpenSubTorus (by norm_num) hw) (hSub_bdry12_1 hu) hΨ_eq
      have hw_lt : plTorusDist w < 1 / 2 := hw
      rw [hwu, hu_eq] at hw_lt
      linarith
  have hBdry_out : V_out \ O_in = b_out '' plTorusBdry (1 / 2) := by
    rw [hDiff_out]
    dsimp only [b_out]
    rw [Set.image_image]
  have hDisj_out :
      Disjoint V_out (b_out '' (plTorusShell (1 / 2) (3 / 4) \ plTorusBdry (1 / 2))) := by
    rw [Set.disjoint_left]
    rintro y ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ⟨u, ⟨hu_shell, hu_not_bdry⟩, hEq⟩
    have hΨ_eq : Ψ₁ u = Ψ₁ w := hInj_H hEq
    have huw : u = w := hInj_Ψ₁ (hSub_shell34_1 hu_shell) (hSub_12_1 hw) hΨ_eq
    have hw_le : plTorusDist w ≤ 1 / 2 := hw
    have hu_ge : 1 / 2 ≤ plTorusDist u := hu_shell.1
    rw [← huw] at hw_le
    exact hu_not_bdry (le_antisymm hw_le hu_ge)
  have hDiff_in : N_in \ O_sub = Ψ₂ '' plTorusBdry (1 / 4) := by
    ext y
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hy_not_sub⟩
      have hv_le : plTorusDist v ≤ 1 / 4 := hv
      rcases lt_or_eq_of_le hv_le with hlt | heq
      · exfalso
        exact hy_not_sub (Set.mem_image_of_mem _ hlt)
      · exact Set.mem_image_of_mem _ heq
    · rintro ⟨v, hv, rfl⟩
      have hv_eq : plTorusDist v = 1 / 4 := hv
      refine ⟨Set.mem_image_of_mem _ (le_of_eq hv_eq), ?_⟩
      rintro ⟨w, hw, hEq⟩
      have hwv : w = v := hInj_Ψ₂ (hOpenSubTorus (by norm_num) hw) (hSub_bdry14_1 hv) hEq
      have hw_lt : plTorusDist w < 1 / 4 := hw
      rw [hwv, hv_eq] at hw_lt
      linarith
  have hBdry_in : N_in \ O_sub = b_in '' plTorusBdry (1 / 4) := by
    rw [hDiff_in, ← hBdry_in_raw]
  have hProp_out : ∀ y ∈ V_out \ O_sub, Φ_ret y ∈ plTorusBdry (1 / 2) ↔ y ∈ V_out \ O_in := by
    intro y hy
    rw [hDiff_out]
    exact hProp_out₀ y hy
  have hProp_in : ∀ y ∈ V_out \ O_sub, Φ_ret y ∈ plTorusBdry (1 / 4) ↔ y ∈ N_in \ O_sub := by
    intro y hy
    rw [hDiff_in]
    exact hProp_in₀ y hy
  have hInv_in : ∀ v ∈ plTorusBdry (1 / 4), Φ_ret (b_in v) = v := by
    intro v hv
    rw [hb_in_raw v (hSub_bdry14_14 hv)]
    exact hInv_in₀ v hv

  obtain ⟨G, hPA_G, hInj_G, hImg_G, hG_out, hG_in⟩ :=
    waldhausen_pl_torus_shell_straightening V_out O_in N_in O_sub cells_W
      b_out b_in Φ_ret J_inc K₁ K₂
      hComp_V hOpen_Oin hSub_Oin hInt_V hOpen_Osub hSub_Osub hInt_N hSub_Nin
      hPart_W hNoBallSep hPA_out hInj_out hBdry_out hDisj_out
      hPA_in_raw hInj_in_raw hImg_in_raw hBdry_in
      hCont_ret hMaps_ret hProp_out hProp_in hInv_out₀ hInv_in
      hCont_inc hMaps_inc hCont_K1 hMaps_K1 hEnd_K1 hCont_K2 hMaps_K2 hEnd_K2

  let F_shell : R3 → R3 := fun x => G (Ψ₁_inv x)
  refine ⟨ε₁, ε₂, m, F_shell, hε₁, hε₂, hPullback G hPA_G, ?_, ?_, ?_, ?_⟩
  · 
    rintro x₁ ⟨u₁, hu₁, rfl⟩ x₂ ⟨u₂, hu₂, rfl⟩ hFeq
    dsimp only [F_shell] at hFeq
    rw [hPL₁.2.2.2.2.1 u₁ (hSub_shell12_1 hu₁),
        hPL₁.2.2.2.2.1 u₂ (hSub_shell12_1 hu₂)] at hFeq
    rw [hInj_G hu₁ hu₂ hFeq]
  · 
    dsimp only [F_shell]
    rw [Set.image_image]
    have hImgCongr :
        (fun u => G (Ψ₁_inv (Ψ₁ u))) '' plTorusShell (1 / 4) (1 / 2) =
          G '' plTorusShell (1 / 4) (1 / 2) := by
      refine Set.image_congr ?_
      intro u hu
      rw [hPL₁.2.2.2.2.1 u (hSub_shell12_1 hu)]
    rw [hImgCongr, hImg_G]
  · 
    rintro x ⟨u, hu, rfl⟩
    dsimp only [F_shell]
    rw [hPL₁.2.2.2.2.1 u (hSub_bdry12_1 hu), hG_out u hu]
  · 
    rintro x ⟨v, hv, rfl⟩
    dsimp only [F_shell]
    rw [hPL₁.2.2.2.2.1 v (hSub_bdry14_1 hv), hG_in v hv,
        hb_in_raw v (hSub_bdry14_14 hv)]

