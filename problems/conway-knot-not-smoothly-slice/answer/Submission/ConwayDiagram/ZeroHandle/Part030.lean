import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part02

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pecs_punctured_shell_loop_nullhomotopic : ∀ (n : ℕ) (K X : Set (Fin n → ℝ)) (Φ : (Fin n → ℝ) → Torus3)
      (r_lo r_hi : ℝ) (β₀ : ℝ → (Fin n → ℝ)),
      IsCompact K →
      X ⊆ K →
      ContinuousOn Φ K →
      Set.InjOn Φ K →
      (0 < r_lo ∧ r_lo ≤ r_hi ∧ r_hi < 1 / 4) →
      ({p : Torus3 | pecsPunctureDist p ∈ Set.Icc r_lo r_hi} ⊆ Φ '' X) →
      ContinuousOn β₀ (Set.Icc (0 : ℝ) 1) →
      β₀ 0 = β₀ 1 →
      Set.MapsTo β₀ (Set.Icc (0 : ℝ) 1) K →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, pecsPunctureDist (Φ (β₀ t)) ∈ Set.Icc r_lo r_hi) →
      IsZHNullhomotopicLoopIn X β₀ :=
by
  classical
  intro n K X Φ r_lo r_hi β₀ hCompK hXK hContΦ hInjΦ
    ⟨hr_lo, hr_le, hr_hi⟩ hCover hContβ hLoopβ hMapsβ hDistβ

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun z : R3 => z i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCoord_le_norm : ∀ (z : R3) (i : Fin 3), |z i| ≤ ‖z‖ := by
    intro z i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hContOn_mkR3 : ∀ {α : Type} [TopologicalSpace α] {S : Set α}
      {f₀ f₁ f₂ : α → ℝ},
      ContinuousOn f₀ S → ContinuousOn f₁ S → ContinuousOn f₂ S →
      ContinuousOn (fun p => BraidClosure.mkR3 (f₀ p) (f₁ p) (f₂ p)) S := by
    intro α _ S f₀ f₁ f₂ hc₀ hc₁ hc₂
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hc₀
    · exact hc₁
    · exact hc₂

  let supNorm3 : R3 → ℝ := fun z => max (|z 0|) (max (|z 1|) (|z 2|))
  have hCont_sup : Continuous supNorm3 :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
  have hCoord_le_sup : ∀ (z : R3) (i : Fin 3), |z i| ≤ supNorm3 z := by
    intro z i
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hSup_le_iff : ∀ (z : R3) (R : ℝ), supNorm3 z ≤ R ↔ ∀ i : Fin 3, |z i| ≤ R := by
    intro z R
    exact ⟨fun h i => le_trans (hCoord_le_sup z i) h,
           fun h => max_le (h 0) (max_le (h 1) (h 2))⟩
  have hSup_smul : ∀ (c : ℝ) (z : R3), 0 ≤ c → supNorm3 (c • z) = c * supNorm3 z := by
    intro c z hc
    dsimp only [supNorm3]
    have h0 : |(c • z) 0| = c * |z 0| := by
      change |c * z 0| = c * |z 0|; rw [abs_mul, abs_of_nonneg hc]
    have h1 : |(c • z) 1| = c * |z 1| := by
      change |c * z 1| = c * |z 1|; rw [abs_mul, abs_of_nonneg hc]
    have h2 : |(c • z) 2| = c * |z 2| := by
      change |c * z 2| = c * |z 2|; rw [abs_mul, abs_of_nonneg hc]
    rw [h0, h1, h2, ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]
  have hSup_tri : ∀ u v : R3, supNorm3 u ≤ ‖u - v‖ + supNorm3 v := by
    intro u v
    rw [hSup_le_iff]
    intro i
    have h1 : |u i| ≤ |(u - v) i| + |v i| := by
      calc |u i| = |(u - v) i + v i| := by
            congr 1; change u i = (u i - v i) + v i; ring
        _ ≤ |(u - v) i| + |v i| := abs_add_le _ _
    have h2 : |(u - v) i| ≤ ‖u - v‖ := hCoord_le_norm (u - v) i
    have h3 : |v i| ≤ supNorm3 v := hCoord_le_sup v i
    linarith

  let S_tor : Set Torus3 := {p : Torus3 | pecsPunctureDist p ∈ Set.Icc r_lo r_hi}
  let Φ_inv : Torus3 → (Fin n → ℝ) := fun p =>
    if hp : ∃ w ∈ K, Φ w = p then Classical.choose hp else 0
  have hΦ_inv_left : ∀ w ∈ K, Φ_inv (Φ w) = w := by
    intro w hw
    have hex : ∃ w' ∈ K, Φ w' = Φ w := ⟨w, hw, rfl⟩
    dsimp only [Φ_inv]
    simp only [hex, ↓reduceDIte]
    rcases Classical.choose_spec hex with ⟨hw', hEq⟩
    exact hInjΦ hw' hw hEq
  have hCont_Φinv_K : ContinuousOn Φ_inv (Φ '' K) := by
    rw [continuousOn_iff_isClosed]
    intro F hClosed_F
    have hComp_KF : IsCompact (K ∩ F) := hCompK.inter_right hClosed_F
    have hClosed_img : IsClosed (Φ '' (K ∩ F)) :=
      (hComp_KF.image_of_continuousOn (hContΦ.mono Set.inter_subset_left)).isClosed
    refine ⟨Φ '' (K ∩ F), hClosed_img, ?_⟩
    ext p
    constructor
    · rintro ⟨hpF, w, hw, rfl⟩
      rw [Set.mem_preimage, hΦ_inv_left w hw] at hpF
      exact ⟨⟨w, ⟨hw, hpF⟩, rfl⟩, Set.mem_image_of_mem Φ hw⟩
    · rintro ⟨⟨w, ⟨hw, hwF⟩, rfl⟩, _⟩
      refine ⟨?_, Set.mem_image_of_mem Φ hw⟩
      rw [Set.mem_preimage, hΦ_inv_left w hw]
      exact hwF
  have hStor_sub_ΦK : S_tor ⊆ Φ '' K :=
    hCover.trans (Set.image_mono hXK)
  have hCont_Φinv : ContinuousOn Φ_inv S_tor :=
    hCont_Φinv_K.mono hStor_sub_ΦK
  have hMaps_Φinv : Set.MapsTo Φ_inv S_tor X := by
    intro p hp
    rcases hCover hp with ⟨x, hxX, rfl⟩
    rw [hΦ_inv_left x (hXK hxX)]
    exact hxX

  
  
  
  let c_half : R3 := BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2)
  let Ψ_punc : R3 → Torus3 := fun y => torus3Proj (c_half + y)
  let A_shell : Set R3 := {y : R3 | supNorm3 y ∈ Set.Icc r_lo r_hi}

  have hCont_torus3Proj : Continuous torus3Proj :=
    (continuous_quot_mk.comp (hCont_coord 0)).prodMk
      ((continuous_quot_mk.comp (hCont_coord 1)).prodMk
        (continuous_quot_mk.comp (hCont_coord 2)))
  have hCont_Ψpunc : Continuous Ψ_punc :=
    hCont_torus3Proj.comp (continuous_const.add continuous_id)

  have hComp_Ashell : IsCompact A_shell := by
    have hClosed_A : IsClosed A_shell := isClosed_Icc.preimage hCont_sup
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * r_hi)) hClosed_A ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le hr_lo hr_le
    have hsq : ∀ i : Fin 3, |y i| ^ 2 ≤ r_hi ^ 2 := by
      intro i
      have hi : |y i| ≤ r_hi := (hSup_le_iff y r_hi).mp hy.2 i
      have h0 : 0 ≤ |y i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖y‖ ^ 2 = ∑ i : Fin 3, ‖y.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) y
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖y.ofLp 0‖ ^ 2 = |y 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖y.ofLp 1‖ ^ 2 = |y 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖y.ofLp 2‖ ^ 2 = |y 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith

  have hLift_unique : ∀ x₁ x₂ : R3,
      (∀ i : Fin 3, |x₁ i - (1 / 2 : ℝ)| < 1 / 4) →
      (∀ i : Fin 3, |x₂ i - (1 / 2 : ℝ)| < 1 / 4) →
      torus3Proj x₁ = torus3Proj x₂ → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ hEq
    ext i
    have hmk : (QuotientAddGroup.mk (x₁ i) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (x₂ i) := by
      fin_cases i
      · exact congrArg Prod.fst hEq
      · exact congrArg (Prod.fst ∘ Prod.snd) hEq
      · exact congrArg (Prod.snd ∘ Prod.snd) hEq
    have hmem : -(x₁ i) + x₂ i ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      QuotientAddGroup.eq.mp hmk
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨k, hk⟩
    have hk_real : (k : ℝ) = x₂ i - x₁ i := by
      have hk' : (k : ℝ) * 1 = -(x₁ i) + x₂ i := by simpa [zsmul_eq_mul] using hk
      linarith
    have hx1i := abs_lt.mp (hx₁ i)
    have hx2i := abs_lt.mp (hx₂ i)
    have hlt1 : (-1 : ℝ) < (k : ℝ) := by linarith
    have hlt2 : (k : ℝ) < (1 : ℝ) := by linarith
    have hk_lo : (-1 : ℤ) < k := by exact_mod_cast hlt1
    have hk_hi : k < (1 : ℤ) := by exact_mod_cast hlt2
    have hk0 : k = 0 := by omega
    have hzero : (0 : ℝ) = x₂ i - x₁ i := by simpa [hk0] using hk_real
    linarith

  have hPuncDist_eval : ∀ x : R3, (∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < 1 / 4) →
      pecsPunctureDist (torus3Proj x) =
        max (|x 0 - (1 / 2 : ℝ)|) (max (|x 1 - (1 / 2 : ℝ)|) (|x 2 - (1 / 2 : ℝ)|)) := by
    intro x hx
    have hp : ∃ z : R3, (∀ i : Fin 3, |z i - (1 / 2 : ℝ)| < 1 / 4) ∧ torus3Proj z = torus3Proj x :=
      ⟨x, hx, rfl⟩
    simp only [pecsPunctureDist, hp, ↓reduceDIte]
    have hspec := Classical.choose_spec hp
    have heq : Classical.choose hp = x := hLift_unique _ x hspec.1 hx hspec.2
    rw [heq]

  have hShift_sub : ∀ (y : R3) (i : Fin 3), (c_half + y) i - (1 / 2 : ℝ) = y i := by
    intro y i
    fin_cases i <;> change (1 / 2 : ℝ) + y _ - (1 / 2 : ℝ) = y _ <;> ring

  have hΨ_eval : ∀ y : R3, supNorm3 y < 1 / 4 → pecsPunctureDist (Ψ_punc y) = supNorm3 y := by
    intro y hy
    have hx : ∀ i : Fin 3, |(c_half + y) i - (1 / 2 : ℝ)| < 1 / 4 := by
      intro i
      rw [hShift_sub y i]
      exact lt_of_le_of_lt (hCoord_le_sup y i) hy
    dsimp only [Ψ_punc]
    rw [hPuncDist_eval (c_half + y) hx, hShift_sub y 0, hShift_sub y 1, hShift_sub y 2]

  have hMaps_Ψ : Set.MapsTo Ψ_punc A_shell S_tor := by
    intro y hy
    change pecsPunctureDist (Ψ_punc y) ∈ Set.Icc r_lo r_hi
    rw [hΨ_eval y (lt_of_le_of_lt hy.2 hr_hi)]
    exact hy

  have hInj_Ψ : Set.InjOn Ψ_punc A_shell := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hx₁ : ∀ i : Fin 3, |(c_half + y₁) i - (1 / 2 : ℝ)| < 1 / 4 := by
      intro i; rw [hShift_sub y₁ i]
      exact lt_of_le_of_lt (hCoord_le_sup y₁ i) (lt_of_le_of_lt hy₁.2 hr_hi)
    have hx₂ : ∀ i : Fin 3, |(c_half + y₂) i - (1 / 2 : ℝ)| < 1 / 4 := by
      intro i; rw [hShift_sub y₂ i]
      exact lt_of_le_of_lt (hCoord_le_sup y₂ i) (lt_of_le_of_lt hy₂.2 hr_hi)
    exact add_left_cancel (hLift_unique (c_half + y₁) (c_half + y₂) hx₁ hx₂ hEq)

  have hImg_Ψ : Ψ_punc '' A_shell = S_tor := by
    apply Set.Subset.antisymm (Set.mapsTo_iff_image_subset.mp hMaps_Ψ)
    intro p hp
    have hp_lt : pecsPunctureDist p < 1 / 4 := lt_of_le_of_lt hp.2 hr_hi
    have hex : ∃ x : R3, (∀ i : Fin 3, |x i - (1 / 2 : ℝ)| < 1 / 4) ∧ torus3Proj x = p := by
      by_contra hne
      have hval : pecsPunctureDist p = 1 / 4 := by
        simp only [pecsPunctureDist, hne, ↓reduceDIte]
      linarith
    have hspec := Classical.choose_spec hex
    set x := Classical.choose hex
    let y : R3 := x - c_half
    have hcy : c_half + y = x := add_sub_cancel c_half x
    have hy_sup : supNorm3 y = pecsPunctureDist p := by
      have hdist : pecsPunctureDist p =
          max (|x 0 - (1 / 2 : ℝ)|) (max (|x 1 - (1 / 2 : ℝ)|) (|x 2 - (1 / 2 : ℝ)|)) := by
        simp only [pecsPunctureDist, hex, ↓reduceDIte]
        rfl
      rw [hdist, ← hcy, hShift_sub y 0, hShift_sub y 1, hShift_sub y 2]
    refine ⟨y, ?_, ?_⟩
    · change supNorm3 y ∈ Set.Icc r_lo r_hi
      rwa [hy_sup]
    · dsimp only [Ψ_punc]
      rw [hcy, hspec.2]

  let liftPunc : Torus3 → R3 := fun p =>
    if h : ∃ y ∈ A_shell, Ψ_punc y = p then Classical.choose h else 0
  have hLift_left : ∀ y ∈ A_shell, liftPunc (Ψ_punc y) = y := by
    intro y hy
    have hex : ∃ y' ∈ A_shell, Ψ_punc y' = Ψ_punc y := ⟨y, hy, rfl⟩
    dsimp only [liftPunc]
    simp only [hex, ↓reduceDIte]
    rcases Classical.choose_spec hex with ⟨hy', hEq⟩
    exact hInj_Ψ hy' hy hEq
  have hLift_right : ∀ p ∈ S_tor,
      liftPunc p ∈ A_shell ∧ Ψ_punc (liftPunc p) = p ∧
      supNorm3 (liftPunc p) = pecsPunctureDist p := by
    intro p hp
    rw [← hImg_Ψ] at hp
    rcases hp with ⟨y, hy, rfl⟩
    rw [hLift_left y hy, hΨ_eval y (lt_of_le_of_lt hy.2 hr_hi)]
    exact ⟨hy, rfl, rfl⟩
  have hCont_lift : ContinuousOn liftPunc S_tor := by
    rw [← hImg_Ψ, continuousOn_iff_isClosed]
    intro F hClosed_F
    have hComp_AF : IsCompact (A_shell ∩ F) := hComp_Ashell.inter_right hClosed_F
    have hClosed_img : IsClosed (Ψ_punc '' (A_shell ∩ F)) :=
      (hComp_AF.image hCont_Ψpunc).isClosed
    refine ⟨Ψ_punc '' (A_shell ∩ F), hClosed_img, ?_⟩
    ext p
    constructor
    · rintro ⟨hpF, y, hy, rfl⟩
      rw [Set.mem_preimage, hLift_left y hy] at hpF
      exact ⟨⟨y, ⟨hy, hpF⟩, rfl⟩, Set.mem_image_of_mem Ψ_punc hy⟩
    · rintro ⟨⟨y, ⟨hy, hyF⟩, rfl⟩, _⟩
      refine ⟨?_, Set.mem_image_of_mem Ψ_punc hy⟩
      rw [Set.mem_preimage, hLift_left y hy]
      exact hyF

  
  
  
  let y_loop : ℝ → R3 := fun t => liftPunc (Φ (β₀ t))
  let r_loop : ℝ → ℝ := fun t => supNorm3 (y_loop t)
  have hCont_Φβ : ContinuousOn (fun t => Φ (β₀ t)) (Set.Icc (0 : ℝ) 1) :=
    hContΦ.comp hContβ hMapsβ
  have hCont_y : ContinuousOn y_loop (Set.Icc (0 : ℝ) 1) :=
    hCont_lift.comp hCont_Φβ (fun t ht => hDistβ t ht)
  have hCont_r : ContinuousOn r_loop (Set.Icc (0 : ℝ) 1) :=
    hCont_sup.comp_continuousOn hCont_y
  have hy_per : y_loop 0 = y_loop 1 := by dsimp only [y_loop]; rw [hLoopβ]
  have hr_per : r_loop 0 = r_loop 1 := by dsimp only [r_loop]; rw [hy_per]
  have hy_props : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Ψ_punc (y_loop t) = Φ (β₀ t) ∧ r_loop t ∈ Set.Icc r_lo r_hi := by
    intro t ht
    obtain ⟨hy_mem, hΨy, _⟩ := hLift_right (Φ (β₀ t)) (hDistβ t ht)
    exact ⟨hΨy, hy_mem⟩
  have hr_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < r_loop t :=
    fun t ht => lt_of_lt_of_le hr_lo (hy_props t ht).2.1

  let ω : ℝ → R3 := fun t => (r_loop t)⁻¹ • y_loop t
  have hCont_ω : ContinuousOn ω (Set.Icc (0 : ℝ) 1) :=
    (hCont_r.inv₀ (fun t ht => ne_of_gt (hr_pos t ht))).smul hCont_y
  have hLoop_ω : ω 0 = ω 1 := by dsimp only [ω]; rw [hy_per, hr_per]
  have hUnit_ω : ∀ t ∈ Set.Icc (0 : ℝ) 1, supNorm3 (ω t) = 1 := by
    intro t ht
    have hr_p := hr_pos t ht
    dsimp only [ω]
    rw [hSup_smul _ _ (inv_nonneg.mpr (le_of_lt hr_p))]
    exact inv_mul_cancel₀ (ne_of_gt hr_p)

  
  
  
  have hUnif_ω : UniformContinuousOn ω (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hCont_ω
  obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hUnif_ω (1 / 4) (by norm_num)

  let M : ℕ := Nat.ceil (1 / δ) + 1
  have hM_pos_nat : 0 < M := Nat.succ_pos _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hM_step : 1 / (M : ℝ) < δ := by
    rw [div_lt_iff₀ hM_pos, ← div_lt_iff₀' hδ_pos]
    have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil (1 / δ)
    have hcast : (M : ℝ) = (Nat.ceil (1 / δ) : ℝ) + 1 := by
      dsimp only [M]; push_cast; rfl
    linarith

  let u_pt : ℕ → R3 := fun k => ω ((k : ℝ) / (M : ℝ))
  let ramp : ℕ → ℝ → ℝ := fun k t => max 0 (min 1 ((M : ℝ) * t - (k : ℝ)))
  let ℓ : ℝ → R3 := fun t =>
    u_pt 0 + ∑ k ∈ Finset.range M, ramp k t • (u_pt (k + 1) - u_pt k)

  have hCont_ℓ : Continuous ℓ := by
    refine continuous_const.add (continuous_finsetSum (Finset.range M) fun k _ => ?_)
    exact (continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_id).sub continuous_const))).smul continuous_const

  have hℓ_seg : ∀ (m : ℕ) (t : ℝ), m < M →
      (m : ℝ) ≤ (M : ℝ) * t → (M : ℝ) * t ≤ (m : ℝ) + 1 →
      ℓ t = (1 - ((M : ℝ) * t - (m : ℝ))) • u_pt m + ((M : ℝ) * t - (m : ℝ)) • u_pt (m + 1) := by
    intro m t hm hlo hhi
    set τ : ℝ := (M : ℝ) * t - (m : ℝ)
    have hSum_trunc : ∑ k ∈ Finset.range M, ramp k t • (u_pt (k + 1) - u_pt k) =
        ∑ k ∈ Finset.range (m + 1), ramp k t • (u_pt (k + 1) - u_pt k) := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
      intro k _ hkm1
      have hge : m + 1 ≤ k := by
        rw [Finset.mem_range] at hkm1; omega
      have hge_r : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hge
      have hramp0 : ramp k t = 0 := by
        dsimp only [ramp]
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [hramp0, zero_smul]
    have hSum_below : ∑ k ∈ Finset.range m, ramp k t • (u_pt (k + 1) - u_pt k) =
        u_pt m - u_pt 0 := by
      calc ∑ k ∈ Finset.range m, ramp k t • (u_pt (k + 1) - u_pt k)
          = ∑ k ∈ Finset.range m, (u_pt (k + 1) - u_pt k) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hle : k + 1 ≤ m := by
                rw [Finset.mem_range] at hk; omega
              have hle_r : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hle
              have hramp1 : ramp k t = 1 := by
                dsimp only [ramp]
                rw [min_eq_left (by linarith), max_eq_right zero_le_one]
              rw [hramp1, one_smul]
        _ = u_pt m - u_pt 0 := Finset.sum_range_sub u_pt m
    have hramp_m : ramp m t = τ := by
      dsimp only [ramp, τ]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    dsimp only [ℓ]
    rw [hSum_trunc, Finset.sum_range_succ, hSum_below, hramp_m]
    ext i
    change (u_pt 0) i + (((u_pt m) i - (u_pt 0) i) + τ * ((u_pt (m + 1)) i - (u_pt m) i)) =
      (1 - τ) * (u_pt m) i + τ * (u_pt (m + 1)) i
    ring

  have hCover_M : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ m : ℕ, m < M ∧ (m : ℝ) ≤ (M : ℝ) * t ∧ (M : ℝ) * t ≤ (m : ℝ) + 1 := by
    rintro t ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht1 with rfl | hlt1
    · refine ⟨M - 1, Nat.sub_lt hM_pos_nat zero_lt_one, ?_, ?_⟩
      · have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM_pos_nat
        linarith
      · have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM_pos_nat
        linarith
    · have hMt_nonneg : 0 ≤ (M : ℝ) * t := mul_nonneg (le_of_lt hM_pos) ht0
      have hMt_lt : (M : ℝ) * t < (M : ℝ) := by nlinarith
      let m : ℕ := (Int.floor ((M : ℝ) * t)).toNat
      have hfl_nonneg : 0 ≤ Int.floor ((M : ℝ) * t) := Int.floor_nonneg.mpr hMt_nonneg
      have hm_int : (m : ℤ) = Int.floor ((M : ℝ) * t) := Int.toNat_of_nonneg hfl_nonneg
      have hm_real : (m : ℝ) = (Int.floor ((M : ℝ) * t) : ℝ) := by exact_mod_cast hm_int
      have hfl_lt : Int.floor ((M : ℝ) * t) < (M : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hMt_lt)
      have hm_lt : m < M := by omega
      refine ⟨m, hm_lt, ?_, ?_⟩
      · rw [hm_real]; exact Int.floor_le _
      · rw [hm_real]; exact le_of_lt (Int.lt_floor_add_one _)

  have hℓ_zero : ℓ 0 = ω 0 := by
    rw [hℓ_seg 0 0 hM_pos_nat (by norm_num) (by norm_num)]
    simp [u_pt]
  have hℓ_one : ℓ 1 = ω 0 := by
    have hm : M - 1 < M := Nat.sub_lt hM_pos_nat zero_lt_one
    have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM_pos_nat
    rw [hℓ_seg (M - 1) 1 hm (by linarith) (by linarith)]
    have hτ1 : (M : ℝ) * 1 - ((M - 1 : ℕ) : ℝ) = 1 := by linarith
    have hm1 : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos_nat
    rw [hτ1, hm1, sub_self, zero_smul, zero_add, one_smul]
    dsimp only [u_pt]
    rw [div_self hM_ne, ← hLoop_ω]

  have hu_mem_Icc : ∀ k : ℕ, k ≤ M → (k : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    have hk_r : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
    exact ⟨div_nonneg (Nat.cast_nonneg k) (le_of_lt hM_pos), (div_le_one hM_pos).mpr hk_r⟩

  have hu_edge_lt : ∀ m : ℕ, m < M → ‖u_pt (m + 1) - u_pt m‖ < 1 / 4 := by
    intro m hm
    have hd : dist (((m + 1 : ℕ) : ℝ) / (M : ℝ)) ((m : ℝ) / (M : ℝ)) < δ := by
      rw [Real.dist_eq]
      have hdiff : ((m + 1 : ℕ) : ℝ) / (M : ℝ) - (m : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        push_cast; field_simp [hM_ne]; ring
      rw [hdiff, abs_of_pos (div_pos zero_lt_one hM_pos)]
      exact hM_step
    simpa only [dist_eq_norm, u_pt] using
      hδ_unif _ (hu_mem_Icc (m + 1) (by omega)) _ (hu_mem_Icc m (by omega)) hd

  have hω_sub_ℓ_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ω t - ℓ t‖ < 1 / 4 := by
    intro t ht
    obtain ⟨m, hm, hlo, hhi⟩ := hCover_M t ht
    set τ : ℝ := (M : ℝ) * t - (m : ℝ)
    have hτ0 : 0 ≤ τ := by dsimp only [τ]; linarith
    have hτ1 : τ ≤ 1 := by dsimp only [τ]; linarith
    have h1τ0 : 0 ≤ 1 - τ := by linarith
    rw [hℓ_seg m t hm hlo hhi]
    have hd_m : dist t ((m : ℝ) / (M : ℝ)) < δ := by
      rw [Real.dist_eq]
      have hsub : t - (m : ℝ) / (M : ℝ) = τ / (M : ℝ) := by
        dsimp only [τ]; field_simp [hM_ne]
      rw [hsub, abs_of_nonneg (div_nonneg hτ0 (le_of_lt hM_pos))]
      have hle : τ / (M : ℝ) ≤ 1 / (M : ℝ) :=
        div_le_div_of_nonneg_right hτ1 (le_of_lt hM_pos)
      exact lt_of_le_of_lt hle hM_step
    have hd_m1 : dist t (((m + 1 : ℕ) : ℝ) / (M : ℝ)) < δ := by
      rw [Real.dist_eq, abs_sub_comm]
      have hsub : ((m + 1 : ℕ) : ℝ) / (M : ℝ) - t = (1 - τ) / (M : ℝ) := by
        dsimp only [τ]; push_cast; field_simp [hM_ne]; ring
      rw [hsub, abs_of_nonneg (div_nonneg h1τ0 (le_of_lt hM_pos))]
      have hle : (1 - τ) / (M : ℝ) ≤ 1 / (M : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_pos)
      exact lt_of_le_of_lt hle hM_step
    have hn_m : ‖ω t - u_pt m‖ < 1 / 4 := by
      simpa only [dist_eq_norm, u_pt] using hδ_unif t ht _ (hu_mem_Icc m (by omega)) hd_m
    have hn_m1 : ‖ω t - u_pt (m + 1)‖ < 1 / 4 := by
      simpa only [dist_eq_norm, u_pt] using hδ_unif t ht _ (hu_mem_Icc (m + 1) (by omega)) hd_m1
    have hSplit : ω t - ((1 - τ) • u_pt m + τ • u_pt (m + 1)) =
        (1 - τ) • (ω t - u_pt m) + τ • (ω t - u_pt (m + 1)) := by
      ext i
      change (ω t) i - ((1 - τ) * (u_pt m) i + τ * (u_pt (m + 1)) i) =
        (1 - τ) * ((ω t) i - (u_pt m) i) + τ * ((ω t) i - (u_pt (m + 1)) i)
      ring
    rw [hSplit]
    let B_max : ℝ := max ‖ω t - u_pt m‖ ‖ω t - u_pt (m + 1)‖
    have hB_lt : B_max < 1 / 4 := max_lt hn_m hn_m1
    calc ‖(1 - τ) • (ω t - u_pt m) + τ • (ω t - u_pt (m + 1))‖
        ≤ ‖(1 - τ) • (ω t - u_pt m)‖ + ‖τ • (ω t - u_pt (m + 1))‖ := norm_add_le _ _
      _ = (1 - τ) * ‖ω t - u_pt m‖ + τ * ‖ω t - u_pt (m + 1)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1τ0, Real.norm_of_nonneg hτ0]
      _ ≤ (1 - τ) * B_max + τ * B_max :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1τ0)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hτ0)
      _ = B_max := by ring
      _ < 1 / 4 := hB_lt

  let Q_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let v_chord : ℝ × ℝ → R3 := fun p => (1 - p.1) • ω p.2 + p.1 • ℓ p.2
  have hCont_v : ContinuousOn v_chord Q_sq :=
    ((continuousOn_const.sub continuous_fst.continuousOn).smul
      (hCont_ω.comp continuous_snd.continuousOn fun _ hp => hp.2)).add
      (continuous_fst.continuousOn.smul (hCont_ℓ.comp continuous_snd).continuousOn)
  have hv_sup_gt : ∀ p ∈ Q_sq, 3 / 4 < supNorm3 (v_chord p) := by
    rintro ⟨s, t⟩ ⟨⟨hs0, _⟩, ht⟩
    have hdiff : ω t - v_chord (s, t) = s • (ω t - ℓ t) := by
      dsimp only [v_chord]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hnorm_lt : ‖ω t - v_chord (s, t)‖ < 1 / 4 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hs0]
      have hlt := hω_sub_ℓ_lt t ht
      have hnn := norm_nonneg (ω t - ℓ t)
      nlinarith
    have htri := hSup_tri (ω t) (v_chord (s, t))
    rw [hUnit_ω t ht] at htri
    linarith

  let Ω₁ : ℝ × ℝ → R3 := fun p => (supNorm3 (v_chord p))⁻¹ • v_chord p
  let ω₁ : ℝ → R3 := fun t => Ω₁ (1, t)
  have hCont_Ω₁ : ContinuousOn Ω₁ Q_sq :=
    ((hCont_sup.comp_continuousOn hCont_v).inv₀
      (fun p hp => ne_of_gt (lt_trans (by norm_num) (hv_sup_gt p hp)))).smul hCont_v
  have hCont_ω₁ : ContinuousOn ω₁ (Set.Icc (0 : ℝ) 1) :=
    hCont_Ω₁.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩)
  have hUnit_Ω₁ : ∀ p ∈ Q_sq, supNorm3 (Ω₁ p) = 1 := by
    intro p hp
    have hpos : 0 < supNorm3 (v_chord p) := lt_trans (by norm_num) (hv_sup_gt p hp)
    dsimp only [Ω₁]
    rw [hSup_smul _ _ (inv_nonneg.mpr (le_of_lt hpos))]
    exact inv_mul_cancel₀ (ne_of_gt hpos)
  have hv_zero : ∀ s : ℝ, v_chord (s, 0) = ω 0 := by
    intro s
    dsimp only [v_chord]
    rw [hℓ_zero, sub_smul, one_smul, sub_add_cancel]
  have hv_one : ∀ s : ℝ, v_chord (s, 1) = ω 0 := by
    intro s
    dsimp only [v_chord]
    rw [← hLoop_ω, hℓ_one, sub_smul, one_smul, sub_add_cancel]
  have hPer_Ω₁ : ∀ s : ℝ, Ω₁ (s, 0) = Ω₁ (s, 1) := by
    intro s
    dsimp only [Ω₁]
    rw [hv_zero s, hv_one s]
  have hLoop_ω₁ : ω₁ 0 = ω₁ 1 := hPer_Ω₁ 1
  have hΩ₁_start : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ω₁ (0, t) = ω t := by
    intro t ht
    have hv0 : v_chord (0, t) = ω t := by simp [v_chord]
    dsimp only [Ω₁]
    rw [hv0, hUnit_ω t ht, inv_one, one_smul]

  
  let B₀ : Finset ℝ := (Finset.range M).image (fun m => (u_pt m) 0)
  obtain ⟨a₀, ha₀_sdiff⟩ :=
    ((Set.Ioo_infinite (by norm_num : (-1 / 2 : ℝ) < 1 / 2)).sdiff B₀.finite_toSet).nonempty
  rcases ha₀_sdiff with ⟨ha₀_Ioo, ha₀_notB₀⟩
  let B₁ : Finset ℝ := (Finset.range M).image (fun m =>
    (u_pt m) 1 + ((u_pt (m + 1)) 1 - (u_pt m) 1) * (a₀ - (u_pt m) 0) /
      ((u_pt (m + 1)) 0 - (u_pt m) 0))
  obtain ⟨a₁, ha₁_sdiff⟩ :=
    ((Set.Ioo_infinite (by norm_num : (-1 / 2 : ℝ) < 1 / 2)).sdiff B₁.finite_toSet).nonempty
  rcases ha₁_sdiff with ⟨ha₁_Ioo, ha₁_notB₁⟩
  have ha₀_abs : |a₀| < 1 / 2 := abs_lt.mpr ⟨by linarith [ha₀_Ioo.1], ha₀_Ioo.2⟩
  have ha₁_abs : |a₁| < 1 / 2 := abs_lt.mpr ⟨by linarith [ha₁_Ioo.1], ha₁_Ioo.2⟩

  let p_miss : R3 := BraidClosure.mkR3 a₀ a₁ 1
  have hAvoid_ω₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ω₁ t ≠ p_miss := by
    intro t ht hHit
    obtain ⟨m, hm, hlo, hhi⟩ := hCover_M t ht
    set τ : ℝ := (M : ℝ) * t - (m : ℝ)
    have hτ0 : 0 ≤ τ := by dsimp only [τ]; linarith
    have hτ1 : τ ≤ 1 := by dsimp only [τ]; linarith
    have h1τ0 : 0 ≤ 1 - τ := by linarith
    have hv1 : v_chord (1, t) = ℓ t := by simp [v_chord]
    set L : ℝ := supNorm3 (ℓ t)
    have hL_gt : 3 / 4 < L := by
      have := hv_sup_gt (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩
      rwa [hv1] at this
    have hL_pos : 0 < L := lt_trans (by norm_num) hL_gt
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hu_m_unit : supNorm3 (u_pt m) = 1 := hUnit_ω _ (hu_mem_Icc m (by omega))
    have hu_m1_unit : supNorm3 (u_pt (m + 1)) = 1 := hUnit_ω _ (hu_mem_Icc (m + 1) (by omega))
    have hℓ_eq : ℓ t = (1 - τ) • u_pt m + τ • u_pt (m + 1) := hℓ_seg m t hm hlo hhi
    have hL_le1 : L ≤ 1 := by
      dsimp only [L]
      rw [hSup_le_iff]
      intro i
      rw [hℓ_eq]
      have him : |(u_pt m) i| ≤ 1 := (hSup_le_iff (u_pt m) 1).mp (le_of_eq hu_m_unit) i
      have him1 : |(u_pt (m + 1)) i| ≤ 1 :=
        (hSup_le_iff (u_pt (m + 1)) 1).mp (le_of_eq hu_m1_unit) i
      calc |((1 - τ) • u_pt m + τ • u_pt (m + 1)) i|
          = |(1 - τ) * (u_pt m) i + τ * (u_pt (m + 1)) i| := rfl
        _ ≤ |(1 - τ) * (u_pt m) i| + |τ * (u_pt (m + 1)) i| := abs_add_le _ _
        _ = (1 - τ) * |(u_pt m) i| + τ * |(u_pt (m + 1)) i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1τ0, abs_of_nonneg hτ0]
        _ ≤ (1 - τ) * 1 + τ * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left him h1τ0)
                (mul_le_mul_of_nonneg_left him1 hτ0)
        _ = 1 := by ring
    have hℓ_smul : ℓ t = L • p_miss := by
      have hω1_def : L⁻¹ • ℓ t = p_miss := by
        dsimp only [ω₁, Ω₁] at hHit
        rwa [hv1] at hHit
      calc ℓ t = L • (L⁻¹ • ℓ t) := (smul_inv_smul₀ hL_ne (ℓ t)).symm
        _ = L • p_miss := by rw [hω1_def]
    have hℓ0 : (ℓ t) 0 = L * a₀ := by rw [hℓ_smul]; rfl
    have hℓ1 : (ℓ t) 1 = L * a₁ := by rw [hℓ_smul]; rfl
    have hℓ2 : (ℓ t) 2 = L := by rw [hℓ_smul]; change L * 1 = L; ring
    have hℓ0_abs : |(ℓ t) 0| < 1 / 2 := by
      rw [hℓ0, abs_mul, abs_of_pos hL_pos]
      nlinarith [abs_nonneg a₀]
    have hℓ1_abs : |(ℓ t) 1| < 1 / 2 := by
      rw [hℓ1, abs_mul, abs_of_pos hL_pos]
      nlinarith [abs_nonneg a₁]
    have hForce_top : ∀ z : R3, supNorm3 z = 1 → ‖ℓ t - z‖ < 1 / 4 → z 2 = 1 := by
      intro z hz_unit hdist
      have hc0 : |(ℓ t - z) 0| < 1 / 4 := lt_of_le_of_lt (hCoord_le_norm (ℓ t - z) 0) hdist
      have hc1 : |(ℓ t - z) 1| < 1 / 4 := lt_of_le_of_lt (hCoord_le_norm (ℓ t - z) 1) hdist
      have hc2 : |(ℓ t - z) 2| < 1 / 4 := lt_of_le_of_lt (hCoord_le_norm (ℓ t - z) 2) hdist
      have hz0_lt : |z 0| < 1 := by
        have htri : |z 0| ≤ |(ℓ t) 0| + |(ℓ t - z) 0| := by
          calc |z 0| = |(ℓ t) 0 - (ℓ t - z) 0| := by
                congr 1; change z 0 = (ℓ t) 0 - ((ℓ t) 0 - z 0); ring
            _ ≤ |(ℓ t) 0| + |(ℓ t - z) 0| := abs_sub _ _
        linarith
      have hz1_lt : |z 1| < 1 := by
        have htri : |z 1| ≤ |(ℓ t) 1| + |(ℓ t - z) 1| := by
          calc |z 1| = |(ℓ t) 1 - (ℓ t - z) 1| := by
                congr 1; change z 1 = (ℓ t) 1 - ((ℓ t) 1 - z 1); ring
            _ ≤ |(ℓ t) 1| + |(ℓ t - z) 1| := abs_sub _ _
        linarith
      have hz2_pos : 0 < z 2 := by
        have hc2' : (ℓ t) 2 - z 2 < 1 / 4 := (abs_lt.mp hc2).2
        linarith
      have hz_sup : max (|z 0|) (max (|z 1|) (|z 2|)) = 1 := hz_unit
      rcases max_choice (|z 0|) (max (|z 1|) (|z 2|)) with h0 | h12
      · rw [h0] at hz_sup; linarith
      · rw [h12] at hz_sup
        rcases max_choice (|z 1|) (|z 2|) with h1 | h2
        · rw [h1] at hz_sup; linarith
        · rw [h2, abs_of_pos hz2_pos] at hz_sup; exact hz_sup
    have hedge := hu_edge_lt m hm
    have hdist_m : ‖ℓ t - u_pt m‖ < 1 / 4 := by
      have hsub : ℓ t - u_pt m = τ • (u_pt (m + 1) - u_pt m) := by
        rw [hℓ_eq]
        ext i
        change ((1 - τ) * (u_pt m) i + τ * (u_pt (m + 1)) i) - (u_pt m) i =
          τ * ((u_pt (m + 1)) i - (u_pt m) i)
        ring
      rw [hsub, norm_smul, Real.norm_of_nonneg hτ0]
      nlinarith [norm_nonneg (u_pt (m + 1) - u_pt m)]
    have hdist_m1 : ‖ℓ t - u_pt (m + 1)‖ < 1 / 4 := by
      have hsub : ℓ t - u_pt (m + 1) = -((1 - τ) • (u_pt (m + 1) - u_pt m)) := by
        rw [hℓ_eq]
        ext i
        change ((1 - τ) * (u_pt m) i + τ * (u_pt (m + 1)) i) - (u_pt (m + 1)) i =
          -((1 - τ) * ((u_pt (m + 1)) i - (u_pt m) i))
        ring
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg h1τ0]
      nlinarith [norm_nonneg (u_pt (m + 1) - u_pt m)]
    have hum2 : (u_pt m) 2 = 1 := hForce_top (u_pt m) hu_m_unit hdist_m
    have hum12 : (u_pt (m + 1)) 2 = 1 := hForce_top (u_pt (m + 1)) hu_m1_unit hdist_m1
    have hL_eq1 : L = 1 := by
      rw [← hℓ2, hℓ_eq]
      change (1 - τ) * (u_pt m) 2 + τ * (u_pt (m + 1)) 2 = 1
      rw [hum2, hum12]
      ring
    have hx_eq : a₀ - (u_pt m) 0 = τ * ((u_pt (m + 1)) 0 - (u_pt m) 0) := by
      have h0_val : (1 - τ) * (u_pt m) 0 + τ * (u_pt (m + 1)) 0 = a₀ := by
        calc (1 - τ) * (u_pt m) 0 + τ * (u_pt (m + 1)) 0
            = (ℓ t) 0 := by rw [hℓ_eq]; rfl
          _ = L * a₀ := hℓ0
          _ = a₀ := by rw [hL_eq1, one_mul]
      linarith
    have hy_eq : a₁ = (u_pt m) 1 + τ * ((u_pt (m + 1)) 1 - (u_pt m) 1) := by
      have h1_val : (1 - τ) * (u_pt m) 1 + τ * (u_pt (m + 1)) 1 = a₁ := by
        calc (1 - τ) * (u_pt m) 1 + τ * (u_pt (m + 1)) 1
            = (ℓ t) 1 := by rw [hℓ_eq]; rfl
          _ = L * a₁ := hℓ1
          _ = a₁ := by rw [hL_eq1, one_mul]
      linarith
    by_cases hdx : (u_pt (m + 1)) 0 - (u_pt m) 0 = 0
    · rw [hdx, mul_zero] at hx_eq
      have ha₀_eq : a₀ = (u_pt m) 0 := by linarith
      exact ha₀_notB₀ (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, ha₀_eq.symm⟩))
    · have hτ_div : τ = (a₀ - (u_pt m) 0) / ((u_pt (m + 1)) 0 - (u_pt m) 0) :=
        (eq_div_iff hdx).mpr (by linarith)
      have ha₁_in : (u_pt m) 1 + ((u_pt (m + 1)) 1 - (u_pt m) 1) * (a₀ - (u_pt m) 0) /
          ((u_pt (m + 1)) 0 - (u_pt m) 0) = a₁ := by
        rw [hy_eq, hτ_div]
        ring
      exact ha₁_notB₁ (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, ha₁_in⟩))

  
  
  
  let rho1 : ℝ → ℝ → ℝ := fun a u => max ((u - a) / (1 - a)) ((a - u) / (1 + a))
  have hRho_props : ∀ a : ℝ, |a| < 1 / 2 →
      (∀ u : ℝ, 0 ≤ rho1 a u) ∧
      (∀ u : ℝ, rho1 a u ≤ 0 → u = a) ∧
      (∀ u : ℝ, rho1 a u ≤ 1 ↔ |u| ≤ 1) ∧
      (∀ u : ℝ, rho1 a u = 1 ↔ |u| = 1) ∧
      (∀ (c u : ℝ), 0 ≤ c → rho1 a (a + c * (u - a)) = c * rho1 a u) := by
    intro a ha_abs
    rcases abs_lt.mp ha_abs with ⟨ha_lo, ha_hi⟩
    have h1ma : 0 < 1 - a := by linarith
    have h1pa : 0 < 1 + a := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u
      rcases le_total a u with hau | hua
      · exact le_trans (div_nonneg (by linarith) (le_of_lt h1ma)) (le_max_left _ _)
      · exact le_trans (div_nonneg (by linarith) (le_of_lt h1pa)) (le_max_right _ _)
    · intro u hle0
      have h1 : (u - a) / (1 - a) ≤ 0 := le_trans (le_max_left _ _) hle0
      have h2 : (a - u) / (1 + a) ≤ 0 := le_trans (le_max_right _ _) hle0
      have hu_le : u - a ≤ 0 := by
        have := (div_le_iff₀ h1ma).mp (show (u - a) / (1 - a) ≤ 0 from h1)
        linarith
      have ha_le : a - u ≤ 0 := by
        have := (div_le_iff₀ h1pa).mp (show (a - u) / (1 + a) ≤ 0 from h2)
        linarith
      linarith
    · intro u
      dsimp only [rho1]
      rw [max_le_iff, div_le_one h1ma, div_le_one h1pa, abs_le]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
             fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    · intro u
      constructor
      · intro heq1
        dsimp only [rho1] at heq1
        rcases max_choice ((u - a) / (1 - a)) ((a - u) / (1 + a)) with hL | hR
        · rw [hL] at heq1
          have hu1 : u - a = 1 - a := (div_eq_one_iff_eq (ne_of_gt h1ma)).mp heq1
          have hu_eq : u = 1 := by linarith
          rw [hu_eq, abs_one]
        · rw [hR] at heq1
          have hu1 : a - u = 1 + a := (div_eq_one_iff_eq (ne_of_gt h1pa)).mp heq1
          have hu_eq : u = -1 := by linarith
          rw [hu_eq, abs_neg, abs_one]
      · intro habs1
        dsimp only [rho1]
        rcases eq_or_eq_neg_of_abs_eq habs1 with rfl | rfl
        · rw [div_self (ne_of_gt h1ma)]
          exact max_eq_left (le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h1pa)) zero_le_one)
        · have hsub : a - (-1 : ℝ) = 1 + a := by ring
          rw [hsub, div_self (ne_of_gt h1pa)]
          exact max_eq_right (le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h1ma)) zero_le_one)
    · intro c u hc
      dsimp only [rho1]
      have he1 : (a + c * (u - a) - a) / (1 - a) = c * ((u - a) / (1 - a)) := by ring
      have he2 : (a - (a + c * (u - a))) / (1 + a) = c * ((a - u) / (1 + a)) := by ring
      rw [he1, he2, mul_max_of_nonneg _ _ hc]

  obtain ⟨hRho0_nn, hRho0_zero, hRho0_le1, hRho0_eq1, hRho0_hom⟩ := hRho_props a₀ ha₀_abs
  obtain ⟨_, hRho1_zero, hRho1_le1, hRho1_eq1, hRho1_hom⟩ := hRho_props a₁ ha₁_abs

  let mu_xy : R3 → ℝ := fun x => max (rho1 a₀ (x 0)) (rho1 a₁ (x 1))
  let lam_g : R3 → ℝ := fun x => min 1 (max (mu_xy x) (1 - x 2))
  have hCont_mu : Continuous mu_xy :=
    (((hCont_coord 0).sub continuous_const).div_const (1 - a₀) |>.max
      ((continuous_const.sub (hCont_coord 0)).div_const (1 + a₀))).max
    ((((hCont_coord 1).sub continuous_const).div_const (1 - a₁) |>.max
      ((continuous_const.sub (hCont_coord 1)).div_const (1 + a₁))))
  have hCont_lam : Continuous lam_g :=
    continuous_const.min (hCont_mu.max (continuous_const.sub (hCont_coord 2)))

  let S_punc : Set R3 := {x : R3 | supNorm3 x = 1 ∧ x ≠ p_miss}
  let C_cup : Set R3 := {y : R3 | supNorm3 y = 1 ∧ (y 2 = -1 ∨ max (|y 0|) (|y 1|) = 1)}

  have hLam_punc : ∀ x ∈ S_punc,
      (x ∈ C_cup → lam_g x = 1) ∧
      (x ∉ C_cup → x 2 = 1 ∧ lam_g x = mu_xy x ∧ 0 < mu_xy x ∧ mu_xy x ≤ 1) ∧
      0 < lam_g x := by
    rintro x ⟨hx_sup, hx_ne⟩
    have hx_le : ∀ i : Fin 3, |x i| ≤ 1 := (hSup_le_iff x 1).mp (le_of_eq hx_sup)
    have hCup_imp : x ∈ C_cup → lam_g x = 1 := by
      rintro ⟨_, hcase⟩
      dsimp only [lam_g]
      apply min_eq_left
      rcases hcase with hz_neg1 | hmax1
      · refine le_trans ?_ (le_max_right _ _)
        linarith
      · refine le_trans ?_ (le_max_left _ _)
        dsimp only [mu_xy]
        rcases max_choice (|x 0|) (|x 1|) with h0 | h1
        · rw [h0] at hmax1
          rw [(hRho0_eq1 (x 0)).mpr hmax1]
          exact le_max_left _ _
        · rw [h1] at hmax1
          rw [(hRho1_eq1 (x 1)).mpr hmax1]
          exact le_max_right _ _
    have hNotCup_imp : x ∉ C_cup → x 2 = 1 ∧ lam_g x = mu_xy x ∧ 0 < mu_xy x ∧ mu_xy x ≤ 1 := by
      intro hnc
      have hnot_or : ¬ (x 2 = -1 ∨ max (|x 0|) (|x 1|) = 1) := fun h => hnc ⟨hx_sup, h⟩
      rcases not_or.mp hnot_or with ⟨hx2_ne_neg1, hmax_ne1⟩
      have hmax_le1 : max (|x 0|) (|x 1|) ≤ 1 := max_le (hx_le 0) (hx_le 1)
      have hmax_lt1 : max (|x 0|) (|x 1|) < 1 := lt_of_le_of_ne hmax_le1 hmax_ne1
      have hx0_lt1 : |x 0| < 1 := lt_of_le_of_lt (le_max_left _ _) hmax_lt1
      have hx1_lt1 : |x 1| < 1 := lt_of_le_of_lt (le_max_right _ _) hmax_lt1
      have hx2_abs1 : |x 2| = 1 := by
        have hsup := hx_sup
        dsimp only [supNorm3] at hsup
        rcases max_choice (|x 0|) (max (|x 1|) (|x 2|)) with c0 | c12
        · rw [c0] at hsup; linarith
        · rw [c12] at hsup
          rcases max_choice (|x 1|) (|x 2|) with c1 | c2
          · rw [c1] at hsup; linarith
          · rwa [c2] at hsup
      have hx2_eq1 : x 2 = 1 := by
        rcases eq_or_eq_neg_of_abs_eq hx2_abs1 with h | h
        · exact h
        · exact absurd h hx2_ne_neg1
      have hmu_le1 : mu_xy x ≤ 1 :=
        max_le ((hRho0_le1 (x 0)).mpr (hx_le 0)) ((hRho1_le1 (x 1)).mpr (hx_le 1))
      have hmu_nn : 0 ≤ mu_xy x := le_trans (hRho0_nn (x 0)) (le_max_left _ _)
      have hmu_pos : 0 < mu_xy x := by
        rcases eq_or_lt_of_le hmu_nn with hzero | hpos
        · exfalso
          have hx0_eq : x 0 = a₀ := hRho0_zero (x 0) (by linarith [le_max_left (rho1 a₀ (x 0)) (rho1 a₁ (x 1))])
          have hx1_eq : x 1 = a₁ := hRho1_zero (x 1) (by linarith [le_max_right (rho1 a₀ (x 0)) (rho1 a₁ (x 1))])
          apply hx_ne
          ext i
          fin_cases i
          · exact hx0_eq
          · exact hx1_eq
          · exact hx2_eq1
        · exact hpos
      have hlam_eq : lam_g x = mu_xy x := by
        dsimp only [lam_g]
        rw [hx2_eq1, sub_self, max_eq_left hmu_nn, min_eq_right hmu_le1]
      exact ⟨hx2_eq1, hlam_eq, hmu_pos, hmu_le1⟩
    refine ⟨hCup_imp, hNotCup_imp, ?_⟩
    by_cases hc : x ∈ C_cup
    · rw [hCup_imp hc]; exact zero_lt_one
    · obtain ⟨_, hlam_eq, hmu_pos, _⟩ := hNotCup_imp hc
      rwa [hlam_eq]

  let R_cup : ℝ × R3 → R3 := fun p =>
    let c := 1 - p.1 + p.1 * (lam_g p.2)⁻¹
    BraidClosure.mkR3 (a₀ + c * (p.2 0 - a₀)) (a₁ + c * (p.2 1 - a₁)) (p.2 2)
  let F_ret : ℝ × R3 → R3 := fun p =>
    let y := R_cup (min 1 (3 * p.1), p.2)
    let α := max 0 (min 1 (3 * p.1 - 1))
    let β := max 0 (3 * p.1 - 2)
    BraidClosure.mkR3 ((1 - β) * y 0) ((1 - β) * y 1) ((1 - α) * y 2 - α)

  have hCont_Fret : ContinuousOn F_ret (Set.Icc (0 : ℝ) 1 ×ˢ S_punc) := by
    let dom := Set.Icc (0 : ℝ) 1 ×ˢ S_punc
    have hInv : ContinuousOn (fun p : ℝ × R3 => (lam_g p.2)⁻¹) dom :=
      (hCont_lam.comp continuous_snd).continuousOn.inv₀
        (fun p hp => ne_of_gt (hLam_punc p.2 hp.2).2.2)
    have hσ1 : ContinuousOn (fun p : ℝ × R3 => min (1 : ℝ) (3 * p.1)) dom :=
      (continuous_const.min (continuous_const.mul continuous_fst)).continuousOn
    have hα : ContinuousOn (fun p : ℝ × R3 => max (0 : ℝ) (min 1 (3 * p.1 - 1))) dom :=
      (continuous_const.max (continuous_const.min
        ((continuous_const.mul continuous_fst).sub continuous_const))).continuousOn
    have hβ : ContinuousOn (fun p : ℝ × R3 => max (0 : ℝ) (3 * p.1 - 2)) dom :=
      (continuous_const.max ((continuous_const.mul continuous_fst).sub continuous_const)).continuousOn
    have hc_fn : ContinuousOn (fun p : ℝ × R3 =>
        1 - min 1 (3 * p.1) + min 1 (3 * p.1) * (lam_g p.2)⁻¹) dom :=
      (continuousOn_const.sub hσ1).add (hσ1.mul hInv)
    have hy0 : ContinuousOn (fun p : ℝ × R3 =>
        a₀ + (1 - min 1 (3 * p.1) + min 1 (3 * p.1) * (lam_g p.2)⁻¹) * (p.2 0 - a₀)) dom :=
      continuousOn_const.add (hc_fn.mul (((hCont_coord 0).comp continuous_snd).continuousOn.sub continuousOn_const))
    have hy1 : ContinuousOn (fun p : ℝ × R3 =>
        a₁ + (1 - min 1 (3 * p.1) + min 1 (3 * p.1) * (lam_g p.2)⁻¹) * (p.2 1 - a₁)) dom :=
      continuousOn_const.add (hc_fn.mul (((hCont_coord 1).comp continuous_snd).continuousOn.sub continuousOn_const))
    have hy2 : ContinuousOn (fun p : ℝ × R3 => p.2 2) dom :=
      ((hCont_coord 2).comp continuous_snd).continuousOn
    exact hContOn_mkR3
      ((continuousOn_const.sub hβ).mul hy0)
      ((continuousOn_const.sub hβ).mul hy1)
      (((continuousOn_const.sub hα).mul hy2).sub hα)

  have hRcup_props : ∀ x ∈ S_punc,
      (∀ σ ∈ Set.Icc (0 : ℝ) 1, supNorm3 (R_cup (σ, x)) = 1) ∧
      R_cup (1, x) ∈ C_cup ∧
      R_cup (0, x) = x := by
    intro x hx
    obtain ⟨hCup_imp, hNotCup_imp, _⟩ := hLam_punc x hx
    have hR0 : R_cup (0, x) = x := by
      ext i
      fin_cases i <;> dsimp [R_cup, BraidClosure.mkR3] <;> ring
    by_cases hc : x ∈ C_cup
    · have hlam1 : lam_g x = 1 := hCup_imp hc
      have hId : ∀ σ : ℝ, R_cup (σ, x) = x := by
        intro σ
        ext i
        fin_cases i <;> dsimp [R_cup, BraidClosure.mkR3]
        · rw [hlam1, inv_one]; ring
        · rw [hlam1, inv_one]; ring
      refine ⟨fun σ _ => by rw [hId σ]; exact hx.1, ?_, hR0⟩
      rwa [hId 1]
    · obtain ⟨hx2_eq1, hlam_eq, hmu_pos, hmu_le1⟩ := hNotCup_imp hc
      have hmu_ne : mu_xy x ≠ 0 := ne_of_gt hmu_pos
      have hmu_R : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
          mu_xy (R_cup (σ, x)) = (1 - σ) * mu_xy x + σ := by
        rintro σ ⟨hσ0, hσ1⟩
        let c : ℝ := 1 - σ + σ * (lam_g x)⁻¹
        have hc_nn : 0 ≤ c := by
          dsimp only [c]; rw [hlam_eq]
          exact add_nonneg (by linarith) (mul_nonneg hσ0 (inv_nonneg.mpr (le_of_lt hmu_pos)))
        have hr0 : rho1 a₀ ((R_cup (σ, x)) 0) = c * rho1 a₀ (x 0) :=
          hRho0_hom c (x 0) hc_nn
        have hr1 : rho1 a₁ ((R_cup (σ, x)) 1) = c * rho1 a₁ (x 1) :=
          hRho1_hom c (x 1) hc_nn
        dsimp only [mu_xy]
        rw [hr0, hr1, ← mul_max_of_nonneg _ _ hc_nn]
        change c * mu_xy x = (1 - σ) * mu_xy x + σ
        dsimp only [c]
        rw [hlam_eq]
        field_simp [hmu_ne]
      have hSup_R : ∀ σ ∈ Set.Icc (0 : ℝ) 1, supNorm3 (R_cup (σ, x)) = 1 := by
        rintro σ hσ
        have hmu_val := hmu_R σ hσ
        have hmu_le : mu_xy (R_cup (σ, x)) ≤ 1 := by
          rw [hmu_val]; nlinarith [hσ.1, hσ.2]
        have hr0_le : |R_cup (σ, x) 0| ≤ 1 :=
          (hRho0_le1 _).mp (le_trans (le_max_left _ _) hmu_le)
        have hr1_le : |R_cup (σ, x) 1| ≤ 1 :=
          (hRho1_le1 _).mp (le_trans (le_max_right _ _) hmu_le)
        have hr2_eq : (R_cup (σ, x)) 2 = 1 := hx2_eq1
        dsimp only [supNorm3]
        rw [hr2_eq, abs_one, max_eq_right hr1_le, max_eq_right hr0_le]
      refine ⟨hSup_R, ⟨hSup_R 1 ⟨zero_le_one, le_rfl⟩, Or.inr ?_⟩, hR0⟩
      have hmu1 : mu_xy (R_cup (1, x)) = 1 := by
        rw [hmu_R 1 ⟨zero_le_one, le_rfl⟩]; ring
      dsimp only [mu_xy] at hmu1
      have hr0_le : |R_cup (1, x) 0| ≤ 1 :=
        (hRho0_le1 _).mp (by linarith [le_max_left (rho1 a₀ (R_cup (1, x) 0)) (rho1 a₁ (R_cup (1, x) 1))])
      have hr1_le : |R_cup (1, x) 1| ≤ 1 :=
        (hRho1_le1 _).mp (by linarith [le_max_right (rho1 a₀ (R_cup (1, x) 0)) (rho1 a₁ (R_cup (1, x) 1))])
      rcases max_choice (rho1 a₀ (R_cup (1, x) 0)) (rho1 a₁ (R_cup (1, x) 1)) with c0 | c1
      · rw [c0] at hmu1
        rw [(hRho0_eq1 _).mp hmu1]
        exact max_eq_left hr1_le
      · rw [c1] at hmu1
        rw [(hRho1_eq1 _).mp hmu1]
        exact max_eq_right hr0_le

  let q₀ : R3 := BraidClosure.mkR3 0 0 (-1)
  have hUnit_q₀ : supNorm3 q₀ = 1 := by
    dsimp only [supNorm3, q₀]
    change max (|(0 : ℝ)|) (max (|(0 : ℝ)|) (|(-1 : ℝ)|)) = 1
    norm_num

  have hFret_unit : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ S_punc, supNorm3 (F_ret (s, x)) = 1 := by
    rintro s ⟨hs0, hs1⟩ x hx
    obtain ⟨hSup_R, hCup_R1, _⟩ := hRcup_props x hx
    by_cases h13 : s ≤ 1 / 3
    · have hσ1 : min (1 : ℝ) (3 * s) = 3 * s := min_eq_right (by linarith)
      have hα0 : max (0 : ℝ) (min 1 (3 * s - 1)) = 0 :=
        max_eq_left (le_trans (min_le_right _ _) (by linarith))
      have hβ0 : max (0 : ℝ) (3 * s - 2) = 0 := max_eq_left (by linarith)
      have hEq : F_ret (s, x) = R_cup (3 * s, x) := by
        dsimp only [F_ret]
        rw [hσ1, hα0, hβ0]
        ext i; fin_cases i <;> dsimp [BraidClosure.mkR3] <;> ring
      rw [hEq]
      exact hSup_R (3 * s) ⟨by linarith, by linarith⟩
    · have hσ1 : min (1 : ℝ) (3 * s) = 1 := min_eq_left (by linarith)
      rcases hCup_R1 with ⟨hy_sup, hy_cases⟩
      set y := R_cup (1, x)
      have hy_le : ∀ i : Fin 3, |y i| ≤ 1 := (hSup_le_iff y 1).mp (le_of_eq hy_sup)
      by_cases h23 : s ≤ 2 / 3
      · have hα_eq : max (0 : ℝ) (min 1 (3 * s - 1)) = 3 * s - 1 := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have hβ0 : max (0 : ℝ) (3 * s - 2) = 0 := max_eq_left (by linarith)
        set α : ℝ := 3 * s - 1
        have hα0 : 0 ≤ α := by dsimp only [α]; linarith
        have h1α0 : 0 ≤ 1 - α := by dsimp only [α]; linarith
        have hz_le1 : |(1 - α) * y 2 - α| ≤ 1 := by
          rcases abs_le.mp (hy_le 2) with ⟨hy2_lo, hy2_hi⟩
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        dsimp only [F_ret]
        rw [hσ1, hα_eq, hβ0, sub_zero, one_mul, one_mul]
        dsimp only [supNorm3]
        change max (|y 0|) (max (|y 1|) (|(1 - α) * y 2 - α|)) = 1
        rcases hy_cases with hy2_neg1 | hmax_xy1
        · have hz_eq : (1 - α) * y 2 - α = -1 := by rw [hy2_neg1]; ring
          rw [hz_eq, abs_neg, abs_one, max_eq_right (hy_le 1), max_eq_right (hy_le 0)]
        · rw [← max_assoc, hmax_xy1, max_eq_left hz_le1]
      · have hα1 : max (0 : ℝ) (min 1 (3 * s - 1)) = 1 := by
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        have hβ_eq : max (0 : ℝ) (3 * s - 2) = 3 * s - 2 := max_eq_right (by linarith)
        set β : ℝ := 3 * s - 2
        have h1β0 : 0 ≤ 1 - β := by dsimp only [β]; linarith
        have h1β1 : 1 - β ≤ 1 := by dsimp only [β]; linarith
        have hx0_le : |(1 - β) * y 0| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg h1β0]; nlinarith [hy_le 0, abs_nonneg (y 0)]
        have hx1_le : |(1 - β) * y 1| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg h1β0]; nlinarith [hy_le 1, abs_nonneg (y 1)]
        dsimp only [F_ret]
        rw [hσ1, hα1, hβ_eq, sub_self, zero_mul, zero_sub]
        dsimp only [supNorm3]
        change max (|(1 - β) * y 0|) (max (|(1 - β) * y 1|) (|(-1 : ℝ)|)) = 1
        rw [abs_neg, abs_one, max_eq_right hx1_le, max_eq_right hx0_le]

  have hFret_zero : ∀ x ∈ S_punc, F_ret (0, x) = x := by
    intro x hx
    obtain ⟨_, _, hR0⟩ := hRcup_props x hx
    have h1 : min (1 : ℝ) (3 * (0 : ℝ)) = 0 := by norm_num
    have h2 : max (0 : ℝ) (min 1 (3 * (0 : ℝ) - 1)) = 0 := by norm_num
    have h3 : max (0 : ℝ) (3 * (0 : ℝ) - 2) = 0 := by norm_num
    dsimp only [F_ret]
    rw [h1, h2, h3, hR0]
    ext i; fin_cases i <;> dsimp [BraidClosure.mkR3] <;> ring

  have hFret_one : ∀ x ∈ S_punc, F_ret (1, x) = q₀ := by
    intro x _
    have h1 : min (1 : ℝ) (3 * (1 : ℝ)) = 1 := by norm_num
    have h2 : max (0 : ℝ) (min 1 (3 * (1 : ℝ) - 1)) = 1 := by norm_num
    have h3 : max (0 : ℝ) (3 * (1 : ℝ) - 2) = 1 := by norm_num
    dsimp only [F_ret, q₀]
    rw [h1, h2, h3]
    ext i; fin_cases i <;> dsimp [BraidClosure.mkR3] <;> ring

  
  
  
  have hω₁_punc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ω₁ t ∈ S_punc :=
    fun t ht => ⟨hUnit_Ω₁ (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩, hAvoid_ω₁ t ht⟩

  let Ω_full : ℝ × ℝ → R3 := fun p =>
    if p.1 ≤ 1 / 2 then Ω₁ (2 * p.1, p.2) else F_ret (2 * p.1 - 1, ω₁ p.2)
  let Q₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
  let Q₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hQ_union : Q_sq = Q₁ ∪ Q₂ := by
    ext ⟨s, t⟩
    simp only [Q_sq, Q₁, Q₂, Set.mem_prod, Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨⟨hs0, hs1⟩, ht⟩
      by_cases h : s ≤ 1 / 2
      · exact Or.inl ⟨⟨hs0, h⟩, ht⟩
      · exact Or.inr ⟨⟨le_of_not_ge h, hs1⟩, ht⟩
    · rintro (⟨⟨hs0, hs1⟩, ht⟩ | ⟨⟨hs0, hs1⟩, ht⟩)
      · exact ⟨⟨hs0, by linarith⟩, ht⟩
      · exact ⟨⟨by linarith, hs1⟩, ht⟩

  have hCont_Ωfull : ContinuousOn Ω_full Q_sq := by
    rw [hQ_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    · have hMaps1 : Set.MapsTo (fun p : ℝ × ℝ => (2 * p.1, p.2)) Q₁ Q_sq :=
        fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
      have hCont1 : ContinuousOn (fun p : ℝ × ℝ => Ω₁ (2 * p.1, p.2)) Q₁ :=
        hCont_Ω₁.comp
          ((continuousOn_const.mul continuous_fst.continuousOn).prodMk continuous_snd.continuousOn)
          hMaps1
      exact hCont1.congr fun p hp => by dsimp only [Ω_full]; simp only [hp.1.2, ↓reduceIte]
    · have hMaps2 : Set.MapsTo (fun p : ℝ × ℝ => (2 * p.1 - 1, ω₁ p.2)) Q₂
          (Set.Icc (0 : ℝ) 1 ×ˢ S_punc) :=
        fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hω₁_punc p.2 hp.2⟩
      have hCont2 : ContinuousOn (fun p : ℝ × ℝ => F_ret (2 * p.1 - 1, ω₁ p.2)) Q₂ :=
        hCont_Fret.comp
          (((continuousOn_const.mul continuous_fst.continuousOn).sub continuousOn_const).prodMk
            (hCont_ω₁.comp continuous_snd.continuousOn fun _ hp => hp.2))
          hMaps2
      refine hCont2.congr fun p hp => ?_
      dsimp only [Ω_full]
      by_cases hle : p.1 ≤ 1 / 2
      · have heq : p.1 = 1 / 2 := le_antisymm hle hp.1.1
        rw [heq]
        norm_num
        exact (hFret_zero (ω₁ p.2) (hω₁_punc p.2 hp.2)).symm
      · simp only [hle, ↓reduceIte]

  have hUnit_Ωfull : ∀ p ∈ Q_sq, supNorm3 (Ω_full p) = 1 := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
    dsimp only [Ω_full]
    by_cases hle : s ≤ 1 / 2
    · simp only [hle, ↓reduceIte]
      exact hUnit_Ω₁ (2 * s, t) ⟨⟨by linarith, by linarith⟩, ht⟩
    · simp only [hle, ↓reduceIte]
      exact hFret_unit (2 * s - 1) ⟨by linarith, by linarith⟩ (ω₁ t) (hω₁_punc t ht)

  have hPer_Ωfull : ∀ s : ℝ, Ω_full (s, 0) = Ω_full (s, 1) := by
    intro s
    dsimp only [Ω_full]
    by_cases hle : s ≤ 1 / 2
    · simp only [hle, ↓reduceIte, hPer_Ω₁ (2 * s)]
    · simp only [hle, ↓reduceIte, hLoop_ω₁]

  have hΩfull_start : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ω_full (0, t) = ω t := by
    intro t ht
    have h0le : (0 : ℝ) ≤ 1 / 2 := by norm_num
    dsimp only [Ω_full]
    simp only [h0le, ↓reduceIte, mul_zero]
    exact hΩ₁_start t ht

  have hΩfull_end : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ω_full (1, t) = q₀ := by
    intro t ht
    have h1nle : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    dsimp only [Ω_full]
    simp only [h1nle, ↓reduceIte]
    norm_num
    exact hFret_one (ω₁ t) (hω₁_punc t ht)

  let R_rad : ℝ × ℝ → ℝ := fun p => (1 - p.1) * r_loop p.2 + p.1 * r_loop 0
  let Y_shell : ℝ × ℝ → R3 := fun p => R_rad p • Ω_full p
  let H_out : ℝ × ℝ → (Fin n → ℝ) := fun p => Φ_inv (Ψ_punc (Y_shell p))
  let p₀ : Fin n → ℝ := Φ_inv (Ψ_punc (r_loop 0 • q₀))

  have hCont_R : ContinuousOn R_rad Q_sq :=
    ((continuousOn_const.sub continuous_fst.continuousOn).mul
      (hCont_r.comp continuous_snd.continuousOn fun _ hp => hp.2)).add
      (continuous_fst.continuousOn.mul continuousOn_const)
  have hCont_Y : ContinuousOn Y_shell Q_sq := hCont_R.smul hCont_Ωfull

  have hr0_Icc : r_loop 0 ∈ Set.Icc r_lo r_hi :=
    (hy_props 0 ⟨le_rfl, zero_le_one⟩).2
  have hR_Icc : ∀ p ∈ Q_sq, R_rad p ∈ Set.Icc r_lo r_hi := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
    rcases (hy_props t ht).2 with ⟨hrt_lo, hrt_hi⟩
    rcases hr0_Icc with ⟨hr0_lo, hr0_hi⟩
    have h1s0 : 0 ≤ 1 - s := by linarith
    dsimp only [R_rad]
    exact ⟨by nlinarith, by nlinarith⟩

  have hY_Ashell : ∀ p ∈ Q_sq, Y_shell p ∈ A_shell := by
    intro p hp
    rcases hR_Icc p hp with ⟨hR_lo, hR_hi⟩
    have hR_nn : 0 ≤ R_rad p := le_of_lt (lt_of_lt_of_le hr_lo hR_lo)
    change supNorm3 (R_rad p • Ω_full p) ∈ Set.Icc r_lo r_hi
    rw [hSup_smul _ _ hR_nn, hUnit_Ωfull p hp, mul_one]
    exact ⟨hR_lo, hR_hi⟩

  have hp₀_Ashell : r_loop 0 • q₀ ∈ A_shell := by
    rcases hr0_Icc with ⟨hr0_lo, hr0_hi⟩
    have hr0_nn : 0 ≤ r_loop 0 := le_of_lt (lt_of_lt_of_le hr_lo hr0_lo)
    change supNorm3 (r_loop 0 • q₀) ∈ Set.Icc r_lo r_hi
    rw [hSup_smul _ _ hr0_nn, hUnit_q₀, mul_one]
    exact ⟨hr0_lo, hr0_hi⟩

  refine ⟨H_out, p₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact hMaps_Φinv (hMaps_Ψ hp₀_Ashell)
  · exact hCont_Φinv.comp (hCont_Ψpunc.comp_continuousOn hCont_Y)
      (fun p hp => hMaps_Ψ (hY_Ashell p hp))
  · intro s hs t ht
    exact hMaps_Φinv (hMaps_Ψ (hY_Ashell (s, t) ⟨hs, ht⟩))
  · intro s _
    have hR_eq : R_rad (s, 0) = R_rad (s, 1) := by
      dsimp only [R_rad]; rw [hr_per]
    dsimp only [H_out, Y_shell]
    rw [hR_eq, hPer_Ωfull s]
  · intro t ht
    refine ⟨?_, ?_⟩
    · have hY0 : Y_shell (0, t) = y_loop t := by
        dsimp only [Y_shell, R_rad]
        rw [sub_zero, one_mul, zero_mul, add_zero, hΩfull_start t ht]
        exact smul_inv_smul₀ (ne_of_gt (hr_pos t ht)) (y_loop t)
      dsimp only [H_out]
      rw [hY0, (hy_props t ht).1]
      exact hΦ_inv_left (β₀ t) (hMapsβ ht)
    · have hY1 : Y_shell (1, t) = r_loop 0 • q₀ := by
        dsimp only [Y_shell, R_rad]
        rw [sub_self, zero_mul, zero_add, one_mul, hΩfull_end t ht]
      dsimp only [H_out, p₀]
      rw [hY1]


theorem pecs_kuhn_grid0_comb_disk2_and_perim : ∀ (G : ℕ), 1 ≤ G →
      ∃ (N₀ : ℕ)
        (vGrid : GridVert G → Fin N₀)
        (uOf : Fin N₀ → GridVert G)
        (pos₀ : Fin N₀ → ℝ × ℝ)
        (tris₀ : List (Finset (Fin N₀)))
        (cyc₀ : List (Fin N₀)),
        (∀ u : GridVert G, uOf (vGrid u) = u) ∧
        (∀ x : Fin N₀, vGrid (uOf x) = x) ∧
        (∀ u : GridVert G,
          pos₀ (vGrid u) = (-1 + (u.1.val : ℝ) / (G : ℝ), -1 + (u.2.val : ℝ) / (G : ℝ))) ∧
        IsCombDisk2 N₀ tris₀ ∧
        IsBdryCycleWalk2 N₀ tris₀ cyc₀ ∧
        (∀ x ∈ cyc₀, isGridBdryVert G (uOf x)) ∧
        (∀ (N_v : ℕ) (emb : Fin N₀ → Fin N_v) (geom2D : (Fin N_v → ℝ) →ₗ[ℝ] (ℝ × ℝ)),
          (∀ x : Fin N₀, geom2D (Pi.single (emb x) (1 : ℝ)) = pos₀ x) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            geom2D (polyCycleLoop (cyc₀.map emb) t) = sqPerimParam 1 (8 * t)) ∧
        (∀ f ∈ tris₀,
          (∀ x ∈ f, pos₀ x ∈ closedSquare2 1) ∧
          (∀ x ∈ f, ∀ y ∈ f,
            |(pos₀ x).1 - (pos₀ y).1| ≤ 1 / (G : ℝ) ∧
            |(pos₀ x).2 - (pos₀ y).2| ≤ 1 / (G : ℝ))) :=
by
  intro G hG
  let N₀ : ℕ := (2 * G + 1) * (2 * G + 1)
  have h2G_pos : 0 < 2 * G := by omega
  have h8G_pos : 0 < 8 * G := by omega
  have h8G_ge : 8 ≤ 8 * G := by omega
  have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG_ne : (G : ℝ) ≠ 0 := ne_of_gt hG_pos

  
  let eGrid : GridVert G ≃ Fin N₀ := finProdFinEquiv
  let vGrid : GridVert G → Fin N₀ := eGrid
  let uOf : Fin N₀ → GridVert G := eGrid.symm
  have hu_left : ∀ u : GridVert G, uOf (vGrid u) = u := eGrid.symm_apply_apply
  have hv_right : ∀ x : Fin N₀, vGrid (uOf x) = x := eGrid.apply_symm_apply
  have hInj_v : Function.Injective vGrid := eGrid.injective
  let pos₀ : Fin N₀ → ℝ × ℝ :=
    fun x => (-1 + ((uOf x).1.val : ℝ) / (G : ℝ), -1 + ((uOf x).2.val : ℝ) / (G : ℝ))
  have hpos₀_val : ∀ u : GridVert G,
      pos₀ (vGrid u) = (-1 + (u.1.val : ℝ) / (G : ℝ), -1 + (u.2.val : ℝ) / (G : ℝ)) := by
    intro u
    dsimp only [pos₀]
    rw [hu_left u]

  have hGridEq : ∀ {u₁ u₂ : GridVert G},
      u₁ = u₂ ↔ u₁.1.val = u₂.1.val ∧ u₁.2.val = u₂.2.val := by
    intro u₁ u₂
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1) (Fin.ext h2)

  have hModSucc : ∀ {n M : ℕ}, n < M →
      (n + 1) % M = if n + 1 = M then 0 else n + 1 := by
    intro n M hn
    split_ifs with hEq
    · rw [hEq, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)

  have hRTG_symm : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y, R x y → R y x) → ∀ a b, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro α R hSym a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hSym _ _ hstep)) ih

  have hPairSub : ∀ {a b : Fin N₀} {f : Finset (Fin N₀)},
      ({a, b} : Finset (Fin N₀)) ⊆ f ↔ a ∈ f ∧ b ∈ f := by
    intro a b f
    constructor
    · intro h; exact ⟨h (by simp), h (by simp)⟩
    · rintro ⟨ha, hb⟩ x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption

  have hPairEq : ∀ {a b c d : Fin N₀}, c ≠ d → ({a, b} : Finset (Fin N₀)) = {c, d} →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d hcd hEq
    have hc : c ∈ ({a, b} : Finset (Fin N₀)) := by rw [hEq]; simp
    have hd : d ∈ ({a, b} : Finset (Fin N₀)) := by rw [hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact absurd rfl hcd
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hcd

  have hSub3_card2 : ∀ {e : Finset (Fin N₀)} {a b c : Fin N₀},
      e ⊆ ({a, b, c} : Finset (Fin N₀)) → e.card = 2 →
      e = {a, b} ∨ e = {a, c} ∨ e = {b, c} := by
    intro e a b c hsub hcard
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hx : x ∈ ({a, b, c} : Finset (Fin N₀)) := hsub (by simp)
    have hy : y ∈ ({a, b, c} : Finset (Fin N₀)) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Finset.pair_comm _ _)
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact absurd rfl hxy

  
  let TriIdx : Type := (Fin (2 * G) × Fin (2 * G)) × Fin 2
  let M_tri : ℕ := (2 * G * (2 * G)) * 2
  let idxEquiv : TriIdx ≃ Fin M_tri :=
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv
  have hTriIdxEq : ∀ {t₁ t₂ : TriIdx},
      t₁ = t₂ ↔ t₁.1.1.val = t₂.1.1.val ∧ t₁.1.2.val = t₂.1.2.val ∧ t₁.2.val = t₂.2.val := by
    intro t₁ t₂
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h1, h2, h3⟩; exact Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)) (Fin.ext h3)

  let c₀₀ : Fin (2 * G) → Fin (2 * G) → GridVert G :=
    fun ix iy => (⟨ix.val, by omega⟩, ⟨iy.val, by omega⟩)
  let c₁₀ : Fin (2 * G) → Fin (2 * G) → GridVert G :=
    fun ix iy => (⟨ix.val + 1, by omega⟩, ⟨iy.val, by omega⟩)
  let c₀₁ : Fin (2 * G) → Fin (2 * G) → GridVert G :=
    fun ix iy => (⟨ix.val, by omega⟩, ⟨iy.val + 1, by omega⟩)
  let c₁₁ : Fin (2 * G) → Fin (2 * G) → GridVert G :=
    fun ix iy => (⟨ix.val + 1, by omega⟩, ⟨iy.val + 1, by omega⟩)
  let kuhnTri : TriIdx → Finset (Fin N₀) := fun t =>
    if t.2.val = 0 then
      {vGrid (c₀₀ t.1.1 t.1.2), vGrid (c₁₀ t.1.1 t.1.2), vGrid (c₁₁ t.1.1 t.1.2)}
    else
      {vGrid (c₀₀ t.1.1 t.1.2), vGrid (c₀₁ t.1.1 t.1.2), vGrid (c₁₁ t.1.1 t.1.2)}
  let tris₀ : List (Finset (Fin N₀)) :=
    (List.finRange M_tri).map (fun m => kuhnTri (idxEquiv.symm m))

  have hMem_tris₀ : ∀ f : Finset (Fin N₀), f ∈ tris₀ ↔ ∃ t : TriIdx, kuhnTri t = f := by
    intro f
    simp only [tris₀, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨idxEquiv.symm m, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨idxEquiv t, by rw [idxEquiv.symm_apply_apply]⟩

  have hLen_tris₀ : tris₀.length = 8 * G ^ 2 := by
    rw [List.length_map, List.length_finRange]
    dsimp only [M_tri]
    ring

  have hNe_tris₀ : tris₀ ≠ [] := by
    intro hNil
    have h0 : tris₀.length = 0 := by rw [hNil]; rfl
    rw [hLen_tris₀] at h0
    nlinarith

  have hMem_kuhnTri_val : ∀ (u : GridVert G) (t : TriIdx),
      vGrid u ∈ kuhnTri t ↔
        (t.2.val = 0 ∧
          ((u.1.val = t.1.1.val ∧ u.2.val = t.1.2.val) ∨
           (u.1.val = t.1.1.val + 1 ∧ u.2.val = t.1.2.val) ∨
           (u.1.val = t.1.1.val + 1 ∧ u.2.val = t.1.2.val + 1))) ∨
        (t.2.val = 1 ∧
          ((u.1.val = t.1.1.val ∧ u.2.val = t.1.2.val) ∨
           (u.1.val = t.1.1.val ∧ u.2.val = t.1.2.val + 1) ∨
           (u.1.val = t.1.1.val + 1 ∧ u.2.val = t.1.2.val + 1))) := by
    intro u t
    dsimp only [kuhnTri]
    have hb2 : t.2.val < 2 := t.2.isLt
    split_ifs with hb
    · simp only [Finset.mem_insert, Finset.mem_singleton, hInj_v.eq_iff, hGridEq,
        c₀₀, c₁₀, c₁₁, hb, show ¬ (0 = 1) by decide, true_and, false_and, or_false]
    · have hb1 : t.2.val = 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton, hInj_v.eq_iff, hGridEq,
        c₀₀, c₀₁, c₁₁, hb1, show ¬ (1 = 0) by decide, true_and, false_and, false_or]

  
  have hPos_sq : ∀ x : Fin N₀, pos₀ x ∈ closedSquare2 1 := by
    intro x
    have hx1_le : ((uOf x).1.val : ℝ) ≤ 2 * (G : ℝ) := by
      have hlt := (uOf x).1.isLt
      exact_mod_cast (show (uOf x).1.val ≤ 2 * G by omega)
    have hx2_le : ((uOf x).2.val : ℝ) ≤ 2 * (G : ℝ) := by
      have hlt := (uOf x).2.isLt
      exact_mod_cast (show (uOf x).2.val ≤ 2 * G by omega)
    have hd1_0 : 0 ≤ ((uOf x).1.val : ℝ) / (G : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hG_pos)
    have hd1_2 : ((uOf x).1.val : ℝ) / (G : ℝ) ≤ 2 :=
      (div_le_iff₀ hG_pos).mpr (by linarith)
    have hd2_0 : 0 ≤ ((uOf x).2.val : ℝ) / (G : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hG_pos)
    have hd2_2 : ((uOf x).2.val : ℝ) / (G : ℝ) ≤ 2 :=
      (div_le_iff₀ hG_pos).mpr (by linarith)
    dsimp only [closedSquare2, pos₀]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

  have hTri_box : ∀ (t : TriIdx), ∀ x ∈ kuhnTri t,
      t.1.1.val ≤ (uOf x).1.val ∧ (uOf x).1.val ≤ t.1.1.val + 1 ∧
      t.1.2.val ≤ (uOf x).2.val ∧ (uOf x).2.val ≤ t.1.2.val + 1 := by
    intro t x hx
    rw [← hv_right x, hMem_kuhnTri_val] at hx
    omega

  have hCellBounds : ∀ f ∈ tris₀,
      (∀ x ∈ f, pos₀ x ∈ closedSquare2 1) ∧
      (∀ x ∈ f, ∀ y ∈ f,
        |(pos₀ x).1 - (pos₀ y).1| ≤ 1 / (G : ℝ) ∧
        |(pos₀ x).2 - (pos₀ y).2| ≤ 1 / (G : ℝ)) := by
    intro f hf
    refine ⟨fun x _ => hPos_sq x, ?_⟩
    obtain ⟨t, rfl⟩ := (hMem_tris₀ f).mp hf
    intro x hx y hy
    have hbx := hTri_box t x hx
    have hby := hTri_box t y hy
    have hdx_lo : (uOf y).1.val ≤ (uOf x).1.val + 1 := by omega
    have hdx_hi : (uOf x).1.val ≤ (uOf y).1.val + 1 := by omega
    have hdy_lo : (uOf y).2.val ≤ (uOf x).2.val + 1 := by omega
    have hdy_hi : (uOf x).2.val ≤ (uOf y).2.val + 1 := by omega
    have hrx_lo : ((uOf y).1.val : ℝ) ≤ ((uOf x).1.val : ℝ) + 1 := by exact_mod_cast hdx_lo
    have hrx_hi : ((uOf x).1.val : ℝ) ≤ ((uOf y).1.val : ℝ) + 1 := by exact_mod_cast hdx_hi
    have hry_lo : ((uOf y).2.val : ℝ) ≤ ((uOf x).2.val : ℝ) + 1 := by exact_mod_cast hdy_lo
    have hry_hi : ((uOf x).2.val : ℝ) ≤ ((uOf y).2.val : ℝ) + 1 := by exact_mod_cast hdy_hi
    have habs_x : |((uOf x).1.val : ℝ) - ((uOf y).1.val : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have habs_y : |((uOf x).2.val : ℝ) - ((uOf y).2.val : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_⟩
    · have heq : (pos₀ x).1 - (pos₀ y).1 = (((uOf x).1.val : ℝ) - ((uOf y).1.val : ℝ)) / (G : ℝ) := by
        dsimp only [pos₀]; ring
      rw [heq, abs_div, abs_of_pos hG_pos]
      exact div_le_div_of_nonneg_right habs_x (le_of_lt hG_pos)
    · have heq : (pos₀ x).2 - (pos₀ y).2 = (((uOf x).2.val : ℝ) - ((uOf y).2.val : ℝ)) / (G : ℝ) := by
        dsimp only [pos₀]; ring
      rw [heq, abs_div, abs_of_pos hG_pos]
      exact div_le_div_of_nonneg_right habs_y (le_of_lt hG_pos)

  
  have hCard_kuhnTri : ∀ t : TriIdx, (kuhnTri t).card = 3 := by
    intro t
    dsimp only [kuhnTri]
    split_ifs with hb
    · have h01 : vGrid (c₀₀ t.1.1 t.1.2) ∉ ({vGrid (c₁₀ t.1.1 t.1.2), vGrid (c₁₁ t.1.1 t.1.2)} : Finset (Fin N₀)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, hInj_v.eq_iff, hGridEq, c₀₀, c₁₀, c₁₁]
        omega
      have h12 : vGrid (c₁₀ t.1.1 t.1.2) ∉ ({vGrid (c₁₁ t.1.1 t.1.2)} : Finset (Fin N₀)) := by
        simp only [Finset.mem_singleton, hInj_v.eq_iff, hGridEq, c₁₀, c₁₁]
        omega
      rw [Finset.card_insert_of_notMem h01, Finset.card_insert_of_notMem h12, Finset.card_singleton]
    · have h01 : vGrid (c₀₀ t.1.1 t.1.2) ∉ ({vGrid (c₀₁ t.1.1 t.1.2), vGrid (c₁₁ t.1.1 t.1.2)} : Finset (Fin N₀)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, hInj_v.eq_iff, hGridEq, c₀₀, c₀₁, c₁₁]
        omega
      have h12 : vGrid (c₀₁ t.1.1 t.1.2) ∉ ({vGrid (c₁₁ t.1.1 t.1.2)} : Finset (Fin N₀)) := by
        simp only [Finset.mem_singleton, hInj_v.eq_iff, hGridEq, c₀₁, c₁₁]
        omega
      rw [Finset.card_insert_of_notMem h01, Finset.card_insert_of_notMem h12, Finset.card_singleton]

  have hCard3_tris₀ : ∀ f ∈ tris₀, f.card = 3 := by
    intro f hf
    obtain ⟨t, rfl⟩ := (hMem_tris₀ f).mp hf
    exact hCard_kuhnTri t

  let sumX : Finset (Fin N₀) → ℕ := fun f => ∑ v ∈ f, (uOf v).1.val
  let sumY : Finset (Fin N₀) → ℕ := fun f => ∑ v ∈ f, (uOf v).2.val
  have hSums_kuhnTri : ∀ t : TriIdx,
      (t.2.val = 0 → sumX (kuhnTri t) = 3 * t.1.1.val + 2 ∧ sumY (kuhnTri t) = 3 * t.1.2.val + 1) ∧
      (t.2.val ≠ 0 → sumX (kuhnTri t) = 3 * t.1.1.val + 1 ∧ sumY (kuhnTri t) = 3 * t.1.2.val + 2) := by
    intro t
    constructor
    · intro hb
      have h01 : vGrid (c₀₀ t.1.1 t.1.2) ∉ ({vGrid (c₁₀ t.1.1 t.1.2), vGrid (c₁₁ t.1.1 t.1.2)} : Finset (Fin N₀)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, hInj_v.eq_iff, hGridEq, c₀₀, c₁₀, c₁₁]; omega
      have h12 : vGrid (c₁₀ t.1.1 t.1.2) ∉ ({vGrid (c₁₁ t.1.1 t.1.2)} : Finset (Fin N₀)) := by
        simp only [Finset.mem_singleton, hInj_v.eq_iff, hGridEq, c₁₀, c₁₁]; omega
      dsimp only [kuhnTri, sumX, sumY]
      rw [if_pos hb,
          Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
          Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
          hu_left, hu_left, hu_left]
      dsimp only [c₀₀, c₁₀, c₁₁]
      omega
    · intro hb
      have h01 : vGrid (c₀₀ t.1.1 t.1.2) ∉ ({vGrid (c₀₁ t.1.1 t.1.2), vGrid (c₁₁ t.1.1 t.1.2)} : Finset (Fin N₀)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, hInj_v.eq_iff, hGridEq, c₀₀, c₀₁, c₁₁]; omega
      have h12 : vGrid (c₀₁ t.1.1 t.1.2) ∉ ({vGrid (c₁₁ t.1.1 t.1.2)} : Finset (Fin N₀)) := by
        simp only [Finset.mem_singleton, hInj_v.eq_iff, hGridEq, c₀₁, c₁₁]; omega
      dsimp only [kuhnTri, sumX, sumY]
      rw [if_neg hb,
          Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
          Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
          hu_left, hu_left, hu_left]
      dsimp only [c₀₀, c₀₁, c₁₁]
      omega

  have hInj_kuhnTri : Function.Injective kuhnTri := by
    intro t₁ t₂ hEq
    have hx := congrArg sumX hEq
    have hy := congrArg sumY hEq
    have hb₁_lt : t₁.2.val < 2 := t₁.2.isLt
    have hb₂_lt : t₂.2.val < 2 := t₂.2.isLt
    rw [hTriIdxEq]
    by_cases hb₁ : t₁.2.val = 0 <;> by_cases hb₂ : t₂.2.val = 0
    · obtain ⟨hx₁, hy₁⟩ := (hSums_kuhnTri t₁).1 hb₁
      obtain ⟨hx₂, hy₂⟩ := (hSums_kuhnTri t₂).1 hb₂
      omega
    · obtain ⟨hx₁, _⟩ := (hSums_kuhnTri t₁).1 hb₁
      obtain ⟨hx₂, _⟩ := (hSums_kuhnTri t₂).2 hb₂
      omega
    · obtain ⟨hx₁, _⟩ := (hSums_kuhnTri t₁).2 hb₁
      obtain ⟨hx₂, _⟩ := (hSums_kuhnTri t₂).1 hb₂
      omega
    · obtain ⟨hx₁, hy₁⟩ := (hSums_kuhnTri t₁).2 hb₁
      obtain ⟨hx₂, hy₂⟩ := (hSums_kuhnTri t₂).2 hb₂
      omega

  have hNodup_tris₀ : tris₀.Nodup :=
    (List.nodup_finRange M_tri).map (hInj_kuhnTri.comp idxEquiv.symm.injective)

  
  have hVerts_univ : surf2Verts N₀ tris₀ = Finset.univ := by
    ext x
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    let u := uOf x
    have hx_eq : x = vGrid u := (hv_right x).symm
    let ix : Fin (2 * G) := ⟨min u.1.val (2 * G - 1), by omega⟩
    let iy : Fin (2 * G) := ⟨min u.2.val (2 * G - 1), by omega⟩
    have hu1 : u.1.val < 2 * G + 1 := u.1.isLt
    have hu2 : u.2.val < 2 * G + 1 := u.2.isLt
    by_cases hcase : u.1.val = ix.val ∧ u.2.val = iy.val + 1
    · refine ⟨kuhnTri ((ix, iy), ⟨1, by decide⟩), (hMem_tris₀ _).mpr ⟨_, rfl⟩, ?_⟩
      rw [hx_eq, hMem_kuhnTri_val]
      exact Or.inr ⟨rfl, Or.inr (Or.inl hcase)⟩
    · refine ⟨kuhnTri ((ix, iy), ⟨0, by decide⟩), (hMem_tris₀ _).mpr ⟨_, rfl⟩, ?_⟩
      rw [hx_eq, hMem_kuhnTri_val]
      refine Or.inl ⟨rfl, ?_⟩
      dsimp only [ix, iy] at hcase ⊢
      omega

  have hCard_verts : (surf2Verts N₀ tris₀).card = (2 * G + 1) * (2 * G + 1) := by
    rw [hVerts_univ, Finset.card_univ, Fintype.card_fin]

  
  let edgeH : Fin (2 * G) × Fin (2 * G + 1) → Finset (Fin N₀) :=
    fun p => {vGrid (⟨p.1.val, by omega⟩, p.2), vGrid (⟨p.1.val + 1, by omega⟩, p.2)}
  let edgeV : Fin (2 * G + 1) × Fin (2 * G) → Finset (Fin N₀) :=
    fun p => {vGrid (p.1, ⟨p.2.val, by omega⟩), vGrid (p.1, ⟨p.2.val + 1, by omega⟩)}
  let edgeD : Fin (2 * G) × Fin (2 * G) → Finset (Fin N₀) :=
    fun p => {vGrid (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩),
              vGrid (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩)}
  let E_H : Finset (Finset (Fin N₀)) := Finset.univ.image edgeH
  let E_V : Finset (Finset (Fin N₀)) := Finset.univ.image edgeV
  let E_D : Finset (Finset (Fin N₀)) := Finset.univ.image edgeD

  have hNe_edgeH : ∀ p : Fin (2 * G) × Fin (2 * G + 1),
      vGrid (⟨p.1.val, by omega⟩, p.2) ≠ vGrid (⟨p.1.val + 1, by omega⟩, p.2) := by
    intro p h; rw [hInj_v.eq_iff, hGridEq] at h; dsimp only at h; omega
  have hNe_edgeV : ∀ p : Fin (2 * G + 1) × Fin (2 * G),
      vGrid (p.1, ⟨p.2.val, by omega⟩) ≠ vGrid (p.1, ⟨p.2.val + 1, by omega⟩) := by
    intro p h; rw [hInj_v.eq_iff, hGridEq] at h; dsimp only at h; omega
  have hNe_edgeD : ∀ p : Fin (2 * G) × Fin (2 * G),
      vGrid (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩) ≠
        vGrid (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩) := by
    intro p h; rw [hInj_v.eq_iff, hGridEq] at h; dsimp only at h; omega

  have hSums_edgeH : ∀ p : Fin (2 * G) × Fin (2 * G + 1),
      sumX (edgeH p) = 2 * p.1.val + 1 ∧ sumY (edgeH p) = 2 * p.2.val := by
    intro p
    dsimp only [edgeH, sumX, sumY]
    rw [Finset.sum_pair (hNe_edgeH p), Finset.sum_pair (hNe_edgeH p), hu_left, hu_left]
    dsimp only
    omega
  have hSums_edgeV : ∀ p : Fin (2 * G + 1) × Fin (2 * G),
      sumX (edgeV p) = 2 * p.1.val ∧ sumY (edgeV p) = 2 * p.2.val + 1 := by
    intro p
    dsimp only [edgeV, sumX, sumY]
    rw [Finset.sum_pair (hNe_edgeV p), Finset.sum_pair (hNe_edgeV p), hu_left, hu_left]
    dsimp only
    omega
  have hSums_edgeD : ∀ p : Fin (2 * G) × Fin (2 * G),
      sumX (edgeD p) = 2 * p.1.val + 1 ∧ sumY (edgeD p) = 2 * p.2.val + 1 := by
    intro p
    dsimp only [edgeD, sumX, sumY]
    rw [Finset.sum_pair (hNe_edgeD p), Finset.sum_pair (hNe_edgeD p), hu_left, hu_left]
    dsimp only
    omega

  have hInj_edgeH : Function.Injective edgeH := by
    intro p₁ p₂ hEq
    have hx := congrArg sumX hEq; have hy := congrArg sumY hEq
    rw [(hSums_edgeH p₁).1, (hSums_edgeH p₂).1] at hx
    rw [(hSums_edgeH p₁).2, (hSums_edgeH p₂).2] at hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hInj_edgeV : Function.Injective edgeV := by
    intro p₁ p₂ hEq
    have hx := congrArg sumX hEq; have hy := congrArg sumY hEq
    rw [(hSums_edgeV p₁).1, (hSums_edgeV p₂).1] at hx
    rw [(hSums_edgeV p₁).2, (hSums_edgeV p₂).2] at hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hInj_edgeD : Function.Injective edgeD := by
    intro p₁ p₂ hEq
    have hx := congrArg sumX hEq; have hy := congrArg sumY hEq
    rw [(hSums_edgeD p₁).1, (hSums_edgeD p₂).1] at hx
    rw [(hSums_edgeD p₁).2, (hSums_edgeD p₂).2] at hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

  have hDisj_HV : Disjoint E_H E_V := by
    rw [Finset.disjoint_left]
    intro e heH heV
    obtain ⟨pH, _, rfl⟩ := Finset.mem_image.mp heH
    obtain ⟨pV, _, hEq⟩ := Finset.mem_image.mp heV
    have hx := congrArg sumX hEq
    rw [(hSums_edgeV pV).1, (hSums_edgeH pH).1] at hx
    omega
  have hDisj_HD : Disjoint E_H E_D := by
    rw [Finset.disjoint_left]
    intro e heH heD
    obtain ⟨pH, _, rfl⟩ := Finset.mem_image.mp heH
    obtain ⟨pD, _, hEq⟩ := Finset.mem_image.mp heD
    have hy := congrArg sumY hEq
    rw [(hSums_edgeD pD).2, (hSums_edgeH pH).2] at hy
    omega
  have hDisj_VD : Disjoint E_V E_D := by
    rw [Finset.disjoint_left]
    intro e heV heD
    obtain ⟨pV, _, rfl⟩ := Finset.mem_image.mp heV
    obtain ⟨pD, _, hEq⟩ := Finset.mem_image.mp heD
    have hx := congrArg sumX hEq
    rw [(hSums_edgeD pD).1, (hSums_edgeV pV).1] at hx
    omega

  have hEdges_eq : surf2Edges N₀ tris₀ = (E_H ∪ E_V) ∪ E_D := by
    ext e
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hcard, f, hf_mem, hsub⟩
      obtain ⟨t, rfl⟩ := (hMem_tris₀ f).mp hf_mem
      dsimp only [kuhnTri] at hsub
      split_ifs at hsub with hb
      · rcases hSub3_card2 hsub hcard with rfl | rfl | rfl
        · exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨(t.1.1, ⟨t.1.2.val, by omega⟩), Finset.mem_univ _, rfl⟩))
        · exact Or.inr (Finset.mem_image.mpr ⟨(t.1.1, t.1.2), Finset.mem_univ _, rfl⟩)
        · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨(⟨t.1.1.val + 1, by omega⟩, t.1.2), Finset.mem_univ _, rfl⟩))
      · rcases hSub3_card2 hsub hcard with rfl | rfl | rfl
        · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨(⟨t.1.1.val, by omega⟩, t.1.2), Finset.mem_univ _, rfl⟩))
        · exact Or.inr (Finset.mem_image.mpr ⟨(t.1.1, t.1.2), Finset.mem_univ _, rfl⟩)
        · exact Or.inl (Or.inl (Finset.mem_image.mpr ⟨(t.1.1, ⟨t.1.2.val + 1, by omega⟩), Finset.mem_univ _, rfl⟩))
    · rintro ((heH | heV) | heD)
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heH
        refine ⟨Finset.card_pair (hNe_edgeH p), ?_⟩
        by_cases hj : p.2.val < 2 * G
        · refine ⟨kuhnTri ((p.1, ⟨p.2.val, hj⟩), ⟨0, by decide⟩), (hMem_tris₀ _).mpr ⟨_, rfl⟩, ?_⟩
          rw [hPairSub, hMem_kuhnTri_val, hMem_kuhnTri_val]; dsimp only; omega
        · have hj_eq : p.2.val = 2 * G := by have := p.2.isLt; omega
          refine ⟨kuhnTri ((p.1, ⟨2 * G - 1, by omega⟩), ⟨1, by decide⟩), (hMem_tris₀ _).mpr ⟨_, rfl⟩, ?_⟩
          rw [hPairSub, hMem_kuhnTri_val, hMem_kuhnTri_val]; dsimp only; omega
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heV
        refine ⟨Finset.card_pair (hNe_edgeV p), ?_⟩
        by_cases hi : p.1.val < 2 * G
        · refine ⟨kuhnTri ((⟨p.1.val, hi⟩, p.2), ⟨1, by decide⟩), (hMem_tris₀ _).mpr ⟨_, rfl⟩, ?_⟩
          rw [hPairSub, hMem_kuhnTri_val, hMem_kuhnTri_val]; dsimp only; omega
        · have hi_eq : p.1.val = 2 * G := by have := p.1.isLt; omega
          refine ⟨kuhnTri ((⟨2 * G - 1, by omega⟩, p.2), ⟨0, by decide⟩), (hMem_tris₀ _).mpr ⟨_, rfl⟩, ?_⟩
          rw [hPairSub, hMem_kuhnTri_val, hMem_kuhnTri_val]; dsimp only; omega
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heD
        refine ⟨Finset.card_pair (hNe_edgeD p),
          kuhnTri ((p.1, p.2), ⟨0, by decide⟩), (hMem_tris₀ _).mpr ⟨_, rfl⟩, ?_⟩
        rw [hPairSub, hMem_kuhnTri_val, hMem_kuhnTri_val]; dsimp only; omega

  have hCard_edges :
      (surf2Edges N₀ tris₀).card =
        2 * G * (2 * G + 1) + (2 * G + 1) * (2 * G) + 2 * G * (2 * G) := by
    rw [hEdges_eq,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDisj_HD, hDisj_VD⟩),
        Finset.card_union_of_disjoint hDisj_HV,
        Finset.card_image_of_injective _ hInj_edgeH,
        Finset.card_image_of_injective _ hInj_edgeV,
        Finset.card_image_of_injective _ hInj_edgeD]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

  have hEuler : ((surf2Verts N₀ tris₀).card : ℤ) - ((surf2Edges N₀ tris₀).card : ℤ) +
      (tris₀.length : ℤ) = 1 := by
    rw [hCard_verts, hCard_edges, hLen_tris₀]
    push_cast
    ring

  
  have hMult_card : ∀ e : Finset (Fin N₀),
      (tris₀.filter (fun f => decide (e ⊆ f))).length =
        (Finset.univ.filter (fun t : TriIdx => e ⊆ kuhnTri t)).card := by
    intro e
    let L_m := (List.finRange M_tri).filter (fun m => decide (e ⊆ kuhnTri (idxEquiv.symm m)))
    have hlen_eq : (tris₀.filter (fun f => decide (e ⊆ f))).length = L_m.length := by
      dsimp only [tris₀, L_m]
      rw [List.filter_map, List.length_map]
      rfl
    rw [hlen_eq, ← List.toFinset_card_of_nodup ((List.nodup_finRange M_tri).filter _)]
    let S_tri := Finset.univ.filter (fun t : TriIdx => e ⊆ kuhnTri t)
    have hSetEq : L_m.toFinset = S_tri.image idxEquiv := by
      ext m
      simp only [L_m, S_tri, List.mem_toFinset, List.mem_filter, List.mem_finRange,
        decide_eq_true_iff, true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
      constructor
      · intro hm; exact ⟨idxEquiv.symm m, hm, idxEquiv.apply_symm_apply m⟩
      · rintro ⟨t, ht, rfl⟩; rwa [idxEquiv.symm_apply_apply]
    rw [hSetEq, Finset.card_image_of_injective _ idxEquiv.injective]

  have hMult_edgeH : ∀ p : Fin (2 * G) × Fin (2 * G + 1),
      ((p.2.val = 0 ∨ p.2.val = 2 * G) →
        (tris₀.filter (fun f => decide (edgeH p ⊆ f))).length = 1) ∧
      ((0 < p.2.val ∧ p.2.val < 2 * G) →
        (tris₀.filter (fun f => decide (edgeH p ⊆ f))).length = 2) := by
    intro p
    rw [hMult_card]
    constructor
    · rintro (hj0 | hj2G)
      · have hSet : Finset.univ.filter (fun t : TriIdx => edgeH p ⊆ kuhnTri t) =
            {((p.1, ⟨0, h2G_pos⟩), ⟨0, by decide⟩)} := by
          ext t
          have ht2 : t.1.2.val < 2 * G := t.1.2.isLt
          have htb : t.2.val < 2 := t.2.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            edgeH, hPairSub, hMem_kuhnTri_val, hTriIdxEq]
          omega
        rw [hSet, Finset.card_singleton]
      · have hSet : Finset.univ.filter (fun t : TriIdx => edgeH p ⊆ kuhnTri t) =
            {((p.1, ⟨2 * G - 1, by omega⟩), ⟨1, by decide⟩)} := by
          ext t
          have ht2 : t.1.2.val < 2 * G := t.1.2.isLt
          have htb : t.2.val < 2 := t.2.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            edgeH, hPairSub, hMem_kuhnTri_val, hTriIdxEq]
          omega
        rw [hSet, Finset.card_singleton]
    · rintro ⟨hj_pos, hj_lt⟩
      let t₀ : TriIdx := ((p.1, ⟨p.2.val, hj_lt⟩), ⟨0, by decide⟩)
      let t₁ : TriIdx := ((p.1, ⟨p.2.val - 1, by omega⟩), ⟨1, by decide⟩)
      have hSet : Finset.univ.filter (fun t : TriIdx => edgeH p ⊆ kuhnTri t) = {t₀, t₁} := by
        ext t
        have ht2 : t.1.2.val < 2 * G := t.1.2.isLt
        have htb : t.2.val < 2 := t.2.isLt
        simp only [t₀, t₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, edgeH, hPairSub, hMem_kuhnTri_val, hTriIdxEq]
        omega
      have hne : t₀ ≠ t₁ := by rw [ne_eq, hTriIdxEq]; dsimp only [t₀, t₁]; omega
      rw [hSet, Finset.card_pair hne]

  have hMult_edgeV : ∀ p : Fin (2 * G + 1) × Fin (2 * G),
      ((p.1.val = 0 ∨ p.1.val = 2 * G) →
        (tris₀.filter (fun f => decide (edgeV p ⊆ f))).length = 1) ∧
      ((0 < p.1.val ∧ p.1.val < 2 * G) →
        (tris₀.filter (fun f => decide (edgeV p ⊆ f))).length = 2) := by
    intro p
    rw [hMult_card]
    constructor
    · rintro (hi0 | hi2G)
      · have hSet : Finset.univ.filter (fun t : TriIdx => edgeV p ⊆ kuhnTri t) =
            {((⟨0, h2G_pos⟩, p.2), ⟨1, by decide⟩)} := by
          ext t
          have ht1 : t.1.1.val < 2 * G := t.1.1.isLt
          have htb : t.2.val < 2 := t.2.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            edgeV, hPairSub, hMem_kuhnTri_val, hTriIdxEq]
          omega
        rw [hSet, Finset.card_singleton]
      · have hSet : Finset.univ.filter (fun t : TriIdx => edgeV p ⊆ kuhnTri t) =
            {((⟨2 * G - 1, by omega⟩, p.2), ⟨0, by decide⟩)} := by
          ext t
          have ht1 : t.1.1.val < 2 * G := t.1.1.isLt
          have htb : t.2.val < 2 := t.2.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            edgeV, hPairSub, hMem_kuhnTri_val, hTriIdxEq]
          omega
        rw [hSet, Finset.card_singleton]
    · rintro ⟨hi_pos, hi_lt⟩
      let t₀ : TriIdx := ((⟨p.1.val - 1, by omega⟩, p.2), ⟨0, by decide⟩)
      let t₁ : TriIdx := ((⟨p.1.val, hi_lt⟩, p.2), ⟨1, by decide⟩)
      have hSet : Finset.univ.filter (fun t : TriIdx => edgeV p ⊆ kuhnTri t) = {t₀, t₁} := by
        ext t
        have ht1 : t.1.1.val < 2 * G := t.1.1.isLt
        have htb : t.2.val < 2 := t.2.isLt
        simp only [t₀, t₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, edgeV, hPairSub, hMem_kuhnTri_val, hTriIdxEq]
        omega
      have hne : t₀ ≠ t₁ := by rw [ne_eq, hTriIdxEq]; dsimp only [t₀, t₁]; omega
      rw [hSet, Finset.card_pair hne]

  have hMult_edgeD : ∀ p : Fin (2 * G) × Fin (2 * G),
      (tris₀.filter (fun f => decide (edgeD p ⊆ f))).length = 2 := by
    intro p
    rw [hMult_card]
    let t₀ : TriIdx := ((p.1, p.2), ⟨0, by decide⟩)
    let t₁ : TriIdx := ((p.1, p.2), ⟨1, by decide⟩)
    have hSet : Finset.univ.filter (fun t : TriIdx => edgeD p ⊆ kuhnTri t) = {t₀, t₁} := by
      ext t
      have htb : t.2.val < 2 := t.2.isLt
      simp only [t₀, t₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, edgeD, hPairSub, hMem_kuhnTri_val, hTriIdxEq]
      omega
    have hne : t₀ ≠ t₁ := by rw [ne_eq, hTriIdxEq]; dsimp only [t₀, t₁]; omega
    rw [hSet, Finset.card_pair hne]

  have hMult_1or2 : ∀ e ∈ surf2Edges N₀ tris₀,
      (tris₀.filter (fun f => decide (e ⊆ f))).length = 1 ∨
      (tris₀.filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he
    rw [hEdges_eq] at he
    simp only [Finset.mem_union] at he
    rcases he with (heH | heV) | heD
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heH
      have hp2 : p.2.val < 2 * G + 1 := p.2.isLt
      by_cases hbd : p.2.val = 0 ∨ p.2.val = 2 * G
      · exact Or.inl ((hMult_edgeH p).1 hbd)
      · exact Or.inr ((hMult_edgeH p).2 (by omega))
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heV
      have hp1 : p.1.val < 2 * G + 1 := p.1.isLt
      by_cases hbd : p.1.val = 0 ∨ p.1.val = 2 * G
      · exact Or.inl ((hMult_edgeV p).1 hbd)
      · exact Or.inr ((hMult_edgeV p).2 (by omega))
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heD
      exact Or.inr (hMult_edgeD p)

  have hBdryEdges_iff : ∀ e : Finset (Fin N₀),
      e ∈ surf2BdryEdges N₀ tris₀ ↔
        (∃ i : Fin (2 * G),
          e = edgeH (i, ⟨0, by omega⟩) ∨ e = edgeH (i, ⟨2 * G, by omega⟩)) ∨
        (∃ j : Fin (2 * G),
          e = edgeV (⟨0, by omega⟩, j) ∨ e = edgeV (⟨2 * G, by omega⟩, j)) := by
    intro e
    simp only [surf2BdryEdges, Finset.mem_filter]
    constructor
    · rintro ⟨he_ed, hlen1⟩
      rw [hEdges_eq] at he_ed
      simp only [Finset.mem_union] at he_ed
      rcases he_ed with (heH | heV) | heD
      · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp heH
        have hj_lt : j.val < 2 * G + 1 := j.isLt
        by_cases hbd : j.val = 0 ∨ j.val = 2 * G
        · rcases hbd with hj0 | hj2G
          · exact Or.inl ⟨i, Or.inl (congrArg (fun y => edgeH (i, y)) (Fin.ext hj0))⟩
          · exact Or.inl ⟨i, Or.inr (congrArg (fun y => edgeH (i, y)) (Fin.ext hj2G))⟩
        · have hlen2 := (hMult_edgeH (i, j)).2 (by dsimp only; omega)
          omega
      · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp heV
        have hi_lt : i.val < 2 * G + 1 := i.isLt
        by_cases hbd : i.val = 0 ∨ i.val = 2 * G
        · rcases hbd with hi0 | hi2G
          · exact Or.inr ⟨j, Or.inl (congrArg (fun x => edgeV (x, j)) (Fin.ext hi0))⟩
          · exact Or.inr ⟨j, Or.inr (congrArg (fun x => edgeV (x, j)) (Fin.ext hi2G))⟩
        · have hlen2 := (hMult_edgeV (i, j)).2 (by dsimp only; omega)
          omega
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heD
        have hlen2 := hMult_edgeD p
        omega
    · rintro (⟨i, rfl | rfl⟩ | ⟨j, rfl | rfl⟩)
      · refine ⟨?_, (hMult_edgeH _).1 (Or.inl rfl)⟩
        rw [hEdges_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · refine ⟨?_, (hMult_edgeH _).1 (Or.inr rfl)⟩
        rw [hEdges_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · refine ⟨?_, (hMult_edgeV _).1 (Or.inl rfl)⟩
        rw [hEdges_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · refine ⟨?_, (hMult_edgeV _).1 (Or.inr rfl)⟩
        rw [hEdges_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

  
  let perimGrid : Fin (8 * G) → GridVert G := fun k =>
    if hk1 : k.val < 2 * G then
      (⟨2 * G, by omega⟩, ⟨k.val, by omega⟩)
    else if hk2 : k.val < 4 * G then
      (⟨4 * G - k.val, by omega⟩, ⟨2 * G, by omega⟩)
    else if hk3 : k.val < 6 * G then
      (⟨0, by omega⟩, ⟨6 * G - k.val, by omega⟩)
    else
      (⟨k.val - 6 * G, by omega⟩, ⟨0, by omega⟩)
  let cyc₀ : List (Fin N₀) := (List.finRange (8 * G)).map (fun k => vGrid (perimGrid k))
  let kNext : Fin (8 * G) → Fin (8 * G) :=
    fun k => ⟨(k.val + 1) % (8 * G), Nat.mod_lt _ h8G_pos⟩
  let cycEdge : Fin (8 * G) → Finset (Fin N₀) :=
    fun k => {vGrid (perimGrid k), vGrid (perimGrid (kNext k))}

  have hLen_cyc₀ : cyc₀.length = 8 * G := by
    rw [List.length_map, List.length_finRange]

  have hGet_cyc₀ : ∀ (k : ℕ) (hk : k < cyc₀.length),
      cyc₀[k]'hk = vGrid (perimGrid ⟨k, by rw [← hLen_cyc₀]; exact hk⟩) := by
    intro k hk
    simp only [cyc₀, List.getElem_map, List.getElem_finRange]
    exact congrArg (fun m => vGrid (perimGrid m)) (Fin.ext rfl)

  have hPerimBdry : ∀ x ∈ cyc₀, isGridBdryVert G (uOf x) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    rw [hu_left]
    dsimp only [perimGrid, isGridBdryVert]
    split_ifs <;> dsimp only <;> omega

  have hInj_perim : Function.Injective perimGrid := by
    intro k₁ k₂ hEq
    rw [hGridEq] at hEq
    have hk₁_lt : k₁.val < 8 * G := k₁.isLt
    have hk₂_lt : k₂.val < 8 * G := k₂.isLt
    dsimp only [perimGrid] at hEq
    split_ifs at hEq <;> dsimp only at hEq <;> exact Fin.ext (by omega)

  have hNodup_cyc₀ : cyc₀.Nodup :=
    (List.nodup_finRange (8 * G)).map (hInj_v.comp hInj_perim)

  have hPerim_q1 : ∀ k : Fin (8 * G), (hk : k.val < 2 * G) →
      perimGrid k = (⟨2 * G, by omega⟩, ⟨k.val, by omega⟩) ∧
      perimGrid (kNext k) = (⟨2 * G, by omega⟩, ⟨k.val + 1, by omega⟩) := by
    intro k hk
    have hkn : (kNext k).val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨by dsimp only [perimGrid]; rw [dif_pos hk], ?_⟩
    rw [hGridEq]
    dsimp only [perimGrid]
    split_ifs <;> dsimp only <;> omega

  have hPerim_q2 : ∀ k : Fin (8 * G), (hk_lo : 2 * G ≤ k.val) → (hk_hi : k.val < 4 * G) →
      perimGrid k = (⟨4 * G - k.val, by omega⟩, ⟨2 * G, by omega⟩) ∧
      perimGrid (kNext k) = (⟨4 * G - (k.val + 1), by omega⟩, ⟨2 * G, by omega⟩) := by
    intro k hk_lo hk_hi
    have hkn : (kNext k).val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨by dsimp only [perimGrid]; rw [dif_neg (by omega), dif_pos hk_hi], ?_⟩
    rw [hGridEq]
    dsimp only [perimGrid]
    split_ifs <;> dsimp only <;> omega

  have hPerim_q3 : ∀ k : Fin (8 * G), (hk_lo : 4 * G ≤ k.val) → (hk_hi : k.val < 6 * G) →
      perimGrid k = (⟨0, by omega⟩, ⟨6 * G - k.val, by omega⟩) ∧
      perimGrid (kNext k) = (⟨0, by omega⟩, ⟨6 * G - (k.val + 1), by omega⟩) := by
    intro k hk_lo hk_hi
    have hkn : (kNext k).val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨by dsimp only [perimGrid]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hk_hi], ?_⟩
    rw [hGridEq]
    dsimp only [perimGrid]
    split_ifs <;> dsimp only <;> omega

  have hPerim_q4 : ∀ k : Fin (8 * G), (hk_lo : 6 * G ≤ k.val) →
      perimGrid k = (⟨k.val - 6 * G, by omega⟩, ⟨0, by omega⟩) ∧
      perimGrid (kNext k) = (⟨k.val + 1 - 6 * G, by omega⟩, ⟨0, by omega⟩) := by
    intro k hk_lo
    have hk_hi : k.val < 8 * G := k.isLt
    refine ⟨by dsimp only [perimGrid]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)], ?_⟩
    rw [hGridEq]
    by_cases hlast : k.val + 1 = 8 * G
    · have hkn0 : (kNext k).val = 0 := by
        dsimp only [kNext]; rw [hlast, Nat.mod_self]
      dsimp only [perimGrid]
      split_ifs <;> dsimp only <;> omega
    · have hkn : (kNext k).val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp only [perimGrid]
      split_ifs <;> dsimp only <;> omega

  have hCycEdge_eq : ∀ k : Fin (8 * G),
      (∀ hk : k.val < 2 * G, cycEdge k = edgeV (⟨2 * G, by omega⟩, ⟨k.val, hk⟩)) ∧
      (∀ _ : 2 * G ≤ k.val, ∀ _ : k.val < 4 * G,
        cycEdge k = edgeH (⟨4 * G - 1 - k.val, by omega⟩, ⟨2 * G, by omega⟩)) ∧
      (∀ _ : 4 * G ≤ k.val, ∀ _ : k.val < 6 * G,
        cycEdge k = edgeV (⟨0, by omega⟩, ⟨6 * G - 1 - k.val, by omega⟩)) ∧
      (∀ _ : 6 * G ≤ k.val,
        cycEdge k = edgeH (⟨k.val - 6 * G, by omega⟩, ⟨0, by omega⟩)) := by
    intro k
    have hk_lt : k.val < 8 * G := k.isLt
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk
      obtain ⟨h1, h2⟩ := hPerim_q1 k hk
      dsimp only [cycEdge, edgeV]
      rw [h1, h2]
    · intro hk_lo hk_hi
      obtain ⟨h1, h2⟩ := hPerim_q2 k hk_lo hk_hi
      dsimp only [cycEdge, edgeH]
      rw [h1, h2, Finset.pair_comm]
      have he1 : (⟨4 * G - (k.val + 1), by omega⟩ : Fin (2 * G + 1)) = ⟨4 * G - 1 - k.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have he2 : (⟨4 * G - k.val, by omega⟩ : Fin (2 * G + 1)) = ⟨4 * G - 1 - k.val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [he1, he2]
    · intro hk_lo hk_hi
      obtain ⟨h1, h2⟩ := hPerim_q3 k hk_lo hk_hi
      dsimp only [cycEdge, edgeV]
      rw [h1, h2, Finset.pair_comm]
      have he1 : (⟨6 * G - (k.val + 1), by omega⟩ : Fin (2 * G + 1)) = ⟨6 * G - 1 - k.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have he2 : (⟨6 * G - k.val, by omega⟩ : Fin (2 * G + 1)) = ⟨6 * G - 1 - k.val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [he1, he2]
    · intro hk_lo
      obtain ⟨h1, h2⟩ := hPerim_q4 k hk_lo
      dsimp only [cycEdge, edgeH]
      rw [h1, h2]
      have he2 : (⟨k.val + 1 - 6 * G, by omega⟩ : Fin (2 * G + 1)) = ⟨k.val - 6 * G + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [he2]

  have hBdry_iff_cycEdge : ∀ e : Finset (Fin N₀),
      e ∈ surf2BdryEdges N₀ tris₀ ↔ ∃ k : Fin (8 * G), e = cycEdge k := by
    intro e
    rw [hBdryEdges_iff]
    constructor
    · rintro (⟨i, rfl | rfl⟩ | ⟨j, rfl | rfl⟩)
      · refine ⟨⟨6 * G + i.val, by omega⟩, ?_⟩
        rw [(hCycEdge_eq ⟨6 * G + i.val, by omega⟩).2.2.2 (by dsimp only; omega)]
        exact congrArg (fun x => edgeH (x, _)) (Fin.ext (by dsimp only; omega))
      · refine ⟨⟨4 * G - 1 - i.val, by omega⟩, ?_⟩
        rw [(hCycEdge_eq ⟨4 * G - 1 - i.val, by omega⟩).2.1 (by dsimp only; omega) (by dsimp only; omega)]
        exact congrArg (fun x => edgeH (x, _)) (Fin.ext (by dsimp only; omega))
      · refine ⟨⟨6 * G - 1 - j.val, by omega⟩, ?_⟩
        rw [(hCycEdge_eq ⟨6 * G - 1 - j.val, by omega⟩).2.2.1 (by dsimp only; omega) (by dsimp only; omega)]
        exact congrArg (fun y => edgeV (_, y)) (Fin.ext (by dsimp only; omega))
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        rw [(hCycEdge_eq ⟨j.val, by omega⟩).1 j.isLt]
    · rintro ⟨k, rfl⟩
      by_cases hk1 : k.val < 2 * G
      · rw [(hCycEdge_eq k).1 hk1]; exact Or.inr ⟨⟨k.val, hk1⟩, Or.inr rfl⟩
      · by_cases hk2 : k.val < 4 * G
        · rw [(hCycEdge_eq k).2.1 (by omega) hk2]; exact Or.inl ⟨_, Or.inr rfl⟩
        · by_cases hk3 : k.val < 6 * G
          · rw [(hCycEdge_eq k).2.2.1 (by omega) hk3]; exact Or.inr ⟨_, Or.inl rfl⟩
          · rw [(hCycEdge_eq k).2.2.2 (by omega)]; exact Or.inl ⟨_, Or.inl rfl⟩

  have hBdryWalk : IsBdryCycleWalk2 N₀ tris₀ cyc₀ := by
    refine ⟨by omega, hNodup_cyc₀, ?_, ?_⟩
    · intro v
      constructor
      · intro hv
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
        exact ⟨cycEdge k, (hBdry_iff_cycEdge _).mpr ⟨k, rfl⟩, by simp [cycEdge]⟩
      · rintro ⟨e, he, hve⟩
        obtain ⟨k, rfl⟩ := (hBdry_iff_cycEdge e).mp he
        simp only [cycEdge, Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · exact List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩
        · exact List.mem_map.mpr ⟨kNext k, List.mem_finRange _, rfl⟩
    · intro k
      have hk_lt : k.val < 8 * G := by rw [← hLen_cyc₀]; exact k.isLt
      have hkn_lt : (k.val + 1) % cyc₀.length < cyc₀.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
      rw [hGet_cyc₀ k.val k.isLt, hGet_cyc₀ ((k.val + 1) % cyc₀.length) hkn_lt]
      have hkn_eq : (⟨(k.val + 1) % cyc₀.length, by rw [← hLen_cyc₀]; exact hkn_lt⟩ : Fin (8 * G)) =
          kNext ⟨k.val, hk_lt⟩ := by
        ext; simp only [kNext, hLen_cyc₀]
      rw [hkn_eq]
      exact (hBdry_iff_cycEdge _).mpr ⟨⟨k.val, hk_lt⟩, rfl⟩

  
  have hBdryNonempty : (surf2BdryEdges N₀ tris₀).Nonempty :=
    ⟨cycEdge ⟨0, h8G_pos⟩, (hBdry_iff_cycEdge _).mpr ⟨⟨0, h8G_pos⟩, rfl⟩⟩

  have hBdryConn : ∀ u : Fin N₀, (∃ e ∈ surf2BdryEdges N₀ tris₀, u ∈ e) →
      ∀ v : Fin N₀, (∃ e ∈ surf2BdryEdges N₀ tris₀, v ∈ e) →
        Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N₀ tris₀, a ∈ e ∧ b ∈ e) u v := by
    let Rb := fun a b : Fin N₀ => ∃ e ∈ surf2BdryEdges N₀ tris₀, a ∈ e ∧ b ∈ e
    have hSym_Rb : ∀ x y, Rb x y → Rb y x := fun x y ⟨e, he, hx, hy⟩ => ⟨e, he, hy, hx⟩
    have hReach0 : ∀ (n : ℕ) (hn : n < 8 * G),
        Relation.ReflTransGen Rb (vGrid (perimGrid ⟨0, h8G_pos⟩)) (vGrid (perimGrid ⟨n, hn⟩)) := by
      intro n
      induction n with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ m ih =>
          intro hm1
          have hm : m < 8 * G := by omega
          refine Relation.ReflTransGen.tail (ih hm) ?_
          refine ⟨cycEdge ⟨m, hm⟩, (hBdry_iff_cycEdge _).mpr ⟨⟨m, hm⟩, rfl⟩, by simp [cycEdge], ?_⟩
          have hmn : kNext ⟨m, hm⟩ = ⟨m + 1, hm1⟩ := Fin.ext (Nat.mod_eq_of_lt hm1)
          simp [cycEdge, hmn]
    intro u hu v hv
    have hu_cyc : u ∈ cyc₀ := (hBdryWalk.2.2.1 u).mpr hu
    have hv_cyc : v ∈ cyc₀ := (hBdryWalk.2.2.1 v).mpr hv
    obtain ⟨ku, _, rfl⟩ := List.mem_map.mp hu_cyc
    obtain ⟨kv, _, rfl⟩ := List.mem_map.mp hv_cyc
    exact Relation.ReflTransGen.trans
      (hRTG_symm hSym_Rb _ _ (hReach0 ku.val ku.isLt))
      (hReach0 kv.val kv.isLt)

  have hSkelConn : IsSimpleGraphConn (surf2Verts N₀ tris₀) tris₀ := by
    let Rs := fun a b : Fin N₀ => ∃ f ∈ tris₀, a ∈ f ∧ b ∈ f
    have hSym_Rs : ∀ x y, Rs x y → Rs y x := fun x y ⟨f, hf, hx, hy⟩ => ⟨f, hf, hy, hx⟩
    let v₀₀ : Fin N₀ := vGrid (⟨0, by omega⟩, ⟨0, by omega⟩)
    refine ⟨⟨v₀₀, by rw [hVerts_univ]; exact Finset.mem_univ _⟩, ?_⟩
    have hRow : ∀ (j : Fin (2 * G + 1)) (i : ℕ) (hi : i < 2 * G + 1),
        Relation.ReflTransGen Rs (vGrid (⟨0, by omega⟩, j)) (vGrid (⟨i, hi⟩, j)) := by
      intro j i
      induction i with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ m ih =>
          intro hm1
          have hm : m < 2 * G := by omega
          refine Relation.ReflTransGen.tail (ih (by omega)) ?_
          have he : edgeH (⟨m, hm⟩, j) ∈ surf2Edges N₀ tris₀ := by
            rw [hEdges_eq]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
          obtain ⟨_, f, hf, hsub⟩ := he
          exact ⟨f, hf, hsub (by simp [edgeH]), hsub (by simp [edgeH])⟩
    have hCol0 : ∀ (j : ℕ) (hj : j < 2 * G + 1),
        Relation.ReflTransGen Rs v₀₀ (vGrid (⟨0, by omega⟩, ⟨j, hj⟩)) := by
      intro j
      induction j with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ m ih =>
          intro hm1
          have hm : m < 2 * G := by omega
          refine Relation.ReflTransGen.tail (ih (by omega)) ?_
          have he : edgeV (⟨0, by omega⟩, ⟨m, hm⟩) ∈ surf2Edges N₀ tris₀ := by
            rw [hEdges_eq]
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
          obtain ⟨_, f, hf, hsub⟩ := he
          exact ⟨f, hf, hsub (by simp [edgeV]), hsub (by simp [edgeV])⟩
    have hFrom00 : ∀ x : Fin N₀, Relation.ReflTransGen Rs v₀₀ x := by
      intro x
      rw [← hv_right x]
      exact Relation.ReflTransGen.trans
        (hCol0 (uOf x).2.val (uOf x).2.isLt)
        (hRow (uOf x).2 (uOf x).1.val (uOf x).1.isLt)
    intro u _ v _
    exact Relation.ReflTransGen.trans (hRTG_symm hSym_Rs _ _ (hFrom00 u)) (hFrom00 v)

  
  have hVertLinks : ∀ v ∈ surf2Verts N₀ tris₀,
      let lkEdges := (tris₀.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges N₀ tris₀, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges N₀ tris₀, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v _
    let lkEdges := (tris₀.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)

    have hLkVerts_iff : ∀ u : Fin N₀,
        u ∈ lkVerts ↔ ({v, u} : Finset (Fin N₀)) ∈ surf2Edges N₀ tris₀ := by
      intro u
      simp only [lkVerts, lkEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_iff]
      constructor
      · rintro ⟨_, ⟨f, ⟨hf, hvf⟩, rfl⟩, hus⟩
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hus
        have hvu : v ≠ u := Ne.symm hus.2
        exact ⟨Finset.card_pair hvu, f, hf, hPairSub.mpr ⟨hvf, hus.1⟩⟩
      · rintro ⟨hcard, f, hf, hsub⟩
        have hvu : v ≠ u := by
          intro hEq; subst hEq
          rw [Finset.pair_eq_singleton, Finset.card_singleton] at hcard
          omega
        obtain ⟨hvf, huf⟩ := hPairSub.mp hsub
        exact ⟨f \ {v}, ⟨f, ⟨hf, hvf⟩, rfl⟩, Finset.mem_sdiff.mpr ⟨huf, Finset.notMem_singleton.mpr hvu.symm⟩⟩

    have hLkDeg_eq : ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (tris₀.filter (fun f => decide (({v, u} : Finset (Fin N₀)) ⊆ f))).length := by
      intro u hu
      have he_mem := (hLkVerts_iff u).mp hu
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_mem
      have hvu : v ≠ u := by
        intro hEq; subst hEq
        rw [Finset.pair_eq_singleton, Finset.card_singleton] at he_mem
        omega
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      refine congrArg List.length (List.filter_congr fun f _ => ?_)
      change (decide (u ∈ f \ {v}) && decide (v ∈ f)) = decide (({v, u} : Finset (Fin N₀)) ⊆ f)
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        decide_eq_true_iff, Finset.mem_sdiff, Finset.mem_singleton, hPairSub]
      exact ⟨fun ⟨⟨huf, _⟩, hvf⟩ => ⟨hvf, huf⟩, fun ⟨hvf, huf⟩ => ⟨⟨huf, hvu.symm⟩, hvf⟩⟩

    
    have hCl53 : (¬ ∃ e ∈ surf2BdryEdges N₀ tris₀, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro hNoBdry u hu
      rw [hLkDeg_eq u hu]
      have he := (hLkVerts_iff u).mp hu
      rcases hMult_1or2 _ he with h1 | h2
      · exfalso
        exact hNoBdry ⟨{v, u}, Finset.mem_filter.mpr ⟨he, h1⟩, by simp⟩
      · exact h2

    have hCl52 : (∃ e ∈ surf2BdryEdges N₀ tris₀, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro hBdryV
      refine ⟨?_, fun u hu => by rw [hLkDeg_eq u hu]; exact hMult_1or2 _ ((hLkVerts_iff u).mp hu)⟩
      have hv_cyc : v ∈ cyc₀ := (hBdryWalk.2.2.1 v).mpr hBdryV
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv_cyc
      let kPrev : Fin (8 * G) :=
        if hk0 : k.val = 0 then ⟨8 * G - 1, by omega⟩ else ⟨k.val - 1, by omega⟩
      let uPrev : Fin N₀ := vGrid (perimGrid kPrev)
      let uNext : Fin N₀ := vGrid (perimGrid (kNext k))
      have hk_lt : k.val < 8 * G := k.isLt
      have hkPrev_next : kNext kPrev = k := by
        ext
        dsimp only [kNext, kPrev]
        rw [hModSucc kPrev.isLt]
        dsimp only [kPrev]
        split_ifs <;> dsimp only at * <;> omega
      have hkPrev_ne_next : kPrev ≠ kNext k := by
        intro hEq
        have hval := congrArg Fin.val hEq
        dsimp only [kPrev, kNext] at hval
        rw [hModSucc k.isLt] at hval
        split_ifs at hval <;> dsimp only at hval <;> omega
      have huPrev_ne_next : uPrev ≠ uNext :=
        fun hEq => hkPrev_ne_next ((hInj_v.comp hInj_perim) hEq)
      have hStepNe : ∀ m : Fin (8 * G), m ≠ kNext m := by
        intro m hEq
        have hval := congrArg Fin.val hEq
        have hm_lt : m.val < 8 * G := m.isLt
        dsimp only [kNext] at hval
        rw [hModSucc m.isLt] at hval
        split_ifs at hval <;> omega
      have hFilterEq :
          lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
            {uPrev, uNext} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu_lk, hdeg1⟩
          rw [hLkDeg_eq u hu_lk] at hdeg1
          have he_bdry : ({vGrid (perimGrid k), u} : Finset (Fin N₀)) ∈ surf2BdryEdges N₀ tris₀ :=
            Finset.mem_filter.mpr ⟨(hLkVerts_iff u).mp hu_lk, hdeg1⟩
          obtain ⟨m, hm_eq⟩ := (hBdry_iff_cycEdge _).mp he_bdry
          have hm_ne : vGrid (perimGrid m) ≠ vGrid (perimGrid (kNext m)) :=
            fun hEq => hStepNe m ((hInj_v.comp hInj_perim) hEq)
          rcases hPairEq hm_ne hm_eq with ⟨hkm, rfl⟩ | ⟨hkm_next, rfl⟩
          · have hmk : k = m := (hInj_v.comp hInj_perim) hkm
            subst hmk
            exact Or.inr rfl
          · have hmk : k = kNext m := (hInj_v.comp hInj_perim) hkm_next
            have hm_prev : m = kPrev := by
              ext
              have hval := congrArg Fin.val hmk
              have hm_lt : m.val < 8 * G := m.isLt
              dsimp only [kNext, kPrev] at hval ⊢
              rw [hModSucc m.isLt] at hval
              split_ifs at hval ⊢ <;> dsimp only at * <;> omega
            subst hm_prev
            exact Or.inl rfl
        · rintro (rfl | rfl)
          · have he_bdry : ({vGrid (perimGrid k), uPrev} : Finset (Fin N₀)) ∈ surf2BdryEdges N₀ tris₀ := by
              rw [hBdry_iff_cycEdge]
              refine ⟨kPrev, ?_⟩
              dsimp only [cycEdge, uPrev]
              rw [hkPrev_next, Finset.pair_comm]
            have he_ed : ({vGrid (perimGrid k), uPrev} : Finset (Fin N₀)) ∈ surf2Edges N₀ tris₀ :=
              (Finset.mem_filter.mp he_bdry).1
            have hu_lk : uPrev ∈ lkVerts := (hLkVerts_iff uPrev).mpr he_ed
            exact ⟨hu_lk, by rw [hLkDeg_eq uPrev hu_lk]; exact (Finset.mem_filter.mp he_bdry).2⟩
          · have he_bdry : ({vGrid (perimGrid k), uNext} : Finset (Fin N₀)) ∈ surf2BdryEdges N₀ tris₀ :=
              (hBdry_iff_cycEdge _).mpr ⟨k, rfl⟩
            have he_ed : ({vGrid (perimGrid k), uNext} : Finset (Fin N₀)) ∈ surf2Edges N₀ tris₀ :=
              (Finset.mem_filter.mp he_bdry).1
            have hu_lk : uNext ∈ lkVerts := (hLkVerts_iff uNext).mpr he_ed
            exact ⟨hu_lk, by rw [hLkDeg_eq uNext hu_lk]; exact (Finset.mem_filter.mp he_bdry).2⟩
      rw [hFilterEq, Finset.card_pair huPrev_ne_next]

    
    have hCl51 : IsSimpleGraphConn lkVerts lkEdges := by
      let Rlk := fun a b : Fin N₀ => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
      have hSym_Rlk : ∀ x y, Rlk x y → Rlk y x := fun x y ⟨s, hs, hx, hy⟩ => ⟨s, hs, hy, hx⟩
      have hTriLk : ∀ (t : TriIdx) {a b : Fin N₀},
          v ∈ kuhnTri t → a ∈ kuhnTri t → b ∈ kuhnTri t → a ≠ v → b ≠ v →
            Relation.ReflTransGen Rlk a b := by
        intro t a b hv_t ha_t hb_t hav hbv
        apply Relation.ReflTransGen.single
        refine ⟨kuhnTri t \ {v}, ?_,
          Finset.mem_sdiff.mpr ⟨ha_t, Finset.notMem_singleton.mpr hav⟩,
          Finset.mem_sdiff.mpr ⟨hb_t, Finset.notMem_singleton.mpr hbv⟩⟩
        exact List.mem_map.mpr ⟨kuhnTri t,
          List.mem_filter.mpr ⟨(hMem_tris₀ _).mpr ⟨t, rfl⟩, decide_eq_true hv_t⟩, rfl⟩

      rcases h_uv : uOf v with ⟨i, j⟩
      have hv_eq : v = vGrid (i, j) := by rw [← hv_right v, h_uv]
      have hi_lt : i.val < 2 * G + 1 := i.isLt
      have hj_lt : j.val < 2 * G + 1 := j.isLt

      have hLkCases : ∀ u ∈ lkVerts,
          (∃ _ : i.val < 2 * G, u = vGrid (⟨i.val + 1, by omega⟩, j)) ∨
          (∃ _ : 0 < i.val, u = vGrid (⟨i.val - 1, by omega⟩, j)) ∨
          (∃ _ : j.val < 2 * G, u = vGrid (i, ⟨j.val + 1, by omega⟩)) ∨
          (∃ _ : 0 < j.val, u = vGrid (i, ⟨j.val - 1, by omega⟩)) ∨
          (∃ _ : i.val < 2 * G ∧ j.val < 2 * G,
            u = vGrid (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)) ∨
          (∃ _ : 0 < i.val ∧ 0 < j.val,
            u = vGrid (⟨i.val - 1, by omega⟩, ⟨j.val - 1, by omega⟩)) := by
        intro u hu
        have he := (hLkVerts_iff u).mp hu
        rw [hEdges_eq] at he
        simp only [Finset.mem_union] at he
        rcases he with (heH | heV) | heD
        · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp heH
          rcases hPairEq (hNe_edgeH p) hp.symm with ⟨hv1, rfl⟩ | ⟨hv2, rfl⟩
          · rw [hv_eq, hInj_v.eq_iff, hGridEq] at hv1
            dsimp only at hv1
            exact Or.inl ⟨by have := p.1.isLt; omega,
              congrArg vGrid (hGridEq.mpr ⟨by dsimp only; omega, hv1.2.symm⟩)⟩
          · rw [hv_eq, hInj_v.eq_iff, hGridEq] at hv2
            dsimp only at hv2
            exact Or.inr (Or.inl ⟨by omega,
              congrArg vGrid (hGridEq.mpr ⟨by dsimp only; omega, hv2.2.symm⟩)⟩)
        · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp heV
          rcases hPairEq (hNe_edgeV p) hp.symm with ⟨hv1, rfl⟩ | ⟨hv2, rfl⟩
          · rw [hv_eq, hInj_v.eq_iff, hGridEq] at hv1
            dsimp only at hv1
            exact Or.inr (Or.inr (Or.inl ⟨by have := p.2.isLt; omega,
              congrArg vGrid (hGridEq.mpr ⟨hv1.1.symm, by dsimp only; omega⟩)⟩))
          · rw [hv_eq, hInj_v.eq_iff, hGridEq] at hv2
            dsimp only at hv2
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,
              congrArg vGrid (hGridEq.mpr ⟨hv2.1.symm, by dsimp only; omega⟩)⟩)))
        · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp heD
          rcases hPairEq (hNe_edgeD p) hp.symm with ⟨hv1, rfl⟩ | ⟨hv2, rfl⟩
          · rw [hv_eq, hInj_v.eq_iff, hGridEq] at hv1
            dsimp only at hv1
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨⟨by have := p.1.isLt; omega, by have := p.2.isLt; omega⟩,
               congrArg vGrid (hGridEq.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩))))
          · rw [hv_eq, hInj_v.eq_iff, hGridEq] at hv2
            dsimp only at hv2
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨⟨by omega, by omega⟩,
               congrArg vGrid (hGridEq.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩))))

      by_cases hi : i.val < 2 * G
      · 
        let vE : Fin N₀ := vGrid (⟨i.val + 1, by omega⟩, j)
        have hvE_mem : vE ∈ lkVerts := by
          rw [hLkVerts_iff, hEdges_eq]
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ?_))
          refine ⟨(⟨i.val, hi⟩, j), Finset.mem_univ _, ?_⟩
          dsimp only [edgeH, vE]
          rw [hv_eq]
        have hStep_E_NE : ∀ hj : j.val < 2 * G,
            Relation.ReflTransGen Rlk vE (vGrid (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩)) := by
          intro hj
          refine hTriLk ((⟨i.val, hi⟩, ⟨j.val, hj⟩), ⟨0, by decide⟩) ?_ ?_ ?_ ?_ ?_
          · rw [hv_eq, hMem_kuhnTri_val]; dsimp only; omega
          · rw [hMem_kuhnTri_val]; dsimp only; omega
          · rw [hMem_kuhnTri_val]; dsimp only; omega
          · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
          · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
        have hStep_NE_N : ∀ hj : j.val < 2 * G,
            Relation.ReflTransGen Rlk
              (vGrid (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩))
              (vGrid (i, ⟨j.val + 1, by omega⟩)) := by
          intro hj
          refine hTriLk ((⟨i.val, hi⟩, ⟨j.val, hj⟩), ⟨1, by decide⟩) ?_ ?_ ?_ ?_ ?_
          · rw [hv_eq, hMem_kuhnTri_val]; dsimp only; omega
          · rw [hMem_kuhnTri_val]; dsimp only; omega
          · rw [hMem_kuhnTri_val]; dsimp only; omega
          · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
          · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
        have hStep_E_S : ∀ hj0 : 0 < j.val,
            Relation.ReflTransGen Rlk vE (vGrid (i, ⟨j.val - 1, by omega⟩)) := by
          intro hj0
          refine hTriLk ((⟨i.val, hi⟩, ⟨j.val - 1, by omega⟩), ⟨1, by decide⟩) ?_ ?_ ?_ ?_ ?_
          · rw [hv_eq, hMem_kuhnTri_val]; dsimp only; omega
          · rw [hMem_kuhnTri_val]; dsimp only; omega
          · rw [hMem_kuhnTri_val]; dsimp only; omega
          · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
          · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
        have hStep_S_SW : ∀ (hi0 : 0 < i.val) (hj0 : 0 < j.val),
            Relation.ReflTransGen Rlk
              (vGrid (i, ⟨j.val - 1, by omega⟩))
              (vGrid (⟨i.val - 1, by omega⟩, ⟨j.val - 1, by omega⟩)) := by
          intro hi0 hj0
          refine hTriLk ((⟨i.val - 1, by omega⟩, ⟨j.val - 1, by omega⟩), ⟨0, by decide⟩) ?_ ?_ ?_ ?_ ?_
          · rw [hv_eq, hMem_kuhnTri_val]; dsimp only; omega
          · rw [hMem_kuhnTri_val]; dsimp only; omega
          · rw [hMem_kuhnTri_val]; dsimp only; omega
          · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
          · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
        have hReachE : ∀ u ∈ lkVerts, Relation.ReflTransGen Rlk vE u := by
          intro u hu
          rcases hLkCases u hu with
            ⟨_, rfl⟩ | ⟨hi0, rfl⟩ | ⟨hj, rfl⟩ | ⟨hj0, rfl⟩ | ⟨⟨_, hj⟩, rfl⟩ | ⟨⟨hi0, hj0⟩, rfl⟩
          · exact Relation.ReflTransGen.refl
          · by_cases hj : j.val < 2 * G
            · have hNW : Relation.ReflTransGen Rlk
                  (vGrid (i, ⟨j.val + 1, by omega⟩))
                  (vGrid (⟨i.val - 1, by omega⟩, j)) := by
                refine hTriLk ((⟨i.val - 1, by omega⟩, ⟨j.val, hj⟩), ⟨0, by decide⟩) ?_ ?_ ?_ ?_ ?_
                · rw [hv_eq, hMem_kuhnTri_val]; dsimp only; omega
                · rw [hMem_kuhnTri_val]; dsimp only; omega
                · rw [hMem_kuhnTri_val]; dsimp only; omega
                · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
                · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
              exact Relation.ReflTransGen.trans (hStep_E_NE hj)
                (Relation.ReflTransGen.trans (hStep_NE_N hj) hNW)
            · have hj0 : 0 < j.val := by omega
              have hSW_W : Relation.ReflTransGen Rlk
                  (vGrid (⟨i.val - 1, by omega⟩, ⟨j.val - 1, by omega⟩))
                  (vGrid (⟨i.val - 1, by omega⟩, j)) := by
                refine hTriLk ((⟨i.val - 1, by omega⟩, ⟨j.val - 1, by omega⟩), ⟨1, by decide⟩) ?_ ?_ ?_ ?_ ?_
                · rw [hv_eq, hMem_kuhnTri_val]; dsimp only; omega
                · rw [hMem_kuhnTri_val]; dsimp only; omega
                · rw [hMem_kuhnTri_val]; dsimp only; omega
                · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
                · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
              exact Relation.ReflTransGen.trans (hStep_E_S hj0)
                (Relation.ReflTransGen.trans (hStep_S_SW hi0 hj0) hSW_W)
          · exact Relation.ReflTransGen.trans (hStep_E_NE hj) (hStep_NE_N hj)
          · exact hStep_E_S hj0
          · exact hStep_E_NE hj
          · exact Relation.ReflTransGen.trans (hStep_E_S hj0) (hStep_S_SW hi0 hj0)
        exact ⟨⟨vE, hvE_mem⟩, fun u₁ hu₁ u₂ hu₂ =>
          Relation.ReflTransGen.trans (hRTG_symm hSym_Rlk _ _ (hReachE u₁ hu₁)) (hReachE u₂ hu₂)⟩
      · 
        have hi_eq : i.val = 2 * G := by omega
        have hi0 : 0 < i.val := by omega
        let vW : Fin N₀ := vGrid (⟨i.val - 1, by omega⟩, j)
        have hvW_mem : vW ∈ lkVerts := by
          rw [hLkVerts_iff, hEdges_eq]
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ?_))
          refine ⟨(⟨i.val - 1, by omega⟩, j), Finset.mem_univ _, ?_⟩
          dsimp only [edgeH, vW]
          rw [hv_eq, Finset.pair_comm]
          have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 * G + 1)) = i :=
            Fin.ext (by dsimp only; omega)
          rw [heq]
        have hStep_W_SW : ∀ hj0 : 0 < j.val,
            Relation.ReflTransGen Rlk vW
              (vGrid (⟨i.val - 1, by omega⟩, ⟨j.val - 1, by omega⟩)) := by
          intro hj0
          refine hTriLk ((⟨i.val - 1, by omega⟩, ⟨j.val - 1, by omega⟩), ⟨1, by decide⟩) ?_ ?_ ?_ ?_ ?_
          · rw [hv_eq, hMem_kuhnTri_val]; dsimp only; omega
          · rw [hMem_kuhnTri_val]; dsimp only; omega
          · rw [hMem_kuhnTri_val]; dsimp only; omega
          · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
          · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
        have hReachW : ∀ u ∈ lkVerts, Relation.ReflTransGen Rlk vW u := by
          intro u hu
          rcases hLkCases u hu with
            ⟨hi', _⟩ | ⟨_, rfl⟩ | ⟨hj, rfl⟩ | ⟨hj0, rfl⟩ | ⟨⟨hi', _⟩, _⟩ | ⟨⟨_, hj0⟩, rfl⟩
          · exact absurd hi' hi
          · exact Relation.ReflTransGen.refl
          · refine hTriLk ((⟨i.val - 1, by omega⟩, ⟨j.val, hj⟩), ⟨0, by decide⟩) ?_ ?_ ?_ ?_ ?_
            · rw [hv_eq, hMem_kuhnTri_val]; dsimp only; omega
            · rw [hMem_kuhnTri_val]; dsimp only; omega
            · rw [hMem_kuhnTri_val]; dsimp only; omega
            · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
            · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
          · have hSW_S : Relation.ReflTransGen Rlk
                (vGrid (⟨i.val - 1, by omega⟩, ⟨j.val - 1, by omega⟩))
                (vGrid (i, ⟨j.val - 1, by omega⟩)) := by
              refine hTriLk ((⟨i.val - 1, by omega⟩, ⟨j.val - 1, by omega⟩), ⟨0, by decide⟩) ?_ ?_ ?_ ?_ ?_
              · rw [hv_eq, hMem_kuhnTri_val]; dsimp only; omega
              · rw [hMem_kuhnTri_val]; dsimp only; omega
              · rw [hMem_kuhnTri_val]; dsimp only; omega
              · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
              · rw [hv_eq, ne_eq, hInj_v.eq_iff, hGridEq]; dsimp only; omega
            exact Relation.ReflTransGen.trans (hStep_W_SW hj0) hSW_S
          · exact absurd hi' hi
          · exact hStep_W_SW hj0
        exact ⟨⟨vW, hvW_mem⟩, fun u₁ hu₁ u₂ hu₂ =>
          Relation.ReflTransGen.trans (hRTG_symm hSym_Rlk _ _ (hReachW u₁ hu₁)) (hReachW u₂ hu₂)⟩

    exact ⟨hCl51, hCl52, hCl53⟩

  have hCombDisk : IsCombDisk2 N₀ tris₀ :=
    ⟨hNe_tris₀, hNodup_tris₀, hCard3_tris₀, hMult_1or2, hVertLinks,
     hSkelConn, hBdryNonempty, hBdryConn, hEuler⟩

  
  have hPerimLoop : ∀ (N_v : ℕ) (emb : Fin N₀ → Fin N_v) (geom2D : (Fin N_v → ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      (∀ x : Fin N₀, geom2D (Pi.single (emb x) (1 : ℝ)) = pos₀ x) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        geom2D (polyCycleLoop (cyc₀.map emb) t) = sqPerimParam 1 (8 * t) := by
    intro N_v emb geom2D hGeom t ⟨ht0, ht1⟩
    let L : List (Fin N_v) := cyc₀.map emb
    have hLenL : L.length = 8 * G := by rw [List.length_map, hLen_cyc₀]
    have hL_ne : L.length ≠ 0 := by omega
    have hGetL : ∀ (k : ℕ) (hk : k < L.length),
        L[k]'hk = emb (vGrid (perimGrid ⟨k, by rw [← hLenL]; exact hk⟩)) := by
      intro k hk
      dsimp only [L]
      rw [List.getElem_map, hGet_cyc₀]

    have hGeom_twoPt : ∀ (x₀ x₁ : Fin N₀) (α : ℝ),
        geom2D (fun j : Fin N_v =>
          (if j = emb x₀ then 1 - α else 0) + (if j = emb x₁ then α else 0)) =
          (1 - α) • pos₀ x₀ + α • pos₀ x₁ := by
      intro x₀ x₁ α
      have hVec : (fun j : Fin N_v =>
          (if j = emb x₀ then 1 - α else 0) + (if j = emb x₁ then α else 0)) =
          (1 - α) • Pi.single (emb x₀) (1 : ℝ) + α • Pi.single (emb x₁) (1 : ℝ) := by
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_ite, mul_one, mul_zero]
      rw [hVec, map_add, map_smul, map_smul, hGeom x₀, hGeom x₁]

    rcases eq_or_lt_of_le ht1 with rfl | hlt1
    · 
      have hLoop1 : polyCycleLoop L 1 =
          fun j : Fin N_v =>
            (if j = emb (vGrid (perimGrid ⟨0, h8G_pos⟩)) then (1 : ℝ) - 0 else 0) +
            (if j = emb (vGrid (perimGrid (kNext ⟨0, h8G_pos⟩))) then (0 : ℝ) else 0) := by
        dsimp only [polyCycleLoop]
        rw [dif_neg hL_ne]
        have hs0 : (L.length : ℝ) * ((1 : ℝ) - (Int.floor (1 : ℝ) : ℝ)) = 0 := by
          rw [Int.floor_one]; norm_num
        have hk0_eq : min (L.length - 1) (Int.floor (0 : ℝ)).toNat = 0 := by norm_num
        funext j
        simp only [hs0, hk0_eq, Nat.cast_zero, sub_zero]
        rw [hGetL 0 (by omega), hGetL ((0 + 1) % L.length) (Nat.mod_lt _ (by omega))]
        have hkn_eq :
            (⟨(0 + 1) % L.length, by rw [hLenL]; exact Nat.mod_lt _ h8G_pos⟩ : Fin (8 * G)) =
              kNext ⟨0, h8G_pos⟩ := by
          ext; simp only [kNext, hLenL]
        rw [hkn_eq]
      rw [hLoop1, hGeom_twoPt]
      rw [(hPerim_q1 ⟨0, h8G_pos⟩ h2G_pos).1, hpos₀_val]
      have hfl1 : Int.floor ((8 * (1 : ℝ)) / (8 * (1 : ℝ))) = 1 := by norm_num
      simp only [sqPerimParam, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hfl1, Int.cast_one]
      rw [if_pos (by norm_num)]
      ext <;> dsimp <;> push_cast <;> field_simp [hG_ne] <;> ring

    · 
      have hfl_t : Int.floor t = 0 := by
        rw [Int.floor_eq_iff]
        norm_num
        exact ⟨ht0, hlt1⟩
      let s : ℝ := ((8 * G : ℕ) : ℝ) * t
      have hs_nonneg : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) ht0
      have hs_lt : s < ((8 * G : ℕ) : ℝ) := by
        have h8G_rpos : (0 : ℝ) < ((8 * G : ℕ) : ℝ) := Nat.cast_pos.mpr h8G_pos
        nlinarith
      let k₀ : ℕ := (Int.floor s).toNat
      have hfl_s_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs_nonneg
      have hfl_s_lt : Int.floor s < (8 * G : ℤ) := by
        rw [Int.floor_lt]
        exact_mod_cast hs_lt
      have hk₀_int : (k₀ : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl_s_nonneg
      have hk₀_lt : k₀ < 8 * G := by omega
      have hk₀_min : min (8 * G - 1) k₀ = k₀ := min_eq_right (by omega)
      have hk₀_real : (k₀ : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hk₀_int
      let α : ℝ := s - (k₀ : ℝ)
      have hα0 : 0 ≤ α := by
        dsimp only [α]; rw [hk₀_real]; linarith [Int.floor_le s]
      have hα1 : α < 1 := by
        dsimp only [α]; rw [hk₀_real]; linarith [Int.lt_floor_add_one s]
      have hkα_div : ((k₀ : ℝ) + α) / (G : ℝ) = 8 * t := by
        have hsum : (k₀ : ℝ) + α = s := by dsimp only [α]; ring
        rw [hsum]
        dsimp only [s]
        push_cast
        field_simp [hG_ne]

      have hLoop_t : polyCycleLoop L t =
          fun j : Fin N_v =>
            (if j = emb (vGrid (perimGrid ⟨k₀, hk₀_lt⟩)) then 1 - α else 0) +
            (if j = emb (vGrid (perimGrid (kNext ⟨k₀, hk₀_lt⟩))) then α else 0) := by
        dsimp only [polyCycleLoop]
        rw [dif_neg hL_ne]
        have hs_eq : (L.length : ℝ) * (t - (Int.floor t : ℝ)) = s := by
          rw [hLenL, hfl_t, Int.cast_zero, sub_zero]
        have hk_eq : min (L.length - 1) (Int.floor s).toNat = k₀ := by
          rw [hLenL]; exact hk₀_min
        funext j
        simp only [hs_eq, hk_eq]
        rw [hGetL k₀ (by rw [hLenL]; exact hk₀_lt),
            hGetL ((k₀ + 1) % L.length) (Nat.mod_lt _ (by omega))]
        have hkn_eq :
            (⟨(k₀ + 1) % L.length, by rw [hLenL]; exact Nat.mod_lt _ h8G_pos⟩ : Fin (8 * G)) =
              kNext ⟨k₀, hk₀_lt⟩ := by
          ext; simp only [kNext, hLenL]
        rw [hkn_eq]

      rw [hLoop_t, hGeom_twoPt]
      have hfl_sq : Int.floor ((8 * t) / (8 * (1 : ℝ))) = 0 := by
        rw [show (8 * t) / (8 * (1 : ℝ)) = t by ring]
        exact hfl_t
      simp only [sqPerimParam, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hfl_sq,
        Int.cast_zero, mul_zero, sub_zero]

      by_cases hk1 : k₀ < 2 * G
      · obtain ⟨hp0, hp1⟩ := hPerim_q1 ⟨k₀, hk₀_lt⟩ hk1
        have hk1_r : (k₀ : ℝ) + 1 ≤ 2 * (G : ℝ) := by exact_mod_cast (show k₀ + 1 ≤ 2 * G by omega)
        have h8t_lt2 : 8 * t < 2 * 1 := by
          rw [← hkα_div, div_lt_iff₀ hG_pos]; linarith
        rw [if_pos h8t_lt2, hp0, hp1, hpos₀_val, hpos₀_val]
        ext <;> dsimp
        · push_cast; field_simp [hG_ne]; ring
        · rw [← hkα_div]; push_cast; field_simp [hG_ne]; ring
      · by_cases hk2 : k₀ < 4 * G
        · obtain ⟨hp0, hp1⟩ := hPerim_q2 ⟨k₀, hk₀_lt⟩ (by change 2 * G ≤ k₀; omega) hk2
          have hk2_lo : 2 * (G : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (show 2 * G ≤ k₀ by omega)
          have hk2_hi : (k₀ : ℝ) + 1 ≤ 4 * (G : ℝ) := by exact_mod_cast (show k₀ + 1 ≤ 4 * G by omega)
          have h8t_ge2 : ¬ (8 * t < 2 * 1) := by
            rw [not_lt, ← hkα_div, le_div_iff₀ hG_pos]; linarith
          have h8t_lt4 : 8 * t < 4 * 1 := by
            rw [← hkα_div, div_lt_iff₀ hG_pos]; linarith
          rw [if_neg h8t_ge2, if_pos h8t_lt4, hp0, hp1, hpos₀_val, hpos₀_val]
          have hsub0 : ((4 * G - k₀ : ℕ) : ℝ) = ((4 * G : ℕ) : ℝ) - (k₀ : ℝ) :=
            Nat.cast_sub (by omega)
          have hsub1 : ((4 * G - (k₀ + 1) : ℕ) : ℝ) = ((4 * G : ℕ) : ℝ) - ((k₀ + 1 : ℕ) : ℝ) :=
            Nat.cast_sub (by omega)
          ext <;> dsimp
          · rw [hsub0, hsub1, ← hkα_div]; push_cast; field_simp [hG_ne]; ring
          · push_cast; field_simp [hG_ne]; ring
        · by_cases hk3 : k₀ < 6 * G
          · obtain ⟨hp0, hp1⟩ := hPerim_q3 ⟨k₀, hk₀_lt⟩ (by change 4 * G ≤ k₀; omega) hk3
            have hk3_lo : 4 * (G : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (show 4 * G ≤ k₀ by omega)
            have hk3_hi : (k₀ : ℝ) + 1 ≤ 6 * (G : ℝ) := by exact_mod_cast (show k₀ + 1 ≤ 6 * G by omega)
            have h8t_ge4 : 4 ≤ 8 * t := by
              rw [← hkα_div, le_div_iff₀ hG_pos]; linarith
            have h8t_lt6 : 8 * t < 6 * 1 := by
              rw [← hkα_div, div_lt_iff₀ hG_pos]; linarith
            rw [if_neg (by linarith), if_neg (by linarith), if_pos h8t_lt6, hp0, hp1, hpos₀_val, hpos₀_val]
            have hsub0 : ((6 * G - k₀ : ℕ) : ℝ) = ((6 * G : ℕ) : ℝ) - (k₀ : ℝ) :=
              Nat.cast_sub (by omega)
            have hsub1 : ((6 * G - (k₀ + 1) : ℕ) : ℝ) = ((6 * G : ℕ) : ℝ) - ((k₀ + 1 : ℕ) : ℝ) :=
              Nat.cast_sub (by omega)
            ext <;> dsimp
            · push_cast; field_simp [hG_ne]; ring
            · rw [hsub0, hsub1, ← hkα_div]; push_cast; field_simp [hG_ne]; ring
          · obtain ⟨hp0, hp1⟩ := hPerim_q4 ⟨k₀, hk₀_lt⟩ (by change 6 * G ≤ k₀; omega)
            have hk4_lo : 6 * (G : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (show 6 * G ≤ k₀ by omega)
            have h8t_ge6 : 6 ≤ 8 * t := by
              rw [← hkα_div, le_div_iff₀ hG_pos]; linarith
            rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
                hp0, hp1, hpos₀_val, hpos₀_val]
            have hsub0 : ((k₀ - 6 * G : ℕ) : ℝ) = (k₀ : ℝ) - ((6 * G : ℕ) : ℝ) :=
              Nat.cast_sub (by omega)
            have hsub1 : ((k₀ + 1 - 6 * G : ℕ) : ℝ) = ((k₀ + 1 : ℕ) : ℝ) - ((6 * G : ℕ) : ℝ) :=
              Nat.cast_sub (by omega)
            ext <;> dsimp
            · rw [hsub0, hsub1, ← hkα_div]; push_cast; field_simp [hG_ne]; ring
            · push_cast; field_simp [hG_ne]; ring

  exact ⟨N₀, vGrid, uOf, pos₀, tris₀, cyc₀,
    hu_left, hv_right, hpos₀_val, hCombDisk, hBdryWalk, hPerimBdry, hPerimLoop, hCellBounds⟩


theorem pecs_comb_disk2_interior_edge_subdiv : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (a b m_new : Fin N),
      let e : Finset (Fin N) := {a, b}
      let tris' : List (Finset (Fin N)) := tris.flatMap (fun f =>
        if decide (e ⊆ f) then [insert m_new (f.erase b), insert m_new (f.erase a)] else [f])
      IsCombDisk2 N tris →
      a ≠ b →
      e ∈ surf2Edges N tris →
      e ∉ surf2BdryEdges N tris →
      m_new ∉ surf2Verts N tris →
      IsCombDisk2 N tris' ∧
      surf2Verts N tris' = insert m_new (surf2Verts N tris) ∧
      surf2BdryEdges N tris' = surf2BdryEdges N tris ∧
      (∀ f' ∈ tris', ¬ (e ⊆ f')) ∧
      ({a, m_new} : Finset (Fin N)) ∈ surf2Edges N tris' ∧
      ({b, m_new} : Finset (Fin N)) ∈ surf2Edges N tris' ∧
      (∀ e' : Finset (Fin N), e'.card = 2 → m_new ∉ e' → e' ≠ e →
        (e' ∈ surf2Edges N tris' ↔ e' ∈ surf2Edges N tris) ∧
        (tris'.filter (fun f => decide (e' ⊆ f))).length =
          (tris.filter (fun f => decide (e' ⊆ f))).length) ∧
      (∀ f' ∈ tris',
        (f' ∈ tris ∧ ¬ (e ⊆ f')) ∨
        (∃ f ∈ tris, e ⊆ f ∧ (f' = insert m_new (f.erase b) ∨ f' = insert m_new (f.erase a)))) :=
by
  intro N tris a b m_new e tris' hDisk hab he_edge he_nbdry hm_not
  rcases hDisk with ⟨_hNe, hNodup, hCard3, hEdgeMult, hVertLinks, hSkelConn, hBdryNe, hBdryConn, hEuler⟩
  have he_card : e.card = 2 := Finset.card_pair hab

  
  have hMult_e : (tris.filter (fun f => decide (e ⊆ f))).length = 2 := by
    rcases hEdgeMult e he_edge with h1 | h2
    · exfalso
      exact he_nbdry (Finset.mem_filter.mpr ⟨he_edge, h1⟩)
    · exact h2
  have hLNodup : (tris.filter (fun f => decide (e ⊆ f))).Nodup := hNodup.filter _
  have hPairEx : ∃ f₁ f₂ : Finset (Fin N),
      tris.filter (fun f => decide (e ⊆ f)) = [f₁, f₂] ∧ f₁ ≠ f₂ := by
    rcases hL : tris.filter (fun f => decide (e ⊆ f)) with _ | ⟨f₁, _ | ⟨f₂, _ | ⟨f₃, tl⟩⟩⟩
    · simp [hL] at hMult_e
    · simp [hL] at hMult_e
    · refine ⟨f₁, f₂, rfl, ?_⟩
      rw [hL, List.nodup_cons] at hLNodup
      exact fun hEq => hLNodup.1 (by simp [hEq])
    · simp [hL] at hMult_e
  obtain ⟨f₁, f₂, hL_eq, hf₁₂⟩ := hPairEx
  have hStarIff : ∀ f : Finset (Fin N), (f ∈ tris ∧ e ⊆ f) ↔ (f = f₁ ∨ f = f₂) := by
    intro f
    have hmem : f ∈ tris.filter (fun f => decide (e ⊆ f)) ↔ (f ∈ tris ∧ e ⊆ f) := by
      simp [List.mem_filter]
    rw [← hmem, hL_eq]
    simp
  have hf₁_mem : f₁ ∈ tris := ((hStarIff f₁).mpr (Or.inl rfl)).1
  have he_f₁ : e ⊆ f₁ := ((hStarIff f₁).mpr (Or.inl rfl)).2
  have hf₂_mem : f₂ ∈ tris := ((hStarIff f₂).mpr (Or.inr rfl)).1
  have he_f₂ : e ⊆ f₂ := ((hStarIff f₂).mpr (Or.inr rfl)).2

  have hUnpackApex : ∀ f ∈ tris, e ⊆ f →
      ∃ c : Fin N, c ≠ a ∧ c ≠ b ∧ f = {a, b, c} ∧ f.erase b = {a, c} ∧ f.erase a = {b, c} := by
    intro f hf_mem hef
    have hf_card : f.card = 3 := hCard3 f hf_mem
    have hsdiff_card : (f \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset hef, hf_card, he_card]
    obtain ⟨c, hfe⟩ := Finset.card_eq_one.mp hsdiff_card
    have hc_sdiff : c ∈ f \ e := by rw [hfe]; exact Finset.mem_singleton_self c
    rw [Finset.mem_sdiff] at hc_sdiff
    rcases hc_sdiff with ⟨hc_f, hc_ne_e⟩
    have hca : c ≠ a := fun h => hc_ne_e (by rw [h]; simp [e])
    have hcb : c ≠ b := fun h => hc_ne_e (by rw [h]; simp [e])
    have hf_eq : f = {a, b, c} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_cases hze : z ∈ e
        · have hze' : z = a ∨ z = b := by simpa [e] using hze
          rcases hze' with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · have hzs : z ∈ f \ e := Finset.mem_sdiff.mpr ⟨hz, hze⟩
          rw [hfe, Finset.mem_singleton] at hzs
          exact Or.inr (Or.inr hzs)
      · rintro (rfl | rfl | rfl)
        · exact hef (by simp [e])
        · exact hef (by simp [e])
        · exact hc_f
    have her_b : f.erase b = {a, c} := by
      rw [hf_eq]
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzb, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd rfl hzb
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hab, Or.inl rfl⟩
        · exact ⟨hcb, Or.inr (Or.inr rfl)⟩
    have her_a : f.erase a = {b, c} := by
      rw [hf_eq]
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hza, rfl | rfl | rfl⟩
        · exact absurd rfl hza
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hca, Or.inr (Or.inr rfl)⟩
    exact ⟨c, hca, hcb, hf_eq, her_b, her_a⟩

  obtain ⟨c₁, hc₁a, hc₁b, hf₁_eq, hf₁_erb, hf₁_era⟩ := hUnpackApex f₁ hf₁_mem he_f₁
  obtain ⟨c₂, hc₂a, hc₂b, hf₂_eq, hf₂_erb, hf₂_era⟩ := hUnpackApex f₂ hf₂_mem he_f₂
  have hc₁₂ : c₁ ≠ c₂ := fun h => hf₁₂ (by rw [hf₁_eq, hf₂_eq, h])

  let R : List (Finset (Fin N)) := (tris.erase f₁).erase f₂
  have hp₁ : tris.Perm (f₁ :: tris.erase f₁) := List.perm_cons_erase hf₁_mem
  have hf₂_er : f₂ ∈ tris.erase f₁ := (List.mem_erase_of_ne hf₁₂.symm).mpr hf₂_mem
  have hp₂ : (tris.erase f₁).Perm (f₂ :: R) := List.perm_cons_erase hf₂_er
  have hPerm_f : tris.Perm (f₁ :: f₂ :: R) := hp₁.trans (hp₂.cons f₁)
  have hPerm₀ : tris.Perm (({a, b, c₁} : Finset (Fin N)) :: ({a, b, c₂} : Finset (Fin N)) :: R) := by
    simpa only [← hf₁_eq, ← hf₂_eq] using hPerm_f
  have hConsNodup : (f₁ :: f₂ :: R).Nodup := hPerm_f.nodup_iff.mp hNodup
  have hf₁_not_R : f₁ ∉ R := fun h => (List.nodup_cons.mp hConsNodup).1 (List.mem_cons_of_mem f₂ h)
  have hf₂_not_R : f₂ ∉ R := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hConsNodup).2).1 h
  have hRNodup : R.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hConsNodup).2).2
  have hR_sub : ∀ f ∈ R, f ∈ tris := fun f hf =>
    hPerm_f.mem_iff.mpr (List.mem_cons_of_mem f₁ (List.mem_cons_of_mem f₂ hf))
  have hR_no_e : ∀ f ∈ R, ¬ (e ⊆ f) := by
    intro f hf hef
    rcases (hStarIff f).mp ⟨hR_sub f hf, hef⟩ with rfl | rfl
    · exact hf₁_not_R hf
    · exact hf₂_not_R hf

  let g₁ₐ : Finset (Fin N) := {m_new, a, c₁}
  let g₁ᵦ : Finset (Fin N) := {m_new, b, c₁}
  let g₂ₐ : Finset (Fin N) := {m_new, a, c₂}
  let g₂ᵦ : Finset (Fin N) := {m_new, b, c₂}
  let stepFn : Finset (Fin N) → List (Finset (Fin N)) := fun f =>
    if decide (e ⊆ f) then [insert m_new (f.erase b), insert m_new (f.erase a)] else [f]
  have hStep_f₁ : stepFn f₁ = [g₁ₐ, g₁ᵦ] := by
    simp only [stepFn, g₁ₐ, g₁ᵦ, decide_eq_true he_f₁, ↓reduceIte, hf₁_erb, hf₁_era]
  have hStep_f₂ : stepFn f₂ = [g₂ₐ, g₂ᵦ] := by
    simp only [stepFn, g₂ₐ, g₂ᵦ, decide_eq_true he_f₂, ↓reduceIte, hf₂_erb, hf₂_era]
  have hFlatSingle : ∀ L : List (Finset (Fin N)), L.flatMap (fun f => [f]) = L := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hStep_R : R.flatMap stepFn = R := by
    calc R.flatMap stepFn
        = R.flatMap (fun f => [f]) := by
            refine List.flatMap_congr (fun f hf => ?_)
            simp only [stepFn, decide_eq_false (hR_no_e f hf), Bool.false_eq_true, ↓reduceIte]
      _ = R := hFlatSingle R
  have hPerm' : tris'.Perm (g₁ₐ :: g₁ᵦ :: g₂ₐ :: g₂ᵦ :: R) := by
    have hp_flat : (tris.flatMap stepFn).Perm ((f₁ :: f₂ :: R).flatMap stepFn) :=
      hPerm_f.flatMap (fun _ _ => List.Perm.refl _)
    simpa only [List.flatMap_cons, hStep_f₁, hStep_f₂, hStep_R, List.cons_append, List.nil_append]
      using hp_flat

  have hMem₀ : ∀ f : Finset (Fin N), f ∈ tris ↔
      f = ({a, b, c₁} : Finset (Fin N)) ∨ f = ({a, b, c₂} : Finset (Fin N)) ∨ f ∈ R := by
    intro f
    rw [hPerm₀.mem_iff]
    simp only [List.mem_cons]
  have hMem' : ∀ F : Finset (Fin N), F ∈ tris' ↔
      F = g₁ₐ ∨ F = g₁ᵦ ∨ F = g₂ₐ ∨ F = g₂ᵦ ∨ F ∈ R := by
    intro F
    rw [hPerm'.mem_iff]
    simp only [List.mem_cons]

  
  have hm_not_tri : ∀ f ∈ tris, m_new ∉ f := by
    intro f hf hm
    exact hm_not (Finset.mem_filter.mpr ⟨Finset.mem_univ m_new, f, hf, hm⟩)
  have hm_R : ∀ f ∈ R, m_new ∉ f := fun f hf => hm_not_tri f (hR_sub f hf)
  have hma : m_new ≠ a := fun h => hm_not_tri f₁ hf₁_mem (by rw [h, hf₁_eq]; simp)
  have hmb : m_new ≠ b := fun h => hm_not_tri f₁ hf₁_mem (by rw [h, hf₁_eq]; simp)
  have hmc₁ : m_new ≠ c₁ := fun h => hm_not_tri f₁ hf₁_mem (by rw [h, hf₁_eq]; simp)
  have hmc₂ : m_new ≠ c₂ := fun h => hm_not_tri f₂ hf₂_mem (by rw [h, hf₂_eq]; simp)

  have ha_V : a ∈ surf2Verts N tris :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, f₁, hf₁_mem, by rw [hf₁_eq]; simp⟩
  have hb_V : b ∈ surf2Verts N tris :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b, f₁, hf₁_mem, by rw [hf₁_eq]; simp⟩
  have hc₁_V : c₁ ∈ surf2Verts N tris :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, f₁, hf₁_mem, by rw [hf₁_eq]; simp⟩
  have hc₂_V : c₂ ∈ surf2Verts N tris :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, f₂, hf₂_mem, by rw [hf₂_eq]; simp⟩

  have hg₁ₐ_in' : g₁ₐ ∈ tris' := (hMem' g₁ₐ).mpr (Or.inl rfl)
  have hg₁ᵦ_in' : g₁ᵦ ∈ tris' := (hMem' g₁ᵦ).mpr (Or.inr (Or.inl rfl))
  have hg₂ₐ_in' : g₂ₐ ∈ tris' := (hMem' g₂ₐ).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hg₂ᵦ_in' : g₂ᵦ ∈ tris' := (hMem' g₂ᵦ).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hR_sub' : ∀ f ∈ R, f ∈ tris' := fun f hf =>
    (hMem' f).mpr (Or.inr (Or.inr (Or.inr (Or.inr hf))))

  have hLen' : tris'.length = tris.length + 2 := by
    have h1 := hPerm'.length_eq
    have h0 := hPerm₀.length_eq
    simp only [List.length_cons] at h1 h0
    omega
  have hNe' : tris' ≠ [] := by
    intro hNil
    rw [hNil, List.length_nil] at hLen'
    omega

  have hCardTriple : ∀ x y z : Fin N, x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin N)).card = 3 := by
    intro x y z hxy hxz hyz
    have hx_not : x ∉ ({y, z} : Finset (Fin N)) := by simp [hxy, hxz]
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_pair hyz]
  have hCard3' : ∀ f' ∈ tris', f'.card = 3 := by
    intro f' hf'
    rw [hMem'] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | hfR
    · exact hCardTriple m_new a c₁ hma hmc₁ hc₁a.symm
    · exact hCardTriple m_new b c₁ hmb hmc₁ hc₁b.symm
    · exact hCardTriple m_new a c₂ hma hmc₂ hc₂a.symm
    · exact hCardTriple m_new b c₂ hmb hmc₂ hc₂b.symm
    · exact hCard3 f' (hR_sub f' hfR)

  have hNodup' : tris'.Nodup := by
    rw [hPerm'.nodup_iff]
    have hg₁ₐ_not_R : g₁ₐ ∉ R := fun h => hm_R g₁ₐ h (by simp [g₁ₐ])
    have hg₁ᵦ_not_R : g₁ᵦ ∉ R := fun h => hm_R g₁ᵦ h (by simp [g₁ᵦ])
    have hg₂ₐ_not_R : g₂ₐ ∉ R := fun h => hm_R g₂ₐ h (by simp [g₂ₐ])
    have hg₂ᵦ_not_R : g₂ᵦ ∉ R := fun h => hm_R g₂ᵦ h (by simp [g₂ᵦ])
    have h_1a_1b : g₁ₐ ≠ g₁ᵦ := fun h => by
      have ha_in : a ∈ g₁ᵦ := h ▸ (by simp [g₁ₐ])
      simp [g₁ᵦ, hma.symm, hab, hc₁a.symm] at ha_in
    have h_1a_2a : g₁ₐ ≠ g₂ₐ := fun h => by
      have hc_in : c₁ ∈ g₂ₐ := h ▸ (by simp [g₁ₐ])
      simp [g₂ₐ, hmc₁.symm, hc₁a, hc₁₂] at hc_in
    have h_1a_2b : g₁ₐ ≠ g₂ᵦ := fun h => by
      have ha_in : a ∈ g₂ᵦ := h ▸ (by simp [g₁ₐ])
      simp [g₂ᵦ, hma.symm, hab, hc₂a.symm] at ha_in
    have h_1b_2a : g₁ᵦ ≠ g₂ₐ := fun h => by
      have hb_in : b ∈ g₂ₐ := h ▸ (by simp [g₁ᵦ])
      simp [g₂ₐ, hmb.symm, hab.symm, hc₂b.symm] at hb_in
    have h_1b_2b : g₁ᵦ ≠ g₂ᵦ := fun h => by
      have hc_in : c₁ ∈ g₂ᵦ := h ▸ (by simp [g₁ᵦ])
      simp [g₂ᵦ, hmc₁.symm, hc₁b, hc₁₂] at hc_in
    have h_2a_2b : g₂ₐ ≠ g₂ᵦ := fun h => by
      have ha_in : a ∈ g₂ᵦ := h ▸ (by simp [g₂ₐ])
      simp [g₂ᵦ, hma.symm, hab, hc₂a.symm] at ha_in
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, ?_, hRNodup⟩
    · simp [h_1a_1b, h_1a_2a, h_1a_2b, hg₁ₐ_not_R]
    · simp [h_1b_2a, h_1b_2b, hg₁ᵦ_not_R]
    · simp [h_2a_2b, hg₂ₐ_not_R]
    · exact hg₂ᵦ_not_R

  have hVertsEq : surf2Verts N tris' = insert m_new (surf2Verts N tris) := by
    ext v
    simp only [surf2Verts, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨F, hF, hvF⟩
      rw [hMem'] at hF
      rcases hF with rfl | rfl | rfl | rfl | hFR
      · simp only [g₁ₐ, Finset.mem_insert, Finset.mem_singleton] at hvF
        rcases hvF with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨f₁, hf₁_mem, by rw [hf₁_eq]; simp⟩
        · exact Or.inr ⟨f₁, hf₁_mem, by rw [hf₁_eq]; simp⟩
      · simp only [g₁ᵦ, Finset.mem_insert, Finset.mem_singleton] at hvF
        rcases hvF with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨f₁, hf₁_mem, by rw [hf₁_eq]; simp⟩
        · exact Or.inr ⟨f₁, hf₁_mem, by rw [hf₁_eq]; simp⟩
      · simp only [g₂ₐ, Finset.mem_insert, Finset.mem_singleton] at hvF
        rcases hvF with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨f₂, hf₂_mem, by rw [hf₂_eq]; simp⟩
        · exact Or.inr ⟨f₂, hf₂_mem, by rw [hf₂_eq]; simp⟩
      · simp only [g₂ᵦ, Finset.mem_insert, Finset.mem_singleton] at hvF
        rcases hvF with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨f₂, hf₂_mem, by rw [hf₂_eq]; simp⟩
        · exact Or.inr ⟨f₂, hf₂_mem, by rw [hf₂_eq]; simp⟩
      · exact Or.inr ⟨F, hR_sub F hFR, hvF⟩
    · rintro (rfl | ⟨f, hf, hvf⟩)
      · exact ⟨g₁ₐ, hg₁ₐ_in', by simp [g₁ₐ]⟩
      · rw [hMem₀] at hf
        rcases hf with rfl | rfl | hfR
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
          rcases hvf with rfl | rfl | rfl
          · exact ⟨g₁ₐ, hg₁ₐ_in', by simp [g₁ₐ]⟩
          · exact ⟨g₁ᵦ, hg₁ᵦ_in', by simp [g₁ᵦ]⟩
          · exact ⟨g₁ₐ, hg₁ₐ_in', by simp [g₁ₐ]⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
          rcases hvf with rfl | rfl | rfl
          · exact ⟨g₂ₐ, hg₂ₐ_in', by simp [g₂ₐ]⟩
          · exact ⟨g₂ᵦ, hg₂ᵦ_in', by simp [g₂ᵦ]⟩
          · exact ⟨g₂ₐ, hg₂ₐ_in', by simp [g₂ₐ]⟩
        · exact ⟨f, hR_sub' f hfR, hvf⟩

  have hVertsCard' : (surf2Verts N tris').card = (surf2Verts N tris).card + 1 := by
    rw [hVertsEq, Finset.card_insert_of_notMem hm_not]

  have hNoE' : ∀ f' ∈ tris', ¬ (e ⊆ f') := by
    intro f' hf' hef'
    rw [hMem'] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | hfR
    · have hb_in : b ∈ g₁ₐ := hef' (by simp [e])
      simp [g₁ₐ, hmb.symm, hab.symm, hc₁b.symm] at hb_in
    · have ha_in : a ∈ g₁ᵦ := hef' (by simp [e])
      simp [g₁ᵦ, hma.symm, hab, hc₁a.symm] at ha_in
    · have hb_in : b ∈ g₂ₐ := hef' (by simp [e])
      simp [g₂ₐ, hmb.symm, hab.symm, hc₂b.symm] at hb_in
    · have ha_in : a ∈ g₂ᵦ := hef' (by simp [e])
      simp [g₂ᵦ, hma.symm, hab, hc₂a.symm] at ha_in
    · exact hR_no_e f' hfR hef'

  
  have hFilterConsLen : ∀ (x : Finset (Fin N)) (xs : List (Finset (Fin N)))
      (P : Finset (Fin N) → Bool),
      ((x :: xs).filter P).length = (if P x then 1 else 0) + (xs.filter P).length := by
    intro x xs P
    cases hP : P x
    · simp [hP]
    · simp [hP]; omega

  have hFilterLen' : ∀ P : Finset (Fin N) → Bool,
      (tris'.filter P).length =
        (if P g₁ₐ then 1 else 0) + (if P g₁ᵦ then 1 else 0) +
        (if P g₂ₐ then 1 else 0) + (if P g₂ᵦ then 1 else 0) + (R.filter P).length := by
    intro P
    rw [(hPerm'.filter P).length_eq, hFilterConsLen, hFilterConsLen, hFilterConsLen, hFilterConsLen]
    omega

  have hFilterLen₀ : ∀ P : Finset (Fin N) → Bool,
      (tris.filter P).length =
        (if P ({a, b, c₁} : Finset (Fin N)) then 1 else 0) +
        (if P ({a, b, c₂} : Finset (Fin N)) then 1 else 0) + (R.filter P).length := by
    intro P
    rw [(hPerm₀.filter P).length_eq, hFilterConsLen, hFilterConsLen]
    omega

  have hMemEdgesIff : ∀ (T : List (Finset (Fin N))) (E : Finset (Fin N)),
      E ∈ surf2Edges N T ↔ E.card = 2 ∧ 0 < (T.filter (fun f => decide (E ⊆ f))).length := by
    intro T E
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
      List.length_pos_iff_exists_mem, List.mem_filter, decide_eq_true_eq]

  have hMemBdryIff : ∀ (T : List (Finset (Fin N))) (E : Finset (Fin N)),
      E ∈ surf2BdryEdges N T ↔
        E.card = 2 ∧ (T.filter (fun f => decide (E ⊆ f))).length = 1 := by
    intro T E
    rw [surf2BdryEdges, Finset.mem_filter, hMemEdgesIff]
    constructor
    · rintro ⟨⟨hc, _⟩, h1⟩
      exact ⟨hc, h1⟩
    · rintro ⟨hc, h1⟩
      exact ⟨⟨hc, by omega⟩, h1⟩

  have hNewPairSub : ∀ (u x y : Fin N), u ≠ m_new →
      (({u, m_new} : Finset (Fin N)) ⊆ ({m_new, x, y} : Finset (Fin N)) ↔ (u = x ∨ u = y)) := by
    intro u x y hum
    constructor
    · intro hsub
      have hu : u ∈ ({m_new, x, y} : Finset (Fin N)) := hsub (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact absurd rfl hum
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> intro z hz <;>
        (simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)

  have hNewEdgeMult : ∀ u : Fin N, u ≠ m_new →
      (tris'.filter (fun f => decide (({u, m_new} : Finset (Fin N)) ⊆ f))).length =
        if (u = a ∨ u = b ∨ u = c₁ ∨ u = c₂) then 2 else 0 := by
    intro u hum
    have hR0 : (R.filter (fun f => decide (({u, m_new} : Finset (Fin N)) ⊆ f))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro f hf
      simp only [decide_eq_true_eq]
      intro hsub
      exact hm_R f hf (hsub (by simp))
    rw [hFilterLen', hR0]
    have h1a : decide (({u, m_new} : Finset (Fin N)) ⊆ g₁ₐ) = decide (u = a ∨ u = c₁) :=
      decide_eq_decide.mpr (hNewPairSub u a c₁ hum)
    have h1b : decide (({u, m_new} : Finset (Fin N)) ⊆ g₁ᵦ) = decide (u = b ∨ u = c₁) :=
      decide_eq_decide.mpr (hNewPairSub u b c₁ hum)
    have h2a : decide (({u, m_new} : Finset (Fin N)) ⊆ g₂ₐ) = decide (u = a ∨ u = c₂) :=
      decide_eq_decide.mpr (hNewPairSub u a c₂ hum)
    have h2b : decide (({u, m_new} : Finset (Fin N)) ⊆ g₂ᵦ) = decide (u = b ∨ u = c₂) :=
      decide_eq_decide.mpr (hNewPairSub u b c₂ hum)
    rw [h1a, h1b, h2a, h2b]
    by_cases hua : u = a
    · subst hua; simp [hab, hc₁a.symm, hc₂a.symm]
    · by_cases hub : u = b
      · subst hub; simp [hua, hc₁b.symm, hc₂b.symm]
      · by_cases huc₁ : u = c₁
        · subst huc₁; simp [hua, hub, hc₁₂]
        · by_cases huc₂ : u = c₂
          · subst huc₂; simp [hua, hub, huc₁]
          · simp [hua, hub, huc₁, huc₂]

  have hEdgeA : ({a, m_new} : Finset (Fin N)) ∈ surf2Edges N tris' := by
    rw [hMemEdgesIff]
    refine ⟨Finset.card_pair hma.symm, ?_⟩
    rw [hNewEdgeMult a hma.symm]
    simp
  have hEdgeB : ({b, m_new} : Finset (Fin N)) ∈ surf2Edges N tris' := by
    rw [hMemEdgesIff]
    refine ⟨Finset.card_pair hmb.symm, ?_⟩
    rw [hNewEdgeMult b hmb.symm]
    simp
  have hEdgeC₁ : ({c₁, m_new} : Finset (Fin N)) ∈ surf2Edges N tris' := by
    rw [hMemEdgesIff]
    refine ⟨Finset.card_pair hmc₁.symm, ?_⟩
    rw [hNewEdgeMult c₁ hmc₁.symm]
    simp
  have hEdgeC₂ : ({c₂, m_new} : Finset (Fin N)) ∈ surf2Edges N tris' := by
    rw [hMemEdgesIff]
    refine ⟨Finset.card_pair hmc₂.symm, ?_⟩
    rw [hNewEdgeMult c₂ hmc₂.symm]
    simp

  have hMult_e_zero' : (tris'.filter (fun f => decide (e ⊆ f))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro f' hf'
    simpa using hNoE' f' hf'

  have hOtherEdges : ∀ e' : Finset (Fin N), e'.card = 2 → m_new ∉ e' → e' ≠ e →
      (e' ∈ surf2Edges N tris' ↔ e' ∈ surf2Edges N tris) ∧
      (tris'.filter (fun f => decide (e' ⊆ f))).length =
        (tris.filter (fun f => decide (e' ⊆ f))).length := by
    intro e' he'_card hm_ne' he'_ne
    have hApexSplit : ∀ c : Fin N, c ≠ a → c ≠ b →
        (if decide (e' ⊆ ({m_new, a, c} : Finset (Fin N))) then 1 else 0) +
        (if decide (e' ⊆ ({m_new, b, c} : Finset (Fin N))) then 1 else 0) =
          (if decide (e' ⊆ ({a, b, c} : Finset (Fin N))) then 1 else 0) := by
      intro c _hca _hcb
      have hSubA : e' ⊆ ({m_new, a, c} : Finset (Fin N)) ↔ e' ⊆ ({a, c} : Finset (Fin N)) := by
        constructor
        · intro h z hz
          have hzm : z ∈ ({m_new, a, c} : Finset (Fin N)) := h hz
          have hne : z ≠ m_new := fun hEq => hm_ne' (hEq ▸ hz)
          simpa [Finset.mem_insert, hne] using hzm
        · exact fun h => Finset.Subset.trans h (Finset.subset_insert m_new _)
      have hSubB : e' ⊆ ({m_new, b, c} : Finset (Fin N)) ↔ e' ⊆ ({b, c} : Finset (Fin N)) := by
        constructor
        · intro h z hz
          have hzm : z ∈ ({m_new, b, c} : Finset (Fin N)) := h hz
          have hne : z ≠ m_new := fun hEq => hm_ne' (hEq ▸ hz)
          simpa [Finset.mem_insert, hne] using hzm
        · exact fun h => Finset.Subset.trans h (Finset.subset_insert m_new _)
      have hNotBoth : ¬ (e' ⊆ ({a, c} : Finset (Fin N)) ∧ e' ⊆ ({b, c} : Finset (Fin N))) := by
        rintro ⟨hA, hB⟩
        have hSubC : e' ⊆ ({c} : Finset (Fin N)) := by
          intro z hz
          have hzA := hA hz
          have hzB := hB hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzA hzB ⊢
          rcases hzA with rfl | rfl
          · rcases hzB with hEq | hEq
            · exact absurd hEq hab
            · exact hEq
          · rfl
        have hle1 : e'.card ≤ ({c} : Finset (Fin N)).card := Finset.card_le_card hSubC
        rw [he'_card, Finset.card_singleton] at hle1
        omega
      have hSubABC : e' ⊆ ({a, b, c} : Finset (Fin N)) ↔
          (e' ⊆ ({a, c} : Finset (Fin N)) ∨ e' ⊆ ({b, c} : Finset (Fin N))) := by
        constructor
        · intro hABC
          by_cases hce : c ∈ e'
          · have hc_sub : ({c} : Finset (Fin N)) ⊆ e' := Finset.singleton_subset_iff.mpr hce
            have hs_card : (e' \ {c}).card = 1 := by
              rw [Finset.card_sdiff_of_subset hc_sub, he'_card, Finset.card_singleton]
            obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hs_card
            have hw_mem : w ∈ e' \ {c} := by rw [hw_eq]; exact Finset.mem_singleton_self w
            rw [Finset.mem_sdiff, Finset.mem_singleton] at hw_mem
            have hw_abc : w ∈ ({a, b, c} : Finset (Fin N)) := hABC hw_mem.1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_abc
            have he'_sub_wc : e' ⊆ ({w, c} : Finset (Fin N)) := by
              intro z hz
              by_cases hzc : z = c
              · simp [hzc]
              · have hzs : z ∈ e' \ {c} := Finset.mem_sdiff.mpr ⟨hz, Finset.notMem_singleton.mpr hzc⟩
                rw [hw_eq, Finset.mem_singleton] at hzs
                simp [hzs]
            rcases hw_abc with rfl | rfl | rfl
            · exact Or.inl he'_sub_wc
            · exact Or.inr he'_sub_wc
            · exact absurd rfl hw_mem.2
          · exfalso
            have hSubE : e' ⊆ e := by
              intro z hz
              have hz_abc := hABC hz
              have hzc : z ≠ c := fun hEq => hce (hEq ▸ hz)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz_abc
              rcases hz_abc with rfl | rfl | rfl
              · simp [e]
              · simp [e]
              · exact absurd rfl hzc
            have hEqE : e' = e :=
              (Finset.subset_iff_eq_of_card_le (by rw [he_card, he'_card])).mp hSubE
            exact he'_ne hEqE
        · rintro (hA | hB) <;> intro z hz
          · have hzA := hA hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzA ⊢
            tauto
          · have hzB := hB hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzB ⊢
            tauto
      have hDecA : decide (e' ⊆ ({m_new, a, c} : Finset (Fin N))) =
          decide (e' ⊆ ({a, c} : Finset (Fin N))) := decide_eq_decide.mpr hSubA
      have hDecB : decide (e' ⊆ ({m_new, b, c} : Finset (Fin N))) =
          decide (e' ⊆ ({b, c} : Finset (Fin N))) := decide_eq_decide.mpr hSubB
      have hDecABC : decide (e' ⊆ ({a, b, c} : Finset (Fin N))) =
          decide (e' ⊆ ({a, c} : Finset (Fin N)) ∨ e' ⊆ ({b, c} : Finset (Fin N))) :=
        decide_eq_decide.mpr hSubABC
      rw [hDecA, hDecB, hDecABC]
      by_cases hA : e' ⊆ ({a, c} : Finset (Fin N))
      · have hB : ¬ (e' ⊆ ({b, c} : Finset (Fin N))) := fun h => hNotBoth ⟨hA, h⟩
        simp [hA, hB]
      · by_cases hB : e' ⊆ ({b, c} : Finset (Fin N))
        · simp [hA, hB]
        · simp [hA, hB]
    have hLenEq : (tris'.filter (fun f => decide (e' ⊆ f))).length =
        (tris.filter (fun f => decide (e' ⊆ f))).length := by
      rw [hFilterLen', hFilterLen₀]
      have h1 := hApexSplit c₁ hc₁a hc₁b
      have h2 := hApexSplit c₂ hc₂a hc₂b
      dsimp only [g₁ₐ, g₁ᵦ, g₂ₐ, g₂ᵦ]
      omega
    refine ⟨?_, hLenEq⟩
    rw [hMemEdgesIff, hMemEdgesIff, hLenEq]

  have hUnpackMNewEdge : ∀ e' : Finset (Fin N), e'.card = 2 → m_new ∈ e' →
      ∃ u : Fin N, u ≠ m_new ∧ e' = {u, m_new} := by
    intro e' he'_card hm_in
    have hm_sub : ({m_new} : Finset (Fin N)) ⊆ e' := Finset.singleton_subset_iff.mpr hm_in
    have hs_card : (e' \ {m_new}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hm_sub, he'_card, Finset.card_singleton]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hs_card
    have hu_mem : u ∈ e' \ {m_new} := by rw [hu_eq]; exact Finset.mem_singleton_self u
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hu_mem
    refine ⟨u, hu_mem.2, ?_⟩
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      by_cases hzm : z = m_new
      · exact Or.inr hzm
      · have hzs : z ∈ e' \ {m_new} := Finset.mem_sdiff.mpr ⟨hz, Finset.notMem_singleton.mpr hzm⟩
        rw [hu_eq, Finset.mem_singleton] at hzs
        exact Or.inl hzs
    · rintro (rfl | rfl)
      · exact hu_mem.1
      · exact hm_in

  have hEdgesNotM : ∀ e₀ ∈ surf2Edges N tris, m_new ∉ e₀ := by
    intro e₀ he₀ hm_in
    rcases (Finset.mem_filter.mp he₀).2.2 with ⟨f, hf, hsub⟩
    exact hm_not_tri f hf (hsub hm_in)

  have hEdgesSetEq : surf2Edges N tris' =
      insert ({a, m_new} : Finset (Fin N))
        (insert ({b, m_new} : Finset (Fin N))
          (insert ({c₁, m_new} : Finset (Fin N))
            (insert ({c₂, m_new} : Finset (Fin N)) ((surf2Edges N tris).erase e)))) := by
    ext e'
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro he'
      rcases (hMemEdgesIff tris' e').mp he' with ⟨he'_card, hpos⟩
      by_cases hm_in : m_new ∈ e'
      · obtain ⟨u, hum, rfl⟩ := hUnpackMNewEdge e' he'_card hm_in
        rw [hNewEdgeMult u hum] at hpos
        by_cases hcond : u = a ∨ u = b ∨ u = c₁ ∨ u = c₂
        · rcases hcond with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · simp [hcond] at hpos
      · have he'_ne : e' ≠ e := by
          rintro rfl
          rw [hMult_e_zero'] at hpos
          omega
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨he'_ne, (hOtherEdges e' he'_card hm_in he'_ne).1.mp he'⟩)))
    · rintro (rfl | rfl | rfl | rfl | ⟨he'_ne, he'_orig⟩)
      · exact hEdgeA
      · exact hEdgeB
      · exact hEdgeC₁
      · exact hEdgeC₂
      · have he'_card : e'.card = 2 := (Finset.mem_filter.mp he'_orig).2.1
        have hm_not_e' : m_new ∉ e' := hEdgesNotM e' he'_orig
        exact (hOtherEdges e' he'_card hm_not_e' he'_ne).1.mpr he'_orig

  have hEdge12' : ∀ e' ∈ surf2Edges N tris',
      (tris'.filter (fun f => decide (e' ⊆ f))).length = 1 ∨
      (tris'.filter (fun f => decide (e' ⊆ f))).length = 2 := by
    intro e' he'
    rw [hEdgesSetEq] at he'
    simp only [Finset.mem_insert, Finset.mem_erase] at he'
    rcases he' with rfl | rfl | rfl | rfl | ⟨he'_ne, he'_orig⟩
    · right; rw [hNewEdgeMult a hma.symm]; simp
    · right; rw [hNewEdgeMult b hmb.symm]; simp
    · right; rw [hNewEdgeMult c₁ hmc₁.symm]; simp
    · right; rw [hNewEdgeMult c₂ hmc₂.symm]; simp
    · have he'_card : e'.card = 2 := (Finset.mem_filter.mp he'_orig).2.1
      have hm_not_e' : m_new ∉ e' := hEdgesNotM e' he'_orig
      rw [(hOtherEdges e' he'_card hm_not_e' he'_ne).2]
      exact hEdgeMult e' he'_orig

  have hBdryEq : surf2BdryEdges N tris' = surf2BdryEdges N tris := by
    ext e'
    rw [hMemBdryIff, hMemBdryIff]
    by_cases he'_card : e'.card = 2
    · by_cases hm_in : m_new ∈ e'
      · obtain ⟨u, hum, rfl⟩ := hUnpackMNewEdge e' he'_card hm_in
        rw [hNewEdgeMult u hum]
        have hOrig0 : (tris.filter (fun f => decide (({u, m_new} : Finset (Fin N)) ⊆ f))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro f hf
          simp only [decide_eq_true_eq]
          intro hsub
          exact hm_not_tri f hf (hsub (by simp))
        rw [hOrig0]
        by_cases hcond : u = a ∨ u = b ∨ u = c₁ ∨ u = c₂ <;> simp [hcond]
      · by_cases he'_eq : e' = e
        · subst he'_eq
          rw [hMult_e_zero', hMult_e]
          simp
        · rw [(hOtherEdges e' he'_card hm_in he'_eq).2]
    · simp [he'_card]

  have hEdgesCard' : (surf2Edges N tris').card = (surf2Edges N tris).card + 3 := by
    have hPairMInj : ∀ x y : Fin N, x ≠ m_new → y ≠ m_new →
        ({x, m_new} : Finset (Fin N)) = {y, m_new} → x = y := by
      intro x y hxm _ hEq
      have hx : x ∈ ({y, m_new} : Finset (Fin N)) := hEq ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact absurd rfl hxm
    have hNotInErase : ∀ x : Fin N,
        ({x, m_new} : Finset (Fin N)) ∉ (surf2Edges N tris).erase e := by
      intro x hmem
      exact hEdgesNotM _ (Finset.mem_of_mem_erase hmem) (by simp)
    rw [hEdgesSetEq]
    have hNot1 : ({a, m_new} : Finset (Fin N)) ∉
        insert ({b, m_new} : Finset (Fin N))
          (insert ({c₁, m_new} : Finset (Fin N))
            (insert ({c₂, m_new} : Finset (Fin N)) ((surf2Edges N tris).erase e))) := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨fun h => hab (hPairMInj a b hma.symm hmb.symm h),
              fun h => hc₁a.symm (hPairMInj a c₁ hma.symm hmc₁.symm h),
              fun h => hc₂a.symm (hPairMInj a c₂ hma.symm hmc₂.symm h),
              hNotInErase a⟩
    have hNot2 : ({b, m_new} : Finset (Fin N)) ∉
        insert ({c₁, m_new} : Finset (Fin N))
          (insert ({c₂, m_new} : Finset (Fin N)) ((surf2Edges N tris).erase e)) := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨fun h => hc₁b.symm (hPairMInj b c₁ hmb.symm hmc₁.symm h),
              fun h => hc₂b.symm (hPairMInj b c₂ hmb.symm hmc₂.symm h),
              hNotInErase b⟩
    have hNot3 : ({c₁, m_new} : Finset (Fin N)) ∉
        insert ({c₂, m_new} : Finset (Fin N)) ((surf2Edges N tris).erase e) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hc₁₂ (hPairMInj c₁ c₂ hmc₁.symm hmc₂.symm h), hNotInErase c₁⟩
    have hNot4 : ({c₂, m_new} : Finset (Fin N)) ∉ (surf2Edges N tris).erase e :=
      hNotInErase c₂
    rw [Finset.card_insert_of_notMem hNot1, Finset.card_insert_of_notMem hNot2,
        Finset.card_insert_of_notMem hNot3, Finset.card_insert_of_notMem hNot4,
        Finset.card_erase_of_mem he_edge]
    have hge1 : 1 ≤ (surf2Edges N tris).card := Finset.one_le_card.mpr ⟨e, he_edge⟩
    omega

  
  have hMemLkVerts : ∀ (T : List (Finset (Fin N))) (v u : Fin N)
      {inst : DecidablePred (fun w : Fin N =>
        ∃ s ∈ (T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}), w ∈ s)},
      u ∈ @Finset.filter (Fin N)
        (fun w => ∃ s ∈ (T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}), w ∈ s)
        inst Finset.univ ↔
        (u ≠ v ∧ ∃ f ∈ T, v ∈ f ∧ u ∈ f) := by
    intro T v u inst
    rw [@Finset.mem_filter _ _ inst]
    simp only [Finset.mem_univ, true_and, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨f, ⟨hf, hvf⟩, rfl⟩, huf⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton] at huf
      exact ⟨huf.2, f, hf, hvf, huf.1⟩
    · rintro ⟨huv, f, hf, hvf, huf⟩
      refine ⟨f \ {v}, ⟨f, ⟨hf, hvf⟩, rfl⟩, ?_⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨huf, huv⟩

  have hLkDegEqMult : ∀ (T : List (Finset (Fin N))) (v u : Fin N), u ≠ v →
      (((T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
        (fun s => decide (u ∈ s))).length =
      (T.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
    intro T v u huv
    rw [List.filter_map, List.length_map, List.filter_filter]
    refine congrArg List.length (List.filter_congr (fun f _ => ?_))
    rw [Function.comp_apply, Bool.eq_iff_iff, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨huf_sdiff, hvf⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton] at huf_sdiff
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hvf
      · exact huf_sdiff.1
    · intro hsub
      refine ⟨?_, hsub (by simp)⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨hsub (by simp), huv⟩

  have hDeg1IffBdry : ∀ (T : List (Finset (Fin N))) (v u : Fin N)
      {inst : DecidablePred (fun w : Fin N =>
        ∃ s ∈ (T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}), w ∈ s)},
      u ∈ (@Finset.filter (Fin N)
        (fun w => ∃ s ∈ (T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}), w ∈ s)
        inst Finset.univ).filter
        (fun w => (((T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
          (fun s => decide (w ∈ s))).length = 1) ↔
        ({v, u} : Finset (Fin N)) ∈ surf2BdryEdges N T := by
    intro T v u inst
    rw [Finset.mem_filter, @hMemLkVerts T v u inst, hMemBdryIff]
    constructor
    · rintro ⟨⟨huv, _⟩, hdeg1⟩
      rw [hLkDegEqMult T v u huv] at hdeg1
      exact ⟨Finset.card_pair huv.symm, hdeg1⟩
    · rintro ⟨hcard2, hmult1⟩
      have huv : u ≠ v := by
        rintro rfl
        simp at hcard2
      have hpos : 0 < (T.filter (fun f => decide (({v, u} : Finset (Fin N)) ⊆ f))).length := by
        omega
      rw [List.length_pos_iff_exists_mem] at hpos
      rcases hpos with ⟨f, hf_filt⟩
      rw [List.mem_filter, decide_eq_true_eq] at hf_filt
      refine ⟨⟨huv, f, hf_filt.1, hf_filt.2 (by simp), hf_filt.2 (by simp)⟩, ?_⟩
      rw [hLkDegEqMult T v u huv]
      exact hmult1

  have hLinkDegs' : ∀ v ∈ surf2Verts N tris',
      let lkEdges := (tris'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      ((∃ e₀ ∈ surf2BdryEdges N tris', v ∈ e₀) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e₀ ∈ surf2BdryEdges N tris', v ∈ e₀) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v _hv lkEdges' lkVerts'
    have hLk12 : ∀ u ∈ lkVerts',
        (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges'.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro u hu
      rcases (hMemLkVerts tris' v u).mp hu with ⟨huv, F, hF, hvF, huF⟩
      change (((tris'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
          (fun s => decide (u ∈ s))).length = 1 ∨
        (((tris'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
          (fun s => decide (u ∈ s))).length = 2
      rw [hLkDegEqMult tris' v u huv]
      have hvu_edge : ({v, u} : Finset (Fin N)) ∈ surf2Edges N tris' := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv.symm, F, hF, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact hEdge12' ({v, u} : Finset (Fin N)) hvu_edge
    refine ⟨?_, ?_⟩
    · intro hvBdry'
      rw [hBdryEq] at hvBdry'
      rcases hvBdry' with ⟨e₀, he₀_bdry, hve₀⟩
      have he₀_edge : e₀ ∈ surf2Edges N tris := (Finset.mem_filter.mp he₀_bdry).1
      rcases (Finset.mem_filter.mp he₀_edge).2.2 with ⟨f₀, hf₀, he₀_sub⟩
      have hv_orig : v ∈ surf2Verts N tris :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, f₀, hf₀, he₀_sub hve₀⟩
      let lkEdges₀ := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts₀ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₀, u ∈ s)
      have hOrigCard2 :
          (lkVerts₀.filter (fun u => (lkEdges₀.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 :=
        ((hVertLinks v hv_orig).2.1 ⟨e₀, he₀_bdry, hve₀⟩).1
      have hD1Eq :
          lkVerts'.filter (fun u => (lkEdges'.filter (fun s => decide (u ∈ s))).length = 1) =
          lkVerts₀.filter (fun u => (lkEdges₀.filter (fun s => decide (u ∈ s))).length = 1) := by
        ext u
        exact ((hDeg1IffBdry tris' v u).trans (by rw [hBdryEq])).trans
          (hDeg1IffBdry tris v u).symm
      rw [hD1Eq]
      exact ⟨hOrigCard2, hLk12⟩
    · intro hvInt' u hu
      rcases hLk12 u hu with h1 | h2
      · exfalso
        have hu_d1 : u ∈ lkVerts'.filter
            (fun w => (lkEdges'.filter (fun s => decide (w ∈ s))).length = 1) :=
          Finset.mem_filter.mpr ⟨hu, h1⟩
        have hvu_bdry : ({v, u} : Finset (Fin N)) ∈ surf2BdryEdges N tris' :=
          (hDeg1IffBdry tris' v u).mp hu_d1
        exact hvInt' ⟨{v, u}, hvu_bdry, by simp⟩
      · exact h2

  
  have hRTGSymm : ∀ {Rel : Fin N → Fin N → Prop}, (∀ x y, Rel x y → Rel y x) →
      ∀ {x y}, Relation.ReflTransGen Rel x y → Relation.ReflTransGen Rel y x := by
    intro Rel hSym x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single (hSym _ _ hstep)).trans ih

  have hConnOfHub : ∀ (verts : Finset (Fin N)) (cells : List (Finset (Fin N))) (u₀ : Fin N),
      u₀ ∈ verts →
      (∀ u ∈ verts, Relation.ReflTransGen (fun x y => ∃ c ∈ cells, x ∈ c ∧ y ∈ c) u u₀) →
      IsSimpleGraphConn verts cells := by
    intro verts cells u₀ hu₀ hHub
    have hSym : ∀ x y : Fin N,
        (∃ c ∈ cells, x ∈ c ∧ y ∈ c) → (∃ c ∈ cells, y ∈ c ∧ x ∈ c) := by
      rintro x y ⟨c, hc, hx, hy⟩
      exact ⟨c, hc, hy, hx⟩
    exact ⟨⟨u₀, hu₀⟩, fun u hu w hw => (hHub u hu).trans (hRTGSymm hSym (hHub w hw))⟩

  have hSkelConn' : IsSimpleGraphConn (surf2Verts N tris') tris' := by
    let Adj' : Fin N → Fin N → Prop := fun x y => ∃ F ∈ tris', x ∈ F ∧ y ∈ F
    have hStarToM : ∀ z : Fin N, (z = a ∨ z = b ∨ z = c₁ ∨ z = c₂) →
        Relation.ReflTransGen Adj' z m_new := by
      rintro z (rfl | rfl | rfl | rfl)
      · exact .single ⟨g₁ₐ, hg₁ₐ_in', by simp [g₁ₐ], by simp [g₁ₐ]⟩
      · exact .single ⟨g₁ᵦ, hg₁ᵦ_in', by simp [g₁ᵦ], by simp [g₁ᵦ]⟩
      · exact .single ⟨g₁ₐ, hg₁ₐ_in', by simp [g₁ₐ], by simp [g₁ₐ]⟩
      · exact .single ⟨g₂ₐ, hg₂ₐ_in', by simp [g₂ₐ], by simp [g₂ₐ]⟩
    have hAdj'Sym : ∀ x y : Fin N, Adj' x y → Adj' y x := by
      rintro x y ⟨F, hF, hx, hy⟩
      exact ⟨F, hF, hy, hx⟩
    have hLiftSkel : ∀ {x y : Fin N},
        Relation.ReflTransGen (fun x y => ∃ f ∈ tris, x ∈ f ∧ y ∈ f) x y →
        Relation.ReflTransGen Adj' x y := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hstep ih =>
          refine ih.trans ?_
          rcases hstep with ⟨f, hf, hx, hy⟩
          rw [hMem₀] at hf
          rcases hf with rfl | rfl | hfR
          · exact (hStarToM _ (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx_eq | hx_eq | hx_eq
              · exact Or.inl hx_eq
              · exact Or.inr (Or.inl hx_eq)
              · exact Or.inr (Or.inr (Or.inl hx_eq)))).trans
              (hRTGSymm hAdj'Sym (hStarToM _ (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with hy_eq | hy_eq | hy_eq
                · exact Or.inl hy_eq
                · exact Or.inr (Or.inl hy_eq)
                · exact Or.inr (Or.inr (Or.inl hy_eq)))))
          · exact (hStarToM _ (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx_eq | hx_eq | hx_eq
              · exact Or.inl hx_eq
              · exact Or.inr (Or.inl hx_eq)
              · exact Or.inr (Or.inr (Or.inr hx_eq)))).trans
              (hRTGSymm hAdj'Sym (hStarToM _ (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with hy_eq | hy_eq | hy_eq
                · exact Or.inl hy_eq
                · exact Or.inr (Or.inl hy_eq)
                · exact Or.inr (Or.inr (Or.inr hy_eq)))))
          · exact .single ⟨f, hR_sub' f hfR, hx, hy⟩
    have hm_V' : m_new ∈ surf2Verts N tris' := by rw [hVertsEq]; simp
    refine hConnOfHub (surf2Verts N tris') tris' m_new hm_V' ?_
    intro u hu
    rw [hVertsEq, Finset.mem_insert] at hu
    rcases hu with rfl | hu_orig
    · exact .refl
    · exact (hLiftSkel (hSkelConn.2 u hu_orig a ha_V)).trans (hStarToM a (Or.inl rfl))

  have hLkAdjIff : ∀ (T : List (Finset (Fin N))) (v x y : Fin N),
      (∃ s ∈ (T.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}), x ∈ s ∧ y ∈ s) ↔
        (x ≠ v ∧ y ≠ v ∧ ∃ f ∈ T, v ∈ f ∧ x ∈ f ∧ y ∈ f) := by
    intro T v x y
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨f, ⟨hf, hvf⟩, rfl⟩, hxs, hys⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hxs hys
      exact ⟨hxs.2, hys.2, f, hf, hvf, hxs.1, hys.1⟩
    · rintro ⟨hxv, hyv, f, hf, hvf, hxf, hyf⟩
      refine ⟨f \ {v}, ⟨f, ⟨hf, hvf⟩, rfl⟩, ?_, ?_⟩ <;>
        (rw [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨by assumption, by assumption⟩)

  
  have hEndpointLink : ∀ (v₀ v_opp : Fin N),
      ({v₀, v_opp} : Finset (Fin N)) = e →
      v₀ ≠ v_opp →
      c₁ ≠ v₀ → c₁ ≠ v_opp → c₂ ≠ v₀ → c₂ ≠ v_opp →
      m_new ≠ v₀ → m_new ≠ v_opp →
      ({m_new, v₀, c₁} : Finset (Fin N)) ∈ tris' →
      ({m_new, v₀, c₂} : Finset (Fin N)) ∈ tris' →
      ({v₀, v_opp, c₁} : Finset (Fin N)) ∈ tris →
      ({v₀, v_opp, c₂} : Finset (Fin N)) ∈ tris →
      (∀ F ∈ tris', v₀ ∈ F →
        F = ({m_new, v₀, c₁} : Finset (Fin N)) ∨
        F = ({m_new, v₀, c₂} : Finset (Fin N)) ∨ F ∈ R) →
      (∀ f ∈ tris, v₀ ∈ f →
        f = ({v₀, v_opp, c₁} : Finset (Fin N)) ∨
        f = ({v₀, v_opp, c₂} : Finset (Fin N)) ∨ f ∈ R) →
      let lkEdges := (tris'.filter (fun f => decide (v₀ ∈ f))).map (fun f => f \ {v₀})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges := by
    intro v₀ v_opp hv_pair hv₀_ne hc₁_v₀ hc₁_opp hc₂_v₀ hc₂_opp hm_v₀ _hm_opp
      hG₁_in' hG₂_in' hF₁_in hF₂_in hStar'_v₀ hStar₀_v₀ lkEdges' lkVerts'
    let lkEdges₀ := (tris.filter (fun f => decide (v₀ ∈ f))).map (fun f => f \ {v₀})
    let lkVerts₀ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₀, u ∈ s)
    have hv₀_V : v₀ ∈ surf2Verts N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, {v₀, v_opp, c₁}, hF₁_in, by simp⟩
    have hOrigConn : IsSimpleGraphConn lkVerts₀ lkEdges₀ := (hVertLinks v₀ hv₀_V).1
    have hv_opp_lk₀ : v_opp ∈ lkVerts₀ :=
      (hMemLkVerts tris v₀ v_opp).mpr ⟨hv₀_ne.symm, {v₀, v_opp, c₁}, hF₁_in, by simp, by simp⟩
    have hm_lk' : m_new ∈ lkVerts' :=
      (hMemLkVerts tris' v₀ m_new).mpr ⟨hm_v₀, {m_new, v₀, c₁}, hG₁_in', by simp, by simp⟩
    let φ : Fin N → Fin N := fun y => if y = v_opp then m_new else y
    have hPhiNe : ∀ y : Fin N, y ≠ v₀ → φ y ≠ v₀ := by
      intro y hyv₀
      dsimp only [φ]
      split_ifs
      · exact hm_v₀
      · exact hyv₀
    have hR_not_opp : ∀ f ∈ R, v₀ ∈ f → v_opp ∉ f := by
      intro f hfR hv₀f hoppf
      apply hR_no_e f hfR
      rw [← hv_pair]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hPhiStep : ∀ {y₁ y₂ : Fin N},
        (∃ s ∈ lkEdges₀, y₁ ∈ s ∧ y₂ ∈ s) →
        ∃ s' ∈ lkEdges', φ y₁ ∈ s' ∧ φ y₂ ∈ s' := by
      intro y₁ y₂ hstep
      rcases (hLkAdjIff tris v₀ y₁ y₂).mp hstep with ⟨hy₁v₀, hy₂v₀, f, hf, hv₀f, hy₁f, hy₂f⟩
      rw [hLkAdjIff tris' v₀ (φ y₁) (φ y₂)]
      refine ⟨hPhiNe y₁ hy₁v₀, hPhiNe y₂ hy₂v₀, ?_⟩
      rcases hStar₀_v₀ f hf hv₀f with rfl | rfl | hfR
      · refine ⟨{m_new, v₀, c₁}, hG₁_in', by simp, ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁f
          rcases hy₁f with hy_eq | hy_eq | hy_eq
          · exact absurd hy_eq hy₁v₀
          · simp [φ, hy_eq]
          · simp [φ, hy_eq, hc₁_opp]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hy₂f
          rcases hy₂f with hy_eq | hy_eq | hy_eq
          · exact absurd hy_eq hy₂v₀
          · simp [φ, hy_eq]
          · simp [φ, hy_eq, hc₁_opp]
      · refine ⟨{m_new, v₀, c₂}, hG₂_in', by simp, ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁f
          rcases hy₁f with hy_eq | hy_eq | hy_eq
          · exact absurd hy_eq hy₁v₀
          · simp [φ, hy_eq]
          · simp [φ, hy_eq, hc₂_opp]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hy₂f
          rcases hy₂f with hy_eq | hy_eq | hy_eq
          · exact absurd hy_eq hy₂v₀
          · simp [φ, hy_eq]
          · simp [φ, hy_eq, hc₂_opp]
      · have hopp_not : v_opp ∉ f := hR_not_opp f hfR hv₀f
        have hy₁_ne : y₁ ≠ v_opp := fun h => hopp_not (h ▸ hy₁f)
        have hy₂_ne : y₂ ≠ v_opp := fun h => hopp_not (h ▸ hy₂f)
        refine ⟨f, hR_sub' f hfR, hv₀f, ?_, ?_⟩
        · simpa [φ, hy₁_ne] using hy₁f
        · simpa [φ, hy₂_ne] using hy₂f
    have hPhiPath : ∀ {y₁ y₂ : Fin N},
        Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges₀, x ∈ s ∧ y ∈ s) y₁ y₂ →
        Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges', x ∈ s ∧ y ∈ s) (φ y₁) (φ y₂) := by
      intro y₁ y₂ hp
      induction hp with
      | refl => exact .refl
      | tail _ hst ih => exact ih.trans (.single (hPhiStep hst))
    refine hConnOfHub lkVerts' lkEdges' m_new hm_lk' ?_
    intro u hu
    rcases (hMemLkVerts tris' v₀ u).mp hu with ⟨huv₀, F, hF, hv₀F, huF⟩
    have hSurj : ∃ y ∈ lkVerts₀, φ y = u := by
      rcases hStar'_v₀ F hF hv₀F with rfl | rfl | hFR
      · simp only [Finset.mem_insert, Finset.mem_singleton] at huF
        rcases huF with hu_eq | hu_eq | hu_eq
        · exact ⟨v_opp, hv_opp_lk₀, by simp [φ, hu_eq]⟩
        · exact absurd hu_eq huv₀
        · exact ⟨c₁, (hMemLkVerts tris v₀ c₁).mpr
            ⟨hc₁_v₀, {v₀, v_opp, c₁}, hF₁_in, by simp, by simp⟩, by simp [φ, hu_eq, hc₁_opp]⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at huF
        rcases huF with hu_eq | hu_eq | hu_eq
        · exact ⟨v_opp, hv_opp_lk₀, by simp [φ, hu_eq]⟩
        · exact absurd hu_eq huv₀
        · exact ⟨c₂, (hMemLkVerts tris v₀ c₂).mpr
            ⟨hc₂_v₀, {v₀, v_opp, c₂}, hF₂_in, by simp, by simp⟩, by simp [φ, hu_eq, hc₂_opp]⟩
      · have hopp_not : v_opp ∉ F := hR_not_opp F hFR hv₀F
        have hu_ne_opp : u ≠ v_opp := fun h => hopp_not (h ▸ huF)
        exact ⟨u, (hMemLkVerts tris v₀ u).mpr ⟨huv₀, F, hR_sub F hFR, hv₀F, huF⟩,
          by simp [φ, hu_ne_opp]⟩
    obtain ⟨y, hy_lk₀, hy_eq⟩ := hSurj
    have hPath₀ := hOrigConn.2 y hy_lk₀ v_opp hv_opp_lk₀
    have hPath' := hPhiPath hPath₀
    simpa [hy_eq, φ] using hPath'

  
  have hApexLink : ∀ c : Fin N,
      c ≠ a → c ≠ b → m_new ≠ c →
      ({a, b, c} : Finset (Fin N)) ∈ tris →
      ({m_new, a, c} : Finset (Fin N)) ∈ tris' →
      ({m_new, b, c} : Finset (Fin N)) ∈ tris' →
      (∀ f ∈ tris, c ∈ f → f = ({a, b, c} : Finset (Fin N)) ∨ f ∈ R) →
      (∀ F ∈ tris', c ∈ F →
        F = ({m_new, a, c} : Finset (Fin N)) ∨
        F = ({m_new, b, c} : Finset (Fin N)) ∨ F ∈ R) →
      let lkEdges := (tris'.filter (fun f => decide (c ∈ f))).map (fun f => f \ {c})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges := by
    intro c hca hcb hmc hOrig_c hGa_in' hGb_in' hStar₀_c hStar'_c lkEdges' lkVerts'
    let lkEdges₀ := (tris.filter (fun f => decide (c ∈ f))).map (fun f => f \ {c})
    let lkVerts₀ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₀, u ∈ s)
    have hc_V : c ∈ surf2Verts N tris :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, {a, b, c}, hOrig_c, by simp⟩
    have hOrigConn : IsSimpleGraphConn lkVerts₀ lkEdges₀ := (hVertLinks c hc_V).1
    have ha_lk₀ : a ∈ lkVerts₀ :=
      (hMemLkVerts tris c a).mpr ⟨hca.symm, {a, b, c}, hOrig_c, by simp, by simp⟩
    have hm_lk' : m_new ∈ lkVerts' :=
      (hMemLkVerts tris' c m_new).mpr ⟨hmc, {m_new, a, c}, hGa_in', by simp, by simp⟩
    have ha_to_m : Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges', x ∈ s ∧ y ∈ s) a m_new :=
      .single ((hLkAdjIff tris' c a m_new).mpr
        ⟨hca.symm, hmc, {m_new, a, c}, hGa_in', by simp, by simp, by simp⟩)
    have hb_to_m : Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges', x ∈ s ∧ y ∈ s) b m_new :=
      .single ((hLkAdjIff tris' c b m_new).mpr
        ⟨hcb.symm, hmc, {m_new, b, c}, hGb_in', by simp, by simp, by simp⟩)
    have hLk'Sym : ∀ x y : Fin N,
        (∃ s ∈ lkEdges', x ∈ s ∧ y ∈ s) → (∃ s ∈ lkEdges', y ∈ s ∧ x ∈ s) := by
      rintro x y ⟨s, hs, hx, hy⟩
      exact ⟨s, hs, hy, hx⟩
    have hAB_to_m : ∀ z : Fin N, (z = a ∨ z = b) →
        Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges', x ∈ s ∧ y ∈ s) z m_new := by
      rintro z (rfl | rfl)
      · exact ha_to_m
      · exact hb_to_m
    have hLiftApex : ∀ {y₁ y₂ : Fin N},
        Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges₀, x ∈ s ∧ y ∈ s) y₁ y₂ →
        Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges', x ∈ s ∧ y ∈ s) y₁ y₂ := by
      intro y₁ y₂ hp
      induction hp with
      | refl => exact .refl
      | tail _ hst ih =>
          refine ih.trans ?_
          rcases (hLkAdjIff tris c _ _).mp hst with ⟨hy₁c, hy₂c, f, hf, hcf, hy₁f, hy₂f⟩
          rcases hStar₀_c f hf hcf with rfl | hfR
          · exact (hAB_to_m _ (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁f
              rcases hy₁f with hy_eq | hy_eq | hy_eq
              · exact Or.inl hy_eq
              · exact Or.inr hy_eq
              · exact absurd hy_eq hy₁c)).trans
              (hRTGSymm hLk'Sym (hAB_to_m _ (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy₂f
                rcases hy₂f with hy_eq | hy_eq | hy_eq
                · exact Or.inl hy_eq
                · exact Or.inr hy_eq
                · exact absurd hy_eq hy₂c)))
          · exact .single ((hLkAdjIff tris' c _ _).mpr ⟨hy₁c, hy₂c, f, hR_sub' f hfR, hcf, hy₁f, hy₂f⟩)
    refine hConnOfHub lkVerts' lkEdges' m_new hm_lk' ?_
    intro u hu
    rcases (hMemLkVerts tris' c u).mp hu with ⟨huc, F, hF, hcF, huF⟩
    rcases hStar'_c F hF hcF with rfl | rfl | hFR
    · simp only [Finset.mem_insert, Finset.mem_singleton] at huF
      rcases huF with hu_eq | hu_eq | hu_eq
      · rw [hu_eq]
      · rw [hu_eq]; exact ha_to_m
      · exact absurd hu_eq huc
    · simp only [Finset.mem_insert, Finset.mem_singleton] at huF
      rcases huF with hu_eq | hu_eq | hu_eq
      · rw [hu_eq]
      · rw [hu_eq]; exact hb_to_m
      · exact absurd hu_eq huc
    · have hu_lk₀ : u ∈ lkVerts₀ := (hMemLkVerts tris c u).mpr ⟨huc, F, hR_sub F hFR, hcF, huF⟩
      exact (hLiftApex (hOrigConn.2 u hu_lk₀ a ha_lk₀)).trans ha_to_m

  have hLinkConn' : ∀ v ∈ surf2Verts N tris',
      let lkEdges := (tris'.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges := by
    intro v hv
    by_cases hvm : v = m_new
    · rw [hvm]
      intro lkEdges' lkVerts'
      have ha_lk : a ∈ lkVerts' :=
        (hMemLkVerts tris' m_new a).mpr ⟨hma.symm, g₁ₐ, hg₁ₐ_in', by simp [g₁ₐ], by simp [g₁ₐ]⟩
      have hc₁_to_a : Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges', x ∈ s ∧ y ∈ s) c₁ a :=
        .single ((hLkAdjIff tris' m_new c₁ a).mpr
          ⟨hmc₁.symm, hma.symm, g₁ₐ, hg₁ₐ_in', by simp [g₁ₐ], by simp [g₁ₐ], by simp [g₁ₐ]⟩)
      have hc₂_to_a : Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges', x ∈ s ∧ y ∈ s) c₂ a :=
        .single ((hLkAdjIff tris' m_new c₂ a).mpr
          ⟨hmc₂.symm, hma.symm, g₂ₐ, hg₂ₐ_in', by simp [g₂ₐ], by simp [g₂ₐ], by simp [g₂ₐ]⟩)
      have hb_to_c₁ : Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges', x ∈ s ∧ y ∈ s) b c₁ :=
        .single ((hLkAdjIff tris' m_new b c₁).mpr
          ⟨hmb.symm, hmc₁.symm, g₁ᵦ, hg₁ᵦ_in', by simp [g₁ᵦ], by simp [g₁ᵦ], by simp [g₁ᵦ]⟩)
      refine hConnOfHub lkVerts' lkEdges' a ha_lk ?_
      intro u hu
      rcases (hMemLkVerts tris' m_new u).mp hu with ⟨hum, F, hF, hmF, huF⟩
      rw [hMem'] at hF
      rcases hF with rfl | rfl | rfl | rfl | hFR
      · simp only [g₁ₐ, Finset.mem_insert, Finset.mem_singleton] at huF
        rcases huF with hu_eq | hu_eq | hu_eq
        · exact absurd hu_eq hum
        · rw [hu_eq]
        · rw [hu_eq]; exact hc₁_to_a
      · simp only [g₁ᵦ, Finset.mem_insert, Finset.mem_singleton] at huF
        rcases huF with hu_eq | hu_eq | hu_eq
        · exact absurd hu_eq hum
        · rw [hu_eq]; exact hb_to_c₁.trans hc₁_to_a
        · rw [hu_eq]; exact hc₁_to_a
      · simp only [g₂ₐ, Finset.mem_insert, Finset.mem_singleton] at huF
        rcases huF with hu_eq | hu_eq | hu_eq
        · exact absurd hu_eq hum
        · rw [hu_eq]
        · rw [hu_eq]; exact hc₂_to_a
      · simp only [g₂ᵦ, Finset.mem_insert, Finset.mem_singleton] at huF
        rcases huF with hu_eq | hu_eq | hu_eq
        · exact absurd hu_eq hum
        · rw [hu_eq]; exact hb_to_c₁.trans hc₁_to_a
        · rw [hu_eq]; exact hc₂_to_a
      · exact absurd hmF (hm_R F hFR)
    · by_cases hva : v = a
      · rw [hva]
        refine hEndpointLink a b rfl hab hc₁a hc₁b hc₂a hc₂b hma hmb
          hg₁ₐ_in' hg₂ₐ_in' (hf₁_eq ▸ hf₁_mem) (hf₂_eq ▸ hf₂_mem) ?_ ?_
        · intro F hF haF
          rw [hMem'] at hF
          rcases hF with rfl | rfl | rfl | rfl | hFR
          · exact Or.inl rfl
          · simp [g₁ᵦ, hma.symm, hab, hc₁a.symm] at haF
          · exact Or.inr (Or.inl rfl)
          · simp [g₂ᵦ, hma.symm, hab, hc₂a.symm] at haF
          · exact Or.inr (Or.inr hFR)
        · intro f hf haf
          rw [hMem₀] at hf
          rcases hf with rfl | rfl | hfR
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hfR)
      · by_cases hvb : v = b
        · rw [hvb]
          have hba_c₁ : ({b, a, c₁} : Finset (Fin N)) = {a, b, c₁} := Finset.insert_comm b a {c₁}
          have hba_c₂ : ({b, a, c₂} : Finset (Fin N)) = {a, b, c₂} := Finset.insert_comm b a {c₂}
          refine hEndpointLink b a (Finset.pair_comm b a) hab.symm hc₁b hc₁a hc₂b hc₂a hmb hma
            hg₁ᵦ_in' hg₂ᵦ_in' (hba_c₁.symm ▸ hf₁_eq ▸ hf₁_mem) (hba_c₂.symm ▸ hf₂_eq ▸ hf₂_mem) ?_ ?_
          · intro F hF hbF
            rw [hMem'] at hF
            rcases hF with rfl | rfl | rfl | rfl | hFR
            · simp [g₁ₐ, hmb.symm, hab.symm, hc₁b.symm] at hbF
            · exact Or.inl rfl
            · simp [g₂ₐ, hmb.symm, hab.symm, hc₂b.symm] at hbF
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hFR)
          · intro f hf hbf
            rw [hMem₀] at hf
            rcases hf with rfl | rfl | hfR
            · exact Or.inl hba_c₁.symm
            · exact Or.inr (Or.inl hba_c₂.symm)
            · exact Or.inr (Or.inr hfR)
        · by_cases hvc₁ : v = c₁
          · rw [hvc₁]
            refine hApexLink c₁ hc₁a hc₁b hmc₁ (hf₁_eq ▸ hf₁_mem) hg₁ₐ_in' hg₁ᵦ_in' ?_ ?_
            · intro f hf hcf
              rw [hMem₀] at hf
              rcases hf with rfl | rfl | hfR
              · exact Or.inl rfl
              · simp [hc₁a, hc₁b, hc₁₂] at hcf
              · exact Or.inr hfR
            · intro F hF hcF
              rw [hMem'] at hF
              rcases hF with rfl | rfl | rfl | rfl | hFR
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · simp [g₂ₐ, hmc₁.symm, hc₁a, hc₁₂] at hcF
              · simp [g₂ᵦ, hmc₁.symm, hc₁b, hc₁₂] at hcF
              · exact Or.inr (Or.inr hFR)
          · by_cases hvc₂ : v = c₂
            · rw [hvc₂]
              refine hApexLink c₂ hc₂a hc₂b hmc₂ (hf₂_eq ▸ hf₂_mem) hg₂ₐ_in' hg₂ᵦ_in' ?_ ?_
              · intro f hf hcf
                rw [hMem₀] at hf
                rcases hf with rfl | rfl | hfR
                · simp [hc₂a, hc₂b, hc₁₂.symm] at hcf
                · exact Or.inl rfl
                · exact Or.inr hfR
              · intro F hF hcF
                rw [hMem'] at hF
                rcases hF with rfl | rfl | rfl | rfl | hFR
                · simp [g₁ₐ, hmc₂.symm, hc₂a, hc₁₂.symm] at hcF
                · simp [g₁ᵦ, hmc₂.symm, hc₂b, hc₁₂.symm] at hcF
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr hFR)
            · 
              intro lkEdges' lkVerts'
              let lkEdges₀ := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
              let lkVerts₀ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₀, u ∈ s)
              have hv_orig : v ∈ surf2Verts N tris := by
                rw [hVertsEq, Finset.mem_insert] at hv
                rcases hv with rfl | hvo
                · exact absurd rfl hvm
                · exact hvo
              have hStarExt : ∀ F : Finset (Fin N),
                  (F ∈ tris' ∧ v ∈ F) ↔ (F ∈ tris ∧ v ∈ F) := by
                intro F
                rw [hMem', hMem₀]
                constructor
                · rintro ⟨rfl | rfl | rfl | rfl | hFR, hvF⟩
                  · simp [g₁ₐ, hvm, hva, hvc₁] at hvF
                  · simp [g₁ᵦ, hvm, hvb, hvc₁] at hvF
                  · simp [g₂ₐ, hvm, hva, hvc₂] at hvF
                  · simp [g₂ᵦ, hvm, hvb, hvc₂] at hvF
                  · exact ⟨Or.inr (Or.inr hFR), hvF⟩
                · rintro ⟨rfl | rfl | hfR, hvF⟩
                  · simp [hva, hvb, hvc₁] at hvF
                  · simp [hva, hvb, hvc₂] at hvF
                  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hfR))), hvF⟩
              have hLkVertsEq : lkVerts' = lkVerts₀ := by
                ext u
                exact (hMemLkVerts tris' v u).trans
                  ((and_congr_right' ⟨fun ⟨F, hF, hvF, huF⟩ =>
                    ⟨F, ((hStarExt F).mp ⟨hF, hvF⟩).1, hvF, huF⟩,
                    fun ⟨F, hF, hvF, huF⟩ =>
                    ⟨F, ((hStarExt F).mpr ⟨hF, hvF⟩).1, hvF, huF⟩⟩).trans
                    (hMemLkVerts tris v u).symm)
              have hLkAdjEq : ∀ x y : Fin N,
                  (∃ s ∈ lkEdges', x ∈ s ∧ y ∈ s) ↔
                  (∃ s ∈ lkEdges₀, x ∈ s ∧ y ∈ s) := by
                intro x y
                exact (hLkAdjIff tris' v x y).trans
                  ((and_congr_right' (and_congr_right' ⟨fun ⟨F, hF, hvF, hxF, hyF⟩ =>
                    ⟨F, ((hStarExt F).mp ⟨hF, hvF⟩).1, hvF, hxF, hyF⟩,
                    fun ⟨F, hF, hvF, hxF, hyF⟩ =>
                    ⟨F, ((hStarExt F).mpr ⟨hF, hvF⟩).1, hvF, hxF, hyF⟩⟩)).trans
                    (hLkAdjIff tris v x y).symm)
              have hOrigConn : IsSimpleGraphConn lkVerts₀ lkEdges₀ := (hVertLinks v hv_orig).1
              have hLiftExt : ∀ {x y : Fin N},
                  Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges₀, a ∈ c ∧ b ∈ c) x y →
                  Relation.ReflTransGen (fun a b => ∃ c ∈ lkEdges', a ∈ c ∧ b ∈ c) x y := by
                intro x y hp
                induction hp with
                | refl => exact .refl
                | tail _ hst ih => exact ih.trans (.single ((hLkAdjEq _ _).mpr hst))
              refine ⟨hLkVertsEq.symm ▸ hOrigConn.1, fun u hu w hw => ?_⟩
              exact hLiftExt (hOrigConn.2 u (hLkVertsEq ▸ hu) w (hLkVertsEq ▸ hw))

  
  have hDisk' : IsCombDisk2 N tris' := by
    refine ⟨hNe', hNodup', hCard3', hEdge12', ?_, hSkelConn', ?_, ?_, ?_⟩
    · intro v hv
      exact ⟨hLinkConn' v hv, (hLinkDegs' v hv).1, (hLinkDegs' v hv).2⟩
    · rw [hBdryEq]
      exact hBdryNe
    · rw [hBdryEq]
      exact hBdryConn
    · rw [hVertsCard', hEdgesCard', hLen']
      push_cast
      linarith [hEuler]

  have hProvenance : ∀ f' ∈ tris',
      (f' ∈ tris ∧ ¬ (e ⊆ f')) ∨
      (∃ f ∈ tris, e ⊆ f ∧ (f' = insert m_new (f.erase b) ∨ f' = insert m_new (f.erase a))) := by
    intro f' hf'
    obtain ⟨f, hf_mem, hf'_in⟩ := List.mem_flatMap.mp hf'
    by_cases hef : e ⊆ f
    · simp only [decide_eq_true hef, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hf'_in
      exact Or.inr ⟨f, hf_mem, hef, hf'_in⟩
    · simp only [decide_eq_false hef, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hf'_in
      exact Or.inl ⟨hf'_in ▸ hf_mem, hf'_in ▸ hef⟩

  exact ⟨hDisk', hVertsEq, hBdryEq, hNoE', hEdgeA, hEdgeB, hOtherEdges, hProvenance⟩


theorem pecs_bicolor_disk_midpoint_subdiv : (∀ (N : ℕ) (tris : List (Finset (Fin N))) (a b m_new : Fin N),
      let e : Finset (Fin N) := {a, b}
      let tris' : List (Finset (Fin N)) := tris.flatMap (fun f =>
        if decide (e ⊆ f) then [insert m_new (f.erase b), insert m_new (f.erase a)] else [f])
      IsCombDisk2 N tris →
      a ≠ b →
      e ∈ surf2Edges N tris →
      e ∉ surf2BdryEdges N tris →
      m_new ∉ surf2Verts N tris →
      IsCombDisk2 N tris' ∧
      surf2Verts N tris' = insert m_new (surf2Verts N tris) ∧
      surf2BdryEdges N tris' = surf2BdryEdges N tris ∧
      (∀ f' ∈ tris', ¬ (e ⊆ f')) ∧
      ({a, m_new} : Finset (Fin N)) ∈ surf2Edges N tris' ∧
      ({b, m_new} : Finset (Fin N)) ∈ surf2Edges N tris' ∧
      (∀ e' : Finset (Fin N), e'.card = 2 → m_new ∉ e' → e' ≠ e →
        (e' ∈ surf2Edges N tris' ↔ e' ∈ surf2Edges N tris) ∧
        (tris'.filter (fun f => decide (e' ⊆ f))).length =
          (tris.filter (fun f => decide (e' ⊆ f))).length) ∧
      (∀ f' ∈ tris',
        (f' ∈ tris ∧ ¬ (e ⊆ f')) ∨
        (∃ f ∈ tris, e ⊆ f ∧ (f' = insert m_new (f.erase b) ∨ f' = insert m_new (f.erase a))))) →
    (∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsCombDisk2 N tris → Surf2DiskF2BoundingAndLinkConst N tris) →
    ∀ (N₀ : ℕ) (tris₀ : List (Finset (Fin N₀))) (cyc₀ : List (Fin N₀))
      (vCol : Fin N₀ → Bool) (pos₀ : Fin N₀ → ℝ × ℝ) (R_cell : ℝ),
      IsCombDisk2 N₀ tris₀ →
      IsBdryCycleWalk2 N₀ tris₀ cyc₀ →
      (∀ x ∈ cyc₀, vCol x = true) →
      (∀ f ∈ tris₀,
        (∀ x ∈ f, pos₀ x ∈ closedSquare2 1) ∧
        (∀ x ∈ f, ∀ y ∈ f,
          |(pos₀ x).1 - (pos₀ y).1| ≤ R_cell ∧
          |(pos₀ x).2 - (pos₀ y).2| ≤ R_cell)) →
      ∃ (N_v : ℕ)
        (emb : Fin N₀ → Fin N_v)
        (geom2D : (Fin N_v → ℝ) →ₗ[ℝ] (ℝ × ℝ))
        (tris_white tris_black : List (Finset (Fin N_v))),
        let K := tris_white ++ tris_black
        let cyc_outer := cyc₀.map emb
        let E_sep := surf2BdryEdges N_v tris_black
        let V_sep := Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ E_sep, v ∈ e)
        (∀ x : Fin N₀, geom2D (Pi.single (emb x) (1 : ℝ)) = pos₀ x) ∧
        IsCombDisk2 N_v K ∧
        IsBdryCycleWalk2 N_v K cyc_outer ∧
        Set.MapsTo geom2D (surf2Carrier N_v K) (closedSquare2 1) ∧
        (∀ f ∈ tris_white, ∃ x₀ : Fin N₀, vCol x₀ = true ∧
          ∀ w ∈ simplexCarrier N_v f,
            |(geom2D w).1 - (pos₀ x₀).1| ≤ R_cell ∧
            |(geom2D w).2 - (pos₀ x₀).2| ≤ R_cell) ∧
        (∀ f ∈ tris_black, ∃ x₀ : Fin N₀, vCol x₀ = false ∧
          ∀ w ∈ simplexCarrier N_v f,
            |(geom2D w).1 - (pos₀ x₀).1| ≤ R_cell ∧
            |(geom2D w).2 - (pos₀ x₀).2| ≤ R_cell) ∧
        (∀ f : Finset (Fin N_v), ¬ (f ∈ tris_white ∧ f ∈ tris_black)) ∧
        (∀ v ∈ cyc_outer, ∀ fb ∈ tris_black, v ∉ fb) ∧
        (∀ e ∈ E_sep, (∃ fw ∈ tris_white, e ⊆ fw) ∧ (∃ fb ∈ tris_black, e ⊆ fb)) ∧
        (∀ e ∈ surf2Edges N_v K, e ∉ E_sep →
          (∀ f ∈ K, e ⊆ f → f ∈ tris_white) ∨ (∀ f ∈ K, e ⊆ f → f ∈ tris_black)) ∧
        (∀ v ∈ V_sep, (E_sep.filter (fun e => v ∈ e)).card = 2) :=
by
  intro hSubdivStep hHom

  
  
  
  have hRelabel : ∀ (N₀ N_v : ℕ) (emb : Fin N₀ → Fin N_v)
      (tris₀ : List (Finset (Fin N₀))) (cyc₀ : List (Fin N₀)),
      Function.Injective emb →
      IsCombDisk2 N₀ tris₀ →
      IsBdryCycleWalk2 N₀ tris₀ cyc₀ →
      IsCombDisk2 N_v (tris₀.map (fun f => f.image emb)) ∧
      IsBdryCycleWalk2 N_v (tris₀.map (fun f => f.image emb)) (cyc₀.map emb) ∧
      surf2Verts N_v (tris₀.map (fun f => f.image emb)) = (surf2Verts N₀ tris₀).image emb ∧
      surf2Edges N_v (tris₀.map (fun f => f.image emb)) =
        (surf2Edges N₀ tris₀).image (fun e => e.image emb) ∧
      surf2BdryEdges N_v (tris₀.map (fun f => f.image emb)) =
        (surf2BdryEdges N₀ tris₀).image (fun e => e.image emb) := by
    intro N₀ N_v emb tris₀ cyc₀ hinj_emb hDisk₀ hWalk₀
    have hinj_fset : Function.Injective (fun s : Finset (Fin N₀) => s.image emb) :=
      Finset.image_injective hinj_emb
    have hPushPath : ∀ (L : List (Finset (Fin N₀))) {u v : Fin N₀},
        Relation.ReflTransGen (fun a b => ∃ c ∈ L, a ∈ c ∧ b ∈ c) u v →
        Relation.ReflTransGen (fun a b => ∃ c ∈ L.map (fun s => s.image emb), a ∈ c ∧ b ∈ c)
          (emb u) (emb v) := by
      intro L u v hrel
      induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih =>
        rcases hab with ⟨c, hcL, ha, hb⟩
        exact ih.tail ⟨c.image emb, List.mem_map.mpr ⟨c, hcL, rfl⟩,
          Finset.mem_image_of_mem emb ha, Finset.mem_image_of_mem emb hb⟩
    have hVerts_init :
        surf2Verts N_v (tris₀.map (fun f => f.image emb)) = (surf2Verts N₀ tris₀).image emb := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, hv⟩
        rcases Finset.mem_image.mp hv with ⟨x, hxf, rfl⟩
        exact ⟨x, ⟨f, hf, hxf⟩, rfl⟩
      · rintro ⟨x, ⟨f, hf, hxf⟩, rfl⟩
        exact ⟨f.image emb, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem emb hxf⟩
    have hMult_lift : ∀ e₀ : Finset (Fin N₀),
        ((tris₀.map (fun f => f.image emb)).filter (fun f' => decide (e₀.image emb ⊆ f'))).length =
        (tris₀.filter (fun f => decide (e₀ ⊆ f))).length := by
      intro e₀
      rw [List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun f _ => ?_
      simp only [Function.comp_apply, decide_eq_decide]
      exact Finset.image_subset_image_iff hinj_emb
    have hEdges_init :
        surf2Edges N_v (tris₀.map (fun f => f.image emb)) =
          (surf2Edges N₀ tris₀).image (fun e => e.image emb) := by
      ext e'
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨hcard, _, ⟨f, hf, rfl⟩, hsub⟩
        let e₀ : Finset (Fin N₀) := f.filter (fun x => emb x ∈ e')
        have he_eq : e₀.image emb = e' := by
          ext v
          simp only [e₀, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨x, ⟨_, hx_e'⟩, rfl⟩; exact hx_e'
          · intro hv
            rcases Finset.mem_image.mp (hsub hv) with ⟨x, hxf, rfl⟩
            exact ⟨x, ⟨hxf, hv⟩, rfl⟩
        have hcard₀ : e₀.card = 2 := by
          have hc := Finset.card_image_of_injective e₀ hinj_emb
          rw [he_eq] at hc; omega
        exact ⟨e₀, ⟨hcard₀, f, hf, Finset.filter_subset _ f⟩, he_eq⟩
      · rintro ⟨e₀, ⟨hcard₀, f, hf, hsub⟩, rfl⟩
        exact ⟨by rw [Finset.card_image_of_injective e₀ hinj_emb, hcard₀],
          f.image emb, ⟨f, hf, rfl⟩, Finset.image_subset_image hsub⟩
    have hBdryEdges_init :
        surf2BdryEdges N_v (tris₀.map (fun f => f.image emb)) =
          (surf2BdryEdges N₀ tris₀).image (fun e => e.image emb) := by
      ext e'
      simp only [surf2BdryEdges, Finset.mem_filter, Finset.mem_image]
      rw [hEdges_init]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨⟨e₀, he₀_surf, rfl⟩, hlen⟩
        rw [hMult_lift e₀] at hlen
        exact ⟨e₀, ⟨he₀_surf, hlen⟩, rfl⟩
      · rintro ⟨e₀, ⟨he₀_surf, hlen⟩, rfl⟩
        refine ⟨⟨e₀, he₀_surf, rfl⟩, ?_⟩
        rw [hMult_lift e₀]; exact hlen
    have hDisk_init : IsCombDisk2 N_v (tris₀.map (fun f => f.image emb)) := by
      rcases hDisk₀ with ⟨hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9⟩
      refine ⟨?_, hD2.map hinj_fset, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hnil; exact hD1 (List.map_eq_nil_iff.mp hnil)
      · intro f' hf'
        rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
        rw [Finset.card_image_of_injective f hinj_emb]
        exact hD3 f hf
      · intro e' he'
        rw [hEdges_init] at he'
        rcases Finset.mem_image.mp he' with ⟨e₀, he₀, rfl⟩
        rw [hMult_lift e₀]; exact hD4 e₀ he₀
      · intro v hv
        rw [hVerts_init] at hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        rcases hD5 x hx with ⟨hLkConn₀, hLkBdry₀, hLkInt₀⟩
        let lkEdges₀ := (tris₀.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
        let lkVerts₀ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₀, u ∈ s)
        let lkEdges₁ :=
          ((tris₀.map (fun f => f.image emb)).filter (fun f' => decide (emb x ∈ f'))).map
            (fun f' => f' \ {emb x})
        let lkVerts₁ := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges₁, u' ∈ s')
        have hSdiff_emb : ∀ f : Finset (Fin N₀), (f.image emb) \ {emb x} = (f \ {x}).image emb := by
          intro f; ext w
          simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨y, hyf, rfl⟩, hne⟩
            exact ⟨y, ⟨hyf, fun hyx => hne (congrArg emb hyx)⟩, rfl⟩
          · rintro ⟨y, ⟨hyf, hyx⟩, rfl⟩
            exact ⟨⟨y, hyf, rfl⟩, fun hEq => hyx (hinj_emb hEq)⟩
        have hlkE_eq : lkEdges₁ = lkEdges₀.map (fun s => s.image emb) := by
          dsimp only [lkEdges₁, lkEdges₀]
          rw [List.filter_map, List.map_map, List.map_map]
          have hflt : tris₀.filter ((fun f' => decide (emb x ∈ f')) ∘ fun f => f.image emb) =
              tris₀.filter (fun f => decide (x ∈ f)) := by
            refine List.filter_congr fun f _ => ?_
            simp only [Function.comp_apply, decide_eq_decide, Finset.mem_image]
            exact ⟨fun ⟨y, hy, hEq⟩ => hinj_emb hEq ▸ hy, fun hxf => ⟨x, hxf, rfl⟩⟩
          rw [hflt]
          refine List.map_congr_left fun f _ => ?_
          simp only [Function.comp_apply, hSdiff_emb]
        have hlkV_eq : lkVerts₁ = lkVerts₀.image emb := by
          ext u'
          simp only [lkVerts₁, lkVerts₀, hlkE_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            List.mem_map, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨s, hs, rfl⟩, hu'⟩
            rcases Finset.mem_image.mp hu' with ⟨y, hys, rfl⟩
            exact ⟨y, ⟨s, hs, hys⟩, rfl⟩
          · rintro ⟨y, ⟨s, hs, hys⟩, rfl⟩
            exact ⟨s.image emb, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem emb hys⟩
        have hlkDeg : ∀ y : Fin N₀,
            (lkEdges₁.filter (fun s' => decide (emb y ∈ s'))).length =
            (lkEdges₀.filter (fun s => decide (y ∈ s))).length := by
          intro y
          rw [hlkE_eq, List.filter_map, List.length_map]
          congr 1
          refine List.filter_congr fun s _ => ?_
          simp only [Function.comp_apply, decide_eq_decide, Finset.mem_image]
          exact ⟨fun ⟨z, hz, hEq⟩ => hinj_emb hEq ▸ hz, fun hys => ⟨y, hys, rfl⟩⟩
        have hBdry_iff :
            (∃ e' ∈ surf2BdryEdges N_v (tris₀.map (fun f => f.image emb)), emb x ∈ e') ↔
            (∃ e₀ ∈ surf2BdryEdges N₀ tris₀, x ∈ e₀) := by
          rw [hBdryEdges_init]
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨e₀, he₀, rfl⟩, hmem⟩
            rcases Finset.mem_image.mp hmem with ⟨z, hze₀, hEq⟩
            exact ⟨e₀, he₀, hinj_emb hEq ▸ hze₀⟩
          · rintro ⟨e₀, he₀, hxe₀⟩
            exact ⟨e₀.image emb, ⟨e₀, he₀, rfl⟩, Finset.mem_image_of_mem emb hxe₀⟩
        change IsSimpleGraphConn lkVerts₁ lkEdges₁ ∧
          ((∃ e' ∈ surf2BdryEdges N_v (tris₀.map (fun f => f.image emb)), emb x ∈ e') →
            (lkVerts₁.filter (fun u' => (lkEdges₁.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2 ∧
            ∀ u' ∈ lkVerts₁,
              (lkEdges₁.filter (fun s' => decide (u' ∈ s'))).length = 1 ∨
              (lkEdges₁.filter (fun s' => decide (u' ∈ s'))).length = 2) ∧
          ((¬ ∃ e' ∈ surf2BdryEdges N_v (tris₀.map (fun f => f.image emb)), emb x ∈ e') →
            ∀ u' ∈ lkVerts₁, (lkEdges₁.filter (fun s' => decide (u' ∈ s'))).length = 2)
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨by rw [hlkV_eq]; exact hLkConn₀.1.image emb, ?_⟩
          intro u'₁ hu'₁ u'₂ hu'₂
          rw [hlkV_eq] at hu'₁ hu'₂
          rcases Finset.mem_image.mp hu'₁ with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp hu'₂ with ⟨u₂, hu₂, rfl⟩
          rw [hlkE_eq]
          exact hPushPath lkEdges₀ (hLkConn₀.2 u₁ hu₁ u₂ hu₂)
        · intro hBx'
          rcases hLkBdry₀ (hBdry_iff.mp hBx') with ⟨hCard2, hDeg12⟩
          refine ⟨?_, ?_⟩
          · have hFlt_eq :
                lkVerts₁.filter (fun u' => (lkEdges₁.filter (fun s' => decide (u' ∈ s'))).length = 1) =
                (lkVerts₀.filter (fun y => (lkEdges₀.filter (fun s => decide (y ∈ s))).length = 1)).image emb := by
              ext u'
              rw [hlkV_eq]
              simp only [Finset.mem_filter, Finset.mem_image]
              constructor
              · rintro ⟨⟨y, hy, rfl⟩, h1⟩
                rw [hlkDeg y] at h1
                exact ⟨y, ⟨hy, h1⟩, rfl⟩
              · rintro ⟨y, ⟨hy, h1⟩, rfl⟩
                rw [hlkDeg y]
                exact ⟨⟨y, hy, rfl⟩, h1⟩
            rw [hFlt_eq, Finset.card_image_of_injective _ hinj_emb]
            exact hCard2
          · intro u' hu'
            rw [hlkV_eq] at hu'
            rcases Finset.mem_image.mp hu' with ⟨y, hy, rfl⟩
            rw [hlkDeg y]; exact hDeg12 y hy
        · intro hnBx' u' hu'
          have hnBx₀ : ¬ ∃ e₀ ∈ surf2BdryEdges N₀ tris₀, x ∈ e₀ :=
            fun h => hnBx' (hBdry_iff.mpr h)
          rw [hlkV_eq] at hu'
          rcases Finset.mem_image.mp hu' with ⟨y, hy, rfl⟩
          rw [hlkDeg y]; exact hLkInt₀ hnBx₀ y hy
      · refine ⟨by rw [hVerts_init]; exact hD6.1.image emb, ?_⟩
        intro u' hu' v' hv'
        rw [hVerts_init] at hu' hv'
        rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
        exact hPushPath tris₀ (hD6.2 u hu v hv)
      · rw [hBdryEdges_init]; exact hD7.image _
      · have hPushBdry : ∀ {u v : Fin N₀},
            Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N₀ tris₀, a ∈ e ∧ b ∈ e) u v →
            Relation.ReflTransGen
              (fun a b => ∃ e ∈ surf2BdryEdges N_v (tris₀.map (fun f => f.image emb)), a ∈ e ∧ b ∈ e)
              (emb u) (emb v) := by
          intro u v hrel
          induction hrel with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hab ih =>
            rcases hab with ⟨e₀, he₀, ha, hb⟩
            refine ih.tail ⟨e₀.image emb, ?_, Finset.mem_image_of_mem emb ha, Finset.mem_image_of_mem emb hb⟩
            rw [hBdryEdges_init]; exact Finset.mem_image_of_mem _ he₀
        intro u' hu' v' hv'
        rw [hBdryEdges_init] at hu' hv'
        rcases hu' with ⟨_, he_u, hu_mem⟩
        rcases Finset.mem_image.mp he_u with ⟨eu₀, heu₀, rfl⟩
        rcases Finset.mem_image.mp hu_mem with ⟨u, hu_in, rfl⟩
        rcases hv' with ⟨_, he_v, hv_mem⟩
        rcases Finset.mem_image.mp he_v with ⟨ev₀, hev₀, rfl⟩
        rcases Finset.mem_image.mp hv_mem with ⟨v, hv_in, rfl⟩
        exact hPushBdry (hD8 u ⟨eu₀, heu₀, hu_in⟩ v ⟨ev₀, hev₀, hv_in⟩)
      · rw [hVerts_init, Finset.card_image_of_injective _ hinj_emb,
            hEdges_init, Finset.card_image_of_injective _ hinj_fset, List.length_map]
        exact hD9
    have hWalk_init : IsBdryCycleWalk2 N_v (tris₀.map (fun f => f.image emb)) (cyc₀.map emb) := by
      rcases hWalk₀ with ⟨hW1, hW2, hW3, hW4⟩
      refine ⟨by simpa using hW1, hW2.map hinj_emb, ?_, ?_⟩
      · intro v
        rw [hBdryEdges_init]
        simp only [List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rcases (hW3 x).mp hx with ⟨e₀, he₀, hxe₀⟩
          exact ⟨e₀.image emb, ⟨e₀, he₀, rfl⟩, Finset.mem_image_of_mem emb hxe₀⟩
        · rintro ⟨_, ⟨e₀, he₀, rfl⟩, hmem⟩
          rcases Finset.mem_image.mp hmem with ⟨x, hxe₀, rfl⟩
          exact ⟨x, (hW3 x).mpr ⟨e₀, he₀, hxe₀⟩, rfl⟩
      · intro k
        have hk₀ : k.val < cyc₀.length := by simpa using k.isLt
        have hk1₀ : (k.val + 1) % cyc₀.length < cyc₀.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hk₀)
        have hEq_pair :
            ({(cyc₀.map emb)[k.val]'k.isLt,
              (cyc₀.map emb)[(k.val + 1) % (cyc₀.map emb).length]'
                (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Finset (Fin N_v)) =
            (({cyc₀[k.val]'hk₀, cyc₀[(k.val + 1) % cyc₀.length]'hk1₀} : Finset (Fin N₀)).image emb) := by
          simp only [List.length_map, List.getElem_map, Finset.image_insert, Finset.image_singleton]
        rw [hEq_pair, hBdryEdges_init]
        exact Finset.mem_image_of_mem _ (hW4 ⟨k.val, hk₀⟩)
    exact ⟨hDisk_init, hWalk_init, hVerts_init, hEdges_init, hBdryEdges_init⟩

  
  
  
  have hPermTransfer : ∀ (N : ℕ) (tris₁ tris₂ : List (Finset (Fin N))) (cyc : List (Fin N)),
      tris₁.Perm tris₂ →
      (IsCombDisk2 N tris₁ → IsCombDisk2 N tris₂) ∧
      (IsBdryCycleWalk2 N tris₁ cyc → IsBdryCycleWalk2 N tris₂ cyc) ∧
      surf2Edges N tris₂ = surf2Edges N tris₁ ∧
      surf2BdryEdges N tris₂ = surf2BdryEdges N tris₁ := by
    intro N tris₁ tris₂ cyc hPerm
    have hMem : ∀ f : Finset (Fin N), f ∈ tris₂ ↔ f ∈ tris₁ := fun f => hPerm.symm.mem_iff
    have hVerts : surf2Verts N tris₂ = surf2Verts N tris₁ := by
      ext v; simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨f, hf, hv⟩ => ⟨f, (hMem f).mp hf, hv⟩,
             fun ⟨f, hf, hv⟩ => ⟨f, (hMem f).mpr hf, hv⟩⟩
    have hEdges : surf2Edges N tris₂ = surf2Edges N tris₁ := by
      ext e; simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hc, f, hf, hs⟩ => ⟨hc, f, (hMem f).mp hf, hs⟩,
             fun ⟨hc, f, hf, hs⟩ => ⟨hc, f, (hMem f).mpr hf, hs⟩⟩
    have hBdry : surf2BdryEdges N tris₂ = surf2BdryEdges N tris₁ := by
      ext e; simp only [surf2BdryEdges, Finset.mem_filter, hEdges]
      rw [(hPerm.filter (fun f => decide (e ⊆ f))).length_eq]
    refine ⟨?_, ?_, hEdges, hBdry⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      refine ⟨?_, hPerm.nodup_iff.mp h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hnil; rw [hnil] at hPerm; exact h1 (hPerm.symm.nil_eq.symm)
      · intro f hf; exact h3 f ((hMem f).mp hf)
      · intro e he
        rw [hEdges] at he
        rw [← (hPerm.filter (fun f => decide (e ⊆ f))).length_eq]
        exact h4 e he
      · intro v hv
        rw [hVerts] at hv
        rcases h5 v hv with ⟨hLkC, hLkB, hLkI⟩
        let lkE₁ := (tris₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkV₁ := Finset.univ.filter (fun u => ∃ s ∈ lkE₁, u ∈ s)
        let lkE₂ := (tris₂.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkV₂ := Finset.univ.filter (fun u => ∃ s ∈ lkE₂, u ∈ s)
        have hPerm_lk : lkE₁.Perm lkE₂ :=
          (hPerm.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        have hlkV_eq : lkV₂ = lkV₁ := by
          ext u; simp only [lkV₂, lkV₁, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨s, hs, hu⟩ => ⟨s, hPerm_lk.symm.mem_iff.mp hs, hu⟩,
                 fun ⟨s, hs, hu⟩ => ⟨s, hPerm_lk.mem_iff.mp hs, hu⟩⟩
        have hlkDeg_eq : ∀ u : Fin N,
            (lkE₂.filter (fun s => decide (u ∈ s))).length =
            (lkE₁.filter (fun s => decide (u ∈ s))).length :=
          fun u => (hPerm_lk.symm.filter (fun s => decide (u ∈ s))).length_eq
        change IsSimpleGraphConn lkV₂ lkE₂ ∧
          ((∃ e ∈ surf2BdryEdges N tris₂, v ∈ e) →
            (lkV₂.filter (fun u => (lkE₂.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
            ∀ u ∈ lkV₂,
              (lkE₂.filter (fun s => decide (u ∈ s))).length = 1 ∨
              (lkE₂.filter (fun s => decide (u ∈ s))).length = 2) ∧
          ((¬ ∃ e ∈ surf2BdryEdges N tris₂, v ∈ e) →
            ∀ u ∈ lkV₂, (lkE₂.filter (fun s => decide (u ∈ s))).length = 2)
        rw [hlkV_eq, hBdry]
        refine ⟨⟨hLkC.1, ?_⟩, ?_, ?_⟩
        · intro u₁ hu₁ u₂ hu₂
          have hrel := hLkC.2 u₁ hu₁ u₂ hu₂
          clear hu₁ hu₂
          induction hrel with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hab ih =>
            rcases hab with ⟨c, hc, ha, hb⟩
            exact ih.tail ⟨c, hPerm_lk.mem_iff.mp hc, ha, hb⟩
        · intro hBv
          rcases hLkB hBv with ⟨hc2, hd12⟩
          refine ⟨?_, fun u hu => by rw [hlkDeg_eq u]; exact hd12 u hu⟩
          have hFlt :
              lkV₁.filter (fun u => (lkE₂.filter (fun s => decide (u ∈ s))).length = 1) =
              lkV₁.filter (fun u => (lkE₁.filter (fun s => decide (u ∈ s))).length = 1) := by
            ext u; simp only [Finset.mem_filter, hlkDeg_eq]
          rw [hFlt]; exact hc2
        · intro hnBv u hu
          rw [hlkDeg_eq u]; exact hLkI hnBv u hu
      · rw [hVerts]
        refine ⟨h6.1, fun u hu v hv => ?_⟩
        have hrel := h6.2 u hu v hv
        clear hu hv
        induction hrel with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hab ih =>
          rcases hab with ⟨c, hc, ha, hb⟩
          exact ih.tail ⟨c, (hMem c).mpr hc, ha, hb⟩
      · rw [hBdry]; exact h7
      · rw [hBdry]; exact h8
      · rw [hVerts, hEdges, ← hPerm.length_eq]; exact h9
    · rintro ⟨hw1, hw2, hw3, hw4⟩
      refine ⟨hw1, hw2, ?_, ?_⟩
      · intro v; rw [hBdry]; exact hw3 v
      · intro k; rw [hBdry]; exact hw4 k

  
  
  
  have hSeqSubdiv : ∀ (N : ℕ) (tris_init : List (Finset (Fin N)))
      (ops : List (Fin N × Fin N × Fin N)),
      IsCombDisk2 N tris_init →
      (ops.map (fun p => p.2.2)).Nodup →
      (ops.map (fun p => ({p.1, p.2.1} : Finset (Fin N)))).Nodup →
      (∀ m ∈ ops.map (fun p => p.2.2), m ∉ surf2Verts N tris_init) →
      (∀ p ∈ ops,
        p.1 ≠ p.2.1 ∧
        ({p.1, p.2.1} : Finset (Fin N)) ∈ surf2Edges N tris_init ∧
        ({p.1, p.2.1} : Finset (Fin N)) ∉ surf2BdryEdges N tris_init) →
      let stepFn : List (Finset (Fin N)) → (Fin N × Fin N × Fin N) → List (Finset (Fin N)) :=
        fun cur p => cur.flatMap (fun f =>
          if decide (({p.1, p.2.1} : Finset (Fin N)) ⊆ f) then
            [insert p.2.2 (f.erase p.2.1), insert p.2.2 (f.erase p.1)]
          else [f])
      let tris_cur := ops.foldl stepFn tris_init
      IsCombDisk2 N tris_cur ∧
      surf2Verts N tris_cur = surf2Verts N tris_init ∪ (ops.map (fun p => p.2.2)).toFinset ∧
      surf2BdryEdges N tris_cur = surf2BdryEdges N tris_init ∧
      (∀ p ∈ ops,
        (∀ f ∈ tris_cur, ¬ (({p.1, p.2.1} : Finset (Fin N)) ⊆ f)) ∧
        ({p.1, p.2.2} : Finset (Fin N)) ∈ surf2Edges N tris_cur ∧
        ({p.2.1, p.2.2} : Finset (Fin N)) ∈ surf2Edges N tris_cur) ∧
      (∀ e' : Finset (Fin N),
        e'.card = 2 →
        (∀ m ∈ ops.map (fun p => p.2.2), m ∉ e') →
        e' ∉ ops.map (fun p => ({p.1, p.2.1} : Finset (Fin N))) →
        (e' ∈ surf2Edges N tris_cur ↔ e' ∈ surf2Edges N tris_init)) ∧
      (∀ f ∈ tris_cur,
        (∃ v ∈ f, v ∉ ops.map (fun p => p.2.2)) ∧
        ∃ T_init ∈ tris_init,
          (∀ v ∈ f, v ∉ ops.map (fun p => p.2.2) → v ∈ T_init) ∧
          (∀ p ∈ ops, p.2.2 ∈ f → ({p.1, p.2.1} : Finset (Fin N)) ⊆ T_init)) := by
    intro N tris_init ops hDisk_init
    let stepFn : List (Finset (Fin N)) → (Fin N × Fin N × Fin N) → List (Finset (Fin N)) :=
      fun cur p => cur.flatMap (fun f =>
        if decide (({p.1, p.2.1} : Finset (Fin N)) ⊆ f) then
          [insert p.2.2 (f.erase p.2.1), insert p.2.2 (f.erase p.1)]
        else [f])
    change (ops.map (fun p => p.2.2)).Nodup →
      (ops.map (fun p => ({p.1, p.2.1} : Finset (Fin N)))).Nodup →
      (∀ m ∈ ops.map (fun p => p.2.2), m ∉ surf2Verts N tris_init) →
      (∀ p ∈ ops,
        p.1 ≠ p.2.1 ∧
        ({p.1, p.2.1} : Finset (Fin N)) ∈ surf2Edges N tris_init ∧
        ({p.1, p.2.1} : Finset (Fin N)) ∉ surf2BdryEdges N tris_init) →
      IsCombDisk2 N (ops.foldl stepFn tris_init) ∧
      surf2Verts N (ops.foldl stepFn tris_init) =
        surf2Verts N tris_init ∪ (ops.map (fun p => p.2.2)).toFinset ∧
      surf2BdryEdges N (ops.foldl stepFn tris_init) = surf2BdryEdges N tris_init ∧
      (∀ p ∈ ops,
        (∀ f ∈ ops.foldl stepFn tris_init, ¬ (({p.1, p.2.1} : Finset (Fin N)) ⊆ f)) ∧
        ({p.1, p.2.2} : Finset (Fin N)) ∈ surf2Edges N (ops.foldl stepFn tris_init) ∧
        ({p.2.1, p.2.2} : Finset (Fin N)) ∈ surf2Edges N (ops.foldl stepFn tris_init)) ∧
      (∀ e' : Finset (Fin N),
        e'.card = 2 →
        (∀ m ∈ ops.map (fun p => p.2.2), m ∉ e') →
        e' ∉ ops.map (fun p => ({p.1, p.2.1} : Finset (Fin N))) →
        (e' ∈ surf2Edges N (ops.foldl stepFn tris_init) ↔ e' ∈ surf2Edges N tris_init)) ∧
      (∀ f ∈ ops.foldl stepFn tris_init,
        (∃ v ∈ f, v ∉ ops.map (fun p => p.2.2)) ∧
        ∃ T_init ∈ tris_init,
          (∀ v ∈ f, v ∉ ops.map (fun p => p.2.2) → v ∈ T_init) ∧
          (∀ p ∈ ops, p.2.2 ∈ f → ({p.1, p.2.1} : Finset (Fin N)) ⊆ T_init))
    refine List.reverseRecOn ops ?_ ?_
    · intro _ _ _ _
      refine ⟨hDisk_init, by simp, rfl, by simp, by simp, ?_⟩
      intro f hf
      have hcard3 : f.card = 3 := hDisk_init.2.2.1 f hf
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < f.card)
      exact ⟨⟨v₀, hv₀, by simp⟩, f, hf, fun v hv _ => hv, by simp⟩
    · intro init q ih hM_nodup hE_nodup hM_disj hOps
      rcases q with ⟨a, b, m_q⟩
      let tris_prev := init.foldl stepFn tris_init
      let M_init := init.map (fun p => p.2.2)
      let E_init := init.map (fun p => ({p.1, p.2.1} : Finset (Fin N)))
      have hM_split : (init ++ [(a, b, m_q)]).map (fun p => p.2.2) = M_init ++ [m_q] :=
        List.map_append
      have hE_split :
          (init ++ [(a, b, m_q)]).map (fun p => ({p.1, p.2.1} : Finset (Fin N))) =
            E_init ++ [({a, b} : Finset (Fin N))] :=
        List.map_append
      rw [hM_split] at hM_nodup hM_disj
      rw [hE_split] at hE_nodup
      rcases List.nodup_append.mp hM_nodup with ⟨hM_init_nd, _, hM_neq⟩
      rcases List.nodup_append.mp hE_nodup with ⟨hE_init_nd, _, hE_neq⟩
      have hmq_not_Minit : m_q ∉ M_init := fun hm => hM_neq m_q hm m_q (by simp) rfl
      have hab_not_Einit : ({a, b} : Finset (Fin N)) ∉ E_init :=
        fun he => hE_neq _ he _ (by simp) rfl
      have hM_disj_init : ∀ m ∈ M_init, m ∉ surf2Verts N tris_init :=
        fun m hm => hM_disj m (List.mem_append_left _ hm)
      have hmq_not_Vinit : m_q ∉ surf2Verts N tris_init := hM_disj m_q (by simp)
      have hOps_init : ∀ p ∈ init,
          p.1 ≠ p.2.1 ∧
          ({p.1, p.2.1} : Finset (Fin N)) ∈ surf2Edges N tris_init ∧
          ({p.1, p.2.1} : Finset (Fin N)) ∉ surf2BdryEdges N tris_init :=
        fun p hp => hOps p (List.mem_append_left _ hp)
      rcases hOps (a, b, m_q) (by simp) with ⟨hab_ne, hab_surf, hab_nbdry⟩
      have hp_verts : ∀ p ∈ init ++ [(a, b, m_q)],
          p.1 ∈ surf2Verts N tris_init ∧ p.2.1 ∈ surf2Verts N tris_init := by
        intro p hp
        rcases (Finset.mem_filter.mp (hOps p hp).2.1).2.2 with ⟨T₀, hT₀, hsub⟩
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₀, hT₀, hsub (by simp)⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₀, hT₀, hsub (by simp)⟩⟩
      have ha_Vinit : a ∈ surf2Verts N tris_init := (hp_verts (a, b, m_q) (by simp)).1
      have hb_Vinit : b ∈ surf2Verts N tris_init := (hp_verts (a, b, m_q) (by simp)).2
      rcases ih hM_init_nd hE_init_nd hM_disj_init hOps_init with
        ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩
      have hab_card : ({a, b} : Finset (Fin N)).card = 2 := Finset.card_pair hab_ne
      have hab_no_Minit : ∀ m ∈ M_init, m ∉ ({a, b} : Finset (Fin N)) := by
        intro m hm hm_ab
        have hm_notV := hM_disj_init m hm
        rcases Finset.mem_insert.mp hm_ab with rfl | hm_b
        · exact hm_notV ha_Vinit
        · rw [Finset.mem_singleton.mp hm_b] at hm_notV; exact hm_notV hb_Vinit
      have hab_surf_prev : ({a, b} : Finset (Fin N)) ∈ surf2Edges N tris_prev :=
        (ih5 {a, b} hab_card hab_no_Minit hab_not_Einit).mpr hab_surf
      have hab_nbdry_prev : ({a, b} : Finset (Fin N)) ∉ surf2BdryEdges N tris_prev := by
        rw [ih3]; exact hab_nbdry
      have hmq_not_Vprev : m_q ∉ surf2Verts N tris_prev := by
        rw [ih2, Finset.mem_union, List.mem_toFinset]
        rintro (h1 | h2)
        · exact hmq_not_Vinit h1
        · exact hmq_not_Minit h2
      have hFold_eq : (init ++ [(a, b, m_q)]).foldl stepFn tris_init = stepFn tris_prev (a, b, m_q) := by
        rw [List.foldl_append]; rfl
      rw [hFold_eq]
      rcases hSubdivStep N tris_prev a b m_q ih1 hab_ne hab_surf_prev hab_nbdry_prev hmq_not_Vprev with
        ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩
      refine ⟨hs1, ?_, hs3.trans ih3, ?_, ?_, ?_⟩
      · rw [hs2, ih2, hM_split]
        ext v
        simp only [Finset.mem_insert, Finset.mem_union, List.toFinset_append,
          List.toFinset_cons, List.toFinset_nil, Finset.insert_empty, Finset.union_singleton]
        tauto
      · intro p hp
        rcases List.mem_append.mp hp with hp_init | hp_q
        · rcases ih4 p hp_init with ⟨ih4_no, ih4_e1, ih4_e2⟩
          rcases hp_verts p (List.mem_append_left _ hp_init) with ⟨hp1_V, hp2_V⟩
          have hp1_ne_mq : p.1 ≠ m_q := fun h => hmq_not_Vinit (h ▸ hp1_V)
          have hp2_ne_mq : p.2.1 ≠ m_q := fun h => hmq_not_Vinit (h ▸ hp2_V)
          have hp_mid_M : p.2.2 ∈ M_init := List.mem_map.mpr ⟨p, hp_init, rfl⟩
          have hp_mid_notV : p.2.2 ∉ surf2Verts N tris_init := hM_disj_init p.2.2 hp_mid_M
          have hp_mid_ne_mq : m_q ≠ p.2.2 := fun h => hmq_not_Minit (h ▸ hp_mid_M)
          refine ⟨?_, ?_, ?_⟩
          · intro f' hf' hsub'
            rcases hs8 f' hf' with ⟨hf'_prev, _⟩ | ⟨f, hf_prev, _, hf'_cases⟩
            · exact ih4_no f' hf'_prev hsub'
            · have hf_sub : ({p.1, p.2.1} : Finset (Fin N)) ⊆ f := by
                intro z hz
                have hz_f' : z ∈ f' := hsub' hz
                have hz_ne_mq : z ≠ m_q := by
                  rcases Finset.mem_insert.mp hz with rfl | hz2
                  · exact hp1_ne_mq
                  · rw [Finset.mem_singleton.mp hz2]; exact hp2_ne_mq
                rcases hf'_cases with rfl | rfl
                · exact Finset.erase_subset b f (Finset.mem_of_mem_insert_of_ne hz_f' hz_ne_mq)
                · exact Finset.erase_subset a f (Finset.mem_of_mem_insert_of_ne hz_f' hz_ne_mq)
              exact ih4_no f hf_prev hf_sub
          · have hne1 : p.1 ≠ p.2.2 := fun h => hp_mid_notV (h ▸ hp1_V)
            have hmq_not1 : m_q ∉ ({p.1, p.2.2} : Finset (Fin N)) := by
              simp [hp1_ne_mq.symm, hp_mid_ne_mq]
            have hne_ab1 : ({p.1, p.2.2} : Finset (Fin N)) ≠ {a, b} := by
              intro hEq
              have hmem : p.2.2 ∈ ({a, b} : Finset (Fin N)) := hEq ▸ (by simp)
              rcases Finset.mem_insert.mp hmem with rfl | hmb
              · exact hp_mid_notV ha_Vinit
              · rw [Finset.mem_singleton.mp hmb] at hp_mid_notV; exact hp_mid_notV hb_Vinit
            exact (hs7 {p.1, p.2.2} (Finset.card_pair hne1) hmq_not1 hne_ab1).1.mpr ih4_e1
          · have hne2 : p.2.1 ≠ p.2.2 := fun h => hp_mid_notV (h ▸ hp2_V)
            have hmq_not2 : m_q ∉ ({p.2.1, p.2.2} : Finset (Fin N)) := by
              simp [hp2_ne_mq.symm, hp_mid_ne_mq]
            have hne_ab2 : ({p.2.1, p.2.2} : Finset (Fin N)) ≠ {a, b} := by
              intro hEq
              have hmem : p.2.2 ∈ ({a, b} : Finset (Fin N)) := hEq ▸ (by simp)
              rcases Finset.mem_insert.mp hmem with rfl | hmb
              · exact hp_mid_notV ha_Vinit
              · rw [Finset.mem_singleton.mp hmb] at hp_mid_notV; exact hp_mid_notV hb_Vinit
            exact (hs7 {p.2.1, p.2.2} (Finset.card_pair hne2) hmq_not2 hne_ab2).1.mpr ih4_e2
        · have hp_eq : p = (a, b, m_q) := List.mem_singleton.mp hp_q
          subst hp_eq; exact ⟨hs4, hs5, hs6⟩
      · intro e' hcard hnoM hnoE
        rw [hM_split] at hnoM; rw [hE_split] at hnoE
        have hmq_not : m_q ∉ e' := hnoM m_q (by simp)
        have hne_ab : e' ≠ {a, b} := fun hEq => hnoE (by simp [hEq])
        have hnoM_init : ∀ m ∈ M_init, m ∉ e' := fun m hm => hnoM m (List.mem_append_left _ hm)
        have hnoE_init : e' ∉ E_init := fun he => hnoE (List.mem_append_left _ he)
        exact ((hs7 e' hcard hmq_not hne_ab).1).trans (ih5 e' hcard hnoM_init hnoE_init)
      · intro f' hf'
        rw [hM_split]
        rcases hs8 f' hf' with ⟨hf'_prev, _⟩ | ⟨f, hf_prev, hab_sub_f, hf'_cases⟩
        · have hmq_not_f' : m_q ∉ f' :=
            fun hmem => hmq_not_Vprev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f', hf'_prev, hmem⟩)
          rcases ih6 f' hf'_prev with ⟨⟨v₀, hv₀_f', hv₀_nM⟩, T_init, hT_mem, hT_orig, hT_mid⟩
          refine ⟨⟨v₀, hv₀_f', ?_⟩, T_init, hT_mem, ?_, ?_⟩
          · simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hv₀_nM, fun hEq => hmq_not_f' (hEq ▸ hv₀_f')⟩
          · intro v hv hv_nM
            exact hT_orig v hv (fun hm => hv_nM (List.mem_append_left _ hm))
          · intro p hp hp_f'
            rcases List.mem_append.mp hp with hp_init | hp_q
            · exact hT_mid p hp_init hp_f'
            · exfalso
              have hp_eq : p = (a, b, m_q) := List.mem_singleton.mp hp_q
              rw [hp_eq] at hp_f'; exact hmq_not_f' hp_f'
        · rcases ih6 f hf_prev with ⟨_, T_init, hT_mem, hT_orig, hT_mid⟩
          have ha_nM_all : a ∉ M_init ++ [m_q] := fun hm => hM_disj a hm ha_Vinit
          have hb_nM_all : b ∉ M_init ++ [m_q] := fun hm => hM_disj b hm hb_Vinit
          have ha_T : a ∈ T_init :=
            hT_orig a (hab_sub_f (by simp)) (fun hm => ha_nM_all (List.mem_append_left _ hm))
          have hb_T : b ∈ T_init :=
            hT_orig b (hab_sub_f (by simp)) (fun hm => hb_nM_all (List.mem_append_left _ hm))
          have hab_sub_T : ({a, b} : Finset (Fin N)) ⊆ T_init := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact ha_T
            · rw [Finset.mem_singleton.mp hz']; exact hb_T
          have hf'_nonM : ∃ v ∈ f', v ∉ M_init ++ [m_q] := by
            rcases hf'_cases with rfl | rfl
            · exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab_ne, hab_sub_f (by simp)⟩),
                ha_nM_all⟩
            · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab_ne.symm, hab_sub_f (by simp)⟩),
                hb_nM_all⟩
          have hf'_sub_ins : ∀ u ∈ f', u ≠ m_q → u ∈ f := by
            intro u hu hne
            rcases hf'_cases with rfl | rfl
            · exact Finset.erase_subset b f (Finset.mem_of_mem_insert_of_ne hu hne)
            · exact Finset.erase_subset a f (Finset.mem_of_mem_insert_of_ne hu hne)
          refine ⟨hf'_nonM, T_init, hT_mem, ?_, ?_⟩
          · intro v hv hv_nM
            have hv_ne_mq : v ≠ m_q := fun hEq => hv_nM (by simp [hEq])
            have hv_nM_init : v ∉ M_init := fun hm => hv_nM (List.mem_append_left _ hm)
            exact hT_orig v (hf'_sub_ins v hv hv_ne_mq) hv_nM_init
          · intro p hp hp_f'
            rcases List.mem_append.mp hp with hp_init | hp_q
            · have hp_mid_M : p.2.2 ∈ M_init := List.mem_map.mpr ⟨p, hp_init, rfl⟩
              have hp_ne_mq : p.2.2 ≠ m_q := fun hEq => hmq_not_Minit (hEq ▸ hp_mid_M)
              exact hT_mid p hp_init (hf'_sub_ins p.2.2 hp_f' hp_ne_mq)
            · have hp_eq : p = (a, b, m_q) := List.mem_singleton.mp hp_q
              rw [hp_eq]; exact hab_sub_T

  
  
  
  have hGeomBounds : ∀ (N₀ K_mix : ℕ) (tris₀ : List (Finset (Fin N₀)))
      (endA endB : Fin K_mix → Fin N₀) (pos₀ : Fin N₀ → ℝ × ℝ) (R_cell : ℝ),
      let N_v : ℕ := N₀ + K_mix
      let emb : Fin N₀ → Fin N_v :=
        fun x => ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right N₀ K_mix)⟩
      let mVert : Fin K_mix → Fin N_v :=
        fun j => ⟨N₀ + j.val, Nat.add_lt_add_left j.isLt N₀⟩
      (∀ T ∈ tris₀,
        (∀ x ∈ T, pos₀ x ∈ closedSquare2 1) ∧
        (∀ x ∈ T, ∀ y ∈ T,
          |(pos₀ x).1 - (pos₀ y).1| ≤ R_cell ∧
          |(pos₀ x).2 - (pos₀ y).2| ≤ R_cell)) →
      ∃ geom2D : (Fin N_v → ℝ) →ₗ[ℝ] (ℝ × ℝ),
        (∀ x : Fin N₀, geom2D (Pi.single (emb x) (1 : ℝ)) = pos₀ x) ∧
        (∀ (f : Finset (Fin N_v)) (T : Finset (Fin N₀)),
          T ∈ tris₀ →
          (∀ v ∈ f, (∃ x ∈ T, v = emb x) ∨
            (∃ j : Fin K_mix, v = mVert j ∧ endA j ∈ T ∧ endB j ∈ T)) →
          (∀ w ∈ simplexCarrier N_v f, geom2D w ∈ closedSquare2 1) ∧
          (∀ x₀ ∈ T, ∀ w ∈ simplexCarrier N_v f,
            |(geom2D w).1 - (pos₀ x₀).1| ≤ R_cell ∧
            |(geom2D w).2 - (pos₀ x₀).2| ≤ R_cell)) := by
    intro N₀ K_mix tris₀ endA endB pos₀ R_cell N_v emb mVert hCell₀
    let pos_v : Fin N_v → ℝ × ℝ := fun v =>
      if h : v.val < N₀ then
        pos₀ ⟨v.val, h⟩
      else
        have hj : v.val - N₀ < K_mix := by have := v.isLt; omega
        (1 / 2 : ℝ) • pos₀ (endA ⟨v.val - N₀, hj⟩) +
          (1 / 2 : ℝ) • pos₀ (endB ⟨v.val - N₀, hj⟩)
    have hpos_emb : ∀ x : Fin N₀, pos_v (emb x) = pos₀ x := by
      intro x; simp only [pos_v, emb, x.isLt, ↓reduceDIte]
    have hpos_mVert : ∀ j : Fin K_mix,
        pos_v (mVert j) = (1 / 2 : ℝ) • pos₀ (endA j) + (1 / 2 : ℝ) • pos₀ (endB j) := by
      intro j
      have hnlt : ¬ ((mVert j).val < N₀) := by dsimp [mVert]; omega
      simp only [pos_v, hnlt, ↓reduceDIte]
      have hj_eq : (⟨(mVert j).val - N₀, by have := (mVert j).isLt; omega⟩ : Fin K_mix) = j := by
        ext; dsimp [mVert]; omega
      rw [hj_eq]
    let geom2D : (Fin N_v → ℝ) →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun w => ∑ v : Fin N_v, w v • pos_v v
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
    }
    have hGeom_emb : ∀ x : Fin N₀, geom2D (Pi.single (emb x) (1 : ℝ)) = pos₀ x := by
      intro x
      change (∑ v : Fin N_v, (Pi.single (emb x) (1 : ℝ) : Fin N_v → ℝ) v • pos_v v) = pos₀ x
      rw [Finset.sum_eq_single (emb x)]
      · simp [hpos_emb]
      · intro v _ hne
        rw [Pi.single_eq_of_ne hne, zero_smul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hGeom_fst : ∀ (f : Finset (Fin N_v)) (w : Fin N_v → ℝ),
        w ∈ simplexCarrier N_v f → (geom2D w).1 = ∑ v ∈ f, w v * (pos_v v).1 := by
      intro f w hw
      have h1 : (geom2D w).1 = ∑ v : Fin N_v, w v * (pos_v v).1 := by
        change (∑ v : Fin N_v, w v • pos_v v).1 = ∑ v : Fin N_v, w v * (pos_v v).1
        simpa only [LinearMap.fst_apply, Prod.smul_fst, smul_eq_mul] using
          map_sum (LinearMap.fst ℝ ℝ ℝ) (fun v : Fin N_v => w v • pos_v v) Finset.univ
      rw [h1]
      exact (Finset.sum_subset (Finset.subset_univ f) fun v _ hvf => by rw [hw.2.2 v hvf, zero_mul]).symm
    have hGeom_snd : ∀ (f : Finset (Fin N_v)) (w : Fin N_v → ℝ),
        w ∈ simplexCarrier N_v f → (geom2D w).2 = ∑ v ∈ f, w v * (pos_v v).2 := by
      intro f w hw
      have h2 : (geom2D w).2 = ∑ v : Fin N_v, w v * (pos_v v).2 := by
        change (∑ v : Fin N_v, w v • pos_v v).2 = ∑ v : Fin N_v, w v * (pos_v v).2
        simpa only [LinearMap.snd_apply, Prod.smul_snd, smul_eq_mul] using
          map_sum (LinearMap.snd ℝ ℝ ℝ) (fun v : Fin N_v => w v • pos_v v) Finset.univ
      rw [h2]
      exact (Finset.sum_subset (Finset.subset_univ f) fun v _ hvf => by rw [hw.2.2 v hvf, zero_mul]).symm
    have hBary1D : ∀ (f : Finset (Fin N_v)) (w : Fin N_v → ℝ) (val : Fin N_v → ℝ) (c B : ℝ),
        w ∈ simplexCarrier N_v f →
        (∀ v ∈ f, |val v - c| ≤ B) →
        |(∑ v ∈ f, w v * val v) - c| ≤ B := by
      intro f w val c B hw hbd
      have hw_sum_f : ∑ v ∈ f, w v = 1 := by
        rw [← hw.2.1]
        exact Finset.sum_subset (Finset.subset_univ f) fun v _ hvf => hw.2.2 v hvf
      calc |(∑ v ∈ f, w v * val v) - c|
          = |(∑ v ∈ f, w v * val v) - (∑ v ∈ f, w v) * c| := by rw [hw_sum_f, one_mul]
        _ = |∑ v ∈ f, w v * (val v - c)| := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              congr 1
              exact Finset.sum_congr rfl fun v _ => by ring
        _ ≤ ∑ v ∈ f, |w v * (val v - c)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ v ∈ f, w v * |val v - c| := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [abs_mul, abs_of_nonneg (hw.1 v)]
        _ ≤ ∑ v ∈ f, w v * B :=
              Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hbd v hv) (hw.1 v)
        _ = (∑ v ∈ f, w v) * B := (Finset.sum_mul _ _ _).symm
        _ = B := by rw [hw_sum_f, one_mul]
    refine ⟨geom2D, hGeom_emb, ?_⟩
    intro f T hT_mem hT_verts
    rcases hCell₀ T hT_mem with ⟨hSq_T, hDiam_T⟩
    have hvb_sq : ∀ v ∈ f, |(pos_v v).1 - 0| ≤ 1 ∧ |(pos_v v).2 - 0| ≤ 1 := by
      intro v hv
      simp only [sub_zero]
      rcases hT_verts v hv with ⟨x, hxT, rfl⟩ | ⟨j, rfl, hA_T, hB_T⟩
      · rw [hpos_emb x]; exact hSq_T x hxT
      · rw [hpos_mVert j]
        rcases hSq_T (endA j) hA_T with ⟨hA1, hA2⟩
        rcases hSq_T (endB j) hB_T with ⟨hB1, hB2⟩
        refine ⟨?_, ?_⟩
        · change |(1 / 2 : ℝ) * (pos₀ (endA j)).1 + (1 / 2 : ℝ) * (pos₀ (endB j)).1| ≤ 1
          have htri := abs_add_le ((1 / 2 : ℝ) * (pos₀ (endA j)).1) ((1 / 2 : ℝ) * (pos₀ (endB j)).1)
          rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri; linarith
        · change |(1 / 2 : ℝ) * (pos₀ (endA j)).2 + (1 / 2 : ℝ) * (pos₀ (endB j)).2| ≤ 1
          have htri := abs_add_le ((1 / 2 : ℝ) * (pos₀ (endA j)).2) ((1 / 2 : ℝ) * (pos₀ (endB j)).2)
          rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri; linarith
    have hvb_cell : ∀ x₀ ∈ T, ∀ v ∈ f,
        |(pos_v v).1 - (pos₀ x₀).1| ≤ R_cell ∧ |(pos_v v).2 - (pos₀ x₀).2| ≤ R_cell := by
      intro x₀ hx₀_T v hv
      rcases hT_verts v hv with ⟨x, hxT, rfl⟩ | ⟨j, rfl, hA_T, hB_T⟩
      · rw [hpos_emb x]; exact hDiam_T x hxT x₀ hx₀_T
      · rw [hpos_mVert j]
        rcases hDiam_T (endA j) hA_T x₀ hx₀_T with ⟨hA1, hA2⟩
        rcases hDiam_T (endB j) hB_T x₀ hx₀_T with ⟨hB1, hB2⟩
        refine ⟨?_, ?_⟩
        · change |((1 / 2 : ℝ) * (pos₀ (endA j)).1 + (1 / 2 : ℝ) * (pos₀ (endB j)).1) - (pos₀ x₀).1| ≤ R_cell
          rw [show ((1 / 2 : ℝ) * (pos₀ (endA j)).1 + (1 / 2 : ℝ) * (pos₀ (endB j)).1) - (pos₀ x₀).1 =
            (1 / 2 : ℝ) * ((pos₀ (endA j)).1 - (pos₀ x₀).1) +
            (1 / 2 : ℝ) * ((pos₀ (endB j)).1 - (pos₀ x₀).1) by ring]
          have htri := abs_add_le ((1 / 2 : ℝ) * ((pos₀ (endA j)).1 - (pos₀ x₀).1))
            ((1 / 2 : ℝ) * ((pos₀ (endB j)).1 - (pos₀ x₀).1))
          rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri; linarith
        · change |((1 / 2 : ℝ) * (pos₀ (endA j)).2 + (1 / 2 : ℝ) * (pos₀ (endB j)).2) - (pos₀ x₀).2| ≤ R_cell
          rw [show ((1 / 2 : ℝ) * (pos₀ (endA j)).2 + (1 / 2 : ℝ) * (pos₀ (endB j)).2) - (pos₀ x₀).2 =
            (1 / 2 : ℝ) * ((pos₀ (endA j)).2 - (pos₀ x₀).2) +
            (1 / 2 : ℝ) * ((pos₀ (endB j)).2 - (pos₀ x₀).2) by ring]
          have htri := abs_add_le ((1 / 2 : ℝ) * ((pos₀ (endA j)).2 - (pos₀ x₀).2))
            ((1 / 2 : ℝ) * ((pos₀ (endB j)).2 - (pos₀ x₀).2))
          rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri; linarith
    refine ⟨?_, ?_⟩
    · intro w hwf
      refine ⟨?_, ?_⟩
      · rw [hGeom_fst f w hwf, ← sub_zero (∑ v ∈ f, w v * (pos_v v).1)]
        exact hBary1D f w (fun v => (pos_v v).1) 0 1 hwf fun v hv => (hvb_sq v hv).1
      · rw [hGeom_snd f w hwf, ← sub_zero (∑ v ∈ f, w v * (pos_v v).2)]
        exact hBary1D f w (fun v => (pos_v v).2) 0 1 hwf fun v hv => (hvb_sq v hv).2
    · intro x₀ hx₀_T w hwf
      refine ⟨?_, ?_⟩
      · rw [hGeom_fst f w hwf]
        exact hBary1D f w (fun v => (pos_v v).1) (pos₀ x₀).1 R_cell hwf
          fun v hv => (hvb_cell x₀ hx₀_T v hv).1
      · rw [hGeom_snd f w hwf]
        exact hBary1D f w (fun v => (pos_v v).2) (pos₀ x₀).2 R_cell hwf
          fun v hv => (hvb_cell x₀ hx₀_T v hv).2

  
  
  
  have hSepTwoReg : ∀ (N₀ K_mix : ℕ) (tris₀ : List (Finset (Fin N₀))) (cyc₀ : List (Fin N₀))
      (vCol : Fin N₀ → Bool) (endA endB : Fin K_mix → Fin N₀)
      (tris_white tris_black : List (Finset (Fin (N₀ + K_mix)))),
      let N_v : ℕ := N₀ + K_mix
      let emb : Fin N₀ → Fin N_v :=
        fun x => ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right N₀ K_mix)⟩
      let mVert : Fin K_mix → Fin N_v :=
        fun j => ⟨N₀ + j.val, Nat.add_lt_add_left j.isLt N₀⟩
      let E_mix : Finset (Finset (Fin N₀)) :=
        (surf2Edges N₀ tris₀).filter (fun e => (∃ x ∈ e, vCol x = true) ∧ (∃ y ∈ e, vCol y = false))
      let K : List (Finset (Fin N_v)) := tris_white ++ tris_black
      let cyc_outer : List (Fin N_v) := cyc₀.map emb
      let E_sep : Finset (Finset (Fin N_v)) := surf2BdryEdges N_v tris_black
      let V_sep : Finset (Fin N_v) := Finset.univ.filter (fun v : Fin N_v => ∃ e ∈ E_sep, v ∈ e)
      IsCombDisk2 N₀ tris₀ →
      IsBdryCycleWalk2 N₀ tris₀ cyc₀ →
      (∀ x ∈ cyc₀, vCol x = true) →
      Function.Injective (fun j : Fin K_mix => ({endA j, endB j} : Finset (Fin N₀))) →
      Finset.univ.image (fun j : Fin K_mix => ({endA j, endB j} : Finset (Fin N₀))) = E_mix →
      (∀ j : Fin K_mix, vCol (endA j) = true ∧ vCol (endB j) = false) →
      IsCombDisk2 N_v K →
      IsBdryCycleWalk2 N_v K cyc_outer →
      (∀ f ∈ tris_white, ∀ x : Fin N₀, emb x ∈ f → vCol x = true) →
      (∀ f ∈ tris_black, ∀ x : Fin N₀, emb x ∈ f → vCol x = false) →
      (∀ j : Fin K_mix,
        ({emb (endA j), mVert j} : Finset (Fin N_v)) ∈ surf2Edges N_v K ∧
        ({emb (endB j), mVert j} : Finset (Fin N_v)) ∈ surf2Edges N_v K) →
      (∀ f ∈ K, ∃ T ∈ tris₀,
        ∀ v ∈ f, (∃ x ∈ T, v = emb x) ∨
          (∃ j : Fin K_mix, v = mVert j ∧ endA j ∈ T ∧ endB j ∈ T)) →
      (∀ v ∈ cyc_outer, ∀ fb ∈ tris_black, v ∉ fb) ∧
      (∀ e ∈ E_sep, (∃ fw ∈ tris_white, e ⊆ fw) ∧ (∃ fb ∈ tris_black, e ⊆ fb)) ∧
      (∀ e ∈ surf2Edges N_v K, e ∉ E_sep →
        (∀ f ∈ K, e ⊆ f → f ∈ tris_white) ∨ (∀ f ∈ K, e ⊆ f → f ∈ tris_black)) ∧
      (∀ v ∈ V_sep, (E_sep.filter (fun e => v ∈ e)).card = 2) := by
    intro N₀ K_mix tris₀ cyc₀ vCol endA endB tris_white tris_black
      N_v emb mVert E_mix K cyc_outer E_sep V_sep
      hDisk₀ hWalk₀ hCycCol hinj_pair hUniv_pair hend_col
      hDisk_K hWalk_K hWhite_col hBlack_col hHalf_K hProv_K

    have hinj_mVert : Function.Injective mVert := by
      intro j₁ j₂ hj
      change mVert j₁ = mVert j₂ at hj
      have hv : N₀ + j₁.val = N₀ + j₂.val := congrArg Fin.val hj
      exact Fin.ext (by omega)
    have hK_card : K_mix = E_mix.card := by
      rw [← hUniv_pair, Finset.card_image_of_injective _ hinj_pair, Finset.card_univ, Fintype.card_fin]

    have hOuter_no_b : ∀ v ∈ cyc_outer, ∀ fb ∈ tris_black, v ∉ fb := by
      intro v hv fb hfb hv_fb
      rcases List.mem_map.mp hv with ⟨x, hx_cyc, rfl⟩
      have h1 := hCycCol x hx_cyc
      have h2 := hBlack_col fb hfb x hv_fb
      rw [h1] at h2; exact Bool.false_ne_true h2.symm

    let multW : Finset (Fin N_v) → ℕ :=
      fun e => (tris_white.filter (fun f => decide (e ⊆ f))).length
    let multB : Finset (Fin N_v) → ℕ :=
      fun e => (tris_black.filter (fun f => decide (e ⊆ f))).length
    let multK : Finset (Fin N_v) → ℕ :=
      fun e => (K.filter (fun f => decide (e ⊆ f))).length
    have hMult_add : ∀ e : Finset (Fin N_v), multK e = multW e + multB e := by
      intro e; dsimp only [multK, multW, multB, K]; rw [List.filter_append, List.length_append]
    have hEsep_sub_K : E_sep ⊆ surf2Edges N_v K := by
      intro e he
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp he).1 with ⟨_, hc2, fb, hfb, hsub⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, fb, List.mem_append_right _ hfb, hsub⟩

    have hSep_both : ∀ e ∈ E_sep,
        (∃ fw ∈ tris_white, e ⊆ fw) ∧ (∃ fb ∈ tris_black, e ⊆ fb) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_surfB, hmb1⟩
      rcases (Finset.mem_filter.mp he_surfB).2 with ⟨hc2, fb, hfb, hsub_b⟩
      have he_K : e ∈ surf2Edges N_v K := hEsep_sub_K he
      have he_not_bdryK : e ∉ surf2BdryEdges N_v K := by
        intro hbdryK
        obtain ⟨v, hve⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
        have hv_cyc : v ∈ cyc_outer := (hWalk_K.2.2.1 v).mpr ⟨e, hbdryK, hve⟩
        exact hOuter_no_b v hv_cyc fb hfb (hsub_b hve)
      have hmK2 : multK e = 2 := by
        rcases hDisk_K.2.2.2.1 e he_K with hm1 | hm2
        · exfalso; exact he_not_bdryK (Finset.mem_filter.mpr ⟨he_K, hm1⟩)
        · exact hm2
      have hmW_pos : 0 < multW e := by
        have hadd := hMult_add e; change multB e = 1 at hmb1; omega
      rcases List.length_pos_iff_exists_mem.mp hmW_pos with ⟨fw, hfw_flt⟩
      rcases List.mem_filter.mp hfw_flt with ⟨hfw, hsub_w⟩
      exact ⟨⟨fw, hfw, of_decide_eq_true hsub_w⟩, ⟨fb, hfb, hsub_b⟩⟩

    have hMultB_nonsep : ∀ e ∈ surf2Edges N_v K, e ∉ E_sep → multB e = 0 ∨ multB e = 2 := by
      intro e heK hnsep
      have hc2 : e.card = 2 := (Finset.mem_filter.mp heK).2.1
      have hmB_ne1 : multB e ≠ 1 := by
        intro hm1
        rcases List.length_pos_iff_exists_mem.mp (by omega : 0 < multB e) with ⟨fb, hfb_flt⟩
        rcases List.mem_filter.mp hfb_flt with ⟨hfb, hsub_b⟩
        have he_surfB : e ∈ surf2Edges N_v tris_black :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, fb, hfb, of_decide_eq_true hsub_b⟩
        exact hnsep (Finset.mem_filter.mpr ⟨he_surfB, hm1⟩)
      have hmK12 := hDisk_K.2.2.2.1 e heK
      have hadd := hMult_add e
      change multK e = 1 ∨ multK e = 2 at hmK12
      omega

    have hNonSep_mono : ∀ e ∈ surf2Edges N_v K, e ∉ E_sep →
        (∀ f ∈ K, e ⊆ f → f ∈ tris_white) ∨ (∀ f ∈ K, e ⊆ f → f ∈ tris_black) := by
      intro e heK hnsep
      rcases hMultB_nonsep e heK hnsep with hmB0 | hmB2
      · left
        intro f hfK hsub
        rcases List.mem_append.mp hfK with hfw | hfb
        · exact hfw
        · exfalso
          have hmem : f ∈ tris_black.filter (fun g => decide (e ⊆ g)) :=
            List.mem_filter.mpr ⟨hfb, decide_eq_true hsub⟩
          have hpos : 0 < multB e := List.length_pos_iff_exists_mem.mpr ⟨f, hmem⟩
          omega
      · right
        have hmK12 := hDisk_K.2.2.2.1 e heK
        change multK e = 1 ∨ multK e = 2 at hmK12
        have hmW0 : multW e = 0 := by have := hMult_add e; omega
        intro f hfK hsub
        rcases List.mem_append.mp hfK with hfw | hfb
        · exfalso
          have hmem : f ∈ tris_white.filter (fun g => decide (e ⊆ g)) :=
            List.mem_filter.mpr ⟨hfw, decide_eq_true hsub⟩
          have hpos : 0 < multW e := List.length_pos_iff_exists_mem.mpr ⟨f, hmem⟩
          omega
        · exact hfb

    let M_mid : Finset (Fin N_v) := Finset.univ.image mVert
    have hMmid_card : M_mid.card = K_mix := by
      rw [Finset.card_image_of_injective _ hinj_mVert, Finset.card_univ, Fintype.card_fin]
    let F_mix : Finset (Finset (Fin N₀)) :=
      tris₀.toFinset.filter (fun T => (∃ x ∈ T, vCol x = true) ∧ (∃ y ∈ T, vCol y = false))

    have hRow : ∀ e₀ ∈ E_mix, (F_mix.filter (fun T => e₀ ⊆ T)).card = 2 := by
      intro e₀ he₀
      have he₀_surf : e₀ ∈ surf2Edges N₀ tris₀ := (Finset.mem_filter.mp he₀).1
      have he₀_nbdry : e₀ ∉ surf2BdryEdges N₀ tris₀ := by
        intro hbdry
        rcases (Finset.mem_filter.mp he₀).2.2 with ⟨y, hy_e, hy_col⟩
        have hy_true := hCycCol y ((hWalk₀.2.2.1 y).mpr ⟨e₀, hbdry, hy_e⟩)
        rw [hy_col] at hy_true; exact Bool.false_ne_true hy_true
      have hlen2 : (tris₀.filter (fun T => decide (e₀ ⊆ T))).length = 2 := by
        rcases hDisk₀.2.2.2.1 e₀ he₀_surf with h1 | h2
        · exfalso; exact he₀_nbdry (Finset.mem_filter.mpr ⟨he₀_surf, h1⟩)
        · exact h2
      have hnd : (tris₀.filter (fun T => decide (e₀ ⊆ T))).Nodup := hDisk₀.2.1.filter _
      have hset_eq : (tris₀.filter (fun T => decide (e₀ ⊆ T))).toFinset =
          F_mix.filter (fun T => e₀ ⊆ T) := by
        ext T
        simp only [F_mix, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
        constructor
        · rintro ⟨hT, hsub⟩
          rcases (Finset.mem_filter.mp he₀).2 with ⟨⟨x, hxe, hx⟩, ⟨y, hye, hy⟩⟩
          exact ⟨⟨hT, ⟨x, hsub hxe, hx⟩, ⟨y, hsub hye, hy⟩⟩, hsub⟩
        · rintro ⟨⟨hT, _⟩, hsub⟩; exact ⟨hT, hsub⟩
      rw [← hset_eq, List.toFinset_card_of_nodup hnd, hlen2]

    have hCol : ∀ T ∈ F_mix, (E_mix.filter (fun e₀ => e₀ ⊆ T)).card = 2 := by
      intro T hT_Fmix
      rcases Finset.mem_filter.mp hT_Fmix with ⟨hT_toF, ⟨x_t, hxt_T, hxt_col⟩, ⟨y_f, hyf_T, hyf_col⟩⟩
      have hT_mem : T ∈ tris₀ := List.mem_toFinset.mp hT_toF
      obtain ⟨a, b, c, hab, hac, hbc, hTabc⟩ := Finset.card_eq_three.mp (hDisk₀.2.2.1 T hT_mem)
      have hPerm3_acb : ({a, b, c} : Finset (Fin N₀)) = {a, c, b} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hPerm3_bca : ({a, b, c} : Finset (Fin N₀)) = {b, c, a} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hSplit3 : ∃ u v w : Fin N₀,
          T = {u, v, w} ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ vCol u = vCol v ∧ vCol w ≠ vCol u := by
        cases hca : vCol a <;> cases hcb : vCol b <;> cases hcc : vCol c
        · exfalso
          rw [hTabc] at hxt_T
          rcases Finset.mem_insert.mp hxt_T with rfl | hxt'
          · rw [hca] at hxt_col; exact Bool.false_ne_true hxt_col
          · rcases Finset.mem_insert.mp hxt' with rfl | hxt''
            · rw [hcb] at hxt_col; exact Bool.false_ne_true hxt_col
            · rw [Finset.mem_singleton.mp hxt'', hcc] at hxt_col; exact Bool.false_ne_true hxt_col
        · exact ⟨a, b, c, hTabc, hab, hac, hbc, hca.trans hcb.symm,
            by rw [hca, hcc]; exact Bool.false_ne_true.symm⟩
        · exact ⟨a, c, b, hTabc.trans hPerm3_acb, hac, hab, hbc.symm, hca.trans hcc.symm,
            by rw [hca, hcb]; exact Bool.false_ne_true.symm⟩
        · exact ⟨b, c, a, hTabc.trans hPerm3_bca, hbc, hab.symm, hac.symm, hcb.trans hcc.symm,
            by rw [hcb, hca]; exact Bool.false_ne_true⟩
        · exact ⟨b, c, a, hTabc.trans hPerm3_bca, hbc, hab.symm, hac.symm, hcb.trans hcc.symm,
            by rw [hcb, hca]; exact Bool.false_ne_true.symm⟩
        · exact ⟨a, c, b, hTabc.trans hPerm3_acb, hac, hab, hbc.symm, hca.trans hcc.symm,
            by rw [hca, hcb]; exact Bool.false_ne_true⟩
        · exact ⟨a, b, c, hTabc, hab, hac, hbc, hca.trans hcb.symm,
            by rw [hca, hcc]; exact Bool.false_ne_true⟩
        · exfalso
          rw [hTabc] at hyf_T
          rcases Finset.mem_insert.mp hyf_T with rfl | hyf'
          · rw [hca] at hyf_col; exact Bool.false_ne_true hyf_col.symm
          · rcases Finset.mem_insert.mp hyf' with rfl | hyf''
            · rw [hcb] at hyf_col; exact Bool.false_ne_true hyf_col.symm
            · rw [Finset.mem_singleton.mp hyf'', hcc] at hyf_col; exact Bool.false_ne_true hyf_col.symm
      rcases hSplit3 with ⟨u, v, w, hTuvw, huv, huw, hvw, hcol_uv, hcol_wu⟩
      have hPair_ne : ({u, w} : Finset (Fin N₀)) ≠ {v, w} := by
        intro hEq
        have hu_in : u ∈ ({v, w} : Finset (Fin N₀)) := hEq ▸ (by simp)
        rcases Finset.mem_insert.mp hu_in with rfl | huw'
        · exact huv rfl
        · exact huw (Finset.mem_singleton.mp huw')
      have hSet_eq : E_mix.filter (fun e₀ => e₀ ⊆ T) = {{u, w}, {v, w}} := by
        ext e₀
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨he₀_mix, hsub_T⟩
          rcases Finset.mem_filter.mp he₀_mix with ⟨he₀_surf, ⟨xt, hxt, hxt_c⟩, ⟨yf, hyf, hyf_c⟩⟩
          have hc2 : e₀.card = 2 := (Finset.mem_filter.mp he₀_surf).2.1
          have hw_in : w ∈ e₀ := by
            by_contra hnw
            have hall_u : ∀ z ∈ e₀, vCol z = vCol u := by
              intro z hz
              have hzT : z ∈ ({u, v, w} : Finset (Fin N₀)) := hTuvw ▸ hsub_T hz
              rcases Finset.mem_insert.mp hzT with rfl | hz'
              · rfl
              · rcases Finset.mem_insert.mp hz' with rfl | hz''
                · exact hcol_uv.symm
                · exfalso; exact hnw (Finset.mem_singleton.mp hz'' ▸ hz)
            have h1 := (hall_u xt hxt).symm.trans hxt_c
            have h2 := (hall_u yf hyf).symm.trans hyf_c
            rw [h1] at h2; exact Bool.false_ne_true h2.symm
          have her1 : (e₀.erase w).card = 1 := by rw [Finset.card_erase_of_mem hw_in, hc2]
          rcases Finset.card_eq_one.mp her1 with ⟨z, hz_eq⟩
          have hz_er : z ∈ e₀.erase w := by rw [hz_eq]; simp
          have hz_ne_w : z ≠ w := (Finset.mem_erase.mp hz_er).1
          have hz_T : z ∈ ({u, v, w} : Finset (Fin N₀)) :=
            hTuvw ▸ hsub_T ((Finset.mem_erase.mp hz_er).2)
          have he₀_zw : e₀ = {z, w} := by
            calc e₀ = insert w (e₀.erase w) := (Finset.insert_erase hw_in).symm
              _ = insert w {z} := by rw [hz_eq]
              _ = {z, w} := Finset.pair_comm w z
          rcases Finset.mem_insert.mp hz_T with rfl | hz'
          · exact Or.inl he₀_zw
          · rcases Finset.mem_insert.mp hz' with rfl | hz''
            · exact Or.inr he₀_zw
            · exfalso; exact hz_ne_w (Finset.mem_singleton.mp hz'')
        · have hmk_mix : ∀ z : Fin N₀, z ≠ w → vCol z = vCol u → ({z, w} : Finset (Fin N₀)) ⊆ T →
              ({z, w} : Finset (Fin N₀)) ∈ E_mix ∧ ({z, w} : Finset (Fin N₀)) ⊆ T := by
            intro z hzw hcz hsub
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.card_pair hzw, T, hT_mem, hsub⟩, ?_⟩, hsub⟩
            cases hcu : vCol u <;> cases hcw : vCol w
            · exfalso; exact hcol_wu (hcw.trans hcu.symm)
            · exact ⟨⟨w, by simp, hcw⟩, ⟨z, by simp, hcz.trans hcu⟩⟩
            · exact ⟨⟨z, by simp, hcz.trans hcu⟩, ⟨w, by simp, hcw⟩⟩
            · exfalso; exact hcol_wu (hcw.trans hcu.symm)
          rintro (rfl | rfl)
          · refine hmk_mix u huw rfl ?_
            rw [hTuvw]; intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          · refine hmk_mix v hvw hcol_uv.symm ?_
            rw [hTuvw]; intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      rw [hSet_eq, Finset.card_pair hPair_ne]

    have hFE_card : F_mix.card = K_mix := by
      have hDouble : 2 * E_mix.card = 2 * F_mix.card := by
        calc 2 * E_mix.card
            = ∑ _e₀ ∈ E_mix, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ e₀ ∈ E_mix, (F_mix.filter (fun T => e₀ ⊆ T)).card :=
                Finset.sum_congr rfl fun e₀ he₀ => (hRow e₀ he₀).symm
          _ = ∑ e₀ ∈ E_mix, ∑ T ∈ F_mix, if e₀ ⊆ T then 1 else 0 := by
                refine Finset.sum_congr rfl fun e₀ _ => ?_; rw [Finset.card_filter]
          _ = ∑ T ∈ F_mix, ∑ e₀ ∈ E_mix, if e₀ ⊆ T then 1 else 0 := Finset.sum_comm
          _ = ∑ T ∈ F_mix, (E_mix.filter (fun e₀ => e₀ ⊆ T)).card := by
                refine Finset.sum_congr rfl fun T _ => ?_; rw [Finset.card_filter]
          _ = ∑ _T ∈ F_mix, 2 := Finset.sum_congr rfl fun T hT => hCol T hT
          _ = 2 * F_mix.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega

    let μ : Finset (Fin N₀) → Finset (Fin N_v) :=
      fun T => (Finset.univ.filter (fun j : Fin K_mix => ({endA j, endB j} : Finset (Fin N₀)) ⊆ T)).image mVert
    have hμ_card : ∀ T ∈ F_mix, (μ T).card = 2 := by
      intro T hT
      dsimp only [μ]
      rw [Finset.card_image_of_injective _ hinj_mVert]
      have hImg_J :
          (Finset.univ.filter (fun j : Fin K_mix => ({endA j, endB j} : Finset (Fin N₀)) ⊆ T)).image
            (fun j => ({endA j, endB j} : Finset (Fin N₀))) = E_mix.filter (fun e₀ => e₀ ⊆ T) := by
        ext e₀
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hsub, rfl⟩
          rw [← hUniv_pair]
          exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hsub⟩
        · rintro ⟨he₀_mix, hsub⟩
          rw [← hUniv_pair] at he₀_mix
          rcases Finset.mem_image.mp he₀_mix with ⟨j, _, rfl⟩
          exact ⟨j, hsub, rfl⟩
      rw [← Finset.card_image_of_injective _ hinj_pair, hImg_J]
      exact hCol T hT

    have hEsep_in_μ : ∀ e ∈ E_sep, e ⊆ M_mid ∧ e ∈ F_mix.image μ := by
      intro e he
      rcases hSep_both e he with ⟨⟨fw, hfw, hsub_w⟩, ⟨fb, hfb, hsub_b⟩⟩
      have hc2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
      rcases hProv_K fb (List.mem_append_right _ hfb) with ⟨T, hT_mem, hT_verts⟩
      have he_sub_μ : e ⊆ μ T := by
        intro v hve
        rcases hT_verts v (hsub_b hve) with ⟨x, _, rfl⟩ | ⟨j, rfl, hA_T, hB_T⟩
        · exfalso
          have h1 := hWhite_col fw hfw x (hsub_w hve)
          have h2 := hBlack_col fb hfb x (hsub_b hve)
          rw [h1] at h2; exact Bool.false_ne_true h2.symm
        · refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hA_T
          · rw [Finset.mem_singleton.mp hz']; exact hB_T
      have he_sub_M : e ⊆ M_mid :=
        he_sub_μ.trans (Finset.image_subset_image (Finset.subset_univ _))
      obtain ⟨v₀, hv₀_e⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      rcases Finset.mem_image.mp (he_sub_μ hv₀_e) with ⟨j₀, hj₀_flt, _⟩
      have hj₀_sub : ({endA j₀, endB j₀} : Finset (Fin N₀)) ⊆ T := (Finset.mem_filter.mp hj₀_flt).2
      have hT_Fmix : T ∈ F_mix :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hT_mem,
          ⟨endA j₀, hj₀_sub (by simp), (hend_col j₀).1⟩,
          ⟨endB j₀, hj₀_sub (by simp), (hend_col j₀).2⟩⟩
      have hcard_μ : (μ T).card = 2 := hμ_card T hT_Fmix
      have he_eq_μ : e = μ T := Finset.eq_of_subset_of_card_le he_sub_μ (by omega)
      exact ⟨he_sub_M, Finset.mem_image.mpr ⟨T, hT_Fmix, he_eq_μ.symm⟩⟩

    have hEsep_sub_M : ∀ e ∈ E_sep, e ⊆ M_mid := fun e he => (hEsep_in_μ e he).1
    have hVsep_sub_M : V_sep ⊆ M_mid := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨e, he, hve⟩
      exact hEsep_sub_M e he hve
    have hEsep_le : E_sep.card ≤ M_mid.card := by
      have hsub : E_sep ⊆ F_mix.image μ := fun e he => (hEsep_in_μ e he).2
      calc E_sep.card
          ≤ (F_mix.image μ).card := Finset.card_le_card hsub
        _ ≤ F_mix.card := Finset.card_image_le
        _ = K_mix := hFE_card
        _ = M_mid.card := hMmid_card.symm

    let c_B : Finset (Fin N_v) → ZMod 2 := fun f => if f ∈ tris_black then 1 else 0
    have hBlack_nd : tris_black.Nodup := (List.nodup_append.mp hDisk_K.2.1).2.1

    have hBdry_cB : ∀ e ∈ surf2Edges N_v K,
        (∑ f ∈ K.toFinset, if e ⊆ f then c_B f else 0) = if e ∈ E_sep then 1 else 0 := by
      intro e heK
      have hSum_card : (∑ f ∈ K.toFinset, if e ⊆ f then c_B f else 0) = ((multB e : ℕ) : ZMod 2) := by
        have hcongr : (∑ f ∈ K.toFinset, if e ⊆ f then c_B f else 0) =
            ∑ f ∈ K.toFinset, if (e ⊆ f ∧ f ∈ tris_black) then (1 : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          dsimp only [c_B]; split_ifs <;> tauto
        rw [hcongr, Finset.sum_boole]
        have hflt_eq : K.toFinset.filter (fun f => e ⊆ f ∧ f ∈ tris_black) =
            (tris_black.filter (fun f => decide (e ⊆ f))).toFinset := by
          ext f
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
          exact ⟨fun ⟨_, hs, hb⟩ => ⟨hb, hs⟩,
                 fun ⟨hb, hs⟩ => ⟨List.mem_append_right _ hb, hs, hb⟩⟩
        rw [hflt_eq, List.toFinset_card_of_nodup (hBlack_nd.filter _)]
      rw [hSum_card]
      by_cases he_sep : e ∈ E_sep
      · simp only [he_sep, ↓reduceIte]
        have hm1 : multB e = 1 := (Finset.mem_filter.mp he_sep).2
        rw [hm1]; rfl
      · simp only [he_sep, ↓reduceIte]
        rcases hMultB_nonsep e heK he_sep with hm0 | hm2
        · rw [hm0]; rfl
        · rw [hm2]; decide

    have hDeg_ge1 : ∀ j : Fin K_mix, 1 ≤ (E_sep.filter (fun e => mVert j ∈ e)).card := by
      intro j
      rcases hHalf_K j with ⟨heA_K, heB_K⟩
      rcases (Finset.mem_filter.mp heA_K).2.2 with ⟨f₁, hf₁_K, hsub₁⟩
      rcases (Finset.mem_filter.mp heB_K).2.2 with ⟨f₂, hf₂_K, hsub₂⟩
      have hm_f₁ : mVert j ∈ f₁ := hsub₁ (by simp)
      have hm_f₂ : mVert j ∈ f₂ := hsub₂ (by simp)
      have hm_V : mVert j ∈ surf2Verts N_v K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁_K, hm_f₁⟩
      have hf₁_nb : f₁ ∉ tris_black := by
        intro hfb
        have h1 := hBlack_col f₁ hfb (endA j) (hsub₁ (by simp))
        rw [(hend_col j).1] at h1; exact Bool.false_ne_true h1.symm
      have hf₂_b : f₂ ∈ tris_black := by
        rcases List.mem_append.mp hf₂_K with hfw | hfb
        · exfalso
          have h1 := hWhite_col f₂ hfw (endB j) (hsub₂ (by simp))
          rw [(hend_col j).2] at h1; exact Bool.false_ne_true h1
        · exact hfb
      by_contra hlt1
      have hcard0 : (E_sep.filter (fun e => mVert j ∈ e)).card = 0 := by omega
      have hEmpty : E_sep.filter (fun e => mVert j ∈ e) = ∅ := Finset.card_eq_zero.mp hcard0
      have hZero_at_m : ∀ e ∈ surf2Edges N_v K, e ∉ surf2BdryEdges N_v K → mVert j ∈ e →
          (∑ f ∈ K.toFinset, if e ⊆ f then c_B f else 0) = 0 := by
        intro e heK _ hme
        rw [hBdry_cB e heK]
        have hnsep : e ∉ E_sep := by
          intro he_sep
          have hmem : e ∈ E_sep.filter (fun e' => mVert j ∈ e') := Finset.mem_filter.mpr ⟨he_sep, hme⟩
          rw [hEmpty] at hmem; exact Finset.notMem_empty e hmem
        simp only [hnsep, ↓reduceIte]
      have hEq_c := (hHom N_v K hDisk_K).2 c_B (mVert j) hm_V hZero_at_m f₁ hf₁_K f₂ hf₂_K hm_f₁ hm_f₂
      dsimp only [c_B] at hEq_c
      simp only [hf₁_nb, hf₂_b, ↓reduceIte] at hEq_c
      exact zero_ne_one hEq_c

    have hDeg_even : ∀ v : Fin N_v, Even ((E_sep.filter (fun e => v ∈ e)).card) := by
      intro v
      rw [← ZMod.natCast_eq_zero_iff_even]
      have hFlt_sub : E_sep.filter (fun e => v ∈ e) =
          (surf2Edges N_v K).filter (fun e => v ∈ e ∧ e ∈ E_sep) := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun ⟨he, hve⟩ => ⟨hEsep_sub_K he, hve, he⟩, fun ⟨_, hve, he⟩ => ⟨he, hve⟩⟩
      rw [hFlt_sub, ← Finset.sum_boole]
      have hStep1 : (∑ x ∈ surf2Edges N_v K, if v ∈ x ∧ x ∈ E_sep then (1 : ZMod 2) else 0) =
          ∑ e ∈ surf2Edges N_v K, if v ∈ e then (∑ f ∈ K.toFinset, if e ⊆ f then c_B f else 0) else 0 := by
        refine Finset.sum_congr rfl fun e heK => ?_
        rw [hBdry_cB e heK]; split_ifs <;> tauto
      have hStep2 :
          (∑ e ∈ surf2Edges N_v K, if v ∈ e then (∑ f ∈ K.toFinset, if e ⊆ f then c_B f else 0) else 0) =
          ∑ f ∈ K.toFinset, ∑ e ∈ surf2Edges N_v K, if (v ∈ e ∧ e ⊆ f) then c_B f else 0 := by
        calc (∑ e ∈ surf2Edges N_v K, if v ∈ e then (∑ f ∈ K.toFinset, if e ⊆ f then c_B f else 0) else 0)
            = ∑ e ∈ surf2Edges N_v K, ∑ f ∈ K.toFinset, if (v ∈ e ∧ e ⊆ f) then c_B f else 0 := by
                refine Finset.sum_congr rfl fun e _ => ?_
                by_cases hve : v ∈ e <;> simp [hve]
          _ = ∑ f ∈ K.toFinset, ∑ e ∈ surf2Edges N_v K, if (v ∈ e ∧ e ⊆ f) then c_B f else 0 :=
                Finset.sum_comm
      rw [hStep1, hStep2]
      refine Finset.sum_eq_zero fun f hf_toF => ?_
      have hf_K : f ∈ K := List.mem_toFinset.mp hf_toF
      by_cases hvf : v ∈ f
      · have hcard3 : f.card = 3 := hDisk_K.2.2.1 f hf_K
        have her2 : (f.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvf, hcard3]
        rcases Finset.card_eq_two.mp her2 with ⟨u₁, u₂, hu₁₂, hf_er⟩
        have hu₁_er : u₁ ∈ f.erase v := by rw [hf_er]; simp
        have hu₂_er : u₂ ∈ f.erase v := by rw [hf_er]; simp
        have hu₁_ne : u₁ ≠ v := (Finset.mem_erase.mp hu₁_er).1
        have hu₂_ne : u₂ ≠ v := (Finset.mem_erase.mp hu₂_er).1
        have hu₁_f : u₁ ∈ f := (Finset.mem_erase.mp hu₁_er).2
        have hu₂_f : u₂ ∈ f := (Finset.mem_erase.mp hu₂_er).2
        have hPair_ne : ({v, u₁} : Finset (Fin N_v)) ≠ {v, u₂} := by
          intro hEq
          have hmem : u₁ ∈ ({v, u₂} : Finset (Fin N_v)) := hEq ▸ (by simp)
          rcases Finset.mem_insert.mp hmem with rfl | h12
          · exact hu₁_ne rfl
          · exact hu₁₂ (Finset.mem_singleton.mp h12)
        have hSub_vu1 : ({v, u₁} : Finset (Fin N_v)) ⊆ f := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hvf
          · rw [Finset.mem_singleton.mp hz']; exact hu₁_f
        have hSub_vu2 : ({v, u₂} : Finset (Fin N_v)) ⊆ f := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hvf
          · rw [Finset.mem_singleton.mp hz']; exact hu₂_f
        have hEdges_f : (surf2Edges N_v K).filter (fun e => v ∈ e ∧ e ⊆ f) = {{v, u₁}, {v, u₂}} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨heK, hve, hsub⟩
            have hc2 : e.card = 2 := (Finset.mem_filter.mp heK).2.1
            have her1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hve, hc2]
            rcases Finset.card_eq_one.mp her1 with ⟨w, hw_eq⟩
            have hw_er : w ∈ e.erase v := by rw [hw_eq]; simp
            have hw_f_er : w ∈ f.erase v :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw_er).1, hsub (Finset.mem_erase.mp hw_er).2⟩
            rw [hf_er] at hw_f_er
            have he_vw : e = {v, w} := by
              calc e = insert v (e.erase v) := (Finset.insert_erase hve).symm
                _ = {v, w} := by rw [hw_eq]
            rcases Finset.mem_insert.mp hw_f_er with rfl | hw₂
            · exact Or.inl he_vw
            · rw [Finset.mem_singleton.mp hw₂] at he_vw; exact Or.inr he_vw
          · rintro (rfl | rfl)
            · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₁_ne.symm,
                f, hf_K, hSub_vu1⟩, by simp, hSub_vu1⟩
            · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hu₂_ne.symm,
                f, hf_K, hSub_vu2⟩, by simp, hSub_vu2⟩
        rw [← Finset.sum_filter, hEdges_f, Finset.sum_pair hPair_ne]
        exact CharTwo.add_self_eq_zero (c_B f)
      · refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs with hcond
        · exfalso; exact hvf (hcond.2 hcond.1)
        · rfl

    have hDeg_ge2 : ∀ m ∈ M_mid, 2 ≤ (E_sep.filter (fun e => m ∈ e)).card := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩
      have hge1 := hDeg_ge1 j
      rcases hDeg_even (mVert j) with ⟨k, hk⟩
      omega

    have hHandshake : ∑ m ∈ M_mid, (E_sep.filter (fun e => m ∈ e)).card = 2 * E_sep.card := by
      calc ∑ m ∈ M_mid, (E_sep.filter (fun e => m ∈ e)).card
          = ∑ m ∈ M_mid, ∑ e ∈ E_sep, if m ∈ e then 1 else 0 := by
              refine Finset.sum_congr rfl fun m _ => ?_; rw [Finset.card_filter]
        _ = ∑ e ∈ E_sep, ∑ m ∈ M_mid, if m ∈ e then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ E_sep, (M_mid.filter (fun m => m ∈ e)).card := by
              refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.card_filter]
        _ = ∑ _e ∈ E_sep, 2 := by
              refine Finset.sum_congr rfl fun e he => ?_
              have he_sub : e ⊆ M_mid := hEsep_sub_M e he
              have hflt : M_mid.filter (fun m => m ∈ e) = e := by
                ext m; simp only [Finset.mem_filter]
                exact ⟨fun h => h.2, fun h => ⟨he_sub h, h⟩⟩
              rw [hflt]
              exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
        _ = 2 * E_sep.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

    have hSum_eq : ∑ m ∈ M_mid, (E_sep.filter (fun e => m ∈ e)).card = ∑ _m ∈ M_mid, 2 := by
      have hconst : ∑ _m ∈ M_mid, 2 = 2 * M_mid.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hge : ∑ _m ∈ M_mid, 2 ≤ ∑ m ∈ M_mid, (E_sep.filter (fun e => m ∈ e)).card :=
        Finset.sum_le_sum fun m hm => hDeg_ge2 m hm
      omega

    have hSep_deg2 : ∀ v ∈ V_sep, (E_sep.filter (fun e => v ∈ e)).card = 2 := by
      intro v hv
      have hv_M : v ∈ M_mid := hVsep_sub_M hv
      have hge2 : 2 ≤ (E_sep.filter (fun e => v ∈ e)).card := hDeg_ge2 v hv_M
      by_contra hne2
      have hlt2 : 2 < (E_sep.filter (fun e => v ∈ e)).card := by omega
      have hsum_lt : ∑ _m ∈ M_mid, 2 < ∑ m ∈ M_mid, (E_sep.filter (fun e => m ∈ e)).card :=
        Finset.sum_lt_sum (fun m hm => hDeg_ge2 m hm) ⟨v, hv_M, hlt2⟩
      omega

    exact ⟨hOuter_no_b, hSep_both, hNonSep_mono, hSep_deg2⟩

  
  
  
  intro N₀ tris₀ cyc₀ vCol pos₀ R_cell hDisk₀ hWalk₀ hCycCol hCell₀
  let E_mix : Finset (Finset (Fin N₀)) :=
    (surf2Edges N₀ tris₀).filter (fun e => (∃ x ∈ e, vCol x = true) ∧ (∃ y ∈ e, vCol y = false))
  let mixList : List (Finset (Fin N₀)) := E_mix.toList
  let K_mix : ℕ := mixList.length
  let N_v : ℕ := N₀ + K_mix
  let emb : Fin N₀ → Fin N_v :=
    fun x => ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right N₀ K_mix)⟩
  let mVert : Fin K_mix → Fin N_v :=
    fun j => ⟨N₀ + j.val, Nat.add_lt_add_left j.isLt N₀⟩

  have hinj_emb : Function.Injective emb := by
    intro x y hxy
    have hv : x.val = y.val := congrArg (Fin.val : Fin N_v → ℕ) hxy
    exact Fin.ext hv
  have hinj_mVert : Function.Injective mVert := by
    intro j₁ j₂ hj
    change mVert j₁ = mVert j₂ at hj
    have hv : N₀ + j₁.val = N₀ + j₂.val := congrArg Fin.val hj
    exact Fin.ext (by omega)
  have hdisj_emb_m : ∀ (x : Fin N₀) (j : Fin K_mix), emb x ≠ mVert j := by
    intro x j hEq
    have hv : x.val = N₀ + j.val := congrArg Fin.val hEq
    have hx := x.isLt; omega
  have hinj_fset : Function.Injective (fun s : Finset (Fin N₀) => s.image emb) :=
    Finset.image_injective hinj_emb

  have hEmix_not_bdry : ∀ e₀ ∈ E_mix, e₀ ∉ surf2BdryEdges N₀ tris₀ := by
    intro e₀ he₀ hbdry
    rcases (Finset.mem_filter.mp he₀).2.2 with ⟨y, hy_e, hy_col⟩
    have hy_true : vCol y = true := hCycCol y ((hWalk₀.2.2.1 y).mpr ⟨e₀, hbdry, hy_e⟩)
    rw [hy_col] at hy_true; exact Bool.false_ne_true hy_true

  have hj_Emix : ∀ j : Fin K_mix, mixList[j.val]'j.isLt ∈ E_mix :=
    fun j => Finset.mem_toList.mp (List.getElem_mem j.isLt)
  have hj_surf : ∀ j : Fin K_mix, mixList[j.val]'j.isLt ∈ surf2Edges N₀ tris₀ :=
    fun j => (Finset.mem_filter.mp (hj_Emix j)).1
  have hex_A : ∀ j : Fin K_mix, ∃ x ∈ mixList[j.val]'j.isLt, vCol x = true :=
    fun j => (Finset.mem_filter.mp (hj_Emix j)).2.1
  have hex_B : ∀ j : Fin K_mix, ∃ y ∈ mixList[j.val]'j.isLt, vCol y = false :=
    fun j => (Finset.mem_filter.mp (hj_Emix j)).2.2

  let endA : Fin K_mix → Fin N₀ := fun j => Classical.choose (hex_A j)
  let endB : Fin K_mix → Fin N₀ := fun j => Classical.choose (hex_B j)
  have hendA_mem : ∀ j : Fin K_mix, endA j ∈ mixList[j.val]'j.isLt :=
    fun j => (Classical.choose_spec (hex_A j)).1
  have hendA_col : ∀ j : Fin K_mix, vCol (endA j) = true :=
    fun j => (Classical.choose_spec (hex_A j)).2
  have hendB_mem : ∀ j : Fin K_mix, endB j ∈ mixList[j.val]'j.isLt :=
    fun j => (Classical.choose_spec (hex_B j)).1
  have hendB_col : ∀ j : Fin K_mix, vCol (endB j) = false :=
    fun j => (Classical.choose_spec (hex_B j)).2
  have hendAB_ne : ∀ j : Fin K_mix, endA j ≠ endB j := by
    intro j hEq
    have h1 := hendA_col j; rw [hEq, hendB_col j] at h1; exact Bool.false_ne_true h1
  have hPair_eq : ∀ j : Fin K_mix, ({endA j, endB j} : Finset (Fin N₀)) = mixList[j.val]'j.isLt := by
    intro j
    have hsub : ({endA j, endB j} : Finset (Fin N₀)) ⊆ mixList[j.val]'j.isLt := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hendA_mem j
      · rw [Finset.mem_singleton.mp hz']; exact hendB_mem j
    have hcard_ej : (mixList[j.val]'j.isLt).card = 2 := (Finset.mem_filter.mp (hj_surf j)).2.1
    have hcard_pair : ({endA j, endB j} : Finset (Fin N₀)).card = 2 := Finset.card_pair (hendAB_ne j)
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hinj_pair : Function.Injective (fun j : Fin K_mix => ({endA j, endB j} : Finset (Fin N₀))) := by
    intro j₁ j₂ hEq
    dsimp only at hEq
    rw [hPair_eq j₁, hPair_eq j₂] at hEq
    exact Fin.ext (((Finset.nodup_toList E_mix).getElem_inj_iff).mp hEq)
  have hUniv_pair :
      Finset.univ.image (fun j : Fin K_mix => ({endA j, endB j} : Finset (Fin N₀))) = E_mix := by
    ext e₀
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; rw [hPair_eq j]; exact hj_Emix j
    · intro he₀
      rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr he₀) with ⟨idx, hidx, hget⟩
      refine ⟨⟨idx, hidx⟩, ?_⟩
      rw [hPair_eq ⟨idx, hidx⟩]; exact hget

  rcases hRelabel N₀ N_v emb tris₀ cyc₀ hinj_emb hDisk₀ hWalk₀ with
    ⟨hDisk_init, hWalk_init, hVerts_init, hEdges_init, hBdryEdges_init⟩
  let tris_init : List (Finset (Fin N_v)) := tris₀.map (fun f => f.image emb)
  let cyc_outer : List (Fin N_v) := cyc₀.map emb

  let ops : List (Fin N_v × Fin N_v × Fin N_v) :=
    (List.finRange K_mix).map (fun j => (emb (endA j), emb (endB j), mVert j))
  have hMops_eq : ops.map (fun p => p.2.2) = (List.finRange K_mix).map mVert := by
    simp [ops, List.map_map]
  have hMops_nodup : (ops.map (fun p => p.2.2)).Nodup := by
    rw [hMops_eq]; exact (List.nodup_finRange K_mix).map hinj_mVert
  have hEops_eq : ops.map (fun p => ({p.1, p.2.1} : Finset (Fin N_v))) =
      (List.finRange K_mix).map (fun j => ({emb (endA j), emb (endB j)} : Finset (Fin N_v))) := by
    simp [ops, List.map_map]
  have hEops_nodup : (ops.map (fun p => ({p.1, p.2.1} : Finset (Fin N_v)))).Nodup := by
    rw [hEops_eq]
    refine (List.nodup_finRange K_mix).map ?_
    intro j₁ j₂ hEq
    dsimp only at hEq
    have hImgEq : ({endA j₁, endB j₁} : Finset (Fin N₀)).image emb =
        ({endA j₂, endB j₂} : Finset (Fin N₀)).image emb := by
      simpa only [Finset.image_insert, Finset.image_singleton] using hEq
    exact hinj_pair (hinj_fset hImgEq)
  have hMops_disj : ∀ m ∈ ops.map (fun p => p.2.2), m ∉ surf2Verts N_v tris_init := by
    intro m hm hV
    rw [hMops_eq] at hm
    rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
    rw [hVerts_init] at hV
    rcases Finset.mem_image.mp hV with ⟨x, _, hxEq⟩
    exact hdisj_emb_m x j hxEq
  have hOps_valid : ∀ p ∈ ops,
      p.1 ≠ p.2.1 ∧
      ({p.1, p.2.1} : Finset (Fin N_v)) ∈ surf2Edges N_v tris_init ∧
      ({p.1, p.2.1} : Finset (Fin N_v)) ∉ surf2BdryEdges N_v tris_init := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
    have hPair_img : ({emb (endA j), emb (endB j)} : Finset (Fin N_v)) =
        ({endA j, endB j} : Finset (Fin N₀)).image emb := by
      simp only [Finset.image_insert, Finset.image_singleton]
    refine ⟨fun hEq => hendAB_ne j (hinj_emb hEq), ?_, ?_⟩
    · rw [hPair_img, hPair_eq j, hEdges_init]
      exact Finset.mem_image_of_mem _ (hj_surf j)
    · rw [hPair_img, hPair_eq j, hBdryEdges_init, Finset.mem_image]
      rintro ⟨e₀, he₀_bdry, hImgEq⟩
      have he_eq := hinj_fset hImgEq
      rw [he_eq] at he₀_bdry
      exact hEmix_not_bdry _ (hj_Emix j) he₀_bdry

  let stepFn : List (Finset (Fin N_v)) → (Fin N_v × Fin N_v × Fin N_v) → List (Finset (Fin N_v)) :=
    fun cur p => cur.flatMap (fun f =>
      if decide (({p.1, p.2.1} : Finset (Fin N_v)) ⊆ f) then
        [insert p.2.2 (f.erase p.2.1), insert p.2.2 (f.erase p.1)]
      else [f])
  let tris_end : List (Finset (Fin N_v)) := ops.foldl stepFn tris_init
  rcases hSeqSubdiv N_v tris_init ops hDisk_init hMops_nodup hEops_nodup hMops_disj hOps_valid with
    ⟨hDisk_end, _hVerts_end, hBdry_end, hHalf_end, _hOther_end, hProv_raw⟩

  have hWalk_end : IsBdryCycleWalk2 N_v tris_end cyc_outer := by
    rcases hWalk_init with ⟨hw1, hw2, hw3, hw4⟩
    refine ⟨hw1, hw2, ?_, ?_⟩
    · intro v; rw [hBdry_end]; exact hw3 v
    · intro k; rw [hBdry_end]; exact hw4 k

  have hProv_end : ∀ f ∈ tris_end,
      ∃ T ∈ tris₀,
        (∃ x₀ ∈ T, emb x₀ ∈ f) ∧
        (∀ v ∈ f, (∃ x ∈ T, v = emb x) ∨
          (∃ j : Fin K_mix, v = mVert j ∧ endA j ∈ T ∧ endB j ∈ T)) := by
    intro f hf
    rcases hProv_raw f hf with ⟨⟨v₀, hv₀_f, hv₀_nM⟩, T_init, hT_init_mem, hT_orig, hT_mid⟩
    rcases List.mem_map.mp hT_init_mem with ⟨T, hT_mem, rfl⟩
    rcases Finset.mem_image.mp (hT_orig v₀ hv₀_f hv₀_nM) with ⟨x₀, hx₀_T, hx₀_eq⟩
    refine ⟨T, hT_mem, ⟨x₀, hx₀_T, hx₀_eq ▸ hv₀_f⟩, ?_⟩
    intro v hv
    by_cases hvM : v ∈ ops.map (fun p => p.2.2)
    · right
      rw [hMops_eq] at hvM
      rcases List.mem_map.mp hvM with ⟨j, _, rfl⟩
      have hp_ops : (emb (endA j), emb (endB j), mVert j) ∈ ops :=
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      have hsub := hT_mid _ hp_ops hv
      have ha_img : emb (endA j) ∈ T.image emb := hsub (by simp)
      have hb_img : emb (endB j) ∈ T.image emb := hsub (by simp)
      rcases Finset.mem_image.mp ha_img with ⟨x₁, hx₁, hx₁_eq⟩
      rcases Finset.mem_image.mp hb_img with ⟨x₂, hx₂, hx₂_eq⟩
      have hx₁_end : endA j = x₁ := (hinj_emb hx₁_eq).symm
      have hx₂_end : endB j = x₂ := (hinj_emb hx₂_eq).symm
      exact ⟨j, rfl, hx₁_end ▸ hx₁, hx₂_end ▸ hx₂⟩
    · left
      rcases Finset.mem_image.mp (hT_orig v hv hvM) with ⟨x, hxT, rfl⟩
      exact ⟨x, hxT, rfl⟩

  have hMono_end : ∀ f ∈ tris_end, ∀ x y : Fin N₀, emb x ∈ f → emb y ∈ f → vCol x = vCol y := by
    intro f hf x y hxf hyf
    by_contra hne_col
    rcases hProv_end f hf with ⟨T, hT_mem, _, hT_verts⟩
    have hxT : x ∈ T := by
      rcases hT_verts (emb x) hxf with ⟨x', hx'T, hx'Eq⟩ | ⟨j, hjEq, _, _⟩
      · exact hinj_emb hx'Eq.symm ▸ hx'T
      · exfalso; exact hdisj_emb_m x j hjEq
    have hyT : y ∈ T := by
      rcases hT_verts (emb y) hyf with ⟨y', hy'T, hy'Eq⟩ | ⟨j, hjEq, _, _⟩
      · exact hinj_emb hy'Eq.symm ▸ hy'T
      · exfalso; exact hdisj_emb_m y j hjEq
    have hxy_ne : x ≠ y := fun hEq => hne_col (congrArg vCol hEq)
    have he_surf : ({x, y} : Finset (Fin N₀)) ∈ surf2Edges N₀ tris₀ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hxy_ne, T, hT_mem, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hxT
      · rw [Finset.mem_singleton.mp hz']; exact hyT
    have he_mix : ({x, y} : Finset (Fin N₀)) ∈ E_mix := by
      refine Finset.mem_filter.mpr ⟨he_surf, ?_⟩
      cases hcx : vCol x <;> cases hcy : vCol y
      · exfalso; exact hne_col (hcx.trans hcy.symm)
      · exact ⟨⟨y, by simp, hcy⟩, ⟨x, by simp, hcx⟩⟩
      · exact ⟨⟨x, by simp, hcx⟩, ⟨y, by simp, hcy⟩⟩
      · exfalso; exact hne_col (hcx.trans hcy.symm)
    rw [← hUniv_pair] at he_mix
    rcases Finset.mem_image.mp he_mix with ⟨j, _, hj_pair⟩
    have hp_ops : (emb (endA j), emb (endB j), mVert j) ∈ ops :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have hsub_f : ({emb (endA j), emb (endB j)} : Finset (Fin N_v)) ⊆ f := by
      have hImg : ({emb (endA j), emb (endB j)} : Finset (Fin N_v)) =
          ({x, y} : Finset (Fin N₀)).image emb := by
        rw [← hj_pair]; simp only [Finset.image_insert, Finset.image_singleton]
      rw [hImg]
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hxf
      · rw [Finset.mem_singleton.mp hu']; exact hyf
    exact (hHalf_end _ hp_ops).1 f hf hsub_f

  let isW : Finset (Fin N_v) → Bool :=
    fun f => decide (∃ x : Fin N₀, emb x ∈ f ∧ vCol x = true)
  let tris_white : List (Finset (Fin N_v)) := tris_end.filter isW
  let tris_black : List (Finset (Fin N_v)) := tris_end.filter (fun f => !isW f)
  let K : List (Finset (Fin N_v)) := tris_white ++ tris_black
  have hPerm_K : tris_end.Perm K := (List.filter_append_perm isW tris_end).symm
  rcases hPermTransfer N_v tris_end K cyc_outer hPerm_K with
    ⟨hImpDisk, hImpWalk, hEdges_K, _hBdry_K⟩
  have hDisk_K : IsCombDisk2 N_v K := hImpDisk hDisk_end
  have hWalk_K : IsBdryCycleWalk2 N_v K cyc_outer := hImpWalk hWalk_end

  have hDisj_wb : ∀ f : Finset (Fin N_v), ¬ (f ∈ tris_white ∧ f ∈ tris_black) := by
    rintro f ⟨hfw, hfb⟩
    have hw : isW f = true := (List.mem_filter.mp hfw).2
    have hb : (!isW f) = true := (List.mem_filter.mp hfb).2
    rw [hw] at hb; exact Bool.false_ne_true hb

  have hWhite_col : ∀ f ∈ tris_white, ∀ x : Fin N₀, emb x ∈ f → vCol x = true := by
    intro f hfw x hxf
    rcases List.mem_filter.mp hfw with ⟨hf_end, hw_true⟩
    rcases of_decide_eq_true hw_true with ⟨x₁, hx₁_f, hx₁_col⟩
    rw [hMono_end f hf_end x x₁ hxf hx₁_f]; exact hx₁_col

  have hBlack_col : ∀ f ∈ tris_black, ∀ x : Fin N₀, emb x ∈ f → vCol x = false := by
    intro f hfb x hxf
    rcases List.mem_filter.mp hfb with ⟨_, hb_true⟩
    cases hcx : vCol x
    · rfl
    · exfalso
      have hw_true : isW f = true := decide_eq_true ⟨x, hxf, hcx⟩
      rw [hw_true] at hb_true; exact Bool.false_ne_true hb_true

  obtain ⟨geom2D, hGeom_emb, hGeom_cell⟩ :=
    hGeomBounds N₀ K_mix tris₀ endA endB pos₀ R_cell hCell₀

  have hMaps_sq : Set.MapsTo geom2D (surf2Carrier N_v K) (closedSquare2 1) := by
    rintro w ⟨f, hfK, hwf⟩
    rcases hProv_end f (hPerm_K.symm.mem_iff.mp hfK) with ⟨T, hT_mem, _, hT_verts⟩
    exact (hGeom_cell f T hT_mem hT_verts).1 w hwf

  have hWhite_cell : ∀ f ∈ tris_white, ∃ x₀ : Fin N₀, vCol x₀ = true ∧
      ∀ w ∈ simplexCarrier N_v f,
        |(geom2D w).1 - (pos₀ x₀).1| ≤ R_cell ∧
        |(geom2D w).2 - (pos₀ x₀).2| ≤ R_cell := by
    intro f hfw
    rcases hProv_end f (List.mem_filter.mp hfw).1 with ⟨T, hT_mem, ⟨x₀, hx₀_T, hx₀_f⟩, hT_verts⟩
    exact ⟨x₀, hWhite_col f hfw x₀ hx₀_f, (hGeom_cell f T hT_mem hT_verts).2 x₀ hx₀_T⟩

  have hBlack_cell : ∀ f ∈ tris_black, ∃ x₀ : Fin N₀, vCol x₀ = false ∧
      ∀ w ∈ simplexCarrier N_v f,
        |(geom2D w).1 - (pos₀ x₀).1| ≤ R_cell ∧
        |(geom2D w).2 - (pos₀ x₀).2| ≤ R_cell := by
    intro f hfb
    rcases hProv_end f (List.mem_filter.mp hfb).1 with ⟨T, hT_mem, ⟨x₀, hx₀_T, hx₀_f⟩, hT_verts⟩
    exact ⟨x₀, hBlack_col f hfb x₀ hx₀_f, (hGeom_cell f T hT_mem hT_verts).2 x₀ hx₀_T⟩

  have hHalf_K : ∀ j : Fin K_mix,
      ({emb (endA j), mVert j} : Finset (Fin N_v)) ∈ surf2Edges N_v K ∧
      ({emb (endB j), mVert j} : Finset (Fin N_v)) ∈ surf2Edges N_v K := by
    intro j
    have hp_ops : (emb (endA j), emb (endB j), mVert j) ∈ ops :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    rw [hEdges_K]
    exact ⟨(hHalf_end _ hp_ops).2.1, (hHalf_end _ hp_ops).2.2⟩

  have hProv_K : ∀ f ∈ K, ∃ T ∈ tris₀,
      ∀ v ∈ f, (∃ x ∈ T, v = emb x) ∨
        (∃ j : Fin K_mix, v = mVert j ∧ endA j ∈ T ∧ endB j ∈ T) := by
    intro f hfK
    rcases hProv_end f (hPerm_K.symm.mem_iff.mp hfK) with ⟨T, hT_mem, _, hT_verts⟩
    exact ⟨T, hT_mem, hT_verts⟩

  rcases hSepTwoReg N₀ K_mix tris₀ cyc₀ vCol endA endB tris_white tris_black
      hDisk₀ hWalk₀ hCycCol hinj_pair hUniv_pair (fun j => ⟨hendA_col j, hendB_col j⟩)
      hDisk_K hWalk_K hWhite_col hBlack_col hHalf_K hProv_K with
    ⟨hOuter_no_b, hSep_both, hNonSep_mono, hSep_deg2⟩

  exact ⟨N_v, emb, geom2D, tris_white, tris_black,
    hGeom_emb, hDisk_K, hWalk_K, hMaps_sq, hWhite_cell, hBlack_cell,
    hDisj_wb, hOuter_no_b, hSep_both, hNonSep_mono, hSep_deg2⟩

