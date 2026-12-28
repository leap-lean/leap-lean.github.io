import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part05
import Submission.TraceSibling.Part07
import Submission.TraceSibling.Part09
import Submission.TraceSibling.Part12

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rbg_aligned_chart_handle_gluing : ∀ (K₁ : Knot) (m₁ : ℤ) (K₂ : Knot) (m₂ : ℤ) (K_sum : Knot) (m_sum : ℤ)
      (ε : ℝ) (τ₁ τ₂ β_box τ_sum : ℝ × (ℝ × ℝ) → R3)
      (f₀ f₀' : R3 × ℝ → R3 × ℝ)
      (f₁ f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ)
      (r_col c₀ : ℝ) (V₁ V₂ : Set (ℝ × ℝ))
      (ψ₁ ψ₂ : ℝ × ℝ → ℝ × ℝ)
      (Sigma_disk : (ℝ × ℝ) × ℝ → R3),
      (ε = 1 ∨ ε = -1) →
      IsFramedTube K_sum m_sum τ_sum →
      HasRBGHandle K₁ m₁ τ₁ f₀ f₁ →
      HasRBGHandle K₂ m₂ τ₂ f₀ f₂ →
      Disjoint (f₁ '' handle2) (f₂ '' handle2) →
      Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) (τ₂ '' Set.prod Set.univ (openDisk2 1)) →
      (ContDiffOn ℝ (⊤ : ℕ∞) f₀' rbgHalf4 ∧
        Set.InjOn f₀' rbgHalf4 ∧
        ∀ q ∈ rbgHalf4, DifferentiableAt ℝ f₀' q ∧ Function.Bijective (fderiv ℝ f₀' q)) →
      f₀' '' rbgHalf4 ⊆ f₀ '' rbgHalf4 →
      (∀ x ∈ rbgBandCore3 τ₁ τ₂ β_box, ∀ s ∈ Set.Ioo (-7 : ℝ) 0, (x, s) ∈ rbgHalf4) →
      (∀ x ∈ rbgBandCore3 τ₁ τ₂ β_box, ∀ s ∈ Set.Ioo (-2 : ℝ) 0, f₀' (x, s) = f₀ (x, s - 2)) →
      (∀ q ∈ rbgHalf4, ∀ x ∈ rbgBandCore3 τ₁ τ₂ β_box, ∀ s ∈ Set.Ico (-2 : ℝ) 0, f₀' q ≠ f₀ (x, s)) →
      (∀ θ : ℝ, ∀ w ∈ openDisk2 (1 / 8), τ_sum (θ, w) ∈ rbgBandCore3 τ₁ τ₂ β_box) →
      IsAlignedRibbonDiskChart ε τ₁ τ₂ β_box τ_sum r_col c₀ V₁ V₂ ψ₁ ψ₂ Sigma_disk →
      ∃ η ∈ Set.Ioo (0 : ℝ) (1 / 8),
        ∃ f_sum : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ,
          let τ_sum' := fun p : ℝ × (ℝ × ℝ) => τ_sum (p.1, (η * p.2.1, η * p.2.2))
          (ContDiffOn ℝ (⊤ : ℕ∞) f_sum handle2 ∧
            Set.InjOn f_sum handle2 ∧
            ∀ p ∈ handle2, DifferentiableAt ℝ f_sum p ∧ Function.Bijective (fderiv ℝ f_sum p)) ∧
          (∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
            f_sum ((r * Real.cos θ, r * Real.sin θ), w) = f₀' (τ_sum' (θ, w), 1 - r)) ∧
          (∀ q ∈ rbgHalf4, ∀ p ∈ handle2, f₀' q = f_sum p → 1 < p.1.1 ^ 2 + p.1.2 ^ 2) ∧
          f_sum '' handle2 ⊆
            (f₁ '' handle2) ∪
            (f₂ '' Set.prod (openDisk2 2) {w ∈ openDisk2 (1 / 2) | 1 / 8 < w.1}) ∪
            (f₀ '' {q ∈ rbgHalf4 | q.1 ∈ rbgBandCore3 τ₁ τ₂ β_box}) :=
by
  intro K₁ m₁ K₂ m₂ K_sum m_sum ε τ₁ τ₂ β_box τ_sum f₀ f₀' f₁ f₂
    r_col c₀ V₁ V₂ ψ₁ ψ₂ Sigma_disk
    hε _hT_sum hH₁ hH₂ hDisjHdl _hDisjTubes _hf₀'_reg hf₀'_sub
    hCore_half4 hf₀'_shift hf₀'_vac hτ_sum_core hChart

  
  have comp_diff_bij :
      ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        [NormedAddCommGroup G] [NormedSpace ℝ G]
        (g : F → G) {f : E → F} {x : E},
        (DifferentiableAt ℝ f x ∧ Function.Bijective (fderiv ℝ f x)) →
        (DifferentiableAt ℝ g (f x) ∧ Function.Bijective (fderiv ℝ g (f x))) →
        DifferentiableAt ℝ (fun y => g (f y)) x ∧
        Function.Bijective (fderiv ℝ (fun y => g (f y)) x) := by
    intro E F G _ _ _ _ _ _ g f x hf hg
    have hfd : HasFDerivAt (fun y => g (f y)) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
      hg.1.hasFDerivAt.comp x hf.1.hasFDerivAt
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    exact hg.2.comp hf.2

  have prod_map_diff_bij :
      ∀ {E₁ E₂ F₁ F₂ : Type}
        [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
        [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
        [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
        [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
        {f : E₁ → F₁} {g : E₂ → F₂} (p : E₁ × E₂),
        (DifferentiableAt ℝ f p.1 ∧ Function.Bijective (fderiv ℝ f p.1)) →
        (DifferentiableAt ℝ g p.2 ∧ Function.Bijective (fderiv ℝ g p.2)) →
        DifferentiableAt ℝ (fun q : E₁ × E₂ => (f q.1, g q.2)) p ∧
        Function.Bijective (fderiv ℝ (fun q : E₁ × E₂ => (f q.1, g q.2)) p) := by
    intro E₁ E₂ F₁ F₂ _ _ _ _ _ _ _ _ f g p hf hg
    have h1 : HasFDerivAt (fun q : E₁ × E₂ => f q.1)
        ((fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ E₁ E₂)) p :=
      hf.1.hasFDerivAt.comp p hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : E₁ × E₂ => g q.2)
        ((fderiv ℝ g p.2).comp (ContinuousLinearMap.snd ℝ E₁ E₂)) p :=
      hg.1.hasFDerivAt.comp p hasFDerivAt_snd
    have hfd := h1.prodMk h2
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    refine ⟨?_, ?_⟩
    · intro u v huv
      have hu1 := congrArg Prod.fst huv
      have hu2 := congrArg Prod.snd huv
      change fderiv ℝ f p.1 u.1 = fderiv ℝ f p.1 v.1 at hu1
      change fderiv ℝ g p.2 u.2 = fderiv ℝ g p.2 v.2 at hu2
      exact Prod.ext (hf.2.1 hu1) (hg.2.1 hu2)
    · intro w
      obtain ⟨x₁, hx₁⟩ := hf.2.2 w.1
      obtain ⟨x₂, hx₂⟩ := hg.2.2 w.2
      exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩

  have diffeo_diff_bij :
      ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {f : E → F} {finv : F → E},
        ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) finv →
        (∀ x, finv (f x) = x) → (∀ y, f (finv y) = y) →
        ∀ x : E,
          ContDiffAt ℝ (⊤ : ℕ∞) f x ∧
          DifferentiableAt ℝ f x ∧
          Function.Bijective (fderiv ℝ f x) := by
    intro E F _ _ _ _ f finv hf hfinv hL hR x
    have hdf : DifferentiableAt ℝ f x := hf.contDiffAt.differentiableAt (by simp)
    have hdfinv : DifferentiableAt ℝ finv (f x) := hfinv.contDiffAt.differentiableAt (by simp)
    have hcompL : HasFDerivAt (fun z => finv (f z)) ((fderiv ℝ finv (f x)).comp (fderiv ℝ f x)) x :=
      hdfinv.hasFDerivAt.comp x hdf.hasFDerivAt
    have hidL : HasFDerivAt (fun z : E => z) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
    have heqL : (fun z => finv (f z)) = (fun z : E => z) := funext hL
    rw [heqL] at hcompL
    have hL_clm : (fderiv ℝ finv (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E :=
      hcompL.unique hidL
    have hdf_fx : DifferentiableAt ℝ f (finv (f x)) := by rw [hL x]; exact hdf
    have hcompR : HasFDerivAt (fun y => f (finv y))
        ((fderiv ℝ f (finv (f x))).comp (fderiv ℝ finv (f x))) (f x) :=
      hdf_fx.hasFDerivAt.comp (f x) hdfinv.hasFDerivAt
    have hidR : HasFDerivAt (fun y : F => y) (ContinuousLinearMap.id ℝ F) (f x) :=
      hasFDerivAt_id (f x)
    have heqR : (fun y => f (finv y)) = (fun y : F => y) := funext hR
    rw [heqR] at hcompR
    have hR_clm : (fderiv ℝ f (finv (f x))).comp (fderiv ℝ finv (f x)) = ContinuousLinearMap.id ℝ F :=
      hcompR.unique hidR
    rw [hL x] at hR_clm
    refine ⟨hf.contDiffAt, hdf, ?_, ?_⟩
    · intro u v huv
      have := congrArg (fderiv ℝ finv (f x)) huv
      change ((fderiv ℝ finv (f x)).comp (fderiv ℝ f x)) u =
        ((fderiv ℝ finv (f x)).comp (fderiv ℝ f x)) v at this
      simpa [hL_clm] using this
    · intro w
      refine ⟨fderiv ℝ finv (f x) w, ?_⟩
      change ((fderiv ℝ f x).comp (fderiv ℝ finv (f x))) w = w
      simp [hR_clm]

  have id_diff_bij :
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E),
        DifferentiableAt ℝ (fun y : E => y) x ∧
        Function.Bijective (fderiv ℝ (fun y : E => y) x) := by
    intro E _ _ x
    exact (diffeo_diff_bij contDiff_id contDiff_id (fun _ => rfl) (fun _ => rfl) x).2

  
  rcases hH₁ with ⟨_hT₁, _hTor₁, hf₀_reg, hf₁_reg, hOv₁, hQuot₁⟩
  rcases hH₂ with ⟨_hT₂, _hTor₂, _, hf₂_reg, hOv₂, hQuot₂⟩
  rcases hChart with ⟨hr_col, hc₀, hV₁_open, hV₂_open, hV_disj, hV₁_sub, hV₂_sub,
    hψ₁_sm, hψ₁_bij, hψ₁_reg, hψ₂_sm, hψ₂_bij, hψ₂_reg,
    hC₁_closed, hC₂_closed, hSig_sm, hSig_inj, hSig_reg,
    hSig_col1, hSig_col2, hSig_bdry⟩

  let C₁_unit : Set (ℝ × ℝ) := {z ∈ V₁ | z ∈ ψ₁ ⁻¹' rbgClosedDisk2 1}
  let C₂_unit : Set (ℝ × ℝ) := {z ∈ V₂ | z ∈ ψ₂ ⁻¹' rbgClosedDisk2 1}
  let D_ext : Set (ℝ × ℝ) := openDisk2 ((3 / 4 + 7 / 8) / 2)
  let U_pants : Set (ℝ × ℝ) := D_ext \ (C₁_unit ∪ C₂_unit)
  let S_dom : Set ((ℝ × ℝ) × ℝ) := Set.prod U_pants (Set.Ioo (-1 / 2 : ℝ) (1 / 2))

  
  let δ_r : ℝ := (3 / 4 - r_col) / 8
  have hδ_pos : 0 < δ_r := by dsimp only [δ_r]; linarith [hr_col.2]
  let η : ℝ := (1 / 2) * min (1 / 512) (c₀ * δ_r / 16)
  have h_cδ_pos : 0 < c₀ * δ_r / 16 := by nlinarith [hc₀.1, hδ_pos]
  have hη_pos : 0 < η := by
    dsimp only [η]
    have : 0 < min (1 / 512 : ℝ) (c₀ * δ_r / 16) := lt_min (by norm_num) h_cδ_pos
    linarith
  have hη_le1024 : η ≤ 1 / 1024 := by
    dsimp only [η]
    have : min (1 / 512 : ℝ) (c₀ * δ_r / 16) ≤ 1 / 512 := min_le_left _ _
    linarith
  have hη_lt512 : η < 1 / 512 := by linarith
  have hη_lt8 : η < 1 / 8 := by linarith
  have hη_ne : η ≠ 0 := ne_of_gt hη_pos
  have hη_le_B : η ≤ c₀ * ((3 / 4 - r_col) / 8) / 32 := by
    change η ≤ c₀ * δ_r / 32
    dsimp only [η]
    have : min (1 / 512 : ℝ) (c₀ * δ_r / 16) ≤ c₀ * δ_r / 16 := min_le_right _ _
    linarith
  have hε_sq : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num

  
  obtain ⟨hHalf_open, hLobeInv⟩ := rbg_half4_open_and_lobe_chart_inv
  obtain ⟨g₁, hg₁_sm, hg₁_bij, hg₁_left, hg₁_right, hg₁_reg, hC₁_mid_closed⟩ :=
    hLobeInv V₁ ψ₁ hV₁_open hψ₁_sm hψ₁_bij hψ₁_reg
  obtain ⟨g₂, hg₂_sm, hg₂_bij, hg₂_left, hg₂_right, hg₂_reg, hC₂_mid_closed⟩ :=
    hLobeInv V₂ ψ₂ hV₂_open hψ₂_sm hψ₂_bij hψ₂_reg
  obtain ⟨Ψ_elbA, hElbA_sm, hElbA_inj, hElbA_reg, hElbA_maps, hElbA_in, hElbA_out⟩ :=
    rbg_gluing_elbow_A_annulus_diffeo η ⟨hη_pos, hη_lt512⟩
  obtain ⟨Ψ_elbB, hElbB_sm, hElbB_inj, hElbB_reg, hElbB_maps, hElbB_quot, hElbB_in, hElbB_out⟩ :=
    rbg_gluing_elbow_B_annulus_diffeo r_col c₀ η hr_col hc₀ hη_pos hη_lt512 hη_le_B

  let C₁_mid : Set (ℝ × ℝ) := {z ∈ V₁ | ψ₁ z ∈ rbgClosedDisk2 (3 / 2)}
  let C₂_mid : Set (ℝ × ℝ) := {z ∈ V₂ | ψ₂ z ∈ rbgClosedDisk2 (3 / 2)}
  let domA : Set ((ℝ × ℝ) × ℝ) :=
    Set.prod {u : ℝ × ℝ | 1 < u.1 ^ 2 + u.2 ^ 2 ∧ u.1 ^ 2 + u.2 ^ 2 < (7 / 4 : ℝ) ^ 2}
      (Set.Ioo (-1 / 2 : ℝ) (1 / 2))
  let domB : Set ((ℝ × ℝ) × ℝ) :=
    Set.prod {z : ℝ × ℝ | r_col ^ 2 < z.1 ^ 2 + z.2 ^ 2 ∧ z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2}
      (Set.Ioo (-1 / 2 : ℝ) (1 / 2))

  
  have isOpen_openDisk2 : ∀ R : ℝ, IsOpen (openDisk2 R) := fun _ =>
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have isClosed_rbgClosedDisk2 : ∀ R : ℝ, IsClosed (rbgClosedDisk2 R) := fun _ =>
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hHdl_open : IsOpen handle2 := (isOpen_openDisk2 2).prod (isOpen_openDisk2 (1 / 2))
  have hUpants_open : IsOpen U_pants :=
    (isOpen_openDisk2 ((3 / 4 + 7 / 8) / 2)).sdiff (hC₁_closed.union hC₂_closed)
  have hSdom_open : IsOpen S_dom := hUpants_open.prod isOpen_Ioo
  have hDomA_open : IsOpen domA :=
    ((isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)).prod
      isOpen_Ioo
  have hDomB_open : IsOpen domB :=
    ((isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)).prod
      isOpen_Ioo

  have mem_openDisk2_half : ∀ w : ℝ × ℝ, w ∈ openDisk2 (1 / 2) →
      w.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ w.2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    intro w hw
    have hw' : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
    refine ⟨⟨by nlinarith [sq_nonneg (w.1 + 1 / 2), sq_nonneg w.2],
             by nlinarith [sq_nonneg (w.1 - 1 / 2), sq_nonneg w.2]⟩,
            ⟨by nlinarith [sq_nonneg w.1, sq_nonneg (w.2 + 1 / 2)],
             by nlinarith [sq_nonneg w.1, sq_nonneg (w.2 - 1 / 2)]⟩⟩

  have scale_eta_half : ∀ t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      η * t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
    intro t ⟨ht1, ht2⟩
    exact ⟨by nlinarith [hη_pos, hη_le1024],
           by nlinarith [hη_pos, hη_le1024]⟩

  have scale_eta_1024 : ∀ t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      -(1 / 1024 : ℝ) < η * t ∧ η * t < 1 / 1024 := by
    intro t ⟨ht1, ht2⟩
    exact ⟨by nlinarith [hη_pos, hη_le1024],
           by nlinarith [hη_pos, hη_le1024]⟩

  have open_sub_closed_rcol : openDisk2 r_col ⊆ rbgClosedDisk2 r_col := by
    intro z hz
    have hz' : z.1 ^ 2 + z.2 ^ 2 < r_col ^ 2 := hz
    exact le_of_lt hz'

  have annulus_polar_65 : ∀ u : ℝ × ℝ,
      1 < u.1 ^ 2 + u.2 ^ 2 → u.1 ^ 2 + u.2 ^ 2 < (6 / 5 : ℝ) ^ 2 →
        ∃ α : ℝ, ∃ r₁ ∈ Set.Ioo (1 : ℝ) (6 / 5), u = (r₁ * Real.cos α, r₁ * Real.sin α) := by
    intro u hu_lo hu_hi
    let c : ℂ := ⟨u.1, u.2⟩
    have hc_sq : ‖c‖ ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]; ring
    have hc_nn : 0 ≤ ‖c‖ := norm_nonneg c
    refine ⟨c.arg, ‖c‖, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    ext
    · exact (Complex.norm_mul_cos_arg c).symm
    · exact (Complex.norm_mul_sin_arg c).symm

  have hOpen_rcol_sub_Dext : openDisk2 r_col ⊆ D_ext := by
    intro z hz
    have hz' : z.1 ^ 2 + z.2 ^ 2 < r_col ^ 2 := hz
    show z.1 ^ 2 + z.2 ^ 2 < ((3 / 4 + 7 / 8) / 2 : ℝ) ^ 2
    nlinarith [hr_col.1, hr_col.2]

  
  let Ω_rib : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
    Set.prod (Set.prod U_pants (Set.Ioo (-7 : ℝ) 0)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2))
  let T_η : ((ℝ × ℝ) × ℝ) × ℝ → ((ℝ × ℝ) × ℝ) × ℝ :=
    fun q => ((q.1.1, η * q.2), q.1.2)
  let T_η_inv : ((ℝ × ℝ) × ℝ) × ℝ → ((ℝ × ℝ) × ℝ) × ℝ :=
    fun r => ((r.1.1, r.2), η⁻¹ * r.1.2)
  let tilde_Sig : ((ℝ × ℝ) × ℝ) × ℝ → R3 × ℝ :=
    fun r => (Sigma_disk r.1, r.2)
  let Φ_rib : ((ℝ × ℝ) × ℝ) × ℝ → R3 × ℝ :=
    fun q => f₀ (tilde_Sig (T_η q))

  have hTη_sm : ContDiff ℝ (⊤ : ℕ∞) T_η :=
    ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_fst)
  have hTη_inv_sm : ContDiff ℝ (⊤ : ℕ∞) T_η_inv :=
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
      (contDiff_const.mul (contDiff_snd.comp contDiff_fst))
  have hTη_reg : ∀ q, ContDiffAt ℝ (⊤ : ℕ∞) T_η q ∧
      DifferentiableAt ℝ T_η q ∧ Function.Bijective (fderiv ℝ T_η q) :=
    diffeo_diff_bij hTη_sm hTη_inv_sm
      (fun q : ((ℝ × ℝ) × ℝ) × ℝ => by ext <;> simp [T_η, T_η_inv, hη_ne])
      (fun r : ((ℝ × ℝ) × ℝ) × ℝ => by ext <;> simp [T_η, T_η_inv, hη_ne])

  have hΦ_rib_props :
      (∀ q ∈ Ω_rib,
        Sigma_disk (q.1.1, η * q.2) ∈ rbgBandCore3 τ₁ τ₂ β_box ∧
        (Sigma_disk (q.1.1, η * q.2), q.1.2) ∈ rbgHalf4 ∧
        ContDiffAt ℝ (⊤ : ℕ∞) Φ_rib q ∧
        DifferentiableAt ℝ Φ_rib q ∧
        Function.Bijective (fderiv ℝ Φ_rib q)) ∧
      Set.InjOn Φ_rib Ω_rib := by
    refine ⟨?_, ?_⟩
    · intro q ⟨⟨hz_p, hs_p⟩, hw₂_p⟩
      have h_in_S : (q.1.1, η * q.2) ∈ S_dom := ⟨hz_p, scale_eta_half q.2 hw₂_p⟩
      have hS_reg := hSig_reg (q.1.1, η * q.2) h_in_S
      have h_half : (Sigma_disk (q.1.1, η * q.2), q.1.2) ∈ rbgHalf4 :=
        hCore_half4 _ hS_reg.2.2 q.1.2 hs_p
      have hSig_at : ContDiffAt ℝ (⊤ : ℕ∞) Sigma_disk (q.1.1, η * q.2) :=
        hSig_sm.contDiffAt (hSdom_open.mem_nhds h_in_S)
      have htilde_at : ContDiffAt ℝ (⊤ : ℕ∞) tilde_Sig (T_η q) :=
        (hSig_at.comp (T_η q) contDiffAt_fst).prodMk contDiffAt_snd
      have hf₀_at : ContDiffAt ℝ (⊤ : ℕ∞) f₀ (tilde_Sig (T_η q)) :=
        hf₀_reg.1.contDiffAt (hHalf_open.mem_nhds h_half)
      have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ_rib q :=
        hf₀_at.comp q (htilde_at.comp q (hTη_reg q).1)
      have htilde_db : DifferentiableAt ℝ tilde_Sig (T_η q) ∧
          Function.Bijective (fderiv ℝ tilde_Sig (T_η q)) :=
        prod_map_diff_bij (T_η q) ⟨hS_reg.1, hS_reg.2.1⟩ (id_diff_bij (T_η q).2)
      have hΦ_db := comp_diff_bij f₀
        (comp_diff_bij tilde_Sig (hTη_reg q).2 htilde_db)
        (hf₀_reg.2.2 (tilde_Sig (T_η q)) h_half)
      exact ⟨hS_reg.2.2, h_half, hΦ_at, hΦ_db.1, hΦ_db.2⟩
    · intro q₁ hq₁ q₂ hq₂ hEq
      have h_in_S₁ : (q₁.1.1, η * q₁.2) ∈ S_dom := ⟨hq₁.1.1, scale_eta_half q₁.2 hq₁.2⟩
      have h_in_S₂ : (q₂.1.1, η * q₂.2) ∈ S_dom := ⟨hq₂.1.1, scale_eta_half q₂.2 hq₂.2⟩
      have h_half₁ : (Sigma_disk (q₁.1.1, η * q₁.2), q₁.1.2) ∈ rbgHalf4 :=
        hCore_half4 _ (hSig_reg _ h_in_S₁).2.2 q₁.1.2 hq₁.1.2
      have h_half₂ : (Sigma_disk (q₂.1.1, η * q₂.2), q₂.1.2) ∈ rbgHalf4 :=
        hCore_half4 _ (hSig_reg _ h_in_S₂).2.2 q₂.1.2 hq₂.1.2
      have h_pair := hf₀_reg.2.1 h_half₁ h_half₂ hEq
      have h_sig_eq : Sigma_disk (q₁.1.1, η * q₁.2) = Sigma_disk (q₂.1.1, η * q₂.2) :=
        (Prod.mk.inj h_pair).1
      have hs_eq : q₁.1.2 = q₂.1.2 := (Prod.mk.inj h_pair).2
      have h_zw_eq := hSig_inj h_in_S₁ h_in_S₂ h_sig_eq
      have hz_eq : q₁.1.1 = q₂.1.1 := (Prod.mk.inj h_zw_eq).1
      have hw_mul : η * q₁.2 = η * q₂.2 := (Prod.mk.inj h_zw_eq).2
      have hw_eq : q₁.2 = q₂.2 := mul_left_cancel₀ hη_ne hw_mul
      exact Prod.ext (Prod.ext hz_eq hs_eq) hw_eq

  
  let A_assoc : (ℝ × ℝ) × (ℝ × ℝ) → ((ℝ × ℝ) × ℝ) × ℝ := fun p => ((p.1, p.2.1), p.2.2)
  let A_assoc_inv : ((ℝ × ℝ) × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun r => (r.1.1, (r.1.2, r.2))
  have hAssoc_sm : ContDiff ℝ (⊤ : ℕ∞) A_assoc :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  have hAssoc_inv_sm : ContDiff ℝ (⊤ : ℕ∞) A_assoc_inv :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hAssoc_reg : ∀ p, ContDiffAt ℝ (⊤ : ℕ∞) A_assoc p ∧
      DifferentiableAt ℝ A_assoc p ∧ Function.Bijective (fderiv ℝ A_assoc p) :=
    diffeo_diff_bij hAssoc_sm hAssoc_inv_sm (fun _ => rfl) (fun _ => rfl)

  
  let U_cap1 : Set (ℝ × ℝ) := {z ∈ V₁ | ψ₁ z ∈ openDisk2 (6 / 5)}
  let U_cap2 : Set (ℝ × ℝ) := {z ∈ V₂ | ψ₂ z ∈ openDisk2 (6 / 5)}
  let U_elb1 : Set (ℝ × ℝ) := V₁ \ C₁_unit
  let U_elb2 : Set (ℝ × ℝ) := V₂ \ C₂_unit
  let U_mid : Set (ℝ × ℝ) := openDisk2 (r_col + 2 * δ_r) \ (C₁_mid ∪ C₂_mid)
  let U_out : Set (ℝ × ℝ) := openDisk2 2 \ rbgClosedDisk2 r_col

  have hU_cap1_open : IsOpen U_cap1 :=
    hψ₁_sm.continuousOn.isOpen_inter_preimage hV₁_open (isOpen_openDisk2 (6 / 5))
  have hU_cap2_open : IsOpen U_cap2 :=
    hψ₂_sm.continuousOn.isOpen_inter_preimage hV₂_open (isOpen_openDisk2 (6 / 5))
  have hU_elb1_open : IsOpen U_elb1 := hV₁_open.sdiff hC₁_closed
  have hU_elb2_open : IsOpen U_elb2 := hV₂_open.sdiff hC₂_closed
  have hU_mid_open : IsOpen U_mid :=
    (isOpen_openDisk2 (r_col + 2 * δ_r)).sdiff (hC₁_mid_closed.union hC₂_mid_closed)
  have hU_out_open : IsOpen U_out :=
    (isOpen_openDisk2 2).sdiff (isClosed_rbgClosedDisk2 r_col)

  
  let Aff_cap : ℝ → ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun sgn c_w s_w q =>
      ((q.1.1, sgn * q.1.2), (c_w + s_w * η * q.2.1, s_w * sgn * η * q.2.2))
  let H_lobe : (ℝ × ℝ → ℝ × ℝ) → (ℝ × ℝ → ℝ × ℝ) → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    fun ψ g q => (g (Ψ_elbA (ψ q.1, q.2)).1, (Ψ_elbA (ψ q.1, q.2)).2)
  let Aff_mid : (ℝ × ℝ) × (ℝ × ℝ) → ((ℝ × ℝ) × ℝ) × ℝ :=
    fun p => ((p.1, -1 / 2 + η * p.2.1), p.2.2)

  let F_cap1 : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ :=
    fun p => f₁ (Aff_cap 1 (-3 / 16) (1 / 2) (ψ₁ p.1, p.2))
  let F_cap2 : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ :=
    fun p => f₂ (Aff_cap ε (29 / 128) (1 / 16) (ψ₂ p.1, p.2))
  let F_elb1 : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ :=
    fun p => Φ_rib ((fun r : ((ℝ × ℝ) × ℝ) × ℝ => (H_lobe ψ₁ g₁ r.1, r.2)) (A_assoc p))
  let F_elb2 : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ :=
    fun p => Φ_rib ((fun r : ((ℝ × ℝ) × ℝ) × ℝ => (H_lobe ψ₂ g₂ r.1, r.2)) (A_assoc p))
  let F_mid : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ :=
    fun p => Φ_rib (Aff_mid p)
  let F_out : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ :=
    fun p => Φ_rib ((fun r : ((ℝ × ℝ) × ℝ) × ℝ => (Ψ_elbB r.1, r.2)) (A_assoc p))

  
  have cap_chart_props :
      ∀ (V : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ × ℝ) (f_hdl : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ)
        (sgn c_w s_w : ℝ),
        IsOpen V →
        ContDiffOn ℝ (⊤ : ℕ∞) ψ V →
        Set.InjOn ψ V →
        (∀ z ∈ V, DifferentiableAt ℝ ψ z ∧ Function.Bijective (fderiv ℝ ψ z)) →
        (ContDiffOn ℝ (⊤ : ℕ∞) f_hdl handle2 ∧
          Set.InjOn f_hdl handle2 ∧
          ∀ p ∈ handle2, DifferentiableAt ℝ f_hdl p ∧ Function.Bijective (fderiv ℝ f_hdl p)) →
        sgn ^ 2 = 1 →
        0 < s_w →
        |c_w| + s_w * (1 / 1024) < 1 / 4 →
        s_w * (1 / 1024) < 1 / 4 →
        let U_c := {z ∈ V | ψ z ∈ openDisk2 (6 / 5)}
        let F_c : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ :=
          fun p => f_hdl (Aff_cap sgn c_w s_w (ψ p.1, p.2))
        (∀ p ∈ Set.prod U_c (openDisk2 (1 / 2)),
          Aff_cap sgn c_w s_w (ψ p.1, p.2) ∈ handle2 ∧
          ContDiffAt ℝ (⊤ : ℕ∞) F_c p ∧
          DifferentiableAt ℝ F_c p ∧
          Function.Bijective (fderiv ℝ F_c p)) ∧
        Set.InjOn F_c (Set.prod U_c (openDisk2 (1 / 2))) := by
    intro V ψ f_hdl sgn c_w s_w hV_op hψ_s hψ_i hψ_r hf_h hsgn_sq hs_pos hcw_bd hsw_bd U_c F_c
    have hs_ne : s_w ≠ 0 := ne_of_gt hs_pos
    have hsη_ne : s_w * η ≠ 0 := mul_ne_zero hs_ne hη_ne
    have hsgn_ne : sgn ≠ 0 := by intro h0; rw [h0] at hsgn_sq; norm_num at hsgn_sq
    let Aff_inv : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun r =>
      ((r.1.1, sgn * r.1.2), ((s_w * η)⁻¹ * (r.2.1 - c_w), (s_w * η)⁻¹ * (sgn * r.2.2)))
    have hAff_sm : ContDiff ℝ (⊤ : ℕ∞) (Aff_cap sgn c_w s_w) :=
      ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_const.mul (contDiff_snd.comp contDiff_fst))).prodMk
      ((contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))
    have hAff_inv_sm : ContDiff ℝ (⊤ : ℕ∞) Aff_inv :=
      ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_const.mul (contDiff_snd.comp contDiff_fst))).prodMk
      ((contDiff_const.mul ((contDiff_fst.comp contDiff_snd).sub contDiff_const)).prodMk
        (contDiff_const.mul (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))
    have hAff_L : ∀ q, Aff_inv (Aff_cap sgn c_w s_w q) = q := by
      intro q
      ext
      · rfl
      · dsimp only [Aff_inv, Aff_cap]
        calc sgn * (sgn * q.1.2) = sgn ^ 2 * q.1.2 := by ring
          _ = q.1.2 := by rw [hsgn_sq, one_mul]
      · dsimp only [Aff_inv, Aff_cap]
        have : c_w + s_w * η * q.2.1 - c_w = (s_w * η) * q.2.1 := by ring
        rw [this, inv_mul_cancel_left₀ hsη_ne]
      · dsimp only [Aff_inv, Aff_cap]
        have : sgn * (s_w * sgn * η * q.2.2) = (s_w * η) * (sgn ^ 2 * q.2.2) := by ring
        rw [this, hsgn_sq, one_mul, inv_mul_cancel_left₀ hsη_ne]
    have hAff_R : ∀ r, Aff_cap sgn c_w s_w (Aff_inv r) = r := by
      intro r
      ext
      · rfl
      · dsimp only [Aff_inv, Aff_cap]
        calc sgn * (sgn * r.1.2) = sgn ^ 2 * r.1.2 := by ring
          _ = r.1.2 := by rw [hsgn_sq, one_mul]
      · dsimp only [Aff_inv, Aff_cap]
        rw [mul_inv_cancel_left₀ hsη_ne]; ring
      · dsimp only [Aff_inv, Aff_cap]
        have : s_w * sgn * η * ((s_w * η)⁻¹ * (sgn * r.2.2)) =
            sgn ^ 2 * ((s_w * η) * ((s_w * η)⁻¹ * r.2.2)) := by ring
        rw [this, hsgn_sq, one_mul, mul_inv_cancel_left₀ hsη_ne]
    have hAff_reg := diffeo_diff_bij hAff_sm hAff_inv_sm hAff_L hAff_R
    have h_in_hdl : ∀ p ∈ Set.prod U_c (openDisk2 (1 / 2)),
        Aff_cap sgn c_w s_w (ψ p.1, p.2) ∈ handle2 := by
      intro p ⟨⟨_, hψ65⟩, hw⟩
      have hψ65' : (ψ p.1).1 ^ 2 + (ψ p.1).2 ^ 2 < (6 / 5 : ℝ) ^ 2 := hψ65
      obtain ⟨hw1, hw2⟩ := mem_openDisk2_half p.2 hw
      obtain ⟨hu1_lo, hu1_hi⟩ := scale_eta_1024 p.2.1 hw1
      obtain ⟨hu2_lo, hu2_hi⟩ := scale_eta_1024 p.2.2 hw2
      refine ⟨?_, ?_⟩
      · show (ψ p.1).1 ^ 2 + (sgn * (ψ p.1).2) ^ 2 < 2 ^ 2
        have : (ψ p.1).1 ^ 2 + (sgn * (ψ p.1).2) ^ 2 = (ψ p.1).1 ^ 2 + (ψ p.1).2 ^ 2 := by
          calc (ψ p.1).1 ^ 2 + (sgn * (ψ p.1).2) ^ 2 =
              (ψ p.1).1 ^ 2 + sgn ^ 2 * (ψ p.1).2 ^ 2 := by ring
            _ = (ψ p.1).1 ^ 2 + (ψ p.1).2 ^ 2 := by rw [hsgn_sq, one_mul]
        linarith
      · show (c_w + s_w * η * p.2.1) ^ 2 + (s_w * sgn * η * p.2.2) ^ 2 < (1 / 2 : ℝ) ^ 2
        have h_abs_c : -|c_w| ≤ c_w ∧ c_w ≤ |c_w| := ⟨neg_abs_le c_w, le_abs_self c_w⟩
        have h_su1_lo : -(s_w * (1 / 1024)) < s_w * (η * p.2.1) := by nlinarith [hs_pos, hu1_lo]
        have h_su1_hi : s_w * (η * p.2.1) < s_w * (1 / 1024) := by nlinarith [hs_pos, hu1_hi]
        have h1_lo : -(1 / 4 : ℝ) < c_w + s_w * η * p.2.1 := by
          linarith [h_abs_c.1, hcw_bd, h_su1_lo, mul_assoc s_w η p.2.1]
        have h1_hi : c_w + s_w * η * p.2.1 < 1 / 4 := by
          linarith [h_abs_c.2, hcw_bd, h_su1_hi, mul_assoc s_w η p.2.1]
        have h1_sq : (c_w + s_w * η * p.2.1) ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [h1_lo, h1_hi]
        have h2_eq : (s_w * sgn * η * p.2.2) ^ 2 = (s_w * (η * p.2.2)) ^ 2 := by
          calc (s_w * sgn * η * p.2.2) ^ 2 = sgn ^ 2 * (s_w * (η * p.2.2)) ^ 2 := by ring
            _ = (s_w * (η * p.2.2)) ^ 2 := by rw [hsgn_sq, one_mul]
        have h2_lo : -(1 / 4 : ℝ) < s_w * (η * p.2.2) := by nlinarith [hs_pos, hu2_lo, hsw_bd]
        have h2_hi : s_w * (η * p.2.2) < 1 / 4 := by nlinarith [hs_pos, hu2_hi, hsw_bd]
        have h2_sq : (s_w * (η * p.2.2)) ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [h2_lo, h2_hi]
        linarith [h2_eq, h1_sq, h2_sq]
    refine ⟨?_, ?_⟩
    · intro p hp
      have hm := h_in_hdl p hp
      have hψ_at : ContDiffAt ℝ (⊤ : ℕ∞) ψ p.1 := hψ_s.contDiffAt (hV_op.mem_nhds hp.1.1)
      have hprod_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (ψ q.1, q.2)) p :=
        (hψ_at.comp p contDiffAt_fst).prodMk contDiffAt_snd
      have hf_at : ContDiffAt ℝ (⊤ : ℕ∞) f_hdl (Aff_cap sgn c_w s_w (ψ p.1, p.2)) :=
        hf_h.1.contDiffAt (hHdl_open.mem_nhds hm)
      have hFc_at : ContDiffAt ℝ (⊤ : ℕ∞) F_c p :=
        hf_at.comp p ((hAff_reg (ψ p.1, p.2)).1.comp p hprod_at)
      have hprod_db := prod_map_diff_bij p (hψ_r p.1 hp.1.1) (id_diff_bij p.2)
      have hFc_db := comp_diff_bij f_hdl
        (comp_diff_bij (Aff_cap sgn c_w s_w) hprod_db (hAff_reg (ψ p.1, p.2)).2)
        (hf_h.2.2 _ hm)
      exact ⟨hm, hFc_at, hFc_db.1, hFc_db.2⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hm₁ := h_in_hdl p₁ hp₁
      have hm₂ := h_in_hdl p₂ hp₂
      have h_aff_eq := hf_h.2.1 hm₁ hm₂ hEq
      have h_pair : (ψ p₁.1, p₁.2) = (ψ p₂.1, p₂.2) := by
        calc (ψ p₁.1, p₁.2) = Aff_inv (Aff_cap sgn c_w s_w (ψ p₁.1, p₁.2)) := (hAff_L _).symm
          _ = Aff_inv (Aff_cap sgn c_w s_w (ψ p₂.1, p₂.2)) := congrArg Aff_inv h_aff_eq
          _ = (ψ p₂.1, p₂.2) := hAff_L _
      exact Prod.ext (hψ_i hp₁.1.1 hp₂.1.1 (Prod.mk.inj h_pair).1)
        (Prod.mk.inj h_pair).2

  have hCap1_props := cap_chart_props V₁ ψ₁ f₁ 1 (-3 / 16) (1 / 2)
    hV₁_open hψ₁_sm hψ₁_bij.injOn hψ₁_reg hf₁_reg (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hCap2_props := cap_chart_props V₂ ψ₂ f₂ ε (29 / 128) (1 / 16)
    hV₂_open hψ₂_sm hψ₂_bij.injOn hψ₂_reg hf₂_reg hε_sq (by norm_num)
    (by norm_num) (by norm_num)

  
  have lobe_elbow_props :
      ∀ (V : Set (ℝ × ℝ)) (ψ g : ℝ × ℝ → ℝ × ℝ),
        IsOpen V →
        V ⊆ openDisk2 r_col →
        (∀ z ∈ V, z ∉ C₁_unit ∪ C₂_unit ∨ z ∈ {z' ∈ V | z' ∈ ψ ⁻¹' rbgClosedDisk2 1}) →
        ContDiffOn ℝ (⊤ : ℕ∞) ψ V →
        Set.BijOn ψ V (openDisk2 (7 / 4)) →
        (∀ z ∈ V, DifferentiableAt ℝ ψ z ∧ Function.Bijective (fderiv ℝ ψ z)) →
        ContDiffOn ℝ (⊤ : ℕ∞) g (openDisk2 (7 / 4)) →
        Set.BijOn g (openDisk2 (7 / 4)) V →
        (∀ u ∈ openDisk2 (7 / 4), ψ (g u) = u) →
        (∀ u ∈ openDisk2 (7 / 4), DifferentiableAt ℝ g u ∧ Function.Bijective (fderiv ℝ g u)) →
        let C_u := {z ∈ V | z ∈ ψ ⁻¹' rbgClosedDisk2 1}
        let U_e := V \ C_u
        ∀ q ∈ Set.prod U_e (Set.Ioo (-1 / 2 : ℝ) (1 / 2)),
          (ψ q.1, q.2) ∈ domA ∧
          (H_lobe ψ g q).1 ∈ U_e ∧
          (H_lobe ψ g q).1 ∈ U_pants ∧
          (H_lobe ψ g q).2 ∈ Set.Ioo (-1 : ℝ) 0 ∧
          ContDiffAt ℝ (⊤ : ℕ∞) (H_lobe ψ g) q ∧
          DifferentiableAt ℝ (H_lobe ψ g) q ∧
          Function.Bijective (fderiv ℝ (H_lobe ψ g) q) := by
    intro V ψ g hV_op hV_sub hV_sep hψ_s hψ_b hψ_r hg_s hg_b hg_r_inv hg_r C_u U_e q ⟨⟨hzV, hzNotC⟩, hw₁⟩
    have hψ_hi : (ψ q.1).1 ^ 2 + (ψ q.1).2 ^ 2 < (7 / 4 : ℝ) ^ 2 := hψ_b.mapsTo hzV
    have hψ_lo : 1 < (ψ q.1).1 ^ 2 + (ψ q.1).2 ^ 2 := by
      by_contra h_le
      rw [not_lt] at h_le
      exact hzNotC ⟨hzV, show (ψ q.1).1 ^ 2 + (ψ q.1).2 ^ 2 ≤ 1 ^ 2 by linarith⟩
    have h_domA : (ψ q.1, q.2) ∈ domA := ⟨⟨hψ_lo, hψ_hi⟩, hw₁⟩
    obtain ⟨hu'_lo, hu'_hi, hs'_mem⟩ := hElbA_maps (ψ q.1, q.2) h_domA
    have hu'_disk : (Ψ_elbA (ψ q.1, q.2)).1 ∈ openDisk2 (7 / 4) := hu'_hi
    have hze_V : g (Ψ_elbA (ψ q.1, q.2)).1 ∈ V := hg_b.mapsTo hu'_disk
    have hze_ψ : ψ (g (Ψ_elbA (ψ q.1, q.2)).1) = (Ψ_elbA (ψ q.1, q.2)).1 := hg_r_inv _ hu'_disk
    have hze_notC : g (Ψ_elbA (ψ q.1, q.2)).1 ∉ C_u := by
      rintro ⟨_, h_cl⟩
      have h_le : (ψ (g (Ψ_elbA (ψ q.1, q.2)).1)).1 ^ 2 +
          (ψ (g (Ψ_elbA (ψ q.1, q.2)).1)).2 ^ 2 ≤ 1 ^ 2 := h_cl
      rw [hze_ψ] at h_le
      linarith
    have hze_Ue : (H_lobe ψ g q).1 ∈ U_e := ⟨hze_V, hze_notC⟩
    have hze_pants : (H_lobe ψ g q).1 ∈ U_pants := by
      refine ⟨hOpen_rcol_sub_Dext (hV_sub hze_V), ?_⟩
      rcases hV_sep _ hze_V with h_not12 | h_inC
      · exact h_not12
      · exact False.elim (hze_notC h_inC)
    have hψ_at : ContDiffAt ℝ (⊤ : ℕ∞) ψ q.1 := hψ_s.contDiffAt (hV_op.mem_nhds hzV)
    have h1_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ => (ψ x.1, x.2)) q :=
      (hψ_at.comp q contDiffAt_fst).prodMk contDiffAt_snd
    have hA_at : ContDiffAt ℝ (⊤ : ℕ∞) Ψ_elbA (ψ q.1, q.2) :=
      hElbA_sm.contDiffAt (hDomA_open.mem_nhds h_domA)
    have hg_at : ContDiffAt ℝ (⊤ : ℕ∞) g (Ψ_elbA (ψ q.1, q.2)).1 :=
      hg_s.contDiffAt ((isOpen_openDisk2 (7 / 4)).mem_nhds hu'_disk)
    have h3_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × ℝ => (g u.1, u.2))
        (Ψ_elbA (ψ q.1, q.2)) :=
      (hg_at.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    have hH_at : ContDiffAt ℝ (⊤ : ℕ∞) (H_lobe ψ g) q :=
      h3_at.comp q (hA_at.comp q h1_at)
    have h1_db := prod_map_diff_bij q (hψ_r q.1 hzV) (id_diff_bij q.2)
    have h3_db := prod_map_diff_bij (Ψ_elbA (ψ q.1, q.2)) (hg_r _ hu'_disk)
      (id_diff_bij (Ψ_elbA (ψ q.1, q.2)).2)
    have hH_db := comp_diff_bij (fun u : (ℝ × ℝ) × ℝ => (g u.1, u.2))
      (comp_diff_bij Ψ_elbA h1_db (hElbA_reg (ψ q.1, q.2) h_domA)) h3_db
    exact ⟨h_domA, hze_Ue, hze_pants, hs'_mem, hH_at, hH_db.1, hH_db.2⟩

  have hV₁_sep : ∀ z ∈ V₁, z ∉ C₁_unit ∪ C₂_unit ∨ z ∈ C₁_unit := by
    intro z hz
    by_cases h1 : z ∈ C₁_unit
    · exact Or.inr h1
    · refine Or.inl ?_
      rintro (hc1 | hc2)
      · exact h1 hc1
      · exact Set.disjoint_left.mp hV_disj hz hc2.1

  have hV₂_sep : ∀ z ∈ V₂, z ∉ C₁_unit ∪ C₂_unit ∨ z ∈ C₂_unit := by
    intro z hz
    by_cases h2 : z ∈ C₂_unit
    · exact Or.inr h2
    · refine Or.inl ?_
      rintro (hc1 | hc2)
      · exact Set.disjoint_left.mp hV_disj hc1.1 hz
      · exact h2 hc2

  have hElb1_lobe := lobe_elbow_props V₁ ψ₁ g₁
    hV₁_open hV₁_sub hV₁_sep hψ₁_sm hψ₁_bij hψ₁_reg hg₁_sm hg₁_bij hg₁_right hg₁_reg
  have hElb2_lobe := lobe_elbow_props V₂ ψ₂ g₂
    hV₂_open hV₂_sub hV₂_sep hψ₂_sm hψ₂_bij hψ₂_reg hg₂_sm hg₂_bij hg₂_right hg₂_reg

  
  have lift3d_chart_reg :
      ∀ (U : Set (ℝ × ℝ)) (H : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ),
        (∀ q ∈ Set.prod U (Set.Ioo (-1 / 2 : ℝ) (1 / 2)),
          (H q).1 ∈ U_pants ∧
          (H q).2 ∈ Set.Ioo (-7 : ℝ) 0 ∧
          ContDiffAt ℝ (⊤ : ℕ∞) H q ∧
          DifferentiableAt ℝ H q ∧
          Function.Bijective (fderiv ℝ H q)) →
        ∀ p ∈ Set.prod U (openDisk2 (1 / 2)),
          let F_H : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ :=
            fun x => Φ_rib ((fun r : ((ℝ × ℝ) × ℝ) × ℝ => (H r.1, r.2)) (A_assoc x))
          ContDiffAt ℝ (⊤ : ℕ∞) F_H p ∧
          DifferentiableAt ℝ F_H p ∧
          Function.Bijective (fderiv ℝ F_H p) := by
    intro U H hH p ⟨hzU, hw⟩
    obtain ⟨hw1, hw2⟩ := mem_openDisk2_half p.2 hw
    obtain ⟨hHp, hHs, hH_sm, hH_df, hH_bij⟩ := hH (p.1, p.2.1) ⟨hzU, hw1⟩
    have hΩ : ((H (p.1, p.2.1)), p.2.2) ∈ Ω_rib := ⟨⟨hHp, hHs⟩, hw2⟩
    have hΦ := hΦ_rib_props.1 _ hΩ
    have hmid_sm : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun r : ((ℝ × ℝ) × ℝ) × ℝ => (H r.1, r.2)) (A_assoc p) :=
      (hH_sm.comp (A_assoc p) contDiffAt_fst).prodMk contDiffAt_snd
    have hF_sm : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x => Φ_rib ((fun r : ((ℝ × ℝ) × ℝ) × ℝ => (H r.1, r.2)) (A_assoc x))) p :=
      ContDiffAt.comp (g := Φ_rib) p hΦ.2.2.1 (hmid_sm.comp p (hAssoc_reg p).1)
    have hmid_db := prod_map_diff_bij (A_assoc p) ⟨hH_df, hH_bij⟩ (id_diff_bij (A_assoc p).2)
    have hF_db := comp_diff_bij Φ_rib
      (comp_diff_bij (fun r : ((ℝ × ℝ) × ℝ) × ℝ => (H r.1, r.2)) (hAssoc_reg p).2 hmid_db)
      ⟨hΦ.2.2.2.1, hΦ.2.2.2.2⟩
    exact ⟨hF_sm, hF_db.1, hF_db.2⟩

  have hF_elb1_reg : ∀ p ∈ Set.prod U_elb1 (openDisk2 (1 / 2)),
      ContDiffAt ℝ (⊤ : ℕ∞) F_elb1 p ∧
      DifferentiableAt ℝ F_elb1 p ∧ Function.Bijective (fderiv ℝ F_elb1 p) := by
    apply lift3d_chart_reg U_elb1 (H_lobe ψ₁ g₁)
    intro q hq
    obtain ⟨_, _, hpants, hs1, hsm, hdf, hbij⟩ := hElb1_lobe q hq
    exact ⟨hpants, ⟨by linarith [hs1.1], hs1.2⟩, hsm, hdf, hbij⟩

  have hF_elb2_reg : ∀ p ∈ Set.prod U_elb2 (openDisk2 (1 / 2)),
      ContDiffAt ℝ (⊤ : ℕ∞) F_elb2 p ∧
      DifferentiableAt ℝ F_elb2 p ∧ Function.Bijective (fderiv ℝ F_elb2 p) := by
    apply lift3d_chart_reg U_elb2 (H_lobe ψ₂ g₂)
    intro q hq
    obtain ⟨_, _, hpants, hs1, hsm, hdf, hbij⟩ := hElb2_lobe q hq
    exact ⟨hpants, ⟨by linarith [hs1.1], hs1.2⟩, hsm, hdf, hbij⟩

  have hU_mid_sub_pants : U_mid ⊆ U_pants := by
    intro z ⟨hz_disk, hz_not_mid⟩
    have hz_sq : z.1 ^ 2 + z.2 ^ 2 < (r_col + 2 * δ_r) ^ 2 := hz_disk
    have h_rad_lt : r_col + 2 * δ_r < (3 / 4 + 7 / 8) / 2 := by
      dsimp only [δ_r]; linarith [hr_col.2]
    have h_rad_pos : 0 < r_col + 2 * δ_r := by linarith [hr_col.1, hδ_pos]
    refine ⟨show z.1 ^ 2 + z.2 ^ 2 < ((3 / 4 + 7 / 8) / 2 : ℝ) ^ 2 by nlinarith, ?_⟩
    rintro (⟨hz1, hcl1⟩ | ⟨hz2, hcl2⟩)
    · have h1 : (ψ₁ z).1 ^ 2 + (ψ₁ z).2 ^ 2 ≤ 1 ^ 2 := hcl1
      exact hz_not_mid (Or.inl ⟨hz1, show (ψ₁ z).1 ^ 2 + (ψ₁ z).2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 by linarith⟩)
    · have h2 : (ψ₂ z).1 ^ 2 + (ψ₂ z).2 ^ 2 ≤ 1 ^ 2 := hcl2
      exact hz_not_mid (Or.inr ⟨hz2, show (ψ₂ z).1 ^ 2 + (ψ₂ z).2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 by linarith⟩)

  have hF_mid_reg : ∀ p ∈ Set.prod U_mid (openDisk2 (1 / 2)),
      ContDiffAt ℝ (⊤ : ℕ∞) F_mid p ∧
      DifferentiableAt ℝ F_mid p ∧ Function.Bijective (fderiv ℝ F_mid p) := by
    let Aff_mid_inv : ((ℝ × ℝ) × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun r => (r.1.1, (η⁻¹ * (r.1.2 + 1 / 2), r.2))
    have hAm_sm : ContDiff ℝ (⊤ : ℕ∞) Aff_mid :=
      (contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd)))).prodMk
        (contDiff_snd.comp contDiff_snd)
    have hAm_inv_sm : ContDiff ℝ (⊤ : ℕ∞) Aff_mid_inv :=
      (contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_const.mul ((contDiff_snd.comp contDiff_fst).add contDiff_const)).prodMk contDiff_snd)
    have hAm_reg := diffeo_diff_bij hAm_sm hAm_inv_sm
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => by
        ext
        · rfl
        · rfl
        · dsimp only [Aff_mid, Aff_mid_inv]
          have : -1 / 2 + η * p.2.1 + 1 / 2 = η * p.2.1 := by ring
          rw [this, inv_mul_cancel_left₀ hη_ne]
        · rfl)
      (fun r : ((ℝ × ℝ) × ℝ) × ℝ => by
        ext
        · rfl
        · rfl
        · dsimp only [Aff_mid, Aff_mid_inv]
          rw [mul_inv_cancel_left₀ hη_ne]; ring
        · rfl)
    intro p ⟨hzU, hw⟩
    obtain ⟨hw1, hw2⟩ := mem_openDisk2_half p.2 hw
    obtain ⟨hu1_lo, hu1_hi⟩ := scale_eta_1024 p.2.1 hw1
    have hs_mid : -1 / 2 + η * p.2.1 ∈ Set.Ioo (-7 : ℝ) 0 := ⟨by linarith, by linarith⟩
    have hΩ : Aff_mid p ∈ Ω_rib := ⟨⟨hU_mid_sub_pants hzU, hs_mid⟩, hw2⟩
    have hΦ := hΦ_rib_props.1 _ hΩ
    have hdb := comp_diff_bij Φ_rib (hAm_reg p).2 ⟨hΦ.2.2.2.1, hΦ.2.2.2.2⟩
    exact ⟨ContDiffAt.comp (g := Φ_rib) p hΦ.2.2.1 (hAm_reg p).1, hdb.1, hdb.2⟩

  have hB_out_pants : ∀ z_e : ℝ × ℝ,
      r_col ^ 2 < z_e.1 ^ 2 + z_e.2 ^ 2 →
      z_e.1 ^ 2 + z_e.2 ^ 2 < ((3 / 4 + 7 / 8) / 2 : ℝ) ^ 2 →
      z_e ∈ U_pants := by
    intro z_e h_lo h_hi
    refine ⟨h_hi, ?_⟩
    rintro (hc1 | hc2)
    · have : z_e.1 ^ 2 + z_e.2 ^ 2 < r_col ^ 2 := hV₁_sub hc1.1
      linarith
    · have : z_e.1 ^ 2 + z_e.2 ^ 2 < r_col ^ 2 := hV₂_sub hc2.1
      linarith

  have hF_out_reg : ∀ p ∈ Set.prod U_out (openDisk2 (1 / 2)),
      ContDiffAt ℝ (⊤ : ℕ∞) F_out p ∧
      DifferentiableAt ℝ F_out p ∧ Function.Bijective (fderiv ℝ F_out p) := by
    apply lift3d_chart_reg U_out Ψ_elbB
    intro q ⟨⟨hz2, hz_not_cl⟩, hw1⟩
    have hz_lo : r_col ^ 2 < q.1.1 ^ 2 + q.1.2 ^ 2 := lt_of_not_ge hz_not_cl
    have h_domB : q ∈ domB := ⟨⟨hz_lo, hz2⟩, hw1⟩
    obtain ⟨hB_lo, hB_hi, hB_s⟩ := hElbB_maps q h_domB
    exact ⟨hB_out_pants _ hB_lo hB_hi, hB_s,
      hElbB_sm.contDiffAt (hDomB_open.mem_nhds h_domB),
      (hElbB_reg q h_domB).1, (hElbB_reg q h_domB).2⟩

  
  have ov_cap1_elb1 : ∀ p, p.1 ∈ U_cap1 → p.1 ∈ U_elb1 → p.2 ∈ openDisk2 (1 / 2) →
      F_cap1 p = F_elb1 p := by
    intro p ⟨hzV₁, hψ65⟩ ⟨_, hzNotC₁⟩ hw
    obtain ⟨hw1, hw2⟩ := mem_openDisk2_half p.2 hw
    have h_lo : 1 < (ψ₁ p.1).1 ^ 2 + (ψ₁ p.1).2 ^ 2 := by
      by_contra h_le; rw [not_lt] at h_le
      exact hzNotC₁ ⟨hzV₁, show (ψ₁ p.1).1 ^ 2 + (ψ₁ p.1).2 ^ 2 ≤ 1 ^ 2 by linarith⟩
    obtain ⟨α, r₁, hr₁, hψ_eq⟩ := annulus_polar_65 (ψ₁ p.1) h_lo hψ65
    obtain ⟨hr_eff, hA_eq⟩ := hElbA_in r₁ hr₁ α p.2.1 hw1
    let r_eff := 6 / 5 + 4 * η * p.2.1
    change r_eff ∈ Set.Ioo (1 : ℝ) (7 / 4) at hr_eff
    let u_eff : ℝ × ℝ := (r_eff * Real.cos α, r_eff * Real.sin α)
    have hu_eff_disk : u_eff ∈ openDisk2 (7 / 4) := by
      show (r_eff * Real.cos α) ^ 2 + (r_eff * Real.sin α) ^ 2 < (7 / 4 : ℝ) ^ 2
      have hsc : (r_eff * Real.cos α) ^ 2 + (r_eff * Real.sin α) ^ 2 = r_eff ^ 2 := by
        calc (r_eff * Real.cos α) ^ 2 + (r_eff * Real.sin α) ^ 2 =
            r_eff ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
          _ = r_eff ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsc]
      nlinarith [hr_eff.1, hr_eff.2]
    have hze_V₁ : g₁ u_eff ∈ V₁ := hg₁_bij.mapsTo hu_eff_disk
    have hze_ψ₁ : ψ₁ (g₁ u_eff) = u_eff := hg₁_right u_eff hu_eff_disk
    have hzn_mem : η * p.2.2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := scale_eta_half p.2.2 hw2
    have hSig_eq := hSig_col1 (g₁ u_eff) hze_V₁ r_eff hr_eff α hze_ψ₁ (η * p.2.2) hzn_mem
    let w_f₁ : ℝ × ℝ := (-3 / 16 + (1 / 2) * η * p.2.1, (1 / 2) * η * p.2.2)
    obtain ⟨hu1_lo, hu1_hi⟩ := scale_eta_1024 p.2.1 hw1
    obtain ⟨hu2_lo, hu2_hi⟩ := scale_eta_1024 p.2.2 hw2
    have hw_f₁_mem : w_f₁ ∈ openDisk2 (1 / 2) := by
      show (-3 / 16 + (1 / 2) * η * p.2.1) ^ 2 + ((1 / 2) * η * p.2.2) ^ 2 < (1 / 2 : ℝ) ^ 2
      have h1_lo : -(1 / 4 : ℝ) < -3 / 16 + (1 / 2) * η * p.2.1 := by
        linarith [mul_assoc (1 / 2 : ℝ) η p.2.1]
      have h1_hi : -3 / 16 + (1 / 2) * η * p.2.1 < 1 / 4 := by
        linarith [mul_assoc (1 / 2 : ℝ) η p.2.1]
      have h1 : (-3 / 16 + (1 / 2) * η * p.2.1) ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [h1_lo, h1_hi]
      have h2_lo : -(1 / 4 : ℝ) < (1 / 2) * η * p.2.2 := by
        linarith [mul_assoc (1 / 2 : ℝ) η p.2.2]
      have h2_hi : (1 / 2) * η * p.2.2 < 1 / 4 := by
        linarith [mul_assoc (1 / 2 : ℝ) η p.2.2]
      have h2 : ((1 / 2) * η * p.2.2) ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [h2_lo, h2_hi]
      linarith
    have hr₁_2 : r₁ ∈ Set.Ioo (1 : ℝ) 2 := ⟨hr₁.1, by linarith [hr₁.2]⟩
    have h_aff_eq : Aff_cap 1 (-3 / 16) (1 / 2) (ψ₁ p.1, p.2) =
        ((r₁ * Real.cos α, r₁ * Real.sin α), w_f₁) := by
      rw [hψ_eq]
      ext <;> simp [Aff_cap, w_f₁] <;> ring
    have h_w_match : (-3 / 16 + (1 / 8) * (r_eff - 6 / 5), (1 / 2) * (η * p.2.2)) = w_f₁ := by
      ext <;> dsimp only [r_eff, w_f₁] <;> ring
    change f₁ (Aff_cap 1 (-3 / 16) (1 / 2) (ψ₁ p.1, p.2)) =
      f₀ (Sigma_disk (g₁ (Ψ_elbA (ψ₁ p.1, p.2.1)).1, η * p.2.2), (Ψ_elbA (ψ₁ p.1, p.2.1)).2)
    rw [h_aff_eq, hOv₁ α r₁ hr₁_2 w_f₁ hw_f₁_mem, hψ_eq, hA_eq]
    dsimp only [u_eff] at hSig_eq ⊢
    rw [hSig_eq, h_w_match]

  have ov_cap2_elb2 : ∀ p, p.1 ∈ U_cap2 → p.1 ∈ U_elb2 → p.2 ∈ openDisk2 (1 / 2) →
      F_cap2 p = F_elb2 p := by
    intro p ⟨hzV₂, hψ65⟩ ⟨_, hzNotC₂⟩ hw
    obtain ⟨hw1, hw2⟩ := mem_openDisk2_half p.2 hw
    have h_lo : 1 < (ψ₂ p.1).1 ^ 2 + (ψ₂ p.1).2 ^ 2 := by
      by_contra h_le; rw [not_lt] at h_le
      exact hzNotC₂ ⟨hzV₂, show (ψ₂ p.1).1 ^ 2 + (ψ₂ p.1).2 ^ 2 ≤ 1 ^ 2 by linarith⟩
    obtain ⟨β, r₂, hr₂, hψ_eq⟩ := annulus_polar_65 (ψ₂ p.1) h_lo hψ65
    obtain ⟨hr_eff, hA_eq⟩ := hElbA_in r₂ hr₂ β p.2.1 hw1
    let r_eff := 6 / 5 + 4 * η * p.2.1
    change r_eff ∈ Set.Ioo (1 : ℝ) (7 / 4) at hr_eff
    let u_eff : ℝ × ℝ := (r_eff * Real.cos β, r_eff * Real.sin β)
    have hu_eff_disk : u_eff ∈ openDisk2 (7 / 4) := by
      show (r_eff * Real.cos β) ^ 2 + (r_eff * Real.sin β) ^ 2 < (7 / 4 : ℝ) ^ 2
      have hsc : (r_eff * Real.cos β) ^ 2 + (r_eff * Real.sin β) ^ 2 = r_eff ^ 2 := by
        calc (r_eff * Real.cos β) ^ 2 + (r_eff * Real.sin β) ^ 2 =
            r_eff ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) := by ring
          _ = r_eff ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsc]
      nlinarith [hr_eff.1, hr_eff.2]
    have hze_V₂ : g₂ u_eff ∈ V₂ := hg₂_bij.mapsTo hu_eff_disk
    have hze_ψ₂ : ψ₂ (g₂ u_eff) = u_eff := hg₂_right u_eff hu_eff_disk
    have hzn_mem : η * p.2.2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := scale_eta_half p.2.2 hw2
    have hSig_eq := hSig_col2 (g₂ u_eff) hze_V₂ r_eff hr_eff β hze_ψ₂ (η * p.2.2) hzn_mem
    let w_f₂ : ℝ × ℝ := (29 / 128 + (1 / 16) * η * p.2.1, (1 / 16) * ε * η * p.2.2)
    obtain ⟨hu1_lo, hu1_hi⟩ := scale_eta_1024 p.2.1 hw1
    obtain ⟨hu2_lo, hu2_hi⟩ := scale_eta_1024 p.2.2 hw2
    have hw_f₂_mem : w_f₂ ∈ openDisk2 (1 / 2) := by
      show (29 / 128 + (1 / 16) * η * p.2.1) ^ 2 + ((1 / 16) * ε * η * p.2.2) ^ 2 < (1 / 2 : ℝ) ^ 2
      have h1_lo : -(1 / 4 : ℝ) < 29 / 128 + (1 / 16) * η * p.2.1 := by
        linarith [mul_assoc (1 / 16 : ℝ) η p.2.1]
      have h1_hi : 29 / 128 + (1 / 16) * η * p.2.1 < 1 / 4 := by
        linarith [mul_assoc (1 / 16 : ℝ) η p.2.1]
      have h1 : (29 / 128 + (1 / 16) * η * p.2.1) ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [h1_lo, h1_hi]
      have h2_sq : ((1 / 16) * ε * η * p.2.2) ^ 2 = ((1 / 16) * η * p.2.2) ^ 2 := by
        calc ((1 / 16) * ε * η * p.2.2) ^ 2 = ε ^ 2 * ((1 / 16) * η * p.2.2) ^ 2 := by ring
          _ = ((1 / 16) * η * p.2.2) ^ 2 := by rw [hε_sq, one_mul]
      have h2_lo : -(1 / 4 : ℝ) < (1 / 16) * η * p.2.2 := by
        linarith [mul_assoc (1 / 16 : ℝ) η p.2.2]
      have h2_hi : (1 / 16) * η * p.2.2 < 1 / 4 := by
        linarith [mul_assoc (1 / 16 : ℝ) η p.2.2]
      have h2 : ((1 / 16) * η * p.2.2) ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [h2_lo, h2_hi]
      linarith
    have hr₂_2 : r₂ ∈ Set.Ioo (1 : ℝ) 2 := ⟨hr₂.1, by linarith [hr₂.2]⟩
    have h_trig : (r₂ * Real.cos β, ε * (r₂ * Real.sin β)) =
        (r₂ * Real.cos (ε * β), r₂ * Real.sin (ε * β)) := by
      rcases hε with rfl | rfl
      · simp
      · ext
        · simp [Real.cos_neg]
        · simp [Real.sin_neg]
    have h_aff_eq : Aff_cap ε (29 / 128) (1 / 16) (ψ₂ p.1, p.2) =
        ((r₂ * Real.cos (ε * β), r₂ * Real.sin (ε * β)), w_f₂) := by
      have h1 : ((ψ₂ p.1).1, ε * (ψ₂ p.1).2) =
          (r₂ * Real.cos (ε * β), r₂ * Real.sin (ε * β)) := by
        rw [hψ_eq]; exact h_trig
      have h2 : (29 / 128 + (1 / 16) * η * p.2.1, (1 / 16) * ε * η * p.2.2) = w_f₂ := rfl
      exact Prod.ext h1 h2
    have h_w_match :
        (1 / 4 + (1 / 8) * (-3 / 16 + (1 / 8) * (r_eff - 6 / 5)),
          (1 / 16) * ε * (η * p.2.2)) = w_f₂ := by
      ext <;> dsimp only [r_eff, w_f₂] <;> ring
    change f₂ (Aff_cap ε (29 / 128) (1 / 16) (ψ₂ p.1, p.2)) =
      f₀ (Sigma_disk (g₂ (Ψ_elbA (ψ₂ p.1, p.2.1)).1, η * p.2.2), (Ψ_elbA (ψ₂ p.1, p.2.1)).2)
    rw [h_aff_eq, hOv₂ (ε * β) r₂ hr₂_2 w_f₂ hw_f₂_mem, hψ_eq, hA_eq]
    dsimp only [u_eff] at hSig_eq ⊢
    rw [hSig_eq, h_w_match]

  have ov_elb1_mid : ∀ p, p.1 ∈ U_elb1 → p.1 ∈ U_mid → p.2 ∈ openDisk2 (1 / 2) →
      F_elb1 p = F_mid p := by
    intro p ⟨hzV₁, _⟩ ⟨_, hzNotMid⟩ hw
    obtain ⟨hw1, _⟩ := mem_openDisk2_half p.2 hw
    have h_lo : (3 / 2 : ℝ) ^ 2 < (ψ₁ p.1).1 ^ 2 + (ψ₁ p.1).2 ^ 2 := by
      by_contra h_le; rw [not_lt] at h_le
      exact hzNotMid (Or.inl ⟨hzV₁, h_le⟩)
    have h_hi : (ψ₁ p.1).1 ^ 2 + (ψ₁ p.1).2 ^ 2 < (7 / 4 : ℝ) ^ 2 := hψ₁_bij.mapsTo hzV₁
    have hA_out := hElbA_out (ψ₁ p.1) h_lo h_hi p.2.1 hw1
    change f₀ (Sigma_disk (g₁ (Ψ_elbA (ψ₁ p.1, p.2.1)).1, η * p.2.2), (Ψ_elbA (ψ₁ p.1, p.2.1)).2) =
      f₀ (Sigma_disk (p.1, η * p.2.2), -1 / 2 + η * p.2.1)
    rw [hA_out]
    dsimp only
    rw [hg₁_left p.1 hzV₁]

  have ov_elb2_mid : ∀ p, p.1 ∈ U_elb2 → p.1 ∈ U_mid → p.2 ∈ openDisk2 (1 / 2) →
      F_elb2 p = F_mid p := by
    intro p ⟨hzV₂, _⟩ ⟨_, hzNotMid⟩ hw
    obtain ⟨hw1, _⟩ := mem_openDisk2_half p.2 hw
    have h_lo : (3 / 2 : ℝ) ^ 2 < (ψ₂ p.1).1 ^ 2 + (ψ₂ p.1).2 ^ 2 := by
      by_contra h_le; rw [not_lt] at h_le
      exact hzNotMid (Or.inr ⟨hzV₂, h_le⟩)
    have h_hi : (ψ₂ p.1).1 ^ 2 + (ψ₂ p.1).2 ^ 2 < (7 / 4 : ℝ) ^ 2 := hψ₂_bij.mapsTo hzV₂
    have hA_out := hElbA_out (ψ₂ p.1) h_lo h_hi p.2.1 hw1
    change f₀ (Sigma_disk (g₂ (Ψ_elbA (ψ₂ p.1, p.2.1)).1, η * p.2.2), (Ψ_elbA (ψ₂ p.1, p.2.1)).2) =
      f₀ (Sigma_disk (p.1, η * p.2.2), -1 / 2 + η * p.2.1)
    rw [hA_out]
    dsimp only
    rw [hg₂_left p.1 hzV₂]

  have ov_mid_out : ∀ p, p.1 ∈ U_mid → p.1 ∈ U_out → p.2 ∈ openDisk2 (1 / 2) →
      F_mid p = F_out p := by
    intro p ⟨hz_mid, _⟩ ⟨_, hz_not_cl⟩ hw
    obtain ⟨hw1, _⟩ := mem_openDisk2_half p.2 hw
    have hz_lo : r_col ^ 2 < p.1.1 ^ 2 + p.1.2 ^ 2 := lt_of_not_ge hz_not_cl
    have hB_in := hElbB_in p.1 hz_lo hz_mid p.2.1 hw1
    change f₀ (Sigma_disk (p.1, η * p.2.2), -1 / 2 + η * p.2.1) =
      f₀ (Sigma_disk ((Ψ_elbB (p.1, p.2.1)).1, η * p.2.2), (Ψ_elbB (p.1, p.2.1)).2)
    rw [hB_in]

  
  let f_sum : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ := fun p =>
    @ite _ (p.1 ∈ U_cap1) (Classical.propDecidable _) (F_cap1 p)
      (@ite _ (p.1 ∈ U_cap2) (Classical.propDecidable _) (F_cap2 p)
        (@ite _ (p.1 ∈ U_elb1) (Classical.propDecidable _) (F_elb1 p)
          (@ite _ (p.1 ∈ U_elb2) (Classical.propDecidable _) (F_elb2 p)
            (@ite _ (p.1 ∈ U_mid) (Classical.propDecidable _) (F_mid p) (F_out p)))))

  have hf_eq_cap1 : ∀ p, p.1 ∈ U_cap1 → f_sum p = F_cap1 p := by
    intro p hp1; dsimp only [f_sum]; rw [if_pos hp1]

  have hf_eq_cap2 : ∀ p, p.1 ∈ U_cap2 → f_sum p = F_cap2 p := by
    intro p hp2
    have hnot1 : p.1 ∉ U_cap1 := fun h1 => Set.disjoint_left.mp hV_disj h1.1 hp2.1
    dsimp only [f_sum]; rw [if_neg hnot1, if_pos hp2]

  have hf_eq_elb1 : ∀ p, p.1 ∈ U_elb1 → p.2 ∈ openDisk2 (1 / 2) → f_sum p = F_elb1 p := by
    intro p he1 hw
    dsimp only [f_sum]
    by_cases hc1 : p.1 ∈ U_cap1
    · rw [if_pos hc1]; exact ov_cap1_elb1 p hc1 he1 hw
    · have hnot2 : p.1 ∉ U_cap2 := fun hc2 => Set.disjoint_left.mp hV_disj he1.1 hc2.1
      rw [if_neg hc1, if_neg hnot2, if_pos he1]

  have hf_eq_elb2 : ∀ p, p.1 ∈ U_elb2 → p.2 ∈ openDisk2 (1 / 2) → f_sum p = F_elb2 p := by
    intro p he2 hw
    have hnot1 : p.1 ∉ U_cap1 := fun hc1 => Set.disjoint_left.mp hV_disj hc1.1 he2.1
    have hnote1 : p.1 ∉ U_elb1 := fun he1 => Set.disjoint_left.mp hV_disj he1.1 he2.1
    dsimp only [f_sum]; rw [if_neg hnot1]
    by_cases hc2 : p.1 ∈ U_cap2
    · rw [if_pos hc2]; exact ov_cap2_elb2 p hc2 he2 hw
    · rw [if_neg hc2, if_neg hnote1, if_pos he2]

  have hf_eq_mid : ∀ p, p.1 ∈ U_mid → p.2 ∈ openDisk2 (1 / 2) → f_sum p = F_mid p := by
    intro p hm hw
    have hnot1 : p.1 ∉ U_cap1 := by
      intro ⟨hz1, h65⟩
      have h65' : (ψ₁ p.1).1 ^ 2 + (ψ₁ p.1).2 ^ 2 < (6 / 5 : ℝ) ^ 2 := h65
      exact hm.2 (Or.inl ⟨hz1, show (ψ₁ p.1).1 ^ 2 + (ψ₁ p.1).2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 by linarith⟩)
    have hnot2 : p.1 ∉ U_cap2 := by
      intro ⟨hz2, h65⟩
      have h65' : (ψ₂ p.1).1 ^ 2 + (ψ₂ p.1).2 ^ 2 < (6 / 5 : ℝ) ^ 2 := h65
      exact hm.2 (Or.inr ⟨hz2, show (ψ₂ p.1).1 ^ 2 + (ψ₂ p.1).2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 by linarith⟩)
    dsimp only [f_sum]; rw [if_neg hnot1, if_neg hnot2]
    by_cases he1 : p.1 ∈ U_elb1
    · rw [if_pos he1]; exact ov_elb1_mid p he1 hm hw
    · rw [if_neg he1]
      by_cases he2 : p.1 ∈ U_elb2
      · rw [if_pos he2]; exact ov_elb2_mid p he2 hm hw
      · rw [if_neg he2, if_pos hm]

  have hf_eq_out : ∀ p, p.1 ∈ U_out → p.2 ∈ openDisk2 (1 / 2) → f_sum p = F_out p := by
    intro p ho hw
    have hnotV₁ : p.1 ∉ V₁ := fun hz1 => ho.2 (open_sub_closed_rcol (hV₁_sub hz1))
    have hnotV₂ : p.1 ∉ V₂ := fun hz2 => ho.2 (open_sub_closed_rcol (hV₂_sub hz2))
    have hnot1 : p.1 ∉ U_cap1 := fun h => hnotV₁ h.1
    have hnot2 : p.1 ∉ U_cap2 := fun h => hnotV₂ h.1
    have hnote1 : p.1 ∉ U_elb1 := fun h => hnotV₁ h.1
    have hnote2 : p.1 ∉ U_elb2 := fun h => hnotV₂ h.1
    dsimp only [f_sum]; rw [if_neg hnot1, if_neg hnot2, if_neg hnote1, if_neg hnote2]
    by_cases hm : p.1 ∈ U_mid
    · rw [if_pos hm]; exact ov_mid_out p hm ho hw
    · rw [if_neg hm]

  
  have transfer_chart_reg :
      ∀ (U : Set (ℝ × ℝ)) (F : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
        IsOpen U →
        (∀ q ∈ Set.prod U (openDisk2 (1 / 2)), f_sum q = F q) →
        (∀ q ∈ Set.prod U (openDisk2 (1 / 2)),
          ContDiffAt ℝ (⊤ : ℕ∞) F q ∧
          DifferentiableAt ℝ F q ∧ Function.Bijective (fderiv ℝ F q)) →
        ∀ p ∈ Set.prod U (openDisk2 (1 / 2)),
          ContDiffAt ℝ (⊤ : ℕ∞) f_sum p ∧
          DifferentiableAt ℝ f_sum p ∧ Function.Bijective (fderiv ℝ f_sum p) := by
    intro U F hU_op hEq hReg p hp
    have hEv : f_sum =ᶠ[nhds p] F :=
      Filter.eventuallyEq_of_mem ((hU_op.prod (isOpen_openDisk2 (1 / 2))).mem_nhds hp)
        (fun q hq => hEq q hq)
    obtain ⟨hsm, hdf, hbij⟩ := hReg p hp
    refine ⟨hsm.congr_of_eventuallyEq hEv, hdf.congr_of_eventuallyEq hEv, ?_⟩
    rw [hEv.fderiv_eq]
    exact hbij

  have hf_sum_local_reg : ∀ p ∈ handle2,
      ContDiffAt ℝ (⊤ : ℕ∞) f_sum p ∧
      DifferentiableAt ℝ f_sum p ∧ Function.Bijective (fderiv ℝ f_sum p) := by
    intro p ⟨hz2, hw⟩
    by_cases h_cl : p.1 ∈ rbgClosedDisk2 r_col
    · by_cases hz1 : p.1 ∈ V₁
      · by_cases hc1 : p.1 ∈ C₁_unit
        · have hu1 : p.1 ∈ U_cap1 := by
            have hle : (ψ₁ p.1).1 ^ 2 + (ψ₁ p.1).2 ^ 2 ≤ 1 ^ 2 := hc1.2
            exact ⟨hz1, show (ψ₁ p.1).1 ^ 2 + (ψ₁ p.1).2 ^ 2 < (6 / 5 : ℝ) ^ 2 by linarith⟩
          exact transfer_chart_reg U_cap1 F_cap1 hU_cap1_open
            (fun q hq => hf_eq_cap1 q hq.1)
            (fun q hq => ⟨(hCap1_props.1 q hq).2.1, (hCap1_props.1 q hq).2.2.1,
              (hCap1_props.1 q hq).2.2.2⟩) p ⟨hu1, hw⟩
        · exact transfer_chart_reg U_elb1 F_elb1 hU_elb1_open
            (fun q hq => hf_eq_elb1 q hq.1 hq.2) hF_elb1_reg p ⟨⟨hz1, hc1⟩, hw⟩
      · by_cases hz2_in : p.1 ∈ V₂
        · by_cases hc2 : p.1 ∈ C₂_unit
          · have hu2 : p.1 ∈ U_cap2 := by
              have hle : (ψ₂ p.1).1 ^ 2 + (ψ₂ p.1).2 ^ 2 ≤ 1 ^ 2 := hc2.2
              exact ⟨hz2_in, show (ψ₂ p.1).1 ^ 2 + (ψ₂ p.1).2 ^ 2 < (6 / 5 : ℝ) ^ 2 by linarith⟩
            exact transfer_chart_reg U_cap2 F_cap2 hU_cap2_open
              (fun q hq => hf_eq_cap2 q hq.1)
              (fun q hq => ⟨(hCap2_props.1 q hq).2.1, (hCap2_props.1 q hq).2.2.1,
                (hCap2_props.1 q hq).2.2.2⟩) p ⟨hu2, hw⟩
          · exact transfer_chart_reg U_elb2 F_elb2 hU_elb2_open
              (fun q hq => hf_eq_elb2 q hq.1 hq.2) hF_elb2_reg p ⟨⟨hz2_in, hc2⟩, hw⟩
        · have hm : p.1 ∈ U_mid := by
            have hle : p.1.1 ^ 2 + p.1.2 ^ 2 ≤ r_col ^ 2 := h_cl
            refine ⟨show p.1.1 ^ 2 + p.1.2 ^ 2 < (r_col + 2 * δ_r) ^ 2 by
              nlinarith [hr_col.1, hδ_pos], ?_⟩
            rintro (hm1 | hm2)
            · exact hz1 hm1.1
            · exact hz2_in hm2.1
          exact transfer_chart_reg U_mid F_mid hU_mid_open
            (fun q hq => hf_eq_mid q hq.1 hq.2) hF_mid_reg p ⟨hm, hw⟩
    · exact transfer_chart_reg U_out F_out hU_out_open
        (fun q hq => hf_eq_out q hq.1 hq.2) hF_out_reg p ⟨⟨hz2, h_cl⟩, hw⟩

  have hf_sum_sm : ContDiffOn ℝ (⊤ : ℕ∞) f_sum handle2 :=
    hHdl_open.contDiffOn_iff.mpr (fun p hp => (hf_sum_local_reg p hp).1)

  
  let Z₅ : Set (ℝ × ℝ) := rbgClosedDisk2 r_col \ (V₁ ∪ V₂)
  let Z_rib : Set (ℝ × ℝ) := U_elb1 ∪ U_elb2 ∪ Z₅ ∪ U_out

  have hZ₁_sub_cap1 : C₁_unit ⊆ U_cap1 := by
    intro z ⟨hz1, hcl⟩
    have hle : (ψ₁ z).1 ^ 2 + (ψ₁ z).2 ^ 2 ≤ 1 ^ 2 := hcl
    exact ⟨hz1, show (ψ₁ z).1 ^ 2 + (ψ₁ z).2 ^ 2 < (6 / 5 : ℝ) ^ 2 by linarith⟩

  have hZ₂_sub_cap2 : C₂_unit ⊆ U_cap2 := by
    intro z ⟨hz2, hcl⟩
    have hle : (ψ₂ z).1 ^ 2 + (ψ₂ z).2 ^ 2 ≤ 1 ^ 2 := hcl
    exact ⟨hz2, show (ψ₂ z).1 ^ 2 + (ψ₂ z).2 ^ 2 < (6 / 5 : ℝ) ^ 2 by linarith⟩

  have hZ₅_sub_mid : Z₅ ⊆ U_mid := by
    intro z ⟨hcl, hnotV⟩
    have hle : z.1 ^ 2 + z.2 ^ 2 ≤ r_col ^ 2 := hcl
    refine ⟨show z.1 ^ 2 + z.2 ^ 2 < (r_col + 2 * δ_r) ^ 2 by nlinarith [hr_col.1, hδ_pos], ?_⟩
    rintro (hm1 | hm2)
    · exact hnotV (Or.inl hm1.1)
    · exact hnotV (Or.inr hm2.1)

  have zone_partition : ∀ z ∈ openDisk2 2,
      z ∈ C₁_unit ∨ z ∈ C₂_unit ∨ z ∈ Z_rib := by
    intro z hz2
    by_cases hcl : z ∈ rbgClosedDisk2 r_col
    · by_cases hv1 : z ∈ V₁
      · by_cases hc1 : z ∈ C₁_unit
        · exact Or.inl hc1
        · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨hv1, hc1⟩))))
      · by_cases hv2 : z ∈ V₂
        · by_cases hc2 : z ∈ C₂_unit
          · exact Or.inr (Or.inl hc2)
          · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ⟨hv2, hc2⟩))))
        · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨hcl, fun h => h.elim hv1 hv2⟩)))
    · exact Or.inr (Or.inr (Or.inr ⟨hz2, hcl⟩))

  have hZ₁_not_f₀ : ∀ p ∈ handle2, p.1 ∈ C₁_unit → f_sum p ∉ f₀ '' rbgHalf4 := by
    intro p ⟨_, hw⟩ hc1 ⟨q, hq, hfq⟩
    have hfeq : f_sum p = F_cap1 p := hf_eq_cap1 p (hZ₁_sub_cap1 hc1)
    have hp1_hdl : Aff_cap 1 (-3 / 16) (1 / 2) (ψ₁ p.1, p.2) ∈ handle2 :=
      (hCap1_props.1 p ⟨hZ₁_sub_cap1 hc1, hw⟩).1
    have hgt := hQuot₁ q hq _ hp1_hdl (hfq.trans hfeq)
    have hle : (ψ₁ p.1).1 ^ 2 + (ψ₁ p.1).2 ^ 2 ≤ 1 ^ 2 := hc1.2
    change 1 < (ψ₁ p.1).1 ^ 2 + (1 * (ψ₁ p.1).2) ^ 2 at hgt
    nlinarith

  have hZ₂_not_f₀ : ∀ p ∈ handle2, p.1 ∈ C₂_unit → f_sum p ∉ f₀ '' rbgHalf4 := by
    intro p ⟨_, hw⟩ hc2 ⟨q, hq, hfq⟩
    have hfeq : f_sum p = F_cap2 p := hf_eq_cap2 p (hZ₂_sub_cap2 hc2)
    have hp2_hdl : Aff_cap ε (29 / 128) (1 / 16) (ψ₂ p.1, p.2) ∈ handle2 :=
      (hCap2_props.1 p ⟨hZ₂_sub_cap2 hc2, hw⟩).1
    have hgt := hQuot₂ q hq _ hp2_hdl (hfq.trans hfeq)
    have hle : (ψ₂ p.1).1 ^ 2 + (ψ₂ p.1).2 ^ 2 ≤ 1 ^ 2 := hc2.2
    change 1 < (ψ₂ p.1).1 ^ 2 + (ε * (ψ₂ p.1).2) ^ 2 at hgt
    have hsq : (ψ₂ p.1).1 ^ 2 + (ε * (ψ₂ p.1).2) ^ 2 = (ψ₂ p.1).1 ^ 2 + (ψ₂ p.1).2 ^ 2 := by
      calc (ψ₂ p.1).1 ^ 2 + (ε * (ψ₂ p.1).2) ^ 2 =
          (ψ₂ p.1).1 ^ 2 + ε ^ 2 * (ψ₂ p.1).2 ^ 2 := by ring
        _ = (ψ₂ p.1).1 ^ 2 + (ψ₂ p.1).2 ^ 2 := by rw [hε_sq, one_mul]
    linarith

  
  let Q_rib : (ℝ × ℝ) × (ℝ × ℝ) → ((ℝ × ℝ) × ℝ) × ℝ := fun p =>
    @ite _ (p.1 ∈ U_elb1) (Classical.propDecidable _) (H_lobe ψ₁ g₁ (p.1, p.2.1), p.2.2)
      (@ite _ (p.1 ∈ U_elb2) (Classical.propDecidable _) (H_lobe ψ₂ g₂ (p.1, p.2.1), p.2.2)
        (@ite _ (p.1 ∈ Z₅) (Classical.propDecidable _) ((p.1, -1 / 2 + η * p.2.1), p.2.2)
          (Ψ_elbB (p.1, p.2.1), p.2.2)))

  have hQ_rib_props : ∀ p ∈ handle2, p.1 ∈ Z_rib →
      Q_rib p ∈ Ω_rib ∧
      f_sum p = Φ_rib (Q_rib p) ∧
      (p.1.1 ^ 2 + p.1.2 ^ 2 ≤ 1 → (Q_rib p).1.2 ∈ Set.Ico (-2 : ℝ) 0) ∧
      ((p.1 ∈ U_elb1 → (Q_rib p).1.1 ∈ U_elb1) ∧
       (p.1 ∈ U_elb2 → (Q_rib p).1.1 ∈ U_elb2) ∧
       (p.1 ∈ Z₅ → (Q_rib p).1.1 ∈ Z₅) ∧
       (p.1 ∈ U_out → (Q_rib p).1.1 ∈ U_out)) := by
    intro p ⟨_, hw⟩ hz_rib
    obtain ⟨hw1, hw2⟩ := mem_openDisk2_half p.2 hw
    rcases hz_rib with ((he1 | he2) | hz5) | ho
    · have hQ_eq : Q_rib p = (H_lobe ψ₁ g₁ (p.1, p.2.1), p.2.2) := by
        dsimp only [Q_rib]; rw [if_pos he1]
      obtain ⟨_, hUe, hpants, hs1, _⟩ := hElb1_lobe (p.1, p.2.1) ⟨he1, hw1⟩
      rw [hQ_eq]
      refine ⟨⟨⟨hpants, ⟨by linarith [hs1.1], hs1.2⟩⟩, hw2⟩, hf_eq_elb1 p he1 hw,
        fun _ => ⟨by linarith [hs1.1], hs1.2⟩,
        fun _ => hUe,
        fun he2 => False.elim (Set.disjoint_left.mp hV_disj he1.1 he2.1),
        fun hz5 => False.elim (hz5.2 (Or.inl he1.1)),
        fun ho => False.elim (ho.2 (open_sub_closed_rcol (hV₁_sub he1.1)))⟩
    · have hnot1 : p.1 ∉ U_elb1 := fun he1 => Set.disjoint_left.mp hV_disj he1.1 he2.1
      have hQ_eq : Q_rib p = (H_lobe ψ₂ g₂ (p.1, p.2.1), p.2.2) := by
        dsimp only [Q_rib]; rw [if_neg hnot1, if_pos he2]
      obtain ⟨_, hUe, hpants, hs1, _⟩ := hElb2_lobe (p.1, p.2.1) ⟨he2, hw1⟩
      rw [hQ_eq]
      refine ⟨⟨⟨hpants, ⟨by linarith [hs1.1], hs1.2⟩⟩, hw2⟩, hf_eq_elb2 p he2 hw,
        fun _ => ⟨by linarith [hs1.1], hs1.2⟩,
        fun he1 => False.elim (hnot1 he1),
        fun _ => hUe,
        fun hz5 => False.elim (hz5.2 (Or.inr he2.1)),
        fun ho => False.elim (ho.2 (open_sub_closed_rcol (hV₂_sub he2.1)))⟩
    · have hnot1 : p.1 ∉ U_elb1 := fun he1 => hz5.2 (Or.inl he1.1)
      have hnot2 : p.1 ∉ U_elb2 := fun he2 => hz5.2 (Or.inr he2.1)
      have hQ_eq : Q_rib p = ((p.1, -1 / 2 + η * p.2.1), p.2.2) := by
        dsimp only [Q_rib]; rw [if_neg hnot1, if_neg hnot2, if_pos hz5]
      have hm : p.1 ∈ U_mid := hZ₅_sub_mid hz5
      obtain ⟨hu1_lo, hu1_hi⟩ := scale_eta_1024 p.2.1 hw1
      rw [hQ_eq]
      refine ⟨⟨⟨hU_mid_sub_pants hm, ⟨by linarith, by linarith⟩⟩, hw2⟩,
        hf_eq_mid p hm hw,
        fun _ => ⟨by linarith, by linarith⟩,
        fun he1 => False.elim (hnot1 he1),
        fun he2 => False.elim (hnot2 he2),
        fun _ => hz5,
        fun ho => False.elim (ho.2 hz5.1)⟩
    · have hnot1 : p.1 ∉ U_elb1 := fun he1 => ho.2 (open_sub_closed_rcol (hV₁_sub he1.1))
      have hnot2 : p.1 ∉ U_elb2 := fun he2 => ho.2 (open_sub_closed_rcol (hV₂_sub he2.1))
      have hnot5 : p.1 ∉ Z₅ := fun hz5 => ho.2 hz5.1
      have hQ_eq : Q_rib p = (Ψ_elbB (p.1, p.2.1), p.2.2) := by
        dsimp only [Q_rib]; rw [if_neg hnot1, if_neg hnot2, if_neg hnot5]
      have hz_lo : r_col ^ 2 < p.1.1 ^ 2 + p.1.2 ^ 2 := lt_of_not_ge ho.2
      have h_domB : (p.1, p.2.1) ∈ domB := ⟨⟨hz_lo, ho.1⟩, hw1⟩
      obtain ⟨hB_lo, hB_hi, hB_s⟩ := hElbB_maps (p.1, p.2.1) h_domB
      have hB_in_out : (Ψ_elbB (p.1, p.2.1)).1 ∈ U_out := by
        refine ⟨show (Ψ_elbB (p.1, p.2.1)).1.1 ^ 2 + (Ψ_elbB (p.1, p.2.1)).1.2 ^ 2 < 2 ^ 2 by
          linarith, ?_⟩
        intro hle
        have hle' : (Ψ_elbB (p.1, p.2.1)).1.1 ^ 2 + (Ψ_elbB (p.1, p.2.1)).1.2 ^ 2 ≤ r_col ^ 2 := hle
        linarith
      rw [hQ_eq]
      refine ⟨⟨⟨hB_out_pants _ hB_lo hB_hi, hB_s⟩, hw2⟩,
        hf_eq_out p ho hw,
        fun hle1 => hElbB_quot (p.1, p.2.1) h_domB hle1,
        fun he1 => False.elim (hnot1 he1),
        fun he2 => False.elim (hnot2 he2),
        fun hz5 => False.elim (hnot5 hz5),
        fun _ => hB_in_out⟩

  have hZ_rib_in_f₀ : ∀ p ∈ handle2, p.1 ∈ Z_rib → f_sum p ∈ f₀ '' rbgHalf4 := by
    intro p hp hz_rib
    obtain ⟨hΩ, hfeq, _⟩ := hQ_rib_props p hp hz_rib
    rw [hfeq]
    exact ⟨_, (hΦ_rib_props.1 _ hΩ).2.1, rfl⟩

  
  have hf_sum_inj : Set.InjOn f_sum handle2 := by
    intro p hp p' hp' hEq
    rcases zone_partition p.1 hp.1 with hc1 | hc2 | hrib
    · rcases zone_partition p'.1 hp'.1 with hc1' | hc2' | hrib'
      · have h1 := hf_eq_cap1 p (hZ₁_sub_cap1 hc1)
        have h1' := hf_eq_cap1 p' (hZ₁_sub_cap1 hc1')
        exact hCap1_props.2 ⟨hZ₁_sub_cap1 hc1, hp.2⟩ ⟨hZ₁_sub_cap1 hc1', hp'.2⟩
          (h1.symm.trans (hEq.trans h1'))
      · exfalso
        have hm1 := (hCap1_props.1 p ⟨hZ₁_sub_cap1 hc1, hp.2⟩).1
        have hm2 := (hCap2_props.1 p' ⟨hZ₂_sub_cap2 hc2', hp'.2⟩).1
        have hy1 : f_sum p ∈ f₁ '' handle2 :=
          ⟨_, hm1, (hf_eq_cap1 p (hZ₁_sub_cap1 hc1)).symm⟩
        have hy2 : f_sum p ∈ f₂ '' handle2 :=
          ⟨_, hm2, (hf_eq_cap2 p' (hZ₂_sub_cap2 hc2')).symm.trans hEq.symm⟩
        exact Set.disjoint_left.mp hDisjHdl hy1 hy2
      · exfalso
        exact hZ₁_not_f₀ p hp hc1 (hEq ▸ hZ_rib_in_f₀ p' hp' hrib')
    · rcases zone_partition p'.1 hp'.1 with hc1' | hc2' | hrib'
      · exfalso
        have hm2 := (hCap2_props.1 p ⟨hZ₂_sub_cap2 hc2, hp.2⟩).1
        have hm1 := (hCap1_props.1 p' ⟨hZ₁_sub_cap1 hc1', hp'.2⟩).1
        have hy2 : f_sum p ∈ f₂ '' handle2 :=
          ⟨_, hm2, (hf_eq_cap2 p (hZ₂_sub_cap2 hc2)).symm⟩
        have hy1 : f_sum p ∈ f₁ '' handle2 :=
          ⟨_, hm1, (hf_eq_cap1 p' (hZ₁_sub_cap1 hc1')).symm.trans hEq.symm⟩
        exact Set.disjoint_left.mp hDisjHdl hy1 hy2
      · have h2 := hf_eq_cap2 p (hZ₂_sub_cap2 hc2)
        have h2' := hf_eq_cap2 p' (hZ₂_sub_cap2 hc2')
        exact hCap2_props.2 ⟨hZ₂_sub_cap2 hc2, hp.2⟩ ⟨hZ₂_sub_cap2 hc2', hp'.2⟩
          (h2.symm.trans (hEq.trans h2'))
      · exfalso
        exact hZ₂_not_f₀ p hp hc2 (hEq ▸ hZ_rib_in_f₀ p' hp' hrib')
    · rcases zone_partition p'.1 hp'.1 with hc1' | hc2' | hrib'
      · exfalso
        exact hZ₁_not_f₀ p' hp' hc1' (hEq.symm ▸ hZ_rib_in_f₀ p hp hrib)
      · exfalso
        exact hZ₂_not_f₀ p' hp' hc2' (hEq.symm ▸ hZ_rib_in_f₀ p hp hrib)
      · obtain ⟨hΩ, hfeq, _, hzp⟩ := hQ_rib_props p hp hrib
        obtain ⟨hΩ', hfeq', _, hzp'⟩ := hQ_rib_props p' hp' hrib'
        have hQ_eq : Q_rib p = Q_rib p' :=
          hΦ_rib_props.2 hΩ hΩ' (hfeq.symm.trans (hEq.trans hfeq'))
        have hz_eff_eq : (Q_rib p).1.1 = (Q_rib p').1.1 :=
          congrArg (fun r => r.1.1) hQ_eq
        obtain ⟨hw1, _⟩ := mem_openDisk2_half p.2 hp.2
        obtain ⟨hw1', _⟩ := mem_openDisk2_half p'.2 hp'.2
        rcases hrib with ((he1 | he2) | hz5) | ho
        · have h_in1 : (Q_rib p').1.1 ∈ U_elb1 := hz_eff_eq ▸ hzp.1 he1
          have he1' : p'.1 ∈ U_elb1 := by
            rcases hrib' with ((he1' | he2') | hz5') | ho'
            · exact he1'
            · exact False.elim (Set.disjoint_left.mp hV_disj h_in1.1 (hzp'.2.1 he2').1)
            · exact False.elim ((hzp'.2.2.1 hz5').2 (Or.inl h_in1.1))
            · exact False.elim ((hzp'.2.2.2 ho').2 (open_sub_closed_rcol (hV₁_sub h_in1.1)))
          have hQp : Q_rib p = (H_lobe ψ₁ g₁ (p.1, p.2.1), p.2.2) := by
            dsimp only [Q_rib]; rw [if_pos he1]
          have hQp' : Q_rib p' = (H_lobe ψ₁ g₁ (p'.1, p'.2.1), p'.2.2) := by
            dsimp only [Q_rib]; rw [if_pos he1']
          rw [hQp, hQp'] at hQ_eq
          have hH_eq : H_lobe ψ₁ g₁ (p.1, p.2.1) = H_lobe ψ₁ g₁ (p'.1, p'.2.1) :=
            (Prod.mk.inj hQ_eq).1
          have hw2_eq : p.2.2 = p'.2.2 := (Prod.mk.inj hQ_eq).2
          have hdA := (hElb1_lobe (p.1, p.2.1) ⟨he1, hw1⟩).1
          have hdA' := (hElb1_lobe (p'.1, p'.2.1) ⟨he1', hw1'⟩).1
          have hu_disk : (Ψ_elbA (ψ₁ p.1, p.2.1)).1 ∈ openDisk2 (7 / 4) :=
            (hElbA_maps _ hdA).2.1
          have hu_disk' : (Ψ_elbA (ψ₁ p'.1, p'.2.1)).1 ∈ openDisk2 (7 / 4) :=
            (hElbA_maps _ hdA').2.1
          have hu_eq : (Ψ_elbA (ψ₁ p.1, p.2.1)).1 = (Ψ_elbA (ψ₁ p'.1, p'.2.1)).1 :=
            hg₁_bij.injOn hu_disk hu_disk' (Prod.mk.inj hH_eq).1
          have hΨ_eq : Ψ_elbA (ψ₁ p.1, p.2.1) = Ψ_elbA (ψ₁ p'.1, p'.2.1) :=
            Prod.ext hu_eq (Prod.mk.inj hH_eq).2
          have hψw_eq := hElbA_inj hdA hdA' hΨ_eq
          have hz_eq : p.1 = p'.1 :=
            hψ₁_bij.injOn he1.1 he1'.1 (Prod.mk.inj hψw_eq).1
          exact Prod.ext hz_eq (Prod.ext (Prod.mk.inj hψw_eq).2 hw2_eq)
        · have h_in2 : (Q_rib p').1.1 ∈ U_elb2 := hz_eff_eq ▸ hzp.2.1 he2
          have he2' : p'.1 ∈ U_elb2 := by
            rcases hrib' with ((he1' | he2') | hz5') | ho'
            · exact False.elim (Set.disjoint_left.mp hV_disj (hzp'.1 he1').1 h_in2.1)
            · exact he2'
            · exact False.elim ((hzp'.2.2.1 hz5').2 (Or.inr h_in2.1))
            · exact False.elim ((hzp'.2.2.2 ho').2 (open_sub_closed_rcol (hV₂_sub h_in2.1)))
          have hnot1 : p.1 ∉ U_elb1 := fun h => Set.disjoint_left.mp hV_disj h.1 he2.1
          have hnot1' : p'.1 ∉ U_elb1 := fun h => Set.disjoint_left.mp hV_disj h.1 he2'.1
          have hQp : Q_rib p = (H_lobe ψ₂ g₂ (p.1, p.2.1), p.2.2) := by
            dsimp only [Q_rib]; rw [if_neg hnot1, if_pos he2]
          have hQp' : Q_rib p' = (H_lobe ψ₂ g₂ (p'.1, p'.2.1), p'.2.2) := by
            dsimp only [Q_rib]; rw [if_neg hnot1', if_pos he2']
          rw [hQp, hQp'] at hQ_eq
          have hH_eq : H_lobe ψ₂ g₂ (p.1, p.2.1) = H_lobe ψ₂ g₂ (p'.1, p'.2.1) :=
            (Prod.mk.inj hQ_eq).1
          have hw2_eq : p.2.2 = p'.2.2 := (Prod.mk.inj hQ_eq).2
          have hdA := (hElb2_lobe (p.1, p.2.1) ⟨he2, hw1⟩).1
          have hdA' := (hElb2_lobe (p'.1, p'.2.1) ⟨he2', hw1'⟩).1
          have hu_disk : (Ψ_elbA (ψ₂ p.1, p.2.1)).1 ∈ openDisk2 (7 / 4) :=
            (hElbA_maps _ hdA).2.1
          have hu_disk' : (Ψ_elbA (ψ₂ p'.1, p'.2.1)).1 ∈ openDisk2 (7 / 4) :=
            (hElbA_maps _ hdA').2.1
          have hu_eq : (Ψ_elbA (ψ₂ p.1, p.2.1)).1 = (Ψ_elbA (ψ₂ p'.1, p'.2.1)).1 :=
            hg₂_bij.injOn hu_disk hu_disk' (Prod.mk.inj hH_eq).1
          have hΨ_eq : Ψ_elbA (ψ₂ p.1, p.2.1) = Ψ_elbA (ψ₂ p'.1, p'.2.1) :=
            Prod.ext hu_eq (Prod.mk.inj hH_eq).2
          have hψw_eq := hElbA_inj hdA hdA' hΨ_eq
          have hz_eq : p.1 = p'.1 :=
            hψ₂_bij.injOn he2.1 he2'.1 (Prod.mk.inj hψw_eq).1
          exact Prod.ext hz_eq (Prod.ext (Prod.mk.inj hψw_eq).2 hw2_eq)
        · have h_in5 : (Q_rib p').1.1 ∈ Z₅ := hz_eff_eq ▸ hzp.2.2.1 hz5
          have hz5' : p'.1 ∈ Z₅ := by
            rcases hrib' with ((he1' | he2') | hz5') | ho'
            · exact False.elim (h_in5.2 (Or.inl (hzp'.1 he1').1))
            · exact False.elim (h_in5.2 (Or.inr (hzp'.2.1 he2').1))
            · exact hz5'
            · exact False.elim ((hzp'.2.2.2 ho').2 h_in5.1)
          have hnot1 : p.1 ∉ U_elb1 := fun h => hz5.2 (Or.inl h.1)
          have hnot2 : p.1 ∉ U_elb2 := fun h => hz5.2 (Or.inr h.1)
          have hnot1' : p'.1 ∉ U_elb1 := fun h => hz5'.2 (Or.inl h.1)
          have hnot2' : p'.1 ∉ U_elb2 := fun h => hz5'.2 (Or.inr h.1)
          have hQp : Q_rib p = ((p.1, -1 / 2 + η * p.2.1), p.2.2) := by
            dsimp only [Q_rib]; rw [if_neg hnot1, if_neg hnot2, if_pos hz5]
          have hQp' : Q_rib p' = ((p'.1, -1 / 2 + η * p'.2.1), p'.2.2) := by
            dsimp only [Q_rib]; rw [if_neg hnot1', if_neg hnot2', if_pos hz5']
          rw [hQp, hQp'] at hQ_eq
          have hz_eq : p.1 = p'.1 := (Prod.mk.inj (Prod.mk.inj hQ_eq).1).1
          have hs_eq : -1 / 2 + η * p.2.1 = -1 / 2 + η * p'.2.1 :=
            (Prod.mk.inj (Prod.mk.inj hQ_eq).1).2
          have hw1_eq : p.2.1 = p'.2.1 := mul_left_cancel₀ hη_ne (by linarith)
          have hw2_eq : p.2.2 = p'.2.2 := (Prod.mk.inj hQ_eq).2
          exact Prod.ext hz_eq (Prod.ext hw1_eq hw2_eq)
        · have h_ino : (Q_rib p').1.1 ∈ U_out := hz_eff_eq ▸ hzp.2.2.2 ho
          have ho' : p'.1 ∈ U_out := by
            rcases hrib' with ((he1' | he2') | hz5') | ho'
            · exact False.elim (h_ino.2 (open_sub_closed_rcol (hV₁_sub (hzp'.1 he1').1)))
            · exact False.elim (h_ino.2 (open_sub_closed_rcol (hV₂_sub (hzp'.2.1 he2').1)))
            · exact False.elim (h_ino.2 (hzp'.2.2.1 hz5').1)
            · exact ho'
          have hnot1 : p.1 ∉ U_elb1 := fun h => ho.2 (open_sub_closed_rcol (hV₁_sub h.1))
          have hnot2 : p.1 ∉ U_elb2 := fun h => ho.2 (open_sub_closed_rcol (hV₂_sub h.1))
          have hnot5 : p.1 ∉ Z₅ := fun h => ho.2 h.1
          have hnot1' : p'.1 ∉ U_elb1 := fun h => ho'.2 (open_sub_closed_rcol (hV₁_sub h.1))
          have hnot2' : p'.1 ∉ U_elb2 := fun h => ho'.2 (open_sub_closed_rcol (hV₂_sub h.1))
          have hnot5' : p'.1 ∉ Z₅ := fun h => ho'.2 h.1
          have hQp : Q_rib p = (Ψ_elbB (p.1, p.2.1), p.2.2) := by
            dsimp only [Q_rib]; rw [if_neg hnot1, if_neg hnot2, if_neg hnot5]
          have hQp' : Q_rib p' = (Ψ_elbB (p'.1, p'.2.1), p'.2.2) := by
            dsimp only [Q_rib]; rw [if_neg hnot1', if_neg hnot2', if_neg hnot5']
          rw [hQp, hQp'] at hQ_eq
          have hdB : (p.1, p.2.1) ∈ domB := ⟨⟨lt_of_not_ge ho.2, ho.1⟩, hw1⟩
          have hdB' : (p'.1, p'.2.1) ∈ domB := ⟨⟨lt_of_not_ge ho'.2, ho'.1⟩, hw1'⟩
          have hzw1_eq := hElbB_inj hdB hdB' (Prod.mk.inj hQ_eq).1
          exact Prod.ext (Prod.mk.inj hzw1_eq).1
            (Prod.ext (Prod.mk.inj hzw1_eq).2 (Prod.mk.inj hQ_eq).2)

  
  let τ_sum' : ℝ × (ℝ × ℝ) → R3 := fun p => τ_sum (p.1, (η * p.2.1, η * p.2.2))

  have hf_sum_ov : ∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
      f_sum ((r * Real.cos θ, r * Real.sin θ), w) = f₀' (τ_sum' (θ, w), 1 - r) := by
    intro θ r hr w hw
    obtain ⟨hw1, hw2⟩ := mem_openDisk2_half w hw
    let z : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
    have hz_sq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
          r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hz_out : z ∈ U_out := by
      refine ⟨show z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2 by rw [hz_sq]; nlinarith [hr.1, hr.2], ?_⟩
      intro hcl
      have hle : z.1 ^ 2 + z.2 ^ 2 ≤ r_col ^ 2 := hcl
      rw [hz_sq] at hle
      nlinarith [hr.1, hr_col.1, hr_col.2]
    have hfeq := hf_eq_out (z, w) hz_out hw
    obtain ⟨hr_eff, hB_eq⟩ := hElbB_out θ r hr w.1 hw1
    let r_eff := 3 / 4 + (η / c₀) * w.1
    have hzn_mem : η * w.2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := scale_eta_half w.2 hw2
    have hSig_eq := hSig_bdry r_eff hr_eff θ (η * w.2) hzn_mem
    have hc₀_ne : c₀ ≠ 0 := ne_of_gt hc₀.1
    have h_rad_simp : -c₀ * (3 / 4 - r_eff) = η * w.1 := by
      dsimp only [r_eff]
      field_simp [hc₀_ne]
      ring
    obtain ⟨hu1_lo, hu1_hi⟩ := scale_eta_1024 w.1 hw1
    obtain ⟨hu2_lo, hu2_hi⟩ := scale_eta_1024 w.2 hw2
    have hηw_disk : (η * w.1, η * w.2) ∈ openDisk2 (1 / 8) := by
      show (η * w.1) ^ 2 + (η * w.2) ^ 2 < (1 / 8 : ℝ) ^ 2
      have h1 : (η * w.1) ^ 2 < (1 / 16 : ℝ) ^ 2 := by nlinarith [hu1_lo, hu1_hi]
      have h2 : (η * w.2) ^ 2 < (1 / 16 : ℝ) ^ 2 := by nlinarith [hu2_lo, hu2_hi]
      linarith
    have hx_core : τ_sum' (θ, w) ∈ rbgBandCore3 τ₁ τ₂ β_box :=
      hτ_sum_core θ (η * w.1, η * w.2) hηw_disk
    have hs_mem : 1 - r ∈ Set.Ioo (-2 : ℝ) 0 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have h_shift := hf₀'_shift (τ_sum' (θ, w)) hx_core (1 - r) hs_mem
    have hs_sub : (1 - r) - 2 = -1 - r := by ring
    rw [hfeq]
    change f₀ (Sigma_disk ((Ψ_elbB (z, w.1)).1, η * w.2), (Ψ_elbB (z, w.1)).2) =
      f₀' (τ_sum' (θ, w), 1 - r)
    rw [hB_eq]
    dsimp only
    rw [hSig_eq, h_rad_simp]
    change f₀ (τ_sum' (θ, w), -1 - r) = f₀' (τ_sum' (θ, w), 1 - r)
    rw [← hs_sub, ← h_shift]

  
  have hf_sum_quot : ∀ q ∈ rbgHalf4, ∀ p ∈ handle2, f₀' q = f_sum p →
      1 < p.1.1 ^ 2 + p.1.2 ^ 2 := by
    intro q hq p hp hfq
    by_contra h_le
    rw [not_lt] at h_le
    rcases zone_partition p.1 hp.1 with hc1 | hc2 | hrib
    · obtain ⟨q₀, hq₀, hfq₀⟩ := hf₀'_sub ⟨q, hq, rfl⟩
      exact hZ₁_not_f₀ p hp hc1 ⟨q₀, hq₀, hfq₀.trans hfq⟩
    · obtain ⟨q₀, hq₀, hfq₀⟩ := hf₀'_sub ⟨q, hq, rfl⟩
      exact hZ₂_not_f₀ p hp hc2 ⟨q₀, hq₀, hfq₀.trans hfq⟩
    · obtain ⟨hΩ, hfeq, hIco, _⟩ := hQ_rib_props p hp hrib
      have hx_core := (hΦ_rib_props.1 _ hΩ).1
      have hs_Ico := hIco h_le
      exact hf₀'_vac q hq _ hx_core (Q_rib p).1.2 hs_Ico (hfq.trans hfeq)

  
  have hf_sum_sub3 :
      f_sum '' handle2 ⊆
        (f₁ '' handle2) ∪
        (f₂ '' Set.prod (openDisk2 2) {w ∈ openDisk2 (1 / 2) | 1 / 8 < w.1}) ∪
        (f₀ '' {q ∈ rbgHalf4 | q.1 ∈ rbgBandCore3 τ₁ τ₂ β_box}) := by
    rintro _ ⟨p, hp, rfl⟩
    rcases zone_partition p.1 hp.1 with hc1 | hc2 | hrib
    · refine Or.inl (Or.inl ?_)
      rw [hf_eq_cap1 p (hZ₁_sub_cap1 hc1)]
      exact ⟨_, (hCap1_props.1 p ⟨hZ₁_sub_cap1 hc1, hp.2⟩).1, rfl⟩
    · refine Or.inl (Or.inr ?_)
      rw [hf_eq_cap2 p (hZ₂_sub_cap2 hc2)]
      have hm2 := (hCap2_props.1 p ⟨hZ₂_sub_cap2 hc2, hp.2⟩).1
      obtain ⟨hw1, _⟩ := mem_openDisk2_half p.2 hp.2
      refine ⟨Aff_cap ε (29 / 128) (1 / 16) (ψ₂ p.1, p.2), ⟨hm2.1, hm2.2, ?_⟩, rfl⟩
      show 1 / 8 < 29 / 128 + (1 / 16) * η * p.2.1
      nlinarith [hw1.1, hη_pos, hη_le1024]
    · refine Or.inr ?_
      obtain ⟨hΩ, hfeq, _⟩ := hQ_rib_props p hp hrib
      obtain ⟨hx_core, hx_half, _⟩ := hΦ_rib_props.1 _ hΩ
      rw [hfeq]
      exact ⟨_, ⟨hx_half, hx_core⟩, rfl⟩

  exact ⟨η, ⟨hη_pos, hη_lt8⟩, f_sum,
    ⟨hf_sum_sm, hf_sum_inj, fun p hp => (hf_sum_local_reg p hp).2⟩,
    hf_sum_ov, hf_sum_quot, hf_sum_sub3⟩


theorem rbg_annulus_band_sum_aligned : RBGGaussHomotopyInv →
    ∀ (K₁ : Knot) (m₁ : ℤ) (K₂ : Knot) (m₂ : ℤ) (K_sum : Knot) (m_sum : ℤ)
      (avoid : Set R3) (τ₁ τ₂ τ_sum : ℝ × (ℝ × ℝ) → R3)
      (f₀ : R3 × ℝ → R3 × ℝ) (f₁ f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ),
      IsRBGBandSumTubes K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum →
      rbgTorus3 ⊆ avoid →
      HasRBGHandle K₁ m₁ τ₁ f₀ f₁ →
      HasRBGHandle K₂ m₂ τ₂ f₀ f₂ →
      Disjoint (f₁ '' handle2) (f₂ '' handle2) →
      ∃ (τ_sum' τ₂_ret : ℝ × (ℝ × ℝ) → R3)
        (f₀' : R3 × ℝ → R3 × ℝ)
        (f_sum f₂_ret : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ)
        (K_supp : Set R3),
        HasRBGHandle K_sum m_sum τ_sum' f₀' f_sum ∧
        HasRBGHandle K₂ m₂ τ₂_ret f₀' f₂_ret ∧
        Disjoint (τ_sum' '' Set.prod Set.univ (openDisk2 1))
          (τ₂_ret '' Set.prod Set.univ (openDisk2 1)) ∧
        Disjoint (f_sum '' handle2) (f₂_ret '' handle2) ∧
        IsCompact K_supp ∧
        Disjoint K_supp avoid ∧
        (∀ q ∈ rbgHalf4, q.1 ∉ K_supp → f₀' q = f₀ q) ∧
        f₀' '' rbgHalf4 ⊆ f₀ '' rbgHalf4 ∧
        τ_sum' '' Set.prod Set.univ (openDisk2 1) ⊆ K_supp ∧
        f_sum '' handle2 ⊆
          (f₁ '' handle2) ∪ (f₂ '' handle2) ∪ (f₀ '' {q ∈ rbgHalf4 | q.1 ∈ K_supp}) :=
by
  intro hGauss K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum f₀ f₁ f₂
    hBand hTor hH₁ hH₂ hDisjHdl

  rcases hBand with ⟨ε, β_box, δ₁, δ₂, θ_b, θ_c, θ_d, σ₁, σ₂, γ₁, γ₂, hW_raw⟩
  have hW : IsRBGBandSumWitness K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
      ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ := hW_raw
  rcases hW_raw with ⟨hε,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _,
    _, _, hT_sum, hDisj₁₂, _⟩

  set K_supp : Set R3 := rbgBandSupp3 τ₁ τ₂ β_box
  set U_core : Set R3 := rbgBandCore3 τ₁ τ₂ β_box
  set τ₂_ret : ℝ × (ℝ × ℝ) → R3 :=
    fun p => τ₂ (p.1, ((1 / 16) * p.2.1, (1 / 16) * p.2.2))
  set f₂_ret : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ :=
    fun p => f₂ (p.1, ((1 / 16) * p.2.1, (1 / 16) * p.2.2))

  obtain ⟨hRescale, hPocket⟩ := rbg_band_sum_pocket_and_retained_handle hGauss
  obtain ⟨f₀', hK_comp, hK_avoid, hCore_sub, hτ_sum_core, hDisj_K_ret,
      _, hH₂_ret', hDisj_f₀K_ret, hf₀'_reg, hf₀'_eq, hf₀'_sub,
      hCore_half4, hf₀'_shift, hf₀'_vac⟩ :=
    hPocket K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
      ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ f₀ f₂ hW hTor hH₂

  obtain ⟨U_DB, Ω_DB, W₁, W₂, R_R, R_L, R_bulb, γ_bdry, φ₁, φ₂, Sigma_3D,
      hDogSpec, hW₁_open, hW₂_open, hW_disj, _, _, hComp_W, hInt_W,
      hφ₁_sm, hφ₁_bij, hφ₁_diff_bij,
      hφ₂_sm, hφ₂_bij, hφ₂_diff_bij,
      hSigma3D_pack⟩ :=
    rbg_thickened_ribbon_and_bulbs K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
      ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ hW

  set K₁_u : Set (ℝ × ℝ) := {p ∈ W₁ | p ∈ φ₁ ⁻¹' rbgClosedDisk2 1}
  set K₂_u : Set (ℝ × ℝ) := {p ∈ W₂ | p ∈ φ₂ ⁻¹' rbgClosedDisk2 1}
  rcases hSigma3D_pack with ⟨hK₁u_closed, hK₂u_closed,
    hSigma3D_sm, hSigma3D_inj, hSigma3D_reg,
    hSigma3D_col1, hSigma3D_col2, hSigma3D_bdry⟩

  obtain ⟨r_col, c₀, F_al, hr_col, hc₀, hFal_sm, hFal_inj, hFal_det_U, _, hFal_Kin, hFal_col⟩ :=
    rbg_planar_dogbone_disk_diffeo U_DB Ω_DB R_R R_L R_bulb γ_bdry hDogSpec
      (closure W₁ ∪ closure W₂) hComp_W hInt_W

  set D_ext : Set (ℝ × ℝ) := openDisk2 ((3 / 4 + 7 / 8) / 2)
  set V₁ : Set (ℝ × ℝ) := {z ∈ D_ext | F_al z ∈ W₁}
  set V₂ : Set (ℝ × ℝ) := {z ∈ D_ext | F_al z ∈ W₂}
  set ψ₁ : ℝ × ℝ → ℝ × ℝ := fun z => φ₁ (F_al z)
  set ψ₂ : ℝ × ℝ → ℝ × ℝ := fun z => φ₂ (F_al z)
  set Sigma_disk : (ℝ × ℝ) × ℝ → R3 := fun p => Sigma_3D (F_al p.1, p.2)

  have hD_ext_open : IsOpen D_ext :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

  have hOpen_rcol_sub_Dext : openDisk2 r_col ⊆ D_ext := by
    intro z hz
    have hz' : z.1 ^ 2 + z.2 ^ 2 < r_col ^ 2 := hz
    show z.1 ^ 2 + z.2 ^ 2 < ((3 / 4 + 7 / 8) / 2 : ℝ) ^ 2
    nlinarith [hr_col.1, hr_col.2]

  have hClosed_rcol_sub_Dext : rbgClosedDisk2 r_col ⊆ D_ext := by
    intro z hz
    have hz' : z.1 ^ 2 + z.2 ^ 2 ≤ r_col ^ 2 := hz
    show z.1 ^ 2 + z.2 ^ 2 < ((3 / 4 + 7 / 8) / 2 : ℝ) ^ 2
    nlinarith [hr_col.1, hr_col.2]

  have hV₁_open : IsOpen V₁ :=
    hFal_sm.continuousOn.isOpen_inter_preimage hD_ext_open hW₁_open

  have hV₂_open : IsOpen V₂ :=
    hFal_sm.continuousOn.isOpen_inter_preimage hD_ext_open hW₂_open

  have hV_disj : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    exact Set.disjoint_left.mp hW_disj hz₁.2 hz₂.2

  have hV₁_sub : V₁ ⊆ openDisk2 r_col := by
    intro z hz
    have hp_in : F_al z ∈ closure W₁ ∪ closure W₂ := Or.inl (subset_closure hz.2)
    obtain ⟨z₀, hz₀_col, hz₀_eq⟩ := hFal_Kin (F_al z) hp_in
    have hz_eq : z₀ = z := hFal_inj (hOpen_rcol_sub_Dext hz₀_col) hz.1 hz₀_eq
    rwa [← hz_eq]

  have hV₂_sub : V₂ ⊆ openDisk2 r_col := by
    intro z hz
    have hp_in : F_al z ∈ closure W₁ ∪ closure W₂ := Or.inr (subset_closure hz.2)
    obtain ⟨z₀, hz₀_col, hz₀_eq⟩ := hFal_Kin (F_al z) hp_in
    have hz_eq : z₀ = z := hFal_inj (hOpen_rcol_sub_Dext hz₀_col) hz.1 hz₀_eq
    rwa [← hz_eq]

  have det2Linear_bijective :
      ∀ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), 0 < det2Linear L → Function.Bijective L := by
    intro L hdet
    have hne : (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 ≠ 0 :=
      ne_of_gt hdet
    have hL_eq : ∀ v : ℝ × ℝ, L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
      intro v
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
    let a := (L (1, 0)).1
    let c := (L (1, 0)).2
    let b := (L (0, 1)).1
    let d := (L (0, 1)).2
    let Δ := a * d - c * b
    have hΔ : Δ ≠ 0 := hne
    let M : ℝ × ℝ → ℝ × ℝ := fun w => ((d * w.1 - b * w.2) / Δ, (-c * w.1 + a * w.2) / Δ)
    have hLeft : Function.LeftInverse M L := by
      intro v
      rw [hL_eq v]
      ext
      · simp only [M, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [div_eq_iff hΔ]
        dsimp only [Δ, a, b, c, d]
        ring
      · simp only [M, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [div_eq_iff hΔ]
        dsimp only [Δ, a, b, c, d]
        ring
    have hRight : Function.RightInverse M L := by
      intro w
      rw [hL_eq (M w)]
      ext
      · simp only [M, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have hcomb :
            (d * w.1 - b * w.2) / Δ * (L (1, 0)).1 + (-c * w.1 + a * w.2) / Δ * (L (0, 1)).1 =
              ((d * w.1 - b * w.2) * a + (-c * w.1 + a * w.2) * b) / Δ := by
          dsimp only [a, b]
          ring
        rw [hcomb, div_eq_iff hΔ]
        dsimp only [Δ, a, b, c, d]
        ring
      · simp only [M, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have hcomb :
            (d * w.1 - b * w.2) / Δ * (L (1, 0)).2 + (-c * w.1 + a * w.2) / Δ * (L (0, 1)).2 =
              ((d * w.1 - b * w.2) * c + (-c * w.1 + a * w.2) * d) / Δ := by
          dsimp only [c, d]
          ring
        rw [hcomb, div_eq_iff hΔ]
        dsimp only [Δ, a, b, c, d]
        ring
    exact ⟨hLeft.injective, hRight.surjective⟩

  have hFal_diff : ∀ z ∈ D_ext, DifferentiableAt ℝ F_al z := by
    intro z hz
    exact (hFal_sm.contDiffAt (hD_ext_open.mem_nhds hz)).differentiableAt (by simp)

  have hFal_bij : ∀ z ∈ D_ext, Function.Bijective (fderiv ℝ F_al z) := by
    intro z hz
    exact det2Linear_bijective (fderiv ℝ F_al z) (hFal_det_U z hz).1

  have hψ₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) ψ₁ V₁ :=
    hφ₁_sm.comp (hFal_sm.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)

  have hψ₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) ψ₂ V₂ :=
    hφ₂_sm.comp (hFal_sm.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)

  have hψ₁_bij : Set.BijOn ψ₁ V₁ (openDisk2 (7 / 4)) := by
    refine ⟨fun z hz => hφ₁_bij.mapsTo hz.2, ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ hEq
      exact hFal_inj hz₁.1 hz₂.1 (hφ₁_bij.injOn hz₁.2 hz₂.2 hEq)
    · intro u hu
      obtain ⟨p, hpW₁, hp_eq⟩ := hφ₁_bij.surjOn hu
      obtain ⟨z, hz_col, hz_eq⟩ := hFal_Kin p (Or.inl (subset_closure hpW₁))
      refine ⟨z, ⟨hOpen_rcol_sub_Dext hz_col, ?_⟩, ?_⟩
      · rwa [hz_eq]
      · show φ₁ (F_al z) = u
        rw [hz_eq, hp_eq]

  have hψ₂_bij : Set.BijOn ψ₂ V₂ (openDisk2 (7 / 4)) := by
    refine ⟨fun z hz => hφ₂_bij.mapsTo hz.2, ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ hEq
      exact hFal_inj hz₁.1 hz₂.1 (hφ₂_bij.injOn hz₁.2 hz₂.2 hEq)
    · intro u hu
      obtain ⟨p, hpW₂, hp_eq⟩ := hφ₂_bij.surjOn hu
      obtain ⟨z, hz_col, hz_eq⟩ := hFal_Kin p (Or.inr (subset_closure hpW₂))
      refine ⟨z, ⟨hOpen_rcol_sub_Dext hz_col, ?_⟩, ?_⟩
      · rwa [hz_eq]
      · show φ₂ (F_al z) = u
        rw [hz_eq, hp_eq]

  have hψ₁_diff_bij : ∀ z ∈ V₁, DifferentiableAt ℝ ψ₁ z ∧ Function.Bijective (fderiv ℝ ψ₁ z) := by
    intro z hz
    have hfd : HasFDerivAt ψ₁ ((fderiv ℝ φ₁ (F_al z)).comp (fderiv ℝ F_al z)) z :=
      (hφ₁_diff_bij (F_al z) hz.2).1.hasFDerivAt.comp z (hFal_diff z hz.1).hasFDerivAt
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    exact (hφ₁_diff_bij (F_al z) hz.2).2.comp (hFal_bij z hz.1)

  have hψ₂_diff_bij : ∀ z ∈ V₂, DifferentiableAt ℝ ψ₂ z ∧ Function.Bijective (fderiv ℝ ψ₂ z) := by
    intro z hz
    have hfd : HasFDerivAt ψ₂ ((fderiv ℝ φ₂ (F_al z)).comp (fderiv ℝ F_al z)) z :=
      (hφ₂_diff_bij (F_al z) hz.2).1.hasFDerivAt.comp z (hFal_diff z hz.1).hasFDerivAt
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    exact (hφ₂_diff_bij (F_al z) hz.2).2.comp (hFal_bij z hz.1)

  set C₁_unit : Set (ℝ × ℝ) := {z ∈ V₁ | z ∈ ψ₁ ⁻¹' rbgClosedDisk2 1}
  set C₂_unit : Set (ℝ × ℝ) := {z ∈ V₂ | z ∈ ψ₂ ⁻¹' rbgClosedDisk2 1}
  set U_pants : Set (ℝ × ℝ) := D_ext \ (C₁_unit ∪ C₂_unit)

  have hClosed_rcol : IsClosed (rbgClosedDisk2 r_col) :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

  have hOpen_sub_Closed_rcol : openDisk2 r_col ⊆ rbgClosedDisk2 r_col := by
    intro z hz
    have hz' : z.1 ^ 2 + z.2 ^ 2 < r_col ^ 2 := hz
    exact le_of_lt hz'

  have hC₁_closed : IsClosed C₁_unit := by
    have hEq : C₁_unit = rbgClosedDisk2 r_col ∩ F_al ⁻¹' K₁_u := by
      ext z
      constructor
      · intro hz
        exact ⟨hOpen_sub_Closed_rcol (hV₁_sub hz.1), ⟨hz.1.2, hz.2⟩⟩
      · rintro ⟨hz_cl, hzW₁, hzφ₁⟩
        exact ⟨⟨hClosed_rcol_sub_Dext hz_cl, hzW₁⟩, hzφ₁⟩
    rw [hEq]
    exact (hFal_sm.continuousOn.mono hClosed_rcol_sub_Dext).preimage_isClosed_of_isClosed
      hClosed_rcol hK₁u_closed

  have hC₂_closed : IsClosed C₂_unit := by
    have hEq : C₂_unit = rbgClosedDisk2 r_col ∩ F_al ⁻¹' K₂_u := by
      ext z
      constructor
      · intro hz
        exact ⟨hOpen_sub_Closed_rcol (hV₂_sub hz.1), ⟨hz.1.2, hz.2⟩⟩
      · rintro ⟨hz_cl, hzW₂, hzφ₂⟩
        exact ⟨⟨hClosed_rcol_sub_Dext hz_cl, hzW₂⟩, hzφ₂⟩
    rw [hEq]
    exact (hFal_sm.continuousOn.mono hClosed_rcol_sub_Dext).preimage_isClosed_of_isClosed
      hClosed_rcol hK₂u_closed

  set S_dom : Set ((ℝ × ℝ) × ℝ) := Set.prod U_pants (Set.Ioo (-1 / 2 : ℝ) (1 / 2))
  set T_dom : Set ((ℝ × ℝ) × ℝ) := Set.prod (U_DB \ (K₁_u ∪ K₂_u)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2))
  set G_pants : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun p => (F_al p.1, p.2)

  have hG_maps : Set.MapsTo G_pants S_dom T_dom := by
    intro p hp
    refine ⟨⟨(hFal_det_U p.1 hp.1.1).2, ?_⟩, hp.2⟩
    rintro (hK₁ | hK₂)
    · exact hp.1.2 (Or.inl ⟨⟨hp.1.1, hK₁.1⟩, hK₁.2⟩)
    · exact hp.1.2 (Or.inr ⟨⟨hp.1.1, hK₂.1⟩, hK₂.2⟩)

  have hG_sm : ContDiffOn ℝ (⊤ : ℕ∞) G_pants S_dom :=
    (hFal_sm.comp contDiffOn_fst (fun _ hp => hp.1.1)).prodMk contDiffOn_snd

  have hSigma_disk_sm : ContDiffOn ℝ (⊤ : ℕ∞) Sigma_disk S_dom :=
    hSigma3D_sm.comp hG_sm hG_maps

  have hSigma_disk_inj : Set.InjOn Sigma_disk S_dom := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have hG_eq : G_pants p₁ = G_pants p₂ :=
      hSigma3D_inj (hG_maps hp₁) (hG_maps hp₂) hEq
    have h1 := congrArg Prod.fst hG_eq
    change F_al p₁.1 = F_al p₂.1 at h1
    have h2 := congrArg Prod.snd hG_eq
    change p₁.2 = p₂.2 at h2
    exact Prod.ext (hFal_inj hp₁.1.1 hp₂.1.1 h1) h2

  have hSigma_disk_reg :
      ∀ p ∈ S_dom,
        DifferentiableAt ℝ Sigma_disk p ∧
        Function.Bijective (fderiv ℝ Sigma_disk p) ∧
        Sigma_disk p ∈ U_core := by
    intro p hp
    have hfd_p1 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => F_al q.1)
        ((fderiv ℝ F_al p.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) p :=
      (hFal_diff p.1 hp.1.1).hasFDerivAt.comp p hasFDerivAt_fst
    have hfd_G : HasFDerivAt G_pants
        (((fderiv ℝ F_al p.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) p :=
      hfd_p1.prodMk hasFDerivAt_snd
    have hbij_F : Function.Bijective (fderiv ℝ F_al p.1) := hFal_bij p.1 hp.1.1
    have hbij_LG : Function.Bijective
        (((fderiv ℝ F_al p.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) := by
      refine ⟨?_, ?_⟩
      · intro v₁ v₂ hv
        have hv1 := congrArg Prod.fst hv
        change fderiv ℝ F_al p.1 v₁.1 = fderiv ℝ F_al p.1 v₂.1 at hv1
        have hv2 := congrArg Prod.snd hv
        change v₁.2 = v₂.2 at hv2
        exact Prod.ext (hbij_F.1 hv1) hv2
      · intro w
        obtain ⟨u, hu⟩ := hbij_F.2 w.1
        exact ⟨(u, w.2), Prod.ext hu rfl⟩
    have hReg3D := hSigma3D_reg (G_pants p) (hG_maps hp)
    have hfd_Sig : HasFDerivAt Sigma_disk
        ((fderiv ℝ Sigma_3D (G_pants p)).comp
          (((fderiv ℝ F_al p.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ))) p :=
      hReg3D.1.hasFDerivAt.comp p hfd_G
    refine ⟨hfd_Sig.differentiableAt, ?_, hReg3D.2.2⟩
    rw [hfd_Sig.fderiv]
    exact hReg3D.2.1.comp hbij_LG

  have hChart : IsAlignedRibbonDiskChart ε τ₁ τ₂ β_box τ_sum
      r_col c₀ V₁ V₂ ψ₁ ψ₂ Sigma_disk := by
    refine ⟨hr_col, hc₀, hV₁_open, hV₂_open, hV_disj, hV₁_sub, hV₂_sub,
      hψ₁_sm, hψ₁_bij, hψ₁_diff_bij, hψ₂_sm, hψ₂_bij, hψ₂_diff_bij,
      hC₁_closed, hC₂_closed, hSigma_disk_sm, hSigma_disk_inj, hSigma_disk_reg,
      ?_, ?_, ?_⟩
    · intro z hz r₁ hr₁ α hψ₁_eq z_n hzn
      exact hSigma3D_col1 (F_al z) hz.2 r₁ hr₁ α hψ₁_eq z_n hzn
    · intro z hz r₂ hr₂ β hψ₂_eq z_n hzn
      exact hSigma3D_col2 (F_al z) hz.2 r₂ hr₂ β hψ₂_eq z_n hzn
    · intro r hr θ z_n hzn
      have ht_mem : c₀ * (3 / 4 - r) ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) := by
        refine ⟨?_, ?_⟩
        · nlinarith [hr.1, hr.2, hr_col.1, hr_col.2, hc₀.1, hc₀.2]
        · nlinarith [hr.1, hr.2, hr_col.1, hr_col.2, hc₀.1, hc₀.2]
      show Sigma_3D (F_al (r * Real.cos θ, r * Real.sin θ), z_n) =
        τ_sum (θ, (-c₀ * (3 / 4 - r), z_n))
      rw [hFal_col r hr θ, (hSigma3D_bdry θ (c₀ * (3 / 4 - r)) ht_mem z_n hzn).2]
      ring_nf

  obtain ⟨η, hη, f_sum, hf_sum_reg, hf_sum_ov, hf_sum_quot, hf_sum_sub3⟩ :=
    rbg_aligned_chart_handle_gluing K₁ m₁ K₂ m₂ K_sum m_sum
      ε τ₁ τ₂ β_box τ_sum f₀ f₀' f₁ f₂ r_col c₀ V₁ V₂ ψ₁ ψ₂ Sigma_disk
      hε hT_sum hH₁ hH₂ hDisjHdl hDisj₁₂ hf₀'_reg hf₀'_sub
      hCore_half4 hf₀'_shift hf₀'_vac hτ_sum_core hChart

  set τ_sum' : ℝ × (ℝ × ℝ) → R3 :=
    fun p => τ_sum (p.1, (η * p.2.1, η * p.2.2))

  have hτ_sum'_tube : IsFramedTube K_sum m_sum τ_sum' :=
    hRescale K_sum m_sum τ_sum hT_sum η ⟨hη.1, by linarith [hη.2]⟩

  have hτ_sum'_sub_core : τ_sum' '' Set.prod Set.univ (openDisk2 1) ⊆ U_core := by
    rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
    have hw' : w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 := hw
    have hηw : (η * w.1, η * w.2) ∈ openDisk2 (1 / 8) := by
      show (η * w.1) ^ 2 + (η * w.2) ^ 2 < (1 / 8 : ℝ) ^ 2
      have hη_sq : η ^ 2 < (1 / 8 : ℝ) ^ 2 := by nlinarith [hη.1, hη.2]
      nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    exact hτ_sum_core θ (η * w.1, η * w.2) hηw

  have hτ_sum'_sub_supp : τ_sum' '' Set.prod Set.univ (openDisk2 1) ⊆ K_supp :=
    hτ_sum'_sub_core.trans hCore_sub

  have hτ_sum'_disj_tor : Disjoint (τ_sum' '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 :=
    Disjoint.mono hτ_sum'_sub_supp hTor hK_avoid

  have hSumHdl : HasRBGHandle K_sum m_sum τ_sum' f₀' f_sum :=
    ⟨hτ_sum'_tube, hτ_sum'_disj_tor, hf₀'_reg, hf_sum_reg, hf_sum_ov, hf_sum_quot⟩

  have hDisj_tubes_out :
      Disjoint (τ_sum' '' Set.prod Set.univ (openDisk2 1))
        (τ₂_ret '' Set.prod Set.univ (openDisk2 1)) :=
    Disjoint.mono_left hτ_sum'_sub_supp hDisj_K_ret

  have hDisj_hdl_out : Disjoint (f_sum '' handle2) (f₂_ret '' handle2) := by
    rw [Set.disjoint_left]
    intro y hy_sum hy_ret
    have hy_3 := hf_sum_sub3 hy_sum
    rcases hy_ret with ⟨p', ⟨hp'1, hp'2⟩, hp'_eq⟩
    have hp'2_sq : p'.2.1 ^ 2 + p'.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp'2
    let p_ret : (ℝ × ℝ) × (ℝ × ℝ) := (p'.1, ((1 / 16) * p'.2.1, (1 / 16) * p'.2.2))
    have hp_ret_mem : p_ret ∈ handle2 := by
      refine ⟨hp'1, ?_⟩
      show ((1 / 16 : ℝ) * p'.2.1) ^ 2 + ((1 / 16 : ℝ) * p'.2.2) ^ 2 < (1 / 2 : ℝ) ^ 2
      nlinarith [sq_nonneg p'.2.1, sq_nonneg p'.2.2]
    have hy_f₂_ret : f₂ p_ret = y := hp'_eq
    have hp'_fst_lt : p'.2.1 < 1 / 2 := by
      nlinarith [sq_nonneg (p'.2.1 - 1 / 2), sq_nonneg p'.2.2]
    rcases hy_3 with (hy_1 | hy_2_sub) | hy_core
    · exact Set.disjoint_left.mp hDisjHdl hy_1 ⟨p_ret, hp_ret_mem, hy_f₂_ret⟩
    · rcases hy_2_sub with ⟨p₂, ⟨hp₂1, hp₂2, hp₂_gt⟩, hp₂_eq⟩
      have hp₂_mem : p₂ ∈ handle2 := ⟨hp₂1, hp₂2⟩
      have hp₂_eq_ret : p₂ = p_ret :=
        hH₂.2.2.2.1.2.1 hp₂_mem hp_ret_mem (hp₂_eq.trans hy_f₂_ret.symm)
      have h_fst_eq : p₂.2.1 = (1 / 16 : ℝ) * p'.2.1 := by
        rw [hp₂_eq_ret]
      linarith
    · have hy_supp : y ∈ f₀ '' {q ∈ rbgHalf4 | q.1 ∈ K_supp} := by
        rcases hy_core with ⟨q, ⟨hq_half, hq_core⟩, hq_eq⟩
        exact ⟨q, ⟨hq_half, hCore_sub hq_core⟩, hq_eq⟩
      exact Set.disjoint_left.mp hDisj_f₀K_ret hy_supp ⟨p', ⟨hp'1, hp'2⟩, hp'_eq⟩

  have hf_sum_sub_supp :
      f_sum '' handle2 ⊆
        (f₁ '' handle2) ∪ (f₂ '' handle2) ∪ (f₀ '' {q ∈ rbgHalf4 | q.1 ∈ K_supp}) := by
    intro y hy
    rcases hf_sum_sub3 hy with (hy_1 | hy_2_sub) | hy_core
    · exact Or.inl (Or.inl hy_1)
    · rcases hy_2_sub with ⟨p₂, ⟨hp₂1, hp₂2, _⟩, rfl⟩
      exact Or.inl (Or.inr ⟨p₂, ⟨hp₂1, hp₂2⟩, rfl⟩)
    · rcases hy_core with ⟨q, ⟨hq_half, hq_core⟩, rfl⟩
      exact Or.inr ⟨q, ⟨hq_half, hCore_sub hq_core⟩, rfl⟩

  exact ⟨τ_sum', τ₂_ret, f₀', f_sum, f₂_ret, K_supp,
    hSumHdl, hH₂_ret', hDisj_tubes_out, hDisj_hdl_out,
    hK_comp, hK_avoid, hf₀'_eq, hf₀'_sub, hτ_sum'_sub_supp, hf_sum_sub_supp⟩


theorem rbg_annulus_chain_to_zero_trace (B_init G_init B_end G_end : Knot) (b_end : ℤ)
    (hB_trace : ZeroTraceEmbedsInR4 B_init)
    (hB_avoid : Disjoint (Set.range B_init.curve) rbgInitAvoid3)
    (hG_merid : IsStdMeridian G_init)
    (h_chain : RBGAnnulusChain B_init 0 G_init 0 B_end b_end G_end 0)
    (hG_far : ∀ θ : ℝ, 4 ≤ ‖G_end.curve θ‖) :
    ZeroTraceEmbedsInR4 G_end :=
by
  obtain ⟨hGauss, hShrink, hBirth, hExtract⟩ := rbg_annulus_gauss_shrink_birth_extract
  
  have collar_mem_rbgHalf4 :
      ∀ (x : R3) (s : ℝ), x ∉ rbgTorus3 → -1 < s → s < 0 → (x, s) ∈ rbgHalf4 := by
    intro x s hx hs_gt hs_lt
    refine ⟨hs_lt, fun u hu => ?_⟩
    by_contra h_le
    rw [not_lt] at h_le
    have hu_sq : u.1 ^ 2 + u.2 ^ 2 ≤ 1 := hu
    have hx2_sq : (x 2) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2),
        sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
    have hx2_abs : |x 2| ≤ 1 / 16 := by
      rw [abs_le]
      constructor <;> nlinarith
    have h_vert : s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) ≤ 1 / 16 := by
      nlinarith [sq_nonneg (x 0 - u.1), sq_nonneg (x 1 - u.2), sq_nonneg (x 2),
        sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2) - 1 / 16)]
    have hu_lo : (1007 / 1024 : ℝ) ≤ u.1 ^ 2 + u.2 ^ 2 := by
      linarith
    have h_dxy : (x 0 - u.1) ^ 2 + (x 1 - u.2) ^ 2 ≤ 1 / 256 := by
      nlinarith [sq_nonneg (x 2), sq_nonneg (s + 64 * (1 - u.1 ^ 2 - u.2 ^ 2))]
    have hx_lo : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
      nlinarith [sq_nonneg (u.1 + 8 * (x 0 - u.1)), sq_nonneg (u.2 + 8 * (x 1 - u.2))]
    have hx_hi : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (u.1 - 8 * (x 0 - u.1)), sq_nonneg (u.2 - 8 * (x 1 - u.2))]
    exact hx ⟨hx_lo, hx_hi, hx2_abs⟩
  
  have annulus_polar_decomp :
      ∀ z : ℝ × ℝ, 1 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2 →
        ∃ θ : ℝ, ∃ r ∈ Set.Ioo (1 : ℝ) 2, z = (r * Real.cos θ, r * Real.sin θ) := by
    intro z hz_lo hz_hi
    let c : ℂ := ⟨z.1, z.2⟩
    have hc_sq : ‖c‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      ring
    have hc_nonneg : 0 ≤ ‖c‖ := norm_nonneg c
    have hr_lo : 1 < ‖c‖ := by nlinarith
    have hr_hi : ‖c‖ < 2 := by nlinarith
    refine ⟨c.arg, ‖c‖, ⟨hr_lo, hr_hi⟩, ?_⟩
    ext
    · exact (Complex.norm_mul_cos_arg c).symm
    · exact (Complex.norm_mul_sin_arg c).symm
  
  have closed_subtube :
      ∀ τ : ℝ × (ℝ × ℝ) → R3, ContDiff ℝ (⊤ : ℕ∞) τ →
        IsClosed (τ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4))) ∧
        τ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4)) ⊆
          τ '' Set.prod Set.univ (openDisk2 1) := by
    intro τ hτ
    have hDiskComp : IsCompact (rbgClosedDisk2 (3 / 4)) := by
      apply IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Set.prod (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)))
      · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
      · intro w hw
        have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hw
        refine ⟨⟨by nlinarith [sq_nonneg w.2], by nlinarith [sq_nonneg w.2]⟩,
                ⟨by nlinarith [sq_nonneg w.1], by nlinarith [sq_nonneg w.1]⟩⟩
    have hComp : IsCompact (τ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4))) :=
      (isCompact_Icc.prod hDiskComp).image hτ.continuous
    refine ⟨hComp.isClosed, ?_⟩
    rintro _ ⟨⟨θ, w⟩, ⟨_, hw⟩, rfl⟩
    have hw' : w.1 ^ 2 + w.2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := hw
    exact ⟨(θ, w), ⟨ trivial, show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2 by nlinarith ⟩, rfl⟩
  have isClosed_rInTorus3 : IsClosed rInTorus3 := by
    have hc0 : Continuous (fun x : R3 => x 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
    have hc1 : Continuous (fun x : R3 => x 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
    have hc2 : Continuous (fun x : R3 => x 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    have h_rho : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) := (hc0.pow 2).add (hc1.pow 2)
    exact (isClosed_le continuous_const h_rho).inter
      ((isClosed_le h_rho continuous_const).inter (isClosed_le hc2.abs continuous_const))
  have range_sub_tube :
      ∀ {K : Knot} {m : ℤ} {τ : ℝ × (ℝ × ℝ) → R3},
        IsFramedTube K m τ → Set.range K.curve ⊆ τ '' Set.prod Set.univ (openDisk2 1) := by
    rintro K m τ hTube _ ⟨θ, rfl⟩
    rw [← hTube.2.2.1 θ]
    exact ⟨(θ, (0, 0)), ⟨trivial, show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2 by norm_num⟩, rfl⟩
  have shrink_hdl_sub :
      ∀ (f₂ : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ) {η : ℝ},
        η ∈ Set.Ioo (0 : ℝ) 1 →
        (fun p : (ℝ × ℝ) × (ℝ × ℝ) => f₂ (p.1, (η * p.2.1, η * p.2.2))) '' handle2 ⊆
          f₂ '' handle2 := by
    rintro f₂ η ⟨hη0, hη1⟩ _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    have hp2' : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp2
    refine ⟨(p.1, (η * p.2.1, η * p.2.2)), ⟨hp1, ?_⟩, rfl⟩
    show (η * p.2.1) ^ 2 + (η * p.2.2) ^ 2 < (1 / 2 : ℝ) ^ 2
    have hη_sq : η ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]
  
  have rbg_trace_iff :
      ∀ (B : Knot) (b : ℤ) (G : Knot) (g : ℤ),
        RBGTraceEmbedsInR4 B b G g ↔
          ∃ τ_B τ_G f₀ f_B f_G,
            HasRBGHandle B b τ_B f₀ f_B ∧
            HasRBGHandle G g τ_G f₀ f_G ∧
            Disjoint (τ_B '' Set.prod Set.univ (openDisk2 1))
              (τ_G '' Set.prod Set.univ (openDisk2 1)) ∧
            Disjoint (f_B '' handle2) (f_G '' handle2) := by
    intro B b G g
    constructor
    · rintro ⟨τ_B, τ_G, f₀, f_B, f_G, hTB, hTG, hDB_tor, hDG_tor, hDBG_tube,
        hf₀, hfB, hfG, hOv, hQB, hQG, hDBG_hdl⟩
      exact ⟨τ_B, τ_G, f₀, f_B, f_G,
        ⟨hTB, hDB_tor, hf₀, hfB, fun θ r hr w hw => (hOv θ r hr w hw).1, hQB⟩,
        ⟨hTG, hDG_tor, hf₀, hfG, fun θ r hr w hw => (hOv θ r hr w hw).2, hQG⟩,
        hDBG_tube, hDBG_hdl⟩
    · rintro ⟨τ_B, τ_G, f₀, f_B, f_G,
        ⟨hTB, hDB_tor, hf₀, hfB, hOvB, hQB⟩,
        ⟨hTG, hDG_tor, _, hfG, hOvG, hQG⟩,
        hDBG_tube, hDBG_hdl⟩
      exact ⟨τ_B, τ_G, f₀, f_B, f_G, hTB, hTG, hDB_tor, hDG_tor, hDBG_tube,
        hf₀, hfB, hfG, fun θ r hr w hw => ⟨hOvB θ r hr w hw, hOvG θ r hr w hw⟩,
        hQB, hQG, hDBG_hdl⟩
  have rbg_trace_symm :
      ∀ {B : Knot} {b : ℤ} {G : Knot} {g : ℤ},
        RBGTraceEmbedsInR4 B b G g → RBGTraceEmbedsInR4 G g B b := by
    intro B b G g h
    rw [rbg_trace_iff] at h ⊢
    rcases h with ⟨τ_B, τ_G, f₀, f_B, f_G, hB, hG, hDT, hDH⟩
    exact ⟨τ_G, τ_B, f₀, f_G, f_B, hG, hB, hDT.symm, hDH.symm⟩
  
  have passive_handle_preserve :
      ∀ {K : Knot} {m : ℤ} {τ : ℝ × (ℝ × ℝ) → R3}
        {f₀ f₀' : R3 × ℝ → R3 × ℝ} {f_pas : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ} {S : Set R3},
        HasRBGHandle K m τ f₀ f_pas →
        (ContDiffOn ℝ (⊤ : ℕ∞) f₀' rbgHalf4 ∧
          Set.InjOn f₀' rbgHalf4 ∧
          ∀ q ∈ rbgHalf4, DifferentiableAt ℝ f₀' q ∧ Function.Bijective (fderiv ℝ f₀' q)) →
        Disjoint (τ '' Set.prod Set.univ (openDisk2 1)) S →
        (∀ q ∈ rbgHalf4, q.1 ∉ S → -1 < q.2 → f₀' q = f₀ q) →
        f₀' '' rbgHalf4 ⊆ f₀ '' rbgHalf4 →
        HasRBGHandle K m τ f₀' f_pas := by
    rintro K m τ f₀ f₀' f_pas S ⟨hT, hTor, _, hf_pas, hOv, hQuot⟩ hf₀' hDisjS hEq hSub
    refine ⟨hT, hTor, hf₀', hf_pas, ?_, ?_⟩
    · intro θ r ⟨hr1, hr2⟩ w hw
      have hw1 : w ∈ openDisk2 1 := by
        have hw' : w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw
        show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2
        nlinarith
      have hx_mem : τ (θ, w) ∈ τ '' Set.prod Set.univ (openDisk2 1) :=
        ⟨(θ, w), ⟨trivial, hw1⟩, rfl⟩
      have hx_not_tor : τ (θ, w) ∉ rbgTorus3 := Set.disjoint_left.mp hTor hx_mem
      have hx_not_S : τ (θ, w) ∉ S := Set.disjoint_left.mp hDisjS hx_mem
      have hq_mem : (τ (θ, w), 1 - r) ∈ rbgHalf4 :=
        collar_mem_rbgHalf4 (τ (θ, w)) (1 - r) hx_not_tor (by linarith) (by linarith)
      rw [hEq (τ (θ, w), 1 - r) hq_mem hx_not_S (by linarith)]
      exact hOv θ r ⟨hr1, hr2⟩ w hw
    · intro q hq p hp hfp
      obtain ⟨q₀, hq₀, hfq₀⟩ := hSub ⟨q, hq, rfl⟩
      exact hQuot q₀ hq₀ p hp (hfq₀.trans hfp)
  have collar_point_eq :
      ∀ {K : Knot} {m : ℤ} {τ : ℝ × (ℝ × ℝ) → R3}
        {f₀ : R3 × ℝ → R3 × ℝ} {f_pas : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ}
        {q : R3 × ℝ} {p : (ℝ × ℝ) × (ℝ × ℝ)},
        HasRBGHandle K m τ f₀ f_pas →
        q ∈ rbgHalf4 → p ∈ handle2 → f₀ q = f_pas p →
        ∃ θ : ℝ, ∃ r ∈ Set.Ioo (1 : ℝ) 2, p.2 ∈ openDisk2 (1 / 2) ∧ q = (τ (θ, p.2), 1 - r) := by
    rintro K m τ f₀ f_pas q p ⟨_, hTor, hf₀, _, hOv, hQuot⟩ hq ⟨hp1, hp2⟩ hfp
    have h_gt1 : 1 < p.1.1 ^ 2 + p.1.2 ^ 2 := hQuot q hq p ⟨hp1, hp2⟩ hfp
    have h_lt4 : p.1.1 ^ 2 + p.1.2 ^ 2 < 2 ^ 2 := hp1
    obtain ⟨θ, r, hr, hp1_eq⟩ := annulus_polar_decomp p.1 h_gt1 h_lt4
    have hp_eq : p = ((r * Real.cos θ, r * Real.sin θ), p.2) := Prod.ext hp1_eq rfl
    have hw1 : p.2 ∈ openDisk2 1 := by
      have hw' : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp2
      show p.2.1 ^ 2 + p.2.2 ^ 2 < 1 ^ 2
      nlinarith
    have hx_not_tor : τ (θ, p.2) ∉ rbgTorus3 :=
      Set.disjoint_left.mp hTor ⟨(θ, p.2), ⟨trivial, hw1⟩, rfl⟩
    have hq'_mem : (τ (θ, p.2), 1 - r) ∈ rbgHalf4 :=
      collar_mem_rbgHalf4 (τ (θ, p.2)) (1 - r) hx_not_tor (by linarith [hr.2]) (by linarith [hr.1])
    have h_ov_eq : f_pas p = f₀ (τ (θ, p.2), 1 - r) := by
      rw [hp_eq]
      exact hOv θ r hr p.2 hp2
    exact ⟨θ, r, hr, hp2, hf₀.2.1 hq hq'_mem (hfp.trans h_ov_eq)⟩
  have disjoint_deep_pocket_from_passive :
      ∀ {K : Knot} {m : ℤ} {τ : ℝ × (ℝ × ℝ) → R3}
        {f₀ : R3 × ℝ → R3 × ℝ} {f_pas : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ} {F_new : Set (R3 × ℝ)},
        HasRBGHandle K m τ f₀ f_pas →
        F_new ⊆ f₀ '' {q ∈ rbgHalf4 | q.2 < -1} →
        Disjoint F_new (f_pas '' handle2) := by
    rintro K m τ f₀ f_pas F_new hPas hSub
    rw [Set.disjoint_left]
    rintro y hy_new ⟨p, hp, rfl⟩
    obtain ⟨q, ⟨hq_mem, hq_lt⟩, hfq⟩ := hSub hy_new
    obtain ⟨θ, r, hr, _, hq_eq⟩ := collar_point_eq hPas hq_mem hp hfq
    have hq2 : q.2 = 1 - r := congrArg Prod.snd hq_eq
    linarith [hr.2]
  have disjoint_active_pocket_from_passive :
      ∀ {K : Knot} {m : ℤ} {τ : ℝ × (ℝ × ℝ) → R3}
        {f₀ : R3 × ℝ → R3 × ℝ} {f_pas : (ℝ × ℝ) × (ℝ × ℝ) → R3 × ℝ}
        {F_new F_old : Set (R3 × ℝ)} {S : Set R3},
        HasRBGHandle K m τ f₀ f_pas →
        Disjoint (τ '' Set.prod Set.univ (openDisk2 1)) S →
        Disjoint F_old (f_pas '' handle2) →
        F_new ⊆ F_old ∪ f₀ '' {q ∈ rbgHalf4 | q.1 ∈ S} →
        Disjoint F_new (f_pas '' handle2) := by
    rintro K m τ f₀ f_pas F_new F_old S hPas hDisjS hDisjOld hSub
    rw [Set.disjoint_left]
    rintro y hy_new hp_img
    rcases hSub hy_new with hy_old | ⟨q, ⟨hq_mem, hq_in_S⟩, rfl⟩
    · exact Set.disjoint_left.mp hDisjOld hy_old hp_img
    · rcases hp_img with ⟨p, hp, hfp⟩
      obtain ⟨θ, r, _, hp2, hq_eq⟩ := collar_point_eq hPas hq_mem hp hfp.symm
      have hw1 : p.2 ∈ openDisk2 1 := by
        have hw' : p.2.1 ^ 2 + p.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hp2
        show p.2.1 ^ 2 + p.2.2 ^ 2 < 1 ^ 2
        nlinarith
      have hq1_in_tube : q.1 ∈ τ '' Set.prod Set.univ (openDisk2 1) := by
        rw [congrArg Prod.fst hq_eq]
        exact ⟨(θ, p.2), ⟨trivial, hw1⟩, rfl⟩
      exact Set.disjoint_left.mp hDisjS hq1_in_tube hq_in_S
  have band_tubes_props :
      ∀ {K₁ : Knot} {m₁ : ℤ} {K₂ : Knot} {m₂ : ℤ} {K_sum : Knot} {m_sum : ℤ}
        {avoid : Set R3} {τ₁ τ₂ τ_sum : ℝ × (ℝ × ℝ) → R3},
        IsRBGBandSumTubes K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum →
        IsFramedTube K₁ m₁ τ₁ ∧
        IsFramedTube K₂ m₂ τ₂ ∧
        Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
          (τ₂ '' Set.prod Set.univ (openDisk2 1)) ∧
        Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) avoid ∧
        Disjoint (τ₂ '' Set.prod Set.univ (openDisk2 1)) avoid := by
    rintro K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
      ⟨_, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _,
        hT₁, hT₂, _, hDisj₁₂, hAv₁, hAv₂, _⟩
    exact ⟨hT₁, hT₂, hDisj₁₂, hAv₁, hAv₂⟩
  
  have step_preserves :
      ∀ {B₁ : Knot} {b₁ : ℤ} {G₁ : Knot} {g₁ : ℤ}
        {B₂ : Knot} {b₂ : ℤ} {G₂ : Knot} {g₂ : ℤ},
        RBGAnnulusStep B₁ b₁ G₁ g₁ B₂ b₂ G₂ g₂ →
        RBGTraceEmbedsInR4 B₁ b₁ G₁ g₁ →
        RBGTraceEmbedsInR4 B₂ b₂ G₂ g₂ := by
    intro B₁ b₁ G₁ g₁ B₂ b₂ G₂ g₂ hStep hCur
    cases hStep with
    | isotopy B₂ G₂ Ψ hFix hB hG =>
        exact rbg_annulus_isotopy_preserves_trace hGauss B₁ b₁ G₁ g₁ B₂ G₂ Ψ hFix hB hG hCur
    | slide_G_over_B G₂ g₂ hBand =>
        have hCurSwap := rbg_trace_symm hCur
        rw [rbg_trace_iff] at hCurSwap
        rcases hCurSwap with ⟨τ_G₀, τ_B₀, f₀, f_G₀, f_B₀, hG₀, hB₀, _, hDisjHdl₀⟩
        rcases hBand with ⟨τ₁, τ₂, τ_sum, hTubes⟩
        obtain ⟨hT₁, hT₂, hDisj₁₂, hAv₁, hAv₂⟩ := band_tubes_props hTubes
        obtain ⟨hC₁_closed, hC₁_sub⟩ := closed_subtube τ₁ hT₁.1
        obtain ⟨hC₂_closed, hC₂_sub⟩ := closed_subtube τ₂ hT₂.1
        have hB_disj_C₁ :
            Disjoint (Set.range B₁.curve)
              (τ₁ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4))) :=
          Disjoint.mono (range_sub_tube hT₂) hC₁_sub hDisj₁₂.symm
        obtain ⟨η_B, hη_B, hB₁, hB₁_disj_C₁⟩ :=
          hShrink B₁ b₁ τ_B₀ f₀ f_B₀ _ hB₀ hC₁_closed hB_disj_C₁
        set τ_B₁ := fun p : ℝ × (ℝ × ℝ) => τ_B₀ (p.1, (η_B * p.2.1, η_B * p.2.2))
        set f_B₁ := fun p : (ℝ × ℝ) × (ℝ × ℝ) => f_B₀ (p.1, (η_B * p.2.1, η_B * p.2.2))
        have hDisjHdl₁ : Disjoint (f_G₀ '' handle2) (f_B₁ '' handle2) :=
          Disjoint.mono_right (shrink_hdl_sub f_B₀ hη_B) hDisjHdl₀
        
        obtain ⟨f₀_1, f_G₁, hG₁_hdl, hf₀_1_eq, hf₀_1_img, hf_G₁_sub⟩ :=
          rbg_annulus_align_framed_tube hGauss G₁ g₁ τ_G₀ τ₁ f₀ f_G₀ hG₀ hT₁ hAv₁
        have hB₁_hdl_1 : HasRBGHandle B₁ b₁ τ_B₁ f₀_1 f_B₁ :=
          passive_handle_preserve hB₁ hG₁_hdl.2.2.1 hB₁_disj_C₁
            (fun q hq hqS _ => hf₀_1_eq q hq hqS) hf₀_1_img.subset
        have hDisjHdl₂ : Disjoint (f_G₁ '' handle2) (f_B₁ '' handle2) :=
          Disjoint.mono_left hf_G₁_sub hDisjHdl₁
        
        obtain ⟨f₀_2, f_B₂, hB₂_hdl, hf₀_2_eq, hf₀_2_img, hf_B₂_sub⟩ :=
          rbg_annulus_align_framed_tube hGauss B₁ b₁ τ_B₁ τ₂ f₀_1 f_B₁ hB₁_hdl_1 hT₂ hAv₂
        have hτ₁_disj_C₂ :
            Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1))
              (τ₂ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4))) :=
          Disjoint.mono_right hC₂_sub hDisj₁₂
        have hG₁_hdl_2 : HasRBGHandle G₁ g₁ τ₁ f₀_2 f_G₁ :=
          passive_handle_preserve hG₁_hdl hB₂_hdl.2.2.1 hτ₁_disj_C₂
            (fun q hq hqS _ => hf₀_2_eq q hq hqS) hf₀_2_img.subset
        have hDisjHdl₃ : Disjoint (f_G₁ '' handle2) (f_B₂ '' handle2) :=
          Disjoint.mono_right hf_B₂_sub hDisjHdl₂
        
        obtain ⟨τ_sum', τ₂_ret, f₀_3, f_sum, f₂_ret, _, hSumHdl, hRetHdl, hDT_out, hDH_out, _⟩ :=
          rbg_annulus_band_sum_aligned hGauss G₁ g₁ B₁ b₁ G₂ g₂ rbgTorus3
            τ₁ τ₂ τ_sum f₀_2 f_G₁ f_B₂ hTubes Set.Subset.rfl hG₁_hdl_2 hB₂_hdl hDisjHdl₃
        apply rbg_trace_symm
        rw [rbg_trace_iff]
        exact ⟨τ_sum', τ₂_ret, f₀_3, f_sum, f₂_ret, hSumHdl, hRetHdl, hDT_out, hDH_out⟩
    | slide_B_over_R B₂ b₂ R_in hAvoidB hAvoidG hRin hBand =>
        rw [rbg_trace_iff] at hCur
        rcases hCur with ⟨τ_B₀, τ_G₀, f₀, f_B₀, f_G₀, hB₀, hG₀, _, hDisjBG₀⟩
        
        obtain ⟨η_B, hη_B, hB₁_0, hB₁_disj_Rin⟩ :=
          hShrink B₁ b₁ τ_B₀ f₀ f_B₀ rInTorus3 hB₀ isClosed_rInTorus3 hAvoidB
        set τ_B₁ := fun p : ℝ × (ℝ × ℝ) => τ_B₀ (p.1, (η_B * p.2.1, η_B * p.2.2))
        set f_B₁ := fun p : (ℝ × ℝ) × (ℝ × ℝ) => f_B₀ (p.1, (η_B * p.2.1, η_B * p.2.2))
        obtain ⟨η_G, hη_G, hG₁_0, hG₁_disj_Rin⟩ :=
          hShrink G₁ g₁ τ_G₀ f₀ f_G₀ rInTorus3 hG₀ isClosed_rInTorus3 hAvoidG
        set τ_G₁ := fun p : ℝ × (ℝ × ℝ) => τ_G₀ (p.1, (η_G * p.2.1, η_G * p.2.2))
        set f_G₁ := fun p : (ℝ × ℝ) × (ℝ × ℝ) => f_G₀ (p.1, (η_G * p.2.1, η_G * p.2.2))
        have hDisjBG₁ : Disjoint (f_B₁ '' handle2) (f_G₁ '' handle2) :=
          Disjoint.mono (shrink_hdl_sub f_B₀ hη_B) (shrink_hdl_sub f_G₀ hη_G) hDisjBG₀
        
        obtain ⟨τ_Rin₀, f₀_1, f_Rin₀, hRin₀_hdl, _, hf₀_1_eq, hf₀_1_sub, hf_Rin₀_sub⟩ :=
          rbg_annulus_inner_longitude_birth R_in f₀ hRin hB₀.2.2.1
        have hB₁_1 : HasRBGHandle B₁ b₁ τ_B₁ f₀_1 f_B₁ :=
          passive_handle_preserve hB₁_0 hRin₀_hdl.2.2.1
            (hB₁_disj_Rin.union_right hB₁_0.2.1) hf₀_1_eq hf₀_1_sub
        have hG₁_1 : HasRBGHandle G₁ g₁ τ_G₁ f₀_1 f_G₁ :=
          passive_handle_preserve hG₁_0 hRin₀_hdl.2.2.1
            (hG₁_disj_Rin.union_right hG₁_0.2.1) hf₀_1_eq hf₀_1_sub
        have hDisj_BR₀ : Disjoint (f_B₁ '' handle2) (f_Rin₀ '' handle2) :=
          (disjoint_deep_pocket_from_passive hB₁_0 hf_Rin₀_sub).symm
        have hDisj_RG₀ : Disjoint (f_Rin₀ '' handle2) (f_G₁ '' handle2) :=
          disjoint_deep_pocket_from_passive hG₁_0 hf_Rin₀_sub
        
        rcases hBand with ⟨τ₁, τ₂, τ_sum, hTubes⟩
        obtain ⟨hT₁, hT₂, hDisj₁₂, hAv₁, hAv₂⟩ := band_tubes_props hTubes
        have hAv₁_tor : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 :=
          Disjoint.mono_right Set.subset_union_left hAv₁
        have hAv₂_tor : Disjoint (τ₂ '' Set.prod Set.univ (openDisk2 1)) rbgTorus3 :=
          Disjoint.mono_right Set.subset_union_left hAv₂
        have hAv₁_G : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) (Set.range G₁.curve) :=
          Disjoint.mono_right Set.subset_union_right hAv₁
        have hAv₂_G : Disjoint (τ₂ '' Set.prod Set.univ (openDisk2 1)) (Set.range G₁.curve) :=
          Disjoint.mono_right Set.subset_union_right hAv₂
        obtain ⟨hC₁_closed, hC₁_sub⟩ := closed_subtube τ₁ hT₁.1
        obtain ⟨hC₂_closed, hC₂_sub⟩ := closed_subtube τ₂ hT₂.1
        set C₁ := τ₁ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4))
        set C₂ := τ₂ '' Set.prod (Set.Icc 0 (2 * Real.pi)) (rbgClosedDisk2 (3 / 4))
        
        have hRin_disj_C₁ : Disjoint (Set.range R_in.curve) C₁ :=
          Disjoint.mono (range_sub_tube hT₂) hC₁_sub hDisj₁₂.symm
        obtain ⟨η_R, hη_R, hRin₁_1, hRin₁_disj_C₁⟩ :=
          hShrink R_in 0 τ_Rin₀ f₀_1 f_Rin₀ C₁ hRin₀_hdl hC₁_closed hRin_disj_C₁
        set τ_Rin₁ := fun p : ℝ × (ℝ × ℝ) => τ_Rin₀ (p.1, (η_R * p.2.1, η_R * p.2.2))
        set f_Rin₁ := fun p : (ℝ × ℝ) × (ℝ × ℝ) => f_Rin₀ (p.1, (η_R * p.2.1, η_R * p.2.2))
        have hG_disj_C₁₂ : Disjoint (Set.range G₁.curve) (C₁ ∪ C₂) :=
          (Disjoint.mono_right hC₁_sub hAv₁_G.symm).union_right
            (Disjoint.mono_right hC₂_sub hAv₂_G.symm)
        obtain ⟨η_G₂, hη_G₂, hG₂_1, hG₂_disj_C₁₂⟩ :=
          hShrink G₁ g₁ τ_G₁ f₀_1 f_G₁ (C₁ ∪ C₂) hG₁_1 (hC₁_closed.union hC₂_closed) hG_disj_C₁₂
        set τ_G₂ := fun p : ℝ × (ℝ × ℝ) => τ_G₁ (p.1, (η_G₂ * p.2.1, η_G₂ * p.2.2))
        set f_G₂ := fun p : (ℝ × ℝ) × (ℝ × ℝ) => f_G₁ (p.1, (η_G₂ * p.2.1, η_G₂ * p.2.2))
        have hG₂_disj_C₁ : Disjoint (τ_G₂ '' Set.prod Set.univ (openDisk2 1)) C₁ :=
          Disjoint.mono_right Set.subset_union_left hG₂_disj_C₁₂
        have hG₂_disj_C₂ : Disjoint (τ_G₂ '' Set.prod Set.univ (openDisk2 1)) C₂ :=
          Disjoint.mono_right Set.subset_union_right hG₂_disj_C₁₂
        have hDisj_BR₁ : Disjoint (f_B₁ '' handle2) (f_Rin₁ '' handle2) :=
          Disjoint.mono_right (shrink_hdl_sub f_Rin₀ hη_R) hDisj_BR₀
        have hDisj_BG₂ : Disjoint (f_B₁ '' handle2) (f_G₂ '' handle2) :=
          Disjoint.mono_right (shrink_hdl_sub f_G₁ hη_G₂) hDisjBG₁
        have hDisj_RG₂ : Disjoint (f_Rin₁ '' handle2) (f_G₂ '' handle2) :=
          Disjoint.mono (shrink_hdl_sub f_Rin₀ hη_R) (shrink_hdl_sub f_G₁ hη_G₂) hDisj_RG₀
        
        obtain ⟨f₀_2, f_B₂, hB₂_2, hf₀_2_eq, hf₀_2_img, hf_B₂_sub⟩ :=
          rbg_annulus_align_framed_tube hGauss B₁ b₁ τ_B₁ τ₁ f₀_1 f_B₁ hB₁_1 hT₁ hAv₁_tor
        have hRin₁_2 : HasRBGHandle R_in 0 τ_Rin₁ f₀_2 f_Rin₁ :=
          passive_handle_preserve hRin₁_1 hB₂_2.2.2.1 hRin₁_disj_C₁
            (fun q hq hqS _ => hf₀_2_eq q hq hqS) hf₀_2_img.subset
        have hG₂_2 : HasRBGHandle G₁ g₁ τ_G₂ f₀_2 f_G₂ :=
          passive_handle_preserve hG₂_1 hB₂_2.2.2.1 hG₂_disj_C₁
            (fun q hq hqS _ => hf₀_2_eq q hq hqS) hf₀_2_img.subset
        
        obtain ⟨f₀_3, f_Rin₂, hRin₂_3, hf₀_3_eq, hf₀_3_img, hf_Rin₂_sub⟩ :=
          rbg_annulus_align_framed_tube hGauss R_in 0 τ_Rin₁ τ₂ f₀_2 f_Rin₁ hRin₁_2 hT₂ hAv₂_tor
        have hτ₁_disj_C₂ : Disjoint (τ₁ '' Set.prod Set.univ (openDisk2 1)) C₂ :=
          Disjoint.mono_right hC₂_sub hDisj₁₂
        have hB₂_3 : HasRBGHandle B₁ b₁ τ₁ f₀_3 f_B₂ :=
          passive_handle_preserve hB₂_2 hRin₂_3.2.2.1 hτ₁_disj_C₂
            (fun q hq hqS _ => hf₀_3_eq q hq hqS) hf₀_3_img.subset
        have hG₂_3 : HasRBGHandle G₁ g₁ τ_G₂ f₀_3 f_G₂ :=
          passive_handle_preserve hG₂_2 hRin₂_3.2.2.1 hG₂_disj_C₂
            (fun q hq hqS _ => hf₀_3_eq q hq hqS) hf₀_3_img.subset
        have hDisj_BR₂ : Disjoint (f_B₂ '' handle2) (f_Rin₂ '' handle2) :=
          Disjoint.mono hf_B₂_sub hf_Rin₂_sub hDisj_BR₁
        
        obtain ⟨τ_B_out, _, f₀_4, f_B_out, _, K_supp,
            hB_out_hdl, _, _, _, hK_comp, hK_avoid, hf₀_4_eq, hf₀_4_sub,
            hτ_B_out_sub, hf_B_out_sub⟩ :=
          rbg_annulus_band_sum_aligned hGauss B₁ b₁ R_in 0 B₂ b₂
            (rbgTorus3 ∪ Set.range G₁.curve) τ₁ τ₂ τ_sum f₀_3 f_B₂ f_Rin₂
            hTubes Set.subset_union_left hB₂_3 hRin₂_3 hDisj_BR₂
        
        have hG_disj_K : Disjoint (Set.range G₁.curve) K_supp :=
          (Disjoint.mono_right Set.subset_union_right hK_avoid).symm
        obtain ⟨η_G₃, hη_G₃, hG₃_3, hG₃_disj_K⟩ :=
          hShrink G₁ g₁ τ_G₂ f₀_3 f_G₂ K_supp hG₂_3 hK_comp.isClosed hG_disj_K
        set τ_G₃ := fun p : ℝ × (ℝ × ℝ) => τ_G₂ (p.1, (η_G₃ * p.2.1, η_G₃ * p.2.2))
        set f_G₃ := fun p : (ℝ × ℝ) × (ℝ × ℝ) => f_G₂ (p.1, (η_G₃ * p.2.1, η_G₃ * p.2.2))
        have hG₃_4 : HasRBGHandle G₁ g₁ τ_G₃ f₀_4 f_G₃ :=
          passive_handle_preserve hG₃_3 hB_out_hdl.2.2.1 hG₃_disj_K
            (fun q hq hqS _ => hf₀_4_eq q hq hqS) hf₀_4_sub
        have hDisj_out_tube :
            Disjoint (τ_B_out '' Set.prod Set.univ (openDisk2 1))
              (τ_G₃ '' Set.prod Set.univ (openDisk2 1)) :=
          Disjoint.mono_left hτ_B_out_sub hG₃_disj_K.symm
        have hDisj_old_G₃ :
            Disjoint ((f_B₂ '' handle2) ∪ (f_Rin₂ '' handle2)) (f_G₃ '' handle2) :=
          (Disjoint.mono hf_B₂_sub (shrink_hdl_sub f_G₂ hη_G₃) hDisj_BG₂).union_left
            (Disjoint.mono hf_Rin₂_sub (shrink_hdl_sub f_G₂ hη_G₃) hDisj_RG₂)
        have hDisj_out_hdl : Disjoint (f_B_out '' handle2) (f_G₃ '' handle2) :=
          disjoint_active_pocket_from_passive hG₃_3 hG₃_disj_K hDisj_old_G₃ hf_B_out_sub
        rw [rbg_trace_iff]
        exact ⟨τ_B_out, τ_G₃, f₀_4, f_B_out, f_G₃,
          hB_out_hdl, hG₃_4, hDisj_out_tube, hDisj_out_hdl⟩
  
  have chain_preserves :
      ∀ {B₁ : Knot} {b₁ : ℤ} {G₁ : Knot} {g₁ : ℤ}
        {B₂ : Knot} {b₂ : ℤ} {G₂ : Knot} {g₂ : ℤ},
        RBGAnnulusChain B₁ b₁ G₁ g₁ B₂ b₂ G₂ g₂ →
        RBGTraceEmbedsInR4 B₁ b₁ G₁ g₁ →
        RBGTraceEmbedsInR4 B₂ b₂ G₂ g₂ := by
    intro B₁ b₁ G₁ g₁ B₂ b₂ G₂ g₂ hC
    induction hC with
    | refl => exact id
    | step _ _ _ _ _ _ _ _ _ _ _ _ hSt _ ih =>
        intro h0
        exact ih (step_preserves hSt h0)
  have hInit : RBGTraceEmbedsInR4 B_init 0 G_init 0 :=
    hBirth B_init G_init hB_trace hB_avoid hG_merid
  have hFinal : RBGTraceEmbedsInR4 B_end b_end G_end 0 :=
    chain_preserves h_chain hInit
  exact hExtract B_end G_end b_end hFinal hG_far


theorem supported_solid_torus_section_isotopy (r₀ : ℝ) (Φ : OpenPartialHomeomorph R3 R3)
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4) (hΦ_src : Φ.source = solidTorus r₀)
    (hΦ_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ Φ.source)
    (hΦ_symm_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ.symm Φ.target)
    (r₁ : ℝ) (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ r₀) :
    ∃ δ_sec : ℝ,
      0 < δ_sec ∧
      ∀ ξ : ℝ → ℝ × ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ξ →
        (∀ θ : ℝ, ξ (θ + 2 * Real.pi) = ξ θ) →
        (∀ θ : ℝ, |(ξ θ).1| ≤ δ_sec ∧ |(ξ θ).2| ≤ δ_sec) →
        ∃ Ψ : AmbientIsotopy,
          (∀ t : ℝ, ∀ x : R3, x ∉ Φ '' solidTorus r₁ → Ψ.H t x = x) ∧
          Ψ.H 1 '' (Φ '' stdUnitCircle) = Φ '' torusSectionSet ξ :=
by
  classical
  
  
  
  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hmk_eta : ∀ u : R3, BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
    intro u
    ext i
    fin_cases i <;> rfl
  have hcoord_sm : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun u : R3 => u i) := by
    intro i
    exact ((ContinuousLinearMap.proj i).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).contDiff
  have hcoord_cont : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
    fun i => (hcoord_sm i).continuous
  have hmkR3_sm : ∀ {S : Set (ℝ × R3)} {f₀ f₁ f₂ : ℝ × R3 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) f₀ S →
      ContDiffOn ℝ (⊤ : ℕ∞) f₁ S →
      ContDiffOn ℝ (⊤ : ℕ∞) f₂ S →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => BraidClosure.mkR3 (f₀ p) (f₁ p) (f₂ p)) S := by
    intro S f₀ f₁ f₂ hf₀ hf₁ hf₂
    let g : ℝ × R3 → Fin 3 → ℝ := fun p i =>
      if i.val = 0 then f₀ p else if i.val = 1 then f₁ p else f₂ p
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) g S := by
      rw [contDiffOn_pi]
      intro i
      fin_cases i
      · exact hf₀
      · exact hf₁
      · exact hf₂
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn hg

  
  
  
  let eta1 : ℝ → ℝ := fun x =>
    Real.smoothTransition (4 * x + 3) * Real.smoothTransition (3 - 4 * x)
  let shift : ℝ → ℝ → ℝ := fun c x => x + c * eta1 x
  have heta1_sm : ContDiff ℝ (⊤ : ℕ∞) eta1 := by
    dsimp [eta1]
    exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have heta1_bounds : ∀ x : ℝ, 0 ≤ eta1 x ∧ eta1 x ≤ 1 := by
    intro x
    dsimp [eta1]
    have h1 := Real.smoothTransition.nonneg (4 * x + 3)
    have h2 := Real.smoothTransition.le_one (4 * x + 3)
    have h3 := Real.smoothTransition.nonneg (3 - 4 * x)
    have h4 := Real.smoothTransition.le_one (3 - 4 * x)
    exact ⟨mul_nonneg h1 h3, by nlinarith⟩
  have heta1_one : ∀ x : ℝ, |x| ≤ 1 / 2 → eta1 x = 1 := by
    intro x hx
    rw [abs_le] at hx
    dsimp [eta1]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  have heta1_zero : ∀ x : ℝ, 3 / 4 ≤ |x| → eta1 x = 0 := by
    intro x hx
    dsimp [eta1]
    rcases le_abs.mp hx with hpos | hneg
    · have h0 : Real.smoothTransition (3 - 4 * x) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h0, mul_zero]
    · have h0 : Real.smoothTransition (4 * x + 3) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h0, zero_mul]

  have hderiv_eta1_cont : Continuous (fun x : ℝ => |deriv eta1 x|) :=
    continuous_abs.comp (heta1_sm.continuous_deriv (by simp))
  obtain ⟨x_max, _, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn (⟨0, by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty)
      hderiv_eta1_cont.continuousOn
  let M_eta : ℝ := 1 + |deriv eta1 x_max|
  have hM_ge_one : 1 ≤ M_eta := by
    dsimp [M_eta]
    linarith [abs_nonneg (deriv eta1 x_max)]
  have hM_pos : 0 < M_eta := by linarith
  have hderiv_eta1_le : ∀ x : ℝ, |deriv eta1 x| ≤ M_eta := by
    intro x
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · have hle : |deriv eta1 x| ≤ |deriv eta1 x_max| := hx_max hx
      dsimp [M_eta]
      linarith
    · have hx_gt : 1 < |x| := by
        by_contra hle
        exact hx (abs_le.mp (le_of_not_gt hle))
      have h_open : IsOpen {z : ℝ | 3 / 4 < |z|} :=
        isOpen_lt continuous_const continuous_abs
      have hev : eta1 =ᶠ[nhds x] (fun _ : ℝ => (0 : ℝ)) :=
        Filter.eventuallyEq_of_mem (h_open.mem_nhds (show 3 / 4 < |x| by linarith))
          (fun z hz => heta1_zero z (le_of_lt hz))
      have hd0 : deriv eta1 x = 0 := by
        rw [hev.deriv_eq, deriv_const]
      rw [hd0, abs_zero]
      linarith

  let δ₀ : ℝ := 1 / (2 * M_eta)
  have hδ₀_pos : 0 < δ₀ := div_pos one_pos (by linarith)
  have hδ₀_le_half : δ₀ ≤ 1 / 2 := by
    dsimp [δ₀]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hδ₀_mul : δ₀ * M_eta = 1 / 2 := by
    dsimp [δ₀]
    field_simp [hM_pos.ne']

  have heta1_diff : Differentiable ℝ eta1 := heta1_sm.differentiable (by simp)
  have hshift_hasDeriv : ∀ c x : ℝ, HasDerivAt (shift c) (1 + c * deriv eta1 x) x := by
    intro c x
    dsimp [shift]
    exact (hasDerivAt_id x).add (((heta1_diff x).hasDerivAt).const_mul c)
  have hshift_deriv_pos : ∀ c x : ℝ, |c| < (3 / 2) * δ₀ → 1 / 4 < 1 + c * deriv eta1 x := by
    intro c x hc
    have hprod : |c * deriv eta1 x| < 3 / 4 := by
      calc |c * deriv eta1 x| = |c| * |deriv eta1 x| := abs_mul c _
        _ ≤ |c| * M_eta := mul_le_mul_of_nonneg_left (hderiv_eta1_le x) (abs_nonneg c)
        _ < ((3 / 2) * δ₀) * M_eta := mul_lt_mul_of_pos_right hc hM_pos
        _ = (3 / 2) * (δ₀ * M_eta) := by ring
        _ = 3 / 4 := by rw [hδ₀_mul]; norm_num
    have hlow := (abs_lt.mp hprod).1
    linarith
  have hshift_mono : ∀ c : ℝ, |c| < (3 / 2) * δ₀ → StrictMono (shift c) := by
    intro c hc
    refine strictMono_of_deriv_pos (fun x => ?_)
    rw [(hshift_hasDeriv c x).deriv]
    linarith [hshift_deriv_pos c x hc]
  have hshift_out : ∀ c x : ℝ, 3 / 4 ≤ |x| → shift c x = x := by
    intro c x hx
    dsimp [shift]
    rw [heta1_zero x hx, mul_zero, add_zero]
  have hshift_surj : ∀ c : ℝ, |c| < (3 / 2) * δ₀ → Function.Surjective (shift c) := by
    intro c hc y
    let B : ℝ := |y| + 1
    have hB_ge : 3 / 4 ≤ B := by dsimp [B]; linarith [abs_nonneg y]
    have hnegB : shift c (-B) = -B := by
      apply hshift_out
      rw [abs_neg, abs_of_pos (by linarith)]
      exact hB_ge
    have hposB : shift c B = B := by
      apply hshift_out
      rw [abs_of_pos (by linarith)]
      exact hB_ge
    have hcont : ContinuousOn (shift c) (Set.Icc (-B) B) :=
      (continuous_id.add (continuous_const.mul heta1_sm.continuous)).continuousOn
    have hy_mem : y ∈ Set.Icc (shift c (-B)) (shift c B) := by
      rw [hnegB, hposB]
      dsimp [B]
      exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -B ≤ B) hcont hy_mem
    exact ⟨x, hx⟩

  let σ_inv : ℝ → ℝ → ℝ := fun c y =>
    if h : |c| < (3 / 2) * δ₀ then Function.surjInv (hshift_surj c h) y else y
  have hσ_right : ∀ c y : ℝ, |c| < (3 / 2) * δ₀ → shift c (σ_inv c y) = y := by
    intro c y hc
    dsimp [σ_inv]
    rw [dif_pos hc]
    exact Function.surjInv_eq (hshift_surj c hc) y
  have hσ_left : ∀ c x : ℝ, |c| < (3 / 2) * δ₀ → σ_inv c (shift c x) = x := by
    intro c x hc
    exact (hshift_mono c hc).injective (hσ_right c (shift c x) hc)
  have hc_lt_of_le : ∀ c : ℝ, |c| ≤ δ₀ → |c| < (3 / 2) * δ₀ := by
    intro c hc
    linarith
  have hσ_out : ∀ c y : ℝ, |c| ≤ δ₀ → 3 / 4 ≤ |y| → σ_inv c y = y := by
    intro c y hc hy
    calc σ_inv c y = σ_inv c (shift c y) := by rw [hshift_out c y hy]
      _ = y := hσ_left c y (hc_lt_of_le c hc)
  have hshift_in : ∀ c x : ℝ, |c| ≤ δ₀ → |x| < 3 / 4 → |shift c x| < 3 / 4 := by
    intro c x hc hx
    have hlt := hc_lt_of_le c hc
    rw [abs_lt] at hx ⊢
    have hm := hshift_mono c hlt
    have hL : shift c (-3 / 4) = -3 / 4 := hshift_out c (-3 / 4) (by norm_num)
    have hR : shift c (3 / 4) = 3 / 4 := hshift_out c (3 / 4) (by norm_num)
    exact ⟨by linarith [hm hx.1], by linarith [hm hx.2]⟩
  have hσ_in : ∀ c y : ℝ, |c| ≤ δ₀ → |y| < 3 / 4 → |σ_inv c y| < 3 / 4 := by
    intro c y hc hy
    have hlt := hc_lt_of_le c hc
    rw [abs_lt] at hy ⊢
    have hm := hshift_mono c hlt
    have hL : shift c (-3 / 4) = -3 / 4 := hshift_out c (-3 / 4) (by norm_num)
    have hR : shift c (3 / 4) = 3 / 4 := hshift_out c (3 / 4) (by norm_num)
    have heq := hσ_right c y hlt
    exact ⟨(hm.lt_iff_lt).mp (by linarith), (hm.lt_iff_lt).mp (by linarith)⟩

  let V_δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < (3 / 2) * δ₀}
  have hV_δ_open : IsOpen V_δ :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hσ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry σ_inv) V_δ := by
    intro p₀ hp₀
    have hc₀ : |p₀.1| < (3 / 2) * δ₀ := hp₀
    let c₀ : ℝ := p₀.1
    let y₀ : ℝ := p₀.2
    let x₀ : ℝ := σ_inv c₀ y₀
    let q₀ : ℝ × ℝ := (c₀, x₀)
    let F_map : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + p.1 * eta1 p.2)
    have hF_sm : ContDiff ℝ (⊤ : ℕ∞) F_map :=
      contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.mul (heta1_sm.comp contDiff_snd)))
    have hF_at : ContDiffAt ℝ (⊤ : ℕ∞) F_map q₀ := hF_sm.contDiffAt
    have hF_q₀ : F_map q₀ = p₀ := by
      ext
      · rfl
      · exact hσ_right c₀ y₀ hc₀
    let E₀ : ℝ := eta1 x₀
    let d₀ : ℝ := deriv eta1 x₀
    let D₀ : ℝ := 1 + c₀ * d₀
    have hD₀_pos : 1 / 4 < D₀ := hshift_deriv_pos c₀ x₀ hc₀
    have hD₀_ne : D₀ ≠ 0 := by linarith
    let π₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let π₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    let L_fwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := π₁.prod (D₀ • π₂ + E₀ • π₁)
    let L_bwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := π₁.prod (D₀⁻¹ • (π₂ - E₀ • π₁))
    have hL_left : Function.LeftInverse L_bwd L_fwd := by
      rintro ⟨u₁, u₂⟩
      ext
      · rfl
      · simp [L_fwd, L_bwd, π₁, π₂]
        field_simp [hD₀_ne]
    have hL_right : Function.RightInverse L_bwd L_fwd := by
      rintro ⟨w₁, w₂⟩
      ext
      · rfl
      · simp [L_fwd, L_bwd, π₁, π₂]
        field_simp [hD₀_ne]
        ring
    let eL : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      ContinuousLinearEquiv.equivOfInverse L_fwd L_bwd hL_left hL_right
    have hEta_fderiv : HasFDerivAt (eta1 ∘ Prod.snd) (d₀ • π₂) q₀ :=
      ((heta1_diff x₀).hasDerivAt).comp_hasFDerivAt q₀ hasFDerivAt_snd
    have hF_raw : HasFDerivAt F_map
        (π₁.prod (π₂ + (q₀.1 • (d₀ • π₂) + eta1 q₀.2 • π₁))) q₀ :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (hasFDerivAt_fst.mul hEta_fderiv))
    have hF_fderiv : HasFDerivAt F_map (eL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q₀ := by
      refine hF_raw.congr_fderiv (ContinuousLinearMap.ext (fun ⟨u₁, u₂⟩ => ?_))
      ext
      · rfl
      · change u₂ + (c₀ * (d₀ * u₂) + E₀ * u₁) = D₀ * u₂ + E₀ * u₁
        dsimp [D₀]
        ring
    have hn_top : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    let φ := ContDiffAt.toOpenPartialHomeomorph F_map hF_at hF_fderiv hn_top
    have hq₀_src : q₀ ∈ φ.source :=
      hF_at.mem_toOpenPartialHomeomorph_source hF_fderiv hn_top
    have hφ_coe : (φ : ℝ × ℝ → ℝ × ℝ) = F_map :=
      hF_at.toOpenPartialHomeomorph_coe hF_fderiv hn_top
    have hφ_q₀ : φ q₀ = p₀ := by rw [hφ_coe]; exact hF_q₀
    have hp₀_tgt : p₀ ∈ φ.target := by rw [← hφ_q₀]; exact φ.map_source hq₀_src
    have hφ_symm_p₀ : φ.symm p₀ = q₀ := by rw [← hφ_q₀]; exact φ.left_inv hq₀_src
    have hsymm_at : ContDiffAt ℝ (⊤ : ℕ∞) φ.symm p₀ := by
      refine φ.contDiffAt_symm hp₀_tgt (f₀' := eL) ?_ ?_
      · rw [hφ_coe, hφ_symm_p₀]; exact hF_fderiv
      · rw [hφ_coe, hφ_symm_p₀]; exact hF_at
    have hsnd_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (φ.symm p).2) p₀ :=
      contDiff_snd.contDiffAt.comp p₀ hsymm_at
    have hW_nhds : φ.target ∩ V_δ ∈ nhds p₀ :=
      (φ.open_target.inter hV_δ_open).mem_nhds ⟨hp₀_tgt, hp₀⟩
    have hev_σ : Function.uncurry σ_inv =ᶠ[nhds p₀] (fun p : ℝ × ℝ => (φ.symm p).2) := by
      refine Filter.eventuallyEq_of_mem hW_nhds ?_
      rintro ⟨c, y⟩ ⟨hpt, hpc⟩
      have hright : F_map (φ.symm (c, y)) = (c, y) := by
        rw [← hφ_coe]
        exact φ.right_inv hpt
      have hfst : (φ.symm (c, y)).1 = c := congrArg Prod.fst hright
      have hsnd : shift c (φ.symm (c, y)).2 = y := by
        have h := congrArg Prod.snd hright
        dsimp [F_map, shift] at h ⊢
        rwa [hfst] at h
      calc Function.uncurry σ_inv (c, y) = σ_inv c y := rfl
        _ = σ_inv c (shift c (φ.symm (c, y)).2) := by rw [hsnd]
        _ = (φ.symm (c, y)).2 := hσ_left c _ hpc
    exact (hsnd_at.congr_of_eventuallyEq hev_σ).contDiffWithinAt

  
  
  
  let R : ℝ := r₁ / 2
  have hR_pos : 0 < R := half_pos hr₁_pos
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hR_le : R ≤ 1 / 8 := by dsimp [R]; linarith
  refine ⟨δ₀ * R, mul_pos hδ₀_pos hR_pos, ?_⟩
  intro ξ hξ_smooth hξ_per hξ_bound

  
  
  
  let U₀ : Set R3 := {u : R3 | 0 < u 0 ^ 2 + u 1 ^ 2}
  have hRho_nonneg : ∀ u : R3, 0 ≤ torusRho u := fun u => Real.sqrt_nonneg _
  have hRho_sq : ∀ u : R3, torusRho u ^ 2 = u 0 ^ 2 + u 1 ^ 2 :=
    fun u => Real.sq_sqrt (by positivity)
  have hRho_cont : Continuous torusRho :=
    Real.continuous_sqrt.comp (((hcoord_cont 0).pow 2).add ((hcoord_cont 1).pow 2))
  have hRho_sm : ContDiffOn ℝ (⊤ : ℕ∞) torusRho U₀ := by
    intro u hu
    have hsq_sm : ContDiff ℝ (⊤ : ℕ∞) (fun v : R3 => v 0 ^ 2 + v 1 ^ 2) :=
      ((hcoord_sm 0).pow 2).add ((hcoord_sm 1).pow 2)
    exact ((Real.contDiffAt_sqrt (ne_of_gt hu)).comp u hsq_sm.contDiffAt).contDiffWithinAt

  let U_pos : Set R3 := {u : R3 | 0 < u 0 ∨ u 1 ≠ 0}
  let U_neg : Set R3 := {u : R3 | u 0 < 0}
  have hU_pos_open : IsOpen U_pos :=
    (isOpen_lt continuous_const (hcoord_cont 0)).union (isOpen_ne_fun (hcoord_cont 1) continuous_const)
  have hU_neg_open : IsOpen U_neg :=
    isOpen_lt (hcoord_cont 0) continuous_const
  have hU_pos_denom : ∀ u ∈ U_pos, 0 < torusRho u + u 0 := by
    intro u hu
    have h_abs : |u 0| ≤ torusRho u := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (u 1)])
    have h_ge : 0 ≤ torusRho u + u 0 := by linarith [neg_abs_le (u 0)]
    rcases eq_or_lt_of_le h_ge with heq | hlt
    · exfalso
      have hrho_eq : torusRho u = -u 0 := by linarith
      have hu0_nonpos : u 0 ≤ 0 := by linarith [hRho_nonneg u]
      have hu1_sq : u 1 ^ 2 = 0 := by
        have h := hRho_sq u
        rw [hrho_eq] at h
        linarith
      have hu1_zero : u 1 = 0 := sq_eq_zero_iff.mp hu1_sq
      rcases hu with h0 | h1
      · linarith
      · exact h1 hu1_zero
    · exact hlt
  have hU_neg_denom : ∀ u ∈ U_neg, 0 < torusRho u - u 0 := by
    intro u (hu : u 0 < 0)
    linarith [hRho_nonneg u]

  let θ_pos : R3 → ℝ := fun u => 2 * Real.arctan (u 1 / (torusRho u + u 0))
  let θ_neg : R3 → ℝ := fun u => Real.pi - 2 * Real.arctan (u 1 / (torusRho u - u 0))
  have hlift_eq_pos : ∀ u ∈ U_pos, liftCircle ξ u = ξ (θ_pos u) := by
    intro u hu
    unfold liftCircle
    by_cases h0 : 0 ≤ u 0
    · rw [if_pos h0]
    · rw [if_neg h0]
      have h0_lt : u 0 < 0 := lt_of_not_ge h0
      have hu1 : u 1 ≠ 0 := by
        rcases hu with hpos | hne
        · exfalso; linarith
        · exact hne
      have hDp : 0 < torusRho u + u 0 := hU_pos_denom u hu
      have hDm : 0 < torusRho u - u 0 := by linarith [hRho_nonneg u]
      have hprod : (torusRho u + u 0) * (torusRho u - u 0) = u 1 ^ 2 := by
        calc (torusRho u + u 0) * (torusRho u - u 0) = torusRho u ^ 2 - u 0 ^ 2 := by ring
          _ = u 1 ^ 2 := by rw [hRho_sq u]; ring
      let A : ℝ := u 1 / (torusRho u + u 0)
      have hinv : u 1 / (torusRho u - u 0) = A⁻¹ := by
        dsimp [A]
        rw [inv_div]
        field_simp [hDp.ne', hDm.ne', hu1]
        linarith
      change ξ (Real.pi - 2 * Real.arctan (u 1 / (torusRho u - u 0))) = ξ (2 * Real.arctan A)
      rw [hinv]
      rcases lt_or_gt_of_ne hu1 with hlt1 | hgt1
      · have hA_neg : A < 0 := div_neg_of_neg_of_pos hlt1 hDp
        rw [Real.arctan_inv_of_neg hA_neg]
        have harg : Real.pi - 2 * (-(Real.pi / 2) - Real.arctan A) =
            2 * Real.arctan A + 2 * Real.pi := by ring
        rw [harg, hξ_per]
      · have hA_pos : 0 < A := div_pos hgt1 hDp
        rw [Real.arctan_inv_of_pos hA_pos]
        congr 1
        ring

  have hlift_sm : ContDiffOn ℝ (⊤ : ℕ∞) (liftCircle ξ) U₀ := by
    intro u (hu : 0 < u 0 ^ 2 + u 1 ^ 2)
    have hRho_at : ContDiffAt ℝ (⊤ : ℕ∞) torusRho u :=
      (hRho_sm u hu).contDiffAt ((isOpen_lt continuous_const
        (((hcoord_cont 0).pow 2).add ((hcoord_cont 1).pow 2))).mem_nhds hu)
    by_cases hneg : u 0 < 0
    · have hu_neg : u ∈ U_neg := hneg
      have hDm_ne : torusRho u - u 0 ≠ 0 := ne_of_gt (hU_neg_denom u hu_neg)
      have hθ_at : ContDiffAt ℝ (⊤ : ℕ∞) θ_neg u :=
        contDiffAt_const.sub (contDiffAt_const.mul
          (Real.contDiff_arctan.contDiffAt.comp u
            ((hcoord_sm 1).contDiffAt.div (hRho_at.sub (hcoord_sm 0).contDiffAt) hDm_ne)))
      have hξθ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => ξ (θ_neg v)) u :=
        hξ_smooth.contDiffAt.comp u hθ_at
      have hev : liftCircle ξ =ᶠ[nhds u] (fun v => ξ (θ_neg v)) := by
        refine Filter.eventuallyEq_of_mem (hU_neg_open.mem_nhds hu_neg) (fun v hv => ?_)
        unfold liftCircle
        exact if_neg (not_le.mpr hv)
      exact (hξθ_at.congr_of_eventuallyEq hev).contDiffWithinAt
    · have h0_le : 0 ≤ u 0 := le_of_not_gt hneg
      have hu_pos : u ∈ U_pos := by
        rcases eq_or_lt_of_le h0_le with heq0 | hgt0
        · refine Or.inr (fun h1 => ?_)
          rw [← heq0, h1] at hu
          norm_num at hu
        · exact Or.inl hgt0
      have hDp_ne : torusRho u + u 0 ≠ 0 := ne_of_gt (hU_pos_denom u hu_pos)
      have hθ_at : ContDiffAt ℝ (⊤ : ℕ∞) θ_pos u :=
        contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp u
          ((hcoord_sm 1).contDiffAt.div (hRho_at.add (hcoord_sm 0).contDiffAt) hDp_ne))
      have hξθ_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => ξ (θ_pos v)) u :=
        hξ_smooth.contDiffAt.comp u hθ_at
      have hev : liftCircle ξ =ᶠ[nhds u] (fun v => ξ (θ_pos v)) :=
        Filter.eventuallyEq_of_mem (hU_pos_open.mem_nhds hu_pos)
          (fun v hv => hlift_eq_pos v hv)
      exact (hξθ_at.congr_of_eventuallyEq hev).contDiffWithinAt

  have hlift_scale : ∀ u : R3, ∀ c z : ℝ, 0 < c →
      liftCircle ξ (BraidClosure.mkR3 (c * u 0) (c * u 1) z) = liftCircle ξ u := by
    intro u c z hc
    let u' : R3 := BraidClosure.mkR3 (c * u 0) (c * u 1) z
    have hrho_scale : torusRho u' = c * torusRho u := by
      unfold torusRho
      rw [hmk0, hmk1,
          show (c * u 0) ^ 2 + (c * u 1) ^ 2 = c ^ 2 * (u 0 ^ 2 + u 1 ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    unfold liftCircle
    rw [hmk0, hmk1, hrho_scale]
    by_cases h0 : 0 ≤ u 0
    · rw [if_pos (mul_nonneg hc.le h0), if_pos h0,
          show c * torusRho u + c * u 0 = c * (torusRho u + u 0) by ring,
          mul_div_mul_left _ _ hc.ne']
    · have hc0 : ¬ 0 ≤ c * u 0 := fun h => h0 ((mul_nonneg_iff_of_pos_left hc).mp h)
      rw [if_neg hc0, if_neg h0,
          show c * torusRho u - c * u 0 = c * (torusRho u - u 0) by ring,
          mul_div_mul_left _ _ hc.ne']

  have hξ_per_int : ∀ (k : ℤ) (θ : ℝ), ξ (θ + (k : ℝ) * (2 * Real.pi)) = ξ θ := by
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
        intro θ
        have hrew : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [hrew, hξ_per, ih]
    | pred n ih =>
        intro θ
        calc ξ (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
            = ξ ((θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi) := (hξ_per _).symm
          _ = ξ (θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) := by congr 1; push_cast; ring
          _ = ξ θ := ih θ

  have hlift_unit_Ico : ∀ θ₀ : ℝ, -Real.pi ≤ θ₀ → θ₀ < Real.pi →
      liftCircle ξ (BraidClosure.mkR3 (Real.cos θ₀) (Real.sin θ₀) 0) = ξ θ₀ := by
    intro θ₀ hlo hhi
    let u₀ : R3 := BraidClosure.mkR3 (Real.cos θ₀) (Real.sin θ₀) 0
    have hrho₀ : torusRho u₀ = 1 := by
      unfold torusRho
      rw [hmk0, hmk1, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · change liftCircle ξ (BraidClosure.mkR3 (Real.cos (-Real.pi)) (Real.sin (-Real.pi)) 0) = ξ (-Real.pi)
      unfold liftCircle
      rw [hrho₀, hmk0, hmk1, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
      rw [if_neg (by norm_num : ¬ (0 : ℝ) ≤ -1)]
      simp only [neg_zero, zero_div, Real.arctan_zero, mul_zero, sub_zero]
      have hp := hξ_per (-Real.pi)
      rw [show (-Real.pi + 2 * Real.pi) = Real.pi by ring] at hp
      exact hp
    · let α : ℝ := θ₀ / 2
      have hα_lo : -(Real.pi / 2) < α := by dsimp [α]; linarith
      have hα_hi : α < Real.pi / 2 := by dsimp [α]; linarith
      have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨hα_lo, hα_hi⟩
      have hθ₀_eq : θ₀ = 2 * α := by dsimp [α]; ring
      have h1cos : 1 + Real.cos θ₀ = 2 * Real.cos α ^ 2 := by
        rw [hθ₀_eq, Real.cos_two_mul]; ring
      have h1cos_pos : 0 < 1 + Real.cos θ₀ := by
        rw [h1cos]; positivity
      have hu₀_pos : u₀ ∈ U_pos := by
        by_cases hc : 0 < Real.cos θ₀
        · exact Or.inl hc
        · refine Or.inr (fun hs => ?_)
          have hs0 : Real.sin θ₀ = 0 := hs
          have hcsq : Real.cos θ₀ ^ 2 = 1 := by
            have h := Real.cos_sq_add_sin_sq θ₀
            rw [hs0] at h; linarith
          nlinarith
      rw [hlift_eq_pos u₀ hu₀_pos]
      dsimp [θ_pos]
      rw [hmk0, hmk1, hrho₀]
      have hdiv_tan : Real.sin θ₀ / (1 + Real.cos θ₀) = Real.tan α := by
        rw [h1cos, hθ₀_eq, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
        field_simp [hcos_pos.ne']
      rw [hdiv_tan, Real.arctan_tan hα_lo hα_hi]
      congr 1
      dsimp [α]
      ring

  have hlift_unit : ∀ θ : ℝ, liftCircle ξ (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) = ξ θ := by
    intro θ
    have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    let k : ℤ := Int.floor ((θ + Real.pi) / (2 * Real.pi))
    let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hk_le : (k : ℝ) * (2 * Real.pi) ≤ θ + Real.pi :=
      (le_div_iff₀ h2pi_pos).mp (Int.floor_le _)
    have hk_gt : θ + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := by
      have h := Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi))
      exact (div_lt_iff₀ h2pi_pos).mp h
    have hlo : -Real.pi ≤ θ₀ := by dsimp [θ₀]; linarith
    have hhi : θ₀ < Real.pi := by dsimp [θ₀]; linarith
    have hθ_decomp : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
    rw [hθ_decomp, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        hlift_unit_Ico θ₀ hlo hhi, hξ_per_int k θ₀]

  
  
  
  have hlift_bound : ∀ u : R3, |(liftCircle ξ u).1| ≤ δ₀ * R ∧ |(liftCircle ξ u).2| ≤ δ₀ * R := by
    intro u
    unfold liftCircle
    split_ifs <;> exact hξ_bound _

  have hStdSub : stdUnitCircle ⊆ solidTorus r₀ := by
    rintro _ ⟨θ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hmk0, hmk1, Real.cos_sq_add_sin_sq]; norm_num
    · unfold torusRho
      rw [hmk0, hmk1, hmk2, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      have hr0_sq : 0 < r₀ ^ 2 := sq_pos_of_pos hr₀_pos
      linarith

  let C_core : Set R3 := {u : R3 | |torusRho u - 1| ≤ (3 / 4) * R ∧ |u 2| ≤ (3 / 4) * R}
  have hC_sub_r1 : C_core ⊆ solidTorus r₁ := by
    intro u ⟨h1, h2⟩
    rcases abs_le.mp h1 with ⟨h1_lo, h1_hi⟩
    rcases abs_le.mp h2 with ⟨h2_lo, h2_hi⟩
    have h34R : (3 / 4) * R ≤ 3 / 32 := by linarith
    have hrho_lo : 29 / 32 ≤ torusRho u := by linarith
    refine ⟨?_, ?_⟩
    · rw [← hRho_sq u]
      nlinarith
    · have hsq1 : (torusRho u - 1) ^ 2 ≤ ((3 / 4) * R) ^ 2 := by nlinarith
      have hsq2 : u 2 ^ 2 ≤ ((3 / 4) * R) ^ 2 := by nlinarith
      have hr1_sq : 0 < r₁ ^ 2 := sq_pos_of_pos hr₁_pos
      have hR_def : R = r₁ / 2 := rfl
      nlinarith
  have hr1_sub_r0 : solidTorus r₁ ⊆ solidTorus r₀ := by
    intro u ⟨hxy, hrz⟩
    exact ⟨hxy, lt_of_lt_of_le hrz (by nlinarith)⟩
  have hC_sub_r0 : C_core ⊆ solidTorus r₀ := Set.Subset.trans hC_sub_r1 hr1_sub_r0

  have hC_compact : IsCompact C_core := by
    have hC_closed : IsClosed C_core :=
      (isClosed_le (continuous_abs.comp (hRho_cont.sub continuous_const)) continuous_const).inter
        (isClosed_le (continuous_abs.comp (hcoord_cont 2)) continuous_const)
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hC_closed ?_
    intro u ⟨h1, h2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h34R : (3 / 4) * R ≤ 3 / 32 := by linarith
    have hrho_hi : torusRho u ≤ 35 / 32 := by
      have h := (abs_le.mp h1).2; linarith
    rcases abs_le.mp h2 with ⟨h2_lo, h2_hi⟩
    have hnorm_sq : ‖u‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have hxy : (u 0) ^ 2 + (u 1) ^ 2 ≤ (35 / 32) ^ 2 := by
        rw [← hRho_sq u]
        nlinarith [hRho_nonneg u]
      have hz : (u 2) ^ 2 ≤ (3 / 32) ^ 2 := by nlinarith
      change (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 ≤ 4
      linarith
    nlinarith [norm_nonneg u]

  let polarMk : R3 → ℝ → ℝ → R3 := fun u ρ' z' =>
    BraidClosure.mkR3 ((ρ' / torusRho u) * u 0) ((ρ' / torusRho u) * u 1) z'
  have hpolar_rho : ∀ (u : R3) (ρ' z' : ℝ), 0 < torusRho u → 0 < ρ' →
      torusRho (polarMk u ρ' z') = ρ' := by
    intro u ρ' z' hru hρ'
    unfold torusRho polarMk
    rw [hmk0, hmk1,
        show (ρ' / torusRho u * u 0) ^ 2 + (ρ' / torusRho u * u 1) ^ 2 =
          (ρ' / torusRho u) ^ 2 * (u 0 ^ 2 + u 1 ^ 2) by ring,
        ← hRho_sq u,
        show (ρ' / torusRho u) ^ 2 * torusRho u ^ 2 = ρ' ^ 2 by field_simp [hru.ne'],
        Real.sqrt_sq hρ'.le]
  have hpolar_xysq : ∀ (u : R3) (ρ' z' : ℝ), 0 < torusRho u → 0 < ρ' →
      (polarMk u ρ' z' 0) ^ 2 + (polarMk u ρ' z' 1) ^ 2 = ρ' ^ 2 := by
    intro u ρ' z' hru hρ'
    rw [← hRho_sq, hpolar_rho u ρ' z' hru hρ']
  have hpolar_z : ∀ (u : R3) (ρ' z' : ℝ), polarMk u ρ' z' 2 = z' :=
    fun _ _ _ => rfl
  have hpolar_lift : ∀ (u : R3) (ρ' z' : ℝ), 0 < torusRho u → 0 < ρ' →
      liftCircle ξ (polarMk u ρ' z') = liftCircle ξ u :=
    fun u ρ' z' hru hρ' => hlift_scale u (ρ' / torusRho u) z' (div_pos hρ' hru)
  have hpolar_self : ∀ u : R3, 0 < torusRho u → polarMk u (torusRho u) (u 2) = u := by
    intro u hru
    dsimp [polarMk]
    rw [div_self hru.ne', one_mul, one_mul]
    exact hmk_eta u
  have hpolar_comp : ∀ (u : R3) (ρ₁ z₁ ρ₂ z₂ : ℝ), 0 < torusRho u → 0 < ρ₁ →
      polarMk (polarMk u ρ₁ z₁) ρ₂ z₂ = polarMk u ρ₂ z₂ := by
    intro u ρ₁ z₁ ρ₂ z₂ hru hρ₁
    have hr1 : torusRho (polarMk u ρ₁ z₁) = ρ₁ := hpolar_rho u ρ₁ z₁ hru hρ₁
    dsimp [polarMk]
    rw [hr1, hmk0, hmk1]
    congr 1 <;> (field_simp [hru.ne', hρ₁.ne'])

  let c₁ : ℝ → R3 → ℝ := fun t u =>
    Real.smoothTransition t * eta1 (u 2 / R) * (liftCircle ξ u).1 / R
  let q₁ : ℝ → R3 → ℝ := fun t u =>
    shift (c₁ t u) ((torusRho u - 1) / R)
  let c₂ : ℝ → R3 → ℝ := fun t u =>
    Real.smoothTransition t * eta1 (q₁ t u) * (liftCircle ξ u).2 / R
  let q₂ : ℝ → R3 → ℝ := fun t u =>
    shift (c₂ t u) (u 2 / R)
  let G : ℝ → R3 → R3 := fun t u =>
    polarMk u (1 + R * q₁ t u) (R * q₂ t u)

  let c₂' : ℝ → R3 → ℝ := fun t u' =>
    Real.smoothTransition t * eta1 ((torusRho u' - 1) / R) * (liftCircle ξ u').2 / R
  let p₂' : ℝ → R3 → ℝ := fun t u' =>
    σ_inv (c₂' t u') (u' 2 / R)
  let c₁' : ℝ → R3 → ℝ := fun t u' =>
    Real.smoothTransition t * eta1 (p₂' t u') * (liftCircle ξ u').1 / R
  let p₁' : ℝ → R3 → ℝ := fun t u' =>
    σ_inv (c₁' t u') ((torusRho u' - 1) / R)
  let G_inv : ℝ → R3 → R3 := fun t u' =>
    polarMk u' (1 + R * p₁' t u') (R * p₂' t u')

  have h_amp : ∀ (α β v : ℝ), 0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 → |v| ≤ δ₀ * R →
      |α * β * v / R| ≤ δ₀ := by
    intro α β v hα0 hα1 hβ0 hβ1 hv
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hβ0,
        abs_of_pos hR_pos, div_le_iff₀ hR_pos]
    have hαβ : α * β ≤ 1 := by nlinarith
    calc α * β * |v| ≤ 1 * |v| := mul_le_mul_of_nonneg_right hαβ (abs_nonneg v)
      _ = |v| := one_mul _
      _ ≤ δ₀ * R := hv

  have hc₁_bd : ∀ t u, |c₁ t u| ≤ δ₀ := fun t u =>
    h_amp _ _ _ (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)
      (heta1_bounds _).1 (heta1_bounds _).2 (hlift_bound u).1
  have hc₂_bd : ∀ t u, |c₂ t u| ≤ δ₀ := fun t u =>
    h_amp _ _ _ (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)
      (heta1_bounds _).1 (heta1_bounds _).2 (hlift_bound u).2
  have hc₂'_bd : ∀ t u', |c₂' t u'| ≤ δ₀ := fun t u' =>
    h_amp _ _ _ (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)
      (heta1_bounds _).1 (heta1_bounds _).2 (hlift_bound u').2
  have hc₁'_bd : ∀ t u', |c₁' t u'| ≤ δ₀ := fun t u' =>
    h_amp _ _ _ (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)
      (heta1_bounds _).1 (heta1_bounds _).2 (hlift_bound u').1

  have hRho_gt_half : ∀ u ∈ solidTorus r₀, 1 / 2 < torusRho u := by
    intro u ⟨hxy, _⟩
    have hsq : (1 / 2 : ℝ) ^ 2 < torusRho u ^ 2 := by rw [hRho_sq u]; linarith
    nlinarith [hRho_nonneg u]

  have hG_ext_coords : ∀ t : ℝ, ∀ u : R3,
      ¬ (|(torusRho u - 1) / R| < 3 / 4 ∧ |u 2 / R| < 3 / 4) →
      q₁ t u = (torusRho u - 1) / R ∧ q₂ t u = u 2 / R := by
    intro t u hnot
    by_cases hw1 : |(torusRho u - 1) / R| < 3 / 4
    · have hw2 : 3 / 4 ≤ |u 2 / R| := le_of_not_gt (fun h => hnot ⟨hw1, h⟩)
      have hc1_0 : c₁ t u = 0 := by
        dsimp [c₁]; rw [heta1_zero _ hw2]; ring
      have hq1 : q₁ t u = (torusRho u - 1) / R := by
        dsimp [q₁, shift]; rw [hc1_0]; ring
      exact ⟨hq1, hshift_out _ _ hw2⟩
    · have hw1_ge : 3 / 4 ≤ |(torusRho u - 1) / R| := le_of_not_gt hw1
      have hq1 : q₁ t u = (torusRho u - 1) / R := hshift_out _ _ hw1_ge
      have hc2_0 : c₂ t u = 0 := by
        dsimp [c₂]; rw [hq1, heta1_zero _ hw1_ge]; ring
      have hq2 : q₂ t u = u 2 / R := by
        dsimp [q₂, shift]; rw [hc2_0]; ring
      exact ⟨hq1, hq2⟩

  have hGinv_ext_coords : ∀ t : ℝ, ∀ u' : R3,
      ¬ (|(torusRho u' - 1) / R| < 3 / 4 ∧ |u' 2 / R| < 3 / 4) →
      p₁' t u' = (torusRho u' - 1) / R ∧ p₂' t u' = u' 2 / R := by
    intro t u' hnot
    have hσ0 : ∀ y : ℝ, σ_inv 0 y = y := by
      intro y
      have h0 : shift 0 y = y := by dsimp [shift]; ring
      calc σ_inv 0 y = σ_inv 0 (shift 0 y) := by rw [h0]
        _ = y := hσ_left 0 y (by rw [abs_zero]; positivity)
    by_cases hw1 : |(torusRho u' - 1) / R| < 3 / 4
    · have hw2 : 3 / 4 ≤ |u' 2 / R| := le_of_not_gt (fun h => hnot ⟨hw1, h⟩)
      have hp2 : p₂' t u' = u' 2 / R := hσ_out _ _ (hc₂'_bd t u') hw2
      have hc1_0 : c₁' t u' = 0 := by
        dsimp [c₁']; rw [hp2, heta1_zero _ hw2]; ring
      have hp1 : p₁' t u' = (torusRho u' - 1) / R := by
        dsimp [p₁']; rw [hc1_0, hσ0]
      exact ⟨hp1, hp2⟩
    · have hw1_ge : 3 / 4 ≤ |(torusRho u' - 1) / R| := le_of_not_gt hw1
      have hc2_0 : c₂' t u' = 0 := by
        dsimp [c₂']; rw [heta1_zero _ hw1_ge]; ring
      have hp2 : p₂' t u' = u' 2 / R := by
        dsimp [p₂']; rw [hc2_0, hσ0]
      have hp1 : p₁' t u' = (torusRho u' - 1) / R := hσ_out _ _ (hc₁'_bd t u') hw1_ge
      exact ⟨hp1, hp2⟩

  have hnot_open_of_not_core : ∀ u : R3, u ∉ C_core →
      ¬ (|(torusRho u - 1) / R| < 3 / 4 ∧ |u 2 / R| < 3 / 4) := by
    intro u hnot ⟨h1, h2⟩
    apply hnot
    rw [abs_div, abs_of_pos hR_pos, div_lt_iff₀ hR_pos] at h1 h2
    exact ⟨le_of_lt h1, le_of_lt h2⟩

  have hG_core : ∀ t : ℝ, ∀ u ∈ solidTorus r₀, u ∉ C_core → G t u = u := by
    intro t u hu hnot
    rcases hG_ext_coords t u (hnot_open_of_not_core u hnot) with ⟨hq1, hq2⟩
    have hru : 0 < torusRho u := lt_trans (by norm_num) (hRho_gt_half u hu)
    dsimp [G]
    rw [hq1, hq2,
        show 1 + R * ((torusRho u - 1) / R) = torusRho u by field_simp [hR_ne]; ring,
        show R * (u 2 / R) = u 2 by field_simp [hR_ne]]
    exact hpolar_self u hru

  have hGinv_core : ∀ t : ℝ, ∀ u' ∈ solidTorus r₀, u' ∉ C_core → G_inv t u' = u' := by
    intro t u' hu' hnot
    rcases hGinv_ext_coords t u' (hnot_open_of_not_core u' hnot) with ⟨hp1, hp2⟩
    have hru' : 0 < torusRho u' := lt_trans (by norm_num) (hRho_gt_half u' hu')
    dsimp [G_inv]
    rw [hp1, hp2,
        show 1 + R * ((torusRho u' - 1) / R) = torusRho u' by field_simp [hR_ne]; ring,
        show R * (u' 2 / R) = u' 2 by field_simp [hR_ne]]
    exact hpolar_self u' hru'

  have h_in_torus_of_box : ∀ (u : R3) (a b : ℝ), 0 < torusRho u →
      |a| < 3 / 4 → |b| < 3 / 4 →
      0 < 1 + R * a ∧ polarMk u (1 + R * a) (R * b) ∈ solidTorus r₀ := by
    intro u a b hru ha hb
    have hRa : |R * a| < (3 / 4) * R := by
      rw [abs_mul, abs_of_pos hR_pos]
      nlinarith
    have hRb : |R * b| < (3 / 4) * R := by
      rw [abs_mul, abs_of_pos hR_pos]
      nlinarith
    have h34R : (3 / 4) * R ≤ 3 / 32 := by linarith
    have hρ_lo : 29 / 32 < 1 + R * a := by
      have h := (abs_lt.mp hRa).1; linarith
    have hρ_pos : 0 < 1 + R * a := by linarith
    refine ⟨hρ_pos, ?_, ?_⟩
    · rw [hpolar_xysq u (1 + R * a) (R * b) hru hρ_pos]
      nlinarith
    · rw [hpolar_rho u (1 + R * a) (R * b) hru hρ_pos, hpolar_z]
      rcases abs_lt.mp hRa with ⟨hRa_lo, hRa_hi⟩
      rcases abs_lt.mp hRb with ⟨hRb_lo, hRb_hi⟩
      have hsq1 : (R * a) ^ 2 < ((3 / 4) * R) ^ 2 := by nlinarith
      have hsq2 : (R * b) ^ 2 < ((3 / 4) * R) ^ 2 := by nlinarith
      have hr1_sq : 0 < r₁ ^ 2 := sq_pos_of_pos hr₁_pos
      have hR_def : R = r₁ / 2 := rfl
      nlinarith

  have hG_maps_and_pos : ∀ t : ℝ, ∀ u ∈ solidTorus r₀,
      0 < 1 + R * q₁ t u ∧ G t u ∈ solidTorus r₀ := by
    intro t u hu
    have hru : 0 < torusRho u := lt_trans (by norm_num) (hRho_gt_half u hu)
    by_cases hbox : |(torusRho u - 1) / R| < 3 / 4 ∧ |u 2 / R| < 3 / 4
    · have hq1_lt : |q₁ t u| < 3 / 4 := hshift_in _ _ (hc₁_bd t u) hbox.1
      have hq2_lt : |q₂ t u| < 3 / 4 := hshift_in _ _ (hc₂_bd t u) hbox.2
      exact h_in_torus_of_box u (q₁ t u) (q₂ t u) hru hq1_lt hq2_lt
    · rcases hG_ext_coords t u hbox with ⟨hq1, hq2⟩
      have hρ_eq : 1 + R * q₁ t u = torusRho u := by rw [hq1]; field_simp [hR_ne]; ring
      have heq : G t u = u := by
        dsimp [G]
        rw [hρ_eq, hq2, show R * (u 2 / R) = u 2 by field_simp [hR_ne]]
        exact hpolar_self u hru
      exact ⟨by linarith, heq.symm ▸ hu⟩

  have hGinv_maps_and_pos : ∀ t : ℝ, ∀ u' ∈ solidTorus r₀,
      0 < 1 + R * p₁' t u' ∧ G_inv t u' ∈ solidTorus r₀ := by
    intro t u' hu'
    have hru' : 0 < torusRho u' := lt_trans (by norm_num) (hRho_gt_half u' hu')
    by_cases hbox : |(torusRho u' - 1) / R| < 3 / 4 ∧ |u' 2 / R| < 3 / 4
    · have hp1_lt : |p₁' t u'| < 3 / 4 := hσ_in _ _ (hc₁'_bd t u') hbox.1
      have hp2_lt : |p₂' t u'| < 3 / 4 := hσ_in _ _ (hc₂'_bd t u') hbox.2
      exact h_in_torus_of_box u' (p₁' t u') (p₂' t u') hru' hp1_lt hp2_lt
    · rcases hGinv_ext_coords t u' hbox with ⟨hp1, hp2⟩
      have hρ_eq : 1 + R * p₁' t u' = torusRho u' := by rw [hp1]; field_simp [hR_ne]; ring
      have heq : G_inv t u' = u' := by
        dsimp [G_inv]
        rw [hρ_eq, hp2, show R * (u' 2 / R) = u' 2 by field_simp [hR_ne]]
        exact hpolar_self u' hru'
      exact ⟨by linarith, heq.symm ▸ hu'⟩

  have hG_left_inv : ∀ t : ℝ, ∀ u ∈ solidTorus r₀, G_inv t (G t u) = u := by
    intro t u hu
    have hru : 0 < torusRho u := lt_trans (by norm_num) (hRho_gt_half u hu)
    have hρ1 : 0 < 1 + R * q₁ t u := (hG_maps_and_pos t u hu).1
    let u' : R3 := G t u
    have hu'_rho : (torusRho u' - 1) / R = q₁ t u := by
      dsimp [u', G]
      rw [hpolar_rho u _ _ hru hρ1]
      field_simp [hR_ne]; ring
    have hu'_z : u' 2 / R = q₂ t u := by
      dsimp [u', G]
      rw [hpolar_z]
      field_simp [hR_ne]
    have hu'_lift : liftCircle ξ u' = liftCircle ξ u :=
      hpolar_lift u _ _ hru hρ1
    have hc2'_eq : c₂' t u' = c₂ t u := by
      dsimp [c₂', c₂]; rw [hu'_rho, hu'_lift]
    have hp2'_eq : p₂' t u' = u 2 / R := by
      dsimp [p₂', q₂] at hu'_z ⊢
      rw [hc2'_eq, hu'_z]
      exact hσ_left _ _ (hc_lt_of_le _ (hc₂_bd t u))
    have hc1'_eq : c₁' t u' = c₁ t u := by
      dsimp [c₁', c₁]; rw [hp2'_eq, hu'_lift]
    have hp1'_eq : p₁' t u' = (torusRho u - 1) / R := by
      dsimp [p₁', q₁] at hu'_rho ⊢
      rw [hc1'_eq, hu'_rho]
      exact hσ_left _ _ (hc_lt_of_le _ (hc₁_bd t u))
    change polarMk u' (1 + R * p₁' t u') (R * p₂' t u') = u
    rw [hp1'_eq, hp2'_eq,
        show 1 + R * ((torusRho u - 1) / R) = torusRho u by field_simp [hR_ne]; ring,
        show R * (u 2 / R) = u 2 by field_simp [hR_ne],
        hpolar_comp u _ _ _ _ hru hρ1,
        hpolar_self u hru]

  have hG_right_inv : ∀ t : ℝ, ∀ u' ∈ solidTorus r₀, G t (G_inv t u') = u' := by
    intro t u' hu'
    have hru' : 0 < torusRho u' := lt_trans (by norm_num) (hRho_gt_half u' hu')
    have hρ1 : 0 < 1 + R * p₁' t u' := (hGinv_maps_and_pos t u' hu').1
    let u : R3 := G_inv t u'
    have hu_rho : (torusRho u - 1) / R = p₁' t u' := by
      dsimp [u, G_inv]
      rw [hpolar_rho u' _ _ hru' hρ1]
      field_simp [hR_ne]; ring
    have hu_z : u 2 / R = p₂' t u' := by
      dsimp [u, G_inv]
      rw [hpolar_z]
      field_simp [hR_ne]
    have hu_lift : liftCircle ξ u = liftCircle ξ u' :=
      hpolar_lift u' _ _ hru' hρ1
    have hc1_eq : c₁ t u = c₁' t u' := by
      dsimp [c₁, c₁']; rw [hu_z, hu_lift]
    have hq1_eq : q₁ t u = (torusRho u' - 1) / R := by
      dsimp [q₁, p₁'] at hu_rho ⊢
      rw [hc1_eq, hu_rho]
      exact hσ_right _ _ (hc_lt_of_le _ (hc₁'_bd t u'))
    have hc2_eq : c₂ t u = c₂' t u' := by
      dsimp [c₂, c₂']; rw [hq1_eq, hu_lift]
    have hq2_eq : q₂ t u = u' 2 / R := by
      dsimp [q₂, p₂'] at hu_z ⊢
      rw [hc2_eq, hu_z]
      exact hσ_right _ _ (hc_lt_of_le _ (hc₂'_bd t u'))
    change polarMk u (1 + R * q₁ t u) (R * q₂ t u) = u'
    rw [hq1_eq, hq2_eq,
        show 1 + R * ((torusRho u' - 1) / R) = torusRho u' by field_simp [hR_ne]; ring,
        show R * (u' 2 / R) = u' 2 by field_simp [hR_ne],
        hpolar_comp u' _ _ _ _ hru' hρ1,
        hpolar_self u' hru']

  have hG_zero : ∀ u ∈ solidTorus r₀, G 0 u = u := by
    intro u hu
    have hru : 0 < torusRho u := lt_trans (by norm_num) (hRho_gt_half u hu)
    have hc1_0 : c₁ 0 u = 0 := by dsimp [c₁]; rw [Real.smoothTransition.zero]; ring
    have hq1_0 : q₁ 0 u = (torusRho u - 1) / R := by dsimp [q₁, shift]; rw [hc1_0]; ring
    have hc2_0 : c₂ 0 u = 0 := by dsimp [c₂]; rw [Real.smoothTransition.zero]; ring
    have hq2_0 : q₂ 0 u = u 2 / R := by dsimp [q₂, shift]; rw [hc2_0]; ring
    dsimp [G]
    rw [hq1_0, hq2_0,
        show 1 + R * ((torusRho u - 1) / R) = torusRho u by field_simp [hR_ne]; ring,
        show R * (u 2 / R) = u 2 by field_simp [hR_ne]]
    exact hpolar_self u hru

  have hG1_sec : G 1 '' stdUnitCircle = torusSectionSet ξ := by
    unfold stdUnitCircle torusSectionSet
    rw [← Set.range_comp]
    congr 1
    funext θ
    change G 1 (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) = torusSectionPoint ξ θ
    let uθ : R3 := BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0
    have hrho_uθ : torusRho uθ = 1 := by
      unfold torusRho; rw [hmk0, hmk1, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    have heta0 : eta1 0 = 1 := heta1_one 0 (by norm_num)
    have hc1_1 : c₁ 1 uθ = (ξ θ).1 / R := by
      dsimp [c₁, uθ]
      rw [Real.smoothTransition.one, hmk2, zero_div, heta0, hlift_unit θ]
      ring
    have hq1_1 : q₁ 1 uθ = (ξ θ).1 / R := by
      dsimp [q₁, shift]
      rw [hc1_1, hrho_uθ, sub_self, zero_div, heta0]
      ring
    have hq1_le_half : |q₁ 1 uθ| ≤ 1 / 2 := by
      rw [hq1_1, abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
      calc |(ξ θ).1| ≤ δ₀ * R := (hξ_bound θ).1
        _ ≤ (1 / 2) * R := mul_le_mul_of_nonneg_right hδ₀_le_half hR_pos.le
    have hc2_1 : c₂ 1 uθ = (ξ θ).2 / R := by
      dsimp [c₂]
      rw [Real.smoothTransition.one, heta1_one _ hq1_le_half, hlift_unit θ]
      ring
    have hq2_1 : q₂ 1 uθ = (ξ θ).2 / R := by
      dsimp [q₂, shift, uθ]
      rw [hc2_1, hmk2, zero_div, heta0]
      ring
    change polarMk uθ (1 + R * q₁ 1 uθ) (R * q₂ 1 uθ) = torusSectionPoint ξ θ
    dsimp [polarMk, torusSectionPoint, uθ]
    rw [hq1_1, hq2_1, hrho_uθ, hmk0, hmk1]
    have h_c0 : (1 + R * ((ξ θ).1 / R)) / 1 * Real.cos θ = (1 + (ξ θ).1) * Real.cos θ := by
      field_simp [hR_ne]
    have h_c1 : (1 + R * ((ξ θ).1 / R)) / 1 * Real.sin θ = (1 + (ξ θ).1) * Real.sin θ := by
      field_simp [hR_ne]
    have h_c2 : R * ((ξ θ).2 / R) = (ξ θ).2 := by
      field_simp [hR_ne]
    rw [h_c0, h_c1, h_c2]

  
  let S_dom : Set (ℝ × R3) := Set.univ ×ˢ solidTorus r₀
  have hS_maps_U0 : Set.MapsTo Prod.snd S_dom U₀ := by
    rintro ⟨t, u⟩ ⟨_, hxy, _⟩
    change 0 < u 0 ^ 2 + u 1 ^ 2
    linarith
  have hS_tau : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × R3 => Real.smoothTransition p.1) S_dom :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
  have hS_u : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × R3 => p.2 i) S_dom :=
    fun i => ((hcoord_sm i).comp contDiff_snd).contDiffOn
  have hS_rho : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × R3 => torusRho p.2) S_dom :=
    hRho_sm.comp contDiff_snd.contDiffOn hS_maps_U0
  have hS_rho_ne : ∀ p ∈ S_dom, torusRho p.2 ≠ 0 :=
    fun p hp => ne_of_gt (lt_trans (by norm_num) (hRho_gt_half p.2 hp.2))
  have hS_lift : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × R3 => liftCircle ξ p.2) S_dom :=
    hlift_sm.comp contDiff_snd.contDiffOn hS_maps_U0
  have hS_lift1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × R3 => (liftCircle ξ p.2).1) S_dom :=
    contDiff_fst.comp_contDiffOn hS_lift
  have hS_lift2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × R3 => (liftCircle ξ p.2).2) S_dom :=
    contDiff_snd.comp_contDiffOn hS_lift
  have hS_w1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × R3 => (torusRho p.2 - 1) / R) S_dom :=
    (hS_rho.sub contDiffOn_const).div_const R
  have hS_w2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × R3 => p.2 2 / R) S_dom :=
    (hS_u 2).div_const R

  have hS_c1 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry c₁) S_dom :=
    ((hS_tau.mul (heta1_sm.comp_contDiffOn hS_w2)).mul hS_lift1).div_const R
  have hS_q1 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry q₁) S_dom :=
    hS_w1.add (hS_c1.mul (heta1_sm.comp_contDiffOn hS_w1))
  have hS_c2 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry c₂) S_dom :=
    ((hS_tau.mul (heta1_sm.comp_contDiffOn hS_q1)).mul hS_lift2).div_const R
  have hS_q2 : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry q₂) S_dom :=
    hS_w2.add (hS_c2.mul (heta1_sm.comp_contDiffOn hS_w2))
  have hG_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G) S_dom := by
    have hscale : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × R3 => (1 + R * q₁ p.1 p.2) / torusRho p.2) S_dom :=
      (contDiffOn_const.add ((contDiffOn_const (c := R)).mul hS_q1)).div hS_rho hS_rho_ne
    exact hmkR3_sm (hscale.mul (hS_u 0)) (hscale.mul (hS_u 1))
      ((contDiffOn_const (c := R)).mul hS_q2)

  have hS_c2' : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry c₂') S_dom :=
    ((hS_tau.mul (heta1_sm.comp_contDiffOn hS_w1)).mul hS_lift2).div_const R
  have hS_p2' : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry p₂') S_dom :=
    hσ_sm.comp (hS_c2'.prodMk hS_w2)
      (fun p _ => hc_lt_of_le _ (hc₂'_bd p.1 p.2))
  have hS_c1' : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry c₁') S_dom :=
    ((hS_tau.mul (heta1_sm.comp_contDiffOn hS_p2')).mul hS_lift1).div_const R
  have hS_p1' : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry p₁') S_dom :=
    hσ_sm.comp (hS_c1'.prodMk hS_w1)
      (fun p _ => hc_lt_of_le _ (hc₁'_bd p.1 p.2))
  have hGinv_sm : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G_inv) S_dom := by
    have hscale' : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × R3 => (1 + R * p₁' p.1 p.2) / torusRho p.2) S_dom :=
      (contDiffOn_const.add ((contDiffOn_const (c := R)).mul hS_p1')).div hS_rho hS_rho_ne
    exact hmkR3_sm (hscale'.mul (hS_u 0)) (hscale'.mul (hS_u 1))
      ((contDiffOn_const (c := R)).mul hS_p2')

  
  
  
  have hC_sub_src : C_core ⊆ Φ.source := hΦ_src ▸ hC_sub_r0
  have hStd_sub_src : stdUnitCircle ⊆ Φ.source := hΦ_src ▸ hStdSub
  let conjMap : (ℝ → R3 → R3) → ℝ → R3 → R3 := fun F t x =>
    if x ∈ Φ.target then Φ (F t (Φ.symm x)) else x

  have hconj_fix_core : ∀ (F : ℝ → R3 → R3),
      (∀ t : ℝ, ∀ u ∈ Φ.source, u ∉ C_core → F t u = u) →
      ∀ t : ℝ, ∀ x : R3, x ∉ Φ '' C_core → conjMap F t x = x := by
    intro F hF_core t x hx_not
    dsimp [conjMap]
    by_cases hx_tgt : x ∈ Φ.target
    · rw [if_pos hx_tgt]
      have hu_src : Φ.symm x ∈ Φ.source := Φ.map_target hx_tgt
      have hu_not_core : Φ.symm x ∉ C_core := by
        intro hu_core
        exact hx_not ⟨Φ.symm x, hu_core, Φ.right_inv hx_tgt⟩
      rw [hF_core t (Φ.symm x) hu_src hu_not_core, Φ.right_inv hx_tgt]
    · exact if_neg hx_tgt

  have hconj_inv_pair : ∀ (F₁ F₂ : ℝ → R3 → R3),
      (∀ t : ℝ, ∀ u ∈ Φ.source, F₁ t u ∈ Φ.source) →
      (∀ t : ℝ, ∀ u ∈ Φ.source, F₂ t (F₁ t u) = u) →
      ∀ t : ℝ, ∀ x : R3, conjMap F₂ t (conjMap F₁ t x) = x := by
    intro F₁ F₂ hF₁_maps hF₂₁ t x
    dsimp [conjMap]
    by_cases hx_tgt : x ∈ Φ.target
    · rw [if_pos hx_tgt]
      have hu_src : Φ.symm x ∈ Φ.source := Φ.map_target hx_tgt
      have hv_src : F₁ t (Φ.symm x) ∈ Φ.source := hF₁_maps t (Φ.symm x) hu_src
      have hy_tgt : Φ (F₁ t (Φ.symm x)) ∈ Φ.target := Φ.map_source hv_src
      rw [if_pos hy_tgt, Φ.left_inv hv_src, hF₂₁ t (Φ.symm x) hu_src, Φ.right_inv hx_tgt]
    · rw [if_neg hx_tgt, if_neg hx_tgt]

  let K_core : Set R3 := Φ '' C_core
  have hK_compact : IsCompact K_core :=
    hC_compact.image_of_continuousOn (Φ.continuousOn.mono hC_sub_src)
  have hK_closed : IsClosed K_core := hK_compact.isClosed
  have hK_sub_tgt : K_core ⊆ Φ.target := by
    rw [← Φ.image_source_eq_target]
    exact Set.image_mono hC_sub_src

  let W₁ : Set (ℝ × R3) := Set.univ ×ˢ Φ.target
  let W₂ : Set (ℝ × R3) := Set.univ ×ˢ K_coreᶜ
  have hW₁_open : IsOpen W₁ := isOpen_univ.prod Φ.open_target
  have hW₂_open : IsOpen W₂ := isOpen_univ.prod hK_closed.isOpen_compl

  have hconj_smooth : ∀ (F : ℝ → R3 → R3),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (Set.univ ×ˢ Φ.source) →
      (∀ t : ℝ, ∀ u ∈ Φ.source, F t u ∈ Φ.source) →
      (∀ t : ℝ, ∀ u ∈ Φ.source, u ∉ C_core → F t u = u) →
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (conjMap F)) := by
    intro F hF_sm hF_maps hF_core
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t₀, x₀⟩
    by_cases hx₀ : x₀ ∈ Φ.target
    · let g₁ : ℝ × R3 → R3 := fun q => Φ (Function.uncurry F (q.1, Φ.symm q.2))
      have harg_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => (q.1, Φ.symm q.2)) W₁ :=
        contDiff_fst.contDiffOn.prodMk
          (hΦ_symm_diff.comp contDiff_snd.contDiffOn (fun _ hq => hq.2))
      have hmid_sm : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : ℝ × R3 => Function.uncurry F (q.1, Φ.symm q.2)) W₁ :=
        hF_sm.comp harg_sm (fun _ hq => ⟨trivial, Φ.map_target hq.2⟩)
      have hg₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) g₁ W₁ :=
        hΦ_diff.comp hmid_sm (fun q hq => hF_maps q.1 (Φ.symm q.2) (Φ.map_target hq.2))
      have hW₁_nhds : W₁ ∈ nhds (t₀, x₀) := hW₁_open.mem_nhds ⟨trivial, hx₀⟩
      have hg₁_at : ContDiffAt ℝ (⊤ : ℕ∞) g₁ (t₀, x₀) := hg₁_sm.contDiffAt hW₁_nhds
      have hev₁ : Function.uncurry (conjMap F) =ᶠ[nhds (t₀, x₀)] g₁ :=
        Filter.eventuallyEq_of_mem hW₁_nhds (fun q hq => if_pos hq.2)
      exact hg₁_at.congr_of_eventuallyEq hev₁
    · have hx₀_not_K : x₀ ∉ K_core := fun hk => hx₀ (hK_sub_tgt hk)
      have hW₂_nhds : W₂ ∈ nhds (t₀, x₀) := hW₂_open.mem_nhds ⟨trivial, hx₀_not_K⟩
      have hev₂ : Function.uncurry (conjMap F) =ᶠ[nhds (t₀, x₀)] Prod.snd :=
        Filter.eventuallyEq_of_mem hW₂_nhds
          (fun q hq => hconj_fix_core F hF_core q.1 q.2 hq.2)
      exact contDiff_snd.contDiffAt.congr_of_eventuallyEq hev₂

  have hG_maps_src : ∀ t : ℝ, ∀ u ∈ Φ.source, G t u ∈ Φ.source := by
    rw [hΦ_src]; exact fun t u hu => (hG_maps_and_pos t u hu).2
  have hGinv_maps_src : ∀ t : ℝ, ∀ u ∈ Φ.source, G_inv t u ∈ Φ.source := by
    rw [hΦ_src]; exact fun t u hu => (hGinv_maps_and_pos t u hu).2
  have hG_core_src : ∀ t : ℝ, ∀ u ∈ Φ.source, u ∉ C_core → G t u = u := by
    rw [hΦ_src]; exact hG_core
  have hGinv_core_src : ∀ t : ℝ, ∀ u ∈ Φ.source, u ∉ C_core → G_inv t u = u := by
    rw [hΦ_src]; exact hGinv_core
  have hG_sm_src : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G) (Set.univ ×ˢ Φ.source) := by
    rw [hΦ_src]; exact hG_sm
  have hGinv_sm_src : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G_inv) (Set.univ ×ˢ Φ.source) := by
    rw [hΦ_src]; exact hGinv_sm

  let Ψ : AmbientIsotopy := {
    H := conjMap G
    Hinv := conjMap G_inv
    smooth := hconj_smooth G hG_sm_src hG_maps_src hG_core_src
    smooth_inv := hconj_smooth G_inv hGinv_sm_src hGinv_maps_src hGinv_core_src
    inv_left := hconj_inv_pair G G_inv hG_maps_src (by rw [hΦ_src]; exact hG_left_inv)
    inv_right := hconj_inv_pair G_inv G hGinv_maps_src (by rw [hΦ_src]; exact hG_right_inv)
    start := by
      funext x
      dsimp [conjMap]
      by_cases hx_tgt : x ∈ Φ.target
      · rw [if_pos hx_tgt]
        have hu_r0 : Φ.symm x ∈ solidTorus r₀ := hΦ_src ▸ Φ.map_target hx_tgt
        rw [hG_zero (Φ.symm x) hu_r0, Φ.right_inv hx_tgt]
      · rw [if_neg hx_tgt]
  }
  refine ⟨Ψ, ?_, ?_⟩
  · intro t x hx_not_r1
    exact hconj_fix_core G hG_core_src t x
      (fun hx_core => hx_not_r1 (Set.image_mono hC_sub_r1 hx_core))
  · change conjMap G 1 '' (Φ '' stdUnitCircle) = Φ '' torusSectionSet ξ
    rw [← hG1_sec, ← Set.image_comp, ← Set.image_comp]
    refine Set.image_congr (fun a ha => ?_)
    have ha_src : a ∈ Φ.source := hStd_sub_src ha
    have hΦa_tgt : Φ a ∈ Φ.target := Φ.map_source ha_src
    simp only [Function.comp_apply, conjMap, if_pos hΦa_tgt, Φ.left_inv ha_src]


theorem knot_family_avoiding_tubular_sections (avoid : Set R3) (hClosed : IsClosed avoid)
    (Γ : ℝ → ℝ → R3) (hFam : IsSmoothKnotFamily Γ)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hDisj₀ : Disjoint (Set.range (Γ t₀)) avoid)
    (r₀ : ℝ) (Φ : OpenPartialHomeomorph R3 R3)
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4) (hΦ_src : Φ.source = solidTorus r₀)
    (hΦ_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ Φ.source)
    (hΦ_symm_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ.symm Φ.target)
    (hΦ_core : ∀ θ : ℝ, Φ (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) = Γ t₀ θ) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧
      Disjoint (Φ '' solidTorus r₁) avoid ∧
      ∀ δ_sec : ℝ, 0 < δ_sec →
        ∃ δ_t : ℝ, 0 < δ_t ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ_t →
            ∃ ξ : ℝ → ℝ × ℝ,
              ContDiff ℝ (⊤ : ℕ∞) ξ ∧
              (∀ θ : ℝ, ξ (θ + 2 * Real.pi) = ξ θ) ∧
              (∀ θ : ℝ, |(ξ θ).1| ≤ δ_sec ∧ |(ξ θ).2| ≤ δ_sec) ∧
              Φ '' torusSectionSet ξ = Set.range (Γ t) :=
by
  rcases hFam with ⟨hΓ_smooth, hΓ_per, _, _⟩
  let projR3 : Fin 3 → (R3 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  let c_circ : ℝ → R3 := fun θ => BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0
  have hc_coord : ∀ θ : ℝ, (c_circ θ) 0 = Real.cos θ ∧
      (c_circ θ) 1 = Real.sin θ ∧ (c_circ θ) 2 = 0 := by
    intro θ
    refine ⟨?_, ?_, ?_⟩ <;> simp [c_circ, BraidClosure.mkR3]
  have hc_src : ∀ θ : ℝ, c_circ θ ∈ Φ.source := by
    intro θ
    rw [hΦ_src]
    rcases hc_coord θ with ⟨h0, h1, h2⟩
    change 1 / 4 < (c_circ θ) 0 ^ 2 + (c_circ θ) 1 ^ 2 ∧
      (Real.sqrt ((c_circ θ) 0 ^ 2 + (c_circ θ) 1 ^ 2) - 1) ^ 2 + (c_circ θ) 2 ^ 2 < r₀ ^ 2
    rw [h0, h1, h2, Real.cos_sq_add_sin_sq, Real.sqrt_one, sub_self]
    exact ⟨by norm_num, by norm_num; positivity⟩
  have hCoreAvoid : ∀ θ : ℝ, Φ (c_circ θ) ∉ avoid := by
    intro θ
    rw [hΦ_core θ]
    exact Set.disjoint_left.mp hDisj₀ ⟨θ, rfl⟩
  
  have hr₁_exists : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ Disjoint (Φ '' solidTorus r₁) avoid := by
    let U_safe : Set R3 := Φ.target ∩ avoidᶜ
    have hU_open : IsOpen U_safe := Φ.open_target.inter hClosed.isOpen_compl
    let V_safe : Set R3 := Φ.source ∩ Φ ⁻¹' U_safe
    have hV_open : IsOpen V_safe :=
      Φ.continuousOn.isOpen_inter_preimage Φ.open_source hU_open
    have hUnit_safe : ∀ u : R3, u 0 ^ 2 + u 1 ^ 2 = 1 → u 2 = 0 → u ∈ V_safe := by
      intro u hu_unit hu_z
      have hθ_ex : ∃ θ : ℝ, Real.cos θ = u 0 ∧ Real.sin θ = u 1 := by
        by_cases h0 : 0 ≤ u 0
        · have hden_pos : 0 < 1 + u 0 := by linarith
          have hden_ne : 1 + u 0 ≠ 0 := ne_of_gt hden_pos
          let s : ℝ := u 1 / (1 + u 0)
          refine ⟨2 * Real.arctan s, ?_, ?_⟩
          · have h1s : 1 + s ^ 2 = 2 / (1 + u 0) := by
              dsimp [s]
              field_simp [hden_ne]
              linear_combination hu_unit
            have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
            rw [Real.cos_two_mul, Real.cos_arctan]
            have hcos2 : (1 / Real.sqrt (1 + s ^ 2)) ^ 2 = 1 / (1 + s ^ 2) := by
              rw [div_pow, one_pow, hsq]
            rw [hcos2, h1s]
            field_simp [hden_ne]
            ring
          · have h1s : 1 + s ^ 2 = 2 / (1 + u 0) := by
              dsimp [s]
              field_simp [hden_ne]
              linear_combination hu_unit
            have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
            rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
            have hmul : 2 * (s / Real.sqrt (1 + s ^ 2)) * (1 / Real.sqrt (1 + s ^ 2)) =
                2 * s / (Real.sqrt (1 + s ^ 2) ^ 2) := by ring
            rw [hmul, hsq, h1s]
            dsimp [s]
            field_simp [hden_ne]
        · have hden_pos : 0 < 1 - u 0 := by linarith
          have hden_ne : 1 - u 0 ≠ 0 := ne_of_gt hden_pos
          let s : ℝ := u 1 / (1 - u 0)
          refine ⟨Real.pi - 2 * Real.arctan s, ?_, ?_⟩
          · have h1s : 1 + s ^ 2 = 2 / (1 - u 0) := by
              dsimp [s]
              field_simp [hden_ne]
              linear_combination hu_unit
            have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
            rw [Real.cos_pi_sub, Real.cos_two_mul, Real.cos_arctan]
            have hcos2 : (1 / Real.sqrt (1 + s ^ 2)) ^ 2 = 1 / (1 + s ^ 2) := by
              rw [div_pow, one_pow, hsq]
            rw [hcos2, h1s]
            field_simp [hden_ne]
            ring
          · have h1s : 1 + s ^ 2 = 2 / (1 - u 0) := by
              dsimp [s]
              field_simp [hden_ne]
              linear_combination hu_unit
            have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
            rw [Real.sin_pi_sub, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
            have hmul : 2 * (s / Real.sqrt (1 + s ^ 2)) * (1 / Real.sqrt (1 + s ^ 2)) =
                2 * s / (Real.sqrt (1 + s ^ 2) ^ 2) := by ring
            rw [hmul, hsq, h1s]
            dsimp [s]
            field_simp [hden_ne]
      obtain ⟨θ, hcos, hsin⟩ := hθ_ex
      have hu_eq : u = c_circ θ := by
        ext i
        fin_cases i
        · simpa [c_circ, BraidClosure.mkR3] using hcos.symm
        · simpa [c_circ, BraidClosure.mkR3] using hsin.symm
        · simpa [c_circ, BraidClosure.mkR3] using hu_z
      rw [hu_eq]
      exact ⟨hc_src θ, Φ.map_source (hc_src θ), hCoreAvoid θ⟩
    let r_seq : ℕ → ℝ := fun m => r₀ / ((m : ℝ) + 1)
    have hr_pos : ∀ m : ℕ, 0 < r_seq m := fun m => div_pos hr₀_pos (by positivity)
    have hr_le : ∀ m : ℕ, r_seq m ≤ r₀ := by
      intro m
      exact div_le_self (le_of_lt hr₀_pos) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    by_contra h_none
    have h_seq : ∀ m : ℕ, ∃ u ∈ solidTorus (r_seq m), Φ u ∈ avoid := by
      intro m
      have hnd : ¬ Disjoint (Φ '' solidTorus (r_seq m)) avoid := by
        intro hd
        exact h_none ⟨r_seq m, hr_pos m, hr_le m, hd⟩
      rw [Set.not_disjoint_iff] at hnd
      rcases hnd with ⟨y, ⟨u, hu_m, rfl⟩, hy_av⟩
      exact ⟨u, hu_m, hy_av⟩
    choose u_seq hu_torus hu_avoid using h_seq
    have hu_not_safe : ∀ m : ℕ, u_seq m ∉ V_safe := by
      intro m hm
      exact hm.2.2 (hu_avoid m)
    have hu_ball : ∀ m : ℕ, u_seq m ∈ Metric.closedBall (0 : R3) 2 := by
      intro m
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have hrm_le4 : r_seq m ≤ 1 / 4 := le_trans (hr_le m) hr₀_le
      have hrm_pos : 0 < r_seq m := hr_pos m
      have htor : (torusRho (u_seq m) - 1) ^ 2 + (u_seq m 2) ^ 2 < (r_seq m) ^ 2 :=
        (hu_torus m).2
      have hrm_sq : (r_seq m) ^ 2 ≤ 1 / 16 := by nlinarith
      have hz_sq : (u_seq m 2) ^ 2 ≤ 1 / 16 := by
        nlinarith [sq_nonneg (torusRho (u_seq m) - 1)]
      have hρ_sub : (torusRho (u_seq m) - 1) ^ 2 ≤ 1 / 16 := by
        nlinarith [sq_nonneg (u_seq m 2)]
      have hρ_hi : torusRho (u_seq m) ≤ 5 / 4 := by nlinarith
      have hρ_nn : 0 ≤ torusRho (u_seq m) := Real.sqrt_nonneg _
      have hρ_sq_eq : (torusRho (u_seq m)) ^ 2 = (u_seq m 0) ^ 2 + (u_seq m 1) ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hxy_sq : (u_seq m 0) ^ 2 + (u_seq m 1) ^ 2 ≤ 25 / 16 := by nlinarith
      have hn0 : ‖u_seq m 0‖ ^ 2 = (u_seq m 0) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have hn1 : ‖u_seq m 1‖ ^ 2 = (u_seq m 1) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have hn2 : ‖u_seq m 2‖ ^ 2 = (u_seq m 2) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [hn0, hn1, hn2]
      calc Real.sqrt ((u_seq m 0) ^ 2 + (u_seq m 1) ^ 2 + (u_seq m 2) ^ 2)
          ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := Real.sqrt_sq (by norm_num)
    obtain ⟨u_star, _, φ, hφ_mono, hu_tend⟩ :=
      (isCompact_closedBall (0 : R3) 2).tendsto_subseq hu_ball
    let g_fn : R3 → ℝ := fun w => (torusRho w - 1) ^ 2 + (w 2) ^ 2
    have hg_cont : Continuous g_fn := by
      have hρ_c : Continuous torusRho := by
        change Continuous (fun w : R3 => Real.sqrt (((projR3 0) w) ^ 2 + ((projR3 1) w) ^ 2))
        exact Real.continuous_sqrt.comp (((projR3 0).continuous.pow 2).add ((projR3 1).continuous.pow 2))
      exact ((hρ_c.sub continuous_const).pow 2).add (((projR3 2).continuous).pow 2)
    have hg_tend : Filter.Tendsto (fun k => g_fn (u_seq (φ k))) Filter.atTop (nhds (g_fn u_star)) :=
      hg_cont.continuousAt.tendsto.comp hu_tend
    have hr_tend : Filter.Tendsto (fun k => r_seq (φ k)) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨Nat.ceil (r₀ / ε) + 1, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos (φ k))]
      have hk_ge : k ≤ φ k := hφ_mono.id_le k
      have h1 : r₀ / ε ≤ (Nat.ceil (r₀ / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (r₀ / ε) : ℝ) + 1 ≤ (φ k : ℝ) := by
        exact_mod_cast le_trans hk hk_ge
      have hden : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hden]
      have := (div_lt_iff₀ hε).mp (show r₀ / ε < (φ k : ℝ) + 1 by linarith)
      linarith
    have hr2_tend : Filter.Tendsto (fun k => (r_seq (φ k)) ^ 2) Filter.atTop (nhds 0) := by
      simpa using hr_tend.pow 2
    have hg_le_zero : g_fn u_star ≤ 0 :=
      le_of_tendsto_of_tendsto hg_tend hr2_tend
        (Filter.Eventually.of_forall (fun k => le_of_lt (hu_torus (φ k)).2))
    have hρ_star : torusRho u_star = 1 := by
      dsimp [g_fn] at hg_le_zero
      nlinarith [sq_nonneg (torusRho u_star - 1), sq_nonneg (u_star 2)]
    have hz_star : u_star 2 = 0 := by
      dsimp [g_fn] at hg_le_zero
      nlinarith [sq_nonneg (torusRho u_star - 1), sq_nonneg (u_star 2)]
    have hunit_star : u_star 0 ^ 2 + u_star 1 ^ 2 = 1 := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ u_star 0 ^ 2 + u_star 1 ^ 2)
      change (torusRho u_star) ^ 2 = u_star 0 ^ 2 + u_star 1 ^ 2 at hsq
      rw [hρ_star] at hsq
      linarith
    have hu_star_safe : u_star ∈ V_safe := hUnit_safe u_star hunit_star hz_star
    obtain ⟨k, hk_safe⟩ := (hu_tend.eventually (hV_open.mem_nhds hu_star_safe)).exists
    exact hu_not_safe (φ k) hk_safe
  obtain ⟨r₁, hr₁_pos, hr₁_le, hDisj_r₁⟩ := hr₁_exists
  
  have hPer_reduce : ∀ (P : ℝ → Prop),
      (∀ θ : ℝ, P (θ + 2 * Real.pi) ↔ P θ) →
      (∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), P θ) →
      ∀ θ : ℝ, P θ := by
    intro P hP_per hP_Icc θ
    have hnat : ∀ (k : ℕ) (x : ℝ), P (x + (k : ℝ) * (2 * Real.pi)) ↔ P x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
          intro x
          have heq : x + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
              (x + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [heq, hP_per, ih]
    have hint : ∀ (m : ℤ) (x : ℝ), P (x + (m : ℝ) * (2 * Real.pi)) ↔ P x := by
      intro m x
      cases m with
      | ofNat k => simpa using hnat k x
      | negSucc k =>
          have h1 := hnat (k + 1) (x + (Int.negSucc k : ℝ) * (2 * Real.pi))
          have heq : (x + (Int.negSucc k : ℝ) * (2 * Real.pi)) +
              ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = x := by push_cast; ring
          rw [heq] at h1
          exact h1.symm
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m : ℤ := Int.floor (θ / (2 * Real.pi))
    let θ₀ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
    have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 : (m : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have h2 : θ / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have hm1 := (le_div_iff₀ h2pi).mp h1
      have hm2 := (div_lt_iff₀ h2pi).mp h2
      exact ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
    have hshift := hint (-m) θ
    have heq : θ + ((-m : ℤ) : ℝ) * (2 * Real.pi) = θ₀ := by dsimp [θ₀]; push_cast; ring
    rw [heq] at hshift
    exact hshift.mp (hP_Icc θ₀ hθ₀_mem)
  have hΓt₀_tgt : ∀ θ : ℝ, Γ t₀ θ ∈ Φ.target := by
    intro θ
    have h1 : Φ (c_circ θ) = Γ t₀ θ := hΦ_core θ
    rw [← h1]
    exact Φ.map_source (hc_src θ)
  have hΓt₀_symm : ∀ θ : ℝ, Φ.symm (Γ t₀ θ) = c_circ θ := by
    intro θ
    have h1 : Φ (c_circ θ) = Γ t₀ θ := hΦ_core θ
    rw [← h1]
    exact Φ.left_inv (hc_src θ)
  let W : Set (ℝ × ℝ) := (Function.uncurry Γ) ⁻¹' Φ.target
  have hW_open : IsOpen W := Φ.open_target.preimage hΓ_smooth.continuous
  let u_map : ℝ × ℝ → R3 := fun x => Φ.symm (Γ x.1 x.2)
  have hu_diff : ContDiffOn ℝ (⊤ : ℕ∞) u_map W := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (Φ.symm ∘ Function.uncurry Γ) W
    exact hΦ_symm_diff.comp hΓ_smooth.contDiffOn (fun _ hx => hx)
  let u0 : ℝ × ℝ → ℝ := (projR3 0) ∘ u_map
  let u1 : ℝ × ℝ → ℝ := (projR3 1) ∘ u_map
  let u2 : ℝ × ℝ → ℝ := (projR3 2) ∘ u_map
  have hu0_diff : ContDiffOn ℝ (⊤ : ℕ∞) u0 W := (projR3 0).contDiff.comp_contDiffOn hu_diff
  have hu1_diff : ContDiffOn ℝ (⊤ : ℕ∞) u1 W := (projR3 1).contDiff.comp_contDiffOn hu_diff
  have hu2_diff : ContDiffOn ℝ (⊤ : ℕ∞) u2 W := (projR3 2).contDiff.comp_contDiffOn hu_diff
  let p_fn : ℝ × ℝ → ℝ := fun x => u0 x * Real.cos x.2 + u1 x * Real.sin x.2
  let q_fn : ℝ × ℝ → ℝ := fun x => -u0 x * Real.sin x.2 + u1 x * Real.cos x.2
  have hp_diff : ContDiffOn ℝ (⊤ : ℕ∞) p_fn W :=
    (hu0_diff.mul (Real.contDiff_cos.comp contDiff_snd).contDiffOn).add
      (hu1_diff.mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn)
  have hq_diff : ContDiffOn ℝ (⊤ : ℕ∞) q_fn W :=
    (hu0_diff.neg.mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn).add
      (hu1_diff.mul (Real.contDiff_cos.comp contDiff_snd).contDiffOn)
  let W' : Set (ℝ × ℝ) := W ∩ p_fn ⁻¹' Set.Ioi (1 / 2 : ℝ)
  have hW'_open : IsOpen W' := hp_diff.continuousOn.isOpen_inter_preimage hW_open isOpen_Ioi
  let Φ_angle : ℝ × ℝ → ℝ := fun x => x.2 + Real.arctan (q_fn x / p_fn x)
  have hΦ_angle_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ_angle W' := by
    have hqp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => q_fn x / p_fn x) W' :=
      (hq_diff.mono Set.inter_subset_left).div
        (hp_diff.mono Set.inter_subset_left)
        (fun x hx => ne_of_gt (lt_trans (by norm_num) hx.2))
    exact contDiff_snd.contDiffOn.add (Real.contDiff_arctan.comp_contDiffOn hqp)
  let dθ_fn : ℝ × ℝ → ℝ := fun x => (fderiv ℝ Φ_angle x) (0, 1)
  have hdθ_cont : ContinuousOn dθ_fn W' := by
    have h1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    exact (hΦ_angle_diff.continuousOn_fderiv_of_isOpen hW'_open h1).clm_apply continuousOn_const
  have hHasDeriv_angle : ∀ t θ : ℝ, (t, θ) ∈ W' →
      HasDerivAt (fun s => Φ_angle (t, s)) (dθ_fn (t, θ)) θ := by
    intro t θ hx
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) Φ_angle (t, θ) :=
      hΦ_angle_diff.contDiffAt (hW'_open.mem_nhds hx)
    have hda : DifferentiableAt ℝ Φ_angle (t, θ) :=
      hcd.differentiableAt (by simp)
    exact hda.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
  have ht₀_vals : ∀ θ : ℝ, (t₀, θ) ∈ W' ∧ p_fn (t₀, θ) = 1 ∧ q_fn (t₀, θ) = 0 ∧
      u2 (t₀, θ) = 0 ∧ dθ_fn (t₀, θ) = 1 := by
    have hp_t₀ : ∀ s : ℝ, p_fn (t₀, s) = 1 := by
      intro s
      rcases hc_coord s with ⟨h0s, h1s, _⟩
      have hu0s : u0 (t₀, s) = Real.cos s := by
        change (u_map (t₀, s)) 0 = Real.cos s
        dsimp [u_map]; rw [hΓt₀_symm s, h0s]
      have hu1s : u1 (t₀, s) = Real.sin s := by
        change (u_map (t₀, s)) 1 = Real.sin s
        dsimp [u_map]; rw [hΓt₀_symm s, h1s]
      dsimp [p_fn]
      rw [hu0s, hu1s]
      linear_combination Real.cos_sq_add_sin_sq s
    have hq_t₀ : ∀ s : ℝ, q_fn (t₀, s) = 0 := by
      intro s
      rcases hc_coord s with ⟨h0s, h1s, _⟩
      have hu0s : u0 (t₀, s) = Real.cos s := by
        change (u_map (t₀, s)) 0 = Real.cos s
        dsimp [u_map]; rw [hΓt₀_symm s, h0s]
      have hu1s : u1 (t₀, s) = Real.sin s := by
        change (u_map (t₀, s)) 1 = Real.sin s
        dsimp [u_map]; rw [hΓt₀_symm s, h1s]
      dsimp [q_fn]
      rw [hu0s, hu1s]
      ring
    intro θ
    have hW_mem : (t₀, θ) ∈ W := hΓt₀_tgt θ
    have hu2_eq : u2 (t₀, θ) = 0 := by
      change (u_map (t₀, θ)) 2 = 0
      dsimp [u_map]; rw [hΓt₀_symm θ, (hc_coord θ).2.2]
    have hW'_mem : (t₀, θ) ∈ W' := by
      refine ⟨hW_mem, ?_⟩
      change 1 / 2 < p_fn (t₀, θ)
      rw [hp_t₀ θ]; norm_num
    have hdθ_eq : dθ_fn (t₀, θ) = 1 := by
      have h1 := hHasDeriv_angle t₀ θ hW'_mem
      have hfn_eq : (fun s => Φ_angle (t₀, s)) = id := by
        funext s
        dsimp [Φ_angle]
        rw [hq_t₀ s, hp_t₀ s, zero_div, Real.arctan_zero, add_zero]
      rw [hfn_eq] at h1
      exact h1.unique (hasDerivAt_id θ)
    exact ⟨hW'_mem, hp_t₀ θ, hq_t₀ θ, hu2_eq, hdθ_eq⟩
  refine ⟨r₁, hr₁_pos, hr₁_le, hDisj_r₁, fun δ_sec hδ_sec_pos => ?_⟩
  let r_b : ℝ := min (1 / 4 : ℝ) (δ_sec / 2)
  have hr_b_pos : 0 < r_b := lt_min (by norm_num) (half_pos hδ_sec_pos)
  let GoodPt : ℝ × ℝ → Prop := fun x =>
    x ∈ W' ∧ |p_fn x - 1| < r_b ∧ |q_fn x| < r_b ∧ |u2 x| ≤ δ_sec ∧ 1 / 2 < dθ_fn x
  have hUniform : ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
      ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), GoodPt (t, θ) := by
    by_contra h_none
    have h_seq : ∀ n : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < 1 / ((n : ℝ) + 1) ∧
        ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ¬ GoodPt (t, θ) := by
      intro n
      by_contra h_all
      apply h_none
      refine ⟨1 / ((n : ℝ) + 1), by positivity, fun t ht hdist θ hθ => ?_⟩
      by_contra hng
      exact h_all ⟨t, ht, hdist, θ, hθ, hng⟩
    choose t_seq ht_mem ht_dist θ_seq hθ_mem h_fail using h_seq
    obtain ⟨θ_star, hθ_star_mem, φ_sub, hφ_mono, hθ_tend⟩ :=
      isCompact_Icc.tendsto_subseq hθ_mem
    have ht_tend : Filter.Tendsto (t_seq ∘ φ_sub) Filter.atTop (nhds t₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨Nat.ceil (1 / ε) + 1, fun m hm => ?_⟩
      rw [Function.comp_apply, Real.dist_eq]
      have hk_ge : m ≤ φ_sub m := hφ_mono.id_le m
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (φ_sub m : ℝ) := by
        exact_mod_cast le_trans hm hk_ge
      have hden : (0 : ℝ) < (φ_sub m : ℝ) + 1 := by positivity
      have hlt : 1 / ((φ_sub m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hden]
        have := (div_lt_iff₀ hε).mp (show 1 / ε < (φ_sub m : ℝ) + 1 by linarith)
        linarith
      exact lt_trans (ht_dist (φ_sub m)) hlt
    let x_sub : ℕ → ℝ × ℝ := fun m => (t_seq (φ_sub m), θ_seq (φ_sub m))
    have hx_tend : Filter.Tendsto x_sub Filter.atTop (nhds (t₀, θ_star)) :=
      ht_tend.prodMk_nhds hθ_tend
    rcases ht₀_vals θ_star with ⟨hx_W', hp_star, hq_star, hu2_star, hdθ_star⟩
    have hW'_nhds : W' ∈ nhds (t₀, θ_star) := hW'_open.mem_nhds hx_W'
    have hEv1 : ∀ᶠ m : ℕ in Filter.atTop, x_sub m ∈ W' := hx_tend.eventually hW'_nhds
    have hEv2 : ∀ᶠ m : ℕ in Filter.atTop, |p_fn (x_sub m) - 1| < r_b := by
      have hpc : ContinuousAt p_fn (t₀, θ_star) :=
        (hp_diff.mono Set.inter_subset_left).continuousOn.continuousAt hW'_nhds
      have ht := hpc.tendsto.comp hx_tend
      rw [hp_star] at ht
      exact ht.eventually (Metric.ball_mem_nhds 1 hr_b_pos)
    have hEv3 : ∀ᶠ m : ℕ in Filter.atTop, |q_fn (x_sub m)| < r_b := by
      have hqc : ContinuousAt q_fn (t₀, θ_star) :=
        (hq_diff.mono Set.inter_subset_left).continuousOn.continuousAt hW'_nhds
      have ht := hqc.tendsto.comp hx_tend
      rw [hq_star] at ht
      simpa [Real.dist_eq] using ht.eventually (Metric.ball_mem_nhds 0 hr_b_pos)
    have hEv4 : ∀ᶠ m : ℕ in Filter.atTop, |u2 (x_sub m)| ≤ δ_sec := by
      have hu2c : ContinuousAt u2 (t₀, θ_star) :=
        (hu2_diff.mono Set.inter_subset_left).continuousOn.continuousAt hW'_nhds
      have ht := hu2c.tendsto.comp hx_tend
      rw [hu2_star] at ht
      filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hδ_sec_pos)] with m hm
      simpa [Real.dist_eq] using le_of_lt hm
    have hEv5 : ∀ᶠ m : ℕ in Filter.atTop, 1 / 2 < dθ_fn (x_sub m) := by
      have hdθc : ContinuousAt dθ_fn (t₀, θ_star) := hdθ_cont.continuousAt hW'_nhds
      have ht := hdθc.tendsto.comp hx_tend
      rw [hdθ_star] at ht
      exact ht.eventually (isOpen_Ioi.mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨m, hm1, hm2, hm3, hm4, hm5⟩ :=
      (hEv1.and (hEv2.and (hEv3.and (hEv4.and hEv5)))).exists
    exact h_fail (φ_sub m) ⟨hm1, hm2, hm3, hm4, hm5⟩
  obtain ⟨δ_t, hδ_t_pos, hδ_prop⟩ := hUniform
  refine ⟨δ_t, hδ_t_pos, fun t ht hdist => ?_⟩
  have hu_per : ∀ θ : ℝ, u_map (t, θ + 2 * Real.pi) = u_map (t, θ) := by
    intro θ
    dsimp [u_map]
    rw [hΓ_per t ht θ]
  have hp_per : ∀ θ : ℝ, p_fn (t, θ + 2 * Real.pi) = p_fn (t, θ) := by
    intro θ
    dsimp [p_fn, u0, u1]
    rw [hu_per θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hq_per : ∀ θ : ℝ, q_fn (t, θ + 2 * Real.pi) = q_fn (t, θ) := by
    intro θ
    dsimp [q_fn, u0, u1]
    rw [hu_per θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hu2_per : ∀ θ : ℝ, u2 (t, θ + 2 * Real.pi) = u2 (t, θ) := by
    intro θ
    dsimp [u2]
    rw [hu_per θ]
  have hAll_base : ∀ θ : ℝ,
      (t, θ) ∈ W' ∧ |p_fn (t, θ) - 1| < r_b ∧ |q_fn (t, θ)| < r_b ∧ |u2 (t, θ)| ≤ δ_sec := by
    apply hPer_reduce
    · intro θ
      have hW_iff : (t, θ + 2 * Real.pi) ∈ W ↔ (t, θ) ∈ W := by
        change Γ t (θ + 2 * Real.pi) ∈ Φ.target ↔ Γ t θ ∈ Φ.target
        rw [hΓ_per t ht θ]
      have hW'_iff : (t, θ + 2 * Real.pi) ∈ W' ↔ (t, θ) ∈ W' := by
        change ((t, θ + 2 * Real.pi) ∈ W ∧ 1 / 2 < p_fn (t, θ + 2 * Real.pi)) ↔
          ((t, θ) ∈ W ∧ 1 / 2 < p_fn (t, θ))
        rw [hW_iff, hp_per θ]
      rw [hW'_iff, hp_per θ, hq_per θ, hu2_per θ]
    · intro θ hθ
      rcases hδ_prop t ht hdist θ hθ with ⟨h1, h2, h3, h4, _⟩
      exact ⟨h1, h2, h3, h4⟩
  let f_t : ℝ → ℝ := fun θ => Φ_angle (t, θ)
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f_t :=
    hΦ_angle_diff.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun θ => (hAll_base θ).1)
  have hf_per : ∀ θ : ℝ, f_t (θ + 2 * Real.pi) = f_t θ + 2 * Real.pi := by
    intro θ
    dsimp [f_t, Φ_angle]
    rw [hq_per θ, hp_per θ]
    ring
  have hf_hasDeriv : ∀ θ : ℝ, HasDerivAt f_t (dθ_fn (t, θ)) θ :=
    fun θ => hHasDeriv_angle t θ (hAll_base θ).1
  have hdθ_pos_all : ∀ θ : ℝ, 1 / 2 < dθ_fn (t, θ) := by
    have hdθ_per : ∀ θ : ℝ, dθ_fn (t, θ + 2 * Real.pi) = dθ_fn (t, θ) := by
      intro θ
      have h1 : HasDerivAt (f_t ∘ fun s => s + 2 * Real.pi)
          (dθ_fn (t, θ + 2 * Real.pi) * 1) θ :=
        (hf_hasDeriv (θ + 2 * Real.pi)).comp θ ((hasDerivAt_id' θ).add_const (2 * Real.pi))
      rw [mul_one] at h1
      change HasDerivAt (fun s => f_t (s + 2 * Real.pi)) (dθ_fn (t, θ + 2 * Real.pi)) θ at h1
      have hfn : (fun s => f_t (s + 2 * Real.pi)) = (fun s => f_t s + 2 * Real.pi) :=
        funext hf_per
      rw [hfn] at h1
      have h2 : HasDerivAt (fun s => f_t s + 2 * Real.pi) (dθ_fn (t, θ)) θ :=
        (hf_hasDeriv θ).add_const (2 * Real.pi)
      exact h1.unique h2
    apply hPer_reduce
    · intro θ
      rw [hdθ_per θ]
    · intro θ hθ
      exact (hδ_prop t ht hdist θ hθ).2.2.2.2
  have hf_mono : StrictMono f_t := by
    apply strictMono_of_deriv_pos
    intro θ
    rw [(hf_hasDeriv θ).deriv]
    linarith [hdθ_pos_all θ]
  have hf_surj : Function.Surjective f_t := by
    intro y
    have hbound : ∀ θ : ℝ, θ - 2 ≤ f_t θ ∧ f_t θ ≤ θ + 2 := by
      intro θ
      dsimp [f_t, Φ_angle]
      have h1 := Real.neg_pi_div_two_lt_arctan (q_fn (t, θ) / p_fn (t, θ))
      have h2 := Real.arctan_lt_pi_div_two (q_fn (t, θ) / p_fn (t, θ))
      have hpi := Real.pi_lt_four
      constructor <;> linarith
    have ha : f_t (y - 2) ≤ y := by linarith [(hbound (y - 2)).2]
    have hb : y ≤ f_t (y + 2) := by linarith [(hbound (y + 2)).1]
    obtain ⟨θ, _, hθy⟩ := intermediate_value_Icc (by linarith : y - 2 ≤ y + 2)
      hf_smooth.continuous.continuousOn ⟨ha, hb⟩
    exact ⟨θ, hθy⟩
  let e_homeo : ℝ ≃ₜ ℝ := (hf_mono.orderIsoOfSurjective f_t hf_surj).toHomeomorph
  let σ : ℝ → ℝ := e_homeo.symm
  have hσ_smooth : ContDiff ℝ (⊤ : ℕ∞) σ :=
    e_homeo.contDiff_symm_deriv
      (fun θ => ne_of_gt (by linarith [hdθ_pos_all θ]))
      hf_hasDeriv
      hf_smooth
  have hσ_left : ∀ θ : ℝ, σ (f_t θ) = θ := e_homeo.symm_apply_apply
  have hσ_right : ∀ ψ : ℝ, f_t (σ ψ) = ψ := e_homeo.apply_symm_apply
  have hσ_per : ∀ ψ : ℝ, σ (ψ + 2 * Real.pi) = σ ψ + 2 * Real.pi := by
    intro ψ
    apply hf_mono.injective
    rw [hσ_right, hf_per, hσ_right]
  let u_t : ℝ → R3 := fun θ => u_map (t, θ)
  have hut_smooth : ContDiff ℝ (⊤ : ℕ∞) u_t :=
    hu_diff.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun θ => (hAll_base θ).1.1)
  have hnorm_sq : ∀ θ : ℝ,
      (u_t θ) 0 ^ 2 + (u_t θ) 1 ^ 2 = p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2 := by
    intro θ
    have h0 : u0 (t, θ) = (u_t θ) 0 := rfl
    have h1 : u1 (t, θ) = (u_t θ) 1 := rfl
    dsimp [p_fn, q_fn]
    rw [h0, h1]
    linear_combination ((u_t θ) 0 ^ 2 + (u_t θ) 1 ^ 2) * (Real.cos_sq_add_sin_sq θ).symm
  let ρ_t : ℝ → ℝ := fun θ => torusRho (u_t θ)
  have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ_t := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    have hsq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun s => (u_t s) 0 ^ 2 + (u_t s) 1 ^ 2) := by
      have h0s : ContDiff ℝ (⊤ : ℕ∞) ((projR3 0) ∘ u_t) := (projR3 0).contDiff.comp hut_smooth
      have h1s : ContDiff ℝ (⊤ : ℕ∞) ((projR3 1) ∘ u_t) := (projR3 1).contDiff.comp hut_smooth
      exact (h0s.pow 2).add (h1s.pow 2)
    have hpos : (u_t θ) 0 ^ 2 + (u_t θ) 1 ^ 2 ≠ 0 := by
      rw [hnorm_sq θ]
      have hp_gt : 1 / 2 < p_fn (t, θ) := (hAll_base θ).1.2
      have hq_sq : 0 ≤ q_fn (t, θ) ^ 2 := sq_nonneg _
      nlinarith
    exact hsq_smooth.contDiffAt.sqrt hpos
  have hρ_bound : ∀ θ : ℝ, |ρ_t θ - 1| ≤ δ_sec := by
    intro θ
    rcases hAll_base θ with ⟨hW'_θ, hp_b, hq_b, _⟩
    have hp_pos : 0 < p_fn (t, θ) := lt_trans (by norm_num) hW'_θ.2
    have hrb_le : r_b ≤ δ_sec / 2 := min_le_right _ _
    have hp_lo : 1 - δ_sec / 2 ≤ p_fn (t, θ) := by linarith [(abs_lt.mp hp_b).1]
    have hp_hi : p_fn (t, θ) ≤ 1 + δ_sec / 2 := by linarith [(abs_lt.mp hp_b).2]
    have hq_hi : |q_fn (t, θ)| ≤ δ_sec / 2 := by linarith [hq_b]
    have hρ_eq : ρ_t θ = Real.sqrt (p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2) := by
      dsimp [ρ_t, torusRho]; rw [hnorm_sq θ]
    have hρ_ge : p_fn (t, θ) ≤ ρ_t θ := by
      have hsq_le : p_fn (t, θ) ^ 2 ≤ p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      calc p_fn (t, θ) = Real.sqrt (p_fn (t, θ) ^ 2) := (Real.sqrt_sq (le_of_lt hp_pos)).symm
        _ ≤ Real.sqrt (p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = ρ_t θ := hρ_eq.symm
    have hρ_le : ρ_t θ ≤ p_fn (t, θ) + |q_fn (t, θ)| := by
      have hsum_nn : 0 ≤ p_fn (t, θ) + |q_fn (t, θ)| := by positivity
      have hsq_le : p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2 ≤ (p_fn (t, θ) + |q_fn (t, θ)|) ^ 2 := by
        have hq2 : |q_fn (t, θ)| ^ 2 = q_fn (t, θ) ^ 2 := sq_abs _
        have hpq : 0 ≤ p_fn (t, θ) * |q_fn (t, θ)| := mul_nonneg (le_of_lt hp_pos) (abs_nonneg _)
        have hexp : (p_fn (t, θ) + |q_fn (t, θ)|) ^ 2 =
            p_fn (t, θ) ^ 2 + 2 * (p_fn (t, θ) * |q_fn (t, θ)|) + |q_fn (t, θ)| ^ 2 := by ring
        linarith
      calc ρ_t θ = Real.sqrt (p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2) := hρ_eq
        _ ≤ Real.sqrt ((p_fn (t, θ) + |q_fn (t, θ)|) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = p_fn (t, θ) + |q_fn (t, θ)| := Real.sqrt_sq hsum_nn
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  let ξ : ℝ → ℝ × ℝ := fun ψ => (ρ_t (σ ψ) - 1, (u_t (σ ψ)) 2)
  have hξ_smooth : ContDiff ℝ (⊤ : ℕ∞) ξ := by
    have hz_sm : ContDiff ℝ (⊤ : ℕ∞) (((projR3 2) ∘ u_t) ∘ σ) :=
      ((projR3 2).contDiff.comp hut_smooth).comp hσ_smooth
    exact ((hρ_smooth.comp hσ_smooth).sub contDiff_const).prodMk hz_sm
  have hξ_per : ∀ ψ : ℝ, ξ (ψ + 2 * Real.pi) = ξ ψ := by
    intro ψ
    dsimp [ξ, ρ_t, u_t]
    rw [hσ_per ψ, hu_per (σ ψ)]
  have hξ_bound : ∀ ψ : ℝ, |(ξ ψ).1| ≤ δ_sec ∧ |(ξ ψ).2| ≤ δ_sec :=
    fun ψ => ⟨hρ_bound (σ ψ), (hAll_base (σ ψ)).2.2.2⟩
  have hPolar_recon : ∀ θ : ℝ, torusSectionPoint ξ (f_t θ) = u_t θ := by
    intro θ
    unfold torusSectionPoint
    dsimp [ξ]
    rw [hσ_left θ, add_sub_cancel]
    have hp_pos : 0 < p_fn (t, θ) := lt_trans (by norm_num) (hAll_base θ).1.2
    have hp_ne : p_fn (t, θ) ≠ 0 := ne_of_gt hp_pos
    have hρ_eq : ρ_t θ = Real.sqrt (p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2) := by
      dsimp [ρ_t, torusRho]; rw [hnorm_sq θ]
    have hρ_pos : 0 < ρ_t θ := by
      rw [hρ_eq]
      exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (q_fn (t, θ))])
    have hρ_ne : ρ_t θ ≠ 0 := ne_of_gt hρ_pos
    have hsqrt_div : Real.sqrt (1 + (q_fn (t, θ) / p_fn (t, θ)) ^ 2) = ρ_t θ / p_fn (t, θ) := by
      have h1 : 1 + (q_fn (t, θ) / p_fn (t, θ)) ^ 2 =
          (p_fn (t, θ) ^ 2 + q_fn (t, θ) ^ 2) / (p_fn (t, θ) ^ 2) := by
        field_simp
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hp_pos), hρ_eq]
    let α := Real.arctan (q_fn (t, θ) / p_fn (t, θ))
    have hcos_α : Real.cos α = p_fn (t, θ) / ρ_t θ := by
      dsimp [α]
      rw [Real.cos_arctan, hsqrt_div, one_div_div]
    have hsin_α : Real.sin α = q_fn (t, θ) / ρ_t θ := by
      dsimp [α]
      rw [Real.sin_arctan, hsqrt_div, div_div_div_cancel_right₀ hp_ne]
    have hf_eq : f_t θ = θ + α := rfl
    have hx_coord : ρ_t θ * Real.cos (f_t θ) = (u_t θ) 0 := by
      rw [hf_eq, Real.cos_add, hcos_α, hsin_α]
      have h0 : u0 (t, θ) = (u_t θ) 0 := rfl
      have h1 : u1 (t, θ) = (u_t θ) 1 := rfl
      have hmul : ρ_t θ * (Real.cos θ * (p_fn (t, θ) / ρ_t θ) -
          Real.sin θ * (q_fn (t, θ) / ρ_t θ)) =
          Real.cos θ * p_fn (t, θ) - Real.sin θ * q_fn (t, θ) := by
        field_simp [hρ_ne]
      rw [hmul]
      dsimp [p_fn, q_fn]
      rw [h0, h1]
      linear_combination (u_t θ) 0 * (Real.cos_sq_add_sin_sq θ)
    have hy_coord : ρ_t θ * Real.sin (f_t θ) = (u_t θ) 1 := by
      rw [hf_eq, Real.sin_add, hcos_α, hsin_α]
      have h0 : u0 (t, θ) = (u_t θ) 0 := rfl
      have h1 : u1 (t, θ) = (u_t θ) 1 := rfl
      have hmul : ρ_t θ * (Real.sin θ * (p_fn (t, θ) / ρ_t θ) +
          Real.cos θ * (q_fn (t, θ) / ρ_t θ)) =
          Real.sin θ * p_fn (t, θ) + Real.cos θ * q_fn (t, θ) := by
        field_simp [hρ_ne]
      rw [hmul]
      dsimp [p_fn, q_fn]
      rw [h0, h1]
      linear_combination (u_t θ) 1 * (Real.cos_sq_add_sin_sq θ)
    ext i
    fin_cases i
    · simpa [BraidClosure.mkR3] using hx_coord
    · simpa [BraidClosure.mkR3] using hy_coord
    · simp [BraidClosure.mkR3]
  have hSec_eq : Φ '' torusSectionSet ξ = Set.range (Γ t) := by
    ext y
    constructor
    · rintro ⟨w, ⟨ψ, rfl⟩, rfl⟩
      refine ⟨σ ψ, ?_⟩
      have h1 := hPolar_recon (σ ψ)
      rw [hσ_right ψ] at h1
      rw [h1]
      exact (Φ.right_inv (hAll_base (σ ψ)).1.1).symm
    · rintro ⟨θ, rfl⟩
      refine ⟨torusSectionPoint ξ (f_t θ), ⟨f_t θ, rfl⟩, ?_⟩
      rw [hPolar_recon θ]
      exact Φ.right_inv (hAll_base θ).1.1
  exact ⟨ξ, hξ_smooth, hξ_per, hξ_bound, hSec_eq⟩


theorem midpoint_subdivision_knot_family_subset (A C : R3) (R : List R3) (ε₀ : ℝ)
    (hSimple : IsSimplePoly (A :: C :: R))
    (hEpsPos : 0 < ε₀)
    (hEpsLe : ε₀ ≤ 1 / 8)
    (hValid : ValidRoundingRadius (A :: C :: R) ε₀) :
    ∃ Γ_sub : ℝ → ℝ → R3,
      IsSmoothKnotFamily Γ_sub ∧
      Set.range (Γ_sub 0) = Set.range (smoothCornerRound (A :: C :: R) ε₀) ∧
      Set.range (Γ_sub 1) =
        Set.range (smoothCornerRound (A :: ((1 / 2 : ℝ) • (A + C)) :: C :: R) ε₀) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ,
        Γ_sub t θ ∈ plPolyImage (A :: C :: R) ∪
          ⋃ k : Fin (A :: C :: R).length, cornerTri (A :: C :: R) ε₀ k) :=
by
  let V : List R3 := A :: C :: R
  let n : ℕ := V.length
  have hn3 : 3 ≤ n := hSimple.1
  have hR1 : 1 ≤ R.length := by
    have hlen : n = R.length + 2 := rfl
    omega
  have hn_ne : n ≠ 0 := by omega
  have hn_pos : 0 < n := by omega
  have hn_real_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_real_ne : (n : ℝ) ≠ 0 := hn_real_pos.ne'
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  let idx0 : Fin V.length := ⟨0, by change 0 < n; omega⟩
  let idx1 : Fin V.length := ⟨1, by change 1 < n; omega⟩
  let cornerArc : R3 → R3 → R3 → ℝ → R3 := fun v d_in d_out u =>
    v + (u / 2) • (d_in + d_out) + (smoothAbs ε₀ u / 2) • (d_out - d_in)
  let subdivS : ℝ → ℝ → R3 := fun β s =>
    let L : ℝ := 1 + β
    let N : ℝ := (n : ℝ) + β
    let q : ℤ := Int.floor ((s + 1 / 2) / N)
    let s₀ : ℝ := s - (q : ℝ) * N
    let d_in_A : R3 := A - plCurve V (-1 : ℝ)
    let d_out_C : R3 := plCurve V (2 : ℝ) - C
    let w : R3 := L⁻¹ • (C - A)
    if s₀ < L / 2 then
      cornerArc A d_in_A w s₀
    else if s₀ < L + 1 / 2 then
      cornerArc C w d_out_C (s₀ - L)
    else
      smoothCornerRound V ε₀ (2 * Real.pi * (s₀ - β) / (n : ℝ))
  let Γ_sub : ℝ → ℝ → R3 := fun t θ =>
    let β : ℝ := symmStep t
    subdivS β (((n : ℝ) + β) * θ / (2 * Real.pi))
  
  have hSymm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact (((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2)
  have hSymm_zero : symmStep 0 = 0 := by
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos le_rfl,
        Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hSymm_ge_one : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have hSymm_one : symmStep 1 = 1 := hSymm_ge_one 1 le_rfl
  have hSymm_bounds : ∀ x : ℝ, 0 ≤ symmStep x ∧ symmStep x ≤ 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    constructor <;> linarith
  have hSymm_symm : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    have hsub : 1 - (1 - x) = x := by ring
    rw [hsub]
    ring
  have hSymm_half : ∀ x : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ symmStep x := by
    intro x hx
    unfold symmStep
    have hmono : Real.smoothTransition (1 - x) ≤ Real.smoothTransition x :=
      Real.smoothTransition.monotone (by linarith)
    linarith
  let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    dsimp [ψ]
    exact ((contDiff_const.mul (hSymm_smooth.comp
      ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const)
  have hψ_bounds : ∀ σ : ℝ, -1 ≤ ψ σ ∧ ψ σ ≤ 1 := by
    intro σ
    rcases hSymm_bounds ((σ + 1) / 2) with ⟨h0, h1⟩
    dsimp [ψ]
    constructor <;> linarith
  have hψ_odd : ∀ σ : ℝ, ψ (-σ) = -ψ σ := by
    intro σ
    dsimp [ψ]
    have harg : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
    rw [harg, hSymm_symm]
    ring
  have hψ_ge_one : ∀ σ : ℝ, 1 ≤ σ → ψ σ = 1 := by
    intro σ hσ
    dsimp [ψ]
    rw [hSymm_ge_one ((σ + 1) / 2) (by linarith)]
    ring
  have hψ_nonneg : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ ψ σ := by
    intro σ hσ
    dsimp [ψ]
    have hh := hSymm_half ((σ + 1) / 2) (by linarith)
    linarith
  have hSAU_deriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
    intro w
    unfold smoothAbsUnit
    have hint : HasDerivAt (fun u => intervalIntegral ψ (-1) u MeasureTheory.volume) (ψ w) w :=
      intervalIntegral.integral_hasDerivAt_right
        (hψ_smooth.continuous.intervalIntegrable (-1) w)
        (hψ_smooth.continuous.stronglyMeasurableAtFilter _ _)
        hψ_smooth.continuous.continuousAt
    exact hint.const_add (1 : ℝ)
  have hSAU_diff : Differentiable ℝ smoothAbsUnit := fun w => (hSAU_deriv w).differentiableAt
  have hSAU_deriv_eq : deriv smoothAbsUnit = ψ := funext fun w => (hSAU_deriv w).deriv
  have hSAU_smooth : ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit :=
    contDiff_infty_iff_deriv.mpr ⟨hSAU_diff, by rw [hSAU_deriv_eq]; exact hψ_smooth⟩
  have hSAU_even : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    let h_ev : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
    have h_ev_hd : ∀ w : ℝ, HasDerivAt h_ev 0 w := by
      intro w
      have hneg : HasDerivAt (fun x : ℝ => -x) (-1 : ℝ) w := (hasDerivAt_id w).neg
      have hcomp : HasDerivAt (smoothAbsUnit ∘ fun x : ℝ => -x) ((-1 : ℝ) • ψ (-w)) w :=
        HasDerivAt.scomp w (hSAU_deriv (-w)) hneg
      have hsub : HasDerivAt h_ev ((-1 : ℝ) • ψ (-w) - ψ w) w := hcomp.sub (hSAU_deriv w)
      have hz : (-1 : ℝ) • ψ (-w) - ψ w = 0 := by
        rw [hψ_odd w]
        simp
      rwa [hz] at hsub
    intro w
    have hconst : h_ev w = h_ev 0 :=
      is_const_of_deriv_eq_zero (fun x => (h_ev_hd x).differentiableAt)
        (fun x => (h_ev_hd x).deriv) w 0
    have h0 : h_ev 0 = 0 := by dsimp [h_ev]; norm_num
    rw [h0] at hconst
    dsimp [h_ev] at hconst
    linarith
  have hSAU_neg_one : smoothAbsUnit (-1) = 1 := by
    unfold smoothAbsUnit
    rw [intervalIntegral.integral_same]
    ring
  have hSAU_one : smoothAbsUnit 1 = 1 := by
    have h := hSAU_even 1
    linarith [hSAU_neg_one]
  have hSAU_outer_and_abs :
      (∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w) ∧
      (∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w) ∧
      (∀ w : ℝ, |w| ≤ smoothAbsUnit w) := by
    let g : ℝ → ℝ := fun w => w - smoothAbsUnit w
    have hg_hd : ∀ w : ℝ, HasDerivAt g (1 - ψ w) w :=
      fun w => (hasDerivAt_id w).sub (hSAU_deriv w)
    have hg_diff : Differentiable ℝ g := fun w => (hg_hd w).differentiableAt
    have hg_mono : Monotone g :=
      monotone_of_deriv_nonneg hg_diff (fun w => by
        rw [(hg_hd w).deriv]
        linarith [(hψ_bounds w).2])
    have hg_anti : AntitoneOn g (Set.Ici (1 : ℝ)) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 1)
        hg_diff.continuous.continuousOn hg_diff.differentiableOn
        (fun x hx => by
          have hx1 : (1 : ℝ) ≤ x := interior_subset hx
          rw [(hg_hd x).deriv, hψ_ge_one x hx1]
          norm_num)
    have hg1 : g 1 = 0 := by dsimp [g]; rw [hSAU_one]; ring
    have hpos : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      intro w hw
      have hle1 : g 1 ≤ g w := hg_mono hw
      have hle2 : g w ≤ g 1 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
      have hgw : g w = 0 := by linarith
      dsimp [g] at hgw
      linarith
    have hneg : ∀ w : ℝ, w ≤ -1 → smoothAbsUnit w = -w := by
      intro w hw
      rw [← hSAU_even w, hpos (-w) (by linarith)]
    have hw_le : ∀ w : ℝ, w ≤ smoothAbsUnit w := by
      intro w
      rcases le_total w 1 with hw1 | hw1
      · have hle : g w ≤ g 1 := hg_mono hw1
        rw [hg1] at hle
        dsimp [g] at hle
        linarith
      · rw [hpos w hw1]
    refine ⟨hpos, hneg, fun w => abs_le.mpr ⟨?_, hw_le w⟩⟩
    have hnw := hw_le (-w)
    rw [hSAU_even w] at hnw
    linarith
  have hSAU_le_one : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
    have hmono0 : MonotoneOn smoothAbsUnit (Set.Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        hSAU_diff.continuous.continuousOn hSAU_diff.differentiableOn
        (fun x hx => by
          rw [hSAU_deriv_eq]
          exact hψ_nonneg x (interior_subset hx))
    intro w hw
    have habs_eq : smoothAbsUnit |w| = smoothAbsUnit w := by
      rcases le_or_gt 0 w with hw0 | hw0
      · rw [abs_of_nonneg hw0]
      · rw [abs_of_neg hw0, hSAU_even w]
    rw [← habs_eq, ← hSAU_one]
    exact hmono0 (Set.mem_Ici.mpr (abs_nonneg w)) (Set.mem_Ici.mpr zero_le_one) hw
  have hSA_apply : ∀ u : ℝ, smoothAbs ε₀ u = ε₀ * smoothAbsUnit (u / ε₀) := by
    intro u
    unfold smoothAbs
    rw [if_neg (not_le.mpr hEpsPos)]
  have hSA_eq : smoothAbs ε₀ = fun u => ε₀ * smoothAbsUnit (u / ε₀) := funext hSA_apply
  have hSA_smooth : ContDiff ℝ (⊤ : ℕ∞) (smoothAbs ε₀) := by
    rw [hSA_eq]
    exact contDiff_const.mul (hSAU_smooth.comp (contDiff_id.div_const ε₀))
  have hSA_deriv : ∀ u : ℝ, HasDerivAt (smoothAbs ε₀) (ψ (u / ε₀)) u := by
    intro u
    rw [hSA_eq]
    have hdiv : HasDerivAt (fun x : ℝ => x / ε₀) (1 / ε₀) u := by
      simpa using (hasDerivAt_id u).div_const ε₀
    have hcomp : HasDerivAt (smoothAbsUnit ∘ fun x : ℝ => x / ε₀)
        ((1 / ε₀) • ψ (u / ε₀)) u :=
      HasDerivAt.scomp u (hSAU_deriv (u / ε₀)) hdiv
    have hmul : HasDerivAt (fun x : ℝ => ε₀ * smoothAbsUnit (x / ε₀))
        (ε₀ * ((1 / ε₀) • ψ (u / ε₀))) u := hcomp.const_mul ε₀
    have hval : ε₀ * ((1 / ε₀) • ψ (u / ε₀)) = ψ (u / ε₀) := by
      simp only [smul_eq_mul]
      field_simp [hEpsPos.ne']
    rwa [hval] at hmul
  have hSA_neg : ∀ u : ℝ, u ≤ -ε₀ → smoothAbs ε₀ u = -u := by
    intro u hu
    rw [hSA_apply u]
    have hq : u / ε₀ ≤ -1 := (div_le_iff₀ hEpsPos).mpr (by linarith)
    rw [hSAU_outer_and_abs.2.1 (u / ε₀) hq]
    field_simp [hEpsPos.ne']
  have hSA_pos : ∀ u : ℝ, ε₀ ≤ u → smoothAbs ε₀ u = u := by
    intro u hu
    rw [hSA_apply u]
    have hq : 1 ≤ u / ε₀ := (le_div_iff₀ hEpsPos).mpr (by linarith)
    rw [hSAU_outer_and_abs.1 (u / ε₀) hq]
    field_simp [hEpsPos.ne']
  have hSA_ge_abs : ∀ u : ℝ, |u| ≤ smoothAbs ε₀ u := by
    intro u
    rw [hSA_apply u, mul_comm]
    have hq := hSAU_outer_and_abs.2.2 (u / ε₀)
    rw [abs_div, abs_of_pos hEpsPos] at hq
    exact (div_le_iff₀ hEpsPos).mp hq
  have hSA_le_eps : ∀ u : ℝ, |u| ≤ ε₀ → smoothAbs ε₀ u ≤ ε₀ := by
    intro u hu
    rw [hSA_apply u]
    have hq : |u / ε₀| ≤ 1 := by
      rw [abs_div, abs_of_pos hEpsPos]
      exact (div_le_one hEpsPos).mpr hu
    have hle := hSAU_le_one (u / ε₀) hq
    nlinarith
  have hArc_neg : ∀ (v d_in d_out : R3) (u : ℝ),
      u ≤ -ε₀ → cornerArc v d_in d_out u = v + u • d_in := by
    intro v d_in d_out u hu
    dsimp [cornerArc]
    rw [hSA_neg u hu]
    module
  have hArc_pos : ∀ (v d_in d_out : R3) (u : ℝ),
      ε₀ ≤ u → cornerArc v d_in d_out u = v + u • d_out := by
    intro v d_in d_out u hu
    dsimp [cornerArc]
    rw [hSA_pos u hu]
    module
  have hArc_hd : ∀ (v d_in d_out : R3) (u : ℝ),
      let μ := symmStep ((u / ε₀ + 1) / 2)
      HasDerivAt (cornerArc v d_in d_out) ((1 - μ) • d_in + μ • d_out) u := by
    intro v d_in d_out u
    dsimp only [cornerArc]
    let μ := symmStep ((u / ε₀ + 1) / 2)
    have hu_hd : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) u := by
      simpa using (hasDerivAt_id u).div_const 2
    have hsa_hd : HasDerivAt (fun x : ℝ => smoothAbs ε₀ x / 2) ((2 * μ - 1) / 2) u := by
      simpa [ψ, μ] using (hSA_deriv u).div_const 2
    have hsum := ((hasDerivAt_const u v).add (hu_hd.smul_const (d_in + d_out))).add
      (hsa_hd.smul_const (d_out - d_in))
    have hvec : (0 : R3) + (1 / 2 : ℝ) • (d_in + d_out) +
        ((2 * μ - 1) / 2 : ℝ) • (d_out - d_in) = (1 - μ) • d_in + μ • d_out := by
      module
    rwa [hvec] at hsum
  have hArc_reg : ∀ (v d_in d_out b : R3),
      0 < inner ℝ b d_in → 0 < inner ℝ b d_out →
      (∀ u : ℝ, deriv (cornerArc v d_in d_out) u ≠ 0) ∧
      Function.Injective (cornerArc v d_in d_out) := by
    intro v d_in d_out b hb_in hb_out
    let f : ℝ → ℝ := fun u => inner ℝ b (cornerArc v d_in d_out u)
    let f' : ℝ → ℝ := fun u =>
      let μ := symmStep ((u / ε₀ + 1) / 2)
      (1 - μ) * inner ℝ b d_in + μ * inner ℝ b d_out
    have hf_pos : ∀ u : ℝ, 0 < f' u := by
      intro u
      dsimp only [f']
      rcases hSymm_bounds ((u / ε₀ + 1) / 2) with ⟨h0, h1⟩
      rcases eq_or_lt_of_le h0 with hμ0 | hμ_pos
      · rw [← hμ0]
        linarith
      · have hp1 : 0 ≤ (1 - symmStep ((u / ε₀ + 1) / 2)) * inner ℝ b d_in :=
          mul_nonneg (by linarith) hb_in.le
        have hp2 : 0 < symmStep ((u / ε₀ + 1) / 2) * inner ℝ b d_out :=
          mul_pos hμ_pos hb_out
        linarith
    have hf_hd : ∀ u : ℝ, HasDerivAt f (f' u) u := by
      intro u
      have hin := (hasDerivAt_const u b).inner ℝ (hArc_hd v d_in d_out u)
      have hval : inner ℝ b ((1 - symmStep ((u / ε₀ + 1) / 2)) • d_in +
          symmStep ((u / ε₀ + 1) / 2) • d_out) +
          inner ℝ (0 : R3) (cornerArc v d_in d_out u) = f' u := by
        rw [inner_zero_left, add_zero, inner_add_right,
            real_inner_smul_right, real_inner_smul_right]
      rwa [hval] at hin
    have hf_mono : StrictMono f := strictMono_of_hasDerivAt_pos hf_hd hf_pos
    refine ⟨?_, fun u₁ u₂ heq => hf_mono.injective (congr_arg (inner ℝ b) heq)⟩
    intro u hzero
    have hd_eq : deriv (cornerArc v d_in d_out) u =
        (1 - symmStep ((u / ε₀ + 1) / 2)) • d_in +
          symmStep ((u / ε₀ + 1) / 2) • d_out :=
      (hArc_hd v d_in d_out u).deriv
    rw [hzero] at hd_eq
    have hin0 : f' u = 0 := by
      dsimp [f']
      have h := congr_arg (inner ℝ b) hd_eq.symm
      rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h
      exact h
    linarith [hf_pos u]
  
  have hpl_per : ∀ (W : List R3), 3 ≤ W.length → ∀ (x : ℝ) (m : ℤ),
      plCurve W (x + (m : ℝ) * (W.length : ℝ)) = plCurve W x := by
    intro W hW x m
    have hW_ne : W.length ≠ 0 := by omega
    have hW_real_ne : (W.length : ℝ) ≠ 0 := by exact_mod_cast hW_ne
    unfold plCurve
    rw [dif_neg hW_ne, dif_neg hW_ne]
    dsimp only
    have hdiv : (x + (m : ℝ) * (W.length : ℝ)) / (W.length : ℝ) =
        x / (W.length : ℝ) + (m : ℝ) := by
      field_simp [hW_real_ne]
    have hs_eq : (x + (m : ℝ) * (W.length : ℝ)) -
        (W.length : ℝ) * (Int.floor ((x + (m : ℝ) * (W.length : ℝ)) / (W.length : ℝ)) : ℝ) =
        x - (W.length : ℝ) * (Int.floor (x / (W.length : ℝ)) : ℝ) := by
      rw [hdiv, Int.floor_add_intCast]
      push_cast
      ring
    simp only [hs_eq]
  have hpl_edge : ∀ (W : List R3) (hW : 3 ≤ W.length) (j : ℕ) (hj : j < W.length) (α : ℝ),
      0 ≤ α → α < 1 →
      plCurve W ((j : ℝ) + α) =
        (1 - α) • W[j]'hj +
          α • W[(j + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
    intro W hW j hj α hα0 hα1
    have hW_ne : W.length ≠ 0 := by omega
    have hW_pos : (0 : ℝ) < (W.length : ℝ) := by exact_mod_cast (by omega : 0 < W.length)
    have hj_add_le : (j : ℝ) + 1 ≤ (W.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
    unfold plCurve
    rw [dif_neg hW_ne]
    dsimp only
    have hfl0 : Int.floor (((j : ℝ) + α) / (W.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      refine ⟨by norm_num; positivity, ?_⟩
      norm_num
      exact (div_lt_one hW_pos).mpr (by linarith)
    have hs_val : (j : ℝ) + α -
        (W.length : ℝ) * (Int.floor (((j : ℝ) + α) / (W.length : ℝ)) : ℝ) = (j : ℝ) + α := by
      rw [hfl0]
      ring
    simp only [hs_val]
    have hflj : Int.floor ((j : ℝ) + α) = (j : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hk_val : (Int.floor ((j : ℝ) + α)).toNat = j := by
      rw [hflj, Int.toNat_natCast]
    simp only [hk_val]
    have hsub : (j : ℝ) + α - (j : ℝ) = α := by ring
    have hmod : j % W.length = j := Nat.mod_eq_of_lt hj
    simp only [hsub, hmod]
  have hpl_nat : ∀ (W : List R3) (hW : 3 ≤ W.length) (j : ℕ) (hj : j < W.length),
      plCurve W (j : ℝ) = W[j]'hj := by
    intro W hW j hj
    have h := hpl_edge W hW j hj 0 le_rfl zero_lt_one
    simpa using h
  have hpl_nat_succ : ∀ (W : List R3) (hW : 3 ≤ W.length) (j : ℕ) (hj : j < W.length),
      plCurve W ((j : ℝ) + 1) = W[(j + 1) % W.length]'(Nat.mod_lt _ (by omega)) := by
    intro W hW j hj
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj1 | hj_eq
    · have hcast : (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, hpl_nat W hW (j + 1) hj1]
      simp [Nat.mod_eq_of_lt hj1]
    · have hcast : (j : ℝ) + 1 = (0 : ℝ) + ((1 : ℤ) : ℝ) * (W.length : ℝ) := by
        have h : ((j + 1 : ℕ) : ℝ) = (W.length : ℝ) := by exact_mod_cast hj_eq
        push_cast at h ⊢
        linarith
      have h0_eq : plCurve W (0 : ℝ) = W[0]'(by omega) := by
        simpa using hpl_nat W hW 0 (by omega)
      have hj_eq' : j + 1 = W.length := hj_eq
      rw [hcast, hpl_per W hW 0 1, h0_eq]
      simp [hj_eq']
  have hpl_int_seg : ∀ (W : List R3), 3 ≤ W.length → ∀ (k : ℤ) (α : ℝ),
      0 ≤ α → α ≤ 1 →
      plCurve W ((k : ℝ) + α) =
        (1 - α) • plCurve W (k : ℝ) + α • plCurve W ((k : ℝ) + 1) := by
    intro W hW k α hα0 hα1
    rcases lt_or_eq_of_le hα1 with hα_lt | rfl
    · let Mz : ℤ := (W.length : ℤ)
      have hMz_pos : 0 < Mz := by dsimp [Mz]; omega
      let q : ℤ := k / Mz
      let r_int : ℤ := k % Mz
      have hr0 : 0 ≤ r_int := Int.emod_nonneg k hMz_pos.ne'
      have hr_lt : r_int < Mz := Int.emod_lt_of_pos k hMz_pos
      let r : ℕ := r_int.toNat
      have hr_cast : (r : ℤ) = r_int := Int.toNat_of_nonneg hr0
      have hr_nat_lt : r < W.length := by
        have : (r : ℤ) < (W.length : ℤ) := by rw [hr_cast]; exact hr_lt
        exact_mod_cast this
      have hk_eq : k = (r : ℤ) + q * Mz := by
        have hdiv := Int.emod_add_mul_ediv k Mz
        dsimp [r_int, q] at hdiv ⊢
        rw [hr_cast]
        linarith
      have hk_real : (k : ℝ) = (r : ℝ) + (q : ℝ) * (W.length : ℝ) := by
        have h := congr_arg (fun z : ℤ => (z : ℝ)) hk_eq
        simpa [Mz] using h
      have h1 : plCurve W ((k : ℝ) + α) = plCurve W ((r : ℝ) + α) := by
        rw [show (k : ℝ) + α = ((r : ℝ) + α) + (q : ℝ) * (W.length : ℝ) by linarith [hk_real]]
        exact hpl_per W hW ((r : ℝ) + α) q
      have h2 : plCurve W (k : ℝ) = plCurve W (r : ℝ) := by
        rw [hk_real]
        exact hpl_per W hW (r : ℝ) q
      have h3 : plCurve W ((k : ℝ) + 1) = plCurve W ((r : ℝ) + 1) := by
        rw [show (k : ℝ) + 1 = ((r : ℝ) + 1) + (q : ℝ) * (W.length : ℝ) by linarith [hk_real]]
        exact hpl_per W hW ((r : ℝ) + 1) q
      rw [h1, h2, h3, hpl_edge W hW r hr_nat_lt α hα0 hα_lt,
          hpl_nat W hW r hr_nat_lt, hpl_nat_succ W hW r hr_nat_lt]
    · simp
  have hSCR_base : ∀ (W : List R3), 3 ≤ W.length → ∀ θ : ℝ,
      let s := (W.length : ℝ) * θ / (2 * Real.pi)
      let k := Int.floor (s + 1 / 2)
      smoothCornerRound W ε₀ θ =
        cornerArc (plCurve W (k : ℝ))
          (plCurve W (k : ℝ) - plCurve W ((k : ℝ) - 1))
          (plCurve W ((k : ℝ) + 1) - plCurve W (k : ℝ))
          (s - (k : ℝ)) := by
    intro W hW θ
    have hW_ne : W.length ≠ 0 := by omega
    unfold smoothCornerRound
    rw [dif_neg hW_ne]
    dsimp only [cornerArc]
    let s : ℝ := (W.length : ℝ) * θ / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    let Mz : ℤ := (W.length : ℤ)
    have hMz_pos : 0 < Mz := by dsimp [Mz]; omega
    let q : ℤ := k / Mz
    let idx : ℕ := (k % Mz).toNat
    have hrem0 : 0 ≤ k % Mz := Int.emod_nonneg k hMz_pos.ne'
    have hrem_lt : k % Mz < Mz := Int.emod_lt_of_pos k hMz_pos
    have hidx_cast : (idx : ℤ) = k % Mz := Int.toNat_of_nonneg hrem0
    have hidx_lt : idx < W.length := by
      have : (idx : ℤ) < (W.length : ℤ) := by rw [hidx_cast]; exact hrem_lt
      exact_mod_cast this
    have hk_eq : k = (idx : ℤ) + q * Mz := by
      have hdiv := Int.emod_add_mul_ediv k Mz
      dsimp [q] at hdiv ⊢
      rw [hidx_cast]
      linarith
    have hk_real : (k : ℝ) = (idx : ℝ) + (q : ℝ) * (W.length : ℝ) := by
      have h := congr_arg (fun z : ℤ => (z : ℝ)) hk_eq
      simpa [Mz] using h
    have hv_curr : W[idx % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hW_ne)) =
        plCurve W (k : ℝ) := by
      have hmod : idx % W.length = idx := Nat.mod_eq_of_lt hidx_lt
      rw [hk_real, hpl_per W hW (idx : ℝ) q, hpl_nat W hW idx hidx_lt]
      simp [hmod]
    have hv_next : W[(idx + 1) % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hW_ne)) =
        plCurve W ((k : ℝ) + 1) := by
      rw [show (k : ℝ) + 1 = ((idx : ℝ) + 1) + (q : ℝ) * (W.length : ℝ) by linarith [hk_real],
          hpl_per W hW ((idx : ℝ) + 1) q, hpl_nat_succ W hW idx hidx_lt]
    have hv_prev : W[(idx + W.length - 1) % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hW_ne)) =
        plCurve W ((k : ℝ) - 1) := by
      rw [show (k : ℝ) - 1 = ((idx : ℝ) - 1) + (q : ℝ) * (W.length : ℝ) by linarith [hk_real],
          hpl_per W hW ((idx : ℝ) - 1) q]
      rcases Nat.eq_zero_or_pos idx with hidx0 | hidx_pos
      · have hmod : (idx + W.length - 1) % W.length = W.length - 1 := by
          rw [hidx0, Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hcast : (idx : ℝ) - 1 =
            ((W.length - 1 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) * (W.length : ℝ) := by
          rw [hidx0, Nat.cast_zero, Nat.cast_sub (by omega : 1 ≤ W.length), Nat.cast_one]
          push_cast
          ring
        rw [hcast, hpl_per W hW ((W.length - 1 : ℕ) : ℝ) (-1),
            hpl_nat W hW (W.length - 1) (by omega)]
        simp [hmod]
      · have hsub_eq : idx + W.length - 1 = (idx - 1) + W.length := by omega
        have hmod : (idx + W.length - 1) % W.length = idx - 1 := by
          rw [hsub_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hcast : (idx : ℝ) - 1 = ((idx - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hidx_pos, Nat.cast_one]
        rw [hcast, hpl_nat W hW (idx - 1) (by omega)]
        simp [hmod]
    simp only [s, k, idx, Mz] at hv_curr hv_next hv_prev ⊢
    rw [hv_curr, hv_next, hv_prev]
  have hSCR_win : ∀ (W : List R3), 3 ≤ W.length → ∀ (k : ℤ) (s_tilde : ℝ),
      (k : ℝ) - 1 + ε₀ ≤ s_tilde → s_tilde ≤ (k : ℝ) + 1 - ε₀ →
      smoothCornerRound W ε₀ (2 * Real.pi * s_tilde / (W.length : ℝ)) =
        cornerArc (plCurve W (k : ℝ))
          (plCurve W (k : ℝ) - plCurve W ((k : ℝ) - 1))
          (plCurve W ((k : ℝ) + 1) - plCurve W (k : ℝ))
          (s_tilde - (k : ℝ)) := by
    intro W hW k s_tilde hlo hhi
    have hW_real_ne : (W.length : ℝ) ≠ 0 := by exact_mod_cast (by omega : W.length ≠ 0)
    have hbase := hSCR_base W hW (2 * Real.pi * s_tilde / (W.length : ℝ))
    have hs_eq : (W.length : ℝ) * (2 * Real.pi * s_tilde / (W.length : ℝ)) / (2 * Real.pi) =
        s_tilde := by
      field_simp [hW_real_ne, h2pi_ne]
    dsimp only at hbase
    rw [hs_eq] at hbase
    rw [hbase]
    rcases lt_trichotomy s_tilde ((k : ℝ) - 1 / 2) with hlt1 | heq1 | hgt1
    · have hfl : Int.floor (s_tilde + 1 / 2) = k - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨by linarith, by linarith⟩
      rw [hfl]
      push_cast
      rw [show (k : ℝ) - 1 + 1 = (k : ℝ) by ring,
          hArc_pos _ _ _ (s_tilde - ((k : ℝ) - 1)) (by linarith),
          hArc_neg _ _ _ (s_tilde - (k : ℝ)) (by linarith)]
      module
    · have hfl : Int.floor (s_tilde + 1 / 2) = k := by
        rw [heq1, show (k : ℝ) - 1 / 2 + 1 / 2 = (k : ℝ) by ring]
        exact Int.floor_intCast k
      rw [hfl]
    · rcases lt_or_ge s_tilde ((k : ℝ) + 1 / 2) with hlt2 | hge2
      · have hfl : Int.floor (s_tilde + 1 / 2) = k := by
          rw [Int.floor_eq_iff]
          exact ⟨by linarith, by linarith⟩
        rw [hfl]
      · have hfl : Int.floor (s_tilde + 1 / 2) = k + 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by linarith, by linarith⟩
        rw [hfl]
        push_cast
        rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring,
            hArc_neg _ _ _ (s_tilde - ((k : ℝ) + 1)) (by linarith),
            hArc_pos _ _ _ (s_tilde - (k : ℝ)) (by linarith)]
        module
  have hV0 : plCurve V (0 : ℝ) = A := by
    simpa [V] using hpl_nat V hn3 0 idx0.isLt
  have hV1 : plCurve V (1 : ℝ) = C := by
    simpa [V] using hpl_nat V hn3 1 idx1.isLt
  have hVn : plCurve V (n : ℝ) = A := by
    rw [show (n : ℝ) = (0 : ℝ) + ((1 : ℤ) : ℝ) * (V.length : ℝ) by push_cast [n]; ring,
        hpl_per V hn3 0 1, hV0]
  have hVn_m1 : plCurve V ((n : ℝ) - 1) = plCurve V (-1 : ℝ) := by
    rw [show (n : ℝ) - 1 = (-1 : ℝ) + ((1 : ℤ) : ℝ) * (V.length : ℝ) by push_cast [n]; ring,
        hpl_per V hn3 (-1) 1]
  have hSub_per : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ (m : ℤ) (s : ℝ),
      subdivS β (s + (m : ℝ) * ((n : ℝ) + β)) = subdivS β s := by
    rintro β ⟨hβ0, hβ1⟩ m s
    let N : ℝ := (n : ℝ) + β
    have hN_ne : N ≠ 0 := by dsimp [N]; linarith
    dsimp only [subdivS]
    have hdiv : (s + (m : ℝ) * N + 1 / 2) / N = (s + 1 / 2) / N + (m : ℝ) := by
      field_simp [hN_ne]
      ring
    have hs0_eq : (s + (m : ℝ) * N) -
        (Int.floor ((s + (m : ℝ) * N + 1 / 2) / N) : ℝ) * N =
        s - (Int.floor ((s + 1 / 2) / N) : ℝ) * N := by
      rw [hdiv, Int.floor_add_intCast]
      push_cast
      ring
    dsimp only [N] at hs0_eq
    simp only [hs0_eq]
  have hWinA : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ (m : ℤ) (s : ℝ),
      let L := 1 + β;
      let N := (n : ℝ) + β;
      let σ := s - (m : ℝ) * N;
      (-1 : ℝ) + ε₀ ≤ σ → σ ≤ L - ε₀ →
      subdivS β s = cornerArc A (A - plCurve V (-1 : ℝ)) (L⁻¹ • (C - A)) σ := by
    rintro β ⟨hβ0, hβ1⟩ m s L N σ hlo hhi
    have hL_ne : L ≠ 0 := by dsimp [L]; linarith
    have hN_pos : 0 < N := by dsimp [N]; linarith
    have hs_decomp : s = σ + (m : ℝ) * N := by dsimp [σ]; ring
    rw [hs_decomp, hSub_per β ⟨hβ0, hβ1⟩ m σ]
    dsimp only [subdivS]
    change (let q := Int.floor ((σ + 1 / 2) / N);
      let s₀ := σ - (q : ℝ) * N;
      if s₀ < L / 2 then cornerArc A (A - plCurve V (-1 : ℝ)) (L⁻¹ • (C - A)) s₀
      else if s₀ < L + 1 / 2 then cornerArc C (L⁻¹ • (C - A)) (plCurve V (2 : ℝ) - C) (s₀ - L)
      else smoothCornerRound V ε₀ (2 * Real.pi * (s₀ - β) / (n : ℝ))) =
      cornerArc A (A - plCurve V (-1 : ℝ)) (L⁻¹ • (C - A)) σ
    rcases lt_or_ge σ (-1 / 2) with hσ_neg | hσ_ge
    · have hfl : Int.floor ((σ + 1 / 2) / N) = -1 := by
        rw [Int.floor_eq_iff]
        push_cast
        refine ⟨(le_div_iff₀ hN_pos).mpr (by dsimp [N]; linarith),
                (div_lt_iff₀ hN_pos).mpr (by linarith)⟩
      rw [hfl]
      push_cast
      have hs0_eq : σ - (-1 : ℝ) * N = σ + N := by ring
      rw [hs0_eq]
      have hnot1 : ¬ (σ + N < L / 2) := by dsimp [L, N]; linarith
      have hnot2 : ¬ (σ + N < L + 1 / 2) := by dsimp [L, N]; linarith
      rw [if_neg hnot1, if_neg hnot2]
      have hsub_β : σ + N - β = (n : ℝ) + σ := by dsimp [N]; ring
      rw [hsub_β, hSCR_win V hn3 (n : ℤ) ((n : ℝ) + σ)
        (by push_cast; linarith) (by push_cast; linarith)]
      push_cast
      have harg : (n : ℝ) + σ - (n : ℝ) = σ := by ring
      rw [harg, hVn, hVn_m1, hArc_neg _ _ _ σ (by linarith), hArc_neg _ _ _ σ (by linarith)]
    · have hfl : Int.floor ((σ + 1 / 2) / N) = 0 := by
        rw [Int.floor_eq_iff]
        norm_num
        refine ⟨div_nonneg (by linarith) hN_pos.le,
                (div_lt_one hN_pos).mpr (by dsimp [L, N] at hhi ⊢; linarith)⟩
      rw [hfl]
      simp only [Int.cast_zero, zero_mul, sub_zero]
      rcases lt_or_ge σ (L / 2) with hσ_ltL2 | hσ_geL2
      · rw [if_pos hσ_ltL2]
      · rw [if_neg (not_lt.mpr hσ_geL2), if_pos (by linarith)]
        have hσ_pos : ε₀ ≤ σ := by dsimp [L] at hσ_geL2; linarith
        rw [hArc_neg _ _ _ (σ - L) (by linarith), hArc_pos _ _ _ σ hσ_pos,
            smul_smul, smul_smul, sub_mul, mul_inv_cancel₀ hL_ne]
        module
  have hWinC : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ (m : ℤ) (s : ℝ),
      let L := 1 + β;
      let N := (n : ℝ) + β;
      let σ := s - (m : ℝ) * N;
      ε₀ ≤ σ → σ ≤ L + 1 - ε₀ →
      subdivS β s = cornerArc C (L⁻¹ • (C - A)) (plCurve V (2 : ℝ) - C) (σ - L) := by
    rintro β ⟨hβ0, hβ1⟩ m s L N σ hlo hhi
    have hL_ne : L ≠ 0 := by dsimp [L]; linarith
    have hN_pos : 0 < N := by dsimp [N]; linarith
    have hs_decomp : s = σ + (m : ℝ) * N := by dsimp [σ]; ring
    rw [hs_decomp, hSub_per β ⟨hβ0, hβ1⟩ m σ]
    dsimp only [subdivS]
    change (let q := Int.floor ((σ + 1 / 2) / N);
      let s₀ := σ - (q : ℝ) * N;
      if s₀ < L / 2 then cornerArc A (A - plCurve V (-1 : ℝ)) (L⁻¹ • (C - A)) s₀
      else if s₀ < L + 1 / 2 then cornerArc C (L⁻¹ • (C - A)) (plCurve V (2 : ℝ) - C) (s₀ - L)
      else smoothCornerRound V ε₀ (2 * Real.pi * (s₀ - β) / (n : ℝ))) =
      cornerArc C (L⁻¹ • (C - A)) (plCurve V (2 : ℝ) - C) (σ - L)
    have hfl : Int.floor ((σ + 1 / 2) / N) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      refine ⟨div_nonneg (by linarith) hN_pos.le,
              (div_lt_one hN_pos).mpr (by dsimp [L, N] at hhi ⊢; linarith)⟩
    rw [hfl]
    simp only [Int.cast_zero, zero_mul, sub_zero]
    rcases lt_or_ge σ (L / 2) with hσ1 | hσ1
    · rw [if_pos hσ1]
      have hsub_le : σ - L ≤ -ε₀ := by dsimp [L] at hσ1 ⊢; linarith
      have hsc : (σ - L) * L⁻¹ = σ * L⁻¹ - 1 := by
        rw [sub_mul, mul_inv_cancel₀ hL_ne]
      rw [hArc_pos _ _ _ σ hlo, hArc_neg _ _ _ (σ - L) hsub_le,
          smul_smul, smul_smul, hsc]
      module
    · rw [if_neg (not_lt.mpr hσ1)]
      rcases lt_or_ge σ (L + 1 / 2) with hσ2 | hσ2
      · rw [if_pos hσ2]
      · rw [if_neg (not_lt.mpr hσ2)]
        have hwin2 := hSCR_win V hn3 2 (σ - β)
          (by push_cast; dsimp [L] at hσ2; linarith)
          (by push_cast; dsimp [L] at hhi; linarith)
        rw [hwin2]
        push_cast
        rw [show (2 : ℝ) - 1 = 1 by ring, hV1,
            hArc_neg _ _ _ (σ - β - 2) (by dsimp [L] at hhi; linarith),
            hArc_pos _ _ _ (σ - L) (by linarith)]
        have hexp : σ - β - 2 = σ - L - 1 := by dsimp [L]; ring
        rw [hexp]
        module
  have hWinR : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ (m : ℤ) (s : ℝ) (r : ℕ),
      2 ≤ r → r < n →
      let N := (n : ℝ) + β;
      let σ := s - (m : ℝ) * N;
      (r : ℝ) - 1 + ε₀ ≤ σ - β → σ - β ≤ (r : ℝ) + 1 - ε₀ →
      subdivS β s =
        cornerArc (plCurve V (r : ℝ))
          (plCurve V (r : ℝ) - plCurve V ((r : ℝ) - 1))
          (plCurve V ((r : ℝ) + 1) - plCurve V (r : ℝ))
          (σ - β - (r : ℝ)) := by
    rintro β ⟨hβ0, hβ1⟩ m s r hr2 hr_lt N σ hlo hhi
    let L : ℝ := 1 + β
    have hN_pos : 0 < N := by dsimp [N]; linarith
    have hr_real2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hr_real_le : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hr_lt)
    have hs_decomp : s = σ + (m : ℝ) * N := by dsimp [σ]; ring
    rw [hs_decomp, hSub_per β ⟨hβ0, hβ1⟩ m σ]
    dsimp only [subdivS]
    change (let q := Int.floor ((σ + 1 / 2) / N);
      let s₀ := σ - (q : ℝ) * N;
      if s₀ < L / 2 then cornerArc A (A - plCurve V (-1 : ℝ)) (L⁻¹ • (C - A)) s₀
      else if s₀ < L + 1 / 2 then cornerArc C (L⁻¹ • (C - A)) (plCurve V (2 : ℝ) - C) (s₀ - L)
      else smoothCornerRound V ε₀ (2 * Real.pi * (s₀ - β) / (n : ℝ))) =
      cornerArc (plCurve V (r : ℝ))
        (plCurve V (r : ℝ) - plCurve V ((r : ℝ) - 1))
        (plCurve V ((r : ℝ) + 1) - plCurve V (r : ℝ))
        (σ - β - (r : ℝ))
    rcases lt_or_ge σ (N - 1 / 2) with hσ_ltN | hσ_geN
    · have hfl : Int.floor ((σ + 1 / 2) / N) = 0 := by
        rw [Int.floor_eq_iff]
        norm_num
        have hpos_num : 0 ≤ σ + 1 / 2 := by linarith
        refine ⟨div_nonneg hpos_num hN_pos.le, (div_lt_one hN_pos).mpr (by linarith)⟩
      rw [hfl]
      simp only [Int.cast_zero, zero_mul, sub_zero]
      have hnot1 : ¬ (σ < L / 2) := by dsimp [L]; linarith
      rw [if_neg hnot1]
      rcases lt_or_ge σ (L + 1 / 2) with hσ_ltL | hσ_geL
      · rw [if_pos hσ_ltL]
        have hr_lt3_real : (r : ℝ) < 3 := by dsimp [L] at hσ_ltL; linarith
        have hr_lt3 : r < 3 := by exact_mod_cast hr_lt3_real
        have hr_eq2 : r = 2 := by omega
        subst hr_eq2
        norm_num only [Nat.cast_ofNat] at hlo hhi ⊢
        rw [hV1,
            hArc_pos _ _ _ (σ - L) (by dsimp [L]; linarith),
            hArc_neg _ _ _ (σ - β - 2) (by dsimp [L] at hσ_ltL; linarith)]
        have hexp : σ - L = σ - β - 1 := by dsimp [L]; ring
        rw [hexp]
        module
      · rw [if_neg (not_lt.mpr hσ_geL)]
        have hwin_r := hSCR_win V hn3 (r : ℤ) (σ - β)
          (by push_cast; linarith) (by push_cast; linarith)
        simpa using hwin_r
    · have hfl : Int.floor ((σ + 1 / 2) / N) = 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        refine ⟨(le_div_iff₀ hN_pos).mpr (by linarith),
                (div_lt_iff₀ hN_pos).mpr (by dsimp [N] at hhi ⊢; linarith)⟩
      rw [hfl]
      simp only [Int.cast_one, one_mul]
      have hs0_lt : σ - N < L / 2 := by dsimp [L, N]; linarith
      rw [if_pos hs0_lt]
      have hr_gt_real : (n : ℝ) - 2 < (r : ℝ) := by dsimp [N] at hσ_geN; linarith
      have hr_eq_pred : r = n - 1 := by
        by_contra hne
        have hr_le2 : r + 2 ≤ n := by omega
        have hr_le2_real : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hr_le2
        linarith
      have hr_cast : (r : ℝ) = (n : ℝ) - 1 := by
        rw [hr_eq_pred, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hr_cast, show (n : ℝ) - 1 + 1 = (n : ℝ) by ring, hVn, hVn_m1,
          hArc_neg _ _ _ (σ - N) (by dsimp [N] at hhi ⊢; linarith),
          hArc_pos _ _ _ (σ - β - ((n : ℝ) - 1)) (by dsimp [N] at hσ_geN; linarith)]
      have hexp : σ - β - ((n : ℝ) - 1) = σ - N + 1 := by dsimp [N]; ring
      rw [hexp]
      module
  have hEdge0 : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ∀ s ∈ Set.Icc (ε₀ * (1 + β)) ((1 + β) * (1 - ε₀)),
        subdivS β s = plCurve V (s / (1 + β)) := by
    rintro β hβ s ⟨hs_lo, hs_hi⟩
    rcases hβ with ⟨hβ0, hβ1⟩
    let L : ℝ := 1 + β
    have hL_pos : 0 < L := by dsimp [L]; linarith
    have hs_ge_eps : ε₀ ≤ s := by nlinarith
    have hs_le_L : s ≤ L - ε₀ := by dsimp [L] at hs_hi ⊢; nlinarith
    have hwin := hWinA β ⟨hβ0, hβ1⟩ 0 s (by simp; linarith) (by simpa [L] using hs_le_L)
    simp only [Int.cast_zero, zero_mul, sub_zero] at hwin
    rw [hwin, hArc_pos _ _ _ s hs_ge_eps]
    have hdiv0 : 0 ≤ s / L := div_nonneg (by linarith) hL_pos.le
    have hdiv1 : s / L ≤ 1 := (div_le_one hL_pos).mpr (by dsimp [L] at hs_hi ⊢; nlinarith)
    have hpl := hpl_int_seg V hn3 0 (s / L) hdiv0 hdiv1
    simp only [Int.cast_zero, zero_add] at hpl
    rw [hV0, hV1] at hpl
    dsimp [L] at hpl ⊢
    rw [hpl, smul_smul, div_eq_mul_inv]
    module
  have hEdgeJ : ∀ β ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin n, 1 ≤ j.val →
      ∀ s ∈ Set.Icc (β + (j.val : ℝ) + ε₀) (β + (j.val : ℝ) + 1 - ε₀),
        subdivS β s = plCurve V (s - β) := by
    rintro β ⟨hβ0, hβ1⟩ j hj1 s ⟨hs_lo, hs_hi⟩
    let α : ℝ := s - β - (j.val : ℝ)
    have hα0 : 0 ≤ α := by dsimp [α]; linarith
    have hα1 : α ≤ 1 := by dsimp [α]; linarith
    have hα_eps : ε₀ ≤ α := by dsimp [α]; linarith
    have hpl := hpl_int_seg V hn3 (j.val : ℤ) α hα0 hα1
    have harg : ((j.val : ℤ) : ℝ) + α = s - β := by dsimp [α]; push_cast; ring
    rw [harg] at hpl
    push_cast at hpl
    rcases eq_or_lt_of_le hj1 with hj_eq1 | hj_gt1
    · have hj_val : j.val = 1 := hj_eq1.symm
      have hwin := hWinC β ⟨hβ0, hβ1⟩ 0 s
        (by simp [hj_val] at hs_lo ⊢; linarith)
        (by simp [hj_val] at hs_hi ⊢; linarith)
      simp only [Int.cast_zero, zero_mul, sub_zero] at hwin
      have hsubL : s - (1 + β) = α := by dsimp [α]; rw [hj_val]; push_cast; ring
      rw [hwin, hsubL, hArc_pos _ _ _ α hα_eps, hpl]
      rw [hj_val]
      norm_num only [Nat.cast_one]
      rw [hV1]
      module
    · have hj2 : 2 ≤ j.val := by omega
      have hwin := hWinR β ⟨hβ0, hβ1⟩ 0 s j.val hj2 j.isLt
        (by simp; linarith) (by simp; linarith)
      simp only [Int.cast_zero, zero_mul, sub_zero] at hwin
      rw [hwin, show s - β - (j.val : ℝ) = α from rfl, hArc_pos _ _ _ α hα_eps, hpl]
      module
  have hEnd0 : ∀ θ : ℝ, Γ_sub 0 θ = smoothCornerRound (A :: C :: R) ε₀ θ := by
    intro θ
    dsimp only [Γ_sub]
    rw [hSymm_zero, add_zero]
    let s : ℝ := (n : ℝ) * θ / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    have hbase : smoothCornerRound V ε₀ θ =
        cornerArc (plCurve V (k : ℝ))
          (plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1))
          (plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ))
          (s - (k : ℝ)) := hSCR_base V hn3 θ
    change subdivS 0 s = smoothCornerRound V ε₀ θ
    rw [hbase]
    let nz : ℤ := (n : ℤ)
    have hnz_pos : 0 < nz := by dsimp [nz]; omega
    let m : ℤ := k / nz
    let r : ℕ := (k % nz).toNat
    have hr0 : 0 ≤ k % nz := Int.emod_nonneg k hnz_pos.ne'
    have hr_lt_z : k % nz < nz := Int.emod_lt_of_pos k hnz_pos
    have hr_cast : (r : ℤ) = k % nz := Int.toNat_of_nonneg hr0
    have hr_lt : r < n := by
      have : (r : ℤ) < (n : ℤ) := by rw [hr_cast]; exact hr_lt_z
      exact_mod_cast this
    have hk_eq : k = (r : ℤ) + m * nz := by
      have hdiv := Int.emod_add_mul_ediv k nz
      dsimp [m] at hdiv ⊢
      rw [hr_cast]
      linarith
    have hk_real : (k : ℝ) = (r : ℝ) + (m : ℝ) * (n : ℝ) := by
      have h := congr_arg (fun z : ℤ => (z : ℝ)) hk_eq
      simpa [nz] using h
    have hu_lo : -1 / 2 ≤ s - (k : ℝ) := by
      have h : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
      linarith
    have hu_hi : s - (k : ℝ) < 1 / 2 := by
      have h : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
      linarith
    have hp0 : plCurve V (k : ℝ) = plCurve V (r : ℝ) := by
      rw [hk_real]; exact hpl_per V hn3 (r : ℝ) m
    have hp_m1 : plCurve V ((k : ℝ) - 1) = plCurve V ((r : ℝ) - 1) := by
      rw [show (k : ℝ) - 1 = ((r : ℝ) - 1) + (m : ℝ) * (n : ℝ) by linarith [hk_real]]
      exact hpl_per V hn3 ((r : ℝ) - 1) m
    have hp_p1 : plCurve V ((k : ℝ) + 1) = plCurve V ((r : ℝ) + 1) := by
      rw [show (k : ℝ) + 1 = ((r : ℝ) + 1) + (m : ℝ) * (n : ℝ) by linarith [hk_real]]
      exact hpl_per V hn3 ((r : ℝ) + 1) m
    rw [hp0, hp_m1, hp_p1]
    rcases r with _ | _ | r_tail
    · have hσ : s - (m : ℝ) * ((n : ℝ) + 0) = s - (k : ℝ) := by
        simp [hk_real]
      have hwin := hWinA 0 ⟨le_rfl, zero_le_one⟩ m s
        (by rw [hσ]; linarith) (by rw [hσ]; linarith)
      rw [hwin, hσ]
      norm_num only [Nat.cast_zero, zero_sub, zero_add, add_zero, inv_one, one_smul]
      rw [hV0, hV1]
    · have hσ : s - (m : ℝ) * ((n : ℝ) + 0) = (s - (k : ℝ)) + 1 := by
        norm_num only [Nat.cast_one] at hk_real
        linarith
      have hwin := hWinC 0 ⟨le_rfl, zero_le_one⟩ m s
        (by rw [hσ]; linarith) (by rw [hσ]; linarith)
      rw [hwin, hσ]
      norm_num only [Nat.cast_one, sub_self, add_zero, inv_one, one_smul]
      rw [add_sub_cancel_right, hV0, hV1]
    · have hr2 : 2 ≤ r_tail + 2 := by omega
      have hσ : s - (m : ℝ) * ((n : ℝ) + 0) - 0 =
          (s - (k : ℝ)) + ((r_tail + 2 : ℕ) : ℝ) := by
        linarith [hk_real]
      have hwin := hWinR 0 ⟨le_rfl, zero_le_one⟩ m s (r_tail + 2) hr2 hr_lt
        (by rw [hσ]; linarith) (by rw [hσ]; linarith)
      rw [hwin]
      have hexp : s - (m : ℝ) * ((n : ℝ) + 0) - 0 - ((r_tail + 2 : ℕ) : ℝ) =
          s - (k : ℝ) := by linarith [hk_real]
      rw [hexp]
  have hEnd1 : ∀ θ : ℝ,
      Γ_sub 1 θ = smoothCornerRound (A :: ((1 / 2 : ℝ) • (A + C)) :: C :: R) ε₀ θ := by
    intro θ
    let M_pt : R3 := (1 / 2 : ℝ) • (A + C)
    let V_mid : List R3 := A :: M_pt :: C :: R
    have hn_def : n = R.length + 2 := rfl
    have hV_mid_len : V_mid.length = n + 1 := rfl
    have hV_mid3 : 3 ≤ V_mid.length := by rw [hV_mid_len]; omega
    have hV_mid_shift : ∀ (idx : ℕ) (hidx : idx < (C :: R).length),
        V_mid[idx + 2]'(by simp [V_mid] at *; omega) =
          V[idx + 1]'(by simp [V] at *; omega) := fun _ _ => rfl
    dsimp only [Γ_sub]
    rw [hSymm_one]
    let s : ℝ := ((n : ℝ) + 1) * θ / (2 * Real.pi)
    let k : ℤ := Int.floor (s + 1 / 2)
    have hlen_cast : (V_mid.length : ℝ) = (n : ℝ) + 1 := by
      rw [hV_mid_len]; push_cast; ring
    have hbase_raw := hSCR_base V_mid hV_mid3 θ
    dsimp only at hbase_raw
    rw [hlen_cast] at hbase_raw
    have hbase : smoothCornerRound V_mid ε₀ θ =
        cornerArc (plCurve V_mid (k : ℝ))
          (plCurve V_mid (k : ℝ) - plCurve V_mid ((k : ℝ) - 1))
          (plCurve V_mid ((k : ℝ) + 1) - plCurve V_mid (k : ℝ))
          (s - (k : ℝ)) := hbase_raw
    change subdivS 1 s = smoothCornerRound V_mid ε₀ θ
    rw [hbase]
    let Mz : ℤ := ((n + 1 : ℕ) : ℤ)
    have hMz_pos : 0 < Mz := by dsimp [Mz]; omega
    let m : ℤ := k / Mz
    let r' : ℕ := (k % Mz).toNat
    have hr0 : 0 ≤ k % Mz := Int.emod_nonneg k hMz_pos.ne'
    have hr_lt_z : k % Mz < Mz := Int.emod_lt_of_pos k hMz_pos
    have hr_cast : (r' : ℤ) = k % Mz := Int.toNat_of_nonneg hr0
    have hr'_lt : r' < n + 1 := by
      have : (r' : ℤ) < ((n + 1 : ℕ) : ℤ) := by rw [hr_cast]; exact hr_lt_z
      exact_mod_cast this
    have hk_eq : k = (r' : ℤ) + m * Mz := by
      have hdiv := Int.emod_add_mul_ediv k Mz
      dsimp [m] at hdiv ⊢
      rw [hr_cast]
      linarith
    have hk_real : (k : ℝ) = (r' : ℝ) + (m : ℝ) * ((n : ℝ) + 1) := by
      have h := congr_arg (fun z : ℤ => (z : ℝ)) hk_eq
      push_cast [Mz] at h
      exact h
    have hu_lo : -1 / 2 ≤ s - (k : ℝ) := by
      have h : (k : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
      linarith
    have hu_hi : s - (k : ℝ) < 1 / 2 := by
      have h : s + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
      linarith
    have hp0 : plCurve V_mid (k : ℝ) = plCurve V_mid (r' : ℝ) := by
      rw [hk_real, ← hlen_cast]; exact hpl_per V_mid hV_mid3 (r' : ℝ) m
    have hp_m1 : plCurve V_mid ((k : ℝ) - 1) = plCurve V_mid ((r' : ℝ) - 1) := by
      rw [show (k : ℝ) - 1 = ((r' : ℝ) - 1) + (m : ℝ) * (V_mid.length : ℝ) by
            rw [hlen_cast]; linarith [hk_real]]
      exact hpl_per V_mid hV_mid3 ((r' : ℝ) - 1) m
    have hp_p1 : plCurve V_mid ((k : ℝ) + 1) = plCurve V_mid ((r' : ℝ) + 1) := by
      rw [show (k : ℝ) + 1 = ((r' : ℝ) + 1) + (m : ℝ) * (V_mid.length : ℝ) by
            rw [hlen_cast]; linarith [hk_real]]
      exact hpl_per V_mid hV_mid3 ((r' : ℝ) + 1) m
    rw [hp0, hp_m1, hp_p1]
    have hVm0 : plCurve V_mid (0 : ℝ) = A := by
      have h : plCurve V_mid (0 : ℝ) = V_mid[0]'(by simp [V_mid]) := by
        simpa using hpl_nat V_mid hV_mid3 0 (by simp [V_mid])
      exact h
    have hVm1 : plCurve V_mid (1 : ℝ) = M_pt := by
      have h : plCurve V_mid (1 : ℝ) = V_mid[1]'(by simp [V_mid]) := by
        simpa using hpl_nat V_mid hV_mid3 1 (by simp [V_mid])
      exact h
    have hVm2 : plCurve V_mid (2 : ℝ) = C := by
      have h : plCurve V_mid (2 : ℝ) = V_mid[2]'(by simp [V_mid]) := by
        simpa using hpl_nat V_mid hV_mid3 2 (by simp [V_mid])
      exact h
    have hVm_m1 : plCurve V_mid (-1 : ℝ) = plCurve V (-1 : ℝ) := by
      have h1 : plCurve V_mid (-1 : ℝ) = plCurve V_mid (n : ℝ) := by
        rw [show (n : ℝ) = (-1 : ℝ) + ((1 : ℤ) : ℝ) * (V_mid.length : ℝ) by
              rw [hlen_cast]; push_cast; ring]
        exact (hpl_per V_mid hV_mid3 (-1) 1).symm
      rw [h1, hpl_nat V_mid hV_mid3 n (by omega), ← hVn_m1]
      have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [← hn_sub, hpl_nat V hn3 (n - 1) (by omega)]
      have hidx : R.length < (C :: R).length := by simp
      have hsh := hV_mid_shift R.length hidx
      have hn_eq : R.length + 2 = n := rfl
      have hn1_eq : R.length + 1 = n - 1 := by omega
      simpa [hn_eq, hn1_eq] using hsh
    rcases r' with _ | _ | _ | r_tail
    · have hσ : s - (m : ℝ) * ((n : ℝ) + 1) = s - (k : ℝ) := by
        norm_num only [Nat.cast_zero] at hk_real
        linarith
      have hwin := hWinA 1 ⟨zero_le_one, le_rfl⟩ m s
        (by rw [hσ]; linarith) (by rw [hσ]; linarith)
      rw [hwin, hσ]
      norm_num only [Nat.cast_zero, zero_sub, zero_add]
      rw [hVm0, hVm1, hVm_m1]
      dsimp only [cornerArc, M_pt]
      have hMA : (1 / 2 : ℝ) • (A + C) - A = (1 / 2 : ℝ) • (C - A) := by
        module
      rw [hMA]
    · have hσ : s - (m : ℝ) * ((n : ℝ) + 1) = (s - (k : ℝ)) + 1 := by
        norm_num only [Nat.cast_one] at hk_real
        linarith
      have hwin := hWinA 1 ⟨zero_le_one, le_rfl⟩ m s
        (by rw [hσ]; linarith) (by rw [hσ]; linarith)
      rw [hwin, hσ, hArc_pos _ _ _ ((s - (k : ℝ)) + 1) (by linarith)]
      norm_num only [Nat.cast_one, sub_self]
      rw [hVm0, hVm1, hVm2]
      dsimp only [cornerArc, M_pt]
      have hdiff0 : C - (1 / 2 : ℝ) • (A + C) - ((1 / 2 : ℝ) • (A + C) - A) = 0 := by
        module
      rw [hdiff0, smul_zero, add_zero, smul_smul]
      norm_num
      module
    · have hσ : s - (m : ℝ) * ((n : ℝ) + 1) = (s - (k : ℝ)) + 2 := by
        norm_num only [Nat.cast_ofNat] at hk_real
        linarith
      have hwin := hWinC 1 ⟨zero_le_one, le_rfl⟩ m s
        (by rw [hσ]; linarith) (by rw [hσ]; linarith)
      rw [hwin, hσ]
      norm_num only [Nat.cast_ofNat]
      rw [show (s - (k : ℝ)) + 2 - 2 = s - (k : ℝ) by ring, hVm1, hVm2]
      have hVm3 : plCurve V_mid (3 : ℝ) = plCurve V (2 : ℝ) := by
        have h3_lt : 3 < V_mid.length := by rw [hV_mid_len]; omega
        have h2_lt : 2 < V.length := by change 2 < n; omega
        have h1 : plCurve V_mid (3 : ℝ) = V_mid[3]'h3_lt := by
          simpa using hpl_nat V_mid hV_mid3 3 h3_lt
        have h2 : plCurve V (2 : ℝ) = V[2]'h2_lt := by
          simpa using hpl_nat V hn3 2 h2_lt
        rw [h1, h2]
        exact hV_mid_shift 1 (by simp; omega)
      rw [hVm3]
      dsimp only [cornerArc, M_pt]
      have hCM : C - (1 / 2 : ℝ) • (A + C) = (1 / 2 : ℝ) • (C - A) := by
        module
      rw [hCM]
    · let r_v : ℕ := r_tail + 2
      have hrv2 : 2 ≤ r_v := by dsimp [r_v]; omega
      have hrv_lt : r_v < n := by dsimp [r_v]; omega
      have hr'_eq : r_tail + 3 = r_v + 1 := rfl
      have hσ : s - (m : ℝ) * ((n : ℝ) + 1) - 1 = (s - (k : ℝ)) + (r_v : ℝ) := by
        have hrc : ((r_tail + 3 : ℕ) : ℝ) = (r_v : ℝ) + 1 := by dsimp [r_v]; push_cast; ring
        linarith [hk_real, hrc]
      have hwin := hWinR 1 ⟨zero_le_one, le_rfl⟩ m s r_v hrv2 hrv_lt
        (by rw [hσ]; linarith) (by rw [hσ]; linarith)
      rw [hwin, show s - (m : ℝ) * ((n : ℝ) + 1) - 1 - (r_v : ℝ) = s - (k : ℝ) by linarith [hσ]]
      have hp_curr : plCurve V_mid ((r_tail + 3 : ℕ) : ℝ) = plCurve V (r_v : ℝ) := by
        rw [hr'_eq, hpl_nat V_mid hV_mid3 (r_v + 1) (by omega), hpl_nat V hn3 r_v hrv_lt]
        exact hV_mid_shift (r_tail + 1) (by simp; omega)
      have hp_prev : plCurve V_mid (((r_tail + 3 : ℕ) : ℝ) - 1) = plCurve V ((r_v : ℝ) - 1) := by
        have hc1 : ((r_tail + 3 : ℕ) : ℝ) - 1 = (r_v : ℝ) := by dsimp [r_v]; push_cast; ring
        have hc2 : (r_v : ℝ) - 1 = ((r_tail + 1 : ℕ) : ℝ) := by dsimp [r_v]; push_cast; ring
        rw [hc1, hc2, hpl_nat V_mid hV_mid3 r_v (by omega),
            hpl_nat V hn3 (r_tail + 1) (by change r_tail + 1 < n; omega)]
        exact hV_mid_shift r_tail (by simp; omega)
      have hp_next : plCurve V_mid (((r_tail + 3 : ℕ) : ℝ) + 1) = plCurve V ((r_v : ℝ) + 1) := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hrv_lt) with hlt_n | heq_n
        · have hc1 : ((r_tail + 3 : ℕ) : ℝ) + 1 = ((r_v + 2 : ℕ) : ℝ) := by
            dsimp [r_v]; push_cast; ring
          have hc2 : (r_v : ℝ) + 1 = ((r_v + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hc1, hc2, hpl_nat V_mid hV_mid3 (r_v + 2) (by omega),
              hpl_nat V hn3 (r_v + 1) hlt_n]
          exact hV_mid_shift (r_tail + 2) (by
            have : r_tail + 3 < R.length + 2 := hlt_n
            simp; omega)
        · have hc1 : ((r_tail + 3 : ℕ) : ℝ) + 1 =
              (0 : ℝ) + ((1 : ℤ) : ℝ) * (V_mid.length : ℝ) := by
            rw [hlen_cast]
            have : (r_v : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq_n
            dsimp [r_v] at this
            push_cast at this ⊢
            linarith
          have hc2 : (r_v : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq_n
          rw [hc1, hpl_per V_mid hV_mid3 0 1, hVm0, hc2, hVn]
      rw [hp_curr, hp_prev, hp_next]
  
  have hBisect : ∀ k : ℤ, ∃ b : R3,
      0 < inner ℝ b (plCurve V (k : ℝ) - plCurve V ((k : ℝ) - 1)) ∧
      0 < inner ℝ b (plCurve V ((k : ℝ) + 1) - plCurve V (k : ℝ)) := by
    intro k
    let nz : ℤ := (n : ℤ)
    have hnz_pos : 0 < nz := by dsimp [nz]; omega
    let q : ℤ := k / nz
    let r : ℕ := (k % nz).toNat
    have hr0 : 0 ≤ k % nz := Int.emod_nonneg k hnz_pos.ne'
    have hr_lt_z : k % nz < nz := Int.emod_lt_of_pos k hnz_pos
    have hr_cast : (r : ℤ) = k % nz := Int.toNat_of_nonneg hr0
    have hr_lt : r < n := by
      have : (r : ℤ) < (n : ℤ) := by rw [hr_cast]; exact hr_lt_z
      exact_mod_cast this
    have hk_eq : k = (r : ℤ) + q * nz := by
      have hdiv := Int.emod_add_mul_ediv k nz
      dsimp [q] at hdiv ⊢
      rw [hr_cast]
      linarith
    have hk_real : (k : ℝ) = (r : ℝ) + (q : ℝ) * (n : ℝ) := by
      have h := congr_arg (fun z : ℤ => (z : ℝ)) hk_eq
      simpa [nz] using h
    have hp0 : plCurve V (k : ℝ) = plCurve V (r : ℝ) := by
      rw [hk_real]; exact hpl_per V hn3 (r : ℝ) q
    have hp_m1 : plCurve V ((k : ℝ) - 1) = plCurve V ((r : ℝ) - 1) := by
      rw [show (k : ℝ) - 1 = ((r : ℝ) - 1) + (q : ℝ) * (n : ℝ) by linarith [hk_real]]
      exact hpl_per V hn3 ((r : ℝ) - 1) q
    have hp_p1 : plCurve V ((k : ℝ) + 1) = plCurve V ((r : ℝ) + 1) := by
      rw [show (k : ℝ) + 1 = ((r : ℝ) + 1) + (q : ℝ) * (n : ℝ) by linarith [hk_real]]
      exact hpl_per V hn3 ((r : ℝ) + 1) q
    rw [hp0, hp_m1, hp_p1]
    let p : ℕ := if r = 0 then n - 1 else r - 1
    have hp_lt : p < n := by dsimp [p]; split_ifs <;> omega
    have hp_ne_r : p ≠ r := by dsimp [p]; split_ifs <;> omega
    have hp_val : plCurve V (p : ℝ) = plCurve V ((r : ℝ) - 1) := by
      dsimp [p]
      split_ifs with hr_z
      · rw [hr_z, Nat.cast_zero, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hVn_m1]
        norm_num
      · rw [Nat.cast_sub (Nat.pos_of_ne_zero hr_z), Nat.cast_one]
    have hp_succ : plCurve V ((p : ℝ) + 1) = plCurve V (r : ℝ) := by
      dsimp [p]
      split_ifs with hr_z
      · rw [hr_z, Nat.cast_zero, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
            sub_add_cancel, hVn, hV0]
      · rw [Nat.cast_sub (Nat.pos_of_ne_zero hr_z), Nat.cast_one, sub_add_cancel]
    rw [← hp_val]
    let d_in : R3 := plCurve V (r : ℝ) - plCurve V (p : ℝ)
    let d_out : R3 := plCurve V ((r : ℝ) + 1) - plCurve V (r : ℝ)
    have hd_in_ne : d_in ≠ 0 := by
      intro hz
      have heq_pr : plCurve V (r : ℝ) = plCurve V (p : ℝ) := sub_eq_zero.mp hz
      have hmid := hpl_int_seg V hn3 (p : ℤ) (1 / 2) (by norm_num) (by norm_num)
      push_cast at hmid
      rw [hp_succ, heq_pr] at hmid
      have hmid_eq : plCurve V ((p : ℝ) + 1 / 2) = plCurve V (p : ℝ) := by
        rw [hmid]; module
      have hp_real_lt : (p : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hp_lt)
      have hinj := hSimple.2 ((p : ℝ) + 1 / 2) ⟨by positivity, by linarith⟩
        (p : ℝ) ⟨by positivity, by linarith⟩ hmid_eq
      linarith
    have hd_out_ne : d_out ≠ 0 := by
      intro hz
      have heq_rr : plCurve V ((r : ℝ) + 1) = plCurve V (r : ℝ) := sub_eq_zero.mp hz
      have hmid := hpl_int_seg V hn3 (r : ℤ) (1 / 2) (by norm_num) (by norm_num)
      push_cast at hmid
      rw [heq_rr] at hmid
      have hmid_eq : plCurve V ((r : ℝ) + 1 / 2) = plCurve V (r : ℝ) := by
        rw [hmid]; module
      have hr_real_lt : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hr_lt)
      have hinj := hSimple.2 ((r : ℝ) + 1 / 2) ⟨by positivity, by linarith⟩
        (r : ℝ) ⟨by positivity, by linarith⟩ hmid_eq
      linarith
    let n_in : ℝ := ‖d_in‖
    let n_out : ℝ := ‖d_out‖
    have hn_in_pos : 0 < n_in := norm_pos_iff.mpr hd_in_ne
    have hn_out_pos : 0 < n_out := norm_pos_iff.mpr hd_out_ne
    let u_in : R3 := n_in⁻¹ • d_in
    let u_out : R3 := n_out⁻¹ • d_out
    have hu_in_norm : ‖u_in‖ = 1 := by
      dsimp [u_in, n_in]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_in_pos.le),
          inv_mul_cancel₀ hn_in_pos.ne']
    have hu_out_norm : ‖u_out‖ = 1 := by
      dsimp [u_out, n_out]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_out_pos.le),
          inv_mul_cancel₀ hn_out_pos.ne']
    let b : R3 := u_in + u_out
    have hb_ne : b ≠ 0 := by
      intro hb0
      have hu_neg : u_out = -u_in := eq_neg_of_add_eq_zero_right hb0
      let c : ℝ := n_out * n_in⁻¹
      have hc_pos : 0 < c := mul_pos hn_out_pos (inv_pos.mpr hn_in_pos)
      have hd_rel : d_out = (-c) • d_in := by
        calc d_out = n_out • (n_out⁻¹ • d_out) := by
              rw [smul_smul, mul_inv_cancel₀ hn_out_pos.ne', one_smul]
          _ = n_out • (-u_in) := by rw [← hu_neg]
          _ = (-c) • d_in := by dsimp [c, u_in]; rw [smul_neg, smul_smul, neg_smul]
      let δ : ℝ := min (1 / 2 : ℝ) ((2 * c)⁻¹)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (inv_pos.mpr (by linarith))
      have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
      have hcδ_pos : 0 < c * δ := mul_pos hc_pos hδ_pos
      have hcδ_le : c * δ ≤ 1 / 2 := by
        calc c * δ ≤ c * (2 * c)⁻¹ :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hc_pos.le
          _ = 1 / 2 := by field_simp [hc_pos.ne']
      let s₁ : ℝ := (p : ℝ) + (1 - c * δ)
      let s₂ : ℝ := (r : ℝ) + δ
      have hp_le_n : (p : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hp_lt)
      have hr_le_n : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hr_lt)
      have hp0_r : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hr0_r : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hs₁_mem : s₁ ∈ Set.Ico (0 : ℝ) (n : ℝ) := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
      have hs₂_mem : s₂ ∈ Set.Ico (0 : ℝ) (n : ℝ) := ⟨by dsimp [s₂]; linarith, by dsimp [s₂]; linarith⟩
      have hpl₁ : plCurve V s₁ = plCurve V (r : ℝ) - (c * δ) • d_in := by
        have h := hpl_int_seg V hn3 (p : ℤ) (1 - c * δ) (by linarith) (by linarith)
        push_cast at h
        rw [hp_succ] at h
        dsimp [s₁, d_in]
        rw [h]
        module
      have hpl₂ : plCurve V s₂ = plCurve V (r : ℝ) - (c * δ) • d_in := by
        have h := hpl_int_seg V hn3 (r : ℤ) δ hδ_pos.le (by linarith)
        push_cast at h
        dsimp [s₂]
        rw [h]
        have hlin : (1 - δ) • plCurve V (r : ℝ) + δ • plCurve V ((r : ℝ) + 1) =
            plCurve V (r : ℝ) + δ • d_out := by dsimp [d_out]; module
        rw [hlin, hd_rel, smul_smul]
        module
      have hs_eq : s₁ = s₂ := hSimple.2 s₁ hs₁_mem s₂ hs₂_mem (hpl₁.trans hpl₂.symm)
      rcases lt_or_gt_of_ne hp_ne_r with hpr | hrp
      · have hpr1 : (p : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hpr)
        dsimp [s₁, s₂] at hs_eq
        linarith
      · have hrp1 : (r : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hrp)
        dsimp [s₁, s₂] at hs_eq
        linarith
    have hb_sq_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb_ne)
    have hnorm_add := norm_add_sq_real u_in u_out
    rw [hu_in_norm, hu_out_norm] at hnorm_add
    have h1_plus_pos : 0 < 1 + inner ℝ u_in u_out := by
      dsimp [b] at hb_sq_pos
      linarith
    have hin_u : inner ℝ b u_in = 1 + inner ℝ u_in u_out := by
      dsimp [b]
      rw [inner_add_left, real_inner_self_eq_norm_sq, hu_in_norm, real_inner_comm u_in u_out]
      ring
    have hout_u : inner ℝ b u_out = 1 + inner ℝ u_in u_out := by
      dsimp [b]
      rw [inner_add_left, real_inner_self_eq_norm_sq, hu_out_norm]
      ring
    refine ⟨b, ?_, ?_⟩
    · change 0 < inner ℝ b d_in
      have hd_eq : d_in = n_in • u_in := by
        dsimp [u_in]; rw [smul_smul, mul_inv_cancel₀ hn_in_pos.ne', one_smul]
      rw [hd_eq, real_inner_smul_right, hin_u]
      exact mul_pos hn_in_pos h1_plus_pos
    · change 0 < inner ℝ b d_out
      have hd_eq : d_out = n_out • u_out := by
        dsimp [u_out]; rw [smul_smul, mul_inv_cancel₀ hn_out_pos.ne', one_smul]
      rw [hd_eq, real_inner_smul_right, hout_u]
      exact mul_pos hn_out_pos h1_plus_pos
  have hBary3 : ∀ (S : Set R3) (v₀ δ_in δ_out : R3) (u g : ℝ),
      Convex ℝ S →
      v₀ - ε₀ • δ_in ∈ S → v₀ ∈ S → v₀ + ε₀ • δ_out ∈ S →
      |u| ≤ g → g ≤ ε₀ →
      v₀ + (u / 2) • (δ_in + δ_out) + (g / 2) • (δ_out - δ_in) ∈ S := by
    intro S v₀ δ_in δ_out u g hConv hz0 hz1 hz2 hu_abs hg_le
    rcases abs_le.mp hu_abs with ⟨hu_lo, hu_hi⟩
    let w : Fin 3 → ℝ := ![(g - u) / (2 * ε₀), 1 - g / ε₀, (g + u) / (2 * ε₀)]
    let z : Fin 3 → R3 := ![v₀ - ε₀ • δ_in, v₀, v₀ + ε₀ • δ_out]
    have hw_nonneg : ∀ i : Fin 3, 0 ≤ w i := by
      intro i
      fin_cases i
      · exact div_nonneg (by linarith) (by positivity)
      · exact sub_nonneg.mpr ((div_le_one hEpsPos).mpr hg_le)
      · exact div_nonneg (by linarith) (by positivity)
    have hw_sum_sc : (g - u) / (2 * ε₀) + (1 - g / ε₀) + (g + u) / (2 * ε₀) = 1 := by
      field_simp [hEpsPos.ne']; ring
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      rw [Fin.sum_univ_three]
      exact hw_sum_sc
    have hz_mem : ∀ i : Fin 3, z i ∈ S := by
      intro i
      fin_cases i
      · exact hz0
      · exact hz1
      · exact hz2
    have hmem := hConv.sum_mem (fun i _ => hw_nonneg i) hw_sum (fun i _ => hz_mem i)
    have hw0_eps : ((g - u) / (2 * ε₀)) * ε₀ = (g - u) / 2 := by
      field_simp [hEpsPos.ne']
    have hw2_eps : ((g + u) / (2 * ε₀)) * ε₀ = (g + u) / 2 := by
      field_simp [hEpsPos.ne']
    have hcomb : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • z i =
        v₀ + (u / 2) • (δ_in + δ_out) + (g / 2) • (δ_out - δ_in) := by
      calc ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • z i
        _ = ((g - u) / (2 * ε₀)) • (v₀ - ε₀ • δ_in) + (1 - g / ε₀) • v₀ +
              ((g + u) / (2 * ε₀)) • (v₀ + ε₀ • δ_out) := by
            rw [Fin.sum_univ_three]; rfl
        _ = (((g - u) / (2 * ε₀)) + (1 - g / ε₀) + ((g + u) / (2 * ε₀))) • v₀ -
              (((g - u) / (2 * ε₀)) * ε₀) • δ_in +
              (((g + u) / (2 * ε₀)) * ε₀) • δ_out := by
            module
        _ = v₀ + (u / 2) • (δ_in + δ_out) + (g / 2) • (δ_out - δ_in) := by
            rw [hw_sum_sc, hw0_eps, hw2_eps]
            module
    rwa [hcomb] at hmem
  have hTri_gens : ∀ r : Fin V.length,
      let v₀ := plCurve V (r.val : ℝ)
      let d_in := v₀ - plCurve V ((r.val : ℝ) - 1)
      let d_out := plCurve V ((r.val : ℝ) + 1) - v₀
      v₀ - ε₀ • d_in ∈ cornerTri V ε₀ r ∧
      v₀ ∈ cornerTri V ε₀ r ∧
      v₀ + ε₀ • d_out ∈ cornerTri V ε₀ r := by
    intro r v₀ d_in d_out
    have hv_eq : V[r.val]'r.isLt = v₀ := (hpl_nat V hn3 r.val r.isLt).symm
    have hminus : plCurve V ((r.val : ℝ) - ε₀) = v₀ - ε₀ • d_in := by
      have h := hpl_int_seg V hn3 ((r.val : ℤ) - 1) (1 - ε₀) (by linarith) (by linarith)
      have harg : (((r.val : ℤ) - 1 : ℤ) : ℝ) + (1 - ε₀) = (r.val : ℝ) - ε₀ := by
        push_cast; ring
      have hk1 : (((r.val : ℤ) - 1 : ℤ) : ℝ) + 1 = (r.val : ℝ) := by push_cast; ring
      rw [harg, hk1] at h
      push_cast at h
      rw [h]
      dsimp [v₀, d_in]
      module
    have hplus : plCurve V ((r.val : ℝ) + ε₀) = v₀ + ε₀ • d_out := by
      have h := hpl_int_seg V hn3 (r.val : ℤ) ε₀ hEpsPos.le (by linarith)
      push_cast at h
      rw [h]
      dsimp [v₀, d_out]
      module
    have hsub := subset_convexHull ℝ
      ({plCurve V ((r.val : ℝ) - ε₀), V[r.val]'r.isLt, plCurve V ((r.val : ℝ) + ε₀)} : Set R3)
    refine ⟨?_, ?_, ?_⟩
    · rw [← hminus]
      exact hsub (Set.mem_insert _ _)
    · rw [← hv_eq]
      exact hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [← hplus]
      exact hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hRay0 : ∀ τ ∈ Set.Icc (0 : ℝ) ε₀, A + τ • (C - A) ∈ cornerTri V ε₀ idx0 := by
    rintro τ ⟨hτ0, hτ1⟩
    rcases hTri_gens idx0 with ⟨_, hg1, hg2⟩
    dsimp only [idx0] at hg1 hg2
    norm_num only [Nat.cast_zero, zero_add] at hg1 hg2
    rw [hV0] at hg1
    rw [hV0, hV1] at hg2
    let lam : ℝ := τ / ε₀
    have hlam0 : 0 ≤ lam := div_nonneg hτ0 hEpsPos.le
    have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hEpsPos).mpr hτ1)
    have hmem := (convex_convexHull ℝ _) hg1 hg2 hlam1 hlam0 (by ring)
    have hmul : lam * ε₀ = τ := div_mul_cancel₀ τ hEpsPos.ne'
    have hcomb : (1 - lam) • A + lam • (A + ε₀ • (C - A)) = A + τ • (C - A) := by
      calc (1 - lam) • A + lam • (A + ε₀ • (C - A))
        _ = ((1 - lam) + lam) • A + (lam * ε₀) • (C - A) := by module
        _ = A + τ • (C - A) := by rw [sub_add_cancel, one_smul, hmul]
    rwa [hcomb] at hmem
  have hRay1 : ∀ τ ∈ Set.Icc (1 - ε₀) 1, A + τ • (C - A) ∈ cornerTri V ε₀ idx1 := by
    rintro τ ⟨hτ0, hτ1⟩
    rcases hTri_gens idx1 with ⟨hg0, hg1, _⟩
    dsimp only [idx1] at hg0 hg1
    norm_num only [Nat.cast_one, sub_self] at hg0 hg1
    rw [hV0, hV1] at hg0
    rw [hV1] at hg1
    let lam : ℝ := (1 - τ) / ε₀
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hEpsPos.le
    have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hEpsPos).mpr (by linarith))
    have hmem := (convex_convexHull ℝ _) hg1 hg0 hlam1 hlam0 (by ring)
    have hmul : lam * ε₀ = 1 - τ := div_mul_cancel₀ (1 - τ) hEpsPos.ne'
    have hcomb : (1 - lam) • C + lam • (C - ε₀ • (C - A)) = A + τ • (C - A) := by
      calc (1 - lam) • C + lam • (C - ε₀ • (C - A))
        _ = ((1 - lam) + lam) • C - (lam * ε₀) • (C - A) := by module
        _ = C - (1 - τ) • (C - A) := by rw [sub_add_cancel, one_smul, hmul]
        _ = A + τ • (C - A) := by module
    rwa [hcomb] at hmem
  have hTrunc : ∀ (j : Fin V.length) (τ : ℝ),
      (j.val : ℝ) + ε₀ ≤ τ → τ ≤ (j.val : ℝ) + 1 - ε₀ →
      plCurve V τ ∈ truncSeg V ε₀ j := by
    intro j τ hlo hhi
    unfold truncSeg
    rw [segment_eq_image]
    let lam : ℝ := (τ - ((j.val : ℝ) + ε₀)) / (1 - 2 * ε₀)
    have hden_pos : 0 < 1 - 2 * ε₀ := by linarith
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    refine ⟨lam, ⟨hlam0, hlam1⟩, ?_⟩
    have h1 := hpl_int_seg V hn3 (j.val : ℤ) ε₀ hEpsPos.le (by linarith)
    have h2 := hpl_int_seg V hn3 (j.val : ℤ) (1 - ε₀) (by linarith) (by linarith)
    have h3 := hpl_int_seg V hn3 (j.val : ℤ) (τ - (j.val : ℝ)) (by linarith) (by linarith)
    push_cast at h1 h2 h3
    rw [show (j.val : ℝ) + 1 - ε₀ = (j.val : ℝ) + (1 - ε₀) by ring]
    rw [show (j.val : ℝ) + (τ - (j.val : ℝ)) = τ by ring] at h3
    rw [h1, h2, h3]
    have hlam_mul : lam * (1 - 2 * ε₀) = τ - ((j.val : ℝ) + ε₀) :=
      div_mul_cancel₀ (τ - ((j.val : ℝ) + ε₀)) hden_pos.ne'
    have hsc : (1 - lam) * ε₀ + lam * (1 - ε₀) = τ - (j.val : ℝ) := by
      calc (1 - lam) * ε₀ + lam * (1 - ε₀)
        _ = ε₀ + lam * (1 - 2 * ε₀) := by ring
        _ = ε₀ + (τ - ((j.val : ℝ) + ε₀)) := by rw [hlam_mul]
        _ = τ - (j.val : ℝ) := by ring
    have hsc1 : (1 - lam) * (1 - ε₀) + lam * ε₀ = 1 - (τ - (j.val : ℝ)) := by
      linarith [hsc]
    dsimp only
    calc (1 - lam) • ((1 - ε₀) • plCurve V (j.val : ℝ) + ε₀ • plCurve V ((j.val : ℝ) + 1)) +
          lam • ((1 - (1 - ε₀)) • plCurve V (j.val : ℝ) + (1 - ε₀) • plCurve V ((j.val : ℝ) + 1))
      _ = ((1 - lam) * (1 - ε₀) + lam * ε₀) • plCurve V (j.val : ℝ) +
            ((1 - lam) * ε₀ + lam * (1 - ε₀)) • plCurve V ((j.val : ℝ) + 1) := by
          module
      _ = (1 - (τ - (j.val : ℝ))) • plCurve V (j.val : ℝ) +
            (τ - (j.val : ℝ)) • plCurve V ((j.val : ℝ) + 1) := by
          rw [hsc1, hsc]
  
  have hSlice : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Set.InjOn (Γ_sub t) (Set.Ico 0 (2 * Real.pi)) ∧
      ∀ θ : ℝ, Γ_sub t θ ∈ plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε₀ k := by
    intro t ht
    let β : ℝ := symmStep t
    have hβ : β ∈ Set.Icc (0 : ℝ) 1 := hSymm_bounds t
    rcases hβ with ⟨hβ0, hβ1⟩
    let L : ℝ := 1 + β
    let N : ℝ := (n : ℝ) + β
    let γ : ℝ → R3 := subdivS β
    have hL_pos : 0 < L := by dsimp [L]; linarith
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hL_ge1 : 1 ≤ L := by dsimp [L]; linarith
    have hL_le2 : L ≤ 2 := by dsimp [L]; linarith
    have hN_pos : 0 < N := by dsimp [N]; linarith
    have hN_ne : N ≠ 0 := hN_pos.ne'
    have hLinv_mem : L⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr hL_pos.le, inv_le_one_of_one_le₀ hL_ge1⟩
    let I_win : Fin V.length → Set ℝ := fun r =>
      if r.val = 0 then Set.Icc (-1 + ε₀) (L - ε₀)
      else if r.val = 1 then Set.Icc ε₀ (L + 1 - ε₀)
      else Set.Icc (β + (r.val : ℝ) - 1 + ε₀) (β + (r.val : ℝ) + 1 - ε₀)
    have hInj_win : ∀ r : Fin V.length, Set.InjOn γ (I_win r) := by
      intro r
      dsimp only [I_win]
      split_ifs with hr0 hr1
      · obtain ⟨b₀, hb₀_in, hb₀_out⟩ := hBisect 0
        norm_num only [Int.cast_zero, zero_sub, zero_add] at hb₀_in hb₀_out
        rw [hV0] at hb₀_in
        rw [hV0, hV1] at hb₀_out
        have hb₀_w : 0 < inner ℝ b₀ (L⁻¹ • (C - A)) := by
          rw [real_inner_smul_right]
          exact mul_pos (inv_pos.mpr hL_pos) hb₀_out
        have hinj0 := (hArc_reg A (A - plCurve V (-1 : ℝ)) (L⁻¹ • (C - A)) b₀ hb₀_in hb₀_w).2
        intro s₁ hs₁ s₂ hs₂ heq
        have hw1 := hWinA β ⟨hβ0, hβ1⟩ 0 s₁ (by simp; linarith [hs₁.1]) (by simp; linarith [hs₁.2])
        have hw2 := hWinA β ⟨hβ0, hβ1⟩ 0 s₂ (by simp; linarith [hs₂.1]) (by simp; linarith [hs₂.2])
        simp only [Int.cast_zero, zero_mul, sub_zero] at hw1 hw2
        exact hinj0 (hw1.symm.trans (heq.trans hw2))
      · obtain ⟨b₁, hb₁_in, hb₁_out⟩ := hBisect 1
        norm_num at hb₁_in hb₁_out
        rw [hV0, hV1] at hb₁_in
        rw [hV1] at hb₁_out
        have hb₁_w : 0 < inner ℝ b₁ (L⁻¹ • (C - A)) := by
          rw [real_inner_smul_right]
          exact mul_pos (inv_pos.mpr hL_pos) hb₁_in
        have hinj1 := (hArc_reg C (L⁻¹ • (C - A)) (plCurve V (2 : ℝ) - C) b₁ hb₁_w hb₁_out).2
        intro s₁ hs₁ s₂ hs₂ heq
        have hw1 := hWinC β ⟨hβ0, hβ1⟩ 0 s₁ (by simp; exact hs₁.1) (by simp; exact hs₁.2)
        have hw2 := hWinC β ⟨hβ0, hβ1⟩ 0 s₂ (by simp; exact hs₂.1) (by simp; exact hs₂.2)
        simp only [Int.cast_zero, zero_mul, sub_zero] at hw1 hw2
        have hlin := hinj1 (hw1.symm.trans (heq.trans hw2))
        linarith
      · have hr2 : 2 ≤ r.val := by omega
        obtain ⟨br, hbr_in, hbr_out⟩ := hBisect (r.val : ℤ)
        push_cast at hbr_in hbr_out
        have hinjr := (hArc_reg (plCurve V (r.val : ℝ))
          (plCurve V (r.val : ℝ) - plCurve V ((r.val : ℝ) - 1))
          (plCurve V ((r.val : ℝ) + 1) - plCurve V (r.val : ℝ)) br hbr_in hbr_out).2
        intro s₁ hs₁ s₂ hs₂ heq
        have hw1 := hWinR β ⟨hβ0, hβ1⟩ 0 s₁ r.val hr2 r.isLt
          (by simp; linarith [hs₁.1]) (by simp; linarith [hs₁.2])
        have hw2 := hWinR β ⟨hβ0, hβ1⟩ 0 s₂ r.val hr2 r.isLt
          (by simp; linarith [hs₂.1]) (by simp; linarith [hs₂.2])
        simp only [Int.cast_zero, zero_mul, sub_zero] at hw1 hw2
        have hlin := hinjr (hw1.symm.trans (heq.trans hw2))
        linarith
    have hTri0 : ∀ s ∈ Set.Icc (-ε₀) (ε₀ * L), γ s ∈ cornerTri V ε₀ idx0 := by
      rintro s ⟨hs_lo, hs_hi⟩
      have hw := hWinA β ⟨hβ0, hβ1⟩ 0 s
        (by simp; linarith) (by simp; nlinarith)
      simp only [Int.cast_zero, zero_mul, sub_zero] at hw
      change subdivS β s ∈ cornerTri V ε₀ idx0
      rw [hw]
      rcases le_or_gt s ε₀ with hs_le | hs_gt
      · rcases hTri_gens idx0 with ⟨hg0, hg1, _⟩
        dsimp only [idx0] at hg0 hg1
        norm_num only [Nat.cast_zero, zero_sub] at hg0 hg1
        rw [hV0] at hg0 hg1
        have hz2 : A + ε₀ • (L⁻¹ • (C - A)) ∈ cornerTri V ε₀ idx0 := by
          rw [smul_smul]
          exact hRay0 (ε₀ * L⁻¹) ⟨mul_nonneg hEpsPos.le hLinv_mem.1,
            mul_le_of_le_one_right hEpsPos.le hLinv_mem.2⟩
        exact hBary3 (cornerTri V ε₀ idx0) A (A - plCurve V (-1 : ℝ)) (L⁻¹ • (C - A))
          s (smoothAbs ε₀ s) (convex_convexHull ℝ _) hg0 hg1 hz2
          (hSA_ge_abs s) (hSA_le_eps s (abs_le.mpr ⟨hs_lo, hs_le⟩))
      · rw [hArc_pos _ _ _ s hs_gt.le, smul_smul, ← div_eq_mul_inv]
        exact hRay0 (s / L) ⟨div_nonneg (by linarith) hL_pos.le,
          (div_le_iff₀ hL_pos).mpr (by linarith)⟩
    have hTri1 : ∀ s ∈ Set.Icc (L * (1 - ε₀)) (L + ε₀), γ s ∈ cornerTri V ε₀ idx1 := by
      rintro s ⟨hs_lo, hs_hi⟩
      have hw := hWinC β ⟨hβ0, hβ1⟩ 0 s
        (by simp; nlinarith) (by simp; linarith)
      simp only [Int.cast_zero, zero_mul, sub_zero] at hw
      change subdivS β s ∈ cornerTri V ε₀ idx1
      rw [hw]
      rcases lt_or_ge s (L - ε₀) with hs_lt | hs_ge
      · rw [hArc_neg _ _ _ (s - L) (by linarith),
            smul_smul, sub_mul, mul_inv_cancel₀ hL_ne, ← div_eq_mul_inv]
        have hvec : C + (s / L - 1) • (C - A) = A + (s / L) • (C - A) := by module
        rw [hvec]
        exact hRay1 (s / L) ⟨(le_div_iff₀ hL_pos).mpr (by linarith),
          (div_le_one hL_pos).mpr (by linarith)⟩
      · rcases hTri_gens idx1 with ⟨_, hg1, hg2⟩
        dsimp only [idx1] at hg1 hg2
        norm_num at hg1 hg2
        rw [hV1] at hg1 hg2
        have hz0 : C - ε₀ • (L⁻¹ • (C - A)) ∈ cornerTri V ε₀ idx1 := by
          have hvec : C - ε₀ • (L⁻¹ • (C - A)) = A + (1 - ε₀ * L⁻¹) • (C - A) := by
            rw [smul_smul]; module
          rw [hvec]
          exact hRay1 (1 - ε₀ * L⁻¹)
            ⟨by nlinarith [hLinv_mem.2], by nlinarith [hLinv_mem.1]⟩
        exact hBary3 (cornerTri V ε₀ idx1) C (L⁻¹ • (C - A)) (plCurve V (2 : ℝ) - C)
          (s - L) (smoothAbs ε₀ (s - L)) (convex_convexHull ℝ _) hz0 hg1 hg2
          (hSA_ge_abs (s - L))
          (hSA_le_eps (s - L) (abs_le.mpr ⟨by linarith, by linarith⟩))
    have hTriR : ∀ r : Fin V.length, 2 ≤ r.val →
        ∀ s ∈ Set.Icc (β + (r.val : ℝ) - ε₀) (β + (r.val : ℝ) + ε₀),
          γ s ∈ cornerTri V ε₀ r := by
      intro r hr2 s ⟨hs_lo, hs_hi⟩
      have hw := hWinR β ⟨hβ0, hβ1⟩ 0 s r.val hr2 r.isLt
        (by simp; linarith) (by simp; linarith)
      simp only [Int.cast_zero, zero_mul, sub_zero] at hw
      change subdivS β s ∈ cornerTri V ε₀ r
      rw [hw]
      rcases hTri_gens r with ⟨hg0, hg1, hg2⟩
      exact hBary3 (cornerTri V ε₀ r) (plCurve V (r.val : ℝ))
        (plCurve V (r.val : ℝ) - plCurve V ((r.val : ℝ) - 1))
        (plCurve V ((r.val : ℝ) + 1) - plCurve V (r.val : ℝ))
        (s - β - (r.val : ℝ)) (smoothAbs ε₀ (s - β - (r.val : ℝ)))
        (convex_convexHull ℝ _) hg0 hg1 hg2
        (hSA_ge_abs _) (hSA_le_eps _ (abs_le.mpr ⟨by linarith, by linarith⟩))
    let TypeC : ℝ → Prop := fun s =>
      ∃ r : Fin V.length, ∃ m : ℤ, s + (m : ℝ) * N ∈ I_win r ∧ γ s ∈ cornerTri V ε₀ r
    let TypeE : ℝ → Prop := fun s =>
      ∃ j : Fin V.length, ∃ τ ∈ Set.Ico (0 : ℝ) (n : ℝ),
        ((j.val = 0 ∧ ε₀ * L < s ∧ s < L * (1 - ε₀) ∧ τ = s / L) ∨
         (1 ≤ j.val ∧ β + (j.val : ℝ) + ε₀ ≤ s ∧ s ≤ β + (j.val : ℝ) + 1 - ε₀ ∧ τ = s - β)) ∧
        γ s = plCurve V τ ∧ γ s ∈ truncSeg V ε₀ j
    have hClassify : ∀ s ∈ Set.Ico (0 : ℝ) N, TypeC s ∨ TypeE s := by
      rintro s ⟨hs0, hsN⟩
      rcases le_or_gt s (ε₀ * L) with hc1 | hg1
      · refine Or.inl ⟨idx0, 0, ?_, hTri0 s ⟨by linarith, hc1⟩⟩
        dsimp [I_win, idx0]
        simp only [Int.cast_zero, zero_mul, add_zero]
        exact ⟨by linarith, by nlinarith⟩
      · rcases lt_or_ge s (L * (1 - ε₀)) with hc2 | hg2
        · refine Or.inr ⟨idx0, s / L, ?_, Or.inl ⟨rfl, hg1, hc2, rfl⟩, ?_, ?_⟩
          · exact ⟨div_nonneg hs0 hL_pos.le,
              lt_of_lt_of_le ((div_lt_one hL_pos).mpr (by nlinarith)) (by linarith)⟩
          · have hγ_pl0 : γ s = plCurve V (s / L) := hEdge0 β ⟨hβ0, hβ1⟩ s ⟨hg1.le, hc2.le⟩
            exact hγ_pl0
          · have hγ_pl0 : γ s = plCurve V (s / L) := hEdge0 β ⟨hβ0, hβ1⟩ s ⟨hg1.le, hc2.le⟩
            rw [hγ_pl0]
            exact hTrunc idx0 (s / L)
              (by dsimp [idx0]; simp; exact (le_div_iff₀ hL_pos).mpr hg1.le)
              (by dsimp [idx0]; simp; exact (div_le_iff₀ hL_pos).mpr (by linarith [hc2]))
        · rcases le_or_gt s (L + ε₀) with hc3 | hg3
          · refine Or.inl ⟨idx1, 0, ?_, hTri1 s ⟨hg2, hc3⟩⟩
            dsimp [I_win, idx1]
            simp only [Int.cast_zero, zero_mul, add_zero]
            exact ⟨by nlinarith, by linarith⟩
          · rcases lt_or_ge s (N - ε₀) with hc4 | hg4
            · let s_tilde : ℝ := s - β
              have hst_lo : 1 + ε₀ < s_tilde := by dsimp [s_tilde, L] at hg3 ⊢; linarith
              have hst_hi : s_tilde < (n : ℝ) - ε₀ := by dsimp [s_tilde, N] at hc4 ⊢; linarith
              let k_fl : ℤ := Int.floor (s_tilde + 1 / 2)
              rcases le_or_gt |s_tilde - (k_fl : ℝ)| ε₀ with hk_near | hk_far
              · rcases abs_le.mp hk_near with ⟨hk_lo, hk_hi⟩
                have hk_gt1_real : (1 : ℝ) < (k_fl : ℝ) := by linarith
                have hk_gt1 : (1 : ℤ) < k_fl := by exact_mod_cast hk_gt1_real
                have hk_ge2 : 2 ≤ k_fl := by omega
                have hk_ltn_real : (k_fl : ℝ) < (n : ℝ) := by linarith
                have hk_ltn : k_fl < (n : ℤ) := by exact_mod_cast hk_ltn_real
                let r_nat : ℕ := k_fl.toNat
                have hr_cast : (r_nat : ℤ) = k_fl := Int.toNat_of_nonneg (by omega)
                have hr_real : (r_nat : ℝ) = (k_fl : ℝ) := by exact_mod_cast hr_cast
                have hr_ge2 : 2 ≤ r_nat := by omega
                have hr_lt : r_nat < V.length := by
                  change r_nat < n
                  have : (r_nat : ℤ) < (n : ℤ) := by rw [hr_cast]; exact hk_ltn
                  exact_mod_cast this
                let r_fin : Fin V.length := ⟨r_nat, hr_lt⟩
                refine Or.inl ⟨r_fin, 0, ?_, ?_⟩
                · dsimp [I_win, r_fin]
                  rw [if_neg (by omega), if_neg (by omega)]
                  simp only [Int.cast_zero, zero_mul, add_zero, hr_real]
                  exact ⟨by dsimp [s_tilde] at hk_lo; linarith,
                         by dsimp [s_tilde] at hk_hi; linarith⟩
                · exact hTriR r_fin hr_ge2 s
                    ⟨by dsimp [r_fin, s_tilde] at hk_lo ⊢; rw [hr_real]; linarith,
                     by dsimp [r_fin, s_tilde] at hk_hi ⊢; rw [hr_real]; linarith⟩
              · let j_int : ℤ := Int.floor s_tilde
                have hj_le_st : (j_int : ℝ) ≤ s_tilde := Int.floor_le s_tilde
                have hst_lt_j1 : s_tilde < (j_int : ℝ) + 1 := Int.lt_floor_add_one s_tilde
                have hj_gt0_real : (0 : ℝ) < (j_int : ℝ) := by linarith
                have hj_gt0 : (0 : ℤ) < j_int := by exact_mod_cast hj_gt0_real
                have hj_ge1 : 1 ≤ j_int := by omega
                have hj_ltn_real : (j_int : ℝ) < (n : ℝ) := by linarith
                have hj_ltn : j_int < (n : ℤ) := by exact_mod_cast hj_ltn_real
                let j_nat : ℕ := j_int.toNat
                have hj_cast : (j_nat : ℤ) = j_int := Int.toNat_of_nonneg (by omega)
                have hj_real : (j_nat : ℝ) = (j_int : ℝ) := by exact_mod_cast hj_cast
                have hj_nat_ge1 : 1 ≤ j_nat := by omega
                have hj_lt : j_nat < V.length := by
                  change j_nat < n
                  have : (j_nat : ℤ) < (n : ℤ) := by rw [hj_cast]; exact hj_ltn
                  exact_mod_cast this
                have hst_ge_eps : (j_nat : ℝ) + ε₀ ≤ s_tilde := by
                  by_contra hlt_e
                  push_neg at hlt_e
                  have hkf_eq : k_fl = j_int := by
                    dsimp [k_fl]
                    rw [Int.floor_eq_iff]
                    exact ⟨by linarith, by rw [hj_real] at hlt_e; linarith⟩
                  have habs : |s_tilde - (k_fl : ℝ)| ≤ ε₀ := by
                    rw [hkf_eq, ← hj_real]
                    exact abs_le.mpr ⟨by linarith, by linarith⟩
                  linarith
                have hst_le_1meps : s_tilde ≤ (j_nat : ℝ) + 1 - ε₀ := by
                  by_contra hgt_e
                  push_neg at hgt_e
                  have hkf_eq : k_fl = j_int + 1 := by
                    dsimp [k_fl]
                    rw [Int.floor_eq_iff]
                    push_cast
                    exact ⟨by rw [hj_real] at hgt_e; linarith, by linarith⟩
                  have habs : |s_tilde - (k_fl : ℝ)| ≤ ε₀ := by
                    rw [hkf_eq]
                    push_cast
                    rw [← hj_real]
                    exact abs_le.mpr ⟨by linarith, by linarith⟩
                  linarith
                let j_fin : Fin V.length := ⟨j_nat, hj_lt⟩
                have hγ_plj : γ s = plCurve V s_tilde :=
                  hEdgeJ β ⟨hβ0, hβ1⟩ j_fin hj_nat_ge1 s
                    ⟨by dsimp [j_fin, s_tilde] at hst_ge_eps ⊢; linarith,
                     by dsimp [j_fin, s_tilde] at hst_le_1meps ⊢; linarith⟩
                refine Or.inr ⟨j_fin, s_tilde, ⟨by linarith, by linarith⟩,
                  Or.inr ⟨hj_nat_ge1, by dsimp [j_fin, s_tilde] at hst_ge_eps ⊢; linarith,
                    by dsimp [j_fin, s_tilde] at hst_le_1meps ⊢; linarith, rfl⟩,
                  hγ_plj, ?_⟩
                rw [hγ_plj]
                exact hTrunc j_fin s_tilde hst_ge_eps hst_le_1meps
            · refine Or.inl ⟨idx0, -1, ?_, ?_⟩
              · dsimp [I_win, idx0]
                push_cast
                exact ⟨by linarith, by linarith⟩
              · have hper : γ s = γ (s - N) := by
                  have h := hSub_per β ⟨hβ0, hβ1⟩ 1 (s - N)
                  simp only [Int.cast_one, one_mul] at h
                  have hadd : s - N + ((n : ℝ) + β) = s := by dsimp [N]; ring
                  rw [hadd] at h
                  exact h
                rw [hper]
                exact hTri0 (s - N) ⟨by linarith, by nlinarith⟩
    have hEnv_s : ∀ s : ℝ, γ s ∈ plPolyImage V ∪ ⋃ k : Fin V.length, cornerTri V ε₀ k := by
      intro s
      let q : ℤ := Int.floor (s / N)
      let s_star : ℝ := s - (q : ℝ) * N
      have hs_ge0 : 0 ≤ s_star := by
        have h := (le_div_iff₀ hN_pos).mp (Int.floor_le (s / N))
        dsimp [s_star, q] at h ⊢
        linarith
      have hs_ltN : s_star < N := by
        have h := (div_lt_iff₀ hN_pos).mp (Int.lt_floor_add_one (s / N))
        dsimp [s_star, q] at h ⊢
        linarith
      have hγ_eq : γ s = γ s_star := by
        have h := hSub_per β ⟨hβ0, hβ1⟩ q s_star
        have hadd : s_star + (q : ℝ) * ((n : ℝ) + β) = s := by dsimp [s_star, N]; ring
        rw [hadd] at h
        exact h
      rw [hγ_eq]
      rcases hClassify s_star ⟨hs_ge0, hs_ltN⟩ with ⟨r, _, _, hmem_tri⟩ | ⟨_, τ, hτ_mem, _, hpl_eq, _⟩
      · exact Or.inr (Set.mem_iUnion.mpr ⟨r, hmem_tri⟩)
      · exact Or.inl ⟨τ, hτ_mem, hpl_eq.symm⟩
    have hShift_uniq : ∀ s₁ ∈ Set.Ico (0 : ℝ) N, ∀ s₂ ∈ Set.Ico (0 : ℝ) N,
        ∀ m₁ m₂ : ℤ, s₁ + (m₁ : ℝ) * N = s₂ + (m₂ : ℝ) * N → s₁ = s₂ := by
      rintro s₁ ⟨hs₁0, hs₁N⟩ s₂ ⟨hs₂0, hs₂N⟩ m₁ m₂ heq
      have hdiff : ((m₁ - m₂ : ℤ) : ℝ) * N = s₂ - s₁ := by
        push_cast; linarith
      have hm_eq : m₁ = m₂ := by
        rcases lt_trichotomy (m₁ - m₂) 0 with hneg | hz | hpos
        · exfalso
          have hle : ((m₁ - m₂ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : m₁ - m₂ ≤ -1)
          have hmul : ((m₁ - m₂ : ℤ) : ℝ) * N ≤ -N := by nlinarith
          linarith
        · omega
        · exfalso
          have hge : (1 : ℝ) ≤ ((m₁ - m₂ : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m₁ - m₂)
          have hmul : N ≤ ((m₁ - m₂ : ℤ) : ℝ) * N := by nlinarith
          linarith
      rw [hm_eq] at heq
      linarith
    have hInc_shift : ∀ (r j : Fin V.length) (s τ : ℝ),
        ((j.val = 0 ∧ ε₀ * L < s ∧ s < L * (1 - ε₀) ∧ τ = s / L) ∨
         (1 ≤ j.val ∧ β + (j.val : ℝ) + ε₀ ≤ s ∧ s ≤ β + (j.val : ℝ) + 1 - ε₀ ∧ τ = s - β)) →
        (j.val = r.val ∨ (j.val + 1) % V.length = r.val) →
        ∃ m : ℤ, s + (m : ℝ) * N ∈ I_win r := by
      intro r j s τ hBounds hInc
      change j.val = r.val ∨ (j.val + 1) % n = r.val at hInc
      have hj_lt : j.val < n := j.isLt
      have hr_lt : r.val < n := r.isLt
      dsimp only [I_win]
      split_ifs with hr0 hr1
      · rcases hInc with hjr | hmod0
        · refine ⟨0, ?_⟩
          simp only [Int.cast_zero, zero_mul, add_zero]
          rcases hBounds with ⟨_, h1, h2, _⟩ | ⟨hj1, _, _, _⟩
          · exact ⟨by nlinarith, by nlinarith⟩
          · omega
        · have hj_pred : j.val = n - 1 := by
            by_contra hne
            have hj1_lt : j.val + 1 < n := by omega
            rw [Nat.mod_eq_of_lt hj1_lt, hr0] at hmod0
            omega
          refine ⟨-1, ?_⟩
          push_cast
          rcases hBounds with ⟨hj0, _, _, _⟩ | ⟨_, h1, h2, _⟩
          · omega
          · have hj_cast : (j.val : ℝ) = (n : ℝ) - 1 := by
              rw [hj_pred, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            rw [hj_cast] at h1 h2
            exact ⟨by dsimp [N]; linarith, by dsimp [N, L]; linarith⟩
      · refine ⟨0, ?_⟩
        simp only [Int.cast_zero, zero_mul, add_zero]
        rcases hInc with hjr | hmod1
        · rcases hBounds with ⟨hj0, _, _, _⟩ | ⟨_, h1, h2, _⟩
          · omega
          · rw [hjr, hr1] at h1 h2
            norm_num only [Nat.cast_one] at h1 h2
            exact ⟨by linarith, by dsimp [L]; linarith⟩
        · have hj0_eq : j.val = 0 := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_lt) with heq_n | hlt_n
            · have heq_n' : j.val + 1 = n := heq_n
              rw [heq_n', Nat.mod_self] at hmod1
              omega
            · rw [Nat.mod_eq_of_lt hlt_n, hr1] at hmod1
              omega
          rcases hBounds with ⟨_, h1, h2, _⟩ | ⟨hj1, _, _, _⟩
          · exact ⟨by nlinarith, by nlinarith⟩
          · omega
      · have hr2 : 2 ≤ r.val := by omega
        refine ⟨0, ?_⟩
        simp only [Int.cast_zero, zero_mul, add_zero]
        rcases hInc with hjr | hmodr
        · rcases hBounds with ⟨hj0, _, _, _⟩ | ⟨_, h1, h2, _⟩
          · omega
          · rw [hjr] at h1 h2
            exact ⟨by linarith, by linarith⟩
        · have hj_eq : j.val + 1 = r.val := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_lt) with heq_n | hlt_n
            · have heq_n' : j.val + 1 = n := heq_n
              rw [heq_n', Nat.mod_self] at hmodr
              omega
            · rwa [Nat.mod_eq_of_lt hlt_n] at hmodr
          rcases hBounds with ⟨hj0, _, _, _⟩ | ⟨_, h1, h2, _⟩
          · omega
          · have hj_cast : (j.val : ℝ) = (r.val : ℝ) - 1 := by
              have : ((j.val + 1 : ℕ) : ℝ) = (r.val : ℝ) := by exact_mod_cast hj_eq
              push_cast at this; linarith
            rw [hj_cast] at h1 h2
            exact ⟨by linarith, by linarith⟩
    have hCE : ∀ s_c ∈ Set.Ico (0 : ℝ) N, ∀ s_e ∈ Set.Ico (0 : ℝ) N,
        TypeC s_c → TypeE s_e → γ s_c = γ s_e → s_c = s_e := by
      rintro s_c hsc s_e hse ⟨r, m_c, hmc_win, hmem_tri⟩ ⟨j, τ, _, hBounds_e, _, hmem_seg⟩ heq
      have hInc : j.val = r.val ∨ (j.val + 1) % V.length = r.val := by
        by_contra hnot
        push_neg at hnot
        have hdisj := hValid.2.2.2.2 r j hnot.1 hnot.2
        exact Set.disjoint_left.mp hdisj hmem_tri (heq ▸ hmem_seg)
      obtain ⟨m_e, hme_win⟩ := hInc_shift r j s_e τ hBounds_e hInc
      have hγ_sh : γ (s_c + (m_c : ℝ) * N) = γ (s_e + (m_e : ℝ) * N) := by
        dsimp only [γ, N]
        rw [hSub_per β ⟨hβ0, hβ1⟩ m_c s_c, hSub_per β ⟨hβ0, hβ1⟩ m_e s_e]
        exact heq
      exact hShift_uniq s_c hsc s_e hse m_c m_e (hInj_win r hmc_win hme_win hγ_sh)
    have hInj_N : Set.InjOn γ (Set.Ico 0 N) := by
      intro s₁ hs₁ s₂ hs₂ heq
      rcases hClassify s₁ hs₁ with hC1 | hE1 <;> rcases hClassify s₂ hs₂ with hC2 | hE2
      · rcases hC1 with ⟨r₁, m₁, hm₁, htri₁⟩
        rcases hC2 with ⟨r₂, m₂, hm₂, htri₂⟩
        have hr_eq : r₁ = r₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hValid.2.2.2.1 r₁ r₂ hne) htri₁ (heq ▸ htri₂)
        subst hr_eq
        have hγ_sh : γ (s₁ + (m₁ : ℝ) * N) = γ (s₂ + (m₂ : ℝ) * N) := by
          dsimp only [γ, N]
          rw [hSub_per β ⟨hβ0, hβ1⟩ m₁ s₁, hSub_per β ⟨hβ0, hβ1⟩ m₂ s₂]
          exact heq
        exact hShift_uniq s₁ hs₁ s₂ hs₂ m₁ m₂ (hInj_win r₁ hm₁ hm₂ hγ_sh)
      · exact hCE s₁ hs₁ s₂ hs₂ hC1 hE2 heq
      · exact (hCE s₂ hs₂ s₁ hs₁ hC2 hE1 heq.symm).symm
      · rcases hE1 with ⟨j₁, τ₁, hτ₁_mem, hB₁, hpl₁, _⟩
        rcases hE2 with ⟨j₂, τ₂, hτ₂_mem, hB₂, hpl₂, _⟩
        have hτ_eq : τ₁ = τ₂ := hSimple.2 τ₁ hτ₁_mem τ₂ hτ₂_mem (hpl₁.symm.trans (heq.trans hpl₂))
        rcases hB₁ with ⟨_, _, hs₁_hi, hτ₁_def⟩ | ⟨hj₁_ge1, hs₁_lo, _, hτ₁_def⟩ <;>
          rcases hB₂ with ⟨_, _, hs₂_hi, hτ₂_def⟩ | ⟨hj₂_ge1, hs₂_lo, _, hτ₂_def⟩
        · rw [hτ₁_def, hτ₂_def] at hτ_eq
          exact (div_left_inj' hL_ne).mp hτ_eq
        · exfalso
          have hτ₁_lt1 : τ₁ < 1 := by
            rw [hτ₁_def]; exact (div_lt_one hL_pos).mpr (by nlinarith)
          have hj₂_r : (1 : ℝ) ≤ (j₂.val : ℝ) := by exact_mod_cast hj₂_ge1
          linarith
        · exfalso
          have hτ₂_lt1 : τ₂ < 1 := by
            rw [hτ₂_def]; exact (div_lt_one hL_pos).mpr (by nlinarith)
          have hj₁_r : (1 : ℝ) ≤ (j₁.val : ℝ) := by exact_mod_cast hj₁_ge1
          linarith
        · linarith
    refine ⟨?_, fun θ => hEnv_s (N * θ / (2 * Real.pi))⟩
    rintro θ₁ ⟨hθ₁0, hθ₁_lt⟩ θ₂ ⟨hθ₂0, hθ₂_lt⟩ heq
    have hs₁_mem : N * θ₁ / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) N :=
      ⟨by positivity, (div_lt_iff₀ h2pi_pos).mpr (by nlinarith)⟩
    have hs₂_mem : N * θ₂ / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) N :=
      ⟨by positivity, (div_lt_iff₀ h2pi_pos).mpr (by nlinarith)⟩
    have hs_eq := hInj_N hs₁_mem hs₂_mem heq
    have hmul : N * θ₁ = N * θ₂ := (div_left_inj' h2pi_ne).mp hs_eq
    exact mul_left_cancel₀ hN_ne hmul
  
  have hArc_smooth2D : ∀ (v_fn d1_fn d2_fn : ℝ × ℝ → R3) (u_fn : ℝ × ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) v_fn → ContDiff ℝ (⊤ : ℕ∞) d1_fn →
      ContDiff ℝ (⊤ : ℕ∞) d2_fn → ContDiff ℝ (⊤ : ℕ∞) u_fn →
      ContDiff ℝ (⊤ : ℕ∞) (fun p => cornerArc (v_fn p) (d1_fn p) (d2_fn p) (u_fn p)) := by
    intro v_fn d1_fn d2_fn u_fn hv hd1 hd2 hu
    dsimp [cornerArc]
    exact (hv.add ((hu.div_const 2).smul (hd1.add hd2))).add
      (((hSA_smooth.comp hu).div_const 2).smul (hd2.sub hd1))
  have hJointSmooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Γ_sub) := by
    rw [contDiff_iff_contDiffAt]
    intro p₀
    let β_fn : ℝ × ℝ → ℝ := fun p => symmStep p.1
    let L_fn : ℝ × ℝ → ℝ := fun p => 1 + β_fn p
    let N_fn : ℝ × ℝ → ℝ := fun p => (n : ℝ) + β_fn p
    let s_fn : ℝ × ℝ → ℝ := fun p => N_fn p * p.2 / (2 * Real.pi)
    have hβ_sm : ContDiff ℝ (⊤ : ℕ∞) β_fn := hSymm_smooth.comp contDiff_fst
    have hL_sm : ContDiff ℝ (⊤ : ℕ∞) L_fn := contDiff_const.add hβ_sm
    have hN_sm : ContDiff ℝ (⊤ : ℕ∞) N_fn := contDiff_const.add hβ_sm
    have hs_sm : ContDiff ℝ (⊤ : ℕ∞) s_fn := (hN_sm.mul contDiff_snd).div_const (2 * Real.pi)
    have hL_ne_all : ∀ p : ℝ × ℝ, L_fn p ≠ 0 := by
      intro p
      have := (hSymm_bounds p.1).1
      dsimp [L_fn, β_fn]; linarith
    have hw_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (L_fn p)⁻¹ • (C - A)) :=
      (hL_sm.inv hL_ne_all).smul contDiff_const
    have hN_p0_pos : 0 < N_fn p₀ := by
      have := (hSymm_bounds p₀.1).1
      dsimp [N_fn, β_fn]; linarith
    let m₀ : ℤ := Int.floor ((s_fn p₀ + 1 / 2) / N_fn p₀)
    let σ_fn : ℝ × ℝ → ℝ := fun p => s_fn p - (m₀ : ℝ) * N_fn p
    have hσ_sm : ContDiff ℝ (⊤ : ℕ∞) σ_fn := hs_sm.sub (contDiff_const.mul hN_sm)
    have hσ_p0_lo : -1 / 2 ≤ σ_fn p₀ := by
      have h : (m₀ : ℝ) * N_fn p₀ ≤ s_fn p₀ + 1 / 2 :=
        (le_div_iff₀ hN_p0_pos).mp (Int.floor_le ((s_fn p₀ + 1 / 2) / N_fn p₀))
      dsimp only [σ_fn]
      linarith
    have hσ_p0_hi : σ_fn p₀ < N_fn p₀ - 1 / 2 := by
      have h : s_fn p₀ + 1 / 2 < ((m₀ : ℝ) + 1) * N_fn p₀ :=
        (div_lt_iff₀ hN_p0_pos).mp (Int.lt_floor_add_one ((s_fn p₀ + 1 / 2) / N_fn p₀))
      rw [add_one_mul] at h
      dsimp only [σ_fn]
      linarith
    have hL_p0_ge1 : 1 ≤ L_fn p₀ := by
      have := (hSymm_bounds p₀.1).1
      dsimp [L_fn, β_fn]; linarith
    rcases le_or_gt (σ_fn p₀) (1 / 2) with hcA | hgA
    · let U_A : Set (ℝ × ℝ) := {p | -1 + ε₀ < σ_fn p ∧ σ_fn p < L_fn p - ε₀}
      have hU_open : IsOpen U_A :=
        (isOpen_lt continuous_const hσ_sm.continuous).inter
          (isOpen_lt hσ_sm.continuous (hL_sm.continuous.sub continuous_const))
      have hp0_mem : p₀ ∈ U_A := ⟨by linarith, by linarith⟩
      let φ_A : ℝ × ℝ → R3 := fun p =>
        cornerArc A (A - plCurve V (-1 : ℝ)) ((L_fn p)⁻¹ • (C - A)) (σ_fn p)
      have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ_A :=
        hArc_smooth2D _ _ _ _ contDiff_const contDiff_const hw_sm hσ_sm
      refine hφ_sm.contDiffAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp0_mem) fun p hp => ?_)
      exact hWinA (β_fn p) (hSymm_bounds p.1) m₀ (s_fn p) hp.1.le hp.2.le
    · rcases le_or_gt (σ_fn p₀) (L_fn p₀ + 1 / 2) with hcC | hgC
      · let U_C : Set (ℝ × ℝ) := {p | ε₀ < σ_fn p ∧ σ_fn p < L_fn p + 1 - ε₀}
        have hU_open : IsOpen U_C :=
          (isOpen_lt continuous_const hσ_sm.continuous).inter
            (isOpen_lt hσ_sm.continuous
              ((hL_sm.continuous.add continuous_const).sub continuous_const))
        have hp0_mem : p₀ ∈ U_C := ⟨by linarith, by linarith⟩
        let φ_C : ℝ × ℝ → R3 := fun p =>
          cornerArc C ((L_fn p)⁻¹ • (C - A)) (plCurve V (2 : ℝ) - C) (σ_fn p - L_fn p)
        have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ_C :=
          hArc_smooth2D _ _ _ _ contDiff_const hw_sm contDiff_const (hσ_sm.sub hL_sm)
        refine hφ_sm.contDiffAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp0_mem) fun p hp => ?_)
        exact hWinC (β_fn p) (hSymm_bounds p.1) m₀ (s_fn p) hp.1.le hp.2.le
      · have hsub_lo : 3 / 2 < σ_fn p₀ - β_fn p₀ := by dsimp [L_fn] at hgC; linarith
        have hsub_hi : σ_fn p₀ - β_fn p₀ < (n : ℝ) - 1 / 2 := by dsimp [N_fn] at hσ_p0_hi; linarith
        let k_c : ℤ := Int.floor (σ_fn p₀ - β_fn p₀ + 1 / 2)
        have hkc_le : (k_c : ℝ) ≤ σ_fn p₀ - β_fn p₀ + 1 / 2 :=
          Int.floor_le (σ_fn p₀ - β_fn p₀ + 1 / 2)
        have hkc_gt : σ_fn p₀ - β_fn p₀ + 1 / 2 < (k_c : ℝ) + 1 :=
          Int.lt_floor_add_one (σ_fn p₀ - β_fn p₀ + 1 / 2)
        have hkc_gt1_real : (1 : ℝ) < (k_c : ℝ) := by linarith
        have hkc_gt1 : (1 : ℤ) < k_c := by exact_mod_cast hkc_gt1_real
        have hkc_ge2 : 2 ≤ k_c := by omega
        have hkc_ltn_real : (k_c : ℝ) < (n : ℝ) := by linarith
        have hkc_ltn : k_c < (n : ℤ) := by exact_mod_cast hkc_ltn_real
        let r_c : ℕ := k_c.toNat
        have hrc_cast : (r_c : ℤ) = k_c := Int.toNat_of_nonneg (by omega)
        have hrc_real : (r_c : ℝ) = (k_c : ℝ) := by exact_mod_cast hrc_cast
        have hrc_ge2 : 2 ≤ r_c := by omega
        have hrc_lt : r_c < n := by
          have : (r_c : ℤ) < (n : ℤ) := by rw [hrc_cast]; exact hkc_ltn
          exact_mod_cast this
        let U_R : Set (ℝ × ℝ) := {p |
          (r_c : ℝ) - 1 + ε₀ < σ_fn p - β_fn p ∧ σ_fn p - β_fn p < (r_c : ℝ) + 1 - ε₀}
        have hU_open : IsOpen U_R :=
          (isOpen_lt continuous_const (hσ_sm.continuous.sub hβ_sm.continuous)).inter
            (isOpen_lt (hσ_sm.continuous.sub hβ_sm.continuous) continuous_const)
        have hp0_mem : p₀ ∈ U_R := ⟨by rw [hrc_real]; linarith, by rw [hrc_real]; linarith⟩
        let φ_R : ℝ × ℝ → R3 := fun p =>
          cornerArc (plCurve V (r_c : ℝ))
            (plCurve V (r_c : ℝ) - plCurve V ((r_c : ℝ) - 1))
            (plCurve V ((r_c : ℝ) + 1) - plCurve V (r_c : ℝ))
            (σ_fn p - β_fn p - (r_c : ℝ))
        have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ_R :=
          hArc_smooth2D _ _ _ _ contDiff_const contDiff_const contDiff_const
            ((hσ_sm.sub hβ_sm).sub contDiff_const)
        refine hφ_sm.contDiffAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp0_mem) fun p hp => ?_)
        exact hWinR (β_fn p) (hSymm_bounds p.1) m₀ (s_fn p) r_c hrc_ge2 hrc_lt
          hp.1.le hp.2.le
  have hPer2pi : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, Γ_sub t (θ + 2 * Real.pi) = Γ_sub t θ := by
    intro t ht θ
    dsimp only [Γ_sub]
    let β := symmStep t
    have harg : ((n : ℝ) + β) * (θ + 2 * Real.pi) / (2 * Real.pi) =
        ((n : ℝ) + β) * θ / (2 * Real.pi) + ((1 : ℤ) : ℝ) * ((n : ℝ) + β) := by
      push_cast; field_simp [h2pi_ne]
    rw [harg]
    exact hSub_per β (hSymm_bounds t) 1 _
  have hImm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ₀ : ℝ, deriv (Γ_sub t) θ₀ ≠ 0 := by
    intro t _ θ₀
    let β : ℝ := symmStep t
    rcases hSymm_bounds t with ⟨hβ0, hβ1⟩
    let L : ℝ := 1 + β
    let N : ℝ := (n : ℝ) + β
    have hL_pos : 0 < L := by dsimp [L]; linarith
    have hN_pos : 0 < N := by dsimp [N]; linarith
    let a_vel : ℝ := N / (2 * Real.pi)
    have ha_pos : 0 < a_vel := div_pos hN_pos h2pi_pos
    let s_θ : ℝ → ℝ := fun θ => N * θ / (2 * Real.pi)
    let m₀ : ℤ := Int.floor ((s_θ θ₀ + 1 / 2) / N)
    let σ_θ : ℝ → ℝ := fun θ => s_θ θ - (m₀ : ℝ) * N
    have hσ_cont : Continuous σ_θ :=
      (((continuous_const.mul continuous_id).div_const (2 * Real.pi)).sub continuous_const)
    have hσ_hd : ∀ c_off : ℝ, HasDerivAt (fun θ => σ_θ θ - c_off) a_vel θ₀ := by
      intro c_off
      have hlin : (fun θ => σ_θ θ - c_off) =
          (fun θ => a_vel * θ - ((m₀ : ℝ) * N + c_off)) := by
        funext θ; dsimp [σ_θ, s_θ, a_vel]; ring
      rw [hlin]
      simpa using ((hasDerivAt_id θ₀).const_mul a_vel).sub_const ((m₀ : ℝ) * N + c_off)
    have hImm_win : ∀ (v_c d₁ d₂ b : R3) (c_off : ℝ),
        0 < inner ℝ b d₁ → 0 < inner ℝ b d₂ →
        (Γ_sub t =ᶠ[nhds θ₀] fun θ => cornerArc v_c d₁ d₂ (σ_θ θ - c_off)) →
        deriv (Γ_sub t) θ₀ ≠ 0 := by
      intro v_c d₁ d₂ b c_off hb1 hb2 hev
      let u₀ := σ_θ θ₀ - c_off
      have harc_ne := (hArc_reg v_c d₁ d₂ b hb1 hb2).1 u₀
      have harc_hd := hArc_hd v_c d₁ d₂ u₀
      dsimp only at harc_hd
      rw [← harc_hd.deriv] at harc_hd
      have hcomp : HasDerivAt ((cornerArc v_c d₁ d₂) ∘ fun θ => σ_θ θ - c_off)
          (a_vel • deriv (cornerArc v_c d₁ d₂) u₀) θ₀ :=
        HasDerivAt.scomp θ₀ harc_hd (hσ_hd c_off)
      rw [(hcomp.congr_of_eventuallyEq hev).deriv]
      exact smul_ne_zero ha_pos.ne' harc_ne
    have hσ0_lo : -1 / 2 ≤ σ_θ θ₀ := by
      have h : (m₀ : ℝ) * N ≤ s_θ θ₀ + 1 / 2 :=
        (le_div_iff₀ hN_pos).mp (Int.floor_le ((s_θ θ₀ + 1 / 2) / N))
      dsimp only [σ_θ]
      linarith
    have hσ0_hi : σ_θ θ₀ < N - 1 / 2 := by
      have h : s_θ θ₀ + 1 / 2 < ((m₀ : ℝ) + 1) * N :=
        (div_lt_iff₀ hN_pos).mp (Int.lt_floor_add_one ((s_θ θ₀ + 1 / 2) / N))
      rw [add_one_mul] at h
      dsimp only [σ_θ]
      linarith
    rcases le_or_gt (σ_θ θ₀) (1 / 2) with hcA | hgA
    · obtain ⟨b₀, hb₀_in, hb₀_out⟩ := hBisect 0
      norm_num only [Int.cast_zero, zero_sub, zero_add] at hb₀_in hb₀_out
      rw [hV0] at hb₀_in
      rw [hV0, hV1] at hb₀_out
      have hb₀_w : 0 < inner ℝ b₀ (L⁻¹ • (C - A)) := by
        rw [real_inner_smul_right]; exact mul_pos (inv_pos.mpr hL_pos) hb₀_out
      let U : Set ℝ := {θ | -1 + ε₀ < σ_θ θ ∧ σ_θ θ < L - ε₀}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const hσ_cont).inter (isOpen_lt hσ_cont continuous_const)
      have hθ0_mem : θ₀ ∈ U := ⟨by linarith, by dsimp [L]; linarith⟩
      refine hImm_win A (A - plCurve V (-1 : ℝ)) (L⁻¹ • (C - A)) b₀ 0 hb₀_in hb₀_w
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hθ0_mem) fun θ hθ => ?_)
      simpa [sub_zero] using hWinA β ⟨hβ0, hβ1⟩ m₀ (s_θ θ) hθ.1.le hθ.2.le
    · rcases le_or_gt (σ_θ θ₀) (L + 1 / 2) with hcC | hgC
      · obtain ⟨b₁, hb₁_in, hb₁_out⟩ := hBisect 1
        norm_num at hb₁_in hb₁_out
        rw [hV0, hV1] at hb₁_in
        rw [hV1] at hb₁_out
        have hb₁_w : 0 < inner ℝ b₁ (L⁻¹ • (C - A)) := by
          rw [real_inner_smul_right]; exact mul_pos (inv_pos.mpr hL_pos) hb₁_in
        let U : Set ℝ := {θ | ε₀ < σ_θ θ ∧ σ_θ θ < L + 1 - ε₀}
        have hU_open : IsOpen U :=
          (isOpen_lt continuous_const hσ_cont).inter (isOpen_lt hσ_cont continuous_const)
        have hθ0_mem : θ₀ ∈ U := ⟨by linarith, by linarith⟩
        refine hImm_win C (L⁻¹ • (C - A)) (plCurve V (2 : ℝ) - C) b₁ L hb₁_w hb₁_out
          (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hθ0_mem) fun θ hθ => ?_)
        exact hWinC β ⟨hβ0, hβ1⟩ m₀ (s_θ θ) hθ.1.le hθ.2.le
      · have hsub_lo : 3 / 2 < σ_θ θ₀ - β := by dsimp [L] at hgC; linarith
        have hsub_hi : σ_θ θ₀ - β < (n : ℝ) - 1 / 2 := by dsimp [N] at hσ0_hi; linarith
        let k_c : ℤ := Int.floor (σ_θ θ₀ - β + 1 / 2)
        have hkc_le : (k_c : ℝ) ≤ σ_θ θ₀ - β + 1 / 2 := Int.floor_le (σ_θ θ₀ - β + 1 / 2)
        have hkc_gt : σ_θ θ₀ - β + 1 / 2 < (k_c : ℝ) + 1 :=
          Int.lt_floor_add_one (σ_θ θ₀ - β + 1 / 2)
        have hkc_gt1_real : (1 : ℝ) < (k_c : ℝ) := by linarith
        have hkc_gt1 : (1 : ℤ) < k_c := by exact_mod_cast hkc_gt1_real
        have hkc_ge2 : 2 ≤ k_c := by omega
        have hkc_ltn_real : (k_c : ℝ) < (n : ℝ) := by linarith
        have hkc_ltn : k_c < (n : ℤ) := by exact_mod_cast hkc_ltn_real
        let r_c : ℕ := k_c.toNat
        have hrc_cast : (r_c : ℤ) = k_c := Int.toNat_of_nonneg (by omega)
        have hrc_real : (r_c : ℝ) = (k_c : ℝ) := by exact_mod_cast hrc_cast
        have hrc_ge2 : 2 ≤ r_c := by omega
        have hrc_lt : r_c < n := by
          have : (r_c : ℤ) < (n : ℤ) := by rw [hrc_cast]; exact hkc_ltn
          exact_mod_cast this
        obtain ⟨br, hbr_in, hbr_out⟩ := hBisect (r_c : ℤ)
        push_cast at hbr_in hbr_out
        let U : Set ℝ := {θ |
          (r_c : ℝ) - 1 + ε₀ < σ_θ θ - β ∧ σ_θ θ - β < (r_c : ℝ) + 1 - ε₀}
        have hU_open : IsOpen U :=
          (isOpen_lt continuous_const (hσ_cont.sub continuous_const)).inter
            (isOpen_lt (hσ_cont.sub continuous_const) continuous_const)
        have hθ0_mem : θ₀ ∈ U := ⟨by rw [hrc_real]; linarith, by rw [hrc_real]; linarith⟩
        refine hImm_win (plCurve V (r_c : ℝ))
          (plCurve V (r_c : ℝ) - plCurve V ((r_c : ℝ) - 1))
          (plCurve V ((r_c : ℝ) + 1) - plCurve V (r_c : ℝ))
          br (β + (r_c : ℝ)) hbr_in hbr_out
          (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hθ0_mem) fun θ hθ => ?_)
        have hw := hWinR β ⟨hβ0, hβ1⟩ m₀ (s_θ θ) r_c hrc_ge2 hrc_lt hθ.1.le hθ.2.le
        have hexp : σ_θ θ - β - (r_c : ℝ) = σ_θ θ - (β + (r_c : ℝ)) := by ring
        rwa [hexp] at hw
  refine ⟨Γ_sub, ⟨hJointSmooth, hPer2pi, fun t ht => (hSlice t ht).1, hImm⟩,
    ?_, ?_, fun t ht => (hSlice t ht).2⟩
  · rw [funext hEnd0]
  · rw [funext hEnd1]

