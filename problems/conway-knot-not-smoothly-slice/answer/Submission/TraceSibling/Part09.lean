import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rbg_three_chart_thickened_ribbon : ∀ (K₁ : Knot) (m₁ : ℤ) (K₂ : Knot) (m₂ : ℤ) (K_sum : Knot) (m_sum : ℤ)
      (avoid : Set R3) (τ₁ τ₂ τ_sum : ℝ × (ℝ × ℝ) → R3)
      (ε : ℝ) (β_box : ℝ × (ℝ × ℝ) → R3)
      (δ₁ δ₂ θ_b θ_c θ_d : ℝ) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ)
      (R_bulb ρ_lobe : ℝ → ℝ) (G₁ φ₁ G₂_raw φ₂_raw : ℝ × ℝ → ℝ × ℝ),
      IsRBGBandSumWitness K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
        ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ →
      IsRBGFlatBulbBase R_bulb ρ_lobe →
      IsRBGFlatBulbChart δ₁ R_bulb G₁ φ₁ →
      IsRBGFlatBulbChart δ₂ R_bulb G₂_raw φ₂_raw →
      ∃ (U_DB : Set (ℝ × ℝ)) (Sigma_3D : (ℝ × ℝ) × ℝ → R3),
        IsRBGThickenedRibbon3D ε τ₁ τ₂ β_box ρ_lobe
          G₁ φ₁ (fun z => -G₂_raw z) (fun p => φ₂_raw (-p)) U_DB Sigma_3D :=
by
  classical
  intro K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂
    R_bulb ρ_lobe G₁ φ₁ G₂_raw φ₂_raw hW hBase hC₁ hC₂

  rcases hW with ⟨hε, hβ_sm, hβ_inj, hβ_det, hδ₁_pos, _, hδ₂_pos, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hT₁, hT₂, _, hDisj₁₂, _, _, _, _, hCol₁, hNonRet₁, hCol₂, hNonRet₂, _⟩
  rcases hT₁ with ⟨hτ₁_sm, hτ₁_per, _, hτ₁_inj, hτ₁_det, _⟩
  rcases hT₂ with ⟨hτ₂_sm, hτ₂_per, _, hτ₂_inj, hτ₂_det, _⟩
  rcases hBase with ⟨_, _, _, _, _, hρ_sm, hρ_deriv, hρ_mono, _, hρ_hi, hρ_abs⟩
  rcases hC₁ with ⟨hG₁_sm, hφ₁_sm, hφ₁G₁, hG₁φ₁, hG₁_fderiv, _, _, hG₁_ylo, hG₁_y74,
    hG₁_col, hG₁_pre, _⟩
  rcases hC₂ with ⟨hG₂_raw_sm, hφ₂_raw_sm, hφ₂G₂_raw, hG₂φ₂_raw, hG₂_raw_fderiv, _, _,
    hG₂_ylo, hG₂_y74, hG₂_col, hG₂_pre, _⟩

  set G₂ : ℝ × ℝ → ℝ × ℝ := fun z => -G₂_raw z
  set φ₂ : ℝ × ℝ → ℝ × ℝ := fun p => φ₂_raw (-p)
  set U_bot : Set (ℝ × ℝ) := G₁ '' openDisk2 (101 / 50)
  set U_mid : Set (ℝ × ℝ) := Set.Ioo (-9 / 8 : ℝ) (9 / 8) ×ˢ Set.Ioo (-19 / 25 : ℝ) (19 / 25)
  set U_top : Set (ℝ × ℝ) := G₂ '' openDisk2 (101 / 50)
  set U_DB : Set (ℝ × ℝ) := U_bot ∪ U_mid ∪ U_top
  set W₁ : Set (ℝ × ℝ) := G₁ '' openDisk2 (7 / 4)
  set W₂ : Set (ℝ × ℝ) := G₂ '' openDisk2 (7 / 4)
  set K₁_u : Set (ℝ × ℝ) := {p ∈ W₁ | p ∈ φ₁ ⁻¹' rbgClosedDisk2 1}
  set K₂_u : Set (ℝ × ℝ) := {p ∈ W₂ | p ∈ φ₂ ⁻¹' rbgClosedDisk2 1}
  set O_bot : Set (ℝ × ℝ) := U_bot \ K₁_u
  set O_top : Set (ℝ × ℝ) := U_top \ K₂_u

  have hφ₂_sm : ContDiff ℝ (⊤ : ℕ∞) φ₂ := hφ₂_raw_sm.comp contDiff_neg
  have hG₂_sm : ContDiff ℝ (⊤ : ℕ∞) G₂ := contDiff_neg.comp hG₂_raw_sm

  have hφ₂G₂ : ∀ z : ℝ × ℝ, φ₂ (G₂ z) = z := by
    intro z
    change φ₂_raw (-(-G₂_raw z)) = z
    rw [neg_neg]
    exact hφ₂G₂_raw z

  have hG₂φ₂ : ∀ p : ℝ × ℝ, G₂ (φ₂ p) = p := by
    intro p
    change -G₂_raw (φ₂_raw (-p)) = p
    rw [hG₂φ₂_raw (-p), neg_neg]

  have hε_sq : ε ^ 2 = 1 := by
    rcases hε with rfl | rfl <;> norm_num

  have hε_ne : ε ≠ 0 := by
    rcases hε with rfl | rfl <;> norm_num

  
  have img_eq_pre :
      ∀ {G φ : ℝ × ℝ → ℝ × ℝ},
        (∀ z, φ (G z) = z) → (∀ p, G (φ p) = p) → ∀ S : Set (ℝ × ℝ), G '' S = φ ⁻¹' S := by
    intro G φ hφG hGφ S
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      show φ (G z) ∈ S
      rwa [hφG z]
    · intro hp
      exact ⟨φ p, hp, hGφ p⟩

  have isOpen_openDisk2 : ∀ R : ℝ, IsOpen (openDisk2 R) := by
    intro R
    exact isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

  have isClosed_closedDisk2 : ∀ R : ℝ, IsClosed (rbgClosedDisk2 R) := by
    intro R
    exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

  have hU_bot_eq : U_bot = φ₁ ⁻¹' openDisk2 (101 / 50) := img_eq_pre hφ₁G₁ hG₁φ₁ _
  have hU_top_eq : U_top = φ₂ ⁻¹' openDisk2 (101 / 50) := img_eq_pre hφ₂G₂ hG₂φ₂ _
  have hW₁_eq : W₁ = φ₁ ⁻¹' openDisk2 (7 / 4) := img_eq_pre hφ₁G₁ hG₁φ₁ _
  have hW₂_eq : W₂ = φ₂ ⁻¹' openDisk2 (7 / 4) := img_eq_pre hφ₂G₂ hG₂φ₂ _

  have hU_bot_open : IsOpen U_bot := by
    rw [hU_bot_eq]
    exact (isOpen_openDisk2 _).preimage hφ₁_sm.continuous
  have hU_top_open : IsOpen U_top := by
    rw [hU_top_eq]
    exact (isOpen_openDisk2 _).preimage hφ₂_sm.continuous
  have hW₁_open : IsOpen W₁ := by
    rw [hW₁_eq]
    exact (isOpen_openDisk2 _).preimage hφ₁_sm.continuous
  have hW₂_open : IsOpen W₂ := by
    rw [hW₂_eq]
    exact (isOpen_openDisk2 _).preimage hφ₂_sm.continuous
  have hU_mid_open : IsOpen U_mid := isOpen_Ioo.prod isOpen_Ioo
  have hU_DB_open : IsOpen U_DB := (hU_bot_open.union hU_mid_open).union hU_top_open

  have hU_bot_y : ∀ p ∈ U_bot, p.2 < -299 / 400 := by
    intro p hp
    rw [hU_bot_eq] at hp
    have h1 := hG₁_ylo (φ₁ p) hp
    rwa [hG₁φ₁ p] at h1

  have hU_top_y : ∀ p ∈ U_top, 299 / 400 < p.2 := by
    intro p hp
    rw [hU_top_eq] at hp
    have h1 := hG₂_ylo (φ₂ p) hp
    have h2 : (G₂ (φ₂ p)).2 = -(G₂_raw (φ₂ p)).2 := rfl
    rw [hG₂φ₂ p] at h2
    linarith

  have hDisj_bot_top : Disjoint U_bot U_top := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    linarith [hU_bot_y p hp₁, hU_top_y p hp₂]

  have hW₁_sub_bot : W₁ ⊆ U_bot := by
    rw [hW₁_eq, hU_bot_eq]
    intro p hp
    have hp' : (φ₁ p).1 ^ 2 + (φ₁ p).2 ^ 2 < (7 / 4 : ℝ) ^ 2 := hp
    show (φ₁ p).1 ^ 2 + (φ₁ p).2 ^ 2 < (101 / 50 : ℝ) ^ 2
    linarith

  have hW₂_sub_top : W₂ ⊆ U_top := by
    rw [hW₂_eq, hU_top_eq]
    intro p hp
    have hp' : (φ₂ p).1 ^ 2 + (φ₂ p).2 ^ 2 < (7 / 4 : ℝ) ^ 2 := hp
    show (φ₂ p).1 ^ 2 + (φ₂ p).2 ^ 2 < (101 / 50 : ℝ) ^ 2
    linarith

  have hDisj_W : Disjoint W₁ W₂ := Disjoint.mono hW₁_sub_bot hW₂_sub_top hDisj_bot_top

  have hK₁_eq : K₁_u = φ₁ ⁻¹' rbgClosedDisk2 1 := by
    ext p
    simp only [K₁_u, hW₁_eq, Set.mem_preimage]
    constructor
    · exact And.right
    · intro hp
      have hp' : (φ₁ p).1 ^ 2 + (φ₁ p).2 ^ 2 ≤ 1 ^ 2 := hp
      exact ⟨show (φ₁ p).1 ^ 2 + (φ₁ p).2 ^ 2 < (7 / 4 : ℝ) ^ 2 by linarith, hp⟩

  have hK₂_eq : K₂_u = φ₂ ⁻¹' rbgClosedDisk2 1 := by
    ext p
    simp only [K₂_u, hW₂_eq, Set.mem_preimage]
    constructor
    · exact And.right
    · intro hp
      have hp' : (φ₂ p).1 ^ 2 + (φ₂ p).2 ^ 2 ≤ 1 ^ 2 := hp
      exact ⟨show (φ₂ p).1 ^ 2 + (φ₂ p).2 ^ 2 < (7 / 4 : ℝ) ^ 2 by linarith, hp⟩

  have hK₁_closed : IsClosed K₁_u := by
    rw [hK₁_eq]
    exact (isClosed_closedDisk2 1).preimage hφ₁_sm.continuous

  have hK₂_closed : IsClosed K₂_u := by
    rw [hK₂_eq]
    exact (isClosed_closedDisk2 1).preimage hφ₂_sm.continuous

  have hO_bot_open : IsOpen O_bot := hU_bot_open.sdiff hK₁_closed
  have hO_top_open : IsOpen O_top := hU_top_open.sdiff hK₂_closed

  have hK₁_sub_bot : K₁_u ⊆ U_bot := fun _ hp => hW₁_sub_bot hp.1
  have hK₂_sub_top : K₂_u ⊆ U_top := fun _ hp => hW₂_sub_top hp.1

  have hK₁_y : ∀ p ∈ K₁_u, p.2 ≤ -25 / 32 := by
    intro p hp
    rw [hK₁_eq] at hp
    have hp74 : φ₁ p ∈ rbgClosedDisk2 (7 / 4) := by
      have hp' : (φ₁ p).1 ^ 2 + (φ₁ p).2 ^ 2 ≤ 1 ^ 2 := hp
      show (φ₁ p).1 ^ 2 + (φ₁ p).2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2
      linarith
    have h1 := hG₁_y74 (φ₁ p) hp74
    rwa [hG₁φ₁ p] at h1

  have hK₂_y : ∀ p ∈ K₂_u, 25 / 32 ≤ p.2 := by
    intro p hp
    rw [hK₂_eq] at hp
    have hp74 : φ₂ p ∈ rbgClosedDisk2 (7 / 4) := by
      have hp' : (φ₂ p).1 ^ 2 + (φ₂ p).2 ^ 2 ≤ 1 ^ 2 := hp
      show (φ₂ p).1 ^ 2 + (φ₂ p).2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2
      linarith
    have h1 := hG₂_y74 (φ₂ p) hp74
    have h2 : (G₂ (φ₂ p)).2 = -(G₂_raw (φ₂ p)).2 := rfl
    rw [hG₂φ₂ p] at h2
    linarith

  have hCover_eq : U_DB \ (K₁_u ∪ K₂_u) = O_bot ∪ U_mid ∪ O_top := by
    ext p
    constructor
    · rintro ⟨(hp_bot | hp_mid) | hp_top, hp_notK⟩
      · exact Or.inl (Or.inl ⟨hp_bot, fun hk₁ => hp_notK (Or.inl hk₁)⟩)
      · exact Or.inl (Or.inr hp_mid)
      · exact Or.inr ⟨hp_top, fun hk₂ => hp_notK (Or.inr hk₂)⟩
    · rintro ((hp_obot | hp_mid) | hp_otop)
      · refine ⟨Or.inl (Or.inl hp_obot.1), ?_⟩
        rintro (hk₁ | hk₂)
        · exact hp_obot.2 hk₁
        · exact Set.disjoint_left.mp hDisj_bot_top hp_obot.1 (hK₂_sub_top hk₂)
      · refine ⟨Or.inl (Or.inr hp_mid), ?_⟩
        rintro (hk₁ | hk₂)
        · linarith [hp_mid.2.1, hK₁_y p hk₁]
        · linarith [hp_mid.2.2, hK₂_y p hk₂]
      · refine ⟨Or.inr hp_otop.1, ?_⟩
        rintro (hk₁ | hk₂)
        · exact Set.disjoint_left.mp hDisj_bot_top (hK₁_sub_bot hk₁) hp_otop.1
        · exact hp_otop.2 hk₂

  
  have norm_sq_pos_of_ne_zero : ∀ z : ℝ × ℝ, z ≠ (0, 0) → 0 < z.1 ^ 2 + z.2 ^ 2 := by
    intro z hz
    by_contra hle
    have hle' : z.1 ^ 2 + z.2 ^ 2 ≤ 0 := not_lt.mp hle
    have hx2 : z.1 ^ 2 ≤ 0 := by linarith [sq_nonneg z.2]
    have hy2 : z.2 ^ 2 ≤ 0 := by linarith [sq_nonneg z.1]
    have hx0 : z.1 = 0 := sq_eq_zero_iff.mp (le_antisymm hx2 (sq_nonneg z.1))
    have hy0 : z.2 = 0 := sq_eq_zero_iff.mp (le_antisymm hy2 (sq_nonneg z.2))
    exact hz (Prod.ext hx0 hy0)

  have polar_reconstruct :
      ∀ z : ℝ × ℝ, z ≠ (0, 0) →
        (polarRadius z * Real.cos (polarAngle z),
         polarRadius z * Real.sin (polarAngle z)) = z := by
    intro z hz
    have hsq_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := norm_sq_pos_of_ne_zero z hz
    have hr_pos : 0 < polarRadius z := Real.sqrt_pos.mpr hsq_pos
    have hr_sq : polarRadius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (le_of_lt hsq_pos)
    unfold polarAngle
    split_ifs with hx hy hx_neg
    · have hx_ne : z.1 ≠ 0 := ne_of_gt hx
      have h_one_add : 1 + (z.2 / z.1) ^ 2 = (polarRadius z / z.1) ^ 2 := by
        field_simp [hx_ne]
        linarith [hr_sq]
      have h_sqrt : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / z.1 := by
        rw [h_one_add, Real.sqrt_sq (le_of_lt (div_pos hr_pos hx))]
      rw [Real.cos_arctan, Real.sin_arctan, h_sqrt]
      have hr_ne : polarRadius z ≠ 0 := ne_of_gt hr_pos
      ext <;> field_simp [hx_ne, hr_ne]
    · have hy_ne : z.2 ≠ 0 := ne_of_gt hy
      have h_one_add : 1 + (z.1 / z.2) ^ 2 = (polarRadius z / z.2) ^ 2 := by
        field_simp [hy_ne]
        linarith [hr_sq]
      have h_sqrt : Real.sqrt (1 + (z.1 / z.2) ^ 2) = polarRadius z / z.2 := by
        rw [h_one_add, Real.sqrt_sq (le_of_lt (div_pos hr_pos hy))]
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
        Real.sin_arctan, Real.cos_arctan, h_sqrt]
      have hr_ne : polarRadius z ≠ 0 := ne_of_gt hr_pos
      ext <;> field_simp [hy_ne, hr_ne]
    · have hx_ne : z.1 ≠ 0 := ne_of_lt hx_neg
      have hnx_pos : 0 < -z.1 := neg_pos.mpr hx_neg
      have h_one_add : 1 + (z.2 / z.1) ^ 2 = (polarRadius z / (-z.1)) ^ 2 := by
        field_simp [hx_ne]
        linarith [hr_sq]
      have h_sqrt : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / (-z.1) := by
        rw [h_one_add, Real.sqrt_sq (le_of_lt (div_pos hr_pos hnx_pos))]
      have h_comm : Real.pi + Real.arctan (z.2 / z.1) = Real.arctan (z.2 / z.1) + Real.pi :=
        add_comm _ _
      rw [h_comm, Real.cos_add_pi, Real.sin_add_pi, Real.cos_arctan, Real.sin_arctan, h_sqrt]
      have hr_ne : polarRadius z ≠ 0 := ne_of_gt hr_pos
      have hnx_ne : -z.1 ≠ 0 := ne_of_gt hnx_pos
      ext <;> field_simp [hx_ne, hr_ne, hnx_ne]
    · have hx0 : z.1 = 0 := by linarith
      have hy_ne : z.2 ≠ 0 := fun hy0 => hz (Prod.ext hx0 hy0)
      have hy_neg : z.2 < 0 := lt_of_le_of_ne (not_lt.mp hy) hy_ne
      have hr_eq : polarRadius z = -z.2 := by
        unfold polarRadius
        rw [hx0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hy_neg]
      rw [hx0, zero_div, Real.arctan_zero, sub_zero, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_two, Real.sin_pi_div_two, hr_eq]
      ext
      · simp [hx0]
      · simp

  have polar_radius_angle_of_pos :
      ∀ {r : ℝ}, 0 < r → ∀ α : ℝ,
        let z := (r * Real.cos α, r * Real.sin α)
        polarRadius z = r ∧ ∃ k : ℤ, polarAngle z = α + (k : ℝ) * (2 * Real.pi) := by
    intro r hr α
    set z : ℝ × ℝ := (r * Real.cos α, r * Real.sin α)
    have hz_sq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := by
      calc z.1 ^ 2 + z.2 ^ 2 = r ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
        _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq α]
        _ = r ^ 2 := mul_one _
    have hrad : polarRadius z = r := by
      unfold polarRadius
      rw [hz_sq, Real.sqrt_sq (le_of_lt hr)]
    have hz_ne : z ≠ (0, 0) := by
      intro h0
      have : z.1 ^ 2 + z.2 ^ 2 = 0 := by rw [h0]; norm_num
      nlinarith [hr, hz_sq]
    have hrec := polar_reconstruct z hz_ne
    rw [hrad] at hrec
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hcos : Real.cos (polarAngle z) = Real.cos α :=
      mul_left_cancel₀ hr_ne (congrArg Prod.fst hrec)
    have hsin : Real.sin (polarAngle z) = Real.sin α :=
      mul_left_cancel₀ hr_ne (congrArg Prod.snd hrec)
    have hexp : Complex.exp ((polarAngle z : ℂ) * Complex.I) = Complex.exp ((α : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨hrad, k, ?_⟩
    have hk' : (polarAngle z : ℂ) * Complex.I = ((α + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hk]
      push_cast
      ring
    exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hk')

  have per_int :
      ∀ {F : ℝ × (ℝ × ℝ) → R3},
        (∀ θ w, F (θ + 2 * Real.pi, w) = F (θ, w)) →
        ∀ (k : ℤ) (θ : ℝ) (w : ℝ × ℝ), F (θ + (k : ℝ) * (2 * Real.pi), w) = F (θ, w) := by
    intro F hF k
    induction k using Int.induction_on with
    | zero =>
        intro θ w
        simp
    | succ i ih =>
        intro θ w
        have heq : θ + (((i : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (θ + ((i : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
          push_cast
          ring
        rw [heq, hF, ih]
    | pred i ih =>
        intro θ w
        have heq : (θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
            θ + ((-(i : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast
          ring
        calc F (θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi), w)
            = F ((θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi, w) :=
              (hF _ _).symm
          _ = F (θ + ((-(i : ℤ) : ℤ) : ℝ) * (2 * Real.pi), w) := by rw [heq]
          _ = F (θ, w) := ih θ w

  have shift_angle :
      ∀ (θ₀ a : ℝ), ∃ k : ℤ,
        θ₀ - (k : ℝ) * (2 * Real.pi) ∈ Set.Ico a (a + 2 * Real.pi) ∧
        Real.cos (θ₀ - (k : ℝ) * (2 * Real.pi)) = Real.cos θ₀ ∧
        Real.sin (θ₀ - (k : ℝ) * (2 * Real.pi)) = Real.sin θ₀ := by
    intro θ₀ a
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let k : ℤ := Int.floor ((θ₀ - a) / (2 * Real.pi))
    have hk_le : (k : ℝ) * (2 * Real.pi) ≤ θ₀ - a :=
      (le_div_iff₀ h2pi).mp (Int.floor_le ((θ₀ - a) / (2 * Real.pi)))
    have hk_lt : θ₀ - a < ((k : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ₀ - a) / (2 * Real.pi)))
    refine ⟨k, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · have h1 : θ₀ - (k : ℝ) * (2 * Real.pi) = θ₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h1, Real.cos_add_int_mul_two_pi]
    · have h1 : θ₀ - (k : ℝ) * (2 * Real.pi) = θ₀ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h1, Real.sin_add_int_mul_two_pi]

  have hO_bot_polar :
      ∀ p ∈ O_bot,
        φ₁ p ≠ (0, 0) ∧
        polarRadius (φ₁ p) ∈ Set.Ioo (1 : ℝ) (101 / 50) ∧
        p = G₁ (polarRadius (φ₁ p) * Real.cos (polarAngle (φ₁ p)),
                polarRadius (φ₁ p) * Real.sin (polarAngle (φ₁ p))) := by
    intro p ⟨hp_u, hp_notK⟩
    rw [hU_bot_eq] at hp_u
    rw [hK₁_eq] at hp_notK
    have hhi : (φ₁ p).1 ^ 2 + (φ₁ p).2 ^ 2 < (101 / 50 : ℝ) ^ 2 := hp_u
    have hlo : 1 ^ 2 < (φ₁ p).1 ^ 2 + (φ₁ p).2 ^ 2 := lt_of_not_ge hp_notK
    have hne : φ₁ p ≠ (0, 0) := by
      intro h0
      rw [h0] at hlo
      norm_num at hlo
    have hr_nonneg : 0 ≤ polarRadius (φ₁ p) := Real.sqrt_nonneg _
    have hr_sq : polarRadius (φ₁ p) ^ 2 = (φ₁ p).1 ^ 2 + (φ₁ p).2 ^ 2 :=
      Real.sq_sqrt (by linarith)
    refine ⟨hne, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [polar_reconstruct (φ₁ p) hne, hG₁φ₁ p]

  have hO_top_polar :
      ∀ p ∈ O_top,
        φ₂ p ≠ (0, 0) ∧
        polarRadius (φ₂ p) ∈ Set.Ioo (1 : ℝ) (101 / 50) ∧
        p = G₂ (polarRadius (φ₂ p) * Real.cos (polarAngle (φ₂ p)),
                polarRadius (φ₂ p) * Real.sin (polarAngle (φ₂ p))) := by
    intro p ⟨hp_u, hp_notK⟩
    rw [hU_top_eq] at hp_u
    rw [hK₂_eq] at hp_notK
    have hhi : (φ₂ p).1 ^ 2 + (φ₂ p).2 ^ 2 < (101 / 50 : ℝ) ^ 2 := hp_u
    have hlo : 1 ^ 2 < (φ₂ p).1 ^ 2 + (φ₂ p).2 ^ 2 := lt_of_not_ge hp_notK
    have hne : φ₂ p ≠ (0, 0) := by
      intro h0
      rw [h0] at hlo
      norm_num at hlo
    have hr_nonneg : 0 ≤ polarRadius (φ₂ p) := Real.sqrt_nonneg _
    have hr_sq : polarRadius (φ₂ p) ^ 2 = (φ₂ p).1 ^ 2 + (φ₂ p).2 ^ 2 :=
      Real.sq_sqrt (by linarith)
    refine ⟨hne, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [polar_reconstruct (φ₂ p) hne, hG₂φ₂ p]

  
  set Sigma_mid : (ℝ × ℝ) × ℝ → R3 := fun q =>
    β_box (-q.1.1, (q.1.2, (1 / 16) * q.2))
  set Sigma_bot : (ℝ × ℝ) × ℝ → R3 := fun q =>
    τ₁ (polarAngle (φ₁ q.1), (ρ_lobe (polarRadius (φ₁ q.1)), (1 / 2) * q.2))
  set Sigma_top : (ℝ × ℝ) × ℝ → R3 := fun q =>
    τ₂ (ε * polarAngle (φ₂ q.1),
      (1 / 4 + (1 / 8) * ρ_lobe (polarRadius (φ₂ q.1)), (1 / 16) * ε * q.2))
  set Sigma_3D : (ℝ × ℝ) × ℝ → R3 := fun q =>
    if q.1 ∈ U_mid then Sigma_mid q
    else if q.1 ∈ U_bot then Sigma_bot q
    else Sigma_top q

  have hSigma_on_mid :
      ∀ p ∈ U_mid, ∀ z_n : ℝ, Sigma_3D (p, z_n) = Sigma_mid (p, z_n) := by
    intro p hp z_n
    dsimp only [Sigma_3D]
    split_ifs
    rfl

  have hSigma_bot_polar :
      ∀ r₁ : ℝ, 0 < r₁ → ∀ α z_n : ℝ,
        Sigma_bot (G₁ (r₁ * Real.cos α, r₁ * Real.sin α), z_n) =
          τ₁ (α, (ρ_lobe r₁, (1 / 2) * z_n)) := by
    intro r₁ hr₁ α z_n
    dsimp only [Sigma_bot]
    rw [hφ₁G₁]
    obtain ⟨hrad, k, hk⟩ := polar_radius_angle_of_pos hr₁ α
    rw [hrad, hk, per_int hτ₁_per]

  have hSigma_top_polar :
      ∀ r₂ : ℝ, 0 < r₂ → ∀ β z_n : ℝ,
        Sigma_top (G₂ (r₂ * Real.cos β, r₂ * Real.sin β), z_n) =
          τ₂ (ε * β, (1 / 4 + (1 / 8) * ρ_lobe r₂, (1 / 16) * ε * z_n)) := by
    intro r₂ hr₂ β z_n
    dsimp only [Sigma_top]
    rw [hφ₂G₂]
    obtain ⟨hrad, k, hk⟩ := polar_radius_angle_of_pos hr₂ β
    rw [hrad, hk]
    rcases hε with rfl | rfl
    · simp only [one_mul]
      exact per_int hτ₂_per k β _
    · have heq : (-1 : ℝ) * (β + (k : ℝ) * (2 * Real.pi)) =
          -β + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      have heq2 : (-1 : ℝ) * β = -β := by ring
      rw [heq, heq2]
      exact per_int hτ₂_per (-k) (-β) _

  have hSigma_on_bot :
      ∀ p ∈ U_bot, ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        Sigma_3D (p, z_n) = Sigma_bot (p, z_n) := by
    intro p hp_bot z_n hzn
    dsimp only [Sigma_3D]
    split_ifs with hp_mid
    · rw [hU_bot_eq] at hp_bot
      have hG₁_eq : G₁ (φ₁ p) = p := hG₁φ₁ p
      have hx_lt : |(G₁ (φ₁ p)).1| < 9 / 8 := by
        rw [hG₁_eq, abs_lt]
        exact ⟨by linarith [hp_mid.1.1], by linarith [hp_mid.1.2]⟩
      have hy_gt : -19 / 25 < (G₁ (φ₁ p)).2 := by
        rw [hG₁_eq]
        exact hp_mid.2.1
      obtain ⟨r₁, hr₁, α, hα, hz_eq⟩ := hG₁_pre (φ₁ p) hp_bot hx_lt hy_gt
      have hp_eq : p = G₁ (r₁ * Real.cos α, r₁ * Real.sin α) := by
        rw [← hG₁_eq, hz_eq]
      have hp_coord : p = (-α / δ₁, -3 / 4 + (1 / 8) * (r₁ - 2)) := by
        rw [hp_eq]
        exact hG₁_col r₁ ⟨le_of_lt hr₁.1, hr₁.2⟩ α ⟨le_of_lt hα.1, le_of_lt hα.2⟩
      rw [hp_eq, hSigma_bot_polar r₁ (by linarith [hr₁.1]) α z_n,
        hρ_hi r₁ (le_of_lt hr₁.1)]
      have hα_col : α ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁) :=
        ⟨by linarith [hα.1, hδ₁_pos], by linarith [hα.2, hδ₁_pos]⟩
      have hw_disk : (r₁ - 2, (1 / 2) * z_n) ∈ openDisk2 1 := by
        show (r₁ - 2) ^ 2 + ((1 / 2 : ℝ) * z_n) ^ 2 < 1 ^ 2
        have hr_sq : (r₁ - 2) ^ 2 ≤ (2 / 25 : ℝ) ^ 2 := by
          nlinarith [hr₁.1, hr₁.2]
        have hz_sq : ((1 / 2 : ℝ) * z_n) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          nlinarith [hzn.1, hzn.2]
        linarith
      rw [hCol₁ α hα_col (r₁ - 2, (1 / 2) * z_n) hw_disk, ← hp_eq]
      dsimp only [Sigma_mid]
      congr 1
      rw [hp_coord]
      ext <;> simp <;> ring
    · rfl

  have hSigma_on_top :
      ∀ p ∈ U_top, ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        Sigma_3D (p, z_n) = Sigma_top (p, z_n) := by
    intro p hp_top z_n hzn
    have hp_not_bot : p ∉ U_bot := Set.disjoint_right.mp hDisj_bot_top hp_top
    dsimp only [Sigma_3D]
    split_ifs with hp_mid
    · rw [hU_top_eq] at hp_top
      have hG₂_eq : G₂_raw (φ₂ p) = -p := by
        have := hG₂φ₂ p
        change -G₂_raw (φ₂ p) = p at this
        ext
        · have h1 := congrArg Prod.fst this; simp at h1 ⊢; linarith
        · have h2 := congrArg Prod.snd this; simp at h2 ⊢; linarith
      have hx_lt : |(G₂_raw (φ₂ p)).1| < 9 / 8 := by
        rw [hG₂_eq, Prod.fst_neg, abs_neg, abs_lt]
        exact ⟨by linarith [hp_mid.1.1], by linarith [hp_mid.1.2]⟩
      have hy_gt : -19 / 25 < (G₂_raw (φ₂ p)).2 := by
        rw [hG₂_eq, Prod.snd_neg]
        linarith [hp_mid.2.2]
      obtain ⟨r₂, hr₂, β, hβ, hz_eq⟩ := hG₂_pre (φ₂ p) hp_top hx_lt hy_gt
      have hp_eq : p = G₂ (r₂ * Real.cos β, r₂ * Real.sin β) := by
        rw [← hG₂φ₂ p, hz_eq]
      have hp_coord : p = (β / δ₂, 3 / 4 - (1 / 8) * (r₂ - 2)) := by
        rw [hp_eq]
        change -G₂_raw (r₂ * Real.cos β, r₂ * Real.sin β) = _
        rw [hG₂_col r₂ ⟨le_of_lt hr₂.1, hr₂.2⟩ β ⟨le_of_lt hβ.1, le_of_lt hβ.2⟩]
        ext <;> simp <;> ring
      rw [hp_eq, hSigma_top_polar r₂ (by linarith [hr₂.1]) β z_n,
        hρ_hi r₂ (le_of_lt hr₂.1)]
      have hβ_col : β ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂) :=
        ⟨by linarith [hβ.1, hδ₂_pos], by linarith [hβ.2, hδ₂_pos]⟩
      have hw_disk : (r₂ - 2, (1 / 2) * z_n) ∈ openDisk2 1 := by
        show (r₂ - 2) ^ 2 + ((1 / 2 : ℝ) * z_n) ^ 2 < 1 ^ 2
        have hr_sq : (r₂ - 2) ^ 2 ≤ (2 / 25 : ℝ) ^ 2 := by
          nlinarith [hr₂.1, hr₂.2]
        have hz_sq : ((1 / 2 : ℝ) * z_n) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          nlinarith [hzn.1, hzn.2]
        linarith
      have hcol_app := hCol₂ β hβ_col (r₂ - 2, (1 / 2) * z_n) hw_disk
      have hw_eq :
          (1 / 4 + (1 / 8) * (r₂ - 2), (1 / 16) * ε * z_n) =
            (1 / 4 + (1 / 8) * (r₂ - 2, (1 / 2) * z_n).1,
             (1 / 8) * ε * (r₂ - 2, (1 / 2) * z_n).2) := by
        ext
        · simp
        · simp; ring
      rw [hw_eq, hcol_app, ← hp_eq]
      dsimp only [Sigma_mid]
      congr 1
      rw [hp_coord]
      ext <;> simp <;> ring
    · rfl

  have hEval_bot :
      ∀ r₁ ∈ Set.Ioo (1 : ℝ) (101 / 50), ∀ α : ℝ,
        ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          Sigma_3D (G₁ (r₁ * Real.cos α, r₁ * Real.sin α), z_n) =
            τ₁ (α, (ρ_lobe r₁, (1 / 2) * z_n)) := by
    intro r₁ hr₁ α z_n hzn
    have hz_in : (r₁ * Real.cos α, r₁ * Real.sin α) ∈ openDisk2 (101 / 50) := by
      show (r₁ * Real.cos α) ^ 2 + (r₁ * Real.sin α) ^ 2 < (101 / 50 : ℝ) ^ 2
      have hcs : (r₁ * Real.cos α) ^ 2 + (r₁ * Real.sin α) ^ 2 = r₁ ^ 2 := by
        calc (r₁ * Real.cos α) ^ 2 + (r₁ * Real.sin α) ^ 2
            = r₁ ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
          _ = r₁ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq α]
          _ = r₁ ^ 2 := mul_one _
      rw [hcs]
      nlinarith [hr₁.1, hr₁.2]
    have hp_bot : G₁ (r₁ * Real.cos α, r₁ * Real.sin α) ∈ U_bot := ⟨_, hz_in, rfl⟩
    rw [hSigma_on_bot _ hp_bot z_n hzn]
    exact hSigma_bot_polar r₁ (by linarith [hr₁.1]) α z_n

  have hEval_top :
      ∀ r₂ ∈ Set.Ioo (1 : ℝ) (101 / 50), ∀ β : ℝ,
        ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          Sigma_3D (G₂ (r₂ * Real.cos β, r₂ * Real.sin β), z_n) =
            τ₂ (ε * β, (1 / 4 + (1 / 8) * ρ_lobe r₂, (1 / 16) * ε * z_n)) := by
    intro r₂ hr₂ β z_n hzn
    have hz_in : (r₂ * Real.cos β, r₂ * Real.sin β) ∈ openDisk2 (101 / 50) := by
      show (r₂ * Real.cos β) ^ 2 + (r₂ * Real.sin β) ^ 2 < (101 / 50 : ℝ) ^ 2
      have hcs : (r₂ * Real.cos β) ^ 2 + (r₂ * Real.sin β) ^ 2 = r₂ ^ 2 := by
        calc (r₂ * Real.cos β) ^ 2 + (r₂ * Real.sin β) ^ 2
            = r₂ ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) := by ring
          _ = r₂ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq β]
          _ = r₂ ^ 2 := mul_one _
      rw [hcs]
      nlinarith [hr₂.1, hr₂.2]
    have hp_top : G₂ (r₂ * Real.cos β, r₂ * Real.sin β) ∈ U_top := ⟨_, hz_in, rfl⟩
    rw [hSigma_on_top _ hp_top z_n hzn]
    exact hSigma_top_polar r₂ (by linarith [hr₂.1]) β z_n

  have hBot_fiber_disk :
      ∀ r₁ ∈ Set.Ioo (1 : ℝ) (101 / 50), ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        (ρ_lobe r₁, (1 / 2) * z_n) ∈ rbgClosedDisk2 (1 / 2) ∧
        (ρ_lobe r₁, (1 / 2) * z_n) ∈ openDisk2 1 := by
    intro r₁ hr₁ z_n hzn
    have hρ_b : |ρ_lobe r₁| ≤ 17 / 80 := hρ_abs r₁ hr₁
    have hρ_sq : (ρ_lobe r₁) ^ 2 ≤ (17 / 80 : ℝ) ^ 2 := by
      rw [abs_le] at hρ_b
      nlinarith
    have hz_sq : ((1 / 2 : ℝ) * z_n) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      nlinarith [hzn.1, hzn.2]
    exact ⟨show (ρ_lobe r₁) ^ 2 + ((1 / 2 : ℝ) * z_n) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 by linarith,
           show (ρ_lobe r₁) ^ 2 + ((1 / 2 : ℝ) * z_n) ^ 2 < 1 ^ 2 by linarith⟩

  have hTop_fiber_disk :
      ∀ r₂ ∈ Set.Ioo (1 : ℝ) (101 / 50), ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        (1 / 4 + (1 / 8) * ρ_lobe r₂, (1 / 16) * ε * z_n) ∈ rbgDiskShift2 (1 / 4) (1 / 16) ∧
        (1 / 4 + (1 / 8) * ρ_lobe r₂, (1 / 16) * ε * z_n) ∈ openDisk2 1 := by
    intro r₂ hr₂ z_n hzn
    have hρ_b : |ρ_lobe r₂| ≤ 17 / 80 := hρ_abs r₂ hr₂
    rw [abs_le] at hρ_b
    have hρ_sq : (ρ_lobe r₂) ^ 2 ≤ (17 / 80 : ℝ) ^ 2 := by nlinarith
    have hz_sq : z_n ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hzn.1, hzn.2]
    have hshift :
        (1 / 4 + (1 / 8) * ρ_lobe r₂ - 1 / 4) ^ 2 + ((1 / 16) * ε * z_n) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      have heq : ((1 / 16 : ℝ) * ε * z_n) ^ 2 = (1 / 256 : ℝ) * z_n ^ 2 := by
        calc ((1 / 16 : ℝ) * ε * z_n) ^ 2 = (1 / 256 : ℝ) * ε ^ 2 * z_n ^ 2 := by ring
          _ = (1 / 256 : ℝ) * z_n ^ 2 := by rw [hε_sq]; ring
      nlinarith
    have hopen :
        (1 / 4 + (1 / 8) * ρ_lobe r₂) ^ 2 + ((1 / 16) * ε * z_n) ^ 2 < 1 ^ 2 := by
      have h1 : (1 / 4 + (1 / 8) * ρ_lobe r₂) ^ 2 ≤ (177 / 640 : ℝ) ^ 2 := by nlinarith
      nlinarith [hshift]
    exact ⟨hshift, hopen⟩

  set D_3D : Set ((ℝ × ℝ) × ℝ) :=
    Set.prod (U_DB \ (K₁_u ∪ K₂_u)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2))

  have hCore_mem : ∀ q ∈ D_3D, Sigma_3D q ∈ rbgBandCore3 τ₁ τ₂ β_box := by
    rintro ⟨p, z_n⟩ ⟨hp, hzn⟩
    rw [hCover_eq] at hp
    rcases hp with (hp_obot | hp_mid) | hp_otop
    · obtain ⟨_, hr₁, hp_eq⟩ := hO_bot_polar p hp_obot
      obtain ⟨k, hk_mem, _, _⟩ := shift_angle (polarAngle (φ₁ p)) 0
      set θ₁ := polarAngle (φ₁ p) - (k : ℝ) * (2 * Real.pi)
      rw [hSigma_on_bot p hp_obot.1 z_n hzn]
      dsimp only [Sigma_bot]
      have hper1 : τ₁ (polarAngle (φ₁ p), (ρ_lobe (polarRadius (φ₁ p)), (1 / 2) * z_n)) =
          τ₁ (θ₁, (ρ_lobe (polarRadius (φ₁ p)), (1 / 2) * z_n)) := by
        have : polarAngle (φ₁ p) = θ₁ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₁]; ring
        rw [this, per_int hτ₁_per]
      rw [hper1]
      exact Or.inl (Or.inl ⟨(θ₁, _),
        ⟨⟨hk_mem.1, le_of_lt (by linarith [hk_mem.2])⟩, (hBot_fiber_disk _ hr₁ z_n hzn).1⟩, rfl⟩)
    · rw [hSigma_on_mid p hp_mid z_n]
      exact Or.inr ⟨(-p.1, (p.2, (1 / 16) * z_n)),
        ⟨⟨by linarith [hp_mid.1.2], by linarith [hp_mid.1.1]⟩,
         ⟨by linarith [hp_mid.2.1], by linarith [hp_mid.2.2]⟩,
         ⟨by linarith [hzn.1], by linarith [hzn.2]⟩⟩, rfl⟩
    · obtain ⟨_, hr₂, _⟩ := hO_top_polar p hp_otop
      obtain ⟨k, hk_mem, _, _⟩ := shift_angle (ε * polarAngle (φ₂ p)) 0
      set θ₂ := ε * polarAngle (φ₂ p) - (k : ℝ) * (2 * Real.pi)
      rw [hSigma_on_top p hp_otop.1 z_n hzn]
      dsimp only [Sigma_top]
      have hper2 :
          τ₂ (ε * polarAngle (φ₂ p),
            (1 / 4 + (1 / 8) * ρ_lobe (polarRadius (φ₂ p)), (1 / 16) * ε * z_n)) =
          τ₂ (θ₂, (1 / 4 + (1 / 8) * ρ_lobe (polarRadius (φ₂ p)), (1 / 16) * ε * z_n)) := by
        have : ε * polarAngle (φ₂ p) = θ₂ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₂]; ring
        rw [this, per_int hτ₂_per]
      rw [hper2]
      exact Or.inl (Or.inr ⟨(θ₂, _),
        ⟨⟨hk_mem.1, le_of_lt (by linarith [hk_mem.2])⟩, (hTop_fiber_disk _ hr₂ z_n hzn).1⟩, rfl⟩)

  
  have contDiffAt_polar_comp :
      ∀ (F : ℝ × (ℝ × ℝ) → R3) (c : ℝ) (q₀ : (ℝ × ℝ) × ℝ),
        ContDiff ℝ (⊤ : ℕ∞) F →
        (∀ θ w, F (θ + 2 * Real.pi, w) = F (θ, w)) →
        q₀.1 ≠ (0, 0) →
        ContDiffAt ℝ (⊤ : ℕ∞)
          (fun q : (ℝ × ℝ) × ℝ => F (polarAngle q.1, (ρ_lobe (polarRadius q.1), c * q.2))) q₀ := by
    intro F c q₀ hF hF_per hq₀
    have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => q.1.1) := contDiff_fst.comp contDiff_fst
    have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => q.1.2) := contDiff_snd.comp contDiff_fst
    have hc3 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => q.2) := contDiff_snd
    have hradSq_pos : 0 < q₀.1.1 ^ 2 + q₀.1.2 ^ 2 := norm_sq_pos_of_ne_zero q₀.1 hq₀
    have hrad_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => polarRadius q.1) q₀ :=
      (((hc1.pow 2).add (hc2.pow 2)).contDiffAt).sqrt (ne_of_gt hradSq_pos)
    have hw_cd : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : (ℝ × ℝ) × ℝ => (ρ_lobe (polarRadius q.1), c * q.2)) q₀ :=
      (hρ_sm.contDiffAt.comp q₀ hrad_cd).prodMk ((contDiff_const.mul hc3).contDiffAt)
    have hxy_ne : q₀.1.1 ≠ 0 ∨ q₀.1.2 ≠ 0 := by
      by_contra h
      exact hq₀ (Prod.ext (not_not.mp (not_or.mp h).1) (not_not.mp (not_or.mp h).2))
    rcases hxy_ne with hx_ne | hy_ne
    · rcases lt_or_gt_of_ne hx_ne with hx_lt | hx_gt
      · 
        have hθ_cd : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun q : (ℝ × ℝ) × ℝ => Real.pi + Real.arctan (q.1.2 / q.1.1)) q₀ :=
          contDiffAt_const.add (ContDiffAt.arctan (hc2.contDiffAt.div hc1.contDiffAt hx_ne))
        have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun q : (ℝ × ℝ) × ℝ =>
              F (Real.pi + Real.arctan (q.1.2 / q.1.1), (ρ_lobe (polarRadius q.1), c * q.2))) q₀ :=
          hF.contDiffAt.comp q₀ (hθ_cd.prodMk hw_cd)
        refine hcomp_cd.congr_of_eventuallyEq ?_
        have hU_open : IsOpen {q : (ℝ × ℝ) × ℝ | q.1.1 < 0} :=
          isOpen_lt (continuous_fst.comp continuous_fst) continuous_const
        filter_upwards [hU_open.mem_nhds hx_lt] with q hq
        congr 1; congr 1
        have hq' : q.1.1 < 0 := hq
        have hq_not_pos : ¬ 0 < q.1.1 := by linarith
        unfold polarAngle
        split_ifs with hy_pos
        · have hu_neg : q.1.1 / q.1.2 < 0 := div_neg_of_neg_of_pos hq' hy_pos
          have hinv := Real.arctan_inv_of_neg hu_neg
          rw [inv_div] at hinv
          linarith
        · rfl
      · 
        have hθ_cd : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun q : (ℝ × ℝ) × ℝ => Real.arctan (q.1.2 / q.1.1)) q₀ :=
          ContDiffAt.arctan (hc2.contDiffAt.div hc1.contDiffAt hx_ne)
        have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun q : (ℝ × ℝ) × ℝ =>
              F (Real.arctan (q.1.2 / q.1.1), (ρ_lobe (polarRadius q.1), c * q.2))) q₀ :=
          hF.contDiffAt.comp q₀ (hθ_cd.prodMk hw_cd)
        refine hcomp_cd.congr_of_eventuallyEq ?_
        have hU_open : IsOpen {q : (ℝ × ℝ) × ℝ | 0 < q.1.1} :=
          isOpen_lt continuous_const (continuous_fst.comp continuous_fst)
        filter_upwards [hU_open.mem_nhds hx_gt] with q hq
        have hq' : 0 < q.1.1 := hq
        congr 1; congr 1
        unfold polarAngle
        split_ifs
        rfl
    · rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt
      · 
        have hθ_cd : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun q : (ℝ × ℝ) × ℝ => -(Real.pi / 2) - Real.arctan (q.1.1 / q.1.2)) q₀ :=
          contDiffAt_const.sub (ContDiffAt.arctan (hc1.contDiffAt.div hc2.contDiffAt hy_ne))
        have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun q : (ℝ × ℝ) × ℝ =>
              F (-(Real.pi / 2) - Real.arctan (q.1.1 / q.1.2),
                 (ρ_lobe (polarRadius q.1), c * q.2))) q₀ :=
          hF.contDiffAt.comp q₀ (hθ_cd.prodMk hw_cd)
        refine hcomp_cd.congr_of_eventuallyEq ?_
        have hU_open : IsOpen {q : (ℝ × ℝ) × ℝ | q.1.2 < 0} :=
          isOpen_lt (continuous_snd.comp continuous_fst) continuous_const
        filter_upwards [hU_open.mem_nhds hy_lt] with q hq
        have hq' : q.1.2 < 0 := hq
        unfold polarAngle
        split_ifs with hx_pos hy_pos hx_neg
        · have hu_neg : q.1.1 / q.1.2 < 0 := div_neg_of_pos_of_neg hx_pos hq'
          have hinv := Real.arctan_inv_of_neg hu_neg
          rw [inv_div] at hinv
          rw [hinv]
        · exfalso; linarith
        · have hu_pos : 0 < q.1.1 / q.1.2 := div_pos_of_neg_of_neg hx_neg hq'
          have hinv := Real.arctan_inv_of_pos hu_pos
          rw [inv_div] at hinv
          have h2pi_eq : Real.pi + Real.arctan (q.1.2 / q.1.1) =
              (-(Real.pi / 2) - Real.arctan (q.1.1 / q.1.2)) + 2 * Real.pi := by
            linarith
          rw [h2pi_eq, hF_per]
        · rfl
      · 
        have hθ_cd : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun q : (ℝ × ℝ) × ℝ => Real.pi / 2 - Real.arctan (q.1.1 / q.1.2)) q₀ :=
          contDiffAt_const.sub (ContDiffAt.arctan (hc1.contDiffAt.div hc2.contDiffAt hy_ne))
        have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun q : (ℝ × ℝ) × ℝ =>
              F (Real.pi / 2 - Real.arctan (q.1.1 / q.1.2),
                 (ρ_lobe (polarRadius q.1), c * q.2))) q₀ :=
          hF.contDiffAt.comp q₀ (hθ_cd.prodMk hw_cd)
        refine hcomp_cd.congr_of_eventuallyEq ?_
        have hU_open : IsOpen {q : (ℝ × ℝ) × ℝ | 0 < q.1.2} :=
          isOpen_lt continuous_const (continuous_snd.comp continuous_fst)
        filter_upwards [hU_open.mem_nhds hy_gt] with q hq
        have hq' : 0 < q.1.2 := hq
        congr 1; congr 1
        unfold polarAngle
        split_ifs with hx_pos
        · have hu_pos : 0 < q.1.1 / q.1.2 := div_pos hx_pos hq'
          have hinv := Real.arctan_inv_of_pos hu_pos
          rw [inv_div] at hinv
          exact hinv
        · rfl

  have hD_3D_open : IsOpen D_3D :=
    (hU_DB_open.sdiff (hK₁_closed.union hK₂_closed)).prod isOpen_Ioo

  have hSigma_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Sigma_3D D_3D := by
    rw [hD_3D_open.contDiffOn_iff]
    rintro ⟨p, z_n⟩ ⟨hp, hzn⟩
    rw [hCover_eq] at hp
    rcases hp with (hp_obot | hp_mid) | hp_otop
    · obtain ⟨hne₁, _, _⟩ := hO_bot_polar p hp_obot
      let M₁ : (ℝ × ℝ) × ℝ → R3 :=
        fun u => τ₁ (polarAngle u.1, (ρ_lobe (polarRadius u.1), (1 / 2) * u.2))
      have hM₁ : ContDiffAt ℝ (⊤ : ℕ∞) M₁ (φ₁ p, z_n) :=
        contDiffAt_polar_comp τ₁ (1 / 2) (φ₁ p, z_n) hτ₁_sm hτ₁_per hne₁
      have hφ₁_prod : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => (φ₁ q.1, q.2)) :=
        (hφ₁_sm.comp contDiff_fst).prodMk contDiff_snd
      have hbot_cd : ContDiffAt ℝ (⊤ : ℕ∞)
          (M₁ ∘ fun q : (ℝ × ℝ) × ℝ => (φ₁ q.1, q.2)) (p, z_n) :=
        ContDiffAt.comp (p, z_n) hM₁ hφ₁_prod.contDiffAt
      refine hbot_cd.congr_of_eventuallyEq ?_
      filter_upwards [(hO_bot_open.prod isOpen_Ioo).mem_nhds ⟨hp_obot, hzn⟩] with q hq
      exact hSigma_on_bot q.1 hq.1.1 q.2 hq.2
    · have hmid_sm : ContDiff ℝ (⊤ : ℕ∞) Sigma_mid :=
        hβ_sm.comp ((contDiff_fst.comp contDiff_fst).neg.prodMk
          ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)))
      refine hmid_sm.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hU_mid_open.prod isOpen_Ioo).mem_nhds ⟨hp_mid, hzn⟩] with q hq
      exact hSigma_on_mid q.1 hq.1 q.2
    · obtain ⟨hne₂, _, _⟩ := hO_top_polar p hp_otop
      let F₂ : ℝ × (ℝ × ℝ) → R3 :=
        fun x => τ₂ (ε * x.1, (1 / 4 + (1 / 8) * x.2.1, x.2.2))
      have hF₂_sm : ContDiff ℝ (⊤ : ℕ∞) F₂ :=
        hτ₂_sm.comp ((contDiff_const.mul contDiff_fst).prodMk
          ((contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).prodMk
            (contDiff_snd.comp contDiff_snd)))
      have hF₂_per : ∀ θ w, F₂ (θ + 2 * Real.pi, w) = F₂ (θ, w) := by
        intro θ w
        dsimp only [F₂]
        rcases hε with rfl | rfl
        · simp only [one_mul]
          exact hτ₂_per θ _
        · have heq : (-1 : ℝ) * θ = ((-1 : ℝ) * (θ + 2 * Real.pi)) + 2 * Real.pi := by ring
          rw [heq, hτ₂_per]
      let M₂ : (ℝ × ℝ) × ℝ → R3 :=
        fun u => F₂ (polarAngle u.1, (ρ_lobe (polarRadius u.1), ((1 / 16) * ε) * u.2))
      have hM₂ : ContDiffAt ℝ (⊤ : ℕ∞) M₂ (φ₂ p, z_n) :=
        contDiffAt_polar_comp F₂ ((1 / 16) * ε) (φ₂ p, z_n) hF₂_sm hF₂_per hne₂
      have hφ₂_prod : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ => (φ₂ q.1, q.2)) :=
        (hφ₂_sm.comp contDiff_fst).prodMk contDiff_snd
      have htop_cd : ContDiffAt ℝ (⊤ : ℕ∞)
          (M₂ ∘ fun q : (ℝ × ℝ) × ℝ => (φ₂ q.1, q.2)) (p, z_n) :=
        ContDiffAt.comp (p, z_n) hM₂ hφ₂_prod.contDiffAt
      refine htop_cd.congr_of_eventuallyEq ?_
      filter_upwards [(hO_top_open.prod isOpen_Ioo).mem_nhds ⟨hp_otop, hzn⟩] with q hq
      exact hSigma_on_top q.1 hq.1.1 q.2 hq.2

  have hSigma_diff : ∀ q ∈ D_3D, DifferentiableAt ℝ Sigma_3D q := by
    intro q hq
    exact (hSigma_smooth.contDiffAt (hD_3D_open.mem_nhds hq)).differentiableAt (by simp)

  
  have bijective_of_det3Vec_ne :
      ∀ L : ((ℝ × ℝ) × ℝ) →L[ℝ] R3,
        det3Vec (L ((1, 0), 0)) (L ((0, 1), 0)) (L ((0, 0), 1)) ≠ 0 →
        Function.Bijective L := by
    intro L hd
    set u := L ((1, 0), 0)
    set v := L ((0, 1), 0)
    set w := L ((0, 0), 1)
    set d := det3Vec u v w
    have hL_eq : ∀ q : (ℝ × ℝ) × ℝ, L q = q.1.1 • u + q.1.2 • v + q.2 • w := by
      intro q
      have hq : q =
          q.1.1 • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) +
          q.1.2 • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) +
          q.2 • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hq]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
    let M : R3 → (ℝ × ℝ) × ℝ := fun y =>
      (((y 0 * (v 1 * w 2 - v 2 * w 1) + y 1 * (v 2 * w 0 - v 0 * w 2) + y 2 * (v 0 * w 1 - v 1 * w 0)) / d,
        (y 0 * (w 1 * u 2 - w 2 * u 1) + y 1 * (w 2 * u 0 - w 0 * u 2) + y 2 * (w 0 * u 1 - w 1 * u 0)) / d),
       (y 0 * (u 1 * v 2 - u 2 * v 1) + y 1 * (u 2 * v 0 - u 0 * v 2) + y 2 * (u 0 * v 1 - u 1 * v 0)) / d)
    have hLeft : Function.LeftInverse M L := by
      intro q
      have h0 : (L q) 0 = q.1.1 * u 0 + q.1.2 * v 0 + q.2 * w 0 := by rw [hL_eq]; simp
      have h1 : (L q) 1 = q.1.1 * u 1 + q.1.2 * v 1 + q.2 * w 1 := by rw [hL_eq]; simp
      have h2 : (L q) 2 = q.1.1 * u 2 + q.1.2 * v 2 + q.2 * w 2 := by rw [hL_eq]; simp
      ext
      · dsimp only [M]; rw [h0, h1, h2, div_eq_iff hd]; dsimp only [d, det3Vec]; ring
      · dsimp only [M]; rw [h0, h1, h2, div_eq_iff hd]; dsimp only [d, det3Vec]; ring
      · dsimp only [M]; rw [h0, h1, h2, div_eq_iff hd]; dsimp only [d, det3Vec]; ring
    have hRight : Function.RightInverse M L := by
      intro y
      rw [hL_eq (M y)]
      ext i
      fin_cases i
      · change ((M y).1.1 • u + (M y).1.2 • v + (M y).2 • w) 0 = y 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, M]
        field_simp [hd]; dsimp only [d, det3Vec]; ring
      · change ((M y).1.1 • u + (M y).1.2 • v + (M y).2 • w) 1 = y 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, M]
        field_simp [hd]; dsimp only [d, det3Vec]; ring
      · change ((M y).1.1 • u + (M y).1.2 • v + (M y).2 • w) 2 = y 2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, M]
        field_simp [hd]; dsimp only [d, det3Vec]; ring
    exact ⟨hLeft.injective, hRight.surjective⟩

  have det2Linear_comp :
      ∀ (B₁ B₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
        det2Linear (B₁.comp B₂) = det2Linear B₁ * det2Linear B₂ := by
    intro B₁ B₂
    have h2 : ∀ v : ℝ × ℝ, B₂ v = v.1 • B₂ (1, 0) + v.2 • B₂ (0, 1) := by
      intro v
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
    have h1 : ∀ v : ℝ × ℝ, B₁ v = v.1 • B₁ (1, 0) + v.2 • B₁ (0, 1) := by
      intro v
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
    unfold det2Linear
    simp only [ContinuousLinearMap.comp_apply]
    rw [h1 (B₂ (1, 0)), h1 (B₂ (0, 1))]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

  have det3Vec_comp_prod :
      ∀ (A : ((ℝ × ℝ) × ℝ) →L[ℝ] R3) (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
        let E := (B.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
                   (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
        let C := A.comp E
        det3Vec (C ((1, 0), 0)) (C ((0, 1), 0)) (C ((0, 0), 1)) =
          det2Linear B * det3Vec (A ((1, 0), 0)) (A ((0, 1), 0)) (A ((0, 0), 1)) := by
    intro A B E C
    have hA2 : ∀ v : ℝ × ℝ, A (v, 0) = v.1 • A ((1, 0), 0) + v.2 • A ((0, 1), 0) := by
      intro v
      have hv : (v, (0 : ℝ)) =
          v.1 • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) + v.2 • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) := by
        ext <;> simp
      rw [hv, map_add, map_smul, map_smul]
    have hC1 : C ((1, 0), 0) = (B (1, 0)).1 • A ((1, 0), 0) + (B (1, 0)).2 • A ((0, 1), 0) := by
      change A (B (1, 0), 0) = _
      exact hA2 (B (1, 0))
    have hC2 : C ((0, 1), 0) = (B (0, 1)).1 • A ((1, 0), 0) + (B (0, 1), 0).1.2 • A ((0, 1), 0) := by
      change A (B (0, 1), 0) = _
      exact hA2 (B (0, 1))
    have hC3 : C ((0, 0), 1) = A ((0, 0), 1) := by
      change A (B (0, 0), 1) = _
      have h00 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
      rw [h00, map_zero]
    rw [hC1, hC2, hC3]
    unfold det3Vec det2Linear
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have det3Vec_scale :
      ∀ (a b c : ℝ) (u v w : R3),
        det3Vec (a • u) (b • v) (c • w) = (a * b * c) * det3Vec u v w := by
    intro a b c u v w
    unfold det3Vec
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

  have det3Vec_swap_scale :
      ∀ (a b c : ℝ) (u v w : R3),
        det3Vec (a • v) (b • u) (c • w) = -(a * b * c) * det3Vec u v w := by
    intro a b c u v w
    unfold det3Vec
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

  set polarMap : ℝ × ℝ → ℝ × ℝ := fun w => (w.1 * Real.cos w.2, w.1 * Real.sin w.2)

  have hasFDerivAt_polar :
      ∀ (r θ : ℝ), ∃ L_pol : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
        HasFDerivAt polarMap L_pol (r, θ) ∧ det2Linear L_pol = r := by
    intro r θ
    have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, θ) :=
      hasFDerivAt_fst
    have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) :=
      hasFDerivAt_snd
    have hcos := HasDerivAt.comp_hasFDerivAt (r, θ) (Real.hasDerivAt_cos θ) hsnd
    have hsin := HasDerivAt.comp_hasFDerivAt (r, θ) (Real.hasDerivAt_sin θ) hsnd
    have hf1 := hfst.mul hcos
    have hf2 := hfst.mul hsin
    have hpol := hf1.prodMk hf2
    refine ⟨_, hpol, ?_⟩
    unfold det2Linear
    simp
    linear_combination r * Real.cos_sq_add_sin_sq θ

  have hSigma_det_neg :
      ∀ q ∈ D_3D,
        det3Vec (fderiv ℝ Sigma_3D q ((1, 0), 0))
                (fderiv ℝ Sigma_3D q ((0, 1), 0))
                (fderiv ℝ Sigma_3D q ((0, 0), 1)) < 0 := by
    rintro ⟨p, z_n⟩ hq
    have hDiff_q : DifferentiableAt ℝ Sigma_3D (p, z_n) := hSigma_diff (p, z_n) hq
    rcases hq with ⟨hp, hzn⟩
    have hzn' : -1 / 2 < z_n ∧ z_n < 1 / 2 := hzn
    rw [hCover_eq] at hp
    rcases hp with (hp_obot | hp_mid) | hp_otop
    · 
      obtain ⟨_, hr₁, hp_eq⟩ := hO_bot_polar p hp_obot
      set r₁ := polarRadius (φ₁ p)
      set α := polarAngle (φ₁ p)
      set z₀ := polarMap (r₁, α)
      obtain ⟨L_pol, hfd_pol, hdet_pol⟩ := hasFDerivAt_polar r₁ α
      have hfd_G₁ : HasFDerivAt G₁ (fderiv ℝ G₁ z₀) z₀ :=
        (hG₁_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      set L_P₁ := (fderiv ℝ G₁ z₀).comp L_pol
      have hfd_P₁ : HasFDerivAt (G₁ ∘ polarMap) L_P₁ (r₁, α) :=
        HasFDerivAt.comp (r₁, α) hfd_G₁ hfd_pol
      have hdet_P₁ : 0 < det2Linear L_P₁ := by
        rw [det2Linear_comp, hdet_pol]
        exact mul_pos (hG₁_fderiv z₀).1 (by linarith [hr₁.1])
      set Ψ₁ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun u => (G₁ (polarMap u.1), u.2)
      set L_Ψ₁ := (L_P₁.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
                     (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
      set u₀ : (ℝ × ℝ) × ℝ := ((r₁, α), z_n)
      have hΨ₁_u₀ : Ψ₁ u₀ = (p, z_n) := Prod.ext hp_eq.symm rfl
      have hfst_u₁ : HasFDerivAt (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ)
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) u₀ := hasFDerivAt_fst
      have hsnd_u₁ : HasFDerivAt (Prod.snd : (ℝ × ℝ) × ℝ → ℝ)
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) u₀ := hasFDerivAt_snd
      have hfd_P₁_fst := HasFDerivAt.comp u₀ hfd_P₁ hfst_u₁
      have hfd_Ψ₁ : HasFDerivAt Ψ₁ L_Ψ₁ u₀ := hfd_P₁_fst.prodMk hsnd_u₁
      have hfd_lhs : HasFDerivAt (Sigma_3D ∘ Ψ₁) ((fderiv ℝ Sigma_3D (p, z_n)).comp L_Ψ₁) u₀ := by
        have h1 : HasFDerivAt Sigma_3D (fderiv ℝ Sigma_3D (p, z_n)) (Ψ₁ u₀) := by
          rw [hΨ₁_u₀]
          exact hDiff_q.hasFDerivAt
        exact h1.comp u₀ hfd_Ψ₁
      set g₁ : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) := fun u => (u.1.2, (ρ_lobe u.1.1, (1 / 2) * u.2))
      have hfd_ρ₁ : HasFDerivAt (fun u : (ℝ × ℝ) × ℝ => ρ_lobe u.1.1)
          ((deriv ρ_lobe r₁) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))) u₀ :=
        ((hρ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).comp_hasFDerivAt u₀
          (hasFDerivAt_fst.comp u₀ hfst_u₁)
      set L_g₁ : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
          (((deriv ρ_lobe r₁) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))).prod
            ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ))
      have hfd_g₁ : HasFDerivAt g₁ L_g₁ u₀ :=
        (hasFDerivAt_snd.comp u₀ hfst_u₁).prodMk
          (hfd_ρ₁.prodMk (hsnd_u₁.const_mul (1 / 2 : ℝ)))
      have hfd_τ₁ : HasFDerivAt τ₁ (fderiv ℝ τ₁ (g₁ u₀)) (g₁ u₀) :=
        (hτ₁_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hfd_rhs := hfd_τ₁.comp u₀ hfd_g₁
      have hev : (Sigma_3D ∘ Ψ₁) =ᶠ[nhds u₀] (τ₁ ∘ g₁) := by
        have hU_open : IsOpen ((Set.Ioo (1 : ℝ) (101 / 50) ×ˢ (Set.univ : Set ℝ)) ×ˢ
            Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
          (isOpen_Ioo.prod isOpen_univ).prod isOpen_Ioo
        filter_upwards [hU_open.mem_nhds ⟨⟨hr₁, trivial⟩, hzn'⟩] with u hu
        exact hEval_bot u.1.1 hu.1.1 u.1.2 u.2 hu.2
      have hL_eq : (fderiv ℝ Sigma_3D (p, z_n)).comp L_Ψ₁ =
          (fderiv ℝ τ₁ (g₁ u₀)).comp L_g₁ :=
        ((Filter.EventuallyEq.hasFDerivAt_iff hev).mp hfd_lhs).unique hfd_rhs
      have hmul := det3Vec_comp_prod (fderiv ℝ Sigma_3D (p, z_n)) L_P₁
      change det3Vec (((fderiv ℝ Sigma_3D (p, z_n)).comp L_Ψ₁) ((1, 0), 0))
               (((fderiv ℝ Sigma_3D (p, z_n)).comp L_Ψ₁) ((0, 1), 0))
               (((fderiv ℝ Sigma_3D (p, z_n)).comp L_Ψ₁) ((0, 0), 1)) = _ at hmul
      rw [hL_eq] at hmul
      set L_τ₁ := fderiv ℝ τ₁ (g₁ u₀)
      have hcol1 : ((L_τ₁.comp L_g₁) ((1, 0), 0) : R3) = (deriv ρ_lobe r₁) • L_τ₁ (0, (1, 0)) := by
        change L_τ₁ (0, (deriv ρ_lobe r₁ * 1, (1 / 2) * 0)) = _
        have : ((0 : ℝ), (deriv ρ_lobe r₁ * 1, (1 / 2 : ℝ) * 0)) =
            (deriv ρ_lobe r₁) • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by ext <;> simp
        rw [this, map_smul]
      have hcol2 : ((L_τ₁.comp L_g₁) ((0, 1), 0) : R3) = (1 : ℝ) • L_τ₁ (1, (0, 0)) := by
        change L_τ₁ (1, (deriv ρ_lobe r₁ * 0, (1 / 2) * 0)) = _
        simp
      have hcol3 : ((L_τ₁.comp L_g₁) ((0, 0), 1) : R3) = (1 / 2 : ℝ) • L_τ₁ (0, (0, 1)) := by
        change L_τ₁ (0, (deriv ρ_lobe r₁ * 0, (1 / 2) * 1)) = _
        have : ((0 : ℝ), (deriv ρ_lobe r₁ * 0, (1 / 2 : ℝ) * 1)) =
            (1 / 2 : ℝ) • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
        rw [this, map_smul]
      rw [hcol1, hcol2, hcol3, det3Vec_swap_scale] at hmul
      have hdet_τ₁_pos : 0 < det3Vec (L_τ₁ (1, (0, 0))) (L_τ₁ (0, (1, 0))) (L_τ₁ (0, (0, 1))) :=
        hτ₁_det α (ρ_lobe r₁, (1 / 2) * z_n) (hBot_fiber_disk r₁ hr₁ z_n hzn').2
      have hρ'_pos : 0 < deriv ρ_lobe r₁ := by linarith [hρ_deriv r₁]
      have hrhs_neg : -(deriv ρ_lobe r₁ * 1 * (1 / 2)) *
          det3Vec (L_τ₁ (1, (0, 0))) (L_τ₁ (0, (1, 0))) (L_τ₁ (0, (0, 1))) < 0 := by
        nlinarith
      nlinarith [hmul, hdet_P₁, hrhs_neg]
    · 
      have hp_mid1 : -9 / 8 < p.1 ∧ p.1 < 9 / 8 := hp_mid.1
      have hp_mid2 : -19 / 25 < p.2 ∧ p.2 < 19 / 25 := hp_mid.2
      set g_mid : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) :=
        fun q' => (-q'.1.1, (q'.1.2, (1 / 16) * q'.2))
      have hfst_m : HasFDerivAt (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ)
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) (p, z_n) := hasFDerivAt_fst
      have hsnd_m : HasFDerivAt (Prod.snd : (ℝ × ℝ) × ℝ → ℝ)
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) (p, z_n) := hasFDerivAt_snd
      set L_g_mid : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
        ((-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
            ((1 / 16 : ℝ) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)))
      have hfd_g : HasFDerivAt g_mid L_g_mid (p, z_n) :=
        ((hasFDerivAt_fst.comp (p, z_n) hfst_m).neg).prodMk
          ((hasFDerivAt_snd.comp (p, z_n) hfst_m).prodMk
            (hsnd_m.const_mul (1 / 16 : ℝ)))
      have hg_box : g_mid (p, z_n) ∈ openBandBox3 := by
        show (-p.1, (p.2, (1 / 16) * z_n)) ∈ openBandBox3
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hfd_β : HasFDerivAt β_box (fderiv ℝ β_box (g_mid (p, z_n))) (g_mid (p, z_n)) :=
        (hβ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hfd_mid := hfd_β.comp (p, z_n) hfd_g
      have hev : Sigma_3D =ᶠ[nhds (p, z_n)] (β_box ∘ g_mid) := by
        filter_upwards [(hU_mid_open.prod isOpen_Ioo).mem_nhds ⟨hp_mid, hzn'⟩] with q' hq'
        exact hSigma_on_mid q'.1 hq'.1 q'.2
      have hfd_sig := (Filter.EventuallyEq.hasFDerivAt_iff hev).mpr hfd_mid
      rw [hfd_sig.fderiv]
      set L_β := fderiv ℝ β_box (g_mid (p, z_n))
      have hc1 : ((L_β.comp L_g_mid) ((1, 0), 0) : R3) = (-1 : ℝ) • L_β (1, (0, 0)) := by
        change L_β (-1, (0, (1 / 16) * 0)) = _
        have : ((-1 : ℝ), ((0 : ℝ), (1 / 16 : ℝ) * 0)) = (-1 : ℝ) • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) := by
          ext <;> simp
        rw [this, map_smul]
      have hc2 : ((L_β.comp L_g_mid) ((0, 1), 0) : R3) = (1 : ℝ) • L_β (0, (1, 0)) := by
        change L_β (-0, (1, (1 / 16) * 0)) = _
        simp
      have hc3 : ((L_β.comp L_g_mid) ((0, 0), 1) : R3) = (1 / 16 : ℝ) • L_β (0, (0, 1)) := by
        change L_β (-0, (0, (1 / 16) * 1)) = _
        have : (-(0 : ℝ), ((0 : ℝ), (1 / 16 : ℝ) * 1)) = (1 / 16 : ℝ) • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
          ext <;> simp
        rw [this, map_smul]
      rw [hc1, hc2, hc3, det3Vec_scale]
      have hdet_β_pos := hβ_det (g_mid (p, z_n)) hg_box
      linarith
    · 
      obtain ⟨_, hr₂, hp_eq⟩ := hO_top_polar p hp_otop
      set r₂ := polarRadius (φ₂ p)
      set β := polarAngle (φ₂ p)
      set z₀ := polarMap (r₂, β)
      obtain ⟨L_pol, hfd_pol, hdet_pol⟩ := hasFDerivAt_polar r₂ β
      have hfd_G₂ : HasFDerivAt G₂ (-(fderiv ℝ G₂_raw z₀)) z₀ :=
        ((hG₂_raw_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt).neg
      set L_P₂ := (-(fderiv ℝ G₂_raw z₀)).comp L_pol
      have hfd_P₂ : HasFDerivAt (G₂ ∘ polarMap) L_P₂ (r₂, β) :=
        HasFDerivAt.comp (r₂, β) hfd_G₂ hfd_pol
      have hdet_negG₂ : det2Linear (-(fderiv ℝ G₂_raw z₀)) = det2Linear (fderiv ℝ G₂_raw z₀) := by
        unfold det2Linear; simp
      have hdet_P₂ : 0 < det2Linear L_P₂ := by
        rw [det2Linear_comp, hdet_negG₂, hdet_pol]
        exact mul_pos (hG₂_raw_fderiv z₀).1 (by linarith [hr₂.1])
      set Ψ₂ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun u => (G₂ (polarMap u.1), u.2)
      set L_Ψ₂ := (L_P₂.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
                     (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
      set u₀ : (ℝ × ℝ) × ℝ := ((r₂, β), z_n)
      have hΨ₂_u₀ : Ψ₂ u₀ = (p, z_n) := Prod.ext hp_eq.symm rfl
      have hfst_u₂ : HasFDerivAt (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ)
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) u₀ := hasFDerivAt_fst
      have hsnd_u₂ : HasFDerivAt (Prod.snd : (ℝ × ℝ) × ℝ → ℝ)
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) u₀ := hasFDerivAt_snd
      have hfd_P₂_fst := HasFDerivAt.comp u₀ hfd_P₂ hfst_u₂
      have hfd_Ψ₂ : HasFDerivAt Ψ₂ L_Ψ₂ u₀ := hfd_P₂_fst.prodMk hsnd_u₂
      have hfd_lhs : HasFDerivAt (Sigma_3D ∘ Ψ₂) ((fderiv ℝ Sigma_3D (p, z_n)).comp L_Ψ₂) u₀ := by
        have h1 : HasFDerivAt Sigma_3D (fderiv ℝ Sigma_3D (p, z_n)) (Ψ₂ u₀) := by
          rw [hΨ₂_u₀]
          exact hDiff_q.hasFDerivAt
        exact h1.comp u₀ hfd_Ψ₂
      set g₂ : (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) :=
        fun u => (ε * u.1.2, (1 / 4 + (1 / 8) * ρ_lobe u.1.1, ((1 / 16) * ε) * u.2))
      have hfd_ρ₂ : HasFDerivAt (fun u : (ℝ × ℝ) × ℝ => ρ_lobe u.1.1)
          ((deriv ρ_lobe r₂) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))) u₀ :=
        ((hρ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).comp_hasFDerivAt u₀
          (hasFDerivAt_fst.comp u₀ hfst_u₂)
      set L_g₂ : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
        (ε • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))).prod
          (((1 / 8 : ℝ) • ((deriv ρ_lobe r₂) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)))).prod
            (((1 / 16 : ℝ) * ε) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ))
      have hfd_g₂ : HasFDerivAt g₂ L_g₂ u₀ :=
        ((hasFDerivAt_snd.comp u₀ hfst_u₂).const_mul ε).prodMk
          (((hfd_ρ₂.const_mul (1 / 8 : ℝ)).const_add (1 / 4 : ℝ)).prodMk
            (hsnd_u₂.const_mul ((1 / 16 : ℝ) * ε)))
      have hfd_τ₂ : HasFDerivAt τ₂ (fderiv ℝ τ₂ (g₂ u₀)) (g₂ u₀) :=
        (hτ₂_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hfd_rhs := hfd_τ₂.comp u₀ hfd_g₂
      have hev : (Sigma_3D ∘ Ψ₂) =ᶠ[nhds u₀] (τ₂ ∘ g₂) := by
        have hU_open : IsOpen ((Set.Ioo (1 : ℝ) (101 / 50) ×ˢ (Set.univ : Set ℝ)) ×ˢ
            Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
          (isOpen_Ioo.prod isOpen_univ).prod isOpen_Ioo
        filter_upwards [hU_open.mem_nhds ⟨⟨hr₂, trivial⟩, hzn'⟩] with u hu
        exact hEval_top u.1.1 hu.1.1 u.1.2 u.2 hu.2
      have hL_eq : (fderiv ℝ Sigma_3D (p, z_n)).comp L_Ψ₂ =
          (fderiv ℝ τ₂ (g₂ u₀)).comp L_g₂ :=
        ((Filter.EventuallyEq.hasFDerivAt_iff hev).mp hfd_lhs).unique hfd_rhs
      have hmul := det3Vec_comp_prod (fderiv ℝ Sigma_3D (p, z_n)) L_P₂
      change det3Vec (((fderiv ℝ Sigma_3D (p, z_n)).comp L_Ψ₂) ((1, 0), 0))
               (((fderiv ℝ Sigma_3D (p, z_n)).comp L_Ψ₂) ((0, 1), 0))
               (((fderiv ℝ Sigma_3D (p, z_n)).comp L_Ψ₂) ((0, 0), 1)) = _ at hmul
      rw [hL_eq] at hmul
      set L_τ₂ := fderiv ℝ τ₂ (g₂ u₀)
      have hcol1 : ((L_τ₂.comp L_g₂) ((1, 0), 0) : R3) =
          ((1 / 8 : ℝ) * deriv ρ_lobe r₂) • L_τ₂ (0, (1, 0)) := by
        change L_τ₂ (ε * 0, ((1 / 8) * (deriv ρ_lobe r₂ * 1), ((1 / 16) * ε) * 0)) = _
        have : (ε * 0, ((1 / 8 : ℝ) * (deriv ρ_lobe r₂ * 1), ((1 / 16 : ℝ) * ε) * 0)) =
            ((1 / 8 : ℝ) * deriv ρ_lobe r₂) • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
          ext <;> simp
        rw [this, map_smul]
      have hcol2 : ((L_τ₂.comp L_g₂) ((0, 1), 0) : R3) = ε • L_τ₂ (1, (0, 0)) := by
        change L_τ₂ (ε * 1, ((1 / 8) * (deriv ρ_lobe r₂ * 0), ((1 / 16) * ε) * 0)) = _
        have : (ε * 1, ((1 / 8 : ℝ) * (deriv ρ_lobe r₂ * 0), ((1 / 16 : ℝ) * ε) * 0)) =
            ε • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) := by ext <;> simp
        rw [this, map_smul]
      have hcol3 : ((L_τ₂.comp L_g₂) ((0, 0), 1) : R3) = ((1 / 16 : ℝ) * ε) • L_τ₂ (0, (0, 1)) := by
        change L_τ₂ (ε * 0, ((1 / 8) * (deriv ρ_lobe r₂ * 0), ((1 / 16) * ε) * 1)) = _
        have : (ε * 0, ((1 / 8 : ℝ) * (deriv ρ_lobe r₂ * 0), ((1 / 16 : ℝ) * ε) * 1)) =
            ((1 / 16 : ℝ) * ε) • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
        rw [this, map_smul]
      rw [hcol1, hcol2, hcol3, det3Vec_swap_scale] at hmul
      have hcoeff : -(((1 / 8 : ℝ) * deriv ρ_lobe r₂) * ε * ((1 / 16 : ℝ) * ε)) =
          -(1 / 128 : ℝ) * deriv ρ_lobe r₂ := by
        calc -(((1 / 8 : ℝ) * deriv ρ_lobe r₂) * ε * ((1 / 16 : ℝ) * ε))
            = -(1 / 128 : ℝ) * deriv ρ_lobe r₂ * ε ^ 2 := by ring
          _ = -(1 / 128 : ℝ) * deriv ρ_lobe r₂ := by rw [hε_sq]; ring
      rw [hcoeff] at hmul
      have hdet_τ₂_pos : 0 < det3Vec (L_τ₂ (1, (0, 0))) (L_τ₂ (0, (1, 0))) (L_τ₂ (0, (0, 1))) :=
        hτ₂_det (ε * β) _ (hTop_fiber_disk r₂ hr₂ z_n hzn).2
      have hρ'_pos : 0 < deriv ρ_lobe r₂ := by linarith [hρ_deriv r₂]
      have hrhs_neg : (-(1 / 128 : ℝ) * deriv ρ_lobe r₂) *
          det3Vec (L_τ₂ (1, (0, 0))) (L_τ₂ (0, (1, 0))) (L_τ₂ (0, (0, 1))) < 0 := by
        nlinarith
      nlinarith [hmul, hdet_P₂, hrhs_neg]

  have hSigma_bij : ∀ q ∈ D_3D, Function.Bijective (fderiv ℝ Sigma_3D q) := by
    intro q hq
    exact bijective_of_det3Vec_ne (fderiv ℝ Sigma_3D q) (ne_of_lt (hSigma_det_neg q hq))

  
  have bot_top_ne :
      ∀ p₁ ∈ O_bot, ∀ z₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      ∀ p₂ ∈ O_top, ∀ z₂ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        Sigma_3D (p₁, z₁) ≠ Sigma_3D (p₂, z₂) := by
    intro p₁ hp₁ z₁ hz₁ p₂ hp₂ z₂ hz₂ hEq
    obtain ⟨_, hr₁, _⟩ := hO_bot_polar p₁ hp₁
    obtain ⟨_, hr₂, _⟩ := hO_top_polar p₂ hp₂
    rw [hSigma_on_bot p₁ hp₁.1 z₁ hz₁, hSigma_on_top p₂ hp₂.1 z₂ hz₂] at hEq
    have hm₁ : Sigma_bot (p₁, z₁) ∈ τ₁ '' Set.prod Set.univ (openDisk2 1) :=
      ⟨_, ⟨trivial, (hBot_fiber_disk _ hr₁ z₁ hz₁).2⟩, rfl⟩
    have hm₂ : Sigma_top (p₂, z₂) ∈ τ₂ '' Set.prod Set.univ (openDisk2 1) :=
      ⟨_, ⟨trivial, (hTop_fiber_disk _ hr₂ z₂ hz₂).2⟩, rfl⟩
    rw [hEq] at hm₁
    exact Set.disjoint_left.mp hDisj₁₂ hm₁ hm₂

  have bot_mid_eq :
      ∀ p₁ ∈ O_bot, ∀ z₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      ∀ p₂ ∈ U_mid, ∀ z₂ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        Sigma_3D (p₁, z₁) = Sigma_3D (p₂, z₂) → (p₁, z₁) = (p₂, z₂) := by
    intro p₁ hp₁ z₁ hz₁ p₂ hp₂ z₂ hz₂ hEq
    obtain ⟨_, hr₁, hp₁_raw⟩ := hO_bot_polar p₁ hp₁
    set r₁ := polarRadius (φ₁ p₁)
    obtain ⟨k, hα_mem, hcos_α, hsin_α⟩ := shift_angle (polarAngle (φ₁ p₁)) (-(3 / 2) * δ₁)
    set α := polarAngle (φ₁ p₁) - (k : ℝ) * (2 * Real.pi)
    have hp₁_eq : p₁ = G₁ (r₁ * Real.cos α, r₁ * Real.sin α) := by
      rw [hcos_α, hsin_α]
      exact hp₁_raw
    rw [hp₁_eq, hEval_bot r₁ hr₁ α z₁ hz₁, hSigma_on_mid p₂ hp₂ z₂] at hEq
    rcases le_or_gt ((3 / 2) * δ₁) α with hα_ge | hα_lt
    · exfalso
      have hα_nr : α ∈ Set.Icc ((3 / 2) * δ₁) (2 * Real.pi - (3 / 2) * δ₁) :=
        ⟨hα_ge, le_of_lt (by linarith [hα_mem.2])⟩
      let w : ℝ × ℝ := (2 * ρ_lobe r₁, z₁)
      have hw_disk : w ∈ openDisk2 1 := by
        show (2 * ρ_lobe r₁) ^ 2 + z₁ ^ 2 < 1 ^ 2
        have hρ_b := abs_le.mp (hρ_abs r₁ hr₁)
        have h1 : (2 * ρ_lobe r₁) ^ 2 ≤ (17 / 40 : ℝ) ^ 2 := by nlinarith
        have h2 : z₁ ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hz₁.1, hz₁.2]
        linarith
      have hw_half : ((1 / 2) * w.1, (1 / 2) * w.2) = (ρ_lobe r₁, (1 / 2) * z₁) := by
        ext
        · dsimp [w]; ring
        · dsimp [w]
      have hbox_mem : Sigma_mid (p₂, z₂) ∈
          β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
        ⟨(-p₂.1, (p₂.2, (1 / 16) * z₂)),
          ⟨⟨by linarith [hp₂.1.2], by linarith [hp₂.1.1]⟩,
           ⟨by linarith [hp₂.2.1], by linarith [hp₂.2.2]⟩,
           ⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩⟩, rfl⟩
      rw [← hEq, ← hw_half] at hbox_mem
      exact hNonRet₁ α hα_nr w hw_disk hbox_mem
    · have hα_col : α ∈ Set.Icc (-(3 / 2) * δ₁) ((3 / 2) * δ₁) :=
        ⟨hα_mem.1, le_of_lt hα_lt⟩
      have hw₀ : (ρ_lobe r₁, (1 / 2) * z₁) ∈ openDisk2 1 := (hBot_fiber_disk r₁ hr₁ z₁ hz₁).2
      have hcol_eq := hCol₁ α hα_col _ hw₀
      have heq_z : (1 / 8 : ℝ) * ((1 / 2) * z₁) = (1 / 16) * z₁ := by ring
      rw [hcol_eq, heq_z] at hEq
      have hb₁ : (α / δ₁, (-3 / 4 + (1 / 8) * ρ_lobe r₁, (1 / 16) * z₁)) ∈ openBandBox3 := by
        have hρ_b := abs_le.mp (hρ_abs r₁ hr₁)
        have hu_lo : -3 / 2 ≤ α / δ₁ := (le_div_iff₀ hδ₁_pos).mpr (by linarith [hα_col.1])
        have hu_hi : α / δ₁ ≤ 3 / 2 := (div_le_iff₀ hδ₁_pos).mpr (by linarith [hα_col.2])
        exact ⟨⟨by linarith, by linarith⟩,
               ⟨by linarith, by linarith⟩,
               ⟨by linarith [hz₁.1], by linarith [hz₁.2]⟩⟩
      have hb₂ : (-p₂.1, (p₂.2, (1 / 16) * z₂)) ∈ openBandBox3 :=
        ⟨⟨by linarith [hp₂.1.2], by linarith [hp₂.1.1]⟩,
         ⟨by linarith [hp₂.2.1], by linarith [hp₂.2.2]⟩,
         ⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩⟩
      have hinj := hβ_inj hb₁ hb₂ hEq
      have hu_eq : α / δ₁ = -p₂.1 := congrArg Prod.fst hinj
      have hv_eq : -3 / 4 + (1 / 8) * ρ_lobe r₁ = p₂.2 := congrArg (Prod.fst ∘ Prod.snd) hinj
      have hz_eq : (1 / 16 : ℝ) * z₁ = (1 / 16) * z₂ := congrArg (Prod.snd ∘ Prod.snd) hinj
      have hz12 : z₁ = z₂ := by linarith
      have hρ_gt : ρ_lobe (48 / 25) < ρ_lobe r₁ := by
        rw [hρ_hi (48 / 25) (le_refl _)]
        linarith [hp₂.2.1, hv_eq]
      have hr₁_gt : 48 / 25 < r₁ := by
        by_contra hle
        exact not_le_of_gt hρ_gt (hρ_mono.monotone (not_lt.mp hle))
      have hα_eq_p : α = -p₂.1 * δ₁ :=
        (div_eq_iff (ne_of_gt hδ₁_pos)).mp hu_eq
      have hα_in98 : α ∈ Set.Icc (-(9 / 8) * δ₁) ((9 / 8) * δ₁) :=
        ⟨by nlinarith [hp₂.1.2, hδ₁_pos], by nlinarith [hp₂.1.1, hδ₁_pos]⟩
      have hp₁_col := hG₁_col r₁ ⟨le_of_lt hr₁_gt, hr₁.2⟩ α hα_in98
      rw [← hp₁_eq, ← hρ_hi r₁ (le_of_lt hr₁_gt), hv_eq] at hp₁_col
      have hp12 : p₁ = p₂ := by
        rw [hp₁_col]
        ext
        · simp only [neg_div, hu_eq, neg_neg]
        · simp
      exact Prod.ext hp12 hz12

  have top_mid_eq :
      ∀ p₁ ∈ O_top, ∀ z₁ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
      ∀ p₂ ∈ U_mid, ∀ z₂ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        Sigma_3D (p₁, z₁) = Sigma_3D (p₂, z₂) → (p₁, z₁) = (p₂, z₂) := by
    intro p₁ hp₁ z₁ hz₁ p₂ hp₂ z₂ hz₂ hEq
    obtain ⟨_, hr₂, hp₁_raw⟩ := hO_top_polar p₁ hp₁
    set r₂ := polarRadius (φ₂ p₁)
    obtain ⟨k, hβ_mem, hcos_β, hsin_β⟩ := shift_angle (polarAngle (φ₂ p₁)) (-(3 / 2) * δ₂)
    set β := polarAngle (φ₂ p₁) - (k : ℝ) * (2 * Real.pi)
    have hp₁_eq : p₁ = G₂ (r₂ * Real.cos β, r₂ * Real.sin β) := by
      rw [hcos_β, hsin_β]
      exact hp₁_raw
    rw [hp₁_eq, hEval_top r₂ hr₂ β z₁ hz₁, hSigma_on_mid p₂ hp₂ z₂] at hEq
    rcases le_or_gt ((3 / 2) * δ₂) β with hβ_ge | hβ_lt
    · exfalso
      have hβ_nr : β ∈ Set.Icc ((3 / 2) * δ₂) (2 * Real.pi - (3 / 2) * δ₂) :=
        ⟨hβ_ge, le_of_lt (by linarith [hβ_mem.2])⟩
      let w : ℝ × ℝ := (2 * ρ_lobe r₂, z₁)
      have hw_disk : w ∈ openDisk2 1 := by
        show (2 * ρ_lobe r₂) ^ 2 + z₁ ^ 2 < 1 ^ 2
        have hρ_b := abs_le.mp (hρ_abs r₂ hr₂)
        have h1 : (2 * ρ_lobe r₂) ^ 2 ≤ (17 / 40 : ℝ) ^ 2 := by nlinarith
        have h2 : z₁ ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [hz₁.1, hz₁.2]
        linarith
      have hw_scale :
          (1 / 4 + (1 / 16) * w.1, (1 / 16) * ε * w.2) =
            (1 / 4 + (1 / 8) * ρ_lobe r₂, (1 / 16) * ε * z₁) := by
        ext
        · dsimp [w]; ring
        · dsimp [w]
      have hbox_mem : Sigma_mid (p₂, z₂) ∈
          β_box '' Set.prod (Set.Icc (-5 / 4 : ℝ) (5 / 4))
            (Set.prod (Set.Icc (-7 / 8 : ℝ) (7 / 8)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))) :=
        ⟨(-p₂.1, (p₂.2, (1 / 16) * z₂)),
          ⟨⟨by linarith [hp₂.1.2], by linarith [hp₂.1.1]⟩,
           ⟨by linarith [hp₂.2.1], by linarith [hp₂.2.2]⟩,
           ⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩⟩, rfl⟩
      rw [← hEq, ← hw_scale] at hbox_mem
      exact hNonRet₂ β hβ_nr w hw_disk hbox_mem
    · have hβ_col : β ∈ Set.Icc (-(3 / 2) * δ₂) ((3 / 2) * δ₂) :=
        ⟨hβ_mem.1, le_of_lt hβ_lt⟩
      have hw₀ : (ρ_lobe r₂, (1 / 2) * z₁) ∈ openDisk2 1 := (hBot_fiber_disk r₂ hr₂ z₁ hz₁).2
      have hcol_eq := hCol₂ β hβ_col _ hw₀
      have hw_rw :
          (1 / 4 + (1 / 8) * ρ_lobe r₂, (1 / 16) * ε * z₁) =
            (1 / 4 + (1 / 8) * (ρ_lobe r₂, (1 / 2) * z₁).1,
             (1 / 8) * ε * (ρ_lobe r₂, (1 / 2) * z₁).2) := by
        ext
        · simp
        · simp; ring
      have heq_z : (1 / 8 : ℝ) * ((1 / 2) * z₁) = (1 / 16) * z₁ := by ring
      rw [hw_rw, hcol_eq, heq_z] at hEq
      have hb₁ : (-β / δ₂, (3 / 4 - (1 / 8) * ρ_lobe r₂, (1 / 16) * z₁)) ∈ openBandBox3 := by
        have hρ_b := abs_le.mp (hρ_abs r₂ hr₂)
        have hu_lo : -3 / 2 ≤ -β / δ₂ := (le_div_iff₀ hδ₂_pos).mpr (by linarith [hβ_col.2])
        have hu_hi : -β / δ₂ ≤ 3 / 2 := (div_le_iff₀ hδ₂_pos).mpr (by linarith [hβ_col.1])
        exact ⟨⟨by linarith, by linarith⟩,
               ⟨by linarith, by linarith⟩,
               ⟨by linarith [hz₁.1], by linarith [hz₁.2]⟩⟩
      have hb₂ : (-p₂.1, (p₂.2, (1 / 16) * z₂)) ∈ openBandBox3 :=
        ⟨⟨by linarith [hp₂.1.2], by linarith [hp₂.1.1]⟩,
         ⟨by linarith [hp₂.2.1], by linarith [hp₂.2.2]⟩,
         ⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩⟩
      have hinj := hβ_inj hb₁ hb₂ hEq
      have hu_eq : -β / δ₂ = -p₂.1 := congrArg Prod.fst hinj
      have hv_eq : 3 / 4 - (1 / 8) * ρ_lobe r₂ = p₂.2 := congrArg (Prod.fst ∘ Prod.snd) hinj
      have hz_eq : (1 / 16 : ℝ) * z₁ = (1 / 16) * z₂ := congrArg (Prod.snd ∘ Prod.snd) hinj
      have hz12 : z₁ = z₂ := by linarith
      have hρ_gt : ρ_lobe (48 / 25) < ρ_lobe r₂ := by
        rw [hρ_hi (48 / 25) (le_refl _)]
        linarith [hp₂.2.2, hv_eq]
      have hr₂_gt : 48 / 25 < r₂ := by
        by_contra hle
        exact not_le_of_gt hρ_gt (hρ_mono.monotone (not_lt.mp hle))
      have hu_eq' : β / δ₂ = p₂.1 := by
        rw [neg_div] at hu_eq
        exact neg_inj.mp hu_eq
      have hβ_eq_p : β = p₂.1 * δ₂ :=
        (div_eq_iff (ne_of_gt hδ₂_pos)).mp hu_eq'
      have hβ_in98 : β ∈ Set.Icc (-(9 / 8) * δ₂) ((9 / 8) * δ₂) :=
        ⟨by nlinarith [hp₂.1.1, hδ₂_pos], by nlinarith [hp₂.1.2, hδ₂_pos]⟩
      have hp₁_col : G₂ (r₂ * Real.cos β, r₂ * Real.sin β) =
          (β / δ₂, 3 / 4 - (1 / 8) * (r₂ - 2)) := by
        change -G₂_raw (r₂ * Real.cos β, r₂ * Real.sin β) = _
        rw [hG₂_col r₂ ⟨le_of_lt hr₂_gt, hr₂.2⟩ β hβ_in98]
        ext <;> simp <;> ring
      rw [← hp₁_eq, ← hρ_hi r₂ (le_of_lt hr₂_gt), hv_eq] at hp₁_col
      have hp12 : p₁ = p₂ := by
        rw [hp₁_col]
        ext
        · simp only [hu_eq']
        · simp
      exact Prod.ext hp12 hz12

  have hSigma_inj : Set.InjOn Sigma_3D D_3D := by
    rintro ⟨p₁, z₁⟩ ⟨hp₁, hz₁⟩ ⟨p₂, z₂⟩ ⟨hp₂, hz₂⟩ hEq
    rw [hCover_eq] at hp₁ hp₂
    rcases hp₁ with (hp₁_bot | hp₁_mid) | hp₁_top
    · rcases hp₂ with (hp₂_bot | hp₂_mid) | hp₂_top
      · 
        obtain ⟨_, hr₁, hp₁_raw⟩ := hO_bot_polar p₁ hp₁_bot
        obtain ⟨_, hr₂, hp₂_raw⟩ := hO_bot_polar p₂ hp₂_bot
        obtain ⟨k₁, hα₁_mem, hcos₁, hsin₁⟩ := shift_angle (polarAngle (φ₁ p₁)) 0
        obtain ⟨k₂, hα₂_mem, hcos₂, hsin₂⟩ := shift_angle (polarAngle (φ₁ p₂)) 0
        set α₁ := polarAngle (φ₁ p₁) - (k₁ : ℝ) * (2 * Real.pi)
        set α₂ := polarAngle (φ₁ p₂) - (k₂ : ℝ) * (2 * Real.pi)
        have he1 : p₁ = G₁ (polarRadius (φ₁ p₁) * Real.cos α₁,
                            polarRadius (φ₁ p₁) * Real.sin α₁) := by
          rw [hcos₁, hsin₁]; exact hp₁_raw
        have he2 : p₂ = G₁ (polarRadius (φ₁ p₂) * Real.cos α₂,
                            polarRadius (φ₁ p₂) * Real.sin α₂) := by
          rw [hcos₂, hsin₂]; exact hp₂_raw
        rw [he1, he2, hEval_bot _ hr₁ α₁ z₁ hz₁, hEval_bot _ hr₂ α₂ z₂ hz₂] at hEq
        have hm₁ : (α₁, (ρ_lobe (polarRadius (φ₁ p₁)), (1 / 2) * z₁)) ∈
            Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) :=
          ⟨⟨hα₁_mem.1, by linarith [hα₁_mem.2]⟩, (hBot_fiber_disk _ hr₁ z₁ hz₁).2⟩
        have hm₂ : (α₂, (ρ_lobe (polarRadius (φ₁ p₂)), (1 / 2) * z₂)) ∈
            Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) :=
          ⟨⟨hα₂_mem.1, by linarith [hα₂_mem.2]⟩, (hBot_fiber_disk _ hr₂ z₂ hz₂).2⟩
        have hinj := hτ₁_inj hm₁ hm₂ hEq
        have hα_eq : α₁ = α₂ := congrArg Prod.fst hinj
        have hρ_eq : ρ_lobe (polarRadius (φ₁ p₁)) = ρ_lobe (polarRadius (φ₁ p₂)) :=
          congrArg (Prod.fst ∘ Prod.snd) hinj
        have hz_eq : (1 / 2 : ℝ) * z₁ = (1 / 2) * z₂ :=
          congrArg (Prod.snd ∘ Prod.snd) hinj
        have hr_eq : polarRadius (φ₁ p₁) = polarRadius (φ₁ p₂) := hρ_mono.injective hρ_eq
        rw [he1, he2, hr_eq, hα_eq]
        exact Prod.ext rfl (by linarith)
      · exact bot_mid_eq p₁ hp₁_bot z₁ hz₁ p₂ hp₂_mid z₂ hz₂ hEq
      · exact False.elim (bot_top_ne p₁ hp₁_bot z₁ hz₁ p₂ hp₂_top z₂ hz₂ hEq)
    · rcases hp₂ with (hp₂_bot | hp₂_mid) | hp₂_top
      · exact (bot_mid_eq p₂ hp₂_bot z₂ hz₂ p₁ hp₁_mid z₁ hz₁ hEq.symm).symm
      · 
        rw [hSigma_on_mid p₁ hp₁_mid z₁, hSigma_on_mid p₂ hp₂_mid z₂] at hEq
        have hb₁ : (-p₁.1, (p₁.2, (1 / 16) * z₁)) ∈ openBandBox3 :=
          ⟨⟨by linarith [hp₁_mid.1.2], by linarith [hp₁_mid.1.1]⟩,
           ⟨by linarith [hp₁_mid.2.1], by linarith [hp₁_mid.2.2]⟩,
           ⟨by linarith [hz₁.1], by linarith [hz₁.2]⟩⟩
        have hb₂ : (-p₂.1, (p₂.2, (1 / 16) * z₂)) ∈ openBandBox3 :=
          ⟨⟨by linarith [hp₂_mid.1.2], by linarith [hp₂_mid.1.1]⟩,
           ⟨by linarith [hp₂_mid.2.1], by linarith [hp₂_mid.2.2]⟩,
           ⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩⟩
        have hinj := hβ_inj hb₁ hb₂ hEq
        have hx : -p₁.1 = -p₂.1 := congrArg Prod.fst hinj
        have hy : p₁.2 = p₂.2 := congrArg (Prod.fst ∘ Prod.snd) hinj
        have hz : (1 / 16 : ℝ) * z₁ = (1 / 16) * z₂ := congrArg (Prod.snd ∘ Prod.snd) hinj
        exact Prod.ext (Prod.ext (by linarith) hy) (by linarith)
      · exact (top_mid_eq p₂ hp₂_top z₂ hz₂ p₁ hp₁_mid z₁ hz₁ hEq.symm).symm
    · rcases hp₂ with (hp₂_bot | hp₂_mid) | hp₂_top
      · exact False.elim (bot_top_ne p₂ hp₂_bot z₂ hz₂ p₁ hp₁_top z₁ hz₁ hEq.symm)
      · exact top_mid_eq p₁ hp₁_top z₁ hz₁ p₂ hp₂_mid z₂ hz₂ hEq
      · 
        obtain ⟨_, hr₁, hp₁_raw⟩ := hO_top_polar p₁ hp₁_top
        obtain ⟨_, hr₂, hp₂_raw⟩ := hO_top_polar p₂ hp₂_top
        obtain ⟨k₁, hθ₁_mem, _, _⟩ := shift_angle (ε * polarAngle (φ₂ p₁)) 0
        obtain ⟨k₂, hθ₂_mem, _, _⟩ := shift_angle (ε * polarAngle (φ₂ p₂)) 0
        set θ₁ := ε * polarAngle (φ₂ p₁) - (k₁ : ℝ) * (2 * Real.pi)
        set θ₂ := ε * polarAngle (φ₂ p₂) - (k₂ : ℝ) * (2 * Real.pi)
        set β₁ := ε * θ₁
        set β₂ := ε * θ₂
        have hβ₁_trig :
            Real.cos β₁ = Real.cos (polarAngle (φ₂ p₁)) ∧
            Real.sin β₁ = Real.sin (polarAngle (φ₂ p₁)) := by
          rcases hε with rfl | rfl
          · have h1 : β₁ = polarAngle (φ₂ p₁) + ((-k₁ : ℤ) : ℝ) * (2 * Real.pi) := by
              dsimp [β₁, θ₁]; push_cast; ring
            rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
            exact ⟨rfl, rfl⟩
          · have h1 : β₁ = polarAngle (φ₂ p₁) + (k₁ : ℝ) * (2 * Real.pi) := by
              dsimp [β₁, θ₁]; ring
            rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
            exact ⟨rfl, rfl⟩
        have hβ₂_trig :
            Real.cos β₂ = Real.cos (polarAngle (φ₂ p₂)) ∧
            Real.sin β₂ = Real.sin (polarAngle (φ₂ p₂)) := by
          rcases hε with rfl | rfl
          · have h1 : β₂ = polarAngle (φ₂ p₂) + ((-k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
              dsimp [β₂, θ₂]; push_cast; ring
            rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
            exact ⟨rfl, rfl⟩
          · have h1 : β₂ = polarAngle (φ₂ p₂) + (k₂ : ℝ) * (2 * Real.pi) := by
              dsimp [β₂, θ₂]; ring
            rw [h1, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
            exact ⟨rfl, rfl⟩
        have he1 : p₁ = G₂ (polarRadius (φ₂ p₁) * Real.cos β₁,
                            polarRadius (φ₂ p₁) * Real.sin β₁) := by
          rw [hβ₁_trig.1, hβ₁_trig.2]; exact hp₁_raw
        have he2 : p₂ = G₂ (polarRadius (φ₂ p₂) * Real.cos β₂,
                            polarRadius (φ₂ p₂) * Real.sin β₂) := by
          rw [hβ₂_trig.1, hβ₂_trig.2]; exact hp₂_raw
        have hεβ₁ : ε * β₁ = θ₁ := by
          calc ε * β₁ = ε ^ 2 * θ₁ := by dsimp [β₁]; ring
            _ = θ₁ := by rw [hε_sq]; ring
        have hεβ₂ : ε * β₂ = θ₂ := by
          calc ε * β₂ = ε ^ 2 * θ₂ := by dsimp [β₂]; ring
            _ = θ₂ := by rw [hε_sq]; ring
        rw [he1, he2, hEval_top _ hr₁ β₁ z₁ hz₁, hEval_top _ hr₂ β₂ z₂ hz₂, hεβ₁, hεβ₂] at hEq
        have hm₁ : (θ₁, (1 / 4 + (1 / 8) * ρ_lobe (polarRadius (φ₂ p₁)), (1 / 16) * ε * z₁)) ∈
            Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) :=
          ⟨⟨hθ₁_mem.1, by linarith [hθ₁_mem.2]⟩, (hTop_fiber_disk _ hr₁ z₁ hz₁).2⟩
        have hm₂ : (θ₂, (1 / 4 + (1 / 8) * ρ_lobe (polarRadius (φ₂ p₂)), (1 / 16) * ε * z₂)) ∈
            Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1) :=
          ⟨⟨hθ₂_mem.1, by linarith [hθ₂_mem.2]⟩, (hTop_fiber_disk _ hr₂ z₂ hz₂).2⟩
        have hinj := hτ₂_inj hm₁ hm₂ hEq
        have hθ_eq : θ₁ = θ₂ := congrArg Prod.fst hinj
        have hρ_eq' : 1 / 4 + (1 / 8) * ρ_lobe (polarRadius (φ₂ p₁)) =
            1 / 4 + (1 / 8) * ρ_lobe (polarRadius (φ₂ p₂)) :=
          congrArg (Prod.fst ∘ Prod.snd) hinj
        have hz_eq' : (1 / 16 : ℝ) * ε * z₁ = (1 / 16) * ε * z₂ :=
          congrArg (Prod.snd ∘ Prod.snd) hinj
        have hr_eq : polarRadius (φ₂ p₁) = polarRadius (φ₂ p₂) :=
          hρ_mono.injective (by linarith [hρ_eq'])
        have hβ_eq : β₁ = β₂ := by dsimp [β₁, β₂]; rw [hθ_eq]
        have hz_eq : z₁ = z₂ := by
          have : ε * z₁ = ε * z₂ := by linarith [hz_eq']
          exact mul_left_cancel₀ hε_ne this
        rw [he1, he2, hr_eq, hβ_eq]
        exact Prod.ext rfl hz_eq

  refine ⟨U_DB, Sigma_3D, rfl, hU_DB_open, hW₁_open, hW₂_open, hDisj_W,
    hK₁_closed, hK₂_closed, hSigma_smooth, hSigma_inj,
    fun q hq => ⟨hSigma_diff q hq, hSigma_bij q hq, hSigma_det_neg q hq, hCore_mem q hq⟩,
    hEval_bot, fun p hp z_n _ => hSigma_on_mid p hp z_n, hEval_top⟩


theorem rbg_dogbone_closed_and_lobe_compact : ∀ (δ₁ δ₂ : ℝ) (R_R R_L R_bulb ρ_lobe : ℝ → ℝ)
      (G₁ φ₁ G₂_raw φ₂_raw : ℝ × ℝ → ℝ × ℝ) (U_DB : Set (ℝ × ℝ)),
      IsRBGFlatBulbBase R_bulb ρ_lobe →
      IsRBGFlatBulbChart δ₁ R_bulb G₁ φ₁ →
      IsRBGFlatBulbChart δ₂ R_bulb G₂_raw φ₂_raw →
      ContDiff ℝ (⊤ : ℕ∞) R_R →
      (∀ φ : ℝ, R_R (φ + 2 * Real.pi) = R_R φ) →
      (∀ φ : ℝ, 0 < R_R φ) →
      ContDiff ℝ (⊤ : ℕ∞) R_L →
      (∀ φ : ℝ, R_L (φ + 2 * Real.pi) = R_L φ) →
      (∀ φ : ℝ, 0 < R_L φ) →
      (∀ φ : ℝ, Real.cos φ ≤ 0 → R_L φ = rbgWaistCap φ) →
      U_DB =
        (G₁ '' openDisk2 (101 / 50)) ∪
        (Set.Ioo (-9 / 8 : ℝ) (9 / 8) ×ˢ Set.Ioo (-19 / 25 : ℝ) (19 / 25)) ∪
        ((fun z => -G₂_raw z) '' openDisk2 (101 / 50)) →
      let G₂ := fun z : ℝ × ℝ => -G₂_raw z
      let Ω_DB := rbgDBFrontierDomain R_R R_L R_bulb
      let W₁ := G₁ '' openDisk2 (7 / 4)
      let W₂ := G₂ '' openDisk2 (7 / 4)
      Ω_DB ⊆ U_DB ∧
      IsClosed Ω_DB ∧
      W₁ ⊆ Ω_DB ∧ W₂ ⊆ Ω_DB ∧
      IsCompact (closure W₁ ∪ closure W₂) ∧
      closure W₁ ∪ closure W₂ ⊆ interior Ω_DB ∧
      (∀ α : ℝ, G₁ ((63 / 32) * Real.cos α, (63 / 32) * Real.sin α) ∈ interior Ω_DB) ∧
      (-1, -1535 / 2048) ∉ Ω_DB :=
by
  intro δ₁ δ₂ R_R R_L R_bulb ρ_lobe G₁ φ₁ G₂_raw φ₂_raw U_DB
    _hBase hC₁ hC₂ hRR_sm hRR_per hRR_pos hRL_sm hRL_per hRL_pos hRL_cap hU_DB_eq
  dsimp only

  rcases hC₁ with ⟨hG₁_sm, hφ₁_sm, hφ₁G₁, hG₁φ₁, _, _, hG₁_disk2, _⟩
  rcases hC₂ with ⟨hG₂_raw_sm, hφ₂_raw_sm, hφ₂G₂_raw, hG₂φ₂_raw, _, _, hG₂_raw_disk2, _⟩

  set G₂ : ℝ × ℝ → ℝ × ℝ := fun z => -G₂_raw z
  set φ₂ : ℝ × ℝ → ℝ × ℝ := fun p => φ₂_raw (-p)
  set Ω_DB : Set (ℝ × ℝ) := rbgDBFrontierDomain R_R R_L R_bulb
  set W₁ : Set (ℝ × ℝ) := G₁ '' openDisk2 (7 / 4)
  set W₂ : Set (ℝ × ℝ) := G₂ '' openDisk2 (7 / 4)

  have hG₁_cont : Continuous G₁ := hG₁_sm.continuous
  have hφ₁_cont : Continuous φ₁ := hφ₁_sm.continuous
  have hG₂_cont : Continuous G₂ := hG₂_raw_sm.continuous.neg
  have hφ₂_cont : Continuous φ₂ := hφ₂_raw_sm.continuous.comp continuous_neg

  have hφ₂G₂ : ∀ z : ℝ × ℝ, φ₂ (G₂ z) = z := by
    intro z
    change φ₂_raw (-(-G₂_raw z)) = z
    rw [neg_neg]
    exact hφ₂G₂_raw z

  have hG₂φ₂ : ∀ p : ℝ × ℝ, G₂ (φ₂ p) = p := by
    intro p
    change -G₂_raw (φ₂_raw (-p)) = p
    rw [hG₂φ₂_raw (-p), neg_neg]

  set M_DB : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | |p.2| ≤ 3 / 4 ∧ |p.1| ≤ 1 ∧
      R_R (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 ∧
      R_L (polarAngle (p.1 + 1, p.2)) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2}
  set B_DB : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 ≤ -3 / 4 ∧ p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2}
  set T_DB : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 3 / 4 ≤ p.2 ∧ p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2}

  have hΩ_eq : Ω_DB = (M_DB ∪ B_DB) ∪ T_DB := rfl
  have hB_eq : G₁ '' rbgClosedDisk2 2 = B_DB := hG₁_disk2

  have hT_eq : G₂ '' rbgClosedDisk2 2 = T_DB := by
    ext p
    have h_pair : ((-p).2 + 1, -(-p).1) = (1 - p.2, p.1) := by
      ext
      · change -p.2 + 1 = 1 - p.2; ring
      · change -(-p.1) = p.1; ring
    constructor
    · rintro ⟨z, hz, hp⟩
      have hz_raw : G₂_raw z = -p := by
        calc G₂_raw z = -(-G₂_raw z) := (neg_neg _).symm
          _ = -G₂ z := rfl
          _ = -p := by rw [hp]
      have h_mem : -p ∈ G₂_raw '' rbgClosedDisk2 2 := ⟨z, hz, hz_raw⟩
      rw [hG₂_raw_disk2] at h_mem
      rcases h_mem with ⟨hp2, hp_rad⟩
      rw [h_pair] at hp_rad
      change -p.2 ≤ -3 / 4 at hp2
      change (-p.1) ^ 2 + (-p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2 at hp_rad
      refine ⟨by linarith, ?_⟩
      calc p.1 ^ 2 + (p.2 - 1) ^ 2 = (-p.1) ^ 2 + (-p.2 + 1) ^ 2 := by ring
        _ ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2 := hp_rad
    · rintro ⟨hp2, hp_rad⟩
      have h_mem : -p ∈ B_DB := by
        refine ⟨?_, ?_⟩
        · show -p.2 ≤ -3 / 4
          linarith
        · show (-p).1 ^ 2 + ((-p).2 + 1) ^ 2 ≤ R_bulb (polarAngle ((-p).2 + 1, -(-p).1)) ^ 2
          rw [h_pair]
          change (-p.1) ^ 2 + (-p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2
          calc (-p.1) ^ 2 + (-p.2 + 1) ^ 2 = p.1 ^ 2 + (p.2 - 1) ^ 2 := by ring
            _ ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2 := hp_rad
      rw [← hG₂_raw_disk2] at h_mem
      rcases h_mem with ⟨z, hz, hz_eq⟩
      refine ⟨z, hz, ?_⟩
      show -G₂_raw z = p
      rw [hz_eq, neg_neg]

  have isCompact_rbgClosedDisk2 : ∀ R : ℝ, 0 ≤ R → IsCompact (rbgClosedDisk2 R) := by
    intro R hR
    apply IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
    · exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    · intro w hw
      have hw_sq : w.1 ^ 2 + w.2 ^ 2 ≤ R ^ 2 := hw
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · by_contra hlt
        nlinarith [sq_nonneg w.2, hR]
      · by_contra hgt
        nlinarith [sq_nonneg w.2, hR]
      · by_contra hlt
        nlinarith [sq_nonneg w.1, hR]
      · by_contra hgt
        nlinarith [sq_nonneg w.1, hR]

  have hΩ_sub_U : Ω_DB ⊆ U_DB := by
    rw [hΩ_eq, hU_DB_eq]
    intro p hp
    rcases hp with (hpM | hpB) | hpT
    · rcases hpM with ⟨hp2, hp1, _, _⟩
      rw [abs_le] at hp1 hp2
      exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    · rw [← hB_eq] at hpB
      rcases hpB with ⟨z, hz, rfl⟩
      have hz_sq : z.1 ^ 2 + z.2 ^ 2 ≤ 2 ^ 2 := hz
      refine Or.inl (Or.inl ⟨z, ?_, rfl⟩)
      show z.1 ^ 2 + z.2 ^ 2 < (101 / 50 : ℝ) ^ 2
      linarith
    · rw [← hT_eq] at hpT
      rcases hpT with ⟨z, hz, rfl⟩
      have hz_sq : z.1 ^ 2 + z.2 ^ 2 ≤ 2 ^ 2 := hz
      refine Or.inr ⟨z, ?_, rfl⟩
      show z.1 ^ 2 + z.2 ^ 2 < (101 / 50 : ℝ) ^ 2
      linarith

  have continuousAt_comp_polarAngle :
      ∀ (f : ℝ → ℝ), Continuous f → (∀ φ : ℝ, f (φ + 2 * Real.pi) = f φ) →
        ∀ z : ℝ × ℝ, z ≠ (0, 0) →
          ContinuousAt (fun w : ℝ × ℝ => f (polarAngle w)) z := by
    intro f hf_cont hf_per z hz
    have hz_cases : 0 < z.1 ∨ 0 < z.2 ∨ z.1 < 0 ∨ z.2 < 0 := by
      by_contra h_none
      push_neg at h_none
      apply hz
      ext <;> dsimp only <;> linarith [h_none.1, h_none.2.1, h_none.2.2.1, h_none.2.2.2]
    rcases hz_cases with hz1 | hz2 | hz1_neg | hz2_neg
    · have h_cont_br : ContinuousAt (fun w : ℝ × ℝ => f (Real.arctan (w.2 / w.1))) z :=
        hf_cont.continuousAt.comp
          (Real.continuous_arctan.continuousAt.comp
            (continuousAt_snd.div continuousAt_fst (ne_of_gt hz1)))
      apply h_cont_br.congr_of_eventuallyEq
      have h_open : IsOpen {w : ℝ × ℝ | 0 < w.1} := isOpen_lt continuous_const continuous_fst
      filter_upwards [h_open.mem_nhds hz1] with w (hw : 0 < w.1)
      unfold polarAngle
      rw [if_pos hw]
    · have h_cont_br :
          ContinuousAt (fun w : ℝ × ℝ => f (Real.pi / 2 - Real.arctan (w.1 / w.2))) z :=
        hf_cont.continuousAt.comp
          (continuousAt_const.sub
            (Real.continuous_arctan.continuousAt.comp
              (continuousAt_fst.div continuousAt_snd (ne_of_gt hz2))))
      apply h_cont_br.congr_of_eventuallyEq
      have h_open : IsOpen {w : ℝ × ℝ | 0 < w.2} := isOpen_lt continuous_const continuous_snd
      filter_upwards [h_open.mem_nhds hz2] with w (hw2 : 0 < w.2)
      unfold polarAngle
      by_cases hw1 : 0 < w.1
      · rw [if_pos hw1]
        have h_inv := Real.arctan_inv_of_pos (div_pos hw1 hw2)
        rw [inv_div] at h_inv
        rw [h_inv]
      · rw [if_neg hw1, if_pos hw2]
    · have h_cont_br :
          ContinuousAt (fun w : ℝ × ℝ => f (Real.pi + Real.arctan (w.2 / w.1))) z :=
        hf_cont.continuousAt.comp
          (continuousAt_const.add
            (Real.continuous_arctan.continuousAt.comp
              (continuousAt_snd.div continuousAt_fst (ne_of_lt hz1_neg))))
      apply h_cont_br.congr_of_eventuallyEq
      have h_open : IsOpen {w : ℝ × ℝ | w.1 < 0} := isOpen_lt continuous_fst continuous_const
      filter_upwards [h_open.mem_nhds hz1_neg] with w (hw1 : w.1 < 0)
      unfold polarAngle
      rw [if_neg (not_lt_of_gt hw1)]
      by_cases hw2 : 0 < w.2
      · rw [if_pos hw2]
        have h_inv := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hw2 hw1)
        rw [inv_div] at h_inv
        have h_eq : Real.pi / 2 - Real.arctan (w.1 / w.2) = Real.pi + Real.arctan (w.2 / w.1) := by
          linarith [h_inv]
        rw [h_eq]
      · rw [if_neg hw2, if_pos hw1]
    · have h_cont_br :
          ContinuousAt (fun w : ℝ × ℝ => f (-(Real.pi / 2) - Real.arctan (w.1 / w.2))) z :=
        hf_cont.continuousAt.comp
          (continuousAt_const.sub
            (Real.continuous_arctan.continuousAt.comp
              (continuousAt_fst.div continuousAt_snd (ne_of_lt hz2_neg))))
      apply h_cont_br.congr_of_eventuallyEq
      have h_open : IsOpen {w : ℝ × ℝ | w.2 < 0} := isOpen_lt continuous_snd continuous_const
      filter_upwards [h_open.mem_nhds hz2_neg] with w (hw2 : w.2 < 0)
      unfold polarAngle
      by_cases hw1 : 0 < w.1
      · rw [if_pos hw1]
        have h_inv := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hw1 hw2)
        rw [inv_div] at h_inv
        have h_eq : Real.arctan (w.2 / w.1) = -(Real.pi / 2) - Real.arctan (w.1 / w.2) := by
          linarith [h_inv]
        rw [h_eq]
      · rw [if_neg hw1, if_neg (not_lt_of_gt hw2)]
        by_cases hw1_neg : w.1 < 0
        · rw [if_pos hw1_neg]
          have h_inv := Real.arctan_inv_of_pos (div_pos_of_neg_of_neg hw1_neg hw2)
          rw [inv_div] at h_inv
          have h_eq :
              Real.pi + Real.arctan (w.2 / w.1) =
                (-(Real.pi / 2) - Real.arctan (w.1 / w.2)) + 2 * Real.pi := by
            linarith [h_inv]
          rw [h_eq, hf_per]
        · rw [if_neg hw1_neg]

  have exists_pos_lower_bound :
      ∀ (R : ℝ → ℝ), Continuous R → (∀ φ : ℝ, R (φ + 2 * Real.pi) = R φ) →
        (∀ φ : ℝ, 0 < R φ) → ∃ m : ℝ, 0 < m ∧ ∀ φ : ℝ, m ≤ R φ := by
    intro R hR_cont hR_per hR_pos
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    have h_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, le_of_lt h2pi_pos⟩
    obtain ⟨φ_min, _, hφ_min_le⟩ :=
      isCompact_Icc.exists_isMinOn h_ne hR_cont.continuousOn
    refine ⟨R φ_min, hR_pos φ_min, ?_⟩
    intro φ
    set k : ℤ := Int.floor (φ / (2 * Real.pi))
    set φ₀ : ℝ := φ - (k : ℝ) * (2 * Real.pi)
    have hφ₀_Icc : φ₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨Int.sub_floor_div_mul_nonneg φ h2pi_pos,
       le_of_lt (Int.sub_floor_div_mul_lt φ h2pi_pos)⟩
    have h_per_fn : Function.Periodic R (2 * Real.pi) := hR_per
    have h_add : φ₀ + (k : ℝ) * (2 * Real.pi) = φ := by ring
    have h_eq : R φ = R φ₀ := by
      rw [← h_add]
      exact h_per_fn.int_mul k φ₀
    rw [h_eq]
    exact hφ_min_le hφ₀_Icc

  obtain ⟨m_R, hm_R_pos, hm_R_le⟩ :=
    exists_pos_lower_bound R_R hRR_sm.continuous hRR_per hRR_pos
  obtain ⟨m_L, hm_L_pos, hm_L_le⟩ :=
    exists_pos_lower_bound R_L hRL_sm.continuous hRL_per hRL_pos

  let K_box : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| ≤ 3 / 4 ∧ |p.1| ≤ 1}
  have hK_box_closed : IsClosed K_box :=
    (isClosed_le continuous_snd.abs continuous_const).inter
      (isClosed_le continuous_fst.abs continuous_const)

  let K_R : Set (ℝ × ℝ) := {p ∈ K_box | m_R ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2}
  have hK_R_closed : IsClosed K_R :=
    hK_box_closed.inter
      (isClosed_le continuous_const
        (((continuous_fst.sub continuous_const).pow 2).add (continuous_snd.pow 2)))

  let K_L : Set (ℝ × ℝ) := {p ∈ K_box | m_L ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2}
  have hK_L_closed : IsClosed K_L :=
    hK_box_closed.inter
      (isClosed_le continuous_const
        (((continuous_fst.add continuous_const).pow 2).add (continuous_snd.pow 2)))

  let g_R : ℝ × ℝ → ℝ :=
    fun p => R_R (polarAngle (p.1 - 1, p.2)) ^ 2 - ((p.1 - 1) ^ 2 + p.2 ^ 2)
  have hg_R_cont : ContinuousOn g_R K_R := by
    intro p hp
    have hp_ne : (p.1 - 1, p.2) ≠ (0, 0) := by
      intro h0
      have h1 : p.1 - 1 = 0 := congrArg Prod.fst h0
      have h2 : p.2 = 0 := congrArg Prod.snd h0
      have h_pos : 0 < m_R ^ 2 := sq_pos_of_pos hm_R_pos
      have h_ge : m_R ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 := hp.2
      rw [h1, h2] at h_ge
      linarith
    have h_shift : Continuous (fun q : ℝ × ℝ => (q.1 - 1, q.2)) :=
      (continuous_fst.sub continuous_const).prodMk continuous_snd
    have h_pa : ContinuousAt (fun q : ℝ × ℝ => R_R (polarAngle (q.1 - 1, q.2))) p := by
      show ContinuousAt
        ((fun w : ℝ × ℝ => R_R (polarAngle w)) ∘ (fun q : ℝ × ℝ => (q.1 - 1, q.2))) p
      exact ContinuousAt.comp
        (continuousAt_comp_polarAngle R_R hRR_sm.continuous hRR_per (p.1 - 1, p.2) hp_ne)
        h_shift.continuousAt
    exact ((h_pa.pow 2).sub
      ((((continuous_fst.sub continuous_const).pow 2).add
        (continuous_snd.pow 2)).continuousAt)).continuousWithinAt

  let g_L : ℝ × ℝ → ℝ :=
    fun p => R_L (polarAngle (p.1 + 1, p.2)) ^ 2 - ((p.1 + 1) ^ 2 + p.2 ^ 2)
  have hg_L_cont : ContinuousOn g_L K_L := by
    intro p hp
    have hp_ne : (p.1 + 1, p.2) ≠ (0, 0) := by
      intro h0
      have h1 : p.1 + 1 = 0 := congrArg Prod.fst h0
      have h2 : p.2 = 0 := congrArg Prod.snd h0
      have h_pos : 0 < m_L ^ 2 := sq_pos_of_pos hm_L_pos
      have h_ge : m_L ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2 := hp.2
      rw [h1, h2] at h_ge
      linarith
    have h_shift : Continuous (fun q : ℝ × ℝ => (q.1 + 1, q.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    have h_pa : ContinuousAt (fun q : ℝ × ℝ => R_L (polarAngle (q.1 + 1, q.2))) p := by
      show ContinuousAt
        ((fun w : ℝ × ℝ => R_L (polarAngle w)) ∘ (fun q : ℝ × ℝ => (q.1 + 1, q.2))) p
      exact ContinuousAt.comp
        (continuousAt_comp_polarAngle R_L hRL_sm.continuous hRL_per (p.1 + 1, p.2) hp_ne)
        h_shift.continuousAt
    exact ((h_pa.pow 2).sub
      ((((continuous_fst.add continuous_const).pow 2).add
        (continuous_snd.pow 2)).continuousAt)).continuousWithinAt

  have hS_R_closed : IsClosed (K_R ∩ g_R ⁻¹' Set.Iic 0) :=
    hg_R_cont.preimage_isClosed_of_isClosed hK_R_closed isClosed_Iic
  have hS_L_closed : IsClosed (K_L ∩ g_L ⁻¹' Set.Iic 0) :=
    hg_L_cont.preimage_isClosed_of_isClosed hK_L_closed isClosed_Iic

  have hM_eq : M_DB = (K_R ∩ g_R ⁻¹' Set.Iic 0) ∩ (K_L ∩ g_L ⁻¹' Set.Iic 0) := by
    ext p
    constructor
    · rintro ⟨hp2, hp1, hpR, hpL⟩
      have hbox : p ∈ K_box := ⟨hp2, hp1⟩
      have hmR : m_R ≤ R_R (polarAngle (p.1 - 1, p.2)) := hm_R_le _
      have hmR_sq : m_R ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 := by
        nlinarith [hm_R_pos, hmR, hpR]
      have hmL : m_L ≤ R_L (polarAngle (p.1 + 1, p.2)) := hm_L_le _
      have hmL_sq : m_L ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2 := by
        nlinarith [hm_L_pos, hmL, hpL]
      refine ⟨⟨⟨hbox, hmR_sq⟩, ?_⟩, ⟨⟨hbox, hmL_sq⟩, ?_⟩⟩
      · show R_R (polarAngle (p.1 - 1, p.2)) ^ 2 - ((p.1 - 1) ^ 2 + p.2 ^ 2) ≤ 0
        linarith
      · show R_L (polarAngle (p.1 + 1, p.2)) ^ 2 - ((p.1 + 1) ^ 2 + p.2 ^ 2) ≤ 0
        linarith
    · rintro ⟨⟨⟨⟨hp2, hp1⟩, _⟩, hgR⟩, ⟨_, hgL⟩⟩
      change R_R (polarAngle (p.1 - 1, p.2)) ^ 2 - ((p.1 - 1) ^ 2 + p.2 ^ 2) ≤ 0 at hgR
      change R_L (polarAngle (p.1 + 1, p.2)) ^ 2 - ((p.1 + 1) ^ 2 + p.2 ^ 2) ≤ 0 at hgL
      exact ⟨hp2, hp1, by linarith, by linarith⟩

  have hM_closed : IsClosed M_DB := by
    rw [hM_eq]
    exact hS_R_closed.inter hS_L_closed

  have hComp_2 : IsCompact (rbgClosedDisk2 2) :=
    isCompact_rbgClosedDisk2 2 (by norm_num)
  have hB_closed : IsClosed B_DB := by
    rw [← hB_eq]
    exact (hComp_2.image hG₁_cont).isClosed
  have hT_closed : IsClosed T_DB := by
    rw [← hT_eq]
    exact (hComp_2.image hG₂_cont).isClosed
  have hΩ_closed : IsClosed Ω_DB := by
    rw [hΩ_eq]
    exact (hM_closed.union hB_closed).union hT_closed

  have hOpenDisk2_open : IsOpen (openDisk2 2) :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

  let O₁ : Set (ℝ × ℝ) := G₁ '' openDisk2 2
  let O₂ : Set (ℝ × ℝ) := G₂ '' openDisk2 2

  have hO₁_pre : O₁ = φ₁ ⁻¹' openDisk2 2 := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      show φ₁ (G₁ z) ∈ openDisk2 2
      rwa [hφ₁G₁]
    · intro hp
      exact ⟨φ₁ p, hp, hG₁φ₁ p⟩

  have hO₂_pre : O₂ = φ₂ ⁻¹' openDisk2 2 := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      show φ₂ (G₂ z) ∈ openDisk2 2
      rwa [hφ₂G₂]
    · intro hp
      exact ⟨φ₂ p, hp, hG₂φ₂ p⟩

  have hO₁_open : IsOpen O₁ := by
    rw [hO₁_pre]
    exact hOpenDisk2_open.preimage hφ₁_cont

  have hO₂_open : IsOpen O₂ := by
    rw [hO₂_pre]
    exact hOpenDisk2_open.preimage hφ₂_cont

  have open_sub_closed : ∀ R : ℝ, openDisk2 R ⊆ rbgClosedDisk2 R := by
    intro R z hz
    have hz_lt : z.1 ^ 2 + z.2 ^ 2 < R ^ 2 := hz
    exact le_of_lt hz_lt

  have hO₁_sub_Ω : O₁ ⊆ Ω_DB := by
    rintro _ ⟨z, hz, rfl⟩
    have hB : G₁ z ∈ B_DB := by
      rw [← hB_eq]
      exact ⟨z, open_sub_closed 2 hz, rfl⟩
    rw [hΩ_eq]
    exact Or.inl (Or.inr hB)

  have hO₂_sub_Ω : O₂ ⊆ Ω_DB := by
    rintro _ ⟨z, hz, rfl⟩
    have hT : G₂ z ∈ T_DB := by
      rw [← hT_eq]
      exact ⟨z, open_sub_closed 2 hz, rfl⟩
    rw [hΩ_eq]
    exact Or.inr hT

  have hO₁_int : O₁ ⊆ interior Ω_DB := hO₁_open.subset_interior_iff.mpr hO₁_sub_Ω
  have hO₂_int : O₂ ⊆ interior Ω_DB := hO₂_open.subset_interior_iff.mpr hO₂_sub_Ω

  have hComp_74 : IsCompact (rbgClosedDisk2 (7 / 4)) :=
    isCompact_rbgClosedDisk2 (7 / 4) (by norm_num)
  let K₁_lobe : Set (ℝ × ℝ) := G₁ '' rbgClosedDisk2 (7 / 4)
  let K₂_lobe : Set (ℝ × ℝ) := G₂ '' rbgClosedDisk2 (7 / 4)
  have hK₁_comp : IsCompact K₁_lobe := hComp_74.image hG₁_cont
  have hK₂_comp : IsCompact K₂_lobe := hComp_74.image hG₂_cont

  have h_cl1_sub_K₁ : closure W₁ ⊆ K₁_lobe := by
    apply closure_minimal _ hK₁_comp.isClosed
    exact Set.image_mono (open_sub_closed (7 / 4))

  have h_cl2_sub_K₂ : closure W₂ ⊆ K₂_lobe := by
    apply closure_minimal _ hK₂_comp.isClosed
    exact Set.image_mono (open_sub_closed (7 / 4))

  have hComp : IsCompact (closure W₁ ∪ closure W₂) :=
    (hK₁_comp.of_isClosed_subset isClosed_closure h_cl1_sub_K₁).union
      (hK₂_comp.of_isClosed_subset isClosed_closure h_cl2_sub_K₂)

  have h74_sub_2 : rbgClosedDisk2 (7 / 4) ⊆ openDisk2 2 := by
    intro z hz
    have hz_sq : z.1 ^ 2 + z.2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := hz
    show z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2
    linarith

  have h_cl1_int : closure W₁ ⊆ interior Ω_DB :=
    h_cl1_sub_K₁.trans ((Set.image_mono h74_sub_2).trans hO₁_int)

  have h_cl2_int : closure W₂ ⊆ interior Ω_DB :=
    h_cl2_sub_K₂.trans ((Set.image_mono h74_sub_2).trans hO₂_int)

  have hInt : closure W₁ ∪ closure W₂ ⊆ interior Ω_DB :=
    Set.union_subset h_cl1_int h_cl2_int

  have hW₁_sub : W₁ ⊆ Ω_DB := subset_closure.trans (h_cl1_int.trans interior_subset)
  have hW₂_sub : W₂ ⊆ Ω_DB := subset_closure.trans (h_cl2_int.trans interior_subset)

  have hWit_in :
      ∀ α : ℝ, G₁ ((63 / 32) * Real.cos α, (63 / 32) * Real.sin α) ∈ interior Ω_DB := by
    intro α
    apply hO₁_int
    refine ⟨((63 / 32) * Real.cos α, (63 / 32) * Real.sin α), ?_, rfl⟩
    show ((63 / 32 : ℝ) * Real.cos α) ^ 2 + ((63 / 32 : ℝ) * Real.sin α) ^ 2 < 2 ^ 2
    have h_cs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    calc ((63 / 32 : ℝ) * Real.cos α) ^ 2 + ((63 / 32 : ℝ) * Real.sin α) ^ 2
        = (63 / 32 : ℝ) ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      _ = (63 / 32 : ℝ) ^ 2 * 1 := by rw [h_cs]
      _ < 2 ^ 2 := by norm_num

  have hWit_out : ((-1 : ℝ), (-1535 / 2048 : ℝ)) ∉ Ω_DB := by
    rw [hΩ_eq]
    rintro ((hqM | hqB) | hqT)
    · have h_le :
          R_L (polarAngle ((-1 : ℝ) + 1, -1535 / 2048)) ^ 2 ≤
            ((-1 : ℝ) + 1) ^ 2 + (-1535 / 2048 : ℝ) ^ 2 := hqM.2.2.2
      have h_pt : (((-1 : ℝ) + 1, (-1535 / 2048 : ℝ)) : ℝ × ℝ) = (0, -1535 / 2048) := by
        ext <;> norm_num
      have h_pa : polarAngle (0, -1535 / 2048) = -(Real.pi / 2) := by
        unfold polarAngle
        norm_num [Real.arctan_zero]
      have h_cos : Real.cos (-(Real.pi / 2)) ≤ 0 := by
        rw [Real.cos_neg, Real.cos_pi_div_two]
      have h_cap_val : rbgWaistCap (-(Real.pi / 2)) = 3 / 4 := by
        have hsin : (Real.sin (-(Real.pi / 2))) ^ 2 = 1 := by
          rw [Real.sin_neg, Real.sin_pi_div_two]
          norm_num
        unfold rbgWaistCap
        simp only [hsin]
        have h_one :
            (1 - rbgTrap (((1 : ℝ) - 1 / 2) / (1 / 4))) +
              rbgTrap (((1 : ℝ) - 1 / 2) / (1 / 4)) * 1 = 1 := by
          ring
        rw [h_one, Real.sqrt_one, div_one]
      have hRL_val : R_L (-(Real.pi / 2)) = 3 / 4 := by
        rw [hRL_cap (-(Real.pi / 2)) h_cos, h_cap_val]
      rw [h_pt, h_pa, hRL_val] at h_le
      norm_num at h_le
    · have hqB1 : (-1535 / 2048 : ℝ) ≤ -3 / 4 := hqB.1
      norm_num at hqB1
    · have hqT1 : (3 / 4 : ℝ) ≤ -1535 / 2048 := hqT.1
      norm_num at hqT1

  exact ⟨hΩ_sub_U, hΩ_closed, hW₁_sub, hW₂_sub, hComp, hInt, hWit_in, hWit_out⟩


theorem rbg_dogbone_static_frontier_eq : ∀ (δ₁ δ₂ θ_b θ_c θ_d : ℝ) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ)
      (R_R R_L R_bulb ρ_lobe : ℝ → ℝ) (G₁ φ₁ G₂_raw φ₂_raw : ℝ × ℝ → ℝ × ℝ),
      0 < δ₁ → δ₁ < Real.pi / 2 →
      0 < δ₂ → δ₂ < Real.pi / 2 →
      0 < θ_b → θ_b < θ_c → θ_c < θ_d → θ_d < 2 * Real.pi →
      ContDiff ℝ (⊤ : ℕ∞) σ₁ →
      (∀ θ ∈ Set.Icc 0 θ_b, 0 < deriv σ₁ θ) →
      σ₁ 0 = δ₁ → σ₁ θ_b = 2 * Real.pi - δ₁ →
      ContDiff ℝ (⊤ : ℕ∞) σ₂ →
      (∀ θ ∈ Set.Icc θ_c θ_d, 0 < deriv σ₂ θ) →
      σ₂ θ_c = δ₂ → σ₂ θ_d = 2 * Real.pi - δ₂ →
      γ₁ θ_b = (-1, -3 / 4) → γ₁ θ_c = (-1, 3 / 4) →
      γ₂ θ_d = (1, 3 / 4) → γ₂ (2 * Real.pi) = (1, -3 / 4) →
      (∀ θ ∈ Set.Ioo θ_b θ_c,
        (γ₁ θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧
        (γ₁ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
      (∀ θ ∈ Set.Ioo θ_d (2 * Real.pi),
        (γ₂ θ).1 ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧
        (γ₂ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
      IsRBGFlatBulbBase R_bulb ρ_lobe →
      IsRBGFlatBulbChart δ₁ R_bulb G₁ φ₁ →
      IsRBGFlatBulbChart δ₂ R_bulb G₂_raw φ₂_raw →
      IsRBGWaistProfilePair θ_b θ_c θ_d γ₁ γ₂ R_R R_L →
      IsClosed (rbgDBFrontierDomain R_R R_L R_bulb) →
      frontier (rbgDBFrontierDomain R_R R_L R_bulb) =
        rbgDBFrontierLoop0 θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ G₁ (fun z => -G₂_raw z) ''
          Set.Icc 0 (2 * Real.pi) :=
by
  intro δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ R_R R_L R_bulb ρ_lobe G₁ φ₁ G₂_raw φ₂_raw
    hδ₁_pos hδ₁_lt hδ₂_pos hδ₂_lt
    hθ_b_pos hθ_bc hθ_cd hθ_d_lt
    hσ₁_sm hσ₁_deriv hσ₁_0 hσ₁_b
    hσ₂_sm hσ₂_deriv hσ₂_c hσ₂_d
    hγ₁_b hγ₁_c hγ₂_d hγ₂_2pi hγ₁_box hγ₂_box
    hBase hChart₁ hChart₂ hWaists hClosed

  
  
  
  have polarAngle_reconstruct :
      ∀ z : ℝ × ℝ,
        (polarRadius z * Real.cos (polarAngle z),
         polarRadius z * Real.sin (polarAngle z)) = z := by
    rintro ⟨x, y⟩
    unfold polarRadius polarAngle
    dsimp only
    set r := Real.sqrt (x ^ 2 + y ^ 2) with hr_def
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    split_ifs with hx_pos hy_pos hx_neg
    · have h_sec : Real.sqrt (1 + (y / x) ^ 2) = r / x := by
        have hx_ne : x ≠ 0 := ne_of_gt hx_pos
        have h1 : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hx_pos)]
      rw [Real.cos_arctan, Real.sin_arctan, h_sec]
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have hr_ne : r ≠ 0 := by intro h0; rw [h0] at hr_sq; nlinarith
      ext <;> field_simp
    · have h_sec : Real.sqrt (1 + (x / y) ^ 2) = r / y := by
        have hy_ne : y ≠ 0 := ne_of_gt hy_pos
        have h1 : 1 + (x / y) ^ 2 = (x ^ 2 + y ^ 2) / y ^ 2 := by field_simp; ring
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hy_pos)]
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan, h_sec]
      have hy_ne : y ≠ 0 := ne_of_gt hy_pos
      have hr_ne : r ≠ 0 := by intro h0; rw [h0] at hr_sq; nlinarith
      ext <;> field_simp
    · have h_sec : Real.sqrt (1 + (y / x) ^ 2) = r / (-x) := by
        have hx_ne : x ≠ 0 := ne_of_lt hx_neg
        have h1 : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / (-x) ^ 2 := by field_simp
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (by linarith)]
      rw [add_comm Real.pi (Real.arctan (y / x)), Real.cos_add_pi, Real.sin_add_pi,
          Real.cos_arctan, Real.sin_arctan, h_sec]
      have hx_ne : x ≠ 0 := ne_of_lt hx_neg
      have hr_ne : r ≠ 0 := by intro h0; rw [h0] at hr_sq; nlinarith
      ext <;> field_simp
    · have hx0 : x = 0 := by linarith
      have hy_le : y ≤ 0 := by linarith
      have hr_eq : r = -y := by
        rw [hr_def, hx0]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hy_le]
      subst hx0
      simp only [zero_div, Real.arctan_zero, sub_zero]
      rw [hr_eq, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ext <;> ring

  have polarAngle_smul_pos :
      ∀ (z : ℝ × ℝ) (c : ℝ), 0 < c → polarAngle (c * z.1, c * z.2) = polarAngle z := by
    rintro ⟨x, y⟩ c hc
    unfold polarAngle
    dsimp only
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have h1 : (0 < c * x) ↔ (0 < x) := mul_pos_iff_of_pos_left hc
    have h2 : (0 < c * y) ↔ (0 < y) := mul_pos_iff_of_pos_left hc
    have h3 : (c * x < 0) ↔ (x < 0) :=
      ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hc h⟩
    simp only [h1, h2, h3, mul_div_mul_left _ _ hc_ne]

  have polarAngle_neg_periodic :
      ∀ (f : ℝ → ℝ), Function.Periodic f (2 * Real.pi) →
        ∀ z : ℝ × ℝ, z ≠ (0, 0) → f (polarAngle (-z) + Real.pi) = f (polarAngle z) := by
    intro f hper z hz
    have hz_sq : 0 < z.1 ^ 2 + z.2 ^ 2 := by
      by_contra hle
      have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      exact hz (Prod.ext h1 h2)
    set r := polarRadius z with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hz_sq
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_neg : polarRadius (-z) = r := by
      rw [hr_def]; unfold polarRadius; simp
    set α := polarAngle z
    set β := polarAngle (-z)
    have hrec_z := polarAngle_reconstruct z
    have hrec_nz := polarAngle_reconstruct (-z)
    rw [hr_neg] at hrec_nz
    have hcos : Real.cos β = Real.cos (α + Real.pi) := by
      have h1 : r * Real.cos β = -z.1 := congrArg Prod.fst hrec_nz
      have h2 : r * Real.cos α = z.1 := congrArg Prod.fst hrec_z
      rw [Real.cos_add_pi]
      apply mul_left_cancel₀ hr_ne; linarith
    have hsin : Real.sin β = Real.sin (α + Real.pi) := by
      have h1 : r * Real.sin β = -z.2 := congrArg Prod.snd hrec_nz
      have h2 : r * Real.sin α = z.2 := congrArg Prod.snd hrec_z
      rw [Real.sin_add_pi]
      apply mul_left_cancel₀ hr_ne; linarith
    rw [Real.cos_eq_cos_iff] at hcos
    rcases hcos with ⟨k, hk | hk⟩
    · have hshift : β + Real.pi = α + ((1 - k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; linarith
      rw [hshift]
      exact hper.int_mul (1 - k) α
    · have hβ_eq : β = 2 * (k : ℝ) * Real.pi - (α + Real.pi) := by linarith
      have hsin_opp : Real.sin (α + Real.pi) = 0 := by
        have h_eq : Real.sin (α + Real.pi) = -Real.sin (α + Real.pi) := by
          calc Real.sin (α + Real.pi) = Real.sin β := hsin.symm
            _ = Real.sin (2 * (k : ℝ) * Real.pi - (α + Real.pi)) := by rw [hβ_eq]
            _ = Real.sin (-(α + Real.pi) + (k : ℝ) * (2 * Real.pi)) := by ring_nf
            _ = Real.sin (-(α + Real.pi)) := Real.sin_add_int_mul_two_pi _ k
            _ = -Real.sin (α + Real.pi) := Real.sin_neg _
        linarith
      rw [Real.sin_eq_zero_iff] at hsin_opp
      rcases hsin_opp with ⟨m, hm⟩
      have hshift : β + Real.pi = α + ((k - m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; linarith
      rw [hshift]
      exact hper.int_mul (k - m + 1) α

  have polarAngle_contAt :
      ∀ (f : ℝ → ℝ), Continuous f → Function.Periodic f (2 * Real.pi) →
        ∀ z : ℝ × ℝ, z ≠ (0, 0) → ContinuousAt (fun w => f (polarAngle w)) z := by
    intro f hf hper z hz
    have hcases : 0 < z.1 ∨ 0 < z.2 ∨ z.1 < 0 ∨ z.2 < 0 := by
      rcases lt_trichotomy 0 z.1 with h1 | h1 | h1
      · exact Or.inl h1
      · rcases lt_trichotomy 0 z.2 with h2 | h2 | h2
        · exact Or.inr (Or.inl h2)
        · exfalso; exact hz (Prod.ext h1.symm h2.symm)
        · exact Or.inr (Or.inr (Or.inr h2))
      · exact Or.inr (Or.inr (Or.inl h1))
    rcases hcases with hx_pos | hy_pos | hx_neg | hy_neg
    · have h_open : IsOpen {w : ℝ × ℝ | 0 < w.1} := isOpen_lt continuous_const continuous_fst
      have h_ev : (fun w : ℝ × ℝ => f (polarAngle w)) =ᶠ[nhds z]
          (fun w => f (Real.arctan (w.2 / w.1))) := by
        filter_upwards [h_open.mem_nhds hx_pos] with w (hw : 0 < w.1)
        unfold polarAngle; split_ifs; rfl
      refine ContinuousAt.congr_of_eventuallyEq ?_ h_ev
      exact hf.continuousAt.comp (Real.continuous_arctan.continuousAt.comp
        (continuousAt_snd.div continuousAt_fst (ne_of_gt hx_pos)))
    · have h_open : IsOpen {w : ℝ × ℝ | 0 < w.2} := isOpen_lt continuous_const continuous_snd
      have h_ev : (fun w : ℝ × ℝ => f (polarAngle w)) =ᶠ[nhds z]
          (fun w => f (Real.pi / 2 - Real.arctan (w.1 / w.2))) := by
        filter_upwards [h_open.mem_nhds hy_pos] with w (hw : 0 < w.2)
        unfold polarAngle
        split_ifs with hw1
        · have h_inv := Real.arctan_inv_of_pos (div_pos hw1 hw)
          rw [inv_div] at h_inv; rw [h_inv]
        · rfl
      refine ContinuousAt.congr_of_eventuallyEq ?_ h_ev
      exact hf.continuousAt.comp (continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp
        (continuousAt_fst.div continuousAt_snd (ne_of_gt hy_pos))))
    · have h_open : IsOpen {w : ℝ × ℝ | w.1 < 0} := isOpen_lt continuous_fst continuous_const
      have h_ev : (fun w : ℝ × ℝ => f (polarAngle w)) =ᶠ[nhds z]
          (fun w => f (Real.pi + Real.arctan (w.2 / w.1))) := by
        filter_upwards [h_open.mem_nhds hx_neg] with w (hw : w.1 < 0)
        unfold polarAngle
        split_ifs with hw1 hw2
        · exfalso; linarith
        · have h_inv := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hw hw2)
          rw [inv_div] at h_inv
          have h_eq : Real.pi / 2 - Real.arctan (w.1 / w.2) = Real.pi + Real.arctan (w.2 / w.1) := by
            linarith
          rw [h_eq]
        · rfl
      refine ContinuousAt.congr_of_eventuallyEq ?_ h_ev
      exact hf.continuousAt.comp (continuousAt_const.add (Real.continuous_arctan.continuousAt.comp
        (continuousAt_snd.div continuousAt_fst (ne_of_lt hx_neg))))
    · have h_open : IsOpen {w : ℝ × ℝ | w.2 < 0} := isOpen_lt continuous_snd continuous_const
      have h_ev : (fun w : ℝ × ℝ => f (polarAngle w)) =ᶠ[nhds z]
          (fun w => f (-(Real.pi / 2) - Real.arctan (w.1 / w.2))) := by
        filter_upwards [h_open.mem_nhds hy_neg] with w (hw : w.2 < 0)
        unfold polarAngle
        split_ifs with hw1 hw2 hw3
        · have h_inv := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hw1 hw)
          rw [inv_div] at h_inv; rw [h_inv]
        · exfalso; linarith
        · have h_inv := Real.arctan_inv_of_pos (div_pos_of_neg_of_neg hw3 hw)
          rw [inv_div] at h_inv
          have h_eq : Real.pi + Real.arctan (w.2 / w.1) =
              (-(Real.pi / 2) - Real.arctan (w.1 / w.2)) + 2 * Real.pi := by linarith
          rw [h_eq]; exact hper _
        · rfl
      refine ContinuousAt.congr_of_eventuallyEq ?_ h_ev
      exact hf.continuousAt.comp (continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp
        (continuousAt_fst.div continuousAt_snd (ne_of_lt hy_neg))))

  have rbgWaistCap_add_pi : ∀ φ : ℝ, rbgWaistCap (φ + Real.pi) = rbgWaistCap φ := by
    intro φ
    unfold rbgWaistCap
    have hsin : (Real.sin (φ + Real.pi)) ^ 2 = (Real.sin φ) ^ 2 := by
      rw [Real.sin_add_pi]; ring
    simp only [hsin]

  have rbgWaistCap_of_sin_sq_one : ∀ φ : ℝ, (Real.sin φ) ^ 2 = 1 → rbgWaistCap φ = 3 / 4 := by
    intro φ hsin_sq
    unfold rbgWaistCap
    dsimp only
    rw [hsin_sq]
    have h1 : (1 - rbgTrap (((1 : ℝ) - 1 / 2) / (1 / 4))) +
        rbgTrap (((1 : ℝ) - 1 / 2) / (1 / 4)) * 1 = 1 := by ring
    rw [h1, Real.sqrt_one, div_one]

  
  
  
  let B_DB : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 ≤ -3 / 4 ∧ p.1 ^ 2 + (p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (p.2 + 1, -p.1)) ^ 2}
  let T_DB : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 3 / 4 ≤ p.2 ∧ p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2}
  let M_DB : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | |p.2| ≤ 3 / 4 ∧ |p.1| ≤ 1 ∧
      R_R (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 ∧
      R_L (polarAngle (p.1 + 1, p.2)) ^ 2 ≤ (p.1 + 1) ^ 2 + p.2 ^ 2}

  have hT_iff_neg_B : ∀ p : ℝ × ℝ, p ∈ T_DB ↔ -p ∈ B_DB := by
    intro p
    change (3 / 4 ≤ p.2 ∧ p.1 ^ 2 + (p.2 - 1) ^ 2 ≤ R_bulb (polarAngle (1 - p.2, p.1)) ^ 2) ↔
      (-p.2 ≤ -3 / 4 ∧ (-p.1) ^ 2 + (-p.2 + 1) ^ 2 ≤ R_bulb (polarAngle (-p.2 + 1, -(-p.1))) ^ 2)
    have h_pt : (1 - p.2, p.1) = (-p.2 + 1, -(-p.1)) := by ext <;> ring
    have h_sq : p.1 ^ 2 + (p.2 - 1) ^ 2 = (-p.1) ^ 2 + (-p.2 + 1) ^ 2 := by ring
    rw [h_pt, h_sq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩⟩

  have bulb_props :
      ∀ (δ a b : ℝ) (σ : ℝ → ℝ) (G φ : ℝ × ℝ → ℝ × ℝ),
        0 < δ → δ < Real.pi / 2 → a < b →
        ContDiff ℝ (⊤ : ℕ∞) σ →
        (∀ θ ∈ Set.Icc a b, 0 < deriv σ θ) →
        σ a = δ → σ b = 2 * Real.pi - δ →
        IsRBGFlatBulbChart δ R_bulb G φ →
        let q := fun θ : ℝ => G (2 * Real.cos (σ θ), 2 * Real.sin (σ θ))
        IsOpen (G '' openDisk2 2) ∧
        G '' openDisk2 2 ⊆ B_DB ∧
        q a = (-1, -3 / 4) ∧
        q b = (1, -3 / 4) ∧
        (∀ θ ∈ Set.Icc a b, q θ ∈ B_DB) ∧
        (∀ θ ∈ Set.Ioo a b, ∀ ε₀ : ℝ, 0 < ε₀ →
          ∃ q' ∈ Metric.ball (q θ) ε₀,
            q' ∉ B_DB ∧ q'.2 < -299 / 400 ∧ (1 < |q'.1| ∨ q'.2 < -3 / 4)) ∧
        (∀ p ∈ B_DB, (p.2 < -3 / 4 ∨ (p.2 = -3 / 4 ∧ 1 < |p.1|)) →
          p ∉ q '' Set.Icc a b → p ∈ G '' openDisk2 2) := by
    intro δ a b σ G φ hδ_pos _hab_pi hab hσ_sm hσ_deriv hσ_a hσ_b hChart
    rcases hChart with ⟨hG_sm, hφ_sm, hφG, hGφ, _, _, hB_eq, hG_y_hi, _, hG_col, _, hG_ext⟩
    have hB_eq' : G '' rbgClosedDisk2 2 = B_DB := hB_eq
    dsimp only
    set q := fun θ : ℝ => G (2 * Real.cos (σ θ), 2 * Real.sin (σ θ))
    have hOpen_pre : G '' openDisk2 2 = φ ⁻¹' openDisk2 2 := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩; simp [hφG z, hz]
      · intro hp; exact ⟨φ p, hp, hGφ p⟩
    have hOpen : IsOpen (G '' openDisk2 2) := by
      rw [hOpen_pre]
      exact (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).preimage
        hφ_sm.continuous
    have hSub_B : G '' openDisk2 2 ⊆ B_DB := by
      rw [← hB_eq']
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, show z.1 ^ 2 + z.2 ^ 2 ≤ 2 ^ 2 from le_of_lt hz, rfl⟩
    have h2_Ico : (2 : ℝ) ∈ Set.Ico (48 / 25 : ℝ) (101 / 50) := ⟨by norm_num, by norm_num⟩
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
    have hqa : q a = (-1, -3 / 4) := by
      change G (2 * Real.cos (σ a), 2 * Real.sin (σ a)) = (-1, -3 / 4)
      rw [hσ_a, hG_col 2 h2_Ico δ ⟨by linarith, by linarith⟩]
      ext <;> [field_simp [hδ_ne]; ring]
    have hqb : q b = (1, -3 / 4) := by
      change G (2 * Real.cos (σ b), 2 * Real.sin (σ b)) = (1, -3 / 4)
      have hc : Real.cos (2 * Real.pi - δ) = Real.cos (-δ) := by
        have : 2 * Real.pi - δ = -δ + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi]
      have hs : Real.sin (2 * Real.pi - δ) = Real.sin (-δ) := by
        have : 2 * Real.pi - δ = -δ + 2 * Real.pi := by ring
        rw [this, Real.sin_add_two_pi]
      rw [hσ_b, hc, hs, hG_col 2 h2_Ico (-δ) ⟨by linarith, by linarith⟩]
      ext
      · field_simp [hδ_ne]
      · ring
    have hq_in_B : ∀ θ ∈ Set.Icc a b, q θ ∈ B_DB := by
      intro θ _
      rw [← hB_eq']
      refine ⟨(2 * Real.cos (σ θ), 2 * Real.sin (σ θ)), ?_, rfl⟩
      show (2 * Real.cos (σ θ)) ^ 2 + (2 * Real.sin (σ θ)) ^ 2 ≤ 2 ^ 2
      have hcs := Real.cos_sq_add_sin_sq (σ θ)
      nlinarith
    have hσ_mono : StrictMonoOn σ (Set.Icc a b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a b) hσ_sm.continuous.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      exact hσ_deriv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    refine ⟨hOpen, hSub_B, hqa, hqb, hq_in_B, ?_, ?_⟩
    · intro θ hθ ε₀ hε₀
      have hα_lo : δ < σ θ := by
        rw [← hσ_a]
        exact hσ_mono ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩ hθ.1
      have hα_hi : σ θ < 2 * Real.pi - δ := by
        rw [← hσ_b]
        exact hσ_mono ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩ ⟨le_of_lt hab, le_rfl⟩ hθ.2
      set α := σ θ
      let c_rad : ℝ → ℝ × ℝ := fun s => G (s * Real.cos α, s * Real.sin α)
      have hc_cont : Continuous c_rad :=
        hG_sm.continuous.comp ((continuous_id.mul continuous_const).prodMk
          (continuous_id.mul continuous_const))
      obtain ⟨η_s, hη_s_pos, hη_s_dist⟩ :=
        Metric.continuousAt_iff.mp hc_cont.continuousAt ε₀ hε₀
      set step := min (η_s / 2) (1 / 100)
      have hstep_pos : 0 < step := lt_min (by linarith) (by norm_num)
      have hstep_lt_η : step < η_s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hstep_le : step ≤ 1 / 100 := min_le_right _ _
      set s := 2 + step
      have hs_Ioo : s ∈ Set.Ioo (2 : ℝ) (101 / 50) := ⟨by linarith, by linarith⟩
      have hs_dist : dist s 2 < η_s := by
        rw [Real.dist_eq]
        have : s - 2 = step := by ring
        rw [this, abs_of_pos hstep_pos]
        exact hstep_lt_η
      have hball : c_rad s ∈ Metric.ball (q θ) ε₀ := by
        rw [Metric.mem_ball]
        exact hη_s_dist hs_dist
      have hs_norm : (s * Real.cos α) ^ 2 + (s * Real.sin α) ^ 2 = s ^ 2 := by
        calc (s * Real.cos α) ^ 2 + (s * Real.sin α) ^ 2
          _ = s ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
          _ = s ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = s ^ 2 := mul_one _
      have hnot_B : c_rad s ∉ B_DB := by
        rw [← hB_eq']
        rintro ⟨w, hw, hw_eq⟩
        have hw_id : w = (s * Real.cos α, s * Real.sin α) := by
          calc w = φ (G w) := (hφG w).symm
            _ = φ (c_rad s) := by rw [hw_eq]
            _ = (s * Real.cos α, s * Real.sin α) := hφG _
        have hw_sq : w.1 ^ 2 + w.2 ^ 2 ≤ 2 ^ 2 := hw
        rw [hw_id] at hw_sq
        dsimp only at hw_sq
        rw [hs_norm] at hw_sq
        nlinarith [hs_Ioo.1]
      have hz_disk : (s * Real.cos α, s * Real.sin α) ∈ openDisk2 (101 / 50) := by
        show (s * Real.cos α) ^ 2 + (s * Real.sin α) ^ 2 < (101 / 50 : ℝ) ^ 2
        rw [hs_norm]
        nlinarith [hs_Ioo.1, hs_Ioo.2]
      exact ⟨c_rad s, hball, hnot_B, hG_y_hi _ hz_disk, hG_ext s hs_Ioo α ⟨hα_lo, hα_hi⟩⟩
    · intro p hpB hp_cond hp_not_q
      have hp_img : p ∈ G '' rbgClosedDisk2 2 := by rwa [hB_eq']
      rcases hp_img with ⟨z₀, hz₀, hz₀_eq⟩
      have hz₀_id : φ p = z₀ := by rw [← hz₀_eq, hφG z₀]
      set z := φ p
      have hz_le : z.1 ^ 2 + z.2 ^ 2 ≤ 4 := by
        have : z₀.1 ^ 2 + z₀.2 ^ 2 ≤ 2 ^ 2 := hz₀
        rw [← hz₀_id] at this
        linarith
      rcases lt_or_eq_of_le hz_le with hz_lt | hz_eq
      · refine ⟨z, ?_, hGφ p⟩
        show z.1 ^ 2 + z.2 ^ 2 < 2 ^ 2
        linarith
      · exfalso
        have hr_z : polarRadius z = 2 := by
          unfold polarRadius
          rw [hz_eq]
          norm_num
        have hrec := polarAngle_reconstruct z
        rw [hr_z] at hrec
        set a₀ := polarAngle z
        have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
        set k := Int.floor ((a₀ + δ) / (2 * Real.pi))
        set α := a₀ - (k : ℝ) * (2 * Real.pi)
        have hα_lo : -δ ≤ α := by
          have := Int.sub_floor_div_mul_nonneg (a₀ + δ) h2pi_pos
          dsimp only [α, k] at this ⊢
          linarith
        have hα_hi : α < 2 * Real.pi - δ := by
          have := Int.sub_floor_div_mul_lt (a₀ + δ) h2pi_pos
          dsimp only [α, k] at this ⊢
          linarith
        have hz_α : (2 * Real.cos α, 2 * Real.sin α) = z := by
          have ha₀ : a₀ = α + (k : ℝ) * (2 * Real.pi) := by dsimp only [α]; ring
          rw [← hrec, ha₀, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
        have hp_Gα : G (2 * Real.cos α, 2 * Real.sin α) = p := by
          rw [hz_α, hGφ p]
        rcases le_or_gt α δ with hα_le_δ | hα_gt_δ
        · have hp_col := hG_col 2 h2_Ico α ⟨by linarith, by linarith⟩
          rw [hp_Gα] at hp_col
          have hp1 : p.1 = -α / δ := congrArg Prod.fst hp_col
          have hp2 : p.2 = -3 / 4 := by
            have := congrArg Prod.snd hp_col
            dsimp only at this
            linarith
          have hp1_abs : |p.1| ≤ 1 := by
            rw [hp1, abs_div, abs_neg, abs_of_pos hδ_pos, div_le_one hδ_pos, abs_le]
            exact ⟨hα_lo, hα_le_δ⟩
          rcases hp_cond with hlt | ⟨_, hgt⟩ <;> linarith
        · have hα_Icc : α ∈ Set.Icc (σ a) (σ b) := by
            rw [hσ_a, hσ_b]
            exact ⟨le_of_lt hα_gt_δ, le_of_lt hα_hi⟩
          obtain ⟨θ, hθ_Icc, hσ_θ⟩ :=
            intermediate_value_Icc (le_of_lt hab) hσ_sm.continuous.continuousOn hα_Icc
          apply hp_not_q
          refine ⟨θ, hθ_Icc, ?_⟩
          show G (2 * Real.cos (σ θ), 2 * Real.sin (σ θ)) = p
          rw [hσ_θ, hp_Gα]

  
  
  
  have waist_props :
      ∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ) (R : ℝ → ℝ),
        a < b →
        γ a = (-1, -3 / 4) → γ b = (-1, 3 / 4) →
        (∀ θ ∈ Set.Ioo a b,
          (γ θ).1 ∈ Set.Ioo (-1 : ℝ) (-1 / 4) ∧ (γ θ).2 ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4)) →
        (∀ φ : ℝ, 0 < R φ ∧ R φ < 5 / 4) →
        (∀ φ : ℝ, 0 ≤ Real.cos φ → R φ = rbgWaistCap φ) →
        (∀ θ ∈ Set.Icc a b,
          (-(γ θ).1 - 1) ^ 2 + (γ θ).2 ^ 2 = R (polarAngle (-(γ θ).1 - 1, (γ θ).2)) ^ 2) →
        (∀ φ : ℝ, Real.cos φ ≤ 0 →
          ∃ θ ∈ Set.Icc a b, (1 + R φ * Real.cos φ, R φ * Real.sin φ) = (-(γ θ).1, (γ θ).2)) →
        let Γ := fun θ : ℝ => (-(γ θ).1, (γ θ).2)
        (∀ θ ∈ Set.Icc a b,
          1 / 4 ≤ (Γ θ).1 ∧ (Γ θ).1 ≤ 1 ∧ |(Γ θ).2| ≤ 3 / 4 ∧
          R (polarAngle ((Γ θ).1 - 1, (Γ θ).2)) ^ 2 = ((Γ θ).1 - 1) ^ 2 + (Γ θ).2 ^ 2 ∧
          (5 / 4 : ℝ) ^ 2 ≤ ((Γ θ).1 + 1) ^ 2 + (Γ θ).2 ^ 2) ∧
        (∀ θ ∈ Set.Ioo a b, ∀ ε₀ : ℝ, 0 < ε₀ →
          ∃ q' ∈ Metric.ball (Γ θ) ε₀,
            |q'.2| < 3 / 4 ∧ (q'.1 - 1) ^ 2 + q'.2 ^ 2 < R (polarAngle (q'.1 - 1, q'.2)) ^ 2) ∧
        (∀ Y : ℝ, |Y| < 3 / 4 →
          ((1 : ℝ) - 1) ^ 2 + Y ^ 2 < R (polarAngle ((1 : ℝ) - 1, Y)) ^ 2) ∧
        (∀ p : ℝ × ℝ, p.1 < 1 → |p.2| ≤ 3 / 4 → p ∉ Γ '' Set.Icc a b →
          (|p.2| < 3 / 4 → R (polarAngle (p.1 - 1, p.2)) ^ 2 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2 →
            R (polarAngle (p.1 - 1, p.2)) ^ 2 < (p.1 - 1) ^ 2 + p.2 ^ 2) ∧
          ((p.2 = -3 / 4 ∨ p.2 = 3 / 4) →
            R (polarAngle (p.1 - 1, p.2)) ^ 2 < (p.1 - 1) ^ 2 + p.2 ^ 2)) := by
    intro a b γ R _hab hγa hγb hγ_in hR_bds hR_cap hR_on hR_surj
    dsimp only
    set Γ := fun θ : ℝ => (-(γ θ).1, (γ θ).2)
    have hΓ_arc : ∀ θ ∈ Set.Icc a b,
        1 / 4 ≤ (Γ θ).1 ∧ (Γ θ).1 ≤ 1 ∧ |(Γ θ).2| ≤ 3 / 4 ∧
        R (polarAngle ((Γ θ).1 - 1, (Γ θ).2)) ^ 2 = ((Γ θ).1 - 1) ^ 2 + (Γ θ).2 ^ 2 ∧
        (5 / 4 : ℝ) ^ 2 ≤ ((Γ θ).1 + 1) ^ 2 + (Γ θ).2 ^ 2 := by
      intro θ hθ
      have hbox : 1 / 4 ≤ (Γ θ).1 ∧ (Γ θ).1 ≤ 1 ∧ |(Γ θ).2| ≤ 3 / 4 := by
        rcases eq_or_lt_of_le hθ.1 with rfl | hgt
        · dsimp only [Γ]; rw [hγa]; norm_num
        · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
          · dsimp only [Γ]; rw [hγb]; norm_num
          · obtain ⟨hx, hy⟩ := hγ_in θ ⟨hgt, hlt⟩
            dsimp only [Γ]
            refine ⟨by linarith [hx.2], by linarith [hx.1],
              abs_le.mpr ⟨by linarith [hy.1], hy.2⟩⟩
      refine ⟨hbox.1, hbox.2.1, hbox.2.2, (hR_on θ hθ).symm, ?_⟩
      nlinarith [hbox.1, sq_nonneg (Γ θ).2]
    refine ⟨hΓ_arc, ?_, ?_, ?_⟩
    · intro θ hθ ε₀ hε₀
      obtain ⟨hx_in, hy_in⟩ := hγ_in θ hθ
      set p := Γ θ
      have hp1_lo : 1 / 4 < p.1 := by dsimp only [p, Γ]; linarith [hx_in.2]
      have hp1_hi : p.1 < 1 := by dsimp only [p, Γ]; linarith [hx_in.1]
      have hp2_abs : |p.2| ≤ 3 / 4 := by
        dsimp only [p, Γ]
        exact abs_le.mpr ⟨by linarith [hy_in.1], hy_in.2⟩
      set η := min (1 / 2 : ℝ) (ε₀ / 2)
      have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
      have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
      have hη_lt_ε : η < ε₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      set c := 1 - η
      have hc_pos : 0 < c := by dsimp only [c]; linarith
      have hc_lt1 : c < 1 := by dsimp only [c]; linarith
      let q' : ℝ × ℝ := (1 + c * (p.1 - 1), c * p.2)
      have hq'_ball : q' ∈ Metric.ball p ε₀ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        dsimp only [q', c]
        rw [Real.dist_eq, Real.dist_eq]
        have hd1 : |(1 + (1 - η) * (p.1 - 1)) - p.1| = η * (1 - p.1) := by
          have : (1 + (1 - η) * (p.1 - 1)) - p.1 = η * (1 - p.1) := by ring
          rw [this, abs_of_pos (mul_pos hη_pos (by linarith))]
        have hd2 : |(1 - η) * p.2 - p.2| = η * |p.2| := by
          have : (1 - η) * p.2 - p.2 = (-η) * p.2 := by ring
          rw [this, abs_mul, abs_neg, abs_of_pos hη_pos]
        rw [hd1, hd2]
        exact ⟨by nlinarith, by nlinarith⟩
      have hq'2_lt : |q'.2| < 3 / 4 := by
        dsimp only [q']
        rw [abs_mul, abs_of_pos hc_pos]
        nlinarith
      have hpa : polarAngle (q'.1 - 1, q'.2) = polarAngle (p.1 - 1, p.2) := by
        have hv : (q'.1 - 1, q'.2) = (c * (p.1 - 1), c * p.2) := by
          dsimp only [q']; ext <;> ring
        rw [hv]
        exact polarAngle_smul_pos (p.1 - 1, p.2) c hc_pos
      refine ⟨q', hq'_ball, hq'2_lt, ?_⟩
      rw [hpa]
      have hR_pos := (hR_bds (polarAngle (p.1 - 1, p.2))).1
      have h_on_θ := hR_on θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩
      change (1 + c * (p.1 - 1) - 1) ^ 2 + (c * p.2) ^ 2 < R (polarAngle (p.1 - 1, p.2)) ^ 2
      have h_scale : (1 + c * (p.1 - 1) - 1) ^ 2 + (c * p.2) ^ 2 =
          c ^ 2 * ((p.1 - 1) ^ 2 + p.2 ^ 2) := by ring
      have hp_eq_R : (p.1 - 1) ^ 2 + p.2 ^ 2 = R (polarAngle (p.1 - 1, p.2)) ^ 2 := h_on_θ
      rw [h_scale, hp_eq_R]
      have hc_sq : c ^ 2 < 1 := by nlinarith
      nlinarith [sq_pos_of_pos hR_pos]
    · intro Y hY
      have hpa_cases : polarAngle ((1 : ℝ) - 1, Y) = Real.pi / 2 ∨
          polarAngle ((1 : ℝ) - 1, Y) = -(Real.pi / 2) := by
        rw [sub_self]
        unfold polarAngle
        dsimp only
        split_ifs with h1 h2
        · exfalso; linarith
        · left; simp [zero_div, Real.arctan_zero]
        · right; simp [zero_div, Real.arctan_zero]
      have hR_val : R (polarAngle ((1 : ℝ) - 1, Y)) = 3 / 4 := by
        rcases hpa_cases with hpa | hpa
        · rw [hpa, hR_cap (Real.pi / 2) (by rw [Real.cos_pi_div_two])]
          exact rbgWaistCap_of_sin_sq_one (Real.pi / 2) (by rw [Real.sin_pi_div_two]; norm_num)
        · rw [hpa, hR_cap (-(Real.pi / 2)) (by rw [Real.cos_neg, Real.cos_pi_div_two])]
          exact rbgWaistCap_of_sin_sq_one (-(Real.pi / 2))
            (by rw [Real.sin_neg, Real.sin_pi_div_two]; norm_num)
      rw [hR_val, sub_self]
      have hY_lu := abs_lt.mp hY
      nlinarith
    · intro p hp1 hp2 hp_not_Γ
      set v : ℝ × ℝ := (p.1 - 1, p.2)
      set r := polarRadius v with hr_def
      have hv_sq_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
        dsimp only [v]; nlinarith [sq_nonneg p.2]
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_sq_pos
      have hr_sq : r ^ 2 = (p.1 - 1) ^ 2 + p.2 ^ 2 := Real.sq_sqrt (le_of_lt hv_sq_pos)
      set φ := polarAngle v
      have hrec := polarAngle_reconstruct v
      have hrcos : r * Real.cos φ = p.1 - 1 := congrArg Prod.fst hrec
      have hrsin : r * Real.sin φ = p.2 := congrArg Prod.snd hrec
      have hcos_neg : Real.cos φ < 0 := by nlinarith
      obtain ⟨θ, hθ_Icc, hθ_eq⟩ := hR_surj φ (le_of_lt hcos_neg)
      have hΓ_θ := hΓ_arc θ hθ_Icc
      have hR_pos : 0 < R φ := (hR_bds φ).1
      have hR_ne_r : R φ ≠ r := by
        intro hEq
        apply hp_not_Γ
        refine ⟨θ, hθ_Icc, ?_⟩
        dsimp only [Γ]
        rw [← hθ_eq, hEq, hrcos, hrsin]
        ext <;> simp
      have hRsin_abs : |R φ * Real.sin φ| ≤ 3 / 4 := by
        have h2 : R φ * Real.sin φ = (Γ θ).2 := congrArg Prod.snd hθ_eq
        rw [h2]
        exact hΓ_θ.2.2.1
      constructor
      · intro _ hle
        rw [← hr_sq] at hle ⊢
        have hle_r : R φ ≤ r := by nlinarith
        have hlt_r : R φ < r := lt_of_le_of_ne hle_r hR_ne_r
        nlinarith
      · rintro (hp2_lo | hp2_hi)
        · rw [hp2_lo] at hrsin
          have hsin_neg : Real.sin φ < 0 := by nlinarith
          have hRsin_ge : -(3 / 4 : ℝ) ≤ R φ * Real.sin φ := (abs_le.mp hRsin_abs).1
          have hle_r : R φ ≤ r := by nlinarith
          have hlt_r : R φ < r := lt_of_le_of_ne hle_r hR_ne_r
          rw [← hr_sq]; nlinarith
        · rw [hp2_hi] at hrsin
          have hsin_pos : 0 < Real.sin φ := by nlinarith
          have hRsin_le : R φ * Real.sin φ ≤ 3 / 4 := (abs_le.mp hRsin_abs).2
          have hle_r : R φ ≤ r := by nlinarith
          have hlt_r : R φ < r := lt_of_le_of_ne hle_r hR_ne_r
          rw [← hr_sq]; nlinarith

  
  
  
  rcases hBase with ⟨_, _, _, hRb_flat, _⟩
  rcases hWaists with ⟨hRR_sm, hRR_per, hRR_bds, hRL_sm, hRL_per, hRL_bds,
    _, hRR_cap, _, hRL_cap, hRR_on, hRR_surj, hRL_on, hRL_surj⟩

  set Ω_DB : Set (ℝ × ℝ) := rbgDBFrontierDomain R_R R_L R_bulb

  have flat_shelf_bot :
      ∀ q : ℝ × ℝ, |q.1| < 1 → -49 / 64 < q.2 → q.2 < -3 / 4 → q ∈ B_DB := by
    intro q hq1 hq2_lo hq2_hi
    refine ⟨le_of_lt hq2_hi, ?_⟩
    set h := q.2 + 1
    have hh_lo : 15 / 64 < h := by dsimp only [h]; linarith
    have hh_hi : h < 1 / 4 := by dsimp only [h]; linarith
    set v : ℝ × ℝ := (h, -q.1)
    set r' := polarRadius v
    have hv_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by dsimp only [v]; nlinarith [sq_nonneg q.1]
    have hr'_pos : 0 < r' := Real.sqrt_pos.mpr hv_pos
    have hr'_sq : r' ^ 2 = q.1 ^ 2 + (q.2 + 1) ^ 2 := by
      have := Real.sq_sqrt (le_of_lt hv_pos)
      dsimp only [r', polarRadius, v, h] at this ⊢
      linarith
    set ψ := polarAngle v
    have hrec := polarAngle_reconstruct v
    have hrcos : r' * Real.cos ψ = h := congrArg Prod.fst hrec
    have hrsin : r' * Real.sin ψ = -q.1 := congrArg Prod.snd hrec
    have hcos_pos : 0 < Real.cos ψ := by nlinarith
    have hcone : |Real.sin ψ| ≤ (9 / 2) * Real.cos ψ := by
      have h_abs : r' * |Real.sin ψ| = |q.1| := by
        calc r' * |Real.sin ψ| = |r' * Real.sin ψ| := by
              rw [abs_mul, abs_of_pos hr'_pos]
          _ = |-q.1| := by rw [hrsin]
          _ = |q.1| := abs_neg q.1
      have h_rhs : r' * ((9 / 2) * Real.cos ψ) = (9 / 2) * h := by
        calc r' * ((9 / 2) * Real.cos ψ) = (9 / 2) * (r' * Real.cos ψ) := by ring
          _ = (9 / 2) * h := by rw [hrcos]
      have h_lt : |q.1| < (9 / 2) * h := by linarith
      nlinarith
    have hRb_eq := hRb_flat ψ hcos_pos hcone
    have hRb_cos : R_bulb ψ * Real.cos ψ = 1 / 4 := by
      rw [hRb_eq]
      exact div_mul_cancel₀ (1 / 4) (ne_of_gt hcos_pos)
    have hr'_le : r' ≤ R_bulb ψ := by nlinarith
    rw [← hr'_sq]
    nlinarith

  have neck_shelf_interior :
      ∀ p : ℝ × ℝ, |p.1| < 1 → |p.2| ≤ 3 / 4 →
        R_R (polarAngle (p.1 - 1, p.2)) ^ 2 < (p.1 - 1) ^ 2 + p.2 ^ 2 →
        R_L (polarAngle (p.1 + 1, p.2)) ^ 2 < (p.1 + 1) ^ 2 + p.2 ^ 2 →
        p ∈ interior Ω_DB := by
    intro p hp1 hp2 hlt_R hlt_L
    have hp1_lu := abs_lt.mp hp1
    have hzR_ne : (p.1 - 1, p.2) ≠ (0, 0) := by
      intro h0
      have : p.1 - 1 = 0 := congrArg Prod.fst h0
      linarith
    have hzL_ne : (p.1 + 1, p.2) ≠ (0, 0) := by
      intro h0
      have : p.1 + 1 = 0 := congrArg Prod.fst h0
      linarith
    let g_R : ℝ × ℝ → ℝ :=
      fun q => (q.1 - 1) ^ 2 + q.2 ^ 2 - R_R (polarAngle (q.1 - 1, q.2)) ^ 2
    let g_L : ℝ × ℝ → ℝ :=
      fun q => (q.1 + 1) ^ 2 + q.2 ^ 2 - R_L (polarAngle (q.1 + 1, q.2)) ^ 2
    have hgR_cont : ContinuousAt g_R p := by
      have hsh : Continuous (fun q : ℝ × ℝ => (q.1 - 1, q.2)) :=
        (continuous_fst.sub continuous_const).prodMk continuous_snd
      have hpa : ContinuousAt (fun q : ℝ × ℝ => R_R (polarAngle (q.1 - 1, q.2))) p :=
        ContinuousAt.comp (g := fun w => R_R (polarAngle w))
          (polarAngle_contAt R_R hRR_sm.continuous hRR_per (p.1 - 1, p.2) hzR_ne)
          hsh.continuousAt
      exact ((((continuous_fst.sub continuous_const).pow 2).add
        (continuous_snd.pow 2)).continuousAt).sub (hpa.pow 2)
    have hgL_cont : ContinuousAt g_L p := by
      have hsh : Continuous (fun q : ℝ × ℝ => (q.1 + 1, q.2)) :=
        (continuous_fst.add continuous_const).prodMk continuous_snd
      have hpa : ContinuousAt (fun q : ℝ × ℝ => R_L (polarAngle (q.1 + 1, q.2))) p :=
        ContinuousAt.comp (g := fun w => R_L (polarAngle w))
          (polarAngle_contAt R_L hRL_sm.continuous hRL_per (p.1 + 1, p.2) hzL_ne)
          hsh.continuousAt
      exact ((((continuous_fst.add continuous_const).pow 2).add
        (continuous_snd.pow 2)).continuousAt).sub (hpa.pow 2)
    have hgR_pos : 0 < g_R p := by dsimp only [g_R]; linarith
    have hgL_pos : 0 < g_L p := by dsimp only [g_L]; linarith
    have h_nhds : {q : ℝ × ℝ | 0 < g_R q ∧ 0 < g_L q} ∈ nhds p :=
      Filter.inter_mem (hgR_cont.eventually (lt_mem_nhds hgR_pos))
        (hgL_cont.eventually (lt_mem_nhds hgL_pos))
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_ball⟩ := Metric.mem_nhds_iff.mp h_nhds
    set ρ := min (min ρ₀ (1 / 64)) ((1 - |p.1|) / 2)
    have hρ_pos : 0 < ρ := lt_min (lt_min hρ₀_pos (by norm_num)) (by linarith)
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds p hρ_pos) ?_
    intro q hq
    have hρ_le_ρ₀ : ρ ≤ ρ₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hρ_le_64 : ρ ≤ 1 / 64 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hρ_le_x : ρ ≤ (1 - |p.1|) / 2 := min_le_right _ _
    obtain ⟨hdx, hdy⟩ : dist q.1 p.1 < ρ ∧ dist q.2 p.2 < ρ := by
      have hball_q : dist q p < ρ := Metric.mem_ball.mp hq
      rwa [Prod.dist_eq, max_lt_iff] at hball_q
    rw [Real.dist_eq] at hdx hdy
    have hq1_abs : |q.1| < 1 := by
      have htri : |q.1| ≤ |p.1| + |q.1 - p.1| := by
        have := abs_add_le p.1 (q.1 - p.1)
        ring_nf at this ⊢
        exact this
      linarith
    have hq2_abs : |q.2| < 49 / 64 := by
      have htri : |q.2| ≤ |p.2| + |q.2 - p.2| := by
        have := abs_add_le p.2 (q.2 - p.2)
        ring_nf at this ⊢
        exact this
      linarith
    rcases lt_or_ge q.2 (-3 / 4) with hq2_bot | hq2_ge
    · exact Or.inl (Or.inr (flat_shelf_bot q hq1_abs (by linarith [(abs_lt.mp hq2_abs).1]) hq2_bot))
    · rcases lt_or_ge (3 / 4) q.2 with hq2_top | hq2_le
      · refine Or.inr ((hT_iff_neg_B q).mpr ?_)
        apply flat_shelf_bot (-q)
        · simp [hq1_abs]
        · show -49 / 64 < -q.2; linarith [(abs_lt.mp hq2_abs).2]
        · show -q.2 < -3 / 4; linarith
      · refine Or.inl (Or.inl ?_)
        have hq_ρ₀ : q ∈ Metric.ball p ρ₀ :=
          Metric.ball_subset_ball hρ_le_ρ₀ hq
        obtain ⟨hgR_q, hgL_q⟩ := hρ₀_ball hq_ρ₀
        dsimp only [g_R, g_L] at hgR_q hgL_q
        exact ⟨abs_le.mpr ⟨by linarith [hq2_ge], hq2_le⟩, le_of_lt hq1_abs,
          by linarith, by linarith⟩

  
  
  
  set G₂ : ℝ × ℝ → ℝ × ℝ := fun z => -G₂_raw z
  set Γ₀ : ℝ → ℝ × ℝ := rbgDBFrontierLoop0 θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ G₁ G₂
  let q₁ : ℝ → ℝ × ℝ := fun θ => G₁ (2 * Real.cos (σ₁ θ), 2 * Real.sin (σ₁ θ))
  let q₂_raw : ℝ → ℝ × ℝ := fun θ => G₂_raw (2 * Real.cos (σ₂ θ), 2 * Real.sin (σ₂ θ))
  let Γ₁ : ℝ → ℝ × ℝ := fun θ => (-(γ₁ θ).1, (γ₁ θ).2)
  let γ₂_neg : ℝ → ℝ × ℝ := fun θ => -γ₂ θ
  let R_L_rot : ℝ → ℝ := fun φ => R_L (φ + Real.pi)
  let Γ₂_rot : ℝ → ℝ × ℝ := fun θ => (-(γ₂_neg θ).1, (γ₂_neg θ).2)

  obtain ⟨hO₁_open, hO₁_sub_B, hq₁_0, hq₁_b, hq₁_in_B, hq₁_ext, hq₁_core⟩ :=
    bulb_props δ₁ 0 θ_b σ₁ G₁ φ₁ hδ₁_pos hδ₁_lt hθ_b_pos hσ₁_sm hσ₁_deriv hσ₁_0 hσ₁_b hChart₁

  obtain ⟨hO₂_raw_open, hO₂_raw_sub_B, hq₂_c, hq₂_d, hq₂_in_B, hq₂_ext, hq₂_core⟩ :=
    bulb_props δ₂ θ_c θ_d σ₂ G₂_raw φ₂_raw hδ₂_pos hδ₂_lt hθ_cd hσ₂_sm hσ₂_deriv hσ₂_c hσ₂_d hChart₂

  obtain ⟨hW₁_arc, hW₁_ext, hW₁_vert, hW₁_strict⟩ :=
    waist_props θ_b θ_c γ₁ R_R hθ_bc hγ₁_b hγ₁_c hγ₁_box hRR_bds hRR_cap hRR_on hRR_surj

  have hW₂_dual := waist_props θ_d (2 * Real.pi) γ₂_neg R_L_rot hθ_d_lt
    (by dsimp only [γ₂_neg]; rw [hγ₂_d]; ext <;> norm_num)
    (by dsimp only [γ₂_neg]; rw [hγ₂_2pi]; ext <;> norm_num)
    (by
      intro θ hθ
      obtain ⟨hx, hy⟩ := hγ₂_box θ hθ
      simp only [γ₂_neg, Prod.fst_neg, Prod.snd_neg]
      exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩,
             ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩)
    (fun φ => hRL_bds (φ + Real.pi))
    (by
      intro φ hcos
      dsimp only [R_L_rot]
      rw [hRL_cap (φ + Real.pi) (by rw [Real.cos_add_pi]; linarith), rbgWaistCap_add_pi])
    (by
      intro θ hθ
      have hz_ne : (-(γ₂ θ).1 + 1, (γ₂ θ).2) ≠ (0, 0) := by
        rcases eq_or_lt_of_le hθ.1 with rfl | hgt
        · rw [hγ₂_d]; intro h0; have := congrArg Prod.snd h0; norm_num at this
        · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
          · rw [hγ₂_2pi]; intro h0; have := congrArg Prod.snd h0; norm_num at this
          · obtain ⟨hx, _⟩ := hγ₂_box θ ⟨hgt, hlt⟩
            intro h0
            have : -(γ₂ θ).1 + 1 = 0 := congrArg Prod.fst h0
            linarith [hx.2]
      have hneg_eq : (-(γ₂_neg θ).1 - 1, (γ₂_neg θ).2) = -(-(γ₂ θ).1 + 1, (γ₂ θ).2) := by
        ext
        · simp [γ₂_neg]; ring
        · simp [γ₂_neg]
      dsimp only [R_L_rot]
      rw [hneg_eq, polarAngle_neg_periodic R_L hRL_per _ hz_ne]
      have h_lhs : (-(γ₂_neg θ).1 - 1) ^ 2 + (γ₂_neg θ).2 ^ 2 =
          (-(γ₂ θ).1 + 1) ^ 2 + (γ₂ θ).2 ^ 2 := by
        simp only [γ₂_neg, Prod.fst_neg, Prod.snd_neg]; ring
      rw [h_lhs]
      exact hRL_on θ hθ)
    (by
      intro φ hcos
      obtain ⟨θ, hθ_Icc, hθ_eq⟩ :=
        hRL_surj (φ + Real.pi) (by rw [Real.cos_add_pi]; linarith)
      refine ⟨θ, hθ_Icc, ?_⟩
      have h1 := congrArg Prod.fst hθ_eq
      have h2 := congrArg Prod.snd hθ_eq
      simp only [R_L_rot, γ₂_neg, Prod.fst_neg, Prod.snd_neg] at h1 h2 ⊢
      rw [Real.cos_add_pi] at h1
      rw [Real.sin_add_pi] at h2
      ext <;> linarith)

  obtain ⟨hW₂_arc, hW₂_ext, hW₂_vert, hW₂_strict⟩ := hW₂_dual

  
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hfloor_Ico : ∀ θ ∈ Set.Ico 0 (2 * Real.pi),
      θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) = θ := by
    intro θ hθ
    have hfl : Int.floor (θ / (2 * Real.pi)) = 0 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨div_nonneg hθ.1 (le_of_lt h2pi_pos),
             by rw [zero_add, div_lt_one h2pi_pos]; exact hθ.2⟩
    rw [hfl]; simp

  have hΓ₀_0 : Γ₀ 0 = (-1, -3 / 4) := by
    dsimp only [Γ₀]
    unfold rbgDBFrontierLoop0
    rw [hfloor_Ico 0 ⟨le_rfl, h2pi_pos⟩]
    dsimp only
    split_ifs
    exact hq₁_0

  have hΓ₀_2pi : Γ₀ (2 * Real.pi) = (-1, -3 / 4) := by
    have h_eq0 : Γ₀ (2 * Real.pi) = Γ₀ 0 := by
      dsimp only [Γ₀]
      unfold rbgDBFrontierLoop0
      have hdiv : (2 * Real.pi) / (2 * Real.pi) = 1 := div_self (ne_of_gt h2pi_pos)
      have hdiv0 : (0 : ℝ) / (2 * Real.pi) = 0 := zero_div _
      rw [hdiv, Int.floor_one, hdiv0, Int.floor_zero]
      norm_num
    rw [h_eq0, hΓ₀_0]

  have hΓ₀_Icc1 : ∀ θ ∈ Set.Icc 0 θ_b, Γ₀ θ = q₁ θ := by
    intro θ hθ
    have hθ_Ico : θ ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨hθ.1, by linarith [hθ.2, hθ_bc, hθ_cd, hθ_d_lt]⟩
    dsimp only [Γ₀]
    unfold rbgDBFrontierLoop0
    rw [hfloor_Ico θ hθ_Ico]
    dsimp only
    split_ifs with h1 h2 h3
    · rfl
    · have h_eq : θ = θ_b := le_antisymm hθ.2 (not_lt.mp h1)
      have hqb_val : q₁ θ_b = (1, -3 / 4) := hq₁_b
      rw [h_eq, hqb_val, hγ₁_b]; norm_num
    · exfalso; linarith [hθ.2, hθ_bc]
    · exfalso; linarith [hθ.2, hθ_bc]

  have hΓ₀_Icc2 : ∀ θ ∈ Set.Icc θ_b θ_c, Γ₀ θ = Γ₁ θ := by
    intro θ hθ
    have hθ_Ico : θ ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨by linarith [hθ.1, hθ_b_pos], by linarith [hθ.2, hθ_cd, hθ_d_lt]⟩
    dsimp only [Γ₀]
    unfold rbgDBFrontierLoop0
    rw [hfloor_Ico θ hθ_Ico]
    dsimp only
    split_ifs with h1 h2 h3
    · exfalso; linarith [hθ.1]
    · rfl
    · have h_eq : θ = θ_c := le_antisymm hθ.2 (not_lt.mp h2)
      have hqc_val : q₂_raw θ_c = (-1, -3 / 4) := hq₂_c
      change -q₂_raw θ = Γ₁ θ
      rw [h_eq, hqc_val]; dsimp only [Γ₁]; rw [hγ₁_c]; ext <;> norm_num
    · exfalso; linarith [hθ.2, hθ_cd]

  have hΓ₀_Icc3 : ∀ θ ∈ Set.Icc θ_c θ_d, Γ₀ θ = -q₂_raw θ := by
    intro θ hθ
    have hθ_Ico : θ ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨by linarith [hθ.1, hθ_b_pos, hθ_bc], by linarith [hθ.2, hθ_d_lt]⟩
    dsimp only [Γ₀]
    unfold rbgDBFrontierLoop0
    rw [hfloor_Ico θ hθ_Ico]
    dsimp only
    split_ifs with h1 h2 h3
    · exfalso; linarith [hθ.1, hθ_bc]
    · exfalso; linarith [hθ.1]
    · rfl
    · have h_eq : θ = θ_d := le_antisymm hθ.2 (not_lt.mp h3)
      have hqd_val : q₂_raw θ_d = (1, -3 / 4) := hq₂_d
      rw [h_eq, hqd_val, hγ₂_d]; ext <;> norm_num

  have hΓ₀_Icc4 : ∀ θ ∈ Set.Icc θ_d (2 * Real.pi), Γ₀ θ = -Γ₂_rot θ := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · rw [hΓ₀_2pi]
      ext <;> simp [Γ₂_rot, γ₂_neg, hγ₂_2pi]
    · have hθ_Ico : θ ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨by linarith [hθ_b_pos, hθ_bc, hθ_cd, hθ.1], hlt⟩
      dsimp only [Γ₀]
      unfold rbgDBFrontierLoop0
      rw [hfloor_Ico θ hθ_Ico]
      dsimp only
      split_ifs with h1 h2 h3
      · exfalso; linarith [hθ.1]
      · exfalso; linarith [hθ.1]
      · exfalso; linarith [hθ.1]
      · ext <;> simp [Γ₂_rot, γ₂_neg]

  have hΓ₀_b : Γ₀ θ_b = (1, -3 / 4) :=
    (hΓ₀_Icc1 θ_b ⟨le_of_lt hθ_b_pos, le_rfl⟩).trans hq₁_b
  have hΓ₀_c : Γ₀ θ_c = (1, 3 / 4) := by
    rw [hΓ₀_Icc2 θ_c ⟨le_of_lt hθ_bc, le_rfl⟩]; dsimp only [Γ₁]; rw [hγ₁_c]; norm_num
  have hΓ₀_d : Γ₀ θ_d = (-1, 3 / 4) := by
    rw [hΓ₀_Icc3 θ_d ⟨le_of_lt hθ_cd, le_rfl⟩]
    have hd : q₂_raw θ_d = (1, -3 / 4) := hq₂_d
    rw [hd]; ext <;> norm_num

  
  have hO₁_int : G₁ '' openDisk2 2 ⊆ interior Ω_DB :=
    hO₁_open.subset_interior_iff.mpr (fun _ hp => Or.inl (Or.inr (hO₁_sub_B hp)))

  have hO₂_neg_int : (fun p : ℝ × ℝ => -p) ⁻¹' (G₂_raw '' openDisk2 2) ⊆ interior Ω_DB :=
    (hO₂_raw_open.preimage continuous_neg).subset_interior_iff.mpr
      (fun p hp => Or.inr ((hT_iff_neg_B p).mpr (hO₂_raw_sub_B hp)))

  
  have corner_not_int :
      ∀ s_x s_y : ℝ, (s_x = 1 ∨ s_x = -1) → (s_y = 1 ∨ s_y = -1) →
        (s_x, (3 / 4) * s_y) ∉ interior Ω_DB := by
    intro s_x s_y hsx hsy h_int
    obtain ⟨ε₀, hε₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h_int)
    set η := min (1 / 4 : ℝ) (ε₀ / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
    have hη_le : η ≤ 1 / 4 := min_le_left _ _
    have hη_lt_ε : η < ε₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hsx_abs : |s_x| = 1 := by rcases hsx with rfl | rfl <;> norm_num
    have hsy_abs : |s_y| = 1 := by rcases hsy with rfl | rfl <;> norm_num
    let q_c : ℝ × ℝ := (s_x * (1 + η), s_y * (3 / 4 - η))
    have hq_ball : q_c ∈ Metric.ball (s_x, (3 / 4) * s_y) ε₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      dsimp only [q_c]
      have h1 : |s_x * (1 + η) - s_x| = η := by
        have : s_x * (1 + η) - s_x = s_x * η := by ring
        rw [this, abs_mul, hsx_abs, one_mul, abs_of_pos hη_pos]
      have h2 : |s_y * (3 / 4 - η) - 3 / 4 * s_y| = η := by
        have : s_y * (3 / 4 - η) - 3 / 4 * s_y = -s_y * η := by ring
        rw [this, abs_mul, abs_neg, hsy_abs, one_mul, abs_of_pos hη_pos]
      rw [h1, h2]
      exact ⟨hη_lt_ε, hη_lt_ε⟩
    have hq_Ω := hball hq_ball
    have hq1_gt : 1 < |q_c.1| := by
      dsimp only [q_c]
      rw [abs_mul, hsx_abs, one_mul, abs_of_pos (by linarith)]
      linarith
    have hq2_lt : |q_c.2| < 3 / 4 := by
      dsimp only [q_c]
      rw [abs_mul, hsy_abs, one_mul, abs_of_pos (by linarith)]
      linarith
    rcases hq_Ω with (hM | hB) | hT
    · linarith [hM.2.1]
    · linarith [(abs_lt.mp hq2_lt).1, hB.1]
    · linarith [(abs_lt.mp hq2_lt).2, hT.1]

  
  rw [hClosed.frontier_eq]
  apply Set.Subset.antisymm
  · 
    intro p ⟨hpΩ, hp_not_int⟩
    by_contra hp_not_loop
    apply hp_not_int
    have hp_not_q₁ : p ∉ q₁ '' Set.Icc 0 θ_b := by
      rintro ⟨θ, hθ, rfl⟩
      exact hp_not_loop ⟨θ, ⟨hθ.1, by linarith [hθ.2]⟩, hΓ₀_Icc1 θ hθ⟩
    have hp_not_Γ₁ : p ∉ Γ₁ '' Set.Icc θ_b θ_c := by
      rintro ⟨θ, hθ, rfl⟩
      exact hp_not_loop ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hΓ₀_Icc2 θ hθ⟩
    have hnp_not_q₂ : -p ∉ q₂_raw '' Set.Icc θ_c θ_d := by
      rintro ⟨θ, hθ, h_eq⟩
      apply hp_not_loop
      refine ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
      rw [hΓ₀_Icc3 θ hθ, h_eq, neg_neg]
    have hnp_not_Γ₂ : -p ∉ Γ₂_rot '' Set.Icc θ_d (2 * Real.pi) := by
      rintro ⟨θ, hθ, h_eq⟩
      apply hp_not_loop
      refine ⟨θ, ⟨by linarith [hθ.1], hθ.2⟩, ?_⟩
      rw [hΓ₀_Icc4 θ hθ, h_eq, neg_neg]

    by_cases h_bot_case : p.2 < -3 / 4 ∨ (p.2 = -3 / 4 ∧ 1 < |p.1|)
    · have hp_in_B : p ∈ B_DB := by
        rcases hpΩ with (hM | hB) | hT
        · exfalso
          rcases h_bot_case with hlt | ⟨_, hgt⟩
          · linarith [(abs_le.mp hM.1).1]
          · linarith [hM.2.1]
        · exact hB
        · exfalso
          rcases h_bot_case with hlt | ⟨heq, _⟩ <;> linarith [hT.1]
      exact hO₁_int (hq₁_core p hp_in_B h_bot_case hp_not_q₁)
    · by_cases h_top_case : 3 / 4 < p.2 ∨ (p.2 = 3 / 4 ∧ 1 < |p.1|)
      · have hp_in_T : p ∈ T_DB := by
          rcases hpΩ with (hM | hB) | hT
          · exfalso
            rcases h_top_case with hgt | ⟨_, hgt_x⟩
            · linarith [(abs_le.mp hM.1).2]
            · linarith [hM.2.1]
          · exfalso
            rcases h_top_case with hgt | ⟨heq, _⟩ <;> linarith [hB.1]
          · exact hT
        have hnp_B : -p ∈ B_DB := (hT_iff_neg_B p).mp hp_in_T
        have hnp_cond : (-p).2 < -3 / 4 ∨ ((-p).2 = -3 / 4 ∧ 1 < |(-p).1|) := by
          rcases h_top_case with hgt | ⟨heq, hgt_x⟩
          · exact Or.inl (by show -p.2 < -3 / 4; linarith)
          · refine Or.inr ⟨by show -p.2 = -3 / 4; linarith, ?_⟩
            simpa using hgt_x
        exact hO₂_neg_int (hq₂_core (-p) hnp_B hnp_cond hnp_not_q₂)
      · 
        have hp2_le : |p.2| ≤ 3 / 4 := by
          rw [abs_le]
          constructor
          · by_contra hlt; exact h_bot_case (Or.inl (by linarith))
          · by_contra hgt; exact h_top_case (Or.inl (by linarith))
        have hp1_le : |p.1| ≤ 1 := by
          rcases hpΩ with (hM | hB) | hT
          · exact hM.2.1
          · have heq : p.2 = -3 / 4 := by linarith [hB.1, (abs_le.mp hp2_le).1]
            by_contra hgt
            exact h_bot_case (Or.inr ⟨heq, not_le.mp hgt⟩)
          · have heq : p.2 = 3 / 4 := by linarith [hT.1, (abs_le.mp hp2_le).2]
            by_contra hgt
            exact h_top_case (Or.inr ⟨heq, not_le.mp hgt⟩)
        have hp1_lt : |p.1| < 1 := by
          rcases lt_or_eq_of_le hp1_le with hlt | heq_x
          · exact hlt
          · exfalso
            rcases lt_or_eq_of_le hp2_le with hlt_y | heq_y
            · have hp_in_M : p ∈ M_DB := by
                rcases hpΩ with (hM | hB) | hT
                · exact hM
                · exfalso; linarith [(abs_lt.mp hlt_y).1, hB.1]
                · exfalso; linarith [(abs_lt.mp hlt_y).2, hT.1]
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq_x with hx1 | hxm1
              · have hv := hW₁_vert p.2 hlt_y
                have hm := hp_in_M.2.2.1
                rw [hx1] at hm
                linarith
              · have hm := hp_in_M.2.2.2
                rw [hxm1] at hm
                have hzero : (-1 : ℝ) + 1 = 0 := by ring
                rw [hzero] at hm
                by_cases hy0 : p.2 = 0
                · rw [hy0] at hm
                  have hpos := (hRL_bds (polarAngle (0, 0))).1
                  nlinarith [sq_pos_of_pos hpos]
                · have hz_ne : ((0 : ℝ), p.2) ≠ (0, 0) := fun h0 => hy0 (congrArg Prod.snd h0)
                  have hper_eq := polarAngle_neg_periodic R_L hRL_per (0, p.2) hz_ne
                  have hneg_pt : -((0 : ℝ), p.2) = ((1 : ℝ) - 1, -p.2) := by
                    ext <;> simp
                  have hv2 := hW₂_vert (-p.2) (by rwa [abs_neg])
                  dsimp only [R_L_rot] at hv2
                  rw [← hneg_pt, hper_eq] at hv2
                  nlinarith
            · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq_x with hx1 | hxm1 <;>
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 4) |>.mp heq_y with hy1 | hym1
              · exact hp_not_loop ⟨θ_c, ⟨by linarith, by linarith⟩, by rw [hΓ₀_c]; ext <;> linarith⟩
              · exact hp_not_loop ⟨θ_b, ⟨by linarith, by linarith⟩, by rw [hΓ₀_b]; ext <;> linarith⟩
              · exact hp_not_loop ⟨θ_d, ⟨by linarith, by linarith⟩, by rw [hΓ₀_d]; ext <;> linarith⟩
              · exact hp_not_loop ⟨0, ⟨le_rfl, by linarith⟩, by rw [hΓ₀_0]; ext <;> linarith⟩
        
        have hp1_lu := abs_lt.mp hp1_lt
        have hzL_ne : (p.1 + 1, p.2) ≠ (0, 0) := by
          intro h0
          have : p.1 + 1 = 0 := congrArg Prod.fst h0
          linarith
        have hRL_eq_rot :
            R_L (polarAngle (p.1 + 1, p.2)) = R_L_rot (polarAngle ((-p).1 - 1, (-p).2)) := by
          dsimp only [R_L_rot]
          have hneg : ((-p).1 - 1, (-p).2) = -(p.1 + 1, p.2) := by
            ext
            · simp; ring
            · simp
          rw [hneg, polarAngle_neg_periodic R_L hRL_per (p.1 + 1, p.2) hzL_ne]
        have hst1 := hW₁_strict p hp1_lu.2 hp2_le hp_not_Γ₁
        have hst2 := hW₂_strict (-p) (by show -p.1 < 1; linarith) (by simpa using hp2_le) hnp_not_Γ₂
        rcases lt_or_eq_of_le hp2_le with hlt_y | heq_y
        · have hp_in_M : p ∈ M_DB := by
            rcases hpΩ with (hM | hB) | hT
            · exact hM
            · exfalso; linarith [(abs_lt.mp hlt_y).1, hB.1]
            · exfalso; linarith [(abs_lt.mp hlt_y).2, hT.1]
          have hR_strict := hst1.1 hlt_y hp_in_M.2.2.1
          have hL_le_rot :
              R_L_rot (polarAngle ((-p).1 - 1, (-p).2)) ^ 2 ≤ ((-p).1 - 1) ^ 2 + (-p).2 ^ 2 := by
            rw [← hRL_eq_rot]
            have hsq : ((-p).1 - 1) ^ 2 + (-p).2 ^ 2 = (p.1 + 1) ^ 2 + p.2 ^ 2 := by
              show (-p.1 - 1) ^ 2 + (-p.2) ^ 2 = (p.1 + 1) ^ 2 + p.2 ^ 2; ring
            rw [hsq]
            exact hp_in_M.2.2.2
          have hL_strict_rot := hst2.1 (by simpa using hlt_y) hL_le_rot
          have hL_strict : R_L (polarAngle (p.1 + 1, p.2)) ^ 2 < (p.1 + 1) ^ 2 + p.2 ^ 2 := by
            rw [hRL_eq_rot]
            have hsq : (p.1 + 1) ^ 2 + p.2 ^ 2 = ((-p).1 - 1) ^ 2 + (-p).2 ^ 2 := by
              show (p.1 + 1) ^ 2 + p.2 ^ 2 = (-p.1 - 1) ^ 2 + (-p.2) ^ 2; ring
            rw [hsq]
            exact hL_strict_rot
          exact neck_shelf_interior p hp1_lt hp2_le hR_strict hL_strict
        · have hy_disj : p.2 = -3 / 4 ∨ p.2 = 3 / 4 := by
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 4) |>.mp heq_y with h1 | h2
            · exact Or.inr h1
            · exact Or.inl (by linarith [h2])
          have hny_disj : (-p).2 = -3 / 4 ∨ (-p).2 = 3 / 4 := by
            rcases hy_disj with h1 | h2
            · exact Or.inr (by show -p.2 = 3 / 4; linarith)
            · exact Or.inl (by show -p.2 = -3 / 4; linarith)
          have hR_strict := hst1.2 hy_disj
          have hL_strict_rot := hst2.2 hny_disj
          have hL_strict : R_L (polarAngle (p.1 + 1, p.2)) ^ 2 < (p.1 + 1) ^ 2 + p.2 ^ 2 := by
            rw [hRL_eq_rot]
            have hsq : (p.1 + 1) ^ 2 + p.2 ^ 2 = ((-p).1 - 1) ^ 2 + (-p).2 ^ 2 := by
              show (p.1 + 1) ^ 2 + p.2 ^ 2 = (-p.1 - 1) ^ 2 + (-p.2) ^ 2; ring
            rw [hsq]
            exact hL_strict_rot
          exact neck_shelf_interior p hp1_lt hp2_le hR_strict hL_strict

  · 
    rintro _ ⟨θ, hθ_Icc, rfl⟩
    constructor
    · 
      rcases le_or_gt θ θ_b with h_le_b | h_gt_b
      · rw [hΓ₀_Icc1 θ ⟨hθ_Icc.1, h_le_b⟩]
        exact Or.inl (Or.inr (hq₁_in_B θ ⟨hθ_Icc.1, h_le_b⟩))
      · rcases le_or_gt θ θ_c with h_le_c | h_gt_c
        · rw [hΓ₀_Icc2 θ ⟨le_of_lt h_gt_b, h_le_c⟩]
          obtain ⟨hx_lo, hx_hi, hy_abs, hR_eq, hopp_ge⟩ :=
            hW₁_arc θ ⟨le_of_lt h_gt_b, h_le_c⟩
          refine Or.inl (Or.inl ⟨hy_abs, abs_le.mpr ⟨by linarith, hx_hi⟩, le_of_eq hR_eq, ?_⟩)
          have hRL_hi := hRL_bds (polarAngle ((Γ₁ θ).1 + 1, (Γ₁ θ).2))
          nlinarith
        · rcases le_or_gt θ θ_d with h_le_d | h_gt_d
          · rw [hΓ₀_Icc3 θ ⟨le_of_lt h_gt_c, h_le_d⟩]
            refine Or.inr ((hT_iff_neg_B (-q₂_raw θ)).mpr ?_)
            rw [neg_neg]
            exact hq₂_in_B θ ⟨le_of_lt h_gt_c, h_le_d⟩
          · rw [hΓ₀_Icc4 θ ⟨le_of_lt h_gt_d, hθ_Icc.2⟩]
            obtain ⟨hx_lo, hx_hi, hy_abs, hR_eq, hopp_ge⟩ :=
              hW₂_arc θ ⟨le_of_lt h_gt_d, hθ_Icc.2⟩
            set q := Γ₂_rot θ
            have hz_ne : ((-q).1 + 1, (-q).2) ≠ (0, 0) := by
              intro h0
              have h1 : -q.1 + 1 = 0 := congrArg Prod.fst h0
              have h2 : -q.2 = 0 := congrArg Prod.snd h0
              have hq1 : q.1 = 1 := by linarith
              have hq2 : q.2 = 0 := by linarith
              rcases eq_or_lt_of_le hθ_Icc.2 with rfl | hlt_2pi
              · simp only [q, Γ₂_rot, γ₂_neg, Prod.snd_neg] at hq2
                rw [hγ₂_2pi] at hq2; norm_num at hq2
              · obtain ⟨hx_in, _⟩ := hγ₂_box θ ⟨h_gt_d, hlt_2pi⟩
                simp only [q, Γ₂_rot, γ₂_neg, Prod.fst_neg] at hq1
                linarith [hx_in.2]
            have hRL_eq :
                R_L (polarAngle ((-q).1 + 1, (-q).2)) = R_L_rot (polarAngle (q.1 - 1, q.2)) := by
              dsimp only [R_L_rot]
              have hneg : (q.1 - 1, q.2) = -((-q).1 + 1, (-q).2) := by
                ext
                · simp; ring
                · simp
              rw [hneg, polarAngle_neg_periodic R_L hRL_per _ hz_ne]
            refine Or.inl (Or.inl ⟨by simpa using hy_abs, ?_, ?_, ?_⟩)
            · show |-q.1| ≤ 1
              rw [abs_neg, abs_le]; exact ⟨by linarith, hx_hi⟩
            · have hRR_hi := hRR_bds (polarAngle ((-q).1 - 1, (-q).2))
              have hsq : ((-q).1 - 1) ^ 2 + (-q).2 ^ 2 = (q.1 + 1) ^ 2 + q.2 ^ 2 := by
                show (-q.1 - 1) ^ 2 + (-q.2) ^ 2 = (q.1 + 1) ^ 2 + q.2 ^ 2; ring
              rw [hsq]; nlinarith
            · rw [hRL_eq]
              have hsq : ((-q).1 + 1) ^ 2 + (-q).2 ^ 2 = (q.1 - 1) ^ 2 + q.2 ^ 2 := by
                show (-q.1 + 1) ^ 2 + (-q.2) ^ 2 = (q.1 - 1) ^ 2 + q.2 ^ 2; ring
              rw [hsq]; exact le_of_eq hR_eq

    · 
      rcases eq_or_lt_of_le hθ_Icc.1 with rfl | h_pos
      · rw [hΓ₀_0]
        have hpt : ((-1 : ℝ), (-3 / 4 : ℝ)) = (-1, (3 / 4) * (-1)) := by norm_num
        rw [hpt]
        exact corner_not_int (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      · rcases lt_trichotomy θ θ_b with h_lt_b | rfl | h_gt_b
        · intro h_int
          rw [hΓ₀_Icc1 θ ⟨le_of_lt h_pos, le_of_lt h_lt_b⟩] at h_int
          obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h_int)
          obtain ⟨q', hq'_ball, hq'_not_B, hq'_y, hq'_disj⟩ := hq₁_ext θ ⟨h_pos, h_lt_b⟩ ε₀ hε₀
          rcases hball hq'_ball with (hM | hB) | hT
          · rcases hq'_disj with hx | hy
            · linarith [hM.2.1]
            · linarith [(abs_le.mp hM.1).1]
          · exact hq'_not_B hB
          · linarith [hT.1]
        · rw [hΓ₀_b]
          have hpt : ((1 : ℝ), (-3 / 4 : ℝ)) = (1, (3 / 4) * (-1)) := by norm_num
          rw [hpt]
          exact corner_not_int 1 (-1) (Or.inl rfl) (Or.inr rfl)
        · rcases lt_trichotomy θ θ_c with h_lt_c | rfl | h_gt_c
          · intro h_int
            rw [hΓ₀_Icc2 θ ⟨le_of_lt h_gt_b, le_of_lt h_lt_c⟩] at h_int
            obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h_int)
            obtain ⟨q', hq'_ball, hq'_y, hq'_lt_R⟩ := hW₁_ext θ ⟨h_gt_b, h_lt_c⟩ ε₀ hε₀
            rcases hball hq'_ball with (hM | hB) | hT
            · linarith [hM.2.2.1]
            · linarith [(abs_lt.mp hq'_y).1, hB.1]
            · linarith [(abs_lt.mp hq'_y).2, hT.1]
          · rw [hΓ₀_c]
            have hpt : ((1 : ℝ), (3 / 4 : ℝ)) = (1, (3 / 4) * 1) := by norm_num
            rw [hpt]
            exact corner_not_int 1 1 (Or.inl rfl) (Or.inl rfl)
          · rcases lt_trichotomy θ θ_d with h_lt_d | rfl | h_gt_d
            · intro h_int
              rw [hΓ₀_Icc3 θ ⟨le_of_lt h_gt_c, le_of_lt h_lt_d⟩] at h_int
              obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h_int)
              obtain ⟨qr, hqr_ball, hqr_not_B, hqr_y, hqr_disj⟩ :=
                hq₂_ext θ ⟨h_gt_c, h_lt_d⟩ ε₀ hε₀
              have hq'_ball : -qr ∈ Metric.ball (-q₂_raw θ) ε₀ := by
                rw [Metric.mem_ball, dist_neg_neg]
                exact Metric.mem_ball.mp hqr_ball
              rcases hball hq'_ball with (hM | hB) | hT
              · rcases hqr_disj with hx | hy
                · have hx' : 1 < |(-qr).1| := by simpa using hx
                  linarith [hM.2.1]
                · have hy' : 3 / 4 < (-qr).2 := by show 3 / 4 < -qr.2; linarith
                  linarith [(abs_le.mp hM.1).2]
              · have hy' : 299 / 400 < (-qr).2 := by show 299 / 400 < -qr.2; linarith
                linarith [hB.1]
              · have h_in_B : qr ∈ B_DB := by
                  have := (hT_iff_neg_B (-qr)).mp hT
                  rwa [neg_neg] at this
                exact hqr_not_B h_in_B
            · rw [hΓ₀_d]
              have hpt : ((-1 : ℝ), (3 / 4 : ℝ)) = (-1, (3 / 4) * 1) := by norm_num
              rw [hpt]
              exact corner_not_int (-1) 1 (Or.inr rfl) (Or.inl rfl)
            · rcases eq_or_lt_of_le hθ_Icc.2 with rfl | h_lt_2pi
              · rw [hΓ₀_2pi]
                have hpt : ((-1 : ℝ), (-3 / 4 : ℝ)) = (-1, (3 / 4) * (-1)) := by norm_num
                rw [hpt]
                exact corner_not_int (-1) (-1) (Or.inr rfl) (Or.inr rfl)
              · intro h_int
                rw [hΓ₀_Icc4 θ ⟨le_of_lt h_gt_d, le_of_lt h_lt_2pi⟩] at h_int
                obtain ⟨ε₀, hε₀, hball⟩ :=
                  Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h_int)
                obtain ⟨qn, hqn_ball, hqn_y, hqn_lt_R⟩ :=
                  hW₂_ext θ ⟨h_gt_d, h_lt_2pi⟩ ε₀ hε₀
                have hq'_ball : -qn ∈ Metric.ball (-Γ₂_rot θ) ε₀ := by
                  rw [Metric.mem_ball, dist_neg_neg]
                  exact Metric.mem_ball.mp hqn_ball
                rcases hball hq'_ball with (hM | hB) | hT
                · have h_le_L := hM.2.2.2
                  by_cases hz : ((-qn).1 + 1, (-qn).2) = (0, 0)
                  · have h1 : (-qn).1 + 1 = 0 := congrArg Prod.fst hz
                    have h2 : (-qn).2 = 0 := congrArg Prod.snd hz
                    rw [h1, h2] at h_le_L
                    have hpos := (hRL_bds (polarAngle (0, 0))).1
                    nlinarith [sq_pos_of_pos hpos]
                  · have hneg : (qn.1 - 1, qn.2) = -((-qn).1 + 1, (-qn).2) := by
                      ext
                      · simp; ring
                      · simp
                    have hRL_eq :
                        R_L_rot (polarAngle (qn.1 - 1, qn.2)) =
                          R_L (polarAngle ((-qn).1 + 1, (-qn).2)) := by
                      dsimp only [R_L_rot]
                      rw [hneg, polarAngle_neg_periodic R_L hRL_per _ hz]
                    have hsq : (qn.1 - 1) ^ 2 + qn.2 ^ 2 = ((-qn).1 + 1) ^ 2 + (-qn).2 ^ 2 := by
                      show (qn.1 - 1) ^ 2 + qn.2 ^ 2 = (-qn.1 + 1) ^ 2 + (-qn.2) ^ 2; ring
                    rw [hRL_eq, hsq] at hqn_lt_R
                    linarith
                · have hy' : |(-qn).2| < 3 / 4 := by simpa using hqn_y
                  linarith [(abs_lt.mp hy').1, hB.1]
                · have hy' : |(-qn).2| < 3 / 4 := by simpa using hqn_y
                  linarith [(abs_lt.mp hy').2, hT.1]


theorem rbg_dogbone_smooth_collar_and_jacobian : ∀ (K₁ : Knot) (m₁ : ℤ) (K₂ : Knot) (m₂ : ℤ) (K_sum : Knot) (m_sum : ℤ)
      (avoid : Set R3) (τ₁ τ₂ τ_sum : ℝ × (ℝ × ℝ) → R3)
      (ε : ℝ) (β_box : ℝ × (ℝ × ℝ) → R3)
      (δ₁ δ₂ θ_b θ_c θ_d : ℝ) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ)
      (R_bulb ρ_lobe : ℝ → ℝ) (G₁ φ₁ G₂_raw φ₂_raw : ℝ × ℝ → ℝ × ℝ)
      (U_DB : Set (ℝ × ℝ)) (Sigma_3D : (ℝ × ℝ) × ℝ → R3),
      IsRBGBandSumWitness K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
        ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ →
      IsRBGFlatBulbBase R_bulb ρ_lobe →
      IsRBGFlatBulbChart δ₁ R_bulb G₁ φ₁ →
      IsRBGFlatBulbChart δ₂ R_bulb G₂_raw φ₂_raw →
      IsRBGThickenedRibbon3D ε τ₁ τ₂ β_box ρ_lobe
        G₁ φ₁ (fun z => -G₂_raw z) (fun p => φ₂_raw (-p)) U_DB Sigma_3D →
      ∃ γ_bdry : ℝ × ℝ → ℝ × ℝ,
        let G₂ := fun z : ℝ × ℝ => -G₂_raw z
        let φ₂ := fun p : ℝ × ℝ => φ₂_raw (-p)
        let W₁ := G₁ '' openDisk2 (7 / 4)
        let W₂ := G₂ '' openDisk2 (7 / 4)
        let K₁_u := {p ∈ W₁ | p ∈ φ₁ ⁻¹' rbgClosedDisk2 1}
        let K₂_u := {p ∈ W₂ | p ∈ φ₂ ⁻¹' rbgClosedDisk2 1}
        ContDiff ℝ (⊤ : ℕ∞) γ_bdry ∧
        (∀ θ t : ℝ, γ_bdry (θ + 2 * Real.pi, t) = γ_bdry (θ, t)) ∧
        Set.InjOn γ_bdry (Set.prod (Set.Ico 0 (2 * Real.pi)) (Set.Ioo (-1 / 64 : ℝ) (1 / 8))) ∧
        (∀ θ : ℝ, γ_bdry (θ, 0) = rbgDBFrontierLoop0 θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ G₁ G₂ θ) ∧
        γ_bdry (0, 1 / 16) = G₁ ((63 / 32) * Real.cos δ₁, (63 / 32) * Real.sin δ₁) ∧
        γ_bdry (0, -1 / 128) = (-1, -1535 / 2048) ∧
        (∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8),
          γ_bdry (θ, t) ∈ U_DB ∧ 0 < det2Linear (fderiv ℝ γ_bdry (θ, t))) ∧
        (∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8), ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          γ_bdry (θ, t) ∉ K₁_u ∪ K₂_u ∧
          Sigma_3D (γ_bdry (θ, t), z_n) = τ_sum (θ, (-t, z_n))) :=
by
  intro K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂
    R_bulb ρ_lobe G₁ φ₁ G₂_raw φ₂_raw U_DB Sigma_3D
    hW hBase hC₁ hC₂ hRib3D

  rcases hW with ⟨_, hβ_sm, hβ_inj, hβ_det,
    hδ₁_lo, _, hδ₂_lo, _,
    hθ_b_pos, hθ_bc, hθ_cd, hθ_d_lt,
    hσ₁_sm, hσ₂_sm, hσ₁_deriv, hσ₁_0, hσ₁_b, hσ₂_deriv, hσ₂_c, hσ₂_d,
    _, _, _, _,
    hγ₁_b, _, hγ₂_d, _, hγ₁_box, hγ₂_box, hγ₁_star, hγ₂_star,
    _, _, hT_sum, _, _, _, _, _, _, _, _, _, hτ_sum_pieces⟩
  rcases hT_sum with ⟨hτ_sum_sm, hτ_sum_per, _, hτ_sum_inj, hτ_sum_det, _⟩
  rcases hBase with ⟨_, _, _, _, _, _, _, _, _, hρ_hi, _⟩
  rcases hC₁ with ⟨hG₁_sm, _, hφ₁G₁, hG₁φ₁, _, _, _, hG₁_y_open, hG₁_y_cl, hG₁_col, _⟩
  rcases hC₂ with ⟨hG₂_raw_sm, _, hφ₂G₂_raw, hG₂φ₂_raw, _, _, _, hG₂_y_open, hG₂_y_cl, hG₂_col, _⟩
  rcases hRib3D with ⟨hU_DB_eq, _, _, _, _, _, _, _, _, hSigma_reg, hSigma_bot, hSigma_mid, hSigma_top⟩

  set G₂ : ℝ × ℝ → ℝ × ℝ := fun z => -G₂_raw z
  set φ₂ : ℝ × ℝ → ℝ × ℝ := fun p => φ₂_raw (-p)
  set W₁ : Set (ℝ × ℝ) := G₁ '' openDisk2 (7 / 4)
  set W₂ : Set (ℝ × ℝ) := G₂ '' openDisk2 (7 / 4)
  set K₁_u : Set (ℝ × ℝ) := {p ∈ W₁ | p ∈ φ₁ ⁻¹' rbgClosedDisk2 1}
  set K₂_u : Set (ℝ × ℝ) := {p ∈ W₂ | p ∈ φ₂ ⁻¹' rbgClosedDisk2 1}
  set U_mid : Set (ℝ × ℝ) := Set.Ioo (-9 / 8 : ℝ) (9 / 8) ×ˢ Set.Ioo (-19 / 25 : ℝ) (19 / 25)
  set I_raw : Set ℝ := Set.Ioo (-3 / 128 : ℝ) (9 / 64)
  set γ_raw : ℝ × ℝ → ℝ × ℝ := rbgDBCollarRaw θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ G₁ G₂
  set γ_bdry : ℝ × ℝ → ℝ × ℝ := fun q => γ_raw (q.1, rbgDBTimeClamp q.2)

  have hG₂_sm : ContDiff ℝ (⊤ : ℕ∞) G₂ := contDiff_neg.comp hG₂_raw_sm

  have hφ₂G₂ : ∀ z : ℝ × ℝ, φ₂ (G₂ z) = z := by
    intro z
    change φ₂_raw (-(-G₂_raw z)) = z
    rw [neg_neg]
    exact hφ₂G₂_raw z

  have hG₂φ₂ : ∀ p : ℝ × ℝ, G₂ (φ₂ p) = p := by
    intro p
    change -G₂_raw (φ₂_raw (-p)) = p
    rw [hG₂φ₂_raw (-p), neg_neg]

  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos

  
  have hClamp_sm : ContDiff ℝ (⊤ : ℕ∞) rbgDBTimeClamp := by
    unfold rbgDBTimeClamp
    have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t + 3 / 128) / (1 / 256)) :=
      (contDiff_id.add contDiff_const).div_const _
    have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t - 17 / 128) / (1 / 128)) :=
      (contDiff_id.sub contDiff_const).div_const _
    exact contDiff_id.mul
      ((Real.smoothTransition.contDiff.comp hc1).mul
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp hc2)))

  have hClamp_in : ∀ t : ℝ, rbgDBTimeClamp t ∈ I_raw := by
    intro t
    show rbgDBTimeClamp t ∈ Set.Ioo (-3 / 128 : ℝ) (9 / 64)
    unfold rbgDBTimeClamp
    set a := Real.smoothTransition ((t + 3 / 128) / (1 / 256))
    set b := Real.smoothTransition ((t - 17 / 128) / (1 / 128))
    have ha0 : 0 ≤ a := Real.smoothTransition.nonneg _
    have ha1 : a ≤ 1 := Real.smoothTransition.le_one _
    have hb0 : 0 ≤ b := Real.smoothTransition.nonneg _
    have hb1 : b ≤ 1 := Real.smoothTransition.le_one _
    have hchi0 : 0 ≤ a * (1 - b) := mul_nonneg ha0 (by linarith)
    have hchi1 : a * (1 - b) ≤ 1 := by nlinarith
    by_cases ht_lo : t ≤ -3 / 128
    · have ha_zero : a = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [ha_zero]
      norm_num
    · have ht_lo' : -3 / 128 < t := lt_of_not_ge ht_lo
      by_cases ht_hi : 9 / 64 ≤ t
      · have hb_one : b = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        rw [hb_one]
        norm_num
      · have ht_hi' : t < 9 / 64 := lt_of_not_ge ht_hi
        by_cases ht0 : t < 0
        · refine ⟨by nlinarith, by nlinarith⟩
        · have ht0' : 0 ≤ t := le_of_not_gt ht0
          refine ⟨by nlinarith, by nlinarith⟩

  have hClamp_id : ∀ t ∈ Set.Ioo (-5 / 256 : ℝ) (17 / 128), rbgDBTimeClamp t = t := by
    intro t ht
    unfold rbgDBTimeClamp
    have ha_one : Real.smoothTransition ((t + 3 / 128) / (1 / 256)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [ht.1])
    have hb_zero : Real.smoothTransition ((t - 17 / 128) / (1 / 128)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])
    rw [ha_one, hb_zero]
    ring

  
  have hMod_per : ∀ θ : ℝ,
      (θ + 2 * Real.pi) - (Int.floor ((θ + 2 * Real.pi) / (2 * Real.pi)) : ℝ) * (2 * Real.pi) =
        θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) := by
    intro θ
    have hdiv : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
      rw [add_div, div_self h2pi_ne]
    rw [hdiv, Int.floor_add_one]
    push_cast
    ring

  have hRaw_per : ∀ θ t : ℝ, γ_raw (θ + 2 * Real.pi, t) = γ_raw (θ, t) := by
    intro θ t
    dsimp only [γ_raw, rbgDBCollarRaw]
    rw [hMod_per θ]

  have hRaw_int_mul : ∀ (k : ℤ) (θ t : ℝ),
      γ_raw (θ + (k : ℝ) * (2 * Real.pi), t) = γ_raw (θ, t) := by
    intro k θ t
    have hper_t : Function.Periodic (fun s => γ_raw (s, t)) (2 * Real.pi) :=
      fun s => hRaw_per s t
    exact hper_t.int_mul k θ

  have hFloor_Ico : ∀ s ∈ Set.Ico 0 (2 * Real.pi), Int.floor (s / (2 * Real.pi)) = 0 := by
    intro s hs
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg hs.1 (le_of_lt h2pi_pos), (div_lt_one h2pi_pos).mpr hs.2⟩

  have hRaw_zero : ∀ θ : ℝ,
      γ_raw (θ, 0) = rbgDBFrontierLoop0 θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ G₁ G₂ θ := by
    intro θ
    dsimp only [γ_raw, rbgDBCollarRaw, rbgDBFrontierLoop0]
    split_ifs <;> ring_nf

  have hRaw_pos_wit :
      γ_raw (0, 1 / 16) = G₁ ((63 / 32) * Real.cos δ₁, (63 / 32) * Real.sin δ₁) := by
    have hfl0 : Int.floor ((0 : ℝ) / (2 * Real.pi)) = 0 :=
      hFloor_Ico 0 ⟨le_rfl, h2pi_pos⟩
    dsimp only [γ_raw, rbgDBCollarRaw]
    rw [hfl0]
    simp only [Int.cast_zero, zero_mul, sub_zero, hθ_b_pos, ↓reduceIte, hσ₁_0]
    ring_nf

  have hRaw_neg_wit : γ_raw (0, -1 / 128) = (-1, -1535 / 2048) := by
    have hfl0 : Int.floor ((0 : ℝ) / (2 * Real.pi)) = 0 :=
      hFloor_Ico 0 ⟨le_rfl, h2pi_pos⟩
    dsimp only [γ_raw, rbgDBCollarRaw]
    rw [hfl0]
    simp only [Int.cast_zero, zero_mul, sub_zero, hθ_b_pos, ↓reduceIte, hσ₁_0]
    have hr_eq : (2 : ℝ) - (1 / 2) * (-1 / 128) = 513 / 256 := by norm_num
    rw [hr_eq]
    have hr_mem : (513 / 256 : ℝ) ∈ Set.Ico (48 / 25 : ℝ) (101 / 50) := by
      constructor <;> norm_num
    have hα_mem : δ₁ ∈ Set.Icc (-(9 / 8) * δ₁) ((9 / 8) * δ₁) :=
      ⟨by linarith [hδ₁_lo], by linarith [hδ₁_lo]⟩
    rw [hG₁_col (513 / 256) hr_mem δ₁ hα_mem]
    have hδ₁_ne : δ₁ ≠ 0 := ne_of_gt hδ₁_lo
    ext
    · dsimp only
      field_simp [hδ₁_ne]
    · dsimp only
      norm_num

  
  have hK₁_y : ∀ p ∈ K₁_u, p.2 ≤ -25 / 32 := by
    intro p hp
    have hz1 : (φ₁ p).1 ^ 2 + (φ₁ p).2 ^ 2 ≤ 1 ^ 2 := hp.2
    have hz74 : φ₁ p ∈ rbgClosedDisk2 (7 / 4) := by
      show (φ₁ p).1 ^ 2 + (φ₁ p).2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2
      linarith
    have hle := hG₁_y_cl (φ₁ p) hz74
    rwa [hG₁φ₁ p] at hle

  have hK₂_y : ∀ p ∈ K₂_u, 25 / 32 ≤ p.2 := by
    intro p hp
    have hz1 : (φ₂ p).1 ^ 2 + (φ₂ p).2 ^ 2 ≤ 1 ^ 2 := hp.2
    have hz74 : φ₂ p ∈ rbgClosedDisk2 (7 / 4) := by
      show (φ₂ p).1 ^ 2 + (φ₂ p).2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2
      linarith
    have hle := hG₂_y_cl (φ₂ p) hz74
    have hp_neg : G₂_raw (φ₂ p) = -p := by
      change G₂_raw (φ₂_raw (-p)) = -p
      exact hG₂φ₂_raw (-p)
    rw [hp_neg] at hle
    change -p.2 ≤ -25 / 32 at hle
    linarith

  have hUmid_sub : U_mid ⊆ U_DB \ (K₁_u ∪ K₂_u) := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [hU_DB_eq]
      exact Or.inl (Or.inr hp)
    · rintro (hK₁ | hK₂)
      · have hy := hK₁_y p hK₁
        linarith [hp.2.1]
      · have hy := hK₂_y p hK₂
        linarith [hp.2.2]

  have hWaist_mid :
      ∀ (g d : ℝ × ℝ) (t : ℝ),
        |g.1| ≤ 1 → |g.2| ≤ 3 / 4 →
        0 < d.1 ^ 2 + d.2 ^ 2 →
        t ∈ I_raw →
        let spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
        (-g.1 - (1 / 16) * t * (d.2 / spd),
         g.2 - (1 / 16) * t * (d.1 / spd)) ∈ U_mid := by
    intro g d t hg1 hg2 hd_pos ht
    dsimp only
    set spd := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
    have hspd_pos : 0 < spd := Real.sqrt_pos.mpr hd_pos
    have hspd_sq : spd ^ 2 = d.1 ^ 2 + d.2 ^ 2 := Real.sq_sqrt (le_of_lt hd_pos)
    have hu1_sq : (d.1 / spd) ^ 2 ≤ 1 := by
      rw [div_pow, hspd_sq, div_le_one hd_pos]
      linarith [sq_nonneg d.2]
    have hu2_sq : (d.2 / spd) ^ 2 ≤ 1 := by
      rw [div_pow, hspd_sq, div_le_one hd_pos]
      linarith [sq_nonneg d.1]
    have hu1_abs : |d.1 / spd| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (d.1 / spd + 1), sq_nonneg (d.1 / spd - 1)]
    have hu2_abs : |d.2 / spd| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (d.2 / spd + 1), sq_nonneg (d.2 / spd - 1)]
    have ht_abs : |t| < 9 / 64 := by
      rw [abs_lt]
      exact ⟨by linarith [ht.1], ht.2⟩
    have htu1_abs : |t * (d.1 / spd)| < 9 / 64 := by
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg (d.1 / spd)]
    have htu2_abs : |t * (d.2 / spd)| < 9 / 64 := by
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg (d.2 / spd)]
    rw [abs_le] at hg1 hg2
    rw [abs_lt] at htu1_abs htu2_abs
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

  have hRaw_Waist1_mid :
      ∀ s ∈ Set.Ico θ_b θ_c, ∀ t ∈ I_raw, γ_raw (s, t) ∈ U_mid := by
    intro s hs t ht
    have hs_Ico2pi : s ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨by linarith [hθ_b_pos, hs.1], by linarith [hs.2, hθ_cd, hθ_d_lt]⟩
    have hfl : Int.floor (s / (2 * Real.pi)) = 0 := hFloor_Ico s hs_Ico2pi
    have hs_not_b : ¬ (s < θ_b) := not_lt.mpr hs.1
    have hs_lt_c : s < θ_c := hs.2
    dsimp only [γ_raw, rbgDBCollarRaw]
    rw [hfl]
    simp only [Int.cast_zero, zero_mul, sub_zero, hs_not_b, hs_lt_c, ↓reduceIte]
    have hs_Icc : s ∈ Set.Icc θ_b θ_c := ⟨hs.1, le_of_lt hs.2⟩
    have hstar := hγ₁_star s hs_Icc
    have hd_pos : 0 < (deriv γ₁ s).1 ^ 2 + (deriv γ₁ s).2 ^ 2 := by
      by_contra h_le
      have h_le' : (deriv γ₁ s).1 ^ 2 + (deriv γ₁ s).2 ^ 2 ≤ 0 := le_of_not_gt h_le
      have hd1 : (deriv γ₁ s).1 = 0 := by
        nlinarith [sq_nonneg (deriv γ₁ s).1, sq_nonneg (deriv γ₁ s).2]
      have hd2 : (deriv γ₁ s).2 = 0 := by
        nlinarith [sq_nonneg (deriv γ₁ s).1, sq_nonneg (deriv γ₁ s).2]
      rw [hd1, hd2] at hstar
      linarith
    have hg_bds : |(γ₁ s).1| ≤ 1 ∧ |(γ₁ s).2| ≤ 3 / 4 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
      · rw [hγ₁_b]
        norm_num
      · have hbox := hγ₁_box s ⟨hs_gt, hs.2⟩
        exact ⟨abs_le.mpr ⟨le_of_lt hbox.1.1, by linarith [hbox.1.2]⟩,
          abs_le.mpr ⟨by linarith [hbox.2.1], hbox.2.2⟩⟩
    exact hWaist_mid (γ₁ s) (deriv γ₁ s) t hg_bds.1 hg_bds.2 hd_pos ht

  have hRaw_Waist2_mid :
      ∀ s ∈ Set.Ico θ_d (2 * Real.pi), ∀ t ∈ I_raw, γ_raw (s, t) ∈ U_mid := by
    intro s hs t ht
    have hs_Ico2pi : s ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨by linarith [hθ_b_pos, hθ_bc, hθ_cd, hs.1], hs.2⟩
    have hfl : Int.floor (s / (2 * Real.pi)) = 0 := hFloor_Ico s hs_Ico2pi
    have hs_not_b : ¬ (s < θ_b) := not_lt.mpr (by linarith [hθ_bc, hθ_cd, hs.1])
    have hs_not_c : ¬ (s < θ_c) := not_lt.mpr (by linarith [hθ_cd, hs.1])
    have hs_not_d : ¬ (s < θ_d) := not_lt.mpr hs.1
    dsimp only [γ_raw, rbgDBCollarRaw]
    rw [hfl]
    simp only [Int.cast_zero, zero_mul, sub_zero, hs_not_b, hs_not_c, hs_not_d, ↓reduceIte]
    have hs_Icc : s ∈ Set.Icc θ_d (2 * Real.pi) := ⟨hs.1, le_of_lt hs.2⟩
    have hstar := hγ₂_star s hs_Icc
    have hd_pos : 0 < (deriv γ₂ s).1 ^ 2 + (deriv γ₂ s).2 ^ 2 := by
      by_contra h_le
      have h_le' : (deriv γ₂ s).1 ^ 2 + (deriv γ₂ s).2 ^ 2 ≤ 0 := le_of_not_gt h_le
      have hd1 : (deriv γ₂ s).1 = 0 := by
        nlinarith [sq_nonneg (deriv γ₂ s).1, sq_nonneg (deriv γ₂ s).2]
      have hd2 : (deriv γ₂ s).2 = 0 := by
        nlinarith [sq_nonneg (deriv γ₂ s).1, sq_nonneg (deriv γ₂ s).2]
      rw [hd1, hd2] at hstar
      linarith
    have hg_bds : |(γ₂ s).1| ≤ 1 ∧ |(γ₂ s).2| ≤ 3 / 4 := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
      · rw [hγ₂_d]
        norm_num
      · have hbox := hγ₂_box s ⟨hs_gt, hs.2⟩
        exact ⟨abs_le.mpr ⟨by linarith [hbox.1.1], le_of_lt hbox.1.2⟩,
          abs_le.mpr ⟨by linarith [hbox.2.1], hbox.2.2⟩⟩
    exact hWaist_mid (γ₂ s) (deriv γ₂ s) t hg_bds.1 hg_bds.2 hd_pos ht

  have hRaw_3D :
      ∀ θ : ℝ, ∀ t ∈ I_raw,
        γ_raw (θ, t) ∈ U_DB \ (K₁_u ∪ K₂_u) ∧
        ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          Sigma_3D (γ_raw (θ, t), z_n) = τ_sum (θ, (-t, z_n)) := by
    intro θ t ht
    set k := Int.floor (θ / (2 * Real.pi))
    set θ₀ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ₀_Ico : θ₀ ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨Int.sub_floor_div_mul_nonneg θ h2pi_pos, Int.sub_floor_div_mul_lt θ h2pi_pos⟩
    have hθ_decomp : θ₀ + (k : ℝ) * (2 * Real.pi) = θ := by
      dsimp only [θ₀]
      ring
    have hRaw_eq_θ₀ : γ_raw (θ, t) = γ_raw (θ₀, t) := by
      rw [← hθ_decomp]
      exact hRaw_int_mul k θ₀ t
    have hfl_θ₀ : Int.floor (θ₀ / (2 * Real.pi)) = 0 := hFloor_Ico θ₀ hθ₀_Ico
    rw [hRaw_eq_θ₀]
    set r := 2 - (1 / 2) * t
    have hr_48_25 : 48 / 25 ≤ r := by dsimp only [r]; linarith [ht.2]
    have hr_101_50 : r < 101 / 50 := by dsimp only [r]; linarith [ht.1]
    have hr_gt1 : 1 < r := by linarith
    have hρ_eq : ρ_lobe r = -(1 / 2) * t := by
      rw [hρ_hi r hr_48_25]
      dsimp only [r]
      ring
    by_cases hb : θ₀ < θ_b
    · have hγ_val : γ_raw (θ₀, t) = G₁ (r * Real.cos (σ₁ θ₀), r * Real.sin (σ₁ θ₀)) := by
        dsimp only [γ_raw, rbgDBCollarRaw, r]
        rw [hfl_θ₀]
        simp only [Int.cast_zero, zero_mul, sub_zero, hb, ↓reduceIte]
      rw [hγ_val]
      set z₁ : ℝ × ℝ := (r * Real.cos (σ₁ θ₀), r * Real.sin (σ₁ θ₀))
      have hz₁_sq : z₁.1 ^ 2 + z₁.2 ^ 2 = r ^ 2 := by
        dsimp only [z₁]
        calc (r * Real.cos (σ₁ θ₀)) ^ 2 + (r * Real.sin (σ₁ θ₀)) ^ 2
            = r ^ 2 * (Real.cos (σ₁ θ₀) ^ 2 + Real.sin (σ₁ θ₀) ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hz₁_open : z₁ ∈ openDisk2 (101 / 50) := by
        show z₁.1 ^ 2 + z₁.2 ^ 2 < (101 / 50 : ℝ) ^ 2
        rw [hz₁_sq]
        nlinarith
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hU_DB_eq]
        exact Or.inl (Or.inl ⟨z₁, hz₁_open, rfl⟩)
      · rintro (hK₁ | hK₂)
        · have hz1 : (φ₁ (G₁ z₁)).1 ^ 2 + (φ₁ (G₁ z₁)).2 ^ 2 ≤ 1 ^ 2 := hK₁.2
          rw [hφ₁G₁ z₁, hz₁_sq] at hz1
          nlinarith
        · have hy_hi := hK₂_y (G₁ z₁) hK₂
          have hy_lo := hG₁_y_open z₁ hz₁_open
          linarith
      · intro z_n hzn
        have hw_mem : (-t, z_n) ∈ openDisk2 1 := by
          show (-t) ^ 2 + z_n ^ 2 < 1 ^ 2
          nlinarith [ht.1, ht.2, hzn.1, hzn.2]
        have hτ_per_w : Function.Periodic (fun s => τ_sum (s, (-t, z_n))) (2 * Real.pi) :=
          fun s => hτ_sum_per s (-t, z_n)
        have hτ_eq_θ₀ : τ_sum (θ, (-t, z_n)) = τ_sum (θ₀, (-t, z_n)) := by
          rw [← hθ_decomp]
          exact hτ_per_w.int_mul k θ₀
        rw [hτ_eq_θ₀, hSigma_bot r ⟨hr_gt1, hr_101_50⟩ (σ₁ θ₀) z_n hzn, hρ_eq,
          (hτ_sum_pieces (-t, z_n) hw_mem).1 θ₀ ⟨hθ₀_Ico.1, le_of_lt hb⟩]
        ring_nf
    · by_cases hc : θ₀ < θ_c
      · have hmid : γ_raw (θ₀, t) ∈ U_mid :=
          hRaw_Waist1_mid θ₀ ⟨le_of_not_gt hb, hc⟩ t ht
        refine ⟨hUmid_sub hmid, ?_⟩
        intro z_n hzn
        have hw_mem : (-t, z_n) ∈ openDisk2 1 := by
          show (-t) ^ 2 + z_n ^ 2 < 1 ^ 2
          nlinarith [ht.1, ht.2, hzn.1, hzn.2]
        have hτ_per_w : Function.Periodic (fun s => τ_sum (s, (-t, z_n))) (2 * Real.pi) :=
          fun s => hτ_sum_per s (-t, z_n)
        have hτ_eq_θ₀ : τ_sum (θ, (-t, z_n)) = τ_sum (θ₀, (-t, z_n)) := by
          rw [← hθ_decomp]
          exact hτ_per_w.int_mul k θ₀
        rw [hτ_eq_θ₀, hSigma_mid (γ_raw (θ₀, t)) hmid z_n hzn,
          (hτ_sum_pieces (-t, z_n) hw_mem).2.1 θ₀ ⟨le_of_not_gt hb, le_of_lt hc⟩]
        dsimp only [γ_raw, rbgDBCollarRaw]
        rw [hfl_θ₀]
        simp only [Int.cast_zero, zero_mul, sub_zero, hb, hc, ↓reduceIte]
        ring_nf
      · by_cases hd : θ₀ < θ_d
        · have hγ_val : γ_raw (θ₀, t) = G₂ (r * Real.cos (σ₂ θ₀), r * Real.sin (σ₂ θ₀)) := by
            dsimp only [γ_raw, rbgDBCollarRaw, r]
            rw [hfl_θ₀]
            simp only [Int.cast_zero, zero_mul, sub_zero, hb, hc, hd, ↓reduceIte]
          rw [hγ_val]
          set z₂ : ℝ × ℝ := (r * Real.cos (σ₂ θ₀), r * Real.sin (σ₂ θ₀))
          have hz₂_sq : z₂.1 ^ 2 + z₂.2 ^ 2 = r ^ 2 := by
            dsimp only [z₂]
            calc (r * Real.cos (σ₂ θ₀)) ^ 2 + (r * Real.sin (σ₂ θ₀)) ^ 2
                = r ^ 2 * (Real.cos (σ₂ θ₀) ^ 2 + Real.sin (σ₂ θ₀) ^ 2) := by ring
              _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          have hz₂_open : z₂ ∈ openDisk2 (101 / 50) := by
            show z₂.1 ^ 2 + z₂.2 ^ 2 < (101 / 50 : ℝ) ^ 2
            rw [hz₂_sq]
            nlinarith
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [hU_DB_eq]
            exact Or.inr ⟨z₂, hz₂_open, rfl⟩
          · rintro (hK₁ | hK₂)
            · have hy_lo := hK₁_y (G₂ z₂) hK₁
              have hy_raw := hG₂_y_open z₂ hz₂_open
              have hy_hi : 299 / 400 < (G₂ z₂).2 := by
                change 299 / 400 < -(G₂_raw z₂).2
                linarith
              linarith
            · have hz1 : (φ₂ (G₂ z₂)).1 ^ 2 + (φ₂ (G₂ z₂)).2 ^ 2 ≤ 1 ^ 2 := hK₂.2
              rw [hφ₂G₂ z₂, hz₂_sq] at hz1
              nlinarith
          · intro z_n hzn
            have hw_mem : (-t, z_n) ∈ openDisk2 1 := by
              show (-t) ^ 2 + z_n ^ 2 < 1 ^ 2
              nlinarith [ht.1, ht.2, hzn.1, hzn.2]
            have hτ_per_w : Function.Periodic (fun s => τ_sum (s, (-t, z_n))) (2 * Real.pi) :=
              fun s => hτ_sum_per s (-t, z_n)
            have hτ_eq_θ₀ : τ_sum (θ, (-t, z_n)) = τ_sum (θ₀, (-t, z_n)) := by
              rw [← hθ_decomp]
              exact hτ_per_w.int_mul k θ₀
            rw [hτ_eq_θ₀, hSigma_top r ⟨hr_gt1, hr_101_50⟩ (σ₂ θ₀) z_n hzn, hρ_eq,
              (hτ_sum_pieces (-t, z_n) hw_mem).2.2.1 θ₀ ⟨le_of_not_gt hc, le_of_lt hd⟩]
            ring_nf
        · have hmid : γ_raw (θ₀, t) ∈ U_mid :=
            hRaw_Waist2_mid θ₀ ⟨le_of_not_gt hd, hθ₀_Ico.2⟩ t ht
          refine ⟨hUmid_sub hmid, ?_⟩
          intro z_n hzn
          have hw_mem : (-t, z_n) ∈ openDisk2 1 := by
            show (-t) ^ 2 + z_n ^ 2 < 1 ^ 2
            nlinarith [ht.1, ht.2, hzn.1, hzn.2]
          have hτ_per_w : Function.Periodic (fun s => τ_sum (s, (-t, z_n))) (2 * Real.pi) :=
            fun s => hτ_sum_per s (-t, z_n)
          have hτ_eq_θ₀ : τ_sum (θ, (-t, z_n)) = τ_sum (θ₀, (-t, z_n)) := by
            rw [← hθ_decomp]
            exact hτ_per_w.int_mul k θ₀
          rw [hτ_eq_θ₀, hSigma_mid (γ_raw (θ₀, t)) hmid z_n hzn,
            (hτ_sum_pieces (-t, z_n) hw_mem).2.2.2 θ₀ ⟨le_of_not_gt hd, le_of_lt hθ₀_Ico.2⟩]
          dsimp only [γ_raw, rbgDBCollarRaw]
          rw [hfl_θ₀]
          simp only [Int.cast_zero, zero_mul, sub_zero, hb, hc, hd, ↓reduceIte]
          ring_nf

  
  have hσ₁_mono : StrictMonoOn σ₁ (Set.Icc 0 θ_b) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 θ_b) hσ₁_sm.continuous.continuousOn
      (fun x hx => hσ₁_deriv x (interior_subset hx))

  have hσ₂_mono : StrictMonoOn σ₂ (Set.Icc θ_c θ_d) :=
    strictMonoOn_of_deriv_pos (convex_Icc θ_c θ_d) hσ₂_sm.continuous.continuousOn
      (fun x hx => hσ₂_deriv x (interior_subset hx))

  obtain ⟨δ_b, hδ_b_pos, hδ_b_est⟩ :=
    Metric.continuousAt_iff.mp hσ₁_sm.continuous.continuousAt ((1 / 8) * δ₁) (by linarith [hδ₁_lo])
  obtain ⟨δ_0, hδ_0_pos, hδ_0_est⟩ :=
    Metric.continuousAt_iff.mp (hσ₁_sm.continuous.continuousAt (x := 0))
      ((1 / 8) * δ₁) (by linarith [hδ₁_lo])
  obtain ⟨δ_c, hδ_c_pos, hδ_c_est⟩ :=
    Metric.continuousAt_iff.mp (hσ₂_sm.continuous.continuousAt (x := θ_c))
      ((1 / 8) * δ₂) (by linarith [hδ₂_lo])
  obtain ⟨δ_d, hδ_d_pos, hδ_d_est⟩ :=
    Metric.continuousAt_iff.mp (hσ₂_sm.continuous.continuousAt (x := θ_d))
      ((1 / 8) * δ₂) (by linarith [hδ₂_lo])

  set η_bc : ℝ := min (min (θ_b / 2) ((θ_d - θ_c) / 2)) (min δ_b δ_c)
  have hη_bc_pos : 0 < η_bc :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min hδ_b_pos hδ_c_pos)

  have hStrip_bc :
      ∀ s ∈ Set.Ioo (θ_b - η_bc) (θ_c + η_bc), ∀ t ∈ I_raw, γ_raw (s, t) ∈ U_mid := by
    intro s hs t ht
    have hη_le_b : η_bc ≤ θ_b / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hη_le_cd : η_bc ≤ (θ_d - θ_c) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hη_le_δb : η_bc ≤ δ_b := le_trans (min_le_right _ _) (min_le_left _ _)
    have hη_le_δc : η_bc ≤ δ_c := le_trans (min_le_right _ _) (min_le_right _ _)
    set r := 2 - (1 / 2) * t
    have hr_mem : r ∈ Set.Ico (48 / 25 : ℝ) (101 / 50) :=
      ⟨by dsimp only [r]; linarith [ht.2], by dsimp only [r]; linarith [ht.1]⟩
    by_cases hs_b : s < θ_b
    · have hs_pos : 0 < s := by linarith [hs.1, hθ_b_pos]
      have hs_Ico : s ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨le_of_lt hs_pos, by linarith [hs_b, hθ_bc, hθ_cd, hθ_d_lt]⟩
      have hfl : Int.floor (s / (2 * Real.pi)) = 0 := hFloor_Ico s hs_Ico
      have hσ_hi : σ₁ s < 2 * Real.pi - δ₁ := by
        rw [← hσ₁_b]
        exact hσ₁_mono ⟨le_of_lt hs_pos, le_of_lt hs_b⟩ ⟨le_of_lt hθ_b_pos, le_rfl⟩ hs_b
      have hdist_b : dist s θ_b < δ_b := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs_b, hδ_b_pos]⟩
      have hσ_lo_dist := hδ_b_est hdist_b
      rw [Real.dist_eq, hσ₁_b] at hσ_lo_dist
      have hσ_lo : 2 * Real.pi - (9 / 8) * δ₁ < σ₁ s := by
        linarith [(abs_lt.mp hσ_lo_dist).1]
      set α := σ₁ s - 2 * Real.pi
      have hα_lo : -(9 / 8) * δ₁ < α := by dsimp only [α]; linarith
      have hα_hi : α < (9 / 8) * δ₁ := by dsimp only [α]; linarith [hδ₁_lo]
      have hσ_eq_α : σ₁ s = α + 2 * Real.pi := by dsimp only [α]; ring
      have hγ_val : γ_raw (s, t) = G₁ (r * Real.cos α, r * Real.sin α) := by
        dsimp only [γ_raw, rbgDBCollarRaw, r]
        rw [hfl]
        simp only [Int.cast_zero, zero_mul, sub_zero, hs_b, ↓reduceIte]
        rw [hσ_eq_α, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [hγ_val, hG₁_col r hr_mem α ⟨le_of_lt hα_lo, le_of_lt hα_hi⟩]
      have hx_lo : -9 / 8 < -α / δ₁ := (lt_div_iff₀ hδ₁_lo).mpr (by linarith)
      have hx_hi : -α / δ₁ < 9 / 8 := (div_lt_iff₀ hδ₁_lo).mpr (by linarith)
      refine ⟨⟨hx_lo, hx_hi⟩, ⟨?_, ?_⟩⟩
      · dsimp only [r]; linarith [ht.2]
      · dsimp only [r]; linarith [ht.1]
    · by_cases hs_c : s < θ_c
      · exact hRaw_Waist1_mid s ⟨le_of_not_gt hs_b, hs_c⟩ t ht
      · have hs_ge_c : θ_c ≤ s := le_of_not_gt hs_c
        have hs_lt_d : s < θ_d := by linarith [hs.2, hθ_cd]
        have hs_Ico : s ∈ Set.Ico 0 (2 * Real.pi) :=
          ⟨by linarith [hθ_b_pos, hθ_bc, hs_ge_c], by linarith [hs_lt_d, hθ_d_lt]⟩
        have hfl : Int.floor (s / (2 * Real.pi)) = 0 := hFloor_Ico s hs_Ico
        have hσ_lo : δ₂ ≤ σ₂ s := by
          rcases eq_or_lt_of_le hs_ge_c with rfl | hs_gt_c
          · exact le_of_eq hσ₂_c.symm
          · rw [← hσ₂_c]
            exact le_of_lt (hσ₂_mono ⟨le_rfl, le_of_lt hθ_cd⟩ ⟨hs_ge_c, le_of_lt hs_lt_d⟩ hs_gt_c)
        have hdist_c : dist s θ_c < δ_c := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs_ge_c, hδ_c_pos], by linarith [hs.2]⟩
        have hσ_hi_dist := hδ_c_est hdist_c
        rw [Real.dist_eq, hσ₂_c] at hσ_hi_dist
        have hσ_hi : σ₂ s < (9 / 8) * δ₂ := by
          linarith [(abs_lt.mp hσ_hi_dist).2]
        set β := σ₂ s
        have hβ_lo : -(9 / 8) * δ₂ < β := by dsimp only [β]; linarith [hδ₂_lo]
        have hγ_val : γ_raw (s, t) = -G₂_raw (r * Real.cos β, r * Real.sin β) := by
          dsimp only [γ_raw, rbgDBCollarRaw, G₂, β, r]
          rw [hfl]
          simp only [Int.cast_zero, zero_mul, sub_zero, hs_b, hs_c, hs_lt_d, ↓reduceIte]
        rw [hγ_val, hG₂_col r hr_mem β ⟨le_of_lt hβ_lo, le_of_lt hσ_hi⟩]
        have hx_lo : -9 / 8 < β / δ₂ := (lt_div_iff₀ hδ₂_lo).mpr (by linarith)
        have hx_hi : β / δ₂ < 9 / 8 := (div_lt_iff₀ hδ₂_lo).mpr (by linarith)
        have hneg_β : -(-β / δ₂) = β / δ₂ := by ring
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · show (-9 / 8 : ℝ) < -(-β / δ₂)
          rw [hneg_β]; exact hx_lo
        · show -(-β / δ₂) < (9 / 8 : ℝ)
          rw [hneg_β]; exact hx_hi
        · show (-19 / 25 : ℝ) < -(-3 / 4 + (1 / 8) * (r - 2))
          dsimp only [r]; linarith [ht.1]
        · show -(-3 / 4 + (1 / 8) * (r - 2)) < (19 / 25 : ℝ)
          dsimp only [r]; linarith [ht.2]

  set η_d0 : ℝ := min (min ((θ_d - θ_c) / 2) (θ_b / 2)) (min δ_d δ_0)
  have hη_d0_pos : 0 < η_d0 :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min hδ_d_pos hδ_0_pos)

  have hStrip_d0 :
      ∀ s ∈ Set.Ioo (θ_d - η_d0) (2 * Real.pi + η_d0), ∀ t ∈ I_raw, γ_raw (s, t) ∈ U_mid := by
    intro s hs t ht
    have hη_le_cd : η_d0 ≤ (θ_d - θ_c) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hη_le_b : η_d0 ≤ θ_b / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hη_le_δd : η_d0 ≤ δ_d := le_trans (min_le_right _ _) (min_le_left _ _)
    have hη_le_δ0 : η_d0 ≤ δ_0 := le_trans (min_le_right _ _) (min_le_right _ _)
    set r := 2 - (1 / 2) * t
    have hr_mem : r ∈ Set.Ico (48 / 25 : ℝ) (101 / 50) :=
      ⟨by dsimp only [r]; linarith [ht.2], by dsimp only [r]; linarith [ht.1]⟩
    by_cases hs_d : s < θ_d
    · have hs_gt_c : θ_c < s := by linarith [hs.1, hθ_cd]
      have hs_not_b : ¬ (s < θ_b) := not_lt.mpr (by linarith [hθ_bc, hs_gt_c])
      have hs_not_c : ¬ (s < θ_c) := not_lt.mpr (le_of_lt hs_gt_c)
      have hs_Ico : s ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨by linarith [hθ_b_pos, hθ_bc, hs_gt_c], by linarith [hs_d, hθ_d_lt]⟩
      have hfl : Int.floor (s / (2 * Real.pi)) = 0 := hFloor_Ico s hs_Ico
      have hσ_hi : σ₂ s < 2 * Real.pi - δ₂ := by
        rw [← hσ₂_d]
        exact hσ₂_mono ⟨le_of_lt hs_gt_c, le_of_lt hs_d⟩ ⟨le_of_lt hθ_cd, le_rfl⟩ hs_d
      have hdist_d : dist s θ_d < δ_d := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs_d, hδ_d_pos]⟩
      have hσ_lo_dist := hδ_d_est hdist_d
      rw [Real.dist_eq, hσ₂_d] at hσ_lo_dist
      have hσ_lo : 2 * Real.pi - (9 / 8) * δ₂ < σ₂ s := by
        linarith [(abs_lt.mp hσ_lo_dist).1]
      set β := σ₂ s - 2 * Real.pi
      have hβ_lo : -(9 / 8) * δ₂ < β := by dsimp only [β]; linarith
      have hβ_hi : β < (9 / 8) * δ₂ := by dsimp only [β]; linarith [hδ₂_lo]
      have hσ_eq_β : σ₂ s = β + 2 * Real.pi := by dsimp only [β]; ring
      have hγ_val : γ_raw (s, t) = -G₂_raw (r * Real.cos β, r * Real.sin β) := by
        dsimp only [γ_raw, rbgDBCollarRaw, G₂, r]
        rw [hfl]
        simp only [Int.cast_zero, zero_mul, sub_zero, hs_not_b, hs_not_c, hs_d, ↓reduceIte]
        rw [hσ_eq_β, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [hγ_val, hG₂_col r hr_mem β ⟨le_of_lt hβ_lo, le_of_lt hβ_hi⟩]
      have hx_lo : -9 / 8 < β / δ₂ := (lt_div_iff₀ hδ₂_lo).mpr (by linarith)
      have hx_hi : β / δ₂ < 9 / 8 := (div_lt_iff₀ hδ₂_lo).mpr (by linarith)
      have hneg_β : -(-β / δ₂) = β / δ₂ := by ring
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · show (-9 / 8 : ℝ) < -(-β / δ₂)
        rw [hneg_β]; exact hx_lo
      · show -(-β / δ₂) < (9 / 8 : ℝ)
        rw [hneg_β]; exact hx_hi
      · show (-19 / 25 : ℝ) < -(-3 / 4 + (1 / 8) * (r - 2))
        dsimp only [r]; linarith [ht.1]
      · show -(-3 / 4 + (1 / 8) * (r - 2)) < (19 / 25 : ℝ)
        dsimp only [r]; linarith [ht.2]
    · by_cases hs_2pi : s < 2 * Real.pi
      · exact hRaw_Waist2_mid s ⟨le_of_not_gt hs_d, hs_2pi⟩ t ht
      · have hs_ge_2pi : 2 * Real.pi ≤ s := le_of_not_gt hs_2pi
        set s' := s - 2 * Real.pi
        have hs'_nonneg : 0 ≤ s' := by dsimp only [s']; linarith
        have hs'_lt_η : s' < η_d0 := by dsimp only [s']; linarith [hs.2]
        have hs'_lt_b : s' < θ_b := by linarith [hθ_b_pos]
        have hs_eq_s' : s = s' + 2 * Real.pi := by dsimp only [s']; ring
        rw [hs_eq_s', hRaw_per s' t]
        have hs'_Ico : s' ∈ Set.Ico 0 (2 * Real.pi) :=
          ⟨hs'_nonneg, by linarith [hs'_lt_b, hθ_bc, hθ_cd, hθ_d_lt]⟩
        have hfl : Int.floor (s' / (2 * Real.pi)) = 0 := hFloor_Ico s' hs'_Ico
        have hσ_lo : δ₁ ≤ σ₁ s' := by
          rcases eq_or_lt_of_le hs'_nonneg with h0 | hs'_pos
          · rw [← h0, hσ₁_0]
          · rw [← hσ₁_0]
            exact le_of_lt (hσ₁_mono ⟨le_rfl, le_of_lt hθ_b_pos⟩ ⟨hs'_nonneg, le_of_lt hs'_lt_b⟩ hs'_pos)
        have hdist_0 : dist s' 0 < δ_0 := by
          rw [Real.dist_eq, sub_zero, abs_lt]
          exact ⟨by linarith [hs'_nonneg, hδ_0_pos], by linarith [hs'_lt_η]⟩
        have hσ_hi_dist := hδ_0_est hdist_0
        rw [Real.dist_eq, hσ₁_0] at hσ_hi_dist
        have hσ_hi : σ₁ s' < (9 / 8) * δ₁ := by
          linarith [(abs_lt.mp hσ_hi_dist).2]
        set α := σ₁ s'
        have hα_lo : -(9 / 8) * δ₁ < α := by dsimp only [α]; linarith [hδ₁_lo]
        have hγ_val : γ_raw (s', t) = G₁ (r * Real.cos α, r * Real.sin α) := by
          dsimp only [γ_raw, rbgDBCollarRaw, α, r]
          rw [hfl]
          simp only [Int.cast_zero, zero_mul, sub_zero, hs'_lt_b, ↓reduceIte]
        rw [hγ_val, hG₁_col r hr_mem α ⟨le_of_lt hα_lo, le_of_lt hσ_hi⟩]
        have hx_lo : -9 / 8 < -α / δ₁ := (lt_div_iff₀ hδ₁_lo).mpr (by linarith)
        have hx_hi : -α / δ₁ < 9 / 8 := (div_lt_iff₀ hδ₁_lo).mpr (by linarith)
        refine ⟨⟨hx_lo, hx_hi⟩, ⟨?_, ?_⟩⟩
        · dsimp only [r]; linarith [ht.2]
        · dsimp only [r]; linarith [ht.1]

  
  have hDet3_bij :
      ∀ L : (ℝ × (ℝ × ℝ)) →L[ℝ] R3,
        0 < det3Vec (L (1, (0, 0))) (L (0, (1, 0))) (L (0, (0, 1))) →
        Function.Bijective L := by
    intro L hdet
    set u0 := L (1, (0, 0))
    set u1 := L (0, (1, 0))
    set u2 := L (0, (0, 1))
    set D := det3Vec u0 u1 u2
    have hD : D ≠ 0 := ne_of_gt hdet
    have hL_eq : ∀ x : ℝ × (ℝ × ℝ), L x = x.1 • u0 + x.2.1 • u1 + x.2.2 • u2 := by
      intro x
      have hx : x = x.1 • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
          x.2.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
          x.2.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
        ext <;> simp
      conv_lhs => rw [hx]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
    let M : R3 → ℝ × (ℝ × ℝ) := fun y =>
      (det3Vec y u1 u2 / D, (det3Vec u0 y u2 / D, det3Vec u0 u1 y / D))
    have hLeft : Function.LeftInverse M L := by
      intro x
      rw [hL_eq x]
      ext
      · simp only [M, det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_eq_iff hD]
        dsimp only [D, det3Vec]
        ring
      · simp only [M, det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_eq_iff hD]
        dsimp only [D, det3Vec]
        ring
      · simp only [M, det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [div_eq_iff hD]
        dsimp only [D, det3Vec]
        ring
    have hRight : Function.RightInverse M L := by
      intro y
      rw [hL_eq (M y)]
      ext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl
      · simp only [M, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hcomb :
            det3Vec y u1 u2 / D * u0 0 + det3Vec u0 y u2 / D * u1 0 + det3Vec u0 u1 y / D * u2 0 =
              (det3Vec y u1 u2 * u0 0 + det3Vec u0 y u2 * u1 0 + det3Vec u0 u1 y * u2 0) / D := by
          ring
        rw [hcomb, div_eq_iff hD]
        dsimp only [D, det3Vec]
        ring
      · simp only [M, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hcomb :
            det3Vec y u1 u2 / D * u0 1 + det3Vec u0 y u2 / D * u1 1 + det3Vec u0 u1 y / D * u2 1 =
              (det3Vec y u1 u2 * u0 1 + det3Vec u0 y u2 * u1 1 + det3Vec u0 u1 y * u2 1) / D := by
          ring
        rw [hcomb, div_eq_iff hD]
        dsimp only [D, det3Vec]
        ring
      · simp only [M, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hcomb :
            det3Vec y u1 u2 / D * u0 2 + det3Vec u0 y u2 / D * u1 2 + det3Vec u0 u1 y / D * u2 2 =
              (det3Vec y u1 u2 * u0 2 + det3Vec u0 y u2 * u1 2 + det3Vec u0 u1 y * u2 2) / D := by
          ring
        rw [hcomb, div_eq_iff hD]
        dsimp only [D, det3Vec]
        ring
    exact ⟨hLeft.injective, hRight.surjective⟩

  set g_sum : ℝ × ℝ → R3 := fun q => τ_sum (q.1, (-q.2, 0))
  have hg_sum_sm : ContDiff ℝ (⊤ : ℕ∞) g_sum :=
    hτ_sum_sm.comp (contDiff_fst.prodMk (contDiff_snd.neg.prodMk contDiff_const))

  have hBox_on_Umid :
      ∀ q : ℝ × ℝ, q.2 ∈ I_raw → γ_raw q ∈ U_mid →
        β_box (-(γ_raw q).1, ((γ_raw q).2, 0)) = g_sum q := by
    intro q hq_raw hq_mid
    have h0_in : (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by norm_num
    have h1 := hSigma_mid (γ_raw q) hq_mid 0 h0_in
    rw [mul_zero] at h1
    have h2 := (hRaw_3D q.1 q.2 hq_raw).2 0 h0_in
    exact h1.symm.trans h2

  have hContDiffAt_Umid :
      ∀ (V : Set (ℝ × ℝ)) (q_star : ℝ × ℝ),
        IsOpen V →
        q_star ∈ V →
        (∀ q ∈ V, q.2 ∈ I_raw ∧ γ_raw q ∈ U_mid) →
        ContDiffAt ℝ (⊤ : ℕ∞) γ_raw q_star := by
    intro V q_star hV_open hq_star hV_mid
    have hOpenBox : IsOpen openBandBox3 :=
      isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hp_box : ∀ q ∈ V, (-(γ_raw q).1, ((γ_raw q).2, (0 : ℝ))) ∈ openBandBox3 := by
      intro q hq
      have hm := (hV_mid q hq).2
      refine ⟨⟨by linarith [hm.1.2], by linarith [hm.1.1]⟩,
        ⟨⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩, by norm_num⟩⟩
    set P_star : ℝ × (ℝ × ℝ) := (-(γ_raw q_star).1, ((γ_raw q_star).2, 0))
    have hP_mem : P_star ∈ openBandBox3 := hp_box q_star hq_star
    set L_star := fderiv ℝ β_box P_star
    have hL_bij : Function.Bijective L_star :=
      hDet3_bij L_star (hβ_det P_star hP_mem)
    let L_equiv : (ℝ × (ℝ × ℝ)) ≃L[ℝ] R3 :=
      ContinuousLinearEquiv.ofBijective L_star
        (LinearMap.ker_eq_bot.mpr hL_bij.1) (LinearMap.range_eq_top.mpr hL_bij.2)
    have hL_coe : (L_equiv : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) = L_star :=
      ContinuousLinearMap.ext (fun _ => rfl)
    have hf_cd : ContDiffAt ℝ (⊤ : ℕ∞) β_box P_star := hβ_sm.contDiffAt
    have hf_deriv : HasFDerivAt β_box (L_equiv : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) P_star := by
      rw [hL_coe]
      exact (hf_cd.differentiableAt (by simp)).hasFDerivAt
    let e_box := ContDiffAt.toOpenPartialHomeomorph β_box hf_cd hf_deriv (by simp)
    have he_coe : (e_box : ℝ × (ℝ × ℝ) → R3) = β_box :=
      ContDiffAt.toOpenPartialHomeomorph_coe hf_cd hf_deriv (by simp)
    have hP_src : P_star ∈ e_box.source :=
      ContDiffAt.mem_toOpenPartialHomeomorph_source hf_cd hf_deriv (by simp)
    have h_img_eq : e_box P_star = g_sum q_star := by
      rw [he_coe]
      exact hBox_on_Umid q_star (hV_mid q_star hq_star).1 (hV_mid q_star hq_star).2
    have hg_tgt : g_sum q_star ∈ e_box.target := by
      rw [← h_img_eq]
      exact e_box.map_source hP_src
    have hsymm_P : e_box.symm (g_sum q_star) = P_star := by
      rw [← h_img_eq]
      exact e_box.left_inv hP_src
    have hsymm_cd : ContDiffAt ℝ (⊤ : ℕ∞) e_box.symm (g_sum q_star) := by
      apply e_box.contDiffAt_symm hg_tgt (f₀' := L_equiv)
      · rw [hsymm_P, he_coe]
        exact hf_deriv
      · rw [hsymm_P, he_coe]
        exact hf_cd
    let h_comp : ℝ × ℝ → ℝ × (ℝ × ℝ) := fun q => e_box.symm (g_sum q)
    have hh_cd : ContDiffAt ℝ (⊤ : ℕ∞) h_comp q_star :=
      hsymm_cd.comp q_star hg_sum_sm.contDiffAt
    let Φ_inv : ℝ × ℝ → ℝ × ℝ := fun q => (-(h_comp q).1, (h_comp q).2.1)
    have hΦ_cd : ContDiffAt ℝ (⊤ : ℕ∞) Φ_inv q_star :=
      hh_cd.fst.neg.prodMk hh_cd.snd.fst
    have h_ev : γ_raw =ᶠ[nhds q_star] Φ_inv := by
      have h1 : V ∈ nhds q_star := hV_open.mem_nhds hq_star
      have h2 : g_sum ⁻¹' e_box.target ∈ nhds q_star :=
        hg_sum_sm.continuous.continuousAt.preimage_mem_nhds (e_box.open_target.mem_nhds hg_tgt)
      have h3 : h_comp ⁻¹' openBandBox3 ∈ nhds q_star := by
        apply hh_cd.continuousAt.preimage_mem_nhds
        apply hOpenBox.mem_nhds
        show e_box.symm (g_sum q_star) ∈ openBandBox3
        rw [hsymm_P]
        exact hP_mem
      filter_upwards [h1, h2, h3] with q hqV hq_tgt hq_box
      have hQ_raw_mem : (-(γ_raw q).1, ((γ_raw q).2, (0 : ℝ))) ∈ openBandBox3 := hp_box q hqV
      have hQ_inv_mem : h_comp q ∈ openBandBox3 := hq_box
      have hβ_eq : β_box (-(γ_raw q).1, ((γ_raw q).2, 0)) = β_box (h_comp q) := by
        rw [hBox_on_Umid q (hV_mid q hqV).1 (hV_mid q hqV).2, ← he_coe]
        exact (e_box.right_inv hq_tgt).symm
      have hQ_eq : (-(γ_raw q).1, ((γ_raw q).2, (0 : ℝ))) = h_comp q :=
        hβ_inj hQ_raw_mem hQ_inv_mem hβ_eq
      have hfst := congrArg Prod.fst hQ_eq
      have hsnd := congrArg (Prod.fst ∘ Prod.snd) hQ_eq
      dsimp only at hfst hsnd
      ext
      · dsimp only [Φ_inv]
        linarith
      · dsimp only [Φ_inv]
        exact hsnd
    exact hΦ_cd.congr_of_eventuallyEq h_ev

  have hRaw_cd_Ico :
      ∀ s ∈ Set.Ico 0 (2 * Real.pi), ∀ t₀ ∈ I_raw,
        ContDiffAt ℝ (⊤ : ℕ∞) γ_raw (s, t₀) := by
    intro s hs t₀ ht₀
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · set V_d0 := Set.Ioo (θ_d - η_d0) (2 * Real.pi + η_d0) ×ˢ I_raw
      have h2pi_cd : ContDiffAt ℝ (⊤ : ℕ∞) γ_raw (2 * Real.pi, t₀) :=
        hContDiffAt_Umid V_d0 (2 * Real.pi, t₀) (isOpen_Ioo.prod isOpen_Ioo)
          ⟨⟨by linarith [hθ_d_lt, hη_d0_pos], by linarith [hη_d0_pos]⟩, ht₀⟩
          (fun q hq => ⟨hq.2, hStrip_d0 q.1 hq.1 q.2 hq.2⟩)
      let shift2pi : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + 2 * Real.pi, q.2)
      have hshift_sm : ContDiff ℝ (⊤ : ℕ∞) shift2pi :=
        (contDiff_fst.add contDiff_const).prodMk contDiff_snd
      have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => γ_raw (shift2pi q)) (0, t₀) := by
        have hpt : shift2pi (0, t₀) = (2 * Real.pi, t₀) := by
          ext <;> simp [shift2pi]
        have h2pi_cd' : ContDiffAt ℝ (⊤ : ℕ∞) γ_raw (shift2pi (0, t₀)) := by
          rwa [hpt]
        exact h2pi_cd'.comp (0, t₀) hshift_sm.contDiffAt
      have hfun_eq : (fun q => γ_raw (shift2pi q)) = γ_raw := by
        funext q
        exact hRaw_per q.1 q.2
      rwa [hfun_eq] at hcomp_cd
    · by_cases hs_b : s < θ_b
      · set V_0b := Set.Ioo 0 θ_b ×ˢ I_raw
        let F_bulb1 : ℝ × ℝ → ℝ × ℝ := fun q =>
          G₁ ((2 - (1 / 2) * q.2) * Real.cos (σ₁ q.1),
              (2 - (1 / 2) * q.2) * Real.sin (σ₁ q.1))
        have hrad_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => 2 - (1 / 2) * q.2) :=
          contDiff_const.sub (contDiff_const.mul contDiff_snd)
        have hang_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => σ₁ q.1) :=
          hσ₁_sm.comp contDiff_fst
        have hF1_sm : ContDiff ℝ (⊤ : ℕ∞) F_bulb1 :=
          hG₁_sm.comp
            ((hrad_sm.mul (Real.contDiff_cos.comp hang_sm)).prodMk
              (hrad_sm.mul (Real.contDiff_sin.comp hang_sm)))
        have hev : γ_raw =ᶠ[nhds (s, t₀)] F_bulb1 := by
          filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hs_pos, hs_b⟩, ht₀⟩] with q hq
          have hq_Ico : q.1 ∈ Set.Ico 0 (2 * Real.pi) :=
            ⟨le_of_lt hq.1.1, by linarith [hq.1.2, hθ_bc, hθ_cd, hθ_d_lt]⟩
          have hfl : Int.floor (q.1 / (2 * Real.pi)) = 0 := hFloor_Ico q.1 hq_Ico
          dsimp only [γ_raw, rbgDBCollarRaw, F_bulb1]
          rw [hfl]
          simp only [Int.cast_zero, zero_mul, sub_zero, hq.1.2, ↓reduceIte]
        exact hF1_sm.contDiffAt.congr_of_eventuallyEq hev
      · by_cases hs_le_c : s ≤ θ_c
        · set V_bc := Set.Ioo (θ_b - η_bc) (θ_c + η_bc) ×ˢ I_raw
          exact hContDiffAt_Umid V_bc (s, t₀) (isOpen_Ioo.prod isOpen_Ioo)
            ⟨⟨by linarith [le_of_not_gt hs_b, hη_bc_pos], by linarith [hs_le_c, hη_bc_pos]⟩, ht₀⟩
            (fun q hq => ⟨hq.2, hStrip_bc q.1 hq.1 q.2 hq.2⟩)
        · have hs_gt_c : θ_c < s := lt_of_not_ge hs_le_c
          by_cases hs_d : s < θ_d
          · set V_cd := Set.Ioo θ_c θ_d ×ˢ I_raw
            let F_bulb2 : ℝ × ℝ → ℝ × ℝ := fun q =>
              G₂ ((2 - (1 / 2) * q.2) * Real.cos (σ₂ q.1),
                  (2 - (1 / 2) * q.2) * Real.sin (σ₂ q.1))
            have hrad_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => 2 - (1 / 2) * q.2) :=
              contDiff_const.sub (contDiff_const.mul contDiff_snd)
            have hang_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => σ₂ q.1) :=
              hσ₂_sm.comp contDiff_fst
            have hF2_sm : ContDiff ℝ (⊤ : ℕ∞) F_bulb2 :=
              hG₂_sm.comp
                ((hrad_sm.mul (Real.contDiff_cos.comp hang_sm)).prodMk
                  (hrad_sm.mul (Real.contDiff_sin.comp hang_sm)))
            have hev : γ_raw =ᶠ[nhds (s, t₀)] F_bulb2 := by
              filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hs_gt_c, hs_d⟩, ht₀⟩] with q hq
              have hq_Ico : q.1 ∈ Set.Ico 0 (2 * Real.pi) :=
                ⟨by linarith [hθ_b_pos, hθ_bc, hq.1.1], by linarith [hq.1.2, hθ_d_lt]⟩
              have hfl : Int.floor (q.1 / (2 * Real.pi)) = 0 := hFloor_Ico q.1 hq_Ico
              have hnb : ¬ (q.1 < θ_b) := not_lt.mpr (by linarith [hθ_bc, hq.1.1])
              have hnc : ¬ (q.1 < θ_c) := not_lt.mpr (le_of_lt hq.1.1)
              dsimp only [γ_raw, rbgDBCollarRaw, F_bulb2]
              rw [hfl]
              simp only [Int.cast_zero, zero_mul, sub_zero, hnb, hnc, hq.1.2, ↓reduceIte]
            exact hF2_sm.contDiffAt.congr_of_eventuallyEq hev
          · set V_d0 := Set.Ioo (θ_d - η_d0) (2 * Real.pi + η_d0) ×ˢ I_raw
            exact hContDiffAt_Umid V_d0 (s, t₀) (isOpen_Ioo.prod isOpen_Ioo)
              ⟨⟨by linarith [le_of_not_gt hs_d, hη_d0_pos], by linarith [hs.2, hη_d0_pos]⟩, ht₀⟩
              (fun q hq => ⟨hq.2, hStrip_d0 q.1 hq.1 q.2 hq.2⟩)

  have hRaw_cd_all :
      ∀ q ∈ (Set.univ : Set ℝ) ×ˢ I_raw, ContDiffAt ℝ (⊤ : ℕ∞) γ_raw q := by
    rintro ⟨θ, t₀⟩ ⟨_, ht₀⟩
    set k := Int.floor (θ / (2 * Real.pi))
    set θ₀ := θ - (k : ℝ) * (2 * Real.pi)
    have hθ₀_Ico : θ₀ ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨Int.sub_floor_div_mul_nonneg θ h2pi_pos, Int.sub_floor_div_mul_lt θ h2pi_pos⟩
    have hcd₀ : ContDiffAt ℝ (⊤ : ℕ∞) γ_raw (θ₀, t₀) :=
      hRaw_cd_Ico θ₀ hθ₀_Ico t₀ ht₀
    let shift_k : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - (k : ℝ) * (2 * Real.pi), q.2)
    have hshift_sm : ContDiff ℝ (⊤ : ℕ∞) shift_k :=
      (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
    have hcd₀' : ContDiffAt ℝ (⊤ : ℕ∞) γ_raw (shift_k (θ, t₀)) := hcd₀
    have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (γ_raw ∘ shift_k) (θ, t₀) :=
      hcd₀'.comp (θ, t₀) hshift_sm.contDiffAt
    have hfun_eq : γ_raw ∘ shift_k = γ_raw := by
      funext q
      show γ_raw (q.1 - (k : ℝ) * (2 * Real.pi), q.2) = γ_raw q
      have h_add : q.1 - (k : ℝ) * (2 * Real.pi) + (k : ℝ) * (2 * Real.pi) = q.1 := by ring
      have h_eq := hRaw_int_mul k (q.1 - (k : ℝ) * (2 * Real.pi)) q.2
      rw [h_add] at h_eq
      exact h_eq.symm
    rwa [hfun_eq] at hcomp_cd

  have hγ_bdry_sm : ContDiff ℝ (⊤ : ℕ∞) γ_bdry := by
    have hOpen_strip : IsOpen ((Set.univ : Set ℝ) ×ˢ I_raw) :=
      (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
    have hOn : ContDiffOn ℝ (⊤ : ℕ∞) γ_raw ((Set.univ : Set ℝ) ×ˢ I_raw) :=
      hOpen_strip.contDiffOn_iff.mpr hRaw_cd_all
    have hClamp_map_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (q.1, rbgDBTimeClamp q.2)) :=
      contDiff_fst.prodMk (hClamp_sm.comp contDiff_snd)
    exact hOn.comp_contDiff hClamp_map_sm (fun q => ⟨trivial, hClamp_in q.2⟩)

  
  have hγ_bdry_eq_raw :
      ∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8), γ_bdry (θ, t) = γ_raw (θ, t) := by
    intro θ t ht
    show γ_raw (θ, rbgDBTimeClamp t) = γ_raw (θ, t)
    rw [hClamp_id t ⟨by linarith [ht.1], by linarith [ht.2]⟩]

  have hIoo_sub_Iraw : Set.Ioo (-1 / 64 : ℝ) (1 / 8) ⊆ I_raw :=
    fun _ ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩

  have hγ_bdry_3D :
      ∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8),
        γ_bdry (θ, t) ∈ U_DB \ (K₁_u ∪ K₂_u) ∧
        ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          Sigma_3D (γ_bdry (θ, t), z_n) = τ_sum (θ, (-t, z_n)) := by
    intro θ t ht
    rw [hγ_bdry_eq_raw θ t ht]
    exact hRaw_3D θ t (hIoo_sub_Iraw ht)

  have hγ_bdry_inj :
      Set.InjOn γ_bdry (Set.prod (Set.Ico 0 (2 * Real.pi)) (Set.Ioo (-1 / 64 : ℝ) (1 / 8))) := by
    rintro ⟨θ₁, t₁⟩ ⟨hθ₁, ht₁⟩ ⟨θ₂, t₂⟩ ⟨hθ₂, ht₂⟩ hEq
    have h0_in : (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by norm_num
    have h3D_1 := (hγ_bdry_3D θ₁ t₁ ht₁).2 0 h0_in
    have h3D_2 := (hγ_bdry_3D θ₂ t₂ ht₂).2 0 h0_in
    have hτ_eq : τ_sum (θ₁, (-t₁, 0)) = τ_sum (θ₂, (-t₂, 0)) := by
      rw [← h3D_1, hEq, h3D_2]
    have hw₁ : (-t₁, (0 : ℝ)) ∈ openDisk2 1 := by
      show (-t₁) ^ 2 + (0 : ℝ) ^ 2 < 1 ^ 2
      nlinarith [ht₁.1, ht₁.2]
    have hw₂ : (-t₂, (0 : ℝ)) ∈ openDisk2 1 := by
      show (-t₂) ^ 2 + (0 : ℝ) ^ 2 < 1 ^ 2
      nlinarith [ht₂.1, ht₂.2]
    have hpair := hτ_sum_inj ⟨hθ₁, hw₁⟩ ⟨hθ₂, hw₂⟩ hτ_eq
    have h1 : θ₁ = θ₂ := congrArg Prod.fst hpair
    have h2 : -t₁ = -t₂ := congrArg (fun p => p.2.1) hpair
    exact Prod.ext h1 (by linarith)

  have hγ_bdry_det :
      ∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8),
        0 < det2Linear (fderiv ℝ γ_bdry (θ, t)) := by
    intro θ t ht
    set q₀ : (ℝ × ℝ) × ℝ := ((θ, t), 0)
    let A_flip : ((ℝ × ℝ) × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
        ((-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)))
    let F_LHS : (ℝ × ℝ) × ℝ → R3 := fun q => Sigma_3D (γ_bdry q.1, q.2)
    let F_RHS : (ℝ × ℝ) × ℝ → R3 := fun q => τ_sum (A_flip q)
    have h0_in : (0 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by norm_num
    have h_ev_eq : F_LHS =ᶠ[nhds q₀] F_RHS := by
      set O_dom : Set ((ℝ × ℝ) × ℝ) :=
        ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-1 / 64 : ℝ) (1 / 8)) ×ˢ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
      have hO_open : IsOpen O_dom :=
        ((isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo).prod isOpen_Ioo
      have hq₀_mem : q₀ ∈ O_dom := ⟨⟨trivial, ht⟩, h0_in⟩
      filter_upwards [hO_open.mem_nhds hq₀_mem] with q hq
      exact (hγ_bdry_3D q.1.1 q.1.2 hq.1.2).2 q.2 hq.2
    have hfderiv_eq : fderiv ℝ F_LHS q₀ = fderiv ℝ F_RHS q₀ :=
      h_ev_eq.fderiv_eq
    set L_γ := fderiv ℝ γ_bdry (θ, t)
    set L_Sig := fderiv ℝ Sigma_3D (γ_bdry (θ, t), 0)
    set L_τ := fderiv ℝ τ_sum (θ, (-t, 0))
    have hReg_pt := hSigma_reg (γ_bdry (θ, t), 0) ⟨(hγ_bdry_3D θ t ht).1, h0_in⟩
    have hfd_γ : HasFDerivAt γ_bdry L_γ q₀.1 :=
      (hγ_bdry_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hfd_fst : HasFDerivAt (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ)
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) q₀ :=
      hasFDerivAt_fst
    have hfd_snd : HasFDerivAt (Prod.snd : (ℝ × ℝ) × ℝ → ℝ)
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) q₀ :=
      hasFDerivAt_snd
    have hfd_p1 : HasFDerivAt (γ_bdry ∘ Prod.fst)
        (L_γ.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) q₀ :=
      HasFDerivAt.comp q₀ hfd_γ hfd_fst
    have hfd_G : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => (γ_bdry q.1, q.2))
        (((L_γ.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ))) q₀ :=
      hfd_p1.prodMk hfd_snd
    have hfd_LHS : HasFDerivAt F_LHS
        (L_Sig.comp
          (((L_γ.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)))) q₀ :=
      hReg_pt.1.hasFDerivAt.comp q₀ hfd_G
    have hfd_τ : HasFDerivAt τ_sum L_τ (A_flip q₀) :=
      (hτ_sum_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hfd_RHS : HasFDerivAt F_RHS (L_τ.comp A_flip) q₀ :=
      hfd_τ.comp q₀ A_flip.hasFDerivAt
    have h_comp :
        L_Sig.comp
          (((L_γ.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
            (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ))) =
          L_τ.comp A_flip := by
      rw [← hfd_LHS.fderiv, ← hfd_RHS.fderiv, hfderiv_eq]
    set e1 : (ℝ × ℝ) × ℝ := ((1, 0), 0)
    set e2 : (ℝ × ℝ) × ℝ := ((0, 1), 0)
    set e3 : (ℝ × ℝ) × ℝ := ((0, 0), 1)
    have heq1 := congrArg (fun L => L e1) h_comp
    have heq2 := congrArg (fun L => L e2) h_comp
    have heq3 := congrArg (fun L => L e3) h_comp
    set a := (L_γ (1, 0)).1
    set c := (L_γ (1, 0)).2
    set b := (L_γ (0, 1)).1
    set d := (L_γ (0, 1)).2
    have hv1 : (L_γ (1, 0), (0 : ℝ)) = a • e1 + c • e2 := by
      ext <;> simp [a, c, e1, e2]
    have hv2 : (L_γ (0, 1), (0 : ℝ)) = b • e1 + d • e2 := by
      ext <;> simp [b, d, e1, e2]
    have hL1 : L_Sig (L_γ (1, 0), 0) = a • L_Sig e1 + c • L_Sig e2 := by
      rw [hv1, map_add, map_smul, map_smul]
    have hL2 : L_Sig (L_γ (0, 1), 0) = b • L_Sig e1 + d • L_Sig e2 := by
      rw [hv2, map_add, map_smul, map_smul]
    have hR2 : L_τ (0, (-1, 0)) = -L_τ (0, (1, 0)) := by
      have hneg : ((0 : ℝ), ((-1 : ℝ), (0 : ℝ))) = -((0 : ℝ), ((1 : ℝ), (0 : ℝ))) := by
        ext <;> simp
      rw [hneg, map_neg]
    change L_Sig (L_γ (1, 0), 0) = L_τ (1, (-(0 : ℝ), 0)) at heq1
    rw [neg_zero] at heq1
    change L_Sig (L_γ (0, 1), 0) = L_τ (0, (-(1 : ℝ), 0)) at heq2
    change L_Sig (L_γ (0, 0), 1) = L_τ (0, (-(0 : ℝ), 1)) at heq3
    have hLγ0 : L_γ (0, 0) = (0, 0) := L_γ.map_zero
    rw [hLγ0, neg_zero] at heq3
    have hdet_eq :
        det3Vec (L_Sig (L_γ (1, 0), 0)) (L_Sig (L_γ (0, 1), 0)) (L_Sig e3) =
          det3Vec (L_τ (1, (0, 0))) (L_τ (0, (-1, 0))) (L_τ (0, (0, 1))) := by
      change det3Vec (L_Sig (L_γ (1, 0), 0)) (L_Sig (L_γ (0, 1), 0)) (L_Sig ((0, 0), 1)) =
        det3Vec (L_τ (1, (0, 0))) (L_τ (0, (-(1 : ℝ), 0))) (L_τ (0, (0, 1)))
      rw [heq1, heq2, heq3]
    rw [hL1, hL2, hR2] at hdet_eq
    have hLHS :
        det3Vec (a • L_Sig e1 + c • L_Sig e2) (b • L_Sig e1 + d • L_Sig e2) (L_Sig e3) =
          det2Linear L_γ * det3Vec (L_Sig e1) (L_Sig e2) (L_Sig e3) := by
      dsimp only [det2Linear, a, b, c, d]
      simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hRHS :
        det3Vec (L_τ (1, (0, 0))) (-L_τ (0, (1, 0))) (L_τ (0, (0, 1))) =
          -det3Vec (L_τ (1, (0, 0))) (L_τ (0, (1, 0))) (L_τ (0, (0, 1))) := by
      simp only [det3Vec, PiLp.neg_apply]
      ring
    rw [hLHS, hRHS] at hdet_eq
    have hSig_neg : det3Vec (L_Sig e1) (L_Sig e2) (L_Sig e3) < 0 := hReg_pt.2.2.1
    have hw0_in : (-t, (0 : ℝ)) ∈ openDisk2 1 := by
      show (-t) ^ 2 + (0 : ℝ) ^ 2 < 1 ^ 2
      nlinarith [ht.1, ht.2]
    have hτ_pos : 0 < det3Vec (L_τ (1, (0, 0))) (L_τ (0, (1, 0))) (L_τ (0, (0, 1))) :=
      hτ_sum_det θ (-t, 0) hw0_in
    nlinarith

  refine ⟨γ_bdry, hγ_bdry_sm, ?_, hγ_bdry_inj, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ t
    exact hRaw_per θ (rbgDBTimeClamp t)
  · intro θ
    show γ_raw (θ, rbgDBTimeClamp 0) = rbgDBFrontierLoop0 θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ G₁ G₂ θ
    rw [hClamp_id 0 (by norm_num)]
    exact hRaw_zero θ
  · show γ_raw (0, rbgDBTimeClamp (1 / 16)) =
      G₁ ((63 / 32) * Real.cos δ₁, (63 / 32) * Real.sin δ₁)
    rw [hClamp_id (1 / 16) (by norm_num)]
    exact hRaw_pos_wit
  · show γ_raw (0, rbgDBTimeClamp (-1 / 128)) = (-1, -1535 / 2048)
    rw [hClamp_id (-1 / 128) (by norm_num)]
    exact hRaw_neg_wit
  · intro θ t ht
    exact ⟨(hγ_bdry_3D θ t ht).1.1, hγ_bdry_det θ t ht⟩
  · intro θ t ht z_n hzn
    exact ⟨(hγ_bdry_3D θ t ht).1.2, (hγ_bdry_3D θ t ht).2 z_n hzn⟩


theorem rbg_dogbone_boundary_collar_and_frontier : ∀ (K₁ : Knot) (m₁ : ℤ) (K₂ : Knot) (m₂ : ℤ) (K_sum : Knot) (m_sum : ℤ)
      (avoid : Set R3) (τ₁ τ₂ τ_sum : ℝ × (ℝ × ℝ) → R3)
      (ε : ℝ) (β_box : ℝ × (ℝ × ℝ) → R3)
      (δ₁ δ₂ θ_b θ_c θ_d : ℝ) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ)
      (R_R R_L R_bulb ρ_lobe : ℝ → ℝ) (G₁ φ₁ G₂_raw φ₂_raw : ℝ × ℝ → ℝ × ℝ)
      (U_DB : Set (ℝ × ℝ)) (Sigma_3D : (ℝ × ℝ) × ℝ → R3),
      IsRBGBandSumWitness K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
        ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ →
      IsRBGFlatBulbBase R_bulb ρ_lobe →
      IsRBGFlatBulbChart δ₁ R_bulb G₁ φ₁ →
      IsRBGFlatBulbChart δ₂ R_bulb G₂_raw φ₂_raw →
      IsRBGWaistProfilePair θ_b θ_c θ_d γ₁ γ₂ R_R R_L →
      IsRBGThickenedRibbon3D ε τ₁ τ₂ β_box ρ_lobe
        G₁ φ₁ (fun z => -G₂_raw z) (fun p => φ₂_raw (-p)) U_DB Sigma_3D →
      ∃ (Ω_DB : Set (ℝ × ℝ)) (γ_bdry : ℝ × ℝ → ℝ × ℝ),
        let G₂ := fun z : ℝ × ℝ => -G₂_raw z
        let φ₂ := fun p : ℝ × ℝ => φ₂_raw (-p)
        let W₁ := G₁ '' openDisk2 (7 / 4)
        let W₂ := G₂ '' openDisk2 (7 / 4)
        let K₁_u := {p ∈ W₁ | p ∈ φ₁ ⁻¹' rbgClosedDisk2 1}
        let K₂_u := {p ∈ W₂ | p ∈ φ₂ ⁻¹' rbgClosedDisk2 1}
        IsPlanarDogBoneSpec U_DB Ω_DB R_R R_L R_bulb γ_bdry ∧
        W₁ ⊆ Ω_DB ∧ W₂ ⊆ Ω_DB ∧
        IsCompact (closure W₁ ∪ closure W₂) ∧
        closure W₁ ∪ closure W₂ ⊆ interior Ω_DB ∧
        (∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8), ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          γ_bdry (θ, t) ∉ K₁_u ∪ K₂_u ∧
          Sigma_3D (γ_bdry (θ, t), z_n) = τ_sum (θ, (-t, z_n))) :=
by
  intro K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂
    R_R R_L R_bulb ρ_lobe G₁ φ₁ G₂_raw φ₂_raw U_DB Sigma_3D
    hW hBase hC₁ hC₂ hWaists hRib3D

  have hW_copy : IsRBGBandSumWitness K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
      ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ := hW
  rcases hW with ⟨_, _, _, _,
    hδ₁_lo, hδ₁_hi, hδ₂_lo, hδ₂_hi,
    hθ_b_pos, hθ_bc, hθ_cd, hθ_d_lt,
    hσ₁_sm, hσ₂_sm, hσ₁_deriv, hσ₁_0, hσ₁_b, hσ₂_deriv, hσ₂_c, hσ₂_d,
    _, _, _, _,
    hγ₁_b, hγ₁_c, hγ₂_d, hγ₂_2pi, hγ₁_box, hγ₂_box, _⟩

  have hBase_copy : IsRBGFlatBulbBase R_bulb ρ_lobe := hBase
  rcases hBase with ⟨hRb_sm, hRb_per, hRb_pos, hRb_flat, hRb_ell, _⟩

  have hWaists_copy : IsRBGWaistProfilePair θ_b θ_c θ_d γ₁ γ₂ R_R R_L := hWaists
  rcases hWaists with ⟨hRR_sm, hRR_per, hRR_bds, hRL_sm, hRL_per, hRL_bds,
    hRR_sup, hRR_cap, hRL_sup, hRL_cap, _⟩

  have hRib3D_copy : IsRBGThickenedRibbon3D ε τ₁ τ₂ β_box ρ_lobe
      G₁ φ₁ (fun z => -G₂_raw z) (fun p => φ₂_raw (-p)) U_DB Sigma_3D := hRib3D
  rcases hRib3D with ⟨hU_DB_eq, hU_DB_open, _⟩

  set G₂ : ℝ × ℝ → ℝ × ℝ := fun z => -G₂_raw z
  set Ω_DB : Set (ℝ × ℝ) := rbgDBFrontierDomain R_R R_L R_bulb
  set W₁ : Set (ℝ × ℝ) := G₁ '' openDisk2 (7 / 4)
  set W₂ : Set (ℝ × ℝ) := G₂ '' openDisk2 (7 / 4)

  obtain ⟨hΩ_sub_U, hΩ_closed, hW₁_sub, hW₂_sub, hComp, hInt, hWit_in, hWit_out⟩ :=
    rbg_dogbone_closed_and_lobe_compact δ₁ δ₂ R_R R_L R_bulb ρ_lobe
      G₁ φ₁ G₂_raw φ₂_raw U_DB
      hBase_copy hC₁ hC₂
      hRR_sm hRR_per (fun φ => (hRR_bds φ).1)
      hRL_sm hRL_per (fun φ => (hRL_bds φ).1)
      hRL_cap hU_DB_eq

  have hFrontEq :
      frontier Ω_DB =
        rbgDBFrontierLoop0 θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ G₁ G₂ '' Set.Icc 0 (2 * Real.pi) :=
    rbg_dogbone_static_frontier_eq δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂
      R_R R_L R_bulb ρ_lobe G₁ φ₁ G₂_raw φ₂_raw
      hδ₁_lo hδ₁_hi hδ₂_lo hδ₂_hi
      hθ_b_pos hθ_bc hθ_cd hθ_d_lt
      hσ₁_sm hσ₁_deriv hσ₁_0 hσ₁_b
      hσ₂_sm hσ₂_deriv hσ₂_c hσ₂_d
      hγ₁_b hγ₁_c hγ₂_d hγ₂_2pi hγ₁_box hγ₂_box
      hBase_copy hC₁ hC₂ hWaists_copy hΩ_closed

  obtain ⟨γ_bdry, hγ_sm, hγ_per, hγ_inj, hγ_zero, hγ_pos_wit, hγ_neg_wit, hγ_U_det, hγ_3D⟩ :=
    rbg_dogbone_smooth_collar_and_jacobian K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
      ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ R_bulb ρ_lobe
      G₁ φ₁ G₂_raw φ₂_raw U_DB Sigma_3D
      hW_copy hBase_copy hC₁ hC₂ hRib3D_copy

  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos

  have hγ_mod2pi :
      ∀ (θ u : ℝ),
        let θ₀ := θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
        θ₀ ∈ Set.Ico 0 (2 * Real.pi) ∧ γ_bdry (θ, u) = γ_bdry (θ₀, u) := by
    intro θ u
    dsimp only
    set θ₀ := θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
    have hper_u : Function.Periodic (fun s => γ_bdry (s, u)) (2 * Real.pi) :=
      fun s => hγ_per s u
    refine ⟨⟨Int.sub_floor_div_mul_nonneg θ h2pi_pos, Int.sub_floor_div_mul_lt θ h2pi_pos⟩, ?_⟩
    have h_add : θ₀ + (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) = θ := by
      dsimp only [θ₀]
      ring
    have h_eq := hper_u.int_mul (Int.floor (θ / (2 * Real.pi))) θ₀
    simpa only [h_add] using h_eq

  have hFront_iff :
      ∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8),
        t = 0 ↔ γ_bdry (θ, t) ∈ frontier Ω_DB := by
    intro θ t ht
    obtain ⟨hθ₀_mem, hγ_θ₀⟩ := hγ_mod2pi θ t
    set θ₀ := θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi)
    constructor
    · rintro rfl
      rw [hγ_θ₀, hγ_zero θ₀, hFrontEq]
      exact ⟨θ₀, ⟨hθ₀_mem.1, le_of_lt hθ₀_mem.2⟩, rfl⟩
    · intro hmem
      rw [hFrontEq] at hmem
      rcases hmem with ⟨s, hs_Icc, hs_eq⟩
      have h_eq_s : γ_bdry (s, 0) = γ_bdry (θ₀, t) := by
        rw [hγ_zero s, hs_eq, hγ_θ₀]
      classical
      set s₀ : ℝ := if s = 2 * Real.pi then 0 else s
      have hs₀_mem : s₀ ∈ Set.Ico 0 (2 * Real.pi) := by
        dsimp only [s₀]
        split_ifs with hs_top
        · exact ⟨le_rfl, h2pi_pos⟩
        · exact ⟨hs_Icc.1, lt_of_le_of_ne hs_Icc.2 hs_top⟩
      have hγ_s₀ : γ_bdry (s₀, 0) = γ_bdry (s, 0) := by
        dsimp only [s₀]
        split_ifs with hs_top
        · rw [hs_top]
          have h0 := hγ_per 0 0
          rw [zero_add] at h0
          exact h0.symm
        · rfl
      have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) := by norm_num
      have h_pair_eq : (θ₀, t) = (s₀, (0 : ℝ)) :=
        hγ_inj ⟨hθ₀_mem, ht⟩ ⟨hs₀_mem, h0_Ioo⟩ (h_eq_s.symm.trans hγ_s₀.symm)
      exact congrArg Prod.snd h_pair_eq

  have hFront_compl_sub :
      ∀ q : ℝ × ℝ, q ∉ frontier Ω_DB → q ∈ interior Ω_DB ∪ Ω_DBᶜ := by
    intro q hq
    rw [hΩ_closed.frontier_eq] at hq
    by_cases hqΩ : q ∈ Ω_DB
    · left
      by_contra hq_int
      exact hq ⟨hqΩ, hq_int⟩
    · exact Or.inr hqΩ

  have hDisj_int_compl : Disjoint (interior Ω_DB) Ω_DBᶜ := by
    rw [Set.disjoint_left]
    intro q hq_int hq_compl
    exact hq_compl (interior_subset hq_int)

  set S_pos : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (0 : ℝ) (1 / 8)
  have hS_pos_pre : IsPreconnected S_pos :=
    (convex_univ.prod (convex_Ioo (0 : ℝ) (1 / 8))).isPreconnected
  have hP_pos_pre : IsPreconnected (γ_bdry '' S_pos) :=
    hS_pos_pre.image γ_bdry hγ_sm.continuous.continuousOn
  have hP_pos_union : γ_bdry '' S_pos ⊆ interior Ω_DB ∪ Ω_DBᶜ := by
    rintro _ ⟨⟨s, u⟩, ⟨_, hu⟩, rfl⟩
    have hu_wide : u ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) :=
      ⟨by linarith [hu.1], hu.2⟩
    have hu_ne : u ≠ 0 := ne_of_gt hu.1
    exact hFront_compl_sub (γ_bdry (s, u)) (fun hmem => hu_ne ((hFront_iff s u hu_wide).mpr hmem))
  have hP_pos_nonempty : ((γ_bdry '' S_pos) ∩ interior Ω_DB).Nonempty := by
    refine ⟨γ_bdry (0, 1 / 16), ⟨(0, 1 / 16), ⟨trivial, by norm_num⟩, rfl⟩, ?_⟩
    rw [hγ_pos_wit]
    exact hWit_in δ₁
  have hP_pos_sub : γ_bdry '' S_pos ⊆ interior Ω_DB :=
    hP_pos_pre.subset_left_of_subset_union
      isOpen_interior hΩ_closed.isOpen_compl hDisj_int_compl hP_pos_union hP_pos_nonempty

  set S_neg : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (-1 / 64 : ℝ) 0
  have hS_neg_pre : IsPreconnected S_neg :=
    (convex_univ.prod (convex_Ioo (-1 / 64 : ℝ) 0)).isPreconnected
  have hP_neg_pre : IsPreconnected (γ_bdry '' S_neg) :=
    hS_neg_pre.image γ_bdry hγ_sm.continuous.continuousOn
  have hP_neg_union : γ_bdry '' S_neg ⊆ Ω_DBᶜ ∪ interior Ω_DB := by
    rintro _ ⟨⟨s, u⟩, ⟨_, hu⟩, rfl⟩
    have hu_wide : u ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8) :=
      ⟨hu.1, by linarith [hu.2]⟩
    have hu_ne : u ≠ 0 := ne_of_lt hu.2
    rcases hFront_compl_sub (γ_bdry (s, u))
        (fun hmem => hu_ne ((hFront_iff s u hu_wide).mpr hmem)) with h_in | h_out
    · exact Or.inr h_in
    · exact Or.inl h_out
  have hP_neg_nonempty : ((γ_bdry '' S_neg) ∩ Ω_DBᶜ).Nonempty := by
    refine ⟨γ_bdry (0, -1 / 128), ⟨(0, -1 / 128), ⟨trivial, by norm_num⟩, rfl⟩, ?_⟩
    rw [hγ_neg_wit]
    exact hWit_out
  have hP_neg_sub : γ_bdry '' S_neg ⊆ Ω_DBᶜ :=
    hP_neg_pre.subset_left_of_subset_union
      hΩ_closed.isOpen_compl isOpen_interior hDisj_int_compl.symm hP_neg_union hP_neg_nonempty

  have hSide_iff :
      ∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8),
        0 ≤ t ↔ γ_bdry (θ, t) ∈ Ω_DB := by
    intro θ t ht
    constructor
    · intro ht_nonneg
      rcases eq_or_lt_of_le ht_nonneg with rfl | ht_pos
      · have h_fr : γ_bdry (θ, 0) ∈ frontier Ω_DB := (hFront_iff θ 0 ht).mp rfl
        rw [hΩ_closed.frontier_eq] at h_fr
        exact h_fr.1
      · exact interior_subset (hP_pos_sub ⟨(θ, t), ⟨trivial, ht_pos, ht.2⟩, rfl⟩)
    · intro hmem
      by_contra h_not_le
      have ht_neg : t < 0 := lt_of_not_ge h_not_le
      have h_out : γ_bdry (θ, t) ∈ Ω_DBᶜ :=
        hP_neg_sub ⟨(θ, t), ⟨trivial, ht.1, ht_neg⟩, rfl⟩
      exact h_out hmem

  refine ⟨Ω_DB, γ_bdry, ?_, hW₁_sub, hW₂_sub, hComp, hInt, hγ_3D⟩
  refine ⟨hU_DB_open, hΩ_sub_U,
    hRR_sm, hRR_per, fun φ => (hRR_bds φ).1,
    hRL_sm, hRL_per, fun φ => (hRL_bds φ).1,
    hRb_sm, hRb_per, hRb_pos,
    hRR_sup, hRR_cap, hRL_sup, hRL_cap, hRb_flat, hRb_ell,
    rfl, hγ_sm, hγ_per, hγ_inj, ?_⟩
  intro θ t ht
  exact ⟨(hγ_U_det θ t ht).1, (hγ_U_det θ t ht).2, hSide_iff θ t ht, hFront_iff θ t ht⟩


theorem rbg_thickened_ribbon_and_bulbs : ∀ (K₁ : Knot) (m₁ : ℤ) (K₂ : Knot) (m₂ : ℤ) (K_sum : Knot) (m_sum : ℤ)
      (avoid : Set R3) (τ₁ τ₂ τ_sum : ℝ × (ℝ × ℝ) → R3)
      (ε : ℝ) (β_box : ℝ × (ℝ × ℝ) → R3)
      (δ₁ δ₂ θ_b θ_c θ_d : ℝ) (σ₁ σ₂ : ℝ → ℝ) (γ₁ γ₂ : ℝ → ℝ × ℝ),
      IsRBGBandSumWitness K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
        ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ →
      ∃ (U_DB Ω_DB W₁ W₂ : Set (ℝ × ℝ))
        (R_R R_L R_bulb : ℝ → ℝ)
        (γ_bdry : ℝ × ℝ → ℝ × ℝ)
        (φ₁ φ₂ : ℝ × ℝ → ℝ × ℝ)
        (Sigma_3D : (ℝ × ℝ) × ℝ → R3),
        IsPlanarDogBoneSpec U_DB Ω_DB R_R R_L R_bulb γ_bdry ∧
        IsOpen W₁ ∧ IsOpen W₂ ∧ Disjoint W₁ W₂ ∧
        W₁ ⊆ Ω_DB ∧ W₂ ⊆ Ω_DB ∧
        IsCompact (closure W₁ ∪ closure W₂) ∧
        closure W₁ ∪ closure W₂ ⊆ interior Ω_DB ∧
        ContDiffOn ℝ (⊤ : ℕ∞) φ₁ W₁ ∧
        Set.BijOn φ₁ W₁ (openDisk2 (7 / 4)) ∧
        (∀ p ∈ W₁, DifferentiableAt ℝ φ₁ p ∧ Function.Bijective (fderiv ℝ φ₁ p)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) φ₂ W₂ ∧
        Set.BijOn φ₂ W₂ (openDisk2 (7 / 4)) ∧
        (∀ p ∈ W₂, DifferentiableAt ℝ φ₂ p ∧ Function.Bijective (fderiv ℝ φ₂ p)) ∧
        (let K₁_u := {p ∈ W₁ | p ∈ φ₁ ⁻¹' rbgClosedDisk2 1}
         let K₂_u := {p ∈ W₂ | p ∈ φ₂ ⁻¹' rbgClosedDisk2 1}
         IsClosed K₁_u ∧ IsClosed K₂_u ∧
         ContDiffOn ℝ (⊤ : ℕ∞) Sigma_3D
           (Set.prod (U_DB \ (K₁_u ∪ K₂_u)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) ∧
         Set.InjOn Sigma_3D
           (Set.prod (U_DB \ (K₁_u ∪ K₂_u)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) ∧
         (∀ q ∈ Set.prod (U_DB \ (K₁_u ∪ K₂_u)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)),
           DifferentiableAt ℝ Sigma_3D q ∧
           Function.Bijective (fderiv ℝ Sigma_3D q) ∧
           Sigma_3D q ∈ rbgBandCore3 τ₁ τ₂ β_box) ∧
         (∀ p ∈ W₁, ∀ r₁ ∈ Set.Ioo (1 : ℝ) (7 / 4), ∀ α : ℝ,
           φ₁ p = (r₁ * Real.cos α, r₁ * Real.sin α) →
           ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
             Sigma_3D (p, z_n) = τ₁ (α, (-3 / 16 + (1 / 8) * (r₁ - 6 / 5), (1 / 2) * z_n))) ∧
         (∀ p ∈ W₂, ∀ r₂ ∈ Set.Ioo (1 : ℝ) (7 / 4), ∀ β : ℝ,
           φ₂ p = (r₂ * Real.cos β, r₂ * Real.sin β) →
           ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
             Sigma_3D (p, z_n) =
               τ₂ (ε * β, (1 / 4 + (1 / 8) * (-3 / 16 + (1 / 8) * (r₂ - 6 / 5)), (1 / 16) * ε * z_n))) ∧
         (∀ θ : ℝ, ∀ t ∈ Set.Ioo (-1 / 64 : ℝ) (1 / 8), ∀ z_n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
           γ_bdry (θ, t) ∉ K₁_u ∪ K₂_u ∧
           Sigma_3D (γ_bdry (θ, t), z_n) = τ_sum (θ, (-t, z_n)))) :=
by
  intro K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ hW
  have hW' : IsRBGBandSumWitness K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
      ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ := hW
  rcases hW with ⟨_, _, _, _, hδ₁_lo, hδ₁_hi, hδ₂_lo, hδ₂_hi, _⟩

  obtain ⟨R_bulb, ρ_lobe, hBase, hChartFam⟩ := rbg_flat_top_bulb_charts_and_profile
  obtain ⟨G₁, φ₁, hC₁⟩ := hChartFam δ₁ ⟨hδ₁_lo, hδ₁_hi⟩
  obtain ⟨G₂_raw, φ₂_raw, hC₂⟩ := hChartFam δ₂ ⟨hδ₂_lo, hδ₂_hi⟩

  set G₂ : ℝ × ℝ → ℝ × ℝ := fun z => -G₂_raw z
  set φ₂ : ℝ × ℝ → ℝ × ℝ := fun p => φ₂_raw (-p)
  set W₁ : Set (ℝ × ℝ) := G₁ '' openDisk2 (7 / 4)
  set W₂ : Set (ℝ × ℝ) := G₂ '' openDisk2 (7 / 4)

  obtain ⟨R_R, R_L, hWaists⟩ :=
    rbg_extended_waist_profiles K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
      ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ hW'

  obtain ⟨U_DB, Sigma_3D, hRib3D⟩ :=
    rbg_three_chart_thickened_ribbon K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
      ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ R_bulb ρ_lobe G₁ φ₁ G₂_raw φ₂_raw
      hW' hBase hC₁ hC₂

  obtain ⟨Ω_DB, γ_bdry, hDogSpec, hW₁_sub, hW₂_sub, hComp, hInt, hBdry3D⟩ :=
    rbg_dogbone_boundary_collar_and_frontier K₁ m₁ K₂ m₂ K_sum m_sum avoid τ₁ τ₂ τ_sum
      ε β_box δ₁ δ₂ θ_b θ_c θ_d σ₁ σ₂ γ₁ γ₂ R_R R_L R_bulb ρ_lobe
      G₁ φ₁ G₂_raw φ₂_raw U_DB Sigma_3D
      hW' hBase hC₁ hC₂ hWaists hRib3D

  rcases hBase with ⟨_, _, _, _, _, _, _, _, hρ_lo, _, _⟩
  rcases hC₁ with ⟨_, hφ₁_sm, hφ₁G₁, hG₁φ₁, _, hφ₁_fderiv, _⟩
  rcases hC₂ with ⟨_, hφ₂_raw_sm, hφ₂G₂_raw, hG₂φ₂_raw, _, hφ₂_raw_fderiv, _⟩
  rcases hRib3D with ⟨_, _, hW₁_open, hW₂_open, hW_disj, hK₁u_closed, hK₂u_closed,
    hSigma_sm, hSigma_inj, hSigma_reg, hSigma_bot, _, hSigma_top⟩

  have hφ₂G₂ : ∀ z : ℝ × ℝ, φ₂ (G₂ z) = z := by
    intro z
    change φ₂_raw (-(-G₂_raw z)) = z
    rw [neg_neg]
    exact hφ₂G₂_raw z
  have hG₂φ₂ : ∀ p : ℝ × ℝ, G₂ (φ₂ p) = p := by
    intro p
    change -G₂_raw (φ₂_raw (-p)) = p
    rw [hG₂φ₂_raw (-p), neg_neg]

  have hφ₁_bij : Set.BijOn φ₁ W₁ (openDisk2 (7 / 4)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hφ₁G₁ z]
      exact hz
    · intro p₁ _ p₂ _ hEq
      calc p₁ = G₁ (φ₁ p₁) := (hG₁φ₁ p₁).symm
        _ = G₁ (φ₁ p₂) := by rw [hEq]
        _ = p₂ := hG₁φ₁ p₂
    · intro z hz
      exact ⟨G₁ z, ⟨z, hz, rfl⟩, hφ₁G₁ z⟩

  have hφ₂_bij : Set.BijOn φ₂ W₂ (openDisk2 (7 / 4)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hφ₂G₂ z]
      exact hz
    · intro p₁ _ p₂ _ hEq
      calc p₁ = G₂ (φ₂ p₁) := (hG₂φ₂ p₁).symm
        _ = G₂ (φ₂ p₂) := by rw [hEq]
        _ = p₂ := hG₂φ₂ p₂
    · intro z hz
      exact ⟨G₂ z, ⟨z, hz, rfl⟩, hφ₂G₂ z⟩

  have hφ₁_diff_bij : ∀ p ∈ W₁, DifferentiableAt ℝ φ₁ p ∧ Function.Bijective (fderiv ℝ φ₁ p) := by
    intro p _
    exact ⟨hφ₁_sm.contDiffAt.differentiableAt (by simp), (hφ₁_fderiv p).2⟩

  have hφ₂_sm : ContDiff ℝ (⊤ : ℕ∞) φ₂ := hφ₂_raw_sm.comp contDiff_neg

  have hφ₂_diff_bij : ∀ p ∈ W₂, DifferentiableAt ℝ φ₂ p ∧ Function.Bijective (fderiv ℝ φ₂ p) := by
    intro p _
    have hd_raw : DifferentiableAt ℝ φ₂_raw (-p) :=
      hφ₂_raw_sm.contDiffAt.differentiableAt (by simp)
    have hfd_neg : HasFDerivAt (fun q : ℝ × ℝ => -q) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
      (hasFDerivAt_id p).neg
    have hfd_comp :
        HasFDerivAt φ₂ ((fderiv ℝ φ₂_raw (-p)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
      hd_raw.hasFDerivAt.comp p hfd_neg
    refine ⟨hfd_comp.differentiableAt, ?_⟩
    rw [hfd_comp.fderiv]
    have hbij_neg : Function.Bijective (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
      Function.Involutive.bijective (fun v : ℝ × ℝ => by simp)
    exact (hφ₂_raw_fderiv (-p)).2.comp hbij_neg

  refine ⟨U_DB, Ω_DB, W₁, W₂, R_R, R_L, R_bulb, γ_bdry, φ₁, φ₂, Sigma_3D,
    hDogSpec, hW₁_open, hW₂_open, hW_disj, hW₁_sub, hW₂_sub, hComp, hInt,
    hφ₁_sm.contDiffOn, hφ₁_bij, hφ₁_diff_bij,
    hφ₂_sm.contDiffOn, hφ₂_bij, hφ₂_diff_bij,
    hK₁u_closed, hK₂u_closed, hSigma_sm, hSigma_inj,
    fun q hq => ⟨(hSigma_reg q hq).1, (hSigma_reg q hq).2.1, (hSigma_reg q hq).2.2.2⟩,
    ?_, ?_, hBdry3D⟩
  · intro p _ r₁ hr₁ α hφ₁_eq z_n hzn
    have hp_eq : p = G₁ (r₁ * Real.cos α, r₁ * Real.sin α) := by
      calc p = G₁ (φ₁ p) := (hG₁φ₁ p).symm
        _ = G₁ (r₁ * Real.cos α, r₁ * Real.sin α) := by rw [hφ₁_eq]
    have hr₁_wide : r₁ ∈ Set.Ioo (1 : ℝ) (101 / 50) :=
      ⟨hr₁.1, by linarith [hr₁.2]⟩
    rw [hp_eq, hSigma_bot r₁ hr₁_wide α z_n hzn, hρ_lo r₁ (le_of_lt hr₁.2)]
  · intro p _ r₂ hr₂ β hφ₂_eq z_n hzn
    have hp_eq : p = G₂ (r₂ * Real.cos β, r₂ * Real.sin β) := by
      calc p = G₂ (φ₂ p) := (hG₂φ₂ p).symm
        _ = G₂ (r₂ * Real.cos β, r₂ * Real.sin β) := by rw [hφ₂_eq]
    have hr₂_wide : r₂ ∈ Set.Ioo (1 : ℝ) (101 / 50) :=
      ⟨hr₂.1, by linarith [hr₂.2]⟩
    rw [hp_eq, hSigma_top r₂ hr₂_wide β z_n hzn, hρ_lo r₂ (le_of_lt hr₂.2)]

