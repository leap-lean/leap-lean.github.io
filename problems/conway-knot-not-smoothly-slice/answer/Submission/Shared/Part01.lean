import ChallengeDeps
import Mathlib
import Submission.Defs.Shared.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem knot_solid_torus_tubular_nhd (K : Knot) :
    ∃ r₀ : ℝ, ∃ Φ : OpenPartialHomeomorph R3 R3,
      0 < r₀ ∧
      r₀ ≤ 1 / 4 ∧
      Φ.source = solidTorus r₀ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Φ Φ.source ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Φ.symm Φ.target ∧
      ∀ θ : ℝ, Φ (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) = K.curve θ :=
by
  have h_mk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x :=
    fun x y z => by simp [BraidClosure.mkR3]
  have h_mk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y :=
    fun x y z => by simp [BraidClosure.mkR3]
  have h_mk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z :=
    fun x y z => by simp [BraidClosure.mkR3]
  have h_mk_basis : ∀ x y z : ℝ,
      BraidClosure.mkR3 x y z =
        x • BraidClosure.mkR3 1 0 0 +
        y • BraidClosure.mkR3 0 1 0 +
        z • BraidClosure.mkR3 0 0 1 := by
    intro x y z
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have h_norm_sq : ∀ u : R3, ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    intro u
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs, add_assoc]
  have h_inner_eq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm, add_assoc]
  have h_per_int : ∀ {α : Type} (g : ℝ → α),
      (∀ x : ℝ, g (x + 2 * Real.pi) = g x) →
      ∀ k : ℤ, ∀ x : ℝ, g (x + (k : ℝ) * (2 * Real.pi)) = g x := by
    intro α g hg k x
    have h_nat : ∀ n : ℕ, ∀ y : ℝ, g (y + (n : ℝ) * (2 * Real.pi)) = g y := by
      intro n
      induction n with
      | zero => intro y; simp
      | succ n ih =>
        intro y
        have h_eq : y + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            (y + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [h_eq, hg, ih]
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using h_nat n x
    · rw [Int.cast_neg, Int.cast_natCast]
      have h_eq : (x + -(n : ℝ) * (2 * Real.pi)) + (n : ℝ) * (2 * Real.pi) = x := by ring
      calc g (x + -(n : ℝ) * (2 * Real.pi))
          = g ((x + -(n : ℝ) * (2 * Real.pi)) + (n : ℝ) * (2 * Real.pi)) := (h_nat n _).symm
        _ = g x := congrArg g h_eq
  
  have h_s1 : ∃ n₁ n₂ : ℝ → R3,
      ContDiff ℝ (⊤ : ℕ∞) n₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) n₂ ∧
      (∀ θ : ℝ, n₁ (θ + 2 * Real.pi) = n₁ θ) ∧
      (∀ θ : ℝ, n₂ (θ + 2 * Real.pi) = n₂ θ) ∧
      (∀ θ : ℝ,
        ‖n₁ θ‖ = 1 ∧
        ‖n₂ θ‖ = 1 ∧
        inner ℝ (deriv K.curve θ) (n₁ θ) = 0 ∧
        inner ℝ (deriv K.curve θ) (n₂ θ) = 0 ∧
        inner ℝ (n₁ θ) (n₂ θ) = 0) := by
    let V : ℝ → R3 := deriv K.curve
    have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V :=
      contDiff_infty.mpr fun n =>
        (contDiff_succ_iff_deriv.mp (contDiff_infty.mp K.smooth (n + 1))).2.2
    have hV_per : ∀ θ : ℝ, V (θ + 2 * Real.pi) = V θ := by
      intro θ
      have hd1 : HasDerivAt K.curve (V (θ + 2 * Real.pi)) (θ + 2 * Real.pi) :=
        (K.smooth.differentiable (by simp) (θ + 2 * Real.pi)).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => t + 2 * Real.pi) 1 θ :=
        (hasDerivAt_id θ).add_const (2 * Real.pi)
      have hd_comp : HasDerivAt (fun t : ℝ => K.curve (t + 2 * Real.pi))
          ((1 : ℝ) • V (θ + 2 * Real.pi)) θ := hd1.scomp θ hd2
      rw [one_smul] at hd_comp
      have h_fun : (fun t : ℝ => K.curve (t + 2 * Real.pi)) = K.curve := funext K.periodic
      rw [h_fun] at hd_comp
      exact hd_comp.deriv.symm
    have hV_pos : ∀ θ : ℝ, 0 < ‖V θ‖ := fun θ => norm_pos_iff.mpr (K.immersion θ)
    have hV_norm_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ‖V θ‖) := by
      have h_sq_sm : ContDiff ℝ (⊤ : ℕ∞)
          (fun θ : ℝ => (V θ 0) ^ 2 + (V θ 1) ^ 2 + (V θ 2) ^ 2) :=
        ((((EuclideanSpace.proj 0).contDiff.comp hV_smooth).pow 2).add
          (((EuclideanSpace.proj 1).contDiff.comp hV_smooth).pow 2)).add
          (((EuclideanSpace.proj 2).contDiff.comp hV_smooth).pow 2)
      have h_eq : (fun θ : ℝ => ‖V θ‖) =
          fun θ : ℝ => Real.sqrt ((V θ 0) ^ 2 + (V θ 1) ^ 2 + (V θ 2) ^ 2) := by
        ext θ
        rw [← h_norm_sq (V θ), Real.sqrt_sq (norm_nonneg _)]
      rw [h_eq, contDiff_iff_contDiffAt]
      intro θ
      exact ContDiffAt.sqrt h_sq_sm.contDiffAt (by
        rw [← h_norm_sq (V θ)]
        exact ne_of_gt (sq_pos_of_pos (hV_pos θ)))
    let T : ℝ → R3 := fun θ => (‖V θ‖)⁻¹ • V θ
    have hT_smooth : ContDiff ℝ (⊤ : ℕ∞) T :=
      (hV_norm_smooth.inv fun θ => ne_of_gt (hV_pos θ)).smul hV_smooth
    have hT_per : ∀ θ : ℝ, T (θ + 2 * Real.pi) = T θ := by
      intro θ; simp only [T, hV_per θ]
    have hT_norm : ∀ θ : ℝ, ‖T θ‖ = 1 := by
      intro θ
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hV_pos θ)),
        inv_mul_cancel₀ (ne_of_gt (hV_pos θ))]
    have hV_eq_T : ∀ θ : ℝ, V θ = ‖V θ‖ • T θ := by
      intro θ
      simp only [T, smul_smul, mul_inv_cancel₀ (ne_of_gt (hV_pos θ)), one_smul]
    let f : ℝ → ℝ × ℝ := fun θ => (T θ 0, T θ 1)
    have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
      ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp hT_smooth).prodMk
        ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.comp hT_smooth)
    have hdf_cont : Continuous (deriv f) :=
      (contDiff_infty.mpr fun n =>
        (contDiff_succ_iff_deriv.mp (contDiff_infty.mp hf_smooth (n + 1))).2.2).continuous
    let I : Set ℝ := Set.Icc 0 (2 * Real.pi)
    have hI_nonempty : I.Nonempty := ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩
    obtain ⟨θ_max, -, hθ_max⟩ :=
      isCompact_Icc.exists_isMaxOn hI_nonempty (continuous_norm.comp hdf_cont).continuousOn
    let L : ℝ := max 1 ‖deriv f θ_max‖
    have hL_ge1 : 1 ≤ L := le_max_left 1 _
    have hL_pos : 0 < L := by linarith
    have hf_lip : ∀ θ ∈ I, ∀ θ' ∈ I, ‖f θ - f θ'‖ ≤ L * |θ - θ'| := by
      intro θ hθ θ' hθ'
      have h1 := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x _ => hf_smooth.differentiable (by simp) x)
        (fun x hx => le_trans (hθ_max hx) (le_max_right 1 _))
        (convex_Icc 0 (2 * Real.pi)) hθ' hθ
      simpa [Real.norm_eq_abs] using h1
    let M : ℕ := Nat.ceil (8 * Real.pi * L) + 4
    have hM_ge4 : 4 ≤ M := Nat.le_add_left 4 _
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let K_sub : ℕ := Nat.ceil (4 * Real.pi * L * (M : ℝ)) + 1
    have hK_ge1 : 1 ≤ K_sub := Nat.le_add_left 1 _
    have hK_pos : (0 : ℝ) < (K_sub : ℝ) := by exact_mod_cast (by omega : 0 < K_sub)
    have h_card_lt : 2 * K_sub < (M + 1) * (M + 1) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have h_ceil1 : 8 * Real.pi * L ≤ (Nat.ceil (8 * Real.pi * L) : ℝ) := Nat.le_ceil _
      have hM_cast : (M : ℝ) = (Nat.ceil (8 * Real.pi * L) : ℝ) + 4 := by
        dsimp [M]; push_cast; rfl
      have hM_real4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
      have h_ceil2 : (Nat.ceil (4 * Real.pi * L * (M : ℝ)) : ℝ) <
          4 * Real.pi * L * (M : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hK_cast : (K_sub : ℝ) = (Nat.ceil (4 * Real.pi * L * (M : ℝ)) : ℝ) + 1 := by
        dsimp [K_sub]; push_cast; rfl
      have h_real : (2 : ℝ) * (K_sub : ℝ) < ((M : ℝ) + 1) * ((M : ℝ) + 1) := by
        nlinarith
      exact_mod_cast h_real
    let p : Fin (M + 1) × Fin (M + 1) → ℝ × ℝ := fun g =>
      (-1 / 2 + (g.1.val : ℝ) / (M : ℝ), -1 / 2 + (g.2.val : ℝ) / (M : ℝ))
    have hp_sep : ∀ g₁ g₂ : Fin (M + 1) × Fin (M + 1), g₁ ≠ g₂ →
        1 / (M : ℝ) ≤ ‖p g₁ - p g₂‖ := by
      intro g₁ g₂ hne
      rw [Prod.norm_def]
      have h_or : g₁.1.val ≠ g₂.1.val ∨ g₁.2.val ≠ g₂.2.val := by
        by_contra! h_eq
        apply hne
        exact Prod.ext (Fin.ext h_eq.1) (Fin.ext h_eq.2)
      rcases h_or with h1 | h2
      · apply le_trans _ (le_max_left _ _)
        have h_diff : (1 : ℝ) ≤ |(g₁.1.val : ℝ) - (g₂.1.val : ℝ)| := by
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · have hle : g₁.1.val + 1 ≤ g₂.1.val := hlt
            have hle' : (g₁.1.val : ℝ) + 1 ≤ (g₂.1.val : ℝ) := by exact_mod_cast hle
            rw [abs_of_neg (by linarith)]
            linarith
          · have hle : g₂.1.val + 1 ≤ g₁.1.val := hgt
            have hle' : (g₂.1.val : ℝ) + 1 ≤ (g₁.1.val : ℝ) := by exact_mod_cast hle
            rw [abs_of_pos (by linarith)]
            linarith
        have h_sub : |(p g₁ - p g₂).1| = |(g₁.1.val : ℝ) - (g₂.1.val : ℝ)| / (M : ℝ) := by
          simp only [p, Prod.fst_sub]
          rw [show (-1 / 2 + (g₁.1.val : ℝ) / (M : ℝ)) - (-1 / 2 + (g₂.1.val : ℝ) / (M : ℝ)) =
            ((g₁.1.val : ℝ) - (g₂.1.val : ℝ)) / (M : ℝ) by ring,
            abs_div, abs_of_pos hM_pos]
        rw [Real.norm_eq_abs, h_sub]
        exact div_le_div_of_nonneg_right h_diff hM_pos.le
      · apply le_trans _ (le_max_right _ _)
        have h_diff : (1 : ℝ) ≤ |(g₁.2.val : ℝ) - (g₂.2.val : ℝ)| := by
          rcases lt_or_gt_of_ne h2 with hlt | hgt
          · have hle : g₁.2.val + 1 ≤ g₂.2.val := hlt
            have hle' : (g₁.2.val : ℝ) + 1 ≤ (g₂.2.val : ℝ) := by exact_mod_cast hle
            rw [abs_of_neg (by linarith)]
            linarith
          · have hle : g₂.2.val + 1 ≤ g₁.2.val := hgt
            have hle' : (g₂.2.val : ℝ) + 1 ≤ (g₁.2.val : ℝ) := by exact_mod_cast hle
            rw [abs_of_pos (by linarith)]
            linarith
        have h_sub : |(p g₁ - p g₂).2| = |(g₁.2.val : ℝ) - (g₂.2.val : ℝ)| / (M : ℝ) := by
          simp only [p, Prod.snd_sub]
          rw [show (-1 / 2 + (g₁.2.val : ℝ) / (M : ℝ)) - (-1 / 2 + (g₂.2.val : ℝ) / (M : ℝ)) =
            ((g₁.2.val : ℝ) - (g₂.2.val : ℝ)) / (M : ℝ) by ring,
            abs_div, abs_of_pos hM_pos]
        rw [Real.norm_eq_abs, h_sub]
        exact div_le_div_of_nonneg_right h_diff hM_pos.le
    let t_samp : Fin K_sub → ℝ := fun k => 2 * Real.pi * (k.val : ℝ) / (K_sub : ℝ)
    let c : Bool × Fin K_sub → ℝ × ℝ := fun bk =>
      if bk.1 then f (t_samp bk.2) else -f (t_samp bk.2)
    have h_cover : ∀ θ ∈ I, ∃ k₀ : Fin K_sub, ‖f θ - f (t_samp k₀)‖ < 1 / (2 * (M : ℝ)) := by
      intro θ hθ
      have hpi : 0 < Real.pi := Real.pi_pos
      let x : ℝ := (K_sub : ℝ) * θ / (2 * Real.pi)
      have hx_nonneg : 0 ≤ x := div_nonneg (mul_nonneg hK_pos.le hθ.1) (by positivity)
      have hx_le : x ≤ (K_sub : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hθ.2]
      let k_nat : ℕ := min (Nat.floor x) (K_sub - 1)
      have hk_lt : k_nat < K_sub := by
        have : k_nat ≤ K_sub - 1 := Nat.min_le_right _ _
        omega
      let k₀ : Fin K_sub := ⟨k_nat, hk_lt⟩
      refine ⟨k₀, ?_⟩
      have ht_mem : t_samp k₀ ∈ I := by
        refine ⟨by positivity, ?_⟩
        dsimp [t_samp]
        rw [div_le_iff₀ hK_pos]
        have hk_le' : (k_nat : ℝ) ≤ (K_sub : ℝ) := by exact_mod_cast hk_lt.le
        nlinarith
      have hx_dist : |x - (k_nat : ℝ)| ≤ 1 := by
        by_cases hfl : Nat.floor x ≤ K_sub - 1
        · have hk_eq : k_nat = Nat.floor x := Nat.min_eq_left hfl
          rw [hk_eq]
          have h1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx_nonneg
          have h2 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
          rw [abs_le]; constructor <;> linarith
        · have hfl' : K_sub - 1 < Nat.floor x := lt_of_not_ge hfl
          have hk_eq : k_nat = K_sub - 1 := Nat.min_eq_right hfl'.le
          have h_ge : K_sub ≤ Nat.floor x := by omega
          have h_ge' : (K_sub : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast h_ge
          have h_fl_le : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx_nonneg
          have hx_eq : x = (K_sub : ℝ) := le_antisymm hx_le (le_trans h_ge' h_fl_le)
          have hk_cast : (k_nat : ℝ) = (K_sub : ℝ) - 1 := by
            rw [hk_eq, Nat.cast_sub hK_ge1]; simp
          rw [hx_eq, hk_cast, show (K_sub : ℝ) - ((K_sub : ℝ) - 1) = 1 by ring, abs_one]
      have hθ_dist : |θ - t_samp k₀| ≤ 2 * Real.pi / (K_sub : ℝ) := by
        have h_id : θ - t_samp k₀ = (2 * Real.pi / (K_sub : ℝ)) * (x - (k_nat : ℝ)) := by
          dsimp [t_samp, x, k₀]
          field_simp
        rw [h_id, abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) hx_dist
      have h_lip_bound : ‖f θ - f (t_samp k₀)‖ ≤ L * (2 * Real.pi / (K_sub : ℝ)) :=
        le_trans (hf_lip θ hθ (t_samp k₀) ht_mem)
          (mul_le_mul_of_nonneg_left hθ_dist hL_pos.le)
      have hK_gt : 4 * Real.pi * L * (M : ℝ) < (K_sub : ℝ) := by
        have : 4 * Real.pi * L * (M : ℝ) ≤ (Nat.ceil (4 * Real.pi * L * (M : ℝ)) : ℝ) :=
          Nat.le_ceil _
        have hK_cast : (K_sub : ℝ) = (Nat.ceil (4 * Real.pi * L * (M : ℝ)) : ℝ) + 1 := by
          dsimp [K_sub]; push_cast; rfl
        linarith
      have h_strict : L * (2 * Real.pi / (K_sub : ℝ)) < 1 / (2 * (M : ℝ)) := by
        rw [show L * (2 * Real.pi / (K_sub : ℝ)) = (2 * Real.pi * L) / (K_sub : ℝ) by ring]
        rw [div_lt_div_iff₀ hK_pos (by positivity)]
        nlinarith
      exact lt_of_le_of_lt h_lip_bound h_strict
    have h_exists_safe : ∃ g₀ : Fin (M + 1) × Fin (M + 1),
        ∀ θ ∈ I, p g₀ ≠ f θ ∧ p g₀ ≠ -f θ := by
      by_contra! h_bad
      have h_near : ∀ g : Fin (M + 1) × Fin (M + 1),
          ∃ bk : Bool × Fin K_sub, ‖p g - c bk‖ < 1 / (2 * (M : ℝ)) := by
        intro g
        obtain ⟨θ, hθ_I, h_hit⟩ := h_bad g
        obtain ⟨k₀, hk₀⟩ := h_cover θ hθ_I
        by_cases h_pos : p g = f θ
        · refine ⟨(true, k₀), ?_⟩
          simpa [c, h_pos] using hk₀
        · have h_neg : p g = -f θ := h_hit h_pos
          refine ⟨(false, k₀), ?_⟩
          change ‖p g - -f (t_samp k₀)‖ < 1 / (2 * (M : ℝ))
          rw [h_neg, show -f θ - -f (t_samp k₀) = -(f θ - f (t_samp k₀)) by abel, norm_neg]
          exact hk₀
      let φ : Fin (M + 1) × Fin (M + 1) → Bool × Fin K_sub :=
        fun g => Classical.choose (h_near g)
      have hφ_spec : ∀ g, ‖p g - c (φ g)‖ < 1 / (2 * (M : ℝ)) :=
        fun g => Classical.choose_spec (h_near g)
      have h_fcard : Fintype.card (Bool × Fin K_sub) <
          Fintype.card (Fin (M + 1) × Fin (M + 1)) := by
        simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using h_card_lt
      obtain ⟨g₁, g₂, hne, hφ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ h_fcard
      have h1 := hp_sep g₁ g₂ hne
      have h2 := hφ_spec g₁
      have h3 := hφ_spec g₂
      rw [hφ_eq] at h2
      have h_tri : ‖p g₁ - p g₂‖ ≤ ‖p g₁ - c (φ g₂)‖ + ‖p g₂ - c (φ g₂)‖ := by
        calc ‖p g₁ - p g₂‖
            = ‖(p g₁ - c (φ g₂)) - (p g₂ - c (φ g₂))‖ := by abel_nf
          _ ≤ ‖p g₁ - c (φ g₂)‖ + ‖p g₂ - c (φ g₂)‖ := norm_sub_le _ _
      have h_half : 1 / (2 * (M : ℝ)) + 1 / (2 * (M : ℝ)) = 1 / (M : ℝ) := by ring
      linarith
    obtain ⟨g₀, hg₀_safe⟩ := h_exists_safe
    let a : ℝ := (p g₀).1
    let b : ℝ := (p g₀).2
    have ha_abs : |a| ≤ 1 / 2 := by
      dsimp [a, p]
      have hi : (g₀.1.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp g₀.1.isLt
      have h0 : (0 : ℝ) ≤ (g₀.1.val : ℝ) := Nat.cast_nonneg _
      have hq1 : 0 ≤ (g₀.1.val : ℝ) / (M : ℝ) := div_nonneg h0 hM_pos.le
      have hq2 : (g₀.1.val : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hi
      rw [abs_le]; constructor <;> linarith
    have hb_abs : |b| ≤ 1 / 2 := by
      dsimp [b, p]
      have hj : (g₀.2.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp g₀.2.isLt
      have h0 : (0 : ℝ) ≤ (g₀.2.val : ℝ) := Nat.cast_nonneg _
      have hq1 : 0 ≤ (g₀.2.val : ℝ) / (M : ℝ) := div_nonneg h0 hM_pos.le
      have hq2 : (g₀.2.val : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hj
      rw [abs_le]; constructor <;> linarith
    have hab_pos : 0 < 1 - a ^ 2 - b ^ 2 := by
      have ha2 : a ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ha_abs]
      have hb2 : b ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hb_abs]
      linarith
    let v₀ : R3 := BraidClosure.mkR3 a b (Real.sqrt (1 - a ^ 2 - b ^ 2))
    have hv₀_sq : ‖v₀‖ ^ 2 = 1 := by
      rw [h_norm_sq v₀, h_mk0, h_mk1, h_mk2, Real.sq_sqrt hab_pos.le]
      ring
    have hv₀_avoid : ∀ θ : ℝ, T θ ≠ v₀ ∧ T θ ≠ -v₀ := by
      intro θ
      have hpi2 : 0 < 2 * Real.pi := by positivity
      let m : ℤ := Int.floor (θ / (2 * Real.pi))
      let θ' : ℝ := θ - (m : ℝ) * (2 * Real.pi)
      have hθ'_I : θ' ∈ I := by
        refine ⟨?_, ?_⟩
        · have h1 := (le_div_iff₀ hpi2).mp (Int.floor_le (θ / (2 * Real.pi)))
          dsimp [θ', m]; linarith
        · have h2 := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
          dsimp [θ', m]; linarith
      have hT_eq : T θ = T θ' := by
        have : θ = θ' + (m : ℝ) * (2 * Real.pi) := by dsimp [θ']; ring
        rw [this, h_per_int T hT_per m θ']
      have h_safe := hg₀_safe θ' hθ'_I
      constructor
      · intro h_eq
        apply h_safe.1
        ext
        · change a = T θ' 0
          rw [← hT_eq, h_eq, h_mk0]
        · change b = T θ' 1
          rw [← hT_eq, h_eq, h_mk1]
      · intro h_eq
        apply h_safe.2
        ext
        · change a = -(T θ' 0)
          have h0 : T θ 0 = (-v₀) 0 := congrArg (fun u : R3 => u 0) h_eq
          simp only [PiLp.neg_apply, hT_eq] at h0
          dsimp [v₀] at h0
          rw [h_mk0] at h0
          linarith
        · change b = -(T θ' 1)
          have h1 : T θ 1 = (-v₀) 1 := congrArg (fun u : R3 => u 1) h_eq
          simp only [PiLp.neg_apply, hT_eq] at h1
          dsimp [v₀] at h1
          rw [h_mk1] at h1
          linarith
    have h_cross_smooth : ∀ g₁ g₂ : ℝ → R3,
        ContDiff ℝ (⊤ : ℕ∞) g₁ → ContDiff ℝ (⊤ : ℕ∞) g₂ →
        ContDiff ℝ (⊤ : ℕ∞) (fun θ => crossR3 (g₁ θ) (g₂ θ)) := by
      intro g₁ g₂ hg₁ hg₂
      have h_eq : (fun θ => crossR3 (g₁ θ) (g₂ θ)) = fun θ =>
          (g₁ θ 1 * g₂ θ 2 - g₁ θ 2 * g₂ θ 1) • BraidClosure.mkR3 1 0 0 +
          (g₁ θ 2 * g₂ θ 0 - g₁ θ 0 * g₂ θ 2) • BraidClosure.mkR3 0 1 0 +
          (g₁ θ 0 * g₂ θ 1 - g₁ θ 1 * g₂ θ 0) • BraidClosure.mkR3 0 0 1 := by
        ext θ i
        rw [crossR3, h_mk_basis]
      rw [h_eq]
      have p0₁ := (EuclideanSpace.proj 0).contDiff.comp hg₁
      have p1₁ := (EuclideanSpace.proj 1).contDiff.comp hg₁
      have p2₁ := (EuclideanSpace.proj 2).contDiff.comp hg₁
      have p0₂ := (EuclideanSpace.proj 0).contDiff.comp hg₂
      have p1₂ := (EuclideanSpace.proj 1).contDiff.comp hg₂
      have p2₂ := (EuclideanSpace.proj 2).contDiff.comp hg₂
      exact (((p1₁.mul p2₂).sub (p2₁.mul p1₂)).smul contDiff_const).add
        (((p2₁.mul p0₂).sub (p0₁.mul p2₂)).smul contDiff_const) |>.add
        (((p0₁.mul p1₂).sub (p1₁.mul p0₂)).smul contDiff_const)
    let w : ℝ → R3 := fun θ => crossR3 v₀ (T θ)
    have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w :=
      h_cross_smooth (fun _ => v₀) T contDiff_const hT_smooth
    have hw_per : ∀ θ : ℝ, w (θ + 2 * Real.pi) = w θ := fun θ => by simp only [w, hT_per θ]
    have hw_pos : ∀ θ : ℝ, 0 < ‖w θ‖ := by
      intro θ
      by_contra! hw_le
      have hw_zero : ‖w θ‖ = 0 := le_antisymm hw_le (norm_nonneg _)
      have hw_sq0 : ‖w θ‖ ^ 2 = 0 := by rw [hw_zero]; ring
      have hT_sq1 : ‖T θ‖ ^ 2 = 1 := by rw [hT_norm θ]; ring
      have h_lagrange : ‖w θ‖ ^ 2 + (inner ℝ v₀ (T θ)) ^ 2 = ‖v₀‖ ^ 2 * ‖T θ‖ ^ 2 := by
        rw [h_norm_sq (w θ), h_inner_eq, h_norm_sq v₀, h_norm_sq (T θ)]
        simp only [w, crossR3, h_mk0, h_mk1, h_mk2]
        ring
      have h_in_sq : (inner ℝ v₀ (T θ)) ^ 2 = 1 := by
        rw [hw_sq0, hv₀_sq, hT_sq1] at h_lagrange
        linarith
      rcases sq_eq_one_iff.mp h_in_sq with h_in1 | h_in_neg1
      · have h_sub_sq : ‖T θ - v₀‖ ^ 2 = 0 := by
          calc ‖T θ - v₀‖ ^ 2
              = (T θ 0 - v₀ 0) ^ 2 + (T θ 1 - v₀ 1) ^ 2 + (T θ 2 - v₀ 2) ^ 2 := by
                  rw [h_norm_sq]; simp
            _ = ‖T θ‖ ^ 2 + ‖v₀‖ ^ 2 - 2 * inner ℝ v₀ (T θ) := by
                  rw [h_norm_sq (T θ), h_norm_sq v₀, h_inner_eq]; ring
            _ = 0 := by rw [hT_sq1, hv₀_sq, h_in1]; ring
        have h_sub0 : T θ - v₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h_sub_sq)
        exact (hv₀_avoid θ).1 (sub_eq_zero.mp h_sub0)
      · have h_add_sq : ‖T θ + v₀‖ ^ 2 = 0 := by
          calc ‖T θ + v₀‖ ^ 2
              = (T θ 0 + v₀ 0) ^ 2 + (T θ 1 + v₀ 1) ^ 2 + (T θ 2 + v₀ 2) ^ 2 := by
                  rw [h_norm_sq]; simp
            _ = ‖T θ‖ ^ 2 + ‖v₀‖ ^ 2 + 2 * inner ℝ v₀ (T θ) := by
                  rw [h_norm_sq (T θ), h_norm_sq v₀, h_inner_eq]; ring
            _ = 0 := by rw [hT_sq1, hv₀_sq, h_in_neg1]; ring
        have h_add0 : T θ + v₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h_add_sq)
        exact (hv₀_avoid θ).2 (eq_neg_of_add_eq_zero_left h_add0)
    have hw_norm_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => ‖w θ‖) := by
      have h_sq_sm : ContDiff ℝ (⊤ : ℕ∞)
          (fun θ : ℝ => (w θ 0) ^ 2 + (w θ 1) ^ 2 + (w θ 2) ^ 2) :=
        ((((EuclideanSpace.proj 0).contDiff.comp hw_smooth).pow 2).add
          (((EuclideanSpace.proj 1).contDiff.comp hw_smooth).pow 2)).add
          (((EuclideanSpace.proj 2).contDiff.comp hw_smooth).pow 2)
      have h_eq : (fun θ : ℝ => ‖w θ‖) =
          fun θ : ℝ => Real.sqrt ((w θ 0) ^ 2 + (w θ 1) ^ 2 + (w θ 2) ^ 2) := by
        ext θ
        rw [← h_norm_sq (w θ), Real.sqrt_sq (norm_nonneg _)]
      rw [h_eq, contDiff_iff_contDiffAt]
      intro θ
      exact ContDiffAt.sqrt h_sq_sm.contDiffAt (by
        rw [← h_norm_sq (w θ)]
        exact ne_of_gt (sq_pos_of_pos (hw_pos θ)))
    let n₁ : ℝ → R3 := fun θ => (‖w θ‖)⁻¹ • w θ
    have hn₁_smooth : ContDiff ℝ (⊤ : ℕ∞) n₁ :=
      (hw_norm_smooth.inv fun θ => ne_of_gt (hw_pos θ)).smul hw_smooth
    have hn₁_per : ∀ θ : ℝ, n₁ (θ + 2 * Real.pi) = n₁ θ := fun θ => by simp only [n₁, hw_per θ]
    let n₂ : ℝ → R3 := fun θ => crossR3 (T θ) (n₁ θ)
    have hn₂_smooth : ContDiff ℝ (⊤ : ℕ∞) n₂ := h_cross_smooth T n₁ hT_smooth hn₁_smooth
    have hn₂_per : ∀ θ : ℝ, n₂ (θ + 2 * Real.pi) = n₂ θ := fun θ => by
      simp only [n₂, hT_per θ, hn₁_per θ]
    refine ⟨n₁, n₂, hn₁_smooth, hn₂_smooth, hn₁_per, hn₂_per, fun θ => ?_⟩
    have hn₁_norm : ‖n₁ θ‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw_pos θ)),
        inv_mul_cancel₀ (ne_of_gt (hw_pos θ))]
    have hTw : inner ℝ (T θ) (w θ) = 0 := by
      rw [h_inner_eq]
      simp only [w, crossR3, h_mk0, h_mk1, h_mk2]
      ring
    have hTn₁ : inner ℝ (T θ) (n₁ θ) = 0 := by
      dsimp [n₁]
      rw [inner_smul_right, hTw, mul_zero]
    have hVn₁ : inner ℝ (V θ) (n₁ θ) = 0 := by
      rw [hV_eq_T θ, inner_smul_left]
      simp [hTn₁]
    have hTn₂ : inner ℝ (T θ) (n₂ θ) = 0 := by
      rw [h_inner_eq]
      simp only [n₂, crossR3, h_mk0, h_mk1, h_mk2]
      ring
    have hVn₂ : inner ℝ (V θ) (n₂ θ) = 0 := by
      rw [hV_eq_T θ, inner_smul_left]
      simp [hTn₂]
    have hn₁n₂ : inner ℝ (n₁ θ) (n₂ θ) = 0 := by
      rw [h_inner_eq]
      simp only [n₂, crossR3, h_mk0, h_mk1, h_mk2]
      ring
    have hn₂_sq : ‖n₂ θ‖ ^ 2 = 1 := by
      have h_lag : ‖n₂ θ‖ ^ 2 + (inner ℝ (T θ) (n₁ θ)) ^ 2 = ‖T θ‖ ^ 2 * ‖n₁ θ‖ ^ 2 := by
        rw [h_norm_sq (n₂ θ), h_inner_eq, h_norm_sq (T θ), h_norm_sq (n₁ θ)]
        simp only [n₂, crossR3, h_mk0, h_mk1, h_mk2]
        ring
      rw [hTn₁, hT_norm θ, hn₁_norm] at h_lag
      linarith
    have hn₂_norm : ‖n₂ θ‖ = 1 := by
      rcases sq_eq_one_iff.mp hn₂_sq with h1 | h_neg1
      · exact h1
      · linarith [norm_nonneg (n₂ θ)]
    exact ⟨hn₁_norm, hn₂_norm, hVn₁, hVn₂, hn₁n₂⟩
  
  have h_s2 :
      ContDiffOn ℝ (⊤ : ℕ∞) torusRho {u : R3 | 0 < u 0 ^ 2 + u 1 ^ 2} ∧
      (∀ g : ℝ → R3, ContDiff ℝ (⊤ : ℕ∞) g →
        (∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) →
        ContDiffOn ℝ (⊤ : ℕ∞) (liftCircle g) {u : R3 | 0 < u 0 ^ 2 + u 1 ^ 2}) ∧
      (∀ g : ℝ → R3, (∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) →
        ∀ r θ z : ℝ, 0 < r →
          liftCircle g (BraidClosure.mkR3 (r * Real.cos θ) (r * Real.sin θ) z) = g θ) ∧
      (∀ u : R3, (torusRho u - 1) ^ 2 + u 2 ^ 2 = 0 ↔ u ∈ stdUnitCircle) := by
    let U_ne0 : Set R3 := {u : R3 | 0 < u 0 ^ 2 + u 1 ^ 2}
    have hs_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun u : R3 => u 0 ^ 2 + u 1 ^ 2) :=
      (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.pow 2).add
        ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.pow 2))
    have hU_open : IsOpen U_ne0 := isOpen_lt continuous_const hs_smooth.continuous
    have hRho_nonneg : ∀ u : R3, 0 ≤ torusRho u := fun u => Real.sqrt_nonneg _
    have hRho_sq : ∀ u : R3, (torusRho u) ^ 2 = u 0 ^ 2 + u 1 ^ 2 :=
      fun u => Real.sq_sqrt (by positivity)
    have hRho_prod : ∀ u : R3, (torusRho u + u 0) * (torusRho u - u 0) = u 1 ^ 2 := by
      intro u
      calc (torusRho u + u 0) * (torusRho u - u 0)
          = (torusRho u) ^ 2 - u 0 ^ 2 := by ring
        _ = u 1 ^ 2 := by rw [hRho_sq u]; ring
    have hRho_smooth : ContDiffOn ℝ (⊤ : ℕ∞) torusRho U_ne0 := by
      rw [hU_open.contDiffOn_iff]
      intro u hu
      exact ContDiffAt.sqrt hs_smooth.contDiffAt (ne_of_gt hu)
    have hLift_smooth : ∀ g : ℝ → R3, ContDiff ℝ (⊤ : ℕ∞) g →
        (∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) →
        ContDiffOn ℝ (⊤ : ℕ∞) (liftCircle g) U_ne0 := by
      intro g hg hper
      let α_pos : R3 → ℝ := fun v => 2 * Real.arctan (v 1 / (torusRho v + v 0))
      let α_neg : R3 → ℝ := fun v => Real.pi - 2 * Real.arctan (v 1 / (torusRho v - v 0))
      have hα_pos_at : ∀ u ∈ U_ne0, torusRho u + u 0 ≠ 0 →
          ContDiffAt ℝ (⊤ : ℕ∞) (fun v => g (α_pos v)) u := by
        intro u hu hden
        have hrho_at : ContDiffAt ℝ (⊤ : ℕ∞) torusRho u :=
          hU_open.contDiffOn_iff.mp hRho_smooth hu
        have hdiv : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : R3 => v 1 / (torusRho v + v 0)) u :=
          (EuclideanSpace.proj 1).contDiff.contDiffAt.div
            (hrho_at.add (EuclideanSpace.proj 0).contDiff.contDiffAt) hden
        have hatan : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun v : R3 => Real.arctan (v 1 / (torusRho v + v 0))) u :=
          Real.contDiff_arctan.contDiffAt.comp u hdiv
        exact hg.contDiffAt.comp u (contDiffAt_const.mul hatan)
      have hα_neg_at : ∀ u ∈ U_ne0, torusRho u - u 0 ≠ 0 →
          ContDiffAt ℝ (⊤ : ℕ∞) (fun v => g (α_neg v)) u := by
        intro u hu hden
        have hrho_at : ContDiffAt ℝ (⊤ : ℕ∞) torusRho u :=
          hU_open.contDiffOn_iff.mp hRho_smooth hu
        have hdiv : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : R3 => v 1 / (torusRho v - v 0)) u :=
          (EuclideanSpace.proj 1).contDiff.contDiffAt.div
            (hrho_at.sub (EuclideanSpace.proj 0).contDiff.contDiffAt) hden
        have hatan : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun v : R3 => Real.arctan (v 1 / (torusRho v - v 0))) u :=
          Real.contDiff_arctan.contDiffAt.comp u hdiv
        exact hg.contDiffAt.comp u (contDiffAt_const.sub (contDiffAt_const.mul hatan))
      rw [hU_open.contDiffOn_iff]
      intro u hu
      rcases lt_trichotomy (u 0) 0 with hu_neg | hu_zero | hu_pos
      · have hden : 0 < torusRho u - u 0 := by linarith [hRho_nonneg u]
        have hO_open : IsOpen {v : R3 | v 0 < 0} :=
          isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const
        refine (hα_neg_at u hu (ne_of_gt hden)).congr_of_eventuallyEq ?_
        filter_upwards [hO_open.mem_nhds hu_neg] with v hv
        simp [liftCircle, not_le.mpr hv, α_neg]
      · have hu1_ne : u 1 ≠ 0 := by
          intro h0
          change 0 < u 0 ^ 2 + u 1 ^ 2 at hu
          rw [hu_zero, h0] at hu
          norm_num at hu
        have hden_u : 0 < torusRho u + u 0 := by
          have h1 := hRho_prod u
          have h2 := hRho_nonneg u
          have h3 : 0 < u 1 ^ 2 := sq_pos_of_ne_zero hu1_ne
          nlinarith
        have hO_open : IsOpen {v : R3 | v 1 ≠ 0} :=
          isOpen_ne_fun (EuclideanSpace.proj 1).continuous continuous_const
        refine (hα_pos_at u hu (ne_of_gt hden_u)).congr_of_eventuallyEq ?_
        filter_upwards [hO_open.mem_nhds hu1_ne] with v hv
        change v 1 ≠ 0 at hv
        by_cases hv0 : 0 ≤ v 0
        · simp [liftCircle, hv0, α_pos]
        · simp only [liftCircle, hv0, ↓reduceIte]
          have hv1_sq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hv
          have hprod_v := hRho_prod v
          have hrho_v := hRho_nonneg v
          have hden_pos : 0 < torusRho v + v 0 := by nlinarith
          have hden_neg : 0 < torusRho v - v 0 := by nlinarith
          let t_p : ℝ := v 1 / (torusRho v + v 0)
          let t_m : ℝ := v 1 / (torusRho v - v 0)
          have htm_inv : t_m = t_p⁻¹ := by
            dsimp [t_m, t_p]
            rw [inv_div, div_eq_div_iff (ne_of_gt hden_neg) hv]
            linarith [hprod_v]
          change g (Real.pi - 2 * Real.arctan t_m) = g (2 * Real.arctan t_p)
          rcases lt_or_gt_of_ne hv with hv_lt | hv_gt
          · have htp_neg : t_p < 0 := div_neg_of_neg_of_pos hv_lt hden_pos
            rw [htm_inv, Real.arctan_inv_of_neg htp_neg]
            have h_ang : Real.pi - 2 * (-(Real.pi / 2) - Real.arctan t_p) =
                2 * Real.arctan t_p + 2 * Real.pi := by ring
            rw [h_ang, hper]
          · have htp_pos : 0 < t_p := div_pos hv_gt hden_pos
            rw [htm_inv, Real.arctan_inv_of_pos htp_pos]
            congr 1
            ring
      · have hden : 0 < torusRho u + u 0 := by linarith [hRho_nonneg u]
        have hO_open : IsOpen {v : R3 | 0 < v 0} :=
          isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
        refine (hα_pos_at u hu (ne_of_gt hden)).congr_of_eventuallyEq ?_
        filter_upwards [hO_open.mem_nhds hu_pos] with v hv
        have hv0 : 0 ≤ v 0 := le_of_lt hv
        simp [liftCircle, hv0, α_pos]
    have hLift_polar : ∀ g : ℝ → R3, (∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) →
        ∀ r θ z : ℝ, 0 < r →
          liftCircle g (BraidClosure.mkR3 (r * Real.cos θ) (r * Real.sin θ) z) = g θ := by
      intro g hper r θ z hr
      have hpi : 0 < Real.pi := Real.pi_pos
      have hpi2 : 0 < 2 * Real.pi := by positivity
      let u : R3 := BraidClosure.mkR3 (r * Real.cos θ) (r * Real.sin θ) z
      have hrho_u : torusRho u = r := by
        dsimp [torusRho, u]
        rw [h_mk0, h_mk1,
          show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
            r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring,
          Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]
      by_cases hu0 : 0 ≤ u 0
      · change liftCircle g u = g θ
        simp only [liftCircle, hu0, ↓reduceIte, hrho_u]
        dsimp [u] at hu0 ⊢
        rw [h_mk0] at hu0
        rw [h_mk0, h_mk1]
        have hcos_nonneg : 0 ≤ Real.cos θ := by nlinarith
        let k : ℤ := Int.floor ((θ + Real.pi) / (2 * Real.pi))
        let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
        have hθ_eq : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
        have hθ₀_lo : -Real.pi ≤ θ₀ := by
          have h1 := (le_div_iff₀ hpi2).mp (Int.floor_le ((θ + Real.pi) / (2 * Real.pi)))
          dsimp [θ₀, k]; linarith
        have hθ₀_hi : θ₀ < Real.pi := by
          have h2 := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi)))
          dsimp [θ₀, k]; linarith
        have hcos_eq : Real.cos θ = Real.cos θ₀ := by
          rw [hθ_eq, Real.cos_add_int_mul_two_pi]
        have hsin_eq : Real.sin θ = Real.sin θ₀ := by
          rw [hθ_eq, Real.sin_add_int_mul_two_pi]
        have hg_eq : g θ = g θ₀ := by
          rw [hθ_eq, h_per_int g hper k θ₀]
        have hcos0_nonneg : 0 ≤ Real.cos θ₀ := hcos_eq ▸ hcos_nonneg
        have hθ₀_Icc : -(Real.pi / 2) ≤ θ₀ ∧ θ₀ ≤ Real.pi / 2 := by
          constructor
          · by_contra! h_lt
            have hneg : Real.cos (-θ₀) < 0 :=
              Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
            rw [Real.cos_neg] at hneg
            linarith
          · by_contra! h_gt
            have hneg : Real.cos θ₀ < 0 :=
              Real.cos_neg_of_pi_div_two_lt_of_lt h_gt (by linarith)
            linarith
        let ψ : ℝ := θ₀ / 2
        have hψ_lo : -(Real.pi / 2) < ψ := by dsimp [ψ]; linarith [hθ₀_Icc.1]
        have hψ_hi : ψ < Real.pi / 2 := by dsimp [ψ]; linarith [hθ₀_Icc.2]
        have hcos_ψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨hψ_lo, hψ_hi⟩
        have h_tan : r * Real.sin θ₀ / (r + r * Real.cos θ₀) = Real.tan ψ := by
          have h2ψ : θ₀ = 2 * ψ := by dsimp [ψ]; ring
          rw [h2ψ, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
          field_simp [ne_of_gt hr, ne_of_gt hcos_ψ]
          ring
        rw [hcos_eq, hsin_eq, h_tan, Real.arctan_tan hψ_lo hψ_hi, hg_eq]
        congr 1
        dsimp [ψ]; ring
      · change liftCircle g u = g θ
        simp only [liftCircle, hu0, ↓reduceIte, hrho_u]
        dsimp [u] at hu0 ⊢
        rw [h_mk0] at hu0
        rw [h_mk0, h_mk1]
        have hu0' : r * Real.cos θ < 0 := lt_of_not_ge hu0
        have hcos_neg : Real.cos θ < 0 := by nlinarith
        let m : ℤ := Int.floor (θ / (2 * Real.pi))
        let θ₁ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
        have hθ_eq : θ = θ₁ + (m : ℝ) * (2 * Real.pi) := by dsimp [θ₁]; ring
        have hθ₁_lo : 0 ≤ θ₁ := by
          have h1 := (le_div_iff₀ hpi2).mp (Int.floor_le (θ / (2 * Real.pi)))
          dsimp [θ₁, m]; linarith
        have hθ₁_hi : θ₁ < 2 * Real.pi := by
          have h2 := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
          dsimp [θ₁, m]; linarith
        have hcos_eq : Real.cos θ = Real.cos θ₁ := by
          rw [hθ_eq, Real.cos_add_int_mul_two_pi]
        have hsin_eq : Real.sin θ = Real.sin θ₁ := by
          rw [hθ_eq, Real.sin_add_int_mul_two_pi]
        have hg_eq : g θ = g θ₁ := by
          rw [hθ_eq, h_per_int g hper m θ₁]
        have hcos1_neg : Real.cos θ₁ < 0 := hcos_eq ▸ hcos_neg
        have hθ₁_Ioo : Real.pi / 2 < θ₁ ∧ θ₁ < 3 * Real.pi / 2 := by
          constructor
          · by_contra! h_le
            have hnn : 0 ≤ Real.cos θ₁ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h_le⟩
            linarith
          · by_contra! h_ge
            have hnn : 0 ≤ Real.cos (θ₁ - 2 * Real.pi) :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
            rw [Real.cos_sub_two_pi] at hnn
            linarith
        let φ : ℝ := Real.pi - θ₁
        let ψ : ℝ := φ / 2
        have hψ_lo : -(Real.pi / 2) < ψ := by dsimp [ψ, φ]; linarith [hθ₁_Ioo.2]
        have hψ_hi : ψ < Real.pi / 2 := by dsimp [ψ, φ]; linarith [hθ₁_Ioo.1]
        have hcos_ψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨hψ_lo, hψ_hi⟩
        have h_tan : r * Real.sin θ₁ / (r - r * Real.cos θ₁) = Real.tan ψ := by
          have hθ₁_φ : θ₁ = Real.pi - 2 * ψ := by dsimp [ψ, φ]; ring
          rw [hθ₁_φ, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_two_mul, Real.cos_two_mul,
            Real.tan_eq_sin_div_cos]
          field_simp [ne_of_gt hr, ne_of_gt hcos_ψ]
          ring
        rw [hcos_eq, hsin_eq, h_tan, Real.arctan_tan hψ_lo hψ_hi, hg_eq]
        congr 1
        dsimp [ψ, φ]; ring
    have hCore_iff : ∀ u : R3, (torusRho u - 1) ^ 2 + u 2 ^ 2 = 0 ↔ u ∈ stdUnitCircle := by
      intro u
      constructor
      · intro hzero
        have hrho1 : torusRho u = 1 := by nlinarith
        have hu2_0 : u 2 = 0 := by nlinarith
        have hsq1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
          have := hRho_sq u
          rw [hrho1] at this
          linarith
        by_cases hu0 : 0 ≤ u 0
        · let t : ℝ := u 1 / (1 + u 0)
          have hden : 0 < 1 + u 0 := by linarith
          let θ_u : ℝ := 2 * Real.arctan t
          refine ⟨θ_u, ?_⟩
          have hcos_t : Real.cos θ_u = 2 / (1 + t ^ 2) - 1 := by
            dsimp [θ_u]
            rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
              Real.sq_sqrt (by positivity)]
            ring
          have hsin_t : Real.sin θ_u = 2 * t / (1 + t ^ 2) := by
            dsimp [θ_u]
            rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
            have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
              Real.mul_self_sqrt (by positivity)
            calc 2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2))
                = (2 * t) / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by ring
              _ = 2 * t / (1 + t ^ 2) := by rw [hsq]
          have ht_id : 1 + t ^ 2 = 2 / (1 + u 0) := by
            dsimp [t]
            field_simp [ne_of_gt hden]
            linarith [hsq1]
          have hcos_u : Real.cos θ_u = u 0 := by
            rw [hcos_t, ht_id]
            field_simp [ne_of_gt hden]
            ring
          have hsin_u : Real.sin θ_u = u 1 := by
            rw [hsin_t, ht_id]
            dsimp [t]
            field_simp [ne_of_gt hden]
          ext i
          fin_cases i
          · simp [BraidClosure.mkR3, hcos_u]
          · simp [BraidClosure.mkR3, hsin_u]
          · simp [BraidClosure.mkR3, hu2_0]
        · have hu0' : u 0 < 0 := lt_of_not_ge hu0
          let t : ℝ := u 1 / (1 - u 0)
          have hden : 0 < 1 - u 0 := by linarith
          let θ_u : ℝ := Real.pi - 2 * Real.arctan t
          refine ⟨θ_u, ?_⟩
          have hcos_t : Real.cos θ_u = 1 - 2 / (1 + t ^ 2) := by
            dsimp [θ_u]
            rw [Real.cos_pi_sub, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
              Real.sq_sqrt (by positivity)]
            ring
          have hsin_t : Real.sin θ_u = 2 * t / (1 + t ^ 2) := by
            dsimp [θ_u]
            rw [Real.sin_pi_sub, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
            have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
              Real.mul_self_sqrt (by positivity)
            calc 2 * (t / Real.sqrt (1 + t ^ 2)) * (1 / Real.sqrt (1 + t ^ 2))
                = (2 * t) / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by ring
              _ = 2 * t / (1 + t ^ 2) := by rw [hsq]
          have ht_id : 1 + t ^ 2 = 2 / (1 - u 0) := by
            dsimp [t]
            field_simp [ne_of_gt hden]
            linarith [hsq1]
          have hcos_u : Real.cos θ_u = u 0 := by
            rw [hcos_t, ht_id]
            field_simp [ne_of_gt hden]
            ring
          have hsin_u : Real.sin θ_u = u 1 := by
            rw [hsin_t, ht_id]
            dsimp [t]
            field_simp [ne_of_gt hden]
          ext i
          fin_cases i
          · simp [BraidClosure.mkR3, hcos_u]
          · simp [BraidClosure.mkR3, hsin_u]
          · simp [BraidClosure.mkR3, hu2_0]
      · rintro ⟨θ, rfl⟩
        have hrho1 : torusRho (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) = 1 := by
          dsimp [torusRho]
          rw [h_mk0, h_mk1, Real.cos_sq_add_sin_sq, Real.sqrt_one]
        rw [hrho1, h_mk2]
        norm_num
    exact ⟨hRho_smooth, hLift_smooth, hLift_polar, hCore_iff⟩
  
  obtain ⟨n₁, n₂, hn₁_sm, hn₂_sm, hn₁_per, hn₂_per, hFrame⟩ := h_s1
  obtain ⟨hRho_sm, hLift_sm, hLift_pol, hCore_iff⟩ := h_s2
  let Ψ : R3 → R3 := fun u =>
    liftCircle K.curve u + (torusRho u - 1) • liftCircle n₁ u + (u 2) • liftCircle n₂ u
  have hSub_ne0 : solidTorus (1 / 2) ⊆ {u : R3 | 0 < u 0 ^ 2 + u 1 ^ 2} := by
    intro u hu
    change 0 < u 0 ^ 2 + u 1 ^ 2
    linarith [hu.1]
  have hΨ_diff : ContDiffOn ℝ (⊤ : ℕ∞) Ψ (solidTorus (1 / 2)) := by
    have hK_l := (hLift_sm K.curve K.smooth K.periodic).mono hSub_ne0
    have hn₁_l := (hLift_sm n₁ hn₁_sm hn₁_per).mono hSub_ne0
    have hn₂_l := (hLift_sm n₂ hn₂_sm hn₂_per).mono hSub_ne0
    have hrho_l := hRho_sm.mono hSub_ne0
    have hu2_l : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : R3 => u 2) (solidTorus (1 / 2)) :=
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.contDiffOn
    exact (hK_l.add ((hrho_l.sub contDiffOn_const).smul hn₁_l)).add (hu2_l.smul hn₂_l)
  have hΨ_core : ∀ θ : ℝ, Ψ (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) = K.curve θ := by
    intro θ
    let u_θ : R3 := BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0
    have hu_eq : u_θ = BraidClosure.mkR3 (1 * Real.cos θ) (1 * Real.sin θ) 0 := by
      simp [u_θ]
    have hK_eval : liftCircle K.curve u_θ = K.curve θ := by
      rw [hu_eq]
      exact hLift_pol K.curve K.periodic 1 θ 0 zero_lt_one
    have hrho_eval : torusRho u_θ = 1 := by
      dsimp [torusRho, u_θ]
      rw [h_mk0, h_mk1, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    dsimp [Ψ]
    change liftCircle K.curve u_θ + (torusRho u_θ - 1) • liftCircle n₁ u_θ +
      (u_θ 2) • liftCircle n₂ u_θ = K.curve θ
    rw [hK_eval, hrho_eval, show (u_θ : R3) 2 = 0 from h_mk2 _ _ _]
    simp
  let g_tube : R3 → ℝ := fun u => (torusRho u - 1) ^ 2 + u 2 ^ 2
  let Z₀ : Set R3 := {u : R3 | g_tube u = 0}
  have hΨ_inj_core : Set.InjOn Ψ Z₀ := by
    intro u₁ hu₁ u₂ hu₂ hΨ_eq
    obtain ⟨θ₁, rfl⟩ := (hCore_iff u₁).mp hu₁
    obtain ⟨θ₂, rfl⟩ := (hCore_iff u₂).mp hu₂
    have hpi2 : 0 < 2 * Real.pi := by positivity
    let m₁ : ℤ := Int.floor (θ₁ / (2 * Real.pi))
    let t₁ : ℝ := θ₁ - (m₁ : ℝ) * (2 * Real.pi)
    let m₂ : ℤ := Int.floor (θ₂ / (2 * Real.pi))
    let t₂ : ℝ := θ₂ - (m₂ : ℝ) * (2 * Real.pi)
    have ht₁_Ico : t₁ ∈ Set.Ico 0 (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ hpi2).mp (Int.floor_le (θ₁ / (2 * Real.pi)))
        dsimp [t₁, m₁]; linarith
      · have := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one (θ₁ / (2 * Real.pi)))
        dsimp [t₁, m₁]; linarith
    have ht₂_Ico : t₂ ∈ Set.Ico 0 (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ hpi2).mp (Int.floor_le (θ₂ / (2 * Real.pi)))
        dsimp [t₂, m₂]; linarith
      · have := (div_lt_iff₀ hpi2).mp (Int.lt_floor_add_one (θ₂ / (2 * Real.pi)))
        dsimp [t₂, m₂]; linarith
    have hu₁_red : BraidClosure.mkR3 (Real.cos θ₁) (Real.sin θ₁) 0 =
        BraidClosure.mkR3 (Real.cos t₁) (Real.sin t₁) 0 := by
      have hθ : θ₁ = t₁ + (m₁ : ℝ) * (2 * Real.pi) := by dsimp [t₁]; ring
      rw [hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have hu₂_red : BraidClosure.mkR3 (Real.cos θ₂) (Real.sin θ₂) 0 =
        BraidClosure.mkR3 (Real.cos t₂) (Real.sin t₂) 0 := by
      have hθ : θ₂ = t₂ + (m₂ : ℝ) * (2 * Real.pi) := by dsimp [t₂]; ring
      rw [hθ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    dsimp only at hΨ_eq ⊢
    rw [hu₁_red, hu₂_red] at hΨ_eq ⊢
    rw [hΨ_core t₁, hΨ_core t₂] at hΨ_eq
    rw [K.injOn ht₁_Ico ht₂_Ico hΨ_eq]
  have hRho_cont : Continuous torusRho :=
    Continuous.sqrt
      ((((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous.pow 2).add
        ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous.pow 2)))
  have hg_cont : Continuous g_tube :=
    (((hRho_cont.sub continuous_const).pow 2).add
      ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous.pow 2))
  have hSolid_open : ∀ r : ℝ, IsOpen (solidTorus r) := fun r =>
    (isOpen_lt continuous_const
      (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous.pow 2).add
        ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous.pow 2))).inter
      (isOpen_lt hg_cont continuous_const)
  have hΨ_bij_core : ∀ u ∈ Z₀, Function.Bijective (fderiv ℝ Ψ u) := by
    intro u hu
    obtain ⟨θ, rfl⟩ := (hCore_iff u).mp hu
    let u_θ : R3 := BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0
    have hu_mem : u_θ ∈ solidTorus (1 / 2) := by
      refine ⟨?_, ?_⟩
      · dsimp [u_θ]; rw [h_mk0, h_mk1, Real.cos_sq_add_sin_sq]; norm_num
      · change g_tube u_θ < (1 / 2 : ℝ) ^ 2
        rw [hu]
        norm_num
    have hΨ_diffAt : DifferentiableAt ℝ Ψ u_θ :=
      ((hSolid_open (1 / 2)).contDiffOn_iff.mp hΨ_diff hu_mem).differentiableAt (by simp)
    let P : R3 → R3 := fun q =>
      BraidClosure.mkR3 ((1 + q 1) * Real.cos (q 0)) ((1 + q 1) * Real.sin (q 0)) (q 2)
    have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) P := by
      have h_eq : P = fun q =>
          (((1 + q 1) * Real.cos (q 0)) • BraidClosure.mkR3 1 0 0 +
            ((1 + q 1) * Real.sin (q 0)) • BraidClosure.mkR3 0 1 0) +
          (q 2) • BraidClosure.mkR3 0 0 1 := by
        funext q
        dsimp [P]
        rw [h_mk_basis]
      rw [h_eq]
      have p0 : ContDiff ℝ (⊤ : ℕ∞) (fun q : R3 => q 0) :=
        (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
      have p1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : R3 => q 1) :=
        (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
      have p2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : R3 => q 2) :=
        (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff
      exact ((((contDiff_const.add p1).mul (Real.contDiff_cos.comp p0)).smul contDiff_const).add
        (((contDiff_const.add p1).mul (Real.contDiff_sin.comp p0)).smul contDiff_const)).add
        (p2.smul contDiff_const)
    let q_θ : R3 := BraidClosure.mkR3 θ 0 0
    have hPq : P q_θ = u_θ := by
      dsimp [P, q_θ, u_θ]
      rw [h_mk0, h_mk1, h_mk2]
      simp
    have hP_diffAt : DifferentiableAt ℝ P q_θ := hP_smooth.differentiable (by simp) q_θ
    let F : R3 → R3 := fun q =>
      K.curve (q 0) + (q 1) • n₁ (q 0) + (q 2) • n₂ (q 0)
    have h_ev_eq : (Ψ ∘ P) =ᶠ[nhds q_θ] F := by
      have hO_open : IsOpen {q : R3 | -1 / 2 < q 1} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).continuous
      have hq_mem : q_θ ∈ {q : R3 | -1 / 2 < q 1} := by
        change -1 / 2 < q_θ 1
        rw [show q_θ 1 = 0 from h_mk1 θ 0 0]
        norm_num
      filter_upwards [hO_open.mem_nhds hq_mem] with q hq
      change -1 / 2 < q 1 at hq
      have hr_pos : 0 < 1 + q 1 := by linarith
      have hrho_Pq : torusRho (P q) = 1 + q 1 := by
        dsimp [torusRho, P]
        rw [h_mk0, h_mk1,
          show ((1 + q 1) * Real.cos (q 0)) ^ 2 + ((1 + q 1) * Real.sin (q 0)) ^ 2 =
            (1 + q 1) ^ 2 * (Real.cos (q 0) ^ 2 + Real.sin (q 0) ^ 2) by ring,
          Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr_pos.le]
      simp only [Function.comp_apply, Ψ, F]
      rw [hrho_Pq, show (P q) 2 = q 2 from h_mk2 _ _ _,
        show 1 + q 1 - 1 = q 1 by ring]
      dsimp [P]
      rw [hLift_pol K.curve K.periodic (1 + q 1) (q 0) (q 2) hr_pos,
        hLift_pol n₁ hn₁_per (1 + q 1) (q 0) (q 2) hr_pos,
        hLift_pol n₂ hn₂_per (1 + q 1) (q 0) (q 2) hr_pos]
    let pr0 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
    let pr1 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
    let pr2 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
    have hq0 : pr0 q_θ = θ := h_mk0 θ 0 0
    have hq0' : q_θ 0 = θ := h_mk0 θ 0 0
    have hq1 : q_θ 1 = 0 := h_mk1 θ 0 0
    have hq2 : q_θ 2 = 0 := h_mk2 θ 0 0
    have hd_K : HasFDerivAt (fun q : R3 => K.curve (q 0))
        (pr0.smulRight (deriv K.curve θ)) q_θ := by
      have hd1 : HasDerivAt K.curve (deriv K.curve (pr0 q_θ)) (pr0 q_θ) :=
        (K.smooth.differentiable (by simp) (pr0 q_θ)).hasDerivAt
      have hd2 : HasFDerivAt (fun q : R3 => K.curve (pr0 q))
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv K.curve (pr0 q_θ))).comp pr0) q_θ :=
        hd1.hasFDerivAt.comp q_θ pr0.hasFDerivAt
      have h_clm : ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv K.curve (pr0 q_θ))).comp pr0 =
          pr0.smulRight (deriv K.curve θ) := by
        ext v; simp [hq0]
      rw [h_clm] at hd2
      exact hd2
    have hd_n1_curve : HasFDerivAt (fun q : R3 => n₁ (q 0))
        (pr0.smulRight (deriv n₁ θ)) q_θ := by
      have hd1 : HasDerivAt n₁ (deriv n₁ (pr0 q_θ)) (pr0 q_θ) :=
        (hn₁_sm.differentiable (by simp) (pr0 q_θ)).hasDerivAt
      have hd2 : HasFDerivAt (fun q : R3 => n₁ (pr0 q))
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv n₁ (pr0 q_θ))).comp pr0) q_θ :=
        hd1.hasFDerivAt.comp q_θ pr0.hasFDerivAt
      have h_clm : ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv n₁ (pr0 q_θ))).comp pr0 =
          pr0.smulRight (deriv n₁ θ) := by
        ext v; simp [hq0]
      rw [h_clm] at hd2
      exact hd2
    have hd_n2_curve : HasFDerivAt (fun q : R3 => n₂ (q 0))
        (pr0.smulRight (deriv n₂ θ)) q_θ := by
      have hd1 : HasDerivAt n₂ (deriv n₂ (pr0 q_θ)) (pr0 q_θ) :=
        (hn₂_sm.differentiable (by simp) (pr0 q_θ)).hasDerivAt
      have hd2 : HasFDerivAt (fun q : R3 => n₂ (pr0 q))
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv n₂ (pr0 q_θ))).comp pr0) q_θ :=
        hd1.hasFDerivAt.comp q_θ pr0.hasFDerivAt
      have h_clm : ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv n₂ (pr0 q_θ))).comp pr0 =
          pr0.smulRight (deriv n₂ θ) := by
        ext v; simp [hq0]
      rw [h_clm] at hd2
      exact hd2
    have hd_term1 : HasFDerivAt (fun q : R3 => (q 1) • n₁ (q 0))
        (pr1.smulRight (n₁ θ)) q_θ := by
      have hd : HasFDerivAt (fun q : R3 => (q 1) • n₁ (q 0))
          ((pr1 q_θ) • pr0.smulRight (deriv n₁ θ) + pr1.smulRight (n₁ (q_θ 0))) q_θ :=
        pr1.hasFDerivAt.smul hd_n1_curve
      have hpr1_0 : pr1 q_θ = 0 := hq1
      have h_clm0 : (pr1 q_θ) • pr0.smulRight (deriv n₁ θ) + pr1.smulRight (n₁ (q_θ 0)) =
          pr1.smulRight (n₁ θ) := by
        ext v; simp [hpr1_0, hq0']
      rw [h_clm0] at hd
      exact hd
    have hd_term2 : HasFDerivAt (fun q : R3 => (q 2) • n₂ (q 0))
        (pr2.smulRight (n₂ θ)) q_θ := by
      have hd : HasFDerivAt (fun q : R3 => (q 2) • n₂ (q 0))
          ((pr2 q_θ) • pr0.smulRight (deriv n₂ θ) + pr2.smulRight (n₂ (q_θ 0))) q_θ :=
        pr2.hasFDerivAt.smul hd_n2_curve
      have hpr2_0 : pr2 q_θ = 0 := hq2
      have h_clm0 : (pr2 q_θ) • pr0.smulRight (deriv n₂ θ) + pr2.smulRight (n₂ (q_θ 0)) =
          pr2.smulRight (n₂ θ) := by
        ext v; simp [hpr2_0, hq0']
      rw [h_clm0] at hd
      exact hd
    let M : R3 →L[ℝ] R3 :=
      pr0.smulRight (deriv K.curve θ) + pr1.smulRight (n₁ θ) + pr2.smulRight (n₂ θ)
    have hd_F : HasFDerivAt F M q_θ := (hd_K.add hd_term1).add hd_term2
    have hM_apply : ∀ v : R3,
        M v = (v 0) • deriv K.curve θ + (v 1) • n₁ θ + (v 2) • n₂ θ := by
      intro v
      simp [M, pr0, pr1, pr2]
    have hM_inj : Function.Injective M := by
      intro v₁ v₂ hv_eq
      let v : R3 := v₁ - v₂
      have hv : M v = 0 := by simp [v, map_sub, hv_eq]
      obtain ⟨hn₁_norm, hn₂_norm, hVn₁, hVn₂, hn₁n₂⟩ := hFrame θ
      have h_in0 : inner ℝ (M v) (deriv K.curve θ) = 0 := by rw [hv, inner_zero_left]
      rw [hM_apply v, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left] at h_in0
      simp only [conj_trivial, real_inner_self_eq_norm_sq,
        real_inner_comm (deriv K.curve θ) (n₁ θ),
        real_inner_comm (deriv K.curve θ) (n₂ θ), hVn₁, hVn₂, mul_zero, add_zero] at h_in0
      have hv0_pos : 0 < ‖deriv K.curve θ‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (K.immersion θ))
      have hv0 : v 0 = 0 := by nlinarith
      have h_in1 : inner ℝ (M v) (n₁ θ) = 0 := by rw [hv, inner_zero_left]
      rw [hM_apply v, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left] at h_in1
      simp only [conj_trivial, real_inner_self_eq_norm_sq, hVn₁, hn₁_norm,
        real_inner_comm (n₁ θ) (n₂ θ), hn₁n₂, mul_zero, zero_add, add_zero, one_pow,
        mul_one] at h_in1
      have h_in2 : inner ℝ (M v) (n₂ θ) = 0 := by rw [hv, inner_zero_left]
      rw [hM_apply v, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left] at h_in2
      simp only [conj_trivial, real_inner_self_eq_norm_sq, hVn₂, hn₁n₂, hn₂_norm,
        mul_zero, zero_add, one_pow, mul_one] at h_in2
      have hv_zero : v = 0 := by
        ext i
        fin_cases i
        · exact hv0
        · exact h_in1
        · exact h_in2
      exact sub_eq_zero.mp hv_zero
    have hM_surj : Function.Surjective M :=
      (LinearMap.injective_iff_surjective (f := M.toLinearMap)).mp hM_inj
    have h_comp_eq : (fderiv ℝ Ψ u_θ).comp (fderiv ℝ P q_θ) = M := by
      have h1 : fderiv ℝ (Ψ ∘ P) q_θ = fderiv ℝ F q_θ := h_ev_eq.fderiv_eq
      have h2 : fderiv ℝ (Ψ ∘ P) q_θ = (fderiv ℝ Ψ (P q_θ)).comp (fderiv ℝ P q_θ) :=
        fderiv_comp q_θ (hPq.symm ▸ hΨ_diffAt) hP_diffAt
      rw [hPq] at h2
      rw [← h2, h1, hd_F.fderiv]
    have hΨ_surj : Function.Surjective (fderiv ℝ Ψ u_θ) := by
      intro y
      obtain ⟨v, hv⟩ := hM_surj y
      refine ⟨(fderiv ℝ P q_θ) v, ?_⟩
      calc (fderiv ℝ Ψ u_θ) ((fderiv ℝ P q_θ) v)
          = ((fderiv ℝ Ψ u_θ).comp (fderiv ℝ P q_θ)) v := rfl
        _ = M v := by rw [h_comp_eq]
        _ = y := hv
    have hΨ_inj : Function.Injective (fderiv ℝ Ψ u_θ) :=
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ Ψ u_θ).toLinearMap)).mpr hΨ_surj
    exact ⟨hΨ_inj, hΨ_surj⟩
  have hSolid_eq : ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
      solidTorus r = {u : R3 | g_tube u < r ^ 2} := by
    intro r hr_pos hr_le
    ext u
    change (1 / 4 < u 0 ^ 2 + u 1 ^ 2 ∧ g_tube u < r ^ 2) ↔ g_tube u < r ^ 2
    constructor
    · exact fun h => h.2
    · intro h2
      refine ⟨?_, h2⟩
      have h0 : 0 ≤ torusRho u := Real.sqrt_nonneg _
      have hsq : (torusRho u) ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt (by positivity)
      have hr2 : r ^ 2 ≤ 1 / 16 := by nlinarith
      have h_gt : 3 / 4 < torusRho u := by dsimp [g_tube] at h2; nlinarith
      nlinarith
  let K_tube : Set R3 := {u : R3 | g_tube u ≤ 1 / 16}
  have hK_closed : IsClosed K_tube := isClosed_le hg_cont continuous_const
  have hK_sub_U : K_tube ⊆ solidTorus (1 / 2) := by
    intro u hu
    change g_tube u ≤ 1 / 16 at hu
    have h0 : 0 ≤ torusRho u := Real.sqrt_nonneg _
    have hsq : (torusRho u) ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt (by positivity)
    have h_lo : 3 / 4 ≤ torusRho u := by dsimp [g_tube] at hu; nlinarith
    refine ⟨by nlinarith, by dsimp [g_tube] at hu; nlinarith⟩
  have hK_sub_ball : K_tube ⊆ Metric.closedBall (0 : R3) 2 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    change g_tube u ≤ 1 / 16 at hu
    have h0 : 0 ≤ torusRho u := Real.sqrt_nonneg _
    have hsq : (torusRho u) ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt (by positivity)
    have h_hi : torusRho u ≤ 5 / 4 := by dsimp [g_tube] at hu; nlinarith
    have h_nsq : ‖u‖ ^ 2 ≤ 4 := by
      rw [h_norm_sq u]
      dsimp [g_tube] at hu
      nlinarith
    nlinarith [norm_nonneg u]
  have hK_compact : IsCompact K_tube :=
    (isCompact_closedBall (0 : R3) 2).of_isClosed_subset hK_closed hK_sub_ball
  let W : Set R3 := {u : R3 | u ∈ solidTorus (1 / 2) ∧ Function.Bijective (fderiv ℝ Ψ u)}
  have hZ₀_sub_W : Z₀ ⊆ W := by
    intro u hu
    have hu_K : u ∈ K_tube := by change g_tube u ≤ 1 / 16; rw [hu]; norm_num
    exact ⟨hK_sub_U hu_K, hΨ_bij_core u hu⟩
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hfderiv_contAt : ContinuousAt (fderiv ℝ Ψ) u :=
      (hΨ_diff.continuousOn_fderiv_of_isOpen (hSolid_open (1 / 2)) (by simp)).continuousAt
        ((hSolid_open (1 / 2)).mem_nhds hu.1)
    let e_u : R3 ≃L[ℝ] R3 :=
      (LinearEquiv.ofBijective (fderiv ℝ Ψ u).toLinearMap hu.2).toContinuousLinearEquiv
    have he_u : (e_u : R3 →L[ℝ] R3) = fderiv ℝ Ψ u := by ext v; rfl
    have h_nhds_clm :
        Set.range (ContinuousLinearEquiv.toContinuousLinearMap :
          (R3 ≃L[ℝ] R3) → (R3 →L[ℝ] R3)) ∈ nhds (fderiv ℝ Ψ u) :=
      he_u ▸ ContinuousLinearEquiv.nhds e_u
    filter_upwards [(hSolid_open (1 / 2)).mem_nhds hu.1,
      hfderiv_contAt.preimage_mem_nhds h_nhds_clm] with v hv1 hv2
    rcases hv2 with ⟨e', he'⟩
    refine ⟨hv1, ?_⟩
    rw [← he']
    exact e'.bijective
  let C₁ : Set R3 := K_tube ∩ Wᶜ
  have hC₁_compact : IsCompact C₁ :=
    hK_compact.of_isClosed_subset (hK_closed.inter hW_open.isClosed_compl) Set.inter_subset_left
  have h_exists_r₁ : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 / 4 ∧ solidTorus r₁ ⊆ W := by
    by_cases hC₁_ne : C₁.Nonempty
    · obtain ⟨u_s, hu_s, hmin⟩ := hC₁_compact.exists_isMinOn hC₁_ne hg_cont.continuousOn
      have hg_pos : 0 < g_tube u_s := by
        have h_nn : 0 ≤ g_tube u_s := by dsimp [g_tube]; positivity
        rcases eq_or_lt_of_le h_nn with h_eq | h_gt
        · exfalso
          exact hu_s.2 (hZ₀_sub_W h_eq.symm)
        · exact h_gt
      let r₁ : ℝ := min (1 / 4) (Real.sqrt (g_tube u_s))
      have hr₁_pos : 0 < r₁ := lt_min (by norm_num) (Real.sqrt_pos.mpr hg_pos)
      have hr₁_le : r₁ ≤ 1 / 4 := min_le_left _ _
      refine ⟨r₁, hr₁_pos, hr₁_le, ?_⟩
      intro u hu
      rw [hSolid_eq r₁ hr₁_pos hr₁_le] at hu
      change g_tube u < r₁ ^ 2 at hu
      have hr₁_le_sq : r₁ ≤ Real.sqrt (g_tube u_s) := min_le_right _ _
      have hu_K : u ∈ K_tube := by change g_tube u ≤ 1 / 16; nlinarith [hr₁_pos, hr₁_le]
      have hu_lt : g_tube u < g_tube u_s := by
        have hsq := Real.sq_sqrt hg_pos.le
        nlinarith [hr₁_pos]
      by_contra hu_not_W
      exact not_le_of_gt hu_lt (hmin ⟨hu_K, hu_not_W⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hC₁_ne
      refine ⟨1 / 4, by norm_num, le_refl _, ?_⟩
      intro u hu
      rw [hSolid_eq (1 / 4) (by norm_num) (le_refl _)] at hu
      change g_tube u < (1 / 4 : ℝ) ^ 2 at hu
      have hu_K : u ∈ K_tube := by change g_tube u ≤ 1 / 16; nlinarith
      by_contra hu_not_W
      have h_mem : u ∈ C₁ := ⟨hu_K, hu_not_W⟩
      rw [hC₁_ne] at h_mem
      exact h_mem
  obtain ⟨r₁, hr₁_pos, hr₁_le, hr₁_sub_W⟩ := h_exists_r₁
  let e_of : ∀ w : W, R3 ≃L[ℝ] R3 := fun w =>
    (LinearEquiv.ofBijective (fderiv ℝ Ψ w.1).toLinearMap w.2.2).toContinuousLinearEquiv
  have hf_of : ∀ w : W, ContDiffAt ℝ (⊤ : ℕ∞) Ψ w.1 := fun w =>
    (hSolid_open (1 / 2)).contDiffOn_iff.mp hΨ_diff w.2.1
  have hf'_of : ∀ w : W, HasFDerivAt Ψ (e_of w : R3 →L[ℝ] R3) w.1 := by
    intro w
    have he : (e_of w : R3 →L[ℝ] R3) = fderiv ℝ Ψ w.1 := by ext v; rfl
    rw [he]
    exact ((hf_of w).differentiableAt (by simp)).hasFDerivAt
  let ψ_of : W → OpenPartialHomeomorph R3 R3 := fun w =>
    ContDiffAt.toOpenPartialHomeomorph Ψ (hf_of w) (hf'_of w) (by simp)
  have hψ_coe : ∀ w : W, (ψ_of w : R3 → R3) = Ψ := fun w =>
    ContDiffAt.toOpenPartialHomeomorph_coe (hf_of w) (hf'_of w) (by simp)
  have hψ_mem : ∀ w : W, w.1 ∈ (ψ_of w).source := fun w =>
    ContDiffAt.mem_toOpenPartialHomeomorph_source (hf_of w) (hf'_of w) (by simp)
  let ρ : ℕ → ℝ := fun m => min r₁ (1 / ((m : ℝ) + 4))
  have hρ_pos : ∀ m : ℕ, 0 < ρ m := fun m => lt_min hr₁_pos (by positivity)
  have hρ_le_r₁ : ∀ m : ℕ, ρ m ≤ r₁ := fun m => min_le_left _ _
  have hρ_le_qtr : ∀ m : ℕ, ρ m ≤ 1 / 4 := fun m => le_trans (hρ_le_r₁ m) hr₁_le
  have h_exists_m : ∃ m : ℕ, Set.InjOn Ψ (solidTorus (ρ m)) := by
    by_contra! h_not_inj
    have h_pair : ∀ m : ℕ, ∃ pq : R3 × R3,
        pq.1 ∈ solidTorus (ρ m) ∧ pq.2 ∈ solidTorus (ρ m) ∧
        Ψ pq.1 = Ψ pq.2 ∧ pq.1 ≠ pq.2 := by
      intro m
      by_contra! h_all
      apply h_not_inj m
      intro p hp q hq hΨpq
      exact h_all (p, q) hp hq hΨpq
    let pq_seq : ℕ → R3 × R3 := fun m => Classical.choose (h_pair m)
    have hpq_spec : ∀ m : ℕ,
        (pq_seq m).1 ∈ solidTorus (ρ m) ∧ (pq_seq m).2 ∈ solidTorus (ρ m) ∧
        Ψ (pq_seq m).1 = Ψ (pq_seq m).2 ∧ (pq_seq m).1 ≠ (pq_seq m).2 :=
      fun m => Classical.choose_spec (h_pair m)
    have hpq_K : ∀ m : ℕ, pq_seq m ∈ K_tube ×ˢ K_tube := by
      intro m
      obtain ⟨hp, hq, -, -⟩ := hpq_spec m
      rw [hSolid_eq (ρ m) (hρ_pos m) (hρ_le_qtr m)] at hp hq
      change g_tube (pq_seq m).1 < (ρ m) ^ 2 at hp
      change g_tube (pq_seq m).2 < (ρ m) ^ 2 at hq
      have hρ_sq : (ρ m) ^ 2 ≤ 1 / 16 := by nlinarith [hρ_pos m, hρ_le_qtr m]
      exact ⟨by change g_tube _ ≤ 1 / 16; linarith, by change g_tube _ ≤ 1 / 16; linarith⟩
    obtain ⟨⟨p_lim, q_lim⟩, hpq_lim_K, φ, hφ_mono, h_tend⟩ :=
      (hK_compact.prod hK_compact).tendsto_subseq hpq_K
    have hp_tend : Filter.Tendsto (fun k => (pq_seq (φ k)).1) Filter.atTop (nhds p_lim) :=
      (continuous_fst.tendsto (p_lim, q_lim)).comp h_tend
    have hq_tend : Filter.Tendsto (fun k => (pq_seq (φ k)).2) Filter.atTop (nhds q_lim) :=
      (continuous_snd.tendsto (p_lim, q_lim)).comp h_tend
    have hg_zero_of : ∀ (seq : ℕ → R3) (lim : R3),
        (∀ m, seq m ∈ solidTorus (ρ m)) →
        Filter.Tendsto (fun k => seq (φ k)) Filter.atTop (nhds lim) →
        g_tube lim = 0 := by
      intro seq lim h_mem h_lim
      have hg_to_0 : Filter.Tendsto (fun k => g_tube (seq (φ k))) Filter.atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / Real.sqrt ε)
        refine ⟨N, fun k hk => ?_⟩
        have h_in := h_mem (φ k)
        rw [hSolid_eq (ρ (φ k)) (hρ_pos _) (hρ_le_qtr _)] at h_in
        change g_tube (seq (φ k)) < (ρ (φ k)) ^ 2 at h_in
        have hg_nn : 0 ≤ g_tube (seq (φ k)) := by dsimp [g_tube]; positivity
        have hρ_ub : ρ (φ k) ≤ 1 / ((φ k : ℝ) + 4) := min_le_right _ _
        have hk_le_φ : k ≤ φ k := hφ_mono.id_le k
        have hN_lt_den : 1 / Real.sqrt ε < (φ k : ℝ) + 4 := by
          have hk' : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast le_trans hk hk_le_φ
          linarith
        have h_sqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
        have h_inv_lt : 1 / ((φ k : ℝ) + 4) < Real.sqrt ε := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ h_sqrt_pos).mp hN_lt_den
          linarith
        have h_sq_lt : (1 / ((φ k : ℝ) + 4)) ^ 2 < ε := by
          have h1 : (1 / ((φ k : ℝ) + 4)) ^ 2 < (Real.sqrt ε) ^ 2 :=
            sq_lt_sq' (by linarith [show (0 : ℝ) < 1 / ((φ k : ℝ) + 4) by positivity]) h_inv_lt
          rwa [Real.sq_sqrt hε.le] at h1
        have hρ_sq_lt : (ρ (φ k)) ^ 2 < ε := by
          nlinarith [hρ_pos (φ k), hρ_ub]
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hg_nn]
        linarith
      have hg_to_lim : Filter.Tendsto (fun k => g_tube (seq (φ k)))
          Filter.atTop (nhds (g_tube lim)) :=
        hg_cont.continuousAt.tendsto.comp h_lim
      exact tendsto_nhds_unique hg_to_lim hg_to_0
    have hp_Z₀ : p_lim ∈ Z₀ :=
      hg_zero_of (fun m => (pq_seq m).1) p_lim (fun m => (hpq_spec m).1) hp_tend
    have hq_Z₀ : q_lim ∈ Z₀ :=
      hg_zero_of (fun m => (pq_seq m).2) q_lim (fun m => (hpq_spec m).2.1) hq_tend
    have hΨ_cont_p : ContinuousAt Ψ p_lim :=
      hΨ_diff.continuousOn.continuousAt ((hSolid_open (1 / 2)).mem_nhds (hK_sub_U hpq_lim_K.1))
    have hΨ_cont_q : ContinuousAt Ψ q_lim :=
      hΨ_diff.continuousOn.continuousAt ((hSolid_open (1 / 2)).mem_nhds (hK_sub_U hpq_lim_K.2))
    have hΨ_p_tend : Filter.Tendsto (fun k => Ψ (pq_seq (φ k)).1) Filter.atTop (nhds (Ψ p_lim)) :=
      hΨ_cont_p.tendsto.comp hp_tend
    have hΨ_q_tend : Filter.Tendsto (fun k => Ψ (pq_seq (φ k)).2) Filter.atTop (nhds (Ψ q_lim)) :=
      hΨ_cont_q.tendsto.comp hq_tend
    have hΨ_seq_eq : (fun k => Ψ (pq_seq (φ k)).1) = (fun k => Ψ (pq_seq (φ k)).2) :=
      funext fun k => (hpq_spec (φ k)).2.2.1
    have hΨ_lim_eq : Ψ p_lim = Ψ q_lim :=
      tendsto_nhds_unique (hΨ_seq_eq ▸ hΨ_p_tend) hΨ_q_tend
    have hpq_lim_eq : p_lim = q_lim := hΨ_inj_core hp_Z₀ hq_Z₀ hΨ_lim_eq
    let w_lim : W := ⟨p_lim, hZ₀_sub_W hp_Z₀⟩
    have hsrc_nhds : (ψ_of w_lim).source ∈ nhds p_lim :=
      (ψ_of w_lim).open_source.mem_nhds (hψ_mem w_lim)
    have h_ev1 : ∀ᶠ k in Filter.atTop, (pq_seq (φ k)).1 ∈ (ψ_of w_lim).source :=
      hp_tend.eventually hsrc_nhds
    have h_ev2 : ∀ᶠ k in Filter.atTop, (pq_seq (φ k)).2 ∈ (ψ_of w_lim).source :=
      (hpq_lim_eq ▸ hq_tend).eventually hsrc_nhds
    obtain ⟨k₀, hk₀_1, hk₀_2⟩ := (h_ev1.and h_ev2).exists
    have h_psi_eq : ψ_of w_lim (pq_seq (φ k₀)).1 = ψ_of w_lim (pq_seq (φ k₀)).2 := by
      have hc := hψ_coe w_lim
      change (ψ_of w_lim : R3 → R3) (pq_seq (φ k₀)).1 = (ψ_of w_lim : R3 → R3) (pq_seq (φ k₀)).2
      rw [hc]
      exact (hpq_spec (φ k₀)).2.2.1
    exact (hpq_spec (φ k₀)).2.2.2 ((ψ_of w_lim).injOn hk₀_1 hk₀_2 h_psi_eq)
  obtain ⟨m₀, hInj⟩ := h_exists_m
  let r₀ : ℝ := ρ m₀
  have hr₀_pos : 0 < r₀ := hρ_pos m₀
  have hr₀_le : r₀ ≤ 1 / 4 := hρ_le_qtr m₀
  let S : Set R3 := solidTorus r₀
  have hS_open : IsOpen S := hSolid_open r₀
  have hS_sub_r₁ : S ⊆ solidTorus r₁ := by
    intro u hu
    change u ∈ solidTorus r₀ at hu
    rw [hSolid_eq r₀ hr₀_pos hr₀_le] at hu
    rw [hSolid_eq r₁ hr₁_pos hr₁_le]
    change g_tube u < r₀ ^ 2 at hu
    change g_tube u < r₁ ^ 2
    nlinarith [hr₀_pos, hρ_le_r₁ m₀]
  have hS_sub_W : S ⊆ W := Set.Subset.trans hS_sub_r₁ hr₁_sub_W
  have hS_sub_U : S ⊆ solidTorus (1 / 2) := fun u hu => (hS_sub_W hu).1
  let pe : PartialEquiv R3 R3 := Set.InjOn.toPartialEquiv Ψ S hInj
  have hpe_src : pe.source = S := rfl
  have hpe_tgt : pe.target = Ψ '' S := by simp [pe, Set.InjOn.toPartialEquiv]
  have hpe_coe : (pe : R3 → R3) = Ψ := rfl
  have h_open_patch : ∀ x : S, IsOpen (Ψ '' (S ∩ (ψ_of ⟨x.1, hS_sub_W x.2⟩).source)) := by
    intro x
    let w_x : W := ⟨x.1, hS_sub_W x.2⟩
    have h_eq_img : Ψ '' (S ∩ (ψ_of w_x).source) =
        (ψ_of w_x) '' (S ∩ (ψ_of w_x).source) := by
      rw [← hψ_coe w_x]
    rw [h_eq_img]
    exact (ψ_of w_x).isOpen_image_of_subset_source
      (hS_open.inter (ψ_of w_x).open_source) Set.inter_subset_right
  have hTarget_open : IsOpen pe.target := by
    rw [hpe_tgt]
    have h_union : Ψ '' S = ⋃ x : S, Ψ '' (S ∩ (ψ_of ⟨x.1, hS_sub_W x.2⟩).source) := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, x, ⟨hx, hψ_mem ⟨x, hS_sub_W hx⟩⟩, rfl⟩
      · rintro ⟨_, _, z, ⟨hz, _⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
    rw [h_union]
    exact isOpen_iUnion h_open_patch
  have hInv_contOn : ContinuousOn pe.symm pe.target := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    rw [hpe_tgt] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    let w_x : W := ⟨x, hS_sub_W hx⟩
    let O_x : Set R3 := S ∩ (ψ_of w_x).source
    have hOx_img_open : IsOpen (Ψ '' O_x) := h_open_patch ⟨x, hx⟩
    have hy_in_Ox : Ψ x ∈ Ψ '' O_x := ⟨x, ⟨hx, hψ_mem w_x⟩, rfl⟩
    have hy_in_tgt : Ψ x ∈ (ψ_of w_x).target := by
      rw [← hψ_coe w_x]
      exact (ψ_of w_x).map_source (hψ_mem w_x)
    have h_psi_symm_cont : ContinuousAt (ψ_of w_x).symm (Ψ x) :=
      (ψ_of w_x).continuousAt_symm hy_in_tgt
    refine h_psi_symm_cont.congr_of_eventuallyEq ?_
    filter_upwards [hOx_img_open.mem_nhds hy_in_Ox] with z hz
    obtain ⟨u, ⟨huS, hu_psi⟩, rfl⟩ := hz
    have h1 : pe.symm (Ψ u) = u := pe.left_inv huS
    have h2 : (ψ_of w_x).symm (Ψ u) = u := by
      have hc : Ψ u = ψ_of w_x u := by rw [← hψ_coe w_x]
      rw [hc]
      exact (ψ_of w_x).left_inv hu_psi
    rw [h1, h2]
  let Φ : OpenPartialHomeomorph R3 R3 :=
    OpenPartialHomeomorph.mk
      (PartialHomeomorph.mk pe (hΨ_diff.continuousOn.mono hS_sub_U) hInv_contOn)
      hS_open hTarget_open
  have hΦ_coe : (Φ : R3 → R3) = Ψ := rfl
  have hΦ_src : Φ.source = solidTorus r₀ := rfl
  have hΦ_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ Φ.source := by
    rw [hΦ_coe, hΦ_src]
    exact hΨ_diff.mono hS_sub_U
  have hΦ_symm_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ.symm Φ.target := by
    rw [Φ.open_target.contDiffOn_iff]
    intro y hy
    let x : R3 := Φ.symm y
    have hx_src : x ∈ Φ.source := Φ.map_target hy
    let w_x : W := ⟨x, hS_sub_W hx_src⟩
    have hf'_x : HasFDerivAt Φ (e_of w_x : R3 →L[ℝ] R3) (Φ.symm y) := by
      rw [hΦ_coe]
      exact hf'_of w_x
    have hf_x : ContDiffAt ℝ (⊤ : ℕ∞) Φ (Φ.symm y) := by
      rw [hΦ_coe]
      exact hf_of w_x
    exact Φ.contDiffAt_symm hy hf'_x hf_x
  refine ⟨r₀, Φ, hr₀_pos, hr₀_le, hΦ_src, hΦ_diff, hΦ_symm_diff, ?_⟩
  intro θ
  rw [hΦ_coe]
  exact hΨ_core θ


theorem solid_torus_section_isotopies (r₀ : ℝ) (Φ : OpenPartialHomeomorph R3 R3)
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4) (hΦ_src : Φ.source = solidTorus r₀)
    (hΦ_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ Φ.source)
    (hΦ_symm_diff : ContDiffOn ℝ (⊤ : ℕ∞) Φ.symm Φ.target) :
    ∃ δ_sec : ℝ,
      0 < δ_sec ∧
      (∀ ξ : ℝ → ℝ × ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ξ →
        (∀ θ : ℝ, ξ (θ + 2 * Real.pi) = ξ θ) →
        (∀ θ : ℝ, |(ξ θ).1| ≤ δ_sec ∧ |(ξ θ).2| ≤ δ_sec) →
        SmoothlyAmbIsotopicSet (Φ '' stdUnitCircle) (Φ '' torusSectionSet ξ)) ∧
      (∀ ξ : ℝ → ℝ × ℝ,
        Continuous ξ →
        (∀ θ : ℝ, ξ (θ + 2 * Real.pi) = ξ θ) →
        (∀ θ : ℝ, |(ξ θ).1| ≤ δ_sec ∧ |(ξ θ).2| ≤ δ_sec) →
        Set.UnorientedTopAmbIsotopic (Φ '' stdUnitCircle) (Φ '' torusSectionSet ξ)) :=
by
  have hs1 :
      ∃ (η₁ : ℝ → ℝ) (δ₀ : ℝ) (σ_inv : ℝ → ℝ → ℝ),
        0 < δ₀ ∧
        δ₀ ≤ 1 / 2 ∧
        ContDiff ℝ (⊤ : ℕ∞) η₁ ∧
        (∀ x : ℝ, 0 ≤ η₁ x ∧ η₁ x ≤ 1) ∧
        (∀ x : ℝ, |x| ≤ 1 / 2 → η₁ x = 1) ∧
        (∀ x : ℝ, 3 / 4 ≤ |x| → η₁ x = 0) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry σ_inv) {p : ℝ × ℝ | |p.1| < (3 / 2) * δ₀} ∧
        (∀ c x : ℝ, |c| ≤ δ₀ → σ_inv c (x + c * η₁ x) = x) ∧
        (∀ c y : ℝ, |c| ≤ δ₀ → (σ_inv c y + c * η₁ (σ_inv c y)) = y) ∧
        (∀ c x : ℝ, 3 / 4 ≤ |x| → x + c * η₁ x = x) ∧
        (∀ c y : ℝ, |c| ≤ δ₀ → 3 / 4 ≤ |y| → σ_inv c y = y) ∧
        (∀ c x : ℝ, |c| ≤ δ₀ → |x| < 3 / 4 → |x + c * η₁ x| < 3 / 4) ∧
        (∀ c y : ℝ, |c| ≤ δ₀ → |y| < 3 / 4 → |σ_inv c y| < 3 / 4) := by
    let η₁ : ℝ → ℝ := fun x => Real.smoothTransition (4 * x + 3) * Real.smoothTransition (3 - 4 * x)
    have hst : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    have hη₁_smooth : ContDiff ℝ (⊤ : ℕ∞) η₁ :=
      (hst.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
        (hst.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
    have hη₁_bounds : ∀ x : ℝ, 0 ≤ η₁ x ∧ η₁ x ≤ 1 := fun x =>
      ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
       mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
         (Real.smoothTransition.le_one _)⟩
    have hη₁_one : ∀ x : ℝ, |x| ≤ 1 / 2 → η₁ x = 1 := by
      intro x hx
      rcases abs_le.mp hx with ⟨hlo, hhi⟩
      dsimp [η₁]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    have hη₁_zero : ∀ x : ℝ, 3 / 4 ≤ |x| → η₁ x = 0 := by
      intro x hx
      dsimp [η₁]
      rcases le_abs.mp hx with hpos | hneg
      · have hz : Real.smoothTransition (3 - 4 * x) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [hz, mul_zero]
      · have hz : Real.smoothTransition (4 * x + 3) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [hz, zero_mul]
    have hη₁_deriv_cont : Continuous (deriv η₁) := hη₁_smooth.continuous_deriv (by simp)
    obtain ⟨x_max, -, hx_max⟩ :=
      isCompact_Icc.exists_isMaxOn (_root_.Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
        (continuous_abs.comp hη₁_deriv_cont).continuousOn
    let M_η : ℝ := 1 + |deriv η₁ x_max|
    have hM_ge : 1 ≤ M_η := by
      dsimp [M_η]
      linarith [abs_nonneg (deriv η₁ x_max)]
    have hM_pos : 0 < M_η := by linarith
    have hη₁_deriv_le : ∀ x : ℝ, |deriv η₁ x| ≤ M_η := by
      intro x
      by_cases hx : x ∈ _root_.Set.Icc (-1 : ℝ) 1
      · have hle : |deriv η₁ x| ≤ |deriv η₁ x_max| := hx_max hx
        dsimp [M_η]
        linarith
      · have habs : 3 / 4 < |x| := by
          by_contra hle
          push_neg at hle
          have hx' : |x| ≤ 1 := by linarith
          exact hx (abs_le.mp hx')
        have hopen : IsOpen {z : ℝ | 3 / 4 < |z|} :=
          isOpen_lt continuous_const continuous_abs
        have hev : η₁ =ᶠ[nhds x] (fun _ : ℝ => (0 : ℝ)) :=
          Filter.eventuallyEq_of_mem (hopen.mem_nhds habs) (fun z hz => hη₁_zero z (le_of_lt hz))
        rw [hev.deriv_eq, deriv_const]
        simp only [abs_zero]
        linarith
    let δ₀ : ℝ := 1 / (2 * M_η)
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hδ₀_le : δ₀ ≤ 1 / 2 := by
      dsimp [δ₀]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    let shift : ℝ → ℝ → ℝ := fun c x => x + c * η₁ x
    have hshift_out : ∀ c x : ℝ, 3 / 4 ≤ |x| → shift c x = x := by
      intro c x hx
      simp [shift, hη₁_zero x hx]
    have hshift_hasDeriv : ∀ c x : ℝ, HasDerivAt (shift c) (1 + c * deriv η₁ x) x := by
      intro c x
      exact (hasDerivAt_id x).add (((hη₁_smooth.differentiable (by simp)) x).hasDerivAt.const_mul c)
    have hshift_deriv_gt : ∀ c : ℝ, |c| < (3 / 2) * δ₀ → ∀ x : ℝ, 1 / 4 < 1 + c * deriv η₁ x := by
      intro c hc x
      have hcM : |c| * M_η < 3 / 4 := by
        have h1 := mul_lt_mul_of_pos_right hc hM_pos
        have h2 : (3 / 2) * δ₀ * M_η = 3 / 4 := by
          dsimp [δ₀]
          field_simp [hM_pos.ne']
          ring
        rwa [h2] at h1
      have hprod : |c * deriv η₁ x| < 3 / 4 := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hη₁_deriv_le x) (abs_nonneg c)) hcM
      linarith [(abs_lt.mp hprod).1]
    have hshift_mono : ∀ c : ℝ, |c| < (3 / 2) * δ₀ → StrictMono (shift c) := by
      intro c hc
      refine strictMono_of_deriv_pos (fun x => ?_)
      rw [(hshift_hasDeriv c x).deriv]
      linarith [hshift_deriv_gt c hc x]
    have hshift_surj : ∀ c : ℝ, |c| < (3 / 2) * δ₀ → Function.Surjective (shift c) := by
      intro c hc y
      let B : ℝ := max (|y| + 1) 1
      have hB1 : 1 ≤ B := le_max_right _ _
      have hBy : |y| + 1 ≤ B := le_max_left _ _
      have hnegB : shift c (-B) = -B :=
        hshift_out c (-B) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      have hposB : shift c B = B :=
        hshift_out c B (by rw [abs_of_pos (by linarith)]; linarith)
      have hyIcc : y ∈ _root_.Set.Icc (shift c (-B)) (shift c B) := by
        rw [hnegB, hposB]
        exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
      have hcont : ContinuousOn (shift c) (_root_.Set.Icc (-B) B) :=
        (continuous_id.add (continuous_const.mul hη₁_smooth.continuous)).continuousOn
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -B ≤ B) hcont hyIcc
      exact ⟨x, hx⟩
    let σ_inv : ℝ → ℝ → ℝ := fun c y =>
      if h : |c| < (3 / 2) * δ₀ then Function.surjInv (hshift_surj c h) y else y
    have hσ_right_lt : ∀ c y : ℝ, |c| < (3 / 2) * δ₀ → shift c (σ_inv c y) = y := by
      intro c y hc
      dsimp [σ_inv]
      rw [dif_pos hc]
      exact Function.surjInv_eq (hshift_surj c hc) y
    have hσ_left_lt : ∀ c x : ℝ, |c| < (3 / 2) * δ₀ → σ_inv c (shift c x) = x := by
      intro c x hc
      exact (hshift_mono c hc).injective (hσ_right_lt c (shift c x) hc)
    have hc_lt_of_le : ∀ c : ℝ, |c| ≤ δ₀ → |c| < (3 / 2) * δ₀ := fun c hc => by linarith
    have hσ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry σ_inv)
        {p : ℝ × ℝ | |p.1| < (3 / 2) * δ₀} := by
      intro p₀ hp₀
      have hc₀ : |p₀.1| < (3 / 2) * δ₀ := hp₀
      let c₀ : ℝ := p₀.1
      let y₀ : ℝ := p₀.2
      let x₀ : ℝ := σ_inv c₀ y₀
      let q₀ : ℝ × ℝ := (c₀, x₀)
      let F_map : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + p.1 * η₁ p.2)
      have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F_map :=
        contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.mul (hη₁_smooth.comp contDiff_snd)))
      have hF_at : ContDiffAt ℝ (⊤ : ℕ∞) F_map q₀ := hF_smooth.contDiffAt
      have hF_q₀ : F_map q₀ = p₀ := by
        ext
        · rfl
        · exact hσ_right_lt c₀ y₀ hc₀
      let E₀ : ℝ := η₁ x₀
      let D₀ : ℝ := 1 + c₀ * deriv η₁ x₀
      have hD₀_pos : 1 / 4 < D₀ := hshift_deriv_gt c₀ hc₀ x₀
      have hD₀_ne : D₀ ≠ 0 := by linarith
      have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) q₀ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) q₀ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have hη_q₀ : HasFDerivAt (η₁ ∘ Prod.snd)
          (deriv η₁ x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) q₀ :=
        HasDerivAt.comp_hasFDerivAt q₀ (((hη₁_smooth.differentiable (by simp)) x₀).hasDerivAt) hsnd
      let L_fwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ +
            (c₀ • (deriv η₁ x₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) +
              E₀ • ContinuousLinearMap.fst ℝ ℝ ℝ))
      let L_bwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (D₀⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - E₀ • ContinuousLinearMap.fst ℝ ℝ ℝ))
      let eL : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
        { toLinearEquiv :=
            { toLinearMap := L_fwd.toLinearMap
              invFun := L_bwd
              left_inv := fun v => by
                have hD₀' : 1 + c₀ * deriv η₁ x₀ ≠ 0 := hD₀_ne
                ext
                · rfl
                · simp [L_fwd, L_bwd, D₀, E₀]
                  field_simp [hD₀']
                  ring
              right_inv := fun w => by
                have hD₀' : 1 + c₀ * deriv η₁ x₀ ≠ 0 := hD₀_ne
                ext
                · rfl
                · simp [L_fwd, L_bwd, D₀, E₀]
                  field_simp [hD₀']
                  ring }
          continuous_toFun := L_fwd.continuous
          continuous_invFun := L_bwd.continuous }
      have hF_fderiv : HasFDerivAt F_map (eL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q₀ :=
        hfst.prodMk (hsnd.add (hfst.mul hη_q₀))
      have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
      let φ := ContDiffAt.toOpenPartialHomeomorph F_map hF_at hF_fderiv hn
      have hφ_coe : (φ : ℝ × ℝ → ℝ × ℝ) = F_map :=
        hF_at.toOpenPartialHomeomorph_coe hF_fderiv hn
      have hq₀_src : q₀ ∈ φ.source :=
        hF_at.mem_toOpenPartialHomeomorph_source hF_fderiv hn
      have hφ_q₀ : φ q₀ = p₀ := by rw [hφ_coe]; exact hF_q₀
      have hp₀_tgt : p₀ ∈ φ.target := hφ_q₀ ▸ φ.map_source hq₀_src
      have hφ_symm_p₀ : φ.symm p₀ = q₀ := by rw [← hφ_q₀]; exact φ.left_inv hq₀_src
      have hφ_symm_diff : ContDiffAt ℝ (⊤ : ℕ∞) φ.symm p₀ :=
        φ.contDiffAt_symm hp₀_tgt
          (by rw [hφ_symm_p₀, hφ_coe]; exact hF_fderiv)
          (by rw [hφ_symm_p₀, hφ_coe]; exact hF_at)
      have hcomp_diff : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => (φ.symm p).2) p₀ :=
        contDiff_snd.contDiffAt.comp p₀ hφ_symm_diff
      have hU_open : IsOpen {p : ℝ × ℝ | |p.1| < (3 / 2) * δ₀} :=
        isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
      have hev : Function.uncurry σ_inv =ᶠ[nhds p₀] (fun p => (φ.symm p).2) := by
        filter_upwards [φ.open_target.mem_nhds hp₀_tgt, hU_open.mem_nhds hp₀] with p hp_tgt hp_U
        have h_eq : F_map (φ.symm p) = p := by rw [← hφ_coe]; exact φ.right_inv hp_tgt
        have h1 : (φ.symm p).1 = p.1 := by simpa [F_map] using congr_arg Prod.fst h_eq
        have h2 : shift (φ.symm p).1 (φ.symm p).2 = p.2 := by
          simpa [F_map, shift] using congr_arg Prod.snd h_eq
        rw [h1] at h2
        have h3 := congr_arg (σ_inv p.1) h2
        rw [hσ_left_lt p.1 (φ.symm p).2 hp_U] at h3
        exact h3.symm
      exact (hcomp_diff.congr_of_eventuallyEq hev).contDiffWithinAt
    refine ⟨η₁, δ₀, σ_inv, hδ₀_pos, hδ₀_le, hη₁_smooth, hη₁_bounds, hη₁_one, hη₁_zero,
      hσ_smooth, ?_, ?_, hshift_out, ?_, ?_, ?_⟩
    · intro c x hc
      exact hσ_left_lt c x (hc_lt_of_le c hc)
    · intro c y hc
      exact hσ_right_lt c y (hc_lt_of_le c hc)
    · intro c y hc hy
      have hlt := hc_lt_of_le c hc
      calc σ_inv c y = σ_inv c (shift c y) := by rw [hshift_out c y hy]
        _ = y := hσ_left_lt c y hlt
    · intro c x hc hx
      have hlt := hc_lt_of_le c hc
      rcases abs_lt.mp hx with ⟨hlo, hhi⟩
      have hneg : shift c (-(3 / 4)) = -(3 / 4) := hshift_out c (-(3 / 4)) (by norm_num)
      have hpos : shift c (3 / 4) = 3 / 4 := hshift_out c (3 / 4) (by norm_num)
      have h1 := (hshift_mono c hlt) hlo
      have h2 := (hshift_mono c hlt) hhi
      exact abs_lt.mpr ⟨by linarith [h1, hneg], by linarith [h2, hpos]⟩
    · intro c y hc hy
      have hlt := hc_lt_of_le c hc
      rcases abs_lt.mp hy with ⟨hlo, hhi⟩
      have hneg : shift c (-(3 / 4)) = -(3 / 4) := hshift_out c (-(3 / 4)) (by norm_num)
      have hpos : shift c (3 / 4) = 3 / 4 := hshift_out c (3 / 4) (by norm_num)
      have heq : shift c (σ_inv c y) = y := hσ_right_lt c y hlt
      exact abs_lt.mpr
        ⟨(hshift_mono c hlt).lt_iff_lt.mp (by linarith),
         (hshift_mono c hlt).lt_iff_lt.mp (by linarith)⟩
  obtain ⟨η₁, δ₀, σ_inv, hδ₀_pos, hδ₀_le, hη₁_smooth, hη₁_bounds, hη₁_one, hη₁_zero,
    hσ_smooth, hσ_left, hσ_right, hshift_out, hσ_out, hshift_in, hσ_in⟩ := hs1
  have hs2 : ∀ (ξ : ℝ → ℝ × ℝ), (∀ θ : ℝ, ξ (θ + 2 * Real.pi) = ξ θ) →
      (ContDiff ℝ (⊤ : ℕ∞) ξ →
        ContDiffOn ℝ (⊤ : ℕ∞) (liftCircle ξ) {u : R3 | 0 < u 0 ^ 2 + u 1 ^ 2}) ∧
      (Continuous ξ →
        ContinuousOn (liftCircle ξ) {u : R3 | 0 < u 0 ^ 2 + u 1 ^ 2}) ∧
      (∀ u : R3, ∀ c z : ℝ, 0 < c →
        liftCircle ξ (BraidClosure.mkR3 (c * u 0) (c * u 1) z) = liftCircle ξ u) ∧
      (∀ θ : ℝ, liftCircle ξ (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) = ξ θ) := by
    intro ξ hξ_per
    have hCoord_smooth : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun u : R3 => u i) := fun i =>
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp (EuclideanSpace.equiv (Fin 3) ℝ).contDiff
    have hCoord_cont : ∀ i : Fin 3, Continuous (fun u : R3 => u i) := fun i =>
      (hCoord_smooth i).continuous
    let U₀ : Set R3 := {u : R3 | 0 < u 0 ^ 2 + u 1 ^ 2}
    let U_pos : Set R3 := {u : R3 | 0 < u 0} ∪ {u : R3 | u 1 ≠ 0}
    let U_neg : Set R3 := {u : R3 | u 0 < 0}
    have hU_pos_open : IsOpen U_pos :=
      (isOpen_lt continuous_const (hCoord_cont 0)).union
        (isOpen_ne_fun (hCoord_cont 1) continuous_const)
    have hU_neg_open : IsOpen U_neg := isOpen_lt (hCoord_cont 0) continuous_const
    have hU_pos_sub : U_pos ⊆ U₀ := by
      intro u hu
      show 0 < u 0 ^ 2 + u 1 ^ 2
      rcases hu with h0 | h1
      · change 0 < u 0 at h0; positivity
      · change u 1 ≠ 0 at h1; have : 0 < u 1 ^ 2 := sq_pos_of_ne_zero h1; positivity
    have hU_neg_sub : U_neg ⊆ U₀ := by
      intro u hu
      show 0 < u 0 ^ 2 + u 1 ^ 2
      change u 0 < 0 at hu
      have : 0 < u 0 ^ 2 := sq_pos_of_neg hu
      positivity
    have hU_cover : ∀ u ∈ U₀, u ∈ U_pos ∨ u ∈ U_neg := by
      intro u hu
      by_cases h0 : u 0 < 0
      · exact Or.inr h0
      · push_neg at h0
        rcases lt_or_eq_of_le h0 with hgt | heq
        · exact Or.inl (Or.inl hgt)
        · refine Or.inl (Or.inr fun h1 => ?_)
          have hsq : u 0 ^ 2 + u 1 ^ 2 = 0 := by rw [← heq, h1]; ring
          exact (ne_of_gt hu) hsq
    have hrho_nonneg : ∀ u : R3, 0 ≤ torusRho u := fun u => Real.sqrt_nonneg _
    have hrho_sq : ∀ u : R3, torusRho u ^ 2 = u 0 ^ 2 + u 1 ^ 2 := fun u =>
      Real.sq_sqrt (by positivity)
    have hden_pos : ∀ u ∈ U_pos, 0 < torusRho u + u 0 := by
      intro u hu
      have habs : |u 0| ≤ torusRho u := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hge : 0 ≤ torusRho u + u 0 := by linarith [neg_abs_le (u 0)]
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact hlt
      · exfalso
        have hrho_eq : torusRho u = -u 0 := by linarith
        have hu0_le : u 0 ≤ 0 := by linarith [hrho_nonneg u]
        have hu1_sq : u 1 ^ 2 = 0 := by
          have hsq := hrho_sq u
          rw [hrho_eq] at hsq
          nlinarith
        have hu1_zero : u 1 = 0 := sq_eq_zero_iff.mp hu1_sq
        rcases hu with hgt | hne
        · change 0 < u 0 at hgt; linarith
        · exact hne hu1_zero
    have hden_neg : ∀ u ∈ U_neg, 0 < torusRho u - u 0 := by
      intro u hu
      change u 0 < 0 at hu
      linarith [hrho_nonneg u]
    let θ_pos : R3 → ℝ := fun u => 2 * Real.arctan (u 1 / (torusRho u + u 0))
    let θ_neg : R3 → ℝ := fun u => Real.pi - 2 * Real.arctan (u 1 / (torusRho u - u 0))
    have hrho_smoothAt : ∀ u ∈ U₀, ContDiffAt ℝ (⊤ : ℕ∞) torusRho u := by
      intro u hu
      exact (Real.contDiffAt_sqrt (ne_of_gt hu)).comp u
        ((((hCoord_smooth 0).pow 2).add ((hCoord_smooth 1).pow 2)).contDiffAt)
    have hθ_pos_smoothAt : ∀ u ∈ U_pos, ContDiffAt ℝ (⊤ : ℕ∞) θ_pos u := by
      intro u hu
      exact contDiffAt_const.mul
        (Real.contDiff_arctan.contDiffAt.comp u
          ((hCoord_smooth 1).contDiffAt.div
            ((hrho_smoothAt u (hU_pos_sub hu)).add (hCoord_smooth 0).contDiffAt)
            (ne_of_gt (hden_pos u hu))))
    have hθ_neg_smoothAt : ∀ u ∈ U_neg, ContDiffAt ℝ (⊤ : ℕ∞) θ_neg u := by
      intro u hu
      exact contDiffAt_const.sub
        (contDiffAt_const.mul
          (Real.contDiff_arctan.contDiffAt.comp u
            ((hCoord_smooth 1).contDiffAt.div
              ((hrho_smoothAt u (hU_neg_sub hu)).sub (hCoord_smooth 0).contDiffAt)
              (ne_of_gt (hden_neg u hu)))))
    have hbranch_neg : ∀ u ∈ U_neg, liftCircle ξ u = ξ (θ_neg u) := by
      intro u hu
      change u 0 < 0 at hu
      unfold liftCircle
      rw [if_neg (not_le.mpr hu)]
    have hbranch_pos : ∀ u ∈ U_pos, liftCircle ξ u = ξ (θ_pos u) := by
      intro u hu
      unfold liftCircle
      by_cases h0 : 0 ≤ u 0
      · rw [if_pos h0]
      · rw [if_neg h0]
        have hu0_neg : u 0 < 0 := lt_of_not_ge h0
        have hu1_ne : u 1 ≠ 0 := by
          rcases hu with hgt | hne
          · change 0 < u 0 at hgt; linarith
          · exact hne
        have hd1 : 0 < torusRho u + u 0 := hden_pos u hu
        have hd2 : 0 < torusRho u - u 0 := hden_neg u hu0_neg
        have hprod : (torusRho u + u 0) * (torusRho u - u 0) = u 1 ^ 2 := by
          calc (torusRho u + u 0) * (torusRho u - u 0)
              = torusRho u ^ 2 - u 0 ^ 2 := by ring
            _ = u 0 ^ 2 + u 1 ^ 2 - u 0 ^ 2 := by rw [hrho_sq]
            _ = u 1 ^ 2 := by ring
        let A : ℝ := u 1 / (torusRho u + u 0)
        let B : ℝ := u 1 / (torusRho u - u 0)
        have hB_inv : B = A⁻¹ := by
          dsimp [A, B]
          rw [inv_div, div_eq_div_iff hd2.ne' hu1_ne]
          nlinarith [hprod]
        change ξ (Real.pi - 2 * Real.arctan B) = ξ (2 * Real.arctan A)
        rcases lt_trichotomy (u 1) 0 with h1_neg | h1_zero | h1_pos
        · have hA_neg : A < 0 := div_neg_of_neg_of_pos h1_neg hd1
          rw [hB_inv, Real.arctan_inv_of_neg hA_neg]
          have harg : Real.pi - 2 * (-(Real.pi / 2) - Real.arctan A) =
              2 * Real.arctan A + 2 * Real.pi := by ring
          rw [harg, hξ_per]
        · exact (hu1_ne h1_zero).elim
        · have hA_pos : 0 < A := div_pos h1_pos hd1
          rw [hB_inv, Real.arctan_inv_of_pos hA_pos]
          congr 1
          ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hξ_sm u hu
      rcases hU_cover u hu with hpos | hneg
      · have hev : liftCircle ξ =ᶠ[nhds u] (fun v => ξ (θ_pos v)) :=
          Filter.eventuallyEq_of_mem (hU_pos_open.mem_nhds hpos) hbranch_pos
        exact ((hξ_sm.contDiffAt.comp u (hθ_pos_smoothAt u hpos)).congr_of_eventuallyEq hev).contDiffWithinAt
      · have hev : liftCircle ξ =ᶠ[nhds u] (fun v => ξ (θ_neg v)) :=
          Filter.eventuallyEq_of_mem (hU_neg_open.mem_nhds hneg) hbranch_neg
        exact ((hξ_sm.contDiffAt.comp u (hθ_neg_smoothAt u hneg)).congr_of_eventuallyEq hev).contDiffWithinAt
    · intro hξ_cont u hu
      rcases hU_cover u hu with hpos | hneg
      · have hev : (fun v => ξ (θ_pos v)) =ᶠ[nhds u] liftCircle ξ :=
          Filter.eventuallyEq_of_mem (hU_pos_open.mem_nhds hpos) (fun v hv => (hbranch_pos v hv).symm)
        exact ((hξ_cont.continuousAt.comp (hθ_pos_smoothAt u hpos).continuousAt).congr hev).continuousWithinAt
      · have hev : (fun v => ξ (θ_neg v)) =ᶠ[nhds u] liftCircle ξ :=
          Filter.eventuallyEq_of_mem (hU_neg_open.mem_nhds hneg) (fun v hv => (hbranch_neg v hv).symm)
        exact ((hξ_cont.continuousAt.comp (hθ_neg_smoothAt u hneg).continuousAt).congr hev).continuousWithinAt
    · intro u c z hc
      let u' := BraidClosure.mkR3 (c * u 0) (c * u 1) z
      have hu'0 : u' 0 = c * u 0 := rfl
      have hu'1 : u' 1 = c * u 1 := rfl
      have hrho' : torusRho u' = c * torusRho u := by
        unfold torusRho
        rw [hu'0, hu'1, show (c * u 0) ^ 2 + (c * u 1) ^ 2 = c ^ 2 * (u 0 ^ 2 + u 1 ^ 2) by ring,
            Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      unfold liftCircle
      rw [hu'0, hu'1, hrho']
      by_cases h0 : 0 ≤ u 0
      · rw [if_pos (mul_nonneg hc.le h0), if_pos h0,
            show c * torusRho u + c * u 0 = c * (torusRho u + u 0) by ring,
            mul_div_mul_left _ _ hc.ne']
      · have h0' : ¬(0 ≤ c * u 0) := fun h => h0 (nonneg_of_mul_nonneg_right h hc)
        rw [if_neg h0', if_neg h0,
            show c * torusRho u - c * u 0 = c * (torusRho u - u 0) by ring,
            mul_div_mul_left _ _ hc.ne']
    · have hξ_int : ∀ θ : ℝ, ∀ k : ℤ, ξ (θ + (k : ℝ) * (2 * Real.pi)) = ξ θ := by
        intro θ k
        induction k using Int.induction_on with
        | zero => simp
        | succ m ih =>
          push_cast at ih ⊢
          rw [show θ + ((m : ℝ) + 1) * (2 * Real.pi) =
                (θ + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring,
              hξ_per, ih]
        | pred m ih =>
          push_cast at ih ⊢
          rw [← hξ_per (θ + (-(m : ℝ) - 1) * (2 * Real.pi)),
              show (θ + (-(m : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
                θ + -(m : ℝ) * (2 * Real.pi) by ring, ih]
      intro θ
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      let k : ℤ := Int.floor ((θ + Real.pi) / (2 * Real.pi))
      let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hθ_eq : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
      have hk_le : (k : ℝ) * (2 * Real.pi) ≤ θ + Real.pi :=
        (le_div_iff₀ h2pi_pos).mp (Int.floor_le _)
      have hk_lt : θ + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi)))
      have hθ₀_lo : -Real.pi ≤ θ₀ := by dsimp [θ₀]; linarith
      have hθ₀_hi : θ₀ < Real.pi := by dsimp [θ₀]; linarith
      rw [hθ_eq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, hξ_int θ₀ k]
      let u₀ : R3 := BraidClosure.mkR3 (Real.cos θ₀) (Real.sin θ₀) 0
      have hu₀0 : u₀ 0 = Real.cos θ₀ := rfl
      have hu₀1 : u₀ 1 = Real.sin θ₀ := rfl
      have hrho₀ : torusRho u₀ = 1 := by
        unfold torusRho
        rw [hu₀0, hu₀1, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      rcases eq_or_lt_of_le hθ₀_lo with heq | hgt
      · change liftCircle ξ u₀ = ξ θ₀
        unfold liftCircle
        rw [hu₀0, hu₀1, hrho₀, ← heq, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]
        rw [if_neg (by norm_num : ¬(0 : ℝ) ≤ -1)]
        simp only [neg_zero, zero_div, Real.arctan_zero, mul_zero, sub_zero]
        have hper := hξ_per (-Real.pi)
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
        exact hper
      · have hhalf_lo : -(Real.pi / 2) < θ₀ / 2 := by linarith
        have hhalf_hi : θ₀ / 2 < Real.pi / 2 := by linarith
        have hcos_half : 0 < Real.cos (θ₀ / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨hhalf_lo, hhalf_hi⟩
        have h1_add_cos : 1 + Real.cos θ₀ = 2 * Real.cos (θ₀ / 2) ^ 2 := by
          have hc2 := Real.cos_two_mul (θ₀ / 2)
          rw [show 2 * (θ₀ / 2) = θ₀ by ring] at hc2
          linarith
        have hsin_two : Real.sin θ₀ = 2 * Real.sin (θ₀ / 2) * Real.cos (θ₀ / 2) := by
          have hs2 := Real.sin_two_mul (θ₀ / 2)
          rw [show 2 * (θ₀ / 2) = θ₀ by ring] at hs2
          exact hs2
        have hpos_mem : u₀ ∈ U_pos := by
          by_cases hc_pos : 0 < Real.cos θ₀
          · exact Or.inl hc_pos
          · push_neg at hc_pos
            refine Or.inr (fun hs_zero => ?_)
            have hs_sin : Real.sin θ₀ = 0 := by rwa [hu₀1] at hs_zero
            have hcs := Real.cos_sq_add_sin_sq θ₀
            rw [hs_sin] at hcs
            have hc_m1 : Real.cos θ₀ = -1 := by nlinarith
            have : 0 < 1 + Real.cos θ₀ := by rw [h1_add_cos]; positivity
            linarith
        change liftCircle ξ u₀ = ξ θ₀
        rw [hbranch_pos u₀ hpos_mem]
        dsimp [θ_pos]
        rw [hu₀0, hu₀1, hrho₀, h1_add_cos, hsin_two]
        have hdiv : 2 * Real.sin (θ₀ / 2) * Real.cos (θ₀ / 2) / (2 * Real.cos (θ₀ / 2) ^ 2) =
            Real.tan (θ₀ / 2) := by
          rw [Real.tan_eq_sin_div_cos]
          field_simp [hcos_half.ne']
        rw [hdiv, Real.arctan_tan hhalf_lo hhalf_hi, show 2 * (θ₀ / 2) = θ₀ by ring]
  have hs3 : ∀ (C_core : Set R3) (G G_inv : ℝ → R3 → R3),
      IsCompact C_core →
      C_core ⊆ Φ.source →
      (∀ t : ℝ, ∀ u ∈ Φ.source, G t u ∈ Φ.source) →
      (∀ t : ℝ, ∀ u ∈ Φ.source, G_inv t u ∈ Φ.source) →
      (∀ t : ℝ, ∀ u ∈ Φ.source, G_inv t (G t u) = u) →
      (∀ t : ℝ, ∀ u ∈ Φ.source, G t (G_inv t u) = u) →
      (∀ u ∈ Φ.source, G 0 u = u) →
      (∀ t : ℝ, ∀ u ∈ Φ.source, u ∉ C_core → G t u = u) →
      (∀ t : ℝ, ∀ u ∈ Φ.source, u ∉ C_core → G_inv t u = u) →
      (ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G) (_root_.Set.univ ×ˢ Φ.source) →
        ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G_inv) (_root_.Set.univ ×ˢ Φ.source) →
        ∃ H_iso : AmbientIsotopy, ∀ A : Set R3, A ⊆ Φ.source →
          H_iso.H 1 '' (Φ '' A) = Φ '' (G 1 '' A)) ∧
      (ContinuousOn (Function.uncurry G) (_root_.Set.univ ×ˢ Φ.source) →
        ContinuousOn (Function.uncurry G_inv) (_root_.Set.univ ×ˢ Φ.source) →
        ∃ H_top : TopAmbientIsotopy, ∀ A : Set R3, A ⊆ Φ.source →
          H_top.H 1 '' (Φ '' A) = Φ '' (G 1 '' A)) := by
    intro C_core G G_inv hC_compact hC_sub hG_maps hGinv_maps hG_left hG_right hG_zero
      hG_supp hGinv_supp
    let conjMap : (ℝ → R3 → R3) → ℝ → R3 → R3 := fun F t p =>
      @ite R3 (p ∈ Φ.target) (Classical.propDecidable _) (Φ (F t (Φ.symm p))) p
    have h_conj_inv : ∀ (F₁ F₂ : ℝ → R3 → R3),
        (∀ t : ℝ, ∀ u ∈ Φ.source, F₁ t u ∈ Φ.source) →
        (∀ t : ℝ, ∀ u ∈ Φ.source, F₂ t (F₁ t u) = u) →
        ∀ t : ℝ, ∀ p : R3, conjMap F₂ t (conjMap F₁ t p) = p := by
      intro F₁ F₂ hF₁_m hF_inv t p
      dsimp [conjMap]
      by_cases hp : p ∈ Φ.target
      · have hu : Φ.symm p ∈ Φ.source := Φ.map_target hp
        have hF1u : F₁ t (Φ.symm p) ∈ Φ.source := hF₁_m t (Φ.symm p) hu
        have hΦF1u : Φ (F₁ t (Φ.symm p)) ∈ Φ.target := Φ.map_source hF1u
        rw [if_pos hp, if_pos hΦF1u, Φ.left_inv hF1u, hF_inv t (Φ.symm p) hu, Φ.right_inv hp]
      · rw [if_neg hp, if_neg hp]
    have h_start : conjMap G 0 = id := by
      funext p
      dsimp [conjMap]
      by_cases hp : p ∈ Φ.target
      · rw [if_pos hp, hG_zero (Φ.symm p) (Φ.map_target hp), Φ.right_inv hp]
      · rw [if_neg hp]
    have h_img : ∀ A : Set R3, A ⊆ Φ.source →
        conjMap G 1 '' (Φ '' A) = Φ '' (G 1 '' A) := by
      intro A hA
      rw [_root_.Set.image_image, _root_.Set.image_image]
      refine _root_.Set.image_congr (fun a ha => ?_)
      have ha_src : a ∈ Φ.source := hA ha
      dsimp [conjMap]
      rw [if_pos (Φ.map_source ha_src), Φ.left_inv ha_src]
    let K_core : Set R3 := Φ '' C_core
    have hK_compact : IsCompact K_core :=
      hC_compact.image_of_continuousOn (Φ.continuousOn.mono hC_sub)
    have hK_closed : IsClosed K_core := hK_compact.isClosed
    have hK_sub : K_core ⊆ Φ.target := by
      rw [← Φ.image_source_eq_target]
      exact _root_.Set.image_mono hC_sub
    let W₁ : Set (ℝ × R3) := _root_.Set.univ ×ˢ Φ.target
    let W₂ : Set (ℝ × R3) := _root_.Set.univ ×ˢ K_coreᶜ
    have hW₁_open : IsOpen W₁ := isOpen_univ.prod Φ.open_target
    have hW₂_open : IsOpen W₂ := isOpen_univ.prod hK_closed.isOpen_compl
    let inner : ℝ × R3 → ℝ × R3 := fun q => (q.1, Φ.symm q.2)
    have h_inner_maps : _root_.Set.MapsTo inner W₁ (_root_.Set.univ ×ˢ Φ.source) :=
      fun q hq => ⟨trivial, Φ.map_target hq.2⟩
    have h_eq_W₁ : ∀ (F : ℝ → R3 → R3), ∀ q ∈ W₁,
        Function.uncurry (conjMap F) q = Φ (Function.uncurry F (inner q)) := by
      intro F q hq
      dsimp [Function.uncurry, conjMap, inner]
      rw [if_pos hq.2]
    have h_eq_W₂ : ∀ (F : ℝ → R3 → R3),
        (∀ t : ℝ, ∀ u ∈ Φ.source, u ∉ C_core → F t u = u) →
        ∀ q ∈ W₂, Function.uncurry (conjMap F) q = q.2 := by
      intro F hF_s q hq
      dsimp [Function.uncurry, conjMap]
      by_cases hp : q.2 ∈ Φ.target
      · rw [if_pos hp]
        have hnotC : Φ.symm q.2 ∉ C_core := fun hc =>
          hq.2 ⟨Φ.symm q.2, hc, Φ.right_inv hp⟩
        rw [hF_s q.1 (Φ.symm q.2) (Φ.map_target hp) hnotC, Φ.right_inv hp]
      · rw [if_neg hp]
    have h_smooth_glue :
        ∀ (F : ℝ → R3 → R3),
          (∀ t : ℝ, ∀ u ∈ Φ.source, F t u ∈ Φ.source) →
          (∀ t : ℝ, ∀ u ∈ Φ.source, u ∉ C_core → F t u = u) →
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) (_root_.Set.univ ×ˢ Φ.source) →
          ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (conjMap F)) := by
      intro F hF_m hF_s hF_d
      rw [contDiff_iff_contDiffAt]
      intro q₀
      by_cases hp₀ : q₀.2 ∈ Φ.target
      · have hq₀ : q₀ ∈ W₁ := ⟨trivial, hp₀⟩
        have h_in_d : ContDiffOn ℝ (⊤ : ℕ∞) inner W₁ :=
          contDiff_fst.contDiffOn.prodMk
            (hΦ_symm_diff.comp contDiff_snd.contDiffOn (fun q hq => hq.2))
        have h_mid_d : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Function.uncurry F (inner q)) W₁ :=
          hF_d.comp h_in_d h_inner_maps
        have h_mid_m : _root_.Set.MapsTo (fun q => Function.uncurry F (inner q)) W₁ Φ.source :=
          fun q hq => hF_m q.1 (Φ.symm q.2) (Φ.map_target hq.2)
        have h_comp_d : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Φ (Function.uncurry F (inner q))) W₁ :=
          hΦ_diff.comp h_mid_d h_mid_m
        exact (h_comp_d.contDiffAt (hW₁_open.mem_nhds hq₀)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hW₁_open.mem_nhds hq₀) (h_eq_W₁ F))
      · have hq₀ : q₀ ∈ W₂ := ⟨trivial, fun hK => hp₀ (hK_sub hK)⟩
        exact contDiff_snd.contDiffAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hW₂_open.mem_nhds hq₀) (h_eq_W₂ F hF_s))
    have h_cont_glue :
        ∀ (F : ℝ → R3 → R3),
          (∀ t : ℝ, ∀ u ∈ Φ.source, F t u ∈ Φ.source) →
          (∀ t : ℝ, ∀ u ∈ Φ.source, u ∉ C_core → F t u = u) →
          ContinuousOn (Function.uncurry F) (_root_.Set.univ ×ˢ Φ.source) →
          Continuous (Function.uncurry (conjMap F)) := by
      intro F hF_m hF_s hF_c
      rw [continuous_iff_continuousAt]
      intro q₀
      by_cases hp₀ : q₀.2 ∈ Φ.target
      · have hq₀ : q₀ ∈ W₁ := ⟨trivial, hp₀⟩
        have h_in_c : ContinuousOn inner W₁ :=
          continuous_fst.continuousOn.prodMk
            (Φ.continuousOn_symm.comp continuous_snd.continuousOn (fun q hq => hq.2))
        have h_mid_c : ContinuousOn (fun q => Function.uncurry F (inner q)) W₁ :=
          hF_c.comp h_in_c h_inner_maps
        have h_mid_m : _root_.Set.MapsTo (fun q => Function.uncurry F (inner q)) W₁ Φ.source :=
          fun q hq => hF_m q.1 (Φ.symm q.2) (Φ.map_target hq.2)
        have h_comp_c : ContinuousOn (fun q => Φ (Function.uncurry F (inner q))) W₁ :=
          Φ.continuousOn.comp h_mid_c h_mid_m
        exact (h_comp_c.continuousAt (hW₁_open.mem_nhds hq₀)).congr
          (Filter.eventuallyEq_of_mem (hW₁_open.mem_nhds hq₀) (fun q hq => (h_eq_W₁ F q hq).symm))
      · have hq₀ : q₀ ∈ W₂ := ⟨trivial, fun hK => hp₀ (hK_sub hK)⟩
        exact continuous_snd.continuousAt.congr
          (Filter.eventuallyEq_of_mem (hW₂_open.mem_nhds hq₀) (fun q hq => (h_eq_W₂ F hF_s q hq).symm))
    refine ⟨?_, ?_⟩
    · intro hG_d hGinv_d
      exact ⟨{
        H := conjMap G
        Hinv := conjMap G_inv
        smooth := h_smooth_glue G hG_maps hG_supp hG_d
        smooth_inv := h_smooth_glue G_inv hGinv_maps hGinv_supp hGinv_d
        inv_left := h_conj_inv G G_inv hG_maps hG_left
        inv_right := h_conj_inv G_inv G hGinv_maps hG_right
        start := h_start
      }, h_img⟩
    · intro hG_c hGinv_c
      exact ⟨{
        H := conjMap G
        Hinv := conjMap G_inv
        continuous := h_cont_glue G hG_maps hG_supp hG_c
        continuous_inv := h_cont_glue G_inv hGinv_maps hGinv_supp hGinv_c
        inv_left := h_conj_inv G G_inv hG_maps hG_left
        inv_right := h_conj_inv G_inv G hGinv_maps hG_right
        start := h_start
      }, h_img⟩
  have hs4 : ∀ (ξ : ℝ → ℝ × ℝ),
      (∀ θ : ℝ, |(ξ θ).1| ≤ δ₀ * (r₀ / 2) ∧ |(ξ θ).2| ≤ δ₀ * (r₀ / 2)) →
      (∀ u : R3, ∀ c z : ℝ, 0 < c →
        liftCircle ξ (BraidClosure.mkR3 (c * u 0) (c * u 1) z) = liftCircle ξ u) →
      (∀ θ : ℝ, liftCircle ξ (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) = ξ θ) →
      stdUnitCircle ⊆ solidTorus r₀ ∧
      ∃ C_core : Set R3, ∃ G G_inv : ℝ → R3 → R3,
        IsCompact C_core ∧
        C_core ⊆ solidTorus r₀ ∧
        (∀ t : ℝ, ∀ u ∈ solidTorus r₀, G t u ∈ solidTorus r₀) ∧
        (∀ t : ℝ, ∀ u ∈ solidTorus r₀, G_inv t u ∈ solidTorus r₀) ∧
        (∀ t : ℝ, ∀ u ∈ solidTorus r₀, G_inv t (G t u) = u) ∧
        (∀ t : ℝ, ∀ u ∈ solidTorus r₀, G t (G_inv t u) = u) ∧
        (∀ u ∈ solidTorus r₀, G 0 u = u) ∧
        (∀ t : ℝ, ∀ u ∈ solidTorus r₀, u ∉ C_core → G t u = u) ∧
        (∀ t : ℝ, ∀ u ∈ solidTorus r₀, u ∉ C_core → G_inv t u = u) ∧
        G 1 '' stdUnitCircle = torusSectionSet ξ ∧
        (ContDiffOn ℝ (⊤ : ℕ∞) (liftCircle ξ) {u : R3 | 0 < u 0 ^ 2 + u 1 ^ 2} →
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G) (_root_.Set.univ ×ˢ solidTorus r₀) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G_inv) (_root_.Set.univ ×ˢ solidTorus r₀)) ∧
        (ContinuousOn (liftCircle ξ) {u : R3 | 0 < u 0 ^ 2 + u 1 ^ 2} →
          ContinuousOn (Function.uncurry G) (_root_.Set.univ ×ˢ solidTorus r₀) ∧
          ContinuousOn (Function.uncurry G_inv) (_root_.Set.univ ×ˢ solidTorus r₀)) := by
    intro ξ hξ_bound hlift_scale hlift_unit
    let R : ℝ := r₀ / 2
    have hR_pos : 0 < R := by dsimp [R]; linarith
    have hR_ne : R ≠ 0 := hR_pos.ne'
    let shift : ℝ → ℝ → ℝ := fun c x => x + c * η₁ x
    have hσ_zero : ∀ y : ℝ, σ_inv 0 y = y := by
      intro y
      have h := hσ_left 0 y (by simpa using hδ₀_pos.le)
      simpa using h
    have hCoord_smooth : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun u : R3 => u i) := fun i =>
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp (EuclideanSpace.equiv (Fin 3) ℝ).contDiff
    have hCoord_cont : ∀ i : Fin 3, Continuous (fun u : R3 => u i) := fun i =>
      (hCoord_smooth i).continuous
    have hmk_id : ∀ u : R3, BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
      intro u
      apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
      funext i
      fin_cases i <;> rfl
    have hMkR3_eq : ∀ (f₀ f₁ f₂ : ℝ × R3 → ℝ),
        (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) =
        (⇑(EuclideanSpace.equiv (Fin 3) ℝ).symm) ∘
          (fun a (i : Fin 3) => if i.val = 0 then f₀ a else if i.val = 1 then f₁ a else f₂ a) := by
      intro f₀ f₁ f₂
      funext a
      apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
      funext i
      fin_cases i <;> simp [BraidClosure.mkR3]
    have hMkR3_smoothOn : ∀ {f₀ f₁ f₂ : ℝ × R3 → ℝ} {S : Set (ℝ × R3)},
        ContDiffOn ℝ (⊤ : ℕ∞) f₀ S →
        ContDiffOn ℝ (⊤ : ℕ∞) f₁ S →
        ContDiffOn ℝ (⊤ : ℕ∞) f₂ S →
        ContDiffOn ℝ (⊤ : ℕ∞) (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) S := by
      intro f₀ f₁ f₂ S hf₀ hf₁ hf₂
      rw [hMkR3_eq f₀ f₁ f₂]
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr fun i => ?_)
      fin_cases i <;> simp [hf₀, hf₁, hf₂]
    have hMkR3_contOn : ∀ {f₀ f₁ f₂ : ℝ × R3 → ℝ} {S : Set (ℝ × R3)},
        ContinuousOn f₀ S →
        ContinuousOn f₁ S →
        ContinuousOn f₂ S →
        ContinuousOn (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) S := by
      intro f₀ f₁ f₂ S hf₀ hf₁ hf₂
      rw [hMkR3_eq f₀ f₁ f₂]
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i => ?_)
      fin_cases i <;> simp [hf₀, hf₁, hf₂]
    have hStdSub : stdUnitCircle ⊆ solidTorus r₀ := by
      rintro _ ⟨θ, rfl⟩
      let uθ := BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0
      have hu0 : uθ 0 = Real.cos θ := rfl
      have hu1 : uθ 1 = Real.sin θ := rfl
      have hu2 : uθ 2 = 0 := rfl
      have hrho : torusRho uθ = 1 := by
        unfold torusRho; rw [hu0, hu1, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      refine ⟨?_, ?_⟩
      · show 1 / 4 < uθ 0 ^ 2 + uθ 1 ^ 2
        rw [hu0, hu1, Real.cos_sq_add_sin_sq]; norm_num
      · show (torusRho uθ - 1) ^ 2 + uθ 2 ^ 2 < r₀ ^ 2
        rw [hrho, hu2]; simp [sq_pos_of_pos hr₀_pos]
    let C_core : Set R3 := {u : R3 | |torusRho u - 1| ≤ (3 / 4) * R ∧ |u 2| ≤ (3 / 4) * R}
    have hrho_cont : Continuous torusRho :=
      Real.continuous_sqrt.comp (((hCoord_cont 0).pow 2).add ((hCoord_cont 1).pow 2))
    have hC_closed : IsClosed C_core :=
      (isClosed_le (continuous_abs.comp (hrho_cont.sub continuous_const)) continuous_const).inter
        (isClosed_le (continuous_abs.comp (hCoord_cont 2)) continuous_const)
    have hC_sub : C_core ⊆ solidTorus r₀ := by
      intro u ⟨hw1, hw2⟩
      rcases abs_le.mp hw1 with ⟨hw1_lo, hw1_hi⟩
      rcases abs_le.mp hw2 with ⟨hw2_lo, hw2_hi⟩
      have hrho_lo : 29 / 32 ≤ torusRho u := by dsimp [R] at hw1_lo; linarith
      have hsq : u 0 ^ 2 + u 1 ^ 2 = torusRho u ^ 2 := (Real.sq_sqrt (by positivity)).symm
      refine ⟨by show 1 / 4 < u 0 ^ 2 + u 1 ^ 2; rw [hsq]; nlinarith, ?_⟩
      show (torusRho u - 1) ^ 2 + u 2 ^ 2 < r₀ ^ 2
      dsimp [R] at hw1_lo hw1_hi hw2_lo hw2_hi
      nlinarith [sq_pos_of_pos hr₀_pos]
    have hC_ball : C_core ⊆ Metric.closedBall 0 2 := by
      intro u ⟨hw1, hw2⟩
      rcases abs_le.mp hw1 with ⟨hw1_lo, hw1_hi⟩
      rcases abs_le.mp hw2 with ⟨hw2_lo, hw2_hi⟩
      have hrho_hi : torusRho u ≤ 35 / 32 := by dsimp [R] at hw1_hi; linarith
      have hrho_nn : 0 ≤ torusRho u := Real.sqrt_nonneg _
      have hsq : u 0 ^ 2 + u 1 ^ 2 = torusRho u ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have hnorm_sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle4 : ‖u‖ ^ 2 ≤ 4 := by
        rw [hnorm_sq, hsq]
        dsimp [R] at hw2_lo hw2_hi
        nlinarith
      nlinarith [norm_nonneg u]
    have hC_compact : IsCompact C_core :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hC_closed hC_ball
    let c₁ : ℝ → R3 → ℝ := fun t u =>
      Real.smoothTransition t * η₁ (u 2 / R) * (liftCircle ξ u).1 / R
    let q₁ : ℝ → R3 → ℝ := fun t u =>
      shift (c₁ t u) ((torusRho u - 1) / R)
    let c₂ : ℝ → R3 → ℝ := fun t u =>
      Real.smoothTransition t * η₁ (q₁ t u) * (liftCircle ξ u).2 / R
    let q₂ : ℝ → R3 → ℝ := fun t u =>
      shift (c₂ t u) (u 2 / R)
    let G : ℝ → R3 → R3 := fun t u =>
      BraidClosure.mkR3 (((1 + R * q₁ t u) / torusRho u) * u 0)
                        (((1 + R * q₁ t u) / torusRho u) * u 1)
                        (R * q₂ t u)
    let c₂' : ℝ → R3 → ℝ := fun t u' =>
      Real.smoothTransition t * η₁ ((torusRho u' - 1) / R) * (liftCircle ξ u').2 / R
    let p₂' : ℝ → R3 → ℝ := fun t u' =>
      σ_inv (c₂' t u') (u' 2 / R)
    let c₁' : ℝ → R3 → ℝ := fun t u' =>
      Real.smoothTransition t * η₁ (p₂' t u') * (liftCircle ξ u').1 / R
    let p₁' : ℝ → R3 → ℝ := fun t u' =>
      σ_inv (c₁' t u') ((torusRho u' - 1) / R)
    let G_inv : ℝ → R3 → R3 := fun t u' =>
      BraidClosure.mkR3 (((1 + R * p₁' t u') / torusRho u') * u' 0)
                        (((1 + R * p₁' t u') / torusRho u') * u' 1)
                        (R * p₂' t u')
    have hlift_bound : ∀ u : R3, |(liftCircle ξ u).1| ≤ δ₀ * R ∧ |(liftCircle ξ u).2| ≤ δ₀ * R := by
      intro u
      unfold liftCircle
      split_ifs <;> exact hξ_bound _
    have hc_amp : ∀ (s e z : ℝ), 0 ≤ s → s ≤ 1 → 0 ≤ e → e ≤ 1 → |z| ≤ δ₀ * R →
        |s * e * z / R| ≤ δ₀ := by
      intro s e z hs0 hs1 he0 he1 hz
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg he0, abs_of_pos hR_pos,
          div_le_iff₀ hR_pos]
      have hse : s * e ≤ 1 := by nlinarith
      have hmul : (s * e) * |z| ≤ 1 * |z| := mul_le_mul_of_nonneg_right hse (abs_nonneg z)
      linarith
    have hc₁_le : ∀ t u, |c₁ t u| ≤ δ₀ := fun t u =>
      hc_amp _ _ _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        (hη₁_bounds _).1 (hη₁_bounds _).2 (hlift_bound u).1
    have hc₂_le : ∀ t u, |c₂ t u| ≤ δ₀ := fun t u =>
      hc_amp _ _ _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        (hη₁_bounds _).1 (hη₁_bounds _).2 (hlift_bound u).2
    have hc₂'_le : ∀ t u', |c₂' t u'| ≤ δ₀ := fun t u' =>
      hc_amp _ _ _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        (hη₁_bounds _).1 (hη₁_bounds _).2 (hlift_bound u').2
    have hc₁'_le : ∀ t u', |c₁' t u'| ≤ δ₀ := fun t u' =>
      hc_amp _ _ _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        (hη₁_bounds _).1 (hη₁_bounds _).2 (hlift_bound u').1
    have hrho_pos_torus : ∀ u ∈ solidTorus r₀, 1 / 2 < torusRho u := by
      intro u hu
      have hsq : u 0 ^ 2 + u 1 ^ 2 = torusRho u ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have hgt : 1 / 4 < torusRho u ^ 2 := by rw [← hsq]; exact hu.1
      have hnn : 0 ≤ torusRho u := Real.sqrt_nonneg _
      nlinarith
    have hRadial_props : ∀ (u : R3) (y₁ y₂ : ℝ),
        u ∈ solidTorus r₀ → y₁ ^ 2 + y₂ ^ 2 < r₀ ^ 2 →
        let v := BraidClosure.mkR3 (((1 + y₁) / torusRho u) * u 0) (((1 + y₁) / torusRho u) * u 1) y₂
        0 < (1 + y₁) / torusRho u ∧ torusRho v = 1 + y₁ ∧ v ∈ solidTorus r₀ := by
      intro u y₁ y₂ hu hy v
      have hrho_gt : 1 / 2 < torusRho u := hrho_pos_torus u hu
      have hrho_pos : 0 < torusRho u := by linarith
      have hy1_sq : y₁ ^ 2 < (1 / 4) ^ 2 := by nlinarith
      have h1y1_gt : 3 / 4 < 1 + y₁ := by nlinarith
      have h1y1_pos : 0 < 1 + y₁ := by linarith
      have hscale_pos : 0 < (1 + y₁) / torusRho u := div_pos h1y1_pos hrho_pos
      have hv0 : v 0 = ((1 + y₁) / torusRho u) * u 0 := rfl
      have hv1 : v 1 = ((1 + y₁) / torusRho u) * u 1 := rfl
      have hv2 : v 2 = y₂ := rfl
      have hrho_u_sq : torusRho u ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt (by positivity)
      have hv01_sq : v 0 ^ 2 + v 1 ^ 2 = (1 + y₁) ^ 2 := by
        rw [hv0, hv1]
        calc (((1 + y₁) / torusRho u) * u 0) ^ 2 + (((1 + y₁) / torusRho u) * u 1) ^ 2
            = ((1 + y₁) / torusRho u) ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
          _ = ((1 + y₁) / torusRho u) ^ 2 * torusRho u ^ 2 := by rw [hrho_u_sq]
          _ = (1 + y₁) ^ 2 := by field_simp [hrho_pos.ne']
      have hrho_v : torusRho v = 1 + y₁ := by
        unfold torusRho
        rw [hv01_sq, Real.sqrt_sq h1y1_pos.le]
      refine ⟨hscale_pos, hrho_v, ?_, ?_⟩
      · show 1 / 4 < v 0 ^ 2 + v 1 ^ 2
        rw [hv01_sq]; nlinarith
      · show (torusRho v - 1) ^ 2 + v 2 ^ 2 < r₀ ^ 2
        rw [hrho_v, hv2]; simpa using hy
    have hG_out_coords : ∀ t : ℝ, ∀ u : R3,
        3 / 4 ≤ |(torusRho u - 1) / R| ∨ 3 / 4 ≤ |u 2 / R| →
        q₁ t u = (torusRho u - 1) / R ∧ q₂ t u = u 2 / R := by
      intro t u hout
      rcases hout with h1 | h2
      · have hq1 : q₁ t u = (torusRho u - 1) / R := hshift_out (c₁ t u) _ h1
        have hc2 : c₂ t u = 0 := by
          dsimp [c₂]; rw [hq1, hη₁_zero _ h1]; ring
        exact ⟨hq1, by dsimp [q₂, shift]; rw [hc2]; ring⟩
      · have hc1 : c₁ t u = 0 := by
          dsimp [c₁]; rw [hη₁_zero _ h2]; ring
        have hq1 : q₁ t u = (torusRho u - 1) / R := by dsimp [q₁, shift]; rw [hc1]; ring
        exact ⟨hq1, hshift_out (c₂ t u) _ h2⟩
    have hGinv_out_coords : ∀ t : ℝ, ∀ u' : R3,
        3 / 4 ≤ |(torusRho u' - 1) / R| ∨ 3 / 4 ≤ |u' 2 / R| →
        p₁' t u' = (torusRho u' - 1) / R ∧ p₂' t u' = u' 2 / R := by
      intro t u' hout
      rcases hout with h1 | h2
      · have hc2' : c₂' t u' = 0 := by
          dsimp [c₂']; rw [hη₁_zero _ h1]; ring
        have hp2' : p₂' t u' = u' 2 / R := by dsimp [p₂']; rw [hc2', hσ_zero]
        exact ⟨hσ_out (c₁' t u') _ (hc₁'_le t u') h1, hp2'⟩
      · have hp2' : p₂' t u' = u' 2 / R := hσ_out (c₂' t u') _ (hc₂'_le t u') h2
        have hc1' : c₁' t u' = 0 := by
          dsimp [c₁']; rw [hp2', hη₁_zero _ h2]; ring
        exact ⟨by dsimp [p₁']; rw [hc1', hσ_zero], hp2'⟩
    have hG_sq : ∀ t : ℝ, ∀ u ∈ solidTorus r₀,
        (R * q₁ t u) ^ 2 + (R * q₂ t u) ^ 2 < r₀ ^ 2 := by
      intro t u hu
      by_cases hin : |(torusRho u - 1) / R| < 3 / 4 ∧ |u 2 / R| < 3 / 4
      · have hq1 : |q₁ t u| < 3 / 4 := hshift_in (c₁ t u) _ (hc₁_le t u) hin.1
        have hq2 : |q₂ t u| < 3 / 4 := hshift_in (c₂ t u) _ (hc₂_le t u) hin.2
        rcases abs_lt.mp hq1 with ⟨hq1_lo, hq1_hi⟩
        rcases abs_lt.mp hq2 with ⟨hq2_lo, hq2_hi⟩
        have hq_sum : q₁ t u ^ 2 + q₂ t u ^ 2 < 9 / 8 := by nlinarith
        have hmul := mul_lt_mul_of_pos_left hq_sum (sq_pos_of_pos hR_pos)
        calc (R * q₁ t u) ^ 2 + (R * q₂ t u) ^ 2
            = R ^ 2 * (q₁ t u ^ 2 + q₂ t u ^ 2) := by ring
          _ < R ^ 2 * (9 / 8) := hmul
          _ = (9 / 32) * r₀ ^ 2 := by dsimp [R]; ring
          _ < r₀ ^ 2 := by nlinarith [sq_pos_of_pos hr₀_pos]
      · have hout : 3 / 4 ≤ |(torusRho u - 1) / R| ∨ 3 / 4 ≤ |u 2 / R| := by
          by_cases h1 : |(torusRho u - 1) / R| < 3 / 4
          · exact Or.inr (le_of_not_gt fun h2 => hin ⟨h1, h2⟩)
          · exact Or.inl (le_of_not_gt h1)
        rcases hG_out_coords t u hout with ⟨hq1, hq2⟩
        rw [hq1, hq2, mul_div_cancel₀ _ hR_ne, mul_div_cancel₀ _ hR_ne]
        exact hu.2
    have hGinv_sq : ∀ t : ℝ, ∀ u' ∈ solidTorus r₀,
        (R * p₁' t u') ^ 2 + (R * p₂' t u') ^ 2 < r₀ ^ 2 := by
      intro t u' hu'
      by_cases hin : |(torusRho u' - 1) / R| < 3 / 4 ∧ |u' 2 / R| < 3 / 4
      · have hp2 : |p₂' t u'| < 3 / 4 := hσ_in (c₂' t u') _ (hc₂'_le t u') hin.2
        have hp1 : |p₁' t u'| < 3 / 4 := hσ_in (c₁' t u') _ (hc₁'_le t u') hin.1
        rcases abs_lt.mp hp1 with ⟨hp1_lo, hp1_hi⟩
        rcases abs_lt.mp hp2 with ⟨hp2_lo, hp2_hi⟩
        have hp_sum : p₁' t u' ^ 2 + p₂' t u' ^ 2 < 9 / 8 := by nlinarith
        have hmul := mul_lt_mul_of_pos_left hp_sum (sq_pos_of_pos hR_pos)
        calc (R * p₁' t u') ^ 2 + (R * p₂' t u') ^ 2
            = R ^ 2 * (p₁' t u' ^ 2 + p₂' t u' ^ 2) := by ring
          _ < R ^ 2 * (9 / 8) := hmul
          _ = (9 / 32) * r₀ ^ 2 := by dsimp [R]; ring
          _ < r₀ ^ 2 := by nlinarith [sq_pos_of_pos hr₀_pos]
      · have hout : 3 / 4 ≤ |(torusRho u' - 1) / R| ∨ 3 / 4 ≤ |u' 2 / R| := by
          by_cases h1 : |(torusRho u' - 1) / R| < 3 / 4
          · exact Or.inr (le_of_not_gt fun h2 => hin ⟨h1, h2⟩)
          · exact Or.inl (le_of_not_gt h1)
        rcases hGinv_out_coords t u' hout with ⟨hp1, hp2⟩
        rw [hp1, hp2, mul_div_cancel₀ _ hR_ne, mul_div_cancel₀ _ hR_ne]
        exact hu'.2
    have hnotC_out : ∀ u : R3, u ∉ C_core →
        3 / 4 ≤ |(torusRho u - 1) / R| ∨ 3 / 4 ≤ |u 2 / R| := by
      intro u hnotC
      by_cases h1 : |torusRho u - 1| ≤ (3 / 4) * R
      · have h2 : (3 / 4) * R < |u 2| := lt_of_not_ge fun hle => hnotC ⟨h1, hle⟩
        refine Or.inr ?_
        rw [abs_div, abs_of_pos hR_pos, le_div_iff₀ hR_pos]
        exact h2.le
      · have h1' : (3 / 4) * R < |torusRho u - 1| := lt_of_not_ge h1
        refine Or.inl ?_
        rw [abs_div, abs_of_pos hR_pos, le_div_iff₀ hR_pos]
        exact h1'.le
    refine ⟨hStdSub, C_core, G, G_inv, hC_compact, hC_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t u hu
      exact (hRadial_props u (R * q₁ t u) (R * q₂ t u) hu (hG_sq t u hu)).2.2
    · intro t u' hu'
      exact (hRadial_props u' (R * p₁' t u') (R * p₂' t u') hu' (hGinv_sq t u' hu')).2.2
    · intro t u hu
      obtain ⟨hscale, hrho_G, hG_mem⟩ := hRadial_props u (R * q₁ t u) (R * q₂ t u) hu (hG_sq t u hu)
      have hrho_u_pos : 0 < torusRho u := by linarith [hrho_pos_torus u hu]
      have h1y1_pos : 0 < 1 + R * q₁ t u := by
        rw [← hrho_G]
        linarith [hrho_pos_torus (G t u) hG_mem]
      have hG2 : (G t u) 2 = R * q₂ t u := rfl
      have hlift_G : liftCircle ξ (G t u) = liftCircle ξ u :=
        hlift_scale u ((1 + R * q₁ t u) / torusRho u) (R * q₂ t u) hscale
      have hx1' : (torusRho (G t u) - 1) / R = q₁ t u := by
        rw [hrho_G]; field_simp [hR_ne]; ring
      have hx2' : (G t u) 2 / R = q₂ t u := by
        rw [hG2]; field_simp [hR_ne]
      have hc2'_eq : c₂' t (G t u) = c₂ t u := by
        dsimp [c₂', c₂]; rw [hx1', hlift_G]
      have hp2'_eq : p₂' t (G t u) = u 2 / R := by
        dsimp [p₂', q₂] at hx2' ⊢
        rw [hc2'_eq, hx2']
        exact hσ_left (c₂ t u) (u 2 / R) (hc₂_le t u)
      have hc1'_eq : c₁' t (G t u) = c₁ t u := by
        dsimp [c₁', c₁]; rw [hp2'_eq, hlift_G]
      have hp1'_eq : p₁' t (G t u) = (torusRho u - 1) / R := by
        dsimp [p₁', q₁] at hx1' ⊢
        rw [hc1'_eq, hx1']
        exact hσ_left (c₁ t u) ((torusRho u - 1) / R) (hc₁_le t u)
      have hw1 : 1 + R * p₁' t (G t u) = torusRho u := by
        rw [hp1'_eq, mul_div_cancel₀ _ hR_ne]; ring
      have hz2 : R * p₂' t (G t u) = u 2 := by
        rw [hp2'_eq, mul_div_cancel₀ _ hR_ne]
      have hG0 : (G t u) 0 = ((1 + R * q₁ t u) / torusRho u) * u 0 := rfl
      have hG1 : (G t u) 1 = ((1 + R * q₁ t u) / torusRho u) * u 1 := rfl
      dsimp only [G_inv]
      rw [hw1, hz2, hrho_G, hG0, hG1]
      have hc0 : (torusRho u / (1 + R * q₁ t u)) * (((1 + R * q₁ t u) / torusRho u) * u 0) = u 0 := by
        field_simp [hrho_u_pos.ne', h1y1_pos.ne']
      have hc1 : (torusRho u / (1 + R * q₁ t u)) * (((1 + R * q₁ t u) / torusRho u) * u 1) = u 1 := by
        field_simp [hrho_u_pos.ne', h1y1_pos.ne']
      rw [hc0, hc1, hmk_id]
    · intro t u' hu'
      obtain ⟨hscale, hrho_Ginv, hGinv_mem⟩ :=
        hRadial_props u' (R * p₁' t u') (R * p₂' t u') hu' (hGinv_sq t u' hu')
      have hrho_u'_pos : 0 < torusRho u' := by linarith [hrho_pos_torus u' hu']
      have h1w1_pos : 0 < 1 + R * p₁' t u' := by
        rw [← hrho_Ginv]; linarith [hrho_pos_torus _ hGinv_mem]
      have hGinv2 : (G_inv t u') 2 = R * p₂' t u' := rfl
      have hlift_Ginv : liftCircle ξ (G_inv t u') = liftCircle ξ u' :=
        hlift_scale u' ((1 + R * p₁' t u') / torusRho u') (R * p₂' t u') hscale
      have hx1 : (torusRho (G_inv t u') - 1) / R = p₁' t u' := by
        rw [hrho_Ginv]; field_simp [hR_ne]; ring
      have hx2 : (G_inv t u') 2 / R = p₂' t u' := by
        rw [hGinv2]; field_simp [hR_ne]
      have hc1_eq : c₁ t (G_inv t u') = c₁' t u' := by
        dsimp [c₁, c₁']; rw [hx2, hlift_Ginv]
      have hq1_eq : q₁ t (G_inv t u') = (torusRho u' - 1) / R := by
        dsimp [q₁, shift, p₁'] at hx1 ⊢
        rw [hc1_eq, hx1]
        exact hσ_right (c₁' t u') ((torusRho u' - 1) / R) (hc₁'_le t u')
      have hc2_eq : c₂ t (G_inv t u') = c₂' t u' := by
        dsimp [c₂, c₂']; rw [hq1_eq, hlift_Ginv]
      have hq2_eq : q₂ t (G_inv t u') = u' 2 / R := by
        dsimp [q₂, shift, p₂'] at hx2 ⊢
        rw [hc2_eq, hx2]
        exact hσ_right (c₂' t u') (u' 2 / R) (hc₂'_le t u')
      have hy1 : 1 + R * q₁ t (G_inv t u') = torusRho u' := by
        rw [hq1_eq, mul_div_cancel₀ _ hR_ne]; ring
      have hy2 : R * q₂ t (G_inv t u') = u' 2 := by
        rw [hq2_eq, mul_div_cancel₀ _ hR_ne]
      have hGinv0 : (G_inv t u') 0 = ((1 + R * p₁' t u') / torusRho u') * u' 0 := rfl
      have hGinv1 : (G_inv t u') 1 = ((1 + R * p₁' t u') / torusRho u') * u' 1 := rfl
      dsimp only [G]
      rw [hy1, hy2, hrho_Ginv, hGinv0, hGinv1]
      have hc0 : (torusRho u' / (1 + R * p₁' t u')) * (((1 + R * p₁' t u') / torusRho u') * u' 0) = u' 0 := by
        field_simp [hrho_u'_pos.ne', h1w1_pos.ne']
      have hc1 : (torusRho u' / (1 + R * p₁' t u')) * (((1 + R * p₁' t u') / torusRho u') * u' 1) = u' 1 := by
        field_simp [hrho_u'_pos.ne', h1w1_pos.ne']
      rw [hc0, hc1, hmk_id]
    · intro u hu
      have hrho_pos : 0 < torusRho u := by linarith [hrho_pos_torus u hu]
      have hc1_0 : c₁ 0 u = 0 := by dsimp [c₁]; rw [Real.smoothTransition.zero]; ring
      have hq1_0 : q₁ 0 u = (torusRho u - 1) / R := by dsimp [q₁, shift]; rw [hc1_0]; ring
      have hc2_0 : c₂ 0 u = 0 := by dsimp [c₂]; rw [Real.smoothTransition.zero]; ring
      have hq2_0 : q₂ 0 u = u 2 / R := by dsimp [q₂, shift]; rw [hc2_0]; ring
      dsimp only [G]
      rw [hq1_0, hq2_0, mul_div_cancel₀ _ hR_ne, mul_div_cancel₀ _ hR_ne,
          show 1 + (torusRho u - 1) = torusRho u by ring, div_self hrho_pos.ne', one_mul, one_mul, hmk_id]
    · intro t u hu hnotC
      have hrho_pos : 0 < torusRho u := by linarith [hrho_pos_torus u hu]
      rcases hG_out_coords t u (hnotC_out u hnotC) with ⟨hq1, hq2⟩
      dsimp only [G]
      rw [hq1, hq2, mul_div_cancel₀ _ hR_ne, mul_div_cancel₀ _ hR_ne,
          show 1 + (torusRho u - 1) = torusRho u by ring, div_self hrho_pos.ne', one_mul, one_mul, hmk_id]
    · intro t u' hu' hnotC
      have hrho_pos : 0 < torusRho u' := by linarith [hrho_pos_torus u' hu']
      rcases hGinv_out_coords t u' (hnotC_out u' hnotC) with ⟨hp1, hp2⟩
      dsimp only [G_inv]
      rw [hp1, hp2, mul_div_cancel₀ _ hR_ne, mul_div_cancel₀ _ hR_ne,
          show 1 + (torusRho u' - 1) = torusRho u' by ring, div_self hrho_pos.ne', one_mul, one_mul, hmk_id]
    · unfold stdUnitCircle torusSectionSet
      rw [← _root_.Set.range_comp]
      congr 1
      funext θ
      dsimp only [Function.comp_apply]
      let uθ := BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0
      have hu0 : uθ 0 = Real.cos θ := rfl
      have hu1 : uθ 1 = Real.sin θ := rfl
      have hu2 : uθ 2 = 0 := rfl
      have hrho : torusRho uθ = 1 := by
        unfold torusRho; rw [hu0, hu1, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      have hη0 : η₁ 0 = 1 := hη₁_one 0 (by norm_num)
      have hc1_1 : c₁ 1 uθ = (ξ θ).1 / R := by
        dsimp [c₁]
        rw [Real.smoothTransition.one, hu2, zero_div, hη0, hlift_unit θ]
        ring
      have hq1_1 : q₁ 1 uθ = (ξ θ).1 / R := by
        dsimp [q₁, shift]
        rw [hrho, sub_self, zero_div, hc1_1, hη0]
        ring
      have hq1_le : |q₁ 1 uθ| ≤ 1 / 2 := by
        rw [hq1_1, abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
        calc |(ξ θ).1| ≤ δ₀ * R := (hξ_bound θ).1
          _ ≤ (1 / 2) * R := mul_le_mul_of_nonneg_right hδ₀_le hR_pos.le
      have hc2_1 : c₂ 1 uθ = (ξ θ).2 / R := by
        dsimp [c₂]
        rw [Real.smoothTransition.one, hη₁_one _ hq1_le, hlift_unit θ]
        ring
      have hq2_1 : q₂ 1 uθ = (ξ θ).2 / R := by
        dsimp [q₂, shift]
        rw [hu2, zero_div, hc2_1, hη0]
        ring
      change G 1 uθ = torusSectionPoint ξ θ
      dsimp only [G, torusSectionPoint]
      rw [hq1_1, hq2_1, hrho, hu0, hu1, mul_div_cancel₀ _ hR_ne, mul_div_cancel₀ _ hR_ne, div_one]
    · intro hlift_sm
      let S : Set (ℝ × R3) := _root_.Set.univ ×ˢ solidTorus r₀
      have hU0_maps : _root_.Set.MapsTo Prod.snd S {v : R3 | 0 < v 0 ^ 2 + v 1 ^ 2} :=
        fun q hq => by show 0 < q.2 0 ^ 2 + q.2 1 ^ 2; linarith [hq.2.1]
      have hrho_on : ContDiffOn ℝ (⊤ : ℕ∞) torusRho {v : R3 | 0 < v 0 ^ 2 + v 1 ^ 2} :=
        fun v hv => ((Real.contDiffAt_sqrt (ne_of_gt hv)).comp v
          ((((hCoord_smooth 0).pow 2).add ((hCoord_smooth 1).pow 2)).contDiffAt)).contDiffWithinAt
      have hrho_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => torusRho q.2) S :=
        hrho_on.comp contDiff_snd.contDiffOn hU0_maps
      have hrho_ne_S : ∀ q ∈ S, torusRho q.2 ≠ 0 :=
        fun q hq => by linarith [hrho_pos_torus q.2 hq.2]
      have hlift_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => liftCircle ξ q.2) S :=
        hlift_sm.comp contDiff_snd.contDiffOn hU0_maps
      have hlift1_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => (liftCircle ξ q.2).1) S :=
        contDiff_fst.comp_contDiffOn hlift_S
      have hlift2_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => (liftCircle ξ q.2).2) S :=
        contDiff_snd.comp_contDiffOn hlift_S
      have hst_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => Real.smoothTransition q.1) S :=
        (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
      have hu0_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => q.2 0) S :=
        ((hCoord_smooth 0).comp contDiff_snd).contDiffOn
      have hu1_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => q.2 1) S :=
        ((hCoord_smooth 1).comp contDiff_snd).contDiffOn
      have hu2_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => q.2 2) S :=
        ((hCoord_smooth 2).comp contDiff_snd).contDiffOn
      have hx1_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => (torusRho q.2 - 1) / R) S :=
        (hrho_S.sub contDiffOn_const).div_const R
      have hx2_S : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => q.2 2 / R) S :=
        hu2_S.div_const R
      have hc1_S : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry c₁) S :=
        ((hst_S.mul (hη₁_smooth.comp_contDiffOn hx2_S)).mul hlift1_S).div_const R
      have hq1_S : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry q₁) S :=
        hx1_S.add (hc1_S.mul (hη₁_smooth.comp_contDiffOn hx1_S))
      have hc2_S : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry c₂) S :=
        ((hst_S.mul (hη₁_smooth.comp_contDiffOn hq1_S)).mul hlift2_S).div_const R
      have hq2_S : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry q₂) S :=
        hx2_S.add (hc2_S.mul (hη₁_smooth.comp_contDiffOn hx2_S))
      have hscale_G_S : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : ℝ × R3 => (1 + R * Function.uncurry q₁ q) / torusRho q.2) S :=
        (contDiffOn_const.add (contDiffOn_const.mul hq1_S)).div hrho_S hrho_ne_S
      have hG_S : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G) S :=
        hMkR3_smoothOn (hscale_G_S.mul hu0_S) (hscale_G_S.mul hu1_S) (contDiffOn_const.mul hq2_S)
      have hc2'_S : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry c₂') S :=
        ((hst_S.mul (hη₁_smooth.comp_contDiffOn hx1_S)).mul hlift2_S).div_const R
      have hp2'_S : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry p₂') S :=
        hσ_smooth.comp (hc2'_S.prodMk hx2_S)
          (fun q _ => by show |c₂' q.1 q.2| < (3 / 2) * δ₀; linarith [hc₂'_le q.1 q.2])
      have hc1'_S : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry c₁') S :=
        ((hst_S.mul (hη₁_smooth.comp_contDiffOn hp2'_S)).mul hlift1_S).div_const R
      have hp1'_S : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry p₁') S :=
        hσ_smooth.comp (hc1'_S.prodMk hx1_S)
          (fun q _ => by show |c₁' q.1 q.2| < (3 / 2) * δ₀; linarith [hc₁'_le q.1 q.2])
      have hscale_Ginv_S : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q : ℝ × R3 => (1 + R * Function.uncurry p₁' q) / torusRho q.2) S :=
        (contDiffOn_const.add (contDiffOn_const.mul hp1'_S)).div hrho_S hrho_ne_S
      have hGinv_S : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry G_inv) S :=
        hMkR3_smoothOn (hscale_Ginv_S.mul hu0_S) (hscale_Ginv_S.mul hu1_S) (contDiffOn_const.mul hp2'_S)
      exact ⟨hG_S, hGinv_S⟩
    · intro hlift_cont
      let S : Set (ℝ × R3) := _root_.Set.univ ×ˢ solidTorus r₀
      have hU0_maps : _root_.Set.MapsTo Prod.snd S {v : R3 | 0 < v 0 ^ 2 + v 1 ^ 2} :=
        fun q hq => by show 0 < q.2 0 ^ 2 + q.2 1 ^ 2; linarith [hq.2.1]
      have hrho_S : ContinuousOn (fun q : ℝ × R3 => torusRho q.2) S :=
        (hrho_cont.comp continuous_snd).continuousOn
      have hrho_ne_S : ∀ q ∈ S, torusRho q.2 ≠ 0 :=
        fun q hq => by linarith [hrho_pos_torus q.2 hq.2]
      have hlift_S : ContinuousOn (fun q : ℝ × R3 => liftCircle ξ q.2) S :=
        hlift_cont.comp continuous_snd.continuousOn hU0_maps
      have hlift1_S : ContinuousOn (fun q : ℝ × R3 => (liftCircle ξ q.2).1) S :=
        continuous_fst.comp_continuousOn hlift_S
      have hlift2_S : ContinuousOn (fun q : ℝ × R3 => (liftCircle ξ q.2).2) S :=
        continuous_snd.comp_continuousOn hlift_S
      have hst_S : ContinuousOn (fun q : ℝ × R3 => Real.smoothTransition q.1) S :=
        ((Real.smoothTransition.contDiff (n := ⊤)).continuous.comp continuous_fst).continuousOn
      have hu0_S : ContinuousOn (fun q : ℝ × R3 => q.2 0) S :=
        ((hCoord_cont 0).comp continuous_snd).continuousOn
      have hu1_S : ContinuousOn (fun q : ℝ × R3 => q.2 1) S :=
        ((hCoord_cont 1).comp continuous_snd).continuousOn
      have hu2_S : ContinuousOn (fun q : ℝ × R3 => q.2 2) S :=
        ((hCoord_cont 2).comp continuous_snd).continuousOn
      have hx1_S : ContinuousOn (fun q : ℝ × R3 => (torusRho q.2 - 1) / R) S :=
        (hrho_S.sub continuousOn_const).div_const R
      have hx2_S : ContinuousOn (fun q : ℝ × R3 => q.2 2 / R) S :=
        hu2_S.div_const R
      have hc1_S : ContinuousOn (Function.uncurry c₁) S :=
        ((hst_S.mul (hη₁_smooth.continuous.comp_continuousOn hx2_S)).mul hlift1_S).div_const R
      have hq1_S : ContinuousOn (Function.uncurry q₁) S :=
        hx1_S.add (hc1_S.mul (hη₁_smooth.continuous.comp_continuousOn hx1_S))
      have hc2_S : ContinuousOn (Function.uncurry c₂) S :=
        ((hst_S.mul (hη₁_smooth.continuous.comp_continuousOn hq1_S)).mul hlift2_S).div_const R
      have hq2_S : ContinuousOn (Function.uncurry q₂) S :=
        hx2_S.add (hc2_S.mul (hη₁_smooth.continuous.comp_continuousOn hx2_S))
      have hscale_G_S : ContinuousOn
          (fun q : ℝ × R3 => (1 + R * Function.uncurry q₁ q) / torusRho q.2) S :=
        (continuousOn_const.add (continuousOn_const.mul hq1_S)).div hrho_S hrho_ne_S
      have hG_S : ContinuousOn (Function.uncurry G) S :=
        hMkR3_contOn (hscale_G_S.mul hu0_S) (hscale_G_S.mul hu1_S) (continuousOn_const.mul hq2_S)
      have hσ_cont : ContinuousOn (Function.uncurry σ_inv) {p : ℝ × ℝ | |p.1| < (3 / 2) * δ₀} :=
        hσ_smooth.continuousOn
      have hc2'_S : ContinuousOn (Function.uncurry c₂') S :=
        ((hst_S.mul (hη₁_smooth.continuous.comp_continuousOn hx1_S)).mul hlift2_S).div_const R
      have hp2'_S : ContinuousOn (Function.uncurry p₂') S :=
        hσ_cont.comp (hc2'_S.prodMk hx2_S)
          (fun q _ => by show |c₂' q.1 q.2| < (3 / 2) * δ₀; linarith [hc₂'_le q.1 q.2])
      have hc1'_S : ContinuousOn (Function.uncurry c₁') S :=
        ((hst_S.mul (hη₁_smooth.continuous.comp_continuousOn hp2'_S)).mul hlift1_S).div_const R
      have hp1'_S : ContinuousOn (Function.uncurry p₁') S :=
        hσ_cont.comp (hc1'_S.prodMk hx1_S)
          (fun q _ => by show |c₁' q.1 q.2| < (3 / 2) * δ₀; linarith [hc₁'_le q.1 q.2])
      have hscale_Ginv_S : ContinuousOn
          (fun q : ℝ × R3 => (1 + R * Function.uncurry p₁' q) / torusRho q.2) S :=
        (continuousOn_const.add (continuousOn_const.mul hp1'_S)).div hrho_S hrho_ne_S
      have hGinv_S : ContinuousOn (Function.uncurry G_inv) S :=
        hMkR3_contOn (hscale_Ginv_S.mul hu0_S) (hscale_Ginv_S.mul hu1_S) (continuousOn_const.mul hp2'_S)
      exact ⟨hG_S, hGinv_S⟩
  refine ⟨δ₀ * (r₀ / 2), by positivity, ?_, ?_⟩
  · intro ξ hξ_sm hξ_per hξ_bound
    obtain ⟨hlift_sm, -, hlift_scale, hlift_unit⟩ := hs2 ξ hξ_per
    obtain ⟨hStdSub, C_core, G, G_inv, hC_compact, hC_sub, hG_m, hGinv_m, hG_l, hG_r,
      hG_0, hG_s, hGinv_s, hG1_sec, hSm_imp, -⟩ :=
      hs4 ξ hξ_bound hlift_scale hlift_unit
    obtain ⟨hG_sm, hGinv_sm⟩ := hSm_imp (hlift_sm hξ_sm)
    rw [← hΦ_src] at hStdSub hC_sub hG_m hGinv_m hG_l hG_r hG_0 hG_s hGinv_s hG_sm hGinv_sm
    obtain ⟨H_iso, hH_img⟩ :=
      (hs3 C_core G G_inv hC_compact hC_sub hG_m hGinv_m hG_l hG_r hG_0 hG_s hGinv_s).1
        hG_sm hGinv_sm
    exact ⟨H_iso, by rw [hH_img stdUnitCircle hStdSub, hG1_sec]⟩
  · intro ξ hξ_cont hξ_per hξ_bound
    obtain ⟨-, hlift_cont, hlift_scale, hlift_unit⟩ := hs2 ξ hξ_per
    obtain ⟨hStdSub, C_core, G, G_inv, hC_compact, hC_sub, hG_m, hGinv_m, hG_l, hG_r,
      hG_0, hG_s, hGinv_s, hG1_sec, -, hCont_imp⟩ :=
      hs4 ξ hξ_bound hlift_scale hlift_unit
    obtain ⟨hG_cont, hGinv_cont⟩ := hCont_imp (hlift_cont hξ_cont)
    rw [← hΦ_src] at hStdSub hC_sub hG_m hGinv_m hG_l hG_r hG_0 hG_s hGinv_s hG_cont hGinv_cont
    obtain ⟨H_top, hH_img⟩ :=
      (hs3 C_core G G_inv hC_compact hC_sub hG_m hGinv_m hG_l hG_r hG_0 hG_s hGinv_s).2
        hG_cont hGinv_cont
    exact ⟨H_top, by rw [hH_img stdUnitCircle hStdSub, hG1_sec]⟩


theorem head_triangle_expand_uniform_valid_radius (A B C : R3) (R : List R3)
    (hSimple : IsSimplePoly (A :: C :: R))
    (hNonCol : ¬ Collinear ℝ ({A, B, C} : Set R3))
    (hEmpty : plPolyImage (A :: C :: R) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C) :
    ∃ ε₀ : ℝ,
      0 < ε₀ ∧
      ε₀ ≤ 1 / 8 ∧
      ValidRoundingRadius (A :: C :: R) ε₀ ∧
      ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        let M : R3 := (1 / 2 : ℝ) • (A + C)
        let B_lam : R3 := (1 - lam) • M + lam • B
        IsSimplePoly (A :: B_lam :: C :: R) ∧
        ValidRoundingRadius (A :: B_lam :: C :: R) ε₀ :=
by
  have hidx_eq : ∀ (L : List R3) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro L a b ha hb rfl
    rfl
  have hpl_per : ∀ (V : List R3) (t : ℝ), plCurve V (t + (V.length : ℝ)) = plCurve V t := by
    intro V t
    unfold plCurve
    split_ifs with h
    · rfl
    · have hn_ne : (V.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
      have hdiv : (t + (V.length : ℝ)) / (V.length : ℝ) = t / (V.length : ℝ) + 1 := by
        rw [add_div, div_self hn_ne]
      have hs : (t + (V.length : ℝ)) -
          (V.length : ℝ) * (Int.floor ((t + (V.length : ℝ)) / (V.length : ℝ)) : ℝ) =
          t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) := by
        rw [hdiv, Int.floor_add_one]
        push_cast
        ring
      dsimp only
      simp only [hs]
  have hpl_seg : ∀ (V : List R3) (hne : V.length ≠ 0) (m : Fin V.length) (α : ℝ),
      0 ≤ α → α < 1 →
      plCurve V ((m.val : ℝ) + α) =
        (1 - α) • V[m.val]'m.isLt +
          α • V[(m.val + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) := by
    intro V hne m α hα0 hα1
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hm_le : (m.val : ℝ) + 1 ≤ (V.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt m.isLt
    have ht0 : 0 ≤ (m.val : ℝ) + α := by positivity
    have htn : (m.val : ℝ) + α < (V.length : ℝ) := by linarith
    have hfl_div : Int.floor (((m.val : ℝ) + α) / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp; positivity, by simp [(div_lt_one hn_pos).mpr htn]⟩
    have hfl_s : Int.floor ((m.val : ℝ) + α) = (m.val : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp [hα0], by push_cast; linarith⟩
    have hmod : m.val % V.length = m.val := Nat.mod_eq_of_lt m.isLt
    unfold plCurve
    simp only [hne, ↓reduceDIte, hfl_div, Int.cast_zero, mul_zero, sub_zero,
      hfl_s, Int.toNat_natCast, add_sub_cancel_left, hmod]
  have hpl_plus : ∀ (V : List R3) (h3 : 3 ≤ V.length) (k : Fin V.length) (ε : ℝ),
      0 < ε → ε ≤ 1 / 4 →
      plCurve V ((k.val : ℝ) + ε) =
        (1 - ε) • V[k.val]'k.isLt +
          ε • V[(k.val + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
    intro V h3 k ε hε0 hε1
    exact hpl_seg V (by omega) k ε (le_of_lt hε0) (by linarith)
  have hprev_succ : ∀ (n : ℕ) (h3 : 3 ≤ n) (k : Fin n),
      (((k.val + n - 1) % n) + 1) % n = k.val := by
    intro n h3 k
    have hk : k.val < n := k.isLt
    by_cases hk0 : k.val = 0
    · rw [hk0, zero_add]
      have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : n - 1 + 1 = n := by omega
      rw [h1, h2, Nat.mod_self]
    · have h1 : k.val + n - 1 = (k.val - 1) + n := by omega
      have hk1_lt : k.val - 1 < n := by omega
      have h2 : k.val - 1 + 1 = k.val := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk1_lt, h2, Nat.mod_eq_of_lt hk]
  have hpl_minus : ∀ (V : List R3) (h3 : 3 ≤ V.length) (k : Fin V.length) (ε : ℝ),
      0 < ε → ε ≤ 1 / 4 →
      plCurve V ((k.val : ℝ) - ε) =
        ε • V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (by omega)) +
          (1 - ε) • V[k.val]'k.isLt := by
    intro V h3 k ε hε0 hε1
    have hn_pos : 0 < V.length := by omega
    let prev : Fin V.length := ⟨(k.val + V.length - 1) % V.length, Nat.mod_lt _ hn_pos⟩
    have hps : (prev.val + 1) % V.length = k.val := hprev_succ V.length h3 k
    have hα0 : 0 ≤ 1 - ε := by linarith
    have hα1 : 1 - ε < 1 := by linarith
    have harg : plCurve V ((k.val : ℝ) - ε) = plCurve V ((prev.val : ℝ) + (1 - ε)) := by
      by_cases hk0 : k.val = 0
      · rw [hk0, Nat.cast_zero, ← hpl_per V ((0 : ℝ) - ε)]
        have hpv : prev.val = V.length - 1 := by
          change (k.val + V.length - 1) % V.length = V.length - 1
          rw [hk0, zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        congr 1
        rw [hpv, Nat.cast_sub (by omega : 1 ≤ V.length)]
        push_cast
        ring
      · have hpv : prev.val = k.val - 1 := by
          change (k.val + V.length - 1) % V.length = k.val - 1
          have h1 : k.val + V.length - 1 = (k.val - 1) + V.length := by omega
          have hk1_lt : k.val - 1 < V.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk1_lt]
        congr 1
        rw [hpv, Nat.cast_sub (by omega : 1 ≤ k.val)]
        push_cast
        ring
    rw [harg, hpl_seg V (by omega) prev (1 - ε) hα0 hα1]
    have hsub : 1 - (1 - ε) = ε := by ring
    rw [hsub, hidx_eq V ((prev.val + 1) % V.length) k.val _ k.isLt hps]
  let V₀ : List R3 := A :: C :: R
  let M : R3 := (1 / 2 : ℝ) • (A + C)
  let B_fn : ℝ → R3 := fun lam => (1 - lam) • M + lam • B
  let W : ℝ → List R3 := fun lam => A :: B_fn lam :: C :: R
  have h3_V0 : 3 ≤ V₀.length := hSimple.1
  have hV0_len : V₀.length = R.length + 2 := rfl
  have hRLen : 1 ≤ R.length := by omega
  have hW_len : ∀ lam : ℝ, (W lam).length = R.length + 3 := fun _ => rfl
  have h3_W : ∀ lam : ℝ, 3 ≤ (W lam).length := fun lam => by rw [hW_len lam]; omega
  have hLinIndep : ∀ c₁ c₂ : ℝ, c₁ • (C - A) + c₂ • (B - M) = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hlin
    have hc₂ : c₂ = 0 := by
      by_contra hc₂_ne
      apply hNonCol
      rw [collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set R3))]
      refine ⟨C - A, fun x hx => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx <;> rw [hx]
      · exact ⟨0, by simp⟩
      · refine ⟨1 / 2 - c₁ / c₂, ?_⟩
        rw [vadd_eq_add]
        have hBM : B - M = (-c₁ / c₂) • (C - A) := by
          have h1 : c₂ • (B - M) = (-c₁) • (C - A) := by
            calc c₂ • (B - M)
              _ = (c₁ • (C - A) + c₂ • (B - M)) - c₁ • (C - A) := by abel
              _ = 0 - c₁ • (C - A) := by rw [hlin]
              _ = (-c₁) • (C - A) := by module
          calc B - M
            _ = c₂⁻¹ • (c₂ • (B - M)) := (inv_smul_smul₀ hc₂_ne _).symm
            _ = c₂⁻¹ • ((-c₁) • (C - A)) := by rw [h1]
            _ = (-c₁ / c₂) • (C - A) := by rw [neg_div, div_eq_inv_mul]; module
        symm
        calc (1 / 2 - c₁ / c₂) • (C - A) + A
          _ = (-c₁ / c₂) • (C - A) + M := by dsimp [M]; module
          _ = (B - M) + M := by rw [hBM]
          _ = B := sub_add_cancel _ _
      · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
    have hc₁ : c₁ = 0 := by
      rw [hc₂, zero_smul, add_zero] at hlin
      rcases smul_eq_zero.mp hlin with hc₁0 | hCA0
      · exact hc₁0
      · exfalso
        have hCA : C = A := sub_eq_zero.mp hCA0
        apply hNonCol
        rw [collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set R3))]
        refine ⟨B - A, fun x hx => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx | hx <;> rw [hx]
        · exact ⟨0, by simp⟩
        · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
        · exact ⟨0, by rw [hCA]; simp⟩
    exact ⟨hc₁, hc₂⟩
  let τ : ℝ → ℝ := fun t => if t < 2 then t / 2 else t - 1
  let h_tent : ℝ → ℝ := fun t => if t < 1 then t else if t < 2 then 2 - t else 0
  have hτ_dom : ∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) ((R.length + 3 : ℕ) : ℝ) →
      τ t ∈ Set.Ico (0 : ℝ) (V₀.length : ℝ) := by
    rintro t ⟨ht0, ht1⟩
    rw [hV0_len]
    push_cast at ht1 ⊢
    dsimp [τ]
    split_ifs
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hτ_inj : ∀ s t : ℝ, τ s = τ t → s = t := by
    intro s t hst
    dsimp [τ] at hst
    split_ifs at hst <;> linarith
  have hh_pos : ∀ t : ℝ, 0 < t → t < 2 → 0 < h_tent t := by
    intro t ht0 ht2
    dsimp [h_tent]
    split_ifs <;> linarith
  have hh_zero : ∀ t : ℝ, 0 ≤ t → ¬ (0 < t ∧ t < 2) → h_tent t = 0 := by
    intro t ht0 hnot
    dsimp [h_tent]
    split_ifs with h1 h2
    · by_contra hne
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne)
      exact hnot ⟨ht_pos, by linarith⟩
    · exfalso
      exact hnot ⟨by linarith, h2⟩
    · rfl
  have hV0_head : ∀ u : ℝ, 0 ≤ u → u < 2 →
      plCurve V₀ (τ u) = (1 - u / 2) • A + (u / 2) • C := by
    intro u hu0 hu2
    have hτu : τ u = ((⟨0, by omega⟩ : Fin V₀.length).val : ℝ) + u / 2 := by
      dsimp [τ]
      rw [if_pos hu2, Nat.cast_zero, zero_add]
    rw [hτu, hpl_seg V₀ (by omega) ⟨0, by omega⟩ (u / 2) (by linarith) (by linarith)]
    have hmod : (0 + 1) % V₀.length = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hidx_eq V₀ ((0 + 1) % V₀.length) 1 _ (by omega) hmod]
    rfl
  have hTent : ∀ (lam : ℝ) (t : ℝ), t ∈ Set.Ico (0 : ℝ) ((W lam).length : ℝ) →
      plCurve (W lam) t = plCurve V₀ (τ t) + (lam * h_tent t) • (B - M) := by
    rintro lam t ⟨ht0, ht_hi⟩
    rw [hW_len lam] at ht_hi
    by_cases ht1 : t < 1
    · have ht2 : t < 2 := by linarith
      have hW_eval : plCurve (W lam) t = (1 - t) • A + t • B_fn lam := by
        have harg : ((⟨0, by rw [hW_len lam]; omega⟩ : Fin (W lam).length).val : ℝ) + t = t := by
          simp
        have hseg := hpl_seg (W lam) (by rw [hW_len lam]; omega)
          ⟨0, by rw [hW_len lam]; omega⟩ t ht0 ht1
        rw [harg] at hseg
        rw [hseg]
        have hmod : (0 + 1) % (W lam).length = 1 :=
          Nat.mod_eq_of_lt (by rw [hW_len lam]; omega)
        rw [hidx_eq (W lam) _ 1 _ (by rw [hW_len lam]; omega) hmod]
        rfl
      have hV_eval := hV0_head t ht0 ht2
      have hht : h_tent t = t := by dsimp [h_tent]; rw [if_pos ht1]
      rw [hW_eval, hV_eval, hht]
      dsimp [B_fn, M]
      module
    · by_cases ht2 : t < 2
      · have hW_eval : plCurve (W lam) t = (2 - t) • B_fn lam + (t - 1) • C := by
          have harg :
              ((⟨1, by rw [hW_len lam]; omega⟩ : Fin (W lam).length).val : ℝ) + (t - 1) = t := by
            push_cast; ring
          have hseg := hpl_seg (W lam) (by rw [hW_len lam]; omega)
            ⟨1, by rw [hW_len lam]; omega⟩ (t - 1) (by linarith) (by linarith)
          rw [harg] at hseg
          rw [hseg]
          have hmod : (1 + 1) % (W lam).length = 2 :=
            Nat.mod_eq_of_lt (by rw [hW_len lam]; omega)
          have hsub : 1 - (t - 1) = 2 - t := by ring
          rw [hsub, hidx_eq (W lam) _ 2 _ (by rw [hW_len lam]; omega) hmod]
          rfl
        have hV_eval := hV0_head t ht0 ht2
        have hht : h_tent t = 2 - t := by dsimp [h_tent]; rw [if_neg ht1, if_pos ht2]
        rw [hW_eval, hV_eval, hht]
        dsimp [B_fn, M]
        module
      · have ht_ge2 : 2 ≤ t := le_of_not_gt ht2
        let kz : ℤ := Int.floor t
        have hkz_ge2 : (2 : ℤ) ≤ kz := Int.le_floor.mpr (by norm_num; linarith)
        have hkz_nonneg : 0 ≤ kz := by omega
        have hkz_le_t : (kz : ℝ) ≤ t := Int.floor_le t
        have ht_lt_kz1 : t < (kz : ℝ) + 1 := Int.lt_floor_add_one t
        have hkz_lt : kz < ((R.length + 3 : ℕ) : ℤ) := by
          have : (kz : ℝ) < ((R.length + 3 : ℕ) : ℝ) := lt_of_le_of_lt hkz_le_t ht_hi
          exact_mod_cast this
        let k : ℕ := kz.toNat
        have hk_cast : (k : ℤ) = kz := Int.toNat_of_nonneg hkz_nonneg
        have hk_ge2 : 2 ≤ k := by omega
        have hk_lt_W : k < (W lam).length := by rw [hW_len lam]; omega
        have hk1_lt_V : k - 1 < V₀.length := by rw [hV0_len]; omega
        let α : ℝ := t - (k : ℝ)
        have hα0 : 0 ≤ α := by
          dsimp [α]
          have : (k : ℝ) = (kz : ℝ) := by exact_mod_cast hk_cast
          linarith
        have hα1 : α < 1 := by
          dsimp [α]
          have : (k : ℝ) = (kz : ℝ) := by exact_mod_cast hk_cast
          linarith
        have ht_eq : ((⟨k, hk_lt_W⟩ : Fin (W lam).length).val : ℝ) + α = t := by
          dsimp [α]; ring
        have hτ_eq : ((⟨k - 1, hk1_lt_V⟩ : Fin V₀.length).val : ℝ) + α = τ t := by
          dsimp [τ, α]
          rw [if_neg ht2, Nat.cast_sub (by omega : 1 ≤ k)]
          push_cast; ring
        have hht : h_tent t = 0 := by dsimp [h_tent]; rw [if_neg ht1, if_neg ht2]
        have hsegW := hpl_seg (W lam) (by rw [hW_len lam]; omega) ⟨k, hk_lt_W⟩ α hα0 hα1
        rw [ht_eq] at hsegW
        have hsegV := hpl_seg V₀ (by omega) ⟨k - 1, hk1_lt_V⟩ α hα0 hα1
        rw [hτ_eq] at hsegV
        rw [hsegW, hsegV, hht, mul_zero, zero_smul, add_zero]
        let j : ℕ := k - 2
        have hj_lt : j < (C :: R).length := by simp; omega
        have hk_j : k = j + 2 := by omega
        have hk1_j : k - 1 = j + 1 := by omega
        have hshift : ∀ (m : ℕ) (hW : m + 2 < (W lam).length) (hV : m + 1 < V₀.length),
            (W lam)[m + 2]'hW = V₀[m + 1]'hV := fun _ _ _ => rfl
        have hv1 : (W lam)[k]'hk_lt_W = V₀[k - 1]'hk1_lt_V := by
          rw [hidx_eq (W lam) k (j + 2) hk_lt_W (by rw [hW_len lam]; omega) hk_j,
              hidx_eq V₀ (k - 1) (j + 1) hk1_lt_V (by rw [hV0_len]; omega) hk1_j]
          exact hshift j _ _
        have hv2 : (W lam)[(k + 1) % (W lam).length]'(Nat.mod_lt _ (by rw [hW_len lam]; omega)) =
            V₀[((k - 1) + 1) % V₀.length]'(Nat.mod_lt _ (by omega)) := by
          by_cases hk_lt_n : k < R.length + 2
          · have hmW : (k + 1) % (W lam).length = (j + 1) + 2 := by
              rw [hW_len lam, Nat.mod_eq_of_lt (by omega)]
              omega
            have hmV : ((k - 1) + 1) % V₀.length = (j + 1) + 1 := by
              have hk1_add : (k - 1) + 1 = k := by omega
              rw [hk1_add, hV0_len, Nat.mod_eq_of_lt hk_lt_n]
              omega
            rw [hidx_eq (W lam) _ ((j + 1) + 2) _ (by rw [hW_len lam]; omega) hmW,
                hidx_eq V₀ _ ((j + 1) + 1) _ (by rw [hV0_len]; omega) hmV]
            exact hshift (j + 1) _ _
          · have hk_eq_n : k = R.length + 2 := by omega
            have hmW : (k + 1) % (W lam).length = 0 := by
              rw [hW_len lam, hk_eq_n, Nat.mod_self]
            have hmV : ((k - 1) + 1) % V₀.length = 0 := by
              have hk1_add : (k - 1) + 1 = R.length + 2 := by omega
              rw [hk1_add, hV0_len, Nat.mod_self]
            rw [hidx_eq (W lam) _ 0 _ (by rw [hW_len lam]; omega) hmW,
                hidx_eq V₀ _ 0 _ (by omega) hmV]
            rfl
        rw [hv1, hv2]
  have hHull : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ u : ℝ, 0 < u → u < 2 →
      plCurve (W lam) u ∈ convexHull ℝ ({A, B, C} : Set R3) := by
    rintro lam ⟨hlam0, hlam1⟩ u hu0 hu2
    have hConv : Convex ℝ (convexHull ℝ ({A, B, C} : Set R3)) := convex_convexHull ℝ _
    have hA : A ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hB : B ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hC : C ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
    have hM : M ∈ convexHull ℝ ({A, B, C} : Set R3) := by
      have hMeq : M = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • C := by dsimp [M]; module
      rw [hMeq]
      exact hConv hA hC (by norm_num) (by norm_num) (by norm_num)
    have hBlam : B_fn lam ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      hConv hM hB (by linarith) hlam0 (by ring)
    by_cases hu1 : u < 1
    · have hW_eval : plCurve (W lam) u = (1 - u) • A + u • B_fn lam := by
        have harg : ((⟨0, by rw [hW_len lam]; omega⟩ : Fin (W lam).length).val : ℝ) + u = u := by
          simp
        have hseg := hpl_seg (W lam) (by rw [hW_len lam]; omega)
          ⟨0, by rw [hW_len lam]; omega⟩ u (le_of_lt hu0) hu1
        rw [harg] at hseg
        rw [hseg]
        have hmod : (0 + 1) % (W lam).length = 1 :=
          Nat.mod_eq_of_lt (by rw [hW_len lam]; omega)
        rw [hidx_eq (W lam) _ 1 _ (by rw [hW_len lam]; omega) hmod]
        rfl
      rw [hW_eval]
      exact hConv hA hBlam (by linarith) (le_of_lt hu0) (by ring)
    · have hW_eval : plCurve (W lam) u = (2 - u) • B_fn lam + (u - 1) • C := by
        have harg :
            ((⟨1, by rw [hW_len lam]; omega⟩ : Fin (W lam).length).val : ℝ) + (u - 1) = u := by
          push_cast; ring
        have hseg := hpl_seg (W lam) (by rw [hW_len lam]; omega)
          ⟨1, by rw [hW_len lam]; omega⟩ (u - 1) (by linarith) (by linarith)
        rw [harg] at hseg
        rw [hseg]
        have hmod : (1 + 1) % (W lam).length = 2 :=
          Nat.mod_eq_of_lt (by rw [hW_len lam]; omega)
        have hsub : 1 - (u - 1) = 2 - u := by ring
        rw [hsub, hidx_eq (W lam) _ 2 _ (by rw [hW_len lam]; omega) hmod]
        rfl
      rw [hW_eval]
      exact hConv hBlam hC (by linarith) (by linarith) (by ring)
  have hSimp_W : ∀ lam ∈ Set.Icc (0 : ℝ) 1, IsSimplePoly (W lam) := by
    intro lam hlam
    refine ⟨h3_W lam, ?_⟩
    intro s hs_mem t ht_mem heq
    by_cases hlam0 : lam = 0
    · have hs_tent := hTent lam s hs_mem
      have ht_tent := hTent lam t ht_mem
      rw [hs_tent, ht_tent] at heq
      simp only [hlam0, zero_mul, zero_smul, add_zero] at heq
      have hs_dom : τ s ∈ Set.Ico (0 : ℝ) (V₀.length : ℝ) := by
        apply hτ_dom
        rwa [hW_len lam] at hs_mem
      have ht_dom : τ t ∈ Set.Ico (0 : ℝ) (V₀.length : ℝ) := by
        apply hτ_dom
        rwa [hW_len lam] at ht_mem
      exact hτ_inj s t (hSimple.2 (τ s) hs_dom (τ t) ht_dom heq)
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam.1 (Ne.symm hlam0)
      have hNoMix : ∀ u v : ℝ, 0 < u → u < 2 →
          v ∈ Set.Ico (0 : ℝ) ((W lam).length : ℝ) → ¬ (0 < v ∧ v < 2) →
          plCurve (W lam) u ≠ plCurve (W lam) v := by
        intro u v hu0 hu2 hv_mem hv_not hp
        have hu_mem : u ∈ Set.Ico (0 : ℝ) ((W lam).length : ℝ) := by
          rw [hW_len lam]
          exact ⟨le_of_lt hu0, by push_cast; linarith⟩
        have hv_tent := hTent lam v hv_mem
        rw [hh_zero v hv_mem.1 hv_not, mul_zero, zero_smul, add_zero] at hv_tent
        have hv_dom : τ v ∈ Set.Ico (0 : ℝ) (V₀.length : ℝ) := by
          apply hτ_dom
          rwa [hW_len lam] at hv_mem
        have hp_img : plCurve (W lam) u ∈ plPolyImage V₀ := by
          rw [hp, hv_tent]
          exact ⟨τ v, hv_dom, rfl⟩
        have hp_hull : plCurve (W lam) u ∈ convexHull ℝ ({A, B, C} : Set R3) :=
          hHull lam hlam u hu0 hu2
        have hp_seg : plCurve (W lam) u ∈ segment ℝ A C := by
          rw [← hEmpty]
          exact ⟨hp_img, hp_hull⟩
        rw [segment_eq_image] at hp_seg
        rcases hp_seg with ⟨β, ⟨_, _⟩, hβ_eq⟩
        dsimp only at hβ_eq
        have hu_tent := hTent lam u hu_mem
        rw [hV0_head u (le_of_lt hu0) hu2] at hu_tent
        have hlin : (u / 2 - β) • (C - A) + (lam * h_tent u) • (B - M) = 0 := by
          calc (u / 2 - β) • (C - A) + (lam * h_tent u) • (B - M)
            _ = ((1 - u / 2) • A + (u / 2) • C + (lam * h_tent u) • (B - M)) -
                  ((1 - β) • A + β • C) := by module
            _ = plCurve (W lam) u - plCurve (W lam) u := by rw [← hu_tent, hβ_eq]
            _ = 0 := sub_self _
        have hc2 := (hLinIndep (u / 2 - β) (lam * h_tent u) hlin).2
        have hpos : 0 < lam * h_tent u := mul_pos hlam_pos (hh_pos u hu0 hu2)
        linarith
      by_cases hs_in : 0 < s ∧ s < 2 <;> by_cases ht_in : 0 < t ∧ t < 2
      · have hs_tent := hTent lam s hs_mem
        have ht_tent := hTent lam t ht_mem
        rw [hV0_head s (le_of_lt hs_in.1) hs_in.2] at hs_tent
        rw [hV0_head t (le_of_lt ht_in.1) ht_in.2] at ht_tent
        have hlin : ((s - t) / 2) • (C - A) + (lam * (h_tent s - h_tent t)) • (B - M) = 0 := by
          calc ((s - t) / 2) • (C - A) + (lam * (h_tent s - h_tent t)) • (B - M)
            _ = ((1 - s / 2) • A + (s / 2) • C + (lam * h_tent s) • (B - M)) -
                  ((1 - t / 2) • A + (t / 2) • C + (lam * h_tent t) • (B - M)) := by module
            _ = plCurve (W lam) s - plCurve (W lam) t := by rw [← hs_tent, ← ht_tent]
            _ = 0 := sub_eq_zero.mpr heq
        have hc1 := (hLinIndep ((s - t) / 2) (lam * (h_tent s - h_tent t)) hlin).1
        linarith
      · exact (hNoMix s t hs_in.1 hs_in.2 ht_mem ht_in heq).elim
      · exact (hNoMix t s ht_in.1 ht_in.2 hs_mem hs_in heq.symm).elim
      · have hs_tent := hTent lam s hs_mem
        have ht_tent := hTent lam t ht_mem
        rw [hh_zero s hs_mem.1 hs_in, mul_zero, zero_smul, add_zero] at hs_tent
        rw [hh_zero t ht_mem.1 ht_in, mul_zero, zero_smul, add_zero] at ht_tent
        rw [hs_tent, ht_tent] at heq
        have hs_dom : τ s ∈ Set.Ico (0 : ℝ) (V₀.length : ℝ) := by
          apply hτ_dom
          rwa [hW_len lam] at hs_mem
        have ht_dom : τ t ∈ Set.Ico (0 : ℝ) (V₀.length : ℝ) := by
          apply hτ_dom
          rwa [hW_len lam] at ht_mem
        exact hτ_inj s t (hSimple.2 (τ s) hs_dom (τ t) ht_dom heq)
  have hSimpleClear : ∀ (V : List R3), IsSimplePoly V →
      (∀ i j : Fin V.length, i ≠ j → V[i.val]'i.isLt ≠ V[j.val]'j.isLt) ∧
      (∀ k j : Fin V.length, j.val ≠ k.val → (j.val + 1) % V.length ≠ k.val →
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          V[k.val]'k.isLt ≠
            (1 - s) • V[j.val]'j.isLt +
              s • V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∧
      (∀ (ε L : ℝ), 0 < ε → ε ≤ 1 / 4 → 0 ≤ L →
        (∀ i : Fin V.length,
          ‖V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) -
              V[i.val]'i.isLt‖ ≤ L) →
        (∀ i j : Fin V.length, i ≠ j →
          2 * (ε * L) < dist (V[i.val]'i.isLt) (V[j.val]'j.isLt)) →
        (∀ k j : Fin V.length, j.val ≠ k.val → (j.val + 1) % V.length ≠ k.val →
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ε * L < dist (V[k.val]'k.isLt)
              ((1 - s) • V[j.val]'j.isLt +
                s • V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) →
        ValidRoundingRadius V ε) := by
    intro V ⟨h3, hInj⟩
    have hn_pos : 0 < V.length := by omega
    have hne : V.length ≠ 0 := by omega
    have hVertNe : ∀ i j : Fin V.length, i ≠ j → V[i.val]'i.isLt ≠ V[j.val]'j.isLt := by
      intro i j hij heq
      have hvi : plCurve V (i.val : ℝ) = V[i.val]'i.isLt := by
        simpa using hpl_seg V hne i 0 le_rfl zero_lt_one
      have hvj : plCurve V (j.val : ℝ) = V[j.val]'j.isLt := by
        simpa using hpl_seg V hne j 0 le_rfl zero_lt_one
      have hmi : (i.val : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr i.isLt⟩
      have hmj : (j.val : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr j.isLt⟩
      have hij_val : (i.val : ℝ) = (j.val : ℝ) := by
        apply hInj _ hmi _ hmj
        rw [hvi, hvj, heq]
      exact hij (Fin.ext (Nat.cast_injective hij_val))
    have hSegNe : ∀ k j : Fin V.length, j.val ≠ k.val → (j.val + 1) % V.length ≠ k.val →
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          V[k.val]'k.isLt ≠
            (1 - s) • V[j.val]'j.isLt +
              s • V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) := by
      rintro k j hjk1 hjk2 s ⟨hs0, hs1⟩ hEq
      rcases lt_or_eq_of_le hs1 with hs_lt | rfl
      · have hvk : plCurve V (k.val : ℝ) = V[k.val]'k.isLt := by
          simpa using hpl_seg V hne k 0 le_rfl zero_lt_one
        have hpl_j := hpl_seg V hne j s hs0 hs_lt
        have hmk : (k.val : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
          ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k.isLt⟩
        have hmj : (j.val : ℝ) + s ∈ Set.Ico (0 : ℝ) (V.length : ℝ) := by
          have hj_le : (j.val : ℝ) + 1 ≤ (V.length : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt j.isLt
          exact ⟨by positivity, by linarith⟩
        have heq_t : (j.val : ℝ) + s = (k.val : ℝ) := by
          apply hInj _ hmj _ hmk
          rw [hpl_j, hvk, hEq]
        have hfl_eq : Int.floor ((j.val : ℝ) + s) = Int.floor (k.val : ℝ) := by rw [heq_t]
        have hfl_j : Int.floor ((j.val : ℝ) + s) = (j.val : ℤ) := by
          rw [Int.floor_eq_iff]
          exact ⟨by simp [hs0], by push_cast; linarith⟩
        rw [hfl_j, Int.floor_natCast] at hfl_eq
        exact hjk1 (Int.ofNat.inj hfl_eq)
      · simp only [sub_self, zero_smul, one_smul, zero_add] at hEq
        let j_next : Fin V.length := ⟨(j.val + 1) % V.length, Nat.mod_lt _ hn_pos⟩
        have hkj_ne : k ≠ j_next := fun h => hjk2 (by rw [h])
        exact hVertNe k j_next hkj_ne hEq
    refine ⟨hVertNe, hSegNe, ?_⟩
    intro ε L hε0 hε1 hL0 hEdge hVV hVE
    have hTri_ball : ∀ k : Fin V.length,
        cornerTri V ε k ⊆ Metric.closedBall (V[k.val]'k.isLt) (ε * L) := by
      intro k
      apply convexHull_min _ (convex_closedBall _ _)
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases hp with rfl | rfl | rfl
      · rw [hpl_minus V h3 k ε hε0 hε1]
        let prev : Fin V.length := ⟨(k.val + V.length - 1) % V.length, Nat.mod_lt _ hn_pos⟩
        have hps : (prev.val + 1) % V.length = k.val := hprev_succ V.length h3 k
        have heq : (ε • V[prev.val]'prev.isLt + (1 - ε) • V[k.val]'k.isLt) - V[k.val]'k.isLt =
            ε • (V[prev.val]'prev.isLt - V[k.val]'k.isLt) := by
          module
        rw [heq, norm_smul, Real.norm_of_nonneg (le_of_lt hε0), norm_sub_rev]
        have hvk_eq : V[k.val]'k.isLt =
            V[(prev.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt prev.isLt)) :=
          (hidx_eq V _ k.val _ k.isLt hps).symm
        rw [hvk_eq]
        exact mul_le_mul_of_nonneg_left (hEdge prev) (le_of_lt hε0)
      · simp only [sub_self, norm_zero]
        exact mul_nonneg (le_of_lt hε0) hL0
      · rw [hpl_plus V h3 k ε hε0 hε1]
        have heq : ((1 - ε) • V[k.val]'k.isLt +
            ε • V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) - V[k.val]'k.isLt =
            ε • (V[(k.val + 1) % V.length]'(Nat.mod_lt _ hn_pos) - V[k.val]'k.isLt) := by
          module
        rw [heq, norm_smul, Real.norm_of_nonneg (le_of_lt hε0)]
        exact mul_le_mul_of_nonneg_left (hEdge k) (le_of_lt hε0)
    have hTrunc_sub : ∀ j : Fin V.length,
        truncSeg V ε j ⊆
          segment ℝ (V[j.val]'j.isLt) (V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
      intro j
      unfold truncSeg
      have hp1 : plCurve V ((j.val : ℝ) + ε) ∈
          segment ℝ (V[j.val]'j.isLt) (V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
        rw [hpl_plus V h3 j ε hε0 hε1, segment_eq_image]
        exact ⟨ε, ⟨le_of_lt hε0, by linarith⟩, rfl⟩
      have hp2 : plCurve V ((j.val : ℝ) + 1 - ε) ∈
          segment ℝ (V[j.val]'j.isLt) (V[(j.val + 1) % V.length]'(Nat.mod_lt _ hn_pos)) := by
        have harg : (j.val : ℝ) + 1 - ε = (j.val : ℝ) + (1 - ε) := by ring
        rw [harg, hpl_seg V hne j (1 - ε) (by linarith) (by linarith), segment_eq_image]
        exact ⟨1 - ε, ⟨by linarith, by linarith⟩, rfl⟩
      exact (convex_segment _ _).segment_subset hp1 hp2
    refine ⟨h3, hε0, hε1, ?_, ?_⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      have h1 := Metric.mem_closedBall.mp (hTri_ball i hxi)
      have h2 := Metric.mem_closedBall.mp (hTri_ball j hxj)
      have htri : dist (V[i.val]'i.isLt) (V[j.val]'j.isLt) ≤
          dist (V[i.val]'i.isLt) x + dist x (V[j.val]'j.isLt) := dist_triangle _ _ _
      rw [dist_comm (V[i.val]'i.isLt) x] at htri
      linarith [hVV i j hij]
    · intro k j hjk1 hjk2
      rw [Set.disjoint_left]
      intro x hxk hxj
      have hx_ball := Metric.mem_closedBall.mp (hTri_ball k hxk)
      rw [dist_comm] at hx_ball
      have hx_seg := hTrunc_sub j hxj
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨s, hs_mem, rfl⟩
      dsimp only at hx_ball ⊢
      linarith [hVE k j hjk1 hjk2 s hs_mem]
  have hCompactClear : ∀ (m : ℕ), 3 ≤ m → ∀ (u : Fin m → ℝ → R3),
      (∀ i : Fin m, Continuous (u i)) →
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin m, i ≠ j → u i lam ≠ u j lam) →
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ k j : Fin m, j.val ≠ k.val → (j.val + 1) % m ≠ k.val →
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          u k lam ≠ (1 - s) • u j lam +
            s • u ⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ lam) →
      ∃ (L δ : ℝ), 0 ≤ L ∧ 0 < δ ∧
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin m,
          ‖u ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ lam - u i lam‖ ≤ L) ∧
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin m, i ≠ j → δ ≤ dist (u i lam) (u j lam)) ∧
        (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ k j : Fin m, j.val ≠ k.val → (j.val + 1) % m ≠ k.val →
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            δ ≤ dist (u k lam)
              ((1 - s) • u j lam +
                s • u ⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ lam)) := by
    intro m _ u hCont hVertNe hSegNe
    let K₁ : Set ℝ := Set.Icc (0 : ℝ) 1
    have h0_K₁ : (0 : ℝ) ∈ K₁ := ⟨le_rfl, zero_le_one⟩
    have hK₁_ne : K₁.Nonempty := ⟨0, h0_K₁⟩
    let K₂ : Set (ℝ × ℝ) := K₁ ×ˢ K₁
    have hK₂_comp : IsCompact K₂ := isCompact_Icc.prod isCompact_Icc
    have hK₂_ne : K₂.Nonempty := ⟨(0, 0), ⟨h0_K₁, h0_K₁⟩⟩
    let edgeFn : Fin m → ℝ → ℝ := fun i lam =>
      ‖u ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ lam - u i lam‖
    have hMax_ex : ∀ i : Fin m, ∃ lam₀ ∈ K₁, IsMaxOn (edgeFn i) K₁ lam₀ := fun i =>
      isCompact_Icc.exists_isMaxOn hK₁_ne (((hCont _).sub (hCont i)).norm).continuousOn
    choose lam_max _ hlam_max using hMax_ex
    let L : ℝ := ∑ i : Fin m, edgeFn i (lam_max i)
    have hL_nn : 0 ≤ L := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have hL_bound : ∀ lam ∈ K₁, ∀ i : Fin m, edgeFn i lam ≤ L := by
      intro lam hlam i
      have h1 : edgeFn i lam ≤ edgeFn i (lam_max i) := isMaxOn_iff.mp (hlam_max i) lam hlam
      have h2 : edgeFn i (lam_max i) ≤ L :=
        Finset.single_le_sum (f := fun j => edgeFn j (lam_max j))
          (fun j _ => norm_nonneg _) (Finset.mem_univ i)
      exact le_trans h1 h2
    let δ_seq : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1)
    have hEv_le : ∀ d : ℝ, 0 < d → ∀ᶠ N : ℕ in Filter.atTop, δ_seq N ≤ d := by
      intro d hd
      rw [Filter.eventually_atTop]
      refine ⟨Nat.ceil (1 / d), fun N hN => ?_⟩
      have h1 : 1 / d ≤ (Nat.ceil (1 / d) : ℝ) := Nat.le_ceil (1 / d)
      have h2 : (Nat.ceil (1 / d) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      dsimp [δ_seq]
      rw [div_le_iff₀ hden]
      have := (div_le_iff₀ hd).mp (show 1 / d ≤ (N : ℝ) + 1 by linarith)
      linarith
    have hEvA : ∀ᶠ N : ℕ in Filter.atTop,
        ∀ i j : Fin m, i ≠ j → ∀ lam ∈ K₁, δ_seq N ≤ dist (u i lam) (u j lam) := by
      rw [Filter.eventually_all]
      intro i
      rw [Filter.eventually_all]
      intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall (fun _ hne => (hne hij).elim)
      · let f : ℝ → ℝ := fun lam => dist (u i lam) (u j lam)
        obtain ⟨lam₀, hlam₀_mem, hlam₀_min⟩ :=
          isCompact_Icc.exists_isMinOn hK₁_ne ((hCont i).dist (hCont j)).continuousOn
        have hd_pos : 0 < f lam₀ := dist_pos.mpr (hVertNe lam₀ hlam₀_mem i j hij)
        filter_upwards [hEv_le (f lam₀) hd_pos] with N hN _ lam hlam
        exact le_trans hN (isMinOn_iff.mp hlam₀_min lam hlam)
    have hEvB : ∀ᶠ N : ℕ in Filter.atTop,
        ∀ k j : Fin m, j.val ≠ k.val → (j.val + 1) % m ≠ k.val →
          ∀ lam ∈ K₁, ∀ s ∈ K₁,
            δ_seq N ≤ dist (u k lam)
              ((1 - s) • u j lam +
                s • u ⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ lam) := by
      rw [Filter.eventually_all]
      intro k
      rw [Filter.eventually_all]
      intro j
      by_cases hjk : j.val = k.val ∨ (j.val + 1) % m = k.val
      · exact Filter.Eventually.of_forall
          (fun _ h1 h2 => hjk.elim (fun h => (h1 h).elim) (fun h => (h2 h).elim))
      · have hjk1 : j.val ≠ k.val := fun h => hjk (Or.inl h)
        have hjk2 : (j.val + 1) % m ≠ k.val := fun h => hjk (Or.inr h)
        let j_next : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
        let g : ℝ × ℝ → ℝ := fun p =>
          dist (u k p.1) ((1 - p.2) • u j p.1 + p.2 • u j_next p.1)
        have hg_cont : Continuous g :=
          ((hCont k).comp continuous_fst).dist
            ((((continuous_const.sub continuous_snd).smul ((hCont j).comp continuous_fst))).add
              (continuous_snd.smul ((hCont j_next).comp continuous_fst)))
        obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK₂_comp.exists_isMinOn hK₂_ne hg_cont.continuousOn
        have hd_pos : 0 < g p₀ :=
          dist_pos.mpr (hSegNe p₀.1 hp₀_mem.1 k j hjk1 hjk2 p₀.2 hp₀_mem.2)
        filter_upwards [hEv_le (g p₀) hd_pos] with N hN _ _ lam hlam s hs
        exact le_trans hN (isMinOn_iff.mp hp₀_min (lam, s) ⟨hlam, hs⟩)
    obtain ⟨N₀, hNA, hNB⟩ := (hEvA.and hEvB).exists
    exact ⟨L, δ_seq N₀, hL_nn, by dsimp [δ_seq]; positivity, hL_bound,
      fun lam hlam i j hij => hNA i j hij lam hlam,
      fun lam hlam k j hjk1 hjk2 s hs => hNB k j hjk1 hjk2 lam hlam s hs⟩
  let u₀ : Fin V₀.length → ℝ → R3 := fun i _ => V₀[i.val]'i.isLt
  rcases hSimpleClear V₀ hSimple with ⟨hVertNe0, hSegNe0, hValidCrit0⟩
  obtain ⟨L₀, δ₀, hL₀_nn, hδ₀_pos, hEdge0, hVV0, hVE0⟩ :=
    hCompactClear V₀.length h3_V0 u₀ (fun _ => continuous_const)
      (fun _ _ => hVertNe0) (fun _ _ => hSegNe0)
  let u₁ : Fin (R.length + 3) → ℝ → R3 := fun i lam => (W lam)[i.val]'i.isLt
  have hu₁_cont : ∀ i : Fin (R.length + 3), Continuous (u₁ i) := by
    rintro ⟨_ | _ | r, hi⟩
    · exact continuous_const
    · change Continuous B_fn
      exact (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    · have hr : r < (C :: R).length := by simpa using hi
      have hfn : u₁ ⟨r + 2, hi⟩ = fun _ => (C :: R)[r]'hr := funext (fun _ => rfl)
      rw [hfn]
      exact continuous_const
  obtain ⟨L₁, δ₁, hL₁_nn, hδ₁_pos, hEdge1, hVV1, hVE1⟩ :=
    hCompactClear (R.length + 3) (by omega) u₁ hu₁_cont
      (fun lam hlam => (hSimpleClear (W lam) (hSimp_W lam hlam)).1)
      (fun lam hlam => (hSimpleClear (W lam) (hSimp_W lam hlam)).2.1)
  let L : ℝ := max L₀ L₁
  let δ : ℝ := min δ₀ δ₁
  have hL_nn : 0 ≤ L := le_max_of_le_left hL₀_nn
  have hden_pos : 0 < 4 * L + 1 := by linarith
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
  let ε₀ : ℝ := min (1 / 8 : ℝ) (δ / (4 * L + 1))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (div_pos hδ_pos hden_pos)
  have hε₀_le8 : ε₀ ≤ 1 / 8 := min_le_left _ _
  have hε₀_le4 : ε₀ ≤ 1 / 4 := by linarith
  have hε₀_prod : ε₀ * (4 * L + 1) ≤ δ :=
    (le_div_iff₀ hden_pos).mp (min_le_right _ _)
  have h2εL₀ : 2 * (ε₀ * L₀) < δ₀ := by
    have hL₀_le : L₀ ≤ L := le_max_left _ _
    have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
    have hlt : 2 * (ε₀ * L₀) < ε₀ * (4 * L + 1) := by
      have : 2 * L₀ < 4 * L + 1 := by linarith
      calc 2 * (ε₀ * L₀) = ε₀ * (2 * L₀) := by ring
        _ < ε₀ * (4 * L + 1) := mul_lt_mul_of_pos_left this hε₀_pos
    linarith
  have hεL₀ : ε₀ * L₀ < δ₀ := by
    have : 0 ≤ ε₀ * L₀ := mul_nonneg (le_of_lt hε₀_pos) hL₀_nn
    linarith
  have h2εL₁ : 2 * (ε₀ * L₁) < δ₁ := by
    have hL₁_le : L₁ ≤ L := le_max_right _ _
    have hδ_le1 : δ ≤ δ₁ := min_le_right _ _
    have hlt : 2 * (ε₀ * L₁) < ε₀ * (4 * L + 1) := by
      have : 2 * L₁ < 4 * L + 1 := by linarith
      calc 2 * (ε₀ * L₁) = ε₀ * (2 * L₁) := by ring
        _ < ε₀ * (4 * L + 1) := mul_lt_mul_of_pos_left this hε₀_pos
    linarith
  have hεL₁ : ε₀ * L₁ < δ₁ := by
    have : 0 ≤ ε₀ * L₁ := mul_nonneg (le_of_lt hε₀_pos) hL₁_nn
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hVal0 : ValidRoundingRadius V₀ ε₀ :=
    hValidCrit0 ε₀ L₀ hε₀_pos hε₀_le4 hL₀_nn
      (fun i => hEdge0 0 h0_mem i)
      (fun i j hij => lt_of_lt_of_le h2εL₀ (hVV0 0 h0_mem i j hij))
      (fun k j hjk1 hjk2 s hs => lt_of_lt_of_le hεL₀ (hVE0 0 h0_mem k j hjk1 hjk2 s hs))
  refine ⟨ε₀, hε₀_pos, hε₀_le8, hVal0, ?_⟩
  intro lam hlam
  refine ⟨hSimp_W lam hlam, ?_⟩
  exact (hSimpleClear (W lam) (hSimp_W lam hlam)).2.2 ε₀ L₁ hε₀_pos hε₀_le4 hL₁_nn
    (fun i => hEdge1 lam hlam i)
    (fun i j hij => lt_of_lt_of_le h2εL₁ (hVV1 lam hlam i j hij))
    (fun k j hjk1 hjk2 s hs => lt_of_lt_of_le hεL₁ (hVE1 lam hlam k j hjk1 hjk2 s hs))


theorem reindexing_smooth_corner_round_invariance : (∀ (v : R3) (vs : List R3),
      (IsSimplePoly (v :: vs) ↔ IsSimplePoly (vs ++ [v])) ∧
      plPolyImage (v :: vs) = plPolyImage (vs ++ [v]) ∧
      (∀ ε : ℝ, ValidRoundingRadius (v :: vs) ε ↔ ValidRoundingRadius (vs ++ [v]) ε) ∧
      (∀ ε : ℝ,
        Set.range (smoothCornerRound (v :: vs) ε) =
          Set.range (smoothCornerRound (vs ++ [v]) ε))) ∧
    (∀ (V : List R3) (ε : ℝ),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      Set.range (smoothCornerRound V ε) = Set.range (smoothCornerRound V.reverse ε)) :=
by
  have getElem_congr_idx : ∀ {L : List R3} {i j : ℕ} (h : i = j)
      (hi : i < L.length) (hj : j < L.length), L[i]'hi = L[j]'hj := by
    intro L i j h hi hj
    subst h
    rfl
  have hidx_succ : ∀ (m : ℤ) (n : ℕ), 0 < n →
      ((m + 1) % (n : ℤ)).toNat = ((m % (n : ℤ)).toNat + 1) % n := by
    intro m n hn
    have hn_z : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
    have hm0 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (ne_of_gt hn_z)
    have hm1 : 0 ≤ (m + 1) % (n : ℤ) := Int.emod_nonneg (m + 1) (ne_of_gt hn_z)
    have hz : (((m + 1) % (n : ℤ)).toNat : ℤ) = ((((m % (n : ℤ)).toNat + 1) % n : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hm1, Int.natCast_emod]
      push_cast
      rw [Int.toNat_of_nonneg hm0, Int.emod_add_emod]
    exact_mod_cast hz
  have hpl_per : ∀ (W : List R3) (t : ℝ), plCurve W (t + (W.length : ℝ)) = plCurve W t := by
    intro W t
    unfold plCurve
    split_ifs with h
    · rfl
    · have hn_ne : (W.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
      have hdiv : (t + (W.length : ℝ)) / (W.length : ℝ) = t / (W.length : ℝ) + 1 := by
        rw [add_div, div_self hn_ne]
      have hs : (t + (W.length : ℝ)) -
          (W.length : ℝ) * (Int.floor ((t + (W.length : ℝ)) / (W.length : ℝ)) : ℝ) =
          t - (W.length : ℝ) * (Int.floor (t / (W.length : ℝ)) : ℝ) := by
        rw [hdiv, Int.floor_add_one]
        push_cast
        ring
      dsimp only
      simp only [hs]
  have hpl_per_nat : ∀ (W : List R3) (m : ℕ) (t : ℝ),
      plCurve W (t + (m : ℝ) * (W.length : ℝ)) = plCurve W t := by
    intro W m
    induction m with
    | zero => intro t; simp
    | succ m ih =>
        intro t
        have heq : t + ((m + 1 : ℕ) : ℝ) * (W.length : ℝ) =
            (t + (m : ℝ) * (W.length : ℝ)) + (W.length : ℝ) := by push_cast; ring
        rw [heq, hpl_per, ih]
  have hpl_per_int : ∀ (W : List R3) (q : ℤ) (t : ℝ),
      plCurve W (t + (q : ℝ) * (W.length : ℝ)) = plCurve W t := by
    intro W q t
    cases q with
    | ofNat m => simpa using hpl_per_nat W m t
    | negSucc m =>
        have h1 := hpl_per_nat W (m + 1) (t + (Int.negSucc m : ℝ) * (W.length : ℝ))
        have heq : (t + (Int.negSucc m : ℝ) * (W.length : ℝ)) +
            ((m + 1 : ℕ) : ℝ) * (W.length : ℝ) = t := by push_cast; ring
        rw [heq] at h1
        exact h1.symm
  have hpl_seg : ∀ (W : List R3) (hne : W.length ≠ 0) (m : Fin W.length) (α : ℝ),
      0 ≤ α → α < 1 →
      plCurve W ((m.val : ℝ) + α) =
        (1 - α) • W[m.val]'m.isLt +
          α • W[(m.val + 1) % W.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) := by
    intro W hne m α hα0 hα1
    have hn_pos : (0 : ℝ) < (W.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hm_le : (m.val : ℝ) + 1 ≤ (W.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt m.isLt
    have ht0 : 0 ≤ (m.val : ℝ) + α := by positivity
    have htn : (m.val : ℝ) + α < (W.length : ℝ) := by linarith
    have hfl_div : Int.floor (((m.val : ℝ) + α) / (W.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp; positivity, by simp [(div_lt_one hn_pos).mpr htn]⟩
    have hfl_s : Int.floor ((m.val : ℝ) + α) = (m.val : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp [hα0], by push_cast; linarith⟩
    have hmod : m.val % W.length = m.val := Nat.mod_eq_of_lt m.isLt
    unfold plCurve
    simp only [hne, ↓reduceDIte, hfl_div, Int.cast_zero, mul_zero, sub_zero,
      hfl_s, Int.toNat_natCast, add_sub_cancel_left, hmod]
  constructor
  · 
    intro v vs
    let V₁ : List R3 := v :: vs
    let V₂ : List R3 := vs ++ [v]
    let n : ℕ := V₁.length
    have hLen₁ : V₁.length = n := rfl
    have hLen₂ : V₂.length = n := by simp [V₁, V₂, n]
    have hn_pos : 0 < n := by simp [V₁, n]
    have hne₁ : V₁.length ≠ 0 := by omega
    have hne₂ : V₂.length ≠ 0 := by omega
    have hGet_cyc : ∀ (m : ℕ) (hm₂ : m < V₂.length) (hm₁ : (m + 1) % n < V₁.length),
        V₂[m]'hm₂ = V₁[(m + 1) % n]'hm₁ := by
      intro m hm₂ hm₁
      by_cases hlt : m < vs.length
      · have hmod : (m + 1) % n = m + 1 := Nat.mod_eq_of_lt (by simp [V₁, n]; omega)
        have hm₁' : m + 1 < V₁.length := by simp [V₁]; omega
        rw [getElem_congr_idx hmod hm₁ hm₁']
        change (vs ++ [v])[m]'hm₂ = (v :: vs)[m + 1]'hm₁'
        rw [List.getElem_append_left hlt, List.getElem_cons_succ]
      · have hm_eq : m = vs.length := by simp [V₂] at hm₂; omega
        have hmod : (m + 1) % n = 0 := by
          have : m + 1 = n := by simp [V₁, n, hm_eq]
          rw [this, Nat.mod_self]
        have hm₂' : vs.length < V₂.length := by simp [V₂]
        have hm₁' : 0 < V₁.length := hn_pos
        rw [getElem_congr_idx hm_eq hm₂ hm₂', getElem_congr_idx hmod hm₁ hm₁']
        change (vs ++ [v])[vs.length]'hm₂' = (v :: vs)[0]'hm₁'
        rw [List.getElem_append_right (le_refl _)]
        simp
    have hGet_mod : ∀ (k : ℕ) (hk₂ : k % V₂.length < V₂.length) (hk₁ : (k + 1) % n < V₁.length),
        V₂[k % V₂.length]'hk₂ = V₁[(k + 1) % n]'hk₁ := by
      intro k hk₂ hk₁
      have hmod_eq : ((k % V₂.length) + 1) % n = (k + 1) % n := by
        rw [hLen₂, Nat.mod_add_mod]
      have hk₁' : ((k % V₂.length) + 1) % n < V₁.length := by
        rw [hLen₁]; exact Nat.mod_lt _ hn_pos
      rw [hGet_cyc (k % V₂.length) hk₂ hk₁', getElem_congr_idx hmod_eq hk₁' hk₁]
    have hpl_shift : ∀ t : ℝ, plCurve V₂ t = plCurve V₁ (t + 1) := by
      intro t
      have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      let q : ℤ := Int.floor (t / (n : ℝ))
      let s : ℝ := t - (n : ℝ) * (q : ℝ)
      have hs0 : 0 ≤ s := by
        have h1 : (q : ℝ) ≤ t / (n : ℝ) := Int.floor_le _
        have := (le_div_iff₀ hn_rpos).mp h1
        dsimp [s]; linarith
      have hsn : s < (n : ℝ) := by
        have h2 : t / (n : ℝ) < (q : ℝ) + 1 := Int.lt_floor_add_one _
        have := (div_lt_iff₀ hn_rpos).mp h2
        dsimp [s]; linarith
      let k : ℕ := (Int.floor s).toNat
      have hfl_nn : 0 ≤ Int.floor s := by
        have hlt1 : (-1 : ℝ) < (Int.floor s : ℝ) := by linarith [Int.lt_floor_add_one s]
        have hlt_z : (-1 : ℤ) < Int.floor s := by exact_mod_cast hlt1
        omega
      have hk_cast : (k : ℝ) = (Int.floor s : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      have hk_lt : k < n := by
        have hlt_r : (Int.floor s : ℝ) < ((n : ℤ) : ℝ) := by
          push_cast; linarith [Int.floor_le s]
        have hlt_z : Int.floor s < (n : ℤ) := by exact_mod_cast hlt_r
        have hk_z : (k : ℤ) < (n : ℤ) := by rwa [Int.toNat_of_nonneg hfl_nn]
        exact Int.ofNat_lt.mp hk_z
      let α : ℝ := s - (k : ℝ)
      have hα0 : 0 ≤ α := by
        dsimp [α]; rw [hk_cast]; linarith [Int.floor_le s]
      have hα1 : α < 1 := by
        dsimp [α]; rw [hk_cast]; linarith [Int.lt_floor_add_one s]
      have ht_eq : t = ((k : ℝ) + α) + (q : ℝ) * (V₂.length : ℝ) := by
        rw [hLen₂]; dsimp [α, s]; ring
      have ht1_eq : t + 1 = (((k + 1 : ℕ) : ℝ) + α) + (q : ℝ) * (V₁.length : ℝ) := by
        rw [hLen₁]; dsimp [α, s]; push_cast; ring
      have hL_per : plCurve V₂ t = plCurve V₂ ((k : ℝ) + α) := by
        rw [ht_eq, hpl_per_int V₂ q ((k : ℝ) + α)]
      have hR_per : plCurve V₁ (t + 1) = plCurve V₁ (((k + 1 : ℕ) : ℝ) + α) := by
        rw [ht1_eq, hpl_per_int V₁ q (((k + 1 : ℕ) : ℝ) + α)]
      rw [hL_per, hR_per]
      let m₂ : Fin V₂.length := ⟨k, by rw [hLen₂]; exact hk_lt⟩
      rw [show (k : ℝ) + α = (m₂.val : ℝ) + α from rfl,
          hpl_seg V₂ hne₂ m₂ α hα0 hα1]
      by_cases hk1 : k + 1 < n
      · let m₁ : Fin V₁.length := ⟨k + 1, by rw [hLen₁]; exact hk1⟩
        rw [show ((k + 1 : ℕ) : ℝ) + α = (m₁.val : ℝ) + α from rfl,
            hpl_seg V₁ hne₁ m₁ α hα0 hα1]
        have hv1 : V₂[k]'m₂.isLt = V₁[k + 1]'m₁.isLt := by
          have hmod : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt hk1
          have hm₁' : (k + 1) % n < V₁.length := by rw [hLen₁]; exact Nat.mod_lt _ hn_pos
          rw [hGet_cyc k m₂.isLt hm₁', getElem_congr_idx hmod hm₁' m₁.isLt]
        have hv2 : V₂[(k + 1) % V₂.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne₂)) =
            V₁[(k + 1 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne₁)) :=
          hGet_mod (k + 1) _ _
        dsimp [m₂, m₁] at hv1 hv2 ⊢
        rw [hv1, hv2]
      · have hk_eq : k + 1 = n := by omega
        let m₁ : Fin V₁.length := ⟨0, hn_pos⟩
        have harg : ((k + 1 : ℕ) : ℝ) + α = ((m₁.val : ℝ) + α) + (V₁.length : ℝ) := by
          dsimp [m₁]
          rw [hLen₁, hk_eq]
          push_cast
          ring
        rw [harg, hpl_per V₁ ((m₁.val : ℝ) + α), hpl_seg V₁ hne₁ m₁ α hα0 hα1]
        have hv1 : V₂[k]'m₂.isLt = V₁[0]'m₁.isLt := by
          have hmod : (k + 1) % n = 0 := by rw [hk_eq, Nat.mod_self]
          have hm₁' : (k + 1) % n < V₁.length := by rw [hLen₁]; exact Nat.mod_lt _ hn_pos
          rw [hGet_cyc k m₂.isLt hm₁', getElem_congr_idx hmod hm₁' m₁.isLt]
        have hv2 : V₂[(k + 1) % V₂.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne₂)) =
            V₁[(0 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hne₁)) := by
          have hm₁' : (k + 1 + 1) % n < V₁.length := by rw [hLen₁]; exact Nat.mod_lt _ hn_pos
          have hmod : (k + 1 + 1) % n = (0 + 1) % V₁.length := by
            rw [hLen₁, hk_eq, zero_add, Nat.add_comm n 1, Nat.add_mod_right]
          rw [hGet_mod (k + 1) _ hm₁', getElem_congr_idx hmod hm₁' _]
        dsimp [m₂, m₁] at hv1 hv2 ⊢
        rw [hv1, hv2]
    let I : Set ℝ := Set.Ico (0 : ℝ) (n : ℝ)
    let φ : ℝ → ℝ := fun x => if x < (n : ℝ) - 1 then x + 1 else x + 1 - (n : ℝ)
    let ψ : ℝ → ℝ := fun y => if y < 1 then y + (n : ℝ) - 1 else y - 1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hφ_mem : ∀ x ∈ I, φ x ∈ I := by
      rintro x ⟨hx0, hxn⟩
      dsimp [φ, I]
      split_ifs with h
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hψ_mem : ∀ y ∈ I, ψ y ∈ I := by
      rintro y ⟨hy0, hyn⟩
      dsimp [ψ, I]
      split_ifs with h
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hψφ : ∀ x ∈ I, ψ (φ x) = x := by
      rintro x ⟨hx0, hxn⟩
      dsimp [φ, ψ]
      split_ifs with h1 h2 h3
      · linarith
      · ring
      · ring
      · linarith
    have hφψ : ∀ y ∈ I, φ (ψ y) = y := by
      rintro y ⟨hy0, hyn⟩
      dsimp [φ, ψ]
      split_ifs with h1 h2 h3
      · linarith
      · ring
      · ring
      · linarith
    have hpl_φ : ∀ x ∈ I, plCurve V₁ (φ x) = plCurve V₂ x := by
      intro x _
      rw [hpl_shift x]
      dsimp [φ]
      split_ifs with h
      · rfl
      · have hper := hpl_per V₁ (x + 1 - (n : ℝ))
        rw [hLen₁] at hper
        have heq : (x + 1 - (n : ℝ)) + (n : ℝ) = x + 1 := by ring
        rw [heq] at hper
        exact hper.symm
    have hpl_ψ : ∀ y ∈ I, plCurve V₂ (ψ y) = plCurve V₁ y := by
      intro y hy
      rw [← hpl_φ (ψ y) (hψ_mem y hy), hφψ y hy]
    refine ⟨?_, ?_, ?_, ?_⟩
    · 
      unfold IsSimplePoly
      change (3 ≤ V₁.length ∧ ∀ s ∈ Set.Ico (0 : ℝ) (V₁.length : ℝ),
          ∀ t ∈ Set.Ico (0 : ℝ) (V₁.length : ℝ), plCurve V₁ s = plCurve V₁ t → s = t) ↔
        (3 ≤ V₂.length ∧ ∀ s ∈ Set.Ico (0 : ℝ) (V₂.length : ℝ),
          ∀ t ∈ Set.Ico (0 : ℝ) (V₂.length : ℝ), plCurve V₂ s = plCurve V₂ t → s = t)
      rw [hLen₁, hLen₂]
      constructor
      · rintro ⟨h3, hInj₁⟩
        refine ⟨h3, fun s hs t ht heq => ?_⟩
        have hφ_eq : φ s = φ t := by
          apply hInj₁ (φ s) (hφ_mem s hs) (φ t) (hφ_mem t ht)
          rw [hpl_φ s hs, hpl_φ t ht, heq]
        calc s = ψ (φ s) := (hψφ s hs).symm
          _ = ψ (φ t) := by rw [hφ_eq]
          _ = t := hψφ t ht
      · rintro ⟨h3, hInj₂⟩
        refine ⟨h3, fun s hs t ht heq => ?_⟩
        have hψ_eq : ψ s = ψ t := by
          apply hInj₂ (ψ s) (hψ_mem s hs) (ψ t) (hψ_mem t ht)
          rw [hpl_ψ s hs, hpl_ψ t ht, heq]
        calc s = φ (ψ s) := (hφψ s hs).symm
          _ = φ (ψ t) := by rw [hψ_eq]
          _ = t := hφψ t ht
    · 
      unfold plPolyImage
      change plCurve V₁ '' Set.Ico (0 : ℝ) (V₁.length : ℝ) =
        plCurve V₂ '' Set.Ico (0 : ℝ) (V₂.length : ℝ)
      rw [hLen₁, hLen₂]
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨ψ y, hψ_mem y hy, hpl_ψ y hy⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨φ x, hφ_mem x hx, hpl_φ x hx⟩
    · 
      intro ε
      let σ : Fin V₂.length → Fin V₁.length := fun k =>
        ⟨(k.val + 1) % n, by rw [hLen₁]; exact Nat.mod_lt _ hn_pos⟩
      let τ : Fin V₁.length → Fin V₂.length := fun m =>
        ⟨(m.val + n - 1) % n, by rw [hLen₂]; exact Nat.mod_lt _ hn_pos⟩
      have hτσ : ∀ k : Fin V₂.length, τ (σ k) = k := by
        intro k
        ext
        dsimp [σ, τ]
        have hk : k.val < n := by linarith [k.isLt, hLen₂]
        by_cases h1 : k.val + 1 < n
        · rw [Nat.mod_eq_of_lt h1]
          have heq : k.val + 1 + n - 1 = k.val + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have heq : k.val + 1 = n := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      have hστ : ∀ m : Fin V₁.length, σ (τ m) = m := by
        intro m
        ext
        dsimp [σ, τ]
        have hm : m.val < n := by linarith [m.isLt, hLen₁]
        by_cases hm0 : m.val = 0
        · have hmod1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega : n - 1 < n)
          have heq : n - 1 + 1 = n := by omega
          rw [hm0, zero_add, hmod1, heq, Nat.mod_self]
        · have heq : m.val + n - 1 = (m.val - 1) + n := by omega
          have hmod1 : (m.val - 1) % n = m.val - 1 := Nat.mod_eq_of_lt (by omega : m.val - 1 < n)
          have heq2 : m.val - 1 + 1 = m.val := by omega
          rw [heq, Nat.add_mod_right, hmod1, heq2, Nat.mod_eq_of_lt hm]
      have hσ_inj : Function.Injective σ := fun a b hab => by
        rw [← hτσ a, ← hτσ b, hab]
      have hτ_inj : Function.Injective τ := fun a b hab => by
        rw [← hστ a, ← hστ b, hab]
      have hpl_σ : ∀ (k : Fin V₂.length) (z : ℝ),
          plCurve V₂ ((k.val : ℝ) + z) = plCurve V₁ (((σ k).val : ℝ) + z) := by
        intro k z
        rw [hpl_shift ((k.val : ℝ) + z)]
        dsimp [σ]
        have hk : k.val < n := by linarith [k.isLt, hLen₂]
        by_cases h1 : k.val + 1 < n
        · rw [Nat.mod_eq_of_lt h1]
          push_cast
          ring
        · have heq : k.val + 1 = n := by omega
          rw [heq, Nat.mod_self, Nat.cast_zero, zero_add]
          have harg : (k.val : ℝ) + z + 1 = z + (V₁.length : ℝ) := by
            have hkr : (k.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast heq
            rw [hLen₁]; linarith
          rw [harg, hpl_per V₁ z]
      have hTri_σ : ∀ k : Fin V₂.length, cornerTri V₂ ε k = cornerTri V₁ ε (σ k) := by
        intro k
        unfold cornerTri
        have h1 : plCurve V₂ ((k.val : ℝ) - ε) = plCurve V₁ (((σ k).val : ℝ) - ε) := by
          simpa [sub_eq_add_neg] using hpl_σ k (-ε)
        have h2 : V₂[k.val]'k.isLt = V₁[(σ k).val]'(σ k).isLt :=
          hGet_cyc k.val k.isLt (σ k).isLt
        have h3 : plCurve V₂ ((k.val : ℝ) + ε) = plCurve V₁ (((σ k).val : ℝ) + ε) :=
          hpl_σ k ε
        rw [h1, h2, h3]
      have hSeg_σ : ∀ k : Fin V₂.length, truncSeg V₂ ε k = truncSeg V₁ ε (σ k) := by
        intro k
        unfold truncSeg
        have h1 : plCurve V₂ ((k.val : ℝ) + ε) = plCurve V₁ (((σ k).val : ℝ) + ε) :=
          hpl_σ k ε
        have h2 : plCurve V₂ ((k.val : ℝ) + 1 - ε) = plCurve V₁ (((σ k).val : ℝ) + 1 - ε) := by
          have ha : (k.val : ℝ) + 1 - ε = (k.val : ℝ) + (1 - ε) := by ring
          have hb : ((σ k).val : ℝ) + 1 - ε = ((σ k).val : ℝ) + (1 - ε) := by ring
          rw [ha, hb]
          exact hpl_σ k (1 - ε)
        rw [h1, h2]
      have hNext_iff : ∀ j k : Fin V₂.length,
          ((σ j).val + 1) % V₁.length = (σ k).val ↔ (j.val + 1) % V₂.length = k.val := by
        intro j k
        have hj'_lt : (j.val + 1) % n < V₂.length := by
          have := Nat.mod_lt (j.val + 1) hn_pos
          omega
        let j' : Fin V₂.length := ⟨(j.val + 1) % n, hj'_lt⟩
        have hj'_σ : ((σ j).val + 1) % V₁.length = (σ j').val := rfl
        have hmod_len : ∀ x : ℕ, x % V₂.length = x % n := fun x => by rw [hLen₂]
        rw [hj'_σ, Fin.ext_iff.symm, hσ_inj.eq_iff, Fin.ext_iff, hmod_len]
      unfold ValidRoundingRadius
      change (3 ≤ V₁.length ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
          (∀ i j : Fin V₁.length, i ≠ j → Disjoint (cornerTri V₁ ε i) (cornerTri V₁ ε j)) ∧
          (∀ k j : Fin V₁.length, j.val ≠ k.val → (j.val + 1) % V₁.length ≠ k.val →
            Disjoint (cornerTri V₁ ε k) (truncSeg V₁ ε j))) ↔
        (3 ≤ V₂.length ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
          (∀ i j : Fin V₂.length, i ≠ j → Disjoint (cornerTri V₂ ε i) (cornerTri V₂ ε j)) ∧
          (∀ k j : Fin V₂.length, j.val ≠ k.val → (j.val + 1) % V₂.length ≠ k.val →
            Disjoint (cornerTri V₂ ε k) (truncSeg V₂ ε j)))
      constructor
      · rintro ⟨h3, hε0, hε1, hDT₁, hDS₁⟩
        refine ⟨by linarith [hLen₁, hLen₂], hε0, hε1, ?_, ?_⟩
        · intro i j hij
          rw [hTri_σ i, hTri_σ j]
          exact hDT₁ (σ i) (σ j) (fun h => hij (hσ_inj h))
        · intro k j hjk1 hjk2
          rw [hTri_σ k, hSeg_σ j]
          apply hDS₁ (σ k) (σ j)
          · intro h
            exact hjk1 (Fin.ext_iff.mp (hσ_inj (Fin.ext h)))
          · intro h
            exact hjk2 ((hNext_iff j k).mp h)
      · rintro ⟨h3, hε0, hε1, hDT₂, hDS₂⟩
        refine ⟨by linarith [hLen₁, hLen₂], hε0, hε1, ?_, ?_⟩
        · intro i j hij
          rw [← hστ i, ← hστ j, ← hTri_σ (τ i), ← hTri_σ (τ j)]
          exact hDT₂ (τ i) (τ j) (fun h => hij (by rw [← hστ i, ← hστ j, h]))
        · intro k j hjk1 hjk2
          have hk' : cornerTri V₁ ε k = cornerTri V₂ ε (τ k) := by
            rw [hTri_σ (τ k), hστ k]
          have hj' : truncSeg V₁ ε j = truncSeg V₂ ε (τ j) := by
            rw [hSeg_σ (τ j), hστ j]
          rw [hk', hj']
          apply hDS₂ (τ k) (τ j)
          · intro h
            have hτ_eq : τ j = τ k := Fin.ext h
            exact hjk1 (by rw [← hστ j, ← hστ k, hτ_eq])
          · intro h
            have h1 := (hNext_iff (τ j) (τ k)).mpr h
            rw [hστ j, hστ k] at h1
            exact hjk2 h1
    · 
      intro ε
      let c : ℝ := 2 * Real.pi / (n : ℝ)
      have hscr_shift : ∀ t : ℝ, smoothCornerRound V₂ ε t = smoothCornerRound V₁ ε (t + c) := by
        intro t
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        let s : ℝ := (n : ℝ) * t / (2 * Real.pi)
        let k : ℤ := Int.floor (s + 1 / 2)
        let u : ℝ := s - (k : ℝ)
        let idx : ℕ := (k % (n : ℤ)).toNat
        let s₂ : ℝ := (V₂.length : ℝ) * t / (2 * Real.pi)
        let k₂ : ℤ := Int.floor (s₂ + 1 / 2)
        let u₂ : ℝ := s₂ - (k₂ : ℝ)
        let idx₂ : ℕ := (k₂ % (V₂.length : ℤ)).toNat
        let s₁ : ℝ := (V₁.length : ℝ) * (t + c) / (2 * Real.pi)
        let k₁ : ℤ := Int.floor (s₁ + 1 / 2)
        let u₁ : ℝ := s₁ - (k₁ : ℝ)
        let idx₁ : ℕ := (k₁ % (V₁.length : ℤ)).toNat
        have hs₂ : s₂ = s := by dsimp [s₂, s]; rw [hLen₂]
        have hk₂ : k₂ = k := by dsimp [k₂, k]; rw [hs₂]
        have hu₂ : u₂ = u := by dsimp [u₂, u]; rw [hs₂, hk₂]
        have hidx₂ : idx₂ = idx := by dsimp [idx₂, idx]; rw [hk₂, hLen₂]
        have hs₁ : s₁ = s + 1 := by
          dsimp [s₁, s, c]
          rw [hLen₁]
          field_simp
        have hk₁ : k₁ = k + 1 := by
          dsimp [k₁, k]
          have heq : s₁ + 1 / 2 = (s + 1 / 2) + 1 := by rw [hs₁]; ring
          rw [heq, Int.floor_add_one]
        have hu₁ : u₁ = u := by
          dsimp [u₁, u]
          rw [hs₁, hk₁]
          push_cast
          ring
        have hidx₁ : idx₁ = (idx + 1) % n := by
          dsimp [idx₁]
          rw [hk₁, hLen₁]
          exact hidx_succ k n hn_pos
        have hV₂_pos : 0 < V₂.length := Nat.pos_of_ne_zero hne₂
        have hV₁_pos : 0 < V₁.length := Nat.pos_of_ne_zero hne₁
        have hv_curr : V₂[idx₂ % V₂.length]'(Nat.mod_lt _ hV₂_pos) =
            V₁[idx₁ % V₁.length]'(Nat.mod_lt _ hV₁_pos) := by
          have hm₂ : idx % V₂.length < V₂.length := Nat.mod_lt _ hV₂_pos
          have hm₁ : (idx + 1) % n < V₁.length := Nat.mod_lt _ hn_pos
          have hmod : (idx + 1) % n = idx₁ % V₁.length := by
            rw [hidx₁, hLen₁, Nat.mod_mod]
          calc V₂[idx₂ % V₂.length]'(Nat.mod_lt _ hV₂_pos)
            _ = V₂[idx % V₂.length]'hm₂ := getElem_congr_idx (by rw [hidx₂]) _ hm₂
            _ = V₁[(idx + 1) % n]'hm₁ := hGet_mod idx hm₂ hm₁
            _ = V₁[idx₁ % V₁.length]'(Nat.mod_lt _ hV₁_pos) := getElem_congr_idx hmod hm₁ _
        have hv_next : V₂[(idx₂ + 1) % V₂.length]'(Nat.mod_lt _ hV₂_pos) =
            V₁[(idx₁ + 1) % V₁.length]'(Nat.mod_lt _ hV₁_pos) := by
          have hm₂ : (idx + 1) % V₂.length < V₂.length := Nat.mod_lt _ hV₂_pos
          have hm₁ : (idx + 1 + 1) % n < V₁.length := Nat.mod_lt _ hn_pos
          have hmod : (idx + 1 + 1) % n = (idx₁ + 1) % V₁.length := by
            rw [hidx₁, hLen₁, Nat.mod_add_mod]
          calc V₂[(idx₂ + 1) % V₂.length]'(Nat.mod_lt _ hV₂_pos)
            _ = V₂[(idx + 1) % V₂.length]'hm₂ := getElem_congr_idx (by rw [hidx₂]) _ hm₂
            _ = V₁[(idx + 1 + 1) % n]'hm₁ := hGet_mod (idx + 1) hm₂ hm₁
            _ = V₁[(idx₁ + 1) % V₁.length]'(Nat.mod_lt _ hV₁_pos) := getElem_congr_idx hmod hm₁ _
        have hv_prev : V₂[(idx₂ + V₂.length - 1) % V₂.length]'(Nat.mod_lt _ hV₂_pos) =
            V₁[(idx₁ + V₁.length - 1) % V₁.length]'(Nat.mod_lt _ hV₁_pos) := by
          have hm₂ : (idx + n - 1) % V₂.length < V₂.length := Nat.mod_lt _ hV₂_pos
          have hm₁ : (idx + n - 1 + 1) % n < V₁.length := Nat.mod_lt _ hn_pos
          have hmod2 : (idx₂ + V₂.length - 1) % V₂.length = (idx + n - 1) % V₂.length := by
            rw [hidx₂, hLen₂]
          have hmod1 : (idx + n - 1 + 1) % n = (idx₁ + V₁.length - 1) % V₁.length := by
            have ha : idx + n - 1 + 1 = idx + n := by omega
            have hb : ((idx + 1) % n) + n - 1 = ((idx + 1) % n) + (n - 1) := by omega
            have hc : idx + 1 + (n - 1) = idx + n := by omega
            rw [hidx₁, hLen₁, ha, hb, Nat.mod_add_mod, hc]
          calc V₂[(idx₂ + V₂.length - 1) % V₂.length]'(Nat.mod_lt _ hV₂_pos)
            _ = V₂[(idx + n - 1) % V₂.length]'hm₂ := getElem_congr_idx hmod2 _ hm₂
            _ = V₁[(idx + n - 1 + 1) % n]'hm₁ := hGet_mod (idx + n - 1) hm₂ hm₁
            _ = V₁[(idx₁ + V₁.length - 1) % V₁.length]'(Nat.mod_lt _ hV₁_pos) :=
                getElem_congr_idx hmod1 hm₁ _
        unfold smoothCornerRound
        rw [dif_neg hne₂, dif_neg hne₁]
        change V₂[idx₂ % V₂.length]'(Nat.mod_lt _ hV₂_pos) +
            (u₂ / 2) •
              ((V₂[idx₂ % V₂.length]'(Nat.mod_lt _ hV₂_pos) -
                V₂[(idx₂ + V₂.length - 1) % V₂.length]'(Nat.mod_lt _ hV₂_pos)) +
               (V₂[(idx₂ + 1) % V₂.length]'(Nat.mod_lt _ hV₂_pos) -
                V₂[idx₂ % V₂.length]'(Nat.mod_lt _ hV₂_pos))) +
            (smoothAbs ε u₂ / 2) •
              ((V₂[(idx₂ + 1) % V₂.length]'(Nat.mod_lt _ hV₂_pos) -
                V₂[idx₂ % V₂.length]'(Nat.mod_lt _ hV₂_pos)) -
               (V₂[idx₂ % V₂.length]'(Nat.mod_lt _ hV₂_pos) -
                V₂[(idx₂ + V₂.length - 1) % V₂.length]'(Nat.mod_lt _ hV₂_pos))) =
          V₁[idx₁ % V₁.length]'(Nat.mod_lt _ hV₁_pos) +
            (u₁ / 2) •
              ((V₁[idx₁ % V₁.length]'(Nat.mod_lt _ hV₁_pos) -
                V₁[(idx₁ + V₁.length - 1) % V₁.length]'(Nat.mod_lt _ hV₁_pos)) +
               (V₁[(idx₁ + 1) % V₁.length]'(Nat.mod_lt _ hV₁_pos) -
                V₁[idx₁ % V₁.length]'(Nat.mod_lt _ hV₁_pos))) +
            (smoothAbs ε u₁ / 2) •
              ((V₁[(idx₁ + 1) % V₁.length]'(Nat.mod_lt _ hV₁_pos) -
                V₁[idx₁ % V₁.length]'(Nat.mod_lt _ hV₁_pos)) -
               (V₁[idx₁ % V₁.length]'(Nat.mod_lt _ hV₁_pos) -
                V₁[(idx₁ + V₁.length - 1) % V₁.length]'(Nat.mod_lt _ hV₁_pos)))
        rw [hv_curr, hv_next, hv_prev, hu₂, hu₁]
      have hfn : smoothCornerRound V₂ ε = (smoothCornerRound V₁ ε) ∘ (fun t => t + c) :=
        funext hscr_shift
      rw [hfn, (add_right_surjective c).range_comp]
  · 
    
    let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
    have hSymm_cont : Continuous symmStep := by
      unfold symmStep
      exact ((Real.smoothTransition.continuous.add continuous_const).sub
        (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id))).div_const 2
    have hψ_cont : Continuous ψ := by
      dsimp [ψ]
      exact ((continuous_const.mul (hSymm_cont.comp
        ((continuous_id.add continuous_const).div_const 2))).sub continuous_const)
    have hψ_odd : ∀ σ : ℝ, ψ (-σ) = -ψ σ := by
      intro σ
      dsimp [ψ]
      unfold symmStep
      have h1 : (-σ + 1) / 2 = 1 - (σ + 1) / 2 := by ring
      have h2 : 1 - (1 - (σ + 1) / 2) = (σ + 1) / 2 := by ring
      rw [h1, h2]
      ring
    have hψ_one : ∀ σ : ℝ, 1 ≤ σ → ψ σ = 1 := by
      intro σ hσ
      dsimp [ψ]
      unfold symmStep
      rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    have hUnitDeriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
      intro w
      unfold smoothAbsUnit
      exact (intervalIntegral.integral_hasDerivAt_right
        (hψ_cont.intervalIntegrable (-1) w)
        (hψ_cont.stronglyMeasurableAtFilter _ _)
        hψ_cont.continuousAt).const_add 1
    have hUnitEven : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
      let f_ev : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
      have hd_ev : ∀ w : ℝ, HasDerivAt f_ev 0 w := by
        intro w
        have hneg : HasDerivAt (fun x : ℝ => -x) (-1) w := (hasDerivAt_id w).neg
        have hcomp : HasDerivAt (fun x : ℝ => smoothAbsUnit (-x)) (ψ (-w) * (-1)) w :=
          (hUnitDeriv (-w)).comp w hneg
        have hsub := hcomp.sub (hUnitDeriv w)
        have hz : ψ (-w) * (-1) - ψ w = 0 := by rw [hψ_odd w]; ring
        rwa [hz] at hsub
      have hf_diff : Differentiable ℝ f_ev := fun w => (hd_ev w).differentiableAt
      have hf_deriv : ∀ w : ℝ, deriv f_ev w = 0 := fun w => (hd_ev w).deriv
      intro w
      have hc := is_const_of_deriv_eq_zero hf_diff hf_deriv w 0
      dsimp [f_ev] at hc
      rw [neg_zero, sub_self] at hc
      exact sub_eq_zero.mp hc
    have hUnitOuter : ∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w := by
      have hAtNeg1 : smoothAbsUnit (-1) = 1 := by
        unfold smoothAbsUnit
        simp
      have hAt1 : smoothAbsUnit 1 = 1 := by
        rw [← hUnitEven 1, hAtNeg1]
      have hInt1 : intervalIntegral ψ (-1) 1 MeasureTheory.volume = 0 := by
        unfold smoothAbsUnit at hAt1
        linarith
      intro w hw
      unfold smoothAbsUnit
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable (-1) 1) (hψ_cont.intervalIntegrable 1 w), hInt1, zero_add]
      have hcongr : intervalIntegral ψ 1 w MeasureTheory.volume =
          intervalIntegral (fun _ => (1 : ℝ)) 1 w MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro σ hσ
        rw [Set.uIcc_of_le hw] at hσ
        exact hψ_one σ hσ.1
      rw [hcongr, intervalIntegral.integral_const]
      simp
    intro V ε h3 hε0 hε1
    have hEven : ∀ u : ℝ, smoothAbs ε (-u) = smoothAbs ε u := by
      intro u
      unfold smoothAbs
      have hnot : ¬ (ε ≤ 0) := not_le_of_gt hε0
      simp only [hnot, ↓reduceIte, neg_div, hUnitEven]
    have hHalf : smoothAbs ε (1 / 2) = 1 / 2 := by
      unfold smoothAbs
      have hnot : ¬ (ε ≤ 0) := not_le_of_gt hε0
      simp only [hnot, ↓reduceIte]
      have hge1 : 1 ≤ (1 / 2 : ℝ) / ε := (le_div_iff₀ hε0).mpr (by linarith)
      rw [hUnitOuter _ hge1, mul_div_cancel₀ _ (ne_of_gt hε0)]
    have hNegHalf : smoothAbs ε (-1 / 2) = 1 / 2 := by
      have heq : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
      rw [heq, hEven, hHalf]
    let n : ℕ := V.length
    let W : List R3 := V.reverse
    have hLenW : W.length = n := List.length_reverse
    have hn_pos : 0 < n := by omega
    have hne : V.length ≠ 0 := by omega
    have hneW : W.length ≠ 0 := by omega
    let cornerAt (L : List R3) (hL_ne : L.length ≠ 0) (m : ℤ) (w : ℝ) : R3 :=
      let nL : ℕ := L.length
      let idx : ℕ := (m % (nL : ℤ)).toNat
      let v_prev : R3 := L[(idx + nL - 1) % nL]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL_ne))
      let v_curr : R3 := L[idx % nL]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL_ne))
      let v_next : R3 := L[(idx + 1) % nL]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL_ne))
      let d_in : R3 := v_curr - v_prev
      let d_out : R3 := v_next - v_curr
      v_curr + (w / 2) • (d_in + d_out) + (smoothAbs ε w / 2) • (d_out - d_in)
    have hscr_cornerAt : ∀ (L : List R3) (hL_ne : L.length ≠ 0) (τ : ℝ),
        let s_τ : ℝ := (L.length : ℝ) * τ / (2 * Real.pi)
        let m_τ : ℤ := Int.floor (s_τ + 1 / 2)
        smoothCornerRound L ε τ = cornerAt L hL_ne m_τ (s_τ - (m_τ : ℝ)) := by
      intro L hL_ne τ
      unfold smoothCornerRound
      rw [dif_neg hL_ne]
    have hMid_seam : ∀ m : ℤ,
        cornerAt W hneW (m + 1) (-1 / 2) = cornerAt W hneW m (1 / 2) := by
      intro m
      have hWL_pos : 0 < W.length := Nat.pos_of_ne_zero hneW
      let idx : ℕ := (m % (W.length : ℤ)).toNat
      let idx₁ : ℕ := ((m + 1) % (W.length : ℤ)).toNat
      have hidx₁ : idx₁ = (idx + 1) % W.length := hidx_succ m W.length hWL_pos
      have hv_c : W[idx₁ % W.length]'(Nat.mod_lt _ hWL_pos) =
          W[(idx + 1) % W.length]'(Nat.mod_lt _ hWL_pos) := by
        apply getElem_congr_idx
        rw [hidx₁, Nat.mod_mod]
      have hv_p : W[(idx₁ + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos) =
          W[idx % W.length]'(Nat.mod_lt _ hWL_pos) := by
        apply getElem_congr_idx
        have h1 : idx₁ + W.length - 1 = idx₁ + (W.length - 1) := by omega
        have h2 : idx + 1 + (W.length - 1) = idx + W.length := by omega
        rw [h1, hidx₁, Nat.mod_add_mod, h2, Nat.add_mod_right]
      dsimp [cornerAt]
      change W[idx₁ % W.length]'(Nat.mod_lt _ hWL_pos) +
          ((-1 / 2 : ℝ) / 2) •
            ((W[idx₁ % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[(idx₁ + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos)) +
             (W[(idx₁ + 1) % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[idx₁ % W.length]'(Nat.mod_lt _ hWL_pos))) +
          (smoothAbs ε (-1 / 2) / 2) •
            ((W[(idx₁ + 1) % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[idx₁ % W.length]'(Nat.mod_lt _ hWL_pos)) -
             (W[idx₁ % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[(idx₁ + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos))) =
        W[idx % W.length]'(Nat.mod_lt _ hWL_pos) +
          ((1 / 2 : ℝ) / 2) •
            ((W[idx % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[(idx + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos)) +
             (W[(idx + 1) % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[idx % W.length]'(Nat.mod_lt _ hWL_pos))) +
          (smoothAbs ε (1 / 2) / 2) •
            ((W[(idx + 1) % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[idx % W.length]'(Nat.mod_lt _ hWL_pos)) -
             (W[idx % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[(idx + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos)))
      rw [hNegHalf, hHalf, hv_c, hv_p]
      module
    let c_rev : ℝ := 2 * Real.pi * ((n : ℝ) - 1) / (n : ℝ)
    let f_rev : ℝ → ℝ := fun t => c_rev - t
    have hscr_rev : ∀ t : ℝ, smoothCornerRound W ε (f_rev t) = smoothCornerRound V ε t := by
      intro t
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      let s : ℝ := (n : ℝ) * t / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      have hu_lo : -1 / 2 ≤ u := by
        dsimp [u, k]; linarith [Int.floor_le (s + 1 / 2)]
      have hu_hi : u < 1 / 2 := by
        dsimp [u, k]; linarith [Int.lt_floor_add_one (s + 1 / 2)]
      let s' : ℝ := (W.length : ℝ) * (f_rev t) / (2 * Real.pi)
      have hs' : s' = ((n : ℝ) - 1) - s := by
        dsimp [s', f_rev, c_rev, s]
        rw [hLenW]
        field_simp
      let k' : ℤ := (n : ℤ) - 1 - k
      have hLHS_red : smoothCornerRound W ε (f_rev t) = cornerAt W hneW k' (-u) := by
        rw [hscr_cornerAt W hneW (f_rev t)]
        change cornerAt W hneW (Int.floor (s' + 1 / 2)) (s' - (Int.floor (s' + 1 / 2) : ℝ)) =
          cornerAt W hneW k' (-u)
        have hs'_half : s' + 1 / 2 = (k' : ℝ) + (1 / 2 - u) := by
          rw [hs']; dsimp [k', u]; push_cast; ring
        rcases eq_or_lt_of_le hu_lo with hu_eq | hu_gt
        · have hu_val : u = -1 / 2 := hu_eq.symm
          have hfl : Int.floor (s' + 1 / 2) = k' + 1 := by
            have heq : s' + 1 / 2 = ((k' + 1 : ℤ) : ℝ) := by
              rw [hs'_half, hu_val]; push_cast; ring
            rw [heq, Int.floor_intCast]
          have hoff : s' - ((k' + 1 : ℤ) : ℝ) = -1 / 2 := by
            rw [hs']; dsimp [k']; have : s = (k : ℝ) - 1 / 2 := by dsimp [u] at hu_val; linarith
            rw [this]; push_cast; ring
          have hnu : -u = 1 / 2 := by rw [hu_val]; norm_num
          rw [hfl, hoff, hnu]
          exact hMid_seam k'
        · have hfl : Int.floor (s' + 1 / 2) = k' := by
            rw [Int.floor_eq_iff, hs'_half]
            exact ⟨by linarith, by linarith⟩
          have hoff : s' - (k' : ℝ) = -u := by
            rw [hs']; dsimp [k', u]; push_cast; ring
          rw [hfl, hoff]
      rw [hLHS_red, hscr_cornerAt V hne t]
      change cornerAt W hneW k' (-u) = cornerAt V hne k u
      let idx : ℕ := (k % (n : ℤ)).toNat
      let idx' : ℕ := (k' % (W.length : ℤ)).toNat
      have hn_z : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn_pos
      have hk_nn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hn_z)
      have hk_lt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hn_z
      have hidx_z : (idx : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hk_nn
      have hidx_lt : idx < n := by
        have : (idx : ℤ) < (n : ℤ) := by rwa [hidx_z]
        exact Int.ofNat_lt.mp this
      have hidx'_eq : idx' = n - 1 - idx := by
        dsimp [idx']
        rw [hLenW]
        have hcast : ((n - 1 - idx : ℕ) : ℤ) = (n : ℤ) - 1 - (idx : ℤ) := by omega
        have hnn : (0 : ℤ) ≤ ((n - 1 - idx : ℕ) : ℤ) := by omega
        have hlt : ((n - 1 - idx : ℕ) : ℤ) < (n : ℤ) := by omega
        have hmod_z : k' % (n : ℤ) = ((n - 1 - idx : ℕ) : ℤ) := by
          calc k' % (n : ℤ)
            _ = ((n : ℤ) - 1 - k) % (n : ℤ) := rfl
            _ = (((n : ℤ) - 1) % (n : ℤ) - k % (n : ℤ)) % (n : ℤ) := Int.sub_emod _ _ _
            _ = (((n : ℤ) - 1) % (n : ℤ) - (idx : ℤ) % (n : ℤ)) % (n : ℤ) := by
                rw [hidx_z, Int.emod_emod]
            _ = ((n : ℤ) - 1 - (idx : ℤ)) % (n : ℤ) := (Int.sub_emod _ _ _).symm
            _ = ((n - 1 - idx : ℕ) : ℤ) % (n : ℤ) := by rw [hcast]
            _ = ((n - 1 - idx : ℕ) : ℤ) := Int.emod_eq_of_lt hnn hlt
        rw [hmod_z, Int.toNat_natCast]
      have hWL_pos : 0 < W.length := Nat.pos_of_ne_zero hneW
      have hv_curr : W[idx' % W.length]'(Nat.mod_lt _ hWL_pos) =
          V[idx % n]'(Nat.mod_lt _ hn_pos) := by
        rw [List.getElem_reverse]
        apply getElem_congr_idx
        rw [hLenW, hidx'_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hidx_lt]
        omega
      have hv_prev : W[(idx' + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos) =
          V[(idx + 1) % n]'(Nat.mod_lt _ hn_pos) := by
        rw [List.getElem_reverse]
        apply getElem_congr_idx
        rw [hLenW, hidx'_eq]
        by_cases h1 : idx + 1 < n
        · rw [Nat.mod_eq_of_lt h1]
          have ha : n - 1 - idx + n - 1 = (n - 2 - idx) + n := by omega
          rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have heq : idx + 1 = n := by omega
          have hb : n - 1 - idx = 0 := by omega
          rw [heq, Nat.mod_self, hb, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      have hv_next : W[(idx' + 1) % W.length]'(Nat.mod_lt _ hWL_pos) =
          V[(idx + n - 1) % n]'(Nat.mod_lt _ hn_pos) := by
        rw [List.getElem_reverse]
        apply getElem_congr_idx
        rw [hLenW, hidx'_eq]
        by_cases h0 : idx = 0
        · rw [h0, Nat.sub_zero]
          have ha : n - 1 + 1 = n := by omega
          rw [ha, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · have ha : n - 1 - idx + 1 = n - idx := by omega
          have hb : idx + n - 1 = (idx - 1) + n := by omega
          rw [ha, Nat.mod_eq_of_lt (by omega), hb, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      dsimp [cornerAt]
      change W[idx' % W.length]'(Nat.mod_lt _ hWL_pos) +
          (-u / 2) •
            ((W[idx' % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[(idx' + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos)) +
             (W[(idx' + 1) % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[idx' % W.length]'(Nat.mod_lt _ hWL_pos))) +
          (smoothAbs ε (-u) / 2) •
            ((W[(idx' + 1) % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[idx' % W.length]'(Nat.mod_lt _ hWL_pos)) -
             (W[idx' % W.length]'(Nat.mod_lt _ hWL_pos) -
              W[(idx' + W.length - 1) % W.length]'(Nat.mod_lt _ hWL_pos))) =
        V[idx % n]'(Nat.mod_lt _ hn_pos) +
          (u / 2) •
            ((V[idx % n]'(Nat.mod_lt _ hn_pos) -
              V[(idx + n - 1) % n]'(Nat.mod_lt _ hn_pos)) +
             (V[(idx + 1) % n]'(Nat.mod_lt _ hn_pos) -
              V[idx % n]'(Nat.mod_lt _ hn_pos))) +
          (smoothAbs ε u / 2) •
            ((V[(idx + 1) % n]'(Nat.mod_lt _ hn_pos) -
              V[idx % n]'(Nat.mod_lt _ hn_pos)) -
             (V[idx % n]'(Nat.mod_lt _ hn_pos) -
              V[(idx + n - 1) % n]'(Nat.mod_lt _ hn_pos)))
      rw [hv_curr, hv_prev, hv_next, hEven u]
      module
    have hf_surj : Function.Surjective f_rev := fun y => ⟨c_rev - y, by dsimp [f_rev]; ring⟩
    have hfn : smoothCornerRound V ε = (smoothCornerRound W ε) ∘ f_rev :=
      funext (fun t => (hscr_rev t).symm)
    rw [hfn, hf_surj.range_comp]


theorem parametric_corner_round_knot_family (n : ℕ) (V : ℝ → List R3) (ε : ℝ → ℝ)
    (hLen : ∀ t : ℝ, (V t).length = n)
    (hVertSmooth : ∀ i : Fin n,
      ContDiff ℝ (⊤ : ℕ∞) (fun t => (V t)[i.val]'(by rw [hLen t]; exact i.isLt)))
    (hEpsSmooth : ContDiff ℝ (⊤ : ℕ∞) ε)
    (hEpsBounds : ∀ t : ℝ, 0 < ε t ∧ ε t ≤ 1 / 4)
    (hSimple : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSimplePoly (V t))
    (hValid : ∀ t ∈ Set.Icc (0 : ℝ) 1, ValidRoundingRadius (V t) (ε t)) :
    IsSmoothKnotFamily (fun t θ => smoothCornerRound (V t) (ε t) θ) :=
by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 : ℝ) * Real.pi ≠ 0 := ne_of_gt h2pi_pos

  
  
  
  have hSymmSmooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    exact ((Real.smoothTransition.contDiff.add contDiff_const).sub
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).div_const 2

  have hSymmIcc : ∀ x : ℝ, symmStep x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    unfold symmStep
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    have h3 := Real.smoothTransition.nonneg (1 - x)
    have h4 := Real.smoothTransition.le_one (1 - x)
    exact ⟨by linarith, by linarith⟩

  have hSymmOne : ∀ x : ℝ, 1 ≤ x → symmStep x = 1 := by
    intro x hx
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le hx,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

  have hSymmRefl : ∀ x : ℝ, symmStep (1 - x) = 1 - symmStep x := by
    intro x
    unfold symmStep
    rw [sub_sub_cancel]
    ring

  have hSymmHalf : ∀ x : ℝ, 1 / 2 ≤ x → 1 / 2 ≤ symmStep x := by
    intro x hx
    unfold symmStep
    have hmono : Real.smoothTransition (1 - x) ≤ Real.smoothTransition x :=
      Real.smoothTransition.monotone (by linarith)
    linarith

  let ψ : ℝ → ℝ := fun σ => 2 * symmStep ((σ + 1) / 2) - 1
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (contDiff_const.mul
      (hSymmSmooth.comp ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const
  have hψ_cont : Continuous ψ := hψ_smooth.continuous

  have hUnitDeriv : ∀ w : ℝ, HasDerivAt smoothAbsUnit (ψ w) w := by
    intro w
    unfold smoothAbsUnit
    exact (intervalIntegral.integral_hasDerivAt_right
      (hψ_cont.intervalIntegrable (-1) w)
      (hψ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds w))
      hψ_cont.continuousAt).const_add 1

  have hUnitDiff : Differentiable ℝ smoothAbsUnit :=
    fun w => (hUnitDeriv w).differentiableAt

  have hUnitDerivEq : deriv smoothAbsUnit = ψ :=
    funext fun w => (hUnitDeriv w).deriv

  have hUnitSmooth : ContDiff ℝ (⊤ : ℕ∞) smoothAbsUnit := by
    rw [contDiff_infty]
    intro m
    induction m with
    | zero =>
        rw [Nat.cast_zero]
        exact contDiff_zero.mpr hUnitDiff.continuous
    | succ m _ =>
        rw [Nat.cast_succ, contDiff_succ_iff_deriv]
        refine ⟨hUnitDiff, ?_, ?_⟩
        · intro hm
          exact False.elim (WithTop.coe_ne_top hm)
        · rw [hUnitDerivEq]
          exact hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)

  have hUnitEven : ∀ w : ℝ, smoothAbsUnit (-w) = smoothAbsUnit w := by
    let fEven : ℝ → ℝ := fun w => smoothAbsUnit (-w) - smoothAbsUnit w
    have hfDeriv : ∀ w : ℝ, HasDerivAt fEven 0 w := by
      intro w
      have hd1 : HasDerivAt (fun x => smoothAbsUnit (-x)) (ψ (-w) * (-1)) w :=
        (hUnitDeriv (-w)).comp w (hasDerivAt_id w).neg
      have hd2 : HasDerivAt fEven (ψ (-w) * (-1) - ψ w) w := hd1.sub (hUnitDeriv w)
      have hval : ψ (-w) * (-1) - ψ w = 0 := by
        dsimp only [ψ]
        have harg : (-w + 1) / 2 = 1 - (w + 1) / 2 := by ring
        rw [harg, hSymmRefl]
        ring
      rwa [hval] at hd2
    have hfConst := is_const_of_deriv_eq_zero
      (fun w => (hfDeriv w).differentiableAt)
      (fun w => (hfDeriv w).deriv)
    intro w
    have hw0 : fEven w = fEven 0 := hfConst w 0
    dsimp only [fEven] at hw0
    rw [neg_zero, sub_self] at hw0
    linarith

  have hUnitNegOne : smoothAbsUnit (-1) = 1 := by
    unfold smoothAbsUnit
    rw [intervalIntegral.integral_same, add_zero]

  have hUnitOne : smoothAbsUnit 1 = 1 := by
    have h := hUnitEven 1
    rw [hUnitNegOne] at h
    exact h.symm

  have hUnitOuterAndLower :
      (∀ w : ℝ, 1 ≤ w → smoothAbsUnit w = w) ∧
      (∀ w : ℝ, w ≤ smoothAbsUnit w) := by
    let g : ℝ → ℝ := fun w => w - smoothAbsUnit w
    have hgDeriv : ∀ w : ℝ, HasDerivAt g (1 - ψ w) w :=
      fun w => (hasDerivAt_id w).sub (hUnitDeriv w)
    have hgDiff : Differentiable ℝ g := fun w => (hgDeriv w).differentiableAt
    have hgMono : Monotone g := by
      apply monotone_of_hasDerivAt_nonneg hgDeriv
      intro w
      change 0 ≤ 1 - ψ w
      dsimp only [ψ]
      have hle1 : symmStep ((w + 1) / 2) ≤ 1 := (hSymmIcc ((w + 1) / 2)).2
      linarith
    have hgAnti : AntitoneOn g (Set.Ici 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 1) hgDiff.continuous.continuousOn
        hgDiff.differentiableOn
      intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hgDeriv x).deriv]
      dsimp only [ψ]
      rw [hSymmOne ((x + 1) / 2) (by linarith)]
      linarith
    have hg1 : g 1 = 0 := by
      dsimp only [g]
      rw [hUnitOne, sub_self]
    refine ⟨?_, ?_⟩
    · intro w hw
      have hle : g w ≤ g 1 := hgAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
      have hge : g 1 ≤ g w := hgMono hw
      have hgw : g w = 0 := by linarith
      dsimp only [g] at hgw
      linarith
    · intro w
      rcases le_total w 1 with hw | hw
      · have hle : g w ≤ g 1 := hgMono hw
        dsimp only [g] at hle
        linarith
      · have hle : g w ≤ g 1 := hgAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hw) hw
        dsimp only [g] at hle
        linarith

  have hUnitUpper : ∀ w : ℝ, |w| ≤ 1 → smoothAbsUnit w ≤ 1 := by
    have hMonoNonneg : MonotoneOn smoothAbsUnit (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hUnitDiff.continuous.continuousOn
        hUnitDiff.differentiableOn
      intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [hUnitDerivEq]
      dsimp only [ψ]
      have hhalf : 1 / 2 ≤ symmStep ((x + 1) / 2) :=
        hSymmHalf ((x + 1) / 2) (by linarith)
      linarith
    intro w hw
    have hAbsEq : smoothAbsUnit |w| = smoothAbsUnit w := by
      rcases abs_choice w with h | h <;> rw [h]
      exact hUnitEven w
    rw [← hAbsEq, ← hUnitOne]
    exact hMonoNonneg (Set.mem_Ici.mpr (abs_nonneg w)) (Set.mem_Ici.mpr (by norm_num)) hw

  have hAbsVal : ∀ {e : ℝ}, 0 < e → ∀ u : ℝ, smoothAbs e u = e * smoothAbsUnit (u / e) := by
    intro e he_pos u
    unfold smoothAbs
    simp only [not_le.mpr he_pos, ↓reduceIte]

  have hUnitScalePos : ∀ {e : ℝ}, 0 < e → ∀ u : ℝ, e ≤ u → e * smoothAbsUnit (u / e) = u := by
    intro e he_pos u hu
    have hw : 1 ≤ u / e := (le_div_iff₀ he_pos).mpr (by linarith)
    rw [hUnitOuterAndLower.1 (u / e) hw]
    field_simp [ne_of_gt he_pos]

  have hUnitScaleNeg : ∀ {e : ℝ}, 0 < e → ∀ u : ℝ, u ≤ -e → e * smoothAbsUnit (u / e) = -u := by
    intro e he_pos u hu
    have hw : 1 ≤ -(u / e) := by
      rw [← neg_div, le_div_iff₀ he_pos]
      linarith
    rw [← hUnitEven (u / e), hUnitOuterAndLower.1 (-(u / e)) hw]
    field_simp [ne_of_gt he_pos]

  have hAbsPos : ∀ {e : ℝ}, 0 < e → ∀ u : ℝ, e ≤ u → smoothAbs e u = u :=
    fun he_pos u hu => (hAbsVal he_pos u).trans (hUnitScalePos he_pos u hu)

  have hAbsNeg : ∀ {e : ℝ}, 0 < e → ∀ u : ℝ, u ≤ -e → smoothAbs e u = -u :=
    fun he_pos u hu => (hAbsVal he_pos u).trans (hUnitScaleNeg he_pos u hu)

  have hAbsLower : ∀ {e : ℝ}, 0 < e → ∀ u : ℝ, |u| ≤ smoothAbs e u := by
    intro e he_pos u
    rw [hAbsVal he_pos u]
    have h1 : u / e ≤ smoothAbsUnit (u / e) := hUnitOuterAndLower.2 (u / e)
    have h2 : -(u / e) ≤ smoothAbsUnit (u / e) := by
      have := hUnitOuterAndLower.2 (-(u / e))
      rwa [hUnitEven] at this
    have habs : |u / e| ≤ smoothAbsUnit (u / e) := abs_le.mpr ⟨by linarith, h1⟩
    rw [abs_div, abs_of_pos he_pos, div_le_iff₀ he_pos] at habs
    linarith

  have hAbsUpper : ∀ {e : ℝ}, 0 < e → ∀ u : ℝ, |u| ≤ e → smoothAbs e u ≤ e := by
    intro e he_pos u hu
    rw [hAbsVal he_pos u]
    have hw : |u / e| ≤ 1 := by
      rw [abs_div, abs_of_pos he_pos, div_le_iff₀ he_pos]
      linarith
    have hle1 : smoothAbsUnit (u / e) ≤ 1 := hUnitUpper (u / e) hw
    nlinarith

  have hAbsDeriv : ∀ {e : ℝ}, 0 < e → ∀ u : ℝ,
      HasDerivAt (smoothAbs e) (2 * symmStep ((u + e) / (2 * e)) - 1) u := by
    intro e he_pos u
    have hfn : smoothAbs e = fun x => e * smoothAbsUnit (x / e) := funext (hAbsVal he_pos)
    rw [hfn]
    have he_ne : e ≠ 0 := ne_of_gt he_pos
    have hd := (((hUnitDeriv (u / e)).comp u ((hasDerivAt_id u).div_const e)).const_mul e :
      HasDerivAt (fun y => e * (smoothAbsUnit ∘ fun x => x / e) y)
        (e * (ψ (u / e) * (1 / e))) u)
    have hval : e * (ψ (u / e) * (1 / e)) = 2 * symmStep ((u + e) / (2 * e)) - 1 := by
      dsimp only [ψ]
      have harg : (u / e + 1) / 2 = (u + e) / (2 * e) := by field_simp [he_ne]
      rw [harg]
      field_simp [he_ne]
    rw [hval] at hd
    exact hd

  
  
  
  have hn3 : 3 ≤ n := by
    have h0 : 3 ≤ (V 0).length := (hSimple 0 ⟨le_rfl, zero_le_one⟩).1
    rwa [hLen 0] at h0
  have hn_pos : 0 < n := by omega
  have hn_int_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn_pos

  let v : Fin n → ℝ → R3 := fun i t => (V t)[i.val]'(by rw [hLen t]; exact i.isLt)
  have hv_smooth : ∀ i : Fin n, ContDiff ℝ (⊤ : ℕ∞) (v i) := hVertSmooth

  have hSCR_len : ∀ {m : ℕ} (L : List R3) (hL : L.length = m) (hm_pos : 0 < m) (e θ : ℝ),
      let s : ℝ := (m : ℝ) * θ / (2 * Real.pi)
      let k : ℤ := Int.floor (s + 1 / 2)
      let u : ℝ := s - (k : ℝ)
      let idx : ℕ := (k % (m : ℤ)).toNat
      let v_prev : R3 := L[(idx + m - 1) % m]'(by rw [hL]; exact Nat.mod_lt _ hm_pos)
      let v_curr : R3 := L[idx % m]'(by rw [hL]; exact Nat.mod_lt _ hm_pos)
      let v_next : R3 := L[(idx + 1) % m]'(by rw [hL]; exact Nat.mod_lt _ hm_pos)
      let d_in : R3 := v_curr - v_prev
      let d_out : R3 := v_next - v_curr
      smoothCornerRound L e θ =
        v_curr + (u / 2) • (d_in + d_out) + (smoothAbs e u / 2) • (d_out - d_in) := by
    intro m L hL hm_pos e θ
    subst hL
    unfold smoothCornerRound
    exact dif_neg (Nat.ne_of_gt hm_pos)

  let idxFn : ℤ → ℕ := fun m => (m % (n : ℤ)).toNat
  let i_prev : ℤ → Fin n := fun m => ⟨(idxFn m + n - 1) % n, Nat.mod_lt _ hn_pos⟩
  let i_curr : ℤ → Fin n := fun m => ⟨idxFn m % n, Nat.mod_lt _ hn_pos⟩
  let i_next : ℤ → Fin n := fun m => ⟨(idxFn m + 1) % n, Nat.mod_lt _ hn_pos⟩

  have hIdxLt : ∀ m : ℤ, idxFn m < n := by
    intro m
    have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (ne_of_gt hn_int_pos)
    have hlt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m hn_int_pos
    dsimp only [idxFn]
    omega

  have hIdxCast : ∀ m : ℤ, (idxFn m : ℤ) = m % (n : ℤ) :=
    fun m => Int.toNat_of_nonneg (Int.emod_nonneg m (ne_of_gt hn_int_pos))

  have hIdxSucc : ∀ m : ℤ, idxFn (m + 1) = (idxFn m + 1) % n := by
    intro m
    let r : ℕ := idxFn m
    let q : ℤ := m / (n : ℤ)
    have hr_lt : r < n := hIdxLt m
    have hdiv := Int.mul_ediv_add_emod m (n : ℤ)
    have hm_decomp : m = (r : ℤ) + q * (n : ℤ) := by
      have hr_cast : (r : ℤ) = m % (n : ℤ) := hIdxCast m
      have hcomm : (n : ℤ) * q = q * (n : ℤ) := mul_comm _ _
      linarith
    by_cases hlt1 : r + 1 < n
    · have hm1 : m + 1 = ((r + 1 : ℕ) : ℤ) + q * (n : ℤ) := by
        rw [hm_decomp]
        push_cast
        ring
      have hmod : (m + 1) % (n : ℤ) = ((r + 1 : ℕ) : ℤ) := by
        rw [hm1, Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt1)
      dsimp only [idxFn]
      rw [hmod, Int.toNat_natCast, Nat.mod_eq_of_lt hlt1]
    · have heq : r + 1 = n := by omega
      have heq_z : (r : ℤ) + 1 = (n : ℤ) := by exact_mod_cast heq
      have hm1 : m + 1 = 0 + (q + 1) * (n : ℤ) := by
        calc m + 1 = (r : ℤ) + 1 + q * (n : ℤ) := by linarith
          _ = (n : ℤ) + q * (n : ℤ) := by rw [heq_z]
          _ = 0 + (q + 1) * (n : ℤ) := by ring
      have hmod : (m + 1) % (n : ℤ) = 0 := by
        rw [hm1, Int.add_mul_emod_self_right, Int.zero_emod]
      dsimp only [idxFn]
      change ((m + 1) % (n : ℤ)).toNat = (r + 1) % n
      rw [hmod, heq, Nat.mod_self]
      rfl

  have hCurrSucc : ∀ m : ℤ, i_curr (m + 1) = i_next m := by
    intro m
    apply Fin.ext
    dsimp only [i_curr, i_next]
    rw [hIdxSucc m, Nat.mod_mod]

  have hPrevSucc : ∀ m : ℤ, i_prev (m + 1) = i_curr m := by
    intro m
    apply Fin.ext
    dsimp only [i_prev, i_curr]
    rw [hIdxSucc m]
    have hr : idxFn m < n := hIdxLt m
    by_cases hlt : idxFn m + 1 < n
    · rw [Nat.mod_eq_of_lt hlt, show idxFn m + 1 + n - 1 = idxFn m + n by omega,
          Nat.add_mod_right]
    · have heq : idxFn m + 1 = n := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hr]
      omega

  have hIdxAddN : ∀ m : ℤ, idxFn (m + (n : ℤ)) = idxFn m := by
    intro m
    dsimp only [idxFn]
    rw [show m + (n : ℤ) = m + 1 * (n : ℤ) by ring, Int.add_mul_emod_self_right]

  let Γ : ℝ → ℝ → R3 := fun t θ => smoothCornerRound (V t) (ε t) θ
  let sFn : ℝ → ℝ := fun θ => (n : ℝ) * θ / (2 * Real.pi)
  let F_k : ℤ → ℝ × ℝ → R3 := fun k p =>
    let u : ℝ := sFn p.2 - (k : ℝ)
    let g : ℝ := ε p.1 * smoothAbsUnit (u / ε p.1)
    let d_in : R3 := v (i_curr k) p.1 - v (i_prev k) p.1
    let d_out : R3 := v (i_next k) p.1 - v (i_curr k) p.1
    v (i_curr k) p.1 + (u / 2) • (d_in + d_out) + (g / 2) • (d_out - d_in)

  have hFk_smooth : ∀ k : ℤ, ContDiff ℝ (⊤ : ℕ∞) (F_k k) := by
    intro k
    have hu_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => sFn p.2 - (k : ℝ)) :=
      ((contDiff_const.mul contDiff_snd).div_const (2 * Real.pi)).sub contDiff_const
    have heps_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ε p.1) :=
      hEpsSmooth.comp contDiff_fst
    have hq_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (sFn p.2 - (k : ℝ)) / ε p.1) :=
      hu_sm.div heps_sm (fun p => ne_of_gt (hEpsBounds p.1).1)
    have hg_sm : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => ε p.1 * smoothAbsUnit ((sFn p.2 - (k : ℝ)) / ε p.1)) :=
      heps_sm.mul (hUnitSmooth.comp hq_sm)
    have hvp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => v (i_prev k) p.1) :=
      (hv_smooth (i_prev k)).comp contDiff_fst
    have hvc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => v (i_curr k) p.1) :=
      (hv_smooth (i_curr k)).comp contDiff_fst
    have hvn : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => v (i_next k) p.1) :=
      (hv_smooth (i_next k)).comp contDiff_fst
    have hdin : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => v (i_curr k) p.1 - v (i_prev k) p.1) :=
      hvc.sub hvp
    have hdout : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => v (i_next k) p.1 - v (i_curr k) p.1) :=
      hvn.sub hvc
    exact (hvc.add ((hu_sm.div_const 2).smul (hdin.add hdout))).add
      ((hg_sm.div_const 2).smul (hdout.sub hdin))

  have hΓ_floor : ∀ t θ : ℝ, Γ t θ = F_k (Int.floor (sFn θ + 1 / 2)) (t, θ) := by
    intro t θ
    have hscr := hSCR_len (V t) (hLen t) hn_pos (ε t) θ
    dsimp only [Γ]
    rw [hscr]
    dsimp only [F_k, sFn]
    rw [hAbsVal (hEpsBounds t).1]

  have hWk_eq : ∀ (k : ℤ) (p : ℝ × ℝ),
      (k : ℝ) - 3 / 4 < sFn p.2 → sFn p.2 < (k : ℝ) + 3 / 4 →
      Function.uncurry Γ p = F_k k p := by
    rintro k ⟨t, θ⟩ hlo hhi
    dsimp only [Function.uncurry] at hlo hhi ⊢
    rw [hΓ_floor t θ]
    set s : ℝ := sFn θ
    set m : ℤ := Int.floor (s + 1 / 2)
    have hm_le : (m : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hm_lt : s + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
    have hm_lo : ((k - 1 : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hm_hi : (m : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
    have hm_lo_z : k - 1 < m + 1 := Int.cast_lt.mp hm_lo
    have hm_hi_z : m < k + 2 := Int.cast_lt.mp hm_hi
    have hm_cases : m = k - 1 ∨ m = k ∨ m = k + 1 := by omega
    obtain ⟨heps_pos, heps_le⟩ := hEpsBounds t
    rcases hm_cases with hmk | hmk | hmk
    · rw [hmk]
      have hm_lt' : s + 1 / 2 < ((k - 1 : ℤ) : ℝ) + 1 := by rw [← hmk]; exact hm_lt
      have hu_m : ε t ≤ s - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith
      have hu_k : s - (k : ℝ) ≤ -ε t := by push_cast at hm_lt'; linarith
      have hcs : i_next (k - 1) = i_curr k := by
        have h1 := hCurrSucc (k - 1)
        rw [sub_add_cancel] at h1
        exact h1.symm
      have hps : i_curr (k - 1) = i_prev k := by
        have h1 := hPrevSucc (k - 1)
        rw [sub_add_cancel] at h1
        exact h1.symm
      dsimp only [F_k]
      change v (i_curr (k - 1)) t + ((s - ((k - 1 : ℤ) : ℝ)) / 2) •
            ((v (i_curr (k - 1)) t - v (i_prev (k - 1)) t) +
             (v (i_next (k - 1)) t - v (i_curr (k - 1)) t)) +
          ((ε t * smoothAbsUnit ((s - ((k - 1 : ℤ) : ℝ)) / ε t)) / 2) •
            ((v (i_next (k - 1)) t - v (i_curr (k - 1)) t) -
             (v (i_curr (k - 1)) t - v (i_prev (k - 1)) t)) =
        v (i_curr k) t + ((s - (k : ℝ)) / 2) •
            ((v (i_curr k) t - v (i_prev k) t) + (v (i_next k) t - v (i_curr k) t)) +
          ((ε t * smoothAbsUnit ((s - (k : ℝ)) / ε t)) / 2) •
            ((v (i_next k) t - v (i_curr k) t) - (v (i_curr k) t - v (i_prev k) t))
      rw [hUnitScalePos heps_pos _ hu_m, hUnitScaleNeg heps_pos _ hu_k, hcs, hps]
      have hcast : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
      rw [hcast]
      ext j
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · rw [hmk]
    · rw [hmk]
      have hm_le' : ((k + 1 : ℤ) : ℝ) ≤ s + 1 / 2 := by rw [← hmk]; exact hm_le
      have hu_m : s - ((k + 1 : ℤ) : ℝ) ≤ -ε t := by push_cast; linarith
      have hu_k : ε t ≤ s - (k : ℝ) := by push_cast at hm_le'; linarith
      have hcs : i_curr (k + 1) = i_next k := hCurrSucc k
      have hps : i_prev (k + 1) = i_curr k := hPrevSucc k
      dsimp only [F_k]
      change v (i_curr (k + 1)) t + ((s - ((k + 1 : ℤ) : ℝ)) / 2) •
            ((v (i_curr (k + 1)) t - v (i_prev (k + 1)) t) +
             (v (i_next (k + 1)) t - v (i_curr (k + 1)) t)) +
          ((ε t * smoothAbsUnit ((s - ((k + 1 : ℤ) : ℝ)) / ε t)) / 2) •
            ((v (i_next (k + 1)) t - v (i_curr (k + 1)) t) -
             (v (i_curr (k + 1)) t - v (i_prev (k + 1)) t)) =
        v (i_curr k) t + ((s - (k : ℝ)) / 2) •
            ((v (i_curr k) t - v (i_prev k) t) + (v (i_next k) t - v (i_curr k) t)) +
          ((ε t * smoothAbsUnit ((s - (k : ℝ)) / ε t)) / 2) •
            ((v (i_next k) t - v (i_curr k) t) - (v (i_curr k) t - v (i_prev k) t))
      rw [hUnitScaleNeg heps_pos _ hu_m, hUnitScalePos heps_pos _ hu_k, hcs, hps]
      have hcast : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      ext j
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  have hJointSmooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Γ) := by
    rw [contDiff_iff_contDiffAt]
    intro p₀
    let k₀ : ℤ := Int.floor (sFn p₀.2 + 1 / 2)
    have hfl1 : (k₀ : ℝ) ≤ sFn p₀.2 + 1 / 2 := Int.floor_le _
    have hfl2 : sFn p₀.2 + 1 / 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hs_cont : Continuous (fun p : ℝ × ℝ => sFn p.2) :=
      ((continuous_const.mul continuous_snd).div_const (2 * Real.pi))
    let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | (k₀ : ℝ) - 3 / 4 < sFn p.2 ∧ sFn p.2 < (k₀ : ℝ) + 3 / 4}
    have hW_open : IsOpen W :=
      (isOpen_lt continuous_const hs_cont).inter (isOpen_lt hs_cont continuous_const)
    have hp₀_mem : p₀ ∈ W := ⟨by linarith, by linarith⟩
    have hev : Function.uncurry Γ =ᶠ[nhds p₀] F_k k₀ :=
      Filter.eventuallyEq_of_mem (hW_open.mem_nhds hp₀_mem) (fun p hp => hWk_eq k₀ p hp.1 hp.2)
    exact (hFk_smooth k₀).contDiffAt.congr_of_eventuallyEq hev

  have hPerGlobal : ∀ (t θ : ℝ), Γ t (θ + 2 * Real.pi) = Γ t θ := by
    intro t θ
    rw [hΓ_floor t (θ + 2 * Real.pi), hΓ_floor t θ]
    have hs_shift : sFn (θ + 2 * Real.pi) = sFn θ + (n : ℝ) := by
      dsimp only [sFn]
      field_simp [h2pi_ne]
    let k : ℤ := Int.floor (sFn θ + 1 / 2)
    have hfl : Int.floor (sFn (θ + 2 * Real.pi) + 1 / 2) = k + (n : ℤ) := by
      rw [hs_shift, show sFn θ + (n : ℝ) + 1 / 2 = (sFn θ + 1 / 2) + ((n : ℤ) : ℝ) by
        push_cast; ring]
      exact Int.floor_add_intCast (sFn θ + 1 / 2) (n : ℤ)
    rw [hfl]
    dsimp only [F_k]
    have hu_eq : sFn (θ + 2 * Real.pi) - ((k + (n : ℤ) : ℤ) : ℝ) = sFn θ - (k : ℝ) := by
      rw [hs_shift]
      push_cast
      ring
    have hip : i_prev (k + (n : ℤ)) = i_prev k := by
      apply Fin.ext; dsimp only [i_prev]; rw [hIdxAddN k]
    have hic : i_curr (k + (n : ℤ)) = i_curr k := by
      apply Fin.ext; dsimp only [i_curr]; rw [hIdxAddN k]
    have hin : i_next (k + (n : ℤ)) = i_next k := by
      apply Fin.ext; dsimp only [i_next]; rw [hIdxAddN k]
    rw [hu_eq, hip, hic, hin]

  
  
  
  have hSlice : ∀ (L : List R3) (e : ℝ),
      IsSimplePoly L → ValidRoundingRadius L e →
      Set.InjOn (smoothCornerRound L e) (Set.Ico 0 (2 * Real.pi)) ∧
      (∀ θ : ℝ, deriv (smoothCornerRound L e) θ ≠ 0) := by
    intro L e ⟨_, hSimpInj⟩ ⟨hm3, he_pos, he_le, hDisjTri, hDisjSeg⟩
    set m : ℕ := L.length
    have hm_ne : m ≠ 0 := by omega
    have hm_pos : 0 < m := by omega
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_real_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_real_pos
    have hm_int_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos

    let localCorner : ℤ → ℝ → R3 := fun k θ =>
      let s : ℝ := (m : ℝ) * θ / (2 * Real.pi)
      let u : ℝ := s - (k : ℝ)
      let v_prev : R3 := plCurve L ((k : ℝ) - 1)
      let v_curr : R3 := plCurve L (k : ℝ)
      let v_next : R3 := plCurve L ((k : ℝ) + 1)
      let d_in : R3 := v_curr - v_prev
      let d_out : R3 := v_next - v_curr
      v_curr + (u / 2) • (d_in + d_out) + (smoothAbs e u / 2) • (d_out - d_in)

    have hPlEval : ∀ x : ℝ,
        let s : ℝ := x - (m : ℝ) * Int.floor (x / (m : ℝ))
        let k : ℕ := (Int.floor s).toNat
        let α : ℝ := s - (k : ℝ)
        plCurve L x =
          (1 - α) • L[k % m]'(Nat.mod_lt _ hm_pos) +
            α • L[(k + 1) % m]'(Nat.mod_lt _ hm_pos) := by
      intro x
      unfold plCurve
      simp only [show L.length = m from rfl, hm_ne, ↓reduceDIte]

    have hPlPer : ∀ x : ℝ, ∀ q : ℤ, plCurve L (x + (q : ℝ) * (m : ℝ)) = plCurve L x := by
      intro x q
      rw [hPlEval (x + (q : ℝ) * (m : ℝ)), hPlEval x]
      have hdiv : (x + (q : ℝ) * (m : ℝ)) / (m : ℝ) = x / (m : ℝ) + (q : ℤ) := by
        field_simp [hm_real_ne]
      have hs : (x + (q : ℝ) * (m : ℝ)) -
          (m : ℝ) * (Int.floor ((x + (q : ℝ) * (m : ℝ)) / (m : ℝ)) : ℝ) =
          x - (m : ℝ) * (Int.floor (x / (m : ℝ)) : ℝ) := by
        rw [hdiv, Int.floor_add_intCast]
        push_cast
        ring
      exact congrArg (fun s : ℝ =>
        let k : ℕ := (Int.floor s).toNat
        let α : ℝ := s - (k : ℝ)
        (1 - α) • L[k % m]'(Nat.mod_lt _ hm_pos) +
          α • L[(k + 1) % m]'(Nat.mod_lt _ hm_pos)) hs

    have hPlEdge : ∀ (r : ℕ) (hr : r < m) (α : ℝ), 0 ≤ α → α < 1 →
        plCurve L ((r : ℝ) + α) =
          (1 - α) • L[r]'hr + α • L[(r + 1) % m]'(Nat.mod_lt _ hm_pos) := by
      intro r hr α hα0 hα1
      rw [hPlEval ((r : ℝ) + α)]
      have hr_lt : (r : ℝ) + α < (m : ℝ) := by
        have hr1 : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr
        linarith
      have hr_nonneg : 0 ≤ (r : ℝ) + α := by positivity
      have hfl_div : Int.floor (((r : ℝ) + α) / (m : ℝ)) = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by simp only [Int.cast_zero]; exact div_nonneg hr_nonneg (le_of_lt hm_real_pos),
               by simp only [Int.cast_zero, zero_add]; exact (div_lt_one hm_real_pos).mpr hr_lt⟩
      have hs_eq : ((r : ℝ) + α) - (m : ℝ) * (Int.floor (((r : ℝ) + α) / (m : ℝ)) : ℝ) =
          (r : ℝ) + α := by
        rw [hfl_div]
        ring
      have hstep1 := congrArg (fun s : ℝ =>
        let k : ℕ := (Int.floor s).toNat
        let α' : ℝ := s - (k : ℝ)
        (1 - α') • L[k % m]'(Nat.mod_lt _ hm_pos) +
          α' • L[(k + 1) % m]'(Nat.mod_lt _ hm_pos)) hs_eq
      dsimp only at hstep1 ⊢
      rw [hstep1]
      have hfl_s : (Int.floor ((r : ℝ) + α)).toNat = r := by
        have hfl : Int.floor ((r : ℝ) + α) = (r : ℤ) := by
          rw [Int.floor_eq_iff, Int.cast_natCast]
          exact ⟨by linarith, by linarith⟩
        rw [hfl, Int.toNat_natCast]
      have hstep2 := congrArg (fun k : ℕ =>
        let α' : ℝ := (r : ℝ) + α - (k : ℝ)
        (1 - α') • L[k % m]'(Nat.mod_lt _ hm_pos) +
          α' • L[(k + 1) % m]'(Nat.mod_lt _ hm_pos)) hfl_s
      dsimp only at hstep2
      rw [hstep2]
      have hsub : (r : ℝ) + α - (r : ℝ) = α := by ring
      have hmod : r % m = r := Nat.mod_eq_of_lt hr
      simp only [hsub, hmod]

    have hPlNat : ∀ (r : ℕ) (hr : r < m), plCurve L (r : ℝ) = L[r]'hr := by
      intro r hr
      simpa using hPlEdge r hr 0 le_rfl zero_lt_one

    have hPlNatSucc : ∀ (r : ℕ) (hr : r < m),
        plCurve L ((r : ℝ) + 1) = L[(r + 1) % m]'(Nat.mod_lt _ hm_pos) := by
      intro r hr
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr) with hr1 | hr1
      · have h1 : (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, hPlNat (r + 1) hr1]
        simp only [Nat.mod_eq_of_lt hr1]
      · have hr1' : r + 1 = m := hr1
        have h1 : (r : ℝ) + 1 = (0 : ℝ) + ((1 : ℤ) : ℝ) * (m : ℝ) := by
          have hcast : ((r + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hr1'
          push_cast at hcast ⊢
          linarith
        have h0 : plCurve L (0 : ℝ) = L[0]'hm_pos := by simpa using hPlNat 0 hm_pos
        rw [h1, hPlPer 0 1, h0]
        simp only [hr1', Nat.mod_self]

    have hPlNatPred : ∀ (r : ℕ) (hr : r < m),
        plCurve L ((r : ℝ) - 1) = L[(r + m - 1) % m]'(Nat.mod_lt _ hm_pos) := by
      intro r hr
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · have h1 : ((0 : ℕ) : ℝ) - 1 =
            ((m - 1 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) * (m : ℝ) := by
          have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            simpa using (Nat.cast_sub (show 1 ≤ m by omega) : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - (1 : ℕ))
          rw [hm1]
          push_cast
          ring
        rw [h1, hPlPer ((m - 1 : ℕ) : ℝ) (-1), hPlNat (m - 1) (by omega)]
        have hmod : (0 + m - 1) % m = m - 1 := by
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod]
      · have h1 : (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := by
          simpa using
            ((Nat.cast_sub (show 1 ≤ r by omega) : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - (1 : ℕ)).symm)
        rw [h1, hPlNat (r - 1) (by omega)]
        have hmod : (r + m - 1) % m = r - 1 := by
          have heq : r + m - 1 = (r - 1) + m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod]

    have hPlInt : ∀ k : ℤ,
        let idx : ℕ := (k % (m : ℤ)).toNat
        have hidx : idx < m := by
          have hlt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hm_int_pos
          have hnn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (ne_of_gt hm_int_pos)
          omega
        plCurve L (k : ℝ) = L[idx]'hidx ∧
        plCurve L ((k : ℝ) + 1) = L[(idx + 1) % m]'(Nat.mod_lt _ hm_pos) ∧
        plCurve L ((k : ℝ) - 1) = L[(idx + m - 1) % m]'(Nat.mod_lt _ hm_pos) := by
      intro k
      let idx : ℕ := (k % (m : ℤ)).toNat
      have hnn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (ne_of_gt hm_int_pos)
      have hlt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hm_int_pos
      have hidx : idx < m := by omega
      have hdiv := Int.ediv_mul_add_emod k (m : ℤ)
      have hk_eq : (k : ℝ) = (idx : ℝ) + ((k / (m : ℤ) : ℤ) : ℝ) * (m : ℝ) := by
        have hidx_cast : (idx : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hnn
        have hdiv' : k = (idx : ℤ) + (k / (m : ℤ)) * (m : ℤ) := by
          have hmul : (k / (m : ℤ)) * (m : ℤ) = (m : ℤ) * (k / (m : ℤ)) := mul_comm _ _
          linarith
        exact_mod_cast hdiv'
      refine ⟨?_, ?_, ?_⟩
      · rw [hk_eq, hPlPer (idx : ℝ) (k / (m : ℤ)), hPlNat idx hidx]
      · have hk1 : (k : ℝ) + 1 = ((idx : ℝ) + 1) + ((k / (m : ℤ) : ℤ) : ℝ) * (m : ℝ) := by
          linarith
        rw [hk1, hPlPer ((idx : ℝ) + 1) (k / (m : ℤ)), hPlNatSucc idx hidx]
      · have hk_1 : (k : ℝ) - 1 = ((idx : ℝ) - 1) + ((k / (m : ℤ) : ℤ) : ℝ) * (m : ℝ) := by
          linarith
        rw [hk_1, hPlPer ((idx : ℝ) - 1) (k / (m : ℤ)), hPlNatPred idx hidx]

    have hSCR_eq_local : ∀ θ : ℝ,
        smoothCornerRound L e θ =
          localCorner (Int.floor ((m : ℝ) * θ / (2 * Real.pi) + 1 / 2)) θ := by
      intro θ
      unfold smoothCornerRound
      simp only [show L.length = m from rfl, hm_ne, ↓reduceDIte]
      dsimp only [localCorner]
      set k_fl : ℤ := Int.floor ((m : ℝ) * θ / (2 * Real.pi) + 1 / 2)
      obtain ⟨h0, h1, h_1⟩ := hPlInt k_fl
      set idx : ℕ := (k_fl % (m : ℤ)).toNat
      have hidx : idx < m := by
        have hlt : k_fl % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k_fl hm_int_pos
        have hnn : 0 ≤ k_fl % (m : ℤ) := Int.emod_nonneg k_fl (ne_of_gt hm_int_pos)
        omega
      have hcurr : L[idx % m]'(Nat.mod_lt _ hm_pos) = L[idx]'hidx :=
        congrArg (fun p : Fin m => L[p.val]'p.isLt)
          (@Fin.ext m ⟨idx % m, Nat.mod_lt _ hm_pos⟩ ⟨idx, hidx⟩ (Nat.mod_eq_of_lt hidx))
      rw [h0, h1, h_1, hcurr]

    have hPerSlice : ∀ θ : ℝ, smoothCornerRound L e (θ + 2 * Real.pi) = smoothCornerRound L e θ := by
      intro θ
      rw [hSCR_eq_local (θ + 2 * Real.pi), hSCR_eq_local θ]
      have hs : (m : ℝ) * (θ + 2 * Real.pi) / (2 * Real.pi) =
          (m : ℝ) * θ / (2 * Real.pi) + (m : ℝ) := by
        field_simp [h2pi_ne]
      have hfl : Int.floor ((m : ℝ) * (θ + 2 * Real.pi) / (2 * Real.pi) + 1 / 2) =
          Int.floor ((m : ℝ) * θ / (2 * Real.pi) + 1 / 2) + (m : ℤ) := by
        rw [hs, show (m : ℝ) * θ / (2 * Real.pi) + (m : ℝ) + 1 / 2 =
          ((m : ℝ) * θ / (2 * Real.pi) + 1 / 2) + ((m : ℤ) : ℝ) by push_cast; ring]
        exact Int.floor_add_intCast _ (m : ℤ)
      rw [hfl]
      dsimp only [localCorner]
      rw [hs]
      let k_fl : ℤ := Int.floor ((m : ℝ) * θ / (2 * Real.pi) + 1 / 2)
      have hu : (m : ℝ) * θ / (2 * Real.pi) + (m : ℝ) - ((k_fl + (m : ℤ) : ℤ) : ℝ) =
          (m : ℝ) * θ / (2 * Real.pi) - (k_fl : ℝ) := by push_cast; ring
      have hv0 : plCurve L (((k_fl + (m : ℤ) : ℤ) : ℝ)) = plCurve L (k_fl : ℝ) := by
        rw [show (((k_fl + (m : ℤ) : ℤ) : ℝ)) = (k_fl : ℝ) + ((1 : ℤ) : ℝ) * (m : ℝ) by
          push_cast; ring]
        exact hPlPer (k_fl : ℝ) 1
      have hv1 : plCurve L (((k_fl + (m : ℤ) : ℤ) : ℝ) + 1) = plCurve L ((k_fl : ℝ) + 1) := by
        rw [show (((k_fl + (m : ℤ) : ℤ) : ℝ) + 1) = ((k_fl : ℝ) + 1) + ((1 : ℤ) : ℝ) * (m : ℝ) by
          push_cast; ring]
        exact hPlPer ((k_fl : ℝ) + 1) 1
      have hv_1 : plCurve L (((k_fl + (m : ℤ) : ℤ) : ℝ) - 1) = plCurve L ((k_fl : ℝ) - 1) := by
        rw [show (((k_fl + (m : ℤ) : ℤ) : ℝ) - 1) = ((k_fl : ℝ) - 1) + ((1 : ℤ) : ℝ) * (m : ℝ) by
          push_cast; ring]
        exact hPlPer ((k_fl : ℝ) - 1) 1
      rw [hu, hv0, hv1, hv_1]

    have hWideEq : ∀ (k : ℤ) (θ : ℝ),
        (k : ℝ) - 1 + e ≤ (m : ℝ) * θ / (2 * Real.pi) →
        (m : ℝ) * θ / (2 * Real.pi) ≤ (k : ℝ) + 1 - e →
        smoothCornerRound L e θ = localCorner k θ := by
      intro k θ hlo hhi
      rw [hSCR_eq_local θ]
      set s : ℝ := (m : ℝ) * θ / (2 * Real.pi)
      set k_fl : ℤ := Int.floor (s + 1 / 2)
      have hk_le : (k_fl : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
      have hk_gt : s + 1 / 2 < (k_fl : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
      have hk_lo : ((k - 1 : ℤ) : ℝ) < ((k_fl + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hk_hi : (k_fl : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
      have hk_lo_z : k - 1 < k_fl + 1 := Int.cast_lt.mp hk_lo
      have hk_hi_z : k_fl < k + 2 := Int.cast_lt.mp hk_hi
      have hk_cases : k_fl = k - 1 ∨ k_fl = k ∨ k_fl = k + 1 := by omega
      rcases hk_cases with hkk | hkk | hkk
      · rw [hkk]
        dsimp only [localCorner]
        have hk_gt' : s + 1 / 2 < ((k - 1 : ℤ) : ℝ) + 1 := by rw [← hkk]; exact hk_gt
        have hu_m : e ≤ s - ((k - 1 : ℤ) : ℝ) := by push_cast; linarith
        have hu_k : s - (k : ℝ) ≤ -e := by push_cast at hk_gt'; linarith
        rw [hAbsPos he_pos _ hu_m, hAbsNeg he_pos _ hu_k]
        have hc1 : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
        have hc0 : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
        rw [hc1, hc0]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · rw [hkk]
      · rw [hkk]
        dsimp only [localCorner]
        have hk_le' : ((k + 1 : ℤ) : ℝ) ≤ s + 1 / 2 := by rw [← hkk]; exact hk_le
        have hu_m : s - ((k + 1 : ℤ) : ℝ) ≤ -e := by push_cast; linarith
        have hu_k : e ≤ s - (k : ℝ) := by push_cast at hk_le'; linarith
        rw [hAbsNeg he_pos _ hu_m, hAbsPos he_pos _ hu_k]
        have hc_1 : ((k + 1 : ℤ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
        have hc0 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hc_1, hc0]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring

    have hEdgeEq : ∀ (j : Fin m) (θ : ℝ),
        (j.val : ℝ) + e ≤ (m : ℝ) * θ / (2 * Real.pi) →
        (m : ℝ) * θ / (2 * Real.pi) ≤ (j.val : ℝ) + 1 - e →
        smoothCornerRound L e θ = plCurve L ((m : ℝ) * θ / (2 * Real.pi)) := by
      intro j θ hlo hhi
      set s : ℝ := (m : ℝ) * θ / (2 * Real.pi)
      rw [hWideEq (j.val : ℤ) θ (by push_cast; linarith) (by push_cast; linarith)]
      dsimp only [localCorner]
      simp only [Int.cast_natCast]
      have hu : e ≤ s - (j.val : ℝ) := by linarith
      rw [hAbsPos he_pos _ hu, hPlNat j.val j.isLt, hPlNatSucc j.val j.isLt]
      have hs_eq : s = (j.val : ℝ) + (s - (j.val : ℝ)) := by ring
      conv_rhs => rw [hs_eq]
      rw [hPlEdge j.val j.isLt (s - (j.val : ℝ)) (by linarith) (by linarith)]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

    have hEdgeNeZero : ∀ (r : ℕ) (hr : r < m),
        L[(r + 1) % m]'(Nat.mod_lt _ hm_pos) ≠ L[r]'hr := by
      intro r hr heq
      have hs1_mem : (r : ℝ) ∈ Set.Ico (0 : ℝ) (m : ℝ) :=
        ⟨Nat.cast_nonneg r, by exact_mod_cast hr⟩
      have hs2_mem : (r : ℝ) + 1 / 2 ∈ Set.Ico (0 : ℝ) (m : ℝ) := by
        have hr1 : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr
        exact ⟨by positivity, by linarith⟩
      have hval1 : plCurve L (r : ℝ) = L[r]'hr := hPlNat r hr
      have hval2 : plCurve L ((r : ℝ) + 1 / 2) = L[r]'hr := by
        rw [hPlEdge r hr (1 / 2) (by norm_num) (by norm_num), heq]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have heq_st := hSimpInj (r : ℝ) hs1_mem ((r : ℝ) + 1 / 2) hs2_mem (hval1.trans hval2.symm)
      linarith

    have hBisector : ∀ k : ℤ, ∃ b : R3,
        0 < inner ℝ b (plCurve L (k : ℝ) - plCurve L ((k : ℝ) - 1)) ∧
        0 < inner ℝ b (plCurve L ((k : ℝ) + 1) - plCurve L (k : ℝ)) := by
      intro k
      obtain ⟨hk0, hk1, hk_1⟩ := hPlInt k
      set r : ℕ := (k % (m : ℤ)).toNat
      have hr : r < m := by
        have hlt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hm_int_pos
        have hnn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (ne_of_gt hm_int_pos)
        omega
      set p : ℕ := (r + m - 1) % m
      have hp : p < m := Nat.mod_lt _ hm_pos
      have hp_succ : (p + 1) % m = r := by
        dsimp only [p]
        rw [Nat.mod_add_mod]
        have hsum : r + m - 1 + 1 = r + m := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      have hp_ne_r : p ≠ r := by
        dsimp only [p]
        rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · have heq : r + m - 1 = (r - 1) + m := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      set d_in : R3 := plCurve L (k : ℝ) - plCurve L ((k : ℝ) - 1)
      set d_out : R3 := plCurve L ((k : ℝ) + 1) - plCurve L (k : ℝ)
      have hd_in_eq : d_in = L[r]'hr - L[p]'hp := by
        dsimp only [d_in]; rw [hk0, hk_1]
      have hd_out_eq : d_out = L[(r + 1) % m]'(Nat.mod_lt _ hm_pos) - L[r]'hr := by
        dsimp only [d_out]; rw [hk1, hk0]
      have hd_in_ne : d_in ≠ 0 := by
        rw [hd_in_eq, sub_ne_zero]
        simpa only [hp_succ] using hEdgeNeZero p hp
      have hd_out_ne : d_out ≠ 0 := by
        rw [hd_out_eq, sub_ne_zero]
        exact hEdgeNeZero r hr
      have hNoFold : ∀ c : ℝ, 0 < c → d_out ≠ (-c) • d_in := by
        intro c hc hfold
        let δ : ℝ := min (1 / 2) (1 / (2 * c))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
        have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
        have hcδ_pos : 0 < c * δ := mul_pos hc hδ_pos
        have hcδ_le_half : c * δ ≤ 1 / 2 := by
          have hle : δ ≤ 1 / (2 * c) := min_le_right _ _
          have hmul : c * δ ≤ c * (1 / (2 * c)) :=
            mul_le_mul_of_nonneg_left hle (le_of_lt hc)
          have hval : c * (1 / (2 * c)) = 1 / 2 := by field_simp [ne_of_gt hc]
          linarith
        let s1 : ℝ := (p : ℝ) + (1 - c * δ)
        let s2 : ℝ := (r : ℝ) + δ
        have hs1_mem : s1 ∈ Set.Ico (0 : ℝ) (m : ℝ) := by
          have hp1 : (p : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hp
          exact ⟨by dsimp [s1]; linarith, by dsimp [s1]; linarith⟩
        have hs2_mem : s2 ∈ Set.Ico (0 : ℝ) (m : ℝ) := by
          have hr1 : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr
          exact ⟨by dsimp [s2]; positivity, by dsimp [s2]; linarith⟩
        have hpl1 : plCurve L s1 = L[r]'hr - (c * δ) • d_in := by
          dsimp only [s1]
          rw [hPlEdge p hp (1 - c * δ) (by linarith) (by linarith), hd_in_eq]
          simp only [hp_succ]
          ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hpl2 : plCurve L s2 = L[r]'hr + δ • d_out := by
          dsimp only [s2]
          rw [hPlEdge r hr δ (le_of_lt hδ_pos) (by linarith), hd_out_eq]
          ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hpl_eq : plCurve L s1 = plCurve L s2 := by
          rw [hpl1, hpl2, hfold, smul_smul]
          ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hs_eq : s1 = s2 := hSimpInj s1 hs1_mem s2 hs2_mem hpl_eq
        have hfl1 : Int.floor s1 = (p : ℤ) := by
          rw [Int.floor_eq_iff, Int.cast_natCast]
          exact ⟨by dsimp [s1]; linarith, by dsimp [s1]; linarith⟩
        have hfl2 : Int.floor s2 = (r : ℤ) := by
          rw [Int.floor_eq_iff, Int.cast_natCast]
          exact ⟨by dsimp [s2]; linarith, by dsimp [s2]; linarith⟩
        rw [hs_eq, hfl2] at hfl1
        exact hp_ne_r (Int.ofNat.inj hfl1.symm)
      have hnin_pos : 0 < ‖d_in‖ := norm_pos_iff.mpr hd_in_ne
      have hnout_pos : 0 < ‖d_out‖ := norm_pos_iff.mpr hd_out_ne
      let u_in : R3 := ‖d_in‖⁻¹ • d_in
      let u_out : R3 := ‖d_out‖⁻¹ • d_out
      let b : R3 := u_in + u_out
      have hu_in_norm : ‖u_in‖ = 1 := by
        dsimp only [u_in]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (ne_of_gt hnin_pos)]
      have hu_out_norm : ‖u_out‖ = 1 := by
        dsimp only [u_out]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (ne_of_gt hnout_pos)]
      have hb_ne : b ≠ 0 := by
        intro hb0
        have hu_eq : u_out = -u_in := eq_neg_of_add_eq_zero_right hb0
        have hd_eq : d_out = (-(‖d_out‖ / ‖d_in‖)) • d_in := by
          calc d_out = ‖d_out‖ • u_out := by
                dsimp only [u_out]
                rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnout_pos), one_smul]
            _ = ‖d_out‖ • (-u_in) := by rw [hu_eq]
            _ = (-(‖d_out‖ / ‖d_in‖)) • d_in := by
                dsimp only [u_in]
                rw [smul_neg, smul_smul, neg_smul]
                congr 1
        exact hNoFold (‖d_out‖ / ‖d_in‖) (div_pos hnout_pos hnin_pos) hd_eq
      have hb_norm_pos : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb_ne)
      have h1_plus_inner : 0 < 1 + inner ℝ u_in u_out := by
        have hsq : ‖b‖ ^ 2 = 2 * (1 + inner ℝ u_in u_out) := by
          dsimp only [b]
          rw [norm_add_sq_real, hu_in_norm, hu_out_norm]
          ring
        linarith
      refine ⟨b, ?_, ?_⟩
      · have hd_in_u : d_in = ‖d_in‖ • u_in := by
          dsimp only [u_in]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnin_pos), one_smul]
        rw [hd_in_u, inner_smul_right, inner_add_left, real_inner_self_eq_norm_sq,
            hu_in_norm, real_inner_comm u_in u_out]
        have : 1 ^ 2 + inner ℝ u_in u_out = 1 + inner ℝ u_in u_out := by ring
        rw [this]
        exact mul_pos hnin_pos h1_plus_inner
      · have hd_out_u : d_out = ‖d_out‖ • u_out := by
          dsimp only [u_out]
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnout_pos), one_smul]
        rw [hd_out_u, inner_smul_right, inner_add_left, real_inner_self_eq_norm_sq,
            hu_out_norm]
        have : inner ℝ u_in u_out + 1 ^ 2 = 1 + inner ℝ u_in u_out := by ring
        rw [this]
        exact mul_pos hnout_pos h1_plus_inner

    have hPlMinusEps : ∀ r : Fin m,
        plCurve L ((r.val : ℝ) - e) =
          L[r.val]'r.isLt - e • (plCurve L (r.val : ℝ) - plCurve L ((r.val : ℝ) - 1)) := by
      intro r
      rw [hPlNat r.val r.isLt, hPlNatPred r.val r.isLt]
      let p : ℕ := (r.val + m - 1) % m
      have hp : p < m := Nat.mod_lt _ hm_pos
      have hp_succ : (p + 1) % m = r.val := by
        dsimp only [p]
        rw [Nat.mod_add_mod]
        have hsum : r.val + m - 1 + 1 = r.val + m := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      have hshift : ∃ q : ℤ, (r.val : ℝ) - e = (p : ℝ) + (1 - e) + (q : ℝ) * (m : ℝ) := by
        rcases Nat.eq_zero_or_pos r.val with hr0 | hr_pos
        · refine ⟨-1, ?_⟩
          have hp0 : p = m - 1 := by
            dsimp only [p]
            rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)]
          have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            simpa using (Nat.cast_sub (show 1 ≤ m by omega) : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - (1 : ℕ))
          rw [hr0, hp0, hm1]
          push_cast
          ring
        · refine ⟨0, ?_⟩
          have hp1 : p = r.val - 1 := by
            dsimp only [p]
            have heq : r.val + m - 1 = (r.val - 1) + m := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hr1 : ((r.val - 1 : ℕ) : ℝ) = (r.val : ℝ) - 1 := by
            simpa using
              (Nat.cast_sub (show 1 ≤ r.val by omega) :
                ((r.val - 1 : ℕ) : ℝ) = (r.val : ℝ) - (1 : ℕ))
          rw [hp1, hr1]
          push_cast
          ring
      obtain ⟨q, hq⟩ := hshift
      rw [hq, hPlPer ((p : ℝ) + (1 - e)) q, hPlEdge p hp (1 - e) (by linarith) (by linarith)]
      simp only [hp_succ]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

    have hPlPlusEps : ∀ r : Fin m,
        plCurve L ((r.val : ℝ) + e) =
          L[r.val]'r.isLt + e • (plCurve L ((r.val : ℝ) + 1) - plCurve L (r.val : ℝ)) := by
      intro r
      rw [hPlNat r.val r.isLt, hPlNatSucc r.val r.isLt,
          hPlEdge r.val r.isLt e (le_of_lt he_pos) (by linarith)]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

    have hMemTri : ∀ (r : Fin m) (u g : ℝ), |u| ≤ g → g ≤ e →
        plCurve L (r.val : ℝ) +
          (u / 2) • ((plCurve L (r.val : ℝ) - plCurve L ((r.val : ℝ) - 1)) +
                     (plCurve L ((r.val : ℝ) + 1) - plCurve L (r.val : ℝ))) +
          (g / 2) • ((plCurve L ((r.val : ℝ) + 1) - plCurve L (r.val : ℝ)) -
                     (plCurve L (r.val : ℝ) - plCurve L ((r.val : ℝ) - 1))) ∈
        cornerTri L e r := by
      intro r u g hug hge
      unfold cornerTri
      obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hug
      have hw0_nn : 0 ≤ (g - u) / (2 * e) := div_nonneg (by linarith) (by positivity)
      have hw1_nn : 0 ≤ 1 - g / e := sub_nonneg.mpr ((div_le_one he_pos).mpr hge)
      have hw2_nn : 0 ≤ (g + u) / (2 * e) := div_nonneg (by linarith) (by positivity)
      have hw0_mul : ((g - u) / (2 * e)) * e = (g - u) / 2 := by field_simp [ne_of_gt he_pos]
      have hw2_mul : ((g + u) / (2 * e)) * e = (g + u) / 2 := by field_simp [ne_of_gt he_pos]
      have hw_sum : (g - u) / (2 * e) + (1 - g / e) + (g + u) / (2 * e) = 1 := by
        field_simp [ne_of_gt he_pos]
        ring
      set w0 : ℝ := (g - u) / (2 * e)
      set w1 : ℝ := 1 - g / e
      set w2 : ℝ := (g + u) / (2 * e)
      let w : Fin 3 → ℝ := fun idx =>
        if idx.val = 0 then w0
        else if idx.val = 1 then w1
        else w2
      let z : Fin 3 → R3 := fun idx =>
        if idx.val = 0 then plCurve L ((r.val : ℝ) - e)
        else if idx.val = 1 then L[r.val]'r.isLt
        else plCurve L ((r.val : ℝ) + e)
      apply mem_convexHull_of_exists_fintype w z
      · intro idx
        fin_cases idx
        · exact hw0_nn
        · exact hw1_nn
        · exact hw2_nn
      · rw [Fin.sum_univ_three]
        exact hw_sum
      · intro idx
        fin_cases idx <;> simp [z]
      · rw [Fin.sum_univ_three]
        change w0 • plCurve L ((r.val : ℝ) - e) + w1 • L[r.val]'r.isLt +
            w2 • plCurve L ((r.val : ℝ) + e) = _
        have hMinus := hPlMinusEps r
        have hPlus := hPlPlusEps r
        set d_in_r : R3 := plCurve L (r.val : ℝ) - plCurve L ((r.val : ℝ) - 1)
        set d_out_r : R3 := plCurve L ((r.val : ℝ) + 1) - plCurve L (r.val : ℝ)
        rw [hMinus, hPlus, hPlNat r.val r.isLt]
        clear_value w0 w1 w2 d_in_r d_out_r
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination
          (L[r.val]'r.isLt).ofLp i * hw_sum -
          d_in_r.ofLp i * hw0_mul +
          d_out_r.ofLp i * hw2_mul

    have hMemSeg : ∀ (j : Fin m) (s : ℝ),
        (j.val : ℝ) + e ≤ s → s ≤ (j.val : ℝ) + 1 - e →
        plCurve L s ∈ truncSeg L e j := by
      intro j s hlo hhi
      unfold truncSeg
      rw [segment_eq_image]
      have hdenom_pos : 0 < 1 - 2 * e := by linarith
      have hdenom_ne : 1 - 2 * e ≠ 0 := ne_of_gt hdenom_pos
      set τ : ℝ := (s - ((j.val : ℝ) + e)) / (1 - 2 * e)
      have hτ_mul : τ * (1 - 2 * e) = s - ((j.val : ℝ) + e) := div_mul_cancel₀ _ hdenom_ne
      refine ⟨τ, ⟨div_nonneg (by linarith) (le_of_lt hdenom_pos),
        (div_le_one hdenom_pos).mpr (by linarith)⟩, ?_⟩
      dsimp only
      rw [hPlEdge j.val j.isLt e (le_of_lt he_pos) (by linarith),
          show (j.val : ℝ) + 1 - e = (j.val : ℝ) + (1 - e) by ring,
          hPlEdge j.val j.isLt (1 - e) (by linarith) (by linarith)]
      have hs_eq : s = (j.val : ℝ) + (s - (j.val : ℝ)) := by ring
      conv_rhs => rw [hs_eq]
      rw [hPlEdge j.val j.isLt (s - (j.val : ℝ)) (by linarith) (by linarith)]
      clear_value τ
      have hc1 : (1 - τ) * (1 - e) + τ * e = 1 - (s - (j.val : ℝ)) := by
        linear_combination -hτ_mul
      have hc2 : (1 - τ) * e + τ * (1 - e) = s - (j.val : ℝ) := by
        linear_combination hτ_mul
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        (L[j.val]'j.isLt).ofLp i * hc1 +
        (L[(j.val + 1) % m]'(Nat.mod_lt _ hm_pos)).ofLp i * hc2

    have hConvPos : ∀ {τ a b_val : ℝ}, 0 ≤ τ → τ ≤ 1 → 0 < a → 0 < b_val →
        0 < (1 - τ) * a + τ * b_val := by
      intro τ a b_val hτ0 hτ1 ha hb_val
      have hm_ab : 0 < min a b_val := lt_min ha hb_val
      have h1 : 0 ≤ (1 - τ) * (a - min a b_val) :=
        mul_nonneg (sub_nonneg.mpr hτ1) (sub_nonneg.mpr (min_le_left a b_val))
      have h2 : 0 ≤ τ * (b_val - min a b_val) :=
        mul_nonneg hτ0 (sub_nonneg.mpr (min_le_right a b_val))
      linarith

    have hLocalDeriv : ∀ (k : ℤ) (θ : ℝ),
        let u : ℝ := (m : ℝ) * θ / (2 * Real.pi) - (k : ℝ)
        let τ : ℝ := symmStep ((u + e) / (2 * e))
        HasDerivAt (localCorner k)
          (((m : ℝ) / (2 * Real.pi)) •
            ((1 - τ) • (plCurve L (k : ℝ) - plCurve L ((k : ℝ) - 1)) +
             τ • (plCurve L ((k : ℝ) + 1) - plCurve L (k : ℝ)))) θ := by
      intro k θ
      let u : ℝ := (m : ℝ) * θ / (2 * Real.pi) - (k : ℝ)
      let τ : ℝ := symmStep ((u + e) / (2 * e))
      let d_in : R3 := plCurve L (k : ℝ) - plCurve L ((k : ℝ) - 1)
      let d_out : R3 := plCurve L ((k : ℝ) + 1) - plCurve L (k : ℝ)
      have hu_d : HasDerivAt (fun x : ℝ => (m : ℝ) * x / (2 * Real.pi) - (k : ℝ))
          ((m : ℝ) / (2 * Real.pi)) θ := by
        have h1 : HasDerivAt (fun x : ℝ => (m : ℝ) * x / (2 * Real.pi))
            ((m : ℝ) * 1 / (2 * Real.pi)) θ :=
          ((hasDerivAt_id θ).const_mul (m : ℝ)).div_const (2 * Real.pi)
        have h2 := h1.sub_const (k : ℝ)
        rwa [mul_one] at h2
      have hd_u2 : HasDerivAt (fun x : ℝ => ((m : ℝ) * x / (2 * Real.pi) - (k : ℝ)) / 2)
          (((m : ℝ) / (2 * Real.pi)) / 2) θ := hu_d.div_const 2
      have hd_abs2 : HasDerivAt
          (fun x : ℝ => smoothAbs e ((m : ℝ) * x / (2 * Real.pi) - (k : ℝ)) / 2)
          (((2 * τ - 1) * ((m : ℝ) / (2 * Real.pi))) / 2) θ :=
        (((hAbsDeriv he_pos u).comp θ hu_d :
          HasDerivAt (smoothAbs e ∘ fun x : ℝ => (m : ℝ) * x / (2 * Real.pi) - (k : ℝ))
            ((2 * τ - 1) * ((m : ℝ) / (2 * Real.pi))) θ)).div_const 2
      have hd_tot : HasDerivAt (localCorner k)
          (0 + (((m : ℝ) / (2 * Real.pi)) / 2) • (d_in + d_out) +
            (((2 * τ - 1) * ((m : ℝ) / (2 * Real.pi))) / 2) • (d_out - d_in)) θ :=
        ((hasDerivAt_const θ (plCurve L (k : ℝ))).add
          (hd_u2.smul_const (d_in + d_out))).add
          (hd_abs2.smul_const (d_out - d_in))
      have hvec_eq :
          (0 : R3) + (((m : ℝ) / (2 * Real.pi)) / 2) • (d_in + d_out) +
            (((2 * τ - 1) * ((m : ℝ) / (2 * Real.pi))) / 2) • (d_out - d_in) =
          ((m : ℝ) / (2 * Real.pi)) • ((1 - τ) • d_in + τ • d_out) := by
        ext i
        simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rwa [hvec_eq] at hd_tot

    have hLocalInj : ∀ k : ℤ, Function.Injective (localCorner k) := by
      intro k
      obtain ⟨b, hb_in, hb_out⟩ := hBisector k
      let fDeriv : ℝ → ℝ := fun θ =>
        let u : ℝ := (m : ℝ) * θ / (2 * Real.pi) - (k : ℝ)
        let τ : ℝ := symmStep ((u + e) / (2 * e))
        inner ℝ b (((m : ℝ) / (2 * Real.pi)) •
          ((1 - τ) • (plCurve L (k : ℝ) - plCurve L ((k : ℝ) - 1)) +
           τ • (plCurve L ((k : ℝ) + 1) - plCurve L (k : ℝ)))) +
        inner ℝ (0 : R3) (localCorner k θ)
      have hfDerivAt : ∀ θ : ℝ,
          HasDerivAt (fun θ : ℝ => inner ℝ b (localCorner k θ)) (fDeriv θ) θ :=
        fun θ => (hasDerivAt_const θ b).inner ℝ (hLocalDeriv k θ)
      have hfDerivPos : ∀ θ : ℝ, 0 < fDeriv θ := by
        intro θ
        dsimp only [fDeriv]
        let u : ℝ := (m : ℝ) * θ / (2 * Real.pi) - (k : ℝ)
        obtain ⟨hτ0, hτ1⟩ := hSymmIcc ((u + e) / (2 * e))
        rw [inner_zero_left, add_zero, inner_smul_right, inner_add_right,
            inner_smul_right, inner_smul_right]
        exact mul_pos (div_pos hm_real_pos h2pi_pos) (hConvPos hτ0 hτ1 hb_in hb_out)
      have hStrict : StrictMono (fun θ : ℝ => inner ℝ b (localCorner k θ)) :=
        strictMono_of_hasDerivAt_pos hfDerivAt hfDerivPos
      intro θ1 θ2 heq
      exact hStrict.injective (congrArg (inner ℝ b) heq)

    have hImm : ∀ θ : ℝ, deriv (smoothCornerRound L e) θ ≠ 0 := by
      intro θ
      let k : ℤ := Int.floor ((m : ℝ) * θ / (2 * Real.pi) + 1 / 2)
      have hfl1 : (k : ℝ) ≤ (m : ℝ) * θ / (2 * Real.pi) + 1 / 2 := Int.floor_le _
      have hfl2 : (m : ℝ) * θ / (2 * Real.pi) + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hcont_s : Continuous (fun x : ℝ => (m : ℝ) * x / (2 * Real.pi)) :=
        (continuous_const.mul continuous_id).div_const (2 * Real.pi)
      have hOpen : IsOpen {x : ℝ |
          (k : ℝ) - 1 + e < (m : ℝ) * x / (2 * Real.pi) ∧
          (m : ℝ) * x / (2 * Real.pi) < (k : ℝ) + 1 - e} :=
        (isOpen_lt continuous_const hcont_s).inter (isOpen_lt hcont_s continuous_const)
      have hev : smoothCornerRound L e =ᶠ[nhds θ] localCorner k :=
        Filter.eventuallyEq_of_mem (hOpen.mem_nhds ⟨by linarith, by linarith⟩)
          (fun x hx => hWideEq k x (le_of_lt hx.1) (le_of_lt hx.2))
      have hderiv := ((hLocalDeriv k θ).congr_of_eventuallyEq hev).deriv
      obtain ⟨b, hb_in, hb_out⟩ := hBisector k
      let u : ℝ := (m : ℝ) * θ / (2 * Real.pi) - (k : ℝ)
      obtain ⟨hτ0, hτ1⟩ := hSymmIcc ((u + e) / (2 * e))
      intro hzero
      have hpos : 0 < inner ℝ b (deriv (smoothCornerRound L e) θ) := by
        rw [hderiv, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
        exact mul_pos (div_pos hm_real_pos h2pi_pos) (hConvPos hτ0 hτ1 hb_in hb_out)
      rw [hzero, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos

    have hInjOn : Set.InjOn (smoothCornerRound L e) (Set.Ico 0 (2 * Real.pi)) := by
      set γ : ℝ → R3 := smoothCornerRound L e
      have hPerInt : ∀ (θ : ℝ) (q : ℤ), γ (θ + (q : ℝ) * (2 * Real.pi)) = γ θ := by
        intro θ q
        induction q using Int.induction_on with
        | zero => simp
        | succ i ih =>
            rw [show θ + ((i + 1 : ℤ) : ℝ) * (2 * Real.pi) =
              (θ + (i : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring]
            exact (hPerSlice _).trans ih
        | pred i ih =>
            have hstep : γ (θ + ((- (i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) =
                γ ((θ + ((- (i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi) :=
              (hPerSlice _).symm
            rw [hstep, show (θ + ((- (i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
              θ + ((- (i : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
            exact ih
      have hShiftUniq : ∀ {θ1 θ2 : ℝ} {q1 q2 : ℤ},
          θ1 ∈ Set.Ico 0 (2 * Real.pi) →
          θ2 ∈ Set.Ico 0 (2 * Real.pi) →
          θ1 + (q1 : ℝ) * (2 * Real.pi) = θ2 + (q2 : ℝ) * (2 * Real.pi) →
          θ1 = θ2 := by
        intro θ1 θ2 q1 q2 ⟨h1_0, h1_2pi⟩ ⟨h2_0, h2_2pi⟩ heq
        have hdiff : ((q1 - q2 : ℤ) : ℝ) * (2 * Real.pi) = θ2 - θ1 := by
          push_cast; linarith
        have hlt1 : ((q1 - q2 : ℤ) : ℝ) < (1 : ℤ) := by
          simp only [Int.cast_one]; nlinarith
        have hgt1 : ((-1 : ℤ) : ℝ) < ((q1 - q2 : ℤ) : ℝ) := by
          simp only [Int.cast_neg, Int.cast_one]; nlinarith
        have hq_lt : q1 - q2 < 1 := Int.cast_lt.mp hlt1
        have hq_gt : -1 < q1 - q2 := Int.cast_lt.mp hgt1
        have hq_eq : q1 = q2 := by omega
        subst hq_eq
        linarith
      let I_win : Fin m → Set ℝ := fun r =>
        {θ : ℝ | (r.val : ℝ) - 1 + e ≤ (m : ℝ) * θ / (2 * Real.pi) ∧
                 (m : ℝ) * θ / (2 * Real.pi) ≤ (r.val : ℝ) + 1 - e}
      have hWinInj : ∀ (r : Fin m) {θa θb : ℝ},
          θa ∈ I_win r → θb ∈ I_win r → γ θa = γ θb → θa = θb := by
        intro r θa θb hθa hθb heq
        have h1 : localCorner (r.val : ℤ) θa = γ θa :=
          (hWideEq (r.val : ℤ) θa (by simpa using hθa.1) (by simpa using hθa.2)).symm
        have h2 : localCorner (r.val : ℤ) θb = γ θb :=
          (hWideEq (r.val : ℤ) θb (by simpa using hθb.1) (by simpa using hθb.2)).symm
        exact hLocalInj (r.val : ℤ) (h1.trans (heq.trans h2.symm))
      have hClassify : ∀ {θ : ℝ}, θ ∈ Set.Ico 0 (2 * Real.pi) →
          (∃ (r : Fin m) (q : ℤ), γ θ ∈ cornerTri L e r ∧
            θ + (q : ℝ) * (2 * Real.pi) ∈ I_win r) ∨
          (∃ j : Fin m,
            (j.val : ℝ) + e ≤ (m : ℝ) * θ / (2 * Real.pi) ∧
            (m : ℝ) * θ / (2 * Real.pi) ≤ (j.val : ℝ) + 1 - e ∧
            γ θ = plCurve L ((m : ℝ) * θ / (2 * Real.pi)) ∧
            γ θ ∈ truncSeg L e j) := by
        intro θ ⟨hθ0, hθ2pi⟩
        let s : ℝ := (m : ℝ) * θ / (2 * Real.pi)
        have hs0 : 0 ≤ s := div_nonneg (mul_nonneg (le_of_lt hm_real_pos) hθ0) (le_of_lt h2pi_pos)
        have hsm : s < (m : ℝ) := by
          dsimp only [s]
          rw [div_lt_iff₀ h2pi_pos]
          nlinarith
        let k : ℤ := Int.floor (s + 1 / 2)
        rcases le_or_gt |s - (k : ℝ)| e with hC | hE
        · left
          have hnn : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (ne_of_gt hm_int_pos)
          have hlt : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k hm_int_pos
          let r : Fin m := ⟨(k % (m : ℤ)).toNat, by omega⟩
          let q : ℤ := -(k / (m : ℤ))
          have hdiv := Int.ediv_mul_add_emod k (m : ℤ)
          have hr_cast : (r.val : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg hnn
          have hk_shift : (k : ℝ) + (q : ℝ) * (m : ℝ) = (r.val : ℝ) := by
            have hmul : q * (m : ℤ) = -((m : ℤ) * (k / (m : ℤ))) := by
              dsimp only [q]; ring
            have hz : k + q * (m : ℤ) = (r.val : ℤ) := by linarith
            exact_mod_cast hz
          let θ_sh : ℝ := θ + (q : ℝ) * (2 * Real.pi)
          have hs_sh : (m : ℝ) * θ_sh / (2 * Real.pi) = (r.val : ℝ) + (s - (k : ℝ)) := by
            dsimp only [θ_sh, s]
            have h1 : (m : ℝ) * (θ + (q : ℝ) * (2 * Real.pi)) / (2 * Real.pi) =
                (m : ℝ) * θ / (2 * Real.pi) + (q : ℝ) * (m : ℝ) := by
              field_simp [h2pi_ne]
            rw [h1]
            linarith
          obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hC
          have hθ_win : θ_sh ∈ I_win r := by
            change (r.val : ℝ) - 1 + e ≤ (m : ℝ) * θ_sh / (2 * Real.pi) ∧
                   (m : ℝ) * θ_sh / (2 * Real.pi) ≤ (r.val : ℝ) + 1 - e
            rw [hs_sh]
            exact ⟨by linarith, by linarith⟩
          have hγ_eq : γ θ = localCorner (r.val : ℤ) θ_sh := by
            rw [← hPerInt θ q]
            exact hWideEq (r.val : ℤ) θ_sh (by simpa using hθ_win.1) (by simpa using hθ_win.2)
          have hmem_tri : γ θ ∈ cornerTri L e r := by
            rw [hγ_eq]
            dsimp only [localCorner]
            simp only [Int.cast_natCast]
            let u_sh : ℝ := (m : ℝ) * θ_sh / (2 * Real.pi) - (r.val : ℝ)
            have hu_sh_eq : u_sh = s - (k : ℝ) := by dsimp [u_sh]; linarith
            have hu_sh_abs : |u_sh| ≤ e := by rw [hu_sh_eq]; exact hC
            exact hMemTri r u_sh (smoothAbs e u_sh)
              (hAbsLower he_pos u_sh) (hAbsUpper he_pos u_sh hu_sh_abs)
          exact ⟨r, q, hmem_tri, hθ_win⟩
        · right
          let j_z : ℤ := Int.floor s
          have hj_nn : 0 ≤ j_z := Int.floor_nonneg.mpr hs0
          have hj_lt : j_z < (m : ℤ) := Int.floor_lt.mpr hsm
          let j : Fin m := ⟨j_z.toNat, by omega⟩
          have hj_cast : (j.val : ℝ) = (j_z : ℝ) := by
            have hz : (j.val : ℤ) = j_z := Int.toNat_of_nonneg hj_nn
            exact_mod_cast hz
          have hs_ge_j : (j.val : ℝ) ≤ s := by
            rw [hj_cast]; exact Int.floor_le s
          have hs_lt_j1 : s < (j.val : ℝ) + 1 := by
            rw [hj_cast]; exact Int.lt_floor_add_one s
          have hs_lo : (j.val : ℝ) + e ≤ s := by
            by_contra hlt_eps
            rw [not_le] at hlt_eps
            have hk_eq_j : k = (j.val : ℤ) := by
              dsimp only [k]
              rw [Int.floor_eq_iff, Int.cast_natCast]
              exact ⟨by linarith, by linarith⟩
            have habs_lt : |s - (k : ℝ)| < e := by
              rw [hk_eq_j, Int.cast_natCast, abs_of_nonneg (by linarith)]
              linarith
            linarith
          have hs_hi : s ≤ (j.val : ℝ) + 1 - e := by
            by_contra hgt_eps
            rw [not_le] at hgt_eps
            have hk_eq_j1 : k = (j.val : ℤ) + 1 := by
              dsimp only [k]
              rw [Int.floor_eq_iff]
              exact ⟨by push_cast; linarith, by push_cast; linarith⟩
            have habs_lt : |s - (k : ℝ)| < e := by
              rw [hk_eq_j1]
              push_cast
              rw [abs_of_neg (by linarith)]
              linarith
            linarith
          have hγ_edge : γ θ = plCurve L s := hEdgeEq j θ hs_lo hs_hi
          exact ⟨j, hs_lo, hs_hi, hγ_edge, hγ_edge.symm ▸ hMemSeg j s hs_lo hs_hi⟩
      have hIncidentShift : ∀ (r j : Fin m) {θ : ℝ},
          (j.val : ℝ) + e ≤ (m : ℝ) * θ / (2 * Real.pi) →
          (m : ℝ) * θ / (2 * Real.pi) ≤ (j.val : ℝ) + 1 - e →
          (j.val = r.val ∨ (j.val + 1) % m = r.val) →
          ∃ q : ℤ, θ + (q : ℝ) * (2 * Real.pi) ∈ I_win r := by
        intro r j θ hlo hhi hinc
        rcases hinc with hjr | hj1r
        · refine ⟨0, ?_⟩
          change (r.val : ℝ) - 1 + e ≤ (m : ℝ) * (θ + ((0 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ∧
                 (m : ℝ) * (θ + ((0 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ≤ (r.val : ℝ) + 1 - e
          simp only [Int.cast_zero, zero_mul, add_zero, ← hjr]
          exact ⟨by linarith, by linarith⟩
        · rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hj1_lt | hj1_eq
          · refine ⟨0, ?_⟩
            have hr_eq : r.val = j.val + 1 := by
              rw [← hj1r, Nat.mod_eq_of_lt hj1_lt]
            change (r.val : ℝ) - 1 + e ≤ (m : ℝ) * (θ + ((0 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ∧
                   (m : ℝ) * (θ + ((0 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ≤ (r.val : ℝ) + 1 - e
            simp only [Int.cast_zero, zero_mul, add_zero, hr_eq, Nat.cast_add, Nat.cast_one]
            exact ⟨by linarith, by linarith⟩
          · refine ⟨-1, ?_⟩
            have hj1_eq' : j.val + 1 = m := hj1_eq
            have hr_zero : r.val = 0 := by
              rw [← hj1r, hj1_eq', Nat.mod_self]
            have hj_eq : (j.val : ℝ) = (m : ℝ) - 1 := by
              have hcast : ((j.val + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hj1_eq'
              push_cast at hcast
              linarith
            have hs_m1 : (m : ℝ) * (θ + ((-1 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) =
                (m : ℝ) * θ / (2 * Real.pi) - (m : ℝ) := by
              push_cast
              field_simp [h2pi_ne]
              ring
            change (r.val : ℝ) - 1 + e ≤ (m : ℝ) * (θ + ((-1 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ∧
                   (m : ℝ) * (θ + ((-1 : ℤ) : ℝ) * (2 * Real.pi)) / (2 * Real.pi) ≤ (r.val : ℝ) + 1 - e
            rw [hs_m1, hr_zero, Nat.cast_zero]
            exact ⟨by linarith, by linarith⟩
      have hCE : ∀ {θc θe : ℝ} (r : Fin m) (qc : ℤ) (j : Fin m),
          θc ∈ Set.Ico 0 (2 * Real.pi) →
          θe ∈ Set.Ico 0 (2 * Real.pi) →
          γ θc ∈ cornerTri L e r →
          θc + (qc : ℝ) * (2 * Real.pi) ∈ I_win r →
          (j.val : ℝ) + e ≤ (m : ℝ) * θe / (2 * Real.pi) →
          (m : ℝ) * θe / (2 * Real.pi) ≤ (j.val : ℝ) + 1 - e →
          γ θe ∈ truncSeg L e j →
          γ θc = γ θe →
          θc = θe := by
        intro θc θe r qc j hθc hθe htri hθc_win hθe_lo hθe_hi hseg heq
        by_cases hnoninc : j.val ≠ r.val ∧ (j.val + 1) % m ≠ r.val
        · exfalso
          exact Set.disjoint_left.mp (hDisjSeg r j hnoninc.1 hnoninc.2) htri (heq ▸ hseg)
        · have hinc : j.val = r.val ∨ (j.val + 1) % m = r.val := by
            rcases eq_or_ne j.val r.val with h1 | h1
            · exact Or.inl h1
            · rcases eq_or_ne ((j.val + 1) % m) r.val with h2 | h2
              · exact Or.inr h2
              · exact False.elim (hnoninc ⟨h1, h2⟩)
          obtain ⟨qe, hθe_win⟩ := hIncidentShift r j hθe_lo hθe_hi hinc
          have hγ_sh : γ (θc + (qc : ℝ) * (2 * Real.pi)) = γ (θe + (qe : ℝ) * (2 * Real.pi)) := by
            rw [hPerInt θc qc, hPerInt θe qe, heq]
          exact hShiftUniq hθc hθe (hWinInj r hθc_win hθe_win hγ_sh)
      intro θ1 hθ1 θ2 hθ2 heq
      rcases hClassify hθ1 with ⟨r1, q1, htri1, hwin1⟩ | ⟨j1, hlo1, hhi1, hpl1, hseg1⟩ <;>
        rcases hClassify hθ2 with ⟨r2, q2, htri2, hwin2⟩ | ⟨j2, hlo2, hhi2, hpl2, hseg2⟩
      · rcases eq_or_ne r1 r2 with rfl | hne
        · have hγ_sh : γ (θ1 + (q1 : ℝ) * (2 * Real.pi)) = γ (θ2 + (q2 : ℝ) * (2 * Real.pi)) := by
            rw [hPerInt θ1 q1, hPerInt θ2 q2, heq]
          exact hShiftUniq hθ1 hθ2 (hWinInj r1 hwin1 hwin2 hγ_sh)
        · exfalso
          exact Set.disjoint_left.mp (hDisjTri r1 r2 hne) htri1 (heq ▸ htri2)
      · exact hCE r1 q1 j2 hθ1 hθ2 htri1 hwin1 hlo2 hhi2 hseg2 heq
      · exact (hCE r2 q2 j1 hθ2 hθ1 htri2 hwin2 hlo1 hhi1 hseg1 heq.symm).symm
      · have hs1_mem : (m : ℝ) * θ1 / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) (m : ℝ) := by
          refine ⟨div_nonneg (mul_nonneg (le_of_lt hm_real_pos) hθ1.1) (le_of_lt h2pi_pos), ?_⟩
          rw [div_lt_iff₀ h2pi_pos]
          nlinarith [hθ1.2]
        have hs2_mem : (m : ℝ) * θ2 / (2 * Real.pi) ∈ Set.Ico (0 : ℝ) (m : ℝ) := by
          refine ⟨div_nonneg (mul_nonneg (le_of_lt hm_real_pos) hθ2.1) (le_of_lt h2pi_pos), ?_⟩
          rw [div_lt_iff₀ h2pi_pos]
          nlinarith [hθ2.2]
        have hpl_eq : plCurve L ((m : ℝ) * θ1 / (2 * Real.pi)) =
            plCurve L ((m : ℝ) * θ2 / (2 * Real.pi)) :=
          hpl1.symm.trans (heq.trans hpl2)
        have hs_eq := hSimpInj _ hs1_mem _ hs2_mem hpl_eq
        have hmul_eq : (m : ℝ) * θ1 = (m : ℝ) * θ2 := by
          have hmul := congrArg (fun x => x * (2 * Real.pi)) hs_eq
          rwa [div_mul_cancel₀ _ h2pi_ne, div_mul_cancel₀ _ h2pi_ne] at hmul
        exact mul_left_cancel₀ hm_real_ne hmul_eq

    exact ⟨hInjOn, hImm⟩

  refine ⟨hJointSmooth, ?_, ?_, ?_⟩
  · intro t _ θ
    exact hPerGlobal t θ
  · intro t ht
    exact (hSlice (V t) (ε t) (hSimple t ht) (hValid t ht)).1
  · intro t ht θ
    exact (hSlice (V t) (ε t) (hSimple t ht) (hValid t ht)).2 θ

