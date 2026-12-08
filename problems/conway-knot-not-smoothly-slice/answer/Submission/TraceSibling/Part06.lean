import ChallengeDeps
import Mathlib
import Submission.Defs.TraceSibling.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rbg_align_local_tube_transition : RBGGaussHomotopyInv →
    ∀ (K : Knot) (m : ℤ) (τ_cur τ_new : ℝ × (ℝ × ℝ) → R3),
      IsFramedTube K m τ_cur →
      IsFramedTube K m τ_new →
      ∃ (δ₁ : ℝ) (Φ_tr : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ)) (α : ℝ → ℝ) (k : ℤ),
        δ₁ ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧
        ContDiff ℝ (⊤ : ℕ∞) Φ_tr ∧
        (∀ θ : ℝ, Φ_tr (θ, (0, 0)) = (θ, (0, 0))) ∧
        (∀ θ : ℝ, ∀ v : ℝ × ℝ,
          Φ_tr (θ + 2 * Real.pi, v) = ((Φ_tr (θ, v)).1 + 2 * Real.pi, (Φ_tr (θ, v)).2)) ∧
        (∀ θ : ℝ, ∀ v ∈ openDisk2 δ₁,
          (Φ_tr (θ, v)).2 ∈ openDisk2 (1 / 2) ∧ τ_cur (Φ_tr (θ, v)) = τ_new (θ, v)) ∧
        ContDiff ℝ (⊤ : ℕ∞) α ∧
        (∀ θ : ℝ, α (θ + 2 * Real.pi) = α θ + (k : ℝ) * (2 * Real.pi)) ∧
        (∀ θ : ℝ,
          let L_w := fun w : ℝ × ℝ => fderiv ℝ (Prod.snd ∘ Φ_tr) (θ, (0, 0)) (0, w)
          0 < (L_w (1, 0)).1 * (L_w (0, 1)).2 - (L_w (1, 0)).2 * (L_w (0, 1)).1 ∧
          ∃ a : ℝ, 0 < a ∧ L_w (1, 0) = (a * Real.cos (α θ), a * Real.sin (α θ))) ∧
        gaussLinking K.curve
          (fun θ => τ_cur (θ, ((1 / 2) * Real.cos ((k : ℝ) * θ), (1 / 2) * Real.sin ((k : ℝ) * θ)))) =
          (m : ℝ) :=
by
  intro hGauss K m τ_cur τ_new hT_cur hT_new
  rcases hT_cur with ⟨hτ_cur_smooth, hτ_cur_per, hτ_cur_core, hτ_cur_inj, hτ_cur_det, hτ_cur_lk⟩
  rcases hT_new with ⟨hτ_new_smooth, hτ_new_per, hτ_new_core, hτ_new_inj, hτ_new_det, hτ_new_lk⟩

  
  have nat_per : ∀ {β : Type} (f : ℝ → β),
      (∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ) →
      ∀ (n : ℕ) (θ : ℝ), f (θ + (n : ℝ) * (2 * Real.pi)) = f θ := by
    intro β f hf n
    induction n with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      have heq : θ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [heq, hf, ih]

  have int_per : ∀ {β : Type} (f : ℝ → β),
      (∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ) →
      ∀ (n : ℤ) (θ : ℝ), f (θ + (n : ℝ) * (2 * Real.pi)) = f θ := by
    intro β f hf n θ
    cases n with
    | ofNat k => simpa using nat_per f hf k θ
    | negSucc k =>
      have heq : (θ + (Int.negSucc k : ℝ) * (2 * Real.pi)) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          θ := by
        simp only [Int.cast_negSucc]
        push_cast
        ring
      have h1 := nat_per f hf (k + 1) (θ + (Int.negSucc k : ℝ) * (2 * Real.pi))
      rw [heq] at h1
      exact h1.symm

  have mod_two_pi : ∀ θ : ℝ,
      θ - (Int.floor (θ / (2 * Real.pi)) : ℝ) * (2 * Real.pi) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    intro θ
    set n : ℤ := Int.floor (θ / (2 * Real.pi))
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
    have hle : (n : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le (θ / (2 * Real.pi))
    have hlt : θ / (2 * Real.pi) < (n : ℝ) + 1 := Int.lt_floor_add_one (θ / (2 * Real.pi))
    rw [le_div_iff₀ h2pi] at hle
    rw [div_lt_iff₀ h2pi] at hlt
    exact ⟨by linarith, by linarith⟩

  have isOpen_openDisk2 : ∀ R : ℝ, IsOpen (openDisk2 R) := by
    intro R
    exact isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

  have zero_mem_openDisk2 : ∀ {R : ℝ}, 0 < R → ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 R := by
    intro R hR
    show (0 : ℝ) ^ 2 + 0 ^ 2 < R ^ 2
    nlinarith

  
  have short_angle_inj : ∀ p₁ p₂ : ℝ × (ℝ × ℝ),
      p₁.2 ∈ openDisk2 1 → p₂.2 ∈ openDisk2 1 →
      |p₁.1 - p₂.1| < 2 * Real.pi →
      τ_cur p₁ = τ_cur p₂ → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ hdiff heq
    set n₁ : ℤ := Int.floor (p₁.1 / (2 * Real.pi))
    set n₂ : ℤ := Int.floor (p₂.1 / (2 * Real.pi))
    set α₁ : ℝ := p₁.1 - (n₁ : ℝ) * (2 * Real.pi)
    set α₂ : ℝ := p₂.1 - (n₂ : ℝ) * (2 * Real.pi)
    have hα₁ : α₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := mod_two_pi p₁.1
    have hα₂ : α₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := mod_two_pi p₂.1
    have hτ₁ : τ_cur (α₁, p₁.2) = τ_cur p₁ := by
      have h := int_per (fun θ => τ_cur (θ, p₁.2)) (fun θ => hτ_cur_per θ p₁.2) n₁ α₁
      have hsum : α₁ + (n₁ : ℝ) * (2 * Real.pi) = p₁.1 := by ring
      rw [hsum] at h
      exact h.symm
    have hτ₂ : τ_cur (α₂, p₂.2) = τ_cur p₂ := by
      have h := int_per (fun θ => τ_cur (θ, p₂.2)) (fun θ => hτ_cur_per θ p₂.2) n₂ α₂
      have hsum : α₂ + (n₂ : ℝ) * (2 * Real.pi) = p₂.1 := by ring
      rw [hsum] at h
      exact h.symm
    have hτ_eq : τ_cur (α₁, p₁.2) = τ_cur (α₂, p₂.2) := by rw [hτ₁, hτ₂, heq]
    have hinj_eq : (α₁, p₁.2) = (α₂, p₂.2) :=
      @hτ_cur_inj (α₁, p₁.2) ⟨hα₁, hp₁⟩ (α₂, p₂.2) ⟨hα₂, hp₂⟩ hτ_eq
    have hw_eq : p₁.2 = p₂.2 := (Prod.mk.inj hinj_eq).2
    have hα_eq : α₁ = α₂ := (Prod.mk.inj hinj_eq).1
    have hsub : p₁.1 - p₂.1 = ((n₁ - n₂ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linarith [show α₁ = p₁.1 - (n₁ : ℝ) * (2 * Real.pi) from rfl,
                show α₂ = p₂.1 - (n₂ : ℝ) * (2 * Real.pi) from rfl]
    rw [hsub, abs_lt] at hdiff
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h_lo : ((-1 : ℤ) : ℝ) < ((n₁ - n₂ : ℤ) : ℝ) := by
      push_cast
      nlinarith [hdiff.1]
    have h_hi : ((n₁ - n₂ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      nlinarith [hdiff.2]
    have h_int_lo : (-1 : ℤ) < n₁ - n₂ := Int.cast_lt.mp h_lo
    have h_int_hi : n₁ - n₂ < 1 := Int.cast_lt.mp h_hi
    have hn_eq : n₁ = n₂ := by omega
    have hp1_eq : p₁.1 = p₂.1 := by
      rw [hn_eq] at hsub
      simp at hsub
      linarith
    exact Prod.ext hp1_eq hw_eq

  
  
  
  have h_s1 : ∃ (δ₁ : ℝ) (Φ_tr : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ)),
      δ₁ ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧
      ContDiff ℝ (⊤ : ℕ∞) Φ_tr ∧
      (∀ θ : ℝ, Φ_tr (θ, (0, 0)) = (θ, (0, 0))) ∧
      (∀ θ : ℝ, ∀ v : ℝ × ℝ,
        Φ_tr (θ + 2 * Real.pi, v) = ((Φ_tr (θ, v)).1 + 2 * Real.pi, (Φ_tr (θ, v)).2)) ∧
      (∀ θ : ℝ, ∀ v ∈ openDisk2 δ₁,
        (Φ_tr (θ, v)).2 ∈ openDisk2 (1 / 2) ∧ τ_cur (Φ_tr (θ, v)) = τ_new (θ, v)) ∧
      (∀ θ : ℝ,
        let L_w := fun w : ℝ × ℝ => fderiv ℝ (Prod.snd ∘ Φ_tr) (θ, (0, 0)) (0, w)
        0 < (L_w (1, 0)).1 * (L_w (0, 1)).2 - (L_w (1, 0)).2 * (L_w (0, 1)).1) := by
    let IsLocalLift : ℝ → ℝ × ℝ → ℝ × (ℝ × ℝ) → Prop :=
      fun θ v p => |p.1 - θ| < Real.pi ∧ p.2 ∈ openDisk2 (1 / 2) ∧ τ_cur p = τ_new (θ, v)

    have lift_unique : ∀ θ v p₁ p₂,
        IsLocalLift θ v p₁ → IsLocalLift θ v p₂ → p₁ = p₂ := by
      rintro θ v p₁ p₂ ⟨ha₁, hw₁, ht₁⟩ ⟨ha₂, hw₂, ht₂⟩
      have hw₁' : p₁.2 ∈ openDisk2 1 := by
        have h : p₁.2.1 ^ 2 + p₁.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw₁
        show p₁.2.1 ^ 2 + p₁.2.2 ^ 2 < 1 ^ 2; nlinarith
      have hw₂' : p₂.2 ∈ openDisk2 1 := by
        have h : p₂.2.1 ^ 2 + p₂.2.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hw₂
        show p₂.2.1 ^ 2 + p₂.2.2 ^ 2 < 1 ^ 2; nlinarith
      have hdiff : |p₁.1 - p₂.1| < 2 * Real.pi := by
        rw [abs_lt] at ha₁ ha₂ ⊢
        exact ⟨by linarith, by linarith⟩
      exact short_angle_inj p₁ p₂ hw₁' hw₂' hdiff (ht₁.trans ht₂.symm)

    
    let E₀ : ℝ × (ℝ × ℝ) := (1, (0, 0))
    let E₁ : ℝ × (ℝ × ℝ) := (0, (1, 0))
    let E₂ : ℝ × (ℝ × ℝ) := (0, (0, 1))
    have hp_decomp : ∀ p : ℝ × (ℝ × ℝ), p = p.1 • E₀ + p.2.1 • E₁ + p.2.2 • E₂ := by
      intro p; ext <;> simp [E₀, E₁, E₂]

    have exists_cle : ∀ (θ : ℝ) (w : ℝ × ℝ), w ∈ openDisk2 1 →
        ∃ e : (ℝ × (ℝ × ℝ)) ≃L[ℝ] R3,
          (e : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) = fderiv ℝ τ_cur (θ, w) ∧
          HasFDerivAt τ_cur (e : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) (θ, w) := by
      intro θ w hw
      let L := fderiv ℝ τ_cur (θ, w)
      let u₀ := L E₀
      let u₁ := L E₁
      let u₂ := L E₂
      let D := det3Vec u₀ u₁ u₂
      have hD_pos : 0 < D := hτ_cur_det θ w hw
      have hD_ne : D ≠ 0 := hD_pos.ne'
      let M_lin : R3 →ₗ[ℝ] (ℝ × (ℝ × ℝ)) := {
        toFun := fun z =>
          (det3Vec z u₁ u₂ / D, (det3Vec u₀ z u₂ / D, det3Vec u₀ u₁ z / D))
        map_add' := fun x y => by
          ext <;> simp only [Prod.fst_add, Prod.snd_add, det3Vec, PiLp.add_apply] <;> ring
        map_smul' := fun c x => by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul,
            det3Vec, PiLp.smul_apply] <;> ring
      }
      have hc0 : Continuous (fun z : R3 => z 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
      have hc1 : Continuous (fun z : R3 => z 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
      have hc2 : Continuous (fun z : R3 => z 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
      have hM_cont : Continuous M_lin := by
        change Continuous (fun z : R3 =>
          (det3Vec z u₁ u₂ / D, (det3Vec u₀ z u₂ / D, det3Vec u₀ u₁ z / D)))
        unfold det3Vec
        fun_prop
      let M_clm : R3 →L[ℝ] (ℝ × (ℝ × ℝ)) := { M_lin with cont := hM_cont }
      have hLp : ∀ p : ℝ × (ℝ × ℝ), L p = p.1 • u₀ + p.2.1 • u₁ + p.2.2 • u₂ := by
        intro p
        conv_lhs => rw [hp_decomp p]
        simp only [map_add, map_smul, u₀, u₁, u₂]
      have hML : ∀ p : ℝ × (ℝ × ℝ), M_clm (L p) = p := by
        intro p
        change (det3Vec (L p) u₁ u₂ / D,
          (det3Vec u₀ (L p) u₂ / D, det3Vec u₀ u₁ (L p) / D)) = p
        rw [hLp p]
        ext <;> {
          dsimp only
          rw [div_eq_iff hD_ne]
          simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, D]
          ring
        }
      have hLM : ∀ z : R3, L (M_clm z) = z := by
        intro z
        have hMz : M_clm z =
            (det3Vec z u₁ u₂ / D, (det3Vec u₀ z u₂ / D, det3Vec u₀ u₁ z / D)) := rfl
        rw [hLp (M_clm z), hMz]
        ext i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
        rcases hi with rfl | rfl | rfl <;> {
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
              ← add_div, ← add_div, div_eq_iff hD_ne]
          dsimp only [det3Vec, D]
          ring
        }
      let e := ContinuousLinearEquiv.equivOfInverse L M_clm hML hLM
      have he_coe : (e : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) = L := rfl
      have hdiff : DifferentiableAt ℝ τ_cur (θ, w) :=
        (hτ_cur_smooth.differentiable (by simp)).differentiableAt
      exact ⟨e, he_coe, he_coe ▸ hdiff.hasFDerivAt⟩

    
    have local_chart : ∀ θ₀ : ℝ,
        ∃ (η δ_t : ℝ) (g : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ)),
          0 < η ∧ 0 < δ_t ∧
          ∀ θ ∈ Set.Ioo (θ₀ - η) (θ₀ + η), ∀ v ∈ openDisk2 δ_t,
            IsLocalLift θ v (g (θ, v)) ∧ ContDiffAt ℝ (⊤ : ℕ∞) g (θ, v) := by
      intro θ₀
      obtain ⟨e₀, _, hfderiv₀⟩ := exists_cle θ₀ (0, 0) (zero_mem_openDisk2 one_pos)
      have hcd₀ : ContDiffAt ℝ (⊤ : ℕ∞) τ_cur (θ₀, (0, 0)) := hτ_cur_smooth.contDiffAt
      let φ := ContDiffAt.toOpenPartialHomeomorph τ_cur hcd₀ hfderiv₀ (by simp)
      have hφ_coe : (φ : ℝ × (ℝ × ℝ) → R3) = τ_cur :=
        ContDiffAt.toOpenPartialHomeomorph_coe hcd₀ hfderiv₀ (by simp)
      have hφ_mem : (θ₀, (0, 0)) ∈ φ.source :=
        ContDiffAt.mem_toOpenPartialHomeomorph_source hcd₀ hfderiv₀ (by simp)
      obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp φ.open_source (θ₀, (0, 0)) hφ_mem
      let r := min (ε / 2) (min (Real.pi / 4) (1 / 2))
      have hr_pos : 0 < r := by
        refine lt_min (by linarith) (lt_min ?_ (by norm_num))
        linarith [Real.pi_pos]
      have hr_lt_eps : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hr_le_pi4 : r ≤ Real.pi / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr_le_half : r ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      let U : Set (ℝ × (ℝ × ℝ)) := Set.Ioo (θ₀ - r) (θ₀ + r) ×ˢ openDisk2 r
      have hU_open : IsOpen U := isOpen_Ioo.prod (isOpen_openDisk2 r)
      have hθ₀_in_U : (θ₀, ((0 : ℝ), (0 : ℝ))) ∈ U :=
        ⟨⟨by linarith, by linarith⟩, zero_mem_openDisk2 hr_pos⟩
      have hU_sub_src : U ⊆ φ.source := by
        rintro ⟨θ, w⟩ ⟨⟨hθ₁, hθ₂⟩, hw⟩
        apply hball_sub
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
        simp only [Real.dist_eq, sub_zero]
        have hw' : w.1 ^ 2 + w.2 ^ 2 < r ^ 2 := hw
        have hw1_abs : |w.1| < r := by
          rw [abs_lt]; constructor <;> nlinarith [sq_nonneg w.2]
        have hw2_abs : |w.2| < r := by
          rw [abs_lt]; constructor <;> nlinarith [sq_nonneg w.1]
        have hθ_abs : |θ - θ₀| < r := by
          rw [abs_lt]; exact ⟨by linarith, by linarith⟩
        exact max_lt (lt_trans hθ_abs hr_lt_eps)
          (max_lt (lt_trans hw1_abs hr_lt_eps) (lt_trans hw2_abs hr_lt_eps))
      let W : Set R3 := φ.target ∩ φ.symm ⁻¹' U
      have hW_open : IsOpen W := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hU_open
      have h_center_eq : τ_new (θ₀, (0, 0)) = φ (θ₀, (0, 0)) := by
        rw [hφ_coe, hτ_new_core, hτ_cur_core]
      have h_center_W : τ_new (θ₀, (0, 0)) ∈ W := by
        rw [h_center_eq]
        exact ⟨φ.map_source (hU_sub_src hθ₀_in_U), by
          change φ.symm (φ (θ₀, (0, 0))) ∈ U
          rw [φ.left_inv (hU_sub_src hθ₀_in_U)]
          exact hθ₀_in_U⟩
      have hpre_open : IsOpen (τ_new ⁻¹' W) := hW_open.preimage hτ_new_smooth.continuous
      obtain ⟨ε', hε'_pos, hball'_sub⟩ :=
        Metric.isOpen_iff.mp hpre_open (θ₀, (0, 0)) h_center_W
      let η := min (ε' / 2) (Real.pi / 4)
      let δ_t := min (ε' / 2) (1 / 4)
      have hη_pos : 0 < η := lt_min (by linarith) (by linarith [Real.pi_pos])
      have hδ_t_pos : 0 < δ_t := lt_min (by linarith) (by norm_num)
      refine ⟨η, δ_t, fun p => φ.symm (τ_new p), hη_pos, hδ_t_pos, ?_⟩
      intro θ ⟨hθ₁, hθ₂⟩ v hv
      have hη_lt : η < ε' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hδ_lt : δ_t < ε' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hη_le_pi4 : η ≤ Real.pi / 4 := min_le_right _ _
      have hv_in_ball : (θ, v) ∈ Metric.ball (θ₀, ((0 : ℝ), (0 : ℝ))) ε' := by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
        simp only [Real.dist_eq, sub_zero]
        have hv' : v.1 ^ 2 + v.2 ^ 2 < δ_t ^ 2 := hv
        have hv1 : |v.1| < δ_t := by rw [abs_lt]; constructor <;> nlinarith [sq_nonneg v.2]
        have hv2 : |v.2| < δ_t := by rw [abs_lt]; constructor <;> nlinarith [sq_nonneg v.1]
        have hθ_abs : |θ - θ₀| < η := by rw [abs_lt]; exact ⟨by linarith, by linarith⟩
        exact max_lt (lt_trans hθ_abs hη_lt)
          (max_lt (lt_trans hv1 hδ_lt) (lt_trans hv2 hδ_lt))
      have h_in_W : τ_new (θ, v) ∈ W := hball'_sub hv_in_ball
      rcases h_in_W with ⟨h_in_tgt, h_in_U⟩
      rcases h_in_U with ⟨⟨hg1_lo, hg1_hi⟩, hg2_disk⟩
      have hg2_half : (φ.symm (τ_new (θ, v))).2 ∈ openDisk2 (1 / 2) := by
        have h : (φ.symm (τ_new (θ, v))).2.1 ^ 2 + (φ.symm (τ_new (θ, v))).2.2 ^ 2 < r ^ 2 :=
          hg2_disk
        show (φ.symm (τ_new (θ, v))).2.1 ^ 2 + (φ.symm (τ_new (θ, v))).2.2 ^ 2 < (1 / 2 : ℝ) ^ 2
        have hr_sq : r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hr_pos, hr_le_half]
        linarith
      have hg2_one : (φ.symm (τ_new (θ, v))).2 ∈ openDisk2 1 := by
        have h : (φ.symm (τ_new (θ, v))).2.1 ^ 2 + (φ.symm (τ_new (θ, v))).2.2 ^ 2 <
            (1 / 2 : ℝ) ^ 2 := hg2_half
        show (φ.symm (τ_new (θ, v))).2.1 ^ 2 + (φ.symm (τ_new (θ, v))).2.2 ^ 2 < 1 ^ 2
        nlinarith
      have hg_ang : |(φ.symm (τ_new (θ, v))).1 - θ| < Real.pi := by
        rw [abs_lt]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hg_tau : τ_cur (φ.symm (τ_new (θ, v))) = τ_new (θ, v) := by
        rw [← hφ_coe]
        exact φ.right_inv h_in_tgt
      refine ⟨⟨hg_ang, hg2_half, hg_tau⟩, ?_⟩
      obtain ⟨e_pt, _, hfderiv_pt⟩ :=
        exists_cle (φ.symm (τ_new (θ, v))).1 (φ.symm (τ_new (θ, v))).2 hg2_one
      have hfderiv_φ : HasFDerivAt φ (e_pt : (ℝ × (ℝ × ℝ)) →L[ℝ] R3) (φ.symm (τ_new (θ, v))) := by
        rw [hφ_coe]
        simpa using hfderiv_pt
      have hcd_φ : ContDiffAt ℝ (⊤ : ℕ∞) φ (φ.symm (τ_new (θ, v))) := by
        rw [hφ_coe]
        exact hτ_cur_smooth.contDiffAt
      exact (φ.contDiffAt_symm h_in_tgt hfderiv_φ hcd_φ).comp (θ, v) hτ_new_smooth.contDiffAt

    choose η δ_t g_loc hη_pos hδ_t_pos h_loc_spec using local_chart

    
    obtain ⟨F, _, hF_cov⟩ := isCompact_Icc.elim_nhds_subcover
      (fun x => Set.Ioo (x - η x) (x + η x))
      (fun x _ => Ioo_mem_nhds (by linarith [hη_pos x]) (by linarith [hη_pos x]))
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      Set.left_mem_Icc.mpr (by positivity [Real.pi_pos])
    have h0_cov := hF_cov h0_mem
    rw [Set.mem_iUnion₂] at h0_cov
    obtain ⟨i₀, hi₀_F, _⟩ := h0_cov
    have hF_ne : F.Nonempty := ⟨i₀, hi₀_F⟩

    let δ_min : ℝ := min (1 / 9) (F.inf' hF_ne δ_t)
    have hδ_min_pos : 0 < δ_min := by
      refine lt_min (by norm_num) ?_
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hδ_t_pos i
    let δ₁ : ℝ := δ_min / 2
    have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith
    have hδ₁_lt : δ₁ < 1 / 8 := by
      have hle : δ_min ≤ 1 / 9 := min_le_left _ _
      dsimp [δ₁]
      linarith
    have h2δ₁_le : ∀ i ∈ F, 2 * δ₁ ≤ δ_t i := by
      intro i hi
      calc 2 * δ₁ = δ_min := by dsimp [δ₁]; ring
        _ ≤ F.inf' hF_ne δ_t := min_le_right _ _
        _ ≤ δ_t i := Finset.inf'_le δ_t hi

    
    letI := Classical.propDecidable
    let Φ_tilde : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
      if h : ∃ q, IsLocalLift p.1 p.2 q then Classical.choose h else (p.1, (0, 0))

    have hΦ_tilde_nbhd : ∀ (θs : ℝ) (vs : ℝ × ℝ), vs ∈ openDisk2 (2 * δ₁) →
        IsLocalLift θs vs (Φ_tilde (θs, vs)) ∧
        ContDiffAt ℝ (⊤ : ℕ∞) Φ_tilde (θs, vs) := by
      intro θs vs hvs
      set ms : ℤ := Int.floor (θs / (2 * Real.pi))
      set θ_bar : ℝ := θs - (ms : ℝ) * (2 * Real.pi)
      have hθ_bar_Ico : θ_bar ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := mod_two_pi θs
      have hθ_bar_Icc : θ_bar ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨hθ_bar_Ico.1, le_of_lt hθ_bar_Ico.2⟩
      have h_cov := hF_cov hθ_bar_Icc
      rw [Set.mem_iUnion₂] at h_cov
      obtain ⟨i, hi_F, hi_Ioo⟩ := h_cov
      let shift : ℝ := (ms : ℝ) * (2 * Real.pi)
      let Ns : Set (ℝ × (ℝ × ℝ)) :=
        Set.Ioo (i + shift - η i) (i + shift + η i) ×ˢ openDisk2 (2 * δ₁)
      have hN_open : IsOpen Ns := isOpen_Ioo.prod (isOpen_openDisk2 (2 * δ₁))
      have hpt_in_N : (θs, vs) ∈ Ns := by
        refine ⟨⟨?_, ?_⟩, hvs⟩
        · linarith [hi_Ioo.1, show θ_bar = θs - shift from rfl]
        · linarith [hi_Ioo.2, show θ_bar = θs - shift from rfl]
      let p_loc : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p =>
        let q := g_loc i (p.1 - shift, p.2)
        (q.1 + shift, q.2)
      have hp_loc_spec : ∀ p ∈ Ns,
          IsLocalLift p.1 p.2 (p_loc p) ∧ ContDiffAt ℝ (⊤ : ℕ∞) p_loc p := by
        rintro ⟨θ, v⟩ ⟨⟨hθ₁, hθ₂⟩, hv⟩
        have hθ_sh : θ - shift ∈ Set.Ioo (i - η i) (i + η i) := ⟨by linarith, by linarith⟩
        have hv_i : v ∈ openDisk2 (δ_t i) := by
          have hv' : v.1 ^ 2 + v.2 ^ 2 < (2 * δ₁) ^ 2 := hv
          have hle := h2δ₁_le i hi_F
          show v.1 ^ 2 + v.2 ^ 2 < (δ_t i) ^ 2
          nlinarith [hδ₁_pos]
        obtain ⟨⟨hq_ang, hq_disk, hq_tau⟩, hq_cd⟩ := h_loc_spec i (θ - shift) hθ_sh v hv_i
        have hp_lift : IsLocalLift θ v (p_loc (θ, v)) := by
          refine ⟨?_, hq_disk, ?_⟩
          · have heq : (p_loc (θ, v)).1 - θ = (g_loc i (θ - shift, v)).1 - (θ - shift) := by
              dsimp [p_loc]; ring
            rw [heq]; exact hq_ang
          · dsimp [p_loc]
            have h1 := int_per (fun t => τ_cur (t, (g_loc i (θ - shift, v)).2))
              (fun t => hτ_cur_per t _) ms (g_loc i (θ - shift, v)).1
            have h2 := int_per (fun t => τ_new (t, v)) (fun t => hτ_new_per t v) ms (θ - shift)
            have hs2 : (θ - shift) + shift = θ := by ring
            rw [h1, hq_tau, ← h2, hs2]
        have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) p_loc (θ, v) := by
          have h_in_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => (p.1 - shift, p.2)) :=
            (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
          have h_out_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (ℝ × ℝ) => (q.1 + shift, q.2)) :=
            (contDiff_fst.add contDiff_const).prodMk contDiff_snd
          exact h_out_cd.contDiffAt.comp (θ, v)
            (hq_cd.comp (θ, v) h_in_cd.contDiffAt)
        exact ⟨hp_lift, hp_cd⟩
      have h_Φ_lift_on_N : ∀ p ∈ Ns, IsLocalLift p.1 p.2 (Φ_tilde p) := by
        intro p hp
        have hex : ∃ q, IsLocalLift p.1 p.2 q := ⟨p_loc p, (hp_loc_spec p hp).1⟩
        dsimp [Φ_tilde]
        rw [dif_pos hex]
        exact Classical.choose_spec hex
      have h_ev_eq : Φ_tilde =ᶠ[nhds (θs, vs)] p_loc := by
        filter_upwards [hN_open.mem_nhds hpt_in_N] with p hp
        exact lift_unique p.1 p.2 (Φ_tilde p) (p_loc p)
          (h_Φ_lift_on_N p hp) (hp_loc_spec p hp).1
      exact ⟨h_Φ_lift_on_N (θs, vs) hpt_in_N,
        (hp_loc_spec (θs, vs) hpt_in_N).2.congr_of_eventuallyEq h_ev_eq⟩

    have hΦ_tilde_zero : ∀ θ : ℝ, Φ_tilde (θ, (0, 0)) = (θ, (0, 0)) := by
      intro θ
      have h0_2δ : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 (2 * δ₁) := zero_mem_openDisk2 (by linarith)
      have h1 := (hΦ_tilde_nbhd θ (0, 0) h0_2δ).1
      have h2 : IsLocalLift θ (0, 0) (θ, (0, 0)) := by
        refine ⟨by simp [Real.pi_pos], zero_mem_openDisk2 (by norm_num), ?_⟩
        rw [hτ_cur_core, hτ_new_core]
      exact lift_unique θ (0, 0) _ _ h1 h2

    have hΦ_tilde_per : ∀ θ : ℝ, ∀ v ∈ openDisk2 (2 * δ₁),
        Φ_tilde (θ + 2 * Real.pi, v) = ((Φ_tilde (θ, v)).1 + 2 * Real.pi, (Φ_tilde (θ, v)).2) := by
      intro θ v hv
      have h_lhs := (hΦ_tilde_nbhd (θ + 2 * Real.pi) v hv).1
      obtain ⟨ha, hw, ht⟩ := (hΦ_tilde_nbhd θ v hv).1
      have h_rhs : IsLocalLift (θ + 2 * Real.pi) v
          ((Φ_tilde (θ, v)).1 + 2 * Real.pi, (Φ_tilde (θ, v)).2) := by
        refine ⟨?_, hw, ?_⟩
        · have heq : ((Φ_tilde (θ, v)).1 + 2 * Real.pi) - (θ + 2 * Real.pi) =
              (Φ_tilde (θ, v)).1 - θ := by ring
          rw [heq]; exact ha
        · rw [hτ_cur_per, hτ_new_per, ht]
      exact lift_unique (θ + 2 * Real.pi) v _ _ h_lhs h_rhs

    
    let χ : ℝ × ℝ → ℝ := fun v =>
      1 - Real.smoothTransition ((v.1 ^ 2 + v.2 ^ 2 - δ₁ ^ 2) / (2 * δ₁ ^ 2))
    let clamp : ℝ × ℝ → ℝ × ℝ := fun v => (χ v * v.1, χ v * v.2)
    let Φ_tr : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p => Φ_tilde (p.1, clamp p.2)

    have hclamp_smooth : ContDiff ℝ (⊤ : ℕ∞) clamp := by
      have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
        contDiff_const.sub (Real.smoothTransition.contDiff.comp
          ((((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const).div_const _))
      exact (hχ.mul contDiff_fst).prodMk (hχ.mul contDiff_snd)

    have hclamp_mem : ∀ v : ℝ × ℝ, clamp v ∈ openDisk2 (2 * δ₁) := by
      intro v
      show (χ v * v.1) ^ 2 + (χ v * v.2) ^ 2 < (2 * δ₁) ^ 2
      set s : ℝ := (v.1 ^ 2 + v.2 ^ 2 - δ₁ ^ 2) / (2 * δ₁ ^ 2)
      have h_nonneg : 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg s
      have h_le1 : Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one s
      have hχ0 : 0 ≤ χ v := by change 0 ≤ 1 - Real.smoothTransition s; linarith
      have hχ1 : χ v ≤ 1 := by change 1 - Real.smoothTransition s ≤ 1; linarith
      have hχ_sq : (χ v) ^ 2 ≤ 1 := by nlinarith
      by_cases hv3 : v.1 ^ 2 + v.2 ^ 2 < 3 * δ₁ ^ 2
      · have hprod : (χ v * v.1) ^ 2 + (χ v * v.2) ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := by
          have hv_nn : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
          have h1 : (χ v * v.1) ^ 2 + (χ v * v.2) ^ 2 = (χ v) ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by ring
          rw [h1]
          nlinarith
        nlinarith [sq_pos_of_pos hδ₁_pos]
      · push_neg at hv3
        have h1_le_s : 1 ≤ s := by
          change 1 ≤ (v.1 ^ 2 + v.2 ^ 2 - δ₁ ^ 2) / (2 * δ₁ ^ 2)
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hst1 : Real.smoothTransition s = 1 := Real.smoothTransition.one_of_one_le h1_le_s
        have hχ_zero : χ v = 0 := by change 1 - Real.smoothTransition s = 0; linarith
        rw [hχ_zero]
        nlinarith [sq_pos_of_pos hδ₁_pos]

    have hclamp_id : ∀ v ∈ openDisk2 δ₁, clamp v = v := by
      intro v hv
      have hv' : v.1 ^ 2 + v.2 ^ 2 < δ₁ ^ 2 := hv
      have hs_le : (v.1 ^ 2 + v.2 ^ 2 - δ₁ ^ 2) / (2 * δ₁ ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hst0 : Real.smoothTransition ((v.1 ^ 2 + v.2 ^ 2 - δ₁ ^ 2) / (2 * δ₁ ^ 2)) = 0 :=
        Real.smoothTransition.zero_of_nonpos hs_le
      have hχ1 : χ v = 1 := by dsimp [χ]; rw [hst0]; ring
      ext <;> simp [clamp, hχ1]

    have hΦ_tr_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ_tr := by
      rw [contDiff_iff_contDiffAt]
      intro p
      have h_inner : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (ℝ × ℝ) => (q.1, clamp q.2)) :=
        contDiff_fst.prodMk (hclamp_smooth.comp contDiff_snd)
      exact (hΦ_tilde_nbhd p.1 (clamp p.2) (hclamp_mem p.2)).2.comp p h_inner.contDiffAt

    have hΦ_tr_zero : ∀ θ : ℝ, Φ_tr (θ, (0, 0)) = (θ, (0, 0)) := by
      intro θ
      dsimp [Φ_tr]
      rw [hclamp_id (0, 0) (zero_mem_openDisk2 hδ₁_pos), hΦ_tilde_zero]

    have hΦ_tr_per : ∀ θ : ℝ, ∀ v : ℝ × ℝ,
        Φ_tr (θ + 2 * Real.pi, v) = ((Φ_tr (θ, v)).1 + 2 * Real.pi, (Φ_tr (θ, v)).2) := by
      intro θ v
      exact hΦ_tilde_per θ (clamp v) (hclamp_mem v)

    have hΦ_tr_tube : ∀ θ : ℝ, ∀ v ∈ openDisk2 δ₁,
        (Φ_tr (θ, v)).2 ∈ openDisk2 (1 / 2) ∧ τ_cur (Φ_tr (θ, v)) = τ_new (θ, v) := by
      intro θ v hv
      dsimp [Φ_tr]
      rw [hclamp_id v hv]
      have hv2 : v ∈ openDisk2 (2 * δ₁) := by
        have hv' : v.1 ^ 2 + v.2 ^ 2 < δ₁ ^ 2 := hv
        show v.1 ^ 2 + v.2 ^ 2 < (2 * δ₁) ^ 2
        nlinarith [hδ₁_pos]
      obtain ⟨_, hw, ht⟩ := (hΦ_tilde_nbhd θ v hv2).1
      exact ⟨hw, ht⟩

    
    have hΦ_tr_det : ∀ θ : ℝ,
        let L_w := fun w : ℝ × ℝ => fderiv ℝ (Prod.snd ∘ Φ_tr) (θ, (0, 0)) (0, w)
        0 < (L_w (1, 0)).1 * (L_w (0, 1)).2 - (L_w (1, 0)).2 * (L_w (0, 1)).1 := by
      intro θ
      dsimp only
      let L_w := fun w : ℝ × ℝ => fderiv ℝ (Prod.snd ∘ Φ_tr) (θ, (0, 0)) (0, w)
      have hS_open : IsOpen (Set.univ ×ˢ openDisk2 δ₁ : Set (ℝ × (ℝ × ℝ))) :=
        isOpen_univ.prod (isOpen_openDisk2 δ₁)
      have h_mem_S : (θ, ((0 : ℝ), (0 : ℝ))) ∈ (Set.univ ×ˢ openDisk2 δ₁ : Set (ℝ × (ℝ × ℝ))) :=
        ⟨trivial, zero_mem_openDisk2 hδ₁_pos⟩
      have h_ev : (τ_cur ∘ Φ_tr) =ᶠ[nhds (θ, (0, 0))] τ_new := by
        filter_upwards [hS_open.mem_nhds h_mem_S] with p hp
        exact (hΦ_tr_tube p.1 p.2 hp.2).2
      have hfderiv_eq : fderiv ℝ (τ_cur ∘ Φ_tr) (θ, (0, 0)) = fderiv ℝ τ_new (θ, (0, 0)) :=
        h_ev.fderiv_eq
      have hd_Φ : DifferentiableAt ℝ Φ_tr (θ, (0, 0)) :=
        (hΦ_tr_smooth.differentiable (by simp)).differentiableAt
      have hd_τ : DifferentiableAt ℝ τ_cur (Φ_tr (θ, (0, 0))) :=
        (hτ_cur_smooth.differentiable (by simp)).differentiableAt
      rw [fderiv_comp (θ, (0, 0)) hd_τ hd_Φ, hΦ_tr_zero θ] at hfderiv_eq
      let L_cur := fderiv ℝ τ_cur (θ, (0, 0))
      let L_new := fderiv ℝ τ_new (θ, (0, 0))
      let DΦ := fderiv ℝ Φ_tr (θ, (0, 0))
      have hcomp_apply : ∀ p : ℝ × (ℝ × ℝ), L_new p = L_cur (DΦ p) := by
        intro p
        dsimp [L_new, L_cur, DΦ]
        rw [← hfderiv_eq]
        rfl
      
      have hDΦ_E0 : DΦ E₀ = E₀ := by
        let γ : ℝ → ℝ × (ℝ × ℝ) := fun t => (t, (0, 0))
        have hγ_deriv : HasDerivAt γ E₀ θ :=
          (hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0, 0))
        have h1 : HasDerivAt (Φ_tr ∘ γ) (DΦ E₀) θ :=
          hd_Φ.hasFDerivAt.comp_hasDerivAt θ hγ_deriv
        have h_eq_γ : Φ_tr ∘ γ = γ := by
          funext t
          exact hΦ_tr_zero t
        rw [h_eq_γ] at h1
        exact h1.unique hγ_deriv
      
      have hLw_eq : ∀ w : ℝ × ℝ, L_w w = (DΦ (0, w)).2 := by
        intro w
        have hsnd_fd : HasFDerivAt (Prod.snd ∘ Φ_tr)
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp DΦ) (θ, (0, 0)) :=
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp (θ, (0, 0)) hd_Φ.hasFDerivAt
        dsimp [L_w]
        rw [hsnd_fd.fderiv]
        rfl
      have hLnew0 : L_new E₀ = L_cur E₀ := by rw [hcomp_apply E₀, hDΦ_E0]
      have hLnew1 : L_new E₁ =
          (DΦ E₁).1 • L_cur E₀ + (L_w (1, 0)).1 • L_cur E₁ + (L_w (1, 0)).2 • L_cur E₂ := by
        rw [hcomp_apply E₁]
        conv_lhs => rw [hp_decomp (DΦ E₁)]
        simp only [map_add, map_smul]
        rw [← hLw_eq (1, 0)]
      have hLnew2 : L_new E₂ =
          (DΦ E₂).1 • L_cur E₀ + (L_w (0, 1)).1 • L_cur E₁ + (L_w (0, 1)).2 • L_cur E₂ := by
        rw [hcomp_apply E₂]
        conv_lhs => rw [hp_decomp (DΦ E₂)]
        simp only [map_add, map_smul]
        rw [← hLw_eq (0, 1)]
      have hdet_chain :
          det3Vec (L_new E₀) (L_new E₁) (L_new E₂) =
            ((L_w (1, 0)).1 * (L_w (0, 1)).2 - (L_w (1, 0)).2 * (L_w (0, 1)).1) *
              det3Vec (L_cur E₀) (L_cur E₁) (L_cur E₂) := by
        rw [hLnew0, hLnew1, hLnew2]
        simp only [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hdet_cur_pos : 0 < det3Vec (L_cur E₀) (L_cur E₁) (L_cur E₂) :=
        hτ_cur_det θ (0, 0) (zero_mem_openDisk2 one_pos)
      have hdet_new_pos : 0 < det3Vec (L_new E₀) (L_new E₁) (L_new E₂) :=
        hτ_new_det θ (0, 0) (zero_mem_openDisk2 one_pos)
      nlinarith [hdet_chain, hdet_cur_pos, hdet_new_pos]

    exact ⟨δ₁, Φ_tr, ⟨hδ₁_pos, hδ₁_lt⟩, hΦ_tr_smooth, hΦ_tr_zero, hΦ_tr_per, hΦ_tr_tube, hΦ_tr_det⟩

  obtain ⟨δ₁, Φ_tr, hδ₁, hΦ_smooth, hΦ_zero, hΦ_per, hΦ_tube, hL_det⟩ := h_s1

  
  
  
  let w_hat : ℝ × (ℝ × ℝ) → ℝ × ℝ := Prod.snd ∘ Φ_tr
  have hw_hat_smooth : ContDiff ℝ (⊤ : ℕ∞) w_hat := contDiff_snd.comp hΦ_smooth
  have hw_hat_per : ∀ θ : ℝ, ∀ v : ℝ × ℝ, w_hat (θ + 2 * Real.pi, v) = w_hat (θ, v) := by
    intro θ v
    change (Φ_tr (θ + 2 * Real.pi, v)).2 = (Φ_tr (θ, v)).2
    rw [hΦ_per]

  let V : ℝ → ℝ × ℝ := fun θ => fderiv ℝ w_hat (θ, (0, 0)) (0, (1, 0))

  have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) => fderiv ℝ w_hat p.1 p.2) :=
      hw_hat_smooth.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)
    exact h1.comp ((contDiff_id.prodMk (contDiff_const (c := ((0 : ℝ), (0 : ℝ))))).prodMk
      (contDiff_const (c := ((0 : ℝ), ((1 : ℝ), (0 : ℝ))))))

  have hfderiv_what_per : ∀ (θ s : ℝ),
      fderiv ℝ w_hat (θ + 2 * Real.pi, (s, 0)) = fderiv ℝ w_hat (θ, (s, 0)) := by
    intro θ s
    let c : ℝ × (ℝ × ℝ) := (2 * Real.pi, (0, 0))
    have hgc : (fun p => w_hat (p + c)) = w_hat := by
      funext ⟨t, v⟩
      change w_hat (t + 2 * Real.pi, (v.1 + 0, v.2 + 0)) = w_hat (t, v)
      simp [hw_hat_per]
    have hf := fderiv_comp_add_right (𝕜 := ℝ) c (f := w_hat) (x := (θ, (s, 0)))
    rw [hgc] at hf
    simpa [c] using hf.symm

  have hV_per : ∀ θ : ℝ, V (θ + 2 * Real.pi) = V θ := by
    intro θ
    dsimp [V]
    rw [hfderiv_what_per θ 0]

  have hV_ne : ∀ θ : ℝ, V θ ≠ (0, 0) := by
    intro θ hzero
    have hdet := hL_det θ
    change 0 < (V θ).1 * _ - (V θ).2 * _ at hdet
    rw [hzero] at hdet
    simp at hdet

  have h_s2 : ∃ (a α : ℝ → ℝ) (k : ℤ),
      ContDiff ℝ (⊤ : ℕ∞) a ∧
      (∀ θ : ℝ, 0 < a θ) ∧
      (∀ θ : ℝ, a (θ + 2 * Real.pi) = a θ) ∧
      ContDiff ℝ (⊤ : ℕ∞) α ∧
      (∀ θ : ℝ, α (θ + 2 * Real.pi) = α θ + (k : ℝ) * (2 * Real.pi)) ∧
      (∀ θ : ℝ, V θ = (a θ * Real.cos (α θ), a θ * Real.sin (α θ))) := by
    let vx : ℝ → ℝ := fun θ => (V θ).1
    let vy : ℝ → ℝ := fun θ => (V θ).2
    let q : ℝ → ℝ := fun θ => vx θ ^ 2 + vy θ ^ 2
    have hvx_smooth : ContDiff ℝ (⊤ : ℕ∞) vx := contDiff_fst.comp hV_smooth
    have hvy_smooth : ContDiff ℝ (⊤ : ℕ∞) vy := contDiff_snd.comp hV_smooth
    have hvx_per : ∀ θ : ℝ, vx (θ + 2 * Real.pi) = vx θ := fun θ => congrArg Prod.fst (hV_per θ)
    have hvy_per : ∀ θ : ℝ, vy (θ + 2 * Real.pi) = vy θ := fun θ => congrArg Prod.snd (hV_per θ)
    have hq_pos : ∀ θ : ℝ, 0 < q θ := by
      intro θ
      by_contra hle
      push_neg at hle
      have hx0 : vx θ = 0 := by nlinarith [sq_nonneg (vx θ), sq_nonneg (vy θ)]
      have hy0 : vy θ = 0 := by nlinarith [sq_nonneg (vx θ), sq_nonneg (vy θ)]
      exact hV_ne θ (Prod.ext hx0 hy0)
    have hdvx_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv vx) :=
      (show ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) vx by simpa using hvx_smooth).deriv'
    have hdvy_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv vy) :=
      (show ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) vy by simpa using hvy_smooth).deriv'
    have hdvx_per : ∀ θ : ℝ, deriv vx (θ + 2 * Real.pi) = deriv vx θ := by
      intro θ
      have hfun : (fun t => vx (t + 2 * Real.pi)) = vx := funext hvx_per
      calc deriv vx (θ + 2 * Real.pi)
          = deriv (fun t => vx (t + 2 * Real.pi)) θ := (deriv_comp_add_const vx (2 * Real.pi) θ).symm
        _ = deriv vx θ := by rw [hfun]
    have hdvy_per : ∀ θ : ℝ, deriv vy (θ + 2 * Real.pi) = deriv vy θ := by
      intro θ
      have hfun : (fun t => vy (t + 2 * Real.pi)) = vy := funext hvy_per
      calc deriv vy (θ + 2 * Real.pi)
          = deriv (fun t => vy (t + 2 * Real.pi)) θ := (deriv_comp_add_const vy (2 * Real.pi) θ).symm
        _ = deriv vy θ := by rw [hfun]
    let ω : ℝ → ℝ := fun θ => (vx θ * deriv vy θ - vy θ * deriv vx θ) / q θ
    have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) q := (hvx_smooth.pow 2).add (hvy_smooth.pow 2)
    have hω_smooth : ContDiff ℝ (⊤ : ℕ∞) ω :=
      ((hvx_smooth.mul hdvy_smooth).sub (hvy_smooth.mul hdvx_smooth)).div
        hq_smooth (fun θ => (hq_pos θ).ne')
    have hω_per : ∀ θ : ℝ, ω (θ + 2 * Real.pi) = ω θ := by
      intro θ
      simp only [ω, q, hvx_per, hvy_per, hdvx_per, hdvy_per]

    let c₀ : ℂ := ⟨vx 0, vy 0⟩
    have hc₀_ne : c₀ ≠ 0 := by
      intro h0
      have hx0 : vx 0 = 0 := congrArg Complex.re h0
      have hy0 : vy 0 = 0 := congrArg Complex.im h0
      have hq0 := hq_pos 0
      dsimp [q] at hq0
      nlinarith
    have hc₀_norm_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀_ne
    let α₀ : ℝ := c₀.arg
    let α : ℝ → ℝ := fun θ => α₀ + ∫ τ in (0 : ℝ)..θ, ω τ
    have hα_0 : α 0 = α₀ := by simp [α]
    have hα_deriv : ∀ θ : ℝ, HasDerivAt α (ω θ) θ := by
      intro θ
      exact (intervalIntegral.integral_hasDerivAt_right
        (hω_smooth.continuous.intervalIntegrable 0 θ)
        (hω_smooth.continuous.stronglyMeasurableAtFilter MeasureTheory.volume (nhds θ))
        hω_smooth.continuous.continuousAt).const_add α₀
    have hα_smooth : ContDiff ℝ (⊤ : ℕ∞) α := by
      have hd : Differentiable ℝ α := fun θ => (hα_deriv θ).differentiableAt
      have heq : deriv α = ω := funext fun θ => (hα_deriv θ).deriv
      have h1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) α :=
        (contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mpr ⟨hd, by simp, heq ▸ hω_smooth⟩
      simpa using h1

    let a : ℝ → ℝ := fun θ => vx θ * Real.cos (α θ) + vy θ * Real.sin (α θ)
    let B : ℝ → ℝ := fun θ => -vx θ * Real.sin (α θ) + vy θ * Real.cos (α θ)
    let F : ℝ → ℝ := fun θ => B θ ^ 2 / q θ

    have ha_smooth : ContDiff ℝ (⊤ : ℕ∞) a :=
      (hvx_smooth.mul (Real.contDiff_cos.comp hα_smooth)).add
        (hvy_smooth.mul (Real.contDiff_sin.comp hα_smooth))

    have hF_deriv : ∀ θ : ℝ, HasDerivAt F 0 θ := by
      intro θ
      have hvx' : HasDerivAt vx (deriv vx θ) θ :=
        (hvx_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
      have hvy' : HasDerivAt vy (deriv vy θ) θ :=
        (hvy_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
      have hcos' : HasDerivAt (fun t => Real.cos (α t)) (-Real.sin (α θ) * ω θ) θ :=
        (Real.hasDerivAt_cos (α θ)).comp θ (hα_deriv θ)
      have hsin' : HasDerivAt (fun t => Real.sin (α t)) (Real.cos (α θ) * ω θ) θ :=
        (Real.hasDerivAt_sin (α θ)).comp θ (hα_deriv θ)
      have hB' : HasDerivAt B
          ((-deriv vx θ) * Real.sin (α θ) + (-vx θ) * (Real.cos (α θ) * ω θ) +
            (deriv vy θ * Real.cos (α θ) + vy θ * (-Real.sin (α θ) * ω θ))) θ :=
        ((hvx'.neg).mul hsin').add (hvy'.mul hcos')
      have hq' : HasDerivAt q
          ((2 : ℕ) * vx θ ^ (2 - 1) * deriv vx θ + (2 : ℕ) * vy θ ^ (2 - 1) * deriv vy θ) θ :=
        (hvx'.pow 2).add (hvy'.pow 2)
      have hF' := (hB'.pow 2).div hq' (hq_pos θ).ne'
      convert hF' using 1
      have hq_ne : vx θ ^ 2 + vy θ ^ 2 ≠ 0 := (hq_pos θ).ne'
      simp only [B, q, ω, Pi.pow_apply]
      field_simp [hq_ne]
      ring

    have hF_const : ∀ θ : ℝ, F θ = F 0 :=
      fun θ => is_const_of_deriv_eq_zero
        (fun t => (hF_deriv t).differentiableAt)
        (fun t => (hF_deriv t).deriv) θ 0

    have hcos_arg : ‖c₀‖ * Real.cos α₀ = vx 0 := Complex.norm_mul_cos_arg c₀
    have hsin_arg : ‖c₀‖ * Real.sin α₀ = vy 0 := Complex.norm_mul_sin_arg c₀
    have hB_0 : B 0 = 0 := by
      have hprod : ‖c₀‖ * B 0 = 0 := by
        calc ‖c₀‖ * B 0
            = -vx 0 * (‖c₀‖ * Real.sin α₀) + vy 0 * (‖c₀‖ * Real.cos α₀) := by
              dsimp [B]; rw [hα_0]; ring
          _ = -vx 0 * vy 0 + vy 0 * vx 0 := by rw [hcos_arg, hsin_arg]
          _ = 0 := by ring
      nlinarith [hc₀_norm_pos]
    have hF_0 : F 0 = 0 := by simp [F, hB_0]
    have hB_zero : ∀ θ : ℝ, B θ = 0 := by
      intro θ
      have hFθ : B θ ^ 2 / q θ = 0 := by
        change F θ = 0
        rw [hF_const θ, hF_0]
      have hB2 : B θ ^ 2 = 0 := (div_eq_zero_iff.mp hFθ).resolve_right (hq_pos θ).ne'
      nlinarith
    have ha_sq : ∀ θ : ℝ, a θ ^ 2 = q θ := by
      intro θ
      have hpyth : a θ ^ 2 + B θ ^ 2 = q θ * (Real.cos (α θ) ^ 2 + Real.sin (α θ) ^ 2) := by
        dsimp [a, B, q]; ring
      rw [Real.cos_sq_add_sin_sq, mul_one, hB_zero θ] at hpyth
      linarith
    have ha_ne : ∀ θ : ℝ, a θ ≠ 0 := by
      intro θ ha0
      have hqθ := hq_pos θ
      rw [← ha_sq θ, ha0] at hqθ
      norm_num at hqθ
    have ha_0_pos : 0 < a 0 := by
      have hprod : ‖c₀‖ * a 0 = q 0 := by
        calc ‖c₀‖ * a 0
            = vx 0 * (‖c₀‖ * Real.cos α₀) + vy 0 * (‖c₀‖ * Real.sin α₀) := by
              dsimp [a]; rw [hα_0]; ring
          _ = vx 0 ^ 2 + vy 0 ^ 2 := by rw [hcos_arg, hsin_arg]; ring
          _ = q 0 := rfl
      nlinarith [hc₀_norm_pos, hq_pos 0]
    have ha_pos : ∀ θ : ℝ, 0 < a θ := by
      intro θ
      by_contra hle
      push_neg at hle
      by_cases hθ : 0 ≤ θ
      · have h0_in : (0 : ℝ) ∈ Set.Icc (a θ) (a 0) := ⟨hle, le_of_lt ha_0_pos⟩
        obtain ⟨t, _, hat⟩ :=
          intermediate_value_Icc' hθ ha_smooth.continuous.continuousOn h0_in
        exact ha_ne t hat
      · push_neg at hθ
        have h0_in : (0 : ℝ) ∈ Set.Icc (a θ) (a 0) := ⟨hle, le_of_lt ha_0_pos⟩
        obtain ⟨t, _, hat⟩ :=
          intermediate_value_Icc (le_of_lt hθ) ha_smooth.continuous.continuousOn h0_in
        exact ha_ne t hat

    have hV_polar : ∀ θ : ℝ, V θ = (a θ * Real.cos (α θ), a θ * Real.sin (α θ)) := by
      intro θ
      have hx_eq : vx θ = a θ * Real.cos (α θ) := by
        calc vx θ = vx θ * (Real.cos (α θ) ^ 2 + Real.sin (α θ) ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = a θ * Real.cos (α θ) - B θ * Real.sin (α θ) := by dsimp [a, B]; ring
          _ = a θ * Real.cos (α θ) := by rw [hB_zero θ]; ring
      have hy_eq : vy θ = a θ * Real.sin (α θ) := by
        calc vy θ = vy θ * (Real.cos (α θ) ^ 2 + Real.sin (α θ) ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = a θ * Real.sin (α θ) + B θ * Real.cos (α θ) := by dsimp [a, B]; ring
          _ = a θ * Real.sin (α θ) := by rw [hB_zero θ]; ring
      exact Prod.ext hx_eq hy_eq

    
    let D_ang : ℝ → ℝ := fun θ => α (θ + 2 * Real.pi) - α θ
    have hD_ang_diff : Differentiable ℝ D_ang :=
      ((hα_smooth.comp (contDiff_id.add contDiff_const)).sub hα_smooth).differentiable (by simp)
    have hD_ang_deriv_zero : ∀ θ : ℝ, deriv D_ang θ = 0 := by
      intro θ
      have hd1 : DifferentiableAt ℝ (fun t => α (t + 2 * Real.pi)) θ :=
        ((hα_smooth.comp (contDiff_id.add contDiff_const)).differentiable (by simp)).differentiableAt
      have hd2 : DifferentiableAt ℝ α θ := (hα_deriv θ).differentiableAt
      change deriv ((fun t => α (t + 2 * Real.pi)) - α) θ = 0
      rw [deriv_sub hd1 hd2, deriv_comp_add_const α (2 * Real.pi) θ,
          (hα_deriv (θ + 2 * Real.pi)).deriv, (hα_deriv θ).deriv, hω_per θ, sub_self]
    have hD_ang_const : ∀ θ : ℝ, D_ang θ = D_ang 0 :=
      fun θ => is_const_of_deriv_eq_zero hD_ang_diff hD_ang_deriv_zero θ 0

    have ha_2pi : a (2 * Real.pi) = a 0 := by
      have hsq : a (2 * Real.pi) ^ 2 = a 0 ^ 2 := by
        rw [ha_sq (2 * Real.pi), ha_sq 0]
        dsimp [q]
        have hx2 : vx (2 * Real.pi) = vx 0 := by simpa using hvx_per 0
        have hy2 : vy (2 * Real.pi) = vy 0 := by simpa using hvy_per 0
        rw [hx2, hy2]
      nlinarith [ha_pos (2 * Real.pi), ha_pos 0]
    have hV_2pi : V (2 * Real.pi) = V 0 := by simpa using hV_per 0
    rw [hV_polar (2 * Real.pi), hV_polar 0, ha_2pi] at hV_2pi
    have hcos_2pi : Real.cos (α (2 * Real.pi)) = Real.cos (α 0) :=
      mul_left_cancel₀ (ha_pos 0).ne' (congrArg Prod.fst hV_2pi)
    have hsin_2pi : Real.sin (α (2 * Real.pi)) = Real.sin (α 0) :=
      mul_left_cancel₀ (ha_pos 0).ne' (congrArg Prod.snd hV_2pi)
    have hexp_eq : Complex.exp ((α (2 * Real.pi) : ℂ) * Complex.I) =
        Complex.exp ((α 0 : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_2pi, hsin_2pi]
    obtain ⟨k, hk_exp⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hα_2pi_0 : α (2 * Real.pi) = α 0 + (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk_exp
      simpa [mul_assoc, mul_comm, mul_left_comm] using him
    have hα_per_k : ∀ θ : ℝ, α (θ + 2 * Real.pi) = α θ + (k : ℝ) * (2 * Real.pi) := by
      intro θ
      have h := hD_ang_const θ
      dsimp [D_ang] at h
      rw [zero_add] at h
      linarith
    have ha_per : ∀ θ : ℝ, a (θ + 2 * Real.pi) = a θ := by
      intro θ
      dsimp [a]
      rw [hvx_per θ, hvy_per θ, hα_per_k θ,
          Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

    exact ⟨a, α, k, ha_smooth, ha_pos, ha_per, hα_smooth, hα_per_k, hV_polar⟩

  obtain ⟨a, α, k, ha_smooth, ha_pos, ha_per, hα_smooth, hα_per_k, hV_polar⟩ := h_s2

  
  
  
  have hLk_m : gaussLinking K.curve
      (fun θ => τ_cur (θ, ((1 / 2) * Real.cos ((k : ℝ) * θ), (1 / 2) * Real.sin ((k : ℝ) * θ)))) =
      (m : ℝ) := by
    
    have core_disj : ∀ (τ : ℝ × (ℝ × ℝ) → R3),
        (∀ θ w, τ (θ + 2 * Real.pi, w) = τ (θ, w)) →
        (∀ θ, τ (θ, (0, 0)) = K.curve θ) →
        Set.InjOn τ (Set.prod (Set.Ico 0 (2 * Real.pi)) (openDisk2 1)) →
        ∀ (s θ : ℝ) (w : ℝ × ℝ), w ∈ openDisk2 1 → w ≠ (0, 0) → K.curve s ≠ τ (θ, w) := by
      intro τ hper hcore hinj s θ w hw hw_ne heq
      set ns : ℤ := Int.floor (s / (2 * Real.pi))
      set nθ : ℤ := Int.floor (θ / (2 * Real.pi))
      set s_bar : ℝ := s - (ns : ℝ) * (2 * Real.pi)
      set θ_bar : ℝ := θ - (nθ : ℝ) * (2 * Real.pi)
      have hs_bar : s_bar ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := mod_two_pi s
      have hθ_bar : θ_bar ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := mod_two_pi θ
      have hτ_s : τ (s_bar, (0, 0)) = K.curve s := by
        have h := int_per (fun t => τ (t, (0, 0))) (fun t => hper t (0, 0)) ns s_bar
        have hs : s_bar + (ns : ℝ) * (2 * Real.pi) = s := by ring
        rw [hs, hcore s] at h
        exact h.symm
      have hτ_θ : τ (θ_bar, w) = τ (θ, w) := by
        have h := int_per (fun t => τ (t, w)) (fun t => hper t w) nθ θ_bar
        have hθs : θ_bar + (nθ : ℝ) * (2 * Real.pi) = θ := by ring
        rw [hθs] at h
        exact h.symm
      have hτ_eq_c : τ (s_bar, ((0 : ℝ), (0 : ℝ))) = τ (θ_bar, w) := by rw [hτ_s, hτ_θ, heq]
      have hp_eq : (s_bar, ((0 : ℝ), (0 : ℝ))) = (θ_bar, w) :=
        hinj ⟨hs_bar, zero_mem_openDisk2 one_pos⟩ ⟨hθ_bar, hw⟩ hτ_eq_c
      exact hw_ne (congrArg Prod.snd hp_eq).symm

    
    have hIcc_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
      ⟨0, Set.left_mem_Icc.mpr (by positivity [Real.pi_pos])⟩
    obtain ⟨t_min, _, hmin_on⟩ := isCompact_Icc.exists_isMinOn hIcc_ne ha_smooth.continuous.continuousOn
    obtain ⟨t_max, _, hmax_on⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne ha_smooth.continuous.continuousOn
    let c₀ : ℝ := a t_min
    let M₀ : ℝ := a t_max
    have hc₀_pos : 0 < c₀ := ha_pos t_min
    have hM₀_pos : 0 < M₀ := ha_pos t_max
    have ha_bounds : ∀ t : ℝ, c₀ ≤ a t ∧ a t ≤ M₀ := by
      intro t
      set n : ℤ := Int.floor (t / (2 * Real.pi))
      set t_bar : ℝ := t - (n : ℝ) * (2 * Real.pi)
      have ht_Ico : t_bar ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := mod_two_pi t
      have ht_Icc : t_bar ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨ht_Ico.1, le_of_lt ht_Ico.2⟩
      have ha_eq : a t = a t_bar := by
        have h := int_per a ha_per n t_bar
        have hs : t_bar + (n : ℝ) * (2 * Real.pi) = t := by ring
        rw [hs] at h
        exact h
      rw [ha_eq]
      exact ⟨isMinOn_iff.mp hmin_on t_bar ht_Icc, isMaxOn_iff.mp hmax_on t_bar ht_Icc⟩

    
    let D₁w : ℝ × ℝ → ℝ × ℝ := fun p => fderiv ℝ w_hat (p.1, (p.2, 0)) (0, (1, 0))
    have hD₁w_smooth : ContDiff ℝ (⊤ : ℕ∞) D₁w := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞)
          (fun q : (ℝ × (ℝ × ℝ)) × (ℝ × (ℝ × ℝ)) => fderiv ℝ w_hat q.1 q.2) :=
        hw_hat_smooth.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)
      exact h1.comp ((contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).prodMk contDiff_const)
    have hD₁w_per : ∀ t s : ℝ, D₁w (t + 2 * Real.pi, s) = D₁w (t, s) := by
      intro t s
      dsimp [D₁w]
      rw [hfderiv_what_per t s]
    have hD₁w_0 : ∀ t : ℝ, D₁w (t, 0) = V t := fun _ => rfl

    let K_rect : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (δ₁ / 2)
    have hK_comp : IsCompact K_rect := isCompact_Icc.prod isCompact_Icc
    obtain ⟨η_u, hη_u_pos, h_ucont⟩ :=
      Metric.uniformContinuousOn_iff.mp
        (hK_comp.uniformContinuousOn_of_continuous hD₁w_smooth.continuous.continuousOn)
        (c₀ / 4) (by linarith)

    let s_max : ℝ := min (δ₁ / 2) (η_u / 2)
    have hs_max_pos : 0 < s_max := lt_min (by linarith [hδ₁.1]) (by linarith)

    have hD₁w_diff_bound : ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) s_max,
        |(D₁w (t, s)).1 - (V t).1| ≤ c₀ / 4 ∧ |(D₁w (t, s)).2 - (V t).2| ≤ c₀ / 4 := by
      intro t s ⟨hs0, hs_le⟩
      set n : ℤ := Int.floor (t / (2 * Real.pi))
      set t_bar : ℝ := t - (n : ℝ) * (2 * Real.pi)
      have ht_Ico : t_bar ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := mod_two_pi t
      have ht_Icc : t_bar ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨ht_Ico.1, le_of_lt ht_Ico.2⟩
      have hs_δ : s ≤ δ₁ / 2 := le_trans hs_le (min_le_left _ _)
      have hs_η : s < η_u := lt_of_le_of_lt hs_le (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      have hp1_mem : (t_bar, s) ∈ K_rect := ⟨ht_Icc, ⟨hs0, hs_δ⟩⟩
      have hp0_mem : (t_bar, (0 : ℝ)) ∈ K_rect := ⟨ht_Icc, ⟨le_rfl, by linarith [hδ₁.1]⟩⟩
      have hdist_in : dist (t_bar, s) (t_bar, (0 : ℝ)) < η_u := by
        rw [Prod.dist_eq]
        simp only [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hs0]
        exact max_lt hη_u_pos hs_η
      have hdist_out := h_ucont (t_bar, s) hp1_mem (t_bar, 0) hp0_mem hdist_in
      have hper_s : D₁w (t_bar, s) = D₁w (t, s) := by
        have h := int_per (fun θ => D₁w (θ, s)) (fun θ => hD₁w_per θ s) n t_bar
        have hs_eq : t_bar + (n : ℝ) * (2 * Real.pi) = t := by ring
        rw [hs_eq] at h; exact h.symm
      have hper_0 : D₁w (t_bar, 0) = V t := by
        have h := int_per (fun θ => D₁w (θ, 0)) (fun θ => hD₁w_per θ 0) n t_bar
        have hs_eq : t_bar + (n : ℝ) * (2 * Real.pi) = t := by ring
        rw [hs_eq] at h; exact h.symm
      rw [hper_s, hper_0, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist_out
      exact ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) hdist_out),
             le_of_lt (lt_of_le_of_lt (le_max_right _ _) hdist_out)⟩

    
    let r : ℝ := (1 / 2) * min s_max (min (1 / 2) (1 / (2 * M₀)))
    have hr_pos : 0 < r := by
      refine mul_pos (by norm_num) (lt_min hs_max_pos (lt_min (by norm_num) ?_))
      positivity
    have hr_le_smax : r ≤ s_max := by
      have h : min s_max (min (1 / 2) (1 / (2 * M₀))) ≤ s_max := min_le_left _ _
      dsimp [r]
      linarith [hs_max_pos]
    have hr_lt_δ₁ : r < δ₁ := by
      have h : s_max ≤ δ₁ / 2 := min_le_left _ _
      linarith [hδ₁.1]
    have hr_mem_δ₁ : (r, (0 : ℝ)) ∈ openDisk2 δ₁ := by
      show r ^ 2 + 0 ^ 2 < δ₁ ^ 2
      nlinarith
    have hr_le_quarter : r ≤ 1 / 4 := by
      have h : min s_max (min (1 / 2) (1 / (2 * M₀))) ≤ 1 / 2 :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp [r]
      linarith
    have hrM₀_le_quarter : r * M₀ ≤ 1 / 4 := by
      have h : min s_max (min (1 / 2) (1 / (2 * M₀))) ≤ 1 / (2 * M₀) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hr_le : r ≤ 1 / (4 * M₀) := by
        have hhalf : (1 / 2 : ℝ) * (1 / (2 * M₀)) = 1 / (4 * M₀) := by ring
        dsimp [r]
        linarith
      calc r * M₀ ≤ (1 / (4 * M₀)) * M₀ :=
            mul_le_mul_of_nonneg_right hr_le (le_of_lt hM₀_pos)
        _ = 1 / 4 := by field_simp [hM₀_pos.ne']

    
    have h_mvt_rem : ∀ t : ℝ,
        ((w_hat (t, (r, 0))).1 - r * (V t).1) ^ 2 +
          ((w_hat (t, (r, 0))).2 - r * (V t).2) ^ 2 ≤ (1 / 8) * r ^ 2 * c₀ ^ 2 := by
      intro t
      have hw_deriv : ∀ s : ℝ, HasDerivAt (fun s => w_hat (t, (s, 0))) (D₁w (t, s)) s := by
        intro s
        have h_in : HasDerivAt (fun s : ℝ => (t, (s, (0 : ℝ)))) (0, (1, 0)) s :=
          (hasDerivAt_const s t).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))
        have hd_what : DifferentiableAt ℝ w_hat (t, (s, 0)) :=
          (hw_hat_smooth.differentiable (by simp)).differentiableAt
        have h_comp : HasDerivAt (w_hat ∘ (fun s : ℝ => (t, (s, (0 : ℝ))))) (D₁w (t, s)) s :=
          HasFDerivAt.comp_hasDerivAt s (l := w_hat) hd_what.hasFDerivAt h_in
        exact h_comp
      let g1 : ℝ → ℝ := fun s => (w_hat (t, (s, 0))).1 - s * (V t).1
      let g1' : ℝ → ℝ := fun s => (D₁w (t, s)).1 - (V t).1
      have hg1_0 : g1 0 = 0 := by
        dsimp [g1, w_hat]
        rw [hΦ_zero t]
        ring
      have hg1_deriv : ∀ s : ℝ, HasDerivAt g1 (g1' s) s := by
        intro s
        have hfst : HasDerivAt (fun s => (w_hat (t, (s, 0))).1) (D₁w (t, s)).1 s :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hw_deriv s)
        have hlin : HasDerivAt (fun s : ℝ => s * (V t).1) ((V t).1) s := by
          simpa using (hasDerivAt_id s).mul_const (V t).1
        exact hfst.sub hlin
      obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g1 g1' hr_pos
        (fun s _ => (hg1_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => hg1_deriv s)
      have hξ₁_mem : ξ₁ ∈ Set.Icc (0 : ℝ) s_max :=
        ⟨le_of_lt hξ₁.1, le_trans (le_of_lt hξ₁.2) hr_le_smax⟩
      have hb₁ : |g1' ξ₁| ≤ c₀ / 4 := (hD₁w_diff_bound t ξ₁ hξ₁_mem).1
      have hg1_abs : |g1 r| ≤ (c₀ / 4) * r := by
        have heq : g1 r = g1' ξ₁ * r := by
          rw [hg1_0, sub_zero, sub_zero] at hslope₁
          exact ((eq_div_iff hr_pos.ne').mp hslope₁).symm
        rw [heq, abs_mul, abs_of_pos hr_pos]
        exact mul_le_mul_of_nonneg_right hb₁ (le_of_lt hr_pos)
      have hg1_sq : (g1 r) ^ 2 ≤ ((c₀ / 4) * r) ^ 2 := by
        have h_nn : 0 ≤ (c₀ / 4) * r := by positivity
        rw [abs_le] at hg1_abs
        nlinarith

      let g2 : ℝ → ℝ := fun s => (w_hat (t, (s, 0))).2 - s * (V t).2
      let g2' : ℝ → ℝ := fun s => (D₁w (t, s)).2 - (V t).2
      have hg2_0 : g2 0 = 0 := by
        dsimp [g2, w_hat]
        rw [hΦ_zero t]
        ring
      have hg2_deriv : ∀ s : ℝ, HasDerivAt g2 (g2' s) s := by
        intro s
        have hsnd : HasDerivAt (fun s => (w_hat (t, (s, 0))).2) (D₁w (t, s)).2 s :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hw_deriv s)
        have hlin : HasDerivAt (fun s : ℝ => s * (V t).2) ((V t).2) s := by
          simpa using (hasDerivAt_id s).mul_const (V t).2
        exact hsnd.sub hlin
      obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g2 g2' hr_pos
        (fun s _ => (hg2_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => hg2_deriv s)
      have hξ₂_mem : ξ₂ ∈ Set.Icc (0 : ℝ) s_max :=
        ⟨le_of_lt hξ₂.1, le_trans (le_of_lt hξ₂.2) hr_le_smax⟩
      have hb₂ : |g2' ξ₂| ≤ c₀ / 4 := (hD₁w_diff_bound t ξ₂ hξ₂_mem).2
      have hg2_abs : |g2 r| ≤ (c₀ / 4) * r := by
        have heq : g2 r = g2' ξ₂ * r := by
          rw [hg2_0, sub_zero, sub_zero] at hslope₂
          exact ((eq_div_iff hr_pos.ne').mp hslope₂).symm
        rw [heq, abs_mul, abs_of_pos hr_pos]
        exact mul_le_mul_of_nonneg_right hb₂ (le_of_lt hr_pos)
      have hg2_sq : (g2 r) ^ 2 ≤ ((c₀ / 4) * r) ^ 2 := by
        have h_nn : 0 ≤ (c₀ / 4) * r := by positivity
        rw [abs_le] at hg2_abs
        nlinarith
      linarith [show ((c₀ / 4) * r) ^ 2 + ((c₀ / 4) * r) ^ 2 = (1 / 8) * r ^ 2 * c₀ ^ 2 by ring]

    
    let γ₁ : ℝ × ℝ → R3 := fun p => K.curve p.2
    have hγ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₁ := K.smooth.comp contDiff_snd
    have hγ₁_per : ∀ u s : ℝ, γ₁ (u, s + 2 * Real.pi) = γ₁ (u, s) := fun _ s => K.periodic s

    
    let γ₂_1 : ℝ × ℝ → R3 := fun p => τ_new (p.2, ((1 - p.1) * (1 / 2) + p.1 * r, 0))
    have hγ₂_1_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₂_1 :=
      hτ_new_smooth.comp (contDiff_snd.prodMk
        ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
          (contDiff_fst.mul contDiff_const)).prodMk contDiff_const))
    have hγ₂_1_per : ∀ u t : ℝ, γ₂_1 (u, t + 2 * Real.pi) = γ₂_1 (u, t) :=
      fun u t => hτ_new_per t _
    have hγ₂_1_disj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁ (u, s) ≠ γ₂_1 (u, t) := by
      intro u ⟨hu0, hu1⟩ s t
      let ρ := (1 - u) * (1 / 2) + u * r
      have hρ_lo : r ≤ ρ := by dsimp [ρ]; nlinarith [hr_le_quarter]
      have hρ_hi : ρ ≤ 1 / 2 := by dsimp [ρ]; nlinarith [hr_le_quarter]
      have hw1 : (ρ, (0 : ℝ)) ∈ openDisk2 1 := by
        show ρ ^ 2 + 0 ^ 2 < 1 ^ 2
        nlinarith [hr_pos]
      have hw_ne : (ρ, (0 : ℝ)) ≠ (0, 0) := by
        intro h0
        have : ρ = 0 := congrArg Prod.fst h0
        linarith [hr_pos]
      exact core_disj τ_new hτ_new_per hτ_new_core hτ_new_inj s t (ρ, 0) hw1 hw_ne
    have h_stage1 : gaussLinking K.curve (fun t => τ_cur (Φ_tr (t, (r, 0)))) = (m : ℝ) := by
      have h_hom := hGauss γ₁ γ₂_1 hγ₁_smooth hγ₁_per hγ₂_1_smooth hγ₂_1_per hγ₂_1_disj
      have h0 : (fun t => γ₂_1 (0, t)) = (fun t => τ_new (t, (1 / 2, 0))) := by
        funext t; dsimp [γ₂_1]; ring_nf
      have h1 : (fun t => γ₂_1 (1, t)) = (fun t => τ_cur (Φ_tr (t, (r, 0)))) := by
        funext t
        dsimp [γ₂_1]
        have hr_eq : (1 - (1 : ℝ)) * (1 / 2) + 1 * r = r := by ring
        rw [hr_eq, (hΦ_tube t (r, 0) hr_mem_δ₁).2]
      change gaussLinking K.curve (fun t => γ₂_1 (1, t)) =
        gaussLinking K.curve (fun t => γ₂_1 (0, t)) at h_hom
      rw [h1, h0, hτ_new_lk] at h_hom
      exact h_hom

    
    let γ₂_2 : ℝ × ℝ → R3 := fun p =>
      τ_cur ((1 - p.1) * (Φ_tr (p.2, (r, 0))).1 + p.1 * p.2,
        ((1 - p.1) * (w_hat (p.2, (r, 0))).1 + p.1 * (r * (V p.2).1),
         (1 - p.1) * (w_hat (p.2, (r, 0))).2 + p.1 * (r * (V p.2).2)))
    have hγ₂_2_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₂_2 := by
      have hΦ_r : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Φ_tr (p.2, (r, 0))) :=
        hΦ_smooth.comp (contDiff_snd.prodMk contDiff_const)
      have hV_p2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => V p.2) :=
        hV_smooth.comp contDiff_snd
      have hθ_u : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => (1 - p.1) * (Φ_tr (p.2, (r, 0))).1 + p.1 * p.2) :=
        (((contDiff_const.sub contDiff_fst).mul (contDiff_fst.comp hΦ_r)).add
          (contDiff_fst.mul contDiff_snd))
      have hw1_u : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => (1 - p.1) * (w_hat (p.2, (r, 0))).1 + p.1 * (r * (V p.2).1)) :=
        (((contDiff_const.sub contDiff_fst).mul (contDiff_fst.comp (contDiff_snd.comp hΦ_r))).add
          (contDiff_fst.mul (contDiff_const.mul (contDiff_fst.comp hV_p2))))
      have hw2_u : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => (1 - p.1) * (w_hat (p.2, (r, 0))).2 + p.1 * (r * (V p.2).2)) :=
        (((contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp (contDiff_snd.comp hΦ_r))).add
          (contDiff_fst.mul (contDiff_const.mul (contDiff_snd.comp hV_p2))))
      exact hτ_cur_smooth.comp (hθ_u.prodMk (hw1_u.prodMk hw2_u))
    have hγ₂_2_per : ∀ u t : ℝ, γ₂_2 (u, t + 2 * Real.pi) = γ₂_2 (u, t) := by
      intro u t
      dsimp [γ₂_2]
      have hθ_sh : (1 - u) * (Φ_tr (t + 2 * Real.pi, (r, 0))).1 + u * (t + 2 * Real.pi) =
          ((1 - u) * (Φ_tr (t, (r, 0))).1 + u * t) + 2 * Real.pi := by
        rw [hΦ_per t (r, 0)]
        ring
      rw [hθ_sh, hw_hat_per t (r, 0), hV_per t, hτ_cur_per]
    have hγ₂_2_disj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁ (u, s) ≠ γ₂_2 (u, t) := by
      intro u ⟨hu0, hu1⟩ s t
      let w_u : ℝ × ℝ :=
        ((1 - u) * (w_hat (t, (r, 0))).1 + u * (r * (V t).1),
         (1 - u) * (w_hat (t, (r, 0))).2 + u * (r * (V t).2))
      have hw_hat_in : (w_hat (t, (r, 0))).1 ^ 2 + (w_hat (t, (r, 0))).2 ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        (hΦ_tube t (r, 0) hr_mem_δ₁).1
      have hrV_norm : (r * (V t).1) ^ 2 + (r * (V t).2) ^ 2 = (r * a t) ^ 2 := by
        have hp := hV_polar t
        have h1 : (V t).1 = a t * Real.cos (α t) := congrArg Prod.fst hp
        have h2 : (V t).2 = a t * Real.sin (α t) := congrArg Prod.snd hp
        calc (r * (V t).1) ^ 2 + (r * (V t).2) ^ 2
            = (r * a t) ^ 2 * (Real.cos (α t) ^ 2 + Real.sin (α t) ^ 2) := by
              rw [h1, h2]; ring
          _ = (r * a t) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hrV_hi : (r * (V t).1) ^ 2 + (r * (V t).2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [hrV_norm]
        have h1 : 0 ≤ r * a t := mul_nonneg (le_of_lt hr_pos) (le_of_lt (ha_pos t))
        have h2 : r * a t ≤ 1 / 4 :=
          le_trans (mul_le_mul_of_nonneg_left (ha_bounds t).2 (le_of_lt hr_pos)) hrM₀_le_quarter
        nlinarith
      have hconv1 : w_u.1 ^ 2 ≤ (1 - u) * (w_hat (t, (r, 0))).1 ^ 2 + u * (r * (V t).1) ^ 2 := by
        have hnn : 0 ≤ (1 - u) * u * ((w_hat (t, (r, 0))).1 - r * (V t).1) ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith) hu0) (sq_nonneg _)
        dsimp [w_u]
        linarith [show ((1 - u) * (w_hat (t, (r, 0))).1 + u * (r * (V t).1)) ^ 2 +
            (1 - u) * u * ((w_hat (t, (r, 0))).1 - r * (V t).1) ^ 2 =
            (1 - u) * (w_hat (t, (r, 0))).1 ^ 2 + u * (r * (V t).1) ^ 2 by ring]
      have hconv2 : w_u.2 ^ 2 ≤ (1 - u) * (w_hat (t, (r, 0))).2 ^ 2 + u * (r * (V t).2) ^ 2 := by
        have hnn : 0 ≤ (1 - u) * u * ((w_hat (t, (r, 0))).2 - r * (V t).2) ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith) hu0) (sq_nonneg _)
        dsimp [w_u]
        linarith [show ((1 - u) * (w_hat (t, (r, 0))).2 + u * (r * (V t).2)) ^ 2 +
            (1 - u) * u * ((w_hat (t, (r, 0))).2 - r * (V t).2) ^ 2 =
            (1 - u) * (w_hat (t, (r, 0))).2 ^ 2 + u * (r * (V t).2) ^ 2 by ring]
      have hwu_in1 : w_u ∈ openDisk2 1 := by
        show w_u.1 ^ 2 + w_u.2 ^ 2 < 1 ^ 2
        nlinarith
      
      let E₁_t := (w_hat (t, (r, 0))).1 - r * (V t).1
      let E₂_t := (w_hat (t, (r, 0))).2 - r * (V t).2
      have hE_sq : E₁_t ^ 2 + E₂_t ^ 2 ≤ (1 / 8) * r ^ 2 * c₀ ^ 2 := h_mvt_rem t
      have h1mu_sq : (1 - u) ^ 2 ≤ 1 := by nlinarith
      have hY_sq : ((1 - u) * E₁_t) ^ 2 + ((1 - u) * E₂_t) ^ 2 ≤ (1 / 8) * r ^ 2 * c₀ ^ 2 := by
        have h1 : ((1 - u) * E₁_t) ^ 2 + ((1 - u) * E₂_t) ^ 2 =
            (1 - u) ^ 2 * (E₁_t ^ 2 + E₂_t ^ 2) := by ring
        rw [h1]
        have hE_nn : 0 ≤ E₁_t ^ 2 + E₂_t ^ 2 := by positivity
        nlinarith
      have hrV_lo : r ^ 2 * c₀ ^ 2 ≤ (r * (V t).1) ^ 2 + (r * (V t).2) ^ 2 := by
        rw [hrV_norm]
        have h1 : 0 ≤ r * c₀ := by positivity
        have h2 : r * c₀ ≤ r * a t :=
          mul_le_mul_of_nonneg_left (ha_bounds t).1 (le_of_lt hr_pos)
        nlinarith
      have hwu_rewrite1 : w_u.1 = r * (V t).1 + (1 - u) * E₁_t := by dsimp [w_u, E₁_t]; ring
      have hwu_rewrite2 : w_u.2 = r * (V t).2 + (1 - u) * E₂_t := by dsimp [w_u, E₂_t]; ring
      have hwu_pos : 0 < w_u.1 ^ 2 + w_u.2 ^ 2 := by
        rw [hwu_rewrite1, hwu_rewrite2]
        have hid : (r * (V t).1 + (1 - u) * E₁_t) ^ 2 + (r * (V t).2 + (1 - u) * E₂_t) ^ 2 =
            (1 / 2) * ((r * (V t).1) ^ 2 + (r * (V t).2) ^ 2) -
              (((1 - u) * E₁_t) ^ 2 + ((1 - u) * E₂_t) ^ 2) +
            (1 / 2) * ((r * (V t).1 + 2 * ((1 - u) * E₁_t)) ^ 2 +
              (r * (V t).2 + 2 * ((1 - u) * E₂_t)) ^ 2) := by ring
        have hrc_pos : 0 < r ^ 2 * c₀ ^ 2 := by positivity
        nlinarith [sq_nonneg (r * (V t).1 + 2 * ((1 - u) * E₁_t)),
                   sq_nonneg (r * (V t).2 + 2 * ((1 - u) * E₂_t))]
      have hwu_ne : w_u ≠ (0, 0) := by
        intro h0
        rw [h0] at hwu_pos
        norm_num at hwu_pos
      exact core_disj τ_cur hτ_cur_per hτ_cur_core hτ_cur_inj s _ w_u hwu_in1 hwu_ne
    have h_stage2 : gaussLinking K.curve
        (fun t => τ_cur (t, ((r * a t) * Real.cos (α t), (r * a t) * Real.sin (α t)))) =
        (m : ℝ) := by
      have h_hom := hGauss γ₁ γ₂_2 hγ₁_smooth hγ₁_per hγ₂_2_smooth hγ₂_2_per hγ₂_2_disj
      have h0 : (fun t => γ₂_2 (0, t)) = (fun t => τ_cur (Φ_tr (t, (r, 0)))) := by
        funext t
        dsimp [γ₂_2, w_hat]
        congr 1
        ext <;> simp
      have h1 : (fun t => γ₂_2 (1, t)) =
          (fun t => τ_cur (t, ((r * a t) * Real.cos (α t), (r * a t) * Real.sin (α t)))) := by
        funext t
        dsimp [γ₂_2]
        have hp := hV_polar t
        have h1' : (V t).1 = a t * Real.cos (α t) := congrArg Prod.fst hp
        have h2' : (V t).2 = a t * Real.sin (α t) := congrArg Prod.snd hp
        congr 1
        ext
        · ring
        · rw [h1']; ring
        · rw [h2']; ring
      change gaussLinking K.curve (fun t => γ₂_2 (1, t)) =
        gaussLinking K.curve (fun t => γ₂_2 (0, t)) at h_hom
      rw [h1, h0, h_stage1] at h_hom
      exact h_hom

    
    let γ₂_3 : ℝ × ℝ → R3 := fun p =>
      let ρ := (1 - p.1) * (r * a p.2) + p.1 * (1 / 2)
      let φ := (1 - p.1) * α p.2 + p.1 * ((k : ℝ) * p.2)
      τ_cur (p.2, (ρ * Real.cos φ, ρ * Real.sin φ))
    have hγ₂_3_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₂_3 := by
      have hρ : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => (1 - p.1) * (r * a p.2) + p.1 * (1 / 2)) :=
        (((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul (ha_smooth.comp contDiff_snd))).add
          (contDiff_fst.mul contDiff_const))
      have hφ : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => (1 - p.1) * α p.2 + p.1 * ((k : ℝ) * p.2)) :=
        (((contDiff_const.sub contDiff_fst).mul (hα_smooth.comp contDiff_snd)).add
          (contDiff_fst.mul (contDiff_const.mul contDiff_snd)))
      exact hτ_cur_smooth.comp (contDiff_snd.prodMk
        ((hρ.mul (Real.contDiff_cos.comp hφ)).prodMk (hρ.mul (Real.contDiff_sin.comp hφ))))
    have hγ₂_3_per : ∀ u t : ℝ, γ₂_3 (u, t + 2 * Real.pi) = γ₂_3 (u, t) := by
      intro u t
      dsimp [γ₂_3]
      have hφ_sh : (1 - u) * α (t + 2 * Real.pi) + u * ((k : ℝ) * (t + 2 * Real.pi)) =
          ((1 - u) * α t + u * ((k : ℝ) * t)) + (k : ℝ) * (2 * Real.pi) := by
        rw [hα_per_k t]
        ring
      rw [ha_per t, hφ_sh, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, hτ_cur_per]
    have hγ₂_3_disj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁ (u, s) ≠ γ₂_3 (u, t) := by
      intro u ⟨hu0, hu1⟩ s t
      let ρ := (1 - u) * (r * a t) + u * (1 / 2)
      let φ := (1 - u) * α t + u * ((k : ℝ) * t)
      have hra_lo : r * c₀ ≤ r * a t :=
        mul_le_mul_of_nonneg_left (ha_bounds t).1 (le_of_lt hr_pos)
      have hra_hi : r * a t ≤ 1 / 4 :=
        le_trans (mul_le_mul_of_nonneg_left (ha_bounds t).2 (le_of_lt hr_pos)) hrM₀_le_quarter
      have hrc_pos : 0 < r * c₀ := by positivity
      have hrc_lt_half : r * c₀ < 1 / 2 := by linarith
      have hρ_lo : r * c₀ ≤ ρ := by dsimp [ρ]; nlinarith
      have hρ_hi : ρ ≤ 1 / 2 := by dsimp [ρ]; nlinarith
      have hnorm : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2 := by
        calc (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2
            = ρ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
          _ = ρ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hw_in1 : (ρ * Real.cos φ, ρ * Real.sin φ) ∈ openDisk2 1 := by
        show (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 < 1 ^ 2
        rw [hnorm]; nlinarith
      have hw_ne : (ρ * Real.cos φ, ρ * Real.sin φ) ≠ (0, 0) := by
        intro h0
        have hx0 : ρ * Real.cos φ = 0 := congrArg Prod.fst h0
        have hy0 : ρ * Real.sin φ = 0 := congrArg Prod.snd h0
        have hsq0 : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = 0 := by
          rw [hx0, hy0]; norm_num
        rw [hnorm] at hsq0
        nlinarith
      exact core_disj τ_cur hτ_cur_per hτ_cur_core hτ_cur_inj s t
        (ρ * Real.cos φ, ρ * Real.sin φ) hw_in1 hw_ne

    have h_hom := hGauss γ₁ γ₂_3 hγ₁_smooth hγ₁_per hγ₂_3_smooth hγ₂_3_per hγ₂_3_disj
    have h0 : (fun t => γ₂_3 (0, t)) =
        (fun t => τ_cur (t, ((r * a t) * Real.cos (α t), (r * a t) * Real.sin (α t)))) := by
      funext t; dsimp [γ₂_3]; simp
    have h1 : (fun t => γ₂_3 (1, t)) =
        (fun t => τ_cur (t, ((1 / 2) * Real.cos ((k : ℝ) * t), (1 / 2) * Real.sin ((k : ℝ) * t)))) := by
      funext t; dsimp [γ₂_3]; simp
    change gaussLinking K.curve (fun t => γ₂_3 (1, t)) =
      gaussLinking K.curve (fun t => γ₂_3 (0, t)) at h_hom
    rw [h1, h0, h_stage2] at h_hom
    exact h_hom

  refine ⟨δ₁, Φ_tr, α, k, hδ₁, hΦ_smooth, hΦ_zero, hΦ_per, hΦ_tube, hα_smooth, hα_per_k, ?_, hLk_m⟩
  intro θ
  exact ⟨hL_det θ, a θ, ha_pos θ, hV_polar θ⟩


theorem rbg_knot_chord_arc_and_taylor2 : ∀ (K : Knot),
      ∃ (v_min c_ch M₁ M₂ M₃ : ℝ),
        0 < v_min ∧ 0 < c_ch ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧
        (∀ t : ℝ, v_min ≤ ‖deriv K.curve t‖ ∧ ‖deriv K.curve t‖ ≤ M₁) ∧
        (∀ t : ℝ, ‖deriv (deriv K.curve) t‖ ≤ M₂) ∧
        (∀ t u : ℝ, ‖K.curve (t + u) - K.curve t‖ ≤ M₁ * |u|) ∧
        (∀ t u : ℝ, ‖deriv K.curve (t + u) - deriv K.curve t‖ ≤ M₂ * |u|) ∧
        (∀ t : ℝ, ∀ h ∈ Set.Icc (-Real.pi) Real.pi, c_ch * |h| ≤ ‖K.curve (t + h) - K.curve t‖) ∧
        (∀ t u : ℝ, ‖K.curve (t + u) - K.curve t - u • deriv K.curve t‖ ≤ M₂ * u ^ 2) ∧
        (∀ t u : ℝ,
          ‖deriv K.curve (t + u) - deriv K.curve t - u • deriv (deriv K.curve) t‖ ≤ M₃ * u ^ 2) :=
by
  have htop_add : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) = ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  have htop_ne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 :=
    WithTop.coe_ne_zero.mpr ENat.top_ne_zero
  have smooth_per_deriv :
      ∀ {g : ℝ → R3},
        ContDiff ℝ (⊤ : ℕ∞) g →
        Function.Periodic g (2 * Real.pi) →
        ContDiff ℝ (⊤ : ℕ∞) (deriv g) ∧ Function.Periodic (deriv g) (2 * Real.pi) := by
    intro g hg hper
    refine ⟨?_, ?_⟩
    · have hg' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) g := by
        rwa [htop_add]
      exact hg'.deriv'
    · intro t
      have hfun : (fun x => g (x + 2 * Real.pi)) = g := funext hper
      have hd := deriv_comp_add_const g (2 * Real.pi) t
      rw [hfun] at hd
      exact hd.symm
  intro K
  let K₀ : ℝ → R3 := K.curve
  let K₁ : ℝ → R3 := deriv K₀
  let K₂ : ℝ → R3 := deriv K₁
  let K₃ : ℝ → R3 := deriv K₂
  have hK₀_smooth : ContDiff ℝ (⊤ : ℕ∞) K₀ := K.smooth
  have hK₀_per : Function.Periodic K₀ (2 * Real.pi) := K.periodic
  obtain ⟨hK₁_smooth, hK₁_per⟩ := smooth_per_deriv hK₀_smooth hK₀_per
  obtain ⟨hK₂_smooth, hK₂_per⟩ := smooth_per_deriv hK₁_smooth hK₁_per
  obtain ⟨hK₃_smooth, hK₃_per⟩ := smooth_per_deriv hK₂_smooth hK₂_per
  have hK₀_diff : Differentiable ℝ K₀ := hK₀_smooth.differentiable htop_ne
  have hK₁_diff : Differentiable ℝ K₁ := hK₁_smooth.differentiable htop_ne
  have hK₂_diff : Differentiable ℝ K₂ := hK₂_smooth.differentiable htop_ne
  have hK₀_cont : Continuous K₀ := hK₀_smooth.continuous
  have hK₁_cont : Continuous K₁ := hK₁_smooth.continuous
  have hK₂_cont : Continuous K₂ := hK₂_smooth.continuous
  have hK₃_cont : Continuous K₃ := hK₃_smooth.continuous
  let I : Set ℝ := Set.Icc 0 (2 * Real.pi)
  have hI_comp : IsCompact I := isCompact_Icc
  have hI_ne : I.Nonempty := ⟨0, ⟨le_rfl, le_of_lt Real.two_pi_pos⟩⟩
  have per_norm_bound :
      ∀ {g : ℝ → R3},
        Continuous g →
        Function.Periodic g (2 * Real.pi) →
        ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ‖g t‖ ≤ M := by
    intro g hg_cont hg_per
    obtain ⟨t_max, _, ht_max⟩ := hI_comp.exists_isMaxOn hI_ne hg_cont.norm.continuousOn
    refine ⟨max 1 ‖g t_max‖, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), ?_⟩
    intro t
    have hnorm_per : Function.Periodic (fun x => ‖g x‖) (2 * Real.pi) := hg_per.comp norm
    obtain ⟨y, hy, hgy⟩ := hnorm_per.exists_mem_Ico₀ Real.two_pi_pos t
    have hy_le : ‖g y‖ ≤ ‖g t_max‖ := isMaxOn_iff.mp ht_max y (Set.Ico_subset_Icc_self hy)
    calc ‖g t‖ = ‖g y‖ := hgy
      _ ≤ ‖g t_max‖ := hy_le
      _ ≤ max 1 ‖g t_max‖ := le_max_right 1 _
  obtain ⟨M₁, hM₁_pos, hK₁_le⟩ := per_norm_bound hK₁_cont hK₁_per
  obtain ⟨M₂, hM₂_pos, hK₂_le⟩ := per_norm_bound hK₂_cont hK₂_per
  obtain ⟨M₃, hM₃_pos, hK₃_le⟩ := per_norm_bound hK₃_cont hK₃_per
  obtain ⟨t_min, _, ht_min⟩ := hI_comp.exists_isMinOn hI_ne hK₁_cont.norm.continuousOn
  let v_min : ℝ := ‖K₁ t_min‖
  have hv_pos : 0 < v_min := norm_pos_iff.mpr (K.immersion t_min)
  have hv_le : ∀ t : ℝ, v_min ≤ ‖K₁ t‖ := by
    intro t
    have hnorm_per : Function.Periodic (fun x => ‖K₁ x‖) (2 * Real.pi) := hK₁_per.comp norm
    obtain ⟨y, hy, hK₁y⟩ := hnorm_per.exists_mem_Ico₀ Real.two_pi_pos t
    have hy_ge : ‖K₁ t_min‖ ≤ ‖K₁ y‖ := isMinOn_iff.mp ht_min y (Set.Ico_subset_Icc_self hy)
    calc v_min = ‖K₁ t_min‖ := rfl
      _ ≤ ‖K₁ y‖ := hy_ge
      _ = ‖K₁ t‖ := hK₁y.symm
  have hv_bd : ∀ t : ℝ, v_min ≤ ‖deriv K.curve t‖ ∧ ‖deriv K.curve t‖ ≤ M₁ :=
    fun t => ⟨hv_le t, hK₁_le t⟩
  have mvt_lip :
      ∀ {g : ℝ → R3} {M : ℝ},
        Differentiable ℝ g →
        (∀ x : ℝ, ‖deriv g x‖ ≤ M) →
        ∀ t u : ℝ, ‖g (t + u) - g t‖ ≤ M * |u| := by
    intro g M hg_diff hM t u
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (s := Set.uIcc t (t + u))
      (fun x _ => hg_diff x)
      (fun x _ => hM x)
      (convex_uIcc t (t + u))
      Set.left_mem_uIcc
      Set.right_mem_uIcc
    simpa only [add_sub_cancel_left, Real.norm_eq_abs] using h
  have hLip0 : ∀ t u : ℝ, ‖K.curve (t + u) - K.curve t‖ ≤ M₁ * |u| :=
    mvt_lip hK₀_diff hK₁_le
  have hLip1 : ∀ t u : ℝ, ‖deriv K.curve (t + u) - deriv K.curve t‖ ≤ M₂ * |u| :=
    mvt_lip hK₁_diff hK₂_le
  have hLip2 : ∀ t u : ℝ, ‖K₂ (t + u) - K₂ t‖ ≤ M₃ * |u| :=
    mvt_lip hK₂_diff hK₃_le
  have mvt_taylor2 :
      ∀ {g : ℝ → R3} {M' : ℝ},
        Differentiable ℝ g →
        0 ≤ M' →
        (∀ t u : ℝ, ‖deriv g (t + u) - deriv g t‖ ≤ M' * |u|) →
        ∀ t u : ℝ, ‖g (t + u) - g t - u • deriv g t‖ ≤ M' * u ^ 2 := by
    intro g M' hg_diff hM'_nn hLip' t u
    let H : ℝ → R3 := fun s => g (t + s) - s • deriv g t
    have hH_hd : ∀ s : ℝ, HasDerivAt H (deriv g (t + s) - deriv g t) s := by
      intro s
      have hd1 : HasDerivAt (fun x : ℝ => g (t + x)) (deriv g (t + s)) s :=
        (hg_diff (t + s)).hasDerivAt.comp_const_add t s
      have hd2 : HasDerivAt (fun x : ℝ => x • deriv g t) (deriv g t) s := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const (deriv g t)
      exact hd1.sub hd2
    have hH_le : ∀ s ∈ Set.uIcc 0 u, ‖deriv H s‖ ≤ M' * |u| := by
      intro s hs
      have hs_abs : |s| ≤ |u| := by
        rcases Set.mem_uIcc.mp hs with ⟨hs0, hsu⟩ | ⟨hsu, hs0⟩
        · rw [abs_of_nonneg hs0, abs_of_nonneg (le_trans hs0 hsu)]
          exact hsu
        · rw [abs_of_nonpos hs0, abs_of_nonpos (le_trans hsu hs0)]
          linarith
      rw [(hH_hd s).deriv]
      exact le_trans (hLip' t s) (mul_le_mul_of_nonneg_left hs_abs hM'_nn)
    have h_mvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (s := Set.uIcc 0 u)
      (fun s _ => (hH_hd s).differentiableAt)
      hH_le
      (convex_uIcc 0 u)
      Set.left_mem_uIcc
      Set.right_mem_uIcc
    have h_lhs_eq : H u - H 0 = g (t + u) - g t - u • deriv g t := by
      dsimp only [H]
      rw [add_zero, zero_smul, sub_zero, sub_right_comm]
    have h_rhs_eq : (M' * |u|) * ‖u - 0‖ = M' * u ^ 2 := by
      rw [sub_zero, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self, ← sq]
    rwa [h_lhs_eq, h_rhs_eq] at h_mvt
  have hTay0 : ∀ t u : ℝ, ‖K.curve (t + u) - K.curve t - u • deriv K.curve t‖ ≤ M₂ * u ^ 2 :=
    mvt_taylor2 hK₀_diff (le_of_lt hM₂_pos) hLip1
  have hTay1 : ∀ t u : ℝ,
      ‖deriv K.curve (t + u) - deriv K.curve t - u • deriv (deriv K.curve) t‖ ≤ M₃ * u ^ 2 :=
    mvt_taylor2 hK₁_diff (le_of_lt hM₃_pos) hLip2
  let δ₀ : ℝ := min (Real.pi / 2) (v_min / (2 * M₂))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (half_pos Real.pi_pos) (div_pos hv_pos (mul_pos zero_lt_two hM₂_pos))
  have hδ₀_lt_pi : δ₀ < Real.pi := by
    have h1 : δ₀ ≤ Real.pi / 2 := min_le_left _ _
    linarith [Real.pi_pos]
  have hM₂_δ₀ : M₂ * δ₀ ≤ v_min / 2 := by
    have h2 : δ₀ ≤ v_min / (2 * M₂) := min_le_right _ _
    calc M₂ * δ₀ ≤ M₂ * (v_min / (2 * M₂)) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hM₂_pos)
      _ = v_min / 2 := by
          have hne : M₂ ≠ 0 := ne_of_gt hM₂_pos
          field_simp [hne]
  let J_far : Set ℝ := Set.Icc (-Real.pi) (-δ₀) ∪ Set.Icc δ₀ Real.pi
  let S_far : Set (ℝ × ℝ) := Set.prod I J_far
  have hS_comp : IsCompact S_far :=
    hI_comp.prod (isCompact_Icc.union isCompact_Icc)
  have hS_ne : S_far.Nonempty :=
    ⟨(0, δ₀), ⟨⟨le_rfl, le_of_lt Real.two_pi_pos⟩, Or.inr ⟨le_rfl, le_of_lt hδ₀_lt_pi⟩⟩⟩
  let F_ch : ℝ × ℝ → ℝ := fun p => ‖K₀ (p.1 + p.2) - K₀ p.1‖
  have hF_cont : Continuous F_ch :=
    ((hK₀_cont.comp (continuous_fst.add continuous_snd)).sub (hK₀_cont.comp continuous_fst)).norm
  obtain ⟨⟨t₀, h₀⟩, ⟨ht₀, hh₀⟩, hp₀_min⟩ := hS_comp.exists_isMinOn hS_ne hF_cont.continuousOn
  let d_min : ℝ := F_ch (t₀, h₀)
  have hd_pos : 0 < d_min := by
    change 0 < ‖K₀ (t₀ + h₀) - K₀ t₀‖
    rw [norm_pos_iff, sub_ne_zero]
    intro hEq0
    have hh₀_bounds : -Real.pi ≤ h₀ ∧ h₀ ≤ Real.pi ∧ h₀ ≠ 0 := by
      rcases hh₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by linarith, by linarith⟩
      · exact ⟨by linarith, h2, by linarith⟩
    rcases hh₀_bounds with ⟨hh₀_lo, hh₀_hi, hh₀_ne⟩
    have hex_t₁ : ∃ t₁ ∈ Set.Ico 0 (2 * Real.pi), K₀ (t₁ + h₀) = K₀ t₁ := by
      rcases lt_or_eq_of_le ht₀.2 with ht_lt | rfl
      · exact ⟨t₀, ⟨ht₀.1, ht_lt⟩, hEq0⟩
      · refine ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, ?_⟩
        calc K₀ (0 + h₀) = K₀ h₀ := by rw [zero_add]
          _ = K₀ (h₀ + 2 * Real.pi) := (hK₀_per h₀).symm
          _ = K₀ (2 * Real.pi + h₀) := by rw [add_comm]
          _ = K₀ (2 * Real.pi) := hEq0
          _ = K₀ (0 + 2 * Real.pi) := by rw [zero_add]
          _ = K₀ 0 := hK₀_per 0
    obtain ⟨t₁, ht₁, hEq1⟩ := hex_t₁
    rcases lt_or_ge (t₁ + h₀) 0 with h_neg | h_ge0
    · have hs_mem : t₁ + h₀ + 2 * Real.pi ∈ Set.Ico 0 (2 * Real.pi) :=
        ⟨by linarith [ht₁.1, Real.pi_pos], by linarith⟩
      have hKs : K₀ (t₁ + h₀ + 2 * Real.pi) = K₀ t₁ :=
        (hK₀_per (t₁ + h₀)).trans hEq1
      have hs_eq : t₁ + h₀ + 2 * Real.pi = t₁ := K.injOn hs_mem ht₁ hKs
      linarith [Real.pi_pos]
    · rcases lt_or_ge (t₁ + h₀) (2 * Real.pi) with h_lt2pi | h_ge2pi
      · have hs_eq : t₁ + h₀ = t₁ := K.injOn ⟨h_ge0, h_lt2pi⟩ ht₁ hEq1
        exact hh₀_ne (by linarith)
      · have hs_mem : t₁ + h₀ - 2 * Real.pi ∈ Set.Ico 0 (2 * Real.pi) :=
          ⟨by linarith, by linarith [ht₁.2, Real.pi_pos]⟩
        have hKs : K₀ (t₁ + h₀ - 2 * Real.pi) = K₀ t₁ := by
          calc K₀ (t₁ + h₀ - 2 * Real.pi)
            _ = K₀ ((t₁ + h₀ - 2 * Real.pi) + 2 * Real.pi) := (hK₀_per _).symm
            _ = K₀ (t₁ + h₀) := by rw [sub_add_cancel]
            _ = K₀ t₁ := hEq1
        have hs_eq : t₁ + h₀ - 2 * Real.pi = t₁ := K.injOn hs_mem ht₁ hKs
        linarith [Real.pi_pos]
  let c_ch : ℝ := min (v_min / 2) (d_min / Real.pi)
  have hc_pos : 0 < c_ch :=
    lt_min (half_pos hv_pos) (div_pos hd_pos Real.pi_pos)
  have hChord : ∀ t : ℝ, ∀ h ∈ Set.Icc (-Real.pi) Real.pi,
      c_ch * |h| ≤ ‖K.curve (t + h) - K.curve t‖ := by
    intro t h hh
    have h_abs_pi : |h| ≤ Real.pi := abs_le.mpr hh
    rcases le_or_gt |h| δ₀ with h_near | h_far
    · have h_id : h • K₁ t = (K₀ (t + h) - K₀ t) - (K₀ (t + h) - K₀ t - h • K₁ t) := by
        abel
      have h_tri : ‖h • K₁ t‖ ≤ ‖K₀ (t + h) - K₀ t‖ + ‖K₀ (t + h) - K₀ t - h • K₁ t‖ := by
        simpa only [← h_id] using norm_sub_le (K₀ (t + h) - K₀ t) (K₀ (t + h) - K₀ t - h • K₁ t)
      have h_lhs : |h| * v_min ≤ ‖h • K₁ t‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hv_le t) (abs_nonneg h)
      have h_rem1 : ‖K₀ (t + h) - K₀ t - h • K₁ t‖ ≤ M₂ * h ^ 2 := hTay0 t h
      have h_rem2 : M₂ * h ^ 2 ≤ (v_min / 2) * |h| := by
        have hM₂_h : M₂ * |h| ≤ v_min / 2 :=
          le_trans (mul_le_mul_of_nonneg_left h_near (le_of_lt hM₂_pos)) hM₂_δ₀
        calc M₂ * h ^ 2 = (M₂ * |h|) * |h| := by
              rw [mul_assoc, abs_mul_abs_self, ← sq]
          _ ≤ (v_min / 2) * |h| :=
              mul_le_mul_of_nonneg_right hM₂_h (abs_nonneg h)
      have hc_le : c_ch * |h| ≤ (v_min / 2) * |h| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg h)
      linarith
    · have hh_far : h ∈ J_far := by
        rcases le_or_gt h 0 with hh0 | hh0
        · rw [abs_of_nonpos hh0] at h_far
          exact Or.inl ⟨hh.1, by linarith⟩
        · rw [abs_of_pos hh0] at h_far
          exact Or.inr ⟨by linarith, hh.2⟩
      let Φ_h : ℝ → ℝ := fun x => ‖K₀ (x + h) - K₀ x‖
      have hΦ_per : Function.Periodic Φ_h (2 * Real.pi) := by
        intro x
        dsimp only [Φ_h]
        rw [add_right_comm x (2 * Real.pi) h, hK₀_per (x + h), hK₀_per x]
      obtain ⟨y, hy, hΦy⟩ := hΦ_per.exists_mem_Ico₀ Real.two_pi_pos t
      have hy_min : d_min ≤ F_ch (y, h) :=
        isMinOn_iff.mp hp₀_min (y, h) ⟨Set.Ico_subset_Icc_self hy, hh_far⟩
      have hd_le_ch : d_min ≤ ‖K₀ (t + h) - K₀ t‖ := by
        calc d_min ≤ F_ch (y, h) := hy_min
          _ = Φ_h y := rfl
          _ = Φ_h t := hΦy.symm
          _ = ‖K₀ (t + h) - K₀ t‖ := rfl
      calc c_ch * |h| ≤ (d_min / Real.pi) * |h| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg h)
        _ ≤ (d_min / Real.pi) * Real.pi :=
            mul_le_mul_of_nonneg_left h_abs_pi (le_of_lt (div_pos hd_pos Real.pi_pos))
        _ = d_min := div_mul_cancel₀ d_min (ne_of_gt Real.pi_pos)
        _ ≤ ‖K.curve (t + h) - K.curve t‖ := hd_le_ch
  exact ⟨v_min, c_ch, M₁, M₂, M₃, hv_pos, hc_pos, hM₁_pos, hM₂_pos, hM₃_pos,
    hv_bd, hK₂_le, hLip0, hLip1, hChord, hTay0, hTay1⟩


theorem rbg_framed_tube_orthonormal_pushoff_homotopy : RBGGaussHomotopyInv →
    ∀ (K : Knot) (m : ℤ) (τ : ℝ × (ℝ × ℝ) → R3) (c_ch M₂ : ℝ),
      IsFramedTube K m τ →
      0 < c_ch →
      0 < M₂ →
      (∀ t : ℝ, ∀ h ∈ Set.Icc (-Real.pi) Real.pi, c_ch * |h| ≤ ‖K.curve (t + h) - K.curve t‖) →
      (∀ t u : ℝ, ‖K.curve (t + u) - K.curve t - u • deriv K.curve t‖ ≤ M₂ * u ^ 2) →
      ∃ (e₁ e₂ : ℝ → R3) (ρ_hom : ℝ),
        0 < ρ_hom ∧
        ContDiff ℝ (⊤ : ℕ∞) e₁ ∧
        ContDiff ℝ (⊤ : ℕ∞) e₂ ∧
        (∀ t : ℝ, e₁ (t + 2 * Real.pi) = e₁ t ∧ e₂ (t + 2 * Real.pi) = e₂ t) ∧
        (∀ t : ℝ,
          ‖e₁ t‖ = 1 ∧ ‖e₂ t‖ = 1 ∧
          inner ℝ (deriv K.curve t) (e₁ t) = 0 ∧
          inner ℝ (deriv K.curve t) (e₂ t) = 0 ∧
          inner ℝ (e₁ t) (e₂ t) = 0 ∧
          det3Vec (deriv K.curve t) (e₁ t) (e₂ t) = ‖deriv K.curve t‖) ∧
        (∀ (n : ℤ), ∀ ρ ∈ Set.Ioc (0 : ℝ) ρ_hom,
          let γ_push := fun t : ℝ =>
            K.curve t + ρ • (Real.cos ((n : ℝ) * t) • e₁ t + Real.sin ((n : ℝ) * t) • e₂ t)
          (∀ s t : ℝ, K.curve s ≠ γ_push t) ∧
          gaussLinking K.curve
            (fun θ => τ (θ, ((1 / 2) * Real.cos ((n : ℝ) * θ), (1 / 2) * Real.sin ((n : ℝ) * θ)))) =
            gaussLinking K.curve γ_push) :=
by
  intro hGauss K m τ c_ch M₂ hTube hc_pos hM₂_pos hChord hTay0
  rcases hTube with ⟨hτ_smooth, hτ_per, hτ_core, hτ_inj, hτ_det, _⟩

  
  have det3Vec_smul_left : ∀ (r : ℝ) (a b c : R3),
      det3Vec (r • a) b c = r * det3Vec a b c := by
    intro r a b c
    simp only [det3Vec, PiLp.smul_apply, smul_eq_mul]
    ring
  have det3Vec_smul_mid : ∀ (r : ℝ) (a b c : R3),
      det3Vec a (r • b) c = r * det3Vec a b c := by
    intro r a b c
    simp only [det3Vec, PiLp.smul_apply, smul_eq_mul]
    ring
  have det3Vec_sub_smul_self : ∀ (s : ℝ) (a b c : R3),
      det3Vec a (b - s • a) c = det3Vec a b c := by
    intro s a b c
    simp only [det3Vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have inner_crossR3_right : ∀ (a b c : R3),
      inner ℝ c (crossR3 a b) = det3Vec a b c := by
    intro a b c
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [crossR3, BraidClosure.mkR3, det3Vec]
    ring
  have inner_crossR3_self_left : ∀ (a b : R3), inner ℝ a (crossR3 a b) = 0 := by
    intro a b
    rw [inner_crossR3_right]
    simp [det3Vec]
    ring
  have inner_crossR3_self_right : ∀ (a b : R3), inner ℝ b (crossR3 a b) = 0 := by
    intro a b
    rw [inner_crossR3_right]
    simp [det3Vec]
    ring
  have det3Vec_crossR3 : ∀ (a b : R3), det3Vec a b (crossR3 a b) = ‖crossR3 a b‖ ^ 2 := by
    intro a b
    rw [← inner_crossR3_right, real_inner_self_eq_norm_sq]
  have norm_crossR3_sq : ∀ (a b : R3),
      ‖crossR3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
    intro a b
    simp only [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Fin.sum_univ_three,
      Real.norm_eq_abs, sq_abs]
    simp [crossR3, BraidClosure.mkR3]
    ring

  
  let T₀ : ℝ → R3 := deriv K.curve
  have hT₀_smooth : ContDiff ℝ (⊤ : ℕ∞) T₀ := by
    have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    exact (htop ▸ K.smooth).deriv'
  have hT₀_per : ∀ t : ℝ, T₀ (t + 2 * Real.pi) = T₀ t := by
    intro t
    have hfun : (fun s => K.curve (s + 2 * Real.pi)) = K.curve := funext K.periodic
    calc T₀ (t + 2 * Real.pi)
      _ = deriv (fun s => K.curve (s + 2 * Real.pi)) t :=
          (deriv_comp_add_const K.curve (2 * Real.pi) t).symm
      _ = T₀ t := by rw [hfun]

  let L_τ := fderiv ℝ τ
  have hL_smooth : ContDiff ℝ (⊤ : ℕ∞) L_τ := hτ_smooth.fderiv_right (by simp)
  let H_τ := fderiv ℝ L_τ
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) H_τ := hL_smooth.fderiv_right (by simp)

  have hτ_shift : ∀ (k : ℤ) (p : ℝ × (ℝ × ℝ)),
      τ (p + ((k : ℝ) * (2 * Real.pi), (0, 0))) = τ p := by
    intro k p
    have hp : p + ((k : ℝ) * (2 * Real.pi), (0, 0)) = (p.1 + (k : ℝ) * (2 * Real.pi), p.2) := by
      ext <;> simp
    rw [hp]
    have hper : Function.Periodic (fun θ => τ (θ, p.2)) (2 * Real.pi) := fun θ => hτ_per θ p.2
    simpa [add_comm] using hper.int_mul k p.1
  have hL_shift : ∀ (k : ℤ) (p : ℝ × (ℝ × ℝ)),
      L_τ (p + ((k : ℝ) * (2 * Real.pi), (0, 0))) = L_τ p := by
    intro k p
    have hfun : (fun q => τ (q + ((k : ℝ) * (2 * Real.pi), (0, 0)))) = τ :=
      funext (hτ_shift k)
    calc L_τ (p + ((k : ℝ) * (2 * Real.pi), (0, 0)))
      _ = fderiv ℝ (fun q => τ (q + ((k : ℝ) * (2 * Real.pi), (0, 0)))) p :=
          (fderiv_comp_add_right ((k : ℝ) * (2 * Real.pi), (0, 0))).symm
      _ = L_τ p := by rw [hfun]
  have hH_shift : ∀ (k : ℤ) (p : ℝ × (ℝ × ℝ)),
      H_τ (p + ((k : ℝ) * (2 * Real.pi), (0, 0))) = H_τ p := by
    intro k p
    have hfun : (fun q => L_τ (q + ((k : ℝ) * (2 * Real.pi), (0, 0)))) = L_τ :=
      funext (hL_shift k)
    calc H_τ (p + ((k : ℝ) * (2 * Real.pi), (0, 0)))
      _ = fderiv ℝ (fun q => L_τ (q + ((k : ℝ) * (2 * Real.pi), (0, 0)))) p :=
          (fderiv_comp_add_right ((k : ℝ) * (2 * Real.pi), (0, 0))).symm
      _ = H_τ p := by rw [hfun]

  let V₁ : ℝ → R3 := fun t => L_τ (t, (0, 0)) (0, (1, 0))
  let V₂ : ℝ → R3 := fun t => L_τ (t, (0, 0)) (0, (0, 1))
  have hV₁_smooth : ContDiff ℝ (⊤ : ℕ∞) V₁ :=
    (hL_smooth.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hV₂_smooth : ContDiff ℝ (⊤ : ℕ∞) V₂ :=
    (hL_smooth.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hL_per1 : ∀ t : ℝ, L_τ (t + 2 * Real.pi, (0, 0)) = L_τ (t, (0, 0)) := by
    intro t
    have h1 := hL_shift 1 (t, (0, 0))
    have hp : ((t, ((0 : ℝ), (0 : ℝ))) + (((1 : ℤ) : ℝ) * (2 * Real.pi), (0, 0))) =
        (t + 2 * Real.pi, (0, 0)) := by
      ext <;> simp
    rwa [hp] at h1
  have hV₁_per : ∀ t : ℝ, V₁ (t + 2 * Real.pi) = V₁ t :=
    fun t => congrArg (fun L => L (0, (1, 0))) (hL_per1 t)
  have hV₂_per : ∀ t : ℝ, V₂ (t + 2 * Real.pi) = V₂ t :=
    fun t => congrArg (fun L => L (0, (0, 1))) (hL_per1 t)

  have hT₀_eq_L : ∀ t : ℝ, T₀ t = L_τ (t, (0, 0)) (1, (0, 0)) := by
    intro t
    have hdiff : DifferentiableAt ℝ τ (t, (0, 0)) :=
      hτ_smooth.differentiable (by simp) (t, (0, 0))
    have hpath : HasDerivAt (fun θ : ℝ => (θ, ((0 : ℝ), (0 : ℝ)))) (1, (0, 0)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t ((0 : ℝ), (0 : ℝ)))
    have hcomp : HasDerivAt (fun θ : ℝ => τ (θ, (0, 0))) (L_τ (t, (0, 0)) (1, (0, 0))) t :=
      hdiff.hasFDerivAt.comp_hasDerivAt t hpath
    have hfun : (fun θ : ℝ => τ (θ, (0, 0))) = K.curve := funext hτ_core
    rw [hfun] at hcomp
    exact hcomp.deriv
  have h00_disk : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 1 := by
    show (0 : ℝ) ^ 2 + 0 ^ 2 < 1 ^ 2
    norm_num
  have hV_det : ∀ t : ℝ, 0 < det3Vec (T₀ t) (V₁ t) (V₂ t) := by
    intro t
    rw [hT₀_eq_L t]
    exact hτ_det t (0, 0) h00_disk

  have clm_norm_le : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (A : (ℝ × (ℝ × ℝ)) →L[ℝ] Z),
      ‖A‖ ≤ ‖A (1, (0, 0))‖ + ‖A (0, (1, 0))‖ + ‖A (0, (0, 1))‖ := by
    intro Z _ _ A
    refine A.opNorm_le_bound (by positivity) (fun v => ?_)
    have hv : v = v.1 • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
        v.2.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
        v.2.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
      ext <;> simp
    have hAv : A v = v.1 • A (1, (0, 0)) + v.2.1 • A (0, (1, 0)) + v.2.2 • A (0, (0, 1)) := by
      conv_lhs => rw [hv]
      simp only [map_add, map_smul]
    have hv_norm : ‖v‖ = max |v.1| (max |v.2.1| |v.2.2|) := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    have hv1 : |v.1| ≤ ‖v‖ := by rw [hv_norm]; exact le_max_left _ _
    have hv2 : |v.2.1| ≤ ‖v‖ := by rw [hv_norm]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hv3 : |v.2.2| ≤ ‖v‖ := by rw [hv_norm]; exact (le_max_right _ _).trans (le_max_right _ _)
    have htri : ‖A v‖ ≤ |v.1| * ‖A (1, (0, 0))‖ + |v.2.1| * ‖A (0, (1, 0))‖ +
        |v.2.2| * ‖A (0, (0, 1))‖ := by
      rw [hAv]
      calc ‖v.1 • A (1, (0, 0)) + v.2.1 • A (0, (1, 0)) + v.2.2 • A (0, (0, 1))‖
        _ ≤ ‖v.1 • A (1, (0, 0)) + v.2.1 • A (0, (1, 0))‖ + ‖v.2.2 • A (0, (0, 1))‖ :=
            norm_add_le _ _
        _ ≤ ‖v.1 • A (1, (0, 0))‖ + ‖v.2.1 • A (0, (1, 0))‖ + ‖v.2.2 • A (0, (0, 1))‖ :=
            add_le_add_left (norm_add_le _ _) _
        _ = |v.1| * ‖A (1, (0, 0))‖ + |v.2.1| * ‖A (0, (1, 0))‖ +
              |v.2.2| * ‖A (0, (0, 1))‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg (A (1, (0, 0))), norm_nonneg (A (0, (1, 0))), norm_nonneg (A (0, (0, 1)))]

  have hEntry_cont : ∀ (v₁ v₂ : ℝ × (ℝ × ℝ)), Continuous (fun p => ‖H_τ p v₁ v₂‖) := by
    intro v₁ v₂
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p => H_τ p v₁ v₂) :=
      (hH_smooth.clm_apply contDiff_const).clm_apply contDiff_const
    exact h2.continuous.norm
  let b₀ : ℝ × (ℝ × ℝ) := (1, (0, 0))
  let b₁ : ℝ × (ℝ × ℝ) := (0, (1, 0))
  let b₂ : ℝ × (ℝ × ℝ) := (0, (0, 1))
  let Φ_H : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    (‖H_τ p b₀ b₀‖ + ‖H_τ p b₀ b₁‖ + ‖H_τ p b₀ b₂‖) +
    (‖H_τ p b₁ b₀‖ + ‖H_τ p b₁ b₁‖ + ‖H_τ p b₁ b₂‖) +
    (‖H_τ p b₂ b₀‖ + ‖H_τ p b₂ b₁‖ + ‖H_τ p b₂ b₂‖)
  have hΦ_cont : Continuous Φ_H := by
    refine (((hEntry_cont b₀ b₀).add (hEntry_cont b₀ b₁)).add (hEntry_cont b₀ b₂)).add ?_ |>.add ?_
    · exact ((hEntry_cont b₁ b₀).add (hEntry_cont b₁ b₁)).add (hEntry_cont b₁ b₂)
    · exact ((hEntry_cont b₂ b₀).add (hEntry_cont b₂ b₁)).add (hEntry_cont b₂ b₂)
  let K_box : Set (ℝ × (ℝ × ℝ)) :=
    Set.Icc 0 (2 * Real.pi) ×ˢ (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))
  have hK_comp : IsCompact K_box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_ne : K_box.Nonempty :=
    ⟨(0, (0, 0)), ⟨⟨le_rfl, by positivity⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn hK_ne hΦ_cont.continuousOn
  let M_τ : ℝ := max 1 (Φ_H p_max)
  have hMτ_pos : 0 < M_τ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hH_bd : ∀ (s : ℝ) (u : ℝ × ℝ),
      |u.1| ≤ 1 / 2 → |u.2| ≤ 1 / 2 → ‖H_τ (s, u)‖ ≤ M_τ := by
    intro s u hu1 hu2
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let k : ℤ := Int.floor (s / (2 * Real.pi))
    let s₀ : ℝ := s - (k : ℝ) * (2 * Real.pi)
    have hs₀_lo : 0 ≤ s₀ := by
      have hk := (le_div_iff₀ h2pi).mp (Int.floor_le (s / (2 * Real.pi)))
      linarith
    have hs₀_hi : s₀ ≤ 2 * Real.pi := by
      have hk := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s / (2 * Real.pi)))
      linarith
    have hmem : (s₀, u) ∈ K_box :=
      ⟨⟨hs₀_lo, hs₀_hi⟩,
       ⟨by linarith [(abs_le.mp hu1).1], (abs_le.mp hu1).2⟩,
       ⟨by linarith [(abs_le.mp hu2).1], (abs_le.mp hu2).2⟩⟩
    have heq : (s, u) = (s₀, u) + ((k : ℝ) * (2 * Real.pi), (0, 0)) := by
      ext <;> simp [s₀]
    rw [heq, hH_shift k (s₀, u)]
    have hleΦ : ‖H_τ (s₀, u)‖ ≤ Φ_H (s₀, u) := by
      have h0 := clm_norm_le (H_τ (s₀, u))
      have h00 := clm_norm_le (H_τ (s₀, u) b₀)
      have h01 := clm_norm_le (H_τ (s₀, u) b₁)
      have h02 := clm_norm_le (H_τ (s₀, u) b₂)
      dsimp only [Φ_H, b₀, b₁, b₂] at *
      linarith
    exact le_trans hleΦ (le_trans (hp_max hmem) (le_max_right _ _))

  have hTayτ : ∀ (t ρ : ℝ) (w : ℝ × ℝ),
      ρ ∈ Set.Ioc (0 : ℝ) (1 / 2) → |w.1| ≤ ρ → |w.2| ≤ ρ →
      ‖τ (t, w) - K.curve t - (w.1 • V₁ t + w.2 • V₂ t)‖ ≤ M_τ * ρ ^ 2 := by
    intro t ρ w ⟨hρ_pos, hρ_le⟩ hw1 hw2
    let B : Set (ℝ × (ℝ × ℝ)) :=
      Set.Icc t t ×ˢ (Set.Icc (-ρ) ρ ×ˢ Set.Icc (-ρ) ρ)
    have hB_conv : Convex ℝ B :=
      (convex_Icc t t).prod ((convex_Icc (-ρ) ρ).prod (convex_Icc (-ρ) ρ))
    have hx₀ : (t, ((0 : ℝ), (0 : ℝ))) ∈ B :=
      ⟨⟨le_rfl, le_rfl⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hy₀ : (t, w) ∈ B :=
      ⟨⟨le_rfl, le_rfl⟩, abs_le.mp hw1, abs_le.mp hw2⟩
    have hB_norm : ∀ q ∈ B, ‖q - (t, ((0 : ℝ), (0 : ℝ)))‖ ≤ ρ := by
      rintro ⟨s, u₁, u₂⟩ ⟨⟨hs1, hs2⟩, hu1, hu2⟩
      have hs_eq : s = t := le_antisymm hs2 hs1
      simp only [Prod.mk_sub_mk, hs_eq, sub_self, sub_zero, Prod.norm_def, norm_zero,
        Real.norm_eq_abs]
      exact max_le (le_of_lt hρ_pos) (max_le (abs_le.mpr hu1) (abs_le.mpr hu2))
    have hL_diff : Differentiable ℝ L_τ := hL_smooth.differentiable (by simp)
    have hτ_diff : Differentiable ℝ τ := hτ_smooth.differentiable (by simp)
    have hL_lip : ∀ q ∈ B, ‖L_τ q - L_τ (t, (0, 0))‖ ≤ M_τ * ρ := by
      intro q hq
      have h1 : ‖L_τ q - L_τ (t, (0, 0))‖ ≤ M_τ * ‖q - (t, (0, 0))‖ := by
        refine hB_conv.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => hL_diff z) (fun z hz => ?_) hx₀ hq
        rcases hz with ⟨_, hz1, hz2⟩
        exact hH_bd z.1 z.2 (le_trans (abs_le.mpr hz1) hρ_le) (le_trans (abs_le.mpr hz2) hρ_le)
      exact le_trans h1 (mul_le_mul_of_nonneg_left (hB_norm q hq) (le_of_lt hMτ_pos))
    have hTay : ‖τ (t, w) - τ (t, (0, 0)) - (L_τ (t, (0, 0))) ((t, w) - (t, (0, 0)))‖ ≤
        (M_τ * ρ) * ‖(t, w) - (t, (0, 0))‖ :=
      hB_conv.norm_image_sub_le_of_norm_fderiv_le'
        (fun z _ => hτ_diff z) hL_lip hx₀ hy₀
    have hlin : (L_τ (t, (0, 0))) ((t, w) - (t, (0, 0))) = w.1 • V₁ t + w.2 • V₂ t := by
      have hvec : ((t, w) - (t, ((0 : ℝ), (0 : ℝ)))) =
          w.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) + w.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul]
    rw [← hτ_core t, ← hlin]
    calc ‖τ (t, w) - τ (t, (0, 0)) - (L_τ (t, (0, 0))) ((t, w) - (t, (0, 0)))‖
      _ ≤ (M_τ * ρ) * ‖(t, w) - (t, (0, 0))‖ := hTay
      _ ≤ (M_τ * ρ) * ρ := mul_le_mul_of_nonneg_left (hB_norm (t, w) hy₀) (by positivity)
      _ = M_τ * ρ ^ 2 := by ring

  
  have hT₀_ne : ∀ t : ℝ, T₀ t ≠ 0 := K.immersion
  have hT₀_norm_pos : ∀ t : ℝ, 0 < ‖T₀ t‖ := fun t => norm_pos_iff.mpr (hT₀_ne t)
  let u_tan : ℝ → R3 := fun t => ‖T₀ t‖⁻¹ • T₀ t
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u_tan :=
    ((hT₀_smooth.norm ℝ hT₀_ne).inv (fun t => ne_of_gt (hT₀_norm_pos t))).smul hT₀_smooth
  have hu_per : ∀ t : ℝ, u_tan (t + 2 * Real.pi) = u_tan t := by
    intro t
    dsimp only [u_tan]
    rw [hT₀_per t]
  have hu_norm : ∀ t : ℝ, ‖u_tan t‖ = 1 := by
    intro t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hT₀_norm_pos t)),
      inv_mul_cancel₀ (ne_of_gt (hT₀_norm_pos t))]
  have hu_self : ∀ t : ℝ, inner ℝ (u_tan t) (u_tan t) = 1 := by
    intro t
    rw [real_inner_self_eq_norm_sq, hu_norm t]
    norm_num
  have hT₀_eq_u : ∀ t : ℝ, ‖T₀ t‖ • u_tan t = T₀ t := by
    intro t
    dsimp only [u_tan]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hT₀_norm_pos t)), one_smul]

  let w₁ : ℝ → R3 := fun t => V₁ t - inner ℝ (V₁ t) (u_tan t) • u_tan t
  have hw₁_smooth : ContDiff ℝ (⊤ : ℕ∞) w₁ :=
    hV₁_smooth.sub ((hV₁_smooth.inner ℝ hu_smooth).smul hu_smooth)
  have hw₁_per : ∀ t : ℝ, w₁ (t + 2 * Real.pi) = w₁ t := by
    intro t
    dsimp only [w₁]
    rw [hV₁_per t, hu_per t]
  have hw₁_det : ∀ t : ℝ, det3Vec (T₀ t) (w₁ t) (V₂ t) = det3Vec (T₀ t) (V₁ t) (V₂ t) := by
    intro t
    calc det3Vec (T₀ t) (w₁ t) (V₂ t)
      _ = det3Vec (‖T₀ t‖ • u_tan t) (V₁ t - inner ℝ (V₁ t) (u_tan t) • u_tan t) (V₂ t) := by
          rw [hT₀_eq_u t]
      _ = ‖T₀ t‖ * det3Vec (u_tan t) (V₁ t - inner ℝ (V₁ t) (u_tan t) • u_tan t) (V₂ t) :=
          det3Vec_smul_left _ _ _ _
      _ = ‖T₀ t‖ * det3Vec (u_tan t) (V₁ t) (V₂ t) := by
          rw [det3Vec_sub_smul_self]
      _ = det3Vec (‖T₀ t‖ • u_tan t) (V₁ t) (V₂ t) :=
          (det3Vec_smul_left _ _ _ _).symm
      _ = det3Vec (T₀ t) (V₁ t) (V₂ t) := by rw [hT₀_eq_u t]
  have hw₁_ne : ∀ t : ℝ, w₁ t ≠ 0 := by
    intro t h0
    have hpos : 0 < det3Vec (T₀ t) (w₁ t) (V₂ t) := by
      rw [hw₁_det t]
      exact hV_det t
    rw [h0] at hpos
    simp [det3Vec] at hpos
  have hw₁_norm_pos : ∀ t : ℝ, 0 < ‖w₁ t‖ := fun t => norm_pos_iff.mpr (hw₁_ne t)
  have hu_w₁_orth : ∀ t : ℝ, inner ℝ (u_tan t) (w₁ t) = 0 := by
    intro t
    dsimp only [w₁]
    rw [inner_sub_right, inner_smul_right, hu_self t, real_inner_comm (u_tan t) (V₁ t)]
    ring

  let e₁ : ℝ → R3 := fun t => ‖w₁ t‖⁻¹ • w₁ t
  have he₁_smooth : ContDiff ℝ (⊤ : ℕ∞) e₁ :=
    ((hw₁_smooth.norm ℝ hw₁_ne).inv (fun t => ne_of_gt (hw₁_norm_pos t))).smul hw₁_smooth
  have he₁_per : ∀ t : ℝ, e₁ (t + 2 * Real.pi) = e₁ t := by
    intro t
    dsimp only [e₁]
    rw [hw₁_per t]
  have he₁_norm : ∀ t : ℝ, ‖e₁ t‖ = 1 := by
    intro t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw₁_norm_pos t)),
      inv_mul_cancel₀ (ne_of_gt (hw₁_norm_pos t))]
  have he₁_self : ∀ t : ℝ, inner ℝ (e₁ t) (e₁ t) = 1 := by
    intro t
    rw [real_inner_self_eq_norm_sq, he₁_norm t]
    norm_num
  have hw₁_eq_e₁ : ∀ t : ℝ, ‖w₁ t‖ • e₁ t = w₁ t := by
    intro t
    dsimp only [e₁]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hw₁_norm_pos t)), one_smul]
  have hu_e₁_orth : ∀ t : ℝ, inner ℝ (u_tan t) (e₁ t) = 0 := by
    intro t
    dsimp only [e₁]
    rw [inner_smul_right, hu_w₁_orth t, mul_zero]
  have hT₀_e₁_orth : ∀ t : ℝ, inner ℝ (T₀ t) (e₁ t) = 0 := by
    intro t
    rw [← hT₀_eq_u t, inner_smul_left, RCLike.conj_to_real, hu_e₁_orth t, mul_zero]
  have hV₁_decomp : ∀ t : ℝ, V₁ t = ‖w₁ t‖ • e₁ t + inner ℝ (V₁ t) (u_tan t) • u_tan t := by
    intro t
    rw [hw₁_eq_e₁ t]
    dsimp only [w₁]
    abel
  have hV₁_e₁_pos : ∀ t : ℝ, 0 < inner ℝ (V₁ t) (e₁ t) := by
    intro t
    have h1 : inner ℝ (‖w₁ t‖ • e₁ t) (e₁ t) = ‖w₁ t‖ * inner ℝ (e₁ t) (e₁ t) := by
      rw [inner_smul_left, RCLike.conj_to_real]
    have h2 : inner ℝ (inner ℝ (V₁ t) (u_tan t) • u_tan t) (e₁ t) =
        inner ℝ (V₁ t) (u_tan t) * inner ℝ (u_tan t) (e₁ t) := by
      rw [inner_smul_left, RCLike.conj_to_real]
    have h_eq : inner ℝ (V₁ t) (e₁ t) = ‖w₁ t‖ := by
      conv_lhs => rw [hV₁_decomp t]
      rw [inner_add_left, h1, h2, he₁_self t, hu_e₁_orth t]
      ring
    rw [h_eq]
    exact hw₁_norm_pos t

  let e₂ : ℝ → R3 := fun t => crossR3 (u_tan t) (e₁ t)
  have he₂_smooth : ContDiff ℝ (⊤ : ℕ∞) e₂ := by
    have hu_coord := (contDiff_piLp (p := 2)).mp hu_smooth
    have he_coord := (contDiff_piLp (p := 2)).mp he₁_smooth
    refine (contDiff_piLp (p := 2)).mpr (fun i => ?_)
    fin_cases i
    · exact ((hu_coord 1).mul (he_coord 2)).sub ((hu_coord 2).mul (he_coord 1))
    · exact ((hu_coord 2).mul (he_coord 0)).sub ((hu_coord 0).mul (he_coord 2))
    · exact ((hu_coord 0).mul (he_coord 1)).sub ((hu_coord 1).mul (he_coord 0))
  have he₂_per : ∀ t : ℝ, e₂ (t + 2 * Real.pi) = e₂ t := by
    intro t
    dsimp only [e₂]
    rw [hu_per t, he₁_per t]
  have he₂_norm : ∀ t : ℝ, ‖e₂ t‖ = 1 := by
    intro t
    have hsq : ‖e₂ t‖ ^ 2 = 1 := by
      dsimp only [e₂]
      rw [norm_crossR3_sq, hu_norm t, he₁_norm t, hu_e₁_orth t]
      norm_num
    have hnn : 0 ≤ ‖e₂ t‖ := norm_nonneg _
    nlinarith
  have he₂_self : ∀ t : ℝ, inner ℝ (e₂ t) (e₂ t) = 1 := by
    intro t
    rw [real_inner_self_eq_norm_sq, he₂_norm t]
    norm_num
  have hu_e₂_orth : ∀ t : ℝ, inner ℝ (u_tan t) (e₂ t) = 0 :=
    fun t => inner_crossR3_self_left (u_tan t) (e₁ t)
  have hT₀_e₂_orth : ∀ t : ℝ, inner ℝ (T₀ t) (e₂ t) = 0 := by
    intro t
    rw [← hT₀_eq_u t, inner_smul_left, RCLike.conj_to_real, hu_e₂_orth t, mul_zero]
  have he₁_e₂_orth : ∀ t : ℝ, inner ℝ (e₁ t) (e₂ t) = 0 :=
    fun t => inner_crossR3_self_right (u_tan t) (e₁ t)
  have hdet_frame : ∀ t : ℝ, det3Vec (T₀ t) (e₁ t) (e₂ t) = ‖T₀ t‖ := by
    intro t
    calc det3Vec (T₀ t) (e₁ t) (e₂ t)
      _ = det3Vec (‖T₀ t‖ • u_tan t) (e₁ t) (crossR3 (u_tan t) (e₁ t)) := by
          rw [hT₀_eq_u t]
      _ = ‖T₀ t‖ * det3Vec (u_tan t) (e₁ t) (crossR3 (u_tan t) (e₁ t)) :=
          det3Vec_smul_left _ _ _ _
      _ = ‖T₀ t‖ * ‖e₂ t‖ ^ 2 := by rw [det3Vec_crossR3]
      _ = ‖T₀ t‖ := by rw [he₂_norm t]; ring
  have hV₁_e₂_zero : ∀ t : ℝ, inner ℝ (V₁ t) (e₂ t) = 0 := by
    intro t
    have h1 : inner ℝ (‖w₁ t‖ • e₁ t) (e₂ t) = ‖w₁ t‖ * inner ℝ (e₁ t) (e₂ t) := by
      rw [inner_smul_left, RCLike.conj_to_real]
    have h2 : inner ℝ (inner ℝ (V₁ t) (u_tan t) • u_tan t) (e₂ t) =
        inner ℝ (V₁ t) (u_tan t) * inner ℝ (u_tan t) (e₂ t) := by
      rw [inner_smul_left, RCLike.conj_to_real]
    conv_lhs => rw [hV₁_decomp t]
    rw [inner_add_left, h1, h2, he₁_e₂_orth t, hu_e₂_orth t]
    ring
  have hV₂_e₂_pos : ∀ t : ℝ, 0 < inner ℝ (V₂ t) (e₂ t) := by
    intro t
    have h_eq : inner ℝ (V₂ t) (e₂ t) =
        ‖T₀ t‖⁻¹ * (‖w₁ t‖⁻¹ * det3Vec (T₀ t) (V₁ t) (V₂ t)) := by
      dsimp only [e₂]
      rw [inner_crossR3_right]
      dsimp only [u_tan, e₁]
      rw [det3Vec_smul_left, det3Vec_smul_mid, hw₁_det t]
    rw [h_eq]
    exact mul_pos (inv_pos.mpr (hT₀_norm_pos t))
      (mul_pos (inv_pos.mpr (hw₁_norm_pos t)) (hV_det t))

  
  have hShrink : ∀ (n : ℤ), ∀ ρ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      gaussLinking K.curve
        (fun θ => τ (θ, ((1 / 2) * Real.cos ((n : ℝ) * θ), (1 / 2) * Real.sin ((n : ℝ) * θ)))) =
      gaussLinking K.curve
        (fun θ => τ (θ, (ρ * Real.cos ((n : ℝ) * θ), ρ * Real.sin ((n : ℝ) * θ)))) := by
    intro n ρ ⟨hρ_pos, hρ_le⟩
    let γ₁ : ℝ × ℝ → R3 := fun p => K.curve p.2
    let r_fn : ℝ → ℝ := fun σ => (1 - σ) * (1 / 2) + σ * ρ
    let γ₂ : ℝ × ℝ → R3 := fun p =>
      τ (p.2, (r_fn p.1 * Real.cos ((n : ℝ) * p.2), r_fn p.1 * Real.sin ((n : ℝ) * p.2)))
    have hγ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₁ := K.smooth.comp contDiff_snd
    have hγ₁_per : ∀ σ s : ℝ, γ₁ (σ, s + 2 * Real.pi) = γ₁ (σ, s) :=
      fun _ s => K.periodic s
    have hr_p : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => r_fn p.1) :=
      ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)
    have hang_p : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (n : ℝ) * p.2) :=
      contDiff_const.mul contDiff_snd
    have hγ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
      hτ_smooth.comp (contDiff_snd.prodMk ((hr_p.mul hang_p.cos).prodMk (hr_p.mul hang_p.sin)))
    have hγ₂_per : ∀ σ t : ℝ, γ₂ (σ, t + 2 * Real.pi) = γ₂ (σ, t) := by
      intro σ t
      dsimp only [γ₂]
      have hang_eq : (n : ℝ) * (t + 2 * Real.pi) = (n : ℝ) * t + (n : ℝ) * (2 * Real.pi) := by
        ring
      rw [hang_eq, Real.cos_add_int_mul_two_pi ((n : ℝ) * t) n,
        Real.sin_add_int_mul_two_pi ((n : ℝ) * t) n, hτ_per t]
    have hDisj₁ : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁ (σ, s) ≠ γ₂ (σ, t) := by
      intro σ ⟨hσ0, hσ1⟩ s t hcoll
      have hr_lo : ρ ≤ r_fn σ := by dsimp [r_fn]; nlinarith
      have hr_hi : r_fn σ ≤ 1 / 2 := by dsimp [r_fn]; nlinarith
      let w : ℝ × ℝ := (r_fn σ * Real.cos ((n : ℝ) * t), r_fn σ * Real.sin ((n : ℝ) * t))
      have hw_sq : w.1 ^ 2 + w.2 ^ 2 = (r_fn σ) ^ 2 := by
        calc w.1 ^ 2 + w.2 ^ 2
          _ = (r_fn σ) ^ 2 * (Real.cos ((n : ℝ) * t) ^ 2 + Real.sin ((n : ℝ) * t) ^ 2) := by
              dsimp [w]; ring
          _ = (r_fn σ) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = (r_fn σ) ^ 2 := mul_one _
      have hw_disk : w ∈ openDisk2 1 := by
        show w.1 ^ 2 + w.2 ^ 2 < 1 ^ 2
        rw [hw_sq]
        nlinarith
      have hw_ne : w ≠ (0, 0) := by
        intro hw0
        have hsq0 : w.1 ^ 2 + w.2 ^ 2 = 0 := by rw [hw0]; norm_num
        rw [hw_sq] at hsq0
        nlinarith
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let k_s : ℤ := Int.floor (s / (2 * Real.pi))
      let s₀ : ℝ := s - (k_s : ℝ) * (2 * Real.pi)
      have hs₀_mem : s₀ ∈ Set.Ico 0 (2 * Real.pi) := ⟨
        by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (s / (2 * Real.pi)))],
        by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (s / (2 * Real.pi)))]⟩
      let k_t : ℤ := Int.floor (t / (2 * Real.pi))
      let t₀ : ℝ := t - (k_t : ℝ) * (2 * Real.pi)
      have ht₀_mem : t₀ ∈ Set.Ico 0 (2 * Real.pi) := ⟨
        by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi)))],
        by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))]⟩
      have hK_per : Function.Periodic K.curve (2 * Real.pi) := K.periodic
      have hs_eq : K.curve s = τ (s₀, (0, 0)) := by
        rw [hτ_core s₀]
        have hs_decomp : s = s₀ + (k_s : ℝ) * (2 * Real.pi) := by dsimp [s₀]; ring
        conv_lhs => rw [hs_decomp]
        simpa [add_comm] using hK_per.int_mul k_s s₀
      have ht_eq : τ (t, w) = τ (t₀, w) := by
        have ht_decomp : (t, w) = (t₀, w) + ((k_t : ℝ) * (2 * Real.pi), (0, 0)) := by
          ext <;> simp [t₀]
        rw [ht_decomp, hτ_shift k_t (t₀, w)]
      have hτ_eq : τ (s₀, (0, 0)) = τ (t₀, w) := by
        rw [← hs_eq, ← ht_eq]
        exact hcoll
      have hinj := hτ_inj ⟨hs₀_mem, h00_disk⟩ ⟨ht₀_mem, hw_disk⟩ hτ_eq
      exact hw_ne (Prod.mk.inj hinj).2.symm
    have hEq := (hGauss γ₁ γ₂ hγ₁_smooth hγ₁_per hγ₂_smooth hγ₂_per hDisj₁).symm
    have h0_eq : (fun t => γ₂ (0, t)) =
        (fun θ => τ (θ, ((1 / 2) * Real.cos ((n : ℝ) * θ), (1 / 2) * Real.sin ((n : ℝ) * θ)))) := by
      funext θ
      dsimp only [γ₂, r_fn]
      congr 2
      ring
    have h1_eq : (fun t => γ₂ (1, t)) =
        (fun θ => τ (θ, (ρ * Real.cos ((n : ℝ) * θ), ρ * Real.sin ((n : ℝ) * θ)))) := by
      funext θ
      dsimp only [γ₂, r_fn]
      congr 2
      ring
    simpa only [γ₁, h0_eq, h1_eq] using hEq

  
  let W : ℝ × (ℝ × (ℝ × ℝ)) → R3 := fun p =>
    (1 - p.1) • (p.2.2.1 • V₁ p.2.1 + p.2.2.2 • V₂ p.2.1) +
      p.1 • (p.2.2.1 • e₁ p.2.1 + p.2.2.2 • e₂ p.2.1)
  let Q_sq : ℝ × (ℝ × (ℝ × ℝ)) → ℝ := fun p =>
    (inner ℝ (W p) (e₁ p.2.1)) ^ 2 + (inner ℝ (W p) (e₂ p.2.1)) ^ 2
  have ht_proj : Continuous (fun p : ℝ × (ℝ × (ℝ × ℝ)) => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hw1_proj : Continuous (fun p : ℝ × (ℝ × (ℝ × ℝ)) => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hw2_proj : Continuous (fun p : ℝ × (ℝ × (ℝ × ℝ)) => p.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hW_cont : Continuous W := by
    refine Continuous.add ?_ ?_
    · refine (continuous_const.sub continuous_fst).smul ?_
      exact (hw1_proj.smul (hV₁_smooth.continuous.comp ht_proj)).add
        (hw2_proj.smul (hV₂_smooth.continuous.comp ht_proj))
    · refine continuous_fst.smul ?_
      exact (hw1_proj.smul (he₁_smooth.continuous.comp ht_proj)).add
        (hw2_proj.smul (he₂_smooth.continuous.comp ht_proj))
  have hQ_cont : Continuous Q_sq :=
    ((hW_cont.inner (he₁_smooth.continuous.comp ht_proj)).pow 2).add
      ((hW_cont.inner (he₂_smooth.continuous.comp ht_proj)).pow 2)
  have hW_norm_cont : Continuous (fun p => ‖W p‖) := hW_cont.norm

  have hCircle_comp : IsCompact circle1 := by
    refine IsCompact.of_isClosed_subset
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
      (isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const) ?_
    intro ω hω
    have hω_sq : ω.1 ^ 2 + ω.2 ^ 2 = 1 := hω
    exact ⟨⟨by nlinarith [sq_nonneg ω.2], by nlinarith [sq_nonneg ω.2]⟩,
           ⟨by nlinarith [sq_nonneg ω.1], by nlinarith [sq_nonneg ω.1]⟩⟩
  let S_dom : Set (ℝ × (ℝ × (ℝ × ℝ))) :=
    Set.Icc 0 1 ×ˢ (Set.Icc 0 (2 * Real.pi) ×ˢ circle1)
  have hS_comp : IsCompact S_dom :=
    isCompact_Icc.prod (isCompact_Icc.prod hCircle_comp)
  have hS_ne : S_dom.Nonempty :=
    ⟨(0, (0, (1, 0))), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by positivity⟩, by show (1 : ℝ) ^ 2 + 0 ^ 2 = 1; norm_num⟩⟩

  have hQ_pos_on : ∀ p ∈ S_dom, 0 < Q_sq p := by
    rintro ⟨σ, t, ω₁, ω₂⟩ ⟨⟨hσ0, hσ1⟩, _, hω⟩
    change 0 ≤ σ at hσ0
    change σ ≤ 1 at hσ1
    have hω_sq : ω₁ ^ 2 + ω₂ ^ 2 = 1 := hω
    have h21 : inner ℝ (e₂ t) (e₁ t) = 0 := by rw [real_inner_comm, he₁_e₂_orth t]
    have hW_e₂ : inner ℝ (W (σ, (t, (ω₁, ω₂)))) (e₂ t) =
        ((1 - σ) * inner ℝ (V₂ t) (e₂ t) + σ) * ω₂ := by
      dsimp only [W]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        hV₁_e₂_zero t, he₁_e₂_orth t, he₂_self t]
      ring
    have hW_e₁ : inner ℝ (W (σ, (t, (ω₁, ω₂)))) (e₁ t) =
        ((1 - σ) * inner ℝ (V₁ t) (e₁ t) + σ) * ω₁ +
          (1 - σ) * inner ℝ (V₂ t) (e₁ t) * ω₂ := by
      dsimp only [W]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        he₁_self t, h21]
      ring
    have hQ_nn : 0 ≤ Q_sq (σ, (t, (ω₁, ω₂))) := by
      dsimp only [Q_sq]
      positivity
    by_contra hnot
    have hQ0 : Q_sq (σ, (t, (ω₁, ω₂))) = 0 := le_antisymm (not_lt.mp hnot) hQ_nn
    dsimp only [Q_sq] at hQ0
    have hsq1 : inner ℝ (W (σ, (t, (ω₁, ω₂)))) (e₁ t) = 0 := by
      nlinarith [sq_nonneg (inner ℝ (W (σ, (t, (ω₁, ω₂)))) (e₁ t)),
        sq_nonneg (inner ℝ (W (σ, (t, (ω₁, ω₂)))) (e₂ t))]
    have hsq2 : inner ℝ (W (σ, (t, (ω₁, ω₂)))) (e₂ t) = 0 := by
      nlinarith [sq_nonneg (inner ℝ (W (σ, (t, (ω₁, ω₂)))) (e₁ t)),
        sq_nonneg (inner ℝ (W (σ, (t, (ω₁, ω₂)))) (e₂ t))]
    rw [hW_e₂] at hsq2
    rw [hW_e₁] at hsq1
    have hc2_pos : 0 < (1 - σ) * inner ℝ (V₂ t) (e₂ t) + σ := by
      rcases eq_or_lt_of_le hσ0 with rfl | hσ_pos
      · simpa using hV₂_e₂_pos t
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (by linarith) (le_of_lt (hV₂_e₂_pos t))) hσ_pos
    have hω₂0 : ω₂ = 0 := by nlinarith
    rw [hω₂0] at hsq1
    have hc1_pos : 0 < (1 - σ) * inner ℝ (V₁ t) (e₁ t) + σ := by
      rcases eq_or_lt_of_le hσ0 with rfl | hσ_pos
      · simpa using hV₁_e₁_pos t
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (by linarith) (le_of_lt (hV₁_e₁_pos t))) hσ_pos
    have hω₁0 : ω₁ = 0 := by nlinarith
    nlinarith

  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hS_comp.exists_isMinOn hS_ne hQ_cont.continuousOn
  let η_sq : ℝ := Q_sq p_min
  have hη_pos : 0 < η_sq := hQ_pos_on p_min hp_min_mem

  obtain ⟨p_maxW, _, hp_maxW⟩ := hS_comp.exists_isMaxOn hS_ne hW_norm_cont.continuousOn
  let M_W : ℝ := max 1 ‖W p_maxW‖
  have hMW_pos : 0 < M_W := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

  have hW_per : ∀ (σ : ℝ) (ω : ℝ × ℝ),
      Function.Periodic (fun t => W (σ, (t, ω))) (2 * Real.pi) := by
    intro σ ω t
    dsimp only [W]
    rw [hV₁_per t, hV₂_per t, he₁_per t, he₂_per t]
  have hQ_per : ∀ (σ : ℝ) (ω : ℝ × ℝ),
      Function.Periodic (fun t => Q_sq (σ, (t, ω))) (2 * Real.pi) := by
    intro σ ω t
    have hWp : W (σ, (t + 2 * Real.pi, ω)) = W (σ, (t, ω)) := hW_per σ ω t
    dsimp only [Q_sq]
    rw [hWp, he₁_per t, he₂_per t]

  have hQW_global : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ (t : ℝ), ∀ ω ∈ circle1,
      η_sq ≤ Q_sq (σ, (t, ω)) ∧ ‖W (σ, (t, ω))‖ ≤ M_W := by
    intro σ hσ t ω hω
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let k : ℤ := Int.floor (t / (2 * Real.pi))
    let t₀ : ℝ := t - (k : ℝ) * (2 * Real.pi)
    have ht₀_Icc : t₀ ∈ Set.Icc 0 (2 * Real.pi) := ⟨
      by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (t / (2 * Real.pi)))],
      by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))]⟩
    have hmem : (σ, (t₀, ω)) ∈ S_dom := ⟨hσ, ht₀_Icc, hω⟩
    have ht_decomp : t = t₀ + (k : ℝ) * (2 * Real.pi) := by dsimp [t₀]; ring
    have hW_eq : W (σ, (t, ω)) = W (σ, (t₀, ω)) := by
      conv_lhs => rw [ht_decomp]
      simpa [add_comm] using (hW_per σ ω).int_mul k t₀
    have hQ_eq : Q_sq (σ, (t, ω)) = Q_sq (σ, (t₀, ω)) := by
      conv_lhs => rw [ht_decomp]
      simpa [add_comm] using (hQ_per σ ω).int_mul k t₀
    rw [hQ_eq, hW_eq]
    exact ⟨hp_min hmem, le_trans (hp_maxW hmem) (le_max_right _ _)⟩

  let C_h : ℝ := (M_W + M_τ) / c_ch
  have hCh_pos : 0 < C_h := by positivity
  let B_err : ℝ := M₂ * C_h ^ 2 + M_τ + 1
  have hBerr_pos : 0 < B_err := by positivity
  let ρ_hom : ℝ := min (1 / 2) (η_sq / (2 * (B_err ^ 2 + η_sq)))
  have hρ_hom_pos : 0 < ρ_hom := lt_min (by norm_num) (by positivity)
  have hρ_hom_le_half : ρ_hom ≤ 1 / 2 := min_le_left _ _

  have hBessel : ∀ (Z : R3) (t : ℝ),
      (inner ℝ Z (e₁ t)) ^ 2 + (inner ℝ Z (e₂ t)) ^ 2 ≤ ‖Z‖ ^ 2 := by
    intro Z t
    have h21 : inner ℝ (e₂ t) (e₁ t) = 0 := by rw [real_inner_comm, he₁_e₂_orth t]
    have h0 : 0 ≤ ‖Z - inner ℝ Z (e₁ t) • e₁ t - inner ℝ Z (e₂ t) • e₂ t‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at h0
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he₁_self t, he₂_self t, he₁_e₂_orth t, h21] at h0
    rw [real_inner_comm Z (e₁ t), real_inner_comm Z (e₂ t), real_inner_self_eq_norm_sq] at h0
    nlinarith

  have hNoColl : ∀ ρ ∈ Set.Ioc (0 : ℝ) ρ_hom, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      ∀ (s t : ℝ), ∀ ω ∈ circle1,
      (1 - σ) • τ (t, (ρ * ω.1, ρ * ω.2)) +
        σ • (K.curve t + ρ • (ω.1 • e₁ t + ω.2 • e₂ t)) ≠ K.curve s := by
    intro ρ ⟨hρ_pos, hρ_le⟩ σ ⟨hσ0, hσ1⟩ s t ω hω hcoll
    have hρ_le_half : ρ ≤ 1 / 2 := le_trans hρ_le hρ_hom_le_half
    have hρ_sq_le : ρ ^ 2 ≤ ρ := by nlinarith
    have hρ_le_eta : ρ ≤ η_sq / (2 * (B_err ^ 2 + η_sq)) :=
      le_trans hρ_le (min_le_right _ _)
    have hden_pos : 0 < 2 * (B_err ^ 2 + η_sq) := by positivity
    have hρ_eta_mul : 2 * (B_err ^ 2 + η_sq) * ρ ≤ η_sq := by
      have := (le_div_iff₀ hden_pos).mp hρ_le_eta
      linarith
    have hBerr_ρ_lt : B_err ^ 2 * ρ ^ 2 < η_sq := by
      nlinarith [sq_pos_of_pos hBerr_pos]

    have hω_sq : ω.1 ^ 2 + ω.2 ^ 2 = 1 := hω
    have hω1_abs : |ω.1| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg ω.2], by nlinarith [sq_nonneg ω.2]⟩
    have hω2_abs : |ω.2| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg ω.1], by nlinarith [sq_nonneg ω.1]⟩
    have hρω1 : |ρ * ω.1| ≤ ρ := by
      rw [abs_mul, abs_of_pos hρ_pos]
      nlinarith
    have hρω2 : |ρ * ω.2| ≤ ρ := by
      rw [abs_mul, abs_of_pos hρ_pos]
      nlinarith
    let R_τ : R3 :=
      τ (t, (ρ * ω.1, ρ * ω.2)) - K.curve t - ((ρ * ω.1) • V₁ t + (ρ * ω.2) • V₂ t)
    have hRτ_bd : ‖R_τ‖ ≤ M_τ * ρ ^ 2 :=
      hTayτ t ρ (ρ * ω.1, ρ * ω.2) ⟨hρ_pos, hρ_le_half⟩ hρω1 hρω2

    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m_h : ℤ := Int.floor ((s - t + Real.pi) / (2 * Real.pi))
    let h : ℝ := (s - t) - (m_h : ℝ) * (2 * Real.pi)
    have hh_Icc : h ∈ Set.Icc (-Real.pi) Real.pi := ⟨
      by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((s - t + Real.pi) / (2 * Real.pi)))],
      by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((s - t + Real.pi) / (2 * Real.pi)))]⟩
    have hK_per : Function.Periodic K.curve (2 * Real.pi) := K.periodic
    have hK_th : K.curve (t + h) = K.curve s := by
      have hs_decomp : s = (t + h) + (m_h : ℝ) * (2 * Real.pi) := by dsimp [h]; ring
      have hper_m : K.curve ((t + h) + (m_h : ℝ) * (2 * Real.pi)) = K.curve (t + h) := by
        simpa [add_comm] using hK_per.int_mul m_h (t + h)
      rw [hs_decomp, hper_m]

    have hdiff_eq : K.curve (t + h) - K.curve t =
        ρ • W (σ, (t, ω)) + (1 - σ) • R_τ := by
      rw [hK_th, ← hcoll]
      dsimp only [W, R_τ]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    obtain ⟨hQ_lo, hW_hi⟩ := hQW_global σ ⟨hσ0, hσ1⟩ t ω hω
    have h_ch_ineq : c_ch * |h| ≤ (M_W + M_τ) * ρ := by
      calc c_ch * |h|
        _ ≤ ‖K.curve (t + h) - K.curve t‖ := hChord t h hh_Icc
        _ = ‖ρ • W (σ, (t, ω)) + (1 - σ) • R_τ‖ := by rw [hdiff_eq]
        _ ≤ ‖ρ • W (σ, (t, ω))‖ + ‖(1 - σ) • R_τ‖ := norm_add_le _ _
        _ = ρ * ‖W (σ, (t, ω))‖ + (1 - σ) * ‖R_τ‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos hρ_pos, abs_of_nonneg (by linarith)]
        _ ≤ ρ * M_W + 1 * (M_τ * ρ ^ 2) := by
            refine add_le_add (mul_le_mul_of_nonneg_left hW_hi (le_of_lt hρ_pos)) ?_
            exact mul_le_mul (by linarith) hRτ_bd (norm_nonneg _) zero_le_one
        _ ≤ (M_W + M_τ) * ρ := by nlinarith
    have hh_abs : |h| ≤ C_h * ρ := by
      dsimp only [C_h]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
      linarith
    have hh_sq : h ^ 2 ≤ C_h ^ 2 * ρ ^ 2 := by
      have habs_nn : 0 ≤ |h| := abs_nonneg h
      have hsq_eq : |h| ^ 2 = h ^ 2 := sq_abs h
      nlinarith

    let R_K : R3 := K.curve (t + h) - K.curve t - h • T₀ t
    have hRK_bd : ‖R_K‖ ≤ M₂ * C_h ^ 2 * ρ ^ 2 := by
      calc ‖R_K‖
        _ ≤ M₂ * h ^ 2 := hTay0 t h
        _ ≤ M₂ * (C_h ^ 2 * ρ ^ 2) := mul_le_mul_of_nonneg_left hh_sq (le_of_lt hM₂_pos)
        _ = M₂ * C_h ^ 2 * ρ ^ 2 := by ring
    let Z : R3 := R_K - (1 - σ) • R_τ
    have hZ_alt : Z = ρ • W (σ, (t, ω)) - h • T₀ t := by
      dsimp only [Z, R_K]
      rw [hdiff_eq]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hZ_e₁ : inner ℝ Z (e₁ t) = ρ * inner ℝ (W (σ, (t, ω))) (e₁ t) := by
      rw [hZ_alt, inner_sub_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, hT₀_e₁_orth t]
      ring
    have hZ_e₂ : inner ℝ Z (e₂ t) = ρ * inner ℝ (W (σ, (t, ω))) (e₂ t) := by
      rw [hZ_alt, inner_sub_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, hT₀_e₂_orth t]
      ring
    have hZ_norm_le : ‖Z‖ ≤ B_err * ρ ^ 2 := by
      calc ‖Z‖
        _ ≤ ‖R_K‖ + ‖(1 - σ) • R_τ‖ := norm_sub_le _ _
        _ = ‖R_K‖ + (1 - σ) * ‖R_τ‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        _ ≤ M₂ * C_h ^ 2 * ρ ^ 2 + 1 * (M_τ * ρ ^ 2) := by
            refine add_le_add hRK_bd ?_
            exact mul_le_mul (by linarith) hRτ_bd (norm_nonneg _) zero_le_one
        _ ≤ B_err * ρ ^ 2 := by
            dsimp only [B_err]
            nlinarith
    have hZ_sq_le : ‖Z‖ ^ 2 ≤ ρ ^ 2 * (B_err ^ 2 * ρ ^ 2) := by
      have hZ_nn : 0 ≤ ‖Z‖ := norm_nonneg Z
      nlinarith
    have hZ_lo : ρ ^ 2 * η_sq ≤ (inner ℝ Z (e₁ t)) ^ 2 + (inner ℝ Z (e₂ t)) ^ 2 := by
      rw [hZ_e₁, hZ_e₂]
      calc ρ ^ 2 * η_sq
        _ ≤ ρ ^ 2 * Q_sq (σ, (t, ω)) :=
            mul_le_mul_of_nonneg_left hQ_lo (sq_nonneg ρ)
        _ = (ρ * inner ℝ (W (σ, (t, ω))) (e₁ t)) ^ 2 +
              (ρ * inner ℝ (W (σ, (t, ω))) (e₂ t)) ^ 2 := by
            dsimp only [Q_sq]
            ring
    have h_comb : ρ ^ 2 * η_sq ≤ ρ ^ 2 * (B_err ^ 2 * ρ ^ 2) :=
      le_trans hZ_lo (le_trans (hBessel Z t) hZ_sq_le)
    nlinarith [sq_pos_of_pos hρ_pos]

  
  refine ⟨e₁, e₂, ρ_hom, hρ_hom_pos, he₁_smooth, he₂_smooth,
    fun t => ⟨he₁_per t, he₂_per t⟩,
    fun t => ⟨he₁_norm t, he₂_norm t, hT₀_e₁_orth t, hT₀_e₂_orth t, he₁_e₂_orth t, hdet_frame t⟩,
    ?_⟩
  intro n ρ hρ
  let γ_push : ℝ → R3 := fun t =>
    K.curve t + ρ • (Real.cos ((n : ℝ) * t) • e₁ t + Real.sin ((n : ℝ) * t) • e₂ t)
  have hω_circle : ∀ t : ℝ, (Real.cos ((n : ℝ) * t), Real.sin ((n : ℝ) * t)) ∈ circle1 :=
    fun t => Real.cos_sq_add_sin_sq ((n : ℝ) * t)
  refine ⟨?_, ?_⟩
  · intro s t heq
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine hNoColl ρ hρ 1 h1_mem s t
      (Real.cos ((n : ℝ) * t), Real.sin ((n : ℝ) * t)) (hω_circle t) ?_
    simpa [γ_push] using heq.symm
  · have hρ_half : ρ ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
      ⟨hρ.1, le_trans hρ.2 hρ_hom_le_half⟩
    have hEq1 := hShrink n ρ hρ_half
    let γ₁ : ℝ × ℝ → R3 := fun p => K.curve p.2
    let γ₂ : ℝ × ℝ → R3 := fun p =>
      (1 - p.1) • τ (p.2, (ρ * Real.cos ((n : ℝ) * p.2), ρ * Real.sin ((n : ℝ) * p.2))) +
        p.1 • γ_push p.2
    have hγ₁_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₁ := K.smooth.comp contDiff_snd
    have hγ₁_per : ∀ σ s : ℝ, γ₁ (σ, s + 2 * Real.pi) = γ₁ (σ, s) :=
      fun _ s => K.periodic s
    have hang_t : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (n : ℝ) * t) :=
      contDiff_const.mul contDiff_id
    have hpush_smooth : ContDiff ℝ (⊤ : ℕ∞) γ_push :=
      K.smooth.add ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => ρ)).smul
        ((hang_t.cos.smul he₁_smooth).add (hang_t.sin.smul he₂_smooth)))
    have hang_p : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (n : ℝ) * p.2) :=
      contDiff_const.mul contDiff_snd
    have hτ_part_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => τ (p.2, (ρ * Real.cos ((n : ℝ) * p.2), ρ * Real.sin ((n : ℝ) * p.2)))) :=
      hτ_smooth.comp (contDiff_snd.prodMk
        ((contDiff_const.mul hang_p.cos).prodMk (contDiff_const.mul hang_p.sin)))
    have hγ₂_smooth : ContDiff ℝ (⊤ : ℕ∞) γ₂ :=
      ((contDiff_const.sub contDiff_fst).smul hτ_part_smooth).add
        (contDiff_fst.smul (hpush_smooth.comp contDiff_snd))
    have hγ₂_per : ∀ σ t : ℝ, γ₂ (σ, t + 2 * Real.pi) = γ₂ (σ, t) := by
      intro σ t
      have hang_eq : (n : ℝ) * (t + 2 * Real.pi) = (n : ℝ) * t + (n : ℝ) * (2 * Real.pi) := by
        ring
      dsimp only [γ₂, γ_push]
      rw [hang_eq, Real.cos_add_int_mul_two_pi ((n : ℝ) * t) n,
        Real.sin_add_int_mul_two_pi ((n : ℝ) * t) n, hτ_per t, K.periodic t,
        he₁_per t, he₂_per t]
    have hDisj₂ : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ s t : ℝ, γ₁ (σ, s) ≠ γ₂ (σ, t) := by
      intro σ hσ s t hcoll
      exact hNoColl ρ hρ σ hσ s t
        (Real.cos ((n : ℝ) * t), Real.sin ((n : ℝ) * t)) (hω_circle t) hcoll.symm
    have hEq2 := (hGauss γ₁ γ₂ hγ₁_smooth hγ₁_per hγ₂_smooth hγ₂_per hDisj₂).symm
    have h0_eq : (fun t => γ₂ (0, t)) =
        (fun θ => τ (θ, (ρ * Real.cos ((n : ℝ) * θ), ρ * Real.sin ((n : ℝ) * θ)))) := by
      funext θ
      simp [γ₂]
    have h1_eq : (fun t => γ₂ (1, t)) = γ_push := by
      funext θ
      simp [γ₂]
    have hEq2' : gaussLinking K.curve
        (fun θ => τ (θ, (ρ * Real.cos ((n : ℝ) * θ), ρ * Real.sin ((n : ℝ) * θ)))) =
        gaussLinking K.curve γ_push := by
      simpa only [γ₁, h0_eq, h1_eq] using hEq2
    exact hEq1.trans hEq2'


theorem rbg_gauss_linking_periodic_shift_far_diff : ∀ (K : Knot) (e₁ e₂ : ℝ → R3) (c_ch M₁ : ℝ) (k : ℤ) (δ_c : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) e₁ →
      ContDiff ℝ (⊤ : ℕ∞) e₂ →
      (∀ t : ℝ, e₁ (t + 2 * Real.pi) = e₁ t ∧ e₂ (t + 2 * Real.pi) = e₂ t) →
      (∀ t : ℝ, ‖e₁ t‖ = 1 ∧ ‖e₂ t‖ = 1 ∧ inner ℝ (e₁ t) (e₂ t) = 0) →
      0 < c_ch →
      0 < M₁ →
      (∀ t : ℝ, ‖deriv K.curve t‖ ≤ M₁) →
      (∀ t u : ℝ, ‖K.curve (t + u) - K.curve t‖ ≤ M₁ * |u|) →
      (∀ t : ℝ, ∀ h ∈ Set.Icc (-Real.pi) Real.pi, c_ch * |h| ≤ ‖K.curve (t + h) - K.curve t‖) →
      δ_c ∈ Set.Ioo (0 : ℝ) Real.pi →
      ∃ C_far : ℝ,
        0 < C_far ∧
        ∀ ρ ∈ Set.Ioc (0 : ℝ) (min (1 / 2) (c_ch * δ_c / 2)),
          let γ_push := fun (n : ℤ) (t : ℝ) =>
            K.curve t + ρ • (Real.cos ((n : ℝ) * t) • e₁ t + Real.sin ((n : ℝ) * t) • e₂ t)
          let bsKernel := fun (n : ℤ) (t u : ℝ) =>
            det3Vec (deriv K.curve (t + u)) (deriv (γ_push n) t)
              (K.curve (t + u) - γ_push n t) / ‖K.curve (t + u) - γ_push n t‖ ^ 3
          (∀ s t : ℝ, K.curve s ≠ γ_push k t) →
          (∀ s t : ℝ, K.curve s ≠ γ_push 0 t) →
          |(gaussLinking K.curve (γ_push k) - gaussLinking K.curve (γ_push 0)) -
            ((1 / (4 * Real.pi)) *
              intervalIntegral
                (fun t =>
                  intervalIntegral (fun u => bsKernel k t u) (-δ_c) δ_c MeasureTheory.volume)
                0 (2 * Real.pi) MeasureTheory.volume -
             (1 / (4 * Real.pi)) *
              intervalIntegral
                (fun t =>
                  intervalIntegral (fun u => bsKernel 0 t u) (-δ_c) δ_c MeasureTheory.volume)
                0 (2 * Real.pi) MeasureTheory.volume)| ≤ C_far * ρ :=
by
  intro K e₁ e₂ c_ch M₁ k δ_c he₁ he₂ he_per he_on hc_pos hM₁_pos hv_bd hLip0 hChord hδc
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt h2pi_pos
  have hδc_pos : 0 < δ_c := hδc.1
  have hδc_lt_pi : δ_c < Real.pi := hδc.2

  
  
  
  have h_norm_sq : ∀ u : R3, ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    intro u
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]

  have h_det_le : ∀ a b c : R3, |det3Vec a b c| ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
    intro a b c
    let p0 : ℝ := b 1 * c 2 - b 2 * c 1
    let p1 : ℝ := b 2 * c 0 - b 0 * c 2
    let p2 : ℝ := b 0 * c 1 - b 1 * c 0
    have hid1 : ((a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2) * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) -
        (det3Vec a b c) ^ 2 =
        (a 0 * p1 - a 1 * p0) ^ 2 + (a 1 * p2 - a 2 * p1) ^ 2 + (a 2 * p0 - a 0 * p2) ^ 2 := by
      dsimp [det3Vec, p0, p1, p2]
      ring
    have hid2 : ((b 0) ^ 2 + (b 1) ^ 2 + (b 2) ^ 2) * ((c 0) ^ 2 + (c 1) ^ 2 + (c 2) ^ 2) -
        (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) =
        (b 0 * c 0 + b 1 * c 1 + b 2 * c 2) ^ 2 := by
      dsimp [p0, p1, p2]
      ring
    have hsq1 : (det3Vec a b c) ^ 2 ≤ ‖a‖ ^ 2 * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) := by
      rw [h_norm_sq a]
      nlinarith [sq_nonneg (a 0 * p1 - a 1 * p0),
        sq_nonneg (a 1 * p2 - a 2 * p1), sq_nonneg (a 2 * p0 - a 0 * p2)]
    have hsq2 : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 ≤ ‖b‖ ^ 2 * ‖c‖ ^ 2 := by
      rw [h_norm_sq b, h_norm_sq c]
      nlinarith [sq_nonneg (b 0 * c 0 + b 1 * c 1 + b 2 * c 2)]
    have hsq : (det3Vec a b c) ^ 2 ≤ (‖a‖ * ‖b‖ * ‖c‖) ^ 2 := by
      calc (det3Vec a b c) ^ 2
        _ ≤ ‖a‖ ^ 2 * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) := hsq1
        _ ≤ ‖a‖ ^ 2 * (‖b‖ ^ 2 * ‖c‖ ^ 2) := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg ‖a‖)
        _ = (‖a‖ * ‖b‖ * ‖c‖) ^ 2 := by ring
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (by positivity : 0 ≤ ‖a‖ * ‖b‖ * ‖c‖)] at habs

  have h_det3_cont : ∀ (f₁ f₂ f₃ : ℝ × ℝ → R3),
      Continuous f₁ → Continuous f₂ → Continuous f₃ →
      Continuous (fun p => det3Vec (f₁ p) (f₂ p) (f₃ p)) := by
    intro f₁ f₂ f₃ hf₁ hf₂ hf₃
    have hc : ∀ (f : ℝ × ℝ → R3), Continuous f → ∀ i : Fin 3, Continuous (fun p => f p i) := by
      intro f hf i
      exact (EuclideanSpace.proj i).continuous.comp hf
    dsimp only [det3Vec]
    exact (((hc f₁ hf₁ 0).mul (((hc f₂ hf₂ 1).mul (hc f₃ hf₃ 2)).sub ((hc f₂ hf₂ 2).mul (hc f₃ hf₃ 1)))).sub
      ((hc f₁ hf₁ 1).mul (((hc f₂ hf₂ 0).mul (hc f₃ hf₃ 2)).sub ((hc f₂ hf₂ 2).mul (hc f₃ hf₃ 0))))).add
      ((hc f₁ hf₁ 2).mul (((hc f₂ hf₂ 0).mul (hc f₃ hf₃ 1)).sub ((hc f₂ hf₂ 1).mul (hc f₃ hf₃ 0))))

  
  
  
  have h_near_far : ∀ (γ₁ γ₂ : ℝ → R3),
      ContDiff ℝ (⊤ : ℕ∞) γ₁ →
      ContDiff ℝ (⊤ : ℕ∞) γ₂ →
      (∀ s : ℝ, γ₁ (s + 2 * Real.pi) = γ₁ s) →
      (∀ s t : ℝ, γ₁ s ≠ γ₂ t) →
      let bsK := fun t u : ℝ =>
        det3Vec (deriv γ₁ (t + u)) (deriv γ₂ t) (γ₁ (t + u) - γ₂ t) / ‖γ₁ (t + u) - γ₂ t‖ ^ 3
      Continuous (Function.uncurry bsK) ∧
      gaussLinking γ₁ γ₂ -
        (1 / (4 * Real.pi)) *
          intervalIntegral
            (fun t => intervalIntegral (fun u => bsK t u) (-δ_c) δ_c MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume =
        (1 / (4 * Real.pi)) *
          intervalIntegral
            (fun t =>
              intervalIntegral (fun u => bsK t u) (-Real.pi) (-δ_c) MeasureTheory.volume +
              intervalIntegral (fun u => bsK t u) δ_c Real.pi MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume := by
    intro γ₁ γ₂ hγ₁ hγ₂ hγ₁_per hDisj bsK
    let F : ℝ → ℝ → ℝ := fun s t =>
      det3Vec (deriv γ₁ s) (deriv γ₂ t) (γ₁ s - γ₂ t) / ‖γ₁ s - γ₂ t‖ ^ 3
    have hγ₁'_cont : Continuous (deriv γ₁) := hγ₁.continuous_deriv (by simp)
    have hγ₂'_cont : Continuous (deriv γ₂) := hγ₂.continuous_deriv (by simp)
    have hnum_cont : Continuous (fun p : ℝ × ℝ =>
        det3Vec (deriv γ₁ p.1) (deriv γ₂ p.2) (γ₁ p.1 - γ₂ p.2)) :=
      h_det3_cont (fun p => deriv γ₁ p.1) (fun p => deriv γ₂ p.2) (fun p => γ₁ p.1 - γ₂ p.2)
        (hγ₁'_cont.comp continuous_fst) (hγ₂'_cont.comp continuous_snd)
        ((hγ₁.continuous.comp continuous_fst).sub (hγ₂.continuous.comp continuous_snd))
    have hden_cont : Continuous (fun p : ℝ × ℝ => ‖γ₁ p.1 - γ₂ p.2‖ ^ 3) :=
      (((hγ₁.continuous.comp continuous_fst).sub (hγ₂.continuous.comp continuous_snd)).norm).pow 3
    have hden_ne : ∀ p : ℝ × ℝ, ‖γ₁ p.1 - γ₂ p.2‖ ^ 3 ≠ 0 := by
      intro p
      exact pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hDisj p.1 p.2)))
    have hF_cont : Continuous (Function.uncurry F) := hnum_cont.div hden_cont hden_ne
    have hbsK_cont : Continuous (Function.uncurry bsK) := by
      have heq : Function.uncurry bsK =
          (Function.uncurry F) ∘ (fun p : ℝ × ℝ => (p.1 + p.2, p.1)) := rfl
      rw [heq]
      exact hF_cont.comp ((continuous_fst.add continuous_snd).prodMk continuous_fst)
    refine ⟨hbsK_cont, ?_⟩
    
    let μ_Ioc := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have hF_int : MeasureTheory.Integrable (Function.uncurry F)
        ((MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))).prod μ_Ioc) := by
      dsimp only [μ_Ioc]
      rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
      have hComp : MeasureTheory.IntegrableOn (Function.uncurry F)
          (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
          MeasureTheory.volume :=
        hF_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      refine hComp.mono_set ?_
      rw [Set.uIoc_of_le h2pi]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    have hSwap :
        intervalIntegral
          (fun s => intervalIntegral (fun t => F s t) 0 (2 * Real.pi) MeasureTheory.volume)
          0 (2 * Real.pi) MeasureTheory.volume =
        intervalIntegral
          (fun t => intervalIntegral (fun s => F s t) 0 (2 * Real.pi) MeasureTheory.volume)
          0 (2 * Real.pi) MeasureTheory.volume := by
      have h_in1 : (fun s => intervalIntegral (fun t => F s t) 0 (2 * Real.pi) MeasureTheory.volume) =
          (fun s => ∫ t, F s t ∂μ_Ioc) := by
        funext s
        exact intervalIntegral.integral_of_le h2pi
      rw [h_in1, MeasureTheory.intervalIntegral_integral_swap hF_int,
        ← intervalIntegral.integral_of_le h2pi]
    
    have hγ₁'_per : ∀ s : ℝ, deriv γ₁ (s + 2 * Real.pi) = deriv γ₁ s := by
      intro s
      have hfun : (fun x => γ₁ (x + 2 * Real.pi)) = γ₁ := funext hγ₁_per
      calc deriv γ₁ (s + 2 * Real.pi)
        _ = deriv (fun x => γ₁ (x + 2 * Real.pi)) s := (deriv_comp_add_const γ₁ (2 * Real.pi) s).symm
        _ = deriv γ₁ s := by rw [hfun]
    have hInner_shift : ∀ t : ℝ,
        intervalIntegral (fun s => F s t) 0 (2 * Real.pi) MeasureTheory.volume =
        intervalIntegral (fun u => bsK t u) (-Real.pi) Real.pi MeasureTheory.volume := by
      intro t
      have hp_t : Function.Periodic (fun s => F s t) (2 * Real.pi) := by
        intro s
        dsimp only [F]
        rw [hγ₁'_per s, hγ₁_per s]
      have h1 := (hp_t.intervalIntegral_add_eq (t - Real.pi) 0).symm
      have he1 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
      have he2 : t - Real.pi = t + (-Real.pi) := sub_eq_add_neg t Real.pi
      have he3 : (t - Real.pi) + 2 * Real.pi = t + Real.pi := by ring
      rw [he1, he3, he2] at h1
      rw [h1, ← intervalIntegral.integral_comp_add_left (fun s => F s t) t]
    
    have hInner_split : ∀ t : ℝ,
        intervalIntegral (fun u => bsK t u) (-Real.pi) Real.pi MeasureTheory.volume =
        intervalIntegral (fun u => bsK t u) (-δ_c) δ_c MeasureTheory.volume +
        (intervalIntegral (fun u => bsK t u) (-Real.pi) (-δ_c) MeasureTheory.volume +
         intervalIntegral (fun u => bsK t u) δ_c Real.pi MeasureTheory.volume) := by
      intro t
      have hct : Continuous (fun u => bsK t u) :=
        hbsK_cont.comp (continuous_const.prodMk continuous_id)
      have h_adj1 := (intervalIntegral.integral_add_adjacent_intervals
        (hct.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (-δ_c))
        (hct.intervalIntegrable (μ := MeasureTheory.volume) (-δ_c) Real.pi)).symm
      have h_adj2 := (intervalIntegral.integral_add_adjacent_intervals
        (hct.intervalIntegrable (μ := MeasureTheory.volume) (-δ_c) δ_c)
        (hct.intervalIntegrable (μ := MeasureTheory.volume) δ_c Real.pi)).symm
      rw [h_adj1, h_adj2]
      ring
    
    have hp_cont : ∀ a b : ℝ,
        Continuous (fun t => intervalIntegral (fun u => bsK t u) a b MeasureTheory.volume) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hbsK_cont
    have hInt_near : IntervalIntegrable
        (fun t => intervalIntegral (fun u => bsK t u) (-δ_c) δ_c MeasureTheory.volume)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hp_cont (-δ_c) δ_c).intervalIntegrable 0 (2 * Real.pi)
    have hInt_far : IntervalIntegrable
        (fun t =>
          intervalIntegral (fun u => bsK t u) (-Real.pi) (-δ_c) MeasureTheory.volume +
          intervalIntegral (fun u => bsK t u) δ_c Real.pi MeasureTheory.volume)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hp_cont (-Real.pi) (-δ_c)).add (hp_cont δ_c Real.pi)).intervalIntegrable 0 (2 * Real.pi)
    have hGauss_eq : gaussLinking γ₁ γ₂ =
        (1 / (4 * Real.pi)) *
          intervalIntegral
            (fun t =>
              intervalIntegral (fun u => bsK t u) (-δ_c) δ_c MeasureTheory.volume +
              (intervalIntegral (fun u => bsK t u) (-Real.pi) (-δ_c) MeasureTheory.volume +
               intervalIntegral (fun u => bsK t u) δ_c Real.pi MeasureTheory.volume))
            0 (2 * Real.pi) MeasureTheory.volume := by
      unfold gaussLinking
      change (1 / (4 * Real.pi)) *
        intervalIntegral
          (fun s => intervalIntegral (fun t => F s t) 0 (2 * Real.pi) MeasureTheory.volume)
          0 (2 * Real.pi) MeasureTheory.volume = _
      rw [hSwap]
      congr 1
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      rw [hInner_shift t, hInner_split t]
    rw [hGauss_eq, intervalIntegral.integral_add hInt_near hInt_far]
    ring

  
  
  
  have he₁'_per : Function.Periodic (deriv e₁) (2 * Real.pi) := by
    intro t
    have hfun : (fun x => e₁ (x + 2 * Real.pi)) = e₁ := funext (fun x => (he_per x).1)
    calc deriv e₁ (t + 2 * Real.pi)
      _ = deriv (fun x => e₁ (x + 2 * Real.pi)) t := (deriv_comp_add_const e₁ (2 * Real.pi) t).symm
      _ = deriv e₁ t := by rw [hfun]
  have he₂'_per : Function.Periodic (deriv e₂) (2 * Real.pi) := by
    intro t
    have hfun : (fun x => e₂ (x + 2 * Real.pi)) = e₂ := funext (fun x => (he_per x).2)
    calc deriv e₂ (t + 2 * Real.pi)
      _ = deriv (fun x => e₂ (x + 2 * Real.pi)) t := (deriv_comp_add_const e₂ (2 * Real.pi) t).symm
      _ = deriv e₂ t := by rw [hfun]
  let g_fr : ℝ → ℝ := fun t => max ‖deriv e₁ t‖ ‖deriv e₂ t‖
  have hg_cont : Continuous g_fr :=
    ((he₁.continuous_deriv (by simp)).norm).max ((he₂.continuous_deriv (by simp)).norm)
  have hg_per : Function.Periodic g_fr (2 * Real.pi) := by
    intro t
    dsimp only [g_fr]
    rw [he₁'_per t, he₂'_per t]
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, h2pi⟩ hg_cont.continuousOn
  let M_e' : ℝ := max 1 (g_fr t_max)
  have hMe'_pos : 0 < M_e' := lt_of_lt_of_le zero_lt_one (le_max_left 1 (g_fr t_max))
  have h_e'_bd : ∀ t : ℝ, ‖deriv e₁ t‖ ≤ M_e' ∧ ‖deriv e₂ t‖ ≤ M_e' := by
    intro t
    obtain ⟨y, hy_mem, hgy⟩ := hg_per.exists_mem_Ico₀ h2pi_pos t
    have hg_le : g_fr t ≤ M_e' := by
      rw [hgy]
      exact le_trans (ht_max (Set.Ico_subset_Icc_self hy_mem)) (le_max_right 1 (g_fr t_max))
    exact ⟨le_trans (le_max_left _ _) hg_le, le_trans (le_max_right _ _) hg_le⟩

  have h_unit_comb : ∀ (a b t : ℝ), a ^ 2 + b ^ 2 = 1 → ‖a • e₁ t + b • e₂ t‖ = 1 := by
    intro a b t hab
    obtain ⟨hn1, hn2, horth⟩ := he_on t
    have h_sq : ‖a • e₁ t + b • e₂ t‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hn1, hn2]
      rw [real_inner_comm (e₁ t) (e₂ t), horth]
      nlinarith [hab]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h_sq

  have h_push_reg : ∀ (n : ℤ) (ρ : ℝ),
      let N_vec := fun t : ℝ => Real.cos ((n : ℝ) * t) • e₁ t + Real.sin ((n : ℝ) * t) • e₂ t
      let γ_p := fun t : ℝ => K.curve t + ρ • N_vec t
      ContDiff ℝ (⊤ : ℕ∞) γ_p ∧
      (∀ t : ℝ, ‖N_vec t‖ = 1) ∧
      (∀ t : ℝ, ‖deriv γ_p t - deriv K.curve t‖ ≤ |ρ| * (|(n : ℝ)| + 2 * M_e')) := by
    intro n ρ N_vec γ_p
    have h_lin_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (n : ℝ) * t) :=
      contDiff_const.mul contDiff_id
    have hN_smooth : ContDiff ℝ (⊤ : ℕ∞) N_vec :=
      ((Real.contDiff_cos.comp h_lin_smooth).smul he₁).add
        ((Real.contDiff_sin.comp h_lin_smooth).smul he₂)
    have hγp_smooth : ContDiff ℝ (⊤ : ℕ∞) γ_p :=
      K.smooth.add (((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => ρ))).smul hN_smooth)
    have hN_norm : ∀ t : ℝ, ‖N_vec t‖ = 1 := by
      intro t
      exact h_unit_comb (Real.cos ((n : ℝ) * t)) (Real.sin ((n : ℝ) * t)) t
        (Real.cos_sq_add_sin_sq ((n : ℝ) * t))
    refine ⟨hγp_smooth, hN_norm, ?_⟩
    intro t
    have h_lin_d : HasDerivAt (fun s : ℝ => (n : ℝ) * s) (n : ℝ) t := by
      have hd := (hasDerivAt_id' t).const_mul (n : ℝ)
      rwa [mul_one] at hd
    have h_cos_d : HasDerivAt (fun s : ℝ => Real.cos ((n : ℝ) * s))
        (-Real.sin ((n : ℝ) * t) * (n : ℝ)) t :=
      (Real.hasDerivAt_cos ((n : ℝ) * t)).comp t h_lin_d
    have h_sin_d : HasDerivAt (fun s : ℝ => Real.sin ((n : ℝ) * s))
        (Real.cos ((n : ℝ) * t) * (n : ℝ)) t :=
      (Real.hasDerivAt_sin ((n : ℝ) * t)).comp t h_lin_d
    have he₁_d : HasDerivAt e₁ (deriv e₁ t) t := (he₁.differentiable (by simp) t).hasDerivAt
    have he₂_d : HasDerivAt e₂ (deriv e₂ t) t := (he₂.differentiable (by simp) t).hasDerivAt
    have hK_d : HasDerivAt K.curve (deriv K.curve t) t :=
      (K.smooth.differentiable (by simp) t).hasDerivAt
    have hN_d : HasDerivAt N_vec
        ((Real.cos ((n : ℝ) * t) • deriv e₁ t + (-Real.sin ((n : ℝ) * t) * (n : ℝ)) • e₁ t) +
         (Real.sin ((n : ℝ) * t) • deriv e₂ t + (Real.cos ((n : ℝ) * t) * (n : ℝ)) • e₂ t)) t :=
      (h_cos_d.smul he₁_d).add (h_sin_d.smul he₂_d)
    have hγp_d : HasDerivAt γ_p
        (deriv K.curve t + ρ •
          ((Real.cos ((n : ℝ) * t) • deriv e₁ t + (-Real.sin ((n : ℝ) * t) * (n : ℝ)) • e₁ t) +
           (Real.sin ((n : ℝ) * t) • deriv e₂ t + (Real.cos ((n : ℝ) * t) * (n : ℝ)) • e₂ t))) t :=
      hK_d.add (hN_d.const_smul ρ)
    let N_perp : R3 := (-Real.sin ((n : ℝ) * t)) • e₁ t + Real.cos ((n : ℝ) * t) • e₂ t
    have hNperp_norm : ‖N_perp‖ = 1 := by
      apply h_unit_comb (-Real.sin ((n : ℝ) * t)) (Real.cos ((n : ℝ) * t)) t
      have hcs := Real.cos_sq_add_sin_sq ((n : ℝ) * t)
      linarith [show (-Real.sin ((n : ℝ) * t)) ^ 2 = Real.sin ((n : ℝ) * t) ^ 2 by ring]
    have h_rearr :
        (Real.cos ((n : ℝ) * t) • deriv e₁ t + (-Real.sin ((n : ℝ) * t) * (n : ℝ)) • e₁ t) +
        (Real.sin ((n : ℝ) * t) • deriv e₂ t + (Real.cos ((n : ℝ) * t) * (n : ℝ)) • e₂ t) =
        (n : ℝ) • N_perp + Real.cos ((n : ℝ) * t) • deriv e₁ t +
          Real.sin ((n : ℝ) * t) • deriv e₂ t := by
      dsimp only [N_perp]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hγp_d.deriv, add_sub_cancel_left, h_rearr, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ρ)
    have hb1 : ‖(n : ℝ) • N_perp‖ ≤ |(n : ℝ)| := by
      rw [norm_smul, Real.norm_eq_abs, hNperp_norm, mul_one]
    have hb2 : ‖Real.cos ((n : ℝ) * t) • deriv e₁ t‖ ≤ M_e' := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |Real.cos ((n : ℝ) * t)| * ‖deriv e₁ t‖
        _ ≤ 1 * M_e' := mul_le_mul (Real.abs_cos_le_one _) (h_e'_bd t).1
            (norm_nonneg _) zero_le_one
        _ = M_e' := one_mul M_e'
    have hb3 : ‖Real.sin ((n : ℝ) * t) • deriv e₂ t‖ ≤ M_e' := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |Real.sin ((n : ℝ) * t)| * ‖deriv e₂ t‖
        _ ≤ 1 * M_e' := mul_le_mul (Real.abs_sin_le_one _) (h_e'_bd t).2
            (norm_nonneg _) zero_le_one
        _ = M_e' := one_mul M_e'
    calc ‖(n : ℝ) • N_perp + Real.cos ((n : ℝ) * t) • deriv e₁ t +
            Real.sin ((n : ℝ) * t) • deriv e₂ t‖
      _ ≤ ‖(n : ℝ) • N_perp + Real.cos ((n : ℝ) * t) • deriv e₁ t‖ +
            ‖Real.sin ((n : ℝ) * t) • deriv e₂ t‖ := norm_add_le _ _
      _ ≤ ‖(n : ℝ) • N_perp‖ + ‖Real.cos ((n : ℝ) * t) • deriv e₁ t‖ +
            ‖Real.sin ((n : ℝ) * t) • deriv e₂ t‖ := by gcongr; exact norm_add_le _ _
      _ ≤ |(n : ℝ)| + M_e' + M_e' := by linarith
      _ = |(n : ℝ)| + 2 * M_e' := by ring

  
  
  
  let M_N' : ℝ := |(k : ℝ)| + 2 * M_e' + 1
  let d₀ : ℝ := c_ch * δ_c
  let B_z : ℝ := M₁ * Real.pi
  have hMN'_pos : 0 < M_N' := by positivity
  have hd₀_pos : 0 < d₀ := mul_pos hc_pos hδc_pos
  have hBz_pos : 0 < B_z := mul_pos hM₁_pos Real.pi_pos
  let C_alg : ℝ := (12 * M₁ * M_N' * B_z + 8 * M₁ ^ 2) / d₀ ^ 3 + 40 * M₁ ^ 2 * B_z ^ 3 / d₀ ^ 6
  have hCalg_pos : 0 < C_alg := by positivity

  have h_pert : ∀ (x y₀ dy z₀ w : R3) (ρ : ℝ),
      0 ≤ ρ → ρ ≤ d₀ / 2 → d₀ ≤ ‖z₀‖ → ‖z₀‖ ≤ B_z →
      ‖w‖ ≤ ρ → ‖x‖ ≤ M₁ → ‖y₀‖ ≤ M₁ → ‖dy‖ ≤ ρ * M_N' →
      |det3Vec x (y₀ + dy) (z₀ - w) / ‖z₀ - w‖ ^ 3 - det3Vec x y₀ z₀ / ‖z₀‖ ^ 3| ≤ C_alg * ρ := by
    intro x y₀ dy z₀ w ρ hρ_nn hρ_le hd₀_le hBz_le hw hx hy₀ hdy
    let D₀ : ℝ := ‖z₀‖
    let D : ℝ := ‖z₀ - w‖
    have hd₀_le_Bz : d₀ ≤ B_z := le_trans hd₀_le hBz_le
    have hD_diff_w : |D₀ - D| ≤ ‖w‖ := by
      have hsub : z₀ - (z₀ - w) = w := sub_sub_cancel z₀ w
      simpa only [D₀, D, hsub] using abs_norm_sub_norm_le z₀ (z₀ - w)
    have hD_diff_ρ : |D₀ - D| ≤ ρ := le_trans hD_diff_w hw
    have hw_bounds := abs_le.mp hD_diff_w
    have hD_lo : d₀ / 2 ≤ D := by linarith [hw_bounds.2, hw, hρ_le, hd₀_le]
    have hD_hi : D ≤ (3 / 2) * B_z := by linarith [hw_bounds.1, hw, hρ_le, hd₀_le_Bz, hBz_le]
    have hD_pos : 0 < D := by linarith [hd₀_pos, hD_lo]
    have hD₀_pos : 0 < D₀ := lt_of_lt_of_le hd₀_pos hd₀_le
    have hD3_lo : d₀ ^ 3 / 8 ≤ D ^ 3 := by
      calc d₀ ^ 3 / 8 = (d₀ / 2) ^ 3 := by ring
        _ ≤ D ^ 3 := pow_le_pow_left₀ (by positivity) hD_lo 3
    have hD₀3_lo : d₀ ^ 3 ≤ D₀ ^ 3 := pow_le_pow_left₀ (le_of_lt hd₀_pos) hd₀_le 3
    have hD3D₀3_lo : d₀ ^ 6 / 8 ≤ D ^ 3 * D₀ ^ 3 := by
      calc d₀ ^ 6 / 8 = (d₀ ^ 3 / 8) * d₀ ^ 3 := by ring
        _ ≤ D ^ 3 * D₀ ^ 3 := mul_le_mul hD3_lo hD₀3_lo (by positivity) (by positivity)
    let A : ℝ := det3Vec x (y₀ + dy) (z₀ - w)
    let A₀ : ℝ := det3Vec x y₀ z₀
    have hA_diff : A - A₀ = det3Vec x dy (z₀ - w) - det3Vec x y₀ w := by
      dsimp only [A, A₀, det3Vec]
      simp only [PiLp.add_apply, PiLp.sub_apply]
      ring
    have hA_diff_bd : |A - A₀| ≤ ((3 / 2) * M₁ * M_N' * B_z + M₁ ^ 2) * ρ := by
      rw [hA_diff]
      have h1 : |det3Vec x dy (z₀ - w)| ≤ M₁ * (ρ * M_N') * ((3 / 2) * B_z) := by
        calc |det3Vec x dy (z₀ - w)|
          _ ≤ ‖x‖ * ‖dy‖ * D := h_det_le x dy (z₀ - w)
          _ ≤ (M₁ * (ρ * M_N')) * ((3 / 2) * B_z) := by
              refine mul_le_mul (mul_le_mul hx hdy (norm_nonneg _) (le_of_lt hM₁_pos))
                hD_hi (le_of_lt hD_pos) (by positivity)
          _ = M₁ * (ρ * M_N') * ((3 / 2) * B_z) := by ring
      have h2 : |det3Vec x y₀ w| ≤ M₁ * M₁ * ρ := by
        calc |det3Vec x y₀ w|
          _ ≤ ‖x‖ * ‖y₀‖ * ‖w‖ := h_det_le x y₀ w
          _ ≤ (M₁ * M₁) * ρ := by
              refine mul_le_mul (mul_le_mul hx hy₀ (norm_nonneg _) (le_of_lt hM₁_pos))
                hw (norm_nonneg _) (by positivity)
          _ = M₁ * M₁ * ρ := by ring
      calc |det3Vec x dy (z₀ - w) - det3Vec x y₀ w|
        _ ≤ |det3Vec x dy (z₀ - w)| + |det3Vec x y₀ w| := abs_sub _ _
        _ ≤ M₁ * (ρ * M_N') * ((3 / 2) * B_z) + M₁ * M₁ * ρ := add_le_add h1 h2
        _ = ((3 / 2) * M₁ * M_N' * B_z + M₁ ^ 2) * ρ := by ring
    have hA₀_bd : |A₀| ≤ M₁ ^ 2 * B_z := by
      calc |A₀|
        _ ≤ ‖x‖ * ‖y₀‖ * D₀ := h_det_le x y₀ z₀
        _ ≤ (M₁ * M₁) * B_z := by
            refine mul_le_mul (mul_le_mul hx hy₀ (norm_nonneg _) (le_of_lt hM₁_pos))
              hBz_le (le_of_lt hD₀_pos) (by positivity)
        _ = M₁ ^ 2 * B_z := by ring
    have hQ_nn : 0 ≤ D ^ 2 + D * D₀ + D₀ ^ 2 := by positivity
    have hQ_bd : D ^ 2 + D * D₀ + D₀ ^ 2 ≤ 5 * B_z ^ 2 := by
      have hD_sq : D ^ 2 ≤ ((3 / 2) * B_z) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hD_pos) hD_hi 2
      have hDD₀ : D * D₀ ≤ ((3 / 2) * B_z) * B_z :=
        mul_le_mul hD_hi hBz_le (le_of_lt hD₀_pos) (by positivity)
      have hD₀_sq : D₀ ^ 2 ≤ B_z ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hD₀_pos) hBz_le 2
      nlinarith
    have hfrac : A / D ^ 3 - A₀ / D₀ ^ 3 =
        (A - A₀) / D ^ 3 + (A₀ * (D₀ - D) * (D ^ 2 + D * D₀ + D₀ ^ 2)) / (D ^ 3 * D₀ ^ 3) := by
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      have hD₀_ne : D₀ ≠ 0 := ne_of_gt hD₀_pos
      field_simp [hD_ne, hD₀_ne]
      ring
    have hnum2_bd : |A₀ * (D₀ - D) * (D ^ 2 + D * D₀ + D₀ ^ 2)| ≤ 5 * M₁ ^ 2 * B_z ^ 3 * ρ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hQ_nn]
      calc (|A₀| * |D₀ - D|) * (D ^ 2 + D * D₀ + D₀ ^ 2)
        _ ≤ ((M₁ ^ 2 * B_z) * ρ) * (5 * B_z ^ 2) := by
            refine mul_le_mul (mul_le_mul hA₀_bd hD_diff_ρ (abs_nonneg _) (by positivity))
              hQ_bd hQ_nn (by positivity)
        _ = 5 * M₁ ^ 2 * B_z ^ 3 * ρ := by ring
    change |A / D ^ 3 - A₀ / D₀ ^ 3| ≤ C_alg * ρ
    rw [hfrac]
    have ht1 : |(A - A₀) / D ^ 3| ≤ ((12 * M₁ * M_N' * B_z + 8 * M₁ ^ 2) / d₀ ^ 3) * ρ := by
      rw [abs_div, abs_of_pos (pow_pos hD_pos 3)]
      calc |A - A₀| / D ^ 3
        _ ≤ |A - A₀| / (d₀ ^ 3 / 8) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hD3_lo
        _ ≤ (((3 / 2) * M₁ * M_N' * B_z + M₁ ^ 2) * ρ) / (d₀ ^ 3 / 8) :=
            div_le_div_of_nonneg_right hA_diff_bd (by positivity)
        _ = ((12 * M₁ * M_N' * B_z + 8 * M₁ ^ 2) / d₀ ^ 3) * ρ := by ring
    have ht2 : |(A₀ * (D₀ - D) * (D ^ 2 + D * D₀ + D₀ ^ 2)) / (D ^ 3 * D₀ ^ 3)| ≤
        (40 * M₁ ^ 2 * B_z ^ 3 / d₀ ^ 6) * ρ := by
      rw [abs_div, abs_of_pos (mul_pos (pow_pos hD_pos 3) (pow_pos hD₀_pos 3))]
      calc |A₀ * (D₀ - D) * (D ^ 2 + D * D₀ + D₀ ^ 2)| / (D ^ 3 * D₀ ^ 3)
        _ ≤ |A₀ * (D₀ - D) * (D ^ 2 + D * D₀ + D₀ ^ 2)| / (d₀ ^ 6 / 8) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hD3D₀3_lo
        _ ≤ (5 * M₁ ^ 2 * B_z ^ 3 * ρ) / (d₀ ^ 6 / 8) :=
            div_le_div_of_nonneg_right hnum2_bd (by positivity)
        _ = (40 * M₁ ^ 2 * B_z ^ 3 / d₀ ^ 6) * ρ := by ring
    calc |(A - A₀) / D ^ 3 + (A₀ * (D₀ - D) * (D ^ 2 + D * D₀ + D₀ ^ 2)) / (D ^ 3 * D₀ ^ 3)|
      _ ≤ |(A - A₀) / D ^ 3| +
            |(A₀ * (D₀ - D) * (D ^ 2 + D * D₀ + D₀ ^ 2)) / (D ^ 3 * D₀ ^ 3)| := abs_add_le _ _
      _ ≤ ((12 * M₁ * M_N' * B_z + 8 * M₁ ^ 2) / d₀ ^ 3) * ρ +
            (40 * M₁ ^ 2 * B_z ^ 3 / d₀ ^ 6) * ρ := add_le_add ht1 ht2
      _ = C_alg * ρ := by dsimp [C_alg]; ring

  refine ⟨2 * Real.pi * C_alg + 1, by positivity, ?_⟩
  intro ρ hρ γ_push bsKernel hDisj_k hDisj_0
  have hρ_pos : 0 < ρ := hρ.1
  have hρ_nn : 0 ≤ ρ := le_of_lt hρ_pos
  have hρ_le_d₀ : ρ ≤ d₀ / 2 := le_trans hρ.2 (min_le_right _ _)

  obtain ⟨hγk_smooth, hNk_norm, hγk_deriv⟩ := h_push_reg k ρ
  obtain ⟨hγ0_smooth, hN0_norm, hγ0_deriv⟩ := h_push_reg 0 ρ
  obtain ⟨hCont_k, hDecomp_k⟩ :=
    h_near_far K.curve (γ_push k) K.smooth hγk_smooth K.periodic hDisj_k
  obtain ⟨hCont_0, hDecomp_0⟩ :=
    h_near_far K.curve (γ_push 0) K.smooth hγ0_smooth K.periodic hDisj_0

  
  have h_pw_diff : ∀ (t u : ℝ), δ_c ≤ |u| → |u| ≤ Real.pi →
      |bsKernel k t u - bsKernel 0 t u| ≤ 2 * C_alg * ρ := by
    intro t u hu_lo hu_hi
    have hu_mem : u ∈ Set.Icc (-Real.pi) Real.pi := abs_le.mp hu_hi
    let z₀ : R3 := K.curve (t + u) - K.curve t
    let x : R3 := deriv K.curve (t + u)
    let y₀ : R3 := deriv K.curve t
    have hz₀_lo : d₀ ≤ ‖z₀‖ := by
      calc d₀ = c_ch * δ_c := rfl
        _ ≤ c_ch * |u| := mul_le_mul_of_nonneg_left hu_lo (le_of_lt hc_pos)
        _ ≤ ‖z₀‖ := hChord t u hu_mem
    have hz₀_hi : ‖z₀‖ ≤ B_z := by
      calc ‖z₀‖ ≤ M₁ * |u| := hLip0 t u
        _ ≤ M₁ * Real.pi := mul_le_mul_of_nonneg_left hu_hi (le_of_lt hM₁_pos)
        _ = B_z := rfl
    let F_base : ℝ := det3Vec x y₀ z₀ / ‖z₀‖ ^ 3
    have h_one : ∀ (n : ℤ), |(n : ℝ)| ≤ |(k : ℝ)| →
        (∀ s : ℝ, ‖Real.cos ((n : ℝ) * s) • e₁ s + Real.sin ((n : ℝ) * s) • e₂ s‖ = 1) →
        ‖deriv (γ_push n) t - y₀‖ ≤ |ρ| * (|(n : ℝ)| + 2 * M_e') →
        |bsKernel n t u - F_base| ≤ C_alg * ρ := by
      intro n hn_le hNn hdn
      let w_n : R3 := ρ • (Real.cos ((n : ℝ) * t) • e₁ t + Real.sin ((n : ℝ) * t) • e₂ t)
      let dy_n : R3 := deriv (γ_push n) t - y₀
      have hw_n : ‖w_n‖ ≤ ρ := by
        dsimp only [w_n]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ_nn, hNn t, mul_one]
      have hdy_n : ‖dy_n‖ ≤ ρ * M_N' := by
        calc ‖dy_n‖ ≤ |ρ| * (|(n : ℝ)| + 2 * M_e') := hdn
          _ = ρ * (|(n : ℝ)| + 2 * M_e') := by rw [abs_of_nonneg hρ_nn]
          _ ≤ ρ * M_N' := by
              refine mul_le_mul_of_nonneg_left ?_ hρ_nn
              dsimp only [M_N']
              linarith
      have hy_eq : y₀ + dy_n = deriv (γ_push n) t := add_sub_cancel y₀ _
      have hz_eq' : z₀ - w_n = K.curve (t + u) - γ_push n t := by
        dsimp only [z₀, γ_push, w_n]
        exact sub_sub (K.curve (t + u)) (K.curve t) _
      have hp := h_pert x y₀ dy_n z₀ w_n ρ hρ_nn hρ_le_d₀ hz₀_lo hz₀_hi hw_n
        (hv_bd (t + u)) (hv_bd t) hdy_n
      rwa [hy_eq, hz_eq'] at hp
    have hk_bd : |bsKernel k t u - F_base| ≤ C_alg * ρ :=
      h_one k le_rfl hNk_norm (hγk_deriv t)
    have h0_bd : |bsKernel 0 t u - F_base| ≤ C_alg * ρ := by
      refine h_one 0 ?_ hN0_norm (hγ0_deriv t)
      rw [Int.cast_zero, abs_zero]
      exact abs_nonneg (k : ℝ)
    calc |bsKernel k t u - bsKernel 0 t u|
      _ ≤ |bsKernel k t u - F_base| + |F_base - bsKernel 0 t u| :=
          abs_sub_le (bsKernel k t u) F_base (bsKernel 0 t u)
      _ = |bsKernel k t u - F_base| + |bsKernel 0 t u - F_base| := by
          rw [abs_sub_comm F_base (bsKernel 0 t u)]
      _ ≤ C_alg * ρ + C_alg * ρ := add_le_add hk_bd h0_bd
      _ = 2 * C_alg * ρ := by ring

  
  have hp_k : ∀ a b : ℝ,
      Continuous (fun t => intervalIntegral (fun u => bsKernel k t u) a b MeasureTheory.volume) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hCont_k
  have hp_0 : ∀ a b : ℝ,
      Continuous (fun t => intervalIntegral (fun u => bsKernel 0 t u) a b MeasureTheory.volume) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hCont_0

  let farDiffInner : ℝ → ℝ := fun t =>
    intervalIntegral (fun u => bsKernel k t u - bsKernel 0 t u) (-Real.pi) (-δ_c) MeasureTheory.volume +
    intervalIntegral (fun u => bsKernel k t u - bsKernel 0 t u) δ_c Real.pi MeasureTheory.volume

  have h_inner_eq : ∀ t : ℝ,
      (intervalIntegral (fun u => bsKernel k t u) (-Real.pi) (-δ_c) MeasureTheory.volume +
       intervalIntegral (fun u => bsKernel k t u) δ_c Real.pi MeasureTheory.volume) -
      (intervalIntegral (fun u => bsKernel 0 t u) (-Real.pi) (-δ_c) MeasureTheory.volume +
       intervalIntegral (fun u => bsKernel 0 t u) δ_c Real.pi MeasureTheory.volume) =
      farDiffInner t := by
    intro t
    have hck : Continuous (fun u => bsKernel k t u) :=
      hCont_k.comp (continuous_const.prodMk continuous_id)
    have hc0 : Continuous (fun u => bsKernel 0 t u) :=
      hCont_0.comp (continuous_const.prodMk continuous_id)
    dsimp only [farDiffInner]
    rw [intervalIntegral.integral_sub (hck.intervalIntegrable (-Real.pi) (-δ_c))
          (hc0.intervalIntegrable (-Real.pi) (-δ_c)),
        intervalIntegral.integral_sub (hck.intervalIntegrable δ_c Real.pi)
          (hc0.intervalIntegrable δ_c Real.pi)]
    ring

  have h_lhs_eq :
      (gaussLinking K.curve (γ_push k) - gaussLinking K.curve (γ_push 0)) -
        ((1 / (4 * Real.pi)) *
          intervalIntegral
            (fun t => intervalIntegral (fun u => bsKernel k t u) (-δ_c) δ_c MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume -
         (1 / (4 * Real.pi)) *
          intervalIntegral
            (fun t => intervalIntegral (fun u => bsKernel 0 t u) (-δ_c) δ_c MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume) =
      (1 / (4 * Real.pi)) *
        intervalIntegral farDiffInner 0 (2 * Real.pi) MeasureTheory.volume := by
    have h_rearr :
        (gaussLinking K.curve (γ_push k) - gaussLinking K.curve (γ_push 0)) -
          ((1 / (4 * Real.pi)) *
            intervalIntegral
              (fun t => intervalIntegral (fun u => bsKernel k t u) (-δ_c) δ_c MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume -
           (1 / (4 * Real.pi)) *
            intervalIntegral
              (fun t => intervalIntegral (fun u => bsKernel 0 t u) (-δ_c) δ_c MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume) =
        (gaussLinking K.curve (γ_push k) -
          (1 / (4 * Real.pi)) *
            intervalIntegral
              (fun t => intervalIntegral (fun u => bsKernel k t u) (-δ_c) δ_c MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume) -
        (gaussLinking K.curve (γ_push 0) -
          (1 / (4 * Real.pi)) *
            intervalIntegral
              (fun t => intervalIntegral (fun u => bsKernel 0 t u) (-δ_c) δ_c MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume) := by ring
    have hDecomp_k' :
        gaussLinking K.curve (γ_push k) -
          (1 / (4 * Real.pi)) *
            intervalIntegral
              (fun t => intervalIntegral (fun u => bsKernel k t u) (-δ_c) δ_c MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume =
        (1 / (4 * Real.pi)) *
          intervalIntegral
            (fun t =>
              intervalIntegral (fun u => bsKernel k t u) (-Real.pi) (-δ_c) MeasureTheory.volume +
              intervalIntegral (fun u => bsKernel k t u) δ_c Real.pi MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume := hDecomp_k
    have hDecomp_0' :
        gaussLinking K.curve (γ_push 0) -
          (1 / (4 * Real.pi)) *
            intervalIntegral
              (fun t => intervalIntegral (fun u => bsKernel 0 t u) (-δ_c) δ_c MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume =
        (1 / (4 * Real.pi)) *
          intervalIntegral
            (fun t =>
              intervalIntegral (fun u => bsKernel 0 t u) (-Real.pi) (-δ_c) MeasureTheory.volume +
              intervalIntegral (fun u => bsKernel 0 t u) δ_c Real.pi MeasureTheory.volume)
            0 (2 * Real.pi) MeasureTheory.volume := hDecomp_0
    have hInt_far_k : IntervalIntegrable
        (fun t =>
          intervalIntegral (fun u => bsKernel k t u) (-Real.pi) (-δ_c) MeasureTheory.volume +
          intervalIntegral (fun u => bsKernel k t u) δ_c Real.pi MeasureTheory.volume)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hp_k (-Real.pi) (-δ_c)).add (hp_k δ_c Real.pi)).intervalIntegrable 0 (2 * Real.pi)
    have hInt_far_0 : IntervalIntegrable
        (fun t =>
          intervalIntegral (fun u => bsKernel 0 t u) (-Real.pi) (-δ_c) MeasureTheory.volume +
          intervalIntegral (fun u => bsKernel 0 t u) δ_c Real.pi MeasureTheory.volume)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hp_0 (-Real.pi) (-δ_c)).add (hp_0 δ_c Real.pi)).intervalIntegrable 0 (2 * Real.pi)
    rw [h_rearr, hDecomp_k', hDecomp_0', ← mul_sub,
      ← intervalIntegral.integral_sub hInt_far_k hInt_far_0]
    congr 1
    exact intervalIntegral.integral_congr (fun t _ => h_inner_eq t)

  have h_inner_bd : ∀ t : ℝ, ‖farDiffInner t‖ ≤ 4 * Real.pi * C_alg * ρ := by
    intro t
    have h1 : ‖intervalIntegral (fun u => bsKernel k t u - bsKernel 0 t u)
        (-Real.pi) (-δ_c) MeasureTheory.volume‖ ≤ (2 * C_alg * ρ) * |-δ_c - (-Real.pi)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => ?_)
      rw [Set.uIoc_of_le (by linarith : -Real.pi ≤ -δ_c)] at hu
      rw [Real.norm_eq_abs]
      have hu_neg : u < 0 := by linarith [hu.2, hδc_pos]
      refine h_pw_diff t u ?_ ?_
      · rw [abs_of_neg hu_neg]; linarith [hu.2]
      · rw [abs_of_neg hu_neg]; linarith [hu.1]
    have h2 : ‖intervalIntegral (fun u => bsKernel k t u - bsKernel 0 t u)
        δ_c Real.pi MeasureTheory.volume‖ ≤ (2 * C_alg * ρ) * |Real.pi - δ_c| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => ?_)
      rw [Set.uIoc_of_le (le_of_lt hδc_lt_pi)] at hu
      rw [Real.norm_eq_abs]
      have hu_pos : 0 < u := lt_trans hδc_pos hu.1
      refine h_pw_diff t u ?_ ?_
      · rw [abs_of_pos hu_pos]; exact le_of_lt hu.1
      · rw [abs_of_pos hu_pos]; exact hu.2
    have habs1 : |-δ_c - (-Real.pi)| = Real.pi - δ_c := by
      rw [show -δ_c - (-Real.pi) = Real.pi - δ_c by ring,
          abs_of_pos (sub_pos.mpr hδc_lt_pi)]
    have habs2 : |Real.pi - δ_c| = Real.pi - δ_c :=
      abs_of_pos (sub_pos.mpr hδc_lt_pi)
    rw [habs1] at h1
    rw [habs2] at h2
    have h_len_le : (2 * C_alg * ρ) * (Real.pi - δ_c) ≤ 2 * Real.pi * C_alg * ρ := by
      calc (2 * C_alg * ρ) * (Real.pi - δ_c)
        _ ≤ (2 * C_alg * ρ) * Real.pi :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * Real.pi * C_alg * ρ := by ring
    dsimp only [farDiffInner]
    calc ‖intervalIntegral (fun u => bsKernel k t u - bsKernel 0 t u) (-Real.pi) (-δ_c) MeasureTheory.volume +
          intervalIntegral (fun u => bsKernel k t u - bsKernel 0 t u) δ_c Real.pi MeasureTheory.volume‖
      _ ≤ ‖intervalIntegral (fun u => bsKernel k t u - bsKernel 0 t u) (-Real.pi) (-δ_c) MeasureTheory.volume‖ +
          ‖intervalIntegral (fun u => bsKernel k t u - bsKernel 0 t u) δ_c Real.pi MeasureTheory.volume‖ :=
          norm_add_le _ _
      _ ≤ (2 * C_alg * ρ) * (Real.pi - δ_c) + (2 * C_alg * ρ) * (Real.pi - δ_c) := add_le_add h1 h2
      _ ≤ 2 * Real.pi * C_alg * ρ + 2 * Real.pi * C_alg * ρ := add_le_add h_len_le h_len_le
      _ = 4 * Real.pi * C_alg * ρ := by ring

  have h_outer_bd :
      ‖intervalIntegral farDiffInner 0 (2 * Real.pi) MeasureTheory.volume‖ ≤
        (4 * Real.pi * C_alg * ρ) * |(2 * Real.pi) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => h_inner_bd t)
  rw [sub_zero, abs_of_pos h2pi_pos, Real.norm_eq_abs] at h_outer_bd

  rw [h_lhs_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi))]
  calc (1 / (4 * Real.pi)) * |intervalIntegral farDiffInner 0 (2 * Real.pi) MeasureTheory.volume|
    _ ≤ (1 / (4 * Real.pi)) * ((4 * Real.pi * C_alg * ρ) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left h_outer_bd (by positivity)
    _ = 2 * Real.pi * C_alg * ρ := by
        have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi_ne]
    _ ≤ (2 * Real.pi * C_alg + 1) * ρ := by nlinarith


theorem rbg_near_diagonal_biot_savart_asymptotic : ∀ (K : Knot) (e₁ e₂ : ℝ → R3) (v_min M₁ M₂ M₃ : ℝ) (n : ℤ),
      ContDiff ℝ (⊤ : ℕ∞) e₁ →
      ContDiff ℝ (⊤ : ℕ∞) e₂ →
      (∀ t : ℝ, e₁ (t + 2 * Real.pi) = e₁ t ∧ e₂ (t + 2 * Real.pi) = e₂ t) →
      (∀ t : ℝ,
        ‖e₁ t‖ = 1 ∧ ‖e₂ t‖ = 1 ∧
        inner ℝ (deriv K.curve t) (e₁ t) = 0 ∧
        inner ℝ (deriv K.curve t) (e₂ t) = 0 ∧
        inner ℝ (e₁ t) (e₂ t) = 0 ∧
        det3Vec (deriv K.curve t) (e₁ t) (e₂ t) = ‖deriv K.curve t‖) →
      0 < v_min → 0 < M₁ → 0 < M₂ → 0 < M₃ →
      (∀ t : ℝ, v_min ≤ ‖deriv K.curve t‖ ∧ ‖deriv K.curve t‖ ≤ M₁) →
      (∀ t : ℝ, ‖deriv (deriv K.curve) t‖ ≤ M₂) →
      (∀ t u : ℝ, ‖K.curve (t + u) - K.curve t‖ ≤ M₁ * |u|) →
      (∀ t u : ℝ, ‖deriv K.curve (t + u) - deriv K.curve t‖ ≤ M₂ * |u|) →
      (∀ t u : ℝ, ‖K.curve (t + u) - K.curve t - u • deriv K.curve t‖ ≤ M₂ * u ^ 2) →
      (∀ t u : ℝ,
        ‖deriv K.curve (t + u) - deriv K.curve t - u • deriv (deriv K.curve) t‖ ≤ M₃ * u ^ 2) →
      ∃ (δ_near C_near : ℝ),
        δ_near ∈ Set.Ioo (0 : ℝ) Real.pi ∧
        0 < C_near ∧
        ∀ δ_c ∈ Set.Ioo (0 : ℝ) δ_near, ∀ ρ ∈ Set.Ioc (0 : ℝ) (1 / 2),
          let γ_push := fun t : ℝ =>
            K.curve t + ρ • (Real.cos ((n : ℝ) * t) • e₁ t + Real.sin ((n : ℝ) * t) • e₂ t)
          let bsKernel := fun t u : ℝ =>
            det3Vec (deriv K.curve (t + u)) (deriv γ_push t)
              (K.curve (t + u) - γ_push t) / ‖K.curve (t + u) - γ_push t‖ ^ 3
          let T_tw :=
            (1 / (4 * Real.pi)) *
              intervalIntegral
                (fun t =>
                  inner ℝ (deriv e₁ t) (e₂ t) *
                    (2 * ‖deriv K.curve t‖ * δ_c /
                      Real.sqrt (‖deriv K.curve t‖ ^ 2 * δ_c ^ 2 + ρ ^ 2)))
                0 (2 * Real.pi) MeasureTheory.volume
          |(1 / (4 * Real.pi)) *
            intervalIntegral
              (fun t => intervalIntegral (fun u => bsKernel t u) (-δ_c) δ_c MeasureTheory.volume)
              0 (2 * Real.pi) MeasureTheory.volume -
            ((n : ℝ) + T_tw)| ≤ C_near * δ_c + |(n : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2) :=
by
  intro K e₁ e₂ v_min M₁ M₂ M₃ n he₁ he₂ he_per he_frame
    hv_pos hM₁_pos hM₂_pos hM₃_pos hv_bd hM₂_bd hLip0 hLip1 hTay0 hTay1

  
  
  
  let cross3 : R3 → R3 → R3 := fun u v =>
    BraidClosure.mkR3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)
  have h_mkR3 : ∀ a b c : ℝ,
      BraidClosure.mkR3 a b c 0 = a ∧
      BraidClosure.mkR3 a b c 1 = b ∧
      BraidClosure.mkR3 a b c 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have h_norm_sq : ∀ x : R3, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    intro x
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have h_inner_eq : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have h_cross_norm : ∀ u v : R3,
      ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
    intro u v
    rw [h_norm_sq (cross3 u v), h_norm_sq u, h_norm_sq v, h_inner_eq u v,
      (h_mkR3 _ _ _).1, (h_mkR3 _ _ _).2.1, (h_mkR3 _ _ _).2.2]
    ring
  have h_det_inner : ∀ x y z : R3, det3Vec x y z = inner ℝ x (cross3 y z) := by
    intro x y z
    rw [h_inner_eq x (cross3 y z), (h_mkR3 _ _ _).1, (h_mkR3 _ _ _).2.1, (h_mkR3 _ _ _).2.2]
    dsimp only [det3Vec]
    ring
  have h_det_norm : ∀ x y z : R3, |det3Vec x y z| ≤ ‖x‖ * ‖y‖ * ‖z‖ := by
    intro x y z
    rw [h_det_inner]
    have hc_sq : ‖cross3 y z‖ ^ 2 ≤ (‖y‖ * ‖z‖) ^ 2 := by
      rw [h_cross_norm]
      nlinarith [sq_nonneg (inner ℝ y z)]
    have hc_le : ‖cross3 y z‖ ≤ ‖y‖ * ‖z‖ := by
      nlinarith [norm_nonneg (cross3 y z), mul_nonneg (norm_nonneg y) (norm_nonneg z)]
    calc |inner ℝ x (cross3 y z)|
      _ ≤ ‖x‖ * ‖cross3 y z‖ := abs_real_inner_le_norm x (cross3 y z)
      _ ≤ ‖x‖ * (‖y‖ * ‖z‖) := mul_le_mul_of_nonneg_left hc_le (norm_nonneg x)
      _ = ‖x‖ * ‖y‖ * ‖z‖ := by ring
  have h_onb_expand : ∀ (u f₁ f₂ X : R3),
      ‖u‖ = 1 → ‖f₁‖ = 1 → ‖f₂‖ = 1 → inner ℝ u f₁ = 0 → det3Vec u f₁ f₂ = 1 →
      X = inner ℝ X u • u + inner ℝ X f₁ • f₁ + inner ℝ X f₂ • f₂ := by
    intro u f₁ f₂ X hu hf₁ hf₂ huf hdet
    set g₀ : R3 := cross3 u f₁
    have hg₀_sq : ‖g₀‖ ^ 2 = 1 := by
      rw [h_cross_norm, hu, hf₁, huf]; ring
    have hf₂_g₀ : inner ℝ f₂ g₀ = 1 := by
      rw [← h_det_inner]
      have h_cyc : det3Vec f₂ u f₁ = det3Vec u f₁ f₂ := by dsimp only [det3Vec]; ring
      rw [h_cyc, hdet]
    have hf₂_sub_sq : ‖f₂ - g₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hf₂, hf₂_g₀, hg₀_sq]; ring
    have hf₂_eq : f₂ = g₀ := by
      have h0 : ‖f₂ - g₀‖ = 0 := by nlinarith [norm_nonneg (f₂ - g₀)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    rw [hf₂_eq]
    apply PiLp.ext
    intro i
    have h_coord : ‖g₀‖ ^ 2 * X i =
        (inner ℝ X u * ‖f₁‖ ^ 2 - inner ℝ X f₁ * inner ℝ u f₁) * u i +
        (inner ℝ X f₁ * ‖u‖ ^ 2 - inner ℝ X u * inner ℝ u f₁) * f₁ i +
        inner ℝ X g₀ * g₀ i := by
      rw [h_norm_sq g₀, h_norm_sq u, h_norm_sq f₁,
        h_inner_eq X u, h_inner_eq X f₁, h_inner_eq u f₁, h_inner_eq X g₀]
      fin_cases i <;> simp [g₀, cross3, BraidClosure.mkR3] <;> ring
    rw [hg₀_sq, one_mul, hu, hf₁, huf] at h_coord
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith

  
  
  
  let N : ℝ → R3 := fun t =>
    Real.cos ((n : ℝ) * t) • e₁ t + Real.sin ((n : ℝ) * t) • e₂ t
  let N_perp : ℝ → R3 := fun t =>
    (-Real.sin ((n : ℝ) * t)) • e₁ t + Real.cos ((n : ℝ) * t) • e₂ t
  let τ_tw : ℝ → ℝ := fun t => inner ℝ (deriv e₁ t) (e₂ t)

  have h_lin_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (n : ℝ) * t) :=
    contDiff_const.mul contDiff_id
  have hN_smooth : ContDiff ℝ (⊤ : ℕ∞) N :=
    ((Real.contDiff_cos.comp h_lin_smooth).smul he₁).add
      ((Real.contDiff_sin.comp h_lin_smooth).smul he₂)
  have he₁'_cont : Continuous (deriv e₁) := he₁.continuous_deriv (by simp)
  have hτ_cont : Continuous τ_tw := he₁'_cont.inner he₂.continuous

  have he₁_hd : ∀ t : ℝ, HasDerivAt e₁ (deriv e₁ t) t :=
    fun t => ((he₁.differentiable (by simp)).differentiableAt).hasDerivAt
  have he₂_hd : ∀ t : ℝ, HasDerivAt e₂ (deriv e₂ t) t :=
    fun t => ((he₂.differentiable (by simp)).differentiableAt).hasDerivAt
  have hK_hd : ∀ t : ℝ, HasDerivAt K.curve (deriv K.curve t) t :=
    fun t => ((K.smooth.differentiable (by simp)).differentiableAt).hasDerivAt
  have hN_hd : ∀ t : ℝ, HasDerivAt N (deriv N t) t :=
    fun t => ((hN_smooth.differentiable (by simp)).differentiableAt).hasDerivAt

  have hN_deriv_eq : ∀ t : ℝ,
      deriv N t = (n : ℝ) • N_perp t +
        Real.cos ((n : ℝ) * t) • deriv e₁ t + Real.sin ((n : ℝ) * t) • deriv e₂ t := by
    intro t
    have h_lin : HasDerivAt (fun s : ℝ => (n : ℝ) * s) (n : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    have h_cos : HasDerivAt (fun s : ℝ => Real.cos ((n : ℝ) * s))
        (-Real.sin ((n : ℝ) * t) * (n : ℝ)) t :=
      (Real.hasDerivAt_cos ((n : ℝ) * t)).comp t h_lin
    have h_sin : HasDerivAt (fun s : ℝ => Real.sin ((n : ℝ) * s))
        (Real.cos ((n : ℝ) * t) * (n : ℝ)) t :=
      (Real.hasDerivAt_sin ((n : ℝ) * t)).comp t h_lin
    have hd_raw := (h_cos.smul (he₁_hd t)).add (h_sin.smul (he₂_hd t))
    have h_eq := (hN_hd t).unique hd_raw
    rw [h_eq]
    apply PiLp.ext
    intro i
    dsimp only [N_perp]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have he₁'_e₁ : ∀ t : ℝ, inner ℝ (deriv e₁ t) (e₁ t) = 0 := by
    intro t
    have h_self : (fun s : ℝ => inner ℝ (e₁ s) (e₁ s)) = (fun _ => (1 : ℝ)) := by
      funext s; rw [real_inner_self_eq_norm_sq, (he_frame s).1, one_pow]
    have hd1 := (he₁_hd t).inner ℝ (he₁_hd t)
    have hd0 : HasDerivAt (fun s : ℝ => inner ℝ (e₁ s) (e₁ s)) 0 t := by
      rw [h_self]; exact hasDerivAt_const t (1 : ℝ)
    have h_eq := hd1.unique hd0
    have h_comm : inner ℝ (e₁ t) (deriv e₁ t) = inner ℝ (deriv e₁ t) (e₁ t) :=
      real_inner_comm _ _
    linarith

  have he₂'_e₂ : ∀ t : ℝ, inner ℝ (deriv e₂ t) (e₂ t) = 0 := by
    intro t
    have h_self : (fun s : ℝ => inner ℝ (e₂ s) (e₂ s)) = (fun _ => (1 : ℝ)) := by
      funext s; rw [real_inner_self_eq_norm_sq, (he_frame s).2.1, one_pow]
    have hd1 := (he₂_hd t).inner ℝ (he₂_hd t)
    have hd0 : HasDerivAt (fun s : ℝ => inner ℝ (e₂ s) (e₂ s)) 0 t := by
      rw [h_self]; exact hasDerivAt_const t (1 : ℝ)
    have h_eq := hd1.unique hd0
    have h_comm : inner ℝ (e₂ t) (deriv e₂ t) = inner ℝ (deriv e₂ t) (e₂ t) :=
      real_inner_comm _ _
    linarith

  have he₂'_e₁ : ∀ t : ℝ, inner ℝ (deriv e₂ t) (e₁ t) = -τ_tw t := by
    intro t
    have h_orth : (fun s : ℝ => inner ℝ (e₁ s) (e₂ s)) = (fun _ => (0 : ℝ)) := by
      funext s; exact (he_frame s).2.2.2.2.1
    have hd1 := (he₁_hd t).inner ℝ (he₂_hd t)
    have hd0 : HasDerivAt (fun s : ℝ => inner ℝ (e₁ s) (e₂ s)) 0 t := by
      rw [h_orth]; exact hasDerivAt_const t (0 : ℝ)
    have h_eq := hd1.unique hd0
    have h_comm1 : inner ℝ (e₁ t) (deriv e₂ t) = inner ℝ (deriv e₂ t) (e₁ t) :=
      real_inner_comm _ _
    have h_comm2 : inner ℝ (e₂ t) (deriv e₁ t) = inner ℝ (deriv e₁ t) (e₂ t) :=
      real_inner_comm _ _
    dsimp only [τ_tw] at h_eq ⊢
    linarith

  have hN_frame : ∀ t : ℝ,
      ‖N t‖ = 1 ∧ ‖N_perp t‖ = 1 ∧
      inner ℝ (deriv K.curve t) (N t) = 0 ∧
      det3Vec (deriv K.curve t) (N t) (N_perp t) = ‖deriv K.curve t‖ ∧
      ∃ α : ℝ, deriv N t = α • deriv K.curve t + ((n : ℝ) + τ_tw t) • N_perp t := by
    intro t
    obtain ⟨he₁_n, he₂_n, hK_e₁, hK_e₂, he₁_e₂, hK_det⟩ := he_frame t
    have he₁_in : inner ℝ (e₁ t) (e₁ t) = 1 := by
      rw [real_inner_self_eq_norm_sq, he₁_n, one_pow]
    have he₂_in : inner ℝ (e₂ t) (e₂ t) = 1 := by
      rw [real_inner_self_eq_norm_sq, he₂_n, one_pow]
    have he₂_e₁ : inner ℝ (e₂ t) (e₁ t) = 0 := by rw [real_inner_comm, he₁_e₂]
    set c : ℝ := Real.cos ((n : ℝ) * t)
    set s : ℝ := Real.sin ((n : ℝ) * t)
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq ((n : ℝ) * t)
    have hN_sq : ‖N t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [N]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he₁_in, he₂_in, he₁_e₂, he₂_e₁]
      linear_combination hcs
    have hN_norm : ‖N t‖ = 1 := by nlinarith [norm_nonneg (N t)]
    have hNp_in : inner ℝ (N_perp t) (N_perp t) = 1 := by
      dsimp only [N_perp]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he₁_in, he₂_in, he₁_e₂, he₂_e₁]
      linear_combination hcs
    have hNp_norm : ‖N_perp t‖ = 1 := by
      have hsq : ‖N_perp t‖ ^ 2 = 1 := by rwa [← real_inner_self_eq_norm_sq]
      nlinarith [norm_nonneg (N_perp t)]
    have hNp_N : inner ℝ (N_perp t) (N t) = 0 := by
      dsimp only [N, N_perp]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he₁_in, he₂_in, he₁_e₂, he₂_e₁]
      ring
    have hK_N : inner ℝ (deriv K.curve t) (N t) = 0 := by
      dsimp only [N]
      simp only [inner_add_right, inner_smul_right, hK_e₁, hK_e₂]
      ring
    have h_det_N : det3Vec (deriv K.curve t) (N t) (N_perp t) = ‖deriv K.curve t‖ := by
      have h_alg : det3Vec (deriv K.curve t) (N t) (N_perp t) =
          (c ^ 2 + s ^ 2) * det3Vec (deriv K.curve t) (e₁ t) (e₂ t) := by
        dsimp only [N, N_perp, det3Vec]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h_alg, hcs, one_mul, hK_det]
    set v : ℝ := ‖deriv K.curve t‖
    have hv_gt : 0 < v := lt_of_lt_of_le hv_pos (hv_bd t).1
    have hv_ne : v ≠ 0 := ne_of_gt hv_gt
    set T_hat : R3 := v⁻¹ • deriv K.curve t
    have hT_norm : ‖T_hat‖ = 1 := by
      dsimp only [T_hat]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_gt))]
      exact inv_mul_cancel₀ hv_ne
    have hT_N : inner ℝ T_hat (N t) = 0 := by
      dsimp only [T_hat]
      rw [inner_smul_left, conj_trivial, hK_N, mul_zero]
    have hT_det : det3Vec T_hat (N t) (N_perp t) = 1 := by
      have h_smul : det3Vec T_hat (N t) (N_perp t) =
          v⁻¹ * det3Vec (deriv K.curve t) (N t) (N_perp t) := by
        dsimp only [T_hat, det3Vec]
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h_smul, h_det_N]
      exact inv_mul_cancel₀ hv_ne
    have hN'_N : inner ℝ (deriv N t) (N t) = 0 := by
      rw [hN_deriv_eq t]
      simp only [inner_add_left, inner_smul_left, conj_trivial, hNp_N]
      dsimp only [N]
      simp only [inner_add_right, inner_smul_right, he₁'_e₁ t, he₂'_e₂ t, he₂'_e₁ t]
      dsimp only [τ_tw]
      ring
    have hN'_Np : inner ℝ (deriv N t) (N_perp t) = (n : ℝ) + τ_tw t := by
      rw [hN_deriv_eq t]
      simp only [inner_add_left, inner_smul_left, conj_trivial, hNp_in]
      dsimp only [N_perp]
      simp only [inner_add_right, inner_smul_right, he₁'_e₁ t, he₂'_e₂ t, he₂'_e₁ t]
      dsimp only [τ_tw]
      linear_combination τ_tw t * hcs
    have h_exp := h_onb_expand T_hat (N t) (N_perp t) (deriv N t)
      hT_norm hN_norm hNp_norm hT_N hT_det
    refine ⟨hN_norm, hNp_norm, hK_N, h_det_N, inner ℝ (deriv N t) T_hat * v⁻¹, ?_⟩
    calc deriv N t
      _ = inner ℝ (deriv N t) T_hat • T_hat +
            inner ℝ (deriv N t) (N t) • N t +
            inner ℝ (deriv N t) (N_perp t) • N_perp t := h_exp
      _ = (inner ℝ (deriv N t) T_hat * v⁻¹) • deriv K.curve t +
            ((n : ℝ) + τ_tw t) • N_perp t := by
          rw [hN'_N, zero_smul, add_zero, hN'_Np]
          dsimp only [T_hat]
          rw [smul_smul]

  have h_global_bd : ∀ (f : ℝ → R3), ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ s : ℝ, f (s + 2 * Real.pi) = f s) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖deriv f t‖ ≤ M := by
    intro f hf hf_per
    have hf1 : ∀ s : ℝ, deriv f (s + 2 * Real.pi) = deriv f s := by
      intro s
      have h_eq : (fun u : ℝ => f (u + 2 * Real.pi)) = f := funext hf_per
      calc deriv f (s + 2 * Real.pi)
        _ = deriv (fun u : ℝ => f (u + 2 * Real.pi)) s :=
            (deriv_comp_add_const f (2 * Real.pi) s).symm
        _ = deriv f s := by rw [h_eq]
    have hf_m : ∀ (t : ℝ) (m : ℤ), deriv f (t + (m : ℝ) * (2 * Real.pi)) = deriv f t := by
      intro t m
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih =>
          push_cast at ih ⊢
          have h_arg : t + ((k : ℝ) + 1) * (2 * Real.pi) =
              (t + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
          rw [h_arg, hf1, ih]
      | pred k ih =>
          push_cast at ih ⊢
          have h_arg : (t + (-(k : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
              t + -(k : ℝ) * (2 * Real.pi) := by ring
          calc deriv f (t + (-(k : ℝ) - 1) * (2 * Real.pi))
            _ = deriv f ((t + (-(k : ℝ) - 1) * (2 * Real.pi)) + 2 * Real.pi) :=
                (hf1 _).symm
            _ = deriv f (t + -(k : ℝ) * (2 * Real.pi)) := by rw [h_arg]
            _ = deriv f t := ih
    have hf'_cont : Continuous (fun s : ℝ => ‖deriv f s‖) :=
      (hf.continuous_deriv (by simp)).norm
    have h_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
      ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩
    obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn h_ne hf'_cont.continuousOn
    refine ⟨‖deriv f t₀‖, norm_nonneg _, fun t => ?_⟩
    set P : ℝ := 2 * Real.pi
    have hP_pos : 0 < P := by positivity
    set m : ℤ := Int.floor (t / P)
    set t_bar : ℝ := t - (m : ℝ) * P
    have h_le1 : (m : ℝ) * P ≤ t := (le_div_iff₀ hP_pos).mp (Int.floor_le (t / P))
    have h_lt2 : t < ((m : ℝ) + 1) * P := (div_lt_iff₀ hP_pos).mp (Int.lt_floor_add_one (t / P))
    have ht_mem : t_bar ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by dsimp [t_bar, P] at *; linarith, by dsimp [t_bar, P] at *; linarith⟩
    have ht_eq : t = t_bar + (m : ℝ) * (2 * Real.pi) := by dsimp [t_bar, P]; ring
    rw [ht_eq, hf_m t_bar m]
    exact isMaxOn_iff.mp ht₀_max t_bar ht_mem

  obtain ⟨M_e1, hM_e1_nn, hM_e1_bd⟩ := h_global_bd e₁ he₁ (fun s => (he_per s).1)
  obtain ⟨M_e2, hM_e2_nn, hM_e2_bd⟩ := h_global_bd e₂ he₂ (fun s => (he_per s).2)
  set M_N' : ℝ := |(n : ℝ)| + M_e1 + M_e2 + 1
  have hM_N'_pos : 0 < M_N' := by positivity
  set M_ω : ℝ := |(n : ℝ)| + M_N'
  have hM_ω_pos : 0 < M_ω := by positivity

  have hN'_bd : ∀ t : ℝ, ‖deriv N t‖ ≤ M_N' ∧ |τ_tw t| ≤ M_N' ∧ |(n : ℝ) + τ_tw t| ≤ M_ω := by
    intro t
    have hNp_n : ‖N_perp t‖ = 1 := (hN_frame t).2.1
    have h1 : ‖deriv N t‖ ≤ M_N' := by
      rw [hN_deriv_eq t]
      calc ‖(n : ℝ) • N_perp t + Real.cos ((n : ℝ) * t) • deriv e₁ t +
              Real.sin ((n : ℝ) * t) • deriv e₂ t‖
        _ ≤ ‖(n : ℝ) • N_perp t + Real.cos ((n : ℝ) * t) • deriv e₁ t‖ +
              ‖Real.sin ((n : ℝ) * t) • deriv e₂ t‖ := norm_add_le _ _
        _ ≤ ‖(n : ℝ) • N_perp t‖ + ‖Real.cos ((n : ℝ) * t) • deriv e₁ t‖ +
              ‖Real.sin ((n : ℝ) * t) • deriv e₂ t‖ := by gcongr; exact norm_add_le _ _
        _ = |(n : ℝ)| * ‖N_perp t‖ + |Real.cos ((n : ℝ) * t)| * ‖deriv e₁ t‖ +
              |Real.sin ((n : ℝ) * t)| * ‖deriv e₂ t‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ |(n : ℝ)| * 1 + 1 * M_e1 + 1 * M_e2 := by
            rw [hNp_n]
            gcongr
            · exact Real.abs_cos_le_one _
            · exact hM_e1_bd t
            · exact Real.abs_sin_le_one _
            · exact hM_e2_bd t
        _ ≤ M_N' := by dsimp [M_N']; linarith
    have h2 : |τ_tw t| ≤ M_N' := by
      dsimp only [τ_tw]
      calc |inner ℝ (deriv e₁ t) (e₂ t)|
        _ ≤ ‖deriv e₁ t‖ * ‖e₂ t‖ := abs_real_inner_le_norm _ _
        _ = ‖deriv e₁ t‖ * 1 := by rw [(he_frame t).2.1]
        _ ≤ M_e1 := by linarith [hM_e1_bd t]
        _ ≤ M_N' := by dsimp [M_N']; linarith [abs_nonneg (n : ℝ)]
    refine ⟨h1, h2, ?_⟩
    dsimp only [M_ω]
    linarith [abs_add_le (n : ℝ) (τ_tw t)]

  
  
  
  set δ_near : ℝ := min (Real.pi / 2) (v_min / (2 * M₂))
  have hδ_near_mem : δ_near ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨lt_min (by positivity) (by positivity),
     lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])⟩

  set C_pt : ℝ :=
    8 * ((2 * M₁ * M₂ * M_N' + M₁ * M₃) / (2 * v_min ^ 2) +
         (M₁ * M₂ ^ 2) / v_min ^ 3 +
         (M₂ * M_N') / (2 * v_min)) +
    38 * M₂ * ((M₁ * M_ω) / (4 * v_min ^ 2) +
               (M₁ * M₂) / (2 * v_min ^ 3)) + 1
  have hC_pt_pos : 0 < C_pt := by positivity

  refine ⟨δ_near, C_pt, hδ_near_mem, hC_pt_pos, ?_⟩
  intro δ_c hδ_c ρ hρ γ_push bsKernel T_tw
  have hδ_c_pos : 0 < δ_c := hδ_c.1
  have hδ_c_lt : δ_c < δ_near := hδ_c.2
  have hδ_c_le_v : δ_c ≤ v_min / (2 * M₂) :=
    le_trans (le_of_lt hδ_c_lt) (min_le_right _ _)
  have hρ_pos : 0 < ρ := hρ.1

  have hγ_eq : γ_push = fun s : ℝ => K.curve s + ρ • N s := rfl
  have hγ_smooth : ContDiff ℝ (⊤ : ℕ∞) γ_push :=
    K.smooth.add ((contDiff_const (c := ρ)).smul hN_smooth)
  have hγ_deriv : ∀ t : ℝ, deriv γ_push t = deriv K.curve t + ρ • deriv N t := by
    intro t
    exact ((hK_hd t).add ((hN_hd t).const_smul ρ)).deriv

  let g : ℝ → ℝ → ℝ := fun t u =>
    ρ ^ 2 * ‖deriv K.curve t‖ * ((n : ℝ) + τ_tw t) /
      Real.sqrt (‖deriv K.curve t‖ ^ 2 * u ^ 2 + ρ ^ 2) ^ 3 -
    ρ * u * det3Vec (deriv (deriv K.curve) t) (deriv K.curve t) (N t) /
      Real.sqrt (‖deriv K.curve t‖ ^ 2 * u ^ 2 + ρ ^ 2) ^ 3

  have h_pt : ∀ (t : ℝ), ∀ u ∈ Set.Icc (-δ_c) δ_c,
      K.curve (t + u) - γ_push t ≠ 0 ∧ |bsKernel t u - g t u| ≤ C_pt := by
    intro t u hu
    have hu_abs : |u| ≤ v_min / (2 * M₂) :=
      le_trans (abs_le.mpr ⟨hu.1, hu.2⟩) hδ_c_le_v
    set K_1 : R3 := deriv K.curve t
    set K_1_u : R3 := deriv K.curve (t + u)
    set K_2 : R3 := deriv (deriv K.curve) t
    set ΔK : R3 := K.curve (t + u) - K.curve t
    set R_2 : R3 := ΔK - u • K_1
    set Δ_1 : R3 := K_1_u - K_1
    set R_3 : R3 := K_1_u - K_1 - u • K_2
    set ω : ℝ := (n : ℝ) + τ_tw t
    obtain ⟨hN_n, _, hK_N, h_det_N, α, hN'_decomp⟩ := hN_frame t
    obtain ⟨hN'_n_le, _, hω_le⟩ := hN'_bd t

    have hK1_lo : v_min ≤ ‖K_1‖ := (hv_bd t).1
    have hK1_hi : ‖K_1‖ ≤ M₁ := (hv_bd t).2
    have hK2_hi : ‖K_2‖ ≤ M₂ := hM₂_bd t
    have hΔK_hi : ‖ΔK‖ ≤ M₁ * |u| := hLip0 t u
    have hΔ1_hi : ‖Δ_1‖ ≤ M₂ * |u| := hLip1 t u
    have hR2_hi : ‖R_2‖ ≤ M₂ * u ^ 2 := hTay0 t u
    have hR3_hi : ‖R_3‖ ≤ M₃ * u ^ 2 := hTay1 t u

    have h_diff_eq : K.curve (t + u) - γ_push t = ΔK - ρ • N t := by
      dsimp only [γ_push, N, ΔK]
      exact sub_add_eq_sub_sub _ _ _

    set r_0 : ℝ := Real.sqrt (‖K_1‖ ^ 2 * u ^ 2 + ρ ^ 2)
    have hr0_pos : 0 < r_0 := Real.sqrt_pos.mpr (by positivity)
    have hr0_ne : r_0 ≠ 0 := ne_of_gt hr0_pos
    have hr0_sq : r_0 ^ 2 = ‖K_1‖ ^ 2 * u ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)

    have h_lin_norm : ‖u • K_1 - ρ • N t‖ = r_0 := by
      have hK1_N : inner ℝ K_1 (N t) = 0 := hK_N
      have h_sq : ‖u • K_1 - ρ • N t‖ ^ 2 = r_0 ^ 2 := by
        rw [norm_sub_sq_real, hr0_sq]
        simp only [norm_smul, Real.norm_eq_abs, hN_n, mul_one,
          inner_smul_left, inner_smul_right, conj_trivial, hK1_N, mul_zero]
        rw [mul_pow, sq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg (u • K_1 - ρ • N t)]

    have h_vmin_u_sq : (v_min * |u|) ^ 2 ≤ r_0 ^ 2 := by
      rw [hr0_sq]
      have hv_sq : v_min ^ 2 ≤ ‖K_1‖ ^ 2 := by nlinarith
      calc (v_min * |u|) ^ 2
        _ = v_min ^ 2 * u ^ 2 := by rw [← sq_abs u]; ring
        _ ≤ ‖K_1‖ ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hv_sq (sq_nonneg u)
        _ ≤ ‖K_1‖ ^ 2 * u ^ 2 + ρ ^ 2 := by linarith [sq_nonneg ρ]
    have h_vmin_u : v_min * |u| ≤ r_0 := by
      nlinarith [abs_nonneg u]
    have h_rho_le : ρ ≤ r_0 := by
      have h_sq : ρ ^ 2 ≤ r_0 ^ 2 := by
        rw [hr0_sq]
        linarith [show 0 ≤ ‖K_1‖ ^ 2 * u ^ 2 by positivity]
      nlinarith
    have h_amgm : 2 * v_min * |u| * ρ ≤ r_0 ^ 2 := by
      have h1 : 2 * v_min * |u| * ρ ≤ (v_min * |u|) ^ 2 + ρ ^ 2 := by
        nlinarith [sq_nonneg (v_min * |u| - ρ)]
      have h2 : (v_min * |u|) ^ 2 + ρ ^ 2 ≤ r_0 ^ 2 := by
        rw [hr0_sq]
        have hv_sq : v_min ^ 2 ≤ ‖K_1‖ ^ 2 := by nlinarith
        have h_mul := mul_le_mul_of_nonneg_right hv_sq (sq_nonneg u)
        have h_abs : (v_min * |u|) ^ 2 = v_min ^ 2 * u ^ 2 := by rw [← sq_abs u]; ring
        linarith
      linarith

    set D : ℝ := ‖ΔK - ρ • N t‖
    have h_D_sub : |D - r_0| ≤ M₂ * u ^ 2 := by
      have h_vec : ΔK - ρ • N t = (u • K_1 - ρ • N t) + R_2 := by
        dsimp only [R_2]; abel
      rw [← h_lin_norm]
      calc |‖ΔK - ρ • N t‖ - ‖u • K_1 - ρ • N t‖|
        _ = |‖(u • K_1 - ρ • N t) + R_2‖ - ‖u • K_1 - ρ • N t‖| := by rw [h_vec]
        _ ≤ ‖((u • K_1 - ρ • N t) + R_2) - (u • K_1 - ρ • N t)‖ := abs_norm_sub_norm_le _ _
        _ = ‖R_2‖ := by rw [add_sub_cancel_left]
        _ ≤ M₂ * u ^ 2 := hR2_hi

    have hM2_u2_le : M₂ * u ^ 2 ≤ (1 / 2) * r_0 := by
      have hM2_u : M₂ * |u| ≤ v_min / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hu_abs (le_of_lt hM₂_pos)
        have h2 : M₂ * (v_min / (2 * M₂)) = v_min / 2 := by field_simp [ne_of_gt hM₂_pos]
        linarith
      calc M₂ * u ^ 2
        _ = (M₂ * |u|) * |u| := by rw [← sq_abs u]; ring
        _ ≤ (v_min / 2) * |u| := mul_le_mul_of_nonneg_right hM2_u (abs_nonneg u)
        _ = (1 / 2) * (v_min * |u|) := by ring
        _ ≤ (1 / 2) * r_0 := by linarith

    have hD_abs_half : |D - r_0| ≤ (1 / 2) * r_0 := le_trans h_D_sub hM2_u2_le
    rw [abs_le] at hD_abs_half
    have hD_lo : (1 / 2) * r_0 ≤ D := by linarith
    have hD_hi : D ≤ (3 / 2) * r_0 := by linarith
    have hD_pos : 0 < D := by linarith
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have h_vec_ne : K.curve (t + u) - γ_push t ≠ 0 := by
      rw [h_diff_eq]
      exact norm_ne_zero_iff.mp hD_ne

    refine ⟨h_vec_ne, ?_⟩

    
    set A : ℝ := det3Vec K_1_u (K_1 + ρ • deriv N t) (ΔK - ρ • N t)
    set A_0 : ℝ := ρ ^ 2 * ‖K_1‖ * ω - ρ * u * det3Vec K_2 K_1 (N t)
    set E : ℝ :=
      ρ * det3Vec K_1 (deriv N t) R_2 -
      ρ * det3Vec R_3 K_1 (N t) +
      det3Vec Δ_1 K_1 R_2 +
      ρ * det3Vec Δ_1 (deriv N t) (ΔK - ρ • N t)

    have hA_eq : A = A_0 + E := by
      have hK1u_eq : K_1_u = K_1 + u • K_2 + R_3 := by dsimp only [R_3]; abel
      have hΔ1_eq : Δ_1 = u • K_2 + R_3 := by dsimp only [Δ_1, R_3]; abel
      have hΔK_eq : ΔK = u • K_1 + R_2 := by dsimp only [R_2]; abel
      dsimp only [A, A_0, E]
      rw [hK1u_eq, hΔ1_eq, hΔK_eq, hN'_decomp]
      dsimp only [det3Vec] at h_det_N ⊢
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination ρ ^ 2 * ω * h_det_N

    have hA0_bd : |A_0| ≤ M₁ * M_ω * ρ ^ 2 + M₁ * M₂ * ρ * |u| := by
      have h_sub : |A_0| ≤ |ρ ^ 2 * ‖K_1‖ * ω| + |ρ * u * det3Vec K_2 K_1 (N t)| :=
        abs_sub _ _
      have h1 : |ρ ^ 2 * ‖K_1‖ * ω| ≤ M₁ * M_ω * ρ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ρ ^ 2), abs_norm]
        calc ρ ^ 2 * ‖K_1‖ * |ω|
          _ ≤ ρ ^ 2 * M₁ * M_ω := by gcongr
          _ = M₁ * M_ω * ρ ^ 2 := by ring
      have h2 : |ρ * u * det3Vec K_2 K_1 (N t)| ≤ M₁ * M₂ * ρ * |u| := by
        rw [abs_mul, abs_mul, abs_of_pos hρ_pos]
        calc ρ * |u| * |det3Vec K_2 K_1 (N t)|
          _ ≤ ρ * |u| * (‖K_2‖ * ‖K_1‖ * ‖N t‖) := by gcongr; exact h_det_norm _ _ _
          _ ≤ ρ * |u| * (M₂ * M₁ * 1) := by rw [hN_n]; gcongr
          _ = M₁ * M₂ * ρ * |u| := by ring
      linarith

    have hD_homog : D ≤ M₁ * |u| + ρ := by
      calc ‖ΔK - ρ • N t‖
        _ ≤ ‖ΔK‖ + ‖ρ • N t‖ := norm_sub_le _ _
        _ = ‖ΔK‖ + ρ * ‖N t‖ := by rw [norm_smul, Real.norm_of_nonneg (le_of_lt hρ_pos)]
        _ ≤ M₁ * |u| + ρ * 1 := by rw [hN_n]; gcongr
        _ = M₁ * |u| + ρ := by ring

    have hE_bd : |E| ≤
        (2 * M₁ * M₂ * M_N' + M₁ * M₃) * (ρ * u ^ 2) +
        (M₁ * M₂ ^ 2) * |u| ^ 3 +
        (M₂ * M_N') * (ρ ^ 2 * |u|) := by
      set e1 := ρ * det3Vec K_1 (deriv N t) R_2
      set e2 := ρ * det3Vec R_3 K_1 (N t)
      set e3 := det3Vec Δ_1 K_1 R_2
      set e4 := ρ * det3Vec Δ_1 (deriv N t) (ΔK - ρ • N t)
      have h_tri : |E| ≤ |e1| + |e2| + |e3| + |e4| := by
        dsimp only [E]
        calc |e1 - e2 + e3 + e4|
          _ ≤ |e1 - e2 + e3| + |e4| := abs_add_le _ _
          _ ≤ |e1 - e2| + |e3| + |e4| := by linarith [abs_add_le (e1 - e2) e3]
          _ ≤ |e1| + |e2| + |e3| + |e4| := by linarith [abs_sub e1 e2]
      have he1_bd : |e1| ≤ M₁ * M₂ * M_N' * (ρ * u ^ 2) := by
        dsimp only [e1]
        rw [abs_mul, abs_of_pos hρ_pos]
        calc ρ * |det3Vec K_1 (deriv N t) R_2|
          _ ≤ ρ * (‖K_1‖ * ‖deriv N t‖ * ‖R_2‖) := by gcongr; exact h_det_norm _ _ _
          _ ≤ ρ * (M₁ * M_N' * (M₂ * u ^ 2)) := by gcongr
          _ = M₁ * M₂ * M_N' * (ρ * u ^ 2) := by ring
      have he2_bd : |e2| ≤ M₁ * M₃ * (ρ * u ^ 2) := by
        dsimp only [e2]
        rw [abs_mul, abs_of_pos hρ_pos]
        calc ρ * |det3Vec R_3 K_1 (N t)|
          _ ≤ ρ * (‖R_3‖ * ‖K_1‖ * ‖N t‖) := by gcongr; exact h_det_norm _ _ _
          _ ≤ ρ * ((M₃ * u ^ 2) * M₁ * 1) := by rw [hN_n]; gcongr
          _ = M₁ * M₃ * (ρ * u ^ 2) := by ring
      have he3_bd : |e3| ≤ (M₁ * M₂ ^ 2) * |u| ^ 3 := by
        dsimp only [e3]
        calc |det3Vec Δ_1 K_1 R_2|
          _ ≤ ‖Δ_1‖ * ‖K_1‖ * ‖R_2‖ := h_det_norm _ _ _
          _ ≤ (M₂ * |u|) * M₁ * (M₂ * u ^ 2) := by gcongr
          _ = (M₁ * M₂ ^ 2) * |u| ^ 3 := by rw [← sq_abs u]; ring
      have he4_bd : |e4| ≤ M₁ * M₂ * M_N' * (ρ * u ^ 2) + (M₂ * M_N') * (ρ ^ 2 * |u|) := by
        dsimp only [e4]
        rw [abs_mul, abs_of_pos hρ_pos]
        calc ρ * |det3Vec Δ_1 (deriv N t) (ΔK - ρ • N t)|
          _ ≤ ρ * (‖Δ_1‖ * ‖deriv N t‖ * D) := by gcongr; exact h_det_norm _ _ _
          _ ≤ ρ * ((M₂ * |u|) * M_N' * (M₁ * |u| + ρ)) := by gcongr
          _ = M₁ * M₂ * M_N' * (ρ * u ^ 2) + (M₂ * M_N') * (ρ ^ 2 * |u|) := by
              rw [← sq_abs u]; ring
      linarith

    have hD3_lo : (1 / 8) * r_0 ^ 3 ≤ D ^ 3 := by
      calc (1 / 8) * r_0 ^ 3
        _ = ((1 / 2) * r_0) ^ 3 := by ring
        _ ≤ D ^ 3 := pow_le_pow_left₀ (by positivity) hD_lo 3

    have h_inv_diff : |1 / D ^ 3 - 1 / r_0 ^ 3| ≤ 38 * M₂ * u ^ 2 / r_0 ^ 4 := by
      have h_alg : 1 / D ^ 3 - 1 / r_0 ^ 3 =
          (r_0 - D) * (D ^ 2 + D * r_0 + r_0 ^ 2) / (D ^ 3 * r_0 ^ 3) := by
        field_simp; ring
      have h_quad : D ^ 2 + D * r_0 + r_0 ^ 2 ≤ (19 / 4) * r_0 ^ 2 := by
        have hD2 : D ^ 2 ≤ (9 / 4) * r_0 ^ 2 := by
          calc D ^ 2
            _ ≤ ((3 / 2) * r_0) ^ 2 := pow_le_pow_left₀ (le_of_lt hD_pos) hD_hi 2
            _ = (9 / 4) * r_0 ^ 2 := by ring
        have hDr : D * r_0 ≤ (3 / 2) * r_0 ^ 2 := by nlinarith
        linarith
      have h_num : |(r_0 - D) * (D ^ 2 + D * r_0 + r_0 ^ 2)| ≤
          M₂ * u ^ 2 * ((19 / 4) * r_0 ^ 2) := by
        rw [abs_mul, abs_sub_comm, abs_of_pos (by positivity : 0 < D ^ 2 + D * r_0 + r_0 ^ 2)]
        exact mul_le_mul h_D_sub h_quad (by positivity) (by positivity)
      have h_den : (1 / 8) * r_0 ^ 6 ≤ D ^ 3 * r_0 ^ 3 := by
        calc (1 / 8) * r_0 ^ 6
          _ = ((1 / 8) * r_0 ^ 3) * r_0 ^ 3 := by ring
          _ ≤ D ^ 3 * r_0 ^ 3 := mul_le_mul_of_nonneg_right hD3_lo (by positivity)
      rw [h_alg, abs_div, abs_of_pos (by positivity : 0 < D ^ 3 * r_0 ^ 3)]
      calc |(r_0 - D) * (D ^ 2 + D * r_0 + r_0 ^ 2)| / (D ^ 3 * r_0 ^ 3)
        _ ≤ (M₂ * u ^ 2 * ((19 / 4) * r_0 ^ 2)) / (D ^ 3 * r_0 ^ 3) :=
            div_le_div_of_nonneg_right h_num (by positivity)
        _ ≤ (M₂ * u ^ 2 * ((19 / 4) * r_0 ^ 2)) / ((1 / 8) * r_0 ^ 6) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_den
        _ = 38 * M₂ * u ^ 2 / r_0 ^ 4 := by field_simp; ring

    
    have hr1 : ρ * u ^ 2 / r_0 ^ 3 ≤ 1 / (2 * v_min ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (ρ * u ^ 2) * (2 * v_min ^ 2)
        _ = (2 * v_min * |u| * ρ) * (v_min * |u|) := by rw [← sq_abs u]; ring
        _ ≤ r_0 ^ 2 * r_0 := mul_le_mul h_amgm h_vmin_u (by positivity) (by positivity)
        _ = 1 * r_0 ^ 3 := by ring
    have hr2 : |u| ^ 3 / r_0 ^ 3 ≤ 1 / v_min ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc |u| ^ 3 * v_min ^ 3
        _ = (v_min * |u|) ^ 3 := by ring
        _ ≤ r_0 ^ 3 := pow_le_pow_left₀ (by positivity) h_vmin_u 3
        _ = 1 * r_0 ^ 3 := by ring
    have hr3 : ρ ^ 2 * |u| / r_0 ^ 3 ≤ 1 / (2 * v_min) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (ρ ^ 2 * |u|) * (2 * v_min)
        _ = (2 * v_min * |u| * ρ) * ρ := by ring
        _ ≤ r_0 ^ 2 * r_0 := mul_le_mul h_amgm h_rho_le (by positivity) (by positivity)
        _ = 1 * r_0 ^ 3 := by ring
    have hr4 : ρ ^ 2 * u ^ 2 / r_0 ^ 4 ≤ 1 / (4 * v_min ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (ρ ^ 2 * u ^ 2) * (4 * v_min ^ 2)
        _ = (2 * v_min * |u| * ρ) ^ 2 := by rw [← sq_abs u]; ring
        _ ≤ (r_0 ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h_amgm 2
        _ = 1 * r_0 ^ 4 := by ring
    have hr5 : ρ * |u| ^ 3 / r_0 ^ 4 ≤ 1 / (2 * v_min ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (ρ * |u| ^ 3) * (2 * v_min ^ 3)
        _ = (2 * v_min * |u| * ρ) * (v_min * |u|) ^ 2 := by ring
        _ ≤ r_0 ^ 2 * r_0 ^ 2 := mul_le_mul h_amgm h_vmin_u_sq (by positivity) (by positivity)
        _ = 1 * r_0 ^ 4 := by ring

    have h_ker_eq : bsKernel t u - g t u = E / D ^ 3 + A_0 * (1 / D ^ 3 - 1 / r_0 ^ 3) := by
      have hbs : bsKernel t u = A / D ^ 3 := by
        dsimp only [bsKernel]
        rw [hγ_deriv t, h_diff_eq]
      have hg_eq : g t u = A_0 / r_0 ^ 3 := by
        dsimp only [g, A_0, K_1, K_2, ω, r_0]
        rw [sub_div]
      rw [hbs, hg_eq, hA_eq]
      field_simp
      ring

    have h_term1 : |E / D ^ 3| ≤
        8 * ((2 * M₁ * M₂ * M_N' + M₁ * M₃) / (2 * v_min ^ 2) +
             (M₁ * M₂ ^ 2) / v_min ^ 3 +
             (M₂ * M_N') / (2 * v_min)) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < D ^ 3)]
      have hE_D3 : |E| / D ^ 3 ≤ 8 * (|E| / r_0 ^ 3) := by
        calc |E| / D ^ 3
          _ ≤ |E| / ((1 / 8) * r_0 ^ 3) :=
              div_le_div_of_nonneg_left (abs_nonneg E) (by positivity) hD3_lo
          _ = 8 * (|E| / r_0 ^ 3) := by field_simp
      have hE_r0 : |E| / r_0 ^ 3 ≤
          (2 * M₁ * M₂ * M_N' + M₁ * M₃) / (2 * v_min ^ 2) +
          (M₁ * M₂ ^ 2) / v_min ^ 3 +
          (M₂ * M_N') / (2 * v_min) := by
        calc |E| / r_0 ^ 3
          _ ≤ ((2 * M₁ * M₂ * M_N' + M₁ * M₃) * (ρ * u ^ 2) +
                (M₁ * M₂ ^ 2) * |u| ^ 3 +
                (M₂ * M_N') * (ρ ^ 2 * |u|)) / r_0 ^ 3 :=
              div_le_div_of_nonneg_right hE_bd (by positivity)
          _ = (2 * M₁ * M₂ * M_N' + M₁ * M₃) * (ρ * u ^ 2 / r_0 ^ 3) +
                (M₁ * M₂ ^ 2) * (|u| ^ 3 / r_0 ^ 3) +
                (M₂ * M_N') * (ρ ^ 2 * |u| / r_0 ^ 3) := by ring
          _ ≤ (2 * M₁ * M₂ * M_N' + M₁ * M₃) * (1 / (2 * v_min ^ 2)) +
                (M₁ * M₂ ^ 2) * (1 / v_min ^ 3) +
                (M₂ * M_N') * (1 / (2 * v_min)) := by gcongr
          _ = (2 * M₁ * M₂ * M_N' + M₁ * M₃) / (2 * v_min ^ 2) +
                (M₁ * M₂ ^ 2) / v_min ^ 3 +
                (M₂ * M_N') / (2 * v_min) := by ring
      linarith

    have h_term2 : |A_0 * (1 / D ^ 3 - 1 / r_0 ^ 3)| ≤
        38 * M₂ * ((M₁ * M_ω) / (4 * v_min ^ 2) + (M₁ * M₂) / (2 * v_min ^ 3)) := by
      rw [abs_mul]
      have hA0_u2 : |A_0| * u ^ 2 / r_0 ^ 4 ≤
          (M₁ * M_ω) / (4 * v_min ^ 2) + (M₁ * M₂) / (2 * v_min ^ 3) := by
        have h_mul : |A_0| * u ^ 2 ≤
            (M₁ * M_ω) * (ρ ^ 2 * u ^ 2) + (M₁ * M₂) * (ρ * |u| ^ 3) := by
          calc |A_0| * u ^ 2
            _ ≤ (M₁ * M_ω * ρ ^ 2 + M₁ * M₂ * ρ * |u|) * u ^ 2 :=
                mul_le_mul_of_nonneg_right hA0_bd (sq_nonneg u)
            _ = (M₁ * M_ω) * (ρ ^ 2 * u ^ 2) + (M₁ * M₂) * (ρ * |u| ^ 3) := by
                rw [← sq_abs u]; ring
        calc |A_0| * u ^ 2 / r_0 ^ 4
          _ ≤ ((M₁ * M_ω) * (ρ ^ 2 * u ^ 2) + (M₁ * M₂) * (ρ * |u| ^ 3)) / r_0 ^ 4 :=
              div_le_div_of_nonneg_right h_mul (by positivity)
          _ = (M₁ * M_ω) * (ρ ^ 2 * u ^ 2 / r_0 ^ 4) +
                (M₁ * M₂) * (ρ * |u| ^ 3 / r_0 ^ 4) := by ring
          _ ≤ (M₁ * M_ω) * (1 / (4 * v_min ^ 2)) +
                (M₁ * M₂) * (1 / (2 * v_min ^ 3)) := by gcongr
          _ = (M₁ * M_ω) / (4 * v_min ^ 2) + (M₁ * M₂) / (2 * v_min ^ 3) := by ring
      calc |A_0| * |1 / D ^ 3 - 1 / r_0 ^ 3|
        _ ≤ |A_0| * (38 * M₂ * u ^ 2 / r_0 ^ 4) :=
            mul_le_mul_of_nonneg_left h_inv_diff (abs_nonneg A_0)
        _ = 38 * M₂ * (|A_0| * u ^ 2 / r_0 ^ 4) := by ring
        _ ≤ 38 * M₂ * ((M₁ * M_ω) / (4 * v_min ^ 2) + (M₁ * M₂) / (2 * v_min ^ 3)) :=
            mul_le_mul_of_nonneg_left hA0_u2 (by positivity)

    rw [h_ker_eq]
    have h_tri := abs_add_le (E / D ^ 3) (A_0 * (1 / D ^ 3 - 1 / r_0 ^ 3))
    dsimp only [C_pt]
    linarith

  
  
  
  let J : ℝ → ℝ := fun t =>
    2 * ‖deriv K.curve t‖ * δ_c / Real.sqrt (‖deriv K.curve t‖ ^ 2 * δ_c ^ 2 + ρ ^ 2)

  have h_model_1d : ∀ t : ℝ,
      IntervalIntegrable (fun u => g t u) MeasureTheory.volume (-δ_c) δ_c ∧
      intervalIntegral (fun u => g t u) (-δ_c) δ_c MeasureTheory.volume =
        ((n : ℝ) + τ_tw t) * J t ∧
      |J t - 2| ≤ ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2) := by
    intro t
    set v : ℝ := ‖deriv K.curve t‖
    have hv_lo : v_min ≤ v := (hv_bd t).1
    have hv_gt : 0 < v := lt_of_lt_of_le hv_pos hv_lo
    set ω : ℝ := (n : ℝ) + τ_tw t
    set β : ℝ := det3Vec (deriv (deriv K.curve) t) (deriv K.curve t) (N t)
    set s : ℝ → ℝ := fun u => Real.sqrt (v ^ 2 * u ^ 2 + ρ ^ 2)
    have hs_pos : ∀ u : ℝ, 0 < s u := fun u => Real.sqrt_pos.mpr (by positivity)
    have hs_ne : ∀ u : ℝ, s u ≠ 0 := fun u => ne_of_gt (hs_pos u)
    have hs3_ne : ∀ u : ℝ, s u ^ 3 ≠ 0 := fun u => pow_ne_zero 3 (hs_ne u)
    have hs_cont : Continuous s :=
      ((continuous_const.mul (continuous_id.pow 2)).add continuous_const).sqrt

    let g₁ : ℝ → ℝ := fun u => ρ ^ 2 * v * ω / s u ^ 3
    let g₂ : ℝ → ℝ := fun u => ρ * u * β / s u ^ 3
    have hg₁_cont : Continuous g₁ :=
      continuous_const.div (hs_cont.pow 3) hs3_ne
    have hg₂_cont : Continuous g₂ :=
      ((continuous_const.mul continuous_id).mul continuous_const).div (hs_cont.pow 3) hs3_ne
    have hg₁_int : IntervalIntegrable g₁ MeasureTheory.volume (-δ_c) δ_c :=
      hg₁_cont.intervalIntegrable _ _
    have hg₂_int : IntervalIntegrable g₂ MeasureTheory.volume (-δ_c) δ_c :=
      hg₂_cont.intervalIntegrable _ _
    have hg_eq_sub : (fun u => g t u) = fun u => g₁ u - g₂ u := rfl
    have hg_int : IntervalIntegrable (fun u => g t u) MeasureTheory.volume (-δ_c) δ_c :=
      hg₁_int.sub hg₂_int

    
    let G₁ : ℝ → ℝ := fun u => ω * (v * u / s u)
    have hG₁_hd : ∀ u : ℝ, HasDerivAt G₁ (g₁ u) u := by
      intro u
      have hq_hd : HasDerivAt (fun x : ℝ => v ^ 2 * x ^ 2 + ρ ^ 2)
          (v ^ 2 * (2 * u ^ (2 - 1))) u :=
        ((hasDerivAt_pow 2 u).const_mul (v ^ 2)).add_const (ρ ^ 2)
      have hs_hd : HasDerivAt s ((v ^ 2 * (2 * u ^ (2 - 1))) / (2 * s u)) u :=
        hq_hd.sqrt (by positivity)
      have hvu_hd : HasDerivAt (fun x : ℝ => v * x) (v * 1) u :=
        (hasDerivAt_id u).const_mul v
      have hdiv_hd := (hvu_hd.div hs_hd (hs_ne u)).const_mul ω
      have hs_sq : s u ^ 2 = v ^ 2 * u ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
      convert hdiv_hd using 1
      have h1 : v * 1 * s u - v * u * ((v ^ 2 * (2 * u ^ (2 - 1))) / (2 * s u)) =
          (v * s u ^ 2 - v ^ 3 * u ^ 2) / s u := by
        norm_num
        field_simp [hs_ne u]
      have h2 : v * s u ^ 2 - v ^ 3 * u ^ 2 = ρ ^ 2 * v := by
        rw [hs_sq]
        ring
      rw [h1, h2]
      dsimp only [g₁]
      ring

    have hint_g₁ : intervalIntegral g₁ (-δ_c) δ_c MeasureTheory.volume = ω * J t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hG₁_hd u) hg₁_int]
      dsimp only [G₁, J, s, v]
      have h_even : v ^ 2 * (-δ_c) ^ 2 + ρ ^ 2 = v ^ 2 * δ_c ^ 2 + ρ ^ 2 := by ring
      rw [h_even]
      ring

    
    have hg₂_odd : ∀ u : ℝ, g₂ (-u) = -g₂ u := by
      intro u
      dsimp only [g₂, s]
      have h_even : v ^ 2 * (-u) ^ 2 + ρ ^ 2 = v ^ 2 * u ^ 2 + ρ ^ 2 := by ring
      rw [h_even]
      ring
    have hint_g₂ : intervalIntegral g₂ (-δ_c) δ_c MeasureTheory.volume = 0 := by
      have h1 : intervalIntegral (fun u => g₂ (-u)) (-δ_c) δ_c MeasureTheory.volume =
          intervalIntegral g₂ (-δ_c) δ_c MeasureTheory.volume := by
        have hc := intervalIntegral.integral_comp_neg g₂ (a := -δ_c) (b := δ_c)
        rwa [neg_neg] at hc
      have h2 : intervalIntegral (fun u => g₂ (-u)) (-δ_c) δ_c MeasureTheory.volume =
          -intervalIntegral g₂ (-δ_c) δ_c MeasureTheory.volume := by
        rw [show (fun u => g₂ (-u)) = (fun u => -g₂ u) from funext hg₂_odd]
        exact intervalIntegral.integral_neg
      linarith

    have hint_g : intervalIntegral (fun u => g t u) (-δ_c) δ_c MeasureTheory.volume = ω * J t := by
      rw [hg_eq_sub, intervalIntegral.integral_sub hg₁_int hg₂_int, hint_g₁, hint_g₂, sub_zero]

    
    set a : ℝ := v * δ_c
    have ha_lo : v_min * δ_c ≤ a := mul_le_mul_of_nonneg_right hv_lo (le_of_lt hδ_c_pos)
    have ha_pos : 0 < a := by positivity
    set S : ℝ := Real.sqrt (a ^ 2 + ρ ^ 2)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    have hS_sq : S ^ 2 = a ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
    have ha_le_S : a ≤ S := by nlinarith [sq_nonneg ρ]
    have hJ_eq : J t = 2 * a / S := by
      dsimp only [J, a, S, v]
      have h_in : v ^ 2 * δ_c ^ 2 + ρ ^ 2 = (v * δ_c) ^ 2 + ρ ^ 2 := by ring
      rw [h_in]
      ring
    have hJ_le_2 : 2 * a / S ≤ 2 := by
      rw [div_le_iff₀ hS_pos]
      linarith
    have h_gap : |J t - 2| ≤ ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2) := by
      rw [hJ_eq, abs_of_nonpos (by linarith)]
      have h_conj : -(2 * a / S - 2) = 2 * ρ ^ 2 / (S * (S + a)) := by
        have hSa_ne : S + a ≠ 0 := by positivity
        field_simp [hS_ne, hSa_ne]
        nlinarith [hS_sq]
      have h_den_lo : 2 * (v_min ^ 2 * δ_c ^ 2) ≤ S * (S + a) := by
        have h1 : (v_min * δ_c) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha_lo 2
        have h2 : 2 * a ^ 2 ≤ S * (S + a) := by nlinarith
        nlinarith
      rw [h_conj]
      calc 2 * ρ ^ 2 / (S * (S + a))
        _ ≤ 2 * ρ ^ 2 / (2 * (v_min ^ 2 * δ_c ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_den_lo
        _ = ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2) := by field_simp

    exact ⟨hg_int, hint_g, h_gap⟩

  
  
  
  let u_cl : ℝ → ℝ := fun u => max (-δ_c) (min δ_c u)
  have hu_cl_cont : Continuous u_cl :=
    continuous_const.max (continuous_const.min continuous_id)
  have hu_cl_mem : ∀ u : ℝ, u_cl u ∈ Set.Icc (-δ_c) δ_c := by
    intro u
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hu_cl_id : ∀ u ∈ Set.Icc (-δ_c) δ_c, u_cl u = u := by
    intro u hu
    dsimp only [u_cl]
    rw [min_eq_right hu.2, max_eq_right hu.1]

  let K_cl : ℝ → ℝ → ℝ := fun t u => bsKernel t (u_cl u)
  have hK_cont : Continuous K.curve := K.smooth.continuous
  have hK'_cont : Continuous (deriv K.curve) := K.smooth.continuous_deriv (by simp)
  have hγ_cont : Continuous γ_push := hγ_smooth.continuous
  have hγ'_cont : Continuous (deriv γ_push) := hγ_smooth.continuous_deriv (by simp)

  have h_det_cont : ∀ {F₁ F₂ F₃ : ℝ × ℝ → R3},
      Continuous F₁ → Continuous F₂ → Continuous F₃ →
      Continuous (fun p : ℝ × ℝ => det3Vec (F₁ p) (F₂ p) (F₃ p)) := by
    intro F₁ F₂ F₃ h1 h2 h3
    have hc : ∀ (F : ℝ × ℝ → R3), Continuous F → ∀ i : Fin 3, Continuous (fun p => F p i) :=
      fun F hF i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hF
    dsimp only [det3Vec]
    exact (((hc F₁ h1 0).mul (((hc F₂ h2 1).mul (hc F₃ h3 2)).sub
              ((hc F₂ h2 2).mul (hc F₃ h3 1)))).sub
           ((hc F₁ h1 1).mul (((hc F₂ h2 0).mul (hc F₃ h3 2)).sub
              ((hc F₂ h2 2).mul (hc F₃ h3 0))))).add
          ((hc F₁ h1 2).mul (((hc F₂ h2 0).mul (hc F₃ h3 1)).sub
              ((hc F₂ h2 1).mul (hc F₃ h3 0))))

  have hK_cl_cont : Continuous (Function.uncurry K_cl) := by
    have h_arg : Continuous (fun p : ℝ × ℝ => p.1 + u_cl p.2) :=
      continuous_fst.add (hu_cl_cont.comp continuous_snd)
    have hF1 : Continuous (fun p : ℝ × ℝ => deriv K.curve (p.1 + u_cl p.2)) :=
      hK'_cont.comp h_arg
    have hF2 : Continuous (fun p : ℝ × ℝ => deriv γ_push p.1) :=
      hγ'_cont.comp continuous_fst
    have hF3 : Continuous (fun p : ℝ × ℝ => K.curve (p.1 + u_cl p.2) - γ_push p.1) :=
      (hK_cont.comp h_arg).sub (hγ_cont.comp continuous_fst)
    have h_den_ne : ∀ p : ℝ × ℝ, ‖K.curve (p.1 + u_cl p.2) - γ_push p.1‖ ^ 3 ≠ 0 := by
      intro p
      have hne := (h_pt p.1 (u_cl p.2) (hu_cl_mem p.2)).1
      exact pow_ne_zero 3 (norm_ne_zero_iff.mpr hne)
    exact (h_det_cont hF1 hF2 hF3).div (hF3.norm.pow 3) h_den_ne

  have huIcc_eq : Set.uIcc (-δ_c) δ_c = Set.Icc (-δ_c) δ_c :=
    Set.uIcc_of_le (by linarith)
  have huIoc_sub : Set.uIoc (-δ_c) δ_c ⊆ Set.Icc (-δ_c) δ_c := by
    rw [Set.uIoc_of_le (by linarith)]
    exact Set.Ioc_subset_Icc_self

  have hbs_int : ∀ t : ℝ, IntervalIntegrable (fun u => bsKernel t u) MeasureTheory.volume (-δ_c) δ_c := by
    intro t
    have h_cl_t : Continuous (fun u => K_cl t u) :=
      hK_cl_cont.comp (continuous_const.prodMk continuous_id)
    have h_congr : ContinuousOn (fun u => bsKernel t u) (Set.uIcc (-δ_c) δ_c) := by
      refine h_cl_t.continuousOn.congr ?_
      intro u hu
      rw [huIcc_eq] at hu
      dsimp only [K_cl]
      rw [hu_cl_id u hu]
    exact h_congr.intervalIntegrable

  let I_in : ℝ → ℝ := fun t =>
    intervalIntegral (fun u => bsKernel t u) (-δ_c) δ_c MeasureTheory.volume
  have hI_in_eq_cl : I_in = fun t =>
      intervalIntegral (fun u => K_cl t u) (-δ_c) δ_c MeasureTheory.volume := by
    funext t
    refine intervalIntegral.integral_congr ?_
    intro u hu
    rw [huIcc_eq] at hu
    dsimp only [K_cl]
    rw [hu_cl_id u hu]

  have hI_in_cont : Continuous I_in := by
    rw [hI_in_eq_cl]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hK_cl_cont (-δ_c) δ_c

  have hJ_cont : Continuous J := by
    have h_num : Continuous (fun t => 2 * ‖deriv K.curve t‖ * δ_c) :=
      (continuous_const.mul hK'_cont.norm).mul continuous_const
    have h_den : Continuous (fun t => Real.sqrt (‖deriv K.curve t‖ ^ 2 * δ_c ^ 2 + ρ ^ 2)) :=
      (((hK'_cont.norm.pow 2).mul continuous_const).add continuous_const).sqrt
    exact h_num.div h_den (fun t => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

  let f_rem : ℝ → ℝ := fun t => I_in t - ((n : ℝ) + τ_tw t) * J t
  let f_gap : ℝ → ℝ := fun t => (n : ℝ) * (J t - 2)
  let f_const : ℝ → ℝ := fun _ => 2 * (n : ℝ)
  let f_tw : ℝ → ℝ := fun t => τ_tw t * J t

  have hf_rem_bd : ∀ t : ℝ, |f_rem t| ≤ 2 * C_pt * δ_c := by
    intro t
    have hf_eq : f_rem t =
        intervalIntegral (fun u => bsKernel t u - g t u) (-δ_c) δ_c MeasureTheory.volume := by
      dsimp only [f_rem, I_in]
      rw [← (h_model_1d t).2.1, ← intervalIntegral.integral_sub (hbs_int t) (h_model_1d t).1]
    rw [hf_eq, ← Real.norm_eq_abs]
    have h_int_bd : ‖intervalIntegral (fun u => bsKernel t u - g t u)
          (-δ_c) δ_c MeasureTheory.volume‖ ≤ C_pt * |δ_c - (-δ_c)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro u hu
      rw [Real.norm_eq_abs]
      exact (h_pt t u (huIoc_sub hu)).2
    have h_len : |δ_c - (-δ_c)| = 2 * δ_c := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [h_len] at h_int_bd
    linarith

  have hf_gap_bd : ∀ t : ℝ, |f_gap t| ≤ |(n : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2) := by
    intro t
    dsimp only [f_gap]
    rw [abs_mul]
    calc |(n : ℝ)| * |J t - 2|
      _ ≤ |(n : ℝ)| * (ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2)) :=
          mul_le_mul_of_nonneg_left (h_model_1d t).2.2 (abs_nonneg _)
      _ = |(n : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2) := by ring

  have hf_rem_int : IntervalIntegrable f_rem MeasureTheory.volume 0 (2 * Real.pi) :=
    (hI_in_cont.sub ((continuous_const.add hτ_cont).mul hJ_cont)).intervalIntegrable _ _
  have hf_gap_int : IntervalIntegrable f_gap MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hJ_cont.sub continuous_const)).intervalIntegrable _ _
  have hf_const_int : IntervalIntegrable f_const MeasureTheory.volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hf_tw_int : IntervalIntegrable f_tw MeasureTheory.volume 0 (2 * Real.pi) :=
    (hτ_cont.mul hJ_cont).intervalIntegrable _ _

  have hI_split : I_in = fun t => (f_rem t + f_gap t) + (f_const t + f_tw t) := by
    funext t; dsimp only [f_rem, f_gap, f_const, f_tw]; ring

  have h_outer_eq :
      (1 / (4 * Real.pi)) * intervalIntegral I_in 0 (2 * Real.pi) MeasureTheory.volume -
        ((n : ℝ) + T_tw) =
      (1 / (4 * Real.pi)) * intervalIntegral f_rem 0 (2 * Real.pi) MeasureTheory.volume +
      (1 / (4 * Real.pi)) * intervalIntegral f_gap 0 (2 * Real.pi) MeasureTheory.volume := by
    have h_int_in : intervalIntegral I_in 0 (2 * Real.pi) MeasureTheory.volume =
        (intervalIntegral f_rem 0 (2 * Real.pi) MeasureTheory.volume +
         intervalIntegral f_gap 0 (2 * Real.pi) MeasureTheory.volume) +
        (intervalIntegral f_const 0 (2 * Real.pi) MeasureTheory.volume +
         intervalIntegral f_tw 0 (2 * Real.pi) MeasureTheory.volume) := by
      rw [hI_split,
        intervalIntegral.integral_add (hf_rem_int.add hf_gap_int) (hf_const_int.add hf_tw_int),
        intervalIntegral.integral_add hf_rem_int hf_gap_int,
        intervalIntegral.integral_add hf_const_int hf_tw_int]
    have h_int_const : intervalIntegral f_const 0 (2 * Real.pi) MeasureTheory.volume =
        4 * Real.pi * (n : ℝ) := by
      dsimp only [f_const]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hT_tw_eq : T_tw =
        (1 / (4 * Real.pi)) * intervalIntegral f_tw 0 (2 * Real.pi) MeasureTheory.volume := rfl
    rw [h_int_in, h_int_const, hT_tw_eq]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne]
    ring

  have h_len_2pi : |2 * Real.pi - 0| = 2 * Real.pi := by
    rw [sub_zero, abs_of_pos (by positivity)]

  have h_rem_outer :
      |(1 / (4 * Real.pi)) * intervalIntegral f_rem 0 (2 * Real.pi) MeasureTheory.volume| ≤
        C_pt * δ_c := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi)), ← Real.norm_eq_abs]
    have h_bd : ‖intervalIntegral f_rem 0 (2 * Real.pi) MeasureTheory.volume‖ ≤
        (2 * C_pt * δ_c) * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro t _
      rw [Real.norm_eq_abs]
      exact hf_rem_bd t
    rw [h_len_2pi] at h_bd
    calc (1 / (4 * Real.pi)) * ‖intervalIntegral f_rem 0 (2 * Real.pi) MeasureTheory.volume‖
      _ ≤ (1 / (4 * Real.pi)) * ((2 * C_pt * δ_c) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left h_bd (by positivity)
      _ = C_pt * δ_c := by field_simp [Real.pi_ne_zero]; ring

  have h_gap_outer :
      |(1 / (4 * Real.pi)) * intervalIntegral f_gap 0 (2 * Real.pi) MeasureTheory.volume| ≤
        |(n : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi)), ← Real.norm_eq_abs]
    have h_bd : ‖intervalIntegral f_gap 0 (2 * Real.pi) MeasureTheory.volume‖ ≤
        (|(n : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2)) * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro t _
      rw [Real.norm_eq_abs]
      exact hf_gap_bd t
    rw [h_len_2pi] at h_bd
    calc (1 / (4 * Real.pi)) * ‖intervalIntegral f_gap 0 (2 * Real.pi) MeasureTheory.volume‖
      _ ≤ (1 / (4 * Real.pi)) * ((|(n : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2)) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left h_bd (by positivity)
      _ = (1 / 2) * (|(n : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2)) := by
          field_simp [Real.pi_ne_zero]; ring
      _ ≤ |(n : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2) := by
          have h_nn : 0 ≤ |(n : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2) := by positivity
          linarith

  change |(1 / (4 * Real.pi)) * intervalIntegral I_in 0 (2 * Real.pi) MeasureTheory.volume -
      ((n : ℝ) + T_tw)| ≤ C_pt * δ_c + |(n : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2)
  rw [h_outer_eq]
  exact le_trans (abs_add_le _ _) (add_le_add h_rem_outer h_gap_outer)


theorem rbg_tube_twisted_pushoff_linking : RBGGaussHomotopyInv →
    ∀ (K : Knot) (m k : ℤ) (τ : ℝ × (ℝ × ℝ) → R3),
      IsFramedTube K m τ →
      gaussLinking K.curve
        (fun θ => τ (θ, ((1 / 2) * Real.cos ((k : ℝ) * θ), (1 / 2) * Real.sin ((k : ℝ) * θ)))) =
        (m : ℝ) + (k : ℝ) :=
by
  intro hGauss K m k τ hTube
  obtain ⟨v_min, c_ch, M₁, M₂, M₃, hv_pos, hc_pos, hM₁_pos, hM₂_pos, hM₃_pos,
      hv_bd, hM₂_bd, hLip0, hLip1, hChord, hTay0, hTay1⟩ :=
    rbg_knot_chord_arc_and_taylor2 K
  obtain ⟨e₁, e₂, ρ_hom, hρ_hom, he₁, he₂, he_per, he_frame, hHom⟩ :=
    rbg_framed_tube_orthonormal_pushoff_homotopy hGauss K m τ c_ch M₂
      hTube hc_pos hM₂_pos hChord hTay0
  obtain ⟨δ_k, C_k, hδ_k, hC_k, hNear_k⟩ :=
    rbg_near_diagonal_biot_savart_asymptotic K e₁ e₂ v_min M₁ M₂ M₃ k
      he₁ he₂ he_per he_frame hv_pos hM₁_pos hM₂_pos hM₃_pos
      hv_bd hM₂_bd hLip0 hLip1 hTay0 hTay1
  obtain ⟨δ_0, C_0, hδ_0, hC_0, hNear_0⟩ :=
    rbg_near_diagonal_biot_savart_asymptotic K e₁ e₂ v_min M₁ M₂ M₃ 0
      he₁ he₂ he_per he_frame hv_pos hM₁_pos hM₂_pos hM₃_pos
      hv_bd hM₂_bd hLip0 hLip1 hTay0 hTay1
  have hPush0_curve :
      (fun θ : ℝ => τ (θ, ((1 / 2) * Real.cos (((0 : ℤ) : ℝ) * θ),
                           (1 / 2) * Real.sin (((0 : ℤ) : ℝ) * θ)))) =
      (fun θ : ℝ => τ (θ, (1 / 2, 0))) := by
    funext θ
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  have hLk0 :
      gaussLinking K.curve
        (fun θ : ℝ => τ (θ, ((1 / 2) * Real.cos (((0 : ℤ) : ℝ) * θ),
                             (1 / 2) * Real.sin (((0 : ℤ) : ℝ) * θ)))) = (m : ℝ) := by
    rw [hPush0_curve]
    exact hTube.2.2.2.2.2
  set L_lhs := gaussLinking K.curve
    (fun θ => τ (θ, ((1 / 2) * Real.cos ((k : ℝ) * θ), (1 / 2) * Real.sin ((k : ℝ) * θ))))
  by_contra hne
  have hDiff_pos : 0 < |L_lhs - ((m : ℝ) + (k : ℝ))| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set ε : ℝ := |L_lhs - ((m : ℝ) + (k : ℝ))| / 2
  have hε_pos : 0 < ε := half_pos hDiff_pos
  set δ_c : ℝ := min (min δ_k δ_0 / 2) (ε / (4 * (C_k + C_0 + 1)))
  have hδk_pos : 0 < δ_k := hδ_k.1
  have hδk_lt : δ_k < Real.pi := hδ_k.2
  have hδ0_pos : 0 < δ_0 := hδ_0.1
  have hδ0_lt : δ_0 < Real.pi := hδ_0.2
  have hCk0_pos : 0 < 4 * (C_k + C_0 + 1) := by linarith
  have hδc_pos : 0 < δ_c := lt_min (half_pos (lt_min hδk_pos hδ0_pos)) (div_pos hε_pos hCk0_pos)
  have hδc_le_half : δ_c ≤ min δ_k δ_0 / 2 := min_le_left _ _
  have h_min_le_k : min δ_k δ_0 ≤ δ_k := min_le_left _ _
  have h_min_le_0 : min δ_k δ_0 ≤ δ_0 := min_le_right _ _
  have hδc_lt_k : δ_c < δ_k := by linarith
  have hδc_lt_0 : δ_c < δ_0 := by linarith
  have hδc_lt_pi : δ_c < Real.pi := by linarith
  have hδc_le_eps : δ_c ≤ ε / (4 * (C_k + C_0 + 1)) := min_le_right _ _
  have hδc_Ck0 : (C_k + C_0) * δ_c ≤ ε / 4 := by
    calc (C_k + C_0) * δ_c
      _ ≤ (C_k + C_0 + 1) * δ_c := by nlinarith
      _ ≤ (C_k + C_0 + 1) * (ε / (4 * (C_k + C_0 + 1))) :=
          mul_le_mul_of_nonneg_left hδc_le_eps (by linarith)
      _ = ε / 4 := by
          have hne_c : C_k + C_0 + 1 ≠ 0 := by linarith
          field_simp [hne_c]
  obtain ⟨C_far, hC_far, hFar⟩ :=
    rbg_gauss_linking_periodic_shift_far_diff K e₁ e₂ c_ch M₁ k δ_c
      he₁ he₂ he_per (fun t => ⟨(he_frame t).1, (he_frame t).2.1, (he_frame t).2.2.2.2.1⟩)
      hc_pos hM₁_pos (fun t => (hv_bd t).2) hLip0 hChord ⟨hδc_pos, hδc_lt_pi⟩
  set ρ₁ : ℝ := min ρ_hom (min (1 / 2) (c_ch * δ_c / 2))
  set ρ₂ : ℝ := min 1 (min (ε / (4 * C_far)) (v_min ^ 2 * δ_c ^ 2 * ε / (4 * (|(k : ℝ)| + 1))))
  set ρ : ℝ := min ρ₁ ρ₂
  have hvδ_pos : 0 < v_min ^ 2 * δ_c ^ 2 := by positivity
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ_hom (lt_min (by norm_num) (by positivity))
  have hρ₂_pos : 0 < ρ₂ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
  have hρ_le_1 : ρ ≤ ρ₁ := min_le_left _ _
  have hρ_le_2 : ρ ≤ ρ₂ := min_le_right _ _
  have hρ_hom_mem : ρ ∈ Set.Ioc (0 : ℝ) ρ_hom :=
    ⟨hρ_pos, le_trans hρ_le_1 (min_le_left _ _)⟩
  have hρ_far_mem : ρ ∈ Set.Ioc (0 : ℝ) (min (1 / 2) (c_ch * δ_c / 2)) :=
    ⟨hρ_pos, le_trans hρ_le_1 (min_le_right _ _)⟩
  have hρ_half_mem : ρ ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨hρ_pos, le_trans (le_trans hρ_le_1 (min_le_right _ _)) (min_le_left _ _)⟩
  have hρ_le_far : ρ ≤ ε / (4 * C_far) :=
    le_trans hρ_le_2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hCfar_ρ : C_far * ρ ≤ ε / 4 := by
    calc C_far * ρ
      _ ≤ C_far * (ε / (4 * C_far)) := mul_le_mul_of_nonneg_left hρ_le_far (le_of_lt hC_far)
      _ = ε / 4 := by
          have hne_f : C_far ≠ 0 := ne_of_gt hC_far
          field_simp [hne_f]
  have hρ_le_one : ρ ≤ 1 := le_trans hρ_le_2 (min_le_left _ _)
  have hρ_sq_le : ρ ^ 2 ≤ ρ := by nlinarith
  have hρ_le_k : ρ ≤ v_min ^ 2 * δ_c ^ 2 * ε / (4 * (|(k : ℝ)| + 1)) :=
    le_trans hρ_le_2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hk_ρ : |(k : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2) ≤ ε / 4 := by
    have hk_nonneg : 0 ≤ |(k : ℝ)| := abs_nonneg _
    have h_num : |(k : ℝ)| * ρ ^ 2 ≤ (|(k : ℝ)| + 1) * ρ := by nlinarith
    calc |(k : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2)
      _ ≤ ((|(k : ℝ)| + 1) * ρ) / (v_min ^ 2 * δ_c ^ 2) :=
          div_le_div_of_nonneg_right h_num (le_of_lt hvδ_pos)
      _ ≤ ((|(k : ℝ)| + 1) * (v_min ^ 2 * δ_c ^ 2 * ε / (4 * (|(k : ℝ)| + 1)))) /
            (v_min ^ 2 * δ_c ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hvδ_pos)
          exact mul_le_mul_of_nonneg_left hρ_le_k (by positivity)
      _ = ε / 4 := by
          have hne_k : |(k : ℝ)| + 1 ≠ 0 := by positivity
          have hne_v : v_min ≠ 0 := ne_of_gt hv_pos
          have hne_d : δ_c ≠ 0 := ne_of_gt hδc_pos
          field_simp [hne_k, hne_v, hne_d]
  let γ_push := fun (n : ℤ) (t : ℝ) =>
    K.curve t + ρ • (Real.cos ((n : ℝ) * t) • e₁ t + Real.sin ((n : ℝ) * t) • e₂ t)
  let bsKernel := fun (n : ℤ) (t u : ℝ) =>
    det3Vec (deriv K.curve (t + u)) (deriv (γ_push n) t)
      (K.curve (t + u) - γ_push n t) / ‖K.curve (t + u) - γ_push n t‖ ^ 3
  let N_int := fun (n : ℤ) =>
    (1 / (4 * Real.pi)) *
      intervalIntegral
        (fun t => intervalIntegral (fun u => bsKernel n t u) (-δ_c) δ_c MeasureTheory.volume)
        0 (2 * Real.pi) MeasureTheory.volume
  let T_tw :=
    (1 / (4 * Real.pi)) *
      intervalIntegral
        (fun t =>
          inner ℝ (deriv e₁ t) (e₂ t) *
            (2 * ‖deriv K.curve t‖ * δ_c /
              Real.sqrt (‖deriv K.curve t‖ ^ 2 * δ_c ^ 2 + ρ ^ 2)))
        0 (2 * Real.pi) MeasureTheory.volume
  obtain ⟨hDisj_k, hEq_k⟩ := hHom k ρ hρ_hom_mem
  obtain ⟨hDisj_0, hEq_0⟩ := hHom 0 ρ hρ_hom_mem
  have hLk_eq : L_lhs = gaussLinking K.curve (γ_push k) := hEq_k
  have hL0_eq : (m : ℝ) = gaussLinking K.curve (γ_push 0) := hLk0.symm.trans hEq_0
  have hFar_bd :
      |(gaussLinking K.curve (γ_push k) - gaussLinking K.curve (γ_push 0)) -
        (N_int k - N_int 0)| ≤ C_far * ρ :=
    hFar ρ hρ_far_mem hDisj_k hDisj_0
  have hNear_k_bd :
      |N_int k - ((k : ℝ) + T_tw)| ≤ C_k * δ_c + |(k : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2) :=
    hNear_k δ_c ⟨hδc_pos, hδc_lt_k⟩ ρ hρ_half_mem
  have hNear_0_bd :
      |N_int 0 - (((0 : ℤ) : ℝ) + T_tw)| ≤
        C_0 * δ_c + |((0 : ℤ) : ℝ)| * ρ ^ 2 / (v_min ^ 2 * δ_c ^ 2) :=
    hNear_0 δ_c ⟨hδc_pos, hδc_lt_0⟩ ρ hρ_half_mem
  rw [Int.cast_zero, abs_zero, zero_mul, zero_div, add_zero, zero_add] at hNear_0_bd
  rw [abs_le] at hFar_bd hNear_k_bd hNear_0_bd
  have h_abs_goal : |L_lhs - ((m : ℝ) + (k : ℝ))| ≤ 3 * ε / 4 := by
    rw [abs_le]
    constructor <;> linarith
  have h_two_eps : |L_lhs - ((m : ℝ) + (k : ℝ))| = 2 * ε := by
    dsimp [ε]
    ring
  linarith


theorem rbg_align_handle2_subscale_diffeo : ∀ (δ₁ : ℝ) (Φ_tr : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ)) (α : ℝ → ℝ),
      0 < δ₁ →
      ContDiff ℝ (⊤ : ℕ∞) Φ_tr →
      (∀ θ : ℝ, Φ_tr (θ, (0, 0)) = (θ, (0, 0))) →
      (∀ θ : ℝ, ∀ v : ℝ × ℝ,
        Φ_tr (θ + 2 * Real.pi, v) = ((Φ_tr (θ, v)).1 + 2 * Real.pi, (Φ_tr (θ, v)).2)) →
      (∀ θ : ℝ, ∀ v ∈ openDisk2 δ₁, (Φ_tr (θ, v)).2 ∈ openDisk2 (1 / 2)) →
      ContDiff ℝ (⊤ : ℕ∞) α →
      (∀ θ : ℝ, α (θ + 2 * Real.pi) = α θ) →
      (∀ θ : ℝ,
        let L_w := fun w : ℝ × ℝ => fderiv ℝ (Prod.snd ∘ Φ_tr) (θ, (0, 0)) (0, w)
        0 < (L_w (1, 0)).1 * (L_w (0, 1)).2 - (L_w (1, 0)).2 * (L_w (0, 1)).1 ∧
        ∃ a : ℝ, 0 < a ∧ L_w (1, 0) = (a * Real.cos (α θ), a * Real.sin (α θ))) →
      ∃ (δ₀ : ℝ) (Ψ_hdl : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)),
        δ₀ ∈ Set.Ioo (0 : ℝ) δ₁ ∧
        ContDiff ℝ (⊤ : ℕ∞) Ψ_hdl ∧
        Set.MapsTo Ψ_hdl handle2 handle2 ∧
        Set.InjOn Ψ_hdl handle2 ∧
        (∀ p ∈ handle2, Function.Bijective (fderiv ℝ Ψ_hdl p)) ∧
        (∀ p ∈ handle2, (Ψ_hdl p).1.1 ^ 2 + (Ψ_hdl p).1.2 ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2) ∧
        (∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
          Ψ_hdl ((r * Real.cos θ, r * Real.sin θ), w) =
            ((r * Real.cos (Φ_tr (θ, (δ₀ * w.1, δ₀ * w.2))).1,
              r * Real.sin (Φ_tr (θ, (δ₀ * w.1, δ₀ * w.2))).1),
             (Φ_tr (θ, (δ₀ * w.1, δ₀ * w.2))).2)) :=
by
  intro δ₁ Φ_tr α hδ₁ hΦ_smooth hΦ_zero hΦ_per _hΦ_tube hα_smooth hα_per hL_w

  
  
  
  have h_sq_zero : ∀ {z : ℝ × ℝ}, z.1 ^ 2 + z.2 ^ 2 ≤ 0 → z = (0, 0) := by
    intro z hz
    exact Prod.ext (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])
                   (by nlinarith [sq_nonneg z.1, sq_nonneg z.2])

  have h_disk_norm : ∀ {w : ℝ × ℝ} {R : ℝ}, 0 < R → w ∈ openDisk2 R → ‖w‖ < R := by
    intro w R hR hw
    have hw_sq : w.1 ^ 2 + w.2 ^ 2 < R ^ 2 := hw
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
    exact ⟨abs_lt.mpr ⟨by nlinarith [sq_nonneg w.2], by nlinarith [sq_nonneg w.2]⟩,
           abs_lt.mpr ⟨by nlinarith [sq_nonneg w.1], by nlinarith [sq_nonneg w.1]⟩⟩

  have h_norm_to_disk : ∀ {w : ℝ × ℝ}, ‖w‖ < 1 / 3 → w ∈ openDisk2 (1 / 2) := by
    intro w hw
    show w.1 ^ 2 + w.2 ^ 2 < (1 / 2 : ℝ) ^ 2
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hw
    have h1 := abs_lt.mp hw.1
    have h2 := abs_lt.mp hw.2
    nlinarith

  have h_per_int :
      ∀ {β_t : Type} (g : ℝ → β_t), (∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) →
        ∀ (k : ℤ) (θ : ℝ), g (θ + (k : ℝ) * (2 * Real.pi)) = g θ := by
    intro β_t g hg k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ i hi =>
        intro θ
        have h_arg : θ + (((i : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (θ + ((i : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [h_arg, hg, hi]
    | pred i hi =>
        intro θ
        have hi' := hi θ
        have h_arg : (θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
            θ + (-(i : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        push_cast at hi' h_arg ⊢
        rw [← hg, h_arg, hi']

  have h_mod_two_pi :
      ∀ θ : ℝ, ∃ (θ_red : ℝ) (k : ℤ),
        θ_red ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ θ = θ_red + (k : ℝ) * (2 * Real.pi) := by
    intro θ
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let k : ℤ := Int.floor (θ / (2 * Real.pi))
    refine ⟨θ - (k : ℝ) * (2 * Real.pi), k, ⟨?_, ?_⟩, by ring⟩
    · have hk : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
      have hk' : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi).mp hk
      linarith
    · have hk : θ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hk' : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hk
      linarith

  have h_cos_sin_inj :
      ∀ {φ₁ φ₂ : ℝ}, Real.cos φ₁ = Real.cos φ₂ → Real.sin φ₁ = Real.sin φ₂ →
        ∃ k : ℤ, φ₁ = φ₂ + (k : ℝ) * (2 * Real.pi) := by
    intro φ₁ φ₂ hc hs
    have h_ang : (φ₁ : Real.Angle) = (φ₂ : Real.Angle) := Real.Angle.cos_sin_inj hc hs
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h_ang
    rcases h_ang with ⟨k, hk⟩
    exact ⟨k, by linarith⟩

  have h_dir_smooth :
      ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
        ContDiff ℝ (⊤ : ℕ∞) f → ∀ d : E, ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x d) := by
    intro E F _ _ _ _ f hf d
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × E => (fderiv ℝ f p.1) p.2) :=
      hf.contDiff_fderiv_apply (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))
    exact h1.comp (contDiff_id.prodMk contDiff_const)

  have h_mvt_Icc :
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {a b C : ℝ} {g g' : ℝ → F},
        (∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t) →
        (∀ t ∈ Set.Icc a b, ‖g' t‖ ≤ C) →
        ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
          ‖g t₁ - g t₂‖ ≤ C * |t₁ - t₂| := by
    intro F _ _ a b C g g' hd hb t₁ t₂ ht₁ ht₂
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt) hb (convex_Icc a b) ht₂ ht₁
    rwa [Real.norm_eq_abs] at h

  have h_mvt_box :
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {g : ℝ × (ℝ × ℝ) → F}, ContDiff ℝ (⊤ : ℕ∞) g →
        ∀ {θ R C : ℝ}, 0 ≤ C →
        (∀ u : ℝ × ℝ, ‖u‖ ≤ R → ‖fderiv ℝ g (θ, u) ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))‖ ≤ C) →
        (∀ u : ℝ × ℝ, ‖u‖ ≤ R → ‖fderiv ℝ g (θ, u) ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))‖ ≤ C) →
        ∀ {u v : ℝ × ℝ}, ‖u‖ ≤ R → ‖v‖ ≤ R →
          ‖g (θ, u) - g (θ, v)‖ ≤ 2 * C * ‖u - v‖ := by
    intro F _ _ g hg θ R C hC hb1 hb2 u v hu hv
    have hd : Differentiable ℝ g := hg.differentiable (by simp)
    have hu_comp : |u.1| ≤ R ∧ |u.2| ≤ R := by
      rwa [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hu
    have hv_comp : |v.1| ≤ R ∧ |v.2| ≤ R := by
      rwa [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hv
    have hs1 : u.1 ∈ Set.Icc (-R) R := abs_le.mp hu_comp.1
    have hs2 : v.1 ∈ Set.Icc (-R) R := abs_le.mp hv_comp.1
    have ht1 : u.2 ∈ Set.Icc (-R) R := abs_le.mp hu_comp.2
    have ht2 : v.2 ∈ Set.Icc (-R) R := abs_le.mp hv_comp.2
    have h_seg1 : ‖g (θ, (u.1, u.2)) - g (θ, (v.1, u.2))‖ ≤ C * |u.1 - v.1| := by
      refine h_mvt_Icc (g := fun s => g (θ, (s, u.2)))
        (g' := fun s => fderiv ℝ g (θ, (s, u.2)) ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))) (C := C)
        (fun s _ => ?_) (fun s hs => ?_) hs1 hs2
      · exact (hd (θ, (s, u.2))).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_const s θ).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s u.2)))
      · refine hb1 (s, u.2) ?_
        rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
        exact ⟨abs_le.mpr hs, hu_comp.2⟩
    have h_seg2 : ‖g (θ, (v.1, u.2)) - g (θ, (v.1, v.2))‖ ≤ C * |u.2 - v.2| := by
      refine h_mvt_Icc (g := fun t => g (θ, (v.1, t)))
        (g' := fun t => fderiv ℝ g (θ, (v.1, t)) ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))) (C := C)
        (fun t _ => ?_) (fun t ht => ?_) ht1 ht2
      · exact (hd (θ, (v.1, t))).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t θ).prodMk ((hasDerivAt_const t v.1).prodMk (hasDerivAt_id t)))
      · refine hb2 (v.1, t) ?_
        rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
        exact ⟨hv_comp.1, abs_le.mpr ht⟩
    have h_diff1 : |u.1 - v.1| ≤ ‖u - v‖ := by
      have : ‖u - v‖ = max |u.1 - v.1| |u.2 - v.2| := by
        rw [Prod.norm_mk, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [this]; exact le_max_left _ _
    have h_diff2 : |u.2 - v.2| ≤ ‖u - v‖ := by
      have : ‖u - v‖ = max |u.1 - v.1| |u.2 - v.2| := by
        rw [Prod.norm_mk, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [this]; exact le_max_right _ _
    have h_tri : ‖g (θ, u) - g (θ, v)‖ ≤
        ‖g (θ, (u.1, u.2)) - g (θ, (v.1, u.2))‖ + ‖g (θ, (v.1, u.2)) - g (θ, (v.1, v.2))‖ :=
      norm_sub_le_norm_sub_add_norm_sub (g (θ, (u.1, u.2))) (g (θ, (v.1, u.2))) (g (θ, (v.1, v.2)))
    nlinarith

  have h_compact_bound :
      ∀ {E F : Type} [TopologicalSpace E] [SeminormedAddGroup F]
        {S : Set E}, IsCompact S → ∀ {f : E → F}, ContinuousOn f S →
        ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ‖f x‖ ≤ C := by
    intro E F _ _ S hS f hf
    obtain ⟨C₀, hC₀⟩ := hS.exists_bound_of_continuousOn hf
    exact ⟨max C₀ 1, by positivity, fun x hx => le_trans (hC₀ x hx) (le_max_left _ _)⟩

  
  
  
  have h_ang_mem : ∀ z : ℝ × ℝ, polarAngle z ∈ Set.Icc (-Real.pi) (3 * Real.pi / 2) := by
    intro z
    unfold polarAngle
    split_ifs
    · constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (z.2 / z.1),
        Real.arctan_lt_pi_div_two (z.2 / z.1)]
    · constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (z.1 / z.2),
        Real.arctan_lt_pi_div_two (z.1 / z.2)]
    · constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (z.2 / z.1),
        Real.arctan_lt_pi_div_two (z.2 / z.1)]
    · constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (z.1 / z.2),
        Real.arctan_lt_pi_div_two (z.1 / z.2)]

  have h_polar_rec :
      ∀ z : ℝ × ℝ, z ≠ (0, 0) →
        (polarRadius z * Real.cos (polarAngle z), polarRadius z * Real.sin (polarAngle z)) = z := by
    intro z hz
    have h_sq_pos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
      by_contra h_le
      exact hz (h_sq_zero (not_lt.mp h_le))
    have hr_pos : 0 < polarRadius z := Real.sqrt_pos.mpr h_sq_pos
    have hr_sq : polarRadius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
      Real.sq_sqrt (le_of_lt h_sq_pos)
    unfold polarAngle
    split_ifs with h1 h2 h3
    · have h_rad : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / z.1 := by
        have h_eq : 1 + (z.2 / z.1) ^ 2 = (polarRadius z / z.1) ^ 2 := by
          field_simp [ne_of_gt h1]
          linarith [hr_sq]
        rw [h_eq, Real.sqrt_sq (le_of_lt (div_pos hr_pos h1))]
      ext
      · rw [Real.cos_arctan, h_rad]
        field_simp [ne_of_gt h1, ne_of_gt hr_pos]
      · rw [Real.sin_arctan, h_rad]
        field_simp [ne_of_gt h1, ne_of_gt hr_pos]
    · have h_rad : Real.sqrt (1 + (z.1 / z.2) ^ 2) = polarRadius z / z.2 := by
        have h_eq : 1 + (z.1 / z.2) ^ 2 = (polarRadius z / z.2) ^ 2 := by
          field_simp [ne_of_gt h2]
          linarith [hr_sq]
        rw [h_eq, Real.sqrt_sq (le_of_lt (div_pos hr_pos h2))]
      ext
      · rw [Real.cos_pi_div_two_sub, Real.sin_arctan, h_rad]
        field_simp [ne_of_gt h2, ne_of_gt hr_pos]
      · rw [Real.sin_pi_div_two_sub, Real.cos_arctan, h_rad]
        field_simp [ne_of_gt h2, ne_of_gt hr_pos]
    · have hz1_neg : 0 < -z.1 := by linarith
      have h_rad : Real.sqrt (1 + (z.2 / z.1) ^ 2) = polarRadius z / (-z.1) := by
        have h_eq : 1 + (z.2 / z.1) ^ 2 = (polarRadius z / (-z.1)) ^ 2 := by
          field_simp [ne_of_lt h3]
          linarith [hr_sq]
        rw [h_eq, Real.sqrt_sq (le_of_lt (div_pos hr_pos hz1_neg))]
      ext
      · rw [add_comm Real.pi _, Real.cos_add_pi, Real.cos_arctan, h_rad]
        field_simp [ne_of_lt h3, ne_of_gt hr_pos]
      · rw [add_comm Real.pi _, Real.sin_add_pi, Real.sin_arctan, h_rad]
        field_simp [ne_of_lt h3, ne_of_gt hr_pos]
    · have hz1 : z.1 = 0 := by linarith
      have hz2_ne : z.2 ≠ 0 := fun h0 => hz (Prod.ext hz1 h0)
      have hz2_lt : z.2 < 0 := lt_of_le_of_ne (by linarith) hz2_ne
      have hr_eq : polarRadius z = -z.2 := by
        unfold polarRadius
        have h_eq : z.1 ^ 2 + z.2 ^ 2 = (-z.2) ^ 2 := by rw [hz1]; ring
        rw [h_eq, Real.sqrt_sq (by linarith)]
      ext
      · simp [hz1, zero_div, Real.arctan_zero, Real.cos_neg, Real.cos_pi_div_two]
      · simp [hz1, zero_div, Real.arctan_zero, Real.sin_neg, Real.sin_pi_div_two, hr_eq]

  have h_polar_mod :
      ∀ θ r : ℝ, 0 < r →
        ∃ k : ℤ, polarAngle (r * Real.cos θ, r * Real.sin θ) = θ + (k : ℝ) * (2 * Real.pi) := by
    intro θ r hr
    let z : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
    have hz_sq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := by
      dsimp [z]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    have hz_ne : z ≠ (0, 0) := by
      intro h0
      have : z.1 ^ 2 + z.2 ^ 2 = 0 := by rw [h0]; norm_num
      linarith [sq_pos_of_pos hr]
    have hr_eq : polarRadius z = r := by
      unfold polarRadius
      rw [hz_sq, Real.sqrt_sq (le_of_lt hr)]
    have hrec := h_polar_rec z hz_ne
    rw [hr_eq] at hrec
    have hc : Real.cos (polarAngle z) = Real.cos θ :=
      mul_left_cancel₀ (ne_of_gt hr) (congrArg Prod.fst hrec)
    have hs : Real.sin (polarAngle z) = Real.sin θ :=
      mul_left_cancel₀ (ne_of_gt hr) (congrArg Prod.snd hrec)
    exact h_cos_sin_inj hc hs

  have h_polar_lift :
      ∀ (K : (ℝ × ℝ) × ℝ × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ))
        (K₀ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)),
        ContDiff ℝ (⊤ : ℕ∞) K →
        ContDiff ℝ (⊤ : ℕ∞) K₀ →
        (∀ z : ℝ × ℝ, ∀ θ : ℝ, ∀ w : ℝ × ℝ, K (z, θ + 2 * Real.pi, w) = K (z, θ, w)) →
        (∀ z ∈ openDisk2 (1 / 2), ∀ θ : ℝ, ∀ w : ℝ × ℝ, K (z, θ, w) = K₀ (z, w)) →
        ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => K (p.1, polarAngle p.1, p.2)) := by
    intro K K₀ hK hK₀ hK_per hK_core
    rw [contDiff_iff_contDiffAt]
    intro p₀
    by_cases hz₀ : p₀.1 = (0, 0)
    · let U₀ : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1.1 ^ 2 + p.1.2 ^ 2 < (1 / 2 : ℝ) ^ 2}
      have hU₀_open : IsOpen U₀ :=
        isOpen_lt (((continuous_fst.comp continuous_fst).pow 2).add
          ((continuous_snd.comp continuous_fst).pow 2)) continuous_const
      have hp₀_mem : p₀ ∈ U₀ := by
        show p₀.1.1 ^ 2 + p₀.1.2 ^ 2 < (1 / 2 : ℝ) ^ 2
        rw [hz₀]; norm_num
      have hev : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => K (p.1, polarAngle p.1, p.2)) =ᶠ[nhds p₀] K₀ :=
        Filter.eventuallyEq_of_mem (hU₀_open.mem_nhds hp₀_mem)
          (fun p hp => hK_core p.1 hp (polarAngle p.1) p.2)
      exact hK₀.contDiffAt.congr_of_eventuallyEq hev
    · have h_cases : 0 < p₀.1.1 ∨ 0 < p₀.1.2 ∨ p₀.1.1 < 0 ∨ p₀.1.2 < 0 := by
        rcases lt_trichotomy 0 p₀.1.1 with hx | hx | hx
        · exact Or.inl hx
        · rcases lt_trichotomy 0 p₀.1.2 with hy | hy | hy
          · exact Or.inr (Or.inl hy)
          · exact False.elim (hz₀ (Prod.ext hx.symm hy.symm))
          · exact Or.inr (Or.inr (Or.inr hy))
        · exact Or.inr (Or.inr (Or.inl hx))
      rcases h_cases with h1 | h2 | h3 | h4
      · let U₁ : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | 0 < p.1.1}
        have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const (continuous_fst.comp continuous_fst)
        let φ₁ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => Real.arctan (p.1.2 / p.1.1)
        have hφ₁ : ContDiffAt ℝ (⊤ : ℕ∞) φ₁ p₀ :=
          Real.contDiff_arctan.contDiffAt.comp p₀
            ((contDiff_snd.comp contDiff_fst).contDiffAt.div
              (contDiff_fst.comp contDiff_fst).contDiffAt (ne_of_gt h1))
        have hg₁ : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => K (p.1, φ₁ p, p.2)) p₀ :=
          hK.contDiffAt.comp p₀ (contDiff_fst.contDiffAt.prodMk (hφ₁.prodMk contDiff_snd.contDiffAt))
        refine hg₁.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU₁_open.mem_nhds h1) (fun p (hp : 0 < p.1.1) => ?_))
        dsimp [φ₁]
        have h_ang_eq : polarAngle p.1 = Real.arctan (p.1.2 / p.1.1) := by
          unfold polarAngle
          split_ifs
          rfl
        rw [h_ang_eq]
      · let U₂ : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | 0 < p.1.2}
        have hU₂_open : IsOpen U₂ := isOpen_lt continuous_const (continuous_snd.comp continuous_fst)
        let φ₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => Real.pi / 2 - Real.arctan (p.1.1 / p.1.2)
        have hφ₂ : ContDiffAt ℝ (⊤ : ℕ∞) φ₂ p₀ :=
          contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp p₀
            ((contDiff_fst.comp contDiff_fst).contDiffAt.div
              (contDiff_snd.comp contDiff_fst).contDiffAt (ne_of_gt h2)))
        have hg₂ : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => K (p.1, φ₂ p, p.2)) p₀ :=
          hK.contDiffAt.comp p₀ (contDiff_fst.contDiffAt.prodMk (hφ₂.prodMk contDiff_snd.contDiffAt))
        refine hg₂.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU₂_open.mem_nhds h2) (fun p (hp : 0 < p.1.2) => ?_))
        dsimp [φ₂]
        have h_ang_eq : polarAngle p.1 = Real.pi / 2 - Real.arctan (p.1.1 / p.1.2) := by
          unfold polarAngle
          split_ifs with hx
          · have h_inv : (p.1.1 / p.1.2)⁻¹ = p.1.2 / p.1.1 := inv_div p.1.1 p.1.2
            rw [← h_inv, Real.arctan_inv_of_pos (div_pos hx hp)]
          · rfl
        rw [h_ang_eq]
      · let U₃ : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1.1 < 0}
        have hU₃_open : IsOpen U₃ := isOpen_lt (continuous_fst.comp continuous_fst) continuous_const
        let φ₃ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => Real.pi + Real.arctan (p.1.2 / p.1.1)
        have hφ₃ : ContDiffAt ℝ (⊤ : ℕ∞) φ₃ p₀ :=
          contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp p₀
            ((contDiff_snd.comp contDiff_fst).contDiffAt.div
              (contDiff_fst.comp contDiff_fst).contDiffAt (ne_of_lt h3)))
        have hg₃ : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => K (p.1, φ₃ p, p.2)) p₀ :=
          hK.contDiffAt.comp p₀ (contDiff_fst.contDiffAt.prodMk (hφ₃.prodMk contDiff_snd.contDiffAt))
        refine hg₃.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU₃_open.mem_nhds h3) (fun p (hp : p.1.1 < 0) => ?_))
        dsimp [φ₃]
        have h_ang_eq : polarAngle p.1 = Real.pi + Real.arctan (p.1.2 / p.1.1) := by
          unfold polarAngle
          split_ifs with hx hy
          · linarith
          · have h_inv : (p.1.1 / p.1.2)⁻¹ = p.1.2 / p.1.1 := inv_div p.1.1 p.1.2
            have h_neg := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hp hy)
            rw [h_inv] at h_neg
            linarith
          · rfl
        rw [h_ang_eq]
      · let U₄ : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1.2 < 0}
        have hU₄_open : IsOpen U₄ := isOpen_lt (continuous_snd.comp continuous_fst) continuous_const
        let φ₄ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => -(Real.pi / 2) - Real.arctan (p.1.1 / p.1.2)
        have hφ₄ : ContDiffAt ℝ (⊤ : ℕ∞) φ₄ p₀ :=
          contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp p₀
            ((contDiff_fst.comp contDiff_fst).contDiffAt.div
              (contDiff_snd.comp contDiff_fst).contDiffAt (ne_of_lt h4)))
        have hg₄ : ContDiffAt ℝ (⊤ : ℕ∞) (fun p => K (p.1, φ₄ p, p.2)) p₀ :=
          hK.contDiffAt.comp p₀ (contDiff_fst.contDiffAt.prodMk (hφ₄.prodMk contDiff_snd.contDiffAt))
        refine hg₄.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hU₄_open.mem_nhds h4) (fun p (hp : p.1.2 < 0) => ?_))
        dsimp [φ₄]
        unfold polarAngle
        have hnoty : ¬ (0 < p.1.2) := by linarith
        split_ifs with hx hnx
        · have h_inv : (p.1.1 / p.1.2)⁻¹ = p.1.2 / p.1.1 := inv_div p.1.1 p.1.2
          have h_neg := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hx hp)
          rw [h_inv] at h_neg
          rw [h_neg]
        · have h_inv : (p.1.1 / p.1.2)⁻¹ = p.1.2 / p.1.1 := inv_div p.1.1 p.1.2
          have h_pos := Real.arctan_inv_of_pos (div_pos_of_neg_of_neg hnx hp)
          rw [h_inv] at h_pos
          have h_shift : Real.pi + Real.arctan (p.1.2 / p.1.1) =
              (-(Real.pi / 2) - Real.arctan (p.1.1 / p.1.2)) + 2 * Real.pi := by
            linarith
          rw [h_shift, hK_per]
        · rfl

  have h_P_bij :
      ∀ (r θ : ℝ) (w : ℝ × ℝ), 0 < r →
        Function.Bijective
          (fderiv ℝ (fun u : (ℝ × ℝ) × (ℝ × ℝ) => ((u.1.1 * Real.cos u.1.2, u.1.1 * Real.sin u.1.2), u.2))
            ((r, θ), w)) := by
    intro r θ w hr
    let P : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun u => ((u.1.1 * Real.cos u.1.2, u.1.1 * Real.sin u.1.2), u.2)
    let u₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((r, θ), w)
    have h_r : HasFDerivAt (fun u : (ℝ × ℝ) × (ℝ × ℝ) => u.1.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) u₀ :=
      (hasFDerivAt_fst (p := u₀.1)).comp u₀ (hasFDerivAt_fst (p := u₀))
    have h_θ : HasFDerivAt (fun u : (ℝ × ℝ) × (ℝ × ℝ) => u.1.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) u₀ :=
      (hasFDerivAt_snd (p := u₀.1)).comp u₀ (hasFDerivAt_fst (p := u₀))
    have h_cos := (Real.hasDerivAt_cos θ).comp_hasFDerivAt u₀ h_θ
    have h_sin := (Real.hasDerivAt_sin θ).comp_hasFDerivAt u₀ h_θ
    have h_P_raw := ((h_r.mul h_cos).prodMk (h_r.mul h_sin)).prodMk (hasFDerivAt_snd (p := u₀))
    have h_P : HasFDerivAt P _ u₀ := h_P_raw
    have hinj : Function.Injective (fderiv ℝ P u₀) := by
      rw [h_P.fderiv]
      intro d₁ d₂ heq
      have hsub : (fderiv ℝ P u₀) (d₁ - d₂) = 0 := by
        rw [map_sub, sub_eq_zero]
        rwa [h_P.fderiv]
      rw [h_P.fderiv] at hsub
      set d := d₁ - d₂
      have hx : d.1.1 * Real.cos θ - r * Real.sin θ * d.1.2 = 0 := by
        have h1 := congrArg (Prod.fst ∘ Prod.fst) hsub
        simp [u₀] at h1
        linarith
      have hy : d.1.1 * Real.sin θ + r * Real.cos θ * d.1.2 = 0 := by
        have h2 := congrArg (Prod.snd ∘ Prod.fst) hsub
        simp [u₀] at h2
        linarith
      have hw : d.2 = (0, 0) := congrArg Prod.snd hsub
      have hdr : d.1.1 = 0 := by
        linear_combination Real.cos θ * hx + Real.sin θ * hy - d.1.1 * Real.cos_sq_add_sin_sq θ
      have hrdθ : r * d.1.2 = 0 := by
        linear_combination -Real.sin θ * hx + Real.cos θ * hy - r * d.1.2 * Real.cos_sq_add_sin_sq θ
      have hdθ : d.1.2 = 0 := (mul_eq_zero.mp hrdθ).resolve_left (ne_of_gt hr)
      have hd_zero : d = ((0, 0), (0, 0)) := Prod.ext (Prod.ext hdr hdθ) hw
      exact sub_eq_zero.mp hd_zero
    have h_lin_inj : Function.Injective (fderiv ℝ P u₀).toLinearMap := hinj
    have h_surj : Function.Surjective (fderiv ℝ P u₀).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp h_lin_inj
    exact ⟨hinj, h_surj⟩

  
  
  
  have h_step2 :
      ∃ (A_hom : ℝ × ℝ × (ℝ × ℝ) → ℝ × ℝ) (c_A : ℝ),
        0 < c_A ∧
        ContDiff ℝ (⊤ : ℕ∞) A_hom ∧
        (∀ b θ : ℝ, ∀ w : ℝ × ℝ, A_hom (b, θ + 2 * Real.pi, w) = A_hom (b, θ, w)) ∧
        (∀ θ : ℝ, ∀ w : ℝ × ℝ, A_hom (0, θ, w) = w) ∧
        (∀ θ : ℝ, ∀ w : ℝ × ℝ, A_hom (1, θ, w) = fderiv ℝ (Prod.snd ∘ Φ_tr) (θ, (0, 0)) (0, w)) ∧
        (∀ b θ : ℝ, ∀ w₁ w₂ : ℝ × ℝ, A_hom (b, θ, w₁ + w₂) = A_hom (b, θ, w₁) + A_hom (b, θ, w₂)) ∧
        (∀ b θ s : ℝ, ∀ w : ℝ × ℝ, A_hom (b, θ, s • w) = s • A_hom (b, θ, w)) ∧
        (∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, ∀ w : ℝ × ℝ, c_A * ‖w‖ ≤ ‖A_hom (b, θ, w)‖) := by
    let Φ_w : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x => (Φ_tr x).2
    have hΦ_w_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ_w := contDiff_snd.comp hΦ_smooth
    have hΦ_w_per : ∀ θ : ℝ, ∀ v : ℝ × ℝ, Φ_w (θ + 2 * Real.pi, v) = Φ_w (θ, v) := by
      intro θ v; dsimp [Φ_w]; rw [hΦ_per]
    let v₁ : ℝ → ℝ × ℝ := fun θ => fderiv ℝ Φ_w (θ, (0, 0)) ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))
    let v₂ : ℝ → ℝ × ℝ := fun θ => fderiv ℝ Φ_w (θ, (0, 0)) ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))
    have hv₁_smooth : ContDiff ℝ (⊤ : ℕ∞) v₁ :=
      (h_dir_smooth hΦ_w_smooth ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))).comp
        (contDiff_id.prodMk (contDiff_const (c := ((0 : ℝ), (0 : ℝ)))))
    have hv₂_smooth : ContDiff ℝ (⊤ : ℕ∞) v₂ :=
      (h_dir_smooth hΦ_w_smooth ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))).comp
        (contDiff_id.prodMk (contDiff_const (c := ((0 : ℝ), (0 : ℝ)))))
    have hfderiv_per :
        ∀ θ : ℝ, fderiv ℝ Φ_w (θ + 2 * Real.pi, (0, 0)) = fderiv ℝ Φ_w (θ, (0, 0)) := by
      intro θ
      let c_sh : ℝ × (ℝ × ℝ) := (2 * Real.pi, 0)
      have h_eq_fn : (fun x : ℝ × (ℝ × ℝ) => Φ_w (x + c_sh)) = Φ_w := by
        funext x
        change Φ_w (x.1 + 2 * Real.pi, x.2 + 0) = Φ_w (x.1, x.2)
        rw [add_zero]
        exact hΦ_w_per x.1 x.2
      have h_diff : Differentiable ℝ Φ_w := hΦ_w_smooth.differentiable (by simp)
      have h_sh : HasFDerivAt (fun x : ℝ × (ℝ × ℝ) => x + c_sh)
          (ContinuousLinearMap.id ℝ _) (θ, (0, 0)) :=
        (hasFDerivAt_id (θ, (0, 0))).add_const c_sh
      have h_pt : (θ, (0, 0)) + c_sh = (θ + 2 * Real.pi, (0, 0)) := by
        ext <;> simp [c_sh]
      have h_at : HasFDerivAt Φ_w (fderiv ℝ Φ_w (θ + 2 * Real.pi, (0, 0))) ((θ, (0, 0)) + c_sh) := by
        rw [h_pt]
        exact (h_diff (θ + 2 * Real.pi, (0, 0))).hasFDerivAt
      have h_comp := h_at.comp (θ, (0, 0)) h_sh
      have h_comp' : HasFDerivAt (fun x => Φ_w (x + c_sh))
          ((fderiv ℝ Φ_w (θ + 2 * Real.pi, (0, 0))).comp (ContinuousLinearMap.id ℝ _)) (θ, (0, 0)) := h_comp
      rw [h_eq_fn, ContinuousLinearMap.comp_id] at h_comp'
      exact h_comp'.unique (h_diff (θ, (0, 0))).hasFDerivAt
    have hv₁_per : ∀ θ : ℝ, v₁ (θ + 2 * Real.pi) = v₁ θ := fun θ => by
      dsimp [v₁]; rw [hfderiv_per]
    have hv₂_per : ∀ θ : ℝ, v₂ (θ + 2 * Real.pi) = v₂ θ := fun θ => by
      dsimp [v₂]; rw [hfderiv_per]
    let a_sc : ℝ → ℝ := fun θ => (v₁ θ).1 * Real.cos (α θ) + (v₁ θ).2 * Real.sin (α θ)
    let b_sc : ℝ → ℝ := fun θ => (v₂ θ).1 * Real.cos (α θ) + (v₂ θ).2 * Real.sin (α θ)
    let c_sc : ℝ → ℝ := fun θ => -(v₂ θ).1 * Real.sin (α θ) + (v₂ θ).2 * Real.cos (α θ)
    have ha_smooth : ContDiff ℝ (⊤ : ℕ∞) a_sc :=
      ((contDiff_fst.comp hv₁_smooth).mul (Real.contDiff_cos.comp hα_smooth)).add
        ((contDiff_snd.comp hv₁_smooth).mul (Real.contDiff_sin.comp hα_smooth))
    have hb_smooth : ContDiff ℝ (⊤ : ℕ∞) b_sc :=
      ((contDiff_fst.comp hv₂_smooth).mul (Real.contDiff_cos.comp hα_smooth)).add
        ((contDiff_snd.comp hv₂_smooth).mul (Real.contDiff_sin.comp hα_smooth))
    have hc_smooth : ContDiff ℝ (⊤ : ℕ∞) c_sc :=
      ((contDiff_fst.comp hv₂_smooth).neg.mul (Real.contDiff_sin.comp hα_smooth)).add
        ((contDiff_snd.comp hv₂_smooth).mul (Real.contDiff_cos.comp hα_smooth))
    have ha_per : ∀ θ : ℝ, a_sc (θ + 2 * Real.pi) = a_sc θ := fun θ => by
      dsimp [a_sc]; rw [hv₁_per, hα_per]
    have hb_per : ∀ θ : ℝ, b_sc (θ + 2 * Real.pi) = b_sc θ := fun θ => by
      dsimp [b_sc]; rw [hv₂_per, hα_per]
    have hc_per : ∀ θ : ℝ, c_sc (θ + 2 * Real.pi) = c_sc θ := fun θ => by
      dsimp [c_sc]; rw [hv₂_per, hα_per]
    have hac_pos : ∀ θ : ℝ,
        0 < a_sc θ ∧ 0 < c_sc θ ∧ v₁ θ = (a_sc θ * Real.cos (α θ), a_sc θ * Real.sin (α θ)) := by
      intro θ
      obtain ⟨hdet, a, ha_pos, hv₁_eq⟩ := hL_w θ
      change 0 < (v₁ θ).1 * (v₂ θ).2 - (v₁ θ).2 * (v₂ θ).1 at hdet
      change v₁ θ = (a * Real.cos (α θ), a * Real.sin (α θ)) at hv₁_eq
      have ha_eq : a_sc θ = a := by
        dsimp [a_sc]
        rw [hv₁_eq]
        dsimp
        linear_combination a * Real.cos_sq_add_sin_sq (α θ)
      have ha_pos' : 0 < a_sc θ := by linarith
      have hv₁_eq' : v₁ θ = (a_sc θ * Real.cos (α θ), a_sc θ * Real.sin (α θ)) := by
        rw [ha_eq]; exact hv₁_eq
      have hdet_eq : a_sc θ * c_sc θ = (v₁ θ).1 * (v₂ θ).2 - (v₁ θ).2 * (v₂ θ).1 := by
        dsimp [c_sc]
        rw [hv₁_eq']
        dsimp
        linear_combination -a_sc θ * c_sc θ * Real.cos_sq_add_sin_sq (α θ) +
          a_sc θ * (-(v₂ θ).1 * Real.sin (α θ) + (v₂ θ).2 * Real.cos (α θ)) *
            Real.cos_sq_add_sin_sq (α θ)
      have hc_pos' : 0 < c_sc θ := by nlinarith
      exact ⟨ha_pos', hc_pos', hv₁_eq'⟩
    let A_hom : ℝ × ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x =>
      let b := x.1
      let θ := x.2.1
      let w := x.2.2
      let u₁ := ((1 - b) + b * a_sc θ) * w.1 + b * b_sc θ * w.2
      let u₂ := ((1 - b) + b * c_sc θ) * w.2
      let φ := b * α θ
      (u₁ * Real.cos φ - u₂ * Real.sin φ, u₁ * Real.sin φ + u₂ * Real.cos φ)
    have hA_smooth : ContDiff ℝ (⊤ : ℕ∞) A_hom := by
      have hcb : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × (ℝ × ℝ) => x.1) := contDiff_fst
      have hcθ : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × (ℝ × ℝ) => x.2.1) :=
        contDiff_fst.comp contDiff_snd
      have hcw1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × (ℝ × ℝ) => x.2.2.1) :=
        contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
      have hcw2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × (ℝ × ℝ) => x.2.2.2) :=
        contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
      have hcu1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × (ℝ × ℝ) =>
          ((1 - x.1) + x.1 * a_sc x.2.1) * x.2.2.1 + x.1 * b_sc x.2.1 * x.2.2.2) :=
        (((contDiff_const.sub hcb).add (hcb.mul (ha_smooth.comp hcθ))).mul hcw1).add
          ((hcb.mul (hb_smooth.comp hcθ)).mul hcw2)
      have hcu2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × (ℝ × ℝ) =>
          ((1 - x.1) + x.1 * c_sc x.2.1) * x.2.2.2) :=
        ((contDiff_const.sub hcb).add (hcb.mul (hc_smooth.comp hcθ))).mul hcw2
      have hcφ : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × (ℝ × ℝ) => x.1 * α x.2.1) :=
        hcb.mul (hα_smooth.comp hcθ)
      exact ((hcu1.mul (Real.contDiff_cos.comp hcφ)).sub
          (hcu2.mul (Real.contDiff_sin.comp hcφ))).prodMk
        ((hcu1.mul (Real.contDiff_sin.comp hcφ)).add
          (hcu2.mul (Real.contDiff_cos.comp hcφ)))
    let I_per : Set ℝ := Set.Icc 0 (2 * Real.pi)
    have hI_comp : IsCompact I_per := isCompact_Icc
    have hI_ne : I_per.Nonempty := ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩
    obtain ⟨θ_a, _, hθ_a⟩ := hI_comp.exists_isMinOn hI_ne ha_smooth.continuous.continuousOn
    obtain ⟨θ_c, _, hθ_c⟩ := hI_comp.exists_isMinOn hI_ne hc_smooth.continuous.continuousOn
    obtain ⟨θ_b, _, hθ_b⟩ := hI_comp.exists_isMaxOn hI_ne (hb_smooth.continuous.abs).continuousOn
    let a_min : ℝ := a_sc θ_a
    let c_min : ℝ := c_sc θ_c
    let B_max : ℝ := |b_sc θ_b|
    have ha_min_pos : 0 < a_min := (hac_pos θ_a).1
    have hc_min_pos : 0 < c_min := (hac_pos θ_c).2.1
    have hB_nonneg : 0 ≤ B_max := abs_nonneg _
    have ha_ge : ∀ θ : ℝ, a_min ≤ a_sc θ := by
      intro θ
      obtain ⟨θ_r, k, hθ_r, rfl⟩ := h_mod_two_pi θ
      rw [h_per_int a_sc ha_per k θ_r]
      exact isMinOn_iff.mp hθ_a θ_r hθ_r
    have hc_ge : ∀ θ : ℝ, c_min ≤ c_sc θ := by
      intro θ
      obtain ⟨θ_r, k, hθ_r, rfl⟩ := h_mod_two_pi θ
      rw [h_per_int c_sc hc_per k θ_r]
      exact isMinOn_iff.mp hθ_c θ_r hθ_r
    have hb_le : ∀ θ : ℝ, |b_sc θ| ≤ B_max := by
      intro θ
      obtain ⟨θ_r, k, hθ_r, rfl⟩ := h_mod_two_pi θ
      rw [h_per_int b_sc hb_per k θ_r]
      exact isMaxOn_iff.mp hθ_b θ_r hθ_r
    let d_min : ℝ := min 1 (min a_min c_min)
    have hd_min_pos : 0 < d_min := lt_min one_pos (lt_min ha_min_pos hc_min_pos)
    have hd_min_le_one : d_min ≤ 1 := min_le_left _ _
    have hd_min_le_a : d_min ≤ a_min := le_trans (min_le_right _ _) (min_le_left _ _)
    have hd_min_le_c : d_min ≤ c_min := le_trans (min_le_right _ _) (min_le_right _ _)
    let c_A : ℝ := d_min ^ 2 / (2 * (d_min + B_max + 1))
    have h_denom_pos : 0 < 2 * (d_min + B_max + 1) := by positivity
    have hc_A_pos : 0 < c_A := div_pos (sq_pos_of_pos hd_min_pos) h_denom_pos
    refine ⟨A_hom, c_A, hc_A_pos, hA_smooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b θ w
      dsimp [A_hom]
      rw [ha_per, hb_per, hc_per, hα_per]
    · intro θ w
      ext <;> simp [A_hom]
    · intro θ w
      have h_decomp : ((0 : ℝ), w) = w.1 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
          w.2 • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
        ext <;> simp
      change A_hom (1, θ, w) = fderiv ℝ Φ_w (θ, (0, 0)) (0, w)
      rw [h_decomp, map_add, map_smul, map_smul]
      change A_hom (1, θ, w) = w.1 • v₁ θ + w.2 • v₂ θ
      have hv₁_eq := (hac_pos θ).2.2
      ext
      · dsimp [A_hom, b_sc, c_sc]
        simp only [one_mul, sub_self, zero_add]
        rw [hv₁_eq]; dsimp
        linear_combination w.2 * (v₂ θ).1 * Real.cos_sq_add_sin_sq (α θ)
      · dsimp [A_hom, b_sc, c_sc]
        simp only [one_mul, sub_self, zero_add]
        rw [hv₁_eq]; dsimp
        linear_combination w.2 * (v₂ θ).2 * Real.cos_sq_add_sin_sq (α θ)
    · intro b θ w₁ w₂
      ext <;> (dsimp [A_hom]; ring)
    · intro b θ s w
      ext <;> (dsimp [A_hom]; ring)
    · intro b ⟨hb0, hb1⟩ θ w
      set d₁ : ℝ := (1 - b) + b * a_sc θ
      set d₂ : ℝ := (1 - b) + b * c_sc θ
      have hd₁ : d_min ≤ d₁ := by
        have := ha_ge θ
        nlinarith [hd_min_le_one, hd_min_le_a]
      have hd₂ : d_min ≤ d₂ := by
        have := hc_ge θ
        nlinarith [hd_min_le_one, hd_min_le_c]
      set u₁ : ℝ := d₁ * w.1 + b * b_sc θ * w.2
      set u₂ : ℝ := d₂ * w.2
      set y : ℝ × ℝ := A_hom (b, θ, w)
      have hy_sq : u₁ ^ 2 + u₂ ^ 2 = y.1 ^ 2 + y.2 ^ 2 := by
        dsimp [y, A_hom]
        linear_combination -(u₁ ^ 2 + u₂ ^ 2) * Real.cos_sq_add_sin_sq (b * α θ)
      have hy1_le : |y.1| ≤ ‖y‖ := by
        rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_left _ _
      have hy2_le : |y.2| ≤ ‖y‖ := by
        rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
      have hy_norm_nonneg : 0 ≤ ‖y‖ := norm_nonneg y
      have hy1_sq : y.1 ^ 2 ≤ ‖y‖ ^ 2 := by
        have := abs_le.mp hy1_le
        nlinarith
      have hy2_sq : y.2 ^ 2 ≤ ‖y‖ ^ 2 := by
        have := abs_le.mp hy2_le
        nlinarith
      have hu1_abs : |u₁| ≤ 2 * ‖y‖ := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg u₂, sq_nonneg (u₁ - 2 * ‖y‖), sq_nonneg (u₁ + 2 * ‖y‖)]
      have hu2_abs : |u₂| ≤ 2 * ‖y‖ := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg u₁, sq_nonneg (u₂ - 2 * ‖y‖), sq_nonneg (u₂ + 2 * ‖y‖)]
      have hw2_bd : d_min * |w.2| ≤ 2 * ‖y‖ := by
        have h_abs : |u₂| = d₂ * |w.2| := by
          dsimp [u₂]; rw [abs_mul, abs_of_pos (lt_of_lt_of_le hd_min_pos hd₂)]
        nlinarith [abs_nonneg w.2]
      have hw1_bd : d_min * |w.1| ≤ 2 * ‖y‖ + B_max * |w.2| := by
        have h_eq : d₁ * w.1 = u₁ - b * b_sc θ * w.2 := by dsimp [u₁]; ring
        have h_tri : |d₁ * w.1| ≤ |u₁| + |b * b_sc θ * w.2| := by
          rw [h_eq]; exact abs_sub _ _
        have h_lhs : |d₁ * w.1| = d₁ * |w.1| := by
          rw [abs_mul, abs_of_pos (lt_of_lt_of_le hd_min_pos hd₁)]
        have h_rhs : |b * b_sc θ * w.2| ≤ B_max * |w.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hb0]
          have hb_b : b * |b_sc θ| ≤ B_max := by
            have := hb_le θ
            nlinarith [abs_nonneg (b_sc θ)]
          exact mul_le_mul_of_nonneg_right hb_b (abs_nonneg w.2)
        nlinarith [abs_nonneg w.1]
      have hw2_cross : d_min ^ 2 * |w.2| ≤ 2 * (d_min + B_max + 1) * ‖y‖ := by
        nlinarith [hd_min_pos, hd_min_le_one, hB_nonneg, abs_nonneg w.2, hy_norm_nonneg]
      have hw1_cross : d_min ^ 2 * |w.1| ≤ 2 * (d_min + B_max + 1) * ‖y‖ := by
        have h_mul : d_min * (d_min * |w.1|) ≤ d_min * (2 * ‖y‖ + B_max * |w.2|) :=
          mul_le_mul_of_nonneg_left hw1_bd (le_of_lt hd_min_pos)
        nlinarith [hB_nonneg, hy_norm_nonneg]
      have hw_cross : d_min ^ 2 * ‖w‖ ≤ 2 * (d_min + B_max + 1) * ‖y‖ := by
        rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
        rcases le_total |w.1| |w.2| with hle | hle
        · rw [max_eq_right hle]; exact hw2_cross
        · rw [max_eq_left hle]; exact hw1_cross
      dsimp [c_A]
      rw [div_mul_eq_mul_div, div_le_iff₀ h_denom_pos]
      linarith

  obtain ⟨A_hom, c_A, hc_A, hA_smooth, hA_per, hA_zero, hA_one, hA_add, hA_smul, hA_lb⟩ := h_step2

  
  
  
  have h_step3 :
      ∃ (δ₀ η : ℝ),
        δ₀ ∈ Set.Ioo (0 : ℝ) δ₁ ∧
        0 < η ∧
        let Θ₀ := fun (b θ : ℝ) (w : ℝ × ℝ) =>
          θ + b * ((Φ_tr (θ, δ₀ • w)).1 - θ)
        let W₀ := fun (b θ : ℝ) (w : ℝ × ℝ) =>
          δ₀ • A_hom (b, θ, w) + b • ((Φ_tr (θ, δ₀ • w)).2 - A_hom (1, θ, δ₀ • w))
        (∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, ∀ w ∈ openDisk2 (1 / 2),
          W₀ b θ w ∈ openDisk2 (1 / 2) ∧ |Θ₀ b θ w - θ| < Real.pi / 4) ∧
        (∀ b ∈ Set.Icc (0 : ℝ) 1,
          ∀ θ₁ ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi),
          ∀ w₁ ∈ Metric.closedBall (0 : ℝ × ℝ) (1 / 2),
          ∀ θ₂ ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi),
          ∀ w₂ ∈ Metric.closedBall (0 : ℝ × ℝ) (1 / 2),
            η * ‖(θ₁, w₁) - (θ₂, w₂)‖ ≤
              ‖(Θ₀ b θ₁ w₁, W₀ b θ₁ w₁) - (Θ₀ b θ₂ w₂, W₀ b θ₂ w₂)‖) ∧
        (∀ b ∈ Set.Icc (0 : ℝ) 1,
          ∀ θ ∈ Set.Ioo (-2 * Real.pi) (4 * Real.pi),
          ∀ w ∈ openDisk2 (1 / 2),
            Function.Injective
              (fderiv ℝ (fun x : ℝ × (ℝ × ℝ) => (Θ₀ b x.1 x.2, W₀ b x.1 x.2)) (θ, w))) := by
    let Δθ : ℝ × (ℝ × ℝ) → ℝ := fun x => (Φ_tr x).1 - x.1
    let R_w : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x => (Φ_tr x).2 - A_hom (1, x.1, x.2)
    have hΔθ_smooth : ContDiff ℝ (⊤ : ℕ∞) Δθ :=
      (contDiff_fst.comp hΦ_smooth).sub contDiff_fst
    have hRw_smooth : ContDiff ℝ (⊤ : ℕ∞) R_w :=
      (contDiff_snd.comp hΦ_smooth).sub
        (hA_smooth.comp (contDiff_const.prodMk contDiff_id))
    have hΔθ_zero : ∀ θ : ℝ, Δθ (θ, 0) = 0 := fun θ => by
      change (Φ_tr (θ, (0, 0))).1 - θ = 0
      rw [hΦ_zero θ]; simp
    have hA_zero_vec : ∀ b θ : ℝ, A_hom (b, θ, 0) = 0 := fun b θ => by
      have h := hA_smul b θ 0 (0 : ℝ × ℝ)
      simpa using h
    have hRw_zero : ∀ θ : ℝ, R_w (θ, 0) = 0 := fun θ => by
      change (Φ_tr (θ, (0, 0))).2 - A_hom (1, θ, 0) = 0
      rw [hΦ_zero θ, hA_zero_vec]
      ext <;> simp
    have hΔθ_per : ∀ θ : ℝ, ∀ v : ℝ × ℝ, Δθ (θ + 2 * Real.pi, v) = Δθ (θ, v) := fun θ v => by
      dsimp [Δθ]; rw [hΦ_per]; ring
    have hRw_per : ∀ θ : ℝ, ∀ v : ℝ × ℝ, R_w (θ + 2 * Real.pi, v) = R_w (θ, v) := fun θ v => by
      dsimp [R_w]; rw [hΦ_per, hA_per]

    let e0 : ℝ × (ℝ × ℝ) := ((1 : ℝ), (0 : ℝ × ℝ))
    let e1 : ℝ × (ℝ × ℝ) := ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))
    let e2 : ℝ × (ℝ × ℝ) := ((0 : ℝ), ((0 : ℝ), (1 : ℝ)))
    let d0_Δθ : ℝ × (ℝ × ℝ) → ℝ := fun x => fderiv ℝ Δθ x e0
    let d1_Δθ : ℝ × (ℝ × ℝ) → ℝ := fun x => fderiv ℝ Δθ x e1
    let d2_Δθ : ℝ × (ℝ × ℝ) → ℝ := fun x => fderiv ℝ Δθ x e2
    let d0_Rw : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x => fderiv ℝ R_w x e0
    let d1_Rw : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x => fderiv ℝ R_w x e1
    let d2_Rw : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x => fderiv ℝ R_w x e2
    have h_d0_Δθ_sm : ContDiff ℝ (⊤ : ℕ∞) d0_Δθ := h_dir_smooth hΔθ_smooth e0
    have h_d1_Δθ_sm : ContDiff ℝ (⊤ : ℕ∞) d1_Δθ := h_dir_smooth hΔθ_smooth e1
    have h_d2_Δθ_sm : ContDiff ℝ (⊤ : ℕ∞) d2_Δθ := h_dir_smooth hΔθ_smooth e2
    have h_d0_Rw_sm : ContDiff ℝ (⊤ : ℕ∞) d0_Rw := h_dir_smooth hRw_smooth e0
    have h_d1_Rw_sm : ContDiff ℝ (⊤ : ℕ∞) d1_Rw := h_dir_smooth hRw_smooth e1
    have h_d2_Rw_sm : ContDiff ℝ (⊤ : ℕ∞) d2_Rw := h_dir_smooth hRw_smooth e2

    have h_d0_Δθ_zero : ∀ θ : ℝ, d0_Δθ (θ, 0) = 0 := by
      intro θ
      have hd_at : HasFDerivAt Δθ (fderiv ℝ Δθ (θ, 0)) (θ, 0) :=
        ((hΔθ_smooth.differentiable (by simp)) (θ, 0)).hasFDerivAt
      have hd1_raw := hd_at.comp_hasDerivAt θ
        ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ × ℝ)))
      have hd1 : HasDerivAt (fun t : ℝ => Δθ (t, 0)) (d0_Δθ (θ, 0)) θ := hd1_raw
      have hd2 : HasDerivAt (fun t : ℝ => Δθ (t, 0)) 0 θ := by
        have h_eq : (fun t : ℝ => Δθ (t, 0)) = fun _ => 0 := funext hΔθ_zero
        rw [h_eq]; exact hasDerivAt_const θ 0
      exact hd1.unique hd2

    have h_d0_Rw_zero : ∀ θ : ℝ, d0_Rw (θ, 0) = 0 := by
      intro θ
      have hd_at : HasFDerivAt R_w (fderiv ℝ R_w (θ, 0)) (θ, 0) :=
        ((hRw_smooth.differentiable (by simp)) (θ, 0)).hasFDerivAt
      have hd1_raw := hd_at.comp_hasDerivAt θ
        ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ × ℝ)))
      have hd1 : HasDerivAt (fun t : ℝ => R_w (t, 0)) (d0_Rw (θ, 0)) θ := hd1_raw
      have hd2 : HasDerivAt (fun t : ℝ => R_w (t, 0)) 0 θ := by
        have h_eq : (fun t : ℝ => R_w (t, 0)) = fun _ => 0 := funext hRw_zero
        rw [h_eq]; exact hasDerivAt_const θ 0
      exact hd1.unique hd2

    have h_d1_Rw_zero : ∀ θ : ℝ, d1_Rw (θ, 0) = 0 := by
      intro θ
      have hd_at : HasFDerivAt R_w (fderiv ℝ R_w (θ, (0, 0))) (θ, (0, 0)) :=
        ((hRw_smooth.differentiable (by simp)) (θ, (0, 0))).hasFDerivAt
      have hd1_raw := hd_at.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) θ).prodMk
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
      have hd1 : HasDerivAt (fun s : ℝ => R_w (θ, (s, 0))) (d1_Rw (θ, 0)) 0 := hd1_raw
      let Φ_w : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x => (Φ_tr x).2
      have hΦ_w_diff : Differentiable ℝ Φ_w := (contDiff_snd.comp hΦ_smooth).differentiable (by simp)
      have hd_Φ_at : HasFDerivAt Φ_w (fderiv ℝ Φ_w (θ, (0, 0))) (θ, (0, 0)) :=
        (hΦ_w_diff (θ, (0, 0))).hasFDerivAt
      have hd_Φ_raw := hd_Φ_at.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) θ).prodMk
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))))
      have hd_Φ : HasDerivAt (fun s : ℝ => Φ_w (θ, (s, 0)))
          (fderiv ℝ Φ_w (θ, (0, 0)) e1) 0 := hd_Φ_raw
      have hd_lin : HasDerivAt (fun s : ℝ => s • fderiv ℝ Φ_w (θ, (0, 0)) e1)
          (fderiv ℝ Φ_w (θ, (0, 0)) e1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ Φ_w (θ, (0, 0)) e1)
      have hd_sub := hd_Φ.sub hd_lin
      rw [sub_self] at hd_sub
      have hd2 : HasDerivAt (fun s : ℝ => R_w (θ, (s, 0))) 0 0 :=
        hd_sub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
          simp only [Pi.sub_apply]
          dsimp [R_w, Φ_w, e1]
          have hs_eq : ((s : ℝ), (0 : ℝ)) = s • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
          rw [hs_eq, hA_smul, hA_one]
          rfl)
      exact hd1.unique hd2

    have h_d2_Rw_zero : ∀ θ : ℝ, d2_Rw (θ, 0) = 0 := by
      intro θ
      have hd_at : HasFDerivAt R_w (fderiv ℝ R_w (θ, (0, 0))) (θ, (0, 0)) :=
        ((hRw_smooth.differentiable (by simp)) (θ, (0, 0))).hasFDerivAt
      have hd1_raw := hd_at.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) θ).prodMk
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))))
      have hd1 : HasDerivAt (fun s : ℝ => R_w (θ, (0, s))) (d2_Rw (θ, 0)) 0 := hd1_raw
      let Φ_w : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x => (Φ_tr x).2
      have hΦ_w_diff : Differentiable ℝ Φ_w := (contDiff_snd.comp hΦ_smooth).differentiable (by simp)
      have hd_Φ_at : HasFDerivAt Φ_w (fderiv ℝ Φ_w (θ, (0, 0))) (θ, (0, 0)) :=
        (hΦ_w_diff (θ, (0, 0))).hasFDerivAt
      have hd_Φ_raw := hd_Φ_at.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) θ).prodMk
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))))
      have hd_Φ : HasDerivAt (fun s : ℝ => Φ_w (θ, (0, s)))
          (fderiv ℝ Φ_w (θ, (0, 0)) e2) 0 := hd_Φ_raw
      have hd_lin : HasDerivAt (fun s : ℝ => s • fderiv ℝ Φ_w (θ, (0, 0)) e2)
          (fderiv ℝ Φ_w (θ, (0, 0)) e2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ Φ_w (θ, (0, 0)) e2)
      have hd_sub := hd_Φ.sub hd_lin
      rw [sub_self] at hd_sub
      have hd2 : HasDerivAt (fun s : ℝ => R_w (θ, (0, s))) 0 0 :=
        hd_sub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
          simp only [Pi.sub_apply]
          dsimp [R_w, Φ_w, e2]
          have hs_eq : ((0 : ℝ), (s : ℝ)) = s • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          rw [hs_eq, hA_smul, hA_one]
          rfl)
      exact hd1.unique hd2

    let S_θ : Set ℝ := Set.Icc (-2 * Real.pi) (4 * Real.pi)
    let B₁ : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) 1
    let B_half : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) (1 / 2)
    have hK₁_comp : IsCompact (Set.prod S_θ B₁) := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hK_hom_comp : IsCompact (Set.prod (Set.Icc (0 : ℝ) 1) (Set.prod S_θ B_half)) :=
      isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))

    obtain ⟨M₁, hM₁_pos, hM₁_1, hM₁_2⟩ :
        ∃ M₁ : ℝ, 0 < M₁ ∧
          (∀ x ∈ Set.prod S_θ B₁, ‖d1_Δθ x‖ ≤ M₁) ∧
          (∀ x ∈ Set.prod S_θ B₁, ‖d2_Δθ x‖ ≤ M₁) := by
      obtain ⟨Ma, hMa_pos, hMa⟩ := h_compact_bound hK₁_comp h_d1_Δθ_sm.continuous.continuousOn
      obtain ⟨Mb, _, hMb⟩ := h_compact_bound hK₁_comp h_d2_Δθ_sm.continuous.continuousOn
      exact ⟨max Ma Mb, lt_max_of_lt_left hMa_pos,
        fun x hx => le_trans (hMa x hx) (le_max_left _ _),
        fun x hx => le_trans (hMb x hx) (le_max_right _ _)⟩

    obtain ⟨M_θ2, hM_θ2_pos, hMθ_1, hMθ_2⟩ :
        ∃ M_θ2 : ℝ, 0 < M_θ2 ∧
          (∀ x ∈ Set.prod S_θ B₁, ‖fderiv ℝ d0_Δθ x e1‖ ≤ M_θ2) ∧
          (∀ x ∈ Set.prod S_θ B₁, ‖fderiv ℝ d0_Δθ x e2‖ ≤ M_θ2) := by
      obtain ⟨Ma, hMa_pos, hMa⟩ :=
        h_compact_bound hK₁_comp (h_dir_smooth h_d0_Δθ_sm e1).continuous.continuousOn
      obtain ⟨Mb, _, hMb⟩ :=
        h_compact_bound hK₁_comp (h_dir_smooth h_d0_Δθ_sm e2).continuous.continuousOn
      exact ⟨max Ma Mb, lt_max_of_lt_left hMa_pos,
        fun x hx => le_trans (hMa x hx) (le_max_left _ _),
        fun x hx => le_trans (hMb x hx) (le_max_right _ _)⟩

    obtain ⟨M₂, hM₂_pos, hM2_01, hM2_02, hM2_11, hM2_12, hM2_21, hM2_22⟩ :
        ∃ M₂ : ℝ, 0 < M₂ ∧
          (∀ x ∈ Set.prod S_θ B₁, ‖fderiv ℝ d0_Rw x e1‖ ≤ M₂) ∧
          (∀ x ∈ Set.prod S_θ B₁, ‖fderiv ℝ d0_Rw x e2‖ ≤ M₂) ∧
          (∀ x ∈ Set.prod S_θ B₁, ‖fderiv ℝ d1_Rw x e1‖ ≤ M₂) ∧
          (∀ x ∈ Set.prod S_θ B₁, ‖fderiv ℝ d1_Rw x e2‖ ≤ M₂) ∧
          (∀ x ∈ Set.prod S_θ B₁, ‖fderiv ℝ d2_Rw x e1‖ ≤ M₂) ∧
          (∀ x ∈ Set.prod S_θ B₁, ‖fderiv ℝ d2_Rw x e2‖ ≤ M₂) := by
      obtain ⟨c01, hc01_pos, h01⟩ :=
        h_compact_bound hK₁_comp (h_dir_smooth h_d0_Rw_sm e1).continuous.continuousOn
      obtain ⟨c02, _, h02⟩ :=
        h_compact_bound hK₁_comp (h_dir_smooth h_d0_Rw_sm e2).continuous.continuousOn
      obtain ⟨c11, _, h11⟩ :=
        h_compact_bound hK₁_comp (h_dir_smooth h_d1_Rw_sm e1).continuous.continuousOn
      obtain ⟨c12, _, h12⟩ :=
        h_compact_bound hK₁_comp (h_dir_smooth h_d1_Rw_sm e2).continuous.continuousOn
      obtain ⟨c21, _, h21⟩ :=
        h_compact_bound hK₁_comp (h_dir_smooth h_d2_Rw_sm e1).continuous.continuousOn
      obtain ⟨c22, _, h22⟩ :=
        h_compact_bound hK₁_comp (h_dir_smooth h_d2_Rw_sm e2).continuous.continuousOn
      refine ⟨max (max (max c01 c02) (max c11 c12)) (max c21 c22),
        lt_max_of_lt_left (lt_max_of_lt_left (lt_max_of_lt_left hc01_pos)),
        fun x hx => le_trans (h01 x hx) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
        fun x hx => le_trans (h02 x hx) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
        fun x hx => le_trans (h11 x hx) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))),
        fun x hx => le_trans (h12 x hx) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))),
        fun x hx => le_trans (h21 x hx) (le_trans (le_max_left _ _) (le_max_right _ _)),
        fun x hx => le_trans (h22 x hx) (le_trans (le_max_right _ _) (le_max_right _ _))⟩

    obtain ⟨A_max, hA_max_pos, hA_max⟩ :=
      h_compact_bound hK_hom_comp hA_smooth.continuous.continuousOn
    let e_θA : ℝ × ℝ × (ℝ × ℝ) := ((0 : ℝ), (1 : ℝ), ((0 : ℝ), (0 : ℝ)))
    let dθ_A : ℝ × ℝ × (ℝ × ℝ) → ℝ × ℝ := fun x => fderiv ℝ A_hom x e_θA
    have h_dθ_A_sm : ContDiff ℝ (⊤ : ℕ∞) dθ_A := h_dir_smooth hA_smooth e_θA
    obtain ⟨M_hom, hM_hom_pos, hM_hom⟩ :=
      h_compact_bound hK_hom_comp h_dθ_A_sm.continuous.continuousOn

    have h_d0_Δθ_lin : ∀ θ ∈ S_θ, ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → |d0_Δθ (θ, v)| ≤ 2 * M_θ2 * ‖v‖ := by
      intro θ hθ v hv
      have h0 : ‖(0 : ℝ × ℝ)‖ ≤ 1 := by simp
      have h_sub := h_mvt_box h_d0_Δθ_sm (le_of_lt hM_θ2_pos)
        (fun u hu => hMθ_1 (θ, u) ⟨hθ, by simpa [B₁] using hu⟩)
        (fun u hu => hMθ_2 (θ, u) ⟨hθ, by simpa [B₁] using hu⟩)
        hv h0
      simpa [h_d0_Δθ_zero θ, Real.norm_eq_abs] using h_sub

    have h_d0_Rw_lin : ∀ θ ∈ S_θ, ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖d0_Rw (θ, v)‖ ≤ 2 * M₂ * ‖v‖ := by
      intro θ hθ v hv
      have h0 : ‖(0 : ℝ × ℝ)‖ ≤ 1 := by simp
      have h_sub := h_mvt_box h_d0_Rw_sm (le_of_lt hM₂_pos)
        (fun u hu => hM2_01 (θ, u) ⟨hθ, by simpa [B₁] using hu⟩)
        (fun u hu => hM2_02 (θ, u) ⟨hθ, by simpa [B₁] using hu⟩)
        hv h0
      simpa [h_d0_Rw_zero θ] using h_sub

    have h_d1_Rw_lin : ∀ θ ∈ S_θ, ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖d1_Rw (θ, v)‖ ≤ 2 * M₂ * ‖v‖ := by
      intro θ hθ v hv
      have h0 : ‖(0 : ℝ × ℝ)‖ ≤ 1 := by simp
      have h_sub := h_mvt_box h_d1_Rw_sm (le_of_lt hM₂_pos)
        (fun u hu => hM2_11 (θ, u) ⟨hθ, by simpa [B₁] using hu⟩)
        (fun u hu => hM2_12 (θ, u) ⟨hθ, by simpa [B₁] using hu⟩)
        hv h0
      simpa [h_d1_Rw_zero θ] using h_sub

    have h_d2_Rw_lin : ∀ θ ∈ S_θ, ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖d2_Rw (θ, v)‖ ≤ 2 * M₂ * ‖v‖ := by
      intro θ hθ v hv
      have h0 : ‖(0 : ℝ × ℝ)‖ ≤ 1 := by simp
      have h_sub := h_mvt_box h_d2_Rw_sm (le_of_lt hM₂_pos)
        (fun u hu => hM2_21 (θ, u) ⟨hθ, by simpa [B₁] using hu⟩)
        (fun u hu => hM2_22 (θ, u) ⟨hθ, by simpa [B₁] using hu⟩)
        hv h0
      simpa [h_d2_Rw_zero θ] using h_sub

    have h_Δθ_lip :
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ S_θ → θ₂ ∈ S_θ →
        ∀ {w₁ w₂ : ℝ × ℝ}, ‖w₁‖ ≤ 1 / 2 → ‖w₂‖ ≤ 1 / 2 →
          |Δθ (θ₁, δ • w₁) - Δθ (θ₂, δ • w₂)| ≤
            M_θ2 * δ * |θ₁ - θ₂| + 2 * M₁ * δ * ‖w₁ - w₂‖ := by
      intro δ hδ0 hδ1 θ₁ θ₂ hθ₁ hθ₂ w₁ w₂ hw₁ hw₂
      have hv₁ : ‖δ • w₁‖ ≤ δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
        have := mul_le_mul_of_nonneg_left hw₁ (le_of_lt hδ0)
        linarith
      have hv₂ : ‖δ • w₂‖ ≤ δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
        have := mul_le_mul_of_nonneg_left hw₂ (le_of_lt hδ0)
        linarith
      have hv₁_1 : ‖δ • w₁‖ ≤ 1 := by linarith
      have hv₂_1 : ‖δ • w₂‖ ≤ 1 := by linarith
      have h_seg_θ : |Δθ (θ₁, δ • w₁) - Δθ (θ₂, δ • w₁)| ≤ M_θ2 * δ * |θ₁ - θ₂| := by
        have hd_Δθ : Differentiable ℝ Δθ := hΔθ_smooth.differentiable (by simp)
        have h_mvt := h_mvt_Icc
          (g := fun t => Δθ (t, δ • w₁)) (g' := fun t => d0_Δθ (t, δ • w₁)) (C := M_θ2 * δ)
          (fun t _ => by
            have hc := ((hd_Δθ (t, δ • w₁)).hasFDerivAt).comp_hasDerivAt t
              ((hasDerivAt_id t).prodMk (hasDerivAt_const t (δ • w₁)))
            exact hc)
          (fun t ht => by
            rw [Real.norm_eq_abs]
            have h_lin := h_d0_Δθ_lin t ht (δ • w₁) hv₁_1
            have hm := mul_le_mul_of_nonneg_left hv₁ (show 0 ≤ 2 * M_θ2 by positivity)
            linarith)
          hθ₁ hθ₂
        rwa [Real.norm_eq_abs] at h_mvt
      have h_seg_w : |Δθ (θ₂, δ • w₁) - Δθ (θ₂, δ • w₂)| ≤ 2 * M₁ * δ * ‖w₁ - w₂‖ := by
        have h_box := h_mvt_box hΔθ_smooth (le_of_lt hM₁_pos)
          (fun u hu => hM₁_1 (θ₂, u) ⟨hθ₂, by simpa [B₁] using hu⟩)
          (fun u hu => hM₁_2 (θ₂, u) ⟨hθ₂, by simpa [B₁] using hu⟩)
          hv₁_1 hv₂_1
        rw [Real.norm_eq_abs, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0] at h_box
        linarith
      have h_tri : |Δθ (θ₁, δ • w₁) - Δθ (θ₂, δ • w₂)| ≤
          |Δθ (θ₁, δ • w₁) - Δθ (θ₂, δ • w₁)| + |Δθ (θ₂, δ • w₁) - Δθ (θ₂, δ • w₂)| :=
        abs_sub_le _ _ _
      linarith

    have h_Rw_lip :
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∀ {θ₁ θ₂ : ℝ}, θ₁ ∈ S_θ → θ₂ ∈ S_θ →
        ∀ {w₁ w₂ : ℝ × ℝ}, ‖w₁‖ ≤ 1 / 2 → ‖w₂‖ ≤ 1 / 2 →
          ‖R_w (θ₁, δ • w₁) - R_w (θ₂, δ • w₂)‖ ≤
            M₂ * δ * |θ₁ - θ₂| + 2 * M₂ * δ ^ 2 * ‖w₁ - w₂‖ := by
      intro δ hδ0 hδ1 θ₁ θ₂ hθ₁ hθ₂ w₁ w₂ hw₁ hw₂
      have hv₁ : ‖δ • w₁‖ ≤ δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
        have := mul_le_mul_of_nonneg_left hw₁ (le_of_lt hδ0)
        linarith
      have hv₂ : ‖δ • w₂‖ ≤ δ / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
        have := mul_le_mul_of_nonneg_left hw₂ (le_of_lt hδ0)
        linarith
      have hv₁_1 : ‖δ • w₁‖ ≤ 1 := by linarith
      have h_seg_θ : ‖R_w (θ₁, δ • w₁) - R_w (θ₂, δ • w₁)‖ ≤ M₂ * δ * |θ₁ - θ₂| := by
        have hd_Rw : Differentiable ℝ R_w := hRw_smooth.differentiable (by simp)
        exact h_mvt_Icc
          (g := fun t => R_w (t, δ • w₁)) (g' := fun t => d0_Rw (t, δ • w₁)) (C := M₂ * δ)
          (fun t _ => HasFDerivAt.comp_hasDerivAt t (hd_Rw (t, δ • w₁)).hasFDerivAt
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t (δ • w₁))))
          (fun t ht => by
            have h_lin := h_d0_Rw_lin t ht (δ • w₁) hv₁_1
            have hm := mul_le_mul_of_nonneg_left hv₁ (show 0 ≤ 2 * M₂ by positivity)
            linarith)
          hθ₁ hθ₂
      have h_seg_w : ‖R_w (θ₂, δ • w₁) - R_w (θ₂, δ • w₂)‖ ≤ 2 * M₂ * δ ^ 2 * ‖w₁ - w₂‖ := by
        have h_box := h_mvt_box hRw_smooth (R := δ / 2) (C := M₂ * δ) (by positivity)
          (fun u hu => by
            have hu1 : ‖u‖ ≤ 1 := by linarith
            have h_lin := h_d1_Rw_lin θ₂ hθ₂ u hu1
            have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * M₂ by positivity)
            linarith)
          (fun u hu => by
            have hu1 : ‖u‖ ≤ 1 := by linarith
            have h_lin := h_d2_Rw_lin θ₂ hθ₂ u hu1
            have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * M₂ by positivity)
            linarith)
          hv₁ hv₂
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ0] at h_box
        have h_eq : 2 * (M₂ * δ) * (δ * ‖w₁ - w₂‖) = 2 * M₂ * δ ^ 2 * ‖w₁ - w₂‖ := by ring
        linarith
      have h_tri : ‖R_w (θ₁, δ • w₁) - R_w (θ₂, δ • w₂)‖ ≤
          ‖R_w (θ₁, δ • w₁) - R_w (θ₂, δ • w₁)‖ + ‖R_w (θ₂, δ • w₁) - R_w (θ₂, δ • w₂)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith

    obtain ⟨δ₀, hδ₀_pos, hδ₀_lt_δ₁, hδ₀_le_1, hδ₀_t₁, hδ₀_t₂, hδ₀_t₃, hδ₀_t₄⟩ :
        ∃ δ₀ : ℝ,
          0 < δ₀ ∧ δ₀ < δ₁ ∧ δ₀ ≤ 1 ∧
          M_θ2 * δ₀ ≤ 1 / 2 ∧
          M₁ * δ₀ < Real.pi / 4 ∧
          (A_max + M₂) * δ₀ < 1 / 3 ∧
          (4 * M₁ * (M_hom + M₂) + 2 * M₂) * δ₀ ≤ c_A / 2 := by
      let t₁ : ℝ := 1 / (M_θ2 + 1)
      let t₂ : ℝ := (Real.pi / 4) / (M₁ + 1)
      let t₃ : ℝ := (1 / 3) / (A_max + M₂ + 1)
      let t₄ : ℝ := (c_A / 2) / (4 * M₁ * (M_hom + M₂) + 2 * M₂ + 1)
      have ht₁_pos : 0 < t₁ := by positivity
      have ht₂_pos : 0 < t₂ := by positivity
      have ht₃_pos : 0 < t₃ := by positivity
      have ht₄_pos : 0 < t₄ := by positivity
      let m_all : ℝ := min δ₁ (min 1 (min t₁ (min t₂ (min t₃ t₄))))
      have hm_pos : 0 < m_all :=
        lt_min hδ₁ (lt_min one_pos (lt_min ht₁_pos (lt_min ht₂_pos (lt_min ht₃_pos ht₄_pos))))
      refine ⟨(1 / 2) * m_all, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hm : m_all ≤ δ₁ := min_le_left _ _
        linarith
      · have hm : m_all ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      · have hm : m_all ≤ t₁ :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hden : 0 < M_θ2 + 1 := by positivity
        have h_mul : (M_θ2 + 1) * ((1 / 2) * m_all) ≤ 1 / 2 := by
          calc (M_θ2 + 1) * ((1 / 2) * m_all) ≤ (M_θ2 + 1) * ((1 / 2) * t₁) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hden)
            _ = 1 / 2 := by dsimp [t₁]; field_simp [ne_of_gt hden]
        linarith [hm_pos]
      · have hm : m_all ≤ t₂ :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (min_le_left _ _)))
        have hden : 0 < M₁ + 1 := by positivity
        have h_mul : (M₁ + 1) * ((1 / 2) * m_all) ≤ (1 / 2) * (Real.pi / 4) := by
          calc (M₁ + 1) * ((1 / 2) * m_all) ≤ (M₁ + 1) * ((1 / 2) * t₂) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hden)
            _ = (1 / 2) * (Real.pi / 4) := by dsimp [t₂]; field_simp [ne_of_gt hden]
        linarith [hm_pos, Real.pi_pos]
      · have hm : m_all ≤ t₃ :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
        have hden : 0 < A_max + M₂ + 1 := by positivity
        have h_mul : (A_max + M₂ + 1) * ((1 / 2) * m_all) ≤ (1 / 2) * (1 / 3) := by
          calc (A_max + M₂ + 1) * ((1 / 2) * m_all) ≤ (A_max + M₂ + 1) * ((1 / 2) * t₃) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hden)
            _ = (1 / 2) * (1 / 3) := by dsimp [t₃]; field_simp [ne_of_gt hden]
        linarith [hm_pos]
      · have hm : m_all ≤ t₄ :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
        have hden : 0 < 4 * M₁ * (M_hom + M₂) + 2 * M₂ + 1 := by positivity
        have h_mul : (4 * M₁ * (M_hom + M₂) + 2 * M₂ + 1) * ((1 / 2) * m_all) ≤
            (1 / 2) * (c_A / 2) := by
          calc (4 * M₁ * (M_hom + M₂) + 2 * M₂ + 1) * ((1 / 2) * m_all)
              ≤ (4 * M₁ * (M_hom + M₂) + 2 * M₂ + 1) * ((1 / 2) * t₄) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hden)
            _ = (1 / 2) * (c_A / 2) := by dsimp [t₄]; field_simp [ne_of_gt hden]
        linarith [hm_pos, hc_A]

    obtain ⟨K_w, hK_w_pos, hK_w_eq⟩ :
        ∃ K_w : ℝ, 0 < K_w ∧ K_w * (δ₀ * c_A / 2) = 1 + 2 * δ₀ * (M_hom + M₂) :=
      ⟨(1 + 2 * δ₀ * (M_hom + M₂)) / (δ₀ * c_A / 2), by positivity,
        div_mul_cancel₀ _ (ne_of_gt (by positivity))⟩
    obtain ⟨K_inv, hK_inv_pos, hK_inv_1, hK_inv_2⟩ :
        ∃ K_inv : ℝ, 0 < K_inv ∧ K_w ≤ K_inv ∧ 2 + 4 * M₁ * δ₀ * K_w ≤ K_inv :=
      ⟨max K_w (2 + 4 * M₁ * δ₀ * K_w), lt_max_of_lt_left hK_w_pos,
        le_max_left _ _, le_max_right _ _⟩
    let η : ℝ := 1 / K_inv
    have hη_pos : 0 < η := by positivity

    let Θ₀ : ℝ → ℝ → ℝ × ℝ → ℝ := fun b θ w => θ + b * Δθ (θ, δ₀ • w)
    let W₀ : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := fun b θ w => δ₀ • A_hom (b, θ, w) + b • R_w (θ, δ₀ • w)

    have h_Lip_main :
        ∀ b ∈ Set.Icc (0 : ℝ) 1,
        ∀ θ₁ ∈ S_θ, ∀ w₁ ∈ B_half,
        ∀ θ₂ ∈ S_θ, ∀ w₂ ∈ B_half,
          η * ‖(θ₁, w₁) - (θ₂, w₂)‖ ≤
            ‖(Θ₀ b θ₁ w₁, W₀ b θ₁ w₁) - (Θ₀ b θ₂ w₂, W₀ b θ₂ w₂)‖ := by
      intro b ⟨hb0, hb1⟩ θ₁ hθ₁ w₁ hw₁ θ₂ hθ₂ w₂ hw₂
      have hw₁_n : ‖w₁‖ ≤ 1 / 2 := by simpa [B_half] using hw₁
      have hw₂_n : ‖w₂‖ ≤ 1 / 2 := by simpa [B_half] using hw₂
      set ΔΘ : ℝ := Θ₀ b θ₁ w₁ - Θ₀ b θ₂ w₂
      set ΔW : ℝ × ℝ := W₀ b θ₁ w₁ - W₀ b θ₂ w₂
      set D_out : ℝ := ‖(Θ₀ b θ₁ w₁, W₀ b θ₁ w₁) - (Θ₀ b θ₂ w₂, W₀ b θ₂ w₂)‖
      have hD_out_eq : D_out = max |ΔΘ| ‖ΔW‖ := by
        dsimp only [D_out, ΔΘ, ΔW]
        rw [Prod.sub_def, Prod.norm_mk, Real.norm_eq_abs]
      have hΔΘ_le : |ΔΘ| ≤ D_out := by
        rw [hD_out_eq]; exact le_max_left _ _
      have hΔW_le : ‖ΔW‖ ≤ D_out := by
        rw [hD_out_eq]; exact le_max_right _ _
      have h_dθ_diff := h_Δθ_lip hδ₀_pos hδ₀_le_1 hθ₁ hθ₂ hw₁_n hw₂_n
      have h_Rw_diff := h_Rw_lip hδ₀_pos hδ₀_le_1 hθ₁ hθ₂ hw₁_n hw₂_n
      have h_θ_eq : θ₁ - θ₂ = ΔΘ - b * (Δθ (θ₁, δ₀ • w₁) - Δθ (θ₂, δ₀ • w₂)) := by
        dsimp [ΔΘ, Θ₀]; ring
      have h_θ_raw : |θ₁ - θ₂| ≤ |ΔΘ| + |Δθ (θ₁, δ₀ • w₁) - Δθ (θ₂, δ₀ • w₂)| := by
        rw [h_θ_eq]
        refine le_trans (abs_sub _ _) ?_
        rw [abs_mul, abs_of_nonneg hb0]
        have hm := mul_le_mul_of_nonneg_right hb1 (abs_nonneg (Δθ (θ₁, δ₀ • w₁) - Δθ (θ₂, δ₀ • w₂)))
        linarith
      have h_θ_step : |θ₁ - θ₂| ≤ 2 * |ΔΘ| + 4 * M₁ * δ₀ * ‖w₁ - w₂‖ := by
        have h_half : M_θ2 * δ₀ * |θ₁ - θ₂| ≤ (1 / 2) * |θ₁ - θ₂| :=
          mul_le_mul_of_nonneg_right hδ₀_t₁ (abs_nonneg _)
        linarith
      have h_A_θ : ‖A_hom (b, θ₁, w₂) - A_hom (b, θ₂, w₂)‖ ≤ M_hom * |θ₁ - θ₂| := by
        have hd_A : Differentiable ℝ A_hom := hA_smooth.differentiable (by simp)
        exact h_mvt_Icc
          (g := fun t => A_hom (b, t, w₂)) (g' := fun t => dθ_A (b, t, w₂)) (C := M_hom)
          (fun t _ => HasFDerivAt.comp_hasDerivAt t (hd_A (b, t, w₂)).hasFDerivAt
            ((hasDerivAt_const t b).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t w₂))))
          (fun t ht => hM_hom (b, t, w₂) ⟨⟨hb0, hb1⟩, ht, hw₂⟩)
          hθ₁ hθ₂
      have h_A_split : A_hom (b, θ₁, w₁) - A_hom (b, θ₂, w₂) =
          A_hom (b, θ₁, w₁ - w₂) + (A_hom (b, θ₁, w₂) - A_hom (b, θ₂, w₂)) := by
        have hw_eq : w₁ = (w₁ - w₂) + w₂ := (sub_add_cancel w₁ w₂).symm
        conv_lhs => rw [hw_eq, hA_add]
        abel
      have h_W_eq : δ₀ • A_hom (b, θ₁, w₁ - w₂) =
          ΔW - δ₀ • (A_hom (b, θ₁, w₂) - A_hom (b, θ₂, w₂)) -
            b • (R_w (θ₁, δ₀ • w₁) - R_w (θ₂, δ₀ • w₂)) := by
        have h_sub_smul : δ₀ • A_hom (b, θ₁, w₁) - δ₀ • A_hom (b, θ₂, w₂) =
            δ₀ • (A_hom (b, θ₁, w₁) - A_hom (b, θ₂, w₂)) := (smul_sub _ _ _).symm
        have h_sub_b : b • R_w (θ₁, δ₀ • w₁) - b • R_w (θ₂, δ₀ • w₂) =
            b • (R_w (θ₁, δ₀ • w₁) - R_w (θ₂, δ₀ • w₂)) := (smul_sub _ _ _).symm
        have h_tot : ΔW = δ₀ • (A_hom (b, θ₁, w₁) - A_hom (b, θ₂, w₂)) +
            b • (R_w (θ₁, δ₀ • w₁) - R_w (θ₂, δ₀ • w₂)) := by
          dsimp [ΔW, W₀]; rw [← h_sub_smul, ← h_sub_b]; abel
        rw [h_tot, h_A_split, smul_add]
        abel
      have h_lhs_lb : δ₀ * c_A * ‖w₁ - w₂‖ ≤ ‖δ₀ • A_hom (b, θ₁, w₁ - w₂)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hA_lb b ⟨hb0, hb1⟩ θ₁ (w₁ - w₂)) (le_of_lt hδ₀_pos)
      have h_rhs_ub : ‖δ₀ • A_hom (b, θ₁, w₁ - w₂)‖ ≤
          ‖ΔW‖ + δ₀ * (M_hom + M₂) * |θ₁ - θ₂| + 2 * M₂ * δ₀ ^ 2 * ‖w₁ - w₂‖ := by
        rw [h_W_eq]
        have ht1 := norm_sub_le
          (ΔW - δ₀ • (A_hom (b, θ₁, w₂) - A_hom (b, θ₂, w₂)))
          (b • (R_w (θ₁, δ₀ • w₁) - R_w (θ₂, δ₀ • w₂)))
        have ht2 := norm_sub_le ΔW (δ₀ • (A_hom (b, θ₁, w₂) - A_hom (b, θ₂, w₂)))
        have hs1 : ‖δ₀ • (A_hom (b, θ₁, w₂) - A_hom (b, θ₂, w₂))‖ ≤ δ₀ * (M_hom * |θ₁ - θ₂|) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀_pos]
          exact mul_le_mul_of_nonneg_left h_A_θ (le_of_lt hδ₀_pos)
        have hs2 : ‖b • (R_w (θ₁, δ₀ • w₁) - R_w (θ₂, δ₀ • w₂))‖ ≤
            ‖R_w (θ₁, δ₀ • w₁) - R_w (θ₂, δ₀ • w₂)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
          have hm := mul_le_mul_of_nonneg_right hb1 (norm_nonneg (R_w (θ₁, δ₀ • w₁) - R_w (θ₂, δ₀ • w₂)))
          linarith
        linarith
      have h_sub_θ : δ₀ * (M_hom + M₂) * |θ₁ - θ₂| ≤
          δ₀ * (M_hom + M₂) * (2 * |ΔΘ| + 4 * M₁ * δ₀ * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left h_θ_step (by positivity)
      have h_coeff_w :
          (δ₀ * (M_hom + M₂) * (4 * M₁ * δ₀) + 2 * M₂ * δ₀ ^ 2) * ‖w₁ - w₂‖ ≤
            (δ₀ * c_A / 2) * ‖w₁ - w₂‖ := by
        have h_c1 : δ₀ * ((4 * M₁ * (M_hom + M₂) + 2 * M₂) * δ₀) ≤ δ₀ * (c_A / 2) :=
          mul_le_mul_of_nonneg_left hδ₀_t₄ (le_of_lt hδ₀_pos)
        have h_c2 : δ₀ * (M_hom + M₂) * (4 * M₁ * δ₀) + 2 * M₂ * δ₀ ^ 2 ≤ δ₀ * c_A / 2 := by
          linarith
        exact mul_le_mul_of_nonneg_right h_c2 (norm_nonneg _)
      have h_ΔΘ_term : δ₀ * (M_hom + M₂) * (2 * |ΔΘ|) ≤ 2 * δ₀ * (M_hom + M₂) * D_out := by
        have := mul_le_mul_of_nonneg_left hΔΘ_le (show 0 ≤ 2 * δ₀ * (M_hom + M₂) by positivity)
        linarith
      have h_w_combined : (δ₀ * c_A / 2) * ‖w₁ - w₂‖ ≤ (1 + 2 * δ₀ * (M_hom + M₂)) * D_out := by
        linarith [h_lhs_lb, h_rhs_ub, h_sub_θ, h_coeff_w, h_ΔΘ_term, hΔW_le]
      have hw_final : ‖w₁ - w₂‖ ≤ K_w * D_out := by
        have h_pos_den : 0 < δ₀ * c_A / 2 := by positivity
        have h_eq_rhs : (1 + 2 * δ₀ * (M_hom + M₂)) * D_out = (δ₀ * c_A / 2) * (K_w * D_out) := by
          rw [← hK_w_eq]; ring
        rw [h_eq_rhs] at h_w_combined
        exact le_of_mul_le_mul_left h_w_combined h_pos_den
      have hθ_final : |θ₁ - θ₂| ≤ (2 + 4 * M₁ * δ₀ * K_w) * D_out := by
        have h_mul_w : (4 * M₁ * δ₀) * ‖w₁ - w₂‖ ≤ (4 * M₁ * δ₀) * (K_w * D_out) :=
          mul_le_mul_of_nonneg_left hw_final (by positivity)
        linarith [h_θ_step, hΔΘ_le]
      have h_in_le : ‖(θ₁, w₁) - (θ₂, w₂)‖ ≤ K_inv * D_out := by
        have h_in_eq : ‖(θ₁, w₁) - (θ₂, w₂)‖ = max |θ₁ - θ₂| ‖w₁ - w₂‖ := by
          rw [Prod.norm_mk, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
        rw [h_in_eq, max_le_iff]
        have hD_nn : 0 ≤ D_out := norm_nonneg _
        exact ⟨le_trans hθ_final (mul_le_mul_of_nonneg_right hK_inv_2 hD_nn),
               le_trans hw_final (mul_le_mul_of_nonneg_right hK_inv_1 hD_nn)⟩
      dsimp [η]
      rw [one_div_mul_eq_div, div_le_iff₀ hK_inv_pos, mul_comm]
      exact h_in_le

    refine ⟨δ₀, η, ⟨hδ₀_pos, hδ₀_lt_δ₁⟩, hη_pos, ?_, h_Lip_main, ?_⟩
    · intro b ⟨hb0, hb1⟩ θ w hw
      have hw_norm : ‖w‖ ≤ 1 / 2 := le_of_lt (h_disk_norm (by norm_num) hw)
      obtain ⟨θ_r, k, hθ_r, hθ_eq⟩ := h_mod_two_pi θ
      have hθ_r_S : θ_r ∈ S_θ :=
        ⟨by linarith [hθ_r.1, Real.pi_pos], by linarith [hθ_r.2, Real.pi_pos]⟩
      have h_drift_eq : Θ₀ b θ w - θ = Θ₀ b θ_r w - θ_r := by
        have h_fn : ∀ t : ℝ, b * Δθ (t + 2 * Real.pi, δ₀ • w) = b * Δθ (t, δ₀ • w) :=
          fun t => by rw [hΔθ_per]
        have := h_per_int (fun t => b * Δθ (t, δ₀ • w)) h_fn k θ_r
        dsimp [Θ₀]
        rw [hθ_eq]
        linarith
      have h_W_eq : W₀ b θ w = W₀ b θ_r w := by
        have h_fn : ∀ t : ℝ, W₀ b (t + 2 * Real.pi) w = W₀ b t w := fun t => by
          dsimp [W₀]; rw [hA_per, hRw_per]
        rw [hθ_eq]
        exact h_per_int (fun t => W₀ b t w) h_fn k θ_r
      have h0_half : ‖(0 : ℝ × ℝ)‖ ≤ 1 / 2 := by norm_num
      have h_dθ_0 := h_Δθ_lip hδ₀_pos hδ₀_le_1 hθ_r_S hθ_r_S hw_norm h0_half
      have h_Rw_0 := h_Rw_lip hδ₀_pos hδ₀_le_1 hθ_r_S hθ_r_S hw_norm h0_half
      simp [hΔθ_zero θ_r] at h_dθ_0
      simp [hRw_zero θ_r] at h_Rw_0
      have h_drift_lt : |Θ₀ b θ w - θ| < Real.pi / 4 := by
        rw [h_drift_eq]
        have h_sub : Θ₀ b θ_r w - θ_r = b * Δθ (θ_r, δ₀ • w) := by dsimp [Θ₀]; ring
        rw [h_sub, abs_mul, abs_of_nonneg hb0]
        have hdθ_le : |Δθ (θ_r, δ₀ • w)| ≤ M₁ * δ₀ := by
          have hm : (2 * M₁ * δ₀) * ‖w‖ ≤ (2 * M₁ * δ₀) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hw_norm (by positivity)
          linarith [h_dθ_0]
        have hb_le1 : b * |Δθ (θ_r, δ₀ • w)| ≤ 1 * |Δθ (θ_r, δ₀ • w)| :=
          mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
        linarith [hδ₀_t₂]
      have h_W_norm : ‖W₀ b θ w‖ < 1 / 3 := by
        rw [h_W_eq]
        have h_tri := norm_add_le (δ₀ • A_hom (b, θ_r, w)) (b • R_w (θ_r, δ₀ • w))
        have h_A_bd : ‖δ₀ • A_hom (b, θ_r, w)‖ ≤ δ₀ * A_max := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀_pos]
          exact mul_le_mul_of_nonneg_left
            (hA_max (b, θ_r, w) ⟨⟨hb0, hb1⟩, hθ_r_S, by simpa [B_half] using hw_norm⟩)
            (le_of_lt hδ₀_pos)
        have h_R_bd : ‖b • R_w (θ_r, δ₀ • w)‖ ≤ M₂ * δ₀ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
          have hm1 : (2 * M₂ * δ₀ ^ 2) * ‖w‖ ≤ (2 * M₂ * δ₀ ^ 2) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hw_norm (by positivity)
          have hδ_sq : δ₀ ^ 2 ≤ δ₀ := by
            have := mul_le_mul_of_nonneg_left hδ₀_le_1 (le_of_lt hδ₀_pos)
            linarith [sq δ₀]
          have hm2 : M₂ * δ₀ ^ 2 ≤ M₂ * δ₀ :=
            mul_le_mul_of_nonneg_left hδ_sq (le_of_lt hM₂_pos)
          have hb_le1 : b * ‖R_w (θ_r, δ₀ • w)‖ ≤ 1 * ‖R_w (θ_r, δ₀ • w)‖ :=
            mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
          linarith [h_Rw_0]
        linarith [hδ₀_t₃]
      exact ⟨h_norm_to_disk h_W_norm, h_drift_lt⟩
    · intro b hb θ₀ hθ₀ w₀ hw₀
      let G : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun x => (Θ₀ b x.1 x.2, W₀ b x.1 x.2)
      have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G := by
        have h_sc : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × (ℝ × ℝ) => (x.1, δ₀ • x.2)) :=
          contDiff_fst.prodMk ((contDiff_const (c := δ₀)).smul contDiff_snd)
        have h_Θ : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × (ℝ × ℝ) => Θ₀ b x.1 x.2) :=
          contDiff_fst.add ((contDiff_const (c := b)).mul (hΔθ_smooth.comp h_sc))
        have h_W : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × (ℝ × ℝ) => W₀ b x.1 x.2) :=
          ((contDiff_const (c := δ₀)).smul (hA_smooth.comp ((contDiff_const (c := b)).prodMk contDiff_id))).add
            ((contDiff_const (c := b)).smul (hRw_smooth.comp h_sc))
        exact h_Θ.prodMk h_W
      intro d₁ d₂ heq
      set d := d₁ - d₂
      have hd_zero_out : fderiv ℝ G (θ₀, w₀) d = 0 := by
        dsimp [d]; rw [map_sub, heq, sub_self]
      by_contra hd_ne
      have hd_sub_ne : d ≠ 0 := sub_ne_zero.mpr hd_ne
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_sub_ne
      let x₀ : ℝ × (ℝ × ℝ) := (θ₀, w₀)
      let ψ : ℝ → ℝ × (ℝ × ℝ) := fun t => G (x₀ + t • d)
      have hψ_deriv : HasDerivAt ψ 0 0 := by
        have h_line : HasDerivAt (fun t : ℝ => x₀ + t • d) d 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x₀
        have h_G_at : HasFDerivAt G (fderiv ℝ G x₀) (x₀ + (0 : ℝ) • d) := by
          simpa using ((hG_smooth.differentiable (by simp)) x₀).hasFDerivAt
        have h_comp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) h_G_at h_line
        rwa [hd_zero_out] at h_comp
      have h_tend := Metric.tendsto_nhds_nhds.mp (hasDerivAt_iff_tendsto.mp hψ_deriv)
        (η * ‖d‖ / 2) (by positivity)
      rcases h_tend with ⟨δ_t, hδ_t_pos, hδ_t⟩
      have hw₀_norm : ‖w₀‖ < 1 / 2 := h_disk_norm (by norm_num) hw₀
      obtain ⟨t, ht_pos, ht_lt_δ, ht_d_θ, ht_d_w⟩ :
          ∃ t : ℝ, 0 < t ∧ dist t 0 < δ_t ∧
            t * |d.1| ≤ min (θ₀ - (-2 * Real.pi)) (4 * Real.pi - θ₀) ∧
            t * ‖d.2‖ ≤ 1 / 2 - ‖w₀‖ := by
        let r_θ : ℝ := min (θ₀ - (-2 * Real.pi)) (4 * Real.pi - θ₀) / (‖d‖ + 1)
        let r_w : ℝ := (1 / 2 - ‖w₀‖) / (‖d‖ + 1)
        have hr_θ_pos : 0 < r_θ := div_pos (lt_min (by linarith [hθ₀.1]) (by linarith [hθ₀.2])) (by positivity)
        have hr_w_pos : 0 < r_w := div_pos (by linarith) (by positivity)
        let m_t : ℝ := min δ_t (min r_θ r_w)
        have hm_t_pos : 0 < m_t := lt_min hδ_t_pos (lt_min hr_θ_pos hr_w_pos)
        have hden : 0 < ‖d‖ + 1 := by positivity
        refine ⟨(1 / 2) * m_t, by positivity, ?_, ?_, ?_⟩
        · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
          have : m_t ≤ δ_t := min_le_left _ _
          linarith
        · have hm : m_t ≤ r_θ := le_trans (min_le_right _ _) (min_le_left _ _)
          have hd1_le : |d.1| ≤ ‖d‖ + 1 := by
            have : |d.1| ≤ ‖d‖ := by rw [Prod.norm_mk, Real.norm_eq_abs]; exact le_max_left _ _
            linarith
          calc ((1 / 2) * m_t) * |d.1| ≤ r_θ * (‖d‖ + 1) := by
                have h1 : ((1 / 2) * m_t) * |d.1| ≤ ((1 / 2) * m_t) * (‖d‖ + 1) :=
                  mul_le_mul_of_nonneg_left hd1_le (by positivity)
                have h2 : ((1 / 2) * m_t) * (‖d‖ + 1) ≤ r_θ * (‖d‖ + 1) :=
                  mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hden)
                linarith
            _ = min (θ₀ - (-2 * Real.pi)) (4 * Real.pi - θ₀) := div_mul_cancel₀ _ (ne_of_gt hden)
        · have hm : m_t ≤ r_w := le_trans (min_le_right _ _) (min_le_right _ _)
          have hd2_le : ‖d.2‖ ≤ ‖d‖ + 1 := by
            have : ‖d.2‖ ≤ ‖d‖ := by rw [Prod.norm_mk]; exact le_max_right _ _
            linarith
          calc ((1 / 2) * m_t) * ‖d.2‖ ≤ r_w * (‖d‖ + 1) := by
                have h1 : ((1 / 2) * m_t) * ‖d.2‖ ≤ ((1 / 2) * m_t) * (‖d‖ + 1) :=
                  mul_le_mul_of_nonneg_left hd2_le (by positivity)
                have h2 : ((1 / 2) * m_t) * (‖d‖ + 1) ≤ r_w * (‖d‖ + 1) :=
                  mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hden)
                linarith
            _ = 1 / 2 - ‖w₀‖ := div_mul_cancel₀ _ (ne_of_gt hden)
      have hx_t_θ : θ₀ + t * d.1 ∈ S_θ := by
        have h1 : t * |d.1| ≤ θ₀ - (-2 * Real.pi) := le_trans ht_d_θ (min_le_left _ _)
        have h2 : t * |d.1| ≤ 4 * Real.pi - θ₀ := le_trans ht_d_θ (min_le_right _ _)
        have h_abs : |t * d.1| = t * |d.1| := by rw [abs_mul, abs_of_pos ht_pos]
        have h_bounds := abs_le.mp (h_abs ▸ le_refl (t * |d.1|))
        exact ⟨by linarith, by linarith⟩
      have hx_t_w : w₀ + t • d.2 ∈ B_half := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h_tri := norm_add_le w₀ (t • d.2)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at h_tri
        linarith
      have hx₀_θ : θ₀ ∈ S_θ := ⟨le_of_lt hθ₀.1, le_of_lt hθ₀.2⟩
      have hx₀_w : w₀ ∈ B_half := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hw₀_norm
      have h_small := hδ_t ht_lt_δ
      simp only [sub_zero, smul_zero, Real.norm_eq_abs, abs_of_pos ht_pos,
        dist_zero_right, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))
          (norm_nonneg _))] at h_small
      have h_upper : ‖ψ t - ψ 0‖ < t * (η * ‖d‖ / 2) := (inv_mul_lt_iff₀ ht_pos).mp h_small
      have hψ_diff : ψ t - ψ 0 =
          (Θ₀ b (θ₀ + t * d.1) (w₀ + t • d.2), W₀ b (θ₀ + t * d.1) (w₀ + t • d.2)) -
            (Θ₀ b θ₀ w₀, W₀ b θ₀ w₀) := by
        simp [ψ, G, x₀]
      have h_lower := h_Lip_main b hb (θ₀ + t * d.1) hx_t_θ (w₀ + t • d.2) hx_t_w θ₀ hx₀_θ w₀ hx₀_w
      have h_in_step : (θ₀ + t * d.1, w₀ + t • d.2) - (θ₀, w₀) = t • d := by
        ext <;> simp
      rw [h_in_step, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ← hψ_diff] at h_lower
      have h_prod_pos : 0 < η * (t * ‖d‖) := by positivity
      linarith

  obtain ⟨δ₀, η, hδ₀, hη, hBounds, hLip, hFDerivInj⟩ := h_step3

  
  
  
  let β : ℝ → ℝ := fun q => Real.smoothTransition (4 * q - 1)
  have hβ_smooth : ContDiff ℝ (⊤ : ℕ∞) β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hβ_mem : ∀ q : ℝ, β q ∈ Set.Icc (0 : ℝ) 1 :=
    fun q => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hβ_zero : ∀ q : ℝ, q ≤ 1 / 4 → β q = 0 := fun q hq =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ_one : ∀ q : ℝ, 1 / 2 ≤ q → β q = 1 := fun q hq =>
    Real.smoothTransition.one_of_one_le (by linarith)

  let Θ₀ : ℝ → ℝ → ℝ × ℝ → ℝ := fun b θ w =>
    θ + b * ((Φ_tr (θ, δ₀ • w)).1 - θ)
  let W₀ : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ := fun b θ w =>
    δ₀ • A_hom (b, θ, w) + b • ((Φ_tr (θ, δ₀ • w)).2 - A_hom (1, θ, δ₀ • w))
  let rot2 : ℝ → ℝ × ℝ → ℝ × ℝ := fun φ z =>
    (z.1 * Real.cos φ - z.2 * Real.sin φ, z.1 * Real.sin φ + z.2 * Real.cos φ)
  let K : (ℝ × ℝ) × ℝ × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun x =>
    let z := x.1
    let θ := x.2.1
    let w := x.2.2
    let b := β (z.1 ^ 2 + z.2 ^ 2)
    (rot2 (b * ((Φ_tr (θ, δ₀ • w)).1 - θ)) z, W₀ b θ w)
  let K₀ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun p => (p.1, δ₀ • p.2)
  let Ψ_hdl : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun p => K (p.1, polarAngle p.1, p.2)

  have hK_smooth : ContDiff ℝ (⊤ : ℕ∞) K := by
    have hcz1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ × (ℝ × ℝ) => x.1.1) :=
      contDiff_fst.comp contDiff_fst
    have hcz2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ × (ℝ × ℝ) => x.1.2) :=
      contDiff_snd.comp contDiff_fst
    have hcθ : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ × (ℝ × ℝ) => x.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hcw : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ × (ℝ × ℝ) => x.2.2) :=
      contDiff_snd.comp contDiff_snd
    have hcb : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ × (ℝ × ℝ) =>
        β (x.1.1 ^ 2 + x.1.2 ^ 2)) :=
      hβ_smooth.comp ((hcz1.pow 2).add (hcz2.pow 2))
    have hc_arg : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ × (ℝ × ℝ) =>
        (x.2.1, δ₀ • x.2.2)) :=
      hcθ.prodMk ((contDiff_const (c := δ₀)).smul hcw)
    have hcφ : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ × (ℝ × ℝ) =>
        β (x.1.1 ^ 2 + x.1.2 ^ 2) * ((Φ_tr (x.2.1, δ₀ • x.2.2)).1 - x.2.1)) :=
      hcb.mul ((contDiff_fst.comp (hΦ_smooth.comp hc_arg)).sub hcθ)
    have hc_rot : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ × (ℝ × ℝ) =>
        rot2 (β (x.1.1 ^ 2 + x.1.2 ^ 2) * ((Φ_tr (x.2.1, δ₀ • x.2.2)).1 - x.2.1)) x.1) :=
      ((hcz1.mul (Real.contDiff_cos.comp hcφ)).sub
        (hcz2.mul (Real.contDiff_sin.comp hcφ))).prodMk
      ((hcz1.mul (Real.contDiff_sin.comp hcφ)).add
        (hcz2.mul (Real.contDiff_cos.comp hcφ)))
    have hc_W : ContDiff ℝ (⊤ : ℕ∞) (fun x : (ℝ × ℝ) × ℝ × (ℝ × ℝ) =>
        W₀ (β (x.1.1 ^ 2 + x.1.2 ^ 2)) x.2.1 x.2.2) :=
      ((contDiff_const (c := δ₀)).smul (hA_smooth.comp (hcb.prodMk (hcθ.prodMk hcw)))).add
        (hcb.smul ((contDiff_snd.comp (hΦ_smooth.comp hc_arg)).sub
          (hA_smooth.comp ((contDiff_const (c := (1 : ℝ))).prodMk hc_arg))))
    exact hc_rot.prodMk hc_W

  have hK₀_smooth : ContDiff ℝ (⊤ : ℕ∞) K₀ :=
    contDiff_fst.prodMk ((contDiff_const (c := δ₀)).smul contDiff_snd)

  have hK_per : ∀ z : ℝ × ℝ, ∀ θ : ℝ, ∀ w : ℝ × ℝ, K (z, θ + 2 * Real.pi, w) = K (z, θ, w) := by
    intro z θ w
    dsimp [K, W₀]
    have h1 : (Φ_tr (θ + 2 * Real.pi, δ₀ • w)).1 - (θ + 2 * Real.pi) =
        (Φ_tr (θ, δ₀ • w)).1 - θ := by
      rw [hΦ_per]; ring
    have h2 : (Φ_tr (θ + 2 * Real.pi, δ₀ • w)).2 = (Φ_tr (θ, δ₀ • w)).2 := by
      rw [hΦ_per]
    rw [h1, h2, hA_per, hA_per]

  have hK_per_int :
      ∀ (k : ℤ) (z : ℝ × ℝ) (θ : ℝ) (w : ℝ × ℝ),
        K (z, θ + (k : ℝ) * (2 * Real.pi), w) = K (z, θ, w) :=
    fun k z θ w => h_per_int (fun t => K (z, t, w)) (fun t => hK_per z t w) k θ

  have hK_core : ∀ z ∈ openDisk2 (1 / 2), ∀ θ : ℝ, ∀ w : ℝ × ℝ, K (z, θ, w) = K₀ (z, w) := by
    intro z hz θ w
    have hz_sq : z.1 ^ 2 + z.2 ^ 2 < (1 / 2 : ℝ) ^ 2 := hz
    have hb0 : β (z.1 ^ 2 + z.2 ^ 2) = 0 := hβ_zero _ (by linarith)
    dsimp [K, K₀, W₀, rot2]
    rw [hb0, zero_mul, Real.cos_zero, Real.sin_zero, zero_smul, add_zero, hA_zero]
    ext <;> ring

  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ_hdl :=
    h_polar_lift K K₀ hK_smooth hK₀_smooth hK_per hK_core

  have hΨ_norm_all : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      (Ψ_hdl p).1.1 ^ 2 + (Ψ_hdl p).1.2 ^ 2 = p.1.1 ^ 2 + p.1.2 ^ 2 := by
    intro p
    dsimp [Ψ_hdl, K, rot2]
    set φ := β (p.1.1 ^ 2 + p.1.2 ^ 2) * ((Φ_tr (polarAngle p.1, δ₀ • p.2)).1 - polarAngle p.1)
    linear_combination (p.1.1 ^ 2 + p.1.2 ^ 2) * Real.cos_sq_add_sin_sq φ

  have hΨ_maps : Set.MapsTo Ψ_hdl handle2 handle2 := by
    intro p ⟨hp1, hp2⟩
    refine ⟨?_, ?_⟩
    · show (Ψ_hdl p).1.1 ^ 2 + (Ψ_hdl p).1.2 ^ 2 < 2 ^ 2
      rw [hΨ_norm_all p]
      exact hp1
    · exact (hBounds (β (p.1.1 ^ 2 + p.1.2 ^ 2)) (hβ_mem _) (polarAngle p.1) p.2 hp2).1

  have h_rot_polar :
      ∀ (r θ φ : ℝ),
        rot2 φ (r * Real.cos θ, r * Real.sin θ) =
          (r * Real.cos (θ + φ), r * Real.sin (θ + φ)) := by
    intro r θ φ
    dsimp [rot2]
    rw [Real.cos_add, Real.sin_add]
    ext <;> ring

  have hΨ_collar :
      ∀ θ : ℝ, ∀ r ∈ Set.Ioo (1 : ℝ) 2, ∀ w ∈ openDisk2 (1 / 2),
        Ψ_hdl ((r * Real.cos θ, r * Real.sin θ), w) =
          ((r * Real.cos (Φ_tr (θ, (δ₀ * w.1, δ₀ * w.2))).1,
            r * Real.sin (Φ_tr (θ, (δ₀ * w.1, δ₀ * w.2))).1),
           (Φ_tr (θ, (δ₀ * w.1, δ₀ * w.2))).2) := by
    intro θ r ⟨hr1, _⟩ w _
    let z : ℝ × ℝ := (r * Real.cos θ, r * Real.sin θ)
    have hz_sq : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := by
      dsimp [z]; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    obtain ⟨k, hk⟩ := h_polar_mod θ r (by linarith)
    change K (z, polarAngle z, w) = _
    rw [hk, hK_per_int k z θ w]
    dsimp [K, W₀]
    have hb1 : β (z.1 ^ 2 + z.2 ^ 2) = 1 := by
      rw [hz_sq]
      exact hβ_one (r ^ 2) (by
        have : 1 * 1 ≤ r * r := mul_le_mul (le_of_lt hr1) (le_of_lt hr1) zero_le_one (by linarith)
        linarith [sq r])
    rw [hb1, one_mul, one_smul, h_rot_polar]
    have h_add_θ : θ + ((Φ_tr (θ, δ₀ • w)).1 - θ) = (Φ_tr (θ, δ₀ • w)).1 := by ring
    have h_smul_eq : δ₀ • w = (δ₀ * w.1, δ₀ * w.2) := rfl
    have h_W_cancel : δ₀ • A_hom (1, θ, w) + ((Φ_tr (θ, δ₀ • w)).2 - A_hom (1, θ, δ₀ • w)) =
        (Φ_tr (θ, δ₀ • w)).2 := by
      rw [hA_smul 1 θ δ₀ w]
      abel
    rw [h_add_θ, h_W_cancel, h_smul_eq]

  have hΨ_inj : Set.InjOn Ψ_hdl handle2 := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hq_eq : p₁.1.1 ^ 2 + p₁.1.2 ^ 2 = p₂.1.1 ^ 2 + p₂.1.2 ^ 2 := by
      rw [← hΨ_norm_all p₁, ← hΨ_norm_all p₂, heq]
    by_cases hz₁ : p₁.1 = (0, 0)
    · have hz₂_sq : p₂.1.1 ^ 2 + p₂.1.2 ^ 2 = 0 := by rw [← hq_eq, hz₁]; norm_num
      have hz₂ : p₂.1 = (0, 0) := h_sq_zero (le_of_eq hz₂_sq)
      have h0_disk : ((0 : ℝ), (0 : ℝ)) ∈ openDisk2 (1 / 2) := by
        show (0 : ℝ) ^ 2 + 0 ^ 2 < (1 / 2 : ℝ) ^ 2; norm_num
      have heq1 : Ψ_hdl p₁ = ((0, 0), δ₀ • p₁.2) := by
        change K (p₁.1, polarAngle p₁.1, p₁.2) = _
        rw [hz₁, hK_core (0, 0) h0_disk]
      have heq2 : Ψ_hdl p₂ = ((0, 0), δ₀ • p₂.2) := by
        change K (p₂.1, polarAngle p₂.1, p₂.2) = _
        rw [hz₂, hK_core (0, 0) h0_disk]
      rw [heq1, heq2] at heq
      have hw_smul : δ₀ • p₁.2 = δ₀ • p₂.2 := congrArg Prod.snd heq
      have hw_eq : p₁.2 = p₂.2 := smul_right_injective (ℝ × ℝ) (ne_of_gt hδ₀.1) hw_smul
      exact Prod.ext (hz₁.trans hz₂.symm) hw_eq
    · have hq_pos : 0 < p₁.1.1 ^ 2 + p₁.1.2 ^ 2 := by
        by_contra h_le
        exact hz₁ (h_sq_zero (not_lt.mp h_le))
      have hz₂ : p₂.1 ≠ (0, 0) := by
        intro h0
        rw [h0] at hq_eq
        norm_num at hq_eq
        linarith
      let r : ℝ := polarRadius p₁.1
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
      have hr_eq2 : polarRadius p₂.1 = r := by
        dsimp [r, polarRadius]; rw [hq_eq]
      let b : ℝ := β (p₁.1.1 ^ 2 + p₁.1.2 ^ 2)
      have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := hβ_mem _
      let θ₁ : ℝ := polarAngle p₁.1
      let θ₂_raw : ℝ := polarAngle p₂.1
      have hθ₁_mem := h_ang_mem p₁.1
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      let k : ℤ := Int.floor ((θ₁ - θ₂_raw + Real.pi) / (2 * Real.pi))
      let θ₂ : ℝ := θ₂_raw + (k : ℝ) * (2 * Real.pi)
      have hθ_diff_lo : -Real.pi ≤ θ₁ - θ₂ := by
        have hk : (k : ℝ) * (2 * Real.pi) ≤ θ₁ - θ₂_raw + Real.pi :=
          (le_div_iff₀ h2pi).mp (Int.floor_le _)
        dsimp [θ₂]; linarith
      have hθ_diff_hi : θ₁ - θ₂ < Real.pi := by
        have hk : θ₁ - θ₂_raw + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) :=
          (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
        dsimp [θ₂]; linarith
      have hθ₁_S : θ₁ ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) :=
        ⟨by linarith [hθ₁_mem.1, Real.pi_pos], by linarith [hθ₁_mem.2, Real.pi_pos]⟩
      have hθ₂_S : θ₂ ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) :=
        ⟨by linarith [hθ₁_mem.1, Real.pi_pos], by linarith [hθ₁_mem.2, Real.pi_pos]⟩
      have hp₁_rec : p₁.1 = (r * Real.cos θ₁, r * Real.sin θ₁) :=
        (h_polar_rec p₁.1 hz₁).symm
      have hp₂_rec : p₂.1 = (r * Real.cos θ₂, r * Real.sin θ₂) := by
        have hrec := (h_polar_rec p₂.1 hz₂).symm
        rw [hr_eq2] at hrec
        have hc_per : Real.cos θ₂ = Real.cos θ₂_raw :=
          h_per_int Real.cos Real.cos_add_two_pi k θ₂_raw
        have hs_per : Real.sin θ₂ = Real.sin θ₂_raw :=
          h_per_int Real.sin Real.sin_add_two_pi k θ₂_raw
        rw [hc_per, hs_per]
        exact hrec
      have hΨ₁_eq : Ψ_hdl p₁ =
          ((r * Real.cos (Θ₀ b θ₁ p₁.2), r * Real.sin (Θ₀ b θ₁ p₁.2)), W₀ b θ₁ p₁.2) := by
        change (rot2 (b * ((Φ_tr (θ₁, δ₀ • p₁.2)).1 - θ₁)) p₁.1, W₀ b θ₁ p₁.2) = _
        rw [hp₁_rec, h_rot_polar]
      have hΨ₂_eq : Ψ_hdl p₂ =
          ((r * Real.cos (Θ₀ b θ₂ p₂.2), r * Real.sin (Θ₀ b θ₂ p₂.2)), W₀ b θ₂ p₂.2) := by
        change K (p₂.1, θ₂_raw, p₂.2) = _
        rw [← hK_per_int k p₂.1 θ₂_raw p₂.2]
        change (rot2 (β (p₂.1.1 ^ 2 + p₂.1.2 ^ 2) * ((Φ_tr (θ₂, δ₀ • p₂.2)).1 - θ₂)) p₂.1,
          W₀ (β (p₂.1.1 ^ 2 + p₂.1.2 ^ 2)) θ₂ p₂.2) = _
        rw [← hq_eq]
        change (rot2 (b * ((Φ_tr (θ₂, δ₀ • p₂.2)).1 - θ₂)) p₂.1, W₀ b θ₂ p₂.2) = _
        rw [hp₂_rec, h_rot_polar]
      rw [hΨ₁_eq, hΨ₂_eq] at heq
      have hc_eq : Real.cos (Θ₀ b θ₁ p₁.2) = Real.cos (Θ₀ b θ₂ p₂.2) :=
        mul_left_cancel₀ (ne_of_gt hr_pos) (congrArg (Prod.fst ∘ Prod.fst) heq)
      have hs_eq : Real.sin (Θ₀ b θ₁ p₁.2) = Real.sin (Θ₀ b θ₂ p₂.2) :=
        mul_left_cancel₀ (ne_of_gt hr_pos) (congrArg (Prod.snd ∘ Prod.fst) heq)
      have hW_eq : W₀ b θ₁ p₁.2 = W₀ b θ₂ p₂.2 := congrArg Prod.snd heq
      obtain ⟨m, hm⟩ := h_cos_sin_inj hc_eq hs_eq
      have hdr₁ := (hBounds b hb_mem θ₁ p₁.2 hp₁.2).2
      have hdr₂ := (hBounds b hb_mem θ₂ p₂.2 hp₂.2).2
      have hdr₁' := abs_lt.mp hdr₁
      have hdr₂' := abs_lt.mp hdr₂
      have hm_lo : -1 < (m : ℝ) := by
        have h_mul : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by
          dsimp [Θ₀] at hdr₁' hdr₂' hm
          linarith [Real.pi_pos]
        by_contra h_le
        have := mul_le_mul_of_nonneg_right (not_lt.mp h_le) (le_of_lt h2pi)
        linarith
      have hm_hi : (m : ℝ) < 1 := by
        have h_mul : (m : ℝ) * (2 * Real.pi) < (1 : ℝ) * (2 * Real.pi) := by
          dsimp [Θ₀] at hdr₁' hdr₂' hm
          linarith [Real.pi_pos]
        by_contra h_ge
        have := mul_le_mul_of_nonneg_right (not_lt.mp h_ge) (le_of_lt h2pi)
        linarith
      have hm_int_lo : (-1 : ℤ) < m := Int.cast_lt.mp (by simpa using hm_lo)
      have hm_int_hi : m < (1 : ℤ) := Int.cast_lt.mp (by simpa using hm_hi)
      have hm_zero : m = 0 := by omega
      have hΘ_eq : Θ₀ b θ₁ p₁.2 = Θ₀ b θ₂ p₂.2 := by
        rw [hm, hm_zero]; simp
      have hw₁_ball : p₁.2 ∈ Metric.closedBall (0 : ℝ × ℝ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_of_lt (h_disk_norm (by norm_num) hp₁.2)
      have hw₂_ball : p₂.2 ∈ Metric.closedBall (0 : ℝ × ℝ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_of_lt (h_disk_norm (by norm_num) hp₂.2)
      have h_lip := hLip b hb_mem θ₁ hθ₁_S p₁.2 hw₁_ball θ₂ hθ₂_S p₂.2 hw₂_ball
      change η * ‖(θ₁, p₁.2) - (θ₂, p₂.2)‖ ≤
        ‖(Θ₀ b θ₁ p₁.2, W₀ b θ₁ p₁.2) - (Θ₀ b θ₂ p₂.2, W₀ b θ₂ p₂.2)‖ at h_lip
      rw [hΘ_eq, hW_eq, sub_self, norm_zero] at h_lip
      have h_norm_le : ‖(θ₁, p₁.2) - (θ₂, p₂.2)‖ ≤ 0 := by
        by_contra h_pos
        have h_gt : 0 < ‖(θ₁, p₁.2) - (θ₂, p₂.2)‖ := not_le.mp h_pos
        have h_prod : 0 < η * ‖(θ₁, p₁.2) - (θ₂, p₂.2)‖ := mul_pos hη h_gt
        linarith
      have h_norm_zero : ‖(θ₁, p₁.2) - (θ₂, p₂.2)‖ = 0 :=
        le_antisymm h_norm_le (norm_nonneg _)
      have h_pair_eq : (θ₁, p₁.2) = (θ₂, p₂.2) := sub_eq_zero.mp (norm_eq_zero.mp h_norm_zero)
      have hθ_eq : θ₁ = θ₂ := (Prod.mk.inj h_pair_eq).1
      have hp2_eq : p₁.2 = p₂.2 := (Prod.mk.inj h_pair_eq).2
      have hp1_eq : p₁.1 = p₂.1 := by rw [hp₁_rec, hp₂_rec, hθ_eq]
      exact Prod.ext hp1_eq hp2_eq

  have hΨ_bij : ∀ p ∈ handle2, Function.Bijective (fderiv ℝ Ψ_hdl p) := by
    intro p hp
    have hinj : Function.Injective (fderiv ℝ Ψ_hdl p) := by
      by_cases hp_core : p.1 ∈ openDisk2 (1 / 2)
      · let U₀ : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | x.1.1 ^ 2 + x.1.2 ^ 2 < (1 / 2 : ℝ) ^ 2}
        have hU₀_open : IsOpen U₀ :=
          isOpen_lt (((continuous_fst.comp continuous_fst).pow 2).add
            ((continuous_snd.comp continuous_fst).pow 2)) continuous_const
        let L₀ : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).prod
            (δ₀ • ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
        have hev : Ψ_hdl =ᶠ[nhds p] L₀ :=
          Filter.eventuallyEq_of_mem (hU₀_open.mem_nhds hp_core)
            (fun x hx => hK_core x.1 hx (polarAngle x.1) x.2)
        rw [hev.fderiv_eq, L₀.fderiv]
        intro d₁ d₂ hd
        change (d₁.1, δ₀ • d₁.2) = (d₂.1, δ₀ • d₂.2) at hd
        have hd1 : d₁.1 = d₂.1 := (Prod.mk.inj hd).1
        have hd2_smul : δ₀ • d₁.2 = δ₀ • d₂.2 := (Prod.mk.inj hd).2
        have hd2 : d₁.2 = d₂.2 :=
          smul_right_injective (ℝ × ℝ) (ne_of_gt hδ₀.1) hd2_smul
        exact Prod.ext hd1 hd2
      · have hp_sq_ge : (1 / 2 : ℝ) ^ 2 ≤ p.1.1 ^ 2 + p.1.2 ^ 2 :=
          not_lt.mp hp_core
        have hp_sq_pos : 0 < p.1.1 ^ 2 + p.1.2 ^ 2 := by linarith
        have hp1_ne : p.1 ≠ (0, 0) := by
          intro h0; rw [h0] at hp_sq_pos; norm_num at hp_sq_pos
        let r₀ : ℝ := polarRadius p.1
        have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr hp_sq_pos
        let θ₀ : ℝ := polarAngle p.1
        have hθ₀_mem := h_ang_mem p.1
        have hθ₀_Ioo : θ₀ ∈ Set.Ioo (-2 * Real.pi) (4 * Real.pi) :=
          ⟨by linarith [hθ₀_mem.1, Real.pi_pos], by linarith [hθ₀_mem.2, Real.pi_pos]⟩
        let P : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
          fun u => ((u.1.1 * Real.cos u.1.2, u.1.1 * Real.sin u.1.2), u.2)
        let F : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
          fun u => ((u.1.1, Θ₀ (β (u.1.1 ^ 2)) u.1.2 u.2), W₀ (β (u.1.1 ^ 2)) u.1.2 u.2)
        let u₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((r₀, θ₀), p.2)
        have hP_u₀ : P u₀ = p := Prod.ext (h_polar_rec p.1 hp1_ne) rfl
        have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) P := by
          have hcr : ContDiff ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) => u.1.1) :=
            contDiff_fst.comp contDiff_fst
          have hcθ : ContDiff ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) => u.1.2) :=
            contDiff_snd.comp contDiff_fst
          exact ((hcr.mul (Real.contDiff_cos.comp hcθ)).prodMk
            (hcr.mul (Real.contDiff_sin.comp hcθ))).prodMk contDiff_snd
        have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
          have hcr : ContDiff ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) => u.1.1) :=
            contDiff_fst.comp contDiff_fst
          have hcθ : ContDiff ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) => u.1.2) :=
            contDiff_snd.comp contDiff_fst
          have hcw : ContDiff ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) => u.2) := contDiff_snd
          have hcb : ContDiff ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) => β (u.1.1 ^ 2)) :=
            hβ_smooth.comp (hcr.pow 2)
          have hc_arg : ContDiff ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) => (u.1.2, δ₀ • u.2)) :=
            hcθ.prodMk ((contDiff_const (c := δ₀)).smul hcw)
          have hc_Θ : ContDiff ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) =>
              Θ₀ (β (u.1.1 ^ 2)) u.1.2 u.2) :=
            hcθ.add (hcb.mul ((contDiff_fst.comp (hΦ_smooth.comp hc_arg)).sub hcθ))
          have hc_W : ContDiff ℝ (⊤ : ℕ∞) (fun u : (ℝ × ℝ) × (ℝ × ℝ) =>
              W₀ (β (u.1.1 ^ 2)) u.1.2 u.2) :=
            ((contDiff_const (c := δ₀)).smul (hA_smooth.comp (hcb.prodMk (hcθ.prodMk hcw)))).add
              (hcb.smul ((contDiff_snd.comp (hΦ_smooth.comp hc_arg)).sub
                (hA_smooth.comp ((contDiff_const (c := (1 : ℝ))).prodMk hc_arg))))
          exact (hcr.prodMk hc_Θ).prodMk hc_W
        let U_pos : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {u | 0 < u.1.1}
        have hU_pos_open : IsOpen U_pos :=
          isOpen_lt continuous_const (continuous_fst.comp continuous_fst)
        have h_conj : (Ψ_hdl ∘ P) =ᶠ[nhds u₀] (P ∘ F) := by
          refine Filter.eventuallyEq_of_mem (hU_pos_open.mem_nhds hr₀_pos)
            (fun u (hu : 0 < u.1.1) => ?_)
          change K ((u.1.1 * Real.cos u.1.2, u.1.1 * Real.sin u.1.2),
            polarAngle (u.1.1 * Real.cos u.1.2, u.1.1 * Real.sin u.1.2), u.2) = P (F u)
          obtain ⟨k, hk⟩ := h_polar_mod u.1.2 u.1.1 hu
          rw [hk, hK_per_int k _ u.1.2 u.2]
          dsimp [K, P, F, Θ₀]
          have h_sq_r : (u.1.1 * Real.cos u.1.2) ^ 2 + (u.1.1 * Real.sin u.1.2) ^ 2 = u.1.1 ^ 2 := by
            linear_combination u.1.1 ^ 2 * Real.cos_sq_add_sin_sq u.1.2
          rw [h_sq_r, h_rot_polar]
        have hd_Ψ : DifferentiableAt ℝ Ψ_hdl (P u₀) :=
          (hΨ_smooth.differentiable (by simp)) (P u₀)
        have hd_P₀ : DifferentiableAt ℝ P u₀ :=
          (hP_smooth.differentiable (by simp)) u₀
        have hd_P₁ : DifferentiableAt ℝ P (F u₀) :=
          (hP_smooth.differentiable (by simp)) (F u₀)
        have hd_F₀ : DifferentiableAt ℝ F u₀ :=
          (hF_smooth.differentiable (by simp)) u₀
        have h_fderiv_conj :
            (fderiv ℝ Ψ_hdl p).comp (fderiv ℝ P u₀) =
              (fderiv ℝ P (F u₀)).comp (fderiv ℝ F u₀) := by
          have h_ev_fd : fderiv ℝ (Ψ_hdl ∘ P) u₀ = fderiv ℝ (P ∘ F) u₀ := h_conj.fderiv_eq
          rw [fderiv_comp u₀ hd_Ψ hd_P₀, fderiv_comp u₀ hd_P₁ hd_F₀, hP_u₀] at h_ev_fd
          exact h_ev_fd
        have hP_u₀_bij := h_P_bij r₀ θ₀ p.2 hr₀_pos
        have hP_Fu₀_bij := h_P_bij r₀ (Θ₀ (β (r₀ ^ 2)) θ₀ p.2) (W₀ (β (r₀ ^ 2)) θ₀ p.2) hr₀_pos
        have hF_inj : Function.Injective (fderiv ℝ F u₀) := by
          intro d₁ d₂ hFd_eq
          set d := d₁ - d₂
          have hFd : fderiv ℝ F u₀ d = 0 := by
            dsimp [d]; rw [map_sub, hFd_eq, sub_self]
          let π_r : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
          have hπ_comp : π_r ∘ F = π_r := rfl
          have hd_r : d.1.1 = 0 := by
            have h_fd_π : fderiv ℝ (π_r ∘ F) u₀ = π_r.comp (fderiv ℝ F u₀) := by
              rw [fderiv_comp u₀ π_r.differentiableAt hd_F₀, π_r.fderiv]
            rw [hπ_comp, π_r.fderiv] at h_fd_π
            have h_app := congrArg (fun L => L d) h_fd_π
            simpa [π_r, hFd] using h_app
          let L_ι : (ℝ × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
            ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).prod
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
          let ι : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
            fun x => L_ι x + ((r₀, 0), (0 : ℝ × ℝ))
          have hι_pt : ι (θ₀, p.2) = u₀ := by
            ext <;> simp [ι, L_ι, u₀]
          have hι_fd : HasFDerivAt ι L_ι (θ₀, p.2) :=
            L_ι.hasFDerivAt.add_const ((r₀, 0), (0 : ℝ × ℝ))
          let π_θw : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
              (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
          let G₀ : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
            fun x => (Θ₀ (β (r₀ ^ 2)) x.1 x.2, W₀ (β (r₀ ^ 2)) x.1 x.2)
          have hG₀_eq : G₀ = π_θw ∘ F ∘ ι := by
            funext x
            ext <;> simp [G₀, π_θw, F, ι, L_ι]
          have hG₀_fd : HasFDerivAt G₀ (π_θw.comp ((fderiv ℝ F u₀).comp L_ι)) (θ₀, p.2) := by
            rw [hG₀_eq]
            have hd_F_ι : HasFDerivAt F (fderiv ℝ F u₀) (ι (θ₀, p.2)) := by
              rw [hι_pt]; exact hd_F₀.hasFDerivAt
            exact π_θw.hasFDerivAt.comp (θ₀, p.2) (hd_F_ι.comp (θ₀, p.2) hι_fd)
          have hL_ι_d : L_ι (d.1.2, d.2) = d := by
            ext <;> simp [L_ι, hd_r]
          have hG₀_d : fderiv ℝ G₀ (θ₀, p.2) (d.1.2, d.2) = 0 := by
            rw [hG₀_fd.fderiv]
            simp [hL_ι_d, hFd]
          have hG₀_zero : fderiv ℝ G₀ (θ₀, p.2) (0, (0, 0)) = 0 := map_zero _
          have h_sub_inj := hFDerivInj (β (r₀ ^ 2)) (hβ_mem _) θ₀ hθ₀_Ioo p.2 hp.2
            (hG₀_d.trans hG₀_zero.symm)
          have hd_θ : d.1.2 = 0 := congrArg Prod.fst h_sub_inj
          have hd_w : d.2 = (0, 0) := congrArg Prod.snd h_sub_inj
          exact sub_eq_zero.mp (Prod.ext (Prod.ext hd_r hd_θ) hd_w)
        intro y₁ y₂ hy
        obtain ⟨x₁, rfl⟩ := hP_u₀_bij.2 y₁
        obtain ⟨x₂, rfl⟩ := hP_u₀_bij.2 y₂
        have h_comp_eq : ((fderiv ℝ Ψ_hdl p).comp (fderiv ℝ P u₀)) x₁ =
            ((fderiv ℝ Ψ_hdl p).comp (fderiv ℝ P u₀)) x₂ := hy
        rw [h_fderiv_conj] at h_comp_eq
        have hFx : fderiv ℝ F u₀ x₁ = fderiv ℝ F u₀ x₂ := hP_Fu₀_bij.1 h_comp_eq
        rw [hF_inj hFx]
    have h_lin_inj : Function.Injective (fderiv ℝ Ψ_hdl p).toLinearMap := hinj
    have h_surj : Function.Surjective (fderiv ℝ Ψ_hdl p).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp h_lin_inj
    exact ⟨hinj, h_surj⟩

  exact ⟨δ₀, Ψ_hdl, hδ₀, hΨ_smooth, hΨ_maps, hΨ_inj, hΨ_bij,
    fun p _ => hΨ_norm_all p, hΨ_collar⟩

