import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem u_arch_neck_prism_pl_chart (_hTK : PAOrientedToolkitProp)
    (_hCollarInv : ∀ (X : Set R3) (b : R3 → R3),
      IsCompact X → IsPiecewiseAffineMapOn X b → Set.InjOn b X →
      ∃ b_inv : R3 → R3,
        IsPiecewiseAffineMapOn (b '' X) b_inv ∧
        (∀ u ∈ X, b_inv (b u) = u) ∧
        (∀ y ∈ b '' X, b (b_inv y) = y))
    (_hGPA_vec : ∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)))
    (_hGPA_lat : (∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c)) ∧
      (∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x)) ∧
      (∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
        IsGlobalPA (fun x => f x + g x) ∧
        IsGlobalPA (fun x => f x - g x) ∧
        IsGlobalPA (fun x => max (f x) (g x)) ∧
        IsGlobalPA (fun x => min (f x) (g x))))
    (h_tilde h_tilde_inv : R3 → R3)
    (c₁ δ_x R_m c_c c_d : ℝ) (side : Fin 4) (s_k ε : ℝ)
    (β β_inv : R3 → R3)
    (hCont_ht : Continuous h_tilde)
    (hCont_inv : ContinuousOn h_tilde_inv (h_tilde '' Set.univ))
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hcc_pos : 0 < c_c) (hcc_lt : c_c < c_d) (hcd_lt : c_d < c₁)
    (hδ_pos : 0 < δ_x) (hRm : 4 ≤ R_m)
    (hsk_lo : -R_m + 1 / 16 ≤ s_k) (hsk_hi : s_k ≤ R_m - 1 / 16)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 512))
    (hNeck_one :
      let p := neckCenter R_m side s_k
      let C_n := sqTubeShellDom (c₁ + δ_x) p (1 / 128 - ε) (1 / 128 + ε)
      IsPLHomeoOn C_n (β '' C_n) β β_inv ∧
      (∀ x ∈ C_n, c_c ≤ |x 0| → β x = h_tilde x) ∧
      (∀ x ∈ C_n, |x 0| ≤ c_c → |h_tilde_inv (β x) 0| < c_d) ∧
      β '' sqTubeShellDom c₁ p (1 / 128 - ε) (1 / 128 + ε) ⊆
        h_tilde '' {v : R3 | |v 0| ≤ c₁ ∧ |v 1 - p.1| < 9 / 1024 ∧ |v 2 - p.2| < 9 / 1024} ∧
      (∀ x ∈ C_n, |x 0| ≤ c₁ →
        (match side.val with
         | 0 => x 2 = s_k ∧ x 1 ≤ R_m - 1 / 128 + ε
         | 1 => x 1 = s_k ∧ x 2 ≤ R_m - 1 / 128 + ε
         | 2 => x 2 = s_k ∧ -R_m + 1 / 128 - ε ≤ x 1
         | _ => x 1 = s_k ∧ -R_m + 1 / 128 - ε ≤ x 2) →
        max (|h_tilde_inv (β x) 1|) (|h_tilde_inv (β x) 2|) < R_m - 3 / 512) ∧
      (∀ x ∈ C_n, |x 0| ≤ c₁ →
        (match side.val with
         | 0 => x 2 = s_k ∧ R_m + 1 / 128 - ε ≤ x 1
         | 1 => x 1 = s_k ∧ R_m + 1 / 128 - ε ≤ x 2
         | 2 => x 2 = s_k ∧ x 1 ≤ -R_m - 1 / 128 + ε
         | _ => x 1 = s_k ∧ x 2 ≤ -R_m - 1 / 128 + ε) →
        R_m + 3 / 512 < max (|h_tilde_inv (β x) 1|) (|h_tilde_inv (β x) 2|))) :
    ∃ (Ψ Ψ_inv : R3 → R3) (c_flat : ℝ),
      pbPrismChartSpec h_tilde h_tilde_inv c₁ δ_x R_m c_c c_d side s_k ε Ψ Ψ_inv c_flat :=
by
  classical
  
  rcases hε with ⟨hε_pos, hε_lt⟩
  have hc₁_pos : 0 < c₁ := by linarith
  have hcc_lt_c₁ : c_c < c₁ := lt_trans hcc_lt hcd_lt
  let c_ext : ℝ := c₁ + (1 / 2 : ℝ) * δ_x
  have hcext_pos : 0 < c_ext := by dsimp [c_ext]; linarith
  have hcext_lt : c_ext < c₁ + δ_x := by dsimp [c_ext]; linarith
  have hRm_pos : 0 < R_m := by linarith
  let R_in : ℝ := 1 / 128 - ε
  let R_out : ℝ := 1 / 128 + ε
  let r_arch : ℝ → ℝ := fun u₂ => 1 / 128 + ε * u₂
  have hRin_gt : 3 / 512 < R_in := by dsimp [R_in]; linarith
  have hRin_pos : 0 < R_in := by linarith
  have hRout_lt : R_out < 5 / 512 := by dsimp [R_out]; linarith
  have hRout_pos : 0 < R_out := by linarith
  have hr_arch_bounds : ∀ u₂ : ℝ, |u₂| ≤ 1 →
      R_in ≤ r_arch u₂ ∧ r_arch u₂ ≤ R_out ∧ 3 / 512 < r_arch u₂ ∧ r_arch u₂ < 5 / 512 := by
    intro u₂ hu₂
    rcases abs_le.mp hu₂ with ⟨hlo, hhi⟩
    have h1 : R_in ≤ r_arch u₂ := by dsimp [R_in, r_arch]; nlinarith
    have h2 : r_arch u₂ ≤ R_out := by dsimp [R_out, r_arch]; nlinarith
    exact ⟨h1, h2, lt_of_lt_of_le hRin_gt h1, lt_of_le_of_lt h2 hRout_lt⟩
  have hSideCases : ∀ s : Fin 4, s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by
    intro s; have := s.isLt; omega
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  let p : ℝ × ℝ := neckCenter R_m side s_k
  let C_n : Set R3 := sqTubeShellDom (c₁ + δ_x) p R_in R_out
  obtain ⟨hPL_β, hCol_β, hCore_β, hBox_β, hFootIn_β, hFootOut_β⟩ := hNeck_one

  rcases _hGPA_lat with ⟨hGPA_aff, hGPA_smul, hGPA_bin⟩
  have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ : R3 => c) := by
    intro c
    have hEq : (fun _ : R3 => c) = (fun x : R3 => inner ℝ (0 : R3) x + c) := by
      ext x; simp
    rw [hEq]
    exact hGPA_aff 0 c
  have hInner_mkR3 : ∀ (a₀ a₁ a₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a₀ a₁ a₂) x = a₀ * x 0 + a₁ * x 1 + a₂ * x 2 := by
    intro a₀ a₁ a₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change x 0 * a₀ + x 1 * a₁ + x 2 * a₂ = a₀ * x 0 + a₁ * x 1 + a₂ * x 2
    ring
  have hGPA_coord : ∀ i : Fin 3, IsGlobalPA (fun x : R3 => x i) := by
    intro i
    fin_cases i
    · change IsGlobalPA (fun x : R3 => x 0)
      have hEq : (fun x : R3 => x 0) = (fun x : R3 => inner ℝ (BraidClosure.mkR3 1 0 0) x + 0) := by
        ext x; rw [hInner_mkR3]; ring
      rw [hEq]; exact hGPA_aff _ 0
    · change IsGlobalPA (fun x : R3 => x 1)
      have hEq : (fun x : R3 => x 1) = (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 1 0) x + 0) := by
        ext x; rw [hInner_mkR3]; ring
      rw [hEq]; exact hGPA_aff _ 0
    · change IsGlobalPA (fun x : R3 => x 2)
      have hEq : (fun x : R3 => x 2) = (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 0 1) x + 0) := by
        ext x; rw [hInner_mkR3]; ring
      rw [hEq]; exact hGPA_aff _ 0
  have hGPA_add : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x + g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).1
  have hGPA_sub : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => f x - g x) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.1
  have hGPA_max : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => max (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.1
  have hGPA_min : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g → IsGlobalPA (fun x => min (f x) (g x)) :=
    fun hf hg => (hGPA_bin _ _ hf hg).2.2.2
  have hGPA_neg : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => -f x) := by
    intro f hf
    have hEq : (fun x : R3 => -f x) = (fun x : R3 => (-1 : ℝ) * f x) := by ext x; ring
    rw [hEq]; exact hGPA_smul (-1) f hf
  have hGPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
    intro f hf
    have hEq : (fun x : R3 => |f x|) = (fun x : R3 => max (f x) (-f x)) := by
      ext x; simp [abs_eq_max_neg]
    rw [hEq]; exact hGPA_max hf (hGPA_neg hf)

  
  let P_ext : Set R3 := pbPrismExtDom c₁ δ_x
  have hClosed_Pext : IsClosed P_ext :=
    (isClosed_le (hCont_coord 0).abs continuous_const).inter
      ((isClosed_le (hCont_coord 1).abs continuous_const).inter
        (isClosed_le (hCont_coord 2).abs continuous_const))
  have hComp_Pext : IsCompact P_ext := by
    let B_ext : ℝ := c_ext + 1
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B_ext)) hClosed_Pext ?_
    intro u ⟨hu0, hu1, hu2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hB0 : 0 < B_ext := by dsimp [B_ext]; linarith
    have hsq0 : |u 0| ^ 2 ≤ B_ext ^ 2 := by
      have hle : |u 0| ≤ B_ext := by dsimp [B_ext, c_ext] at hu0 ⊢; linarith
      have hnn : 0 ≤ |u 0| := abs_nonneg _
      nlinarith
    have hsq1 : |u 1| ^ 2 ≤ B_ext ^ 2 := by
      have hle : |u 1| ≤ B_ext := by dsimp [B_ext]; linarith
      have hnn : 0 ≤ |u 1| := abs_nonneg _
      nlinarith
    have hsq2 : |u 2| ^ 2 ≤ B_ext ^ 2 := by
      have hle : |u 2| ≤ B_ext := by dsimp [B_ext]; linarith
      have hnn : 0 ≤ |u 2| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hnorm_nn : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  let a_ext : R3 := BraidClosure.mkR3 (-c_ext) (-1) (-1)
  let b_ext : R3 := BraidClosure.mkR3 c_ext 1 1
  let H_ext : PolyCell3 := boxPolyCell a_ext b_ext
  have hHext_eq : polyCellSet H_ext = P_ext := by
    ext u
    simp only [polyCellSet, H_ext, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, P_ext, pbPrismExtDom, Set.mem_setOf_eq, hInner_mkR3]
    dsimp [a_ext, b_ext, BraidClosure.mkR3, c_ext]
    simp only [abs_le]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let O_ext : Set R3 := {u : R3 | |u 0| < c_ext ∧ |u 1| < 1 ∧ |u 2| < 1}
  have hOpen_Oext : IsOpen O_ext :=
    (isOpen_lt (hCont_coord 0).abs continuous_const).inter
      ((isOpen_lt (hCont_coord 1).abs continuous_const).inter
        (isOpen_lt (hCont_coord 2).abs continuous_const))
  have hOext_sub_int : O_ext ⊆ interior P_ext :=
    interior_maximal (fun _ ⟨h0, h1, h2⟩ => ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩) hOpen_Oext
  have hZero_in_Oext : (0 : R3) ∈ O_ext := by
    change |(0 : ℝ)| < c_ext ∧ |(0 : ℝ)| < 1 ∧ |(0 : ℝ)| < 1
    rw [abs_zero]
    exact ⟨hcext_pos, zero_lt_one, zero_lt_one⟩
  have hPart_Pext : IsPolyCellPartition P_ext [H_ext] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      rw [hHext_eq]
      exact ⟨0, hOext_sub_int hZero_in_Oext⟩
    · intro i j hij
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact absurd (Fin.ext (by omega)) hij
    · ext u
      simp [hHext_eq]
  let U_78 : Set R3 := {u : R3 | |u 0| < c₁ + (1 / 2 : ℝ) * δ_x ∧ |u 1| < 1 ∧ |u 2| < 7 / 8}
  have hOpen_U78 : IsOpen U_78 :=
    (isOpen_lt (hCont_coord 0).abs continuous_const).inter
      ((isOpen_lt (hCont_coord 1).abs continuous_const).inter
        (isOpen_lt (hCont_coord 2).abs continuous_const))
  have hU78_sub_int : U_78 ⊆ interior P_ext :=
    fun _ ⟨h0, h1, h2⟩ => hOext_sub_int ⟨h0, h1, by linarith⟩

  
  let ρ_arch : ℝ → ℝ → ℝ := fun w u₂ => max (R_in * w) (R_out * w - ε * (1 - u₂))
  let w_pos : ℝ → ℝ := fun u₁ => min 1 (max 0 (3 * u₁))
  let w_neg : ℝ → ℝ := fun u₁ => min 1 (max 0 (-3 * u₁))
  let w_b : ℝ → ℝ := fun u₁ => min 1 (max 0 ((3 / 2 : ℝ) * (1 - |u₁|)))
  let a_arch : ℝ → ℝ → ℝ := fun u₁ u₂ => ρ_arch (w_pos u₁) u₂ - ρ_arch (w_neg u₁) u₂
  let b_arch : ℝ → ℝ → ℝ := fun u₁ u₂ => ρ_arch (w_b u₁) u₂

  have hρ_strictMono : ∀ u₂ : ℝ, StrictMono (fun w => ρ_arch w u₂) := by
    intro u₂ w₁ w₂ hw
    dsimp only [ρ_arch]
    refine max_lt ?_ ?_
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hw hRin_pos) (le_max_left _ _)
    · exact lt_of_lt_of_le (by nlinarith : R_out * w₁ - ε * (1 - u₂) < R_out * w₂ - ε * (1 - u₂))
        (le_max_right _ _)
  have hρ_zero : ∀ u₂ : ℝ, |u₂| ≤ 1 → ρ_arch 0 u₂ = 0 := by
    intro u₂ hu₂
    rcases abs_le.mp hu₂ with ⟨_, hhi⟩
    dsimp only [ρ_arch]
    rw [mul_zero, mul_zero, zero_sub]
    exact max_eq_left (by nlinarith)
  have hρ_one : ∀ u₂ : ℝ, |u₂| ≤ 1 → ρ_arch 1 u₂ = r_arch u₂ := by
    intro u₂ hu₂
    rcases abs_le.mp hu₂ with ⟨hlo, _⟩
    dsimp only [ρ_arch, R_in, R_out, r_arch]
    have hEq : (1 / 128 + ε) * 1 - ε * (1 - u₂) = 1 / 128 + ε * u₂ := by ring
    rw [mul_one, hEq]
    exact max_eq_right (by nlinarith)
  have hρ_range : ∀ w u₂ : ℝ, 0 ≤ w → w ≤ 1 → |u₂| ≤ 1 →
      0 ≤ ρ_arch w u₂ ∧ ρ_arch w u₂ ≤ r_arch u₂ := by
    intro w u₂ hw0 hw1 hu₂
    refine ⟨?_, ?_⟩
    · rw [← hρ_zero u₂ hu₂]
      exact (hρ_strictMono u₂).monotone hw0
    · rw [← hρ_one u₂ hu₂]
      exact (hρ_strictMono u₂).monotone hw1

  have hw_pos_mem : ∀ u₁ : ℝ, 0 ≤ w_pos u₁ ∧ w_pos u₁ ≤ 1 :=
    fun _ => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hw_neg_mem : ∀ u₁ : ℝ, 0 ≤ w_neg u₁ ∧ w_neg u₁ ≤ 1 :=
    fun _ => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hw_b_mem : ∀ u₁ : ℝ, 0 ≤ w_b u₁ ∧ w_b u₁ ≤ 1 :=
    fun _ => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have ha_of_nonpos : ∀ u₁ u₂ : ℝ, u₁ ≤ 0 → |u₂| ≤ 1 → a_arch u₁ u₂ = -ρ_arch (w_neg u₁) u₂ := by
    intro u₁ u₂ hu₁ hu₂
    have hw0 : w_pos u₁ = 0 := by
      dsimp only [w_pos]
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    dsimp only [a_arch]
    rw [hw0, hρ_zero u₂ hu₂, zero_sub]
  have ha_of_nonneg : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → |u₂| ≤ 1 → a_arch u₁ u₂ = ρ_arch (w_pos u₁) u₂ := by
    intro u₁ u₂ hu₁ hu₂
    have hw0 : w_neg u₁ = 0 := by
      dsimp only [w_neg]
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    dsimp only [a_arch]
    rw [hw0, hρ_zero u₂ hu₂, sub_zero]
  have hab_bounds : ∀ u₁ u₂ : ℝ, |u₂| ≤ 1 →
      |a_arch u₁ u₂| ≤ r_arch u₂ ∧ 0 ≤ b_arch u₁ u₂ ∧ b_arch u₁ u₂ ≤ r_arch u₂ := by
    intro u₁ u₂ hu₂
    have hb := hρ_range (w_b u₁) u₂ (hw_b_mem u₁).1 (hw_b_mem u₁).2 hu₂
    refine ⟨?_, hb.1, hb.2⟩
    rcases le_total u₁ 0 with hle | hge
    · rw [ha_of_nonpos u₁ u₂ hle hu₂, abs_neg]
      have hn := hρ_range (w_neg u₁) u₂ (hw_neg_mem u₁).1 (hw_neg_mem u₁).2 hu₂
      rw [abs_of_nonneg hn.1]
      exact hn.2
    · rw [ha_of_nonneg u₁ u₂ hge hu₂]
      have hp := hρ_range (w_pos u₁) u₂ (hw_pos_mem u₁).1 (hw_pos_mem u₁).2 hu₂
      rw [abs_of_nonneg hp.1]
      exact hp.2

  have ha_mid_strictMono : ∀ u₂ : ℝ, |u₂| ≤ 1 →
      ∀ x y : ℝ, |x| ≤ 1 / 3 → |y| ≤ 1 / 3 → x < y → a_arch x u₂ < a_arch y u₂ := by
    intro u₂ hu₂ x y hx hy hxy
    rcases abs_le.mp hx with ⟨hx_lo, hx_hi⟩
    rcases abs_le.mp hy with ⟨hy_lo, hy_hi⟩
    by_cases hy0 : y ≤ 0
    · have hx0 : x ≤ 0 := le_of_lt (lt_of_lt_of_le hxy hy0)
      rw [ha_of_nonpos x u₂ hx0 hu₂, ha_of_nonpos y u₂ hy0 hu₂, neg_lt_neg_iff]
      have hwx : w_neg x = -3 * x := by
        dsimp only [w_neg]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      have hwy : w_neg y = -3 * y := by
        dsimp only [w_neg]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      rw [hwx, hwy]
      exact hρ_strictMono u₂ (by linarith)
    · push_neg at hy0
      by_cases hx0 : 0 ≤ x
      · rw [ha_of_nonneg x u₂ hx0 hu₂, ha_of_nonneg y u₂ (le_of_lt hy0) hu₂]
        have hwx : w_pos x = 3 * x := by
          dsimp only [w_pos]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        have hwy : w_pos y = 3 * y := by
          dsimp only [w_pos]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        rw [hwx, hwy]
        exact hρ_strictMono u₂ (by linarith)
      · push_neg at hx0
        rw [ha_of_nonpos x u₂ (le_of_lt hx0) hu₂, ha_of_nonneg y u₂ (le_of_lt hy0) hu₂]
        have hwx : w_neg x = -3 * x := by
          dsimp only [w_neg]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        have hwy : w_pos y = 3 * y := by
          dsimp only [w_pos]; rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        rw [hwx, hwy]
        have h1 : 0 < ρ_arch (-3 * x) u₂ := by
          rw [← hρ_zero u₂ hu₂]; exact hρ_strictMono u₂ (by linarith)
        have h2 : 0 < ρ_arch (3 * y) u₂ := by
          rw [← hρ_zero u₂ hu₂]; exact hρ_strictMono u₂ (by linarith)
        linarith

  have hRegimeL : ∀ u₁ u₂ : ℝ, -1 ≤ u₁ → u₁ < -1 / 3 → |u₂| ≤ 1 →
      a_arch u₁ u₂ = -r_arch u₂ ∧
      w_b u₁ = (3 / 2 : ℝ) * (1 + u₁) ∧
      b_arch u₁ u₂ < r_arch u₂ := by
    intro u₁ u₂ hu₁_lo hu₁_hi hu₂
    have ha : a_arch u₁ u₂ = -r_arch u₂ := by
      rw [ha_of_nonpos u₁ u₂ (by linarith) hu₂]
      have hwn : w_neg u₁ = 1 := by
        dsimp only [w_neg]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      rw [hwn, hρ_one u₂ hu₂]
    have hwb : w_b u₁ = (3 / 2 : ℝ) * (1 + u₁) := by
      dsimp only [w_b]
      rw [abs_of_neg (by linarith), show 1 - -u₁ = 1 + u₁ by ring,
        max_eq_right (by linarith), min_eq_right (by linarith)]
    refine ⟨ha, hwb, ?_⟩
    dsimp only [b_arch]
    rw [hwb, ← hρ_one u₂ hu₂]
    exact hρ_strictMono u₂ (by linarith)

  have hRegimeM : ∀ u₁ u₂ : ℝ, |u₁| ≤ 1 / 3 → |u₂| ≤ 1 →
      b_arch u₁ u₂ = r_arch u₂ := by
    intro u₁ u₂ hu₁ hu₂
    have hwb : w_b u₁ = 1 := by
      dsimp only [w_b]
      have hge1 : 1 ≤ (3 / 2 : ℝ) * (1 - |u₁|) := by linarith
      rw [max_eq_right (by linarith), min_eq_left hge1]
    dsimp only [b_arch]
    rw [hwb, hρ_one u₂ hu₂]

  have hRegimeR : ∀ u₁ u₂ : ℝ, 1 / 3 < u₁ → u₁ ≤ 1 → |u₂| ≤ 1 →
      a_arch u₁ u₂ = r_arch u₂ ∧
      w_b u₁ = (3 / 2 : ℝ) * (1 - u₁) ∧
      b_arch u₁ u₂ < r_arch u₂ := by
    intro u₁ u₂ hu₁_lo hu₁_hi hu₂
    have ha : a_arch u₁ u₂ = r_arch u₂ := by
      rw [ha_of_nonneg u₁ u₂ (by linarith) hu₂]
      have hwp : w_pos u₁ = 1 := by
        dsimp only [w_pos]; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      rw [hwp, hρ_one u₂ hu₂]
    have hwb : w_b u₁ = (3 / 2 : ℝ) * (1 - u₁) := by
      dsimp only [w_b]
      rw [abs_of_pos (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]
    refine ⟨ha, hwb, ?_⟩
    dsimp only [b_arch]
    rw [hwb, ← hρ_one u₂ hu₂]
    exact hρ_strictMono u₂ (by linarith)

  have hArch_max : ∀ u₁ u₂ : ℝ, |u₁| ≤ 1 → |u₂| ≤ 1 →
      max (|a_arch u₁ u₂|) (|b_arch u₁ u₂|) = r_arch u₂ := by
    intro u₁ u₂ hu₁ hu₂
    obtain ⟨ha_le, hb_nn, hb_le⟩ := hab_bounds u₁ u₂ hu₂
    have hr_pos : 0 < r_arch u₂ := by linarith [(hr_arch_bounds u₂ hu₂).2.2.1]
    rw [abs_of_nonneg hb_nn]
    rcases abs_le.mp hu₁ with ⟨hu₁_lo, hu₁_hi⟩
    by_cases hL : u₁ < -1 / 3
    · rw [(hRegimeL u₁ u₂ hu₁_lo hL hu₂).1, abs_neg, abs_of_pos hr_pos]
      exact max_eq_left hb_le
    · by_cases hR : 1 / 3 < u₁
      · rw [(hRegimeR u₁ u₂ hR hu₁_hi hu₂).1, abs_of_pos hr_pos]
        exact max_eq_left hb_le
      · have hM : |u₁| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hRegimeM u₁ u₂ hM hu₂]
        exact max_eq_right ha_le

  have hArch_at_0 : ∀ u₂ : ℝ, |u₂| ≤ 1 →
      a_arch 0 u₂ = 0 ∧ b_arch 0 u₂ = r_arch u₂ := by
    intro u₂ hu₂
    refine ⟨?_, hRegimeM 0 u₂ (by norm_num) hu₂⟩
    rw [ha_of_nonneg 0 u₂ le_rfl hu₂]
    have hw0 : w_pos 0 = 0 := by simp [w_pos]
    rw [hw0, hρ_zero u₂ hu₂]

  have hArch_at_neg1 : ∀ u₂ : ℝ, |u₂| ≤ 1 →
      a_arch (-1) u₂ = -r_arch u₂ ∧ b_arch (-1) u₂ = 0 := by
    intro u₂ hu₂
    obtain ⟨ha, hwb, _⟩ := hRegimeL (-1) u₂ le_rfl (by norm_num) hu₂
    refine ⟨ha, ?_⟩
    dsimp only [b_arch]
    rw [hwb, show (3 / 2 : ℝ) * (1 + -1) = 0 by ring, hρ_zero u₂ hu₂]

  have hArch_at_pos1 : ∀ u₂ : ℝ, |u₂| ≤ 1 →
      a_arch 1 u₂ = r_arch u₂ ∧ b_arch 1 u₂ = 0 := by
    intro u₂ hu₂
    obtain ⟨ha, hwb, _⟩ := hRegimeR 1 u₂ (by norm_num) le_rfl hu₂
    refine ⟨ha, ?_⟩
    dsimp only [b_arch]
    rw [hwb, show (3 / 2 : ℝ) * (1 - 1) = 0 by ring, hρ_zero u₂ hu₂]

  have hArch_zero_iff : ∀ u₁ u₂ : ℝ, |u₁| ≤ 1 → |u₂| ≤ 1 →
      (a_arch u₁ u₂ = 0 ↔ u₁ = 0) := by
    intro u₁ u₂ hu₁ hu₂
    constructor
    · intro ha0
      have hr_pos : 0 < r_arch u₂ := by linarith [(hr_arch_bounds u₂ hu₂).2.2.1]
      rcases abs_le.mp hu₁ with ⟨hu₁_lo, hu₁_hi⟩
      by_cases hL : u₁ < -1 / 3
      · have := (hRegimeL u₁ u₂ hu₁_lo hL hu₂).1; linarith
      · by_cases hR : 1 / 3 < u₁
        · have := (hRegimeR u₁ u₂ hR hu₁_hi hu₂).1; linarith
        · have hM : |u₁| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
          rcases lt_trichotomy u₁ 0 with hlt | rfl | hgt
          · exfalso
            have := ha_mid_strictMono u₂ hu₂ u₁ 0 hM (by norm_num) hlt
            rw [(hArch_at_0 u₂ hu₂).1] at this; linarith
          · rfl
          · exfalso
            have := ha_mid_strictMono u₂ hu₂ 0 u₁ (by norm_num) hM hgt
            rw [(hArch_at_0 u₂ hu₂).1] at this; linarith
    · rintro rfl
      exact (hArch_at_0 u₂ hu₂).1

  have hArch_inj2D : ∀ u₁ u₂ v₁ v₂ : ℝ,
      |u₁| ≤ 1 → |u₂| ≤ 1 → |v₁| ≤ 1 → |v₂| ≤ 1 →
      a_arch u₁ u₂ = a_arch v₁ v₂ → b_arch u₁ u₂ = b_arch v₁ v₂ →
      u₁ = v₁ ∧ u₂ = v₂ := by
    intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ ha_eq hb_eq
    have hmax_eq : r_arch u₂ = r_arch v₂ := by
      rw [← hArch_max u₁ u₂ hu₁ hu₂, ← hArch_max v₁ v₂ hv₁ hv₂, ha_eq, hb_eq]
    have hu₂_eq : u₂ = v₂ := by
      dsimp only [r_arch] at hmax_eq
      have hmul : ε * u₂ = ε * v₂ := by linarith
      exact mul_left_cancel₀ (ne_of_gt hε_pos) hmul
    subst hu₂_eq
    refine ⟨?_, rfl⟩
    have hr_pos : 0 < r_arch u₂ := by linarith [(hr_arch_bounds u₂ hu₂).2.2.1]
    rcases abs_le.mp hu₁ with ⟨hu₁_lo, hu₁_hi⟩
    rcases abs_le.mp hv₁ with ⟨hv₁_lo, hv₁_hi⟩
    by_cases huL : u₁ < -1 / 3
    · obtain ⟨hua, huwb, hub_lt⟩ := hRegimeL u₁ u₂ hu₁_lo huL hu₂
      have hvL : v₁ < -1 / 3 := by
        by_contra hnotL
        by_cases hvR : 1 / 3 < v₁
        · have hva := (hRegimeR v₁ u₂ hvR hv₁_hi hu₂).1; linarith
        · have hvb := hRegimeM v₁ u₂ (abs_le.mpr ⟨by linarith, by linarith⟩) hu₂; linarith
      obtain ⟨_, hvwb, _⟩ := hRegimeL v₁ u₂ hv₁_lo hvL hu₂
      have hw_eq : w_b u₁ = w_b v₁ := (hρ_strictMono u₂).injective hb_eq
      rw [huwb, hvwb] at hw_eq
      linarith
    · by_cases huR : 1 / 3 < u₁
      · obtain ⟨hua, huwb, hub_lt⟩ := hRegimeR u₁ u₂ huR hu₁_hi hu₂
        have hvR : 1 / 3 < v₁ := by
          by_contra hnotR
          by_cases hvL : v₁ < -1 / 3
          · have hva := (hRegimeL v₁ u₂ hv₁_lo hvL hu₂).1; linarith
          · have hvb := hRegimeM v₁ u₂ (abs_le.mpr ⟨by linarith, by linarith⟩) hu₂; linarith
        obtain ⟨_, hvwb, _⟩ := hRegimeR v₁ u₂ hvR hv₁_hi hu₂
        have hw_eq : w_b u₁ = w_b v₁ := (hρ_strictMono u₂).injective hb_eq
        rw [huwb, hvwb] at hw_eq
        linarith
      · have huM : |u₁| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hub_eq := hRegimeM u₁ u₂ huM hu₂
        have hvM : |v₁| ≤ 1 / 3 := by
          by_contra hnotM
          by_cases hvL : v₁ < -1 / 3
          · have := (hRegimeL v₁ u₂ hv₁_lo hvL hu₂).2.2; linarith
          · have hvR : 1 / 3 < v₁ := by
              by_contra hnotR
              exact hnotM (abs_le.mpr ⟨by linarith, by linarith⟩)
            have := (hRegimeR v₁ u₂ hvR hv₁_hi hu₂).2.2; linarith
        rcases lt_trichotomy u₁ v₁ with hlt | heq | hgt
        · exfalso; linarith [ha_mid_strictMono u₂ hu₂ u₁ v₁ huM hvM hlt]
        · exact heq
        · exfalso; linarith [ha_mid_strictMono u₂ hu₂ v₁ u₁ hvM huM hgt]

  
  let a_fn : R3 → ℝ := fun u => a_arch (u 1) (u 2)
  let b_fn : R3 → ℝ := fun u => b_arch (u 1) (u 2)
  let coord1 : R3 → ℝ := fun u =>
    if side.val = 0 then R_m + a_fn u
    else if side.val = 1 then s_k + b_fn u
    else if side.val = 2 then -R_m - a_fn u
    else s_k + b_fn u
  let coord2 : R3 → ℝ := fun u =>
    if side.val = 0 then s_k + b_fn u
    else if side.val = 1 then R_m + a_fn u
    else if side.val = 2 then s_k + b_fn u
    else -R_m - a_fn u
  let archEmbed : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) (coord1 u) (coord2 u)

  have hEmbed_shell_norm : ∀ u : R3, |u 1| ≤ 1 → |u 2| ≤ 1 →
      max (|(archEmbed u) 1 - p.1|) (|(archEmbed u) 2 - p.2|) = r_arch (u 2) := by
    intro u hu1 hu2
    have hmax := hArch_max (u 1) (u 2) hu1 hu2
    rcases hSideCases side with hs | hs | hs | hs
    · have hp : p = (R_m, s_k) := by simp [p, neckCenter, hs]
      change max (|coord1 u - p.1|) (|coord2 u - p.2|) = r_arch (u 2)
      simp only [coord1, coord2, hp, hs, ↓reduceIte, add_sub_cancel_left]
      exact hmax
    · have hp : p = (s_k, R_m) := by simp [p, neckCenter, hs]
      change max (|coord1 u - p.1|) (|coord2 u - p.2|) = r_arch (u 2)
      simp only [coord1, coord2, hp, hs, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte,
        add_sub_cancel_left]
      rw [max_comm]; exact hmax
    · have hp : p = (-R_m, s_k) := by simp [p, neckCenter, hs]
      change max (|coord1 u - p.1|) (|coord2 u - p.2|) = r_arch (u 2)
      simp only [coord1, coord2, hp, hs, show ¬ (2 : ℕ) = 0 by decide,
        show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte, add_sub_cancel_left]
      rw [show -R_m - a_fn u - -R_m = -a_fn u by ring, abs_neg]
      exact hmax
    · have hp : p = (s_k, -R_m) := by simp [p, neckCenter, hs]
      change max (|coord1 u - p.1|) (|coord2 u - p.2|) = r_arch (u 2)
      simp only [coord1, coord2, hp, hs, show ¬ (3 : ℕ) = 0 by decide,
        show ¬ (3 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte,
        add_sub_cancel_left]
      rw [show -R_m - a_fn u - -R_m = -a_fn u by ring, abs_neg, max_comm]
      exact hmax

  have hMaps_Pext_Cn : Set.MapsTo archEmbed P_ext C_n := by
    intro u ⟨hu0, hu1, hu2⟩
    obtain ⟨hr_lo, hr_hi, _, _⟩ := hr_arch_bounds (u 2) hu2
    refine ⟨?_, ?_, ?_⟩
    · change |u 0| ≤ c₁ + δ_x
      dsimp [c_ext] at hcext_lt
      linarith
    · rw [hEmbed_shell_norm u hu1 hu2]; exact hr_lo
    · rw [hEmbed_shell_norm u hu1 hu2]; exact hr_hi

  have hMaps_dom_shell : Set.MapsTo archEmbed (pbPrismDom c₁) (sqTubeShellDom c₁ p R_in R_out) := by
    intro u ⟨hu0, hu1, hu2⟩
    obtain ⟨hr_lo, hr_hi, _, _⟩ := hr_arch_bounds (u 2) hu2
    refine ⟨hu0, ?_, ?_⟩
    · rw [hEmbed_shell_norm u hu1 hu2]; exact hr_lo
    · rw [hEmbed_shell_norm u hu1 hu2]; exact hr_hi

  have hInj_embed : Set.InjOn archEmbed P_ext := by
    intro u ⟨_, hu1, hu2⟩ v ⟨_, hv1, hv2⟩ hEq
    have h0 : u 0 = v 0 := by
      simpa [archEmbed, BraidClosure.mkR3] using
        @congrArg R3 ℝ (archEmbed u) (archEmbed v) (fun w => w 0) hEq
    have h1 : coord1 u = coord1 v := by
      simpa [archEmbed, BraidClosure.mkR3] using
        @congrArg R3 ℝ (archEmbed u) (archEmbed v) (fun w => w 1) hEq
    have h2 : coord2 u = coord2 v := by
      simpa [archEmbed, BraidClosure.mkR3] using
        @congrArg R3 ℝ (archEmbed u) (archEmbed v) (fun w => w 2) hEq
    have hab : a_fn u = a_fn v ∧ b_fn u = b_fn v := by
      rcases hSideCases side with hs | hs | hs | hs <;>
        simp only [coord1, coord2, hs,
          show ¬ (1 : ℕ) = 0 by decide,
          show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide,
          show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
          show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte] at h1 h2 <;>
        exact ⟨by linarith, by linarith⟩
    obtain ⟨hu1v1, hu2v2⟩ := hArch_inj2D (u 1) (u 2) (v 1) (v 2) hu1 hu2 hv1 hv2 hab.1 hab.2
    ext j; fin_cases j
    · exact h0
    · exact hu1v1
    · exact hu2v2

  have hPA_embed : IsPiecewiseAffineMapOn P_ext archEmbed := by
    have hGPA_ρ : ∀ {g : R3 → ℝ}, IsGlobalPA g → IsGlobalPA (fun u => ρ_arch (g u) (u 2)) :=
      fun hg => hGPA_max (hGPA_smul R_in _ hg)
        (hGPA_sub (hGPA_smul R_out _ hg)
          (hGPA_smul ε _ (hGPA_sub (hGPA_const 1) (hGPA_coord 2))))
    have hGPA_wpos : IsGlobalPA (fun u => w_pos (u 1)) :=
      hGPA_min (hGPA_const 1) (hGPA_max (hGPA_const 0) (hGPA_smul 3 _ (hGPA_coord 1)))
    have hGPA_wneg : IsGlobalPA (fun u => w_neg (u 1)) :=
      hGPA_min (hGPA_const 1) (hGPA_max (hGPA_const 0) (hGPA_smul (-3) _ (hGPA_coord 1)))
    have hGPA_wb : IsGlobalPA (fun u => w_b (u 1)) :=
      hGPA_min (hGPA_const 1)
        (hGPA_max (hGPA_const 0)
          (hGPA_smul (3 / 2) _ (hGPA_sub (hGPA_const 1) (hGPA_abs (hGPA_coord 1)))))
    have hGPA_afn : IsGlobalPA a_fn := hGPA_sub (hGPA_ρ hGPA_wpos) (hGPA_ρ hGPA_wneg)
    have hGPA_bfn : IsGlobalPA b_fn := hGPA_ρ hGPA_wb
    have hGPA_c1 : IsGlobalPA coord1 := by
      rcases hSideCases side with hs | hs | hs | hs
      · have hEq : coord1 = (fun u => R_m + a_fn u) := by ext u; simp [coord1, hs]
        rw [hEq]; exact hGPA_add (hGPA_const R_m) hGPA_afn
      · have hEq : coord1 = (fun u => s_k + b_fn u) := by
          ext u; simp [coord1, hs, show ¬ (1 : ℕ) = 0 by decide]
        rw [hEq]; exact hGPA_add (hGPA_const s_k) hGPA_bfn
      · have hEq : coord1 = (fun u => -R_m - a_fn u) := by
          ext u; simp [coord1, hs, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide]
        rw [hEq]; exact hGPA_sub (hGPA_const (-R_m)) hGPA_afn
      · have hEq : coord1 = (fun u => s_k + b_fn u) := by
          ext u; simp [coord1, hs, show ¬ (3 : ℕ) = 0 by decide,
            show ¬ (3 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 2 by decide]
        rw [hEq]; exact hGPA_add (hGPA_const s_k) hGPA_bfn
    have hGPA_c2 : IsGlobalPA coord2 := by
      rcases hSideCases side with hs | hs | hs | hs
      · have hEq : coord2 = (fun u => s_k + b_fn u) := by ext u; simp [coord2, hs]
        rw [hEq]; exact hGPA_add (hGPA_const s_k) hGPA_bfn
      · have hEq : coord2 = (fun u => R_m + a_fn u) := by
          ext u; simp [coord2, hs, show ¬ (1 : ℕ) = 0 by decide]
        rw [hEq]; exact hGPA_add (hGPA_const R_m) hGPA_afn
      · have hEq : coord2 = (fun u => s_k + b_fn u) := by
          ext u; simp [coord2, hs, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide]
        rw [hEq]; exact hGPA_add (hGPA_const s_k) hGPA_bfn
      · have hEq : coord2 = (fun u => -R_m - a_fn u) := by
          ext u; simp [coord2, hs, show ¬ (3 : ℕ) = 0 by decide,
            show ¬ (3 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 2 by decide]
        rw [hEq]; exact hGPA_sub (hGPA_const (-R_m)) hGPA_afn
    exact _hGPA_vec P_ext [H_ext] (fun u => u 0) coord1 coord2 hPart_Pext (hGPA_coord 0) hGPA_c1 hGPA_c2

  
  let Ψ : R3 → R3 := fun u => β (archEmbed u)
  have hPA_Ψ : IsPiecewiseAffineMapOn P_ext Ψ :=
    _hTK.1 P_ext C_n archEmbed β hPA_embed hMaps_Pext_Cn hPL_β.1
  have hInj_Ψ : Set.InjOn Ψ P_ext := by
    intro u hu v hv hEq
    have hEmb_eq : archEmbed u = archEmbed v := by
      calc archEmbed u = β_inv (Ψ u) := (hPL_β.2.2.2.2.1 _ (hMaps_Pext_Cn hu)).symm
        _ = β_inv (Ψ v) := by rw [hEq]
        _ = archEmbed v := hPL_β.2.2.2.2.1 _ (hMaps_Pext_Cn hv)
    exact hInj_embed hu hv hEmb_eq
  obtain ⟨Ψ_inv, hPA_Ψinv, hLeft_Ψ, hRight_Ψ⟩ :=
    _hCollarInv P_ext Ψ hComp_Pext hPA_Ψ hInj_Ψ
  have hPL_Ψ : IsPLHomeoOn P_ext (Ψ '' P_ext) Ψ Ψ_inv :=
    ⟨hPA_Ψ, hPA_Ψinv, Set.mapsTo_image _ _,
      by rintro y ⟨u, hu, rfl⟩; rwa [hLeft_Ψ u hu], hLeft_Ψ, hRight_Ψ⟩
  have hOpen_ΨU78 : IsOpen (Ψ '' U_78) :=
    _hTK.2.2.1 P_ext U_78 Ψ hComp_Pext hPA_Ψ hInj_Ψ hOpen_U78 hU78_sub_int
  have hBox_Ψ : Ψ '' pbPrismDom c₁ ⊆
      h_tilde '' {v : R3 | |v 0| ≤ c₁ ∧ |v 1 - p.1| < 9 / 1024 ∧ |v 2 - p.2| < 9 / 1024} := by
    rintro z ⟨u, hu, rfl⟩
    exact hBox_β (Set.mem_image_of_mem β (hMaps_dom_shell hu))

  
  let K_cc : Set R3 := P_ext ∩ {u : R3 | |u 0| ≤ c_c}
  have hComp_Kcc : IsCompact K_cc :=
    hComp_Pext.inter_right (isClosed_le (hCont_coord 0).abs continuous_const)
  have hNe_Kcc : K_cc.Nonempty := by
    refine ⟨0, ⟨?_, ?_, ?_⟩, ?_⟩
    · change |(0 : ℝ)| ≤ c_ext; rw [abs_zero]; exact le_of_lt hcext_pos
    · change |(0 : ℝ)| ≤ 1; norm_num
    · change |(0 : ℝ)| ≤ 1; norm_num
    · change |(0 : ℝ)| ≤ c_c; rw [abs_zero]; exact le_of_lt hcc_pos
  have hKcc_sub_dom : K_cc ⊆ pbPrismDom c₁ := by
    rintro u ⟨⟨_, hu1, hu2⟩, hu0_cc⟩
    exact ⟨le_trans hu0_cc (le_of_lt hcc_lt_c₁), hu1, hu2⟩
  have hMaps_Kcc_univ : Set.MapsTo Ψ K_cc (h_tilde '' Set.univ) := by
    intro u hu
    rcases hBox_Ψ (Set.mem_image_of_mem Ψ (hKcc_sub_dom hu)) with ⟨v, _, hv_eq⟩
    exact ⟨v, Set.mem_univ v, hv_eq⟩
  let g_cc : R3 → ℝ := fun u => |h_tilde_inv (Ψ u) 0|
  have hCont_gcc : ContinuousOn g_cc K_cc :=
    (hCont_coord 0).abs.comp_continuousOn
      (hCont_inv.comp (hPA_Ψ.1.mono Set.inter_subset_left) hMaps_Kcc_univ)
  obtain ⟨u_max, hu_max_mem, hMax_gcc⟩ := hComp_Kcc.exists_isMaxOn hNe_Kcc hCont_gcc
  have hMax_gcc' : ∀ u ∈ K_cc, g_cc u ≤ g_cc u_max := isMaxOn_iff.mp hMax_gcc
  have hgu_max_lt : g_cc u_max < c_d :=
    hCore_β (archEmbed u_max) (hMaps_Pext_Cn hu_max_mem.1) hu_max_mem.2
  let c_flat : ℝ := max c_c (g_cc u_max)
  have hcflat_ge : c_c ≤ c_flat := le_max_left _ _
  have hcflat_lt : c_flat < c_d := max_lt hcc_lt hgu_max_lt
  have hCore_Ψ : ∀ u ∈ P_ext, |u 0| ≤ c_c → |h_tilde_inv (Ψ u) 0| ≤ c_flat :=
    fun u hu hu0 => le_trans (hMax_gcc' u ⟨hu, hu0⟩) (le_max_right _ _)

  
  have hSub_dom_Pext : pbPrismDom c₁ ⊆ P_ext :=
    fun _ ⟨hu0, hu1, hu2⟩ => ⟨by dsimp [c_ext]; linarith, hu1, hu2⟩
  have hCol_Ψ : ∀ u ∈ P_ext, c_c ≤ |u 0| →
      Ψ u = h_tilde (archEmbed u) ∧ h_tilde_inv (Ψ u) = archEmbed u := by
    intro u hu hcc
    have h1 : Ψ u = h_tilde (archEmbed u) := hCol_β (archEmbed u) (hMaps_Pext_Cn hu) hcc
    exact ⟨h1, by rw [h1, hLeft_ht]⟩
  have hGt_Ψ : ∀ u ∈ P_ext, c₁ < |u 0| → c₁ < |h_tilde_inv (Ψ u) 0| := by
    intro u hu hc₁_lt
    rw [(hCol_Ψ u hu (le_of_lt (lt_trans hcc_lt_c₁ hc₁_lt))).2]
    exact hc₁_lt
  have hColCenter_Ψ : ∀ u ∈ pbPrismDom c₁, c_c ≤ |u 0| →
      (h_tilde_inv (Ψ u)) 0 = u 0 ∧
      (max (|h_tilde_inv (Ψ u) 1|) (|h_tilde_inv (Ψ u) 2|) = R_m ↔ u 1 = 0) := by
    intro u hu hcc
    have ⟨_, hu1, hu2⟩ := hu
    rw [(hCol_Ψ u (hSub_dom_Pext hu) hcc).2]
    refine ⟨rfl, ?_⟩
    obtain ⟨ha_abs, _, hb_le⟩ := hab_bounds (u 1) (u 2) hu2
    have hr_lt : r_arch (u 2) < 5 / 512 := (hr_arch_bounds (u 2) hu2).2.2.2
    have ha_lo : -(5 / 512 : ℝ) < a_fn u ∧ a_fn u < 5 / 512 :=
      abs_lt.mp (lt_of_le_of_lt ha_abs hr_lt)
    have hb_lt : b_fn u < 5 / 512 := lt_of_le_of_lt hb_le hr_lt
    have hb_nn : 0 ≤ b_fn u := (hab_bounds (u 1) (u 2) hu2).2.1
    have hRma_pos : 0 < R_m + a_fn u := by linarith [ha_lo.1]
    have hskb_lt : |s_k + b_fn u| < R_m + a_fn u := by
      have hskb_abs : |s_k + b_fn u| < R_m - 27 / 512 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith [ha_lo.1]
    have hMax_eq : max (|(archEmbed u) 1|) (|(archEmbed u) 2|) = R_m + a_fn u := by
      change max (|coord1 u|) (|coord2 u|) = R_m + a_fn u
      rcases hSideCases side with hs | hs | hs | hs
      · simp only [coord1, coord2, hs, ↓reduceIte]
        rw [abs_of_pos hRma_pos]
        exact max_eq_left (le_of_lt hskb_lt)
      · simp only [coord1, coord2, hs, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
        rw [abs_of_pos hRma_pos]
        exact max_eq_right (le_of_lt hskb_lt)
      · simp only [coord1, coord2, hs, show ¬ (2 : ℕ) = 0 by decide,
          show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
        rw [show -R_m - a_fn u = -(R_m + a_fn u) by ring, abs_neg, abs_of_pos hRma_pos]
        exact max_eq_left (le_of_lt hskb_lt)
      · simp only [coord1, coord2, hs, show ¬ (3 : ℕ) = 0 by decide,
          show ¬ (3 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte]
        rw [show -R_m - a_fn u = -(R_m + a_fn u) by ring, abs_neg, abs_of_pos hRma_pos]
        exact max_eq_right (le_of_lt hskb_lt)
    rw [hMax_eq]
    constructor
    · intro hEq
      exact (hArch_zero_iff (u 1) (u 2) hu1 hu2).mp (by dsimp [a_fn] at hEq; linarith)
    · intro hu1_0
      have ha0 : a_fn u = 0 := (hArch_zero_iff (u 1) (u 2) hu1 hu2).mpr hu1_0
      linarith

  
  have hSqPerim_eval : ∀ {r s : ℝ}, 0 < r → 0 ≤ s → s < 8 * r →
      sqPerimParam r s =
        if s < 2 * r then (r, -r + s)
        else if s < 4 * r then (3 * r - s, r)
        else if s < 6 * r then (-r, 5 * r - s)
        else (-7 * r + s, -r) := by
    intro r s hr hs0 hs8
    have hr_not_le : ¬ r ≤ 0 := not_le.mpr hr
    have h8r_pos : 0 < 8 * r := by linarith
    have hfl : Int.floor (s / (8 * r)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg hs0 (le_of_lt h8r_pos),
        by simpa using (div_lt_one h8r_pos).mpr hs8⟩
    unfold sqPerimParam
    rw [if_neg hr_not_le]
    dsimp only
    rw [hfl]
    simp

  have hCentParam_Ψ : ∀ u₀ ∈ Set.Icc (-c₁) c₁, ∀ u₂ ∈ Set.Icc (-1 : ℝ) 1, c_c ≤ |u₀| →
      Ψ (BraidClosure.mkR3 u₀ 0 u₂) =
        h_tilde (sqTubePerimPt u₀ (0, 0) R_m (neckCutPerimVal R_m side s_k (1 / 128 + ε * u₂))) := by
    intro u₀ hu₀ u₂ hu₂ hcc
    let u : R3 := BraidClosure.mkR3 u₀ 0 u₂
    have hu2_abs : |u₂| ≤ 1 := abs_le.mpr hu₂
    have hu_dom : u ∈ pbPrismDom c₁ :=
      ⟨abs_le.mpr hu₀, by change |(0 : ℝ)| ≤ 1; norm_num, hu2_abs⟩
    rw [(hCol_Ψ u (hSub_dom_Pext hu_dom) hcc).1]
    congr 1
    obtain ⟨ha0, hb0⟩ := hArch_at_0 u₂ hu2_abs
    have hafn : a_fn u = 0 := ha0
    have hbfn : b_fn u = r_arch u₂ := hb0
    obtain ⟨_, _, hrt_lo, hrt_hi⟩ := hr_arch_bounds u₂ hu2_abs
    let s_val : ℝ := neckCutPerimVal R_m side s_k (r_arch u₂)
    change archEmbed u = sqTubePerimPt u₀ (0, 0) R_m s_val
    rcases hSideCases side with hs | hs | hs | hs
    · have hs_eq : s_val = R_m + (s_k + r_arch u₂) := by
        dsimp only [s_val]; unfold neckCutPerimVal; simp only [hs, ↓reduceIte]; all_goals ring
      have hp_eval : sqPerimParam R_m s_val = (R_m, s_k + r_arch u₂) := by
        rw [hSqPerim_eval hRm_pos (by linarith) (by linarith), if_pos (by linarith), hs_eq]
        ext <;> dsimp <;> ring
      ext j; fin_cases j
      · rfl
      · change coord1 u = 0 + (sqPerimParam R_m s_val).1
        simp [coord1, hs, hafn, hp_eval]
      · change coord2 u = 0 + (sqPerimParam R_m s_val).2
        simp [coord2, hs, hbfn, hp_eval]
    · have hs_eq : s_val = 3 * R_m - (s_k + r_arch u₂) := by
        dsimp only [s_val]; unfold neckCutPerimVal
        simp only [hs, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]; all_goals ring
      have hp_eval : sqPerimParam R_m s_val = (s_k + r_arch u₂, R_m) := by
        rw [hSqPerim_eval hRm_pos (by linarith) (by linarith),
          if_neg (by linarith), if_pos (by linarith), hs_eq]
        ext <;> dsimp <;> ring
      ext j; fin_cases j
      · rfl
      · change coord1 u = 0 + (sqPerimParam R_m s_val).1
        simp [coord1, hs, show ¬ (1 : ℕ) = 0 by decide, hbfn, hp_eval]
      · change coord2 u = 0 + (sqPerimParam R_m s_val).2
        simp [coord2, hs, show ¬ (1 : ℕ) = 0 by decide, hafn, hp_eval]
    · have hs_eq : s_val = 5 * R_m - (s_k + r_arch u₂) := by
        dsimp only [s_val]; unfold neckCutPerimVal
        simp only [hs, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
        all_goals ring
      have hp_eval : sqPerimParam R_m s_val = (-R_m, s_k + r_arch u₂) := by
        rw [hSqPerim_eval hRm_pos (by linarith) (by linarith),
          if_neg (by linarith), if_neg (by linarith), if_pos (by linarith), hs_eq]
        ext <;> dsimp <;> ring
      ext j; fin_cases j
      · rfl
      · change coord1 u = 0 + (sqPerimParam R_m s_val).1
        simp [coord1, hs, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide,
          hafn, hp_eval]
      · change coord2 u = 0 + (sqPerimParam R_m s_val).2
        simp [coord2, hs, show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide,
          hbfn, hp_eval]
    · have hs_eq : s_val = 7 * R_m + (s_k + r_arch u₂) := by
        dsimp only [s_val]; unfold neckCutPerimVal
        simp only [hs, show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
          show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte]
        all_goals ring
      have hp_eval : sqPerimParam R_m s_val = (s_k + r_arch u₂, -R_m) := by
        rw [hSqPerim_eval hRm_pos (by linarith) (by linarith),
          if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), hs_eq]
        ext <;> dsimp <;> ring
      ext j; fin_cases j
      · rfl
      · change coord1 u = 0 + (sqPerimParam R_m s_val).1
        simp [coord1, hs, show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
          show ¬ (3 : ℕ) = 2 by decide, hbfn, hp_eval]
      · change coord2 u = 0 + (sqPerimParam R_m s_val).2
        simp [coord2, hs, show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
          show ¬ (3 : ℕ) = 2 by decide, hafn, hp_eval]

  
  have hFeet_Ψ : ∀ u₀ ∈ Set.Icc (-c₁) c₁, ∀ u₂ ∈ Set.Icc (-1 : ℝ) 1,
      max (|h_tilde_inv (Ψ (BraidClosure.mkR3 u₀ (-1) u₂)) 1|)
          (|h_tilde_inv (Ψ (BraidClosure.mkR3 u₀ (-1) u₂)) 2|) < R_m - 3 / 512 ∧
      R_m + 3 / 512 <
        max (|h_tilde_inv (Ψ (BraidClosure.mkR3 u₀ 1 u₂)) 1|)
            (|h_tilde_inv (Ψ (BraidClosure.mkR3 u₀ 1 u₂)) 2|) := by
    intro u₀ hu₀ u₂ hu₂
    have hu₀_abs : |u₀| ≤ c₁ := abs_le.mpr hu₀
    have hu₂_abs : |u₂| ≤ 1 := abs_le.mpr hu₂
    have hr_ge : 1 / 128 - ε ≤ r_arch u₂ := (hr_arch_bounds u₂ hu₂_abs).1
    let u_in : R3 := BraidClosure.mkR3 u₀ (-1) u₂
    let u_out : R3 := BraidClosure.mkR3 u₀ 1 u₂
    have hu_in_dom : u_in ∈ pbPrismDom c₁ :=
      ⟨hu₀_abs, by change |(-1 : ℝ)| ≤ 1; norm_num, hu₂_abs⟩
    have hu_out_dom : u_out ∈ pbPrismDom c₁ :=
      ⟨hu₀_abs, by change |(1 : ℝ)| ≤ 1; norm_num, hu₂_abs⟩
    obtain ⟨ha_in, hb_in⟩ := hArch_at_neg1 u₂ hu₂_abs
    obtain ⟨ha_out, hb_out⟩ := hArch_at_pos1 u₂ hu₂_abs
    have hafn_in : a_fn u_in = -r_arch u₂ := ha_in
    have hbfn_in : b_fn u_in = 0 := hb_in
    have hafn_out : a_fn u_out = r_arch u₂ := ha_out
    have hbfn_out : b_fn u_out = 0 := hb_out
    refine ⟨?_, ?_⟩
    · refine hFootIn_β (archEmbed u_in) (hMaps_Pext_Cn (hSub_dom_Pext hu_in_dom)) hu₀_abs ?_
      rcases hSideCases side with hs | hs | hs | hs <;> rw [hs] <;> dsimp only
      · change coord2 u_in = s_k ∧ coord1 u_in ≤ R_m - 1 / 128 + ε
        simp only [coord1, coord2, hs, ↓reduceIte, hafn_in, hbfn_in]
        exact ⟨by ring, by linarith⟩
      · change coord1 u_in = s_k ∧ coord2 u_in ≤ R_m - 1 / 128 + ε
        simp only [coord1, coord2, hs, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte, hafn_in, hbfn_in]
        exact ⟨by ring, by linarith⟩
      · change coord2 u_in = s_k ∧ -R_m + 1 / 128 - ε ≤ coord1 u_in
        simp only [coord1, coord2, hs, show ¬ (2 : ℕ) = 0 by decide,
          show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte, hafn_in, hbfn_in]
        exact ⟨by ring, by linarith⟩
      · change coord1 u_in = s_k ∧ -R_m + 1 / 128 - ε ≤ coord2 u_in
        simp only [coord1, coord2, hs, show ¬ (3 : ℕ) = 0 by decide,
          show ¬ (3 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte, hafn_in, hbfn_in]
        exact ⟨by ring, by linarith⟩
    · refine hFootOut_β (archEmbed u_out) (hMaps_Pext_Cn (hSub_dom_Pext hu_out_dom)) hu₀_abs ?_
      rcases hSideCases side with hs | hs | hs | hs <;> rw [hs] <;> dsimp only
      · change coord2 u_out = s_k ∧ R_m + 1 / 128 - ε ≤ coord1 u_out
        simp only [coord1, coord2, hs, ↓reduceIte, hafn_out, hbfn_out]
        exact ⟨by ring, by linarith⟩
      · change coord1 u_out = s_k ∧ R_m + 1 / 128 - ε ≤ coord2 u_out
        simp only [coord1, coord2, hs, show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte, hafn_out, hbfn_out]
        exact ⟨by ring, by linarith⟩
      · change coord2 u_out = s_k ∧ coord1 u_out ≤ -R_m - 1 / 128 + ε
        simp only [coord1, coord2, hs, show ¬ (2 : ℕ) = 0 by decide,
          show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte, hafn_out, hbfn_out]
        exact ⟨by ring, by linarith⟩
      · change coord1 u_out = s_k ∧ coord2 u_out ≤ -R_m - 1 / 128 + ε
        simp only [coord1, coord2, hs, show ¬ (3 : ℕ) = 0 by decide,
          show ¬ (3 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte, hafn_out, hbfn_out]
        exact ⟨by ring, by linarith⟩

  exact ⟨Ψ, Ψ_inv, c_flat,
    hcflat_ge, hcflat_lt, hPL_Ψ, hOpen_ΨU78, hBox_Ψ,
    hGt_Ψ, hCore_Ψ, hColCenter_Ψ, hCentParam_Ψ, hFeet_Ψ⟩


theorem simple_poly_chord_split_2d (_hRel2D : RelPolyHomeo2DSpec)
    (_hWind : WindingEngineSpec) :
    (∀ (q₀ q₁ q₂ : ℝ × ℝ),
      IsSimplePoly2D [q₀, q₁, q₂] →
      ¬ Collinear ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ)) ∧
      polyEdgeSet2D [q₀, q₁, q₂] ∪ {x : ℝ × ℝ | wRay [q₀, q₁, q₂] x ≠ 0} =
        triHull2D (q₀, q₁, q₂)) ∧
    (∀ (Q : List (ℝ × ℝ)),
      IsSimplePoly2D Q →
      4 ≤ Q.length →
      Q.Nodup ∧
      ∃ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length),
        i + 2 ≤ j ∧
        ¬ (i = 0 ∧ j + 1 = Q.length) ∧
        let Q₁ := (Q.drop i).take (j - i + 1)
        let Q₂ := Q.drop j ++ Q.take (i + 1)
        Q₁.length = j - i + 1 ∧
        Q₂.length = Q.length - (j - i) + 1 ∧
        IsSimplePoly2D Q₁ ∧
        IsSimplePoly2D Q₂ ∧
        Q₁.Nodup ∧
        Q₂.Nodup ∧
        (∀ q : ℝ × ℝ, q ∈ Q₁ ∨ q ∈ Q₂ ↔ q ∈ Q) ∧
        (∀ q : ℝ × ℝ, q ∈ Q₁ ∧ q ∈ Q₂ ↔ q = Q[i]'hi ∨ q = Q[j]'hj) ∧
        (polyEdgeSet2D Q ∪ {x : ℝ × ℝ | wRay Q x ≠ 0}) =
          (polyEdgeSet2D Q₁ ∪ {x : ℝ × ℝ | wRay Q₁ x ≠ 0}) ∪
          (polyEdgeSet2D Q₂ ∪ {x : ℝ × ℝ | wRay Q₂ x ≠ 0}) ∧
        (polyEdgeSet2D Q₁ ∪ {x : ℝ × ℝ | wRay Q₁ x ≠ 0}) ∩
          (polyEdgeSet2D Q₂ ∪ {x : ℝ × ℝ | wRay Q₂ x ≠ 0}) =
            segment ℝ (Q[i]'hi) (Q[j]'hj) ∧
        (∀ s : ℝ,
          let L : ℝ × ℝ → R3 := fun q => BraidClosure.mkR3 q.1 q.2 s
          (L (Q[j]'hj), L (Q[i]'hi)) ∈ cycleDirEdges (Q₁.map L) ∧
          (L (Q[i]'hi), L (Q[j]'hj)) ∈ cycleDirEdges (Q₂.map L) ∧
          ((cycleDirEdges (Q₁.map L)).erase (L (Q[j]'hj), L (Q[i]'hi)) ++
           (cycleDirEdges (Q₂.map L)).erase (L (Q[i]'hi), L (Q[j]'hj))).Perm
            (cycleDirEdges (Q.map L)))) :=
by
  have hThreeInTwo : ∀ {a b c u v : ℝ × ℝ},
      a ≠ b → b ≠ c → a ≠ c →
      a ∈ ({u, v} : Set (ℝ × ℝ)) → b ∈ ({u, v} : Set (ℝ × ℝ)) → c ∈ ({u, v} : Set (ℝ × ℝ)) →
      False := by
    intro a b c u v hab hbc hac ha hb hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> tauto

  have hThreeInThree : ∀ {a b c x y z : ℝ × ℝ},
      a ≠ b → b ≠ c → a ≠ c →
      a ∈ ({x, y, z} : Set (ℝ × ℝ)) → b ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      c ∈ ({x, y, z} : Set (ℝ × ℝ)) →
      ({x, y, z} : Set (ℝ × ℝ)) ⊆ {a, b, c} := by
    intro a b c x y z hab hbc hac ha hb hc w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hw ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> tauto

  have hGetEq : ∀ (P : List (ℝ × ℝ)) {u v : ℕ} (hu : u < P.length) (hv : v < P.length),
      u = v → P[u]'hu = P[v]'hv := by
    rintro P u v hu hv rfl; rfl

  have hSegGetEq : ∀ (P : List (ℝ × ℝ)) {u₁ v₁ u₂ v₂ : ℕ}
      (hu₁ : u₁ < P.length) (hv₁ : v₁ < P.length)
      (hu₂ : u₂ < P.length) (hv₂ : v₂ < P.length),
      u₁ = u₂ → v₁ = v₂ →
      segment ℝ (P[u₁]'hu₁) (P[v₁]'hv₁) = segment ℝ (P[u₂]'hu₂) (P[v₂]'hv₂) := by
    rintro P u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ rfl rfl; rfl

  let βTri : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun t x => det2D (x - t.1) (t.2.2 - t.1) / det2D (t.2.1 - t.1) (t.2.2 - t.1)
  let γTri : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun t x => det2D (t.2.1 - t.1) (x - t.1) / det2D (t.2.1 - t.1) (t.2.2 - t.1)
  let αTri : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun t x => 1 - βTri t x - γTri t x

  have hVertTri : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 →
      (αTri t t.1 = 1 ∧ βTri t t.1 = 0 ∧ γTri t t.1 = 0) ∧
      (αTri t t.2.1 = 0 ∧ βTri t t.2.1 = 1 ∧ γTri t t.2.1 = 0) ∧
      (αTri t t.2.2 = 0 ∧ βTri t t.2.2 = 0 ∧ γTri t t.2.2 = 1) := by
    intro t hΔ
    have hself1 : det2D (t.2.1 - t.1) (t.2.1 - t.1) = 0 := by dsimp [det2D]; ring
    have hself2 : det2D (t.2.2 - t.1) (t.2.2 - t.1) = 0 := by dsimp [det2D]; ring
    have hzeroL : ∀ v, det2D (0 : ℝ × ℝ) v = 0 := fun v => by dsimp [det2D]; ring
    have hzeroR : ∀ v, det2D v (0 : ℝ × ℝ) = 0 := fun v => by dsimp [det2D]; ring
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · dsimp [αTri, βTri, γTri]; rw [sub_self, hzeroL, hzeroR, zero_div]; ring
    · dsimp [βTri]; rw [sub_self, hzeroL, zero_div]
    · dsimp [γTri]; rw [sub_self, hzeroR, zero_div]
    · dsimp [αTri, βTri, γTri]; rw [div_self hΔ, hself1, zero_div]; ring
    · dsimp [βTri]; exact div_self hΔ
    · dsimp [γTri]; rw [hself1, zero_div]
    · dsimp [αTri, βTri, γTri]; rw [hself2, zero_div, div_self hΔ]; ring
    · dsimp [βTri]; rw [hself2, zero_div]
    · dsimp [γTri]; exact div_self hΔ

  have hDistTri : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 →
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
    intro t hΔ
    obtain ⟨hv0, hv1, hv2⟩ := hVertTri t hΔ
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := hv0.1; rw [h, hv1.1] at this; norm_num at this
    · have := hv1.2.1; rw [h, hv2.2.1] at this; norm_num at this
    · have := hv0.1; rw [h, hv2.1] at this; norm_num at this

  have hAffTri : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 →
      ∀ (x y : ℝ × ℝ) (p q : ℝ), p + q = 1 →
        αTri t (p • x + q • y) = p * αTri t x + q * αTri t y ∧
        βTri t (p • x + q • y) = p * βTri t x + q * βTri t y ∧
        γTri t (p • x + q • y) = p * γTri t x + q * γTri t y := by
    intro t hΔ x y p q hpq
    have hp : p = 1 - q := by linarith
    subst hp
    refine ⟨?_, ?_, ?_⟩
    · simp [αTri, βTri, γTri, det2D]; field_simp [hΔ]; ring
    · simp [βTri, det2D]; field_simp [hΔ]; ring
    · simp [γTri, det2D]; field_simp [hΔ]; ring

  have hHullNonneg : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 →
      ∀ x ∈ triHull2D t, 0 ≤ αTri t x ∧ 0 ≤ βTri t x ∧ 0 ≤ γTri t x := by
    intro t hΔ
    obtain ⟨hv0, hv1, hv2⟩ := hVertTri t hΔ
    have hConv : Convex ℝ {z : ℝ × ℝ | 0 ≤ αTri t z ∧ 0 ≤ βTri t z ∧ 0 ≤ γTri t z} := by
      intro x hx y hy p q hp hq hpq
      obtain ⟨ha, hb, hc⟩ := hAffTri t hΔ x y p q hpq
      exact ⟨by rw [ha]; nlinarith [hx.1, hy.1],
             by rw [hb]; nlinarith [hx.2.1, hy.2.1],
             by rw [hc]; nlinarith [hx.2.2, hy.2.2]⟩
    refine convexHull_min (fun z hz => ?_) hConv
    rcases hz with rfl | rfl | rfl
    · exact ⟨by linarith [hv0.1], by linarith [hv0.2.1], by linarith [hv0.2.2]⟩
    · exact ⟨by linarith [hv1.1], by linarith [hv1.2.1], by linarith [hv1.2.2]⟩
    · exact ⟨by linarith [hv2.1], by linarith [hv2.2.1], by linarith [hv2.2.2]⟩

  have hSuppTri : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 →
      ∀ (S : Set (ℝ × ℝ)), S ⊆ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
      ∀ x ∈ convexHull ℝ S,
        (0 < αTri t x → t.1 ∈ S) ∧
        (0 < βTri t x → t.2.1 ∈ S) ∧
        (0 < γTri t x → t.2.2 ∈ S) := by
    intro t hΔ S hS x hx
    obtain ⟨hv0, hv1, hv2⟩ := hVertTri t hΔ
    refine ⟨fun hpos => ?_, fun hpos => ?_, fun hpos => ?_⟩
    · by_contra hn
      have hSub : S ⊆ {z : ℝ × ℝ | αTri t z ≤ 0} := by
        intro z hz
        rcases hS hz with rfl | rfl | rfl
        · exact (hn hz).elim
        · change αTri t t.2.1 ≤ 0; linarith [hv1.1]
        · change αTri t t.2.2 ≤ 0; linarith [hv2.1]
      have hConv : Convex ℝ {z : ℝ × ℝ | αTri t z ≤ 0} := by
        intro u hu v hv p q hp hq hpq
        change αTri t (p • u + q • v) ≤ 0
        rw [(hAffTri t hΔ u v p q hpq).1]
        have h1 : p * αTri t u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp hu
        have h2 : q * αTri t v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq hv
        linarith
      have hxle : αTri t x ≤ 0 := convexHull_min hSub hConv hx
      linarith
    · by_contra hn
      have hSub : S ⊆ {z : ℝ × ℝ | βTri t z ≤ 0} := by
        intro z hz
        rcases hS hz with rfl | rfl | rfl
        · change βTri t t.1 ≤ 0; linarith [hv0.2.1]
        · exact (hn hz).elim
        · change βTri t t.2.2 ≤ 0; linarith [hv2.2.1]
      have hConv : Convex ℝ {z : ℝ × ℝ | βTri t z ≤ 0} := by
        intro u hu v hv p q hp hq hpq
        change βTri t (p • u + q • v) ≤ 0
        rw [(hAffTri t hΔ u v p q hpq).2.1]
        have h1 : p * βTri t u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp hu
        have h2 : q * βTri t v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq hv
        linarith
      have hxle : βTri t x ≤ 0 := convexHull_min hSub hConv hx
      linarith
    · by_contra hn
      have hSub : S ⊆ {z : ℝ × ℝ | γTri t z ≤ 0} := by
        intro z hz
        rcases hS hz with rfl | rfl | rfl
        · change γTri t t.1 ≤ 0; linarith [hv0.2.2]
        · change γTri t t.2.1 ≤ 0; linarith [hv1.2.2]
        · exact (hn hz).elim
      have hConv : Convex ℝ {z : ℝ × ℝ | γTri t z ≤ 0} := by
        intro u hu v hv p q hp hq hpq
        change γTri t (p • u + q • v) ≤ 0
        rw [(hAffTri t hΔ u v p q hpq).2.2]
        have h1 : p * γTri t u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp hu
        have h2 : q * γTri t v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq hv
        linarith
      have hxle : γTri t x ≤ 0 := convexHull_min hSub hConv hx
      linarith

  have hPosCombMem : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 →
      ∀ (S : Set (ℝ × ℝ)), S ⊆ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
      ∀ (A B : ℝ × ℝ) (θ₁ θ₂ : ℝ),
        A ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
        B ∈ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
        0 < θ₁ → 0 ≤ θ₂ → θ₁ + θ₂ = 1 →
        θ₁ • A + θ₂ • B ∈ convexHull ℝ S →
        A ∈ S := by
    intro t hΔ S hS A B θ₁ θ₂ hA hB hθ₁ hθ₂ hsum hx
    obtain ⟨hv0, hv1, hv2⟩ := hVertTri t hΔ
    obtain ⟨ha, hb, hc⟩ := hAffTri t hΔ A B θ₁ θ₂ hsum
    obtain ⟨hS0, hS1, hS2⟩ := hSuppTri t hΔ S hS (θ₁ • A + θ₂ • B) hx
    have hBn : 0 ≤ αTri t B ∧ 0 ≤ βTri t B ∧ 0 ≤ γTri t B := by
      rcases hB with rfl | rfl | rfl
      · exact ⟨by linarith [hv0.1], by linarith [hv0.2.1], by linarith [hv0.2.2]⟩
      · exact ⟨by linarith [hv1.1], by linarith [hv1.2.1], by linarith [hv1.2.2]⟩
      · exact ⟨by linarith [hv2.1], by linarith [hv2.2.1], by linarith [hv2.2.2]⟩
    rcases hA with rfl | rfl | rfl
    · exact hS0 (by rw [ha, hv0.1]; nlinarith [hBn.1])
    · exact hS1 (by rw [hb, hv1.2.1]; nlinarith [hBn.2.1])
    · exact hS2 (by rw [hc, hv2.2.2]; nlinarith [hBn.2.2])

  have hClosedEdges : ∀ P : List (ℝ × ℝ), IsClosed (polyEdgeSet2D P) := by
    intro P
    unfold polyEdgeSet2D
    refine isClosed_iUnion_of_finite (fun i => ?_)
    rw [← convexHull_pair]
    exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ)
      ((Set.finite_singleton _).insert _)).isClosed

  have hJordanTop : ∀ P : List (ℝ × ℝ), IsSimplePoly2D P →
      IsOpen {x : ℝ × ℝ | x ∉ polyEdgeSet2D P ∧ wRay P x ≠ 0} ∧
      (polyEdgeSet2D P ∪ {x : ℝ × ℝ | wRay P x ≠ 0}) ⊆
        closure {x : ℝ × ℝ | x ∉ polyEdgeSet2D P ∧ wRay P x ≠ 0} ∧
      ∃ ε_P : ℤ, (ε_P = 1 ∨ ε_P = -1) ∧
        ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D P → (wRay P x = 0 ∨ wRay P x = ε_P) := by
    intro P hP
    let IP : Set (ℝ × ℝ) := {x : ℝ × ℝ | x ∉ polyEdgeSet2D P ∧ wRay P x ≠ 0}
    have hOpenIP : IsOpen IP := by
      rw [Metric.isOpen_iff]
      rintro x ⟨hxE, hxW⟩
      have hOpenCompl : IsOpen ((polyEdgeSet2D P)ᶜ) := (hClosedEdges P).isOpen_compl
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hOpenCompl x hxE
      refine ⟨r, hr_pos, fun y hy => ?_⟩
      have hyE : y ∉ polyEdgeSet2D P := hr_sub hy
      have hDisjBall : Disjoint (Metric.ball x r) (polyEdgeSet2D P) :=
        Set.disjoint_left.mpr (fun z hz => hr_sub hz)
      have hEqW : wRay P y = wRay P x :=
        _hWind.2.2.1 P hP.1 (Metric.ball x r) (convex_ball x r).isPreconnected
          hDisjBall y hy x (Metric.mem_ball_self hr_pos)
      exact ⟨hyE, hEqW ▸ hxW⟩
    obtain ⟨ε_P, tris_P, hTriData, _, hConf, _, hBdryCov⟩ := _hRel2D.1 P hP
    obtain ⟨hε_or, hTrisV, _, hEdgeSubD, hOffEdge, _⟩ := hTriData
    have hε_ne : ε_P ≠ 0 := by rcases hε_or with rfl | rfl <;> decide
    let DP : Set (ℝ × ℝ) := ⋃ t ∈ tris_P, triHull2D t
    have hJ_sub_DP : polyEdgeSet2D P ∪ {x : ℝ × ℝ | wRay P x ≠ 0} ⊆ DP := by
      rintro y (hyE | hyW)
      · exact hEdgeSubD hyE
      · by_cases hyE : y ∈ polyEdgeSet2D P
        · exact hEdgeSubD hyE
        · rcases (hOffEdge y hyE).2 with h0 | hε
          · exact (hyW h0).elim
          · exact (hOffEdge y hyE).1.mpr hε
    have hClos : polyEdgeSet2D P ∪ {x : ℝ × ℝ | wRay P x ≠ 0} ⊆ closure IP := by
      intro y hyJ
      have hyD : y ∈ DP := hJ_sub_DP hyJ
      rcases Set.mem_iUnion₂.mp hyD with ⟨t, ht_mem, hy_t⟩
      have hΔt : det2D (t.2.1 - t.1) (t.2.2 - t.1) ≠ 0 := by
        intro h0
        have := (hTrisV t ht_mem).2.2.2
        rw [h0, mul_zero] at this
        linarith
      obtain ⟨hd01, hd12, hd02⟩ := hDistTri t hΔt
      obtain ⟨hv0, hv1, hv2⟩ := hVertTri t hΔt
      have hy_nn : 0 ≤ αTri t y ∧ 0 ≤ βTri t y ∧ 0 ≤ γTri t y := hHullNonneg t hΔt y hy_t
      let m12 : ℝ × ℝ := (1 / 2 : ℝ) • t.2.1 + (1 / 2 : ℝ) • t.2.2
      let ct : ℝ × ℝ := (1 / 3 : ℝ) • t.1 + (2 / 3 : ℝ) • m12
      have hm12_hull : m12 ∈ triHull2D t :=
        (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (by norm_num) (by norm_num) (by norm_num)
      have hct_hull : ct ∈ triHull2D t :=
        (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (by simp))
          hm12_hull
          (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨hm_a, hm_b, hm_c⟩ := hAffTri t hΔt t.2.1 t.2.2 (1 / 2) (1 / 2) (by norm_num)
      obtain ⟨hct_a, hct_b, hct_c⟩ := hAffTri t hΔt t.1 m12 (1 / 3) (2 / 3) (by norm_num)
      have hct_vals : αTri t ct = 1 / 3 ∧ βTri t ct = 1 / 3 ∧ γTri t ct = 1 / 3 := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hct_a, hm_a, hv0.1, hv1.1, hv2.1]; norm_num
        · rw [hct_b, hm_b, hv0.2.1, hv1.2.1, hv2.2.1]; norm_num
        · rw [hct_c, hm_c, hv0.2.2, hv1.2.2, hv2.2.2]; norm_num
      rw [Metric.mem_closure_iff]
      intro r hr
      let θ : ℝ := min (1 / 2) (r / (2 * (‖ct - y‖ + 1)))
      have hdenom_pos : 0 < 2 * (‖ct - y‖ + 1) := by positivity
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hr hdenom_pos)
      have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
      let z : ℝ × ℝ := (1 - θ) • y + θ • ct
      have hz_hull : z ∈ triHull2D t :=
        (convex_convexHull ℝ _) hy_t hct_hull (by linarith) hθ_pos.le (by ring)
      obtain ⟨hz_a, hz_b, hz_c⟩ := hAffTri t hΔt y ct (1 - θ) θ (by ring)
      have hz_pos : 0 < αTri t z ∧ 0 < βTri t z ∧ 0 < γTri t z :=
        ⟨by rw [hz_a, hct_vals.1]; nlinarith [hy_nn.1],
         by rw [hz_b, hct_vals.2.1]; nlinarith [hy_nn.2.1],
         by rw [hz_c, hct_vals.2.2]; nlinarith [hy_nn.2.2]⟩
      have hz_not_edge : z ∉ polyEdgeSet2D P := by
        intro hzE
        rcases Set.mem_iUnion.mp hzE with ⟨k, hzk⟩
        obtain ⟨tk, htk_mem, hk_edge⟩ := hBdryCov k
        have hseg_uv : ∃ u ∈ ({tk.1, tk.2.1, tk.2.2} : Set (ℝ × ℝ)),
            ∃ v ∈ ({tk.1, tk.2.1, tk.2.2} : Set (ℝ × ℝ)),
            segment ℝ (P[k.val]'k.isLt)
              (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) =
              segment ℝ u v := by
          rcases hk_edge with h1 | h2 | h3
          · exact ⟨tk.1, by simp, tk.2.1, by simp, h1⟩
          · exact ⟨tk.2.1, by simp, tk.2.2, by simp, h2⟩
          · exact ⟨tk.2.2, by simp, tk.1, by simp, h3⟩
        obtain ⟨u, hu_tk, v, hv_tk, hseg_eq⟩ := hseg_uv
        rw [hseg_eq] at hzk
        have hz_tk : z ∈ triHull2D tk :=
          segment_subset_convexHull hu_tk hv_tk hzk
        have hz_inter : z ∈ convexHull ℝ (({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ∩ {tk.1, tk.2.1, tk.2.2}) := by
          rw [← hConf t ht_mem tk htk_mem]
          exact ⟨hz_hull, hz_tk⟩
        obtain ⟨hI0, hI1, hI2⟩ := hSuppTri t hΔt _ Set.inter_subset_left z hz_inter
        have ht0_tk : t.1 ∈ ({tk.1, tk.2.1, tk.2.2} : Set (ℝ × ℝ)) := (hI0 hz_pos.1).2
        have ht1_tk : t.2.1 ∈ ({tk.1, tk.2.1, tk.2.2} : Set (ℝ × ℝ)) := (hI1 hz_pos.2.1).2
        have ht2_tk : t.2.2 ∈ ({tk.1, tk.2.1, tk.2.2} : Set (ℝ × ℝ)) := (hI2 hz_pos.2.2).2
        have hSub_tk_t : ({tk.1, tk.2.1, tk.2.2} : Set (ℝ × ℝ)) ⊆ {t.1, t.2.1, t.2.2} :=
          hThreeInThree hd01 hd12 hd02 ht0_tk ht1_tk ht2_tk
        have huv_sub : ({u, v} : Set (ℝ × ℝ)) ⊆ {t.1, t.2.1, t.2.2} := by
          intro w hw
          rcases hw with rfl | rfl
          · exact hSub_tk_t hu_tk
          · exact hSub_tk_t hv_tk
        have hz_ch_uv : z ∈ convexHull ℝ ({u, v} : Set (ℝ × ℝ)) := by
          rwa [convexHull_pair]
        obtain ⟨hU0, hU1, hU2⟩ := hSuppTri t hΔt _ huv_sub z hz_ch_uv
        exact hThreeInTwo hd01 hd12 hd02 (hU0 hz_pos.1) (hU1 hz_pos.2.1) (hU2 hz_pos.2.2)
      have hz_DP : z ∈ DP := Set.mem_iUnion₂.mpr ⟨t, ht_mem, hz_hull⟩
      have hz_w : wRay P z = ε_P := (hOffEdge z hz_not_edge).1.mp hz_DP
      refine ⟨z, ⟨hz_not_edge, hz_w ▸ hε_ne⟩, ?_⟩
      have hdiff : y - z = θ • (y - ct) := by
        dsimp [z]
        ext <;> simp [smul_eq_mul] <;> ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos, norm_sub_rev]
      have hθ_bound : θ ≤ r / (2 * (‖ct - y‖ + 1)) := min_le_right _ _
      have hmul_le : θ * ‖ct - y‖ ≤ (r / (2 * (‖ct - y‖ + 1))) * ‖ct - y‖ :=
        mul_le_mul_of_nonneg_right hθ_bound (norm_nonneg _)
      have hstrict : (r / (2 * (‖ct - y‖ + 1))) * ‖ct - y‖ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom_pos]
        nlinarith [norm_nonneg (ct - y)]
      exact lt_of_le_of_lt hmul_le hstrict
    exact ⟨hOpenIP, hClos, ε_P, hε_or, fun x hx => (hOffEdge x hx).2⟩

  have hMod2M : ∀ (M x : ℕ), 0 < M → x < 2 * M →
      (x < M ∧ x % M = x) ∨ (M ≤ x ∧ x % M + M = x) := by
    intro M x _ hx2
    by_cases hx : x < M
    · exact Or.inl ⟨hx, Nat.mod_eq_of_lt hx⟩
    · right
      have hsub : x - M < M := by omega
      have hmod : x % M = x - M := by
        conv_lhs => rw [show x = (x - M) + M by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
      exact ⟨by omega, by omega⟩

  have hVertOnEdge : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      ∀ (u k : ℕ) (hu : u < Q.length) (hk : k < Q.length),
        Q[u]'hu ∈ segment ℝ (Q[k]'hk)
          (Q[(k + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) →
        u = k ∨ u = (k + 1) % Q.length := by
    intro Q hSimp u k hu hk hmem
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hne1, hne2⟩ := hne
    by_cases hadj : (u + 1) % Q.length = k
    · have h1 : Q[u]'hu ∈ segment ℝ (Q[u]'hu)
          (Q[(u + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hu))) :=
        left_mem_segment ℝ _ _
      have hk1 : (k + 1) % Q.length = (u + 2) % Q.length := by
        rw [← hadj, Nat.mod_add_mod]
      have h2 : Q[u]'hu ∈ segment ℝ
          (Q[(u + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hu)))
          (Q[(u + 2) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hu))) := by
        rwa [hSegGetEq Q _ _ _ _ hadj.symm hk1] at hmem
      have hEq := hSimp.2.2.1 ⟨u, hu⟩ ⟨h1, h2⟩
      exact hSimp.2.1 ⟨u, hu⟩ hEq
    · have hDisj := hSimp.2.2.2 ⟨u, hu⟩ ⟨k, hk⟩ hne1 hadj (Ne.symm hne2)
      exact Set.disjoint_left.mp hDisj (left_mem_segment ℝ _ _) hmem

  have hNodupOfSimple : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q → Q.Nodup := by
    intro Q hSimp
    have hM3 : 3 ≤ Q.length := hSimp.1
    unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab hEq
    have hmem : Q[a]'ha ∈ segment ℝ (Q[b]'hb)
        (Q[(b + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hb))) := by
      rw [hEq]; exact left_mem_segment ℝ _ _
    rcases hVertOnEdge Q hSimp a b ha hb hmem with rfl | ha_eq
    · omega
    · have hmod := hMod2M Q.length (b + 1) (by omega) (by omega)
      have hb_last : b + 1 = Q.length ∧ a = 0 := by omega
      have h0 : (b + 1) % Q.length = 0 := by rw [hb_last.1, Nat.mod_self]
      apply hSimp.2.1 ⟨b, hb⟩
      rw [← hEq]
      exact hGetEq Q ha _ (by omega)

  have hArcSimple : ∀ (Q P : List (ℝ × ℝ)) (a L : ℕ)
      (hSimp : IsSimplePoly2D Q) (hNodup : Q.Nodup) (hM4 : 4 ≤ Q.length)
      (hL3 : 3 ≤ L) (hLM : L < Q.length) (haM : a < Q.length)
      (hPL : P.length = L)
      (hPget : ∀ r : ℕ, ∀ hr : r < P.length,
        P[r]'hr = Q[(a + r) % Q.length]'(Nat.mod_lt _ (by omega)))
      (hClean : segment ℝ (Q[(a + (L - 1)) % Q.length]'(Nat.mod_lt _ (by omega)))
          (Q[a]'haM) ∩ polyEdgeSet2D Q ⊆
        ({Q[a]'haM, Q[(a + (L - 1)) % Q.length]'(Nat.mod_lt _ (by omega))} : Set (ℝ × ℝ))),
      P.Nodup ∧ IsSimplePoly2D P := by
    intro Q P a L hSimp hNodup hM4 hL3 hLM haM hPL hPget hClean
    have hMpos : 0 < Q.length := by omega
    have ha0_mod : (a + 0) % Q.length = a := by
      rw [Nat.add_zero]; exact Nat.mod_eq_of_lt haM
    have hInjMod : ∀ r₁ r₂ : ℕ, r₁ < Q.length → r₂ < Q.length →
        (a + r₁) % Q.length = (a + r₂) % Q.length → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂ hEq
      have hm1 := hMod2M Q.length (a + r₁) hMpos (by omega)
      have hm2 := hMod2M Q.length (a + r₂) hMpos (by omega)
      omega
    have hPNodup : P.Nodup := by
      unfold List.Nodup
      rw [List.pairwise_iff_getElem]
      intro r₁ r₂ hr₁ hr₂ hlt hEq
      rw [hPget r₁ hr₁, hPget r₂ hr₂] at hEq
      have hidx := (List.Nodup.getElem_inj_iff hNodup).mp hEq
      have := hInjMod r₁ r₂ (by omega) (by omega) hidx
      omega
    have heP_orig : ∀ (r : ℕ) (hr : r < L - 1),
        segment ℝ (P[r]'(by omega)) (P[(r + 1) % P.length]'(Nat.mod_lt _ (by omega))) =
          segment ℝ (Q[(a + r) % Q.length]'(Nat.mod_lt _ hMpos))
            (Q[((a + r) % Q.length + 1) % Q.length]'(Nat.mod_lt _ hMpos)) := by
      intro r hr
      have hr1_eq : (r + 1) % P.length = r + 1 := Nat.mod_eq_of_lt (by omega)
      have hnext : ((a + r) % Q.length + 1) % Q.length = (a + (r + 1)) % Q.length := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have h1 : P[r]'(by omega) = Q[(a + r) % Q.length]'(Nat.mod_lt _ hMpos) :=
        hPget r (by omega)
      have h2 : P[(r + 1) % P.length]'(Nat.mod_lt _ (by omega)) =
          Q[((a + r) % Q.length + 1) % Q.length]'(Nat.mod_lt _ hMpos) := by
        rw [hGetEq P _ (by omega) hr1_eq, hPget (r + 1) (by omega)]
        exact hGetEq Q _ _ hnext.symm
      rw [h1, h2]
    have heP_last :
        segment ℝ (P[L - 1]'(by omega)) (P[(L - 1 + 1) % P.length]'(Nat.mod_lt _ (by omega))) =
          segment ℝ (Q[(a + (L - 1)) % Q.length]'(Nat.mod_lt _ hMpos)) (Q[a]'haM) := by
      have h0 : (L - 1 + 1) % P.length = 0 := by
        rw [show L - 1 + 1 = P.length by omega, Nat.mod_self]
      have h1 : P[L - 1]'(by omega) = Q[(a + (L - 1)) % Q.length]'(Nat.mod_lt _ hMpos) :=
        hPget (L - 1) (by omega)
      have h2 : P[(L - 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)) = Q[a]'haM := by
        rw [hGetEq P _ (by omega) h0, hPget 0 (by omega)]
        exact hGetEq Q _ haM ha0_mod
      rw [h1, h2]
    refine ⟨hPNodup, by omega, ?_, ?_, ?_⟩
    · intro r hEq
      have hidx : r.val = (r.val + 1) % P.length := (List.Nodup.getElem_inj_iff hPNodup).mp hEq
      have hr_lt : r.val < P.length := r.isLt
      by_cases hlt : r.val + 1 < P.length
      · have hm : (r.val + 1) % P.length = r.val + 1 := Nat.mod_eq_of_lt hlt
        omega
      · have hm : (r.val + 1) % P.length = 0 := by
          rw [show r.val + 1 = P.length by omega, Nat.mod_self]
        omega
    · intro r x hx
      by_cases hr_lt : r.val + 2 < L
      · have hr1_lt : r.val < L - 1 := by omega
        have hr1_mod : (r.val + 1) % P.length = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        let k := (a + r.val) % Q.length
        have hx1 : x ∈ segment ℝ (Q[k]'(Nat.mod_lt _ hMpos))
            (Q[(k + 1) % Q.length]'(Nat.mod_lt _ hMpos)) := by
          have := hx.1
          rwa [heP_orig r.val hr1_lt] at this
        have hx2 : x ∈ segment ℝ (Q[(k + 1) % Q.length]'(Nat.mod_lt _ hMpos))
            (Q[(k + 2) % Q.length]'(Nat.mod_lt _ hMpos)) := by
          have hk1 : (a + (r.val + 1)) % Q.length = (k + 1) % Q.length := by
            dsimp [k]; rw [Nat.mod_add_mod, Nat.add_assoc]
          have hk2 : ((a + (r.val + 1)) % Q.length + 1) % Q.length = (k + 2) % Q.length := by
            rw [hk1, Nat.mod_add_mod, Nat.add_assoc]
          have hx2' : x ∈ segment ℝ (P[r.val + 1]'(by omega))
              (P[(r.val + 1 + 1) % P.length]'(Nat.mod_lt _ (by omega))) := by
            have := hx.2
            rwa [hSegGetEq P _ _ (by omega) (Nat.mod_lt (r.val + 1 + 1) (by omega)) hr1_mod rfl] at this
          rw [heP_orig (r.val + 1) (by omega)] at hx2'
          rwa [hSegGetEq Q _ _ _ _ hk1 hk2] at hx2'
        have hEq := Set.mem_singleton_iff.mp (hSimp.2.2.1 ⟨k, Nat.mod_lt _ hMpos⟩ ⟨hx1, hx2⟩)
        rw [Set.mem_singleton_iff, hEq]
        rw [hGetEq P _ (by omega) hr1_mod, hPget (r.val + 1) (by omega)]
        refine hGetEq Q _ _ ?_
        dsimp [k]; rw [Nat.mod_add_mod, Nat.add_assoc]
      · by_cases hr_eq2 : r.val + 2 = L
        · have hr_val : r.val = L - 2 := by omega
          have hr1_mod : (r.val + 1) % P.length = L - 1 := by
            rw [show r.val + 1 = L - 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          have hr2_mod : (r.val + 2) % P.length = (L - 1 + 1) % P.length := by
            congr 1; omega
          let k := (a + (L - 2)) % Q.length
          have hx1 : x ∈ segment ℝ (Q[k]'(Nat.mod_lt _ hMpos))
              (Q[(k + 1) % Q.length]'(Nat.mod_lt _ hMpos)) := by
            have := hx.1
            rw [hSegGetEq P _ _ (by omega) (Nat.mod_lt (L - 2 + 1) (by omega)) hr_val (by rw [hr_val])] at this
            rwa [heP_orig (L - 2) (by omega)] at this
          have hx2 : x ∈ segment ℝ (Q[(a + (L - 1)) % Q.length]'(Nat.mod_lt _ hMpos)) (Q[a]'haM) := by
            have := hx.2
            rw [hSegGetEq P _ _ (by omega) (Nat.mod_lt (L - 1 + 1) (by omega)) hr1_mod hr2_mod] at this
            rwa [heP_last] at this
          have hx_inQ : x ∈ polyEdgeSet2D Q :=
            Set.mem_iUnion.mpr ⟨⟨k, Nat.mod_lt _ hMpos⟩, hx1⟩
          rcases hClean ⟨hx2, hx_inQ⟩ with rfl | hxb
          · exfalso
            rcases hVertOnEdge Q hSimp a k haM (Nat.mod_lt _ hMpos) hx1 with ha_k | ha_k1
            · have hEq0 : (a + 0) % Q.length = (a + (L - 2)) % Q.length := by
                rw [ha0_mod]; exact ha_k
              have := hInjMod 0 (L - 2) (by omega) (by omega) hEq0
              omega
            · have hk1 : (k + 1) % Q.length = (a + (L - 1)) % Q.length := by
                dsimp [k]; rw [Nat.mod_add_mod, show a + (L - 2) + 1 = a + (L - 1) by omega]
              have hEq0 : (a + 0) % Q.length = (a + (L - 1)) % Q.length := by
                rw [ha0_mod, ← hk1]; exact ha_k1
              have := hInjMod 0 (L - 1) (by omega) (by omega) hEq0
              omega
          · rw [Set.mem_singleton_iff, hxb]
            rw [hGetEq P _ (by omega) hr1_mod, hPget (L - 1) (by omega)]
        · have hr_val : r.val = L - 1 := by have := r.isLt; omega
          have hr1_mod : (r.val + 1) % P.length = 0 := by
            rw [hr_val, show L - 1 + 1 = P.length by omega, Nat.mod_self]
          have hr2_mod : (r.val + 2) % P.length = (0 + 1) % P.length := by
            rw [hr_val, show L - 1 + 2 = 1 + P.length by omega, Nat.add_mod_right]
          have hx1 : x ∈ segment ℝ (Q[(a + (L - 1)) % Q.length]'(Nat.mod_lt _ hMpos)) (Q[a]'haM) := by
            have := hx.1
            rw [hSegGetEq P _ _ (by omega) (Nat.mod_lt (L - 1 + 1) (by omega)) hr_val (by rw [hr_val])] at this
            rwa [heP_last] at this
          have hx2 : x ∈ segment ℝ (Q[a]'haM) (Q[(a + 1) % Q.length]'(Nat.mod_lt _ hMpos)) := by
            have := hx.2
            rw [hSegGetEq P _ _ (by omega) (Nat.mod_lt (0 + 1) (by omega)) hr1_mod hr2_mod] at this
            rw [heP_orig 0 (by omega)] at this
            rwa [hSegGetEq Q _ _ haM (Nat.mod_lt (a + 1) hMpos) ha0_mod (by rw [ha0_mod])] at this
          have hx_inQ : x ∈ polyEdgeSet2D Q :=
            Set.mem_iUnion.mpr ⟨⟨a, haM⟩, hx2⟩
          rcases hClean ⟨hx1, hx_inQ⟩ with hxa | hxb
          · rw [Set.mem_singleton_iff, hxa]
            rw [hGetEq P _ (by omega) hr1_mod, hPget 0 (by omega)]
            exact hGetEq Q haM _ ha0_mod.symm
          · exfalso
            rw [hxb] at hx2
            rcases hVertOnEdge Q hSimp ((a + (L - 1)) % Q.length) a (Nat.mod_lt _ hMpos) haM hx2
              with hb_a | hb_a1
            · have hEq0 : (a + (L - 1)) % Q.length = (a + 0) % Q.length := by
                rw [ha0_mod]; exact hb_a
              have := hInjMod (L - 1) 0 (by omega) (by omega) hEq0
              omega
            · have := hInjMod (L - 1) 1 (by omega) (by omega) hb_a1
              omega
    · have hChordDisj : ∀ r₁ : Fin P.length,
          r₁.val ≠ L - 1 →
          (r₁.val + 1) % P.length ≠ L - 1 →
          (L - 1 + 1) % P.length ≠ r₁.val →
          Disjoint
            (segment ℝ (P[r₁.val]'r₁.isLt)
              (P[(r₁.val + 1) % P.length]'(Nat.mod_lt _ (by omega))))
            (segment ℝ (P[L - 1]'(by omega))
              (P[(L - 1 + 1) % P.length]'(Nat.mod_lt _ (by omega)))) := by
        intro r₁ hne_last hne_prev hne_zero
        have hr1_lt : r₁.val < L - 1 := by have := r₁.isLt; omega
        have hr1_mod : (r₁.val + 1) % P.length = r₁.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h0_mod : (L - 1 + 1) % P.length = 0 := by
          rw [show L - 1 + 1 = P.length by omega, Nat.mod_self]
        have hr1_lo : 1 ≤ r₁.val := by omega
        have hr1_hi : r₁.val + 2 ≤ L - 1 := by omega
        rw [heP_orig r₁.val hr1_lt, heP_last, Set.disjoint_left]
        intro x hx1 hx2
        let k := (a + r₁.val) % Q.length
        have hx_inQ : x ∈ polyEdgeSet2D Q :=
          Set.mem_iUnion.mpr ⟨⟨k, Nat.mod_lt _ hMpos⟩, hx1⟩
        rcases hClean ⟨hx2, hx_inQ⟩ with rfl | rfl
        · rcases hVertOnEdge Q hSimp a k haM (Nat.mod_lt _ hMpos) hx1 with ha_k | ha_k1
          · have hEq0 : (a + 0) % Q.length = (a + r₁.val) % Q.length := by
              rw [ha0_mod]; exact ha_k
            have := hInjMod 0 r₁.val (by omega) (by omega) hEq0
            omega
          · have hk1 : (k + 1) % Q.length = (a + (r₁.val + 1)) % Q.length := by
              dsimp [k]; rw [Nat.mod_add_mod, Nat.add_assoc]
            have hEq0 : (a + 0) % Q.length = (a + (r₁.val + 1)) % Q.length := by
              rw [ha0_mod, ← hk1]; exact ha_k1
            have := hInjMod 0 (r₁.val + 1) (by omega) (by omega) hEq0
            omega
        · rcases hVertOnEdge Q hSimp ((a + (L - 1)) % Q.length) k (Nat.mod_lt _ hMpos)
            (Nat.mod_lt _ hMpos) hx1 with hb_k | hb_k1
          · have := hInjMod (L - 1) r₁.val (by omega) (by omega) hb_k
            omega
          · have hk1 : (k + 1) % Q.length = (a + (r₁.val + 1)) % Q.length := by
              dsimp [k]; rw [Nat.mod_add_mod, Nat.add_assoc]
            rw [hk1] at hb_k1
            have := hInjMod (L - 1) (r₁.val + 1) (by omega) (by omega) hb_k1
            omega
      intro r₁ r₂ hne hadj1 hadj2
      by_cases h2 : r₂.val = L - 1
      · have hseg2 : segment ℝ (P[r₂.val]'r₂.isLt)
            (P[(r₂.val + 1) % P.length]'(Nat.mod_lt _ (by omega))) =
            segment ℝ (P[L - 1]'(by omega))
              (P[(L - 1 + 1) % P.length]'(Nat.mod_lt _ (by omega))) :=
          hSegGetEq P _ _ _ _ h2 (by rw [h2])
        rw [hseg2]
        exact hChordDisj r₁ (by omega) (by rwa [← h2]) (by rwa [← h2])
      · by_cases h1 : r₁.val = L - 1
        · apply Disjoint.symm
          have hseg1 : segment ℝ (P[r₁.val]'r₁.isLt)
              (P[(r₁.val + 1) % P.length]'(Nat.mod_lt _ (by omega))) =
              segment ℝ (P[L - 1]'(by omega))
                (P[(L - 1 + 1) % P.length]'(Nat.mod_lt _ (by omega))) :=
            hSegGetEq P _ _ _ _ h1 (by rw [h1])
          rw [hseg1]
          exact hChordDisj r₂ (by omega) (by rwa [← h1]) (by rwa [← h1])
        · have hr1_lt : r₁.val < L - 1 := by have := r₁.isLt; omega
          have hr2_lt : r₂.val < L - 1 := by have := r₂.isLt; omega
          rw [heP_orig r₁.val hr1_lt, heP_orig r₂.val hr2_lt]
          refine hSimp.2.2.2 ⟨(a + r₁.val) % Q.length, Nat.mod_lt _ hMpos⟩
            ⟨(a + r₂.val) % Q.length, Nat.mod_lt _ hMpos⟩ ?_ ?_ ?_
          · intro hEq
            exact hne (hInjMod r₁.val r₂.val (by omega) (by omega) hEq)
          · intro hEq
            dsimp only at hEq
            rw [Nat.mod_add_mod, Nat.add_assoc] at hEq
            have := hInjMod (r₁.val + 1) r₂.val (by omega) (by omega) hEq
            have hr1_mod : (r₁.val + 1) % P.length = r₁.val + 1 := Nat.mod_eq_of_lt (by omega)
            omega
          · intro hEq
            dsimp only at hEq
            rw [Nat.mod_add_mod, Nat.add_assoc] at hEq
            have := hInjMod (r₂.val + 1) r₁.val (by omega) (by omega) hEq
            have hr2_mod : (r₂.val + 1) % P.length = r₂.val + 1 := Nat.mod_eq_of_lt (by omega)
            omega

  refine ⟨?_, ?_⟩
  · intro q₀ q₁ q₂ hSimp3
    have hne01 : q₀ ≠ q₁ := by simpa using hSimp3.2.1 ⟨0, by simp⟩
    have hne12 : q₁ ≠ q₂ := by simpa using hSimp3.2.1 ⟨1, by simp⟩
    have hadj0 : segment ℝ q₀ q₁ ∩ segment ℝ q₁ q₂ ⊆ {q₁} := by
      simpa using hSimp3.2.2.1 ⟨0, by simp⟩
    have hadj1 : segment ℝ q₁ q₂ ∩ segment ℝ q₂ q₀ ⊆ {q₂} := by
      simpa using hSimp3.2.2.1 ⟨1, by simp⟩
    have hDetNe : det2D (q₁ - q₀) (q₂ - q₀) ≠ 0 := by
      intro hDet0
      have hex_r : ∃ r : ℝ, q₂ = (1 - r) • q₀ + r • q₁ := by
        have hmul : (q₁.1 - q₀.1) * (q₂.2 - q₀.2) = (q₁.2 - q₀.2) * (q₂.1 - q₀.1) := by
          dsimp [det2D] at hDet0; linarith
        by_cases h1 : q₁.1 - q₀.1 ≠ 0
        · refine ⟨(q₂.1 - q₀.1) / (q₁.1 - q₀.1), ?_⟩
          ext
          · simp [smul_eq_mul]; field_simp [h1]; ring
          · simp [smul_eq_mul]; field_simp [h1]; linarith
        · rw [not_ne_iff] at h1
          have h2 : q₁.2 - q₀.2 ≠ 0 := by
            intro h20
            apply hne01
            ext <;> linarith
          refine ⟨(q₂.2 - q₀.2) / (q₁.2 - q₀.2), ?_⟩
          ext
          · simp [smul_eq_mul]; field_simp [h2]; linarith
          · simp [smul_eq_mul]; field_simp [h2]; ring
      obtain ⟨r, hq2⟩ := hex_r
      by_cases hr0 : 0 ≤ r
      · by_cases hr1 : r ≤ 1
        · have hmem01 : q₂ ∈ segment ℝ q₀ q₁ :=
            ⟨1 - r, r, by linarith, hr0, by ring, hq2.symm⟩
          have hEq : q₂ = q₁ := Set.mem_singleton_iff.mp (hadj0 ⟨hmem01, right_mem_segment ℝ q₁ q₂⟩)
          exact hne12 hEq.symm
        · have hr_gt1 : 1 < r := lt_of_not_ge hr1
          have hr_ne : r ≠ 0 := by linarith
          have hmem20 : q₁ ∈ segment ℝ q₂ q₀ := by
            refine ⟨1 / r, (r - 1) / r, div_nonneg zero_le_one (by linarith),
              div_nonneg (by linarith) (by linarith), ?_, ?_⟩
            · field_simp [hr_ne]; ring
            · rw [hq2]
              ext <;> simp [smul_eq_mul] <;> field_simp [hr_ne] <;> ring
          have hEq : q₁ = q₂ := Set.mem_singleton_iff.mp (hadj1 ⟨left_mem_segment ℝ q₁ q₂, hmem20⟩)
          exact hne12 hEq
      · have hr_lt0 : r < 0 := lt_of_not_ge hr0
        have h1r_pos : 0 < 1 - r := by linarith
        have h1r_ne : 1 - r ≠ 0 := ne_of_gt h1r_pos
        have hmem12 : q₀ ∈ segment ℝ q₁ q₂ := by
          refine ⟨(-r) / (1 - r), 1 / (1 - r), div_nonneg (by linarith) h1r_pos.le,
            div_nonneg zero_le_one h1r_pos.le, ?_, ?_⟩
          · field_simp [h1r_ne]; ring
          · rw [hq2]
            ext <;> simp [smul_eq_mul] <;> field_simp [h1r_ne] <;> ring
        have hEq : q₀ = q₁ := Set.mem_singleton_iff.mp (hadj0 ⟨left_mem_segment ℝ q₀ q₁, hmem12⟩)
        exact hne01 hEq
    have hNotCol : ¬ Collinear ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ)) := by
      intro hCol
      obtain ⟨p₀, v, hpv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hCol
      obtain ⟨r₀, hr₀⟩ := hpv q₀ (by simp)
      obtain ⟨r₁, hr₁⟩ := hpv q₁ (by simp)
      obtain ⟨r₂, hr₂⟩ := hpv q₂ (by simp)
      apply hDetNe
      rw [hr₀, hr₁, hr₂]
      simp [det2D, vadd_eq_add, smul_eq_mul]
      ring
    have hEdgesTri : polyEdgeSet2D [q₀, q₁, q₂] = triEdges2D (q₀, q₁, q₂) := by
      ext x
      simp only [polyEdgeSet2D, triEdges2D, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hx⟩
        fin_cases i
        · exact Or.inl (Or.inl (by simpa using hx))
        · exact Or.inl (Or.inr (by simpa using hx))
        · exact Or.inr (by simpa using hx)
      · rintro ((hx | hx) | hx)
        · exact ⟨⟨0, by simp⟩, by simpa using hx⟩
        · exact ⟨⟨1, by simp⟩, by simpa using hx⟩
        · exact ⟨⟨2, by simp⟩, by simpa using hx⟩
    have hEdgesSubHull : triEdges2D (q₀, q₁, q₂) ⊆ triHull2D (q₀, q₁, q₂) := by
      rintro x ((hx | hx) | hx)
      · exact segment_subset_convexHull (by simp) (by simp) hx
      · exact segment_subset_convexHull (by simp) (by simp) hx
      · exact segment_subset_convexHull (by simp) (by simp) hx
    let Δ := det2D (q₁ - q₀) (q₂ - q₀)
    let ε₀ : ℤ := if 0 < Δ then 1 else -1
    have hε₀_or : ε₀ = 1 ∨ ε₀ = -1 := by
      dsimp [ε₀]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hε₀_ne : ε₀ ≠ 0 := by rcases hε₀_or with h | h <;> omega
    have hε₀_pos : 0 < (ε₀ : ℝ) * Δ := by
      dsimp [ε₀]
      split_ifs with hpos
      · simp [hpos]
      · have hneg : Δ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hDetNe
        norm_num; linarith
    obtain ⟨hwOut, hwInt, _⟩ := _hWind.2.2.2.2.1 q₀ q₁ q₂ ε₀ hε₀_or hε₀_pos
    refine ⟨hNotCol, ?_⟩
    ext x
    rw [hEdgesTri]
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (hxE | hxW)
      · exact hEdgesSubHull hxE
      · by_contra hxOut
        exact hxW (hwOut x hxOut)
    · intro hxH
      by_cases hxE : x ∈ triEdges2D (q₀, q₁, q₂)
      · exact Or.inl hxE
      · right
        rw [hwInt x ⟨hxH, hxE⟩]
        exact hε₀_ne

  · intro Q hSimp hM4
    have hMpos : 0 < Q.length := by omega
    have hNodupQ : Q.Nodup := hNodupOfSimple Q hSimp
    refine ⟨hNodupQ, ?_⟩

    obtain ⟨ε, tris, hTriData, hTrisNe, hConf, hPure, hBdryCov⟩ := _hRel2D.1 Q hSimp
    obtain ⟨hε_or, hTrisV, _, hEdgeSubD, hOffEdge, _⟩ := hTriData
    have hε_ne : ε ≠ 0 := by rcases hε_or with rfl | rfl <;> decide
    let t₀ := tris.head hTrisNe
    have ht₀_mem : t₀ ∈ tris := List.head_mem hTrisNe
    obtain ⟨hu0Q, hu1Q, hu2Q, hεΔ₀⟩ := hTrisV t₀ ht₀_mem
    have hΔ₀ : det2D (t₀.2.1 - t₀.1) (t₀.2.2 - t₀.1) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hεΔ₀; linarith
    obtain ⟨hd01, hd12, hd02⟩ := hDistTri t₀ hΔ₀
    obtain ⟨a, ha, ha_eq⟩ := List.mem_iff_getElem.mp hu0Q
    obtain ⟨b, hb, hb_eq⟩ := List.mem_iff_getElem.mp hu1Q
    obtain ⟨c, hc, hc_eq⟩ := List.mem_iff_getElem.mp hu2Q
    have hab : a ≠ b := fun h => hd01 (by rw [← ha_eq, ← hb_eq]; exact hGetEq Q ha hb h)
    have hbc : b ≠ c := fun h => hd12 (by rw [← hb_eq, ← hc_eq]; exact hGetEq Q hb hc h)
    have hac : a ≠ c := fun h => hd02 (by rw [← ha_eq, ← hc_eq]; exact hGetEq Q ha hc h)
    let NonAdj : ℕ → ℕ → Prop := fun x y => x + 2 ≤ y ∧ ¬ (x = 0 ∧ y + 1 = Q.length)
    have hPigeon : NonAdj (min a b) (max a b) ∨ NonAdj (min b c) (max b c) ∨ NonAdj (min a c) (max a c) := by
      dsimp only [NonAdj] at *; omega
    have hPickPair : ∃ (i j : ℕ) (hi : i < Q.length) (hj : j < Q.length) (r₀ : ℝ × ℝ),
        NonAdj i j ∧
        ({Q[i]'hi, Q[j]'hj, r₀} : Set (ℝ × ℝ)) = {t₀.1, t₀.2.1, t₀.2.2} ∧
        det2D (Q[j]'hj - Q[i]'hi) (r₀ - Q[i]'hi) ≠ 0 := by
      have hPermDet : ∀ (x y z : ℝ × ℝ),
          det2D (y - x) (z - x) ≠ 0 →
          det2D (x - y) (z - y) ≠ 0 ∧
          det2D (z - y) (x - y) ≠ 0 ∧
          det2D (y - z) (x - z) ≠ 0 ∧
          det2D (z - x) (y - x) ≠ 0 ∧
          det2D (x - z) (y - z) ≠ 0 := by
        intro x y z hne
        have e1 : det2D (x - y) (z - y) = -det2D (y - x) (z - x) := by dsimp [det2D]; ring
        have e2 : det2D (z - y) (x - y) = det2D (y - x) (z - x) := by dsimp [det2D]; ring
        have e3 : det2D (y - z) (x - z) = -det2D (y - x) (z - x) := by dsimp [det2D]; ring
        have e4 : det2D (z - x) (y - x) = -det2D (y - x) (z - x) := by dsimp [det2D]; ring
        have e5 : det2D (x - z) (y - z) = det2D (y - x) (z - x) := by dsimp [det2D]; ring
        exact ⟨by rw [e1]; exact neg_ne_zero.mpr hne,
               by rw [e2]; exact hne,
               by rw [e3]; exact neg_ne_zero.mpr hne,
               by rw [e4]; exact neg_ne_zero.mpr hne,
               by rw [e5]; exact hne⟩
      obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hPermDet t₀.1 t₀.2.1 t₀.2.2 hΔ₀
      rcases hPigeon with hAB | hBC | hAC
      · by_cases hlt : a < b
        · refine ⟨a, b, ha, hb, t₀.2.2, ?_, ?_, ?_⟩
          · simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hAB
          · rw [ha_eq, hb_eq]
          · rwa [ha_eq, hb_eq]
        · have hba : b < a := by omega
          refine ⟨b, a, hb, ha, t₀.2.2, ?_, ?_, ?_⟩
          · simpa [min_eq_right hba.le, max_eq_left hba.le] using hAB
          · rw [ha_eq, hb_eq]; ext w; simp; tauto
          · rwa [ha_eq, hb_eq]
      · by_cases hlt : b < c
        · refine ⟨b, c, hb, hc, t₀.1, ?_, ?_, ?_⟩
          · simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hBC
          · rw [hb_eq, hc_eq]; ext w; simp; tauto
          · rwa [hb_eq, hc_eq]
        · have hcb : c < b := by omega
          refine ⟨c, b, hc, hb, t₀.1, ?_, ?_, ?_⟩
          · simpa [min_eq_right hcb.le, max_eq_left hcb.le] using hBC
          · rw [hb_eq, hc_eq]; ext w; simp; tauto
          · rwa [hb_eq, hc_eq]
      · by_cases hlt : a < c
        · refine ⟨a, c, ha, hc, t₀.2.1, ?_, ?_, ?_⟩
          · simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hAC
          · rw [ha_eq, hc_eq]; ext w; simp; tauto
          · rwa [ha_eq, hc_eq]
        · have hca : c < a := by omega
          refine ⟨c, a, hc, ha, t₀.2.1, ?_, ?_, ?_⟩
          · simpa [min_eq_right hca.le, max_eq_left hca.le] using hAC
          · rw [ha_eq, hc_eq]; ext w; simp; tauto
          · rwa [ha_eq, hc_eq]

    obtain ⟨i, j, hi, hj, r₀, ⟨hij2, hNotWrap⟩, hSetT0, hΔ_pqr⟩ := hPickPair
    let p := Q[i]'hi
    let q := Q[j]'hj
    let tp : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (p, q, r₀)
    have hHull_tp : triHull2D tp = triHull2D t₀ := by
      dsimp [triHull2D, tp]; rw [hSetT0]

    have hCleanOpen : ∀ x ∈ segment ℝ p q, x ≠ p → x ≠ q → x ∉ polyEdgeSet2D Q := by
      intro x hxSeg hxp hxq hxEdge
      rcases hxSeg with ⟨θ₁, θ₂, hθ₁0, hθ₂0, hθsum, hxeq⟩
      have hθ₁_pos : 0 < θ₁ := by
        rcases eq_or_lt_of_le hθ₁0 with rfl | hpos
        · exfalso; apply hxq; rw [← hxeq]; simp [show θ₂ = 1 by linarith]
        · exact hpos
      have hθ₂_pos : 0 < θ₂ := by
        rcases eq_or_lt_of_le hθ₂0 with rfl | hpos
        · exfalso; apply hxp; rw [← hxeq]; simp [show θ₁ = 1 by linarith]
        · exact hpos
      have hx_hull0 : x ∈ triHull2D t₀ := by
        rw [← hHull_tp]
        exact segment_subset_convexHull (by simp [tp]) (by simp [tp]) ⟨θ₁, θ₂, hθ₁0, hθ₂0, hθsum, hxeq⟩
      have hx_notQ : x ∉ Q := by
        intro hxQ
        have hxV0 : x ∈ ({p, q, r₀} : Set (ℝ × ℝ)) := by
          rw [hSetT0]; exact hPure t₀ ht₀_mem x hxQ hx_hull0
        have hp_in_x : p ∈ ({x} : Set (ℝ × ℝ)) :=
          hPosCombMem tp hΔ_pqr {x} (Set.singleton_subset_iff.mpr hxV0)
            p q θ₁ θ₂ (by simp [tp]) (by simp [tp]) hθ₁_pos hθ₂0 hθsum
            (by rw [hxeq]; exact subset_convexHull ℝ {x} rfl)
        exact hxp (Set.mem_singleton_iff.mp hp_in_x).symm
      rcases Set.mem_iUnion.mp hxEdge with ⟨k, hxk⟩
      let uk := Q[k.val]'k.isLt
      let vk := Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ hMpos)
      have hx_ne_uk : x ≠ uk := fun h => hx_notQ (h ▸ List.getElem_mem _)
      have hx_ne_vk : x ≠ vk := fun h => hx_notQ (h ▸ List.getElem_mem _)
      rcases hxk with ⟨φ₁, φ₂, hφ₁0, hφ₂0, hφsum, hx_uv⟩
      have hφ₁_pos : 0 < φ₁ := by
        rcases eq_or_lt_of_le hφ₁0 with rfl | hpos
        · exfalso; apply hx_ne_vk; rw [← hx_uv]; simp [vk, show φ₂ = 1 by linarith]
        · exact hpos
      have hφ₂_pos : 0 < φ₂ := by
        rcases eq_or_lt_of_le hφ₂0 with rfl | hpos
        · exfalso; apply hx_ne_uk; rw [← hx_uv]; simp [uk, show φ₁ = 1 by linarith]
        · exact hpos
      obtain ⟨tk, htk_mem, hk_edge⟩ := hBdryCov k
      have hΔk : det2D (tk.2.1 - tk.1) (tk.2.2 - tk.1) ≠ 0 := by
        intro h0
        have := (hTrisV tk htk_mem).2.2.2
        rw [h0, mul_zero] at this
        linarith
      have hseg_sub_tk : segment ℝ uk vk ⊆ triHull2D tk := by
        rcases hk_edge with h1 | h2 | h3
        · rw [show segment ℝ uk vk = segment ℝ tk.1 tk.2.1 from h1]
          exact segment_subset_convexHull (by simp) (by simp)
        · rw [show segment ℝ uk vk = segment ℝ tk.2.1 tk.2.2 from h2]
          exact segment_subset_convexHull (by simp) (by simp)
        · rw [show segment ℝ uk vk = segment ℝ tk.2.2 tk.1 from h3]
          exact segment_subset_convexHull (by simp) (by simp)
      have huk_tk : uk ∈ ({tk.1, tk.2.1, tk.2.2} : Set (ℝ × ℝ)) :=
        hPure tk htk_mem uk (List.getElem_mem _) (hseg_sub_tk (left_mem_segment ℝ uk vk))
      have hvk_tk : vk ∈ ({tk.1, tk.2.1, tk.2.2} : Set (ℝ × ℝ)) :=
        hPure tk htk_mem vk (List.getElem_mem _) (hseg_sub_tk (right_mem_segment ℝ uk vk))
      have hx_tk : x ∈ triHull2D tk := hseg_sub_tk ⟨φ₁, φ₂, hφ₁0, hφ₂0, hφsum, hx_uv⟩
      have hx_inter' : x ∈ convexHull ℝ (({t₀.1, t₀.2.1, t₀.2.2} : Set (ℝ × ℝ)) ∩ {tk.1, tk.2.1, tk.2.2}) := by
        rw [← hConf t₀ ht₀_mem tk htk_mem]
        exact ⟨hx_hull0, hx_tk⟩
      have huk_V0 : uk ∈ ({p, q, r₀} : Set (ℝ × ℝ)) := by
        rw [hSetT0]
        exact (hPosCombMem tk hΔk _ Set.inter_subset_right uk vk φ₁ φ₂
          huk_tk hvk_tk hφ₁_pos hφ₂0 hφsum (hx_uv.symm ▸ hx_inter')).1
      have hvk_V0 : vk ∈ ({p, q, r₀} : Set (ℝ × ℝ)) := by
        rw [hSetT0]
        exact (hPosCombMem tk hΔk _ Set.inter_subset_right vk uk φ₂ φ₁
          hvk_tk huk_tk hφ₂_pos hφ₁0 (by linarith)
          (by rw [add_comm (φ₂ • vk), hx_uv]; exact hx_inter')).1
      have hx_ch_pq : x ∈ convexHull ℝ ({p, q} : Set (ℝ × ℝ)) := by
        rw [convexHull_pair]
        exact ⟨θ₁, θ₂, hθ₁0, hθ₂0, hθsum, hxeq⟩
      have huk_pq : uk ∈ ({p, q} : Set (ℝ × ℝ)) :=
        hPosCombMem tp hΔ_pqr {p, q} (fun z hz => by rcases hz with rfl | rfl <;> simp [tp])
          uk vk φ₁ φ₂ huk_V0 hvk_V0 hφ₁_pos hφ₂0 hφsum (hx_uv.symm ▸ hx_ch_pq)
      have hvk_pq : vk ∈ ({p, q} : Set (ℝ × ℝ)) :=
        hPosCombMem tp hΔ_pqr {p, q} (fun z hz => by rcases hz with rfl | rfl <;> simp [tp])
          vk uk φ₂ φ₁ hvk_V0 huk_V0 hφ₂_pos hφ₁0 (by linarith)
          (by rw [add_comm (φ₂ • vk), hx_uv]; exact hx_ch_pq)
      have huk_ne_vk : uk ≠ vk := hSimp.2.1 k
      have hm_k1 := hMod2M Q.length (k.val + 1) hMpos (by have := k.isLt; omega)
      rcases huk_pq with huk_p | huk_q <;> rcases hvk_pq with hvk_p | hvk_q
      · exact huk_ne_vk (huk_p.trans hvk_p.symm)
      · have hk_i : k.val = i := (List.Nodup.getElem_inj_iff hNodupQ).mp huk_p
        have hk1_j : (k.val + 1) % Q.length = j := (List.Nodup.getElem_inj_iff hNodupQ).mp hvk_q
        omega
      · have hk_j : k.val = j := (List.Nodup.getElem_inj_iff hNodupQ).mp huk_q
        have hk1_i : (k.val + 1) % Q.length = i := (List.Nodup.getElem_inj_iff hNodupQ).mp hvk_p
        omega
      · exact huk_ne_vk (huk_q.trans hvk_q.symm)

    have hCleanSub : segment ℝ p q ∩ polyEdgeSet2D Q ⊆ ({p, q} : Set (ℝ × ℝ)) := by
      rintro x ⟨hxSeg, hxEdge⟩
      by_cases hxp : x = p
      · exact Or.inl hxp
      · by_cases hxq : x = q
        · exact Or.inr hxq
        · exact (hCleanOpen x hxSeg hxp hxq hxEdge).elim

    have hChordWRay : ∀ x ∈ segment ℝ p q, x ≠ p → x ≠ q → wRay Q x = ε := by
      intro x hxSeg hxp hxq
      have hxNotE : x ∉ polyEdgeSet2D Q := hCleanOpen x hxSeg hxp hxq
      have hxHull0 : x ∈ triHull2D t₀ := by
        rw [← hHull_tp]
        exact segment_subset_convexHull (by simp [tp]) (by simp [tp]) hxSeg
      exact (hOffEdge x hxNotE).1.mp (Set.mem_iUnion₂.mpr ⟨t₀, ht₀_mem, hxHull0⟩)

    refine ⟨i, j, hi, hj, hij2, hNotWrap, ?_⟩
    set Q₁ := (Q.drop i).take (j - i + 1)
    set Q₂ := Q.drop j ++ Q.take (i + 1)
    have hLen1 : Q₁.length = j - i + 1 := by simp [Q₁]; omega
    have hLen2 : Q₂.length = Q.length - (j - i) + 1 := by simp [Q₂]; omega

    have hQ1_get : ∀ r : ℕ, ∀ hr : r < Q₁.length,
        Q₁[r]'hr = Q[(i + r) % Q.length]'(Nat.mod_lt _ hMpos) := by
      intro r hr
      have hir_lt : i + r < Q.length := by omega
      simp only [Q₁, List.getElem_take, List.getElem_drop]
      exact hGetEq Q _ _ (Nat.mod_eq_of_lt hir_lt).symm

    have hQ2_get : ∀ r : ℕ, ∀ hr : r < Q₂.length,
        Q₂[r]'hr = Q[(j + r) % Q.length]'(Nat.mod_lt _ hMpos) := by
      intro r hr
      dsimp only [Q₂]
      by_cases hleft : r < (Q.drop j).length
      · rw [List.getElem_append_left hleft, List.getElem_drop]
        have hjr_lt : j + r < Q.length := by simp at hleft; omega
        exact hGetEq Q _ _ (Nat.mod_eq_of_lt hjr_lt).symm
      · rw [List.getElem_append_right (Nat.le_of_not_lt hleft), List.getElem_take]
        have hlen_drop : (Q.drop j).length = Q.length - j := by simp
        have hsub_lt : r - (Q.length - j) < Q.length := by omega
        refine hGetEq Q _ _ ?_
        rw [hlen_drop]
        conv_rhs => rw [show j + r = (r - (Q.length - j)) + Q.length by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]

    have hb1_eq : (i + ((j - i + 1) - 1)) % Q.length = j := by
      rw [show i + ((j - i + 1) - 1) = j by omega, Nat.mod_eq_of_lt hj]
    have hb2_eq : (j + ((Q.length - (j - i) + 1) - 1)) % Q.length = i := by
      rw [show j + ((Q.length - (j - i) + 1) - 1) = i + Q.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]

    have hClean1 : segment ℝ
          (Q[(i + ((j - i + 1) - 1)) % Q.length]'(Nat.mod_lt _ hMpos)) (Q[i]'hi) ∩ polyEdgeSet2D Q ⊆
        ({Q[i]'hi, Q[(i + ((j - i + 1) - 1)) % Q.length]'(Nat.mod_lt _ hMpos)} : Set (ℝ × ℝ)) := by
      have hq_eq : Q[(i + ((j - i + 1) - 1)) % Q.length]'(Nat.mod_lt _ hMpos) = q :=
        hGetEq Q _ hj hb1_eq
      rw [hq_eq, segment_symm ℝ q p]
      exact hCleanSub

    have hClean2 : segment ℝ
          (Q[(j + ((Q.length - (j - i) + 1) - 1)) % Q.length]'(Nat.mod_lt _ hMpos)) (Q[j]'hj) ∩
          polyEdgeSet2D Q ⊆
        ({Q[j]'hj, Q[(j + ((Q.length - (j - i) + 1) - 1)) % Q.length]'(Nat.mod_lt _ hMpos)} :
          Set (ℝ × ℝ)) := by
      have hp_eq : Q[(j + ((Q.length - (j - i) + 1) - 1)) % Q.length]'(Nat.mod_lt _ hMpos) = p :=
        hGetEq Q _ hi hb2_eq
      rw [hp_eq]
      intro x hx
      rcases hCleanSub hx with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2

    obtain ⟨hNodup1, hSimp1⟩ :=
      hArcSimple Q Q₁ i (j - i + 1) hSimp hNodupQ hM4 (by omega) (by omega) hi hLen1 hQ1_get hClean1
    obtain ⟨hNodup2, hSimp2⟩ :=
      hArcSimple Q Q₂ j (Q.length - (j - i) + 1) hSimp hNodupQ hM4 (by omega) (by omega) hj hLen2
        hQ2_get hClean2

    have hMemQ1_iff : ∀ u : ℝ × ℝ,
        u ∈ Q₁ ↔ ∃ k : ℕ, ∃ hk : k < Q.length, i ≤ k ∧ k ≤ j ∧ u = Q[k]'hk := by
      intro u
      rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨r, hr, rfl⟩
        refine ⟨i + r, by omega, by omega, by omega, ?_⟩
        rw [hQ1_get r hr]
        exact hGetEq Q _ _ (Nat.mod_eq_of_lt (by omega))
      · rintro ⟨k, hk, hik, hkj, rfl⟩
        refine ⟨k - i, by omega, ?_⟩
        rw [hQ1_get (k - i) (by omega)]
        exact hGetEq Q _ hk (by rw [show i + (k - i) = k by omega, Nat.mod_eq_of_lt hk])

    have hMemQ2_iff : ∀ u : ℝ × ℝ,
        u ∈ Q₂ ↔ ∃ k : ℕ, ∃ hk : k < Q.length, (k ≤ i ∨ j ≤ k) ∧ u = Q[k]'hk := by
      intro u
      rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨r, hr, rfl⟩
        let k := (j + r) % Q.length
        have hm := hMod2M Q.length (j + r) hMpos (by omega)
        refine ⟨k, Nat.mod_lt _ hMpos, by dsimp [k]; omega, hQ2_get r hr⟩
      · rintro ⟨k, hk, hki_jk, rfl⟩
        rcases hki_jk with hki | hjk
        · refine ⟨Q.length - j + k, by omega, ?_⟩
          rw [hQ2_get (Q.length - j + k) (by omega)]
          refine hGetEq Q _ hk ?_
          rw [show j + (Q.length - j + k) = k + Q.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · refine ⟨k - j, by omega, ?_⟩
          rw [hQ2_get (k - j) (by omega)]
          refine hGetEq Q _ hk ?_
          rw [show j + (k - j) = k by omega, Nat.mod_eq_of_lt hk]

    have hVertUnion : ∀ u : ℝ × ℝ, u ∈ Q₁ ∨ u ∈ Q₂ ↔ u ∈ Q := by
      intro u
      rw [hMemQ1_iff, hMemQ2_iff, List.mem_iff_getElem]
      constructor
      · rintro (⟨k, hk, _, _, rfl⟩ | ⟨k, hk, _, rfl⟩) <;> exact ⟨k, hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        by_cases h : i ≤ k ∧ k ≤ j
        · exact Or.inl ⟨k, hk, h.1, h.2, rfl⟩
        · exact Or.inr ⟨k, hk, by omega, rfl⟩

    have hVertInter : ∀ u : ℝ × ℝ, u ∈ Q₁ ∧ u ∈ Q₂ ↔ u = p ∨ u = q := by
      intro u
      rw [hMemQ1_iff, hMemQ2_iff]
      constructor
      · rintro ⟨⟨k₁, hk₁, hi1, hj1, rfl⟩, ⟨k₂, hk₂, h2, hEq⟩⟩
        have hk12 : k₁ = k₂ := (List.Nodup.getElem_inj_iff hNodupQ).mp hEq
        subst hk12
        have hij_or : k₁ = i ∨ k₁ = j := by omega
        rcases hij_or with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨⟨i, hi, le_rfl, by omega, rfl⟩, ⟨i, hi, Or.inl le_rfl, rfl⟩⟩
        · exact ⟨⟨j, hj, by omega, le_rfl, rfl⟩, ⟨j, hj, Or.inr le_rfl, rfl⟩⟩

    have hDirQ1_lt : ∀ r : ℕ, ∀ hr : r < j - i,
        (Q₁[r]'(by omega), Q₁[(r + 1) % Q₁.length]'(Nat.mod_lt _ (by omega))) =
          (Q[i + r]'(by omega), Q[(i + r + 1) % Q.length]'(Nat.mod_lt _ hMpos)) := by
      intro r hr
      have hr1 : (r + 1) % Q₁.length = r + 1 := Nat.mod_eq_of_lt (by omega)
      refine Prod.ext ?_ ?_
      · rw [hQ1_get r (by omega)]
        exact hGetEq Q _ _ (Nat.mod_eq_of_lt (by omega))
      · rw [hGetEq Q₁ _ (by omega) hr1, hQ1_get (r + 1) (by omega)]
        exact hGetEq Q _ _ (by rw [Nat.add_assoc])

    have hDirQ1_last :
        (Q₁[j - i]'(by omega), Q₁[(j - i + 1) % Q₁.length]'(Nat.mod_lt _ (by omega))) = (q, p) := by
      have hr1 : (j - i + 1) % Q₁.length = 0 := by rw [hLen1, Nat.mod_self]
      refine Prod.ext ?_ ?_
      · rw [hQ1_get (j - i) (by omega)]
        exact hGetEq Q _ hj (by rw [show i + (j - i) = j by omega, Nat.mod_eq_of_lt hj])
      · rw [hGetEq Q₁ _ (by omega) hr1, hQ1_get 0 (by omega)]
        exact hGetEq Q _ hi (by rw [Nat.add_zero, Nat.mod_eq_of_lt hi])

    have hDirQ2_lt : ∀ r : ℕ, ∀ hr : r < Q.length - (j - i),
        (Q₂[r]'(by omega), Q₂[(r + 1) % Q₂.length]'(Nat.mod_lt _ (by omega))) =
          (Q[(j + r) % Q.length]'(Nat.mod_lt _ hMpos),
           Q[((j + r) % Q.length + 1) % Q.length]'(Nat.mod_lt _ hMpos)) := by
      intro r hr
      have hr1 : (r + 1) % Q₂.length = r + 1 := Nat.mod_eq_of_lt (by omega)
      refine Prod.ext ?_ ?_
      · exact hQ2_get r (by omega)
      · rw [hGetEq Q₂ _ (by omega) hr1, hQ2_get (r + 1) (by omega)]
        exact hGetEq Q _ _ (by rw [Nat.mod_add_mod, Nat.add_assoc])

    have hDirQ2_last :
        (Q₂[Q.length - (j - i)]'(by omega),
         Q₂[(Q.length - (j - i) + 1) % Q₂.length]'(Nat.mod_lt _ (by omega))) = (p, q) := by
      have hr1 : (Q.length - (j - i) + 1) % Q₂.length = 0 := by rw [hLen2, Nat.mod_self]
      refine Prod.ext ?_ ?_
      · rw [hQ2_get (Q.length - (j - i)) (by omega)]
        exact hGetEq Q _ hi (by
          rw [show j + (Q.length - (j - i)) = i + Q.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi])
      · rw [hGetEq Q₂ _ (by omega) hr1, hQ2_get 0 (by omega)]
        exact hGetEq Q _ hj (by rw [Nat.add_zero, Nat.mod_eq_of_lt hj])

    have hEdgeQ1_iff : ∀ x : ℝ × ℝ, x ∈ polyEdgeSet2D Q₁ ↔
        (∃ k : ℕ, ∃ hk : k < Q.length, i ≤ k ∧ k < j ∧
          x ∈ segment ℝ (Q[k]'hk) (Q[(k + 1) % Q.length]'(Nat.mod_lt _ hMpos))) ∨
        x ∈ segment ℝ p q := by
      intro x
      unfold polyEdgeSet2D
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨r, hxr⟩
        by_cases hlt : r.val < j - i
        · have hpair := hDirQ1_lt r.val hlt
          have h1 := congrArg Prod.fst hpair
          have h2 := congrArg Prod.snd hpair
          dsimp only at h1 h2
          rw [h1, h2] at hxr
          exact Or.inl ⟨i + r.val, by omega, by omega, by omega, hxr⟩
        · have hr_eq : r.val = j - i := by have := r.isLt; omega
          have hxr' : x ∈ segment ℝ (Q₁[j - i]'(by omega))
              (Q₁[(j - i + 1) % Q₁.length]'(Nat.mod_lt _ (by omega))) := by
            rwa [hSegGetEq Q₁ _ _ (by omega) (Nat.mod_lt (j - i + 1) (by omega)) hr_eq (by rw [hr_eq])] at hxr
          have h1 := congrArg Prod.fst hDirQ1_last
          have h2 := congrArg Prod.snd hDirQ1_last
          dsimp only at h1 h2
          rw [h1, h2, segment_symm ℝ q p] at hxr'
          exact Or.inr hxr'
      · rintro (⟨k, hk, hik, hkj, hxk⟩ | hxpq)
        · refine ⟨⟨k - i, by omega⟩, ?_⟩
          have hpair := hDirQ1_lt (k - i) (by omega)
          have h1 := congrArg Prod.fst hpair
          have h2 := congrArg Prod.snd hpair
          dsimp only at h1 h2
          rw [h1, h2]
          rwa [hSegGetEq Q _ _ hk (Nat.mod_lt (k + 1) hMpos) (by omega) (by congr 1; omega)]
        · refine ⟨⟨j - i, by omega⟩, ?_⟩
          have h1 := congrArg Prod.fst hDirQ1_last
          have h2 := congrArg Prod.snd hDirQ1_last
          dsimp only at h1 h2
          rw [h1, h2, segment_symm ℝ q p]
          exact hxpq

    have hEdgeQ2_iff : ∀ x : ℝ × ℝ, x ∈ polyEdgeSet2D Q₂ ↔
        (∃ k : ℕ, ∃ hk : k < Q.length, (k < i ∨ j ≤ k) ∧
          x ∈ segment ℝ (Q[k]'hk) (Q[(k + 1) % Q.length]'(Nat.mod_lt _ hMpos))) ∨
        x ∈ segment ℝ p q := by
      intro x
      unfold polyEdgeSet2D
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨r, hxr⟩
        by_cases hlt : r.val < Q.length - (j - i)
        · have hpair := hDirQ2_lt r.val hlt
          have h1 := congrArg Prod.fst hpair
          have h2 := congrArg Prod.snd hpair
          dsimp only at h1 h2
          rw [h1, h2] at hxr
          have hm := hMod2M Q.length (j + r.val) hMpos (by omega)
          exact Or.inl ⟨(j + r.val) % Q.length, Nat.mod_lt _ hMpos, by omega, hxr⟩
        · have hr_eq : r.val = Q.length - (j - i) := by have := r.isLt; omega
          have hxr' : x ∈ segment ℝ (Q₂[Q.length - (j - i)]'(by omega))
              (Q₂[(Q.length - (j - i) + 1) % Q₂.length]'(Nat.mod_lt _ (by omega))) := by
            rwa [hSegGetEq Q₂ _ _ (by omega) (Nat.mod_lt (Q.length - (j - i) + 1) (by omega)) hr_eq (by rw [hr_eq])] at hxr
          have h1 := congrArg Prod.fst hDirQ2_last
          have h2 := congrArg Prod.snd hDirQ2_last
          dsimp only at h1 h2
          rw [h1, h2] at hxr'
          exact Or.inr hxr'
      · rintro (⟨k, hk, hki_jk, hxk⟩ | hxpq)
        · have hex_r : ∃ r : ℕ, r < Q.length - (j - i) ∧ (j + r) % Q.length = k := by
            rcases hki_jk with hki | hjk
            · refine ⟨Q.length - j + k, by omega, ?_⟩
              rw [show j + (Q.length - j + k) = k + Q.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hk]
            · refine ⟨k - j, by omega, ?_⟩
              rw [show j + (k - j) = k by omega, Nat.mod_eq_of_lt hk]
          obtain ⟨r, hr_lt, hr_mod⟩ := hex_r
          refine ⟨⟨r, by omega⟩, ?_⟩
          have hpair := hDirQ2_lt r hr_lt
          have h1 := congrArg Prod.fst hpair
          have h2 := congrArg Prod.snd hpair
          dsimp only at h1 h2
          rw [h1, h2]
          rwa [hSegGetEq Q _ _ hk (Nat.mod_lt (k + 1) hMpos) hr_mod (by rw [hr_mod])]
        · refine ⟨⟨Q.length - (j - i), by omega⟩, ?_⟩
          have h1 := congrArg Prod.fst hDirQ2_last
          have h2 := congrArg Prod.snd hDirQ2_last
          dsimp only at h1 h2
          rw [h1, h2]
          exact hxpq

    have hEdgeUnion : polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂ = polyEdgeSet2D Q ∪ segment ℝ p q := by
      ext x
      rw [Set.mem_union, Set.mem_union, hEdgeQ1_iff, hEdgeQ2_iff]
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ((⟨k, hk, _, _, hxk⟩ | hxpq) | (⟨k, hk, _, hxk⟩ | hxpq))
        · exact Or.inl ⟨⟨k, hk⟩, hxk⟩
        · exact Or.inr hxpq
        · exact Or.inl ⟨⟨k, hk⟩, hxk⟩
        · exact Or.inr hxpq
      · rintro (⟨k, hxk⟩ | hxpq)
        · by_cases h : i ≤ k.val ∧ k.val < j
          · exact Or.inl (Or.inl ⟨k.val, k.isLt, h.1, h.2, hxk⟩)
          · exact Or.inr (Or.inl ⟨k.val, k.isLt, by omega, hxk⟩)
        · exact Or.inl (Or.inr hxpq)

    have hEdgeInter : polyEdgeSet2D Q₁ ∩ polyEdgeSet2D Q₂ = segment ℝ p q := by
      ext x
      rw [Set.mem_inter_iff, hEdgeQ1_iff, hEdgeQ2_iff]
      constructor
      · rintro ⟨(⟨k₁, hk₁, hi1, hj1, hx1⟩ | hxpq), (⟨k₂, hk₂, h2, hx2⟩ | hxpq)⟩
        · by_cases hadj1 : (k₁ + 1) % Q.length = k₂
          · have hk1_mod : (k₁ + 1) % Q.length = k₁ + 1 := Nat.mod_eq_of_lt (by omega)
            have hk2_j : k₂ = j := by omega
            have hnext : (k₂ + 1) % Q.length = (k₁ + 2) % Q.length := by
              rw [← hadj1, Nat.mod_add_mod]
            have hx2' : x ∈ segment ℝ (Q[(k₁ + 1) % Q.length]'(Nat.mod_lt _ hMpos))
                (Q[(k₁ + 2) % Q.length]'(Nat.mod_lt _ hMpos)) := by
              rwa [hSegGetEq Q hk₂ _ (Nat.mod_lt (k₁ + 1) hMpos) (Nat.mod_lt (k₁ + 2) hMpos) hadj1.symm hnext] at hx2
            have hEq := Set.mem_singleton_iff.mp (hSimp.2.2.1 ⟨k₁, hk₁⟩ ⟨hx1, hx2'⟩)
            rw [hEq, hGetEq Q _ hj (hadj1.trans hk2_j)]
            exact right_mem_segment ℝ p q
          · by_cases hadj2 : (k₂ + 1) % Q.length = k₁
            · have hm2 := hMod2M Q.length (k₂ + 1) hMpos (by omega)
              have hk1_i : k₁ = i := by omega
              have hnext : (k₁ + 1) % Q.length = (k₂ + 2) % Q.length := by
                rw [← hadj2, Nat.mod_add_mod]
              have hx1' : x ∈ segment ℝ (Q[(k₂ + 1) % Q.length]'(Nat.mod_lt _ hMpos))
                  (Q[(k₂ + 2) % Q.length]'(Nat.mod_lt _ hMpos)) := by
                rwa [hSegGetEq Q hk₁ _ (Nat.mod_lt (k₂ + 1) hMpos) (Nat.mod_lt (k₂ + 2) hMpos) hadj2.symm hnext] at hx1
              have hEq := Set.mem_singleton_iff.mp (hSimp.2.2.1 ⟨k₂, hk₂⟩ ⟨hx2, hx1'⟩)
              rw [hEq, hGetEq Q _ hi (hadj2.trans hk1_i)]
              exact left_mem_segment ℝ p q
            · exfalso
              have hne_k : (⟨k₁, hk₁⟩ : Fin Q.length).val ≠ (⟨k₂, hk₂⟩ : Fin Q.length).val := by
                dsimp only; omega
              have hDisj := hSimp.2.2.2 ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hne_k hadj1 hadj2
              exact Set.disjoint_left.mp hDisj hx1 hx2
        · exact hxpq
        · exact hxpq
        · exact hxpq
      · intro hxpq
        exact ⟨Or.inr hxpq, Or.inr hxpq⟩

    have hDirNodup : ∀ P : List (ℝ × ℝ), P.Nodup → (polyDirEdges P).Nodup := by
      intro P hNP
      unfold polyDirEdges
      refine (List.nodup_finRange P.length).map ?_
      intro u v hEq
      have hfst : P[u.val]'u.isLt = P[v.val]'v.isLt := congrArg Prod.fst hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hNP).mp hfst)

    have hMemQP_Q1 : (q, p) ∈ polyDirEdges Q₁ := by
      unfold polyDirEdges
      exact List.mem_map.mpr ⟨⟨j - i, by omega⟩, List.mem_finRange _, hDirQ1_last⟩

    have hMemPQ_Q2 : (p, q) ∈ polyDirEdges Q₂ := by
      unfold polyDirEdges
      exact List.mem_map.mpr ⟨⟨Q.length - (j - i), by omega⟩, List.mem_finRange _, hDirQ2_last⟩

    let A₁ := (polyDirEdges Q₁).erase (q, p)
    let A₂ := (polyDirEdges Q₂).erase (p, q)

    have hMemA1_iff : ∀ e : (ℝ × ℝ) × (ℝ × ℝ), e ∈ A₁ ↔
        ∃ k : ℕ, ∃ hk : k < Q.length, i ≤ k ∧ k < j ∧
          e = (Q[k]'hk, Q[(k + 1) % Q.length]'(Nat.mod_lt _ hMpos)) := by
      intro e
      rw [List.Nodup.mem_erase_iff (hDirNodup Q₁ hNodup1)]
      unfold polyDirEdges
      rw [List.mem_map]
      constructor
      · rintro ⟨hne, r, _, rfl⟩
        by_cases hlt : r.val < j - i
        · exact ⟨i + r.val, by omega, by omega, by omega, hDirQ1_lt r.val hlt⟩
        · exfalso
          have hr_eq : r.val = j - i := by have := r.isLt; omega
          apply hne
          rw [← hDirQ1_last]
          exact Prod.ext (hGetEq Q₁ _ _ hr_eq) (hGetEq Q₁ _ _ (by rw [hr_eq]))
      · rintro ⟨k, hk, hik, hkj, rfl⟩
        refine ⟨?_, ⟨k - i, by omega⟩, List.mem_finRange _, ?_⟩
        · intro hEq
          have hfst : Q[k]'hk = q := congrArg Prod.fst hEq
          have := (List.Nodup.getElem_inj_iff hNodupQ).mp hfst
          omega
        · rw [hDirQ1_lt (k - i) (by omega)]
          exact Prod.ext (hGetEq Q _ hk (by omega))
            (hGetEq Q _ _ (by congr 1; omega))

    have hMemA2_iff : ∀ e : (ℝ × ℝ) × (ℝ × ℝ), e ∈ A₂ ↔
        ∃ k : ℕ, ∃ hk : k < Q.length, (k < i ∨ j ≤ k) ∧
          e = (Q[k]'hk, Q[(k + 1) % Q.length]'(Nat.mod_lt _ hMpos)) := by
      intro e
      rw [List.Nodup.mem_erase_iff (hDirNodup Q₂ hNodup2)]
      unfold polyDirEdges
      rw [List.mem_map]
      constructor
      · rintro ⟨hne, r, _, rfl⟩
        by_cases hlt : r.val < Q.length - (j - i)
        · have hm := hMod2M Q.length (j + r.val) hMpos (by omega)
          exact ⟨(j + r.val) % Q.length, Nat.mod_lt _ hMpos, by omega, hDirQ2_lt r.val hlt⟩
        · exfalso
          have hr_eq : r.val = Q.length - (j - i) := by have := r.isLt; omega
          apply hne
          rw [← hDirQ2_last]
          exact Prod.ext (hGetEq Q₂ _ _ hr_eq) (hGetEq Q₂ _ _ (by rw [hr_eq]))
      · rintro ⟨k, hk, hki_jk, rfl⟩
        have hex_r : ∃ r : ℕ, r < Q.length - (j - i) ∧ (j + r) % Q.length = k := by
          rcases hki_jk with hki | hjk
          · refine ⟨Q.length - j + k, by omega, ?_⟩
            rw [show j + (Q.length - j + k) = k + Q.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hk]
          · refine ⟨k - j, by omega, ?_⟩
            rw [show j + (k - j) = k by omega, Nat.mod_eq_of_lt hk]
        obtain ⟨r, hr_lt, hr_mod⟩ := hex_r
        refine ⟨?_, ⟨r, by omega⟩, List.mem_finRange _, ?_⟩
        · intro hEq
          have hfst : Q[k]'hk = p := congrArg Prod.fst hEq
          have := (List.Nodup.getElem_inj_iff hNodupQ).mp hfst
          omega
        · rw [hDirQ2_lt r hr_lt]
          exact Prod.ext (hGetEq Q _ hk hr_mod)
            (hGetEq Q _ _ (by rw [hr_mod]))

    have hNodupApp : (A₁ ++ A₂).Nodup := by
      refine List.Nodup.append ((hDirNodup Q₁ hNodup1).erase _) ((hDirNodup Q₂ hNodup2).erase _) ?_
      intro e he1 he2
      obtain ⟨k₁, hk₁, hi1, hj1, rfl⟩ := (hMemA1_iff e).mp he1
      obtain ⟨k₂, hk₂, h2, hEq⟩ := (hMemA2_iff _).mp he2
      have hk12 : k₁ = k₂ := (List.Nodup.getElem_inj_iff hNodupQ).mp (congrArg Prod.fst hEq)
      omega

    have hPerm2D : (A₁ ++ A₂).Perm (polyDirEdges Q) := by
      refine (List.perm_ext_iff_of_nodup hNodupApp (hDirNodup Q hNodupQ)).mpr (fun e => ?_)
      rw [List.mem_append, hMemA1_iff, hMemA2_iff]
      unfold polyDirEdges
      rw [List.mem_map]
      constructor
      · rintro (⟨k, hk, _, _, rfl⟩ | ⟨k, hk, _, rfl⟩)
        · exact ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
        · exact ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
      · rintro ⟨k, _, rfl⟩
        by_cases h : i ≤ k.val ∧ k.val < j
        · exact Or.inl ⟨k.val, k.isLt, h.1, h.2, rfl⟩
        · exact Or.inr ⟨k.val, k.isLt, by omega, rfl⟩

    have hwRay_sum : ∀ x : ℝ × ℝ, wRay Q₁ x + wRay Q₂ x = wRay Q x := by
      intro x
      let g : (ℝ × ℝ) × (ℝ × ℝ) → ℤ := fun e => edgeCrossInt e.1 e.2 x
      have hw_eq : ∀ P : List (ℝ × ℝ), wRay P x = ((polyDirEdges P).map g).sum := by
        intro P; simp [wRay, polyDirEdges, g, List.map_map, Function.comp_def]
      have h1 : ((polyDirEdges Q₁).map g).sum = g (q, p) + (A₁.map g).sum := by
        have hp1 := (List.perm_cons_erase hMemQP_Q1).map g
        simpa using hp1.sum_eq
      have h2 : ((polyDirEdges Q₂).map g).sum = g (p, q) + (A₂.map g).sum := by
        have hp2 := (List.perm_cons_erase hMemPQ_Q2).map g
        simpa using hp2.sum_eq
      have h12 : (A₁.map g).sum + (A₂.map g).sum = ((polyDirEdges Q).map g).sum := by
        have hp12 := (hPerm2D.map g).sum_eq
        simpa [List.map_append, List.sum_append] using hp12
      have hskew : g (q, p) = -g (p, q) := _hWind.1 p q x
      rw [hw_eq Q₁, hw_eq Q₂, hw_eq Q, h1, h2, hskew]
      linarith

    obtain ⟨hOpenI1, hClos1, ε₁, hε₁_or, hOff1⟩ := hJordanTop Q₁ hSimp1
    obtain ⟨hOpenI2, hClos2, ε₂, hε₂_or, hOff2⟩ := hJordanTop Q₂ hSimp2

    have hpq_ne : p ≠ q := by
      intro hEq
      have := (List.Nodup.getElem_inj_iff hNodupQ).mp hEq
      omega
    let mid : ℝ × ℝ := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
    have hmid_seg : mid ∈ segment ℝ p q :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hmid_ne_p : mid ≠ p := by
      intro hEq
      apply hpq_ne
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      dsimp [mid] at h1 h2
      ext <;> linarith
    have hmid_ne_q : mid ≠ q := by
      intro hEq
      apply hpq_ne
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      dsimp [mid] at h1 h2
      ext <;> linarith
    have hmid_notE : mid ∉ polyEdgeSet2D Q := hCleanOpen mid hmid_seg hmid_ne_p hmid_ne_q
    have hmid_w : wRay Q mid = ε := hChordWRay mid hmid_seg hmid_ne_p hmid_ne_q

    obtain ⟨r_Q, hr_Q, hBallSub⟩ :=
      Metric.isOpen_iff.mp (hClosedEdges Q).isOpen_compl mid hmid_notE
    have hBallDisj : Disjoint (Metric.ball mid r_Q) (polyEdgeSet2D Q) :=
      Set.disjoint_left.mpr (fun z hz => hBallSub hz)
    have hBallW : ∀ y ∈ Metric.ball mid r_Q, wRay Q y = ε := by
      intro y hy
      rw [_hWind.2.2.1 Q hSimp.1 (Metric.ball mid r_Q) (convex_ball mid r_Q).isPreconnected
        hBallDisj y hy mid (Metric.mem_ball_self hr_Q), hmid_w]

    let idx₂ : Fin Q₂.length := ⟨Q.length - (j - i), by omega⟩
    have hidx₂_a : Q₂[idx₂.val]'idx₂.isLt = p := congrArg Prod.fst hDirQ2_last
    have hidx₂_b : Q₂[(idx₂.val + 1) % Q₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx₂.isLt)) = q :=
      congrArg Prod.snd hDirQ2_last

    obtain ⟨δ₀, hδ₀_pos, hJumpSpec⟩ := _hWind.2.2.2.1 Q₂ hSimp2 idx₂
    let nL : ℝ × ℝ := (-(q.2 - p.2), q.1 - p.1)
    let δ : ℝ := min (δ₀ / 2) (r_Q / (2 * (‖nL‖ + 1)))
    have hdenom_nL : 0 < 2 * (‖nL‖ + 1) := by positivity
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hr_Q hdenom_nL)
    have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_norm_lt : δ * ‖nL‖ < r_Q := by
      have hle : δ * ‖nL‖ ≤ (r_Q / (2 * (‖nL‖ + 1))) * ‖nL‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      have hlt : (r_Q / (2 * (‖nL‖ + 1))) * ‖nL‖ < r_Q := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom_nL]
        nlinarith [norm_nonneg nL]
      exact lt_of_le_of_lt hle hlt

    let x_plus : ℝ × ℝ := mid + δ • nL
    let x_minus : ℝ × ℝ := mid - δ • nL
    have hx_plus_ball : x_plus ∈ Metric.ball mid r_Q := by
      rw [Metric.mem_ball, dist_eq_norm, show x_plus - mid = δ • nL by dsimp [x_plus]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      exact hδ_norm_lt
    have hx_minus_ball : x_minus ∈ Metric.ball mid r_Q := by
      rw [Metric.mem_ball, dist_eq_norm, show x_minus - mid = -(δ • nL) by dsimp [x_minus]; abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      exact hδ_norm_lt

    have hJump_at_δ := hJumpSpec δ hδ_pos hδ_lt
    have hxp_notE2 : x_plus ∉ polyEdgeSet2D Q₂ := by
      dsimp only [x_plus, mid, nL]; simpa only [hidx₂_a, hidx₂_b] using hJump_at_δ.1
    have hxm_notE2 : x_minus ∉ polyEdgeSet2D Q₂ := by
      dsimp only [x_minus, mid, nL]; simpa only [hidx₂_a, hidx₂_b] using hJump_at_δ.2.1
    have hJump2 : wRay Q₂ x_plus - wRay Q₂ x_minus = 1 := by
      dsimp only [x_plus, x_minus, mid, nL]; simpa only [hidx₂_a, hidx₂_b] using hJump_at_δ.2.2

    have hxp_notE : x_plus ∉ polyEdgeSet2D Q := hBallSub hx_plus_ball
    have hxm_notE : x_minus ∉ polyEdgeSet2D Q := hBallSub hx_minus_ball
    have hSubE1 : polyEdgeSet2D Q₁ ⊆ polyEdgeSet2D Q ∪ polyEdgeSet2D Q₂ := by
      intro z hz
      have hzU : z ∈ polyEdgeSet2D Q ∪ segment ℝ p q := by
        rw [← hEdgeUnion]; exact Or.inl hz
      rcases hzU with hzQ | hzS
      · exact Or.inl hzQ
      · rw [← hEdgeInter] at hzS; exact Or.inr hzS.2
    have hxp_notE1 : x_plus ∉ polyEdgeSet2D Q₁ :=
      fun h => (hSubE1 h).elim hxp_notE hxp_notE2
    have hxm_notE1 : x_minus ∉ polyEdgeSet2D Q₁ :=
      fun h => (hSubE1 h).elim hxm_notE hxm_notE2

    have hε_align : ε₁ = ε ∧ ε₂ = ε := by
      have h1p := hOff1 x_plus hxp_notE1
      have h1m := hOff1 x_minus hxm_notE1
      have h2p := hOff2 x_plus hxp_notE2
      have h2m := hOff2 x_minus hxm_notE2
      have hap : wRay Q₁ x_plus + wRay Q₂ x_plus = ε :=
        (hwRay_sum x_plus).trans (hBallW x_plus hx_plus_ball)
      have ham : wRay Q₁ x_minus + wRay Q₂ x_minus = ε :=
        (hwRay_sum x_minus).trans (hBallW x_minus hx_minus_ball)
      omega

    obtain ⟨rfl, rfl⟩ := hε_align

    have hSegSubJ : segment ℝ p q ⊆ polyEdgeSet2D Q ∪ {x : ℝ × ℝ | wRay Q x ≠ 0} := by
      intro x hxS
      by_cases hxp : x = p
      · left; rw [hxp]
        exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, left_mem_segment ℝ _ _⟩
      · by_cases hxq : x = q
        · left; rw [hxq]
          exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, left_mem_segment ℝ _ _⟩
        · right; rw [Set.mem_ofPred_eq, hChordWRay x hxS hxp hxq]
          exact hε_ne

    let I₁ : Set (ℝ × ℝ) := {x : ℝ × ℝ | x ∉ polyEdgeSet2D Q₁ ∧ wRay Q₁ x ≠ 0}
    let I₂ : Set (ℝ × ℝ) := {x : ℝ × ℝ | x ∉ polyEdgeSet2D Q₂ ∧ wRay Q₂ x ≠ 0}
    have hDisjI : Disjoint I₁ I₂ := by
      rw [Set.disjoint_left]
      rintro x ⟨hxE1, hxW1⟩ ⟨hxE2, hxW2⟩
      have hxNotU : x ∉ polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂ :=
        fun h => h.elim hxE1 hxE2
      rw [hEdgeUnion] at hxNotU
      have hxNotE : x ∉ polyEdgeSet2D Q := fun h => hxNotU (Or.inl h)
      have h1 := hOff1 x hxE1
      have h2 := hOff2 x hxE2
      have h0 := (hOffEdge x hxNotE).2
      have hsum := hwRay_sum x
      omega

    have hJ_union :
        (polyEdgeSet2D Q ∪ {x : ℝ × ℝ | wRay Q x ≠ 0}) =
          (polyEdgeSet2D Q₁ ∪ {x : ℝ × ℝ | wRay Q₁ x ≠ 0}) ∪
          (polyEdgeSet2D Q₂ ∪ {x : ℝ × ℝ | wRay Q₂ x ≠ 0}) := by
      ext x
      by_cases hxU : x ∈ polyEdgeSet2D Q₁ ∪ polyEdgeSet2D Q₂
      · have hxR : x ∈ (polyEdgeSet2D Q₁ ∪ {x : ℝ × ℝ | wRay Q₁ x ≠ 0}) ∪
            (polyEdgeSet2D Q₂ ∪ {x : ℝ × ℝ | wRay Q₂ x ≠ 0}) := by
          rcases hxU with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl h2)
        have hxL : x ∈ polyEdgeSet2D Q ∪ {x : ℝ × ℝ | wRay Q x ≠ 0} := by
          rw [hEdgeUnion] at hxU
          rcases hxU with hE | hS
          · exact Or.inl hE
          · exact hSegSubJ hS
        exact ⟨fun _ => hxR, fun _ => hxL⟩
      · have hxE1 : x ∉ polyEdgeSet2D Q₁ := fun h => hxU (Or.inl h)
        have hxE2 : x ∉ polyEdgeSet2D Q₂ := fun h => hxU (Or.inr h)
        rw [hEdgeUnion] at hxU
        have hxE : x ∉ polyEdgeSet2D Q := fun h => hxU (Or.inl h)
        simp only [Set.mem_union, Set.mem_ofPred_eq, hxE, hxE1, hxE2, false_or]
        have h1 := hOff1 x hxE1
        have h2 := hOff2 x hxE2
        have h0 := (hOffEdge x hxE).2
        have hsum := hwRay_sum x
        omega

    have hJ_inter :
        (polyEdgeSet2D Q₁ ∪ {x : ℝ × ℝ | wRay Q₁ x ≠ 0}) ∩
          (polyEdgeSet2D Q₂ ∪ {x : ℝ × ℝ | wRay Q₂ x ≠ 0}) =
            segment ℝ p q := by
      have hDisj12 : Disjoint I₁ (polyEdgeSet2D Q₂ ∪ {x : ℝ × ℝ | wRay Q₂ x ≠ 0}) :=
        (hDisjI.closure_right hOpenI1).mono_right hClos2
      have hDisj21 : Disjoint (polyEdgeSet2D Q₁ ∪ {x : ℝ × ℝ | wRay Q₁ x ≠ 0}) I₂ :=
        (hDisjI.closure_left hOpenI2).mono_left hClos1
      ext x
      rw [Set.mem_inter_iff]
      constructor
      · rintro ⟨hxJ1, hxJ2⟩
        have hxE1 : x ∈ polyEdgeSet2D Q₁ := by
          by_contra hxNotE1
          rcases hxJ1 with h1 | hW1
          · exact hxNotE1 h1
          · exact Set.disjoint_left.mp hDisj12 ⟨hxNotE1, hW1⟩ hxJ2
        have hxE2 : x ∈ polyEdgeSet2D Q₂ := by
          by_contra hxNotE2
          rcases hxJ2 with h2 | hW2
          · exact hxNotE2 h2
          · exact Set.disjoint_left.mp hDisj21 hxJ1 ⟨hxNotE2, hW2⟩
        rw [← hEdgeInter]
        exact ⟨hxE1, hxE2⟩
      · intro hxS
        rw [← hEdgeInter] at hxS
        exact ⟨Or.inl hxS.1, Or.inl hxS.2⟩

    refine ⟨hLen1, hLen2, hSimp1, hSimp2, hNodup1, hNodup2,
      hVertUnion, hVertInter, hJ_union, hJ_inter, ?_⟩
    intro s
    let L : ℝ × ℝ → R3 := fun u => BraidClosure.mkR3 u.1 u.2 s
    change (L q, L p) ∈ cycleDirEdges (Q₁.map L) ∧
      (L p, L q) ∈ cycleDirEdges (Q₂.map L) ∧
      ((cycleDirEdges (Q₁.map L)).erase (L q, L p) ++
       (cycleDirEdges (Q₂.map L)).erase (L p, L q)).Perm (cycleDirEdges (Q.map L))
    have hInjL : Function.Injective L := by
      intro u v hEq
      have h0 : (L u) 0 = (L v) 0 := congrArg (fun z : R3 => z 0) hEq
      have h1 : (L u) 1 = (L v) 1 := congrArg (fun z : R3 => z 1) hEq
      simp [L, BraidClosure.mkR3] at h0 h1
      exact Prod.ext h0 h1
    let F : (ℝ × ℝ) × (ℝ × ℝ) → R3 × R3 := fun e => (L e.1, L e.2)
    have hInjF : Function.Injective F := by
      intro e₁ e₂ hEq
      exact Prod.ext (hInjL (congrArg Prod.fst hEq)) (hInjL (congrArg Prod.snd hEq))
    have hCycMap : ∀ P : List (ℝ × ℝ), cycleDirEdges (P.map L) = (polyDirEdges P).map F := by
      intro P
      apply List.ext_getElem
      · simp [cycleDirEdges, polyDirEdges]
      · intro r hr1 hr2
        simp [cycleDirEdges, polyDirEdges, F]
    rw [hCycMap Q₁, hCycMap Q₂, hCycMap Q]
    refine ⟨List.mem_map_of_mem hMemQP_Q1, List.mem_map_of_mem hMemPQ_Q2, ?_⟩
    change (((polyDirEdges Q₁).map F).erase (F (q, p)) ++
      ((polyDirEdges Q₂).map F).erase (F (p, q))).Perm ((polyDirEdges Q).map F)
    rw [← List.map_erase hInjF (polyDirEdges Q₁), ← List.map_erase hInjF (polyDirEdges Q₂),
      ← List.map_append]
    exact hPerm2D.map F


theorem tri_surf_chord_glue_and_orient_flip : (∀ (p₀ p₁ p₂ : R3),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      let S : List AnnTri3 := [(p₀, p₁, p₂)]
      IsOrientedTriSurf2 S ∧
      annSurfCarrier S = convexHull ℝ ({p₀, p₁, p₂} : Set R3) ∧
      (∀ v ∈ annSurfVerts S, v ∈ ([p₀, p₁, p₂] : List R3)) ∧
      annBdryEdges S = cycleDirEdges [p₀, p₁, p₂] ∧
      annNegTwoChi S = -2) ∧
    (∀ (S₁ S₂ : List AnnTri3) (C₁ C₂ : List R3) (p_a p_b : R3),
      S₁ ≠ [] →
      S₂ ≠ [] →
      IsOrientedTriSurf2 S₁ →
      IsOrientedTriSurf2 S₂ →
      3 ≤ C₁.length →
      3 ≤ C₂.length →
      C₁.Nodup →
      C₂.Nodup →
      p_a ≠ p_b →
      (∀ v ∈ annSurfVerts S₁, v ∈ C₁) →
      (∀ v ∈ annSurfVerts S₂, v ∈ C₂) →
      (∀ v : R3, v ∈ C₁ ∧ v ∈ C₂ ↔ v = p_a ∨ v = p_b) →
      (annBdryEdges S₁).Perm (cycleDirEdges C₁) →
      (annBdryEdges S₂).Perm (cycleDirEdges C₂) →
      (p_b, p_a) ∈ cycleDirEdges C₁ →
      (p_a, p_b) ∈ cycleDirEdges C₂ →
      annSurfCarrier S₁ ∩ annSurfCarrier S₂ ⊆ segment ℝ p_a p_b →
      annNegTwoChi S₁ = -2 →
      annNegTwoChi S₂ = -2 →
      let S : List AnnTri3 := S₁ ++ S₂
      S ≠ [] ∧
      IsOrientedTriSurf2 S ∧
      (∀ v ∈ annSurfVerts S, v ∈ C₁ ∨ v ∈ C₂) ∧
      annSurfCarrier S = annSurfCarrier S₁ ∪ annSurfCarrier S₂ ∧
      (annBdryEdges S).Perm
        ((cycleDirEdges C₁).erase (p_b, p_a) ++ (cycleDirEdges C₂).erase (p_a, p_b)) ∧
      annNegTwoChi S = -2) ∧
    (∀ (S : List AnnTri3) (C : List R3),
      IsOrientedTriSurf2 S →
      (annBdryEdges S).Perm (cycleDirEdges C) →
      let S' : List AnnTri3 := S.map (fun t => (t.1, t.2.2, t.2.1))
      (S ≠ [] → S' ≠ []) ∧
      IsOrientedTriSurf2 S' ∧
      annSurfCarrier S' = annSurfCarrier S ∧
      (annBdryEdges S').Perm (cycleDirEdges C.reverse) ∧
      annNegTwoChi S' = annNegTwoChi S ∧
      (∀ τ' ∈ S', ∃ τ ∈ S, annTriSet τ' = annTriSet τ)) :=
by
  
  
  
  have hNonColDist : ∀ {a b c : R3},
      ¬ Collinear ℝ ({a, b, c} : Set R3) → a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    intro a b c hNC
    refine ⟨?_, ?_, ?_⟩
    · intro hab; subst hab
      exact hNC ((collinear_pair ℝ a c).subset (by intro x hx; simpa using hx))
    · intro hbc; subst hbc
      exact hNC ((collinear_pair ℝ a b).subset (by intro x hx; simpa using hx))
    · intro hca; subst hca
      exact hNC ((collinear_pair ℝ c b).subset (by
        intro x hx
        rcases hx with rfl | rfl | rfl <;> simp))

  have hMemVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro K v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]

  have hNodupVerts : ∀ K : List AnnTri3, (annSurfVerts K).Nodup := by
    intro K
    unfold annSurfVerts
    exact @List.nodup_dedup R3 (Classical.decEq R3) _

  have hMemBdry : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
    intro K e
    unfold annBdryEdges
    rw [List.mem_filter]
    exact and_congr_right' (@decide_eq_true_iff ((e.2, e.1) ∉ annDirEdges K) (Classical.propDecidable _))

  have hDirTri : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges K →
      ∃ t ∈ K, e = (t.1, t.2.1) ∨ e = (t.2.1, t.2.2) ∨ e = (t.2.2, t.1) := by
    intro K e he
    unfold annDirEdges at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, he_mem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
    exact ⟨t, ht, he_mem⟩

  have hDirProps : ∀ (K : List AnnTri3),
      (∀ t ∈ K, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      ∀ e ∈ annDirEdges K,
        e.1 ≠ e.2 ∧ e.1 ∈ annSurfVerts K ∧ e.2 ∈ annSurfVerts K ∧
        ∃ t ∈ K, e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro K hDist e he
    obtain ⟨t, ht, hCases⟩ := hDirTri K e he
    obtain ⟨h12, h23, h31⟩ := hDist t ht
    rcases hCases with rfl | rfl | rfl
    · refine ⟨h12, (hMemVerts K t.1).mpr ⟨t, ht, by simp⟩,
        (hMemVerts K t.2.1).mpr ⟨t, ht, by simp⟩, t, ht, by simp, by simp⟩
    · refine ⟨h23, (hMemVerts K t.2.1).mpr ⟨t, ht, by simp⟩,
        (hMemVerts K t.2.2).mpr ⟨t, ht, by simp⟩, t, ht, by simp, by simp⟩
    · refine ⟨h31, (hMemVerts K t.2.2).mpr ⟨t, ht, by simp⟩,
        (hMemVerts K t.1).mpr ⟨t, ht, by simp⟩, t, ht, by simp, by simp⟩

  let arrowFn : R3 → AnnTri3 → Option (R3 × R3) := fun v t =>
    if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
    else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
    else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
    else none

  have hArrow1 : ∀ t : AnnTri3, arrowFn t.1 t = some (t.2.1, t.2.2) := by
    intro t
    have hd1 : @decide (t.1 = t.1) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) rfl
    dsimp only [arrowFn]
    rw [hd1]
    rfl

  have hArrow2 : ∀ t : AnnTri3, t.1 ≠ t.2.1 → arrowFn t.2.1 t = some (t.2.2, t.1) := by
    intro t h12
    have hd1 : @decide (t.2.1 = t.1) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) h12.symm
    have hd2 : @decide (t.2.1 = t.2.1) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) rfl
    dsimp only [arrowFn]
    rw [hd1, hd2]
    rfl

  have hArrow3 : ∀ t : AnnTri3,
      t.2.1 ≠ t.2.2 → t.2.2 ≠ t.1 → arrowFn t.2.2 t = some (t.1, t.2.1) := by
    intro t h23 h31
    have hd1 : @decide (t.2.2 = t.1) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) h31
    have hd2 : @decide (t.2.2 = t.2.1) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) h23.symm
    have hd3 : @decide (t.2.2 = t.2.2) (Classical.propDecidable _) = true :=
      @decide_eq_true _ (Classical.propDecidable _) rfl
    dsimp only [arrowFn]
    rw [hd1, hd2, hd3]
    rfl

  have hArrowNone : ∀ (v : R3) (t : AnnTri3),
      v ≠ t.1 → v ≠ t.2.1 → v ≠ t.2.2 → arrowFn v t = none := by
    intro v t h1 h2 h3
    have hd1 : @decide (v = t.1) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) h1
    have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) h2
    have hd3 : @decide (v = t.2.2) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) h3
    dsimp only [arrowFn]
    rw [hd1, hd2, hd3]
    rfl

  have hLinkOut : ∀ (K : List AnnTri3),
      (∀ t ∈ K, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      ∀ (v x : R3), (v, x) ∈ annDirEdges K ↔ ∃ y : R3, (x, y) ∈ annLinkArrows K v := by
    intro K hDist v x
    unfold annLinkArrows
    change (v, x) ∈ annDirEdges K ↔ ∃ y : R3, (x, y) ∈ K.filterMap (arrowFn v)
    constructor
    · intro hvx
      obtain ⟨t, ht, hCases⟩ := hDirTri K (v, x) hvx
      obtain ⟨h12, h23, h31⟩ := hDist t ht
      rcases hCases with hEq | hEq | hEq
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨t.2.2, List.mem_filterMap.mpr ⟨t, ht, hArrow1 t⟩⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨t.1, List.mem_filterMap.mpr ⟨t, ht, hArrow2 t h12⟩⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨t.2.1, List.mem_filterMap.mpr ⟨t, ht, hArrow3 t h23 h31⟩⟩
    · rintro ⟨y, hxy⟩
      rcases List.mem_filterMap.mp hxy with ⟨t, ht, hArr⟩
      obtain ⟨h12, h23, h31⟩ := hDist t ht
      by_cases hv1 : v = t.1
      · subst hv1
        rw [hArrow1 t] at hArr
        rcases Option.some.inj hArr with ⟨rfl, rfl⟩
        exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      · by_cases hv2 : v = t.2.1
        · subst hv2
          rw [hArrow2 t h12] at hArr
          rcases Option.some.inj hArr with ⟨rfl, rfl⟩
          exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
        · by_cases hv3 : v = t.2.2
          · subst hv3
            rw [hArrow3 t h23 h31] at hArr
            rcases Option.some.inj hArr with ⟨rfl, rfl⟩
            exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
          · rw [hArrowNone v t hv1 hv2 hv3] at hArr
            cases hArr

  have hLinkIn : ∀ (K : List AnnTri3),
      (∀ t ∈ K, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      ∀ (v x : R3), (x, v) ∈ annDirEdges K ↔ ∃ z : R3, (z, x) ∈ annLinkArrows K v := by
    intro K hDist v x
    unfold annLinkArrows
    change (x, v) ∈ annDirEdges K ↔ ∃ z : R3, (z, x) ∈ K.filterMap (arrowFn v)
    constructor
    · intro hxv
      obtain ⟨t, ht, hCases⟩ := hDirTri K (x, v) hxv
      obtain ⟨h12, h23, h31⟩ := hDist t ht
      rcases hCases with hEq | hEq | hEq
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨t.2.2, List.mem_filterMap.mpr ⟨t, ht, hArrow2 t h12⟩⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨t.1, List.mem_filterMap.mpr ⟨t, ht, hArrow3 t h23 h31⟩⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨t.2.1, List.mem_filterMap.mpr ⟨t, ht, hArrow1 t⟩⟩
    · rintro ⟨z, hzx⟩
      rcases List.mem_filterMap.mp hzx with ⟨t, ht, hArr⟩
      obtain ⟨h12, h23, h31⟩ := hDist t ht
      by_cases hv1 : v = t.1
      · subst hv1
        rw [hArrow1 t] at hArr
        rcases Option.some.inj hArr with ⟨rfl, rfl⟩
        exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      · by_cases hv2 : v = t.2.1
        · subst hv2
          rw [hArrow2 t h12] at hArr
          rcases Option.some.inj hArr with ⟨rfl, rfl⟩
          exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
        · by_cases hv3 : v = t.2.2
          · subst hv3
            rw [hArrow3 t h23 h31] at hArr
            rcases Option.some.inj hArr with ⟨rfl, rfl⟩
            exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
          · rw [hArrowNone v t hv1 hv2 hv3] at hArr
            cases hArr

  have hLinkNilOfNotMem : ∀ (K : List AnnTri3) (v : R3),
      v ∉ annSurfVerts K → annLinkArrows K v = [] := by
    intro K v hv
    unfold annLinkArrows
    change K.filterMap (arrowFn v) = []
    rw [List.filterMap_eq_nil_iff]
    intro t ht
    have hnot : v ∉ ({t.1, t.2.1, t.2.2} : Set R3) :=
      fun hmem => hv ((hMemVerts K v).mpr ⟨t, ht, hmem⟩)
    exact hArrowNone v t
      (fun h => hnot (by simp [h]))
      (fun h => hnot (by simp [h]))
      (fun h => hnot (by simp [h]))

  have hFanPerm : ∀ {L₁ L₂ : List (R3 × R3)} {v : R3},
      L₁.Perm L₂ → IsValidVertexFan L₁ v → IsValidVertexFan L₂ v := by
    rintro L₁ L₂ v hPerm ⟨us, hus_nd, hv_not, hBr⟩
    refine ⟨us, hus_nd, hv_not, ?_⟩
    rcases hBr with ⟨h3, hP⟩ | ⟨h2, hP⟩
    · exact Or.inl ⟨h3, hPerm.symm.trans hP⟩
    · exact Or.inr ⟨h2, hPerm.symm.trans hP⟩

  let linPairs : List R3 → List (R3 × R3) := fun us =>
    (List.finRange (us.length - 1)).map fun i =>
      (us[i.val]'(by omega), us[i.val + 1]'(by omega))

  
  
  
  have hClauseA : ∀ (p₀ p₁ p₂ : R3),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      let S : List AnnTri3 := [(p₀, p₁, p₂)]
      IsOrientedTriSurf2 S ∧
      annSurfCarrier S = convexHull ℝ ({p₀, p₁, p₂} : Set R3) ∧
      (∀ v ∈ annSurfVerts S, v ∈ ([p₀, p₁, p₂] : List R3)) ∧
      annBdryEdges S = cycleDirEdges [p₀, p₁, p₂] ∧
      annNegTwoChi S = -2 := by
    intro p₀ p₁ p₂ hNC
    set S : List AnnTri3 := [(p₀, p₁, p₂)]
    obtain ⟨h01, h12, h20⟩ := hNonColDist hNC
    have hDirS_eq : annDirEdges S = [(p₀, p₁), (p₁, p₂), (p₂, p₀)] := rfl
    have hDirS_nd : (annDirEdges S).Nodup := by
      rw [hDirS_eq, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, List.nodup_singleton _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
        exact ⟨fun h => h01 h.1, fun h => h20 h.1.symm⟩
      · simp only [List.mem_singleton, Prod.mk.injEq]
        exact fun h => h12 h.1
    have h10_not : (p₁, p₀) ∉ annDirEdges S := by
      rw [hDirS_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
      exact ⟨fun h => h01 h.1.symm, fun h => h20 h.2.symm, fun h => h12 h.1⟩
    have h21_not : (p₂, p₁) ∉ annDirEdges S := by
      rw [hDirS_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
      exact ⟨fun h => h20 h.1, fun h => h12 h.1.symm, fun h => h01 h.2.symm⟩
    have h02_not : (p₀, p₂) ∉ annDirEdges S := by
      rw [hDirS_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
      exact ⟨fun h => h12 h.2.symm, fun h => h01 h.1, fun h => h20 h.1.symm⟩
    have hBdryS_eq : annBdryEdges S = cycleDirEdges [p₀, p₁, p₂] := by
      have hCyc3 : cycleDirEdges [p₀, p₁, p₂] = [(p₀, p₁), (p₁, p₂), (p₂, p₀)] := by
        simp [cycleDirEdges, List.finRange_succ]
      have hFilt : annBdryEdges S = annDirEdges S := by
        unfold annBdryEdges
        rw [List.filter_eq_self]
        intro e he
        rw [hDirS_eq] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact @decide_eq_true _ (Classical.propDecidable _) h10_not
        · exact @decide_eq_true _ (Classical.propDecidable _) h21_not
        · exact @decide_eq_true _ (Classical.propDecidable _) h02_not
      rw [hFilt, hDirS_eq, hCyc3]
    have hVertsMem : ∀ v : R3, v ∈ annSurfVerts S ↔ v ∈ ([p₀, p₁, p₂] : List R3) := by
      intro v
      rw [hMemVerts]
      simp only [S, exists_eq_left, Set.mem_insert_iff, Set.mem_singleton_iff,
        List.mem_cons, List.not_mem_nil, or_false]
    have hList3_nd : ([p₀, p₁, p₂] : List R3).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      exact ⟨by simp [h01, h20.symm], by simp [h12], List.nodup_singleton _⟩
    have hVertsPerm : (annSurfVerts S).Perm [p₀, p₁, p₂] :=
      (List.perm_ext_iff_of_nodup (hNodupVerts S) hList3_nd).mpr hVertsMem
    have hSingleFan : ∀ {a b c : R3}, a ≠ b → b ≠ c → c ≠ a → IsValidVertexFan [(b, c)] a := by
      intro a b c hab hbc hca
      refine ⟨[b, c], ?_, ?_, Or.inr ⟨by simp, List.Perm.refl _⟩⟩
      · rw [List.nodup_cons]; exact ⟨by simp [hbc], List.nodup_singleton _⟩
      · simp [hab, hca.symm]
    have hFansS : ∀ v ∈ annSurfVerts S, IsValidVertexFan (annLinkArrows S v) v := by
      intro v hv
      have hv3 := (hVertsMem v).mp hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv3
      rcases hv3 with hv_eq | hv_eq | hv_eq
      · rw [hv_eq]
        have hEq : annLinkArrows S p₀ = [(p₁, p₂)] := by
          unfold annLinkArrows
          change [(p₀, p₁, p₂)].filterMap (arrowFn p₀) = [(p₁, p₂)]
          simp [hArrow1 (p₀, p₁, p₂)]
        rw [hEq]
        exact hSingleFan h01 h12 h20
      · rw [hv_eq]
        have hEq : annLinkArrows S p₁ = [(p₂, p₀)] := by
          unfold annLinkArrows
          change [(p₀, p₁, p₂)].filterMap (arrowFn p₁) = [(p₂, p₀)]
          simp [hArrow2 (p₀, p₁, p₂) h01]
        rw [hEq]
        exact hSingleFan h12 h20 h01
      · rw [hv_eq]
        have hEq : annLinkArrows S p₂ = [(p₀, p₁)] := by
          unfold annLinkArrows
          change [(p₀, p₁, p₂)].filterMap (arrowFn p₂) = [(p₀, p₁)]
          simp [hArrow3 (p₀, p₁, p₂) h12 h20]
        rw [hEq]
        exact hSingleFan h20 h01 h12
    have hOriS : IsOrientedTriSurf2 S := by
      refine ⟨List.nodup_singleton _, hDirS_nd, ?_, ?_, hFansS⟩
      · intro t ht
        rcases List.mem_singleton.mp ht with rfl
        exact hNC
      · intro t₁ ht₁ t₂ ht₂
        rcases List.mem_singleton.mp ht₁ with rfl
        rcases List.mem_singleton.mp ht₂ with rfl
        simp [annTriSet]
    have hCarS : annSurfCarrier S = convexHull ℝ ({p₀, p₁, p₂} : Set R3) := by
      ext y
      simp [annSurfCarrier, S, annTriSet]
    have hChiS : annNegTwoChi S = -2 := by
      unfold annNegTwoChi
      have hLenS : S.length = 1 := rfl
      have hLenB : (annBdryEdges S).length = 3 := by rw [hBdryS_eq]; simp [cycleDirEdges]
      have hLenV : (annSurfVerts S).length = 3 := by rw [hVertsPerm.length_eq]; rfl
      rw [hLenS, hLenB, hLenV]
      norm_num
    exact ⟨hOriS, hCarS, fun v hv => (hVertsMem v).mp hv, hBdryS_eq, hChiS⟩

  
  
  
  
  have hColOfSub : ∀ {a b c : R3} (r : ℝ),
      c - a = r • (b - a) → Collinear ℝ ({a, b, c} : Set R3) := by
    intro a b c r hca
    rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set R3))]
    refine ⟨b - a, fun p hp => ?_⟩
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp [vadd_eq_add]⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · refine ⟨r, ?_⟩
      rw [vadd_eq_add, ← hca, sub_add_cancel]

  have hSegRay : ∀ {a b c : R3},
      ¬ Collinear ℝ ({a, b, c} : Set R3) →
      segment ℝ a c ∩ segment ℝ a b ⊆ ({a} : Set R3) := by
    rintro a b c hNC y ⟨hy_ac, hy_ab⟩
    rw [segment_eq_image'] at hy_ac hy_ab
    rcases hy_ac with ⟨s, _, hs_eq⟩
    rcases hy_ab with ⟨t, _, ht_eq⟩
    by_cases hs0 : s = 0
    · subst hs0
      simp only [zero_smul, add_zero] at hs_eq
      exact Set.mem_singleton_iff.mpr hs_eq.symm
    · exfalso
      have hsmul : s • (c - a) = t • (b - a) := add_left_cancel (hs_eq.trans ht_eq.symm)
      have hca : c - a = (s⁻¹ * t) • (b - a) := by
        have h := congrArg (fun z : R3 => s⁻¹ • z) hsmul
        simpa [smul_smul, inv_mul_cancel₀ hs0] using h
      exact hNC (hColOfSub (s⁻¹ * t) hca)

  have hBaseCut : ∀ {a b c : R3} {A : Set R3},
      ¬ Collinear ℝ ({a, b, c} : Set R3) →
      A ⊆ ({a, b, c} : Set R3) →
      convexHull ℝ A ∩ segment ℝ a b ⊆ convexHull ℝ (A ∩ ({a, b} : Set R3)) := by
    intro a b c A hNC hA
    obtain ⟨hab, hbc, hca⟩ := hNonColDist hNC
    by_cases hc : c ∈ A
    · by_cases ha : a ∈ A
      · by_cases hb : b ∈ A
        · have hInt : A ∩ ({a, b} : Set R3) = {a, b} :=
            Set.inter_eq_right.mpr (by intro x hx; rcases hx with rfl | rfl <;> assumption)
          rw [hInt, convexHull_pair]
          exact Set.inter_subset_right
        · have hA_eq : A = {a, c} := by
            ext x; constructor
            · intro hx
              rcases hA hx with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact False.elim (hb hx)
              · exact Or.inr rfl
            · rintro (rfl | rfl) <;> assumption
          have hInt : A ∩ ({a, b} : Set R3) = {a} := by
            ext x; constructor
            · rintro ⟨hxA, rfl | rfl⟩
              · rfl
              · exact False.elim (hb hxA)
            · rintro rfl; exact ⟨ha, by simp⟩
          rw [hInt, hA_eq, convexHull_pair, convexHull_singleton]
          exact hSegRay hNC
      · by_cases hb : b ∈ A
        · have hA_eq : A = {b, c} := by
            ext x; constructor
            · intro hx
              rcases hA hx with rfl | rfl | rfl
              · exact False.elim (ha hx)
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl) <;> assumption
          have hInt : A ∩ ({a, b} : Set R3) = {b} := by
            ext x; constructor
            · rintro ⟨hxA, rfl | rfl⟩
              · exact False.elim (ha hxA)
              · rfl
            · rintro rfl; exact ⟨hb, by simp⟩
          have hSegSymm : segment ℝ a b = segment ℝ b a := by
            rw [← convexHull_pair, Set.pair_comm, convexHull_pair]
          have hNC' : ¬ Collinear ℝ ({b, a, c} : Set R3) := by
            rwa [Set.insert_comm]
          rw [hInt, hA_eq, convexHull_pair, convexHull_singleton, hSegSymm]
          exact hSegRay hNC'
        · have hA_eq : A = {c} := by
            ext x; constructor
            · intro hx
              rcases hA hx with rfl | rfl | rfl
              · exact False.elim (ha hx)
              · exact False.elim (hb hx)
              · rfl
            · rintro rfl; exact hc
          rw [hA_eq, convexHull_singleton]
          rintro y ⟨hy_c, hy_seg⟩
          exfalso
          rw [Set.mem_singleton_iff] at hy_c
          subst hy_c
          rw [segment_eq_image'] at hy_seg
          rcases hy_seg with ⟨t, _, ht_eq⟩
          exact hNC (hColOfSub t (by rw [← ht_eq, add_sub_cancel_left]))
    · have hSub_ab : A ⊆ ({a, b} : Set R3) := by
        intro x hx
        rcases hA hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hc hx)
      rw [Set.inter_eq_left.mpr hSub_ab]
      exact Set.inter_subset_left

  have hChordCut : ∀ (t_star : AnnTri3) (p_a p_b : R3) (A : Set R3),
      p_a ≠ p_b →
      ¬ Collinear ℝ ({t_star.1, t_star.2.1, t_star.2.2} : Set R3) →
      p_a ∈ ({t_star.1, t_star.2.1, t_star.2.2} : Set R3) →
      p_b ∈ ({t_star.1, t_star.2.1, t_star.2.2} : Set R3) →
      A ⊆ ({t_star.1, t_star.2.1, t_star.2.2} : Set R3) →
      convexHull ℝ A ∩ segment ℝ p_a p_b ⊆ convexHull ℝ (A ∩ ({p_a, p_b} : Set R3)) := by
    intro t_star p_a p_b A hpab hNC hpa hpb hA
    have hRem : ∃ q_rem : R3,
        ({p_a, p_b, q_rem} : Set R3) = {t_star.1, t_star.2.1, t_star.2.2} := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpa hpb
      rcases hpa with hpa1 | hpa2 | hpa3 <;> rcases hpb with hpb1 | hpb2 | hpb3
      · exact False.elim (hpab (hpa1.trans hpb1.symm))
      · exact ⟨t_star.2.2, by rw [hpa1, hpb2]⟩
      · exact ⟨t_star.2.1, by rw [hpa1, hpb3]; ext z; simp; tauto⟩
      · exact ⟨t_star.2.2, by rw [hpa2, hpb1]; ext z; simp; tauto⟩
      · exact False.elim (hpab (hpa2.trans hpb2.symm))
      · exact ⟨t_star.1, by rw [hpa2, hpb3]; ext z; simp; tauto⟩
      · exact ⟨t_star.2.1, by rw [hpa3, hpb1]; ext z; simp; tauto⟩
      · exact ⟨t_star.1, by rw [hpa3, hpb2]; ext z; simp; tauto⟩
      · exact False.elim (hpab (hpa3.trans hpb3.symm))
    obtain ⟨q_rem, hSetEq⟩ := hRem
    exact hBaseCut (by rwa [hSetEq]) (by rwa [hSetEq])

  have hPairSubInter : ∀ {p_a p_b : R3} {E₁ E₂ : Set R3},
      E₁ ⊆ ({p_a, p_b} : Set R3) →
      E₂ ⊆ ({p_a, p_b} : Set R3) →
      convexHull ℝ E₁ ∩ convexHull ℝ E₂ ⊆ convexHull ℝ (E₁ ∩ E₂) := by
    intro p_a p_b E₁ E₂ hE₁ hE₂
    by_cases h12 : E₁ ⊆ E₂
    · rw [Set.inter_eq_left.mpr h12]; exact Set.inter_subset_left
    · by_cases h21 : E₂ ⊆ E₁
      · rw [Set.inter_eq_right.mpr h21]; exact Set.inter_subset_right
      · obtain ⟨x₁, hx₁E₁, hx₁nE₂⟩ := Set.not_subset.mp h12
        obtain ⟨x₂, hx₂E₂, hx₂nE₁⟩ := Set.not_subset.mp h21
        have hx12_ne : x₁ ≠ x₂ := fun h => hx₂nE₁ (h ▸ hx₁E₁)
        have hSub1 : E₁ ⊆ ({x₁} : Set R3) := by
          intro z hz
          have hzx₂ : z ≠ x₂ := fun h => hx₂nE₁ (h ▸ hz)
          rcases hE₁ hz with rfl | rfl <;>
            rcases hE₁ hx₁E₁ with h1 | h1 <;>
            rcases hE₂ hx₂E₂ with h2 | h2
          all_goals
            first
            | exact Set.mem_singleton_iff.mpr h1.symm
            | exact False.elim (hx12_ne (h1.trans h2.symm))
            | exact False.elim (hzx₂ h2.symm)
        have hSub2 : E₂ ⊆ ({x₂} : Set R3) := by
          intro z hz
          have hzx₁ : z ≠ x₁ := fun h => hx₁nE₂ (h ▸ hz)
          rcases hE₂ hz with rfl | rfl <;>
            rcases hE₁ hx₁E₁ with h1 | h1 <;>
            rcases hE₂ hx₂E₂ with h2 | h2
          all_goals
            first
            | exact Set.mem_singleton_iff.mpr h2.symm
            | exact False.elim (hx12_ne (h1.trans h2.symm))
            | exact False.elim (hzx₁ h1.symm)
        rintro y ⟨hy1, hy2⟩
        have hyx₁ : y = x₁ := by
          have := convexHull_mono hSub1 hy1
          rwa [convexHull_singleton, Set.mem_singleton_iff] at this
        have hyx₂ : y = x₂ := by
          have := convexHull_mono hSub2 hy2
          rwa [convexHull_singleton, Set.mem_singleton_iff] at this
        exact False.elim (hx12_ne (hyx₁.symm.trans hyx₂))

  
  have hGlueFanAt : ∀ (A₁ A₂ : List AnnTri3) (V₁ V₂ : List R3) (v w : R3),
      (∀ t ∈ A₁, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      (∀ t ∈ A₂, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      (∀ u ∈ annSurfVerts A₁, IsValidVertexFan (annLinkArrows A₁ u) u) →
      (∀ u ∈ annSurfVerts A₂, IsValidVertexFan (annLinkArrows A₂ u) u) →
      (∀ u ∈ annSurfVerts A₁, u ∈ V₁) →
      (∀ u ∈ annSurfVerts A₂, u ∈ V₂) →
      (∀ u : R3, u ∈ V₁ ∧ u ∈ V₂ ↔ u = v ∨ u = w) →
      (w, v) ∈ annDirEdges A₁ →
      (v, w) ∉ annDirEdges A₁ →
      (v, w) ∈ annDirEdges A₂ →
      (w, v) ∉ annDirEdges A₂ →
      IsValidVertexFan (annLinkArrows A₁ v ++ annLinkArrows A₂ v) v := by
    intro A₁ A₂ V₁ V₂ v w hDist₁ hDist₂ hFans₁ hFans₂ hVA₁ hVA₂ hInterV
      hwv₁ hvw_not₁ hvw₂ hwv_not₂
    have hv₁ : v ∈ annSurfVerts A₁ := (hDirProps A₁ hDist₁ (w, v) hwv₁).2.2.1
    have hv₂ : v ∈ annSurfVerts A₂ := (hDirProps A₂ hDist₂ (v, w) hvw₂).2.1
    obtain ⟨z₁, hz₁w⟩ := (hLinkIn A₁ hDist₁ v w).mp hwv₁
    have hNoOut₁ : ∀ y : R3, (w, y) ∉ annLinkArrows A₁ v :=
      fun y hwy => hvw_not₁ ((hLinkOut A₁ hDist₁ v w).mpr ⟨y, hwy⟩)
    obtain ⟨y₂, hwy₂⟩ := (hLinkOut A₂ hDist₂ v w).mp hvw₂
    have hNoIn₂ : ∀ z : R3, (z, w) ∉ annLinkArrows A₂ v :=
      fun z hzw => hwv_not₂ ((hLinkIn A₂ hDist₂ v w).mpr ⟨z, hzw⟩)

    obtain ⟨us₁, hus₁_nd, hv_not₁, hBr₁⟩ := hFans₁ v hv₁
    have hLin₁ : 2 ≤ us₁.length ∧ (annLinkArrows A₁ v).Perm (linPairs us₁) := by
      rcases hBr₁ with ⟨h3₁, hP₁⟩ | hL₁
      · exfalso
        have hzw_cyc := hP₁.mem_iff.mp hz₁w
        rcases List.mem_map.mp hzw_cyc with ⟨i, _, hEq⟩
        have hw_eq : us₁[(i.val + 1) % us₁.length]'(Nat.mod_lt _ (by omega)) = w :=
          (Prod.mk.inj hEq).2
        let m : Fin us₁.length := ⟨(i.val + 1) % us₁.length, Nat.mod_lt _ (by omega)⟩
        have hm_mem : (us₁[m.val]'m.isLt,
            us₁[(m.val + 1) % us₁.length]'(Nat.mod_lt _ (by omega))) ∈ annLinkArrows A₁ v :=
          hP₁.mem_iff.mpr (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
        dsimp only [m] at hm_mem
        rw [hw_eq] at hm_mem
        exact hNoOut₁ _ hm_mem
      · exact hL₁
    obtain ⟨h2₁, hPerm₁⟩ := hLin₁

    have hus₁_last : us₁[us₁.length - 1]'(by omega) = w := by
      have hzw_lin := hPerm₁.mem_iff.mp hz₁w
      rcases List.mem_map.mp hzw_lin with ⟨i, _, hEq⟩
      have hw_i : us₁[i.val + 1]'(by omega) = w := (Prod.mk.inj hEq).2
      by_cases hlt : i.val + 1 < us₁.length - 1
      · exfalso
        let m : Fin (us₁.length - 1) := ⟨i.val + 1, hlt⟩
        have hm_mem : (us₁[m.val]'(by omega), us₁[m.val + 1]'(by omega)) ∈ annLinkArrows A₁ v :=
          hPerm₁.mem_iff.mpr (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
        dsimp only [m] at hm_mem
        rw [hw_i] at hm_mem
        exact hNoOut₁ _ hm_mem
      · have hIdxEq : i.val + 1 = us₁.length - 1 := by omega
        simpa only [hIdxEq] using hw_i

    have hus₁_in_V₁ : ∀ x ∈ us₁, x ∈ V₁ := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases hlt : k < us₁.length - 1
      · let m : Fin (us₁.length - 1) := ⟨k, hlt⟩
        have hm_mem : (us₁[k]'hk, us₁[k + 1]'(by omega)) ∈ annLinkArrows A₁ v :=
          hPerm₁.mem_iff.mpr (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
        have hdir : (v, us₁[k]'hk) ∈ annDirEdges A₁ :=
          (hLinkOut A₁ hDist₁ v _).mpr ⟨_, hm_mem⟩
        exact hVA₁ _ (hDirProps A₁ hDist₁ _ hdir).2.2.1
      · have hk_eq : k = us₁.length - 1 := by omega
        let m : Fin (us₁.length - 1) := ⟨k - 1, by omega⟩
        have hm_mem : (us₁[m.val]'(by omega), us₁[m.val + 1]'(by omega)) ∈ annLinkArrows A₁ v :=
          hPerm₁.mem_iff.mpr (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
        have hm1 : m.val + 1 = k := by dsimp [m]; omega
        have hm_mem' : (us₁[m.val]'(by omega), us₁[k]'hk) ∈ annLinkArrows A₁ v := by
          simpa only [hm1] using hm_mem
        have hdir : (us₁[k]'hk, v) ∈ annDirEdges A₁ :=
          (hLinkIn A₁ hDist₁ v _).mpr ⟨_, hm_mem'⟩
        exact hVA₁ _ (hDirProps A₁ hDist₁ _ hdir).2.1

    obtain ⟨us₂, hus₂_nd, hv_not₂, hBr₂⟩ := hFans₂ v hv₂
    have hLin₂ : 2 ≤ us₂.length ∧ (annLinkArrows A₂ v).Perm (linPairs us₂) := by
      rcases hBr₂ with ⟨h3₂, hP₂⟩ | hL₂
      · exfalso
        have hwy_cyc := hP₂.mem_iff.mp hwy₂
        rcases List.mem_map.mp hwy_cyc with ⟨i, _, hEq⟩
        have hw_i : us₂[i.val]'i.isLt = w := (Prod.mk.inj hEq).1
        by_cases hi0 : i.val = 0
        · let prev : Fin us₂.length := ⟨us₂.length - 1, by omega⟩
          have hmod : (prev.val + 1) % us₂.length = i.val := by
            have h1 : prev.val + 1 = us₂.length := by dsimp [prev]; omega
            rw [h1, Nat.mod_self, hi0]
          have hp_mem : (us₂[prev.val]'prev.isLt,
              us₂[(prev.val + 1) % us₂.length]'(Nat.mod_lt _ (by omega))) ∈ annLinkArrows A₂ v :=
            hP₂.mem_iff.mpr (List.mem_map.mpr ⟨prev, List.mem_finRange prev, rfl⟩)
          have hp_mem' : (us₂[prev.val]'prev.isLt, w) ∈ annLinkArrows A₂ v := by
            simpa only [hmod, hw_i] using hp_mem
          exact hNoIn₂ _ hp_mem'
        · let prev : Fin us₂.length := ⟨i.val - 1, by omega⟩
          have hmod : (prev.val + 1) % us₂.length = i.val := by
            have h1 : prev.val + 1 = i.val := by dsimp [prev]; omega
            rw [h1, Nat.mod_eq_of_lt i.isLt]
          have hp_mem : (us₂[prev.val]'prev.isLt,
              us₂[(prev.val + 1) % us₂.length]'(Nat.mod_lt _ (by omega))) ∈ annLinkArrows A₂ v :=
            hP₂.mem_iff.mpr (List.mem_map.mpr ⟨prev, List.mem_finRange prev, rfl⟩)
          have hp_mem' : (us₂[prev.val]'prev.isLt, w) ∈ annLinkArrows A₂ v := by
            simpa only [hmod, hw_i] using hp_mem
          exact hNoIn₂ _ hp_mem'
      · exact hL₂
    obtain ⟨h2₂, hPerm₂⟩ := hLin₂

    have hus₂_zero : us₂[0]'(by omega) = w := by
      have hwy_lin := hPerm₂.mem_iff.mp hwy₂
      rcases List.mem_map.mp hwy_lin with ⟨j, _, hEq⟩
      have hw_j : us₂[j.val]'(by omega) = w := (Prod.mk.inj hEq).1
      by_cases hj0 : j.val = 0
      · simpa only [hj0] using hw_j
      · exfalso
        let prev : Fin (us₂.length - 1) := ⟨j.val - 1, by omega⟩
        have hp_mem : (us₂[prev.val]'(by omega), us₂[prev.val + 1]'(by omega)) ∈ annLinkArrows A₂ v :=
          hPerm₂.mem_iff.mpr (List.mem_map.mpr ⟨prev, List.mem_finRange prev, rfl⟩)
        have hp1 : prev.val + 1 = j.val := by dsimp [prev]; omega
        have hp_mem' : (us₂[prev.val]'(by omega), w) ∈ annLinkArrows A₂ v := by
          simpa only [hp1, hw_j] using hp_mem
        exact hNoIn₂ _ hp_mem'

    have hus₂_in_V₂ : ∀ x ∈ us₂, x ∈ V₂ := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases hlt : k < us₂.length - 1
      · let m : Fin (us₂.length - 1) := ⟨k, hlt⟩
        have hm_mem : (us₂[k]'hk, us₂[k + 1]'(by omega)) ∈ annLinkArrows A₂ v :=
          hPerm₂.mem_iff.mpr (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
        have hdir : (v, us₂[k]'hk) ∈ annDirEdges A₂ :=
          (hLinkOut A₂ hDist₂ v _).mpr ⟨_, hm_mem⟩
        exact hVA₂ _ (hDirProps A₂ hDist₂ _ hdir).2.2.1
      · have hk_eq : k = us₂.length - 1 := by omega
        let m : Fin (us₂.length - 1) := ⟨k - 1, by omega⟩
        have hm_mem : (us₂[m.val]'(by omega), us₂[m.val + 1]'(by omega)) ∈ annLinkArrows A₂ v :=
          hPerm₂.mem_iff.mpr (List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩)
        have hm1 : m.val + 1 = k := by dsimp [m]; omega
        have hm_mem' : (us₂[m.val]'(by omega), us₂[k]'hk) ∈ annLinkArrows A₂ v := by
          simpa only [hm1] using hm_mem
        have hdir : (us₂[k]'hk, v) ∈ annDirEdges A₂ :=
          (hLinkIn A₂ hDist₂ v _).mpr ⟨_, hm_mem'⟩
        exact hVA₂ _ (hDirProps A₂ hDist₂ _ hdir).2.1

    rcases us₂ with _ | ⟨u₀, tl⟩
    · simp at h2₂
    · have hu₀_eq : u₀ = w := hus₂_zero
      subst hu₀_eq
      obtain ⟨hw_not_tl, htl_nd⟩ := List.nodup_cons.mp hus₂_nd
      have htl_pos : 1 ≤ tl.length := by simp at h2₂; omega
      let us : List R3 := us₁ ++ tl
      have hus_nd : us.Nodup := by
        refine List.nodup_append.mpr ⟨hus₁_nd, htl_nd, ?_⟩
        intro x hx₁ y hytl hEq
        subst hEq
        have hxV₁ : x ∈ V₁ := hus₁_in_V₁ x hx₁
        have hxV₂ : x ∈ V₂ := hus₂_in_V₂ x (List.mem_cons_of_mem u₀ hytl)
        rcases (hInterV x).mp ⟨hxV₁, hxV₂⟩ with rfl | rfl
        · exact hv_not₁ hx₁
        · exact hw_not_tl hytl
      have hv_not_us : v ∉ us := by
        intro hv_mem
        rcases List.mem_append.mp hv_mem with hv1 | hvtl
        · exact hv_not₁ hv1
        · exact hv_not₂ (List.mem_cons_of_mem u₀ hvtl)
      have hus_len2 : 2 ≤ us.length := by
        simp only [us, List.length_append]; omega
      have hLinEq : linPairs us = linPairs us₁ ++ linPairs (u₀ :: tl) := by
        have hLenLHS : (linPairs us).length = (us₁.length - 1) + tl.length := by
          simp only [linPairs, us, List.length_map, List.length_finRange, List.length_append]
          omega
        have hLenRHS : (linPairs us₁ ++ linPairs (u₀ :: tl)).length =
            (us₁.length - 1) + tl.length := by
          simp only [linPairs, List.length_append, List.length_map, List.length_finRange,
            List.length_cons]
          omega
        refine List.ext_getElem (hLenLHS.trans hLenRHS.symm) (fun r hr₁ hr₂ => ?_)
        have hr_bd : r < (us₁.length - 1) + tl.length := hLenLHS ▸ hr₁
        have hLHS_r : (linPairs us)[r]'hr₁ =
            (us[r]'(by simp [us]; omega), us[r + 1]'(by simp [us]; omega)) := by
          simp [linPairs]
        have hLen1 : (linPairs us₁).length = us₁.length - 1 := by
          simp [linPairs]
        by_cases hlt : r < us₁.length - 1
        · have hr_lp1 : r < (linPairs us₁).length := by rw [hLen1]; exact hlt
          have hRHS_r : (linPairs us₁ ++ linPairs (u₀ :: tl))[r]'hr₂ =
              (us₁[r]'(by omega), us₁[r + 1]'(by omega)) := by
            rw [List.getElem_append_left hr_lp1]
            simp [linPairs]
          rw [hLHS_r, hRHS_r]
          dsimp only [us]
          rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        · have hge_lp1 : (linPairs us₁).length ≤ r := by rw [hLen1]; omega
          have hRHS_r : (linPairs us₁ ++ linPairs (u₀ :: tl))[r]'hr₂ =
              ((u₀ :: tl)[r - (us₁.length - 1)]'(by simp; omega),
               (u₀ :: tl)[r - (us₁.length - 1) + 1]'(by simp; omega)) := by
            rw [List.getElem_append_right hge_lp1]
            simp [linPairs, hLen1]
          rw [hLHS_r, hRHS_r]
          by_cases heq : r = us₁.length - 1
          · subst heq
            dsimp only [us]
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have h0a : us₁.length - 1 - (us₁.length - 1) = 0 := Nat.sub_self _
            have h0b : us₁.length - 1 + 1 - us₁.length = 0 := by omega
            simp only [hus₁_last, h0a, h0b, List.getElem_cons_zero, zero_add,
              List.getElem_cons_succ]
          · have hgt : us₁.length ≤ r := by omega
            dsimp only [us]
            rw [List.getElem_append_right hgt, List.getElem_append_right (by omega)]
            have idx1 : r - (us₁.length - 1) = (r - us₁.length) + 1 := by omega
            have idx3 : r + 1 - us₁.length = r - us₁.length + 1 := by omega
            simp only [idx1, idx3, List.getElem_cons_succ]
      refine ⟨us, hus_nd, hv_not_us, Or.inr ⟨hus_len2, ?_⟩⟩
      change (annLinkArrows A₁ v ++ annLinkArrows A₂ v).Perm (linPairs us)
      rw [hLinEq]
      exact hPerm₁.append hPerm₂

  have hClauseB : ∀ (S₁ S₂ : List AnnTri3) (C₁ C₂ : List R3) (p_a p_b : R3),
      S₁ ≠ [] →
      S₂ ≠ [] →
      IsOrientedTriSurf2 S₁ →
      IsOrientedTriSurf2 S₂ →
      3 ≤ C₁.length →
      3 ≤ C₂.length →
      C₁.Nodup →
      C₂.Nodup →
      p_a ≠ p_b →
      (∀ v ∈ annSurfVerts S₁, v ∈ C₁) →
      (∀ v ∈ annSurfVerts S₂, v ∈ C₂) →
      (∀ v : R3, v ∈ C₁ ∧ v ∈ C₂ ↔ v = p_a ∨ v = p_b) →
      (annBdryEdges S₁).Perm (cycleDirEdges C₁) →
      (annBdryEdges S₂).Perm (cycleDirEdges C₂) →
      (p_b, p_a) ∈ cycleDirEdges C₁ →
      (p_a, p_b) ∈ cycleDirEdges C₂ →
      annSurfCarrier S₁ ∩ annSurfCarrier S₂ ⊆ segment ℝ p_a p_b →
      annNegTwoChi S₁ = -2 →
      annNegTwoChi S₂ = -2 →
      let S : List AnnTri3 := S₁ ++ S₂
      S ≠ [] ∧
      IsOrientedTriSurf2 S ∧
      (∀ v ∈ annSurfVerts S, v ∈ C₁ ∨ v ∈ C₂) ∧
      annSurfCarrier S = annSurfCarrier S₁ ∪ annSurfCarrier S₂ ∧
      (annBdryEdges S).Perm
        ((cycleDirEdges C₁).erase (p_b, p_a) ++ (cycleDirEdges C₂).erase (p_a, p_b)) ∧
      annNegTwoChi S = -2 := by
    intro S₁ S₂ C₁ C₂ p_a p_b hNe₁ _hNe₂ hOri₁ hOri₂ _hLenC₁ _hLenC₂ _hNdC₁ _hNdC₂
      hpab hVerts₁ hVerts₂ hInterC hBdry₁ hBdry₂ hEdge₁ hEdge₂ hCarInter hChi₁ hChi₂
    set S : List AnnTri3 := S₁ ++ S₂
    have hNeS : S ≠ [] := List.append_ne_nil_of_left_ne_nil hNe₁ S₂
    have hDist₁ : ∀ t ∈ S₁, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
      fun t ht => hNonColDist (hOri₁.2.2.1 t ht)
    have hDist₂ : ∀ t ∈ S₂, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
      fun t ht => hNonColDist (hOri₂.2.2.1 t ht)

    have hba_bdry₁ : (p_b, p_a) ∈ annBdryEdges S₁ := hBdry₁.mem_iff.mpr hEdge₁
    obtain ⟨hba_dir₁, hab_not₁⟩ := (hMemBdry S₁ (p_b, p_a)).mp hba_bdry₁
    have hab_bdry₂ : (p_a, p_b) ∈ annBdryEdges S₂ := hBdry₂.mem_iff.mpr hEdge₂
    obtain ⟨hab_dir₂, hba_not₂⟩ := (hMemBdry S₂ (p_a, p_b)).mp hab_bdry₂

    obtain ⟨_, hpb_V₁, hpa_V₁, σ_star, hσ_star, hpb_σ, hpa_σ⟩ :=
      hDirProps S₁ hDist₁ (p_b, p_a) hba_dir₁
    obtain ⟨_, hpa_V₂, hpb_V₂, τ_star, hτ_star, hpa_τ, hpb_τ⟩ :=
      hDirProps S₂ hDist₂ (p_a, p_b) hab_dir₂
    dsimp only at hab_not₁ hba_not₂ hpb_V₁ hpa_V₁ hpb_σ hpa_σ hpa_V₂ hpb_V₂ hpa_τ hpb_τ

    
    have hCarS : annSurfCarrier S = annSurfCarrier S₁ ∪ annSurfCarrier S₂ := by
      ext y
      simp only [annSurfCarrier, S, List.mem_append, Set.mem_ofPred_eq, Set.mem_union,
        or_and_right, exists_or]

    have hNonColS : ∀ t ∈ S, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro t ht
      rcases List.mem_append.mp ht with ht₁ | ht₂
      · exact hOri₁.2.2.1 t ht₁
      · exact hOri₂.2.2.1 t ht₂

    
    have hCrossInter : ∀ σ ∈ S₁, ∀ τ ∈ S₂,
        annTriSet σ ∩ annTriSet τ =
          convexHull ℝ (({σ.1, σ.2.1, σ.2.2} : Set R3) ∩ ({τ.1, τ.2.1, τ.2.2} : Set R3)) := by
      intro σ hσ τ hτ
      refine Set.Subset.antisymm ?_
        (Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right))
      intro y ⟨hyσ, hyτ⟩
      have hy_seg : y ∈ segment ℝ p_a p_b :=
        hCarInter ⟨⟨σ, hσ, hyσ⟩, ⟨τ, hτ, hyτ⟩⟩
      have hSeg_sub_σ : segment ℝ p_a p_b ⊆ annTriSet σ_star := by
        rw [← convexHull_pair]
        exact convexHull_mono (by intro z hz; rcases hz with rfl | rfl <;> assumption)
      have hSeg_sub_τ : segment ℝ p_a p_b ⊆ annTriSet τ_star := by
        rw [← convexHull_pair]
        exact convexHull_mono (by intro z hz; rcases hz with rfl | rfl <;> assumption)
      have hy_inter₁ : y ∈ convexHull ℝ
          (({σ.1, σ.2.1, σ.2.2} : Set R3) ∩ ({σ_star.1, σ_star.2.1, σ_star.2.2} : Set R3)) := by
        rw [← hOri₁.2.2.2.1 σ hσ σ_star hσ_star]
        exact ⟨hyσ, hSeg_sub_σ hy_seg⟩
      have hy_E₁ : y ∈ convexHull ℝ (({σ.1, σ.2.1, σ.2.2} : Set R3) ∩ ({p_a, p_b} : Set R3)) := by
        have hCut₁ := hChordCut σ_star p_a p_b
          (({σ.1, σ.2.1, σ.2.2} : Set R3) ∩ ({σ_star.1, σ_star.2.1, σ_star.2.2} : Set R3))
          hpab (hOri₁.2.2.1 σ_star hσ_star) hpa_σ hpb_σ Set.inter_subset_right ⟨hy_inter₁, hy_seg⟩
        refine convexHull_mono ?_ hCut₁
        exact fun z hz => ⟨hz.1.1, hz.2⟩
      have hy_inter₂ : y ∈ convexHull ℝ
          (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ ({τ_star.1, τ_star.2.1, τ_star.2.2} : Set R3)) := by
        rw [← hOri₂.2.2.2.1 τ hτ τ_star hτ_star]
        exact ⟨hyτ, hSeg_sub_τ hy_seg⟩
      have hy_E₂ : y ∈ convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ ({p_a, p_b} : Set R3)) := by
        have hCut₂ := hChordCut τ_star p_a p_b
          (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ ({τ_star.1, τ_star.2.1, τ_star.2.2} : Set R3))
          hpab (hOri₂.2.2.1 τ_star hτ_star) hpa_τ hpb_τ Set.inter_subset_right ⟨hy_inter₂, hy_seg⟩
        refine convexHull_mono ?_ hCut₂
        exact fun z hz => ⟨hz.1.1, hz.2⟩
      have hy_E₁₂ := hPairSubInter Set.inter_subset_right Set.inter_subset_right ⟨hy_E₁, hy_E₂⟩
      refine convexHull_mono ?_ hy_E₁₂
      exact fun z hz => ⟨hz.1.1, hz.2.1⟩

    have hConformS : ∀ t₁ ∈ S, ∀ t₂ ∈ S,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      intro t₁ ht₁ t₂ ht₂
      rcases List.mem_append.mp ht₁ with h1L | h1R <;>
        rcases List.mem_append.mp ht₂ with h2L | h2R
      · exact hOri₁.2.2.2.1 t₁ h1L t₂ h2L
      · exact hCrossInter t₁ h1L t₂ h2R
      · rw [Set.inter_comm (annTriSet t₁), hCrossInter t₂ h2L t₁ h1R, Set.inter_comm]
      · exact hOri₂.2.2.2.1 t₁ h1R t₂ h2R

    
    have hDirS_eq : annDirEdges S = annDirEdges S₁ ++ annDirEdges S₂ :=
      List.flatMap_append

    have hDirDisj : ∀ e : R3 × R3, e ∈ annDirEdges S₁ → e ∈ annDirEdges S₂ → False := by
      rintro ⟨x, y⟩ he₁ he₂
      obtain ⟨hxy, hxV₁, hyV₁, _⟩ := hDirProps S₁ hDist₁ (x, y) he₁
      obtain ⟨_, hxV₂, hyV₂, _⟩ := hDirProps S₂ hDist₂ (x, y) he₂
      have hx_ab := (hInterC x).mp ⟨hVerts₁ x hxV₁, hVerts₂ x hxV₂⟩
      have hy_ab := (hInterC y).mp ⟨hVerts₁ y hyV₁, hVerts₂ y hyV₂⟩
      rcases hx_ab with rfl | rfl <;> rcases hy_ab with rfl | rfl
      · exact hxy rfl
      · exact hab_not₁ he₁
      · exact hba_not₂ he₂
      · exact hxy rfl

    have hDirS_nd : (annDirEdges S).Nodup := by
      rw [hDirS_eq]
      exact List.nodup_append.mpr ⟨hOri₁.2.1, hOri₂.2.1,
        fun e₁ he₁ e₂ he₂ hEq => hDirDisj e₁ he₁ (hEq ▸ he₂)⟩

    have hS_nd : S.Nodup := by
      refine List.nodup_append.mpr ⟨hOri₁.1, hOri₂.1, ?_⟩
      intro t₁ ht₁ t₂ ht₂ hEq
      subst hEq
      exact hDirDisj (t₁.1, t₁.2.1)
        (List.mem_flatMap.mpr ⟨t₁, ht₁, by simp⟩)
        (List.mem_flatMap.mpr ⟨t₁, ht₂, by simp⟩)

    
    have hVertsAppend : ∀ v : R3,
        v ∈ annSurfVerts S ↔ v ∈ annSurfVerts S₁ ∨ v ∈ annSurfVerts S₂ := by
      intro v
      simp only [hMemVerts, S, List.mem_append, or_and_right, exists_or]

    have hVertsInC : ∀ v ∈ annSurfVerts S, v ∈ C₁ ∨ v ∈ C₂ := by
      intro v hv
      rcases (hVertsAppend v).mp hv with hv₁ | hv₂
      · exact Or.inl (hVerts₁ v hv₁)
      · exact Or.inr (hVerts₂ v hv₂)

    have hFansS : ∀ v ∈ annSurfVerts S, IsValidVertexFan (annLinkArrows S v) v := by
      intro v hv
      have hLinkApp : annLinkArrows S v = annLinkArrows S₁ v ++ annLinkArrows S₂ v :=
        List.filterMap_append
      rw [hLinkApp]
      by_cases hv₁ : v ∈ annSurfVerts S₁
      · by_cases hv₂ : v ∈ annSurfVerts S₂
        · rcases (hInterC v).mp ⟨hVerts₁ v hv₁, hVerts₂ v hv₂⟩ with hva | hvb
          · rw [hva]
            exact hGlueFanAt S₁ S₂ C₁ C₂ p_a p_b hDist₁ hDist₂
              hOri₁.2.2.2.2 hOri₂.2.2.2.2 hVerts₁ hVerts₂ hInterC
              hba_dir₁ hab_not₁ hab_dir₂ hba_not₂
          · rw [hvb]
            have hInterSwap : ∀ u : R3, u ∈ C₂ ∧ u ∈ C₁ ↔ u = p_b ∨ u = p_a := by
              intro u; rw [and_comm, hInterC, or_comm]
            have hFanSwap := hGlueFanAt S₂ S₁ C₂ C₁ p_b p_a hDist₂ hDist₁
              hOri₂.2.2.2.2 hOri₁.2.2.2.2 hVerts₂ hVerts₁ hInterSwap
              hab_dir₂ hba_not₂ hba_dir₁ hab_not₁
            exact hFanPerm (List.perm_append_comm) hFanSwap
        · rw [hLinkNilOfNotMem S₂ v hv₂, List.append_nil]
          exact hOri₁.2.2.2.2 v hv₁
      · have hv₂ : v ∈ annSurfVerts S₂ :=
          ((hVertsAppend v).mp hv).resolve_left hv₁
        rw [hLinkNilOfNotMem S₁ v hv₁, List.nil_append]
        exact hOri₂.2.2.2.2 v hv₂

    have hOriS : IsOrientedTriSurf2 S :=
      ⟨hS_nd, hDirS_nd, hNonColS, hConformS, hFansS⟩

    
    have hNdCyc₁ : (cycleDirEdges C₁).Nodup := hBdry₁.nodup_iff.mp (hOri₁.2.1.filter _)
    have hNdCyc₂ : (cycleDirEdges C₂).Nodup := hBdry₂.nodup_iff.mp (hOri₂.2.1.filter _)
    have hNdBrhs : ((cycleDirEdges C₁).erase (p_b, p_a) ++
        (cycleDirEdges C₂).erase (p_a, p_b)).Nodup := by
      refine List.nodup_append.mpr ⟨hNdCyc₁.erase _, hNdCyc₂.erase _, ?_⟩
      intro e₁ he₁ e₂ he₂ hEq
      subst hEq
      have hb₁ := hBdry₁.mem_iff.mpr (List.mem_of_mem_erase he₁)
      have hb₂ := hBdry₂.mem_iff.mpr (List.mem_of_mem_erase he₂)
      exact hDirDisj e₁ ((hMemBdry S₁ e₁).mp hb₁).1 ((hMemBdry S₂ e₁).mp hb₂).1

    have hNdBdryS : (annBdryEdges S).Nodup := hDirS_nd.filter _
    have hBdryPermS : (annBdryEdges S).Perm
        ((cycleDirEdges C₁).erase (p_b, p_a) ++ (cycleDirEdges C₂).erase (p_a, p_b)) := by
      refine (List.perm_ext_iff_of_nodup hNdBdryS hNdBrhs).mpr ?_
      rintro ⟨x, y⟩
      rw [hMemBdry S (x, y), hDirS_eq, List.mem_append, List.mem_append, List.mem_append, not_or]
      constructor
      · rintro ⟨he₁ | he₂, hn₁, hn₂⟩
        · left
          have hC₁_mem : (x, y) ∈ cycleDirEdges C₁ :=
            hBdry₁.mem_iff.mp ((hMemBdry S₁ (x, y)).mpr ⟨he₁, hn₁⟩)
          have hne : (x, y) ≠ (p_b, p_a) := by
            rintro hEq
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact hn₂ hab_dir₂
          exact (List.mem_erase_of_ne hne).mpr hC₁_mem
        · right
          have hC₂_mem : (x, y) ∈ cycleDirEdges C₂ :=
            hBdry₂.mem_iff.mp ((hMemBdry S₂ (x, y)).mpr ⟨he₂, hn₂⟩)
          have hne : (x, y) ≠ (p_a, p_b) := by
            rintro hEq
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact hn₁ hba_dir₁
          exact (List.mem_erase_of_ne hne).mpr hC₂_mem
      · rintro (he₁ | he₂)
        · obtain ⟨hne, hC₁_mem⟩ := (List.Nodup.mem_erase_iff hNdCyc₁).mp he₁
          obtain ⟨hd₁, hn₁⟩ := (hMemBdry S₁ (x, y)).mp (hBdry₁.mem_iff.mpr hC₁_mem)
          refine ⟨Or.inl hd₁, hn₁, fun hd₂ => ?_⟩
          obtain ⟨hxy, hxV₁, hyV₁, _⟩ := hDirProps S₁ hDist₁ (x, y) hd₁
          obtain ⟨_, hyV₂, hxV₂, _⟩ := hDirProps S₂ hDist₂ (y, x) hd₂
          have hx_ab := (hInterC x).mp ⟨hVerts₁ x hxV₁, hVerts₂ x hxV₂⟩
          have hy_ab := (hInterC y).mp ⟨hVerts₁ y hyV₁, hVerts₂ y hyV₂⟩
          rcases hx_ab with rfl | rfl <;> rcases hy_ab with rfl | rfl
          · exact hxy rfl
          · exact hab_not₁ hd₁
          · exact hne rfl
          · exact hxy rfl
        · obtain ⟨hne, hC₂_mem⟩ := (List.Nodup.mem_erase_iff hNdCyc₂).mp he₂
          obtain ⟨hd₂, hn₂⟩ := (hMemBdry S₂ (x, y)).mp (hBdry₂.mem_iff.mpr hC₂_mem)
          refine ⟨Or.inr hd₂, fun hd₁ => ?_, hn₂⟩
          obtain ⟨hxy, hxV₂, hyV₂, _⟩ := hDirProps S₂ hDist₂ (x, y) hd₂
          obtain ⟨_, hyV₁, hxV₁, _⟩ := hDirProps S₁ hDist₁ (y, x) hd₁
          have hx_ab := (hInterC x).mp ⟨hVerts₁ x hxV₁, hVerts₂ x hxV₂⟩
          have hy_ab := (hInterC y).mp ⟨hVerts₁ y hyV₁, hVerts₂ y hyV₂⟩
          rcases hx_ab with rfl | rfl <;> rcases hy_ab with rfl | rfl
          · exact hxy rfl
          · exact hne rfl
          · exact hba_not₂ hd₂
          · exact hxy rfl

    
    have hLenBdry : (annBdryEdges S).length + 2 =
        (annBdryEdges S₁).length + (annBdryEdges S₂).length := by
      have hE₁ := List.length_erase_add_one hEdge₁
      have hE₂ := List.length_erase_add_one hEdge₂
      have hL₁ := hBdry₁.length_eq
      have hL₂ := hBdry₂.length_eq
      have hLS := hBdryPermS.length_eq
      rw [List.length_append] at hLS
      omega

    have hLenVerts : (annSurfVerts S).length + 2 =
        (annSurfVerts S₁).length + (annSurfVerts S₂).length := by
      let V₂_rem : List R3 := ((annSurfVerts S₂).erase p_a).erase p_b
      have hNd₂ := hNodupVerts S₂
      have hpb_in_er : p_b ∈ (annSurfVerts S₂).erase p_a :=
        (List.mem_erase_of_ne hpab.symm).mpr hpb_V₂
      have hEr₁ := List.length_erase_add_one hpa_V₂
      have hEr₂ := List.length_erase_add_one hpb_in_er
      have hNdApp : (annSurfVerts S₁ ++ V₂_rem).Nodup := by
        refine List.nodup_append.mpr ⟨hNodupVerts S₁, (hNd₂.erase p_a).erase p_b, ?_⟩
        intro v₁ hv₁ v₂ hv_rem hEq
        subst hEq
        obtain ⟨hv_ne_b, hv_er₁⟩ := (List.Nodup.mem_erase_iff (hNd₂.erase p_a)).mp hv_rem
        obtain ⟨hv_ne_a, hv₂⟩ := (List.Nodup.mem_erase_iff hNd₂).mp hv_er₁
        rcases (hInterC v₁).mp ⟨hVerts₁ v₁ hv₁, hVerts₂ v₁ hv₂⟩ with rfl | rfl
        · exact hv_ne_a rfl
        · exact hv_ne_b rfl
      have hPermVerts : (annSurfVerts S).Perm (annSurfVerts S₁ ++ V₂_rem) := by
        refine (List.perm_ext_iff_of_nodup (hNodupVerts S) hNdApp).mpr (fun v => ?_)
        rw [hVertsAppend v, List.mem_append]
        constructor
        · rintro (hv₁ | hv₂)
          · exact Or.inl hv₁
          · by_cases hva : v = p_a
            · subst hva; exact Or.inl hpa_V₁
            · by_cases hvb : v = p_b
              · subst hvb; exact Or.inl hpb_V₁
              · exact Or.inr ((List.mem_erase_of_ne hvb).mpr
                  ((List.mem_erase_of_ne hva).mpr hv₂))
        · rintro (hv₁ | hv_rem)
          · exact Or.inl hv₁
          · exact Or.inr (List.mem_of_mem_erase (List.mem_of_mem_erase hv_rem))
      have hLP := hPermVerts.length_eq
      rw [List.length_append] at hLP
      dsimp only [V₂_rem] at hLP
      omega

    have hChiS : annNegTwoChi S = -2 := by
      unfold annNegTwoChi at hChi₁ hChi₂ ⊢
      have hLenTri : S.length = S₁.length + S₂.length := List.length_append
      have hTriZ : (S.length : ℤ) = (S₁.length : ℤ) + (S₂.length : ℤ) := by
        exact_mod_cast hLenTri
      have hBdryZ : ((annBdryEdges S).length : ℤ) + 2 =
          ((annBdryEdges S₁).length : ℤ) + ((annBdryEdges S₂).length : ℤ) := by
        exact_mod_cast hLenBdry
      have hVertsZ : ((annSurfVerts S).length : ℤ) + 2 =
          ((annSurfVerts S₁).length : ℤ) + ((annSurfVerts S₂).length : ℤ) := by
        exact_mod_cast hLenVerts
      omega

    exact ⟨hNeS, hOriS, hVertsInC, hCarS, hBdryPermS, hChiS⟩

  
  
  
  let flip : AnnTri3 → AnnTri3 := fun t => (t.1, t.2.2, t.2.1)

  have hFlipInv : ∀ t : AnnTri3, flip (flip t) = t := by
    rintro ⟨_, _, _⟩; rfl

  have hFlipInj : Function.Injective flip :=
    Function.LeftInverse.injective hFlipInv

  have hSetFlip : ∀ t : AnnTri3,
      ({(flip t).1, (flip t).2.1, (flip t).2.2} : Set R3) = {t.1, t.2.1, t.2.2} := by
    intro t
    dsimp only [flip]
    rw [Set.pair_comm t.2.2 t.2.1]

  have hTriFlip : ∀ t : AnnTri3, annTriSet (flip t) = annTriSet t :=
    fun t => congrArg (convexHull ℝ) (hSetFlip t)

  have hCycleRev : ∀ L : List R3,
      ((cycleDirEdges L).map Prod.swap).Perm (cycleDirEdges L.reverse) := by
    intro L
    rcases eq_or_ne L.length 0 with hn0 | hn_ne
    · have hNil : L = [] := List.eq_nil_of_length_eq_zero hn0
      subst hNil
      simp [cycleDirEdges]
    · set n := L.length
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
      let σ : Fin n → Fin n := fun k =>
        if hk : k.val + 1 < n then ⟨n - 2 - k.val, by omega⟩ else ⟨n - 1, by omega⟩
      have hσ_inv : ∀ k : Fin n, σ (σ k) = k := by
        intro k
        apply Fin.ext
        by_cases hk : k.val + 1 < n
        · have hσk : σ k = ⟨n - 2 - k.val, by omega⟩ := dite_eq_left hk
          rw [hσk]
          have hk' : (⟨n - 2 - k.val, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
          have hσk2 : σ ⟨n - 2 - k.val, by omega⟩ = ⟨n - 2 - (n - 2 - k.val), by omega⟩ :=
            dite_eq_left hk'
          rw [hσk2]
          dsimp
          omega
        · have hσk : σ k = ⟨n - 1, by omega⟩ := dite_eq_right hk
          rw [hσk]
          have hk' : ¬ ((⟨n - 1, by omega⟩ : Fin n).val + 1 < n) := by dsimp; omega
          have hσk2 : σ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := dite_eq_right hk'
          rw [hσk2]
          dsimp
          omega
      have hσ_inj : Function.Injective σ := Function.LeftInverse.injective hσ_inv
      have hPerm_σ : ((List.finRange n).map σ).Perm (List.finRange n) := by
        refine (List.perm_ext_iff_of_nodup
          ((List.nodup_finRange n).map hσ_inj) (List.nodup_finRange n)).mpr (fun k => ?_)
        simp only [List.mem_finRange, iff_true, List.mem_map]
        exact ⟨σ k, trivial, hσ_inv k⟩
      let g : Fin n → R3 × R3 := fun i =>
        (L[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos), L[i.val]'i.isLt)
      have hLHS_eq : (cycleDirEdges L).map Prod.swap = (List.finRange n).map g := by
        unfold cycleDirEdges
        rw [List.map_map]
        rfl
      have hRHS_eq : (((List.finRange n).map σ).map g) = cycleDirEdges L.reverse := by
        have hLen1 : (((List.finRange n).map σ).map g).length = n := by simp
        have hLen2 : (cycleDirEdges L.reverse).length = n := by simp [cycleDirEdges, n]
        refine List.ext_getElem (hLen1.trans hLen2.symm) (fun k hk1 hk2 => ?_)
        have hk : k < n := hLen1 ▸ hk1
        have hGetL : (((List.finRange n).map σ).map g)[k]'hk1 = g (σ ⟨k, hk⟩) := by
          simp
        have hGetR : (cycleDirEdges L.reverse)[k]'hk2 =
            (L.reverse[k]'(by simp [n, hk]),
             L.reverse[(k + 1) % n]'(by simp [n]; exact Nat.mod_lt _ hn_pos)) := by
          simp [cycleDirEdges, n]
        rw [hGetL, hGetR, List.getElem_reverse, List.getElem_reverse]
        by_cases hk_lt : k + 1 < n
        · have hσ_val : σ ⟨k, hk⟩ = ⟨n - 2 - k, by omega⟩ := dite_eq_left hk_lt
          rw [hσ_val]
          dsimp only [g]
          have hm1 : ((n - 2 - k) + 1) % n = L.length - 1 - k := by
            have hlt' : (n - 2 - k) + 1 < n := by omega
            rw [Nat.mod_eq_of_lt hlt']
            omega
          have hm2 : n - 2 - k = L.length - 1 - (k + 1) % n := by
            rw [Nat.mod_eq_of_lt hk_lt]
            omega
          exact Prod.ext (by simp only [hm1]) (by simp only [hm2])
        · have hσ_val : σ ⟨k, hk⟩ = ⟨n - 1, by omega⟩ := dite_eq_right hk_lt
          rw [hσ_val]
          dsimp only [g]
          have hm1 : ((n - 1) + 1) % n = L.length - 1 - k := by
            have h1 : (n - 1) + 1 = n := by omega
            rw [h1, Nat.mod_self]
            omega
          have hm2 : n - 1 = L.length - 1 - (k + 1) % n := by
            have h1 : k + 1 = n := by omega
            rw [h1, Nat.mod_self]
            omega
          exact Prod.ext (by simp only [hm1]) (by simp only [hm2])
      rw [hLHS_eq, ← hRHS_eq]
      exact hPerm_σ.symm.map g

  have hDirFlip : ∀ K : List AnnTri3,
      (annDirEdges (K.map flip)).Perm ((annDirEdges K).map Prod.swap) := by
    intro K
    induction K with
    | nil => simp [annDirEdges]
    | cons t ts ih =>
      unfold annDirEdges at ih ⊢
      simp only [List.map_cons, List.flatMap_cons, List.map_append]
      have hHead : [(t.1, t.2.2), (t.2.2, t.2.1), (t.2.1, t.1)] =
          ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)].map Prod.swap).reverse := rfl
      dsimp only [flip]
      rw [hHead]
      exact (List.reverse_perm _).append ih

  have hClauseC : ∀ (S : List AnnTri3) (C : List R3),
      IsOrientedTriSurf2 S →
      (annBdryEdges S).Perm (cycleDirEdges C) →
      let S' : List AnnTri3 := S.map (fun t => (t.1, t.2.2, t.2.1))
      (S ≠ [] → S' ≠ []) ∧
      IsOrientedTriSurf2 S' ∧
      annSurfCarrier S' = annSurfCarrier S ∧
      (annBdryEdges S').Perm (cycleDirEdges C.reverse) ∧
      annNegTwoChi S' = annNegTwoChi S ∧
      (∀ τ' ∈ S', ∃ τ ∈ S, annTriSet τ' = annTriSet τ) := by
    intro S C hOri hBdry
    set S' : List AnnTri3 := S.map flip
    have hNeFlip : S ≠ [] → S' ≠ [] :=
      fun hNe hNil => hNe (List.map_eq_nil_iff.mp hNil)
    have hSubFlip : ∀ τ' ∈ S', ∃ τ ∈ S, annTriSet τ' = annTriSet τ := by
      intro τ' hτ'
      rcases List.mem_map.mp hτ' with ⟨τ, hτ, rfl⟩
      exact ⟨τ, hτ, hTriFlip τ⟩
    have hCarFlip : annSurfCarrier S' = annSurfCarrier S := by
      ext y
      simp only [annSurfCarrier, S', List.mem_map, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hy⟩
        exact ⟨t, ht, by rwa [hTriFlip t] at hy⟩
      · rintro ⟨t, ht, hy⟩
        exact ⟨flip t, ⟨t, ht, rfl⟩, by rwa [hTriFlip t]⟩

    have hS'_nd : S'.Nodup := hOri.1.map hFlipInj
    have hDirS'_nd : (annDirEdges S').Nodup :=
      (hDirFlip S).nodup_iff.mpr (hOri.2.1.map Prod.swap_injective)
    have hNonColS' : ∀ t' ∈ S', ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
      intro t' ht'
      rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
      rw [hSetFlip t]
      exact hOri.2.2.1 t ht
    have hConformS' : ∀ t₁' ∈ S', ∀ t₂' ∈ S',
        annTriSet t₁' ∩ annTriSet t₂' =
          convexHull ℝ (({t₁'.1, t₁'.2.1, t₁'.2.2} : Set R3) ∩
            ({t₂'.1, t₂'.2.1, t₂'.2.2} : Set R3)) := by
      intro t₁' ht₁' t₂' ht₂'
      rcases List.mem_map.mp ht₁' with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp ht₂' with ⟨t₂, ht₂, rfl⟩
      rw [hTriFlip t₁, hTriFlip t₂, hSetFlip t₁, hSetFlip t₂]
      exact hOri.2.2.2.1 t₁ ht₁ t₂ ht₂

    have hDirMemSwap : ∀ a b : R3, (a, b) ∈ annDirEdges S' ↔ (b, a) ∈ annDirEdges S := by
      intro a b
      rw [(hDirFlip S).mem_iff, List.mem_map]
      constructor
      · rintro ⟨⟨x, y⟩, hxy, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact hxy
      · intro hba
        exact ⟨(b, a), hba, rfl⟩

    have hNdBdryS' : (annBdryEdges S').Nodup := hDirS'_nd.filter _
    have hNdBdrySwap : ((annBdryEdges S).map Prod.swap).Nodup :=
      (hOri.2.1.filter _).map Prod.swap_injective
    have hBdryFlip : (annBdryEdges S').Perm ((annBdryEdges S).map Prod.swap) := by
      refine (List.perm_ext_iff_of_nodup hNdBdryS' hNdBdrySwap).mpr ?_
      rintro ⟨a, b⟩
      rw [hMemBdry S' (a, b), hDirMemSwap a b, hDirMemSwap b a, ← hMemBdry S (b, a), List.mem_map]
      constructor
      · intro hba
        exact ⟨(b, a), hba, rfl⟩
      · rintro ⟨⟨x, y⟩, hxy, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact hxy

    have hBdryS'_rev : (annBdryEdges S').Perm (cycleDirEdges C.reverse) :=
      hBdryFlip.trans ((hBdry.map Prod.swap).trans (hCycleRev C))

    have hVertsFlip : (annSurfVerts S').Perm (annSurfVerts S) := by
      refine (List.perm_ext_iff_of_nodup (hNodupVerts S') (hNodupVerts S)).mpr (fun v => ?_)
      simp only [hMemVerts, S', List.mem_map]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hv⟩
        rw [hSetFlip t] at hv
        exact ⟨t, ht, hv⟩
      · rintro ⟨t, ht, hv⟩
        exact ⟨flip t, ⟨t, ht, rfl⟩, by rwa [hSetFlip t]⟩

    have hChiFlip : annNegTwoChi S' = annNegTwoChi S := by
      unfold annNegTwoChi
      have hL1 : S'.length = S.length := List.length_map _
      have hL2 : (annBdryEdges S').length = (annBdryEdges S).length := by
        rw [hBdryFlip.length_eq, List.length_map]
      have hL3 : (annSurfVerts S').length = (annSurfVerts S).length := hVertsFlip.length_eq
      rw [hL1, hL2, hL3]

    have hLinkSwap : ∀ v : R3, annLinkArrows S' v = (annLinkArrows S v).map Prod.swap := by
      intro v
      unfold annLinkArrows
      change (S.map flip).filterMap (arrowFn v) = (S.filterMap (arrowFn v)).map Prod.swap
      rw [List.filterMap_map, List.map_filterMap]
      refine List.filterMap_congr (fun t ht => ?_)
      obtain ⟨h12, h23, h31⟩ := hNonColDist (hOri.2.2.1 t ht)
      have hf12 : (flip t).1 ≠ (flip t).2.1 := h31.symm
      have hf23 : (flip t).2.1 ≠ (flip t).2.2 := h23.symm
      have hf31 : (flip t).2.2 ≠ (flip t).1 := h12.symm
      by_cases hv1 : v = t.1
      · subst hv1
        have hL := hArrow1 (flip t)
        have hR := hArrow1 t
        dsimp only [Function.comp_apply]
        rw [hL, hR]; rfl
      · by_cases hv2 : v = t.2.1
        · subst hv2
          have hL := hArrow3 (flip t) hf23 hf31
          have hR := hArrow2 t h12
          dsimp only [Function.comp_apply]
          rw [hL, hR]; rfl
        · by_cases hv3 : v = t.2.2
          · subst hv3
            have hL := hArrow2 (flip t) hf12
            have hR := hArrow3 t h23 h31
            dsimp only [Function.comp_apply]
            rw [hL, hR]; rfl
          · have hL := hArrowNone v (flip t) hv1 hv3 hv2
            have hR := hArrowNone v t hv1 hv2 hv3
            dsimp only [Function.comp_apply]
            rw [hL, hR]; rfl

    have hFansS' : ∀ v ∈ annSurfVerts S', IsValidVertexFan (annLinkArrows S' v) v := by
      intro v hv'
      have hv : v ∈ annSurfVerts S := hVertsFlip.mem_iff.mp hv'
      obtain ⟨us, hus_nd, hv_not, hBr⟩ := hOri.2.2.2.2 v hv
      rw [hLinkSwap v]
      refine ⟨us.reverse, (List.reverse_perm us).nodup_iff.mpr hus_nd,
        by simpa using hv_not, ?_⟩
      rcases hBr with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
      · exact Or.inl ⟨by simpa using h3, (hPerm.map Prod.swap).trans (hCycleRev us)⟩
      · refine Or.inr ⟨by simpa using h2, ?_⟩
        have hLinRev : ((linPairs us).map Prod.swap).reverse = linPairs us.reverse := by
          have hLen1 : (((linPairs us).map Prod.swap).reverse).length = us.length - 1 := by
            simp [linPairs]
          have hLen2 : (linPairs us.reverse).length = us.length - 1 := by
            simp [linPairs]
          refine List.ext_getElem (hLen1.trans hLen2.symm) (fun k hk1 hk2 => ?_)
          have hk : k < us.length - 1 := hLen1 ▸ hk1
          have hGet1 : (((linPairs us).map Prod.swap).reverse)[k]'hk1 =
              (us[(us.length - 2 - k) + 1]'(by omega), us[us.length - 2 - k]'(by omega)) := by
            rw [List.getElem_reverse]
            have hsub : us.length - 1 - 1 - k = us.length - 2 - k := by omega
            simp [linPairs, hsub]
          have hGet2 : (linPairs us.reverse)[k]'hk2 =
              (us[us.length - 1 - k]'(by omega), us[us.length - 1 - (k + 1)]'(by omega)) := by
            simp [linPairs]
          rw [hGet1, hGet2]
          have idx1 : (us.length - 2 - k) + 1 = us.length - 1 - k := by omega
          have idx2 : us.length - 2 - k = us.length - 1 - (k + 1) := by omega
          exact Prod.ext (by simp only [idx1]) (by simp only [idx2])
        change ((annLinkArrows S v).map Prod.swap).Perm (linPairs us.reverse)
        rw [← hLinRev]
        exact (hPerm.map Prod.swap).trans (List.reverse_perm _).symm

    have hOriS' : IsOrientedTriSurf2 S' :=
      ⟨hS'_nd, hDirS'_nd, hNonColS', hConformS', hFansS'⟩
    exact ⟨hNeFlip, hOriS', hCarFlip, hBdryS'_rev, hChiFlip, hSubFlip⟩

  exact ⟨hClauseA, hClauseB, hClauseC⟩


theorem cut_surf_by_planes_preserves_sign_definite_bdry_edges (_hCut : CutSurfByPlanesProp)
    (planes : List (R3 × ℝ))
    (S : List AnnTri3)
    (hSurf : IsOrientedTriSurf2 S)
    (hPlanes : ∀ e ∈ annBdryEdges S, ∀ pl ∈ planes,
      (∀ y ∈ segment ℝ e.1 e.2, inner ℝ pl.1 y ≤ pl.2) ∨
      (∀ y ∈ segment ℝ e.1 e.2, pl.2 ≤ inner ℝ pl.1 y)) :
    (annBdryEdges (cutSurfByPlanes planes S)).Perm (annBdryEdges S) :=
by
  classical
  have hEdgeRoot : ∀ (w : R3) (b : ℝ) (p q : R3),
      (inner ℝ w p - b) * (inner ℝ w q - b) < 0 →
      edgeRoot w b p q = edgeRoot w b q p ∧
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ edgeRoot w b p q = α • p + β • q := by
    intro w b p q hpq
    let hp : ℝ := inner ℝ w p - b
    let hq : ℝ := inner ℝ w q - b
    have hpq' : hp * hq < 0 := hpq
    have hdiff_ne : hq - hp ≠ 0 := by
      intro h0
      have heq : hp = hq := by linarith
      have hnn : 0 ≤ hp * hq := by rw [heq]; exact mul_self_nonneg hq
      linarith
    have hdiff_ne' : hp - hq ≠ 0 := by
      intro h0; apply hdiff_ne; linarith
    have hFormula : ∀ (u v : R3), (inner ℝ w u - b) * (inner ℝ w v - b) < 0 →
        let hu := inner ℝ w u - b
        let hv := inner ℝ w v - b
        edgeRoot w b u v = (hv / (hv - hu)) • u + (-hu / (hv - hu)) • v := by
      intro u v huv
      dsimp only
      let hu := inner ℝ w u - b
      let hv := inner ℝ w v - b
      have hvu_ne : hv - hu ≠ 0 := by
        intro h0
        have heq : hu = hv := by linarith
        have hnn : 0 ≤ hu * hv := by rw [heq]; exact mul_self_nonneg hv
        have huv' : hu * hv < 0 := huv
        linarith
      have huv_ne : hu - hv ≠ 0 := by
        intro h0; apply hvu_ne; linarith
      unfold edgeRoot
      split_ifs
      · have hc1 : 1 - -hu / (hv - hu) = hv / (hv - hu) := by
          field_simp [hvu_ne]; ring
        change (1 - -hu / (hv - hu)) • u + (-hu / (hv - hu)) • v =
          (hv / (hv - hu)) • u + (-hu / (hv - hu)) • v
        rw [hc1]
      · have hc1 : 1 - -hv / (hu - hv) = -hu / (hv - hu) := by
          field_simp [hvu_ne, huv_ne]; ring
        have hc2 : -hv / (hu - hv) = hv / (hv - hu) := by
          field_simp [hvu_ne, huv_ne]; ring
        change (1 - -hv / (hu - hv)) • v + (-hv / (hu - hv)) • u =
          (hv / (hv - hu)) • u + (-hu / (hv - hu)) • v
        rw [hc1, hc2, add_comm]
    have hqp' : (inner ℝ w q - b) * (inner ℝ w p - b) < 0 := by
      change hq * hp < 0; linarith
    have hEq_pq : edgeRoot w b p q = (hq / (hq - hp)) • p + (-hp / (hq - hp)) • q :=
      hFormula p q hpq
    have hEq_qp : edgeRoot w b q p = (hp / (hp - hq)) • q + (-hq / (hp - hq)) • p :=
      hFormula q p hqp'
    have hSymm : edgeRoot w b p q = edgeRoot w b q p := by
      rw [hEq_pq, hEq_qp]
      have hc1 : hp / (hp - hq) = -hp / (hq - hp) := by
        field_simp [hdiff_ne, hdiff_ne']; ring
      have hc2 : -hq / (hp - hq) = hq / (hq - hp) := by
        field_simp [hdiff_ne, hdiff_ne']; ring
      rw [hc1, hc2, add_comm]
    refine ⟨hSymm, hq / (hq - hp), -hp / (hq - hp), ?_, ?_, ?_, hEq_pq⟩
    · rcases lt_trichotomy hp 0 with hlt | hzero | hgt
      · have hq_pos : 0 < hq := by nlinarith
        exact div_pos hq_pos (by linarith)
      · exfalso; rw [hzero, zero_mul] at hpq'; exact lt_irrefl 0 hpq'
      · have hq_neg : hq < 0 := by nlinarith
        exact div_pos_of_neg_of_neg hq_neg (by linarith)
    · rcases lt_trichotomy hp 0 with hlt | hzero | hgt
      · have hq_pos : 0 < hq := by nlinarith
        exact div_pos (by linarith) (by linarith)
      · exfalso; rw [hzero, zero_mul] at hpq'; exact lt_irrefl 0 hpq'
      · have hq_neg : hq < 0 := by nlinarith
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · field_simp [hdiff_ne]; ring

  have hNotMemOpp : ∀ (a c d : R3) {α β : ℝ},
      ¬ Collinear ℝ ({a, c, d} : Set R3) →
      0 < α → α + β = 1 →
      α • a + β • c ∉ convexHull ℝ ({c, d} : Set R3) := by
    intro a c d α β hNC hα hsum hMem
    rw [convexHull_pair] at hMem
    rcases hMem with ⟨u, v, _, _, huv, hEq⟩
    have hα_ne : α ≠ 0 := ne_of_gt hα
    have h1 : v • (d - c) + α • c + β • c = u • c + v • d := by
      have hu' : u = 1 - v := by linarith
      rw [hu', smul_sub, sub_smul, one_smul, add_assoc, ← add_smul, hsum, one_smul]
      abel
    have h2 : v • (d - c) + α • c = α • a :=
      add_right_cancel (h1.trans hEq)
    have ha_eq : a = (α⁻¹ * v) • (d - c) + c := by
      apply smul_right_injective R3 hα_ne
      dsimp only
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ hα_ne, h2]
    apply hNC
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨c, d - c, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨α⁻¹ * v, by simp only [vadd_eq_add]; exact ha_eq⟩
    · exact ⟨0, by simp [vadd_eq_add]⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩

  have hThreeSetSub : ∀ (v₀ v₁ v₂ x y z : R3),
      x ∈ ({v₀, v₁, v₂} : Set R3) →
      y ∈ ({v₀, v₁, v₂} : Set R3) →
      z ∈ ({v₀, v₁, v₂} : Set R3) →
      x ≠ y → x ≠ z → y ≠ z →
      ({v₀, v₁, v₂} : Set R3) ⊆ {x, y, z} := by
    intro v₀ v₁ v₂ x y z hx hy hz hxy hxz hyz
    let A : Finset R3 := {v₀, v₁, v₂}
    let B : Finset R3 := {x, y, z}
    have hBA : B ⊆ A := by
      intro u hu
      simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
      rcases hu with rfl | rfl | rfl <;> assumption
    have hx_not : x ∉ ({y, z} : Finset R3) := by simp [hxy, hxz]
    have hy_not : y ∉ ({z} : Finset R3) := by simp [hyz]
    have hB_card : B.card = 3 := by
      dsimp only [B]
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
        Finset.card_singleton]
    have hA_card : A.card ≤ 3 := by
      dsimp only [A]
      calc ({v₀, v₁, v₂} : Finset R3).card
          ≤ ({v₁, v₂} : Finset R3).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({v₂} : Finset R3).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by rw [Finset.card_singleton]
    have hAB : A = B := (Finset.eq_of_subset_of_card_le hBA (by omega)).symm
    intro u hu
    have huA : u ∈ A := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton]
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hu
    rw [hAB] at huA
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at huA
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using huA

  have hFresh : ∀ (K : List AnnTri3), IsOrientedTriSurf2 K →
      ∀ (w : R3) (b : ℝ) (t' : AnnTri3), t' ∈ K →
      ∀ e ∈ ([(t'.1, t'.2.1), (t'.2.1, t'.2.2), (t'.2.2, t'.1)] : List (R3 × R3)),
      (inner ℝ w e.1 - b) * (inner ℝ w e.2 - b) < 0 →
      ∀ t ∈ K, edgeRoot w b e.1 e.2 ∉ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro K hK w b t' ht' e he hpq t ht hMt
    let p := e.1
    let q := e.2
    let M := edgeRoot w b p q
    obtain ⟨_, α, β, hα, hβ, hsum, hM_eq⟩ := hEdgeRoot w b p q hpq
    change M = α • p + β • q at hM_eq
    have hVt'_ex : ∃ r : R3, ({t'.1, t'.2.1, t'.2.2} : Set R3) = {p, q, r} := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with he1 | he2 | he3
      · refine ⟨t'.2.2, ?_⟩
        have hp : p = t'.1 := congrArg Prod.fst he1
        have hq : q = t'.2.1 := congrArg Prod.snd he1
        rw [hp, hq]
      · refine ⟨t'.1, ?_⟩
        have hp : p = t'.2.1 := congrArg Prod.fst he2
        have hq : q = t'.2.2 := congrArg Prod.snd he2
        rw [hp, hq]
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · refine ⟨t'.2.1, ?_⟩
        have hp : p = t'.2.2 := congrArg Prod.fst he3
        have hq : q = t'.1 := congrArg Prod.snd he3
        rw [hp, hq]
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    obtain ⟨r, hVt'_eq⟩ := hVt'_ex
    have hNC_pqr : ¬ Collinear ℝ ({p, q, r} : Set R3) := by
      have hnc := hK.2.2.1 t' ht'
      rwa [hVt'_eq] at hnc
    have hNC_qpr : ¬ Collinear ℝ ({q, p, r} : Set R3) := by
      have hset : ({q, p, r} : Set R3) = {p, q, r} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset]
    have hM_t : M ∈ annTriSet t := subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) hMt
    have hM_seg : M ∈ segment ℝ p q :=
      ⟨α, β, le_of_lt hα, le_of_lt hβ, hsum, hM_eq.symm⟩
    have hM_t' : M ∈ annTriSet t' := by
      unfold annTriSet
      rw [hVt'_eq]
      exact segment_subset_convexHull (by simp) (by simp) hM_seg
    have hM_inter : M ∈ convexHull ℝ
        (({t.1, t.2.1, t.2.2} : Set R3) ∩ ({t'.1, t'.2.1, t'.2.2} : Set R3)) := by
      rw [← hK.2.2.2.1 t ht t' ht']
      exact ⟨hM_t, hM_t'⟩
    rw [hVt'_eq] at hM_inter
    have hp_Vt : p ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      by_contra hp_not
      have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ∩ {p, q, r} ⊆ {q, r} := by
        rintro x ⟨hx1, hx2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx2 ⊢
        rcases hx2 with rfl | rfl | rfl
        · exact False.elim (hp_not hx1)
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hM_qr : M ∈ convexHull ℝ ({q, r} : Set R3) := convexHull_mono hSub hM_inter
      rw [show M = α • p + β • q from hM_eq] at hM_qr
      exact hNotMemOpp p q r hNC_pqr hα hsum hM_qr
    have hq_Vt : q ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      by_contra hq_not
      have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ∩ {p, q, r} ⊆ {p, r} := by
        rintro x ⟨hx1, hx2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx2 ⊢
        rcases hx2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hq_not hx1)
        · exact Or.inr rfl
      have hM_pr : M ∈ convexHull ℝ ({p, r} : Set R3) := convexHull_mono hSub hM_inter
      have hM_eq' : M = β • q + α • p := by rw [hM_eq, add_comm]
      rw [hM_eq'] at hM_pr
      exact hNotMemOpp q p r hNC_qpr hβ (by linarith) hM_pr
    have hp_ne_q : p ≠ q := by
      intro heq
      have hnn : 0 ≤ (inner ℝ w q - b) * (inner ℝ w q - b) := mul_self_nonneg _
      change (inner ℝ w p - b) * (inner ℝ w q - b) < 0 at hpq
      rw [heq] at hpq
      linarith
    have hM_ne_p : M ≠ p := by
      intro heq
      have h1 : α • p + β • q = α • p + β • p := by
        calc α • p + β • q = M := hM_eq.symm
          _ = (1 : ℝ) • p := by rw [heq, one_smul]
          _ = (α + β) • p := by rw [hsum]
          _ = α • p + β • p := add_smul α β p
      have h2 : β • q = β • p := add_left_cancel h1
      exact hp_ne_q (smul_right_injective R3 (ne_of_gt hβ) h2).symm
    have hM_ne_q : M ≠ q := by
      intro heq
      have h1 : α • p + β • q = α • q + β • q := by
        calc α • p + β • q = M := hM_eq.symm
          _ = (1 : ℝ) • q := by rw [heq, one_smul]
          _ = (α + β) • q := by rw [hsum]
          _ = α • q + β • q := add_smul α β q
      have h2 : α • p = α • q := add_right_cancel h1
      exact hp_ne_q (smul_right_injective R3 (ne_of_gt hα) h2)
    have hVt_sub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ {M, p, q} :=
      hThreeSetSub t.1 t.2.1 t.2.2 M p q hMt hp_Vt hq_Vt hM_ne_p hM_ne_q hp_ne_q
    have hCol_Mpq : Collinear ℝ ({M, p, q} : Set R3) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p, q - p, ?_⟩
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨β, ?_⟩
        simp only [vadd_eq_add]
        have hα' : α = 1 - β := by linarith
        rw [hM_eq, hα', sub_smul, one_smul, smul_sub]
        abel
      · exact ⟨0, by simp [vadd_eq_add]⟩
      · exact ⟨1, by simp [vadd_eq_add]⟩
    exact hK.2.2.1 t ht (Collinear.subset hVt_sub hCol_Mpq)

  have hSingle : ∀ (w : R3) (b : ℝ) (K : List AnnTri3),
      IsOrientedTriSurf2 K →
      (∀ e ∈ annBdryEdges K,
        (∀ y ∈ segment ℝ e.1 e.2, inner ℝ w y ≤ b) ∨
        (∀ y ∈ segment ℝ e.1 e.2, b ≤ inner ℝ w y)) →
      (annBdryEdges (cutSurfByPlane w b K)).Perm (annBdryEdges K) := by
    intro w b K hK hSign1
    let h : R3 → ℝ := fun x => inner ℝ w x - b
    let triEdges : AnnTri3 → List (R3 × R3) :=
      fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]
    let LocalSpec : AnnTri3 → List AnnTri3 → Prop := fun τ L =>
      (∀ e ∈ triEdges τ, ¬ (h e.1 * h e.2 < 0) → e ∈ annDirEdges L) ∧
      (∀ e ∈ triEdges τ, h e.1 * h e.2 < 0 →
        (e.1, edgeRoot w b e.1 e.2) ∈ annDirEdges L ∧
        (edgeRoot w b e.1 e.2, e.2) ∈ annDirEdges L) ∧
      (∀ e' ∈ annDirEdges L,
        (e' ∈ triEdges τ ∧ ¬ (h e'.1 * h e'.2 < 0)) ∨
        (∃ e ∈ triEdges τ, h e.1 * h e.2 < 0 ∧
          (e' = (e.1, edgeRoot w b e.1 e.2) ∨ e' = (edgeRoot w b e.1 e.2, e.2))) ∨
        ((e'.2, e'.1) ∈ annDirEdges L ∧
          ∃ e ∈ triEdges τ, h e.1 * h e.2 < 0 ∧
            (e'.1 = edgeRoot w b e.1 e.2 ∨ e'.2 = edgeRoot w b e.1 e.2)))
    have hTriEdges_rot : ∀ (τ : AnnTri3) (e : R3 × R3),
        e ∈ triEdges (τ.2.1, τ.2.2, τ.1) ↔ e ∈ triEdges τ := by
      intro τ e
      dsimp only [triEdges]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    have hSpec_rot : ∀ (τ : AnnTri3) (L : List AnnTri3),
        LocalSpec (τ.2.1, τ.2.2, τ.1) L → LocalSpec τ L := by
      intro τ L ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · intro e he hneg
        exact h1 e ((hTriEdges_rot τ e).mpr he) hneg
      · intro e he hlt
        exact h2 e ((hTriEdges_rot τ e).mpr he) hlt
      · intro e' he'
        rcases h3 e' he' with ⟨hmem, hneg⟩ | ⟨e, hmem, hlt, heq⟩ | ⟨hrev, e, hmem, hlt, hend⟩
        · exact Or.inl ⟨(hTriEdges_rot τ e').mp hmem, hneg⟩
        · exact Or.inr (Or.inl ⟨e, (hTriEdges_rot τ e).mp hmem, hlt, heq⟩)
        · exact Or.inr (Or.inr ⟨hrev, e, (hTriEdges_rot τ e).mp hmem, hlt, hend⟩)
    have hSpec_B1 : ∀ (a c d : R3),
        ((0 ≤ h a ∧ 0 ≤ h c ∧ 0 ≤ h d) ∨ (h a ≤ 0 ∧ h c ≤ 0 ∧ h d ≤ 0)) →
        LocalSpec (a, c, d) [(a, c, d)] := by
      intro a c d hB1
      have hNonneg : ∀ e ∈ triEdges (a, c, d), ¬ (h e.1 * h e.2 < 0) := by
        intro e he
        dsimp only [triEdges] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases hB1 with ⟨ha, hc, hd⟩ | ⟨ha, hc, hd⟩
        · rcases he with rfl | rfl | rfl <;>
            exact not_lt.mpr (mul_nonneg (by assumption) (by assumption))
        · rcases he with rfl | rfl | rfl <;>
            exact not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos (by assumption) (by assumption))
      have hDE : annDirEdges [(a, c, d)] = triEdges (a, c, d) := by
        simp [annDirEdges, triEdges]
      refine ⟨?_, ?_, ?_⟩
      · intro e he _; rw [hDE]; exact he
      · intro e he hlt; exact False.elim (hNonneg e he hlt)
      · intro e' he'; rw [hDE] at he'; exact Or.inl ⟨he', hNonneg e' he'⟩
    have hSpec_T1 : ∀ (a c d : R3),
        h a = 0 → h c * h d < 0 →
        LocalSpec (a, c, d) [(a, c, edgeRoot w b c d), (a, edgeRoot w b c d, d)] := by
      intro a c d ha0 hcd
      let M := edgeRoot w b c d
      let L₁ : List AnnTri3 := [(a, c, M), (a, M, d)]
      have hDE : annDirEdges L₁ = [(a, c), (c, M), (M, a), (a, M), (M, d), (d, a)] := by
        simp [L₁, annDirEdges]
      have hac_nlt : ¬ (h a * h c < 0) := by rw [ha0, zero_mul]; exact lt_irrefl 0
      have hda_nlt : ¬ (h d * h a < 0) := by rw [ha0, mul_zero]; exact lt_irrefl 0
      have hcd_mem : (c, d) ∈ triEdges (a, c, d) := by simp [triEdges]
      refine ⟨?_, ?_, ?_⟩
      · intro e he hneg
        rw [hDE]
        dsimp only [triEdges] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hneg hcd)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · intro e he hlt
        rw [hDE]
        dsimp only [triEdges] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with rfl | rfl | rfl
        · exact False.elim (hac_nlt hlt)
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
        · exact False.elim (hda_nlt hlt)
      · intro e' he'
        rw [hDE] at he' ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨by simp [triEdges], hac_nlt⟩
        · exact Or.inr (Or.inl ⟨(c, d), hcd_mem, hcd, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨by simp, (c, d), hcd_mem, hcd, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨by simp, (c, d), hcd_mem, hcd, Or.inr rfl⟩)
        · exact Or.inr (Or.inl ⟨(c, d), hcd_mem, hcd, Or.inr rfl⟩)
        · exact Or.inl ⟨by simp [triEdges], hda_nlt⟩
    have hSpec_T2 : ∀ (a c d : R3),
        h a * h c < 0 → h a * h d < 0 →
        LocalSpec (a, c, d)
          [(a, edgeRoot w b a c, edgeRoot w b a d),
           (edgeRoot w b a c, c, d),
           (edgeRoot w b a c, d, edgeRoot w b a d)] := by
      intro a c d hac had
      let M₁ := edgeRoot w b a c
      let M₂ := edgeRoot w b a d
      let L₂ : List AnnTri3 := [(a, M₁, M₂), (M₁, c, d), (M₁, d, M₂)]
      have hDE : annDirEdges L₂ =
          [(a, M₁), (M₁, M₂), (M₂, a), (M₁, c), (c, d), (d, M₁), (M₁, d), (d, M₂), (M₂, M₁)] := by
        simp [L₂, annDirEdges]
      have hcd_nlt : ¬ (h c * h d < 0) := by
        have hpos : 0 < h c * h d := by
          rcases lt_trichotomy (h a) 0 with ha | ha | ha
          · exact mul_pos (by nlinarith) (by nlinarith)
          · exfalso; rw [ha, zero_mul] at hac; exact lt_irrefl 0 hac
          · exact mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
        exact not_lt.mpr (le_of_lt hpos)
      have hda : h d * h a < 0 := by linarith
      have hSymm_da : edgeRoot w b d a = M₂ := (hEdgeRoot w b a d had).1.symm
      have hac_mem : (a, c) ∈ triEdges (a, c, d) := by simp [triEdges]
      have hda_mem : (d, a) ∈ triEdges (a, c, d) := by simp [triEdges]
      refine ⟨?_, ?_, ?_⟩
      · intro e he hneg
        rw [hDE]
        dsimp only [triEdges] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact False.elim (hneg hac)
        · simp
        · exact False.elim (hneg hda)
      · intro e he hlt
        rw [hDE]
        dsimp only [triEdges] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨by simp [M₁], by simp [M₁]⟩
        · exact False.elim (hcd_nlt hlt)
        · dsimp only
          rw [hSymm_da]
          exact ⟨by simp, by simp⟩
      · intro e' he'
        rw [hDE] at he' ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨(a, c), hac_mem, hac, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨by simp, (a, c), hac_mem, hac, Or.inl rfl⟩)
        · exact Or.inr (Or.inl ⟨(d, a), hda_mem, hda, Or.inr (by dsimp; rw [hSymm_da])⟩)
        · exact Or.inr (Or.inl ⟨(a, c), hac_mem, hac, Or.inr rfl⟩)
        · exact Or.inl ⟨by simp [triEdges], hcd_nlt⟩
        · exact Or.inr (Or.inr ⟨by simp, (a, c), hac_mem, hac, Or.inr rfl⟩)
        · exact Or.inr (Or.inr ⟨by simp, (a, c), hac_mem, hac, Or.inl rfl⟩)
        · exact Or.inr (Or.inl ⟨(d, a), hda_mem, hda, Or.inl (by dsimp; rw [hSymm_da])⟩)
        · exact Or.inr (Or.inr ⟨by simp, (a, c), hac_mem, hac, Or.inr rfl⟩)
    have hZero_neg : ∀ {x y z : ℝ},
        ¬ ((0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0)) →
        x = 0 → y * z < 0 := by
      intro x y z hnB hx
      rcases lt_trichotomy y 0 with hy | rfl | hy <;>
        rcases lt_trichotomy z 0 with hz | rfl | hz
      · exfalso; exact hnB (Or.inr ⟨by linarith, by linarith, by linarith⟩)
      · exfalso; exact hnB (Or.inr ⟨by linarith, by linarith, by linarith⟩)
      · nlinarith
      · exfalso; exact hnB (Or.inr ⟨by linarith, by linarith, by linarith⟩)
      · exfalso; exact hnB (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      · exfalso; exact hnB (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      · nlinarith
      · exfalso; exact hnB (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      · exfalso; exact hnB (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    have hCutTri : ∀ t : AnnTri3, LocalSpec t (cutTriByPlane w b t) := by
      rintro ⟨p₀, p₁, p₂⟩
      unfold cutTriByPlane
      dsimp only
      split_ifs with d1 d2 d3 d4 d5 d6
      · simp only [decide_eq_true_eq] at d1
        exact hSpec_B1 p₀ p₁ p₂ d1
      · simp only [decide_eq_true_eq] at d1 d2
        exact hSpec_T1 p₀ p₁ p₂ d2 (hZero_neg d1 d2)
      · simp only [decide_eq_true_eq] at d1 d2 d3
        refine hSpec_rot (p₀, p₁, p₂) _ (hSpec_T1 p₁ p₂ p₀ d3 (hZero_neg ?_ d3))
        tauto
      · simp only [decide_eq_true_eq] at d1 d2 d3 d4
        refine hSpec_rot (p₀, p₁, p₂) _
          (hSpec_rot (p₁, p₂, p₀) _ (hSpec_T1 p₂ p₀ p₁ d4 (hZero_neg ?_ d4)))
        tauto
      · simp only [decide_eq_true_eq] at d5
        exact hSpec_T2 p₀ p₁ p₂ d5.1 d5.2
      · simp only [decide_eq_true_eq] at d6
        exact hSpec_rot (p₀, p₁, p₂) _ (hSpec_T2 p₁ p₂ p₀ d6.1 d6.2)
      · simp only [decide_eq_true_eq] at d1 d2 d3 d4 d5 d6
        have h7 : h p₂ * h p₀ < 0 ∧ h p₂ * h p₁ < 0 := by
          rcases lt_or_gt_of_ne d2 with hp0 | hp0 <;>
            rcases lt_or_gt_of_ne d3 with hp1 | hp1 <;>
            rcases lt_or_gt_of_ne d4 with hp2 | hp2
          · exfalso; exact d1 (Or.inr ⟨by linarith, by linarith, by linarith⟩)
          · exact ⟨by nlinarith, by nlinarith⟩
          · exfalso; exact d6 ⟨by nlinarith, by nlinarith⟩
          · exfalso; exact d5 ⟨by nlinarith, by nlinarith⟩
          · exfalso; exact d5 ⟨by nlinarith, by nlinarith⟩
          · exfalso; exact d6 ⟨by nlinarith, by nlinarith⟩
          · exact ⟨by nlinarith, by nlinarith⟩
          · exfalso; exact d1 (Or.inl ⟨by linarith, by linarith, by linarith⟩)
        exact hSpec_rot (p₀, p₁, p₂) _
          (hSpec_rot (p₁, p₂, p₀) _ (hSpec_T2 p₂ p₀ p₁ h7.1 h7.2))
    let K₁ := cutSurfByPlane w b K
    have hMemBdry : ∀ (M_list : List AnnTri3) (e : R3 × R3),
        e ∈ annBdryEdges M_list ↔ e ∈ annDirEdges M_list ∧ (e.2, e.1) ∉ annDirEdges M_list := by
      intro M_list e
      unfold annBdryEdges
      rw [List.mem_filter]
      exact and_congr_right' (@decide_eq_true_iff _ (Classical.propDecidable _))
    have hMemDir : ∀ (M_list : List AnnTri3) (e : R3 × R3),
        e ∈ annDirEdges M_list ↔ ∃ t ∈ M_list, e ∈ triEdges t := by
      intro M_list e
      unfold annDirEdges
      exact List.mem_flatMap
    have hMemDir1 : ∀ e' : R3 × R3,
        e' ∈ annDirEdges K₁ ↔ ∃ t ∈ K, e' ∈ annDirEdges (cutTriByPlane w b t) := by
      intro e'
      rw [hMemDir]
      constructor
      · rintro ⟨τ, hτ, he'⟩
        rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_t⟩
        exact ⟨t, ht, (hMemDir _ _).mpr ⟨τ, hτ_t, he'⟩⟩
      · rintro ⟨t, ht, he'⟩
        rcases (hMemDir _ _).mp he' with ⟨τ, hτ_t, he'τ⟩
        exact ⟨τ, List.mem_flatMap.mpr ⟨t, ht, hτ_t⟩, he'τ⟩
    have hBdryNonneg : ∀ e ∈ annBdryEdges K, ¬ (h e.1 * h e.2 < 0) := by
      intro e he
      have hmem1 : e.1 ∈ segment ℝ e.1 e.2 := left_mem_segment ℝ e.1 e.2
      have hmem2 : e.2 ∈ segment ℝ e.1 e.2 := right_mem_segment ℝ e.1 e.2
      rcases hSign1 e he with hle | hge
      · have h1 : h e.1 ≤ 0 := sub_nonpos.mpr (hle e.1 hmem1)
        have h2 : h e.2 ≤ 0 := sub_nonpos.mpr (hle e.2 hmem2)
        exact not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos h1 h2)
      · have h1 : 0 ≤ h e.1 := sub_nonneg.mpr (hge e.1 hmem1)
        have h2 : 0 ≤ h e.2 := sub_nonneg.mpr (hge e.2 hmem2)
        exact not_lt.mpr (mul_nonneg h1 h2)
    have hIntPair : ∀ e ∈ annDirEdges K, h e.1 * h e.2 < 0 → (e.2, e.1) ∈ annDirEdges K := by
      intro e he hlt
      by_contra hnopp
      exact hBdryNonneg e ((hMemBdry K e).mpr ⟨he, hnopp⟩) hlt
    have hK₁_surf : IsOrientedTriSurf2 K₁ := (_hCut [(w, b)] K hK).2.1
    have hNodup_K : (annBdryEdges K).Nodup := hK.2.1.filter _
    have hNodup_K₁ : (annBdryEdges K₁).Nodup := hK₁_surf.2.1.filter _
    rw [List.perm_ext_iff_of_nodup hNodup_K₁ hNodup_K]
    intro e'
    rw [hMemBdry K₁ e', hMemBdry K e']
    constructor
    · rintro ⟨he'_in, he'_not⟩
      rcases (hMemDir1 e').mp he'_in with ⟨t, ht, he'_t⟩
      rcases (hCutTri t).2.2 e' he'_t with
        ⟨he'_tri, he'_nlt⟩ | ⟨e, he_tri, he_lt, he'_half⟩ | ⟨he'_rev, _⟩
      · refine ⟨(hMemDir K e').mpr ⟨t, ht, he'_tri⟩, ?_⟩
        intro hopp
        rcases (hMemDir K (e'.2, e'.1)).mp hopp with ⟨t₂, ht₂, hopp_t2⟩
        have hopp_nlt : ¬ (h (e'.2, e'.1).1 * h (e'.2, e'.1).2 < 0) := by
          dsimp only
          rw [mul_comm]
          exact he'_nlt
        have hopp_in1 : (e'.2, e'.1) ∈ annDirEdges K₁ :=
          (hMemDir1 _).mpr ⟨t₂, ht₂, (hCutTri t₂).1 _ hopp_t2 hopp_nlt⟩
        exact he'_not hopp_in1
      · exfalso
        have he_dir : e ∈ annDirEdges K := (hMemDir K e).mpr ⟨t, ht, he_tri⟩
        have hopp_dir : (e.2, e.1) ∈ annDirEdges K := hIntPair e he_dir he_lt
        rcases (hMemDir K (e.2, e.1)).mp hopp_dir with ⟨t₂, ht₂, hopp_tri⟩
        have hopp_lt : h (e.2, e.1).1 * h (e.2, e.1).2 < 0 := by
          dsimp only; linarith
        obtain ⟨hHalf1, hHalf2⟩ := (hCutTri t₂).2.1 (e.2, e.1) hopp_tri hopp_lt
        dsimp only at hHalf1 hHalf2
        have hSymm_e : edgeRoot w b e.2 e.1 = edgeRoot w b e.1 e.2 :=
          (hEdgeRoot w b e.1 e.2 he_lt).1.symm
        rw [hSymm_e] at hHalf1 hHalf2
        rcases he'_half with rfl | rfl
        · exact he'_not ((hMemDir1 _).mpr ⟨t₂, ht₂, hHalf2⟩)
        · exact he'_not ((hMemDir1 _).mpr ⟨t₂, ht₂, hHalf1⟩)
      · exact False.elim (he'_not ((hMemDir1 _).mpr ⟨t, ht, he'_rev⟩))
    · rintro ⟨he'_in, he'_not⟩
      have he'_nlt : ¬ (h e'.1 * h e'.2 < 0) :=
        hBdryNonneg e' ((hMemBdry K e').mpr ⟨he'_in, he'_not⟩)
      rcases (hMemDir K e').mp he'_in with ⟨t, ht, he'_tri⟩
      have he'_in1 : e' ∈ annDirEdges K₁ :=
        (hMemDir1 e').mpr ⟨t, ht, (hCutTri t).1 e' he'_tri he'_nlt⟩
      have hends_Vt : e'.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          e'.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
        dsimp only [triEdges] at he'_tri
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'_tri
        rcases he'_tri with rfl | rfl | rfl <;> simp
      refine ⟨he'_in1, ?_⟩
      intro hd_in1
      rcases (hMemDir1 (e'.2, e'.1)).mp hd_in1 with ⟨t₂, ht₂, hd_t2⟩
      rcases (hCutTri t₂).2.2 (e'.2, e'.1) hd_t2 with
        ⟨hd_tri, _⟩ | ⟨e₂, he₂_tri, he₂_lt, hd_half⟩ | ⟨_, e₂, he₂_tri, he₂_lt, hd_end⟩
      · exact he'_not ((hMemDir K _).mpr ⟨t₂, ht₂, hd_tri⟩)
      · have hNotVt := hFresh K hK w b t₂ ht₂ e₂ he₂_tri he₂_lt t ht
        rcases hd_half with hd1 | hd2
        · have hEq2 : e'.1 = edgeRoot w b e₂.1 e₂.2 := congrArg Prod.snd hd1
          exact hNotVt (hEq2 ▸ hends_Vt.1)
        · have hEq1 : e'.2 = edgeRoot w b e₂.1 e₂.2 := congrArg Prod.fst hd2
          exact hNotVt (hEq1 ▸ hends_Vt.2)
      · have hNotVt := hFresh K hK w b t₂ ht₂ e₂ he₂_tri he₂_lt t ht
        dsimp only at hd_end
        rcases hd_end with hd1 | hd2
        · exact hNotVt (hd1 ▸ hends_Vt.2)
        · exact hNotVt (hd2 ▸ hends_Vt.1)

  induction planes generalizing S with
  | nil =>
    exact List.Perm.refl (annBdryEdges S)
  | cons pl pls ih =>
    let S₁ := cutSurfByPlane pl.1 pl.2 S
    have hSurf₁ : IsOrientedTriSurf2 S₁ := (_hCut [pl] S hSurf).2.1
    have hPerm₁ : (annBdryEdges S₁).Perm (annBdryEdges S) :=
      hSingle pl.1 pl.2 S hSurf (fun e he => hPlanes e he pl List.mem_cons_self)
    have hPlanes₁ : ∀ e ∈ annBdryEdges S₁, ∀ pl' ∈ pls,
        (∀ y ∈ segment ℝ e.1 e.2, inner ℝ pl'.1 y ≤ pl'.2) ∨
        (∀ y ∈ segment ℝ e.1 e.2, pl'.2 ≤ inner ℝ pl'.1 y) := by
      intro e he pl' hpl'
      exact hPlanes e (hPerm₁.mem_iff.mp he) pl' (List.mem_cons_of_mem pl hpl')
    exact (ih S₁ hSurf₁ hPlanes₁).trans hPerm₁


theorem closed_preconn_tri_surf_chi_ge_neg_four (_hCohom : ∀ (nV : ℕ) (tris : List (CombTri nV)),
      IsClosedOriSurf2 nV tris →
      LinearMap.range (combD0 nV tris) ≤ LinearMap.ker (combD1 nV tris) ∧
      2 * ((Module.finrank ℚ ↥(LinearMap.ker (combD1 nV tris)) : ℤ) -
           (Module.finrank ℚ ↥(LinearMap.range (combD0 nV tris)) : ℤ)) =
        (tris.length : ℤ) - 2 * (nV : ℤ) + 4 ∧
      (∀ α : ↥(combUndirEdges nV tris) → ℚ,
        α ∈ LinearMap.range (combD0 nV tris) ↔
          ∀ z ∈ LinearMap.ker (combPartial1 nV tris),
            ∑ e : ↥(combUndirEdges nV tris), α e * z e = 0))
    (K₂ : List AnnTri3)
    (hNe : K₂ ≠ [])
    (hSurf : IsOrientedTriSurf2 K₂)
    (hClosed : annBdryEdges K₂ = [])
    (hConn : IsPreconnected (annSurfCarrier K₂)) :
    -4 ≤ annNegTwoChi K₂ :=
by
  classical
  obtain ⟨hNodupK, hNodupDir, hNotCol, hConform, hValidFans⟩ := hSurf
  let V : List R3 := annSurfVerts K₂
  let nV : ℕ := V.length
  have hNodupV : V.Nodup := by
    dsimp only [V, annSurfVerts]
    exact @List.nodup_dedup R3 (Classical.decEq R3) _
  have hMemV : ∀ x : R3, x ∈ V ↔ ∃ t ∈ K₂, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
    intro x
    dsimp only [V, annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp
  have hTriMemV : ∀ t ∈ K₂, t.1 ∈ V ∧ t.2.1 ∈ V ∧ t.2.2 ∈ V := by
    intro t ht
    exact ⟨(hMemV t.1).mpr ⟨t, ht, Or.inl rfl⟩,
      (hMemV t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩,
      (hMemV t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
  have hEdgeMemV : ∀ e ∈ annDirEdges K₂, e.1 ∈ V ∧ e.2 ∈ V := by
    intro e he
    unfold annDirEdges at he
    rcases List.mem_flatMap.mp he with ⟨t, ht, hmem⟩
    obtain ⟨hv1, hv2, hv3⟩ := hTriMemV t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨hv1, hv2⟩
    · exact ⟨hv2, hv3⟩
    · exact ⟨hv3, hv1⟩
  have hnV : 0 < nV := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K₂ hNe
    exact List.length_pos_of_mem (hTriMemV t₀ ht₀).1

  
  let annAdj : R3 → R3 → Prop :=
    fun x y => (x, y) ∈ annDirEdges K₂ ∨ (y, x) ∈ annDirEdges K₂
  have hTriEdges : ∀ t ∈ K₂,
      (t.1, t.2.1) ∈ annDirEdges K₂ ∧
      (t.2.1, t.2.2) ∈ annDirEdges K₂ ∧
      (t.2.2, t.1) ∈ annDirEdges K₂ := by
    intro t ht
    unfold annDirEdges
    exact ⟨List.mem_flatMap.mpr ⟨t, ht, by simp⟩,
      List.mem_flatMap.mpr ⟨t, ht, by simp⟩,
      List.mem_flatMap.mpr ⟨t, ht, by simp⟩⟩
  have hTriReachIff : ∀ (u : R3), ∀ t ∈ K₂, ∀ z : R3,
      z ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      (Relation.ReflTransGen annAdj u z ↔ Relation.ReflTransGen annAdj u t.1) := by
    intro u t ht z hz
    obtain ⟨he12, _, he31⟩ := hTriEdges t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact Iff.rfl
    · exact ⟨fun h => h.trans (Relation.ReflTransGen.single (Or.inr he12)),
        fun h => h.trans (Relation.ReflTransGen.single (Or.inl he12))⟩
    · exact ⟨fun h => h.trans (Relation.ReflTransGen.single (Or.inl he31)),
        fun h => h.trans (Relation.ReflTransGen.single (Or.inr he31))⟩
  have hClosedCarrier : ∀ L : List AnnTri3, IsClosed (annSurfCarrier L) := by
    intro L
    induction L with
    | nil =>
      have hEq : annSurfCarrier [] = ∅ := by
        ext y; simp [annSurfCarrier]
      rw [hEq]
      exact isClosed_empty
    | cons t ts ih =>
      have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y
        simp only [annSurfCarrier, List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun ⟨t', ht', hy⟩ => ht'.elim (fun h => Or.inl (h ▸ hy)) (fun h => Or.inr ⟨t', h, hy⟩),
          fun h => h.elim (fun hy => ⟨t, Or.inl rfl, hy⟩) (fun ⟨t', ht', hy⟩ => ⟨t', Or.inr ht', hy⟩)⟩
      rw [hEq]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
        ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
      have hClosedTri : IsClosed (annTriSet t) :=
        (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hFin).isClosed
      exact hClosedTri.union ih
  have hConn1 : ∀ u ∈ V, ∀ w ∈ V, Relation.ReflTransGen annAdj u w := by
    intro u hu w hw
    let K_reach : List AnnTri3 :=
      K₂.filter fun t => decide (Relation.ReflTransGen annAdj u t.1)
    let K_unreach : List AnnTri3 :=
      K₂.filter fun t => !decide (Relation.ReflTransGen annAdj u t.1)
    let A : Set R3 := annSurfCarrier K_reach
    let B : Set R3 := annSurfCarrier K_unreach
    have hClosedA : IsClosed A := hClosedCarrier K_reach
    have hClosedB : IsClosed B := hClosedCarrier K_unreach
    have hSubAB : annSurfCarrier K₂ ⊆ A ∪ B := by
      rintro y ⟨t, ht, hy⟩
      by_cases hR : Relation.ReflTransGen annAdj u t.1
      · exact Or.inl ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hR⟩, hy⟩
      · exact Or.inr ⟨t, List.mem_filter.mpr ⟨ht, by simp [hR]⟩, hy⟩
    have hDisjAB : ∀ y : R3, y ∈ A → y ∈ B → False := by
      rintro y ⟨t₁, ht₁_f, hy₁⟩ ⟨t₂, ht₂_f, hy₂⟩
      obtain ⟨ht₁, hd₁⟩ := List.mem_filter.mp ht₁_f
      obtain ⟨ht₂, hd₂⟩ := List.mem_filter.mp ht₂_f
      have hR₁ : Relation.ReflTransGen annAdj u t₁.1 := of_decide_eq_true hd₁
      have hNR₂ : ¬ Relation.ReflTransGen annAdj u t₂.1 := by
        simpa using hd₂
      have hVEmpty :
          (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz₁ hz₂
        have hzR : Relation.ReflTransGen annAdj u z :=
          (hTriReachIff u t₁ ht₁ z hz₁).mpr hR₁
        exact hNR₂ ((hTriReachIff u t₂ ht₂ z hz₂).mp hzR)
      have hy_inter : y ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hy₁, hy₂⟩
      rw [hConform t₁ ht₁ t₂ ht₂, hVEmpty, convexHull_empty] at hy_inter
      exact hy_inter
    obtain ⟨t_u, ht_u, hu_tri⟩ := (hMemV u).mp hu
    have hu_set : u ∈ ({t_u.1, t_u.2.1, t_u.2.2} : Set R3) := by
      simpa using hu_tri
    have hu_car : u ∈ annSurfCarrier K₂ :=
      ⟨t_u, ht_u, subset_convexHull ℝ _ hu_set⟩
    have hRu1 : Relation.ReflTransGen annAdj u t_u.1 :=
      (hTriReachIff u t_u ht_u u hu_set).mp Relation.ReflTransGen.refl
    have hNeA : (annSurfCarrier K₂ ∩ A).Nonempty :=
      ⟨u, hu_car, ⟨t_u, List.mem_filter.mpr ⟨ht_u, decide_eq_true hRu1⟩,
        subset_convexHull ℝ _ hu_set⟩⟩
    obtain ⟨t_w, ht_w, hw_tri⟩ := (hMemV w).mp hw
    have hw_set : w ∈ ({t_w.1, t_w.2.1, t_w.2.2} : Set R3) := by
      simpa using hw_tri
    have hw_car : w ∈ annSurfCarrier K₂ :=
      ⟨t_w, ht_w, subset_convexHull ℝ _ hw_set⟩
    by_contra hNotRw
    have hNotRw1 : ¬ Relation.ReflTransGen annAdj u t_w.1 :=
      fun h => hNotRw ((hTriReachIff u t_w ht_w w hw_set).mpr h)
    have hNeB : (annSurfCarrier K₂ ∩ B).Nonempty :=
      ⟨w, hw_car, ⟨t_w, List.mem_filter.mpr ⟨ht_w, by simp [hNotRw1]⟩,
        subset_convexHull ℝ _ hw_set⟩⟩
    obtain ⟨y, _, hyA, hyB⟩ :=
      isPreconnected_closed_iff.mp hConn A B hClosedA hClosedB hSubAB hNeA hNeB
    exact hDisjAB y hyA hyB

  
  have hTriNe : ∀ t ∈ K₂, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    have hNC := hNotCol t ht
    refine ⟨?_, ?_, ?_⟩
    · intro h12
      apply hNC
      refine Collinear.subset ?_ (collinear_pair ℝ t.2.1 t.2.2)
      rintro x (rfl | rfl | rfl) <;> simp [h12]
    · intro h23
      apply hNC
      refine Collinear.subset ?_ (collinear_pair ℝ t.1 t.2.2)
      rintro x (rfl | rfl | rfl) <;> simp [h23]
    · intro h31
      apply hNC
      refine Collinear.subset ?_ (collinear_pair ℝ t.1 t.2.1)
      rintro x (rfl | rfl | rfl) <;> simp [h31]
  have hSymmE : ∀ e ∈ annDirEdges K₂, (e.2, e.1) ∈ annDirEdges K₂ := by
    intro e he
    have hfalse := List.filter_eq_nil_iff.mp hClosed e he
    by_contra hnot
    exact hfalse (@decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr hnot)
  have hLinkOut : ∀ (v a b : R3),
      (a, b) ∈ annLinkArrows K₂ v → (v, a) ∈ annDirEdges K₂ ∧ a ∈ V := by
    intro v a b hab
    unfold annLinkArrows at hab
    rcases List.mem_filterMap.mp hab with ⟨t, ht, hopt⟩
    obtain ⟨he12, he23, he31⟩ := hTriEdges t ht
    obtain ⟨hv1, hv2, hv3⟩ := hTriMemV t ht
    split_ifs at hopt with d1 d2 d3
    · have hv : v = t.1 := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp d1
      injection hopt with hp
      have ha : t.2.1 = a := congrArg Prod.fst hp
      rw [hv, ← ha]
      exact ⟨he12, hv2⟩
    · have hv : v = t.2.1 := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp d2
      injection hopt with hp
      have ha : t.2.2 = a := congrArg Prod.fst hp
      rw [hv, ← ha]
      exact ⟨he23, hv3⟩
    · have hv : v = t.2.2 := (@decide_eq_true_iff _ (Classical.propDecidable _)).mp d3
      injection hopt with hp
      have ha : t.1 = a := congrArg Prod.fst hp
      rw [hv, ← ha]
      exact ⟨he31, hv1⟩
  have hLinkIn : ∀ (u v : R3),
      (u, v) ∈ annDirEdges K₂ → ∃ z : R3, (z, u) ∈ annLinkArrows K₂ v := by
    intro u v huv
    unfold annDirEdges at huv
    rcases List.mem_flatMap.mp huv with ⟨t, ht, hmem⟩
    obtain ⟨hne12, hne23, hne31⟩ := hTriNe t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hpair | hpair | hpair
    · injection hpair with hu hv
      subst hu; subst hv
      refine ⟨t.2.2, List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
      split_ifs with d1 d2
      · exact False.elim (hne12 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp d1).symm)
      · rfl
      · exact False.elim (d2 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr rfl))
      · exact False.elim (d2 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr rfl))
    · injection hpair with hu hv
      subst hu; subst hv
      refine ⟨t.1, List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
      split_ifs with d1 d2 d3
      · exact False.elim (hne31 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp d1))
      · exact False.elim (hne23 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp d2).symm)
      · rfl
      · exact False.elim (d3 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr rfl))
    · injection hpair with hu hv
      subst hu; subst hv
      refine ⟨t.2.1, List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
      split_ifs with d1 <;>
        first | rfl | exact False.elim (d1 ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr rfl))
  have hFans : ∀ v ∈ V, ∃ us : List R3,
      us.Nodup ∧ v ∉ us ∧ 3 ≤ us.length ∧ (∀ u ∈ us, u ∈ V) ∧
      (annLinkArrows K₂ v).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
    intro v hv
    obtain ⟨us, hNodup_us, hv_not, hBranch⟩ := hValidFans v hv
    rcases hBranch with ⟨hLen3, hPermCyc⟩ | ⟨hLen2, hPermLin⟩
    · refine ⟨us, hNodup_us, hv_not, hLen3, ?_, hPermCyc⟩
      intro u hu
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
      let idx : Fin us.length := ⟨k, hk⟩
      have hMemMap :
          (us[k]'hk, us[(k + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) ∈
            (List.finRange us.length).map (fun i =>
              (us[i.val]'i.isLt,
               us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
        List.mem_map_of_mem (List.mem_finRange idx)
      exact (hLinkOut v _ _ (hPermCyc.mem_iff.mpr hMemMap)).2
    · exfalso
      let i₀ : Fin (us.length - 1) := ⟨0, by omega⟩
      have hMem0 :
          (us[0]'(by omega), us[1]'(by omega)) ∈
            (List.finRange (us.length - 1)).map (fun i =>
              (us[i.val]'(by omega), us[i.val + 1]'(by omega))) :=
        List.mem_map_of_mem (List.mem_finRange i₀)
      have hOut0 : (v, us[0]'(by omega)) ∈ annDirEdges K₂ :=
        (hLinkOut v _ _ (hPermLin.mem_iff.mpr hMem0)).1
      have hIn0 : (us[0]'(by omega), v) ∈ annDirEdges K₂ := hSymmE _ hOut0
      obtain ⟨z, hz_arr⟩ := hLinkIn _ v hIn0
      have hz_map := hPermLin.mem_iff.mp hz_arr
      rcases List.mem_map.mp hz_map with ⟨i, _, hi_eq⟩
      have hEqU : us[i.val + 1]'(by omega) = us[0]'(by omega) :=
        congrArg Prod.snd hi_eq
      have hIdxEq : i.val + 1 = 0 :=
        (List.Nodup.getElem_inj_iff hNodup_us).mp hEqU
      omega

  
  let ofFin : Fin nV → R3 := fun i => V[i.val]'i.isLt
  let toFin : R3 → Fin nV := fun x =>
    if h : V.idxOf x < nV then ⟨V.idxOf x, h⟩ else ⟨0, hnV⟩
  have hOfTo : ∀ {x : R3}, x ∈ V → ofFin (toFin x) = x := by
    intro x hx
    have hlt : V.idxOf x < nV := List.idxOf_lt_length_of_mem hx
    dsimp only [ofFin, toFin]
    simp only [hlt, ↓reduceDIte]
    exact List.getElem_idxOf hlt
  have hToOf : ∀ i : Fin nV, toFin (ofFin i) = i := by
    intro i
    have hidx : V.idxOf (ofFin i) = i.val :=
      List.Nodup.idxOf_getElem hNodupV i.val i.isLt
    dsimp only [toFin]
    have hlt : V.idxOf (ofFin i) < nV := by rw [hidx]; exact i.isLt
    simp only [hlt, ↓reduceDIte]
    exact Fin.ext hidx
  have hMemOf : ∀ i : Fin nV, ofFin i ∈ V :=
    fun i => List.getElem_mem i.isLt
  have hInjV : ∀ {x y : R3}, x ∈ V → y ∈ V → toFin x = toFin y → x = y := by
    intro x y hx hy hEq
    rw [← hOfTo hx, ← hOfTo hy, hEq]
  have hEqIff : ∀ (i : Fin nV) {x : R3}, x ∈ V → (i = toFin x ↔ ofFin i = x) := by
    intro i x hx
    exact ⟨fun h => by rw [h, hOfTo hx], fun h => by rw [← h, hToOf i]⟩

  let fTri : AnnTri3 → CombTri nV := fun t => (toFin t.1, toFin t.2.1, toFin t.2.2)
  let fEdge : R3 × R3 → Fin nV × Fin nV := fun e => (toFin e.1, toFin e.2)
  let tris : List (CombTri nV) := K₂.map fTri
  have hTrisLen : tris.length = K₂.length := List.length_map _
  have hDirEq : combDirEdges tris = (annDirEdges K₂).map fEdge := by
    dsimp only [combDirEdges, annDirEdges, tris, fTri, fEdge]
    rw [List.flatMap_map, List.map_flatMap]
    rfl
  have hLinkEq : ∀ i : Fin nV,
      combLinkArrows tris i = (annLinkArrows K₂ (ofFin i)).map fEdge := by
    intro i
    dsimp only [combLinkArrows, annLinkArrows, tris]
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr (fun t ht => ?_)
    obtain ⟨hv1, hv2, hv3⟩ := hTriMemV t ht
    dsimp only [Function.comp_apply, fTri, fEdge]
    have hEquiv1 :
        i = toFin t.1 ↔ (@decide (ofFin i = t.1) (Classical.propDecidable _) = true) :=
      (hEqIff i hv1).trans (@decide_eq_true_iff _ (Classical.propDecidable _)).symm
    have hEquiv2 :
        i = toFin t.2.1 ↔ (@decide (ofFin i = t.2.1) (Classical.propDecidable _) = true) :=
      (hEqIff i hv2).trans (@decide_eq_true_iff _ (Classical.propDecidable _)).symm
    have hEquiv3 :
        i = toFin t.2.2 ↔ (@decide (ofFin i = t.2.2) (Classical.propDecidable _) = true) :=
      (hEqIff i hv3).trans (@decide_eq_true_iff _ (Classical.propDecidable _)).symm
    split_ifs <;> first | rfl | contradiction | (exfalso; tauto)

  have hClosedComb : IsClosedOriSurf2 nV tris := by
    refine ⟨hnV, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases K₂ with
      | nil => exact False.elim (hNe rfl)
      | cons _ _ => simp [tris]
    · refine hNodupK.map_on ?_
      intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨h1a, h1b, h1c⟩ := hTriMemV t₁ ht₁
      obtain ⟨h2a, h2b, h2c⟩ := hTriMemV t₂ ht₂
      have he1 : toFin t₁.1 = toFin t₂.1 := congrArg Prod.fst hEq
      have he2 : toFin t₁.2.1 = toFin t₂.2.1 := congrArg (Prod.fst ∘ Prod.snd) hEq
      have he3 : toFin t₁.2.2 = toFin t₂.2.2 := congrArg (Prod.snd ∘ Prod.snd) hEq
      exact Prod.ext (hInjV h1a h2a he1) (Prod.ext (hInjV h1b h2b he2) (hInjV h1c h2c he3))
    · intro τ hτ
      rcases List.mem_map.mp hτ with ⟨t, ht, rfl⟩
      obtain ⟨hv1, hv2, hv3⟩ := hTriMemV t ht
      obtain ⟨hne12, hne23, hne31⟩ := hTriNe t ht
      exact ⟨fun h => hne12 (hInjV hv1 hv2 h),
        fun h => hne23 (hInjV hv2 hv3 h),
        fun h => hne31 (hInjV hv3 hv1 h)⟩
    · rw [hDirEq]
      refine hNodupDir.map_on ?_
      intro e₁ he₁ e₂ he₂ hEq
      obtain ⟨h1a, h1b⟩ := hEdgeMemV e₁ he₁
      obtain ⟨h2a, h2b⟩ := hEdgeMemV e₂ he₂
      exact Prod.ext (hInjV h1a h2a (congrArg Prod.fst hEq))
        (hInjV h1b h2b (congrArg Prod.snd hEq))
    · intro e' he'
      rw [hDirEq] at he' ⊢
      rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      exact List.mem_map_of_mem (hSymmE e he)
    · intro v
      obtain ⟨us, hNodup_us, hv_not, hLen3, hSubV, hPerm_us⟩ := hFans (ofFin v) (hMemOf v)
      let us' : List (Fin nV) := us.map toFin
      refine ⟨us', ?_, ?_, ?_, ?_⟩
      · exact hNodup_us.map_on (fun x hx y hy hEq => hInjV (hSubV x hx) (hSubV y hy) hEq)
      · intro hv_mem
        rcases List.mem_map.mp hv_mem with ⟨u, hu, hEq⟩
        have hu_eq : ofFin v = u := by
          rw [← hEq, hOfTo (hSubV u hu)]
        exact hv_not (hu_eq ▸ hu)
      · simpa [us'] using hLen3
      · rw [hLinkEq v]
        have hMapEq :
            ((List.finRange us.length).map (fun i =>
              (us[i.val]'i.isLt,
               us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))).map fEdge =
            (List.finRange us'.length).map (fun i =>
              (us'[i.val]'i.isLt,
               us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
          apply List.ext_getElem
          · simp [us']
          · intro m hm₁ hm₂
            simp [us', fEdge]
        rw [← hMapEq]
        exact hPerm_us.map fEdge
    · intro u w
      have hR := hConn1 (ofFin u) (hMemOf u) (ofFin w) (hMemOf w)
      have hStep : ∀ a b : R3, annAdj a b →
          ((toFin a, toFin b) ∈ combDirEdges tris ∨
           (toFin b, toFin a) ∈ combDirEdges tris) := by
        intro a b hab
        rw [hDirEq]
        rcases hab with h1 | h2
        · exact Or.inl (List.mem_map_of_mem (f := fEdge) h1)
        · exact Or.inr (List.mem_map_of_mem (f := fEdge) h2)
      have hLiftAll : ∀ x y : R3, Relation.ReflTransGen annAdj x y →
          Relation.ReflTransGen
            (fun a b => (a, b) ∈ combDirEdges tris ∨ (b, a) ∈ combDirEdges tris)
            (toFin x) (toFin y) := by
        intro x y hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hab ih => exact ih.tail (hStep _ _ hab)
      have hLift := hLiftAll (ofFin u) (ofFin w) hR
      rwa [hToOf u, hToOf w] at hLift

  
  obtain ⟨hRangeLe, hRankEq, _⟩ := _hCohom nV tris hClosedComb
  have hFinMono :
      Module.finrank ℚ ↥(LinearMap.range (combD0 nV tris)) ≤
        Module.finrank ℚ ↥(LinearMap.ker (combD1 nV tris)) :=
    Submodule.finrank_mono hRangeLe
  unfold annNegTwoChi
  rw [hClosed, ← hTrisLen]
  change -4 ≤ (tris.length : ℤ) + (0 : ℤ) - 2 * (nV : ℤ)
  omega


theorem planar_poly_cap_tri_surf_and_closed_chi_bound (_hRel2D : RelPolyHomeo2DSpec)
    (_hCut : CutSurfByPlanesProp)
    (_hWind : WindingEngineSpec)
    (_hPartChi : pbPartitionChiAddProp)
    (_hCohom : ∀ (nV : ℕ) (tris : List (CombTri nV)),
      IsClosedOriSurf2 nV tris →
      LinearMap.range (combD0 nV tris) ≤ LinearMap.ker (combD1 nV tris) ∧
      2 * ((Module.finrank ℚ ↥(LinearMap.ker (combD1 nV tris)) : ℤ) -
           (Module.finrank ℚ ↥(LinearMap.range (combD0 nV tris)) : ℤ)) =
        (tris.length : ℤ) - 2 * (nV : ℤ) + 4 ∧
      (∀ α : ↥(combUndirEdges nV tris) → ℚ,
        α ∈ LinearMap.range (combD0 nV tris) ↔
          ∀ z ∈ LinearMap.ker (combPartial1 nV tris),
            ∑ e : ↥(combUndirEdges nV tris), α e * z e = 0)) :
    pbCapAndClosedChiProp :=
by
  refine ⟨?_, closed_preconn_tri_surf_chi_ge_neg_four _hCohom⟩
  intro Q s rev planes_dom hSimple Q3 hPlanes
  let L : ℝ × ℝ → R3 := fun q => BraidClosure.mkR3 q.1 q.2 s
  have hInj_L : Function.Injective L := by
    intro p q hpq
    have h0 : (L p) 0 = (L q) 0 := congrArg (fun x : R3 => x 0) hpq
    have h1 : (L p) 1 = (L q) 1 := congrArg (fun x : R3 => x 1) hpq
    exact Prod.ext h0 h1
  have hCont_L : Continuous L := by
    have hEq : L = fun q : ℝ × ℝ =>
        q.1 • BraidClosure.mkR3 1 0 0 + q.2 • BraidClosure.mkR3 0 1 0 + BraidClosure.mkR3 0 0 s := by
      funext q; ext i; fin_cases i <;> simp [L, BraidClosure.mkR3]
    rw [hEq]
    exact ((continuous_fst.smul continuous_const).add
      (continuous_snd.smul continuous_const)).add continuous_const
  let L_lin : (ℝ × ℝ) →ₗ[ℝ] R3 := {
    toFun := fun q => BraidClosure.mkR3 q.1 q.2 0
    map_add' := fun p q => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    map_smul' := fun c p => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
  }
  let L_aff : (ℝ × ℝ) →ᵃ[ℝ] R3 :=
    L_lin.toAffineMap + AffineMap.const ℝ (ℝ × ℝ) (BraidClosure.mkR3 0 0 s)
  have hL_aff : (L_aff : (ℝ × ℝ) → R3) = L := by
    funext q; ext i; fin_cases i <;> simp [L_aff, L_lin, L, BraidClosure.mkR3]
  let J : List (ℝ × ℝ) → Set (ℝ × ℝ) :=
    fun P => polyEdgeSet2D P ∪ {x : ℝ × ℝ | wRay P x ≠ 0}
  have hSplit2D := simple_poly_chord_split_2d _hRel2D _hWind
  have hGlue3D := tri_surf_chord_glue_and_orient_flip
  have hInd : ∀ n : ℕ, ∀ P : List (ℝ × ℝ), P.length = n → IsSimplePoly2D P →
      IsCompact (J P) ∧
      IsPreconnected (J P) ∧
      J P ⊆ convexHull ℝ {q : ℝ × ℝ | q ∈ P} ∧
      ∃ S₀ : List AnnTri3,
        S₀ ≠ [] ∧
        IsOrientedTriSurf2 S₀ ∧
        (∀ v ∈ annSurfVerts S₀, v ∈ P.map L) ∧
        annSurfCarrier S₀ = L '' (J P) ∧
        (annBdryEdges S₀).Perm (cycleDirEdges (P.map L)) ∧
        annNegTwoChi S₀ = -2 := by
    intro n
    refine Nat.strongRecOn n (fun m ih P hLen hSimpP => ?_)
    have hge3 : 3 ≤ P.length := hSimpP.1
    rcases eq_or_lt_of_le hge3 with hEq3 | hGt3
    · match P, hEq3 with
      | [q₀, q₁, q₂], _ =>
        obtain ⟨hNotCol2, hJ_tri⟩ := hSplit2D.1 q₀ q₁ q₂ hSimpP
        have hJ_eq : J [q₀, q₁, q₂] = convexHull ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ)) := hJ_tri
        have hFin2 : ({q₀, q₁, q₂} : Set (ℝ × ℝ)).Finite :=
          ((Set.finite_singleton q₂).insert q₁).insert q₀
        have hComp : IsCompact (J [q₀, q₁, q₂]) := by
          rw [hJ_eq]
          exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) hFin2
        have hPre : IsPreconnected (J [q₀, q₁, q₂]) := by
          rw [hJ_eq]
          exact (convex_convexHull ℝ _).isPreconnected
        have hSubHull : J [q₀, q₁, q₂] ⊆ convexHull ℝ {q : ℝ × ℝ | q ∈ [q₀, q₁, q₂]} := by
          rw [hJ_eq]
          refine convexHull_mono (fun q hq => ?_)
          rcases hq with rfl | rfl | rfl <;> simp
        have hNotCol3 : ¬ Collinear ℝ ({L q₀, L q₁, L q₂} : Set R3) := by
          intro hCol3
          obtain ⟨p₀, v, hpv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hCol3
          refine hNotCol2
            ((collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨(p₀ 0, p₀ 1), (v 0, v 1), ?_⟩)
          intro q hq
          have hLq : L q ∈ ({L q₀, L q₁, L q₂} : Set R3) := by
            rcases hq with rfl | rfl | rfl <;> simp
          obtain ⟨r, hr⟩ := hpv (L q) hLq
          refine ⟨r, ?_⟩
          have h0 : (L q) 0 = (r • v +ᵥ p₀) 0 := congrArg (fun x : R3 => x 0) hr
          have h1 : (L q) 1 = (r • v +ᵥ p₀) 1 := congrArg (fun x : R3 => x 1) hr
          ext
          · simpa [L, BraidClosure.mkR3, vadd_eq_add] using h0
          · simpa [L, BraidClosure.mkR3, vadd_eq_add] using h1
        obtain ⟨hOri0, hCar0, hVerts0, hBdry0, hChi0⟩ :=
          hGlue3D.1 (L q₀) (L q₁) (L q₂) hNotCol3
        refine ⟨hComp, hPre, hSubHull, [(L q₀, L q₁, L q₂)], List.cons_ne_nil _ _,
          hOri0, hVerts0, ?_, ?_, hChi0⟩
        · rw [hCar0, hJ_eq, ← hL_aff, AffineMap.image_convexHull L_aff]
          simp [hL_aff, Set.image_insert_eq, Set.image_singleton]
        · rw [hBdry0]
          exact List.Perm.refl _
    · have hge4 : 4 ≤ P.length := hGt3
      obtain ⟨hPNodup, i, j, hi, hj, hij2, hNotWrap, hChord⟩ := hSplit2D.2 P hSimpP hge4
      set Q₁ := (P.drop i).take (j - i + 1)
      set Q₂ := P.drop j ++ P.take (i + 1)
      obtain ⟨hLen1, hLen2, hSimp1, hSimp2, hNodup1, hNodup2,
        hMemU, hMemI, hJ_union, hJ_inter, hCycAll⟩ := hChord
      obtain ⟨hEdge1, hEdge2, hPerm_cyc⟩ := hCycAll s
      have hLt1 : Q₁.length < m := by omega
      have hLt2 : Q₂.length < m := by omega
      obtain ⟨hComp1, hPre1, hHull1, S₁, hNe1, hOri1, hVerts1, hCar1, hBdry1, hChi1⟩ :=
        ih Q₁.length hLt1 Q₁ rfl hSimp1
      obtain ⟨hComp2, hPre2, hHull2, S₂, hNe2, hOri2, hVerts2, hCar2, hBdry2, hChi2⟩ :=
        ih Q₂.length hLt2 Q₂ rfl hSimp2
      have hJU : J P = J Q₁ ∪ J Q₂ := hJ_union
      have hJI : J Q₁ ∩ J Q₂ = segment ℝ (P[i]'hi) (P[j]'hj) := hJ_inter
      have hComp : IsCompact (J P) := by
        rw [hJU]; exact hComp1.union hComp2
      have hPi_mem : P[i]'hi ∈ J Q₁ ∩ J Q₂ := by
        rw [hJI]; exact left_mem_segment ℝ _ _
      have hPre : IsPreconnected (J P) := by
        rw [hJU]; exact hPre1.union (P[i]'hi) hPi_mem.1 hPi_mem.2 hPre2
      have hSubHull : J P ⊆ convexHull ℝ {q : ℝ × ℝ | q ∈ P} := by
        rw [hJU]
        refine Set.union_subset ?_ ?_
        · exact Set.Subset.trans hHull1
            (convexHull_mono (fun q hq => (hMemU q).mp (Or.inl hq)))
        · exact Set.Subset.trans hHull2
            (convexHull_mono (fun q hq => (hMemU q).mp (Or.inr hq)))
      have hPij_ne : L (P[i]'hi) ≠ L (P[j]'hj) := by
        intro hEq
        have hij_eq : P[i]'hi = P[j]'hj := hInj_L hEq
        have hij_idx : i = j := (List.Nodup.getElem_inj_iff hPNodup).mp hij_eq
        omega
      have hC_inter : ∀ v : R3,
          v ∈ Q₁.map L ∧ v ∈ Q₂.map L ↔ v = L (P[i]'hi) ∨ v = L (P[j]'hj) := by
        intro v
        constructor
        · rintro ⟨hv1, hv2⟩
          rcases List.mem_map.mp hv1 with ⟨q₁, hq1, rfl⟩
          rcases List.mem_map.mp hv2 with ⟨q₂, hq2, hEqL⟩
          have hq12 : q₂ = q₁ := hInj_L hEqL
          subst hq12
          rcases (hMemI q₂).mp ⟨hq1, hq2⟩ with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · obtain ⟨hq1, hq2⟩ := (hMemI (P[i]'hi)).mpr (Or.inl rfl)
            exact ⟨List.mem_map_of_mem hq1, List.mem_map_of_mem hq2⟩
          · obtain ⟨hq1, hq2⟩ := (hMemI (P[j]'hj)).mpr (Or.inr rfl)
            exact ⟨List.mem_map_of_mem hq1, List.mem_map_of_mem hq2⟩
      have hCar_inter : annSurfCarrier S₁ ∩ annSurfCarrier S₂ ⊆
          segment ℝ (L (P[i]'hi)) (L (P[j]'hj)) := by
        rw [hCar1, hCar2, ← Set.image_inter hInj_L, hJI, ← hL_aff, image_segment ℝ L_aff]
      obtain ⟨hNe0, hOri0, hVerts0_raw, hCar0, hBdry0_raw, hChi0⟩ :=
        hGlue3D.2.1 S₁ S₂ (Q₁.map L) (Q₂.map L) (L (P[i]'hi)) (L (P[j]'hj))
          hNe1 hNe2 hOri1 hOri2
          (by rw [List.length_map, hLen1]; omega)
          (by rw [List.length_map, hLen2]; omega)
          (hNodup1.map hInj_L)
          (hNodup2.map hInj_L)
          hPij_ne
          hVerts1 hVerts2 hC_inter hBdry1 hBdry2 hEdge1 hEdge2 hCar_inter hChi1 hChi2
      refine ⟨hComp, hPre, hSubHull, S₁ ++ S₂, hNe0, hOri0, ?_, ?_, ?_, hChi0⟩
      · intro v hv
        rcases hVerts0_raw v hv with hv1 | hv2
        · rcases List.mem_map.mp hv1 with ⟨q, hq, rfl⟩
          exact List.mem_map_of_mem ((hMemU q).mp (Or.inl hq))
        · rcases List.mem_map.mp hv2 with ⟨q, hq, rfl⟩
          exact List.mem_map_of_mem ((hMemU q).mp (Or.inr hq))
      · rw [hCar0, hCar1, hCar2, ← Set.image_union, ← hJU]
      · exact hBdry0_raw.trans hPerm_cyc
  obtain ⟨hComp_DQ, hPre_DQ, hHull_DQ, S₀, hNe0, hOri0, _, hCar0, hBdry0, hChi0⟩ :=
    hInd Q.length Q rfl hSimple
  have hBdrySign : ∀ e ∈ annBdryEdges S₀, ∀ pl ∈ planes_dom,
      (∀ y ∈ segment ℝ e.1 e.2, inner ℝ pl.1 y ≤ pl.2) ∨
      (∀ y ∈ segment ℝ e.1 e.2, pl.2 ≤ inner ℝ pl.1 y) := by
    intro e he pl hpl
    have he_cyc : e ∈ cycleDirEdges Q3 := hBdry0.mem_iff.mp he
    unfold cycleDirEdges at he_cyc
    rcases List.mem_map.mp he_cyc with ⟨i, _, rfl⟩
    exact hPlanes i pl hpl
  let T_cap0 : List AnnTri3 := cutSurfByPlanes planes_dom S₀
  obtain ⟨hNe_cut, hOri_T0, hCar_T0, _, hChi_T0, _, hSign_T0⟩ :=
    _hCut planes_dom S₀ hOri0
  have hNe_T0 : T_cap0 ≠ [] := hNe_cut hNe0
  have hPerm_T0 : (annBdryEdges T_cap0).Perm (cycleDirEdges Q3) :=
    (cut_surf_by_planes_preserves_sign_definite_bdry_edges
      _hCut planes_dom S₀ hOri0 hBdrySign).trans hBdry0
  have hCar_T0_eq : annSurfCarrier T_cap0 = L '' (J Q) := hCar_T0.trans hCar0
  have hPre_T0 : IsPreconnected (annSurfCarrier T_cap0) := by
    rw [hCar_T0_eq]
    exact hPre_DQ.image L hCont_L.continuousOn
  have hChi_T0_eq : annNegTwoChi T_cap0 = -2 := hChi_T0.trans hChi0
  have hEdgeSub : polyEdgeSet2D Q ⊆ J Q := Set.subset_union_left
  have hWRayIff : ∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q → (x ∈ J Q ↔ wRay Q x ≠ 0) := by
    intro x hx
    simp [J, hx]
  cases rev with
  | false =>
    refine ⟨J Q, T_cap0, hComp_DQ, hPre_DQ, hEdgeSub, hHull_DQ, hWRayIff,
      hNe_T0, hOri_T0, hPre_T0, hCar_T0_eq, ?_, hChi_T0_eq, hSign_T0⟩
    simpa using hPerm_T0
  | true =>
    obtain ⟨hNe_rev, hOri_T1, hCar_T1, hPerm_T1, hChi_T1, hSub_T1⟩ :=
      hGlue3D.2.2 T_cap0 Q3 hOri_T0 hPerm_T0
    let T_cap1 : List AnnTri3 := T_cap0.map (fun t => (t.1, t.2.2, t.2.1))
    have hCar_T1_eq : annSurfCarrier T_cap1 = L '' (J Q) := hCar_T1.trans hCar_T0_eq
    have hPre_T1 : IsPreconnected (annSurfCarrier T_cap1) := by
      rw [hCar_T1]
      exact hPre_T0
    refine ⟨J Q, T_cap1, hComp_DQ, hPre_DQ, hEdgeSub, hHull_DQ, hWRayIff,
      hNe_rev hNe_T0, hOri_T1, hPre_T1, hCar_T1_eq, ?_, hChi_T1.trans hChi_T0_eq, ?_⟩
    · simpa using hPerm_T1
    · intro τ' hτ' pl hpl
      obtain ⟨τ, hτ, hEqSet⟩ := hSub_T1 τ' hτ'
      rw [hEqSet]
      exact hSign_T0 τ hτ pl hpl


theorem spb_prism_fine_refinement_and_generic_slice : ∀ (_hCut : CutSurfByPlanesProp)
      (h_tilde h_tilde_inv Ψ Ψ_inv : R3 → R3)
      (c₁ δ_x R_m c_c c_d c_flat : ℝ)
      (side : Fin 4) (s_k ε : ℝ) (K : List AnnTri3),
      (∀ x : R3, h_tilde_inv (h_tilde x) = x) →
      0 < c_c → c_c < c₁ → 0 < δ_x →
      pbPrismChartSpec h_tilde h_tilde_inv c₁ δ_x R_m c_c c_d side s_k ε Ψ Ψ_inv c_flat →
      K ≠ [] →
      IsOrientedTriSurf2 K →
      annSurfCarrier K ⊆
        h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
          R_m - 9 / 1024 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 9 / 1024} →
      annSurfCarrier K ∩ (Ψ '' pbPrismDom c₁) ⊆
        h_tilde '' {u : R3 | |u 0| ≤ c₁ ∧
          R_m - 1 / 256 < max (|u 1|) (|u 2|) ∧ max (|u 1|) (|u 2|) < R_m + 1 / 256} →
      ∃ (K₀ : List AnnTri3) (planes_dom : List (R3 × ℝ)) (t_cut ε₀ : ℝ),
        K₀ ≠ [] ∧
        IsOrientedTriSurf2 K₀ ∧
        annSurfCarrier K₀ = annSurfCarrier K ∧
        annBdryCarrier K₀ = annBdryCarrier K ∧
        annNegTwoChi K₀ = annNegTwoChi K ∧
        t_cut ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ∧
        ε₀ ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧
        (∀ v ∈ annSurfVerts K₀, |(Ψ_inv v) 2 - t_cut| > ε₀) ∧
        (∀ τ ∈ K₀,
          (annTriSet τ ∩ (Ψ '' {u : R3 | u ∈ pbPrismExtDom c₁ δ_x ∧ |u 2| ≤ 3 / 4})).Nonempty →
          annTriSet τ ⊆ Ψ '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1| < 1 ∧ |u 2| < 7 / 8} ∧
          (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ_inv B (annTriSet τ)) ∧
          (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ A (Ψ_inv '' annTriSet τ)) ∧
          (∀ pl ∈ planes_dom,
            (∀ u ∈ Ψ_inv '' annTriSet τ, inner ℝ pl.1 u ≤ pl.2) ∨
            (∀ u ∈ Ψ_inv '' annTriSet τ, pl.2 ≤ inner ℝ pl.1 u))) ∧
        (∀ τ_c : AnnTri3,
          annTriSet τ_c ⊆ pbPrismExtDom c₁ δ_x →
          (∀ pl ∈ planes_dom,
            (∀ u ∈ annTriSet τ_c, inner ℝ pl.1 u ≤ pl.2) ∨
            (∀ u ∈ annTriSet τ_c, pl.2 ≤ inner ℝ pl.1 u)) →
          ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ A (annTriSet τ_c)) :=
by
  classical
  intro _hCut h_tilde h_tilde_inv Ψ Ψ_inv c₁ δ_x R_m c_c c_d c_flat side s_k ε K
    hLeft_ht hcc_pos hcc_lt_c1 hδ_pos hChart hKne hOri hSub_glob hSub_loc
  have hc₁_pos : 0 < c₁ := by linarith
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have ⟨_, _, hPL_Ψ, hOpen_U78, _, hOut_c1, _, _, _, hFeet⟩ := hChart
  obtain ⟨⟨hCont_Ψ, cells_dom, hPart_dom, hAff_dom⟩,
    ⟨_, cells_inv, hPart_inv, hAff_inv⟩, _, hMaps_inv, _, _⟩ := hPL_Ψ
  let P_ext : Set R3 := pbPrismExtDom c₁ δ_x

  
  have hCarrierClearance : ∀ u ∈ P_ext, Ψ u ∈ annSurfCarrier K → |u 0| ≤ c₁ ∧ |u 1| < 1 := by
    intro u hu_ext hΨK
    have hu0 : |u 0| ≤ c₁ := by
      rcases hSub_glob hΨK with ⟨v, hv, hv_eq⟩
      have hv_inv : h_tilde_inv (Ψ u) = v := by rw [← hv_eq, hLeft_ht]
      by_contra hgt
      push_neg at hgt
      have hlt := hOut_c1 u hu_ext hgt
      rw [hv_inv] at hlt
      linarith [hv.1]
    have hu_dom : u ∈ pbPrismDom c₁ := ⟨hu0, hu_ext.2.1, hu_ext.2.2⟩
    have hΨ_loc : Ψ u ∈ annSurfCarrier K ∩ (Ψ '' pbPrismDom c₁) := ⟨hΨK, ⟨u, hu_dom, rfl⟩⟩
    rcases hSub_loc hΨ_loc with ⟨w, hw, hw_eq⟩
    have hw_inv : h_tilde_inv (Ψ u) = w := by rw [← hw_eq, hLeft_ht]
    have hFeet_u := hFeet (u 0) (abs_le.mp hu0) (u 2) (abs_le.mp hu_ext.2.2)
    rcases abs_le.mp hu_ext.2.1 with ⟨hu1_lo, hu1_hi⟩
    have hu1_ne_neg1 : u 1 ≠ -1 := by
      intro hEq
      have hMk : BraidClosure.mkR3 (u 0) (-1) (u 2) = u := by
        ext j; fin_cases j <;> simp [BraidClosure.mkR3, hEq]
      have h1 := hFeet_u.1
      rw [hMk, hw_inv] at h1
      linarith [hw.2.1]
    have hu1_ne_pos1 : u 1 ≠ 1 := by
      intro hEq
      have hMk : BraidClosure.mkR3 (u 0) 1 (u 2) = u := by
        ext j; fin_cases j <;> simp [BraidClosure.mkR3, hEq]
      have h2 := hFeet_u.2
      rw [hMk, hw_inv] at h2
      linarith [hw.2.2]
    exact ⟨hu0, abs_lt.mpr ⟨lt_of_le_of_ne hu1_lo hu1_ne_neg1.symm,
      lt_of_le_of_ne hu1_hi hu1_ne_pos1⟩⟩

  
  have hCompCarrier : ∀ S : List AnnTri3, IsCompact (annSurfCarrier S) := by
    intro S
    induction S with
    | nil =>
      have hEq : annSurfCarrier [] = ∅ := by ext z; simp [annSurfCarrier]
      rw [hEq]; exact isCompact_empty
    | cons t ts ih =>
      have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext z; simp [annSurfCarrier, List.mem_cons, or_and_right, exists_or]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
        ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
      have hComp_t : IsCompact (annTriSet t) := by
        unfold annTriSet; exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) hFin
      rw [hEq]; exact hComp_t.union ih

  have hCubeConv : ∀ R : ℝ, Convex ℝ (closedCube3 R) := by
    intro R x hx y hy α β hα hβ hαβ i
    have hval : (α • x + β • y) i = α * x i + β * y i := by simp
    rw [hval]
    rcases abs_le.mp (hx i) with ⟨hxa, hxb⟩
    rcases abs_le.mp (hy i) with ⟨hya, hyb⟩
    refine abs_le.mpr ⟨?_, ?_⟩
    · calc -R = (α + β) * (-R) := by rw [hαβ, one_mul]
        _ = α * (-R) + β * (-R) := by ring
        _ ≤ α * x i + β * y i :=
          add_le_add (mul_le_mul_of_nonneg_left hxa hα) (mul_le_mul_of_nonneg_left hya hβ)
    · calc α * x i + β * y i
          ≤ α * R + β * R :=
            add_le_add (mul_le_mul_of_nonneg_left hxb hα) (mul_le_mul_of_nonneg_left hyb hβ)
        _ = (α + β) * R := by ring
        _ = R := by rw [hαβ, one_mul]

  have hCoordLeNorm : ∀ (x : R3) (j : Fin 3), |x j| ≤ ‖x‖ := by
    intro x j
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hn0 : 0 ≤ ‖x‖ := norm_nonneg x
    fin_cases j
    · change |x 0| ≤ ‖x‖
      nlinarith [sq_nonneg (|x 1|), sq_nonneg (|x 2|), abs_nonneg (x 0)]
    · change |x 1| ≤ ‖x‖
      nlinarith [sq_nonneg (|x 0|), sq_nonneg (|x 2|), abs_nonneg (x 1)]
    · change |x 2| ≤ ‖x‖
      nlinarith [sq_nonneg (|x 0|), sq_nonneg (|x 1|), abs_nonneg (x 2)]

  have hExistsBox : ∀ S : List AnnTri3,
      ∃ B : ℝ, 0 < B ∧ ∀ y ∈ annSurfCarrier S, ∀ j : Fin 3, |y j| ≤ B := by
    intro S
    induction S with
    | nil =>
      refine ⟨1, by norm_num, ?_⟩
      rintro y ⟨t, ht, _⟩
      cases ht
    | cons t ts ih =>
      rcases ih with ⟨B₀, hB₀_pos, hB₀⟩
      let B₁ : ℝ := max B₀ (‖t.1‖ + ‖t.2.1‖ + ‖t.2.2‖)
      refine ⟨B₁, lt_of_lt_of_le hB₀_pos (le_max_left _ _), ?_⟩
      rintro y ⟨s, hs, hy_s⟩
      rcases List.mem_cons.mp hs with rfl | hs_ts
      · have hSub_t : annTriSet s ⊆ closedCube3 B₁ := by
          refine convexHull_min ?_ (hCubeConv B₁)
          intro v hv j
          have hv_norm : ‖v‖ ≤ B₁ := by
            have hsum_le : ‖s.1‖ + ‖s.2.1‖ + ‖s.2.2‖ ≤ B₁ := le_max_right _ _
            have hn1 := norm_nonneg s.1
            have hn2 := norm_nonneg s.2.1
            have hn3 := norm_nonneg s.2.2
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
            rcases hv with rfl | rfl | rfl <;> linarith
          exact le_trans (hCoordLeNorm v j) hv_norm
        exact fun j => hSub_t hy_s j
      · exact fun j => le_trans (hB₀ y ⟨s, hs_ts, hy_s⟩ j) (le_max_left _ _)

  obtain ⟨B, hB_pos, hK_box⟩ := hExistsBox K

  have hCompactCube : ∀ R : ℝ, IsCompact (closedCube3 R) := by
    intro R
    have hClosedCube : IsClosed (closedCube3 R) := by
      have hEq : closedCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| ≤ R} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    let M_c : ℝ := max R 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M_c)) hClosedCube ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M_c := le_max_right R 0
    have hRM : R ≤ M_c := le_max_left R 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M_c ^ 2 := by
      intro i
      have hi : |x i| ≤ M_c := le_trans (hx i) hRM
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  let D_34 : Set R3 := {u : R3 | u ∈ P_ext ∧ |u 2| ≤ 3 / 4}
  let W_34 : Set R3 := Ψ '' D_34
  let K_hit : Set R3 := annSurfCarrier K ∩ W_34
  let U_dom : Set R3 := {u : R3 | |u 0| < c₁ + (1 / 2 : ℝ) * δ_x ∧ |u 1| < 1 ∧ |u 2| < 7 / 8}
  let U_78 : Set R3 := Ψ '' U_dom

  have hComp_D34 : IsCompact D_34 := by
    have hClosed_D34 : IsClosed D_34 :=
      ((isClosed_le (hCont_coord 0).abs continuous_const).inter
        ((isClosed_le (hCont_coord 1).abs continuous_const).inter
          (isClosed_le (hCont_coord 2).abs continuous_const))).inter
        (isClosed_le (hCont_coord 2).abs continuous_const)
    refine IsCompact.of_isClosed_subset
      (hCompactCube (c₁ + (1 / 2 : ℝ) * δ_x + 1)) hClosed_D34 ?_
    intro u ⟨⟨hu0, hu1, hu2⟩, _⟩ i
    fin_cases i
    · change |u 0| ≤ c₁ + (1 / 2 : ℝ) * δ_x + 1; linarith
    · change |u 1| ≤ c₁ + (1 / 2 : ℝ) * δ_x + 1; linarith
    · change |u 2| ≤ c₁ + (1 / 2 : ℝ) * δ_x + 1; linarith

  have hComp_W34 : IsCompact W_34 :=
    hComp_D34.image_of_continuousOn (hCont_Ψ.mono (fun _ hu => hu.1))
  have hComp_Khit : IsCompact K_hit :=
    (hCompCarrier K).inter_right hComp_W34.isClosed

  have hSub_Khit_U78 : K_hit ⊆ U_78 := by
    rintro z ⟨hzK, u, ⟨hu_ext, hu2_34⟩, rfl⟩
    obtain ⟨hu0, hu1⟩ := hCarrierClearance u hu_ext hzK
    exact ⟨u, ⟨by linarith, hu1, by linarith⟩, rfl⟩

  obtain ⟨δ_sep, hδ_sep_pos, hLeb⟩ :=
    lebesgue_number_lemma_of_metric (ι := Unit) (c := fun _ => U_78)
      hComp_Khit (fun _ => hOpen_U78)
      (fun z hz => Set.mem_iUnion.mpr ⟨(), hSub_Khit_U78 hz⟩)

  
  have hAxisInner : ∀ (j : Fin 3) (y : R3), inner ℝ (arrAxisVec j) y = y j := by
    intro j y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3]

  have hGridDiam : ∀ (N_grid : ℕ) (t : AnnTri3),
      1 ≤ N_grid →
      (∀ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∀ j : Fin 3, |v j| ≤ B) →
      (∀ p ∈ arrGridPlanes B N_grid,
        (∀ y ∈ annTriSet t, inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ annTriSet t, p.2 ≤ inner ℝ p.1 y)) →
      ∀ y ∈ annTriSet t, ∀ z ∈ annTriSet t, dist y z ≤ 2 * (B / (N_grid : ℝ)) := by
    intro N_grid t hN1 hBox hSign
    let η : ℝ := B / (N_grid : ℝ)
    have hN_pos : (0 : ℝ) < (N_grid : ℝ) := by exact_mod_cast (by omega : 0 < N_grid)
    have hN_ne : (N_grid : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hη_pos : 0 < η := div_pos hB_pos hN_pos
    have hη_ne : η ≠ 0 := ne_of_gt hη_pos
    have hNη : (N_grid : ℝ) * η = B := mul_div_cancel₀ B hN_ne
    have hCoordSpan : ∀ j : Fin 3, ∀ y ∈ annTriSet t, ∀ z ∈ annTriSet t, |y j - z j| ≤ η := by
      intro j
      let m_j : ℝ := min (t.1 j) (min (t.2.1 j) (t.2.2 j))
      let M_j : ℝ := max (t.1 j) (max (t.2.1 j) (t.2.2 j))
      have hv_min : ∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), v j = m_j := by
        rcases min_choice (t.1 j) (min (t.2.1 j) (t.2.2 j)) with h1 | h23
        · exact ⟨t.1, by simp, h1.symm⟩
        · rcases min_choice (t.2.1 j) (t.2.2 j) with h2 | h3
          · exact ⟨t.2.1, by simp, (h23.trans h2).symm⟩
          · exact ⟨t.2.2, by simp, (h23.trans h3).symm⟩
      have hv_max : ∃ v ∈ ({t.1, t.2.1, t.2.2} : Set R3), v j = M_j := by
        rcases max_choice (t.1 j) (max (t.2.1 j) (t.2.2 j)) with h1 | h23
        · exact ⟨t.1, by simp, h1.symm⟩
        · rcases max_choice (t.2.1 j) (t.2.2 j) with h2 | h3
          · exact ⟨t.2.1, by simp, (h23.trans h2).symm⟩
          · exact ⟨t.2.2, by simp, (h23.trans h3).symm⟩
      rcases hv_min with ⟨v_lo, hv_lo_mem, hv_lo_eq⟩
      rcases hv_max with ⟨v_hi, hv_hi_mem, hv_hi_eq⟩
      have hv_lo_tri : v_lo ∈ annTriSet t := subset_convexHull ℝ _ hv_lo_mem
      have hv_hi_tri : v_hi ∈ annTriSet t := subset_convexHull ℝ _ hv_hi_mem
      have hm_ge : -B ≤ m_j := by
        rw [← hv_lo_eq]; exact (abs_le.mp (hBox v_lo hv_lo_mem j)).1
      have hM_le : M_j ≤ B := by
        rw [← hv_hi_eq]; exact (abs_le.mp (hBox v_hi hv_hi_mem j)).2
      have hSpan : M_j - m_j ≤ η := by
        by_contra hgt_not
        have hgt : m_j + η < M_j := by linarith
        let s : ℝ := (m_j + B) / η
        have hsη : s * η = m_j + B := div_mul_cancel₀ (m_j + B) hη_ne
        have hs_nonneg : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hη_pos)
        have hs_lt : s < 2 * (N_grid : ℝ) - 1 := by
          by_contra hs_ge_not
          have hs_ge : 2 * (N_grid : ℝ) - 1 ≤ s := by linarith
          have hmul : (2 * (N_grid : ℝ) - 1) * η ≤ s * η :=
            mul_le_mul_of_nonneg_right hs_ge (le_of_lt hη_pos)
          nlinarith [hNη, hM_le, hgt, hsη, hmul]
        let q : ℤ := Int.floor s
        have hq_nonneg : 0 ≤ q := Int.floor_nonneg.mpr hs_nonneg
        let k : ℕ := q.toNat
        have hk_int : (k : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
        have hk_real : (k : ℝ) = (q : ℝ) := by exact_mod_cast hk_int
        have hk_le_s : (k : ℝ) ≤ s := by rw [hk_real]; exact Int.floor_le s
        have hs_lt_k1 : s < (k : ℝ) + 1 := by rw [hk_real]; exact Int.lt_floor_add_one s
        have hk1_lt_real : ((k + 1 : ℕ) : ℝ) < ((2 * N_grid : ℕ) : ℝ) := by
          push_cast; linarith
        have hk1_lt_2N : k + 1 < 2 * N_grid := Nat.cast_lt.mp hk1_lt_real
        have hk1_mem : k + 1 < 2 * N_grid + 1 := by omega
        let g_star : ℝ := -B + ((k + 1 : ℕ) : ℝ) * η
        have hp_mem : (arrAxisVec j, g_star) ∈ arrGridPlanes B N_grid := by
          unfold arrGridPlanes
          refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
          refine List.mem_map.mpr ⟨((k + 1 : ℕ) : ℝ), ?_, rfl⟩
          simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_range]
          exact ⟨k + 1, hk1_mem, by simp⟩
        have hm_lt_g : m_j < g_star := by
          have h1 : s * η < ((k : ℝ) + 1) * η := mul_lt_mul_of_pos_right hs_lt_k1 hη_pos
          have h2 : ((k + 1 : ℕ) : ℝ) * η = ((k : ℝ) + 1) * η := by push_cast; ring
          dsimp [g_star]
          linarith [hsη, h1, h2]
        have hg_lt_M : g_star < M_j := by
          have h1 : (k : ℝ) * η ≤ s * η :=
            mul_le_mul_of_nonneg_right hk_le_s (le_of_lt hη_pos)
          have h2 : ((k + 1 : ℕ) : ℝ) * η = (k : ℝ) * η + η := by push_cast; ring
          dsimp [g_star]
          linarith [hsη, h1, h2, hgt]
        rcases hSign (arrAxisVec j, g_star) hp_mem with hLe | hGe
        · have hhi := hLe v_hi hv_hi_tri
          rw [hAxisInner j v_hi, hv_hi_eq] at hhi
          linarith
        · have hlo := hGe v_lo hv_lo_tri
          rw [hAxisInner j v_lo, hv_lo_eq] at hlo
          linarith
      have hSlab : annTriSet t ⊆ {y : R3 | m_j ≤ y j ∧ y j ≤ M_j} := by
        refine convexHull_min ?_ ?_
        · intro v hv
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
          rcases hv with rfl | rfl | rfl
          · exact ⟨min_le_left _ _, le_max_left _ _⟩
          · exact ⟨le_trans (min_le_right _ _) (min_le_left _ _),
              le_trans (le_max_left _ _) (le_max_right _ _)⟩
          · exact ⟨le_trans (min_le_right _ _) (min_le_right _ _),
              le_trans (le_max_right _ _) (le_max_right _ _)⟩
        · intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ α β hα hβ hαβ
          have hxy : (α • x + β • y) j = α * x j + β * y j := by simp
          refine ⟨?_, ?_⟩ <;> dsimp only <;> rw [hxy]
          · calc m_j = (α + β) * m_j := by rw [hαβ, one_mul]
              _ = α * m_j + β * m_j := by ring
              _ ≤ α * x j + β * y j :=
                add_le_add (mul_le_mul_of_nonneg_left hx1 hα) (mul_le_mul_of_nonneg_left hy1 hβ)
          · calc α * x j + β * y j
                ≤ α * M_j + β * M_j :=
                  add_le_add (mul_le_mul_of_nonneg_left hx2 hα) (mul_le_mul_of_nonneg_left hy2 hβ)
              _ = (α + β) * M_j := by ring
              _ = M_j := by rw [hαβ, one_mul]
      intro y hy z hz
      obtain ⟨hy1, hy2⟩ := hSlab hy
      obtain ⟨hz1, hz2⟩ := hSlab hz
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    intro y hy z hz
    rw [dist_eq_norm]
    have hnorm_sq : ‖y - z‖ ^ 2 = ∑ j : Fin 3, ‖(y - z).ofLp j‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y - z)
    rw [Fin.sum_univ_three] at hnorm_sq
    have hsq : ∀ j : Fin 3, ‖(y - z).ofLp j‖ ^ 2 ≤ η ^ 2 := by
      intro j
      have hj : ‖(y - z).ofLp j‖ = |y j - z j| := by simp [Real.norm_eq_abs]
      rw [hj]
      have hle := hCoordSpan j y hy z hz
      have h0 := abs_nonneg (y j - z j)
      nlinarith
    have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2
    have hn0 : 0 ≤ ‖y - z‖ := norm_nonneg (y - z)
    nlinarith

  
  have hCentMem : ∀ t : AnnTri3, triCentroid t ∈ annTriSet t := by
    intro t
    have hConv : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
    have hv1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hv2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hv3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hm23 : (1 / 2 : ℝ) • t.2.1 + (1 / 2 : ℝ) • t.2.2 ∈ annTriSet t :=
      hConv hv2 hv3 (by norm_num) (by norm_num) (by norm_num)
    have hc : (1 / 3 : ℝ) • t.1 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.2.1 + (1 / 2 : ℝ) • t.2.2) ∈
        annTriSet t :=
      hConv hv1 hm23 (by norm_num) (by norm_num) (by norm_num)
    have hEq : (1 / 3 : ℝ) • t.1 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • t.2.1 + (1 / 2 : ℝ) • t.2.2) =
        triCentroid t := by
      ext j; simp [triCentroid]; ring
    rwa [hEq] at hc

  have hCentHalf : ∀ (t : AnnTri3) (w : R3) (b : ℝ),
      ((∀ y ∈ annTriSet t, inner ℝ w y ≤ b) ∨ (∀ y ∈ annTriSet t, b ≤ inner ℝ w y)) →
      inner ℝ w (triCentroid t) ≤ b →
      ∀ y ∈ annTriSet t, inner ℝ w y ≤ b := by
    intro t w b hSign hCent
    rcases hSign with hLe | hGe
    · exact hLe
    · have hv1 : b ≤ inner ℝ w t.1 := hGe t.1 (subset_convexHull ℝ _ (by simp))
      have hv2 : b ≤ inner ℝ w t.2.1 := hGe t.2.1 (subset_convexHull ℝ _ (by simp))
      have hv3 : b ≤ inner ℝ w t.2.2 := hGe t.2.2 (subset_convexHull ℝ _ (by simp))
      have hCentExp : inner ℝ w (triCentroid t) =
          (1 / 3 : ℝ) * (inner ℝ w t.1 + inner ℝ w t.2.1 + inner ℝ w t.2.2) := by
        unfold triCentroid
        rw [inner_smul_right, inner_add_right, inner_add_right]
      rw [hCentExp] at hCent
      have hHalfConv : Convex ℝ {y : R3 | inner ℝ w y ≤ b} := by
        intro x hx y hy α β hα hβ hαβ
        rw [Set.mem_setOf_eq] at hx hy ⊢
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc α * inner ℝ w x + β * inner ℝ w y
            ≤ α * b + β * b :=
              add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
          _ = (α + β) * b := by ring
          _ = b := by rw [hαβ, one_mul]
      have hSubHalf : annTriSet t ⊆ {y : R3 | inner ℝ w y ≤ b} := by
        refine convexHull_min ?_ hHalfConv
        intro v hv
        change inner ℝ w v ≤ b
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl <;> linarith
      exact fun y hy => hSubHalf hy

  let planes_dom : List (R3 × ℝ) := cells_dom.flatten

  have hDomAff : ∀ τ_c : AnnTri3,
      annTriSet τ_c ⊆ P_ext →
      (∀ pl ∈ planes_dom,
        (∀ u ∈ annTriSet τ_c, inner ℝ pl.1 u ≤ pl.2) ∨
        (∀ u ∈ annTriSet τ_c, pl.2 ≤ inner ℝ pl.1 u)) →
      ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ A (annTriSet τ_c) := by
    intro τ_c hSub_c hSign_c
    have hc_ext : triCentroid τ_c ∈ pbPrismExtDom c₁ δ_x := hSub_c (hCentMem τ_c)
    rw [hPart_dom.2.2] at hc_ext
    rcases hc_ext with ⟨G, hG_mem, hc_G⟩
    have hSub_G : annTriSet τ_c ⊆ polyCellSet G := by
      intro u hu pl hpl
      have hpl_dom : pl ∈ planes_dom := List.mem_flatten.mpr ⟨G, hG_mem, hpl⟩
      exact hCentHalf τ_c pl.1 pl.2 (hSign_c pl hpl_dom) (hc_G pl hpl) u hu
    obtain ⟨A, hEqA⟩ := hAff_dom G hG_mem
    exact ⟨A, hEqA.mono hSub_G⟩

  let B_of : (h : {H // H ∈ cells_inv}) → (R3 →ᵃ[ℝ] R3) :=
    fun h => (hAff_inv h.1 h.2).choose
  have hB_of_spec : ∀ h : {H // H ∈ cells_inv}, Set.EqOn Ψ_inv (B_of h) (polyCellSet h.1) :=
    fun h => (hAff_inv h.1 h.2).choose_spec

  have hPullInner : ∀ (M : R3 →ᵃ[ℝ] R3) (pl : R3 × ℝ) (y : R3),
      inner ℝ (pullbackPlane3 M pl).1 y + inner ℝ pl.1 (M 0) = inner ℝ pl.1 (M y) := by
    intro M pl y
    unfold pullbackPlane3
    dsimp only
    have hy : y = y +ᵥ (0 : R3) := by rw [vadd_eq_add, add_zero]
    have hMy : M y = M.linear y + M 0 := by
      conv_lhs => rw [hy]
      rw [AffineMap.map_vadd, vadd_eq_add]
    rw [hMy, inner_add_right, LinearMap.adjoint_inner_left]

  let planes_inv_pull : List (R3 × ℝ) :=
    cells_inv.flatten ++
      cells_inv.attach.flatMap (fun h => planes_dom.map (pullbackPlane3 (B_of h)))

  have hInvPullAff : ∀ τ : AnnTri3,
      annTriSet τ ⊆ Ψ '' P_ext →
      (∀ p ∈ planes_inv_pull,
        (∀ y ∈ annTriSet τ, inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ annTriSet τ, p.2 ≤ inner ℝ p.1 y)) →
      (∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ_inv B (annTriSet τ)) ∧
      (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Ψ A (Ψ_inv '' annTriSet τ)) ∧
      (∀ pl ∈ planes_dom,
        (∀ u ∈ Ψ_inv '' annTriSet τ, inner ℝ pl.1 u ≤ pl.2) ∨
        (∀ u ∈ Ψ_inv '' annTriSet τ, pl.2 ≤ inner ℝ pl.1 u)) := by
    intro τ hSub_τ hSign_τ
    have hc_im : triCentroid τ ∈ Ψ '' pbPrismExtDom c₁ δ_x := hSub_τ (hCentMem τ)
    rw [hPart_inv.2.2] at hc_im
    rcases hc_im with ⟨H, hH_mem, hc_H⟩
    have hSub_H : annTriSet τ ⊆ polyCellSet H := by
      intro y hy p hp
      have hp_all : p ∈ planes_inv_pull :=
        List.mem_append.mpr (Or.inl (List.mem_flatten.mpr ⟨H, hH_mem, hp⟩))
      exact hCentHalf τ p.1 p.2 (hSign_τ p hp_all) (hc_H p hp) y hy
    let h_sub : {H' // H' ∈ cells_inv} := ⟨H, hH_mem⟩
    let B_H : R3 →ᵃ[ℝ] R3 := B_of h_sub
    have hEq_BH : Set.EqOn Ψ_inv B_H (annTriSet τ) := (hB_of_spec h_sub).mono hSub_H
    have hSign_dom_im : ∀ pl ∈ planes_dom,
        (∀ u ∈ Ψ_inv '' annTriSet τ, inner ℝ pl.1 u ≤ pl.2) ∨
        (∀ u ∈ Ψ_inv '' annTriSet τ, pl.2 ≤ inner ℝ pl.1 u) := by
      intro pl hpl
      let p' : R3 × ℝ := pullbackPlane3 B_H pl
      have hp'_mem : p' ∈ planes_inv_pull := by
        refine List.mem_append.mpr (Or.inr ?_)
        refine List.mem_flatMap.mpr ⟨h_sub, List.mem_attach _ _, ?_⟩
        exact List.mem_map.mpr ⟨pl, hpl, rfl⟩
      rcases hSign_τ p' hp'_mem with hLe | hGe
      · left
        rintro u ⟨y, hy, rfl⟩
        have h1 := hLe y hy
        have hId := hPullInner B_H pl y
        have hp'2 : p'.2 = pl.2 - inner ℝ pl.1 (B_H 0) := rfl
        rw [hEq_BH hy]
        linarith
      · right
        rintro u ⟨y, hy, rfl⟩
        have h1 := hGe y hy
        have hId := hPullInner B_H pl y
        have hp'2 : p'.2 = pl.2 - inner ℝ pl.1 (B_H 0) := rfl
        rw [hEq_BH hy]
        linarith
    let τ_u : AnnTri3 := (B_H τ.1, B_H τ.2.1, B_H τ.2.2)
    have hIm_eq : Ψ_inv '' annTriSet τ = annTriSet τ_u := by
      calc Ψ_inv '' annTriSet τ
          = B_H '' annTriSet τ := Set.image_congr hEq_BH
        _ = B_H '' convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) := rfl
        _ = convexHull ℝ (B_H '' ({τ.1, τ.2.1, τ.2.2} : Set R3)) :=
            AffineMap.image_convexHull B_H _
        _ = convexHull ℝ ({B_H τ.1, B_H τ.2.1, B_H τ.2.2} : Set R3) := by
            congr 1; simp [Set.image_insert_eq, Set.image_singleton]
        _ = annTriSet τ_u := rfl
    have hSub_u_ext : annTriSet τ_u ⊆ P_ext := by
      rw [← hIm_eq]
      rintro u ⟨y, hy, rfl⟩
      exact hMaps_inv (hSub_τ hy)
    have hSign_u : ∀ pl ∈ planes_dom,
        (∀ u ∈ annTriSet τ_u, inner ℝ pl.1 u ≤ pl.2) ∨
        (∀ u ∈ annTriSet τ_u, pl.2 ≤ inner ℝ pl.1 u) := by
      rwa [← hIm_eq]
    obtain ⟨A, hEqA⟩ := hDomAff τ_u hSub_u_ext hSign_u
    rw [← hIm_eq] at hEqA
    exact ⟨⟨B_H, hEq_BH⟩, ⟨A, hEqA⟩, hSign_dom_im⟩

  
  let N_grid : ℕ := Nat.ceil (2 * B / δ_sep) + 1
  have hN_grid_ge1 : 1 ≤ N_grid := by omega
  have hMesh_lt : 2 * (B / (N_grid : ℝ)) < δ_sep := by
    have hN_pos : (0 : ℝ) < (N_grid : ℝ) := by exact_mod_cast (by omega : 0 < N_grid)
    have hN_ne : (N_grid : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hCeil : 2 * B / δ_sep ≤ (Nat.ceil (2 * B / δ_sep) : ℝ) := Nat.le_ceil _
    have hLt_N : 2 * B / δ_sep < (N_grid : ℝ) := by
      dsimp [N_grid]; push_cast; linarith
    have h2B_lt : 2 * B < (N_grid : ℝ) * δ_sep := by
      have h1 := mul_lt_mul_of_pos_right hLt_N hδ_sep_pos
      rwa [div_mul_cancel₀ (2 * B) (ne_of_gt hδ_sep_pos)] at h1
    have hEq : 2 * (B / (N_grid : ℝ)) * (N_grid : ℝ) = 2 * B := by
      calc 2 * (B / (N_grid : ℝ)) * (N_grid : ℝ)
          = 2 * (B / (N_grid : ℝ) * (N_grid : ℝ)) := by ring
        _ = 2 * B := by rw [div_mul_cancel₀ B hN_ne]
    nlinarith

  let planes_all : List (R3 × ℝ) := arrGridPlanes B N_grid ++ planes_inv_pull
  let K₀ : List AnnTri3 := cutSurfByPlanes planes_all K
  obtain ⟨hK₀_ne_imp, hK₀_ori, hK₀_car, hK₀_bdry, hK₀_chi, _, hK₀_sign⟩ :=
    _hCut planes_all K hOri
  have hK₀_ne : K₀ ≠ [] := hK₀_ne_imp hKne

  let vals : List ℝ := (annSurfVerts K₀).map (fun v => (Ψ_inv v) 2)
  let N_v : ℕ := vals.length
  let D_v : ℝ := 2 * ((N_v : ℝ) + 2)
  have hDv_ge4 : 4 ≤ D_v := by
    dsimp [D_v]
    have h0 : (0 : ℝ) ≤ (N_v : ℝ) := Nat.cast_nonneg N_v
    linarith
  have hDv_pos : 0 < D_v := by linarith
  have hDv_ne : D_v ≠ 0 := ne_of_gt hDv_pos
  let cand : Fin (N_v + 1) → ℝ := fun j => -(1 / 4 : ℝ) + ((j.val : ℝ) + 1) / D_v
  have hCand_in : ∀ j : Fin (N_v + 1), cand j ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) := by
    intro j
    have hj_lt : j.val < N_v + 1 := j.isLt
    have hj_le : (j.val : ℝ) ≤ (N_v : ℝ) := by exact_mod_cast (by omega : j.val ≤ N_v)
    have hj_nonneg : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    have hpos : 0 < ((j.val : ℝ) + 1) / D_v := div_pos (by linarith) hDv_pos
    have hlt_half : ((j.val : ℝ) + 1) / D_v < 1 / 2 := by
      have hnum : (j.val : ℝ) + 1 < (1 / 2 : ℝ) * D_v := by dsimp [D_v]; linarith
      have h1 : ((j.val : ℝ) + 1) / D_v * D_v = (j.val : ℝ) + 1 :=
        div_mul_cancel₀ _ hDv_ne
      nlinarith
    dsimp [cand]
    exact ⟨by linarith, by linarith⟩
  have hCand_inj : Function.Injective cand := by
    intro j₁ j₂ hEq
    have hsub : ((j₁.val : ℝ) + 1) / D_v = ((j₂.val : ℝ) + 1) / D_v := by
      dsimp [cand] at hEq; linarith
    have hmul : (j₁.val : ℝ) + 1 = (j₂.val : ℝ) + 1 := by
      calc (j₁.val : ℝ) + 1
          = ((j₁.val : ℝ) + 1) / D_v * D_v := (div_mul_cancel₀ _ hDv_ne).symm
        _ = ((j₂.val : ℝ) + 1) / D_v * D_v := by rw [hsub]
        _ = (j₂.val : ℝ) + 1 := div_mul_cancel₀ _ hDv_ne
    have hnat : j₁.val = j₂.val :=
      Nat.cast_inj.mp (by linarith : (j₁.val : ℝ) = (j₂.val : ℝ))
    exact Fin.ext hnat

  have hExists_avoid : ∃ j : Fin (N_v + 1), cand j ∉ vals := by
    by_contra! hAll
    have hIdx : ∀ j : Fin (N_v + 1), ∃ i : Fin N_v, vals[i.val]'i.isLt = cand j := by
      intro j
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (hAll j)
      exact ⟨⟨i, hi⟩, hget⟩
    let idxOf : Fin (N_v + 1) → Fin N_v := fun j => (hIdx j).choose
    have hIdx_spec : ∀ j : Fin (N_v + 1), vals[(idxOf j).val]'(idxOf j).isLt = cand j :=
      fun j => (hIdx j).choose_spec
    have hCard : Fintype.card (Fin N_v) < Fintype.card (Fin (N_v + 1)) := by simp
    obtain ⟨j₁, j₂, hj_ne, hEq_idx⟩ := Fintype.exists_ne_map_eq_of_card_lt idxOf hCard
    have hEq_cand : cand j₁ = cand j₂ := by
      calc cand j₁ = vals[(idxOf j₁).val]'(idxOf j₁).isLt := (hIdx_spec j₁).symm
        _ = vals[(idxOf j₂).val]'(idxOf j₂).isLt := by simp only [hEq_idx]
        _ = cand j₂ := hIdx_spec j₂
    exact hj_ne (hCand_inj hEq_cand)

  obtain ⟨j_star, hj_avoid⟩ := hExists_avoid
  let t_cut : ℝ := cand j_star
  have hj_avoid_t : t_cut ∉ vals := hj_avoid
  have ht_cut : t_cut ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) := hCand_in j_star
  let foldMin : List ℝ → ℝ := fun L => L.foldr min (1 / 4 : ℝ)
  have hFold_le : ∀ L : List ℝ, foldMin L ≤ 1 / 4 := by
    intro L
    induction L with
    | nil => exact le_rfl
    | cons a as ih => exact le_trans (min_le_right a (foldMin as)) ih
  have hFold_pos : ∀ L : List ℝ, (∀ x ∈ L, 0 < x) → 0 < foldMin L := by
    intro L hPos
    induction L with
    | nil => dsimp [foldMin]; norm_num
    | cons a as ih =>
      exact lt_min (hPos a (List.mem_cons.mpr (Or.inl rfl)))
        (ih (fun x hx => hPos x (List.mem_cons.mpr (Or.inr hx))))
  have hFold_mem : ∀ (L : List ℝ) (x : ℝ), x ∈ L → foldMin L ≤ x := by
    intro L x hx
    induction L with
    | nil => cases hx
    | cons a as ih =>
      rcases List.mem_cons.mp hx with rfl | hx_as
      · exact min_le_left x (foldMin as)
      · exact le_trans (min_le_right a (foldMin as)) (ih hx_as)
  let gaps : List ℝ := vals.map (fun z => |z - t_cut| / 2)
  let ε₀ : ℝ := foldMin gaps
  have hε₀_pos : 0 < ε₀ := by
    refine hFold_pos gaps ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
    have hne : z ≠ t_cut := by
      intro hEq; apply hj_avoid_t; rwa [← hEq]
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have hε₀ : ε₀ ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hε₀_pos, hFold_le gaps⟩
  have hNoVert₀ : ∀ v ∈ annSurfVerts K₀, |(Ψ_inv v) 2 - t_cut| > ε₀ := by
    intro v hv
    let z : ℝ := (Ψ_inv v) 2
    have hz_vals : z ∈ vals := List.mem_map.mpr ⟨v, hv, rfl⟩
    have hne : z ≠ t_cut := by
      intro hEq; apply hj_avoid_t; rwa [← hEq]
    have hpos : 0 < |z - t_cut| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hgap_mem : |z - t_cut| / 2 ∈ gaps := List.mem_map.mpr ⟨z, hz_vals, rfl⟩
    have hle : ε₀ ≤ |z - t_cut| / 2 := hFold_mem gaps _ hgap_mem
    change ε₀ < |z - t_cut|
    linarith

  
  refine ⟨K₀, planes_dom, t_cut, ε₀,
    hK₀_ne, hK₀_ori, hK₀_car, hK₀_bdry, hK₀_chi,
    ht_cut, hε₀, hNoVert₀, ?_, hDomAff⟩
  intro τ hτ hHit
  rcases hHit with ⟨z₀, hz₀_τ, hz₀_W34⟩
  have hτ_sub_K : annTriSet τ ⊆ annSurfCarrier K := by
    intro y hy
    rw [← hK₀_car]
    exact ⟨τ, hτ, hy⟩
  have hz₀_Khit : z₀ ∈ K_hit := ⟨hτ_sub_K hz₀_τ, hz₀_W34⟩
  obtain ⟨_, hBall_z₀⟩ := hLeb z₀ hz₀_Khit
  have hBox_τ : ∀ v ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3), ∀ j : Fin 3, |v j| ≤ B :=
    fun v hv j => hK_box v (hτ_sub_K (subset_convexHull ℝ _ hv)) j
  have hSign_grid : ∀ p ∈ arrGridPlanes B N_grid,
      (∀ y ∈ annTriSet τ, inner ℝ p.1 y ≤ p.2) ∨
      (∀ y ∈ annTriSet τ, p.2 ≤ inner ℝ p.1 y) :=
    fun p hp => hK₀_sign τ hτ p (List.mem_append.mpr (Or.inl hp))
  have hSub_τ_78 : annTriSet τ ⊆
      Ψ '' {u : R3 | |u 0| ≤ c₁ ∧ |u 1| < 1 ∧ |u 2| < 7 / 8} := by
    intro y hy
    have hdist_le : dist y z₀ ≤ 2 * (B / (N_grid : ℝ)) :=
      hGridDiam N_grid τ hN_grid_ge1 hBox_τ hSign_grid y hy z₀ hz₀_τ
    have hy_ball : y ∈ Metric.ball z₀ δ_sep :=
      Metric.mem_ball.mpr (lt_of_le_of_lt hdist_le hMesh_lt)
    rcases hBall_z₀ hy_ball with ⟨u, ⟨hu0_lt, hu1_lt, hu2_lt⟩, rfl⟩
    have hu_ext : u ∈ P_ext := ⟨le_of_lt hu0_lt, le_of_lt hu1_lt, by linarith⟩
    have hu_cl := hCarrierClearance u hu_ext (hτ_sub_K hy)
    exact ⟨u, ⟨hu_cl.1, hu1_lt, hu2_lt⟩, rfl⟩
  have hSub_τ_ext : annTriSet τ ⊆ Ψ '' P_ext := by
    refine Set.Subset.trans hSub_τ_78 (Set.image_mono ?_)
    rintro u ⟨hu0, hu1, hu2⟩
    exact ⟨by linarith, le_of_lt hu1, by linarith⟩
  have hSign_pull : ∀ p ∈ planes_inv_pull,
      (∀ y ∈ annTriSet τ, inner ℝ p.1 y ≤ p.2) ∨
      (∀ y ∈ annTriSet τ, p.2 ≤ inner ℝ p.1 y) :=
    fun p hp => hK₀_sign τ hτ p (List.mem_append.mpr (Or.inr hp))
  obtain ⟨hB, hA, hDomSign⟩ := hInvPullAff τ hSub_τ_ext hSign_pull
  exact ⟨hSub_τ_78, hB, hA, hDomSign⟩

