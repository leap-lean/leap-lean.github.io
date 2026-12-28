import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_k0_tri_dual_basis_halfspaces : ∀ (τ : AnnTri3),
      ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) →
      (let h_c := csus_k0_triCarrierPlane τ
       let h₀ := csus_k0_triEdgePlane0 τ
       let h₁ := csus_k0_triEdgePlane1 τ
       let h₂ := csus_k0_triEdgePlane2 τ
       h_c.1 ≠ 0 ∧ h₀.1 ≠ 0 ∧ h₁.1 ≠ 0 ∧ h₂.1 ≠ 0 ∧
       annTriSet τ = {y : R3 | inner ℝ h_c.1 y = h_c.2 ∧
         h₀.2 ≤ inner ℝ h₀.1 y ∧ h₁.2 ≤ inner ℝ h₁.1 y ∧ h₂.2 ≤ inner ℝ h₂.1 y} ∧
       ∀ y : R3, det3Vec (τ.2.1 - τ.1) (y - τ.1) (τ.2.2 - τ.1) = -(inner ℝ h_c.1 y - h_c.2)) :=
by
  intro τ hNC
  dsimp only
  let p₀ : R3 := τ.1
  let p₁ : R3 := τ.2.1
  let p₂ : R3 := τ.2.2
  let u : R3 := p₁ - p₀
  let v : R3 := p₂ - p₀
  let n : R3 := crossR3 u v
  let w₀ : R3 := crossR3 n u
  let w₁ : R3 := crossR3 n (p₂ - p₁)
  let w₂ : R3 := crossR3 n (p₀ - p₂)
  let h_c : R3 × ℝ := csus_k0_triCarrierPlane τ
  let h₀ : R3 × ℝ := csus_k0_triEdgePlane0 τ
  let h₁ : R3 × ℝ := csus_k0_triEdgePlane1 τ
  let h₂ : R3 × ℝ := csus_k0_triEdgePlane2 τ

  have hExt3 : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hInner : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply]
    ring

  have hCross0 : ∀ x y : R3, (crossR3 x y) 0 = x 1 * y 2 - x 2 * y 1 := by
    intro x y; simp [crossR3, BraidClosure.mkR3]
  have hCross1 : ∀ x y : R3, (crossR3 x y) 1 = x 2 * y 0 - x 0 * y 2 := by
    intro x y; simp [crossR3, BraidClosure.mkR3]
  have hCross2 : ∀ x y : R3, (crossR3 x y) 2 = x 0 * y 1 - x 1 * y 0 := by
    intro x y; simp [crossR3, BraidClosure.mkR3]

  have hn_ne : h_c.1 ≠ 0 := by
    change n ≠ 0
    intro hn_zero
    have hn0 : u 1 * v 2 - u 2 * v 1 = 0 := by
      have h := congrArg (fun x : R3 => x 0) hn_zero
      simpa [n, hCross0] using h
    have hn1 : u 2 * v 0 - u 0 * v 2 = 0 := by
      have h := congrArg (fun x : R3 => x 1) hn_zero
      simpa [n, hCross1] using h
    have hn2 : u 0 * v 1 - u 1 * v 0 = 0 := by
      have h := congrArg (fun x : R3 => x 2) hn_zero
      simpa [n, hCross2] using h
    apply hNC
    rw [collinear_iff_of_mem (Set.mem_insert p₀ {p₁, p₂})]
    have hPropOf : ∀ r₂ : ℝ, v = r₂ • u →
        ∃ w : R3, ∀ p ∈ ({p₀, p₁, p₂} : Set R3), ∃ r : ℝ, p = r • w +ᵥ p₀ := by
      intro r₂ hr₂
      refine ⟨u, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨0, by simp [vadd_eq_add]⟩
      · exact ⟨1, by simp [vadd_eq_add, u]⟩
      · exact ⟨r₂, by rw [vadd_eq_add, ← hr₂]; simp [v]⟩
    by_cases hu0 : u 0 = 0
    · by_cases hu1 : u 1 = 0
      · by_cases hu2 : u 2 = 0
        · have hu_zero : u = 0 := hExt3 hu0 hu1 hu2
          have hp1_eq : p₁ = p₀ := sub_eq_zero.mp hu_zero
          refine ⟨v, ?_⟩
          rintro p (rfl | rfl | rfl)
          · exact ⟨0, by simp [vadd_eq_add]⟩
          · exact ⟨0, by simp [vadd_eq_add, hp1_eq]⟩
          · exact ⟨1, by simp [vadd_eq_add, v]⟩
        · refine hPropOf (v 2 / u 2) (hExt3 ?_ ?_ ?_)
          · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu2]
            linear_combination hn1
          · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu2]
            linear_combination -hn0
          · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu2]
      · refine hPropOf (v 1 / u 1) (hExt3 ?_ ?_ ?_)
        · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu1]
          linear_combination -hn2
        · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu1]
        · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu1]
          linear_combination hn0
    · refine hPropOf (v 0 / u 0) (hExt3 ?_ ?_ ?_)
      · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu0]
      · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu0]
        linear_combination hn2
      · simp only [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu0]
        linear_combination -hn1

  let N : ℝ := inner ℝ n n
  have hN_pos : 0 < N := real_inner_self_pos.mpr hn_ne
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hN_nonneg : 0 ≤ N := le_of_lt hN_pos
  have hN_coord : N = n 0 * n 0 + n 1 * n 1 + n 2 * n 2 := hInner n n

  have hw₁_cross : w₁ = crossR3 n (v - u) := by
    dsimp only [w₁, u, v]
    rw [sub_sub_sub_cancel_right]
  have hw₂_cross : w₂ = crossR3 n (-v) := by
    dsimp only [w₂, v]
    rw [← neg_sub]

  have h_nu : inner ℝ n u = 0 := by
    rw [hInner]
    simp only [n, hCross0, hCross1, hCross2]
    ring
  have h_nv : inner ℝ n v = 0 := by
    rw [hInner]
    simp only [n, hCross0, hCross1, hCross2]
    ring
  have h_w0_u : inner ℝ w₀ u = 0 := by
    rw [hInner]
    simp only [w₀, hCross0, hCross1, hCross2]
    ring
  have h_w0_v : inner ℝ w₀ v = N := by
    rw [hInner, hN_coord]
    simp only [w₀, n, hCross0, hCross1, hCross2]
    ring
  have h_w2_v : inner ℝ w₂ v = 0 := by
    rw [hw₂_cross, hInner]
    simp only [hCross0, hCross1, hCross2, PiLp.neg_apply]
    ring
  have h_w2_u : inner ℝ w₂ u = N := by
    rw [hw₂_cross, hInner, hN_coord]
    simp only [n, hCross0, hCross1, hCross2, PiLp.neg_apply]
    ring

  have h_w_sum : w₀ + w₁ + w₂ = 0 := by
    rw [hw₁_cross, hw₂_cross]
    refine hExt3 ?_ ?_ ?_
    · simp only [w₀, hCross0, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply]
      ring
    · simp only [w₀, hCross1, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply]
      ring
    · simp only [w₀, hCross2, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply]
      ring

  have h_w1_eq : w₁ = -(w₀ + w₂) := by
    calc w₁ = (w₀ + w₁ + w₂) - (w₀ + w₂) := by abel
      _ = -(w₀ + w₂) := by rw [h_w_sum, zero_sub]

  have h_w1_u : inner ℝ w₁ u = -N := by
    rw [h_w1_eq, inner_neg_left, inner_add_left, h_w0_u, h_w2_u, zero_add]

  have hw₀_ne : h₀.1 ≠ 0 := by
    change w₀ ≠ 0
    intro h0
    rw [h0, inner_zero_left] at h_w0_v
    exact hN_ne h_w0_v.symm
  have hw₁_ne : h₁.1 ≠ 0 := by
    change w₁ ≠ 0
    intro h0
    rw [h0, inner_zero_left] at h_w1_u
    linarith
  have hw₂_ne : h₂.1 ≠ 0 := by
    change w₂ ≠ 0
    intro h0
    rw [h0, inner_zero_left] at h_w2_u
    exact hN_ne h_w2_u.symm

  have hGibbs : ∀ z : R3,
      N • z = inner ℝ w₂ z • u + inner ℝ w₀ z • v + inner ℝ n z • n := by
    intro z
    rw [hInner w₂ z, hInner w₀ z, hInner n z, hN_coord, hw₂_cross]
    refine hExt3 ?_ ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        w₀, n, hCross0, hCross1, hCross2, PiLp.neg_apply]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        w₀, n, hCross0, hCross1, hCross2, PiLp.neg_apply]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        w₀, n, hCross0, hCross1, hCross2, PiLp.neg_apply]
      ring

  have hMargin_c : ∀ y : R3, inner ℝ h_c.1 y - h_c.2 = inner ℝ n (y - p₀) :=
    fun y => (inner_sub_right n y p₀).symm
  have hMargin_0 : ∀ y : R3, inner ℝ h₀.1 y - h₀.2 = inner ℝ w₀ (y - p₀) :=
    fun y => (inner_sub_right w₀ y p₀).symm
  have hMargin_2 : ∀ y : R3, inner ℝ h₂.1 y - h₂.2 = inner ℝ w₂ (y - p₀) := by
    intro y
    change inner ℝ w₂ y - inner ℝ w₂ p₂ = inner ℝ w₂ (y - p₀)
    rw [← inner_sub_right, show y - p₂ = (y - p₀) - v by dsimp only [v]; abel,
      inner_sub_right, h_w2_v, sub_zero]
  have hMargin_1 : ∀ y : R3,
      inner ℝ h₁.1 y - h₁.2 = N - inner ℝ w₀ (y - p₀) - inner ℝ w₂ (y - p₀) := by
    intro y
    change inner ℝ w₁ y - inner ℝ w₁ p₁ = N - inner ℝ w₀ (y - p₀) - inner ℝ w₂ (y - p₀)
    rw [← inner_sub_right, show y - p₁ = (y - p₀) - u by dsimp only [u]; abel,
      inner_sub_right, h_w1_u, h_w1_eq, inner_neg_left, inner_add_left]
    ring

  have hDet : ∀ y : R3, det3Vec u (y - p₀) v = -(inner ℝ h_c.1 y - h_c.2) := by
    intro y
    rw [hMargin_c y, hInner n (y - p₀)]
    dsimp only [det3Vec, n]
    rw [hCross0 u v, hCross1 u v, hCross2 u v]
    ring

  let H_τ : Set R3 := {y : R3 | inner ℝ h_c.1 y = h_c.2 ∧
    h₀.2 ≤ inner ℝ h₀.1 y ∧ h₁.2 ≤ inner ℝ h₁.1 y ∧ h₂.2 ≤ inner ℝ h₂.1 y}

  have hSub_fwd : annTriSet τ ⊆ H_τ := by
    refine convexHull_min ?_ ?_
    · rintro y (rfl | rfl | rfl)
      · refine ⟨?_, ?_, ?_, ?_⟩
        · have hc := hMargin_c p₀; rw [sub_self, inner_zero_right] at hc; linarith
        · have h0 := hMargin_0 p₀; rw [sub_self, inner_zero_right] at h0; linarith
        · have h1 := hMargin_1 p₀; rw [sub_self, inner_zero_right, inner_zero_right] at h1; linarith
        · have h2 := hMargin_2 p₀; rw [sub_self, inner_zero_right] at h2; linarith
      · refine ⟨?_, ?_, ?_, ?_⟩
        · have hc := hMargin_c p₁; change inner ℝ h_c.1 p₁ - h_c.2 = inner ℝ n u at hc
          rw [h_nu] at hc; linarith
        · have h0 := hMargin_0 p₁; change inner ℝ h₀.1 p₁ - h₀.2 = inner ℝ w₀ u at h0
          rw [h_w0_u] at h0; linarith
        · have h1 := hMargin_1 p₁
          change inner ℝ h₁.1 p₁ - h₁.2 = N - inner ℝ w₀ u - inner ℝ w₂ u at h1
          rw [h_w0_u, h_w2_u] at h1; linarith
        · have h2 := hMargin_2 p₁; change inner ℝ h₂.1 p₁ - h₂.2 = inner ℝ w₂ u at h2
          rw [h_w2_u] at h2; linarith
      · refine ⟨?_, ?_, ?_, ?_⟩
        · have hc := hMargin_c p₂; change inner ℝ h_c.1 p₂ - h_c.2 = inner ℝ n v at hc
          rw [h_nv] at hc; linarith
        · have h0 := hMargin_0 p₂; change inner ℝ h₀.1 p₂ - h₀.2 = inner ℝ w₀ v at h0
          rw [h_w0_v] at h0; linarith
        · have h1 := hMargin_1 p₂
          change inner ℝ h₁.1 p₂ - h₁.2 = N - inner ℝ w₀ v - inner ℝ w₂ v at h1
          rw [h_w0_v, h_w2_v] at h1; linarith
        · have h2 := hMargin_2 p₂; change inner ℝ h₂.1 p₂ - h₂.2 = inner ℝ w₂ v at h2
          rw [h_w2_v] at h2; linarith
    · rintro x ⟨hcx, h0x, h1x, h2x⟩ y ⟨hcy, h0y, h1y, h2y⟩ a b ha hb hab
      have hCombLe : ∀ {w : R3} {d : ℝ}, d ≤ inner ℝ w x → d ≤ inner ℝ w y →
          d ≤ inner ℝ w (a • x + b • y) := by
        intro w d hwx hwy
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc d = (a + b) * d := by rw [hab, one_mul]
          _ = a * d + b * d := by ring
          _ ≤ a * inner ℝ w x + b * inner ℝ w y :=
            add_le_add (mul_le_mul_of_nonneg_left hwx ha) (mul_le_mul_of_nonneg_left hwy hb)
      refine ⟨?_, hCombLe h0x h0y, hCombLe h1x h1y, hCombLe h2x h2y⟩
      rw [inner_add_right, inner_smul_right, inner_smul_right, hcx, hcy]
      calc a * h_c.2 + b * h_c.2 = (a + b) * h_c.2 := by ring
        _ = h_c.2 := by rw [hab, one_mul]

  have hSub_rev : H_τ ⊆ annTriSet τ := by
    rintro y ⟨hcy, h0y, h1y, h2y⟩
    let z : R3 := y - p₀
    have hnz : inner ℝ n z = 0 := by linarith [hMargin_c y]
    have hw0z : 0 ≤ inner ℝ w₀ z := by linarith [hMargin_0 y]
    have hw2z : 0 ≤ inner ℝ w₂ z := by linarith [hMargin_2 y]
    have hw1z : 0 ≤ N - inner ℝ w₀ z - inner ℝ w₂ z := by linarith [hMargin_1 y]
    let α : ℝ := inner ℝ w₂ z / N
    let β : ℝ := inner ℝ w₀ z / N
    let γ : ℝ := 1 - α - β
    have hα : 0 ≤ α := div_nonneg hw2z hN_nonneg
    have hβ : 0 ≤ β := div_nonneg hw0z hN_nonneg
    have hγ_eq : γ = (N - inner ℝ w₀ z - inner ℝ w₂ z) / N := by
      dsimp only [γ, α, β]
      field_simp [hN_ne]
      ring
    have hγ : 0 ≤ γ := hγ_eq ▸ div_nonneg hw1z hN_nonneg
    have hNz : N • z = inner ℝ w₂ z • u + inner ℝ w₀ z • v := by
      have h := hGibbs z
      rw [hnz, zero_smul, add_zero] at h
      exact h
    have hz_eq : z = α • u + β • v := by
      have h := congrArg ((N⁻¹ : ℝ) • ·) hNz
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hN_ne, one_smul] at h
      simpa only [α, β, inv_mul_eq_div] using h
    have hy_eq : y = γ • p₀ + α • p₁ + β • p₂ := by
      calc y = z + p₀ := (sub_add_cancel y p₀).symm
        _ = (α • (p₁ - p₀) + β • (p₂ - p₀)) + p₀ := by rw [hz_eq]
        _ = (1 - α - β) • p₀ + α • p₁ + β • p₂ := by
            simp only [smul_sub, sub_smul, one_smul]
            abel
    let w_b : Fin 3 → ℝ := fun i => if i = 0 then γ else if i = 1 then α else β
    let pt_b : Fin 3 → R3 := fun i => if i = 0 then p₀ else if i = 1 then p₁ else p₂
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w_b i := by
      intro i _
      fin_cases i
      · exact hγ
      · exact hα
      · exact hβ
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w_b i = 1 := by
      rw [Fin.sum_univ_three]
      simp [w_b, γ]
      ring
    have hpt_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), pt_b i ∈ annTriSet τ := by
      intro i _
      apply subset_convexHull ℝ ({p₀, p₁, p₂} : Set R3)
      fin_cases i <;> simp [pt_b]
    have hSumMem : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w_b i • pt_b i ∈ annTriSet τ :=
      (convex_convexHull ℝ ({p₀, p₁, p₂} : Set R3)).sum_mem hw_nonneg hw_sum hpt_mem
    rw [Fin.sum_univ_three] at hSumMem
    have hSumEq : w_b 0 • pt_b 0 + w_b 1 • pt_b 1 + w_b 2 • pt_b 2 = y := by
      simp [w_b, pt_b, ← hy_eq]
    rwa [hSumEq] at hSumMem

  exact ⟨hn_ne, hw₀_ne, hw₁_ne, hw₂_ne, Set.Subset.antisymm hSub_fwd hSub_rev, hDet⟩


theorem csus_k0_model_octants_and_pullback_slabs : (∀ (A : R3 →ᵃ[ℝ] R3) (q : R3 × ℝ) (y : R3),
      inner ℝ (pullbackPlane3 A q).1 y - (pullbackPlane3 A q).2 = inner ℝ q.1 (A y) - q.2) ∧
    (∀ (C : Set R3) (Φ_col : R3 → R3) (A : R3 →ᵃ[ℝ] R3)
       (c r₁ r₁' r₂' r₂ δ_col : ℝ) (cells_βin cells_βout : List PolyCell3),
      Set.EqOn Φ_col A C →
      (∀ q ∈ csus_k0_uPlanes c r₁ r₁' r₂' r₂ δ_col cells_βin cells_βout,
        (∀ y ∈ C, inner ℝ q.1 (A y) ≤ q.2) ∨ (∀ y ∈ C, q.2 ≤ inner ℝ q.1 (A y))) →
      (∃ b ∈ csus_k0_torusDistBranches,
        ∀ y ∈ C, plTorusDist (Φ_col y) = inner ℝ b.1 (A y) + b.2) ∧
      (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r C) ∧
      ((∀ y ∈ C, (Φ_col y) 0 ≤ 0) ∨
       (∀ y ∈ C, 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
       (∀ y ∈ C, 1 ≤ (Φ_col y) 0)) ∧
      ((∀ y ∈ C, (Φ_col y) 1 ≤ c) ∨ (∀ y ∈ C, c ≤ (Φ_col y) 1)) ∧
      (∀ r_cut ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col,
        (∀ y ∈ C, plTorusDist (Φ_col y) ≤ r_cut) ∨
        (∀ y ∈ C, r_cut ≤ plTorusDist (Φ_col y))) ∧
      ((∀ y ∈ C, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
       (∀ y ∈ C, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
      ((∀ y ∈ C, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
       (∀ y ∈ C, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
      (∀ H ∈ cells_βin, ∀ h ∈ H,
        (∀ y ∈ C, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
        (∀ y ∈ C, h.2 ≤ inner ℝ h.1 (Φ_col y))) ∧
      (∀ H ∈ cells_βout, ∀ h ∈ H,
        (∀ y ∈ C, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
        (∀ y ∈ C, h.2 ≤ inner ℝ h.1 (Φ_col y)))) :=
by
  constructor
  · intro A q y
    have hAy : A y = A.linear y + A 0 := by
      simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : R3) y
    dsimp only [pullbackPlane3]
    rw [LinearMap.adjoint_inner_left A.linear y q.1, hAy, inner_add_right]
    ring
  · intro C Φ_col A c r₁ r₁' r₂' r₂ δ_col cells_βin cells_βout hEq hSlabs
    have hInnerMk : ∀ (a₀ a₁ a₂ : ℝ) (u : R3),
        inner ℝ (BraidClosure.mkR3 a₀ a₁ a₂) u = a₀ * u 0 + a₁ * u 1 + a₂ * u 2 := by
      intro a₀ a₁ a₂ u
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
      ring
    have hDom : ∀ q ∈ csus_k0_modelDomPlanes,
        (∀ y ∈ C, inner ℝ q.1 (A y) ≤ q.2) ∨ (∀ y ∈ C, q.2 ≤ inner ℝ q.1 (A y)) :=
      fun q hq => hSlabs q
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ hq))))
    have hExtra : ∀ q ∈ ([(BraidClosure.mkR3 1 0 0, (1 : ℝ)),
        (BraidClosure.mkR3 0 1 0, c)] : List (R3 × ℝ)),
        (∀ y ∈ C, inner ℝ q.1 (A y) ≤ q.2) ∨ (∀ y ∈ C, q.2 ≤ inner ℝ q.1 (A y)) :=
      fun q hq => hSlabs q
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ hq))))
    have hIn : ∀ H ∈ cells_βin, ∀ h ∈ H,
        (∀ y ∈ C, inner ℝ h.1 (A y) ≤ h.2) ∨ (∀ y ∈ C, h.2 ≤ inner ℝ h.1 (A y)) :=
      fun H hH h hh => hSlabs h
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatten.mpr ⟨H, hH, hh⟩))))
    have hOut : ∀ H ∈ cells_βout, ∀ h ∈ H,
        (∀ y ∈ C, inner ℝ h.1 (A y) ≤ h.2) ∨ (∀ y ∈ C, h.2 ≤ inner ℝ h.1 (A y)) :=
      fun H hH h hh => hSlabs h
        (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatten.mpr ⟨H, hH, hh⟩)))
    have hRad : ∀ r_cut ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col,
        ∀ b ∈ csus_k0_torusDistBranches,
          (∀ y ∈ C, inner ℝ b.1 (A y) ≤ r_cut - b.2) ∨
          (∀ y ∈ C, r_cut - b.2 ≤ inner ℝ b.1 (A y)) :=
      fun r_cut hr b hb => hSlabs (b.1, r_cut - b.2)
        (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨r_cut, hr, List.mem_map.mpr ⟨b, hb, rfl⟩⟩))
    have hMaxAbsFourCones : ∀ (f g : R3 → ℝ),
        ((∀ y ∈ C, f y - g y ≤ 0) ∨ (∀ y ∈ C, 0 ≤ f y - g y)) →
        ((∀ y ∈ C, f y + g y ≤ 0) ∨ (∀ y ∈ C, 0 ≤ f y + g y)) →
        (∀ y ∈ C, max (|f y|) (|g y|) = f y) ∨
        (∀ y ∈ C, max (|f y|) (|g y|) = -(f y)) ∨
        (∀ y ∈ C, max (|f y|) (|g y|) = g y) ∨
        (∀ y ∈ C, max (|f y|) (|g y|) = -(g y)) := by
      intro f g hSub hAdd
      rcases hSub with hSubLe | hSubGe <;> rcases hAdd with hAddLe | hAddGe
      · right; left
        intro y hy
        have h1 := hSubLe y hy
        have h2 := hAddLe y hy
        have hf : |f y| = -(f y) := abs_of_nonpos (by linarith)
        have hg : |g y| ≤ -(f y) := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hf]
        exact max_eq_left hg
      · right; right; left
        intro y hy
        have h1 := hSubLe y hy
        have h2 := hAddGe y hy
        have hg : |g y| = g y := abs_of_nonneg (by linarith)
        have hf : |f y| ≤ g y := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hg]
        exact max_eq_right hf
      · right; right; right
        intro y hy
        have h1 := hSubGe y hy
        have h2 := hAddLe y hy
        have hg : |g y| = -(g y) := abs_of_nonpos (by linarith)
        have hf : |f y| ≤ -(g y) := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hg]
        exact max_eq_right hf
      · left
        intro y hy
        have h1 := hSubGe y hy
        have h2 := hAddGe y hy
        have hf : |f y| = f y := abs_of_nonneg (by linarith)
        have hg : |g y| ≤ f y := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hf]
        exact max_eq_left hg
    have hp7 : (∀ y ∈ C, (A y) 0 - (A y) 1 ≤ 0) ∨ (∀ y ∈ C, 0 ≤ (A y) 0 - (A y) 1) := by
      rcases hDom (BraidClosure.mkR3 1 (-1) 0, 0) (by simp [csus_k0_modelDomPlanes]) with h | h
      · left; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
      · right; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
    have hp8 : (∀ y ∈ C, (A y) 0 + (A y) 1 ≤ 0) ∨ (∀ y ∈ C, 0 ≤ (A y) 0 + (A y) 1) := by
      rcases hDom (BraidClosure.mkR3 1 1 0, 0) (by simp [csus_k0_modelDomPlanes]) with h | h
      · left; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
      · right; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
    have hp9 : (∀ y ∈ C, ((A y) 0 - 2) - (A y) 2 ≤ 0) ∨
        (∀ y ∈ C, 0 ≤ ((A y) 0 - 2) - (A y) 2) := by
      rcases hDom (BraidClosure.mkR3 1 0 (-1), 2) (by simp [csus_k0_modelDomPlanes]) with h | h
      · left; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
      · right; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
    have hp10 : (∀ y ∈ C, ((A y) 0 - 2) + (A y) 2 ≤ 0) ∨
        (∀ y ∈ C, 0 ≤ ((A y) 0 - 2) + (A y) 2) := by
      rcases hDom (BraidClosure.mkR3 1 0 1, 2) (by simp [csus_k0_modelDomPlanes]) with h | h
      · left; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
      · right; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
    have hp11 : (∀ y ∈ C, (-((A y) 0) - 2) + (A y) 2 ≤ 0) ∨
        (∀ y ∈ C, 0 ≤ (-((A y) 0) - 2) + (A y) 2) := by
      rcases hDom (BraidClosure.mkR3 1 0 (-1), -2) (by simp [csus_k0_modelDomPlanes]) with h | h
      · right; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
      · left; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
    have hp12 : (∀ y ∈ C, (-((A y) 0) - 2) - (A y) 2 ≤ 0) ∨
        (∀ y ∈ C, 0 ≤ (-((A y) 0) - 2) - (A y) 2) := by
      rcases hDom (BraidClosure.mkR3 1 0 1, -2) (by simp [csus_k0_modelDomPlanes]) with h | h
      · right; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
      · left; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
    have hp13 : (∀ y ∈ C, ((A y) 1 - 2) - (A y) 2 ≤ 0) ∨
        (∀ y ∈ C, 0 ≤ ((A y) 1 - 2) - (A y) 2) := by
      rcases hDom (BraidClosure.mkR3 0 1 (-1), 2) (by simp [csus_k0_modelDomPlanes]) with h | h
      · left; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
      · right; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
    have hp14 : (∀ y ∈ C, ((A y) 1 - 2) + (A y) 2 ≤ 0) ∨
        (∀ y ∈ C, 0 ≤ ((A y) 1 - 2) + (A y) 2) := by
      rcases hDom (BraidClosure.mkR3 0 1 1, 2) (by simp [csus_k0_modelDomPlanes]) with h | h
      · left; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
      · right; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
    have hp15 : (∀ y ∈ C, (-((A y) 1) - 2) + (A y) 2 ≤ 0) ∨
        (∀ y ∈ C, 0 ≤ (-((A y) 1) - 2) + (A y) 2) := by
      rcases hDom (BraidClosure.mkR3 0 1 (-1), -2) (by simp [csus_k0_modelDomPlanes]) with h | h
      · right; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
      · left; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
    have hp16 : (∀ y ∈ C, (-((A y) 1) - 2) - (A y) 2 ≤ 0) ∨
        (∀ y ∈ C, 0 ≤ (-((A y) 1) - 2) - (A y) 2) := by
      rcases hDom (BraidClosure.mkR3 0 1 1, -2) (by simp [csus_k0_modelDomPlanes]) with h | h
      · right; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
      · left; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
    have hBranch : ∃ b ∈ csus_k0_torusDistBranches,
        ∀ y ∈ C, plTorusDist (Φ_col y) = inner ℝ b.1 (A y) + b.2 := by
      rcases hMaxAbsFourCones (fun y => (A y) 0) (fun y => (A y) 1) hp7 hp8 with hM | hM | hM | hM
      · rcases hMaxAbsFourCones (fun y => (A y) 0 - 2) (fun y => (A y) 2) hp9 hp10 with
          h2 | h2 | h2 | h2
        · refine ⟨(BraidClosure.mkR3 1 0 0, -2), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
        · refine ⟨(BraidClosure.mkR3 (-1) 0 0, 2), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
        · refine ⟨(BraidClosure.mkR3 0 0 1, 0), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
        · refine ⟨(BraidClosure.mkR3 0 0 (-1), 0), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
      · rcases hMaxAbsFourCones (fun y => -((A y) 0) - 2) (fun y => (A y) 2) hp12 hp11 with
          h2 | h2 | h2 | h2
        · refine ⟨(BraidClosure.mkR3 (-1) 0 0, -2), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
        · refine ⟨(BraidClosure.mkR3 1 0 0, 2), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
        · refine ⟨(BraidClosure.mkR3 0 0 1, 0), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
        · refine ⟨(BraidClosure.mkR3 0 0 (-1), 0), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
      · rcases hMaxAbsFourCones (fun y => (A y) 1 - 2) (fun y => (A y) 2) hp13 hp14 with
          h2 | h2 | h2 | h2
        · refine ⟨(BraidClosure.mkR3 0 1 0, -2), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
        · refine ⟨(BraidClosure.mkR3 0 (-1) 0, 2), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
        · refine ⟨(BraidClosure.mkR3 0 0 1, 0), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
        · refine ⟨(BraidClosure.mkR3 0 0 (-1), 0), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
      · rcases hMaxAbsFourCones (fun y => -((A y) 1) - 2) (fun y => (A y) 2) hp16 hp15 with
          h2 | h2 | h2 | h2
        · refine ⟨(BraidClosure.mkR3 0 (-1) 0, -2), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
        · refine ⟨(BraidClosure.mkR3 0 1 0, 2), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
        · refine ⟨(BraidClosure.mkR3 0 0 1, 0), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
        · refine ⟨(BraidClosure.mkR3 0 0 (-1), 0), by simp [csus_k0_torusDistBranches], fun y hy => ?_⟩
          rw [hEq hy, plTorusDist, hM y hy, h2 y hy, hInnerMk]; ring
    obtain ⟨b, hb_mem, hb_eq⟩ := hBranch
    refine ⟨⟨b, hb_mem, hb_eq⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · let g_r : R3 →ᵃ[ℝ] ℝ :=
        ((innerSL ℝ b.1).toLinearMap.toAffineMap.comp A) + AffineMap.const ℝ R3 b.2
      refine ⟨g_r, fun y hy => ?_⟩
      dsimp only [g_r]
      rw [hb_eq y hy, AffineMap.coe_add, Pi.add_apply, AffineMap.comp_apply,
        LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        AffineMap.const_apply]
    · have h0 : (∀ y ∈ C, (A y) 0 ≤ 0) ∨ (∀ y ∈ C, 0 ≤ (A y) 0) := by
        rcases hDom (BraidClosure.mkR3 1 0 0, 0) (by simp [csus_k0_modelDomPlanes]) with h | h
        · left; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
        · right; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
      have h1 : (∀ y ∈ C, (A y) 0 ≤ 1) ∨ (∀ y ∈ C, 1 ≤ (A y) 0) := by
        rcases hExtra (BraidClosure.mkR3 1 0 0, 1) (by simp) with h | h
        · left; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
        · right; intro y hy; have h' := h y hy; rw [hInnerMk] at h'; linarith
      rcases h0 with h0_le | h0_ge
      · left
        intro y hy
        rw [hEq hy]
        exact h0_le y hy
      · rcases h1 with h1_le | h1_ge
        · right; left
          intro y hy
          rw [hEq hy]
          exact ⟨h0_ge y hy, h1_le y hy⟩
        · right; right
          intro y hy
          rw [hEq hy]
          exact h1_ge y hy
    · rcases hExtra (BraidClosure.mkR3 0 1 0, c) (by simp) with h | h
      · left
        intro y hy
        rw [hEq hy]
        have h' := h y hy; rw [hInnerMk] at h'; linarith
      · right
        intro y hy
        rw [hEq hy]
        have h' := h y hy; rw [hInnerMk] at h'; linarith
    · intro r_cut hr
      rcases hRad r_cut hr b hb_mem with h | h
      · left
        intro y hy
        linarith [hb_eq y hy, h y hy]
      · right
        intro y hy
        linarith [hb_eq y hy, h y hy]
    · rcases hp9 with h | h
      · left; intro y hy; rw [hEq hy]; linarith [h y hy]
      · right; intro y hy; rw [hEq hy]; linarith [h y hy]
    · rcases hp10 with h | h
      · left; intro y hy; rw [hEq hy]; linarith [h y hy]
      · right; intro y hy; rw [hEq hy]; linarith [h y hy]
    · intro H hH h hh
      rcases hIn H hH h hh with hle | hge
      · left; intro y hy; rw [hEq hy]; exact hle y hy
      · right; intro y hy; rw [hEq hy]; exact hge y hy
    · intro H hH h hh
      rcases hOut H hH h hh with hle | hge
      · left; intro y hy; rw [hEq hy]; exact hle y hy
      · right; intro y hy; rw [hEq hy]; exact hge y hy


theorem csus_k0_chambers_nonempty_and_carrier_eq : ∀ (V_out O_sub : Set R3) (Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ)
      (cells_W cells_Φ cells_βin cells_βout : List PolyCell3)
      (A_of : PolyCell3 → (R3 →ᵃ[ℝ] R3)) (K_fcore : List AnnTri3),
      (let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
       let planes := csus_k0_buildPlanes R_box c r₁ r₁' r₂' r₂ δ_col
         cells_W cells_Φ cells_βin cells_βout A_of K_fcore
       let chambers := csus_k0_chambers planes R_box W_core
       let K₀ := arrBuildCombMan3 planes R_box chambers
       0 < R_box →
       W_core ⊆ openCube3 R_box →
       closure (interior W_core) = W_core →
       W_core.Nonempty →
       IsPolyCellPartition (V_out \ O_sub) cells_W →
       IsPolyCellPartition (V_out \ O_sub) cells_Φ →
       (∀ H ∈ cells_Φ, Set.EqOn Φ_col (A_of H) (polyCellSet H)) →
       (HasCubeGridPlanes planes R_box 1 → ArrPosetDiamondAndCarrierSpec planes R_box 1) →
       (∀ (A : R3 →ᵃ[ℝ] R3) (q : R3 × ℝ) (y : R3),
         inner ℝ (pullbackPlane3 A q).1 y - (pullbackPlane3 A q).2 = inner ℝ q.1 (A y) - q.2) →
       (∀ (C : Set R3) (A : R3 →ᵃ[ℝ] R3),
         Set.EqOn Φ_col A C →
         (∀ q ∈ csus_k0_uPlanes c r₁ r₁' r₂' r₂ δ_col cells_βin cells_βout,
           (∀ y ∈ C, inner ℝ q.1 (A y) ≤ q.2) ∨ (∀ y ∈ C, q.2 ≤ inner ℝ q.1 (A y))) →
         (∃ b ∈ csus_k0_torusDistBranches,
           ∀ y ∈ C, plTorusDist (Φ_col y) = inner ℝ b.1 (A y) + b.2) ∧
         (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r C) ∧
         ((∀ y ∈ C, (Φ_col y) 0 ≤ 0) ∨
          (∀ y ∈ C, 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
          (∀ y ∈ C, 1 ≤ (Φ_col y) 0)) ∧
         ((∀ y ∈ C, (Φ_col y) 1 ≤ c) ∨ (∀ y ∈ C, c ≤ (Φ_col y) 1)) ∧
         (∀ r_cut ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col,
           (∀ y ∈ C, plTorusDist (Φ_col y) ≤ r_cut) ∨
           (∀ y ∈ C, r_cut ≤ plTorusDist (Φ_col y))) ∧
         ((∀ y ∈ C, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
          (∀ y ∈ C, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
         ((∀ y ∈ C, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
          (∀ y ∈ C, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
         (∀ H ∈ cells_βin, ∀ h ∈ H,
           (∀ y ∈ C, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
           (∀ y ∈ C, h.2 ≤ inner ℝ h.1 (Φ_col y))) ∧
         (∀ H ∈ cells_βout, ∀ h ∈ H,
           (∀ y ∈ C, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
           (∀ y ∈ C, h.2 ≤ inner ℝ h.1 (Φ_col y)))) →
       HasCubeGridPlanes planes R_box 1 ∧
       chambers.Nonempty ∧
       (∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 ∧
         Convex ℝ (arrClosedFace planes R_box τ) ∧
         arrClosedFace planes R_box τ ⊆ W_core) ∧
       (∀ τ ∈ arrRealizable planes R_box, arrRank planes τ = 3 →
         (arrRelInt planes R_box τ ∩ W_core).Nonempty → τ ∈ chambers) ∧
       (∀ t₀ ∈ K₀.tets, ∃ τ ∈ chambers,
         ∀ v ∈ tetFinset t₀, K₀.pos v ∈ arrClosedFace planes R_box τ) ∧
       (∀ τ ∈ chambers,
         (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (arrClosedFace planes R_box τ)) ∧
         (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (arrClosedFace planes R_box τ)) ∧
         ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 0 ≤ 0) ∨
          (∀ y ∈ arrClosedFace planes R_box τ, 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
          (∀ y ∈ arrClosedFace planes R_box τ, 1 ≤ (Φ_col y) 0)) ∧
         ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 1 ≤ c) ∨
          (∀ y ∈ arrClosedFace planes R_box τ, c ≤ (Φ_col y) 1)) ∧
         (∀ r_cut ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col,
           (∀ y ∈ arrClosedFace planes R_box τ, plTorusDist (Φ_col y) ≤ r_cut) ∨
           (∀ y ∈ arrClosedFace planes R_box τ, r_cut ≤ plTorusDist (Φ_col y))) ∧
         ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
          (∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
         ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
          (∀ y ∈ arrClosedFace planes R_box τ, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
         (∀ H ∈ cells_βin, ∀ h ∈ H,
           (∀ y ∈ arrClosedFace planes R_box τ, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
           (∀ y ∈ arrClosedFace planes R_box τ, h.2 ≤ inner ℝ h.1 (Φ_col y))) ∧
         (∀ H ∈ cells_βout, ∀ h ∈ H,
           (∀ y ∈ arrClosedFace planes R_box τ, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
           (∀ y ∈ arrClosedFace planes R_box τ, h.2 ≤ inner ℝ h.1 (Φ_col y)))) ∧
       K₀.tets ≠ [] ∧
       (K₀.tets.map tetFinset).Nodup ∧
       (∀ t ∈ K₀.tets, 0 < det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
         (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1)) ∧
       Set.InjOn K₀.geomMap K₀.carrier ∧
       K₀.geomMap '' K₀.carrier = W_core) :=
by
  classical
  intro V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
    cells_W cells_Φ cells_βin cells_βout A_of K_fcore
    W_core planes chambers K₀
    hR_pos hW_sub_box hReg_W hW_ne hPart_W hPart_Φ hA_of hArr hPullback hModel
  let uP : List (R3 × ℝ) := csus_k0_uPlanes c r₁ r₁' r₂' r₂ δ_col cells_βin cells_βout
  let pbP : List (R3 × ℝ) := cells_Φ.flatMap (fun H => uP.map (pullbackPlane3 (A_of H)))
  let raw : List (R3 × ℝ) :=
    cells_W.flatten ++ cells_Φ.flatten ++ pbP ++ csus_k0_triPlanes K_fcore
  have hAxis_ne : ∀ j : Fin 3, arrAxisVec j ≠ 0 := by
    intro j h0
    have hj : (arrAxisVec j) j = 1 := by
      fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3]
    rw [h0] at hj
    simp at hj
  have hGrid : HasCubeGridPlanes planes R_box 1 := by
    refine ⟨hR_pos, le_rfl, ?_,
      fun p hp => show p ∈ arrGridPlanes R_box 1 ++ _ from List.mem_append_left _ hp⟩
    intro p hp
    change p ∈ arrGridPlanes R_box 1 ++
      raw.filter (fun q => @decide (q.1 ≠ 0) (Classical.propDecidable _)) at hp
    rcases List.mem_append.mp hp with hgrid | hfilt
    · unfold arrGridPlanes at hgrid
      rcases List.mem_flatMap.mp hgrid with ⟨j, _, hk⟩
      rcases List.mem_map.mp hk with ⟨k, _, rfl⟩
      exact hAxis_ne j
    · exact ((@decide_eq_true_eq (p.1 ≠ 0) (Classical.propDecidable _)).mp
        (List.mem_filter.mp hfilt).2)
  have hRawMem : ∀ p ∈ raw, p.1 ≠ 0 → p ∈ planes := by
    intro p hp hp_ne
    exact show p ∈ arrGridPlanes R_box 1 ++ _ from
      List.mem_append_right _
        (List.mem_filter.mpr
          ⟨hp, (@decide_eq_true_eq (p.1 ≠ 0) (Classical.propDecidable _)).mpr hp_ne⟩)
  rcases hArr hGrid with ⟨hC1, hC2, _hC3, hC4, hC5, hC6, hC7, _hC8, _hC9, hC10, _hC11, hC12,
    _hC13, _hC14, _hC15, _hC16, _hC17, _hC18, _hC19, _hC20, hC21⟩
  have hFaceDichot : ∀ (τ : ArrSign planes.length) (p : R3 × ℝ),
      (p.1 ≠ 0 → p ∈ planes) →
      (∀ y ∈ arrClosedFace planes R_box τ, inner ℝ p.1 y ≤ p.2) ∨
      (∀ y ∈ arrClosedFace planes R_box τ, p.2 ≤ inner ℝ p.1 y) := by
    intro τ p hp
    by_cases hp0 : p.1 = 0
    · rcases le_total (0 : ℝ) p.2 with hle | hge
      · left
        intro y _hy
        rw [hp0, inner_zero_left]
        exact hle
      · right
        intro y _hy
        rw [hp0, inner_zero_left]
        exact hge
    · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp (hp hp0)
      let i : Fin planes.length := ⟨k, hk⟩
      have hi_eq : planes[i.val]'i.isLt = p := hpk
      by_cases h0 : τ i = 0
      · left
        intro y hy
        have hne2 : τ i ≠ 2 := by rw [h0]; decide
        have hle := (hy.2 i).1 hne2
        rw [hi_eq] at hle
        exact hle
      · right
        intro y hy
        have hge := (hy.2 i).2 h0
        rw [hi_eq] at hge
        exact hge
  have hRank3PropLe : ∀ (τ : ArrSign planes.length),
      τ ∈ arrRealizable planes R_box →
      arrRank planes τ = 3 →
      ∀ x₀ ∈ arrRelInt planes R_box τ,
      ∀ p : R3 × ℝ, (p.1 ≠ 0 → p ∈ planes) →
      inner ℝ p.1 x₀ ≤ p.2 →
      ∀ y ∈ arrClosedFace planes R_box τ, inner ℝ p.1 y ≤ p.2 := by
    intro τ hτ_real hτ_rk x₀ hx₀_rel p hp hx₀_le y hy
    by_cases hp0 : p.1 = 0
    · rw [hp0, inner_zero_left] at hx₀_le ⊢
      exact hx₀_le
    · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp (hp hp0)
      let i : Fin planes.length := ⟨k, hk⟩
      have hi_eq : planes[i.val]'i.isLt = p := hpk
      have hNoOne : τ i ≠ 1 := (hC12 τ hτ_real hτ_rk).1 i
      have hSign : arrPtSign planes x₀ i = τ i := congrFun hx₀_rel.2 i
      unfold arrPtSign at hSign
      dsimp only at hSign
      rw [hi_eq] at hSign
      rcases lt_or_eq_of_le hx₀_le with hlt | heq
      · rw [if_pos hlt] at hSign
        have hne2 : τ i ≠ 2 := by rw [← hSign]; decide
        have hle := (hy.2 i).1 hne2
        rw [hi_eq] at hle
        exact hle
      · exfalso
        have hnlt : ¬ (inner ℝ p.1 x₀ < p.2) := by linarith
        rw [if_neg hnlt, if_pos heq] at hSign
        exact hNoOne hSign.symm
  have hRank3PropGe : ∀ (τ : ArrSign planes.length),
      τ ∈ arrRealizable planes R_box →
      arrRank planes τ = 3 →
      ∀ x₀ ∈ arrRelInt planes R_box τ,
      ∀ p : R3 × ℝ, (p.1 ≠ 0 → p ∈ planes) →
      p.2 ≤ inner ℝ p.1 x₀ →
      ∀ y ∈ arrClosedFace planes R_box τ, p.2 ≤ inner ℝ p.1 y := by
    intro τ hτ_real hτ_rk x₀ hx₀_rel p hp hx₀_ge y hy
    by_cases hp0 : p.1 = 0
    · rw [hp0, inner_zero_left] at hx₀_ge ⊢
      exact hx₀_ge
    · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp (hp hp0)
      let i : Fin planes.length := ⟨k, hk⟩
      have hi_eq : planes[i.val]'i.isLt = p := hpk
      have hNoOne : τ i ≠ 1 := (hC12 τ hτ_real hτ_rk).1 i
      have hSign : arrPtSign planes x₀ i = τ i := congrFun hx₀_rel.2 i
      unfold arrPtSign at hSign
      dsimp only at hSign
      rw [hi_eq] at hSign
      rcases lt_or_eq_of_le hx₀_ge with hlt | heq
      · have hnlt : ¬ (inner ℝ p.1 x₀ < p.2) := by linarith
        have hne : inner ℝ p.1 x₀ ≠ p.2 := by linarith
        rw [if_neg hnlt, if_neg hne] at hSign
        have hne0 : τ i ≠ 0 := by rw [← hSign]; decide
        have hge := (hy.2 i).2 hne0
        rw [hi_eq] at hge
        exact hge
      · exfalso
        have hnlt : ¬ (inner ℝ p.1 x₀ < p.2) := by linarith
        rw [if_neg hnlt, if_pos heq.symm] at hSign
        exact hNoOne hSign.symm
  have hCh_mem : ∀ τ : ArrSign planes.length,
      τ ∈ chambers ↔
        τ ∈ arrRealizable planes R_box ∧
        arrRank planes τ = 3 ∧
        (arrRelInt planes R_box τ ∩ W_core).Nonempty :=
    fun τ => @Finset.mem_filter _ _ (Classical.decPred _) (arrRealizable planes R_box) τ
  have hCh_iff : ∀ τ ∈ arrRealizable planes R_box, arrRank planes τ = 3 →
      (arrRelInt planes R_box τ ∩ W_core).Nonempty → τ ∈ chambers :=
    fun τ hτ hrk hne => (hCh_mem τ).mpr ⟨hτ, hrk, hne⟩
  have hCh_both : ∀ τ ∈ chambers,
      (τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 ∧
        Convex ℝ (arrClosedFace planes R_box τ) ∧
        arrClosedFace planes R_box τ ⊆ W_core) ∧
      ((∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (arrClosedFace planes R_box τ)) ∧
       (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (arrClosedFace planes R_box τ)) ∧
       ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 0 ≤ 0) ∨
        (∀ y ∈ arrClosedFace planes R_box τ, 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
        (∀ y ∈ arrClosedFace planes R_box τ, 1 ≤ (Φ_col y) 0)) ∧
       ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 1 ≤ c) ∨
        (∀ y ∈ arrClosedFace planes R_box τ, c ≤ (Φ_col y) 1)) ∧
       (∀ r_cut ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col,
         (∀ y ∈ arrClosedFace planes R_box τ, plTorusDist (Φ_col y) ≤ r_cut) ∨
         (∀ y ∈ arrClosedFace planes R_box τ, r_cut ≤ plTorusDist (Φ_col y))) ∧
       ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
        (∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
       ((∀ y ∈ arrClosedFace planes R_box τ, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
        (∀ y ∈ arrClosedFace planes R_box τ, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
       (∀ H ∈ cells_βin, ∀ h ∈ H,
         (∀ y ∈ arrClosedFace planes R_box τ, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
         (∀ y ∈ arrClosedFace planes R_box τ, h.2 ≤ inner ℝ h.1 (Φ_col y))) ∧
       (∀ H ∈ cells_βout, ∀ h ∈ H,
         (∀ y ∈ arrClosedFace planes R_box τ, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
         (∀ y ∈ arrClosedFace planes R_box τ, h.2 ≤ inner ℝ h.1 (Φ_col y)))) := by
    intro τ hτ
    obtain ⟨hτ_real, hτ_rk, ⟨x₀, hx₀_rel, hx₀_Wcore⟩⟩ := (hCh_mem τ).mp hτ
    have hτ_conv : Convex ℝ (arrClosedFace planes R_box τ) := (hC7 τ hτ_real).2.2.1
    have hx₀_closed : x₀ ∈ arrClosedFace planes R_box τ :=
      (hC5 τ hτ_real x₀ hx₀_rel.1).mpr (by rw [hx₀_rel.2]; exact hC1 τ)
    rcases hx₀_Wcore with ⟨hx₀_W, hx₀_r1, hx₀_r2⟩
    have hx₀_W' : x₀ ∈ {x : R3 | ∃ H ∈ cells_W, x ∈ polyCellSet H} := hPart_W.2.2 ▸ hx₀_W
    rcases hx₀_W' with ⟨H_W, hHW_mem, hx₀_HW⟩
    have hSub_W : arrClosedFace planes R_box τ ⊆ V_out \ O_sub := by
      intro y hy
      rw [hPart_W.2.2]
      refine ⟨H_W, hHW_mem, fun p hp => ?_⟩
      have hp_raw : p ∈ raw :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatten.mpr ⟨H_W, hHW_mem, hp⟩)))
      exact hRank3PropLe τ hτ_real hτ_rk x₀ hx₀_rel p (hRawMem p hp_raw) (hx₀_HW p hp) y hy
    have hx₀_Φ' : x₀ ∈ {x : R3 | ∃ H ∈ cells_Φ, x ∈ polyCellSet H} := hPart_Φ.2.2 ▸ hx₀_W
    rcases hx₀_Φ' with ⟨H_Φ, hHΦ_mem, hx₀_HΦ⟩
    have hSub_HΦ : arrClosedFace planes R_box τ ⊆ polyCellSet H_Φ := by
      intro y hy p hp
      have hp_raw : p ∈ raw :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatten.mpr ⟨H_Φ, hHΦ_mem, hp⟩)))
      exact hRank3PropLe τ hτ_real hτ_rk x₀ hx₀_rel p (hRawMem p hp_raw) (hx₀_HΦ p hp) y hy
    let A : R3 →ᵃ[ℝ] R3 := A_of H_Φ
    have hEq_Φ : Set.EqOn Φ_col A (arrClosedFace planes R_box τ) :=
      (hA_of H_Φ hHΦ_mem).mono hSub_HΦ
    have hUSlabs : ∀ q ∈ uP,
        (∀ y ∈ arrClosedFace planes R_box τ, inner ℝ q.1 (A y) ≤ q.2) ∨
        (∀ y ∈ arrClosedFace planes R_box τ, q.2 ≤ inner ℝ q.1 (A y)) := by
      intro q hq
      let p_q : R3 × ℝ := pullbackPlane3 A q
      have hpq_pb : p_q ∈ pbP :=
        List.mem_flatMap.mpr ⟨H_Φ, hHΦ_mem, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
      have hpq_raw : p_q ∈ raw := List.mem_append_left _ (List.mem_append_right _ hpq_pb)
      rcases hFaceDichot τ p_q (hRawMem p_q hpq_raw) with hle | hge
      · left
        intro y hy
        linarith [hle y hy, hPullback A q y]
      · right
        intro y hy
        linarith [hge y hy, hPullback A q y]
    have hMod := hModel (arrClosedFace planes R_box τ) A hEq_Φ hUSlabs
    obtain ⟨⟨b, hb_mem, hb_eq⟩, hMod_rest⟩ := hMod
    have hr₁_rad : r₁ ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
      simp [csus_arr2_radLevels]
    have hr₂_rad : r₂ ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
      simp [csus_arr2_radLevels]
    let q₁ : R3 × ℝ := (b.1, r₁ - b.2)
    let q₂ : R3 × ℝ := (b.1, r₂ - b.2)
    have hq₁_uP : q₁ ∈ uP :=
      show q₁ ∈ _ ++ _ from List.mem_append_right _
        (List.mem_flatMap.mpr ⟨r₁, hr₁_rad, List.mem_map.mpr ⟨b, hb_mem, rfl⟩⟩)
    have hq₂_uP : q₂ ∈ uP :=
      show q₂ ∈ _ ++ _ from List.mem_append_right _
        (List.mem_flatMap.mpr ⟨r₂, hr₂_rad, List.mem_map.mpr ⟨b, hb_mem, rfl⟩⟩)
    let p₁ : R3 × ℝ := pullbackPlane3 A q₁
    let p₂ : R3 × ℝ := pullbackPlane3 A q₂
    have hp₁_raw : p₁ ∈ raw :=
      List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨H_Φ, hHΦ_mem, List.mem_map.mpr ⟨q₁, hq₁_uP, rfl⟩⟩))
    have hp₂_raw : p₂ ∈ raw :=
      List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨H_Φ, hHΦ_mem, List.mem_map.mpr ⟨q₂, hq₂_uP, rfl⟩⟩))
    have hb_x₀ : plTorusDist (Φ_col x₀) = inner ℝ b.1 (A x₀) + b.2 := hb_eq x₀ hx₀_closed
    have hpb₁_x₀ := hPullback A q₁ x₀
    dsimp only [p₁, q₁] at hpb₁_x₀
    have hp₁_x₀_ge : p₁.2 ≤ inner ℝ p₁.1 x₀ := by linarith
    have hp₁_ge : ∀ y ∈ arrClosedFace planes R_box τ, p₁.2 ≤ inner ℝ p₁.1 y :=
      hRank3PropGe τ hτ_real hτ_rk x₀ hx₀_rel p₁ (hRawMem p₁ hp₁_raw) hp₁_x₀_ge
    have hpb₂_x₀ := hPullback A q₂ x₀
    dsimp only [p₂, q₂] at hpb₂_x₀
    have hp₂_x₀_le : inner ℝ p₂.1 x₀ ≤ p₂.2 := by linarith
    have hp₂_le : ∀ y ∈ arrClosedFace planes R_box τ, inner ℝ p₂.1 y ≤ p₂.2 :=
      hRank3PropLe τ hτ_real hτ_rk x₀ hx₀_rel p₂ (hRawMem p₂ hp₂_raw) hp₂_x₀_le
    have hSub_Wcore : arrClosedFace planes R_box τ ⊆ W_core := by
      intro y hy
      have hb_y : plTorusDist (Φ_col y) = inner ℝ b.1 (A y) + b.2 := hb_eq y hy
      have hpb₁_y := hPullback A q₁ y
      dsimp only [p₁, q₁] at hpb₁_y
      have hpb₂_y := hPullback A q₂ y
      dsimp only [p₂, q₂] at hpb₂_y
      have hge_y := hp₁_ge y hy
      have hle_y := hp₂_le y hy
      exact ⟨hSub_W hy, by linarith, by linarith⟩
    exact ⟨⟨hτ_real, hτ_rk, hτ_conv, hSub_Wcore⟩, ⟨⟨A, hEq_Φ⟩, hMod_rest⟩⟩
  have hCh_props : ∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 ∧
      Convex ℝ (arrClosedFace planes R_box τ) ∧
      arrClosedFace planes R_box τ ⊆ W_core :=
    fun τ hτ => (hCh_both τ hτ).1
  have hCh_slabs := fun τ (hτ : τ ∈ chambers) => (hCh_both τ hτ).2
  have hContInner : ∀ v : R3, Continuous (fun x : R3 => inner ℝ v x) := by
    intro v
    have hEq : (fun x : R3 => inner ℝ v x) = ⇑(innerSL ℝ v) :=
      funext (fun x => (innerSL_apply_apply ℝ v x).symm)
    rw [hEq]
    exact (innerSL ℝ v).continuous
  have hOpenAvoid : ∀ qs : List (R3 × ℝ), IsOpen {x : R3 | ∀ q ∈ qs, inner ℝ q.1 x ≠ q.2} := by
    intro qs
    induction qs with
    | nil =>
      have hEq : {x : R3 | ∀ q ∈ ([] : List (R3 × ℝ)), inner ℝ q.1 x ≠ q.2} = Set.univ := by
        ext x; simp
      rw [hEq]
      exact isOpen_univ
    | cons q qs' ih =>
      have hEq : {x : R3 | ∀ r ∈ q :: qs', inner ℝ r.1 x ≠ r.2} =
          {x : R3 | inner ℝ q.1 x ≠ q.2} ∩ {x : R3 | ∀ r ∈ qs', inner ℝ r.1 x ≠ r.2} := by
        ext x; simp [List.mem_cons]
      rw [hEq]
      exact (isOpen_ne_fun (hContInner q.1) continuous_const).inter ih
  have hOffPlanesInBall : ∀ (ps : List (R3 × ℝ)), (∀ p ∈ ps, p.1 ≠ 0) →
      ∀ (z : R3) (ε : ℝ), 0 < ε → ∃ x ∈ Metric.ball z ε, ∀ p ∈ ps, inner ℝ p.1 x ≠ p.2 := by
    intro ps hps z ε hε
    induction ps with
    | nil =>
      exact ⟨z, Metric.mem_ball_self hε, fun _ hp => absurd hp List.not_mem_nil⟩
    | cons p ps' ih =>
      obtain ⟨x₁, hx₁_ball, hx₁_ps'⟩ :=
        ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
      by_cases hne : inner ℝ p.1 x₁ ≠ p.2
      · exact ⟨x₁, hx₁_ball, List.forall_mem_cons.mpr ⟨hne, hx₁_ps'⟩⟩
      · have heq : inner ℝ p.1 x₁ = p.2 := not_ne_iff.mp hne
        let O : Set R3 := Metric.ball z ε ∩ {x : R3 | ∀ q ∈ ps', inner ℝ q.1 x ≠ q.2}
        have hOpenO : IsOpen O := Metric.isOpen_ball.inter (hOpenAvoid ps')
        have hx₁_O : x₁ ∈ O := ⟨hx₁_ball, hx₁_ps'⟩
        obtain ⟨δ, hδ, hBallδ⟩ := Metric.isOpen_iff.mp hOpenO x₁ hx₁_O
        have hp_ne : p.1 ≠ 0 := hps p List.mem_cons_self
        have hnorm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
        have hself_pos : 0 < inner ℝ p.1 p.1 := real_inner_self_pos.mpr hp_ne
        let t : ℝ := δ / (2 * ‖p.1‖)
        have ht_pos : 0 < t := div_pos hδ (by linarith)
        let x₂ : R3 := x₁ + t • p.1
        have hx₂_δ : x₂ ∈ Metric.ball x₁ δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : x₂ - x₁ = t • p.1 := add_sub_cancel_left x₁ (t • p.1)
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
          have hcalc : t * ‖p.1‖ = δ / 2 := by
            dsimp [t]
            field_simp [ne_of_gt hnorm_pos]
          linarith
        have hx₂_O : x₂ ∈ O := hBallδ hx₂_δ
        have hx₂_p : inner ℝ p.1 x₂ ≠ p.2 := by
          dsimp [x₂]
          rw [inner_add_right, inner_smul_right, heq]
          have hmul : 0 < t * inner ℝ p.1 p.1 := mul_pos ht_pos hself_pos
          linarith
        exact ⟨x₂, hx₂_O.1, List.forall_mem_cons.mpr ⟨hx₂_p, hx₂_O.2⟩⟩
  have hPtInChamber : ∀ x : R3, x ∈ W_core →
      (∀ p ∈ planes, inner ℝ p.1 x ≠ p.2) →
      ∃ τ ∈ chambers, x ∈ arrClosedFace planes R_box τ := by
    intro x hx_core hAvoid
    have hx_closed : x ∈ closedCube3 R_box := fun j => le_of_lt (hW_sub_box hx_core j)
    let τ := arrPtSign planes x
    obtain ⟨hτ_real, hx_rel⟩ := hC4 x hx_closed
    have hx_face : x ∈ arrClosedFace planes R_box τ :=
      (hC5 τ hτ_real x hx_closed).mpr (hC1 τ)
    have hNoOne : ∀ i : Fin planes.length, τ i ≠ 1 := by
      intro i
      have hp_mem : planes[i.val]'i.isLt ∈ planes := List.getElem_mem i.isLt
      have hne : inner ℝ (planes[i.val]'i.isLt).1 x ≠ (planes[i.val]'i.isLt).2 :=
        hAvoid _ hp_mem
      change arrPtSign planes x i ≠ 1
      unfold arrPtSign
      dsimp only
      by_cases hlt : inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2
      · rw [if_pos hlt]; decide
      · rw [if_neg hlt, if_neg hne]; decide
    have hTop : arrDirSubmod planes τ = ⊤ := by
      rw [eq_top_iff]
      intro v _hv
      show ∀ i : Fin planes.length, τ i = 1 → inner ℝ (planes[i.val]'i.isLt).1 v = 0
      intro i hi
      exact absurd hi (hNoOne i)
    have hτ_rk : arrRank planes τ = 3 := by
      unfold arrRank
      rw [hTop, finrank_top, finrank_euclideanSpace_fin]
    have hτ_ch : τ ∈ chambers :=
      (hCh_mem τ).mpr ⟨hτ_real, hτ_rk, ⟨x, hx_rel, hx_core⟩⟩
    exact ⟨τ, hτ_ch, hx_face⟩
  have hInt_ne : (interior W_core).Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hW_empty : W_core = ∅ := by
      rw [← hReg_W, hEmpty, closure_empty]
    exact hW_ne.ne_empty hW_empty
  obtain ⟨z₀, hz₀⟩ := hInt_ne
  obtain ⟨ε₀, hε₀, hBall₀⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  obtain ⟨x_star, hx_star_ball, hx_star_avoid⟩ :=
    hOffPlanesInBall planes hGrid.2.2.1 z₀ ε₀ hε₀
  obtain ⟨τ_star, hτ_star_ch, _⟩ :=
    hPtInChamber x_star (interior_subset (hBall₀ hx_star_ball)) hx_star_avoid
  have hCh_ne : chambers.Nonempty := ⟨τ_star, hτ_star_ch⟩
  let U_ch : Set R3 := ⋃ τ ∈ chambers, arrClosedFace planes R_box τ
  have hUch_sub : U_ch ⊆ W_core :=
    Set.iUnion₂_subset (fun τ hτ => (hCh_props τ hτ).2.2.2)
  have hClosed_Uch : IsClosed U_ch :=
    isClosed_biUnion_finset (fun τ hτ => (hC7 τ (hCh_props τ hτ).1).2.1.isClosed)
  have hInt_sub_Uch : interior W_core ⊆ U_ch := by
    intro z hz
    by_contra hz_not
    let V : Set R3 := interior W_core ∩ U_chᶜ
    have hOpenV : IsOpen V := isOpen_interior.inter hClosed_Uch.isOpen_compl
    have hz_V : z ∈ V := ⟨hz, hz_not⟩
    obtain ⟨ε, hε, hBallV⟩ := Metric.isOpen_iff.mp hOpenV z hz_V
    obtain ⟨x_pt, hx_ball, hx_avoid⟩ := hOffPlanesInBall planes hGrid.2.2.1 z ε hε
    have hx_V : x_pt ∈ V := hBallV hx_ball
    obtain ⟨τ_pt, hτ_pt, hx_face⟩ := hPtInChamber x_pt (interior_subset hx_V.1) hx_avoid
    exact hx_V.2 (Set.mem_biUnion hτ_pt hx_face)
  have hW_sub_Uch : W_core ⊆ U_ch := by
    rw [← hReg_W]
    exact closure_minimal hInt_sub_Uch hClosed_Uch
  have hUch_eq : U_ch = W_core := Set.Subset.antisymm hUch_sub hW_sub_Uch
  obtain ⟨_hAct_iff, _hVert_inj, _hVert_img, hVert_pos,
      hK0_ne, hK0_nodup, _hVert_in_tet, hK0_det,
      hK0_inj, hK0_carr_raw, _hNewBdry, _hOldBdry, hTet_flags, _hRk2Tri⟩ :=
    hC21 chambers hCh_ne (fun τ hτ => ⟨(hCh_props τ hτ).1, (hCh_props τ hτ).2.1⟩)
  have hK0_carr : K₀.geomMap '' K₀.carrier = W_core := hK0_carr_raw.trans hUch_eq
  have hTet_in_ch : ∀ t₀ ∈ K₀.tets, ∃ τ ∈ chambers,
      ∀ v ∈ tetFinset t₀, K₀.pos v ∈ arrClosedFace planes R_box τ := by
    intro t₀ ht₀
    have ht₀_map : tetFinset t₀ ∈ K₀.tets.map tetFinset := List.mem_map.mpr ⟨t₀, ht₀, rfl⟩
    obtain ⟨_hcard4, F, hF_mem, hImg_eq⟩ := (hTet_flags (tetFinset t₀)).mp ht₀_map
    have hFlag : IsArrFlag4 planes R_box chambers F :=
      ((@Finset.mem_filter _ (IsArrFlag4 planes R_box chambers) (Classical.decPred _)
        Finset.univ F).mp hF_mem).2
    rcases hFlag with ⟨hF0_real, hF1_real, hF2_real, hF3_ch,
      _hrk0, _hrk1, _hrk2, _hrk3, hLe01, hLe12, hLe23⟩
    have hF3_real : F.2.2.2 ∈ arrRealizable planes R_box := (hCh_props F.2.2.2 hF3_ch).1
    refine ⟨F.2.2.2, hF3_ch, ?_⟩
    intro v hv
    let σ_v := arrVertOf planes R_box chambers v
    have hσ_mem : σ_v ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes.length)) :=
      hImg_eq ▸ Finset.mem_image_of_mem (arrVertOf planes R_box chambers) hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_mem
    have hσ_le : σ_v ∈ arrRealizable planes R_box ∧ arrSignLe σ_v F.2.2.2 := by
      rcases hσ_mem with hEq | hEq | hEq | hEq
      · rw [hEq]
        exact ⟨hF0_real, hC2 _ _ _ hLe01 (hC2 _ _ _ hLe12 hLe23)⟩
      · rw [hEq]
        exact ⟨hF1_real, hC2 _ _ _ hLe12 hLe23⟩
      · rw [hEq]
        exact ⟨hF2_real, hLe23⟩
      · rw [hEq]
        exact ⟨hF3_real, hC1 F.2.2.2⟩
    have hb_rel : arrBary planes R_box σ_v ∈ arrRelInt planes R_box σ_v :=
      (hC10 σ_v hσ_le.1).2.2.1
    have hb_face : arrBary planes R_box σ_v ∈ arrClosedFace planes R_box σ_v :=
      (hC5 σ_v hσ_le.1 _ hb_rel.1).mpr (by rw [hb_rel.2]; exact hC1 σ_v)
    have hSub_face : arrClosedFace planes R_box σ_v ⊆ arrClosedFace planes R_box F.2.2.2 :=
      (hC6 σ_v hσ_le.1 F.2.2.2 hF3_real).mpr hσ_le.2
    have hpos_eq : K₀.pos v = arrBary planes R_box σ_v := (hVert_pos v).2
    rw [hpos_eq]
    exact hSub_face hb_face
  exact ⟨hGrid, hCh_ne, hCh_props, hCh_iff, hTet_in_ch, hCh_slabs,
    hK0_ne, hK0_nodup, hK0_det, hK0_inj, hK0_carr⟩


theorem csus_k0_vs0_fullness_and_flag_chains : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ)
      (chambers : Finset (ArrSign planes.length))
      (F_core : Set R3) (K_fcore : List AnnTri3),
      (let K₀ := arrBuildCombMan3 planes R_box chambers
       let V_S₀ := csus_k0_VS0 planes R_box chambers F_core
       ArrPosetDiamondAndCarrierSpec planes R_box 1 →
       chambers.Nonempty →
       (∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3) →
       F_core ⊆ closedCube3 R_box →
       IsOrientedTriSurf2 K_fcore →
       annSurfCarrier K_fcore = F_core →
       (∀ τ ∈ K_fcore,
         csus_k0_triCarrierPlane τ ∈ planes ∧
         csus_k0_triEdgePlane0 τ ∈ planes ∧
         csus_k0_triEdgePlane1 τ ∈ planes ∧
         csus_k0_triEdgePlane2 τ ∈ planes ∧
         annTriSet τ = {y : R3 |
           inner ℝ (csus_k0_triCarrierPlane τ).1 y = (csus_k0_triCarrierPlane τ).2 ∧
           (csus_k0_triEdgePlane0 τ).2 ≤ inner ℝ (csus_k0_triEdgePlane0 τ).1 y ∧
           (csus_k0_triEdgePlane1 τ).2 ≤ inner ℝ (csus_k0_triEdgePlane1 τ).1 y ∧
           (csus_k0_triEdgePlane2 τ).2 ≤ inner ℝ (csus_k0_triEdgePlane2 τ).1 y}) →
       (∀ σ ∈ arrRealizable planes R_box,
         (arrRelInt planes R_box σ ∩ F_core).Nonempty →
         arrRank planes σ ≤ 2 ∧ ∃ τ ∈ K_fcore, arrClosedFace planes R_box σ ⊆ annTriSet τ) ∧
       (∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core) ∧
       (∀ v : Fin K₀.n, v ∈ V_S₀ →
         arrRank planes (arrVertOf planes R_box chambers v) ≤ 2 ∧
         arrClosedFace planes R_box (arrVertOf planes R_box chambers v) ⊆ F_core) ∧
       (∀ u ∈ V_S₀, ∀ v : Fin K₀.n,
         arrSignLe (arrVertOf planes R_box chambers v) (arrVertOf planes R_box chambers u) →
         v ∈ V_S₀) ∧
       (∀ w ∈ K₀.carrier, K₀.geomMap w ∈ F_core ↔ ∀ v : Fin K₀.n, 0 < w v → v ∈ V_S₀) ∧
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
         ∃ τ₀ ∈ arrRealizable planes R_box,
         ∃ τ₁ ∈ arrRealizable planes R_box,
         ∃ τ₂ ∈ arrRealizable planes R_box,
           arrRank planes τ₀ = 0 ∧ arrRank planes τ₁ = 1 ∧ arrRank planes τ₂ = 2 ∧
           arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂ ∧
           σ.image (arrVertOf planes R_box chambers) ⊆ {τ₀, τ₁, τ₂} ∧
           arrClosedFace planes R_box τ₂ ⊆ F_core)) :=
by
  intro planes R_box chambers F_core K_fcore K₀ V_S₀ hPoset hCh_ne hCh hF_cube hOri hCarr hTriP
  classical
  rcases hPoset with ⟨hRefl, hTrans, _hAntisymm, hPtReal, _hClosedIff, hSubIff,
    hFaceProps, hRankMono, hOpenBall, hBaryProps, hRank0, hRank3,
    _c13, _c14, _c15, hCoatom, _c17, _c18, _c19, _c20, hCombSpec⟩
  rcases hCombSpec chambers hCh_ne hCh with ⟨hActIff, _hVertInj, _hVertImg, hVertPos,
    _hTetsNe, _hTetsNodup, _hVertInTet, _hTetDet, _hGeomInj, _hGeomImg,
    _hNewBdry, _hOldBdry, hTetFlags, _hFace2Tri⟩

  have hRelSubClosed : ∀ τ ∈ arrRealizable planes R_box,
      arrRelInt planes R_box τ ⊆ arrClosedFace planes R_box τ := by
    intro τ hτ
    rw [(hBaryProps τ hτ).2.2.2]
    exact subset_closure

  have hVertReal : ∀ v : Fin K₀.n,
      arrVertOf planes R_box chambers v ∈ arrRealizable planes R_box ∧
      K₀.pos v ∈ arrRelInt planes R_box (arrVertOf planes R_box chambers v) := by
    intro v
    have hv_act := (hVertPos v).1
    have hv_real : arrVertOf planes R_box chambers v ∈ arrRealizable planes R_box :=
      ((hActIff _).mp hv_act).1
    refine ⟨hv_real, ?_⟩
    rw [(hVertPos v).2]
    exact (hBaryProps _ hv_real).2.2.1

  have hNonColl : ∀ d ∈ K_fcore, ¬ Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) :=
    hOri.2.2.1

  have hPlaneIdx : ∀ p ∈ planes, ∃ i : Fin planes.length, planes[i.val]'i.isLt = p := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, hEq⟩
    exact ⟨⟨k, hk⟩, hEq⟩

  have hPtSign0 : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 0 ↔ inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 := by
    intro x i
    dsimp only [arrPtSign]
    split_ifs with hlt heq
    · simp [hlt]
    · simp [hlt]
    · simp [hlt]

  have hPtSign1 : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
    intro x i
    dsimp only [arrPtSign]
    split_ifs with hlt heq
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (ne_of_lt hlt)⟩
    · simp [heq]
    · simp [heq]

  have hPtSign2 : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 2 ↔ (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x := by
    intro x i
    dsimp only [arrPtSign]
    split_ifs with hlt heq
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt_of_gt hlt)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd heq.symm (ne_of_lt h)⟩
    · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq), fun _ => rfl⟩

  have hSurfFace : ∀ σ ∈ arrRealizable planes R_box,
      (arrRelInt planes R_box σ ∩ F_core).Nonempty →
      arrRank planes σ ≤ 2 ∧ ∃ τ ∈ K_fcore, arrClosedFace planes R_box σ ⊆ annTriSet τ := by
    intro σ hσ ⟨q, hq_rel, hq_F⟩
    have hq_sign : arrPtSign planes q = σ := hq_rel.2
    have hq_surf : q ∈ annSurfCarrier K_fcore := by rwa [hCarr]
    rcases hq_surf with ⟨τ, hτ, hq_τ⟩
    obtain ⟨hm_c, hm_0, hm_1, hm_2, hSet_τ⟩ := hTriP τ hτ
    let h_c := csus_k0_triCarrierPlane τ
    let h₀ := csus_k0_triEdgePlane0 τ
    let h₁ := csus_k0_triEdgePlane1 τ
    let h₂ := csus_k0_triEdgePlane2 τ
    have hq_ineqs : inner ℝ h_c.1 q = h_c.2 ∧
        h₀.2 ≤ inner ℝ h₀.1 q ∧ h₁.2 ≤ inner ℝ h₁.1 q ∧ h₂.2 ≤ inner ℝ h₂.1 q := by
      rwa [hSet_τ] at hq_τ
    rcases hq_ineqs with ⟨hq_eq, hq_0, hq_1, hq_2⟩
    obtain ⟨i_c, hi_c⟩ := hPlaneIdx h_c hm_c
    have hσ_ic : σ i_c = 1 := by
      rw [← hq_sign, hPtSign1, hi_c]
      exact hq_eq
    have hrk_le3 : arrRank planes σ ≤ 3 := (hFaceProps σ hσ).1
    have hrk_ne3 : arrRank planes σ ≠ 3 := by
      intro h3
      exact (hRank3 σ hσ h3).1 i_c hσ_ic
    have hrk_le2 : arrRank planes σ ≤ 2 := by omega
    have hPropGe : ∀ (p : R3 × ℝ), p ∈ planes → p.2 ≤ inner ℝ p.1 q →
        ∀ y ∈ arrClosedFace planes R_box σ, p.2 ≤ inner ℝ p.1 y := by
      intro p hp hp_ge y hy
      obtain ⟨i_p, hi_p⟩ := hPlaneIdx p hp
      have hσ_ne0 : σ i_p ≠ 0 := by
        intro h0
        rw [← hq_sign, hPtSign0, hi_p] at h0
        linarith
      have hy_ge := (hy.2 i_p).2 hσ_ne0
      simpa only [hi_p] using hy_ge
    refine ⟨hrk_le2, τ, hτ, ?_⟩
    intro y hy
    rw [hSet_τ]
    have hy_c_le : inner ℝ h_c.1 y ≤ h_c.2 := by
      have hne2 : σ i_c ≠ 2 := by rw [hσ_ic]; decide
      simpa only [hi_c] using (hy.2 i_c).1 hne2
    have hy_c_ge : h_c.2 ≤ inner ℝ h_c.1 y := by
      have hne0 : σ i_c ≠ 0 := by rw [hσ_ic]; decide
      simpa only [hi_c] using (hy.2 i_c).2 hne0
    exact ⟨le_antisymm hy_c_le hy_c_ge,
      hPropGe h₀ hm_0 hq_0 y hy,
      hPropGe h₁ hm_1 hq_1 y hy,
      hPropGe h₂ hm_2 hq_2 y hy⟩

  have hSurfSubF : ∀ σ ∈ arrRealizable planes R_box,
      (arrRelInt planes R_box σ ∩ F_core).Nonempty →
      arrRank planes σ ≤ 2 ∧ arrClosedFace planes R_box σ ⊆ F_core := by
    intro σ hσ hne
    obtain ⟨hrk, τ, hτ, hsub⟩ := hSurfFace σ hσ hne
    refine ⟨hrk, fun y hy => ?_⟩
    rw [← hCarr]
    exact ⟨τ, hτ, hsub hy⟩

  have hVS0_mem : ∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core := by
    intro v
    simp only [V_S₀, csus_k0_VS0, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

  have hVS0_rk2 : ∀ v : Fin K₀.n, v ∈ V_S₀ →
      arrRank planes (arrVertOf planes R_box chambers v) ≤ 2 ∧
      arrClosedFace planes R_box (arrVertOf planes R_box chambers v) ⊆ F_core := by
    intro v hv
    exact hSurfSubF (arrVertOf planes R_box chambers v) (hVertReal v).1
      ⟨K₀.pos v, (hVertReal v).2, (hVS0_mem v).mp hv⟩

  have hVS0_down : ∀ u ∈ V_S₀, ∀ v : Fin K₀.n,
      arrSignLe (arrVertOf planes R_box chambers v) (arrVertOf planes R_box chambers u) →
      v ∈ V_S₀ := by
    intro u hu v hle
    rw [hVS0_mem]
    have hsub : arrClosedFace planes R_box (arrVertOf planes R_box chambers v) ⊆
        arrClosedFace planes R_box (arrVertOf planes R_box chambers u) :=
      (hSubIff _ (hVertReal v).1 _ (hVertReal u).1).mpr hle
    exact (hVS0_rk2 u hu).2 (hsub (hRelSubClosed _ (hVertReal v).1 (hVertReal v).2))

  have hVS0_full : ∀ w ∈ K₀.carrier,
      K₀.geomMap w ∈ F_core ↔ ∀ v : Fin K₀.n, 0 < w v → v ∈ V_S₀ := by
    intro w hw
    rcases hw with ⟨t₀, ht₀, hw_nonneg, hw_sum, hw_supp⟩
    let S_w : Finset (Fin K₀.n) := Finset.univ.filter (fun v : Fin K₀.n => 0 < w v)
    have hw_zero_out : ∀ v : Fin K₀.n, v ∉ S_w → w v = 0 := by
      intro v hv
      have hnlt : ¬ (0 < w v) := by
        simpa only [S_w, Finset.mem_filter, Finset.mem_univ, true_and] using hv
      exact le_antisymm (not_lt.mp hnlt) (hw_nonneg v)
    have hSw_sum : ∑ v ∈ S_w, w v = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ S_w) (fun v _ hv => hw_zero_out v hv)]
      exact hw_sum
    have hGeom_eq : K₀.geomMap w = ∑ v ∈ S_w, (w v) • K₀.pos v := by
      dsimp only [CombMan3.geomMap]
      symm
      refine Finset.sum_subset (Finset.subset_univ S_w) (fun v _ hv => ?_)
      rw [hw_zero_out v hv, zero_smul]
    have hSw_ne : S_w.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      rw [h_empty, Finset.sum_empty] at hSw_sum
      norm_num at hSw_sum
    have hSw_sub : S_w ⊆ tetFinset t₀ := by
      intro v hv
      have hpos : 0 < w v := (Finset.mem_filter.mp hv).2
      by_contra hnot
      have hz : w v = 0 := hw_supp v hnot
      linarith
    have ht₀_map : tetFinset t₀ ∈ K₀.tets.map tetFinset :=
      List.mem_map_of_mem ht₀
    obtain ⟨_, F, hF_mem, hImg_t0⟩ := (hTetFlags (tetFinset t₀)).mp ht₀_map
    rcases F with ⟨η₀, η₁, η₂, η₃⟩
    have hFlag4 : IsArrFlag4 planes R_box chambers (η₀, η₁, η₂, η₃) :=
      (Finset.mem_filter.mp hF_mem).2
    dsimp only [IsArrFlag4] at hFlag4
    rcases hFlag4 with ⟨_, _, _, _, hrk0, hrk1, hrk2, hrk3, hle01, hle12, hle23⟩
    have hle02 : arrSignLe η₀ η₂ := hTrans η₀ η₁ η₂ hle01 hle12
    have hle03 : arrSignLe η₀ η₃ := hTrans η₀ η₂ η₃ hle02 hle23
    have hle13 : arrSignLe η₁ η₃ := hTrans η₁ η₂ η₃ hle12 hle23
    have hFlagOrder : ∀ α ∈ ({η₀, η₁, η₂, η₃} : Finset (ArrSign planes.length)),
        ∀ β ∈ ({η₀, η₁, η₂, η₃} : Finset (ArrSign planes.length)),
        arrRank planes α ≤ arrRank planes β → arrSignLe α β := by
      intro α hα β hβ hrk_le
      simp only [Finset.mem_insert, Finset.mem_singleton] at hα hβ
      rcases hα with rfl | rfl | rfl | rfl <;>
        rcases hβ with rfl | rfl | rfl | rfl <;>
        first
        | exact hRefl _
        | assumption
        | omega
    obtain ⟨u_max, hu_max_mem, hu_max_ge⟩ :=
      Finset.exists_max_image S_w (fun u => arrRank planes (arrVertOf planes R_box chambers u)) hSw_ne
    let σ_max := arrVertOf planes R_box chambers u_max
    have hσ_max_real : σ_max ∈ arrRealizable planes R_box := (hVertReal u_max).1
    have hw_umax_pos : 0 < w u_max := (Finset.mem_filter.mp hu_max_mem).2
    have hσ_max_in4 : σ_max ∈ ({η₀, η₁, η₂, η₃} : Finset (ArrSign planes.length)) := by
      rw [← hImg_t0]
      exact Finset.mem_image_of_mem _ (hSw_sub hu_max_mem)
    have hSw_le_max : ∀ v ∈ S_w, arrSignLe (arrVertOf planes R_box chambers v) σ_max := by
      intro v hv
      have hv_in4 : arrVertOf planes R_box chambers v ∈
          ({η₀, η₁, η₂, η₃} : Finset (ArrSign planes.length)) := by
        rw [← hImg_t0]
        exact Finset.mem_image_of_mem _ (hSw_sub hv)
      exact hFlagOrder _ hv_in4 _ hσ_max_in4 (hu_max_ge v hv)
    have hPos_in_closed : ∀ v ∈ S_w, K₀.pos v ∈ arrClosedFace planes R_box σ_max := by
      intro v hv
      have hsub : arrClosedFace planes R_box (arrVertOf planes R_box chambers v) ⊆
          arrClosedFace planes R_box σ_max :=
        (hSubIff _ (hVertReal v).1 _ hσ_max_real).mpr (hSw_le_max v hv)
      exact hsub (hRelSubClosed _ (hVertReal v).1 (hVertReal v).2)
    have hy_closed : K₀.geomMap w ∈ arrClosedFace planes R_box σ_max := by
      rw [hGeom_eq]
      exact (hFaceProps σ_max hσ_max_real).2.2.1.sum_mem
        (fun v _ => hw_nonneg v) hSw_sum hPos_in_closed
    have hy_ptsign : arrPtSign planes (K₀.geomMap w) = σ_max := by
      funext i
      let p := planes[i.val]'i.isLt
      have hInner_geom : inner ℝ p.1 (K₀.geomMap w) =
          ∑ v ∈ S_w, w v * inner ℝ p.1 (K₀.pos v) := by
        rw [hGeom_eq, inner_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [inner_smul_right]
      have hp2_sum : p.2 = ∑ v ∈ S_w, w v * p.2 := by
        rw [← Finset.sum_mul, hSw_sum, one_mul]
      have humax_sign : arrPtSign planes (K₀.pos u_max) i = σ_max i := by
        rw [(hVertReal u_max).2.2]
      have htri : σ_max i = 0 ∨ σ_max i = 1 ∨ σ_max i = 2 := by
        generalize σ_max i = c
        fin_cases c <;> simp
      rcases htri with h0 | h1 | h2
      · rw [h0]
        rw [hPtSign0]
        change inner ℝ p.1 (K₀.geomMap w) < p.2
        rw [hInner_geom, hp2_sum]
        refine Finset.sum_lt_sum (fun v hv => ?_) ⟨u_max, hu_max_mem, ?_⟩
        · have hne2 : σ_max i ≠ 2 := by rw [h0]; decide
          have hv_le : inner ℝ p.1 (K₀.pos v) ≤ p.2 :=
            ((hPos_in_closed v hv).2 i).1 hne2
          exact mul_le_mul_of_nonneg_left hv_le (hw_nonneg v)
        · have humax_lt : inner ℝ p.1 (K₀.pos u_max) < p.2 :=
            (hPtSign0 (K₀.pos u_max) i).mp (humax_sign.trans h0)
          exact mul_lt_mul_of_pos_left humax_lt hw_umax_pos
      · rw [h1]
        rw [hPtSign1]
        have hne2 : σ_max i ≠ 2 := by rw [h1]; decide
        have hne0 : σ_max i ≠ 0 := by rw [h1]; decide
        exact le_antisymm ((hy_closed.2 i).1 hne2) ((hy_closed.2 i).2 hne0)
      · rw [h2]
        rw [hPtSign2]
        change p.2 < inner ℝ p.1 (K₀.geomMap w)
        rw [hInner_geom, hp2_sum]
        refine Finset.sum_lt_sum (fun v hv => ?_) ⟨u_max, hu_max_mem, ?_⟩
        · have hne0 : σ_max i ≠ 0 := by rw [h2]; decide
          have hv_ge : p.2 ≤ inner ℝ p.1 (K₀.pos v) :=
            ((hPos_in_closed v hv).2 i).2 hne0
          exact mul_le_mul_of_nonneg_left hv_ge (hw_nonneg v)
        · have humax_gt : p.2 < inner ℝ p.1 (K₀.pos u_max) :=
            (hPtSign2 (K₀.pos u_max) i).mp (humax_sign.trans h2)
          exact mul_lt_mul_of_pos_left humax_gt hw_umax_pos
    have hy_rel : K₀.geomMap w ∈ arrRelInt planes R_box σ_max :=
      ⟨hy_closed.1, hy_ptsign⟩
    constructor
    · intro hy_F v hv_pos
      have hv_Sw : v ∈ S_w := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_pos⟩
      have hsub_F : arrClosedFace planes R_box σ_max ⊆ F_core :=
        (hSurfSubF σ_max hσ_max_real ⟨K₀.geomMap w, hy_rel, hy_F⟩).2
      have humax_VS0 : u_max ∈ V_S₀ :=
        (hVS0_mem u_max).mpr (hsub_F (hPos_in_closed u_max hu_max_mem))
      exact hVS0_down u_max humax_VS0 v (hSw_le_max v hv_Sw)
    · intro hall
      have humax_VS0 : u_max ∈ V_S₀ := hall u_max hw_umax_pos
      exact (hVS0_rk2 u_max humax_VS0).2 hy_closed

  have hStepProps : ∀ (b p_star : R3) (d : AnnTri3) (ε : ℝ),
      d ∈ K_fcore → b ∈ annTriSet d → p_star ∈ ({d.1, d.2.1, d.2.2} : Set R3) → 0 < ε →
      ∃ (s : ℝ) (q : R3),
        0 < s ∧
        q - b = s • (p_star - b) ∧
        q ∈ F_core ∧
        q ∈ Metric.ball b ε ∩ closedCube3 R_box := by
    intro b p_star d ε hd hb_d hp_mem hε_pos
    let D_norm : ℝ := ‖p_star - b‖ + 1
    have hnorm_nn : 0 ≤ ‖p_star - b‖ := norm_nonneg _
    have h2D_pos : 0 < 2 * D_norm := by dsimp only [D_norm]; linarith
    let s : ℝ := min (1 / 2) (ε / (2 * D_norm))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hε_pos h2D_pos)
    have hs_le1 : s ≤ 1 / 2 := min_le_left _ _
    have hs_le2 : s ≤ ε / (2 * D_norm) := min_le_right _ _
    have hs_mul_le : s * (2 * D_norm) ≤ ε := (le_div_iff₀ h2D_pos).mp hs_le2
    let q : R3 := (1 - s) • b + s • p_star
    have hq_sub : q - b = s • (p_star - b) := by
      dsimp only [q]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hp_d : p_star ∈ annTriSet d :=
      subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3) hp_mem
    have hq_d : q ∈ annTriSet d :=
      (convex_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set R3)) hb_d hp_d
        (by linarith) (le_of_lt hs_pos) (by ring)
    have hq_F : q ∈ F_core := by
      rw [← hCarr]
      exact ⟨d, hd, hq_d⟩
    have hq_cube : q ∈ closedCube3 R_box := hF_cube hq_F
    have hq_ball : q ∈ Metric.ball b ε := by
      rw [Metric.mem_ball, dist_eq_norm, hq_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
      have hnn : 0 ≤ s * ‖p_star - b‖ := mul_nonneg (le_of_lt hs_pos) hnorm_nn
      have hexp : s * (2 * (‖p_star - b‖ + 1)) = 2 * (s * ‖p_star - b‖) + 2 * s := by ring
      dsimp only [D_norm] at hs_mul_le
      linarith
    exact ⟨s, q, hs_pos, hq_sub, hq_F, ⟨hq_ball, hq_cube⟩⟩

  have hExt1 : ∀ τ₁ ∈ arrRealizable planes R_box,
      arrRank planes τ₁ = 1 →
      arrClosedFace planes R_box τ₁ ⊆ F_core →
      ∃ τ₂ ∈ arrRealizable planes R_box,
        arrRank planes τ₂ = 2 ∧
        arrSignLe τ₁ τ₂ ∧
        arrClosedFace planes R_box τ₂ ⊆ F_core := by
    intro τ₁ hτ₁ hrk1 hτ₁_subF
    let b₁ := arrBary planes R_box τ₁
    have hb₁_rel : b₁ ∈ arrRelInt planes R_box τ₁ := (hBaryProps τ₁ hτ₁).2.2.1
    have hb₁_F : b₁ ∈ F_core := hτ₁_subF (hRelSubClosed τ₁ hτ₁ hb₁_rel)
    have hb₁_surf : b₁ ∈ annSurfCarrier K_fcore := by rwa [hCarr]
    rcases hb₁_surf with ⟨d, hd, hb₁_d⟩
    have hex_off : ∃ p_star ∈ ({d.1, d.2.1, d.2.2} : Set R3),
        p_star - b₁ ∉ arrDirSubmod planes τ₁ := by
      by_contra h_all
      push Not at h_all
      have hfin1 : Module.finrank ℝ (arrDirSubmod planes τ₁) = 1 := hrk1
      obtain ⟨⟨u_dir, hu_mem⟩, _, hu_span⟩ := finrank_eq_one_iff'.mp hfin1
      have hp0_mem : d.1 - b₁ ∈ arrDirSubmod planes τ₁ :=
        h_all d.1 (Set.mem_insert d.1 _)
      have hcoll : Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) := by
        refine (collinear_iff_of_mem (p₀ := d.1) (Set.mem_insert d.1 _)).mpr ⟨u_dir, ?_⟩
        intro p hp
        have hp_sub : p - d.1 ∈ arrDirSubmod planes τ₁ := by
          have hdiff := Submodule.sub_mem (arrDirSubmod planes τ₁) (h_all p hp) hp0_mem
          rwa [sub_sub_sub_cancel_right] at hdiff
        obtain ⟨r, hr⟩ := hu_span ⟨p - d.1, hp_sub⟩
        have hr_val : r • u_dir = p - d.1 := congrArg Subtype.val hr
        refine ⟨r, ?_⟩
        rw [vadd_eq_add, hr_val, sub_add_cancel]
      exact hNonColl d hd hcoll
    obtain ⟨p_star, hp_mem, hp_not_sub⟩ := hex_off
    have hex_plane : ∃ i_star : Fin planes.length,
        τ₁ i_star = 1 ∧ inner ℝ (planes[i_star.val]'i_star.isLt).1 (p_star - b₁) ≠ 0 := by
      by_contra h_zero
      push Not at h_zero
      exact hp_not_sub h_zero
    obtain ⟨i_star, hτ₁_istar, h_inner_ne⟩ := hex_plane
    let h_star := planes[i_star.val]'i_star.isLt
    have hb₁_eq_hstar : inner ℝ h_star.1 b₁ = h_star.2 := by
      apply (hPtSign1 b₁ i_star).mp
      rw [hb₁_rel.2]
      exact hτ₁_istar
    obtain ⟨ε, hε_pos, hBall, _⟩ := hOpenBall τ₁ hτ₁ b₁ hb₁_rel
    obtain ⟨s, q, hs_pos, hq_sub, hq_F, hq_ball_cube⟩ :=
      hStepProps b₁ p_star d ε hd hb₁_d hp_mem hε_pos
    let τ₂ := arrPtSign planes q
    have hτ₂_real : τ₂ ∈ arrRealizable planes R_box := (hPtReal q hq_ball_cube.2).1
    have hq_rel2 : q ∈ arrRelInt planes R_box τ₂ := (hPtReal q hq_ball_cube.2).2
    have hle_12 : arrSignLe τ₁ τ₂ := hBall q hq_ball_cube
    have hq_eq_add : q = b₁ + s • (p_star - b₁) := by
      rw [← hq_sub]
      abel
    have hq_inner_ne : inner ℝ h_star.1 q ≠ h_star.2 := by
      rw [hq_eq_add, inner_add_right, inner_smul_right, hb₁_eq_hstar]
      intro hEq
      have hprod_zero : s * inner ℝ h_star.1 (p_star - b₁) = 0 := by linarith
      exact mul_ne_zero (ne_of_gt hs_pos) h_inner_ne hprod_zero
    have hτ₂_ne1 : τ₂ i_star ≠ 1 :=
      mt (hPtSign1 q i_star).mp hq_inner_ne
    have hne_12 : τ₁ ≠ τ₂ := fun hEq => hτ₂_ne1 (hEq ▸ hτ₁_istar)
    have hrk_gt1 : 1 < arrRank planes τ₂ := by
      rw [← hrk1]
      exact hRankMono τ₁ hτ₁ τ₂ hτ₂_real ⟨hle_12, hne_12⟩
    obtain ⟨hrk_le2, hτ₂_subF⟩ := hSurfSubF τ₂ hτ₂_real ⟨q, hq_rel2, hq_F⟩
    exact ⟨τ₂, hτ₂_real, by omega, hle_12, hτ₂_subF⟩

  have hVS0_chains : ∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
      ∃ τ₀ ∈ arrRealizable planes R_box,
      ∃ τ₁ ∈ arrRealizable planes R_box,
      ∃ τ₂ ∈ arrRealizable planes R_box,
        arrRank planes τ₀ = 0 ∧ arrRank planes τ₁ = 1 ∧ arrRank planes τ₂ = 2 ∧
        arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂ ∧
        σ.image (arrVertOf planes R_box chambers) ⊆ {τ₀, τ₁, τ₂} ∧
        arrClosedFace planes R_box τ₂ ⊆ F_core := by
    intro σ hσ hσ_VS0
    obtain ⟨hσ_ne, t_star, ht_star, hσ_tet⟩ := (Finset.mem_filter.mp hσ).2
    have ht_map : tetFinset t_star ∈ K₀.tets.map tetFinset :=
      List.mem_map_of_mem ht_star
    obtain ⟨_, F_star, hF_mem, hImg_t⟩ := (hTetFlags (tetFinset t_star)).mp ht_map
    rcases F_star with ⟨η₀, η₁, η₂, η₃⟩
    have hFlag4 : IsArrFlag4 planes R_box chambers (η₀, η₁, η₂, η₃) :=
      (Finset.mem_filter.mp hF_mem).2
    dsimp only [IsArrFlag4] at hFlag4
    rcases hFlag4 with ⟨hη₀_real, hη₁_real, hη₂_real, _, hrk0, hrk1, hrk2, hrk3, hle01, hle12, _⟩
    let I_σ := σ.image (arrVertOf planes R_box chambers)
    have hI_ne : I_σ.Nonempty := hσ_ne.image _
    have hI_sub4 : I_σ ⊆ {η₀, η₁, η₂, η₃} := by
      rw [← hImg_t]
      exact Finset.image_subset_image hσ_tet
    have h_no3 : η₃ ∉ I_σ := by
      intro h3_mem
      rcases Finset.mem_image.mp h3_mem with ⟨v, hv_σ, hv_eq⟩
      have hv_rk2 := (hVS0_rk2 v (hσ_VS0 hv_σ)).1
      rw [hv_eq, hrk3] at hv_rk2
      omega
    have hI_sub3 : I_σ ⊆ {η₀, η₁, η₂} := by
      intro x hx
      have hx4 := hI_sub4 hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
      rcases hx4 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hx h_no3
    by_cases h2 : η₂ ∈ I_σ
    · rcases Finset.mem_image.mp h2 with ⟨v₂, hv₂_σ, hv₂_eq⟩
      have hη₂_subF : arrClosedFace planes R_box η₂ ⊆ F_core := by
        rw [← hv₂_eq]
        exact (hVS0_rk2 v₂ (hσ_VS0 hv₂_σ)).2
      exact ⟨η₀, hη₀_real, η₁, hη₁_real, η₂, hη₂_real,
        hrk0, hrk1, hrk2, hle01, hle12, hI_sub3, hη₂_subF⟩
    · by_cases h1 : η₁ ∈ I_σ
      · rcases Finset.mem_image.mp h1 with ⟨v₁, hv₁_σ, hv₁_eq⟩
        have hη₁_subF : arrClosedFace planes R_box η₁ ⊆ F_core := by
          rw [← hv₁_eq]
          exact (hVS0_rk2 v₁ (hσ_VS0 hv₁_σ)).2
        obtain ⟨τ₂, hτ₂_real, hτ₂_rk2, hle_12', hτ₂_subF⟩ :=
          hExt1 η₁ hη₁_real hrk1 hη₁_subF
        have hI_sub_new : I_σ ⊆ {η₀, η₁, τ₂} := by
          intro x hx
          have hx3 := hI_sub3 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢
          rcases hx3 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hx h2
        exact ⟨η₀, hη₀_real, η₁, hη₁_real, τ₂, hτ₂_real,
          hrk0, hrk1, hτ₂_rk2, hle01, hle_12', hI_sub_new, hτ₂_subF⟩
      · have hI_sub1 : I_σ ⊆ {η₀} := by
          intro x hx
          have hx3 := hI_sub3 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢
          rcases hx3 with rfl | rfl | rfl
          · rfl
          · exact absurd hx h1
          · exact absurd hx h2
        rcases hI_ne with ⟨x₀, hx₀⟩
        have hx₀_eq : x₀ = η₀ := Finset.mem_singleton.mp (hI_sub1 hx₀)
        have hη₀_in : η₀ ∈ I_σ := hx₀_eq ▸ hx₀
        rcases Finset.mem_image.mp hη₀_in with ⟨v₀, hv₀_σ, hv₀_eq⟩
        let b₀ := arrBary planes R_box η₀
        have hb₀_rel : b₀ ∈ arrRelInt planes R_box η₀ := (hBaryProps η₀ hη₀_real).2.2.1
        have hb₀_F : b₀ ∈ F_core := by
          have hv₀_F : K₀.pos v₀ ∈ F_core := (hVS0_mem v₀).mp (hσ_VS0 hv₀_σ)
          have hpos_eq : K₀.pos v₀ = b₀ := by
            change K₀.pos v₀ = arrBary planes R_box η₀
            rw [(hVertPos v₀).2, hv₀_eq]
          rwa [← hpos_eq]
        have hb₀_surf : b₀ ∈ annSurfCarrier K_fcore := by rwa [hCarr]
        rcases hb₀_surf with ⟨d, hd, hb₀_d⟩
        have hex_ne : ∃ p_star ∈ ({d.1, d.2.1, d.2.2} : Set R3), p_star ≠ b₀ := by
          by_contra h_all_eq
          push Not at h_all_eq
          have hp0_eq : d.1 = b₀ := h_all_eq d.1 (Set.mem_insert d.1 _)
          have hcoll : Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) := by
            refine (collinear_iff_of_mem (p₀ := d.1) (Set.mem_insert d.1 _)).mpr ⟨0, ?_⟩
            intro p hp
            refine ⟨0, ?_⟩
            rw [h_all_eq p hp, hp0_eq, zero_smul, zero_vadd]
          exact hNonColl d hd hcoll
        obtain ⟨p_star, hp_mem, hp_ne⟩ := hex_ne
        obtain ⟨ε, hε_pos, hBall, _⟩ := hOpenBall η₀ hη₀_real b₀ hb₀_rel
        obtain ⟨s, q, hs_pos, hq_sub, hq_F, hq_ball_cube⟩ :=
          hStepProps b₀ p_star d ε hd hb₀_d hp_mem hε_pos
        let τ' := arrPtSign planes q
        have hτ'_real : τ' ∈ arrRealizable planes R_box := (hPtReal q hq_ball_cube.2).1
        have hq_rel' : q ∈ arrRelInt planes R_box τ' := (hPtReal q hq_ball_cube.2).2
        have hle_0' : arrSignLe η₀ τ' := hBall q hq_ball_cube
        have hne_0' : η₀ ≠ τ' := by
          intro hEq
          have hq_in0 : q ∈ arrRelInt planes R_box η₀ := hEq ▸ hq_rel'
          rw [(hRank0 η₀ hη₀_real hrk0).1, Set.mem_singleton_iff] at hq_in0
          have hzero : s • (p_star - b₀) = 0 := by
            rw [← hq_sub, hq_in0, sub_self]
          rcases smul_eq_zero.mp hzero with hs0 | hsub0
          · linarith
          · exact hp_ne (sub_eq_zero.mp hsub0)
        have hlt_0' : arrSignLt η₀ τ' := ⟨hle_0', hne_0'⟩
        have hrk_pos : 0 < arrRank planes τ' := by
          rw [← hrk0]
          exact hRankMono η₀ hη₀_real τ' hτ'_real hlt_0'
        obtain ⟨hrk_le2, hτ'_subF⟩ := hSurfSubF τ' hτ'_real ⟨q, hq_rel', hq_F⟩
        have hrk_cases : arrRank planes τ' = 1 ∨ arrRank planes τ' = 2 := by omega
        rcases hrk_cases with hrk_eq1 | hrk_eq2
        · obtain ⟨τ₂, hτ₂_real, hτ₂_rk2, hle_12', hτ₂_subF⟩ :=
            hExt1 τ' hτ'_real hrk_eq1 hτ'_subF
          have hI_sub_new : I_σ ⊆ {η₀, τ', τ₂} :=
            hI_sub1.trans (fun x hx => by
              simp only [Finset.mem_singleton] at hx
              simp [hx])
          exact ⟨η₀, hη₀_real, τ', hτ'_real, τ₂, hτ₂_real,
            hrk0, hrk_eq1, hτ₂_rk2, hle_0', hle_12', hI_sub_new, hτ₂_subF⟩
        · obtain ⟨τ₁, hτ₁_real, hle_01', hlt_12', hrk_coatom⟩ :=
            hCoatom η₀ hη₀_real τ' hτ'_real hlt_0' (by omega)
          have hτ₁_rk1 : arrRank planes τ₁ = 1 := by omega
          have hI_sub_new : I_σ ⊆ {η₀, τ₁, τ'} :=
            hI_sub1.trans (fun x hx => by
              simp only [Finset.mem_singleton] at hx
              simp [hx])
          exact ⟨η₀, hη₀_real, τ₁, hτ₁_real, τ', hτ'_real,
            hrk0, hτ₁_rk1, hrk_eq2, hle_01', hlt_12'.1, hI_sub_new, hτ'_subF⟩

  exact ⟨hSurfFace, hVS0_mem, hVS0_rk2, hVS0_down, hVS0_full, hVS0_chains⟩


theorem csus_k0_rank2_interior_and_d23_star_tets : ∀ (V_out O_sub : Set R3) (Φ_col : R3 → R3) (r₁ r₂ R_box : ℝ)
      (K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length)) (F_core : Set R3),
      (let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
       let K₀ := arrBuildCombMan3 planes R_box chambers
       let V_S₀ := csus_k0_VS0 planes R_box chambers F_core
       ArrPosetDiamondAndCarrierSpec planes R_box 1 →
       (∀ p ∈ planes, p.1 ≠ 0) →
       chambers.Nonempty →
       (∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3) →
       (∀ τ ∈ arrRealizable planes R_box, arrRank planes τ = 3 →
         (arrRelInt planes R_box τ ∩ W_core).Nonempty → τ ∈ chambers) →
       W_core ⊆ openCube3 R_box →
       interior W_core =
         {y : R3 | y ∈ V_out \ O_sub ∧ r₁ < plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) < r₂} →
       F_core ⊆ W_core →
       annSurfCarrier K_fcore = F_core →
       (∀ d ∈ K_fcore,
         (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (annTriSet d)) ∧
         r₁ < plTorusDist (Φ_col ((1 / 3 : ℝ) • (d.1 + d.2.1 + d.2.2))) ∧
         plTorusDist (Φ_col ((1 / 3 : ℝ) • (d.1 + d.2.1 + d.2.2))) < r₂) →
       (∀ d ∈ K_fcore,
         let h_c := csus_k0_triCarrierPlane d
         let h₀ := csus_k0_triEdgePlane0 d
         let h₁ := csus_k0_triEdgePlane1 d
         let h₂ := csus_k0_triEdgePlane2 d
         h_c ∈ planes ∧ h₀ ∈ planes ∧ h₁ ∈ planes ∧ h₂ ∈ planes ∧
         annTriSet d = {y : R3 | inner ℝ h_c.1 y = h_c.2 ∧
           h₀.2 ≤ inner ℝ h₀.1 y ∧ h₁.2 ≤ inner ℝ h₁.1 y ∧ h₂.2 ≤ inner ℝ h₂.1 y} ∧
         ∀ y : R3, det3Vec (d.2.1 - d.1) (y - d.1) (d.2.2 - d.1) = -(inner ℝ h_c.1 y - h_c.2)) →
       (∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core) →
       (∀ v : Fin K₀.n, v ∈ V_S₀ →
         arrRank planes (arrVertOf planes R_box chambers v) ≤ 2 ∧
         arrClosedFace planes R_box (arrVertOf planes R_box chambers v) ⊆ F_core) →
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
         ∃ τ₀ ∈ arrRealizable planes R_box,
         ∃ τ₁ ∈ arrRealizable planes R_box,
         ∃ τ₂ ∈ arrRealizable planes R_box,
           arrRank planes τ₀ = 0 ∧ arrRank planes τ₁ = 1 ∧ arrRank planes τ₂ = 2 ∧
           arrSignLe τ₀ τ₁ ∧ arrSignLe τ₁ τ₂ ∧
           σ.image (arrVertOf planes R_box chambers) ⊆ {τ₀, τ₁, τ₂} ∧
           arrClosedFace planes R_box τ₂ ⊆ F_core) →
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ →
         ∃ f : Finset (Fin K₀.n), f.card = 3 ∧ K₀.isSimplexOf f ∧ σ ⊆ f ∧ f ⊆ V_S₀) ∧
       (∀ f : Finset (Fin K₀.n), f.card = 3 → K₀.isSimplexOf f → f ⊆ V_S₀ →
         ∃ τ ∈ K_fcore,
           (∀ v ∈ f, K₀.pos v ∈ annTriSet τ) ∧
           ∃ t_a t_b : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n,
             t_a ∈ K₀.tets ∧ t_b ∈ K₀.tets ∧ t_a ≠ t_b ∧
             f ⊆ tetFinset t_a ∧ f ⊆ tetFinset t_b ∧
             (∀ t₀ ∈ K₀.tets, f ⊆ tetFinset t₀ → t₀ = t_a ∨ t₀ = t_b) ∧
             (∀ w_a ∈ tetFinset t_a \ f, ∀ w_b ∈ tetFinset t_b \ f,
               0 < det3Vec (τ.2.1 - τ.1) (K₀.pos w_a - τ.1) (τ.2.2 - τ.1) *
                   (-det3Vec (τ.2.1 - τ.1) (K₀.pos w_b - τ.1) (τ.2.2 - τ.1))))) :=
by
  intro V_out O_sub Φ_col r₁ r₂ R_box K_fcore planes chambers F_core
    W_core K₀ V_S₀ hPoset hPlanesNe hCh_ne hCh_sub hCh_complete hW_sub_box hInt_W hF_sub_W hCarr_Kf
    hTri_rad hTri_planes hVS0_mem hVS0_rk2 hVS0_chains
  obtain ⟨hC1, hC2, _hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10,
      _hC11, _hC12, _hC13, _hC14, _hC15, _hC16, _hC17, _hC18, _hC19, hC20, hC21⟩ := hPoset
  obtain ⟨hAct_iff, hVert_inj, hVert_img, hPos_eq, _hTets_ne, hNodup_map,
      _hVert_tet, _hPos_det, _hInj_geom, _hCarr_eq, _hNewBdry, _hOldBdry, hTets_iff, _hFace_tris⟩ :=
    hC21 chambers hCh_ne hCh_sub
  have hNodup_tets : K₀.tets.Nodup := List.Nodup.of_map tetFinset hNodup_map
  have hTetFin_inj : ∀ x ∈ K₀.tets, ∀ y ∈ K₀.tets, tetFinset x = tetFinset y → x = y :=
    (List.nodup_map_iff_inj_on hNodup_tets).mp hNodup_map

  have hRel_sub_closed : ∀ τ ∈ arrRealizable planes R_box,
      arrRelInt planes R_box τ ⊆ arrClosedFace planes R_box τ := by
    intro τ hτ x hx
    rw [hC5 τ hτ x hx.1, hx.2]
    exact hC1 τ

  have hOpen_sub_closed : openCube3 R_box ⊆ closedCube3 R_box :=
    fun _ hx i => le_of_lt (hx i)

  have hSign_eq_of_eq : ∀ {x : R3} {τ : ArrSign planes.length} {i : Fin planes.length} {p : R3 × ℝ},
      arrPtSign planes x = τ → planes[i.val]'i.isLt = p → inner ℝ p.1 x = p.2 → τ i = 1 := by
    intro x τ i p hx hp heq
    rw [← hx]
    dsimp [arrPtSign]
    rw [hp]
    split_ifs with h1
    · linarith
    · rfl

  have hSign_eq_of_lt : ∀ {x : R3} {τ : ArrSign planes.length} {i : Fin planes.length} {p : R3 × ℝ},
      arrPtSign planes x = τ → planes[i.val]'i.isLt = p → inner ℝ p.1 x < p.2 → τ i = 0 := by
    intro x τ i p hx hp hlt
    rw [← hx]
    dsimp [arrPtSign]
    rw [hp]
    split_ifs with h1
    · rfl
    · exact absurd hlt h1

  have hSign_eq_of_gt : ∀ {x : R3} {τ : ArrSign planes.length} {i : Fin planes.length} {p : R3 × ℝ},
      arrPtSign planes x = τ → planes[i.val]'i.isLt = p → p.2 < inner ℝ p.1 x → τ i = 2 := by
    intro x τ i p hx hp hgt
    rw [← hx]
    dsimp [arrPtSign]
    rw [hp]
    split_ifs with h1 h2
    · linarith
    · linarith
    · rfl

  have hSign_ne_zero_of_le : ∀ {x : R3} {τ : ArrSign planes.length} {i : Fin planes.length} {p : R3 × ℝ},
      arrPtSign planes x = τ → planes[i.val]'i.isLt = p → p.2 ≤ inner ℝ p.1 x → τ i ≠ 0 := by
    intro x τ i p hx hp hle
    rw [← hx]
    dsimp [arrPtSign]
    rw [hp]
    split_ifs with h1
    · linarith
    · decide
    · decide

  have hLt_of_sign_zero : ∀ {x : R3} {τ : ArrSign planes.length} {i : Fin planes.length} {p : R3 × ℝ},
      arrPtSign planes x = τ → planes[i.val]'i.isLt = p → τ i = 0 → inner ℝ p.1 x < p.2 := by
    intro x τ i p hx hp h0
    by_contra hnot
    have hval : arrPtSign planes x i = τ i := congr_fun hx i
    dsimp [arrPtSign] at hval
    rw [hp, h0] at hval
    split_ifs at hval with h1
    · exact hnot h1
    · exact absurd hval (by decide)
    · exact absurd hval (by decide)

  have hGt_of_sign_two : ∀ {x : R3} {τ : ArrSign planes.length} {i : Fin planes.length} {p : R3 × ℝ},
      arrPtSign planes x = τ → planes[i.val]'i.isLt = p → τ i = 2 → p.2 < inner ℝ p.1 x := by
    intro x τ i p hx hp h2
    by_contra hnot
    have hle : inner ℝ p.1 x ≤ p.2 := not_lt.mp hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h0 := hSign_eq_of_lt hx hp hlt
      rw [h2] at h0
      exact absurd h0 (by decide)
    · have h1 := hSign_eq_of_eq hx hp heq
      rw [h2] at h1
      exact absurd h1 (by decide)

  have hRank2Star : ∀ τ₂ ∈ arrRealizable planes R_box,
      arrRank planes τ₂ = 2 →
      arrClosedFace planes R_box τ₂ ⊆ F_core →
      ∃ τ ∈ K_fcore,
        arrClosedFace planes R_box τ₂ ⊆ annTriSet τ ∧
        ∃ τ₃_a ∈ chambers, ∃ τ₃_b ∈ chambers,
          τ₃_a ≠ τ₃_b ∧
          arrSignLe τ₂ τ₃_a ∧ arrSignLe τ₂ τ₃_b ∧
          (∀ η₃ ∈ arrRealizable planes R_box, arrRank planes η₃ = 3 → arrSignLe τ₂ η₃ →
            η₃ = τ₃_a ∨ η₃ = τ₃_b) ∧
          0 < det3Vec (τ.2.1 - τ.1) (arrBary planes R_box τ₃_a - τ.1) (τ.2.2 - τ.1) *
              (-det3Vec (τ.2.1 - τ.1) (arrBary planes R_box τ₃_b - τ.1) (τ.2.2 - τ.1)) := by
    intro τ₂ hτ₂_real hRk2 hFace_F
    let b₂ : R3 := arrBary planes R_box τ₂
    have hb₂_rel : b₂ ∈ arrRelInt planes R_box τ₂ := (hC10 τ₂ hτ₂_real).2.2.1
    have hb₂_closed : b₂ ∈ arrClosedFace planes R_box τ₂ := hRel_sub_closed τ₂ hτ₂_real hb₂_rel
    have hb₂_F : b₂ ∈ F_core := hFace_F hb₂_closed
    have hb₂_carr : b₂ ∈ annSurfCarrier K_fcore := by rwa [hCarr_Kf]
    obtain ⟨d, hd_mem, hb₂_tri⟩ := hb₂_carr

    let h_c := csus_k0_triCarrierPlane d
    let h₀ := csus_k0_triEdgePlane0 d
    let h₁ := csus_k0_triEdgePlane1 d
    let h₂ := csus_k0_triEdgePlane2 d
    obtain ⟨hm_c, hm_0, hm_1, hm_2, hTri_eq, hDet_d⟩ := hTri_planes d hd_mem
    obtain ⟨⟨g_r, hg_r_eq⟩, hr₁_cd, hr₂_cd⟩ := hTri_rad d hd_mem

    obtain ⟨ic_val, hic_lt, hic_eq⟩ := List.mem_iff_getElem.mp hm_c
    obtain ⟨i0_val, hi0_lt, hi0_eq⟩ := List.mem_iff_getElem.mp hm_0
    obtain ⟨i1_val, hi1_lt, hi1_eq⟩ := List.mem_iff_getElem.mp hm_1
    obtain ⟨i2_val, hi2_lt, hi2_eq⟩ := List.mem_iff_getElem.mp hm_2
    let i_c : Fin planes.length := ⟨ic_val, hic_lt⟩
    let i_0 : Fin planes.length := ⟨i0_val, hi0_lt⟩
    let i_1 : Fin planes.length := ⟨i1_val, hi1_lt⟩
    let i_2 : Fin planes.length := ⟨i2_val, hi2_lt⟩
    have hp_c : planes[i_c.val]'i_c.isLt = h_c := hic_eq
    have hp_0 : planes[i_0.val]'i_0.isLt = h₀ := hi0_eq
    have hp_1 : planes[i_1.val]'i_1.isLt = h₁ := hi1_eq
    have hp_2 : planes[i_2.val]'i_2.isLt = h₂ := hi2_eq

    have hb₂_planes : inner ℝ h_c.1 b₂ = h_c.2 ∧
        h₀.2 ≤ inner ℝ h₀.1 b₂ ∧ h₁.2 ≤ inner ℝ h₁.1 b₂ ∧ h₂.2 ≤ inner ℝ h₂.1 b₂ := by
      rwa [hTri_eq] at hb₂_tri

    have hτ₂_ic : τ₂ i_c = 1 := hSign_eq_of_eq hb₂_rel.2 hp_c hb₂_planes.1
    have hτ₂_i0 : τ₂ i_0 ≠ 0 := hSign_ne_zero_of_le hb₂_rel.2 hp_0 hb₂_planes.2.1
    have hτ₂_i1 : τ₂ i_1 ≠ 0 := hSign_ne_zero_of_le hb₂_rel.2 hp_1 hb₂_planes.2.2.1
    have hτ₂_i2 : τ₂ i_2 ≠ 0 := hSign_ne_zero_of_le hb₂_rel.2 hp_2 hb₂_planes.2.2.2

    have hFace_sub_d : arrClosedFace planes R_box τ₂ ⊆ annTriSet d := by
      intro y hy
      rw [hTri_eq]
      have hyc := hy.2 i_c
      dsimp only at hyc
      rw [hp_c] at hyc
      have hy0 := (hy.2 i_0).2 hτ₂_i0
      rw [hp_0] at hy0
      have hy1 := (hy.2 i_1).2 hτ₂_i1
      rw [hp_1] at hy1
      have hy2 := (hy.2 i_2).2 hτ₂_i2
      rw [hp_2] at hy2
      have hc_le : inner ℝ h_c.1 y ≤ h_c.2 := hyc.1 (by rw [hτ₂_ic]; decide)
      have hc_ge : h_c.2 ≤ inner ℝ h_c.1 y := hyc.2 (by rw [hτ₂_ic]; decide)
      exact ⟨le_antisymm hc_le hc_ge, hy0, hy1, hy2⟩

    let ℓ : R3 →ₗ[ℝ] ℝ := (innerSL ℝ h_c.1).toLinearMap
    have hhc_ne : h_c.1 ≠ 0 := hPlanesNe h_c hm_c
    have hhc_pos : 0 < inner ℝ h_c.1 h_c.1 := real_inner_self_pos.mpr hhc_ne
    have hhc_sq_ne : inner ℝ h_c.1 h_c.1 ≠ 0 := ne_of_gt hhc_pos
    have hDir_le_ker : arrDirSubmod planes τ₂ ≤ LinearMap.ker ℓ := by
      intro v hv
      rw [LinearMap.mem_ker]
      change inner ℝ h_c.1 v = 0
      have hvi := hv i_c hτ₂_ic
      rwa [hp_c] at hvi
    have hRange_top : LinearMap.range ℓ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r
      refine ⟨(r / inner ℝ h_c.1 h_c.1) • h_c.1, ?_⟩
      change inner ℝ h_c.1 ((r / inner ℝ h_c.1 h_c.1) • h_c.1) = r
      rw [inner_smul_right]
      exact div_mul_cancel₀ r hhc_sq_ne
    have hfr_range : Module.finrank ℝ (LinearMap.range ℓ) = 1 := by
      rw [hRange_top, finrank_top, Module.finrank_self]
    have hfr_R3 : Module.finrank ℝ R3 = 3 := by simp
    have hfr_ker : Module.finrank ℝ (LinearMap.ker ℓ) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
      omega
    have hDir_eq_ker : arrDirSubmod planes τ₂ = LinearMap.ker ℓ :=
      Submodule.eq_of_le_of_finrank_eq hDir_le_ker (by
        change Module.finrank ℝ (arrDirSubmod planes τ₂) = Module.finrank ℝ (LinearMap.ker ℓ)
        rw [← arrRank, hRk2, hfr_ker])

    let c_d : R3 := (1 / 3 : ℝ) • (d.1 + d.2.1 + d.2.2)
    have hcd_tri : c_d ∈ annTriSet d := by
      have hconv : Convex ℝ (annTriSet d) := convex_convexHull ℝ _
      have hd0 : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hd1 : d.2.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hd2 : d.2.2 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hm12 : (1 / 2 : ℝ) • d.2.1 + (1 / 2 : ℝ) • d.2.2 ∈ annTriSet d :=
        hconv hd1 hd2 (by norm_num) (by norm_num) (by norm_num)
      have hcd_eq : c_d = (1 / 3 : ℝ) • d.1 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • d.2.1 + (1 / 2 : ℝ) • d.2.2) := by
        dsimp [c_d]
        ext j
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hcd_eq]
      exact hconv hd0 hm12 (by norm_num) (by norm_num) (by norm_num)
    have hcd_hc : inner ℝ h_c.1 c_d = h_c.2 := by
      have h := hcd_tri
      rw [hTri_eq] at h
      exact h.1
    have hdiff_dir : b₂ - c_d ∈ arrDirSubmod planes τ₂ := by
      rw [hDir_eq_ker, LinearMap.mem_ker]
      change inner ℝ h_c.1 (b₂ - c_d) = 0
      rw [inner_sub_right, hb₂_planes.1, hcd_hc, sub_self]

    obtain ⟨ε_arr, hε_arr_pos, hBall_arr, hDir_rel⟩ := hC9 τ₂ hτ₂_real b₂ hb₂_rel
    let s : ℝ := ε_arr / (2 * (‖b₂ - c_d‖ + 1))
    have hs_denom_pos : 0 < 2 * (‖b₂ - c_d‖ + 1) := by linarith [norm_nonneg (b₂ - c_d)]
    have hs_pos : 0 < s := div_pos hε_arr_pos hs_denom_pos
    have hs_mul : s * (2 * (‖b₂ - c_d‖ + 1)) = ε_arr :=
      div_mul_cancel₀ ε_arr (ne_of_gt hs_denom_pos)
    have hs_norm : ‖s • (b₂ - c_d)‖ < ε_arr := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      linarith [mul_nonneg (le_of_lt hs_pos) (norm_nonneg (b₂ - c_d)), hs_mul]
    let y_m : R3 := b₂ + s • (b₂ - c_d)
    have hym_rel : y_m ∈ arrRelInt planes R_box τ₂ :=
      hDir_rel (s • (b₂ - c_d)) (Submodule.smul_mem _ s hdiff_dir) hs_norm
    have hym_tri : y_m ∈ annTriSet d :=
      hFace_sub_d (hRel_sub_closed τ₂ hτ₂_real hym_rel)
    have hSub_d_F : annTriSet d ⊆ F_core := by
      rw [← hCarr_Kf]
      exact fun y hy => ⟨d, hd_mem, hy⟩
    have hym_W : y_m ∈ W_core := hF_sub_W (hSub_d_F hym_tri)
    have hb₂_W : b₂ ∈ W_core := hF_sub_W hb₂_F

    have hAff_id : (1 + s) * g_r b₂ = g_r y_m + s * g_r c_d := by
      let u : R3 := b₂ - c_d
      have hb₂_vadd : b₂ = u +ᵥ c_d := by
        dsimp [u]
        exact (sub_add_cancel b₂ c_d).symm
      have hym_vadd : y_m = ((1 + s) • u) +ᵥ c_d := by
        dsimp [y_m, u]
        rw [add_smul, one_smul]
        abel
      have hg_b : g_r b₂ = g_r.linear u + g_r c_d := by
        conv_lhs => rw [hb₂_vadd]
        rw [AffineMap.map_vadd, vadd_eq_add]
      have hg_y : g_r y_m = (1 + s) * (g_r.linear u) + g_r c_d := by
        conv_lhs => rw [hym_vadd]
        rw [AffineMap.map_vadd, LinearMap.map_smul, smul_eq_mul, vadd_eq_add]
      rw [hg_b, hg_y]
      ring

    have hg_ym_lo : r₁ ≤ g_r y_m := by
      rw [← hg_r_eq hym_tri]
      exact hym_W.2.1
    have hg_ym_hi : g_r y_m ≤ r₂ := by
      rw [← hg_r_eq hym_tri]
      exact hym_W.2.2
    have hg_cd_lo : r₁ < g_r c_d := by
      rw [← hg_r_eq hcd_tri]
      exact hr₁_cd
    have hg_cd_hi : g_r c_d < r₂ := by
      rw [← hg_r_eq hcd_tri]
      exact hr₂_cd
    have hgb₂_eq : plTorusDist (Φ_col b₂) = g_r b₂ := hg_r_eq hb₂_tri
    have hg_b₂_lo : r₁ < plTorusDist (Φ_col b₂) := by
      rw [hgb₂_eq]
      nlinarith
    have hg_b₂_hi : plTorusDist (Φ_col b₂) < r₂ := by
      rw [hgb₂_eq]
      nlinarith
    have hb₂_int : b₂ ∈ interior W_core := by
      rw [hInt_W]
      exact ⟨hb₂_W.1, hg_b₂_lo, hg_b₂_hi⟩
    have hb₂_open : b₂ ∈ openCube3 R_box := hW_sub_box hb₂_W

    obtain ⟨ε_W, hε_W_pos, hBall_W⟩ := Metric.isOpen_iff.mp isOpen_interior b₂ hb₂_int
    let ε₀ : ℝ := min ε_W ε_arr
    have hε₀_pos : 0 < ε₀ := lt_min hε_W_pos hε_arr_pos
    have hε₀_le_W : ε₀ ≤ ε_W := min_le_left _ _
    have hε₀_le_arr : ε₀ ≤ ε_arr := min_le_right _ _
    let δ : ℝ := ε₀ / (2 * (‖h_c.1‖ + 1))
    have hδ_denom_pos : 0 < 2 * (‖h_c.1‖ + 1) := by linarith [norm_nonneg h_c.1]
    have hδ_pos : 0 < δ := div_pos hε₀_pos hδ_denom_pos
    have hδ_mul : δ * (2 * (‖h_c.1‖ + 1)) = ε₀ :=
      div_mul_cancel₀ ε₀ (ne_of_gt hδ_denom_pos)
    have hδ_norm : ‖δ • h_c.1‖ < ε₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      linarith [mul_nonneg (le_of_lt hδ_pos) (norm_nonneg h_c.1), hδ_mul]

    let q_m : R3 := b₂ - δ • h_c.1
    let q_p : R3 := b₂ + δ • h_c.1
    have hdist_qm : dist q_m b₂ < ε₀ := by
      rw [dist_eq_norm]
      have hsub : q_m - b₂ = -(δ • h_c.1) := by dsimp [q_m]; abel
      rw [hsub, norm_neg]
      exact hδ_norm
    have hdist_qp : dist q_p b₂ < ε₀ := by
      rw [dist_eq_norm]
      have hsub : q_p - b₂ = δ • h_c.1 := by dsimp [q_p]; abel
      rw [hsub]
      exact hδ_norm

    have hqm_W : q_m ∈ W_core :=
      interior_subset (hBall_W (Metric.mem_ball.mpr (lt_of_lt_of_le hdist_qm hε₀_le_W)))
    have hqp_W : q_p ∈ W_core :=
      interior_subset (hBall_W (Metric.mem_ball.mpr (lt_of_lt_of_le hdist_qp hε₀_le_W)))
    have hqm_closed : q_m ∈ closedCube3 R_box := hOpen_sub_closed (hW_sub_box hqm_W)
    have hqp_closed : q_p ∈ closedCube3 R_box := hOpen_sub_closed (hW_sub_box hqp_W)

    let τ₃_a : ArrSign planes.length := arrPtSign planes q_m
    let τ₃_b : ArrSign planes.length := arrPtSign planes q_p
    obtain ⟨hτa_real, hqm_rel⟩ := hC4 q_m hqm_closed
    obtain ⟨hτb_real, hqp_rel⟩ := hC4 q_p hqp_closed
    have hLe_a : arrSignLe τ₂ τ₃_a :=
      hBall_arr q_m ⟨Metric.mem_ball.mpr (lt_of_lt_of_le hdist_qm hε₀_le_arr), hqm_closed⟩
    have hLe_b : arrSignLe τ₂ τ₃_b :=
      hBall_arr q_p ⟨Metric.mem_ball.mpr (lt_of_lt_of_le hdist_qp hε₀_le_arr), hqp_closed⟩

    have hqm_lt : inner ℝ h_c.1 q_m < h_c.2 := by
      dsimp [q_m]
      rw [inner_sub_right, inner_smul_right, hb₂_planes.1]
      nlinarith
    have hqp_gt : h_c.2 < inner ℝ h_c.1 q_p := by
      dsimp [q_p]
      rw [inner_add_right, inner_smul_right, hb₂_planes.1]
      nlinarith

    have hτa_ic : τ₃_a i_c = 0 := hSign_eq_of_lt rfl hp_c hqm_lt
    have hτb_ic : τ₃_b i_c = 2 := hSign_eq_of_gt rfl hp_c hqp_gt

    have hab_ne : τ₃_a ≠ τ₃_b := by
      intro heq
      have h := congr_fun heq i_c
      rw [hτa_ic, hτb_ic] at h
      exact absurd h (by decide)
    have hτ₂_ne_a : τ₂ ≠ τ₃_a := by
      intro heq
      have h := congr_fun heq i_c
      rw [hτ₂_ic, hτa_ic] at h
      exact absurd h (by decide)
    have hτ₂_ne_b : τ₂ ≠ τ₃_b := by
      intro heq
      have h := congr_fun heq i_c
      rw [hτ₂_ic, hτb_ic] at h
      exact absurd h (by decide)

    have hRka_gt : 2 < arrRank planes τ₃_a := by
      rw [← hRk2]
      exact hC8 τ₂ hτ₂_real τ₃_a hτa_real ⟨hLe_a, hτ₂_ne_a⟩
    have hRkb_gt : 2 < arrRank planes τ₃_b := by
      rw [← hRk2]
      exact hC8 τ₂ hτ₂_real τ₃_b hτb_real ⟨hLe_b, hτ₂_ne_b⟩
    have hRka_le : arrRank planes τ₃_a ≤ 3 := (hC7 τ₃_a hτa_real).1
    have hRkb_le : arrRank planes τ₃_b ≤ 3 := (hC7 τ₃_b hτb_real).1
    have hRka : arrRank planes τ₃_a = 3 := by omega
    have hRkb : arrRank planes τ₃_b = 3 := by omega

    have hτa_ch : τ₃_a ∈ chambers :=
      hCh_complete τ₃_a hτa_real hRka ⟨q_m, hqm_rel, hqm_W⟩
    have hτb_ch : τ₃_b ∈ chambers :=
      hCh_complete τ₃_b hτb_real hRkb ⟨q_p, hqp_rel, hqp_W⟩

    let C₃ := @Finset.filter _ (fun τ₃ : ArrSign planes.length =>
      arrRank planes τ₃ = 3 ∧ arrSignLe τ₂ τ₃)
      (Classical.decPred _) (arrRealizable planes R_box)
    have hC₃_card : C₃.card = 2 := hC20 τ₂ hτ₂_real hRk2 hb₂_open
    have ha_C₃ : τ₃_a ∈ C₃ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτa_real, hRka, hLe_a⟩
    have hb_C₃ : τ₃_b ∈ C₃ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτb_real, hRkb, hLe_b⟩
    have hSub_C₃ : ({τ₃_a, τ₃_b} : Finset (ArrSign planes.length)) ⊆ C₃ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha_C₃
      · exact hb_C₃
    have hPair_eq_C₃ : ({τ₃_a, τ₃_b} : Finset (ArrSign planes.length)) = C₃ :=
      Finset.eq_of_subset_of_card_le hSub_C₃ (by rw [hC₃_card, Finset.card_pair hab_ne])

    have hUpper_uniq : ∀ η₃ ∈ arrRealizable planes R_box,
        arrRank planes η₃ = 3 → arrSignLe τ₂ η₃ → η₃ = τ₃_a ∨ η₃ = τ₃_b := by
      intro η₃ hη_real hη_rk hη_le
      have hη_mem : η₃ ∈ C₃ :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hη_real, hη_rk, hη_le⟩
      rw [← hPair_eq_C₃] at hη_mem
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hη_mem

    have hba_rel : arrBary planes R_box τ₃_a ∈ arrRelInt planes R_box τ₃_a :=
      (hC10 τ₃_a hτa_real).2.2.1
    have hbb_rel : arrBary planes R_box τ₃_b ∈ arrRelInt planes R_box τ₃_b :=
      (hC10 τ₃_b hτb_real).2.2.1
    have hba_lt : inner ℝ h_c.1 (arrBary planes R_box τ₃_a) < h_c.2 :=
      hLt_of_sign_zero hba_rel.2 hp_c hτa_ic
    have hbb_gt : h_c.2 < inner ℝ h_c.1 (arrBary planes R_box τ₃_b) :=
      hGt_of_sign_two hbb_rel.2 hp_c hτb_ic

    have hDa_pos : 0 < det3Vec (d.2.1 - d.1) (arrBary planes R_box τ₃_a - d.1) (d.2.2 - d.1) := by
      rw [hDet_d (arrBary planes R_box τ₃_a)]
      linarith
    have hDb_pos : 0 < -det3Vec (d.2.1 - d.1) (arrBary planes R_box τ₃_b - d.1) (d.2.2 - d.1) := by
      rw [hDet_d (arrBary planes R_box τ₃_b)]
      linarith

    exact ⟨d, hd_mem, hFace_sub_d,
      τ₃_a, hτa_ch, τ₃_b, hτb_ch, hab_ne, hLe_a, hLe_b, hUpper_uniq,
      mul_pos hDa_pos hDb_pos⟩

  have hLift_act : ∀ σ : ArrSign planes.length,
      σ ∈ arrRealizable planes R_box →
      (∃ τ₃ ∈ chambers, arrSignLe σ τ₃) →
      ∃ v : Fin K₀.n, arrVertOf planes R_box chambers v = σ := by
    intro σ hσ_real hσ_ch
    have hσ_act : σ ∈ arrActiveVerts planes R_box chambers :=
      (hAct_iff σ).mpr ⟨hσ_real, hσ_ch⟩
    rw [← hVert_img] at hσ_act
    rcases Finset.mem_image.mp hσ_act with ⟨v, _, hv_eq⟩
    exact ⟨v, hv_eq⟩

  refine ⟨?_, ?_⟩
  · intro σ hσ_sd hσ_sub
    obtain ⟨τ₀, hτ₀_real, τ₁, hτ₁_real, τ₂, hτ₂_real,
        hRk0, hRk1, hRk2, hLe01, hLe12, hσ_img, hFace_F⟩ :=
      hVS0_chains σ hσ_sd hσ_sub
    obtain ⟨_d, _hd_mem, _hFace_d, τ₃_a, hτa_ch, _τ₃_b, _hτb_ch, _hab_ne, hLe23, _⟩ :=
      hRank2Star τ₂ hτ₂_real hRk2 hFace_F
    obtain ⟨hτa_real, hRka⟩ := hCh_sub τ₃_a hτa_ch

    have hLe02 : arrSignLe τ₀ τ₂ := hC2 τ₀ τ₁ τ₂ hLe01 hLe12
    have hLe03 : arrSignLe τ₀ τ₃_a := hC2 τ₀ τ₂ τ₃_a hLe02 hLe23
    have hLe13 : arrSignLe τ₁ τ₃_a := hC2 τ₁ τ₂ τ₃_a hLe12 hLe23

    obtain ⟨v₀, hv₀⟩ := hLift_act τ₀ hτ₀_real ⟨τ₃_a, hτa_ch, hLe03⟩
    obtain ⟨v₁, hv₁⟩ := hLift_act τ₁ hτ₁_real ⟨τ₃_a, hτa_ch, hLe13⟩
    obtain ⟨v₂, hv₂⟩ := hLift_act τ₂ hτ₂_real ⟨τ₃_a, hτa_ch, hLe23⟩
    obtain ⟨v₃, hv₃⟩ := hLift_act τ₃_a hτa_real ⟨τ₃_a, hτa_ch, hC1 τ₃_a⟩

    have hv01 : v₀ ≠ v₁ := by
      intro h; have hr := congr_arg (arrRank planes ∘ arrVertOf planes R_box chambers) h
      dsimp at hr; rw [hv₀, hv₁, hRk0, hRk1] at hr; omega
    have hv02 : v₀ ≠ v₂ := by
      intro h; have hr := congr_arg (arrRank planes ∘ arrVertOf planes R_box chambers) h
      dsimp at hr; rw [hv₀, hv₂, hRk0, hRk2] at hr; omega
    have hv12 : v₁ ≠ v₂ := by
      intro h; have hr := congr_arg (arrRank planes ∘ arrVertOf planes R_box chambers) h
      dsimp at hr; rw [hv₁, hv₂, hRk1, hRk2] at hr; omega
    have hv30 : v₃ ≠ v₀ := by
      intro h; have hr := congr_arg (arrRank planes ∘ arrVertOf planes R_box chambers) h
      dsimp at hr; rw [hv₃, hv₀, hRka, hRk0] at hr; omega
    have hv31 : v₃ ≠ v₁ := by
      intro h; have hr := congr_arg (arrRank planes ∘ arrVertOf planes R_box chambers) h
      dsimp at hr; rw [hv₃, hv₁, hRka, hRk1] at hr; omega
    have hv32 : v₃ ≠ v₂ := by
      intro h; have hr := congr_arg (arrRank planes ∘ arrVertOf planes R_box chambers) h
      dsimp at hr; rw [hv₃, hv₂, hRka, hRk2] at hr; omega

    let f : Finset (Fin K₀.n) := {v₀, v₁, v₂}
    have hf_card : f.card = 3 := by
      dsimp [f]
      rw [Finset.card_insert_of_notMem (by simp [hv01, hv02]),
          Finset.card_insert_of_notMem (by simp [hv12]),
          Finset.card_singleton]
    have hv3_not_f : v₃ ∉ f := by
      simp [f, hv30, hv31, hv32]
    let s : Finset (Fin K₀.n) := insert v₃ f
    have hs_card : s.card = 4 := by
      dsimp [s]
      rw [Finset.card_insert_of_notMem hv3_not_f, hf_card]
    have hFlag_a : (τ₀, τ₁, τ₂, τ₃_a) ∈ arrFlags planes R_box chambers :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ _, hτ₀_real, hτ₁_real, hτ₂_real, hτa_ch,
          hRk0, hRk1, hRk2, hRka, hLe01, hLe12, hLe23⟩
    have hs_img : s.image (arrVertOf planes R_box chambers) = {τ₀, τ₁, τ₂, τ₃_a} := by
      ext x
      simp only [s, f, Finset.image_insert, Finset.image_singleton,
        Finset.mem_insert, Finset.mem_singleton, hv₀, hv₁, hv₂, hv₃]
      tauto
    have hs_mem_map : s ∈ K₀.tets.map tetFinset :=
      (hTets_iff s).mpr ⟨hs_card, (τ₀, τ₁, τ₂, τ₃_a), hFlag_a, hs_img⟩
    rcases List.mem_map.mp hs_mem_map with ⟨t, ht_mem, ht_eq⟩

    have hf_simp : K₀.isSimplexOf f := by
      refine ⟨⟨v₀, by simp [f]⟩, t, ht_mem, ?_⟩
      rw [ht_eq]
      exact Finset.subset_insert v₃ f

    have hσ_sub_f : σ ⊆ f := by
      intro u hu
      have hu_img : arrVertOf planes R_box chambers u ∈ ({τ₀, τ₁, τ₂} : Finset (ArrSign planes.length)) :=
        hσ_img (Finset.mem_image_of_mem _ hu)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_img
      rcases hu_img with h0 | h1 | h2
      · rw [← hv₀] at h0; rw [hVert_inj h0]; simp [f]
      · rw [← hv₁] at h1; rw [hVert_inj h1]; simp [f]
      · rw [← hv₂] at h2; rw [hVert_inj h2]; simp [f]

    have hf_sub_VS0 : f ⊆ V_S₀ := by
      intro v hv
      rw [hVS0_mem v, (hPos_eq v).2]
      have hv_cases : v = v₀ ∨ v = v₁ ∨ v = v₂ := by
        simpa only [f, Finset.mem_insert, Finset.mem_singleton] using hv
      have hSub_τ₂ : ∀ η ∈ arrRealizable planes R_box, arrSignLe η τ₂ →
          arrBary planes R_box η ∈ F_core := by
        intro η hη_real hη_le
        have hb_closed : arrBary planes R_box η ∈ arrClosedFace planes R_box η :=
          hRel_sub_closed η hη_real (hC10 η hη_real).2.2.1
        exact hFace_F (((hC6 η hη_real τ₂ hτ₂_real).mpr hη_le) hb_closed)
      rcases hv_cases with rfl | rfl | rfl
      · rw [hv₀]; exact hSub_τ₂ τ₀ hτ₀_real hLe02
      · rw [hv₁]; exact hSub_τ₂ τ₁ hτ₁_real hLe12
      · rw [hv₂]; exact hSub_τ₂ τ₂ hτ₂_real (hC1 τ₂)

    exact ⟨f, hf_card, hf_simp, hσ_sub_f, hf_sub_VS0⟩

  · intro f hf_card hf_simp hf_sub
    rcases hf_simp.2 with ⟨t_star, ht_star_mem, hf_sub_star⟩
    have hstar_map : tetFinset t_star ∈ K₀.tets.map tetFinset :=
      List.mem_map_of_mem ht_star_mem
    obtain ⟨_hstar_card, F_star, hF_star_mem, hstar_img⟩ := (hTets_iff (tetFinset t_star)).mp hstar_map
    have hF_star : IsArrFlag4 planes R_box chambers F_star :=
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF_star_mem).2
    let τ₀ := F_star.1
    let τ₁ := F_star.2.1
    let τ₂ := F_star.2.2.1
    let τ₃_s := F_star.2.2.2
    obtain ⟨hτ₀_real, hτ₁_real, hτ₂_real, _hτ3s_ch,
        hRk0, hRk1, hRk2, hRk3s, hLe01, hLe12, _hLe23s⟩ := hF_star

    have hf_img_sub4 : f.image (arrVertOf planes R_box chambers) ⊆ {τ₀, τ₁, τ₂, τ₃_s} := by
      rw [← hstar_img]
      exact Finset.image_subset_image hf_sub_star
    have hf_img_sub3 : f.image (arrVertOf planes R_box chambers) ⊆ {τ₀, τ₁, τ₂} := by
      intro x hx
      have hx4 := hf_img_sub4 hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx4 ⊢
      rcases hx4 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exfalso
        rcases Finset.mem_image.mp hx with ⟨v, hv_f, hv_eq⟩
        have hv_rk_le : arrRank planes (arrVertOf planes R_box chambers v) ≤ 2 :=
          (hVS0_rk2 v (hf_sub hv_f)).1
        rw [hv_eq, hRk3s] at hv_rk_le
        omega
    have hf_img_card : (f.image (arrVertOf planes R_box chambers)).card = 3 := by
      rw [Finset.card_image_of_injective f hVert_inj, hf_card]
    have h3_card_le : ({τ₀, τ₁, τ₂} : Finset (ArrSign planes.length)).card ≤ 3 := by
      calc ({τ₀, τ₁, τ₂} : Finset (ArrSign planes.length)).card
          ≤ ({τ₁, τ₂} : Finset (ArrSign planes.length)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({τ₂} : Finset (ArrSign planes.length)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by rw [Finset.card_singleton]
    have hf_img_eq : f.image (arrVertOf planes R_box chambers) = {τ₀, τ₁, τ₂} :=
      Finset.eq_of_subset_of_card_le hf_img_sub3 (by omega)

    have hτ₂_in_img : τ₂ ∈ f.image (arrVertOf planes R_box chambers) := by
      rw [hf_img_eq]; simp
    rcases Finset.mem_image.mp hτ₂_in_img with ⟨v₂_f, hv₂_f, hv₂_eq⟩
    have hFace_F : arrClosedFace planes R_box τ₂ ⊆ F_core := by
      have h := (hVS0_rk2 v₂_f (hf_sub hv₂_f)).2
      rwa [hv₂_eq] at h

    obtain ⟨τ, hτ_mem, hFace_τ, τ₃_a, hτa_ch, τ₃_b, hτb_ch,
        hab_ne, hLe2a, hLe2b, hUpper_uniq, hDet_prod⟩ :=
      hRank2Star τ₂ hτ₂_real hRk2 hFace_F

    have hf_verts_in_τ : ∀ v ∈ f, K₀.pos v ∈ annTriSet τ := by
      intro v hv
      rw [(hPos_eq v).2]
      have hv_img : arrVertOf planes R_box chambers v ∈ ({τ₀, τ₁, τ₂} : Finset (ArrSign planes.length)) := by
        rw [← hf_img_eq]
        exact Finset.mem_image_of_mem _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_img
      have hLe02 : arrSignLe τ₀ τ₂ := hC2 τ₀ τ₁ τ₂ hLe01 hLe12
      have hSub_τ : ∀ η ∈ arrRealizable planes R_box, arrSignLe η τ₂ →
          arrBary planes R_box η ∈ annTriSet τ := by
        intro η hη_real hη_le
        have hb_closed : arrBary planes R_box η ∈ arrClosedFace planes R_box η :=
          hRel_sub_closed η hη_real (hC10 η hη_real).2.2.1
        exact hFace_τ (((hC6 η hη_real τ₂ hτ₂_real).mpr hη_le) hb_closed)
      rcases hv_img with h0 | h1 | h2
      · rw [h0]; exact hSub_τ τ₀ hτ₀_real hLe02
      · rw [h1]; exact hSub_τ τ₁ hτ₁_real hLe12
      · rw [h2]; exact hSub_τ τ₂ hτ₂_real (hC1 τ₂)

    obtain ⟨hτa_real, hRka⟩ := hCh_sub τ₃_a hτa_ch
    obtain ⟨hτb_real, hRkb⟩ := hCh_sub τ₃_b hτb_ch
    obtain ⟨u_a, hua_eq⟩ := hLift_act τ₃_a hτa_real ⟨τ₃_a, hτa_ch, hC1 τ₃_a⟩
    obtain ⟨u_b, hub_eq⟩ := hLift_act τ₃_b hτb_real ⟨τ₃_b, hτb_ch, hC1 τ₃_b⟩

    have hua_not_f : u_a ∉ f := by
      intro h_in
      have hrk := (hVS0_rk2 u_a (hf_sub h_in)).1
      rw [hua_eq, hRka] at hrk
      omega
    have hub_not_f : u_b ∉ f := by
      intro h_in
      have hrk := (hVS0_rk2 u_b (hf_sub h_in)).1
      rw [hub_eq, hRkb] at hrk
      omega
    have huab_ne : u_a ≠ u_b := by
      intro h
      apply hab_ne
      rw [← hua_eq, ← hub_eq, h]

    let s_a : Finset (Fin K₀.n) := insert u_a f
    let s_b : Finset (Fin K₀.n) := insert u_b f
    have hsa_card : s_a.card = 4 := by
      dsimp [s_a]; rw [Finset.card_insert_of_notMem hua_not_f, hf_card]
    have hsb_card : s_b.card = 4 := by
      dsimp [s_b]; rw [Finset.card_insert_of_notMem hub_not_f, hf_card]

    have hFlag_a : (τ₀, τ₁, τ₂, τ₃_a) ∈ arrFlags planes R_box chambers :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ _, hτ₀_real, hτ₁_real, hτ₂_real, hτa_ch,
          hRk0, hRk1, hRk2, hRka, hLe01, hLe12, hLe2a⟩
    have hFlag_b : (τ₀, τ₁, τ₂, τ₃_b) ∈ arrFlags planes R_box chambers :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ _, hτ₀_real, hτ₁_real, hτ₂_real, hτb_ch,
          hRk0, hRk1, hRk2, hRkb, hLe01, hLe12, hLe2b⟩

    have hsa_img : s_a.image (arrVertOf planes R_box chambers) = {τ₀, τ₁, τ₂, τ₃_a} := by
      dsimp [s_a]
      rw [Finset.image_insert, hf_img_eq, hua_eq]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hsb_img : s_b.image (arrVertOf planes R_box chambers) = {τ₀, τ₁, τ₂, τ₃_b} := by
      dsimp [s_b]
      rw [Finset.image_insert, hf_img_eq, hub_eq]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

    have hsa_map : s_a ∈ K₀.tets.map tetFinset :=
      (hTets_iff s_a).mpr ⟨hsa_card, (τ₀, τ₁, τ₂, τ₃_a), hFlag_a, hsa_img⟩
    have hsb_map : s_b ∈ K₀.tets.map tetFinset :=
      (hTets_iff s_b).mpr ⟨hsb_card, (τ₀, τ₁, τ₂, τ₃_b), hFlag_b, hsb_img⟩
    rcases List.mem_map.mp hsa_map with ⟨t_a, hta_mem, hta_eq⟩
    rcases List.mem_map.mp hsb_map with ⟨t_b, htb_mem, htb_eq⟩

    have htab_ne : t_a ≠ t_b := by
      intro heq
      have hset : s_a = s_b := by rw [← hta_eq, ← htb_eq, heq]
      have hua_sb : u_a ∈ s_b := by
        rw [← hset]
        exact Finset.mem_insert_self u_a f
      simp only [s_b, Finset.mem_insert] at hua_sb
      rcases hua_sb with h_eq | h_in
      · exact huab_ne h_eq
      · exact hua_not_f h_in

    have hf_sub_ta : f ⊆ tetFinset t_a := by
      rw [hta_eq]; exact Finset.subset_insert u_a f
    have hf_sub_tb : f ⊆ tetFinset t_b := by
      rw [htb_eq]; exact Finset.subset_insert u_b f

    have hStar_uniq : ∀ t₀ ∈ K₀.tets, f ⊆ tetFinset t₀ → t₀ = t_a ∨ t₀ = t_b := by
      intro t₀ ht₀_mem hf_sub_t₀
      have ht₀_map : tetFinset t₀ ∈ K₀.tets.map tetFinset :=
        List.mem_map_of_mem ht₀_mem
      obtain ⟨_ht₀_card, F₀, hF₀_mem, ht₀_img⟩ := (hTets_iff (tetFinset t₀)).mp ht₀_map
      have hF₀ : IsArrFlag4 planes R_box chambers F₀ :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF₀_mem).2
      let η₀ := F₀.1
      let η₁ := F₀.2.1
      let η₂ := F₀.2.2.1
      let η₃ := F₀.2.2.2
      obtain ⟨_hη₀_real, _hη₁_real, _hη₂_real, hη₃_ch,
          hηRk0, hηRk1, hηRk2, hηRk3, _hη01, _hη12, hη23⟩ := hF₀
      have hSub_η : ({τ₀, τ₁, τ₂} : Finset (ArrSign planes.length)) ⊆ {η₀, η₁, η₂, η₃} := by
        rw [← hf_img_eq, ← ht₀_img]
        exact Finset.image_subset_image hf_sub_t₀
      have hτ₀_eq : τ₀ = η₀ := by
        have hm := hSub_η (by simp : τ₀ ∈ ({τ₀, τ₁, τ₂} : Finset (ArrSign planes.length)))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact h
        · exfalso; have hr := congr_arg (arrRank planes) h; rw [hRk0, hηRk1] at hr; omega
        · exfalso; have hr := congr_arg (arrRank planes) h; rw [hRk0, hηRk2] at hr; omega
        · exfalso; have hr := congr_arg (arrRank planes) h; rw [hRk0, hηRk3] at hr; omega
      have hτ₁_eq : τ₁ = η₁ := by
        have hm := hSub_η (by simp : τ₁ ∈ ({τ₀, τ₁, τ₂} : Finset (ArrSign planes.length)))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exfalso; have hr := congr_arg (arrRank planes) h; rw [hRk1, hηRk0] at hr; omega
        · exact h
        · exfalso; have hr := congr_arg (arrRank planes) h; rw [hRk1, hηRk2] at hr; omega
        · exfalso; have hr := congr_arg (arrRank planes) h; rw [hRk1, hηRk3] at hr; omega
      have hτ₂_eq : τ₂ = η₂ := by
        have hm := hSub_η (by simp : τ₂ ∈ ({τ₀, τ₁, τ₂} : Finset (ArrSign planes.length)))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exfalso; have hr := congr_arg (arrRank planes) h; rw [hRk2, hηRk0] at hr; omega
        · exfalso; have hr := congr_arg (arrRank planes) h; rw [hRk2, hηRk1] at hr; omega
        · exact h
        · exfalso; have hr := congr_arg (arrRank planes) h; rw [hRk2, hηRk3] at hr; omega
      have hη₃_real : η₃ ∈ arrRealizable planes R_box := (hCh_sub η₃ hη₃_ch).1
      have hLe_τ₂_η₃ : arrSignLe τ₂ η₃ := by rwa [hτ₂_eq]
      rcases hUpper_uniq η₃ hη₃_real hηRk3 hLe_τ₂_η₃ with hηa | hηb
      · left
        have himg_eq : (tetFinset t₀).image (arrVertOf planes R_box chambers) =
            (tetFinset t_a).image (arrVertOf planes R_box chambers) := by
          rw [ht₀_img, hta_eq, hsa_img]
          change ({η₀, η₁, η₂, η₃} : Finset (ArrSign planes.length)) = {τ₀, τ₁, τ₂, τ₃_a}
          rw [hτ₀_eq, hτ₁_eq, hτ₂_eq, hηa]
        exact hTetFin_inj t₀ ht₀_mem t_a hta_mem (Finset.image_injective hVert_inj himg_eq)
      · right
        have himg_eq : (tetFinset t₀).image (arrVertOf planes R_box chambers) =
            (tetFinset t_b).image (arrVertOf planes R_box chambers) := by
          rw [ht₀_img, htb_eq, hsb_img]
          change ({η₀, η₁, η₂, η₃} : Finset (ArrSign planes.length)) = {τ₀, τ₁, τ₂, τ₃_b}
          rw [hτ₀_eq, hτ₁_eq, hτ₂_eq, hηb]
        exact hTetFin_inj t₀ ht₀_mem t_b htb_mem (Finset.image_injective hVert_inj himg_eq)

    have hOpp_det : ∀ w_a ∈ tetFinset t_a \ f, ∀ w_b ∈ tetFinset t_b \ f,
        0 < det3Vec (τ.2.1 - τ.1) (K₀.pos w_a - τ.1) (τ.2.2 - τ.1) *
            (-det3Vec (τ.2.1 - τ.1) (K₀.pos w_b - τ.1) (τ.2.2 - τ.1)) := by
      intro w_a hwa w_b hwb
      rw [hta_eq] at hwa
      rw [htb_eq] at hwb
      have hwa_eq : w_a = u_a := by
        rcases Finset.mem_sdiff.mp hwa with ⟨hm, hnf⟩
        simp only [s_a, Finset.mem_insert] at hm
        rcases hm with rfl | hf_in
        · rfl
        · exact absurd hf_in hnf
      have hwb_eq : w_b = u_b := by
        rcases Finset.mem_sdiff.mp hwb with ⟨hm, hnf⟩
        simp only [s_b, Finset.mem_insert] at hm
        rcases hm with rfl | hf_in
        · rfl
        · exact absurd hf_in hnf
      rw [hwa_eq, hwb_eq, (hPos_eq u_a).2, (hPos_eq u_b).2, hua_eq, hub_eq]
      exact hDet_prod

    exact ⟨τ, hτ_mem, hf_verts_in_τ,
      t_a, t_b, hta_mem, htb_mem, htab_ne, hf_sub_ta, hf_sub_tb, hStar_uniq, hOpp_det⟩


theorem csus_arr2_k0_chambers_fullness_and_d23 : (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      (∀ r₁ r₂ : ℝ, 1 / 4 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusShell r₁ r₂ ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrame c r₁ r₂ ∧
        ∀ u ∈ planarFrame c r₁ r₂, plTorusDist u = max (|u 0 - 2|) (|u 2|)) ∧
      (∀ r : ℝ, 1 / 4 ≤ r → r ≤ 1 / 2 →
        {u : R3 | u ∈ plTorusBdry r ∧ 0 ≤ u 0 ∧ u 1 = c} = planarFrameBdry c r)) →
    (∀ (p₀ p₁ p₂ : R3) (c r_c : ℝ),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      (let U := convexHull ℝ ({p₀, p₁, p₂} : Set R3)
       (∀ u ∈ U, u 1 = c) →
       ((∀ u ∈ U, u 0 ≤ 2) ∨ (∀ u ∈ U, 2 ≤ u 0)) →
       ((∀ u ∈ U, u 2 ≤ 0) ∨ (∀ u ∈ U, 0 ≤ u 2)) →
       ((∀ u ∈ U, u 0 - 2 ≤ u 2) ∨ (∀ u ∈ U, u 2 ≤ u 0 - 2)) →
       ((∀ u ∈ U, u 0 - 2 ≤ -(u 2)) ∨ (∀ u ∈ U, -(u 2) ≤ u 0 - 2)) →
       ¬ (∀ u ∈ U, max (|u 0 - 2|) (|u 2|) = r_c))) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (V_out O_sub : Set R3) (cells_W : List PolyCell3) (σ_ori : ℝ)
      (β_out β_in Φ_col : R3 → R3) (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ)
      (cells_βin cells_βout : List PolyCell3) (K K_fcore : List AnnTri3),
      IsPolyCellPartition (V_out \ O_sub) cells_W →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      ({y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ⊆
        compCoreShell V_out O_sub Φ_col r₁ r₂) →
      ∃ (planes : List (R3 × ℝ)) (chambers : Finset (ArrSign planes.length))
        (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n)),
        csus_arr2_IsArrK0Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
          cells_βin cells_βout K K_fcore planes chambers V_S₀ :=
by
  intro _hPF_eq _hPF_nonconst hArr
    V_out O_sub cells_W σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
    cells_βin cells_βout K K_fcore
    hPart_W _hInj_βout _hInj_βin hPA_Φcol _hMaps_Φcol _hInv_βout _hInv_βin
    _hc_Ioo _hδ_pos _hδ_le _hCol_out _hCol_in
    _hr₁_lo _hr₁_r₁' _hr₁'_col _hcol_r₂' _hr₂'_r₂ _hr₂_hi
    hTrim hF_sub_W
  classical
  obtain ⟨_hCont_Φ, cells_Φ, hPart_Φ, hAff_Φ⟩ := hPA_Φcol
  let A_of : PolyCell3 → (R3 →ᵃ[ℝ] R3) :=
    fun H => if hH : H ∈ cells_Φ then Classical.choose (hAff_Φ H hH) else AffineMap.id ℝ R3
  have hA_of : ∀ H ∈ cells_Φ, Set.EqOn Φ_col (A_of H) (polyCellSet H) := by
    intro H hH
    dsimp only [A_of]
    rw [dif_pos hH]
    exact Classical.choose_spec (hAff_Φ H hH)
  obtain ⟨hR_pos, hW_sub_box, _hComp_W, hReg_W, hInt_W_eq,
      _hPart_βin, _hAff_βin, _hPart_βout, _hAff_βout, _hColInv_W,
      hF_ne, _hPre_F, _hKf_ne, hOri_Kf, hCarr_Kf, _hBdry_Kf, _hChi_Kf, hTri_Kf⟩ := hTrim
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  have hW_ne : W_core.Nonempty := hF_ne.mono hF_sub_W
  have hF_sub_closed : F_core ⊆ closedCube3 R_box :=
    fun y hy i => le_of_lt (hW_sub_box (hF_sub_W hy) i)
  let planes := csus_k0_buildPlanes R_box c r₁ r₁' r₂' r₂ δ_col
    cells_W cells_Φ cells_βin cells_βout A_of K_fcore
  let chambers := csus_k0_chambers planes R_box W_core
  let V_S₀ := csus_k0_VS0 planes R_box chambers F_core

  obtain ⟨hPullback, hModel⟩ := csus_k0_model_octants_and_pullback_slabs

  obtain ⟨hGrid, hCh_ne, hCh_props, hCh_iff, hTet_in_ch, hCh_slabs,
      hK0_ne, hK0_nodup, hK0_det, hK0_inj, hK0_carr⟩ :=
    csus_k0_chambers_nonempty_and_carrier_eq
      V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
      cells_W cells_Φ cells_βin cells_βout A_of K_fcore
      hR_pos hW_sub_box hReg_W hW_ne hPart_W hPart_Φ hA_of
      (hArr planes R_box 1) hPullback
      (fun C A hEq hSlabs =>
        hModel C Φ_col A c r₁ r₁' r₂' r₂ δ_col cells_βin cells_βout hEq hSlabs)

  have hPoset : ArrPosetDiamondAndCarrierSpec planes R_box 1 :=
    hArr planes R_box 1 hGrid

  have hTriMemPlanes : ∀ p ∈ csus_k0_triPlanes K_fcore, p.1 ≠ 0 → p ∈ planes := by
    intro p hp hp_ne
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_append_right _ hp, ?_⟩)
    exact (@decide_eq_true_eq (p.1 ≠ 0) (Classical.propDecidable _)).mpr hp_ne

  have hTriAll : ∀ τ ∈ K_fcore,
      let h_c := csus_k0_triCarrierPlane τ
      let h₀ := csus_k0_triEdgePlane0 τ
      let h₁ := csus_k0_triEdgePlane1 τ
      let h₂ := csus_k0_triEdgePlane2 τ
      h_c ∈ planes ∧ h₀ ∈ planes ∧ h₁ ∈ planes ∧ h₂ ∈ planes ∧
      annTriSet τ = {y : R3 | inner ℝ h_c.1 y = h_c.2 ∧
        h₀.2 ≤ inner ℝ h₀.1 y ∧ h₁.2 ≤ inner ℝ h₁.1 y ∧ h₂.2 ≤ inner ℝ h₂.1 y} ∧
      ∀ y : R3, det3Vec (τ.2.1 - τ.1) (y - τ.1) (τ.2.2 - τ.1) = -(inner ℝ h_c.1 y - h_c.2) := by
    intro τ hτ
    obtain ⟨hc_ne, h0_ne, h1_ne, h2_ne, hSet_τ, hDet_τ⟩ :=
      csus_k0_tri_dual_basis_halfspaces τ (hOri_Kf.2.2.1 τ hτ)
    refine ⟨?_, ?_, ?_, ?_, hSet_τ, hDet_τ⟩
    · exact hTriMemPlanes _ (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) hc_ne
    · exact hTriMemPlanes _ (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) h0_ne
    · exact hTriMemPlanes _ (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) h1_ne
    · exact hTriMemPlanes _ (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) h2_ne

  have hTri4P : ∀ τ ∈ K_fcore, ∃ h_c h₀ h₁ h₂ : R3 × ℝ,
      h_c ∈ planes ∧ h₀ ∈ planes ∧ h₁ ∈ planes ∧ h₂ ∈ planes ∧
      annTriSet τ = {y : R3 | inner ℝ h_c.1 y = h_c.2 ∧
        h₀.2 ≤ inner ℝ h₀.1 y ∧ h₁.2 ≤ inner ℝ h₁.1 y ∧ h₂.2 ≤ inner ℝ h₂.1 y} := by
    intro τ hτ
    obtain ⟨hmc, hm0, hm1, hm2, hSet_τ, _⟩ := hTriAll τ hτ
    exact ⟨_, _, _, _, hmc, hm0, hm1, hm2, hSet_τ⟩

  obtain ⟨_hSurfFace, hVS0_mem, hVS0_rk2, hVS0_down, hVS0_full, hVS0_chains⟩ :=
    csus_k0_vs0_fullness_and_flag_chains
      planes R_box chambers F_core K_fcore
      hPoset hCh_ne
      (fun τ hτ => ⟨(hCh_props τ hτ).1, (hCh_props τ hτ).2.1⟩)
      hF_sub_closed hOri_Kf hCarr_Kf
      (fun τ hτ =>
        let h := hTriAll τ hτ
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)

  obtain ⟨hVS0_pure2, hD23⟩ :=
    csus_k0_rank2_interior_and_d23_star_tets
      V_out O_sub Φ_col r₁ r₂ R_box K_fcore planes chambers F_core
      hPoset hGrid.2.2.1 hCh_ne
      (fun τ hτ => ⟨(hCh_props τ hτ).1, (hCh_props τ hτ).2.1⟩)
      hCh_iff hW_sub_box hInt_W_eq hF_sub_W hCarr_Kf
      (fun d hd =>
        let h := hTri_Kf d hd
        ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩)
      hTriAll hVS0_mem hVS0_rk2 hVS0_chains

  exact ⟨planes, chambers, V_S₀,
    hGrid, hTri4P, hCh_ne, hCh_props, hCh_iff, hTet_in_ch, hCh_slabs,
    hK0_ne, hK0_nodup, hK0_det, hK0_inj, hK0_carr,
    hVS0_mem, hVS0_rk2, hVS0_down, hVS0_pure2, hVS0_full, hD23⟩


theorem csus_arr2_sd1_carrier_tetcell_and_theta : ∀ (W_core F_core : Set R3) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n)),
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      ({y : R3 | y ∈ F_core ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} ⊆
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}) →
      ({y : R3 | y ∈ F_core ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} ⊆
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c}) →
      K₀.tets ≠ [] →
      (K₀.tets.map tetFinset).Nodup →
      (∀ t ∈ K₀.tets, 0 < det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
        (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1)) →
      Set.InjOn K₀.geomMap K₀.carrier →
      K₀.geomMap '' K₀.carrier = W_core →
      (∀ v : Fin K₀.n, v ∈ V_S₀ ↔ K₀.pos v ∈ F_core) →
      (∀ w ∈ K₀.carrier, K₀.geomMap w ∈ F_core ↔ ∀ v : Fin K₀.n, 0 < w v → v ∈ V_S₀) →
      (∀ t₀ ∈ K₀.tets, ∃ C : Set R3,
        Convex ℝ C ∧
        (∀ v ∈ tetFinset t₀, K₀.pos v ∈ C) ∧
        (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A C) ∧
        (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r C) ∧
        ((∀ y ∈ C, (Φ_col y) 0 ≤ 0) ∨
         (∀ y ∈ C, 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
         (∀ y ∈ C, 1 ≤ (Φ_col y) 0)) ∧
        ((∀ y ∈ C, (Φ_col y) 1 ≤ c) ∨ (∀ y ∈ C, c ≤ (Φ_col y) 1)) ∧
        (∀ r_cut ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col,
          (∀ y ∈ C, plTorusDist (Φ_col y) ≤ r_cut) ∨
          (∀ y ∈ C, r_cut ≤ plTorusDist (Φ_col y))) ∧
        ((∀ y ∈ C, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
         (∀ y ∈ C, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
        ((∀ y ∈ C, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
         (∀ y ∈ C, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
        (∀ H ∈ cells_βin, ∀ h ∈ H,
          (∀ y ∈ C, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
          (∀ y ∈ C, h.2 ≤ inner ℝ h.1 (Φ_col y))) ∧
        (∀ H ∈ cells_βout, ∀ h ∈ H,
          (∀ y ∈ C, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
          (∀ y ∈ C, h.2 ≤ inner ℝ h.1 (Φ_col y)))) →
      (let K₁ := sdCombMan K₀
       let V_S₁ := csus_VS1 K₀ V_S₀
       K₁.tets ≠ [] ∧
       (K₁.tets.map tetFinset).Nodup ∧
       (∀ t₁ ∈ K₁.tets, 0 < det3Vec (K₁.pos t₁.2.1 - K₁.pos t₁.1)
         (K₁.pos t₁.2.2.1 - K₁.pos t₁.1) (K₁.pos t₁.2.2.2 - K₁.pos t₁.1)) ∧
       Set.InjOn K₁.geomMap K₁.carrier ∧
       K₁.geomMap '' K₁.carrier = W_core ∧
       (∀ w ∈ K₀.carrier, sdPsi K₀ w ∈ K₁.carrier ∧ K₁.geomMap (sdPsi K₀ w) = K₀.geomMap w) ∧
       (∀ u : Fin K₁.n, u ∈ V_S₁ ↔ K₁.pos u ∈ F_core) ∧
       (∀ w ∈ K₁.carrier, K₁.geomMap w ∈ F_core ↔ ∀ u : Fin K₁.n, 0 < w u → u ∈ V_S₁) ∧
       (∀ u ∈ V_S₁,
         let z := K₁.pos u
         (plTorusDist (Φ_col z) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col z)) →
         3 / 2 ≤ (Φ_col z) 0 ∧ (Φ_col z) 1 = c) ∧
       (∀ t₁ ∈ K₁.tets,
         let T : Tet3 := (K₁.pos t₁.1, K₁.pos t₁.2.1, K₁.pos t₁.2.2.1, K₁.pos t₁.2.2.2)
         (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (polyCellSet (tetCell T))) ∧
         (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (polyCellSet (tetCell T))) ∧
         (∃ g_th : R3 →ᵃ[ℝ] ℝ, Set.EqOn (csus_theta Φ_col r₁' r₂' δ_col) g_th (polyCellSet (tetCell T)) ∧
           ∀ y₁ ∈ polyCellSet (tetCell T), ∀ y₂ ∈ polyCellSet (tetCell T),
             |g_th y₁ - g_th y₂| ≤ 1 / 5) ∧
         ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 ≤ 0) ∨
          (∀ y ∈ polyCellSet (tetCell T), 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
          (∀ y ∈ polyCellSet (tetCell T), 1 ≤ (Φ_col y) 0)) ∧
         ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 1 ≤ c) ∨
          (∀ y ∈ polyCellSet (tetCell T), c ≤ (Φ_col y) 1)) ∧
         (∀ r_cut ∈ ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
                      csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ),
           (∀ y ∈ polyCellSet (tetCell T), plTorusDist (Φ_col y) ≤ r_cut) ∨
           (∀ y ∈ polyCellSet (tetCell T), r_cut ≤ plTorusDist (Φ_col y))) ∧
         ((∀ y ∈ polyCellSet (tetCell T), plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col) →
           (((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
             (∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
            ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
             (∀ y ∈ polyCellSet (tetCell T), -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
            ∀ H ∈ cells_βin, ∀ h ∈ H,
             (∀ y ∈ polyCellSet (tetCell T), inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
             (∀ y ∈ polyCellSet (tetCell T), h.2 ≤ inner ℝ h.1 (Φ_col y)))) ∧
         ((∀ y ∈ polyCellSet (tetCell T), csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y)) →
           (((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
             (∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
            ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
             (∀ y ∈ polyCellSet (tetCell T), -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
            ∀ H ∈ cells_βout, ∀ h ∈ H,
             (∀ y ∈ polyCellSet (tetCell T), inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
             (∀ y ∈ polyCellSet (tetCell T), h.2 ≤ inner ℝ h.1 (Φ_col y)))))) :=
by
  intro W_core F_core β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ cells_βin cells_βout K₀ V_S₀
    hc hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hInv_βout hInv_βin hF_col_out hF_col_in
    hK0_ne hK0_nodup hK0_det hK0_inj hK0_carr _hVS0_mem hVS0_full hTetC

  have hPillars12 :
      (sdCombMan K₀).tets ≠ [] ∧
      ((sdCombMan K₀).tets.map tetFinset).Nodup ∧
      (∀ t₁ ∈ (sdCombMan K₀).tets,
        0 < det3Vec ((sdCombMan K₀).pos t₁.2.1 - (sdCombMan K₀).pos t₁.1)
          ((sdCombMan K₀).pos t₁.2.2.1 - (sdCombMan K₀).pos t₁.1)
          ((sdCombMan K₀).pos t₁.2.2.2 - (sdCombMan K₀).pos t₁.1)) ∧
      (∀ t₁ ∈ sdTets K₀, ∃ t₀ ∈ K₀.tets,
        ∀ C : Set R3, Convex ℝ C → (∀ v ∈ tetFinset t₀, K₀.pos v ∈ C) →
          ∀ u ∈ tetFinset t₁, (sdCombMan K₀).pos u ∈ C) ∧
      Set.InjOn (sdCombMan K₀).geomMap (sdCombMan K₀).carrier ∧
      (sdCombMan K₀).geomMap '' (sdCombMan K₀).carrier = W_core ∧
      (∀ w ∈ K₀.carrier,
        sdPsi K₀ w ∈ (sdCombMan K₀).carrier ∧
        (sdCombMan K₀).geomMap (sdPsi K₀ w) = K₀.geomMap w) ∧
      (∀ u : Fin (sdCombMan K₀).n, u ∈ csus_VS1 K₀ V_S₀ ↔ (sdCombMan K₀).pos u ∈ F_core) ∧
      (∀ w ∈ (sdCombMan K₀).carrier,
        (sdCombMan K₀).geomMap w ∈ F_core ↔
          ∀ u : Fin (sdCombMan K₀).n, 0 < w u → u ∈ csus_VS1 K₀ V_S₀) := by
    clear hc hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hInv_βout hInv_βin hF_col_out hF_col_in _hVS0_mem hTetC
      β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ cells_βin cells_βout

    let L24 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool) :=
      [(0, 1, 2, 3, false), (0, 2, 3, 1, false), (0, 3, 1, 2, false),
       (1, 0, 3, 2, false), (1, 2, 0, 3, false), (1, 3, 2, 0, false),
       (2, 0, 1, 3, false), (2, 1, 3, 0, false), (2, 3, 0, 1, false),
       (3, 0, 2, 1, false), (3, 1, 0, 2, false), (3, 2, 1, 0, false),
       (0, 1, 3, 2, true),  (0, 3, 2, 1, true),  (0, 2, 1, 3, true),
       (1, 0, 2, 3, true),  (1, 3, 0, 2, true),  (1, 2, 3, 0, true),
       (2, 0, 3, 1, true),  (2, 3, 1, 0, true),  (2, 1, 0, 3, true),
       (3, 0, 1, 2, true),  (3, 2, 0, 1, true),  (3, 1, 2, 0, true)]
    have hL24_ne : L24 ≠ [] := by decide
    have hL24_dist : ∀ p ∈ L24,
        p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2.1 ∧
        p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2.1 ∧ p.2.2.1 ≠ p.2.2.2.1 := by decide
    have hL24_univ : ∀ p ∈ L24, ∀ i : Fin 4,
        i = p.1 ∨ i = p.2.1 ∨ i = p.2.2.1 ∨ i = p.2.2.2.1 := by decide
    have hL24_nodup : (L24.map (fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.1))).Nodup := by decide
    have hL24_surj_bool :
        (List.finRange 4).all (fun i₀ =>
          (List.finRange 4).all (fun i₁ =>
            (List.finRange 4).all (fun i₂ =>
              (List.finRange 4).all (fun i₃ =>
                (i₀ == i₁) || (i₀ == i₂) || (i₀ == i₃) ||
                (i₁ == i₂) || (i₁ == i₃) || (i₂ == i₃) ||
                L24.any (fun p =>
                  (p.1 == i₀) && (p.2.1 == i₁) &&
                  (p.2.2.1 == i₂) && (p.2.2.2.1 == i₃)))))) = true := by decide
    have hL24_surj : ∀ i₀ i₁ i₂ i₃ : Fin 4,
        i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        ∃ p ∈ L24, p.1 = i₀ ∧ p.2.1 = i₁ ∧ p.2.2.1 = i₂ ∧ p.2.2.2.1 = i₃ := by
      intro i₀ i₁ i₂ i₃ h01 h02 h03 h12 h13 h23
      have b0 := (List.all_eq_true.mp hL24_surj_bool) i₀ (List.mem_finRange i₀)
      have b1 := (List.all_eq_true.mp b0) i₁ (List.mem_finRange i₁)
      have b2 := (List.all_eq_true.mp b1) i₂ (List.mem_finRange i₂)
      have b3 := (List.all_eq_true.mp b2) i₃ (List.mem_finRange i₃)
      simp only [Bool.or_eq_true, beq_iff_eq, h01, h02, h03, h12, h13, h23, or_false, false_or,
        List.any_eq_true, Bool.and_eq_true] at b3
      obtain ⟨p, hp, ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩⟩ := b3
      exact ⟨p, hp, e0, e1, e2, e3⟩

    let v4 : (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → Fin 4 → Fin K₀.n :=
      fun t i => match i.val with
        | 0 => t.1
        | 1 => t.2.1
        | 2 => t.2.2.1
        | _ => t.2.2.2
    let emitEntry : (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) → (ht : t ∈ K₀.tets) →
        (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool) →
        (Fin (sdVertCard K₀) × Fin (sdVertCard K₀) × Fin (sdVertCard K₀) × Fin (sdVertCard K₀)) :=
      fun t ht p =>
        let x₀ := v4 t p.1
        let x₁ := v4 t p.2.1
        let x₂ := v4 t p.2.2.1
        let x₃ := v4 t p.2.2.2.1
        let mk := sdMkInTet K₀ t ht
        if p.2.2.2.2 then
          (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂, x₃}, mk {x₀, x₁, x₂})
        else
          (mk {x₀}, mk {x₀, x₁}, mk {x₀, x₁, x₂}, mk {x₀, x₁, x₂, x₃})
    have hEmitEq : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets),
        sdTetEmit K₀ t ht = L24.map (emitEntry t ht) := fun _ _ => rfl

    have hv4_mem_iff : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (v : Fin K₀.n),
        v ∈ tetFinset t ↔ ∃ i : Fin 4, v = v4 t i := by
      intro t v
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [v4]

    have hv4_perm_set : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n)
        (i₀ i₁ i₂ i₃ : Fin 4),
        (∀ i : Fin 4, i = i₀ ∨ i = i₁ ∨ i = i₂ ∨ i = i₃) →
        ({v4 t i₀, v4 t i₁, v4 t i₂, v4 t i₃} : Finset (Fin K₀.n)) = tetFinset t := by
      intro t i₀ i₁ i₂ i₃ hAll
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton, hv4_mem_iff]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨i₀, rfl⟩
        · exact ⟨i₁, rfl⟩
        · exact ⟨i₂, rfl⟩
        · exact ⟨i₃, rfl⟩
      · rintro ⟨i, rfl⟩
        rcases hAll i with rfl | rfl | rfl | rfl <;> tauto

    have hDetDeg : ∀ (Q₀ Q₁ Q₂ Q₃ : R3),
        (Q₀ = Q₁ ∨ Q₀ = Q₂ ∨ Q₀ = Q₃ ∨ Q₁ = Q₂ ∨ Q₁ = Q₃ ∨ Q₂ = Q₃) →
        det3Vec (Q₁ - Q₀) (Q₂ - Q₀) (Q₃ - Q₀) = 0 := by
      rintro Q₀ Q₁ Q₂ Q₃ (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        { dsimp only [det3Vec]; simp only [PiLp.sub_apply]; ring }

    have hv4_inj : ∀ t ∈ K₀.tets, Function.Injective (v4 t) := by
      intro t ht i j hij
      by_contra hne
      have hpos := hK0_det t ht
      have hEqP : K₀.pos (v4 t i) = K₀.pos (v4 t j) := congrArg K₀.pos hij
      have hZero : det3Vec (K₀.pos t.2.1 - K₀.pos t.1)
          (K₀.pos t.2.2.1 - K₀.pos t.1) (K₀.pos t.2.2.2 - K₀.pos t.1) = 0 := by
        apply hDetDeg
        fin_cases i <;> fin_cases j
        · exact absurd rfl hne
        · left; exact hEqP
        · right; left; exact hEqP
        · right; right; left; exact hEqP
        · left; exact hEqP.symm
        · exact absurd rfl hne
        · right; right; right; left; exact hEqP
        · right; right; right; right; left; exact hEqP
        · right; left; exact hEqP.symm
        · right; right; right; left; exact hEqP.symm
        · exact absurd rfl hne
        · right; right; right; right; right; exact hEqP
        · right; right; left; exact hEqP.symm
        · right; right; right; right; left; exact hEqP.symm
        · right; right; right; right; right; exact hEqP.symm
        · exact absurd rfl hne
      linarith

    have hSimpInj : Function.Injective (sdSimplexDef K₀) := by
      intro u₁ u₂ h
      exact (sdVertEquiv K₀).symm.injective (Subtype.ext h)

    have hSimpProps : ∀ u : Fin (sdVertCard K₀),
        (sdSimplexDef K₀ u).Nonempty ∧ ∃ t ∈ K₀.tets, sdSimplexDef K₀ u ⊆ tetFinset t :=
      fun u => (Finset.mem_filter.mp ((sdVertEquiv K₀).symm u).2).2

    have hMkSpec : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
        (s : Finset (Fin K₀.n)), s.Nonempty → s ⊆ tetFinset t →
        sdSimplexDef K₀ (sdMkInTet K₀ t ht s) = s := by
      intro t ht s hs_ne hs_sub
      have hs_mem : s ∈ sdVertFinset K₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_ne, t, ht, hs_sub⟩
      unfold sdMkInTet sdSimplexDef
      rw [dif_pos hs_mem, Equiv.symm_apply_apply]

    have hGeomBary : ∀ s : Finset (Fin K₀.n),
        K₀.geomMap (simpBarycenter K₀.n s) =
          ∑ v ∈ s, ((1 : ℝ) / (s.card : ℝ)) • K₀.pos v := by
      intro s
      unfold CombMan3.geomMap simpBarycenter
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · refine Finset.sum_congr rfl fun v hv => ?_
        rw [if_pos hv]
      · intro v _ hv
        rw [if_neg hv, zero_smul]

    have hCard2 : ∀ {x₀ x₁ : Fin K₀.n}, x₀ ≠ x₁ →
        ({x₀, x₁} : Finset (Fin K₀.n)).card = 2 := by
      intro x₀ x₁ h01
      rw [Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]

    have hCard3 : ∀ {x₀ x₁ x₂ : Fin K₀.n}, x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ →
        ({x₀, x₁, x₂} : Finset (Fin K₀.n)).card = 3 := by
      intro x₀ x₁ x₂ h01 h02 h12
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), hCard2 h12]

    have hCard4 : ∀ {x₀ x₁ x₂ x₃ : Fin K₀.n},
        x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)).card = 4 := by
      intro x₀ x₁ x₂ x₃ h01 h02 h03 h12 h13 h23
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]), hCard3 h12 h13 h23]

    have hChainVerts : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
        (x₀ x₁ x₂ x₃ : Fin K₀.n),
        x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t →
        let mk := sdMkInTet K₀ t ht
        let u₁ := mk {x₀}; let u₂ := mk {x₀, x₁}; let u₃ := mk {x₀, x₁, x₂}; let u₄ := mk {x₀, x₁, x₂, x₃}
        sdSimplexDef K₀ u₁ = {x₀} ∧
        sdSimplexDef K₀ u₂ = {x₀, x₁} ∧
        sdSimplexDef K₀ u₃ = {x₀, x₁, x₂} ∧
        sdSimplexDef K₀ u₄ = {x₀, x₁, x₂, x₃} ∧
        u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₁ ≠ u₄ ∧ u₂ ≠ u₃ ∧ u₂ ≠ u₄ ∧ u₃ ≠ u₄ := by
      intro t ht x₀ x₁ x₂ x₃ hx01 hx02 hx03 hx12 hx13 hx23 hSet
      have hSub : ∀ {s : Finset (Fin K₀.n)}, s ⊆ {x₀, x₁, x₂, x₃} → s ⊆ tetFinset t :=
        fun hs => hSet ▸ hs
      have hS1 : sdSimplexDef K₀ (sdMkInTet K₀ t ht {x₀}) = {x₀} :=
        hMkSpec t ht {x₀} (Finset.singleton_nonempty _) (hSub (by intro v hv; simp at hv ⊢; left; exact hv))
      have hS2 : sdSimplexDef K₀ (sdMkInTet K₀ t ht {x₀, x₁}) = {x₀, x₁} :=
        hMkSpec t ht {x₀, x₁} ⟨x₀, by simp⟩ (hSub (by intro v hv; simp at hv ⊢; tauto))
      have hS3 : sdSimplexDef K₀ (sdMkInTet K₀ t ht {x₀, x₁, x₂}) = {x₀, x₁, x₂} :=
        hMkSpec t ht {x₀, x₁, x₂} ⟨x₀, by simp⟩ (hSub (by intro v hv; simp at hv ⊢; tauto))
      have hS4 : sdSimplexDef K₀ (sdMkInTet K₀ t ht {x₀, x₁, x₂, x₃}) = {x₀, x₁, x₂, x₃} :=
        hMkSpec t ht {x₀, x₁, x₂, x₃} ⟨x₀, by simp⟩ (hSub Finset.Subset.rfl)
      have hc1 : ({x₀} : Finset (Fin K₀.n)).card = 1 := Finset.card_singleton x₀
      have hc2 := hCard2 hx01
      have hc3 := hCard3 hx01 hx02 hx12
      have hc4 := hCard4 hx01 hx02 hx03 hx12 hx13 hx23
      refine ⟨hS1, hS2, hS3, hS4, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        { intro hEq
          have hc := congrArg (fun u => (sdSimplexDef K₀ u).card) hEq
          simp only [hS1, hS2, hS3, hS4, hc1, hc2, hc3, hc4] at hc
          omega }

    have hK1_ne : (sdCombMan K₀).tets ≠ [] := by
      change sdTets K₀ ≠ []
      obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil K₀.tets hK0_ne
      intro hEmpty
      have hMemEmit : emitEntry t₀ ht₀ (L24.head hL24_ne) ∈ sdTetEmit K₀ t₀ ht₀ := by
        rw [hEmitEq]
        exact List.mem_map_of_mem (List.head_mem hL24_ne)
      have hMemAll : emitEntry t₀ ht₀ (L24.head hL24_ne) ∈ sdTets K₀ :=
        List.mem_flatMap.mpr ⟨⟨t₀, ht₀⟩, List.mem_attach _ _, hMemEmit⟩
      rw [hEmpty] at hMemAll
      exact List.not_mem_nil hMemAll

    have hDetChainEv : ∀ (Q₀ Q₁ Q₂ Q₃ : R3),
        let q₀ := ((1 : ℝ) / (1 : ℝ)) • Q₀
        let q₁ := ((1 : ℝ) / (2 : ℝ)) • Q₀ + ((1 : ℝ) / (2 : ℝ)) • Q₁
        let q₂ := ((1 : ℝ) / (3 : ℝ)) • Q₀ + (((1 : ℝ) / (3 : ℝ)) • Q₁ + ((1 : ℝ) / (3 : ℝ)) • Q₂)
        let q₃ := ((1 : ℝ) / (4 : ℝ)) • Q₀ +
          (((1 : ℝ) / (4 : ℝ)) • Q₁ + (((1 : ℝ) / (4 : ℝ)) • Q₂ + ((1 : ℝ) / (4 : ℝ)) • Q₃))
        det3Vec (q₁ - q₀) (q₂ - q₀) (q₃ - q₀) =
          (1 / 24 : ℝ) * det3Vec (Q₁ - Q₀) (Q₂ - Q₀) (Q₃ - Q₀) := by
      intro Q₀ Q₁ Q₂ Q₃
      dsimp only [det3Vec]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

    have hDetChainOd : ∀ (Q₀ Q₁ Q₂ Q₃ : R3),
        let q₀ := ((1 : ℝ) / (1 : ℝ)) • Q₀
        let q₁ := ((1 : ℝ) / (2 : ℝ)) • Q₀ + ((1 : ℝ) / (2 : ℝ)) • Q₁
        let q₂ := ((1 : ℝ) / (3 : ℝ)) • Q₀ + (((1 : ℝ) / (3 : ℝ)) • Q₁ + ((1 : ℝ) / (3 : ℝ)) • Q₂)
        let q₃ := ((1 : ℝ) / (4 : ℝ)) • Q₀ +
          (((1 : ℝ) / (4 : ℝ)) • Q₁ + (((1 : ℝ) / (4 : ℝ)) • Q₂ + ((1 : ℝ) / (4 : ℝ)) • Q₃))
        det3Vec (q₁ - q₀) (q₃ - q₀) (q₂ - q₀) =
          -(1 / 24 : ℝ) * det3Vec (Q₁ - Q₀) (Q₂ - Q₀) (Q₃ - Q₀) := by
      intro Q₀ Q₁ Q₂ Q₃
      dsimp only [det3Vec]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

    have hDetPerm24 : ∀ (P : Fin 4 → R3) (p : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool),
        p ∈ L24 →
        det3Vec (P p.2.1 - P p.1) (P p.2.2.1 - P p.1) (P p.2.2.2.1 - P p.1) =
          (if p.2.2.2.2 then (-1 : ℝ) else 1) * det3Vec (P 1 - P 0) (P 2 - P 0) (P 3 - P 0) := by
      intro P p hp
      simp only [L24, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        { dsimp only [det3Vec]
          simp only [PiLp.sub_apply, Bool.false_eq_true, ↓reduceIte]
          ring }

    have hK1_det : ∀ t₁ ∈ (sdCombMan K₀).tets,
        0 < det3Vec ((sdCombMan K₀).pos t₁.2.1 - (sdCombMan K₀).pos t₁.1)
          ((sdCombMan K₀).pos t₁.2.2.1 - (sdCombMan K₀).pos t₁.1)
          ((sdCombMan K₀).pos t₁.2.2.2 - (sdCombMan K₀).pos t₁.1) := by
      intro t₁ ht₁
      obtain ⟨⟨t, ht⟩, _, ht₁_emit⟩ := List.mem_flatMap.mp ht₁
      dsimp only at ht₁_emit
      rw [hEmitEq t ht] at ht₁_emit
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht₁_emit
      have hInj := hv4_inj t ht
      obtain ⟨d01, d02, d03, d12, d13, d23⟩ := hL24_dist p hp
      let x₀ := v4 t p.1; let x₁ := v4 t p.2.1; let x₂ := v4 t p.2.2.1; let x₃ := v4 t p.2.2.2.1
      have hx01 : x₀ ≠ x₁ := hInj.ne d01
      have hx02 : x₀ ≠ x₂ := hInj.ne d02
      have hx03 : x₀ ≠ x₃ := hInj.ne d03
      have hx12 : x₁ ≠ x₂ := hInj.ne d12
      have hx13 : x₁ ≠ x₃ := hInj.ne d13
      have hx23 : x₂ ≠ x₃ := hInj.ne d23
      have hxSet := hv4_perm_set t p.1 p.2.1 p.2.2.1 p.2.2.2.1 (hL24_univ p hp)
      obtain ⟨hS1, hS2, hS3, hS4, _⟩ :=
        hChainVerts t ht x₀ x₁ x₂ x₃ hx01 hx02 hx03 hx12 hx13 hx23 hxSet
      let mk := sdMkInTet K₀ t ht
      have hPos1 : (sdCombMan K₀).pos (mk {x₀}) = ((1 : ℝ) / (1 : ℝ)) • K₀.pos x₀ := by
        change K₀.geomMap (simpBarycenter K₀.n (sdSimplexDef K₀ (mk {x₀}))) = _
        rw [hS1, hGeomBary, Finset.card_singleton, Finset.sum_singleton, Nat.cast_one]
      have hPos2 : (sdCombMan K₀).pos (mk {x₀, x₁}) =
          ((1 : ℝ) / (2 : ℝ)) • K₀.pos x₀ + ((1 : ℝ) / (2 : ℝ)) • K₀.pos x₁ := by
        change K₀.geomMap (simpBarycenter K₀.n (sdSimplexDef K₀ (mk {x₀, x₁}))) = _
        rw [hS2, hGeomBary, hCard2 hx01, Finset.sum_insert (by simp [hx01]), Finset.sum_singleton]
        norm_num
      have hPos3 : (sdCombMan K₀).pos (mk {x₀, x₁, x₂}) =
          ((1 : ℝ) / (3 : ℝ)) • K₀.pos x₀ +
            (((1 : ℝ) / (3 : ℝ)) • K₀.pos x₁ + ((1 : ℝ) / (3 : ℝ)) • K₀.pos x₂) := by
        change K₀.geomMap (simpBarycenter K₀.n (sdSimplexDef K₀ (mk {x₀, x₁, x₂}))) = _
        rw [hS3, hGeomBary, hCard3 hx01 hx02 hx12,
          Finset.sum_insert (by simp [hx01, hx02]),
          Finset.sum_insert (by simp [hx12]), Finset.sum_singleton]
        norm_num
      have hPos4 : (sdCombMan K₀).pos (mk {x₀, x₁, x₂, x₃}) =
          ((1 : ℝ) / (4 : ℝ)) • K₀.pos x₀ + (((1 : ℝ) / (4 : ℝ)) • K₀.pos x₁ +
            (((1 : ℝ) / (4 : ℝ)) • K₀.pos x₂ + ((1 : ℝ) / (4 : ℝ)) • K₀.pos x₃)) := by
        change K₀.geomMap (simpBarycenter K₀.n (sdSimplexDef K₀ (mk {x₀, x₁, x₂, x₃}))) = _
        rw [hS4, hGeomBary, hCard4 hx01 hx02 hx03 hx12 hx13 hx23,
          Finset.sum_insert (by simp [hx01, hx02, hx03]),
          Finset.sum_insert (by simp [hx12, hx13]),
          Finset.sum_insert (by simp [hx23]), Finset.sum_singleton]
        norm_num
      have hPerm := hDetPerm24 (fun i => K₀.pos (v4 t i)) p hp
      have hD0_pos : 0 < det3Vec (K₀.pos (v4 t 1) - K₀.pos (v4 t 0))
          (K₀.pos (v4 t 2) - K₀.pos (v4 t 0)) (K₀.pos (v4 t 3) - K₀.pos (v4 t 0)) := hK0_det t ht
      dsimp only [emitEntry]
      cases hb : p.2.2.2.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hPos1, hPos2, hPos3, hPos4, hDetChainEv]
        dsimp only [x₀, x₁, x₂, x₃]
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hPerm
        linarith
      · simp only [↓reduceIte]
        rw [hPos1, hPos2, hPos3, hPos4, hDetChainOd]
        dsimp only [x₀, x₁, x₂, x₃]
        simp only [hb, ↓reduceIte] at hPerm
        linarith

    have hEmitFinset : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
        (p : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool),
        tetFinset (emitEntry t ht p) =
          ({sdMkInTet K₀ t ht {v4 t p.1},
            sdMkInTet K₀ t ht {v4 t p.1, v4 t p.2.1},
            sdMkInTet K₀ t ht {v4 t p.1, v4 t p.2.1, v4 t p.2.2.1},
            sdMkInTet K₀ t ht {v4 t p.1, v4 t p.2.1, v4 t p.2.2.1, v4 t p.2.2.2.1}} :
            Finset (Fin (sdVertCard K₀))) := by
      intro t ht p
      dsimp only [emitEntry]
      cases p.2.2.2.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rfl
      · simp only [↓reduceIte]
        ext u
        simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]
        tauto

    have hEmitVertSub : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
        (t₁ : Fin (sdVertCard K₀) × Fin (sdVertCard K₀) × Fin (sdVertCard K₀) × Fin (sdVertCard K₀)),
        t₁ ∈ sdTetEmit K₀ t ht →
        ∀ u ∈ tetFinset t₁, sdSimplexDef K₀ u ⊆ tetFinset t := by
      intro t ht t₁ ht₁ u hu
      rw [hEmitEq t ht] at ht₁
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht₁
      rw [hEmitFinset t ht p] at hu
      have hInj := hv4_inj t ht
      obtain ⟨d01, d02, d03, d12, d13, d23⟩ := hL24_dist p hp
      have hxSet := hv4_perm_set t p.1 p.2.1 p.2.2.1 p.2.2.2.1 (hL24_univ p hp)
      obtain ⟨hS1, hS2, hS3, hS4, _⟩ := hChainVerts t ht
        (v4 t p.1) (v4 t p.2.1) (v4 t p.2.2.1) (v4 t p.2.2.2.1)
        (hInj.ne d01) (hInj.ne d02) (hInj.ne d03) (hInj.ne d12) (hInj.ne d13) (hInj.ne d23) hxSet
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · rw [hS1, ← hxSet]; intro v hv; simp at hv ⊢; left; exact hv
      · rw [hS2, ← hxSet]; intro v hv; simp at hv ⊢; tauto
      · rw [hS3, ← hxSet]; intro v hv; simp at hv ⊢; tauto
      · rw [hS4, ← hxSet]

    have hK1_nodup : ((sdCombMan K₀).tets.map tetFinset).Nodup := by
      change ((sdTets K₀).map tetFinset).Nodup
      unfold sdTets
      rw [List.map_flatMap, List.nodup_flatMap]
      let cnt : Finset (Fin (sdVertCard K₀)) → Fin K₀.n → ℕ :=
        fun F v => ∑ u ∈ F, (if v ∈ sdSimplexDef K₀ u then 1 else 0)
      have hCntChain : ∀ (t : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht : t ∈ K₀.tets)
          (p : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool), p ∈ L24 →
          let F := tetFinset (emitEntry t ht p)
          cnt F (v4 t p.1) = 4 ∧ cnt F (v4 t p.2.1) = 3 ∧
          cnt F (v4 t p.2.2.1) = 2 ∧ cnt F (v4 t p.2.2.2.1) = 1 ∧
          F.biUnion (sdSimplexDef K₀) = tetFinset t := by
        intro t ht p hp
        have hInj := hv4_inj t ht
        obtain ⟨d01, d02, d03, d12, d13, d23⟩ := hL24_dist p hp
        have hx01 : v4 t p.1 ≠ v4 t p.2.1 := hInj.ne d01
        have hx02 : v4 t p.1 ≠ v4 t p.2.2.1 := hInj.ne d02
        have hx03 : v4 t p.1 ≠ v4 t p.2.2.2.1 := hInj.ne d03
        have hx12 : v4 t p.2.1 ≠ v4 t p.2.2.1 := hInj.ne d12
        have hx13 : v4 t p.2.1 ≠ v4 t p.2.2.2.1 := hInj.ne d13
        have hx23 : v4 t p.2.2.1 ≠ v4 t p.2.2.2.1 := hInj.ne d23
        have hxSet := hv4_perm_set t p.1 p.2.1 p.2.2.1 p.2.2.2.1 (hL24_univ p hp)
        obtain ⟨hS1, hS2, hS3, hS4, hu12, hu13, hu14, hu23, hu24, hu34⟩ :=
          hChainVerts t ht (v4 t p.1) (v4 t p.2.1) (v4 t p.2.2.1) (v4 t p.2.2.2.1)
            hx01 hx02 hx03 hx12 hx13 hx23 hxSet
        have hFEq := hEmitFinset t ht p
        have hNot1 : sdMkInTet K₀ t ht {v4 t p.1} ∉
            ({sdMkInTet K₀ t ht {v4 t p.1, v4 t p.2.1},
              sdMkInTet K₀ t ht {v4 t p.1, v4 t p.2.1, v4 t p.2.2.1},
              sdMkInTet K₀ t ht {v4 t p.1, v4 t p.2.1, v4 t p.2.2.1, v4 t p.2.2.2.1}} :
              Finset (Fin (sdVertCard K₀))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hu12, hu13, hu14⟩
        have hNot2 : sdMkInTet K₀ t ht {v4 t p.1, v4 t p.2.1} ∉
            ({sdMkInTet K₀ t ht {v4 t p.1, v4 t p.2.1, v4 t p.2.2.1},
              sdMkInTet K₀ t ht {v4 t p.1, v4 t p.2.1, v4 t p.2.2.1, v4 t p.2.2.2.1}} :
              Finset (Fin (sdVertCard K₀))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hu23, hu24⟩
        have hNot3 : sdMkInTet K₀ t ht {v4 t p.1, v4 t p.2.1, v4 t p.2.2.1} ∉
            ({sdMkInTet K₀ t ht {v4 t p.1, v4 t p.2.1, v4 t p.2.2.1, v4 t p.2.2.2.1}} :
              Finset (Fin (sdVertCard K₀))) :=
          Finset.notMem_singleton.mpr hu34
        have hCntEval : ∀ v : Fin K₀.n,
            cnt (tetFinset (emitEntry t ht p)) v =
              (if v ∈ ({v4 t p.1} : Finset (Fin K₀.n)) then 1 else 0) +
              ((if v ∈ ({v4 t p.1, v4 t p.2.1} : Finset (Fin K₀.n)) then 1 else 0) +
               ((if v ∈ ({v4 t p.1, v4 t p.2.1, v4 t p.2.2.1} : Finset (Fin K₀.n)) then 1 else 0) +
                (if v ∈ ({v4 t p.1, v4 t p.2.1, v4 t p.2.2.1, v4 t p.2.2.2.1} :
                  Finset (Fin K₀.n)) then 1 else 0))) := by
          intro v
          dsimp only [cnt]
          rw [hFEq,
            Finset.sum_insert hNot1,
            Finset.sum_insert hNot2,
            Finset.sum_insert hNot3,
            Finset.sum_singleton, hS1, hS2, hS3, hS4]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hCntEval]; simp
        · rw [hCntEval]; simp [hx01.symm]
        · rw [hCntEval]; simp [hx02.symm, hx12.symm]
        · rw [hCntEval]; simp [hx03.symm, hx13.symm, hx23.symm]
        · ext v
          rw [hFEq]
          simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨u, (rfl | rfl | rfl | rfl), hv⟩
            · rw [hS1] at hv; rw [← hxSet]; simp at hv ⊢; left; exact hv
            · rw [hS2] at hv; rw [← hxSet]; simp at hv ⊢; tauto
            · rw [hS3] at hv; rw [← hxSet]; simp at hv ⊢; tauto
            · rw [hS4] at hv; rwa [← hxSet]
          · intro hv
            rw [← hxSet] at hv
            exact ⟨sdMkInTet K₀ t ht {v4 t p.1, v4 t p.2.1, v4 t p.2.2.1, v4 t p.2.2.2.1},
              Or.inr (Or.inr (Or.inr rfl)), by rwa [hS4]⟩
      constructor
      · rintro ⟨t, ht⟩ _
        dsimp only
        rw [hEmitEq t ht, List.Nodup, List.pairwise_iff_getElem]
        intro i j hi hj hij hEqF
        simp only [List.length_map] at hi hj
        simp only [List.getElem_map] at hEqF
        have hpi : L24[i] ∈ L24 := List.getElem_mem hi
        have hpj : L24[j] ∈ L24 := List.getElem_mem hj
        obtain ⟨hc0, hc1, hc2, hc3, _⟩ := hCntChain t ht L24[i] hpi
        obtain ⟨hd0, hd1, hd2, hd3, _⟩ := hCntChain t ht L24[j] hpj
        rw [← hEqF] at hd0 hd1 hd2 hd3
        have hxSet := hv4_perm_set t L24[i].1 L24[i].2.1 L24[i].2.2.1 L24[i].2.2.2.1 (hL24_univ L24[i] hpi)
        have hMemI : ∀ k : Fin 4, v4 t k = v4 t L24[i].1 ∨ v4 t k = v4 t L24[i].2.1 ∨
            v4 t k = v4 t L24[i].2.2.1 ∨ v4 t k = v4 t L24[i].2.2.2.1 := by
          intro k
          have hk : v4 t k ∈ tetFinset t := (hv4_mem_iff t _).mpr ⟨k, rfl⟩
          rw [← hxSet] at hk
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
        have hInj := hv4_inj t ht
        have heq0 : L24[j].1 = L24[i].1 := by
          apply hInj
          rcases hMemI L24[j].1 with h | h | h | h
          · exact h
          · rw [h] at hd0; omega
          · rw [h] at hd0; omega
          · rw [h] at hd0; omega
        have heq1 : L24[j].2.1 = L24[i].2.1 := by
          apply hInj
          rcases hMemI L24[j].2.1 with h | h | h | h
          · rw [h] at hd1; omega
          · exact h
          · rw [h] at hd1; omega
          · rw [h] at hd1; omega
        have heq2 : L24[j].2.2.1 = L24[i].2.2.1 := by
          apply hInj
          rcases hMemI L24[j].2.2.1 with h | h | h | h
          · rw [h] at hd2; omega
          · rw [h] at hd2; omega
          · exact h
          · rw [h] at hd2; omega
        have heq3 : L24[j].2.2.2.1 = L24[i].2.2.2.1 := by
          apply hInj
          rcases hMemI L24[j].2.2.2.1 with h | h | h | h
          · rw [h] at hd3; omega
          · rw [h] at hd3; omega
          · rw [h] at hd3; omega
          · exact h
        let proj4 : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool → Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
          fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
        have hProjEq : (L24.map proj4)[i]'(by simp [hi]) = (L24.map proj4)[j]'(by simp [hj]) := by
          simp only [List.getElem_map, proj4]
          rw [heq0, heq1, heq2, heq3]
        have hij_eq : i = j := (hL24_nodup.getElem_inj_iff).mp hProjEq
        exact absurd hij_eq (Nat.ne_of_lt hij)
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        rw [Function.onFun, List.disjoint_left]
        intro F hFi hFj
        have hFi' : F ∈ (sdTetEmit K₀ K₀.tets.attach[i].1 K₀.tets.attach[i].2).map tetFinset := hFi
        have hFj' : F ∈ (sdTetEmit K₀ K₀.tets.attach[j].1 K₀.tets.attach[j].2).map tetFinset := hFj
        have hEq1 : F.biUnion (sdSimplexDef K₀) = tetFinset (K₀.tets.attach[i].1) := by
          rw [hEmitEq] at hFi'
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hFi'
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          exact (hCntChain _ _ p hp).2.2.2.2
        have hEq2 : F.biUnion (sdSimplexDef K₀) = tetFinset (K₀.tets.attach[j].1) := by
          rw [hEmitEq] at hFj'
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hFj'
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          exact (hCntChain _ _ p hp).2.2.2.2
        have hi' : i < K₀.tets.length := by simpa using hi
        have hj' : j < K₀.tets.length := by simpa using hj
        have hMapEq : (K₀.tets.map tetFinset)[i]'(by simp [hi']) =
            (K₀.tets.map tetFinset)[j]'(by simp [hj']) := by
          simp only [List.getElem_map]
          have hAttI : K₀.tets.attach[i].1 = K₀.tets[i] := by simp
          have hAttJ : K₀.tets.attach[j].1 = K₀.tets[j] := by simp
          rw [← hAttI, ← hAttJ, ← hEq1, ← hEq2]
        have hij_eq : i = j := (hK0_nodup.getElem_inj_iff).mp hMapEq
        exact absurd hij_eq (Nat.ne_of_lt hij)

    have hK1_inC : ∀ t₁ ∈ sdTets K₀, ∃ t₀ ∈ K₀.tets,
        ∀ C : Set R3, Convex ℝ C → (∀ v ∈ tetFinset t₀, K₀.pos v ∈ C) →
          ∀ u ∈ tetFinset t₁, (sdCombMan K₀).pos u ∈ C := by
      intro t₁ ht₁
      obtain ⟨⟨t₀, ht₀⟩, _, ht₁_emit⟩ := List.mem_flatMap.mp ht₁
      dsimp only at ht₁_emit
      refine ⟨t₀, ht₀, fun C hConvC hVerts0 u hu => ?_⟩
      have huSub := hEmitVertSub t₀ ht₀ t₁ ht₁_emit u hu
      change K₀.geomMap (simpBarycenter K₀.n (sdSimplexDef K₀ u)) ∈ C
      let s := sdSimplexDef K₀ u
      rw [hGeomBary s]
      have hs_ne : s.Nonempty := (hSimpProps u).1
      have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
      refine hConvC.sum_mem ?_ ?_ ?_
      · intro v _
        exact div_nonneg zero_le_one (le_of_lt hs_pos)
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hs_pos)]
      · intro v hv
        exact hVerts0 v (huSub hv)

    have hBaryNonneg : ∀ (s : Finset (Fin K₀.n)) (i : Fin K₀.n),
        0 ≤ simpBarycenter K₀.n s i := by
      intro s i
      unfold simpBarycenter
      split_ifs
      · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      · exact le_rfl

    have hBarySum : ∀ s : Finset (Fin K₀.n), s.Nonempty →
        ∑ i : Fin K₀.n, simpBarycenter K₀.n s i = 1 := by
      intro s hs_ne
      unfold simpBarycenter
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
        calc ∑ x ∈ s, (if x ∈ s then (1 : ℝ) / (s.card : ℝ) else 0)
            = ∑ _x ∈ s, (1 : ℝ) / (s.card : ℝ) := Finset.sum_congr rfl fun x hx => if_pos hx
          _ = (s.card : ℝ) * ((1 : ℝ) / (s.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = 1 := mul_one_div_cancel (ne_of_gt hs_pos)
      · intro x _ hx
        exact if_neg hx

    have hBaryInCarr : ∀ u : Fin (sdVertCard K₀),
        simpBarycenter K₀.n (sdSimplexDef K₀ u) ∈ K₀.carrier := by
      intro u
      obtain ⟨hs_ne, t₀, ht₀, hs_sub⟩ := hSimpProps u
      refine ⟨t₀, ht₀, hBaryNonneg _, hBarySum _ hs_ne, ?_⟩
      intro i hi
      unfold simpBarycenter
      exact if_neg (fun his => hi (hs_sub his))

    have hBaryPosIff : ∀ (u : Fin (sdVertCard K₀)) (i : Fin K₀.n),
        0 < simpBarycenter K₀.n (sdSimplexDef K₀ u) i ↔ i ∈ sdSimplexDef K₀ u := by
      intro u i
      have hs_ne : (sdSimplexDef K₀ u).Nonempty := (hSimpProps u).1
      have hs_pos : (0 : ℝ) < ((sdSimplexDef K₀ u).card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
      unfold simpBarycenter
      split_ifs with hi
      · exact ⟨fun _ => hi, fun _ => div_pos one_pos hs_pos⟩
      · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h hi⟩

    have hIncEval : ∀ (w₁ : Fin (sdCombMan K₀).n → ℝ) (i : Fin K₀.n),
        sdInclusion K₀ w₁ i =
          ∑ u : Fin (sdCombMan K₀).n, w₁ u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i :=
      fun _ _ => rfl

    have hGeomComm : ∀ w₁ : Fin (sdCombMan K₀).n → ℝ,
        (sdCombMan K₀).geomMap w₁ = K₀.geomMap (sdInclusion K₀ w₁) := by
      intro w₁
      let w' : Fin (sdVertCard K₀) → ℝ := w₁
      have hLHS : (sdCombMan K₀).geomMap w₁ =
          ∑ u : Fin (sdVertCard K₀), w' u •
            (∑ i : Fin K₀.n, simpBarycenter K₀.n (sdSimplexDef K₀ u) i • K₀.pos i) := rfl
      have hRHS : K₀.geomMap (sdInclusion K₀ w₁) =
          ∑ i : Fin K₀.n,
            (∑ u : Fin (sdVertCard K₀),
              w' u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i) • K₀.pos i := rfl
      rw [hLHS, hRHS]
      calc ∑ u : Fin (sdVertCard K₀), w' u •
            (∑ i : Fin K₀.n, simpBarycenter K₀.n (sdSimplexDef K₀ u) i • K₀.pos i)
          = ∑ u : Fin (sdVertCard K₀), ∑ i : Fin K₀.n,
              (w' u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i) • K₀.pos i :=
            Finset.sum_congr rfl fun u _ => by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
        _ = ∑ i : Fin K₀.n, ∑ u : Fin (sdVertCard K₀),
              (w' u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i) • K₀.pos i :=
            Finset.sum_comm
        _ = ∑ i : Fin K₀.n,
              (∑ u : Fin (sdVertCard K₀),
                w' u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i) • K₀.pos i :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.sum_smul]

    have hIncCarr : ∀ w₁ ∈ (sdCombMan K₀).carrier, sdInclusion K₀ w₁ ∈ K₀.carrier := by
      rintro w₁ ⟨t₁, ht₁, hw₁_nonneg, hw₁_sum, hw₁_supp⟩
      obtain ⟨⟨t₀, ht₀⟩, _, ht₁_emit⟩ := List.mem_flatMap.mp ht₁
      dsimp only at ht₁_emit
      refine ⟨t₀, ht₀, ?_, ?_, ?_⟩
      · intro i
        rw [hIncEval]
        exact Finset.sum_nonneg fun u _ => mul_nonneg (hw₁_nonneg u) (hBaryNonneg _ i)
      · simp_rw [hIncEval]
        rw [Finset.sum_comm]
        calc ∑ u : Fin (sdCombMan K₀).n, ∑ i : Fin K₀.n,
              w₁ u * simpBarycenter K₀.n (sdSimplexDef K₀ u) i
            = ∑ u : Fin (sdCombMan K₀).n, w₁ u * (∑ i : Fin K₀.n,
                simpBarycenter K₀.n (sdSimplexDef K₀ u) i) :=
              Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ u : Fin (sdCombMan K₀).n, w₁ u * 1 :=
              Finset.sum_congr rfl fun u _ => by rw [hBarySum _ (hSimpProps u).1]
          _ = ∑ u : Fin (sdCombMan K₀).n, w₁ u := by simp only [mul_one]
          _ = 1 := hw₁_sum
      · intro i hi
        rw [hIncEval]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u ∈ (@tetFinset (sdCombMan K₀).n t₁)
        · have hu' : (u : Fin (sdVertCard K₀)) ∈ tetFinset t₁ := hu
          have hSub := hEmitVertSub t₀ ht₀ t₁ ht₁_emit u hu'
          have his : i ∉ sdSimplexDef K₀ u := fun his => hi (hSub his)
          simp only [simpBarycenter, if_neg his, mul_zero]
        · rw [hw₁_supp u hu, zero_mul]

    have hOutMaxNonneg : ∀ (s : Finset (Fin K₀.n)) (z : Fin K₀.n → ℝ),
        0 ≤ sdOutMax K₀.n s z := by
      intro s z
      unfold sdOutMax
      split_ifs
      · exact le_max_left 0 _
      · exact le_rfl

    have hLeOutMax : ∀ (s : Finset (Fin K₀.n)) (z : Fin K₀.n → ℝ) (v : Fin K₀.n),
        v ∉ s → z v ≤ sdOutMax K₀.n s z := by
      intro s z v hv
      have hmem : v ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      have hne : (Finset.univ \ s).Nonempty := ⟨v, hmem⟩
      unfold sdOutMax
      rw [dif_pos hne]
      exact le_trans (Finset.le_sup' z hmem) (le_max_right 0 _)

    have hOutMaxEq : ∀ (s : Finset (Fin K₀.n)) (z : Fin K₀.n → ℝ) (v₀ : Fin K₀.n),
        v₀ ∉ s → 0 ≤ z v₀ → (∀ y : Fin K₀.n, y ∉ s → z y ≤ z v₀) →
        sdOutMax K₀.n s z = z v₀ := by
      intro s z v₀ hv₀ hz0 hMax
      have hmem : v₀ ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hv₀⟩
      have hne : (Finset.univ \ s).Nonempty := ⟨v₀, hmem⟩
      unfold sdOutMax
      rw [dif_pos hne]
      have hSup : (Finset.univ \ s).sup' hne z = z v₀ := by
        refine le_antisymm ?_ (Finset.le_sup' z hmem)
        exact Finset.sup'_le hne z fun y hy => hMax y (Finset.mem_sdiff.mp hy).2
      rw [hSup, max_eq_right hz0]

    have hInfEq : ∀ (s : Finset (Fin K₀.n)) (hs : s.Nonempty) (z : Fin K₀.n → ℝ) (v₀ : Fin K₀.n),
        v₀ ∈ s → (∀ y ∈ s, z v₀ ≤ z y) → s.inf' hs z = z v₀ := by
      intro s hs z v₀ hv₀ hMin
      exact le_antisymm (Finset.inf'_le z hv₀) (Finset.le_inf' hs z hMin)

    have hPsiSorted : ∀ (t₀ : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (ht₀ : t₀ ∈ K₀.tets)
        (x₀ x₁ x₂ x₃ : Fin K₀.n) (z : Fin K₀.n → ℝ),
        x₀ ≠ x₁ → x₀ ≠ x₂ → x₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) = tetFinset t₀ →
        z x₁ ≤ z x₀ → z x₂ ≤ z x₁ → z x₃ ≤ z x₂ → 0 ≤ z x₃ →
        (∀ y : Fin K₀.n, y ∉ ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) → z y = 0) →
        let mk := sdMkInTet K₀ t₀ ht₀
        let u₁ := mk {x₀}; let u₂ := mk {x₀, x₁}; let u₃ := mk {x₀, x₁, x₂}; let u₄ := mk {x₀, x₁, x₂, x₃}
        sdPsi K₀ z u₁ = z x₀ - z x₁ ∧
        sdPsi K₀ z u₂ = 2 * (z x₁ - z x₂) ∧
        sdPsi K₀ z u₃ = 3 * (z x₂ - z x₃) ∧
        sdPsi K₀ z u₄ = 4 * z x₃ ∧
        (∀ u : Fin (sdVertCard K₀),
          u ∉ ({u₁, u₂, u₃, u₄} : Finset (Fin (sdVertCard K₀))) → sdPsi K₀ z u = 0) := by
      intro t₀ ht₀ x₀ x₁ x₂ x₃ z hx01 hx02 hx03 hx12 hx13 hx23 hxSet hz01 hz12 hz23 hz3 hz_out
      obtain ⟨hS1, hS2, hS3, hS4, _⟩ :=
        hChainVerts t₀ ht₀ x₀ x₁ x₂ x₃ hx01 hx02 hx03 hx12 hx13 hx23 hxSet
      let mk := sdMkInTet K₀ t₀ ht₀
      let S₁ : Finset (Fin K₀.n) := {x₀}
      let S₂ : Finset (Fin K₀.n) := {x₀, x₁}
      let S₃ : Finset (Fin K₀.n) := {x₀, x₁, x₂}
      let S₄ : Finset (Fin K₀.n) := {x₀, x₁, x₂, x₃}
      have hz2 : 0 ≤ z x₂ := le_trans hz3 hz23
      have hz1 : 0 ≤ z x₁ := le_trans hz2 hz12
      have hPsiEval : ∀ (u : Fin (sdVertCard K₀)) (s : Finset (Fin K₀.n)) (hs : s.Nonempty),
          sdSimplexDef K₀ u = s →
          sdPsi K₀ z u = (s.card : ℝ) * max (0 : ℝ) (s.inf' hs z - sdOutMax K₀.n s z) := by
        intro u s hs hEq
        unfold sdPsi
        dsimp only
        congr 1
        · rw [hEq]
        · congr 1
          have hSub : ∀ (s' : Finset (Fin K₀.n)) (h₁ h₂ : s'.Nonempty),
              s'.inf' h₁ z - sdOutMax K₀.n s' z = s'.inf' h₂ z - sdOutMax K₀.n s' z :=
            fun _ _ _ => rfl
          cases hEq
          exact hSub _ _ _
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hs1 : S₁.Nonempty := Finset.singleton_nonempty x₀
        rw [hPsiEval (mk S₁) S₁ hs1 hS1, Finset.card_singleton, Nat.cast_one, one_mul]
        have hInf : S₁.inf' hs1 z = z x₀ :=
          hInfEq S₁ hs1 z x₀ (by simp [S₁]) (by intro y hy; simp [S₁] at hy; subst hy; exact le_rfl)
        have hOut : sdOutMax K₀.n S₁ z = z x₁ := by
          refine hOutMaxEq S₁ z x₁ (by simp [S₁, hx01.symm]) hz1 fun y hy => ?_
          by_cases hy4 : y ∈ S₄
          · simp only [S₄, S₁, Finset.mem_insert, Finset.mem_singleton] at hy4 hy
            rcases hy4 with rfl | rfl | rfl | rfl
            · exact absurd rfl hy
            · exact le_rfl
            · exact hz12
            · exact le_trans hz23 hz12
          · rw [hz_out y hy4]; exact hz1
        rw [hInf, hOut, max_eq_right (by linarith)]
      · have hs2 : S₂.Nonempty := ⟨x₀, by simp [S₂]⟩
        rw [hPsiEval (mk S₂) S₂ hs2 hS2, hCard2 hx01]
        have hInf : S₂.inf' hs2 z = z x₁ := by
          refine hInfEq S₂ hs2 z x₁ (by simp [S₂]) fun y hy => ?_
          simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> linarith
        have hOut : sdOutMax K₀.n S₂ z = z x₂ := by
          refine hOutMaxEq S₂ z x₂ (by simp [S₂, hx02.symm, hx12.symm]) hz2 fun y hy => ?_
          by_cases hy4 : y ∈ S₄
          · simp only [S₄, S₂, Finset.mem_insert, Finset.mem_singleton] at hy4 hy
            rcases hy4 with rfl | rfl | rfl | rfl
            · exact absurd (Or.inl rfl) hy
            · exact absurd (Or.inr rfl) hy
            · exact le_rfl
            · exact hz23
          · rw [hz_out y hy4]; exact hz2
        rw [hInf, hOut, max_eq_right (by linarith)]
        norm_num
      · have hs3 : S₃.Nonempty := ⟨x₀, by simp [S₃]⟩
        rw [hPsiEval (mk S₃) S₃ hs3 hS3, hCard3 hx01 hx02 hx12]
        have hInf : S₃.inf' hs3 z = z x₂ := by
          refine hInfEq S₃ hs3 z x₂ (by simp [S₃]) fun y hy => ?_
          simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> linarith
        have hOut : sdOutMax K₀.n S₃ z = z x₃ := by
          refine hOutMaxEq S₃ z x₃ (by simp [S₃, hx03.symm, hx13.symm, hx23.symm]) hz3 fun y hy => ?_
          by_cases hy4 : y ∈ S₄
          · simp only [S₄, S₃, Finset.mem_insert, Finset.mem_singleton] at hy4 hy
            rcases hy4 with rfl | rfl | rfl | rfl
            · exact absurd (Or.inl rfl) hy
            · exact absurd (Or.inr (Or.inl rfl)) hy
            · exact absurd (Or.inr (Or.inr rfl)) hy
            · exact le_rfl
          · rw [hz_out y hy4]; exact hz3
        rw [hInf, hOut, max_eq_right (by linarith)]
        norm_num
      · have hs4 : S₄.Nonempty := ⟨x₀, by simp [S₄]⟩
        rw [hPsiEval (mk S₄) S₄ hs4 hS4, hCard4 hx01 hx02 hx03 hx12 hx13 hx23]
        have hInf : S₄.inf' hs4 z = z x₃ := by
          refine hInfEq S₄ hs4 z x₃ (by simp [S₄]) fun y hy => ?_
          simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> linarith
        have hOut : sdOutMax K₀.n S₄ z = 0 := by
          unfold sdOutMax
          split_ifs with hne
          · obtain ⟨y₀, hy₀⟩ := hne
            have hSup0 : (Finset.univ \ S₄).sup' ⟨y₀, hy₀⟩ z = 0 := by
              refine le_antisymm ?_ ?_
              · exact Finset.sup'_le _ z fun y hy => le_of_eq (hz_out y (Finset.mem_sdiff.mp hy).2)
              · have hy0_zero : z y₀ = 0 := hz_out y₀ (Finset.mem_sdiff.mp hy₀).2
                linarith [Finset.le_sup' z hy₀]
            rw [hSup0, max_self]
          · rfl
        rw [hInf, hOut, sub_zero, max_eq_right hz3]
        norm_num
      · intro u hu_not
        let s := sdSimplexDef K₀ u
        have hs_ne : s.Nonempty := (hSimpProps u).1
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
        rcases hu_not with ⟨hu1, hu2, hu3, hu4⟩
        have hs_ne1 : s ≠ S₁ := fun h => hu1 (hSimpInj (h.trans hS1.symm))
        have hs_ne2 : s ≠ S₂ := fun h => hu2 (hSimpInj (h.trans hS2.symm))
        have hs_ne3 : s ≠ S₃ := fun h => hu3 (hSimpInj (h.trans hS3.symm))
        have hs_ne4 : s ≠ S₄ := fun h => hu4 (hSimpInj (h.trans hS4.symm))
        rw [hPsiEval u s hs_ne rfl]
        suffices hLe : s.inf' hs_ne z ≤ sdOutMax K₀.n s z by
          rw [max_eq_left (by linarith), mul_zero]
        by_cases hSub4 : s ⊆ S₄
        · by_cases hx0_in : x₀ ∈ s
          · by_cases hx1_in : x₁ ∈ s
            · by_cases hx2_in : x₂ ∈ s
              · by_cases hx3_in : x₃ ∈ s
                · exfalso
                  apply hs_ne4
                  refine Finset.Subset.antisymm hSub4 ?_
                  intro y hy
                  simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl | rfl | rfl <;> assumption
                · exfalso
                  apply hs_ne3
                  refine Finset.Subset.antisymm ?_ ?_
                  · intro y hy
                    have hy4 := hSub4 hy
                    simp only [S₄, S₃, Finset.mem_insert, Finset.mem_singleton] at hy4 ⊢
                    rcases hy4 with rfl | rfl | rfl | rfl
                    · left; rfl
                    · right; left; rfl
                    · right; right; rfl
                    · exact absurd hy hx3_in
                  · intro y hy
                    simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hy
                    rcases hy with rfl | rfl | rfl <;> assumption
              · have hNotSub2 : ¬ (s ⊆ S₂) := by
                  intro hSub2
                  apply hs_ne2
                  refine Finset.Subset.antisymm hSub2 ?_
                  intro y hy
                  simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hy
                  rcases hy with rfl | rfl <;> assumption
                obtain ⟨y, hy_in, hy_not2⟩ := Finset.not_subset.mp hNotSub2
                have hy4 := hSub4 hy_in
                simp only [S₄, S₂, Finset.mem_insert, Finset.mem_singleton] at hy4 hy_not2
                have hy_le : z y ≤ z x₂ := by
                  rcases hy4 with rfl | rfl | rfl | rfl
                  · exact absurd (Or.inl rfl) hy_not2
                  · exact absurd (Or.inr rfl) hy_not2
                  · exact absurd hy_in hx2_in
                  · exact hz23
                exact le_trans (Finset.inf'_le z hy_in) (le_trans hy_le (hLeOutMax s z x₂ hx2_in))
            · have hNotSub1 : ¬ (s ⊆ S₁) := by
                intro hSub1
                apply hs_ne1
                exact Finset.Subset.antisymm hSub1 (Finset.singleton_subset_iff.mpr hx0_in)
              obtain ⟨y, hy_in, hy_not1⟩ := Finset.not_subset.mp hNotSub1
              have hy4 := hSub4 hy_in
              simp only [S₄, S₁, Finset.mem_insert, Finset.mem_singleton] at hy4 hy_not1
              have hy_le : z y ≤ z x₁ := by
                rcases hy4 with rfl | rfl | rfl | rfl
                · exact absurd rfl hy_not1
                · exact absurd hy_in hx1_in
                · exact hz12
                · exact le_trans hz23 hz12
              exact le_trans (Finset.inf'_le z hy_in) (le_trans hy_le (hLeOutMax s z x₁ hx1_in))
          · obtain ⟨y, hy_in⟩ := hs_ne
            have hy4 := hSub4 hy_in
            simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hy4
            have hy_le : z y ≤ z x₀ := by
              rcases hy4 with rfl | rfl | rfl | rfl
              · exact absurd hy_in hx0_in
              · exact hz01
              · exact le_trans hz12 hz01
              · exact le_trans hz23 (le_trans hz12 hz01)
            exact le_trans (Finset.inf'_le z hy_in) (le_trans hy_le (hLeOutMax s z x₀ hx0_in))
        · obtain ⟨y, hy_in, hy_not4⟩ := Finset.not_subset.mp hSub4
          calc s.inf' hs_ne z ≤ z y := Finset.inf'_le z hy_in
            _ = 0 := hz_out y hy_not4
            _ ≤ sdOutMax K₀.n s z := hOutMaxNonneg s z

    have hSdPsi_full : ∀ w ∈ K₀.carrier,
        sdPsi K₀ w ∈ (sdCombMan K₀).carrier ∧
        sdInclusion K₀ (sdPsi K₀ w) = w ∧
        (sdCombMan K₀).geomMap (sdPsi K₀ w) = K₀.geomMap w := by
      rintro w ⟨t₀, ht₀, hw_nonneg, hw_sum, hw_supp⟩
      have hInj0 := hv4_inj t₀ ht₀
      let f : Fin 4 → ℝ := fun i => -(w (v4 t₀ i))
      let π : Equiv.Perm (Fin 4) := Tuple.sort f
      have hMono : Monotone (f ∘ π) := Tuple.monotone_sort f
      have hw01 : w (v4 t₀ (π 1)) ≤ w (v4 t₀ (π 0)) := by
        have h := hMono (show (0 : Fin 4) ≤ 1 by decide); dsimp [f, Function.comp] at h; linarith
      have hw12 : w (v4 t₀ (π 2)) ≤ w (v4 t₀ (π 1)) := by
        have h := hMono (show (1 : Fin 4) ≤ 2 by decide); dsimp [f, Function.comp] at h; linarith
      have hw23 : w (v4 t₀ (π 3)) ≤ w (v4 t₀ (π 2)) := by
        have h := hMono (show (2 : Fin 4) ≤ 3 by decide); dsimp [f, Function.comp] at h; linarith
      have hd01 : π 0 ≠ π 1 := π.injective.ne (by decide)
      have hd02 : π 0 ≠ π 2 := π.injective.ne (by decide)
      have hd03 : π 0 ≠ π 3 := π.injective.ne (by decide)
      have hd12 : π 1 ≠ π 2 := π.injective.ne (by decide)
      have hd13 : π 1 ≠ π 3 := π.injective.ne (by decide)
      have hd23 : π 2 ≠ π 3 := π.injective.ne (by decide)
      have hπ_univ : ∀ i : Fin 4, i = π 0 ∨ i = π 1 ∨ i = π 2 ∨ i = π 3 := by
        intro i
        have hi : π (π.symm i) = i := π.apply_symm_apply i
        rw [← hi]
        generalize π.symm i = k
        fin_cases k <;> tauto
      let x₀ := v4 t₀ (π 0); let x₁ := v4 t₀ (π 1); let x₂ := v4 t₀ (π 2); let x₃ := v4 t₀ (π 3)
      have hx01 : x₀ ≠ x₁ := hInj0.ne hd01
      have hx02 : x₀ ≠ x₂ := hInj0.ne hd02
      have hx03 : x₀ ≠ x₃ := hInj0.ne hd03
      have hx12 : x₁ ≠ x₂ := hInj0.ne hd12
      have hx13 : x₁ ≠ x₃ := hInj0.ne hd13
      have hx23 : x₂ ≠ x₃ := hInj0.ne hd23
      have hxSet := hv4_perm_set t₀ (π 0) (π 1) (π 2) (π 3) hπ_univ
      have hw_out : ∀ y : Fin K₀.n, y ∉ ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) → w y = 0 :=
        fun y hy => hw_supp y (by rwa [← hxSet])
      obtain ⟨hP1, hP2, hP3, hP4, hPOut⟩ :=
        hPsiSorted t₀ ht₀ x₀ x₁ x₂ x₃ w hx01 hx02 hx03 hx12 hx13 hx23 hxSet
          hw01 hw12 hw23 (hw_nonneg x₃) hw_out
      obtain ⟨hS1, hS2, hS3, hS4, hu12, hu13, hu14, hu23, hu24, hu34⟩ :=
        hChainVerts t₀ ht₀ x₀ x₁ x₂ x₃ hx01 hx02 hx03 hx12 hx13 hx23 hxSet
      obtain ⟨p, hp_mem, hp0, hp1, hp2, hp3⟩ :=
        hL24_surj (π 0) (π 1) (π 2) (π 3) hd01 hd02 hd03 hd12 hd13 hd23
      let t₁ := emitEntry t₀ ht₀ p
      have ht₁_mem : t₁ ∈ sdTets K₀ := by
        refine List.mem_flatMap.mpr ⟨⟨t₀, ht₀⟩, List.mem_attach _ _, ?_⟩
        dsimp only
        rw [hEmitEq t₀ ht₀]
        exact List.mem_map_of_mem hp_mem
      have hFEq : tetFinset t₁ =
          ({sdMkInTet K₀ t₀ ht₀ {x₀}, sdMkInTet K₀ t₀ ht₀ {x₀, x₁},
            sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂}, sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂, x₃}} :
            Finset (Fin (sdVertCard K₀))) := by
        rw [hEmitFinset t₀ ht₀ p, hp0, hp1, hp2, hp3]
      have hw3_nonneg : 0 ≤ w x₃ := hw_nonneg x₃
      have hNotU1 : sdMkInTet K₀ t₀ ht₀ {x₀} ∉
          ({sdMkInTet K₀ t₀ ht₀ {x₀, x₁}, sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂},
            sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂, x₃}} : Finset (Fin (sdVertCard K₀))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hu12, hu13, hu14⟩
      have hNotU2 : sdMkInTet K₀ t₀ ht₀ {x₀, x₁} ∉
          ({sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂},
            sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂, x₃}} : Finset (Fin (sdVertCard K₀))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hu23, hu24⟩
      have hNotU3 : sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂} ∉
          ({sdMkInTet K₀ t₀ ht₀ {x₀, x₁, x₂, x₃}} : Finset (Fin (sdVertCard K₀))) :=
        Finset.notMem_singleton.mpr hu34
      have hPsiCarr : sdPsi K₀ w ∈ (sdCombMan K₀).carrier := by
        dsimp only [sdCombMan, CombMan3.carrier, simplexCarrier]
        refine ⟨t₁, ht₁_mem, ?_, ?_, ?_⟩
        · intro u
          by_cases hu : u ∈ tetFinset t₁
          · rw [hFEq] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · change 0 ≤ sdPsi K₀ w _; rw [hP1]; linarith
            · change 0 ≤ sdPsi K₀ w _; rw [hP2]; linarith
            · change 0 ≤ sdPsi K₀ w _; rw [hP3]; linarith
            · change 0 ≤ sdPsi K₀ w _; rw [hP4]; linarith
          · rw [hFEq] at hu
            change 0 ≤ sdPsi K₀ w u
            rw [hPOut u hu]
        · let ψ : Fin (sdVertCard K₀) → ℝ := sdPsi K₀ w
          change ∑ u : Fin (sdVertCard K₀), ψ u = 1
          rw [← Finset.sum_subset (Finset.subset_univ (tetFinset t₁))]
          · rw [hFEq,
              Finset.sum_insert hNotU1,
              Finset.sum_insert hNotU2,
              Finset.sum_insert hNotU3,
              Finset.sum_singleton]
            dsimp only [ψ]
            rw [hP1, hP2, hP3, hP4]
            have hSumW : w x₀ + (w x₁ + (w x₂ + w x₃)) = 1 := by
              rw [← hw_sum, ← Finset.sum_subset (Finset.subset_univ ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)))]
              · rw [Finset.sum_insert (by simp [hx01, hx02, hx03]),
                  Finset.sum_insert (by simp [hx12, hx13]),
                  Finset.sum_insert (by simp [hx23]),
                  Finset.sum_singleton]
              · intro y _ hy
                exact hw_out y hy
            linarith
          · intro u _ hu
            rw [hFEq] at hu
            exact hPOut u hu
        · intro u hu
          rw [hFEq] at hu
          exact hPOut u hu
      have hIncPsi : sdInclusion K₀ (sdPsi K₀ w) = w := by
        funext v
        let f_v : Fin (sdVertCard K₀) → ℝ :=
          fun u => sdPsi K₀ w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) v
        change ∑ u : Fin (sdVertCard K₀), f_v u = w v
        rw [← Finset.sum_subset (Finset.subset_univ (tetFinset t₁))]
        · rw [hFEq,
            Finset.sum_insert hNotU1,
            Finset.sum_insert hNotU2,
            Finset.sum_insert hNotU3,
            Finset.sum_singleton]
          dsimp only [f_v]
          rw [hP1, hP2, hP3, hP4, hS1, hS2, hS3, hS4]
          have hc1 : ({x₀} : Finset (Fin K₀.n)).card = 1 := Finset.card_singleton x₀
          have hc2 := hCard2 hx01
          have hc3 := hCard3 hx01 hx02 hx12
          have hc4 := hCard4 hx01 hx02 hx03 hx12 hx13 hx23
          by_cases hv : v ∈ ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · simp only [simpBarycenter, Finset.mem_insert, Finset.mem_singleton,
                true_or, ↓reduceIte, hc1, hc2, hc3, hc4]
              norm_num; ring
            · simp only [simpBarycenter, Finset.mem_insert, Finset.mem_singleton,
                hx01.symm, false_or, true_or, ↓reduceIte, hc2, hc3, hc4]
              norm_num; ring
            · simp only [simpBarycenter, Finset.mem_insert, Finset.mem_singleton,
                hx02.symm, hx12.symm, false_or, true_or, ↓reduceIte, hc3, hc4]
              norm_num; ring
            · simp only [simpBarycenter, Finset.mem_insert, Finset.mem_singleton,
                hx03.symm, hx13.symm, hx23.symm, false_or, ↓reduceIte, hc4]
              norm_num; ring
          · have hv_out := hw_out v hv
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
            rcases hv with ⟨hne0, hne1, hne2, hne3⟩
            simp only [simpBarycenter, Finset.mem_insert, Finset.mem_singleton,
              hne0, hne1, hne2, hne3, or_self, ↓reduceIte, mul_zero, add_zero, hv_out]
        · intro u _ hu
          dsimp only [f_v]
          rw [hFEq] at hu
          rw [hPOut u hu, zero_mul]
      exact ⟨hPsiCarr, hIncPsi, by rw [hGeomComm, hIncPsi]⟩

    have hPsiInc : ∀ w₁ : Fin (sdVertCard K₀) → ℝ,
        w₁ ∈ (sdCombMan K₀).carrier → sdPsi K₀ (sdInclusion K₀ w₁) = w₁ := by
      intro w₁ hw₁
      dsimp only [sdCombMan, CombMan3.carrier, simplexCarrier] at hw₁
      rcases hw₁ with ⟨t₁, ht₁, hw₁_nonneg, _hw₁_sum, hw₁_supp⟩
      obtain ⟨⟨t₀, ht₀⟩, _, ht₁_emit⟩ := List.mem_flatMap.mp ht₁
      dsimp only at ht₁_emit
      rw [hEmitEq t₀ ht₀] at ht₁_emit
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht₁_emit
      have hInj0 := hv4_inj t₀ ht₀
      obtain ⟨d01, d02, d03, d12, d13, d23⟩ := hL24_dist p hp
      let x₀ := v4 t₀ p.1; let x₁ := v4 t₀ p.2.1; let x₂ := v4 t₀ p.2.2.1; let x₃ := v4 t₀ p.2.2.2.1
      have hx01 : x₀ ≠ x₁ := hInj0.ne d01
      have hx02 : x₀ ≠ x₂ := hInj0.ne d02
      have hx03 : x₀ ≠ x₃ := hInj0.ne d03
      have hx12 : x₁ ≠ x₂ := hInj0.ne d12
      have hx13 : x₁ ≠ x₃ := hInj0.ne d13
      have hx23 : x₂ ≠ x₃ := hInj0.ne d23
      have hxSet := hv4_perm_set t₀ p.1 p.2.1 p.2.2.1 p.2.2.2.1 (hL24_univ p hp)
      obtain ⟨hS1, hS2, hS3, hS4, hu12, hu13, hu14, hu23, hu24, hu34⟩ :=
        hChainVerts t₀ ht₀ x₀ x₁ x₂ x₃ hx01 hx02 hx03 hx12 hx13 hx23 hxSet
      let mk := sdMkInTet K₀ t₀ ht₀
      let u₁ := mk {x₀}; let u₂ := mk {x₀, x₁}; let u₃ := mk {x₀, x₁, x₂}; let u₄ := mk {x₀, x₁, x₂, x₃}
      have hFEq : tetFinset (emitEntry t₀ ht₀ p) = ({u₁, u₂, u₃, u₄} : Finset (Fin (sdVertCard K₀))) :=
        hEmitFinset t₀ ht₀ p
      have hNotU1 : u₁ ∉ ({u₂, u₃, u₄} : Finset (Fin (sdVertCard K₀))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hu12, hu13, hu14⟩
      have hNotU2 : u₂ ∉ ({u₃, u₄} : Finset (Fin (sdVertCard K₀))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hu23, hu24⟩
      have hNotU3 : u₃ ∉ ({u₄} : Finset (Fin (sdVertCard K₀))) :=
        Finset.notMem_singleton.mpr hu34
      let z := sdInclusion K₀ w₁
      have hzEval : ∀ v : Fin K₀.n,
          z v = w₁ u₁ * simpBarycenter K₀.n {x₀} v +
            (w₁ u₂ * simpBarycenter K₀.n {x₀, x₁} v +
             (w₁ u₃ * simpBarycenter K₀.n {x₀, x₁, x₂} v +
              w₁ u₄ * simpBarycenter K₀.n {x₀, x₁, x₂, x₃} v)) := by
        intro v
        let g_v : Fin (sdVertCard K₀) → ℝ :=
          fun u => w₁ u * simpBarycenter K₀.n (sdSimplexDef K₀ u) v
        change ∑ u : Fin (sdVertCard K₀), g_v u = _
        rw [← Finset.sum_subset (Finset.subset_univ (tetFinset (emitEntry t₀ ht₀ p)))]
        · rw [hFEq,
            Finset.sum_insert hNotU1,
            Finset.sum_insert hNotU2,
            Finset.sum_insert hNotU3,
            Finset.sum_singleton]
          dsimp only [g_v]
          rw [hS1, hS2, hS3, hS4]
        · intro u _ hu
          dsimp only [g_v]
          rw [hw₁_supp u hu, zero_mul]
      have hc1 : ({x₀} : Finset (Fin K₀.n)).card = 1 := Finset.card_singleton x₀
      have hc2 := hCard2 hx01
      have hc3 := hCard3 hx01 hx02 hx12
      have hc4 := hCard4 hx01 hx02 hx03 hx12 hx13 hx23
      have hz0 : z x₀ = w₁ u₁ + ((1 / 2 : ℝ) * w₁ u₂ + ((1 / 3 : ℝ) * w₁ u₃ + (1 / 4 : ℝ) * w₁ u₄)) := by
        rw [hzEval x₀]
        simp only [simpBarycenter, Finset.mem_insert, Finset.mem_singleton,
          true_or, ↓reduceIte, hc1, hc2, hc3, hc4]
        norm_num; ring
      have hz1 : z x₁ = (1 / 2 : ℝ) * w₁ u₂ + ((1 / 3 : ℝ) * w₁ u₃ + (1 / 4 : ℝ) * w₁ u₄) := by
        rw [hzEval x₁]
        simp only [simpBarycenter, Finset.mem_insert, Finset.mem_singleton,
          hx01.symm, false_or, true_or, ↓reduceIte, hc2, hc3, hc4]
        norm_num; ring
      have hz2 : z x₂ = (1 / 3 : ℝ) * w₁ u₃ + (1 / 4 : ℝ) * w₁ u₄ := by
        rw [hzEval x₂]
        simp only [simpBarycenter, Finset.mem_insert, Finset.mem_singleton,
          hx02.symm, hx12.symm, false_or, true_or, ↓reduceIte, hc3, hc4]
        norm_num; ring
      have hz3 : z x₃ = (1 / 4 : ℝ) * w₁ u₄ := by
        rw [hzEval x₃]
        simp only [simpBarycenter, Finset.mem_insert, Finset.mem_singleton,
          hx03.symm, hx13.symm, hx23.symm, false_or, ↓reduceIte, hc4]
        norm_num; ring
      have hz_out : ∀ y : Fin K₀.n, y ∉ ({x₀, x₁, x₂, x₃} : Finset (Fin K₀.n)) → z y = 0 := by
        intro y hy
        rw [hzEval y]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        rcases hy with ⟨hne0, hne1, hne2, hne3⟩
        simp only [simpBarycenter, Finset.mem_insert, Finset.mem_singleton,
          hne0, hne1, hne2, hne3, or_self, ↓reduceIte, mul_zero, add_zero]
      have ha1 : 0 ≤ w₁ u₁ := hw₁_nonneg u₁
      have ha2 : 0 ≤ w₁ u₂ := hw₁_nonneg u₂
      have ha3 : 0 ≤ w₁ u₃ := hw₁_nonneg u₃
      have ha4 : 0 ≤ w₁ u₄ := hw₁_nonneg u₄
      obtain ⟨hP1, hP2, hP3, hP4, hPOut⟩ :=
        hPsiSorted t₀ ht₀ x₀ x₁ x₂ x₃ z hx01 hx02 hx03 hx12 hx13 hx23 hxSet
          (by linarith) (by linarith) (by linarith) (by linarith) hz_out
      funext u
      revert u
      change ∀ u : Fin (sdVertCard K₀), sdPsi K₀ z u = w₁ u
      intro u
      by_cases hu : u ∈ tetFinset (emitEntry t₀ ht₀ p)
      · rw [hFEq] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · change sdPsi K₀ z u₁ = w₁ u₁; rw [hP1, hz0, hz1]; ring
        · change sdPsi K₀ z u₂ = w₁ u₂; rw [hP2, hz1, hz2]; ring
        · change sdPsi K₀ z u₃ = w₁ u₃; rw [hP3, hz2, hz3]; ring
        · change sdPsi K₀ z u₄ = w₁ u₄; rw [hP4, hz3]; ring
      · have h0 := hw₁_supp u hu
        rw [hFEq] at hu
        change sdPsi K₀ z u = w₁ u
        rw [hPOut u hu, h0]

    have hK1_inj : Set.InjOn (sdCombMan K₀).geomMap (sdCombMan K₀).carrier := by
      intro w₁ hw₁ w₂ hw₂ hEq
      rw [hGeomComm w₁, hGeomComm w₂] at hEq
      have hIncEq : sdInclusion K₀ w₁ = sdInclusion K₀ w₂ :=
        hK0_inj (hIncCarr w₁ hw₁) (hIncCarr w₂ hw₂) hEq
      calc w₁ = sdPsi K₀ (sdInclusion K₀ w₁) := (hPsiInc w₁ hw₁).symm
        _ = sdPsi K₀ (sdInclusion K₀ w₂) := by rw [hIncEq]
        _ = w₂ := hPsiInc w₂ hw₂

    have hK1_carr : (sdCombMan K₀).geomMap '' (sdCombMan K₀).carrier = W_core := by
      rw [← hK0_carr]
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨w₁, hw₁, rfl⟩
        exact ⟨sdInclusion K₀ w₁, hIncCarr w₁ hw₁, (hGeomComm w₁).symm⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨sdPsi K₀ w, (hSdPsi_full w hw).1, (hSdPsi_full w hw).2.2⟩

    have hSdPsi : ∀ w ∈ K₀.carrier,
        sdPsi K₀ w ∈ (sdCombMan K₀).carrier ∧
        (sdCombMan K₀).geomMap (sdPsi K₀ w) = K₀.geomMap w :=
      fun w hw => ⟨(hSdPsi_full w hw).1, (hSdPsi_full w hw).2.2⟩

    have hVS1_mem : ∀ u : Fin (sdCombMan K₀).n,
        u ∈ csus_VS1 K₀ V_S₀ ↔ (sdCombMan K₀).pos u ∈ F_core := by
      intro u
      simp only [csus_VS1, Finset.mem_filter, Finset.mem_univ, true_and]
      change sdSimplexDef K₀ u ⊆ V_S₀ ↔
        K₀.geomMap (simpBarycenter K₀.n (sdSimplexDef K₀ u)) ∈ F_core
      rw [hVS0_full _ (hBaryInCarr u)]
      constructor
      · intro hSub v hv_pos
        exact hSub ((hBaryPosIff u v).mp hv_pos)
      · intro hAll v hv_in
        exact hAll v ((hBaryPosIff u v).mpr hv_in)

    have hVS1_full : ∀ w ∈ (sdCombMan K₀).carrier,
        (sdCombMan K₀).geomMap w ∈ F_core ↔
          ∀ u : Fin (sdCombMan K₀).n, 0 < w u → u ∈ csus_VS1 K₀ V_S₀ := by
      intro w hw
      have hw_nonneg : ∀ u : Fin (sdCombMan K₀).n, 0 ≤ w u := by
        rcases hw with ⟨_, _, hn, _, _⟩; exact hn
      rw [hGeomComm w, hVS0_full (sdInclusion K₀ w) (hIncCarr w hw)]
      have hPosZ : ∀ v : Fin K₀.n,
          0 < sdInclusion K₀ w v ↔
            ∃ u : Fin (sdCombMan K₀).n, 0 < w u ∧ v ∈ sdSimplexDef K₀ u := by
        intro v
        rw [hIncEval]
        constructor
        · intro hPos
          by_contra hNo
          have hZero : ∑ u : Fin (sdCombMan K₀).n,
              w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) v = 0 := by
            refine Finset.sum_eq_zero fun u _ => ?_
            rcases lt_or_eq_of_le (hw_nonneg u) with hu_pos | hu_zero
            · have hv_not : v ∉ sdSimplexDef K₀ u := fun hv_in => hNo ⟨u, hu_pos, hv_in⟩
              simp only [simpBarycenter, if_neg hv_not, mul_zero]
            · rw [← hu_zero, zero_mul]
          linarith
        · rintro ⟨u₀, hu₀_pos, hv_in⟩
          have hb_pos : 0 < simpBarycenter K₀.n (sdSimplexDef K₀ u₀) v :=
            (hBaryPosIff u₀ v).mpr hv_in
          have hTermPos : 0 < w u₀ * simpBarycenter K₀.n (sdSimplexDef K₀ u₀) v :=
            mul_pos hu₀_pos hb_pos
          have hLe : w u₀ * simpBarycenter K₀.n (sdSimplexDef K₀ u₀) v ≤
              ∑ u : Fin (sdCombMan K₀).n, w u * simpBarycenter K₀.n (sdSimplexDef K₀ u) v :=
            Finset.single_le_sum
              (fun u _ => mul_nonneg (hw_nonneg u) (hBaryNonneg _ v))
              (Finset.mem_univ u₀)
          linarith
      constructor
      · intro hAll u hu_pos
        simp only [csus_VS1, Finset.mem_filter, Finset.mem_univ, true_and]
        intro v hv_in
        exact hAll v ((hPosZ v).mpr ⟨u, hu_pos, hv_in⟩)
      · intro hAll v hv_pos
        obtain ⟨u, hu_pos, hv_in⟩ := (hPosZ v).mp hv_pos
        have hu_mem := hAll u hu_pos
        simp only [csus_VS1, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
        exact hu_mem hv_in

    exact ⟨hK1_ne, hK1_nodup, hK1_det, hK1_inC, hK1_inj, hK1_carr, hSdPsi, hVS1_mem, hVS1_full⟩

  obtain ⟨hK1_ne, hK1_nodup, hK1_det, hK1_inC, hK1_inj, hK1_carr, hSdPsi, hVS1_mem, hVS1_full⟩ :=
    hPillars12

  have hPillar3 :
      (∀ z ∈ F_core,
        (plTorusDist (Φ_col z) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col z)) →
        3 / 2 ≤ (Φ_col z) 0 ∧ (Φ_col z) 1 = c) ∧
      (∀ (T : Tet3) (C : Set R3),
        0 < tetDet T → Convex ℝ C →
        T.1 ∈ C → T.2.1 ∈ C → T.2.2.1 ∈ C → T.2.2.2 ∈ C →
        (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A C) →
        (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r C) →
        ((∀ y ∈ C, (Φ_col y) 0 ≤ 0) ∨
         (∀ y ∈ C, 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
         (∀ y ∈ C, 1 ≤ (Φ_col y) 0)) →
        ((∀ y ∈ C, (Φ_col y) 1 ≤ c) ∨ (∀ y ∈ C, c ≤ (Φ_col y) 1)) →
        (∀ r_cut ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col,
          (∀ y ∈ C, plTorusDist (Φ_col y) ≤ r_cut) ∨
          (∀ y ∈ C, r_cut ≤ plTorusDist (Φ_col y))) →
        ((∀ y ∈ C, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
         (∀ y ∈ C, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) →
        ((∀ y ∈ C, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
         (∀ y ∈ C, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) →
        (∀ H ∈ cells_βin, ∀ h ∈ H,
          (∀ y ∈ C, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
          (∀ y ∈ C, h.2 ≤ inner ℝ h.1 (Φ_col y))) →
        (∀ H ∈ cells_βout, ∀ h ∈ H,
          (∀ y ∈ C, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
          (∀ y ∈ C, h.2 ≤ inner ℝ h.1 (Φ_col y))) →
        (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (polyCellSet (tetCell T))) ∧
        (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r (polyCellSet (tetCell T))) ∧
        (∃ g_th : R3 →ᵃ[ℝ] ℝ, Set.EqOn (csus_theta Φ_col r₁' r₂' δ_col) g_th (polyCellSet (tetCell T)) ∧
          ∀ y₁ ∈ polyCellSet (tetCell T), ∀ y₂ ∈ polyCellSet (tetCell T),
            |g_th y₁ - g_th y₂| ≤ 1 / 5) ∧
        ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 ≤ 0) ∨
         (∀ y ∈ polyCellSet (tetCell T), 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
         (∀ y ∈ polyCellSet (tetCell T), 1 ≤ (Φ_col y) 0)) ∧
        ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 1 ≤ c) ∨
         (∀ y ∈ polyCellSet (tetCell T), c ≤ (Φ_col y) 1)) ∧
        (∀ r_cut ∈ ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
                     csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ),
          (∀ y ∈ polyCellSet (tetCell T), plTorusDist (Φ_col y) ≤ r_cut) ∨
          (∀ y ∈ polyCellSet (tetCell T), r_cut ≤ plTorusDist (Φ_col y))) ∧
        ((∀ y ∈ polyCellSet (tetCell T), plTorusDist (Φ_col y) ≤ csus_rB r₁' δ_col) →
          (((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
            (∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
           ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
            (∀ y ∈ polyCellSet (tetCell T), -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
           ∀ H ∈ cells_βin, ∀ h ∈ H,
            (∀ y ∈ polyCellSet (tetCell T), inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
            (∀ y ∈ polyCellSet (tetCell T), h.2 ≤ inner ℝ h.1 (Φ_col y)))) ∧
        ((∀ y ∈ polyCellSet (tetCell T), csus_rC r₂' δ_col ≤ plTorusDist (Φ_col y)) →
          (((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
            (∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
           ((∀ y ∈ polyCellSet (tetCell T), (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
            (∀ y ∈ polyCellSet (tetCell T), -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
           ∀ H ∈ cells_βout, ∀ h ∈ H,
            (∀ y ∈ polyCellSet (tetCell T), inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
            (∀ y ∈ polyCellSet (tetCell T), h.2 ≤ inner ℝ h.1 (Φ_col y))))) := by
    clear hK0_ne hK0_nodup hK0_det hK0_inj hK0_carr _hVS0_mem hVS0_full hTetC
      hK1_ne hK1_nodup hK1_det hK1_inC hK1_inj hK1_carr hSdPsi hVS1_mem hVS1_full
      K₀ V_S₀ W_core

    have hColPin : ∀ z ∈ F_core,
        (plTorusDist (Φ_col z) ≤ csus_rB r₁' δ_col ∨ csus_rC r₂' δ_col ≤ plTorusDist (Φ_col z)) →
        3 / 2 ≤ (Φ_col z) 0 ∧ (Φ_col z) 1 = c := by
      intro z hz_F hColOr
      have hPinFromShell : ∀ w : R3, plTorusDist w ≤ 1 / 2 → 0 ≤ w 0 → w 1 = c →
          3 / 2 ≤ w 0 ∧ w 1 = c := by
        intro w hw_dist hw0 hw1
        refine ⟨?_, hw1⟩
        have h1 : |max (|w 0|) (|w 1|) - 2| ≤ 1 / 2 :=
          le_trans (le_max_left _ _) hw_dist
        have hm_lo : 3 / 2 ≤ max (|w 0|) (|w 1|) := by linarith [(abs_le.mp h1).1]
        have hw1_abs : |w 1| < 1 / 64 := by
          rw [hw1, abs_lt]
          exact ⟨hc.1, hc.2⟩
        rcases le_max_iff.mp hm_lo with h0_big | h1_big
        · rwa [abs_of_nonneg hw0] at h0_big
        · linarith
      rcases hColOr with hIn | hOut
      · have hr_le : plTorusDist (Φ_col z) ≤ 39 / 128 + δ_col := by
          dsimp only [csus_rB] at hIn; linarith
        obtain ⟨v, ⟨hv_sh, hv0, hv1⟩, hv_eq⟩ := hF_col_in ⟨hz_F, hr_le⟩
        have hv_in_dom : v ∈ plTorusShell (1 / 4) (5 / 16) :=
          ⟨by linarith [hv_sh.1], by linarith [hv_sh.2]⟩
        have hΦz : Φ_col z = v := by rw [← hv_eq]; exact hInv_βin v hv_in_dom
        rw [hΦz]
        exact hPinFromShell v (by linarith [hv_sh.2]) hv0 hv1
      · have hr_ge : 57 / 128 - δ_col ≤ plTorusDist (Φ_col z) := by
          dsimp only [csus_rC] at hOut; linarith
        obtain ⟨v, ⟨hv_sh, hv0, hv1⟩, hv_eq⟩ := hF_col_out ⟨hz_F, hr_ge⟩
        have hv_out_dom : v ∈ plTorusShell (7 / 16) (1 / 2) :=
          ⟨by linarith [hv_sh.1], by linarith [hv_sh.2]⟩
        have hΦz : Φ_col z = v := by rw [← hv_eq]; exact hInv_βout v hv_out_dom
        rw [hΦz]
        exact hPinFromShell v (by linarith [hv_sh.2]) hv0 hv1

    have hInnerCross : ∀ a b d : R3, inner ℝ (crossR3 a b) d = det3Vec a b d := by
      intro a b d
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      dsimp only [crossR3, BraidClosure.mkR3, det3Vec]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, RCLike.inner_apply, conj_trivial]
      norm_num
      change d 0 * (a 1 * b 2 - a 2 * b 1) + d 1 * (a 2 * b 0 - a 0 * b 2) +
        d 2 * (a 0 * b 1 - a 1 * b 0) = _
      ring

    have hCramer3 : ∀ u₁ u₂ u₃ x : R3,
        det3Vec u₂ u₃ x • u₁ + det3Vec u₃ u₁ x • u₂ + det3Vec u₁ u₂ x • u₃ =
          det3Vec u₁ u₂ u₃ • x := by
      intro u₁ u₂ u₃ x
      ext i
      have hi_lt : i.val < 3 := i.isLt
      have hi_cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi_cases with h | h | h
      · have hi0 : i = 0 := Fin.ext h
        subst hi0
        dsimp only [det3Vec]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · have hi1 : i = 1 := Fin.ext h
        subst hi1
        dsimp only [det3Vec]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · have hi2 : i = 2 := Fin.ext h
        subst hi2
        dsimp only [det3Vec]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring

    have hTetCellSubC : ∀ (T : Tet3) (C : Set R3),
        0 < tetDet T → Convex ℝ C →
        T.1 ∈ C → T.2.1 ∈ C → T.2.2.1 ∈ C → T.2.2.2 ∈ C →
        polyCellSet (tetCell T) ⊆ C := by
      intro T C hDet hConvC h0 h1 h2 h3 y hy
      have hDet_ne : det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) ≠ 0 := ne_of_gt hDet
      dsimp only [polyCellSet, tetCell] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hy
      rcases hy with ⟨hy1, hy2, hy3, hy0⟩
      have hb1_nn : 0 ≤ tetBary1 T y := by
        unfold tetBary1
        apply div_nonneg _ (le_of_lt hDet)
        rw [inner_sub_right]
        simp only [inner_neg_left] at hy1
        linarith
      have hb2_nn : 0 ≤ tetBary2 T y := by
        unfold tetBary2
        apply div_nonneg _ (le_of_lt hDet)
        rw [inner_sub_right]
        simp only [inner_neg_left] at hy2
        linarith
      have hb3_nn : 0 ≤ tetBary3 T y := by
        unfold tetBary3
        apply div_nonneg _ (le_of_lt hDet)
        rw [inner_sub_right]
        simp only [inner_neg_left] at hy3
        linarith
      have hb0_nn : 0 ≤ tetBary0 T y := by
        unfold tetBary0
        have hSumLe : inner ℝ (tetNormal1 T) (y - T.1) +
            inner ℝ (tetNormal2 T) (y - T.1) + inner ℝ (tetNormal3 T) (y - T.1) ≤ tetDet T := by
          have hSub0 : inner ℝ (tetNormal0 T) (y - T.1) ≤ tetDet T := by
            rw [inner_sub_right]; linarith
          unfold tetNormal0 at hSub0
          simpa only [inner_add_left] using hSub0
        have hDivLe : (inner ℝ (tetNormal1 T) (y - T.1) +
            inner ℝ (tetNormal2 T) (y - T.1) + inner ℝ (tetNormal3 T) (y - T.1)) / tetDet T ≤ 1 :=
          (div_le_one hDet).mpr hSumLe
        unfold tetBary1 tetBary2 tetBary3
        rw [add_div, add_div] at hDivLe
        linarith
      have hReconstruct :
          tetBary0 T y • T.1 + tetBary1 T y • T.2.1 + tetBary2 T y • T.2.2.1 +
            tetBary3 T y • T.2.2.2 = y := by
        have hDiff : tetBary1 T y • (T.2.1 - T.1) + tetBary2 T y • (T.2.2.1 - T.1) +
            tetBary3 T y • (T.2.2.2 - T.1) = y - T.1 := by
          unfold tetBary1 tetBary2 tetBary3 tetNormal1 tetNormal2 tetNormal3 tetDet
          rw [hInnerCross, hInnerCross, hInnerCross]
          have hCr := hCramer3 (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1) (y - T.1)
          have hInvSmul := congrArg (fun v : R3 =>
            (det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1))⁻¹ • v) hCr
          simp only [smul_add, smul_smul] at hInvSmul
          calc (det3Vec (T.2.2.1 - T.1) (T.2.2.2 - T.1) (y - T.1) /
                  det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)) • (T.2.1 - T.1) +
                (det3Vec (T.2.2.2 - T.1) (T.2.1 - T.1) (y - T.1) /
                  det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)) • (T.2.2.1 - T.1) +
                (det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (y - T.1) /
                  det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)) • (T.2.2.2 - T.1)
              = ((det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1))⁻¹ *
                  det3Vec (T.2.2.1 - T.1) (T.2.2.2 - T.1) (y - T.1)) • (T.2.1 - T.1) +
                ((det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1))⁻¹ *
                  det3Vec (T.2.2.2 - T.1) (T.2.1 - T.1) (y - T.1)) • (T.2.2.1 - T.1) +
                ((det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1))⁻¹ *
                  det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (y - T.1)) • (T.2.2.2 - T.1) := by
                  simp only [div_eq_inv_mul]
            _ = ((det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1))⁻¹ *
                  det3Vec (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)) • (y - T.1) := hInvSmul
            _ = (1 : ℝ) • (y - T.1) := by rw [inv_mul_cancel₀ hDet_ne]
            _ = y - T.1 := one_smul ℝ _
        calc tetBary0 T y • T.1 + tetBary1 T y • T.2.1 + tetBary2 T y • T.2.2.1 +
              tetBary3 T y • T.2.2.2
            = T.1 + (tetBary1 T y • (T.2.1 - T.1) + tetBary2 T y • (T.2.2.1 - T.1) +
                tetBary3 T y • (T.2.2.2 - T.1)) := by
                unfold tetBary0
                ext i
                simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                ring
          _ = T.1 + (y - T.1) := by rw [hDiff]
          _ = y := add_sub_cancel T.1 y
      let bw : Fin 4 → ℝ := fun i => match i.val with
        | 0 => tetBary0 T y
        | 1 => tetBary1 T y
        | 2 => tetBary2 T y
        | _ => tetBary3 T y
      let bp : Fin 4 → R3 := fun i => match i.val with
        | 0 => T.1
        | 1 => T.2.1
        | 2 => T.2.2.1
        | _ => T.2.2.2
      have h3val : (3 : Fin 4).val = 3 := rfl
      have hMemSum : ∑ i : Fin 4, bw i • bp i ∈ C := by
        refine hConvC.sum_mem ?_ ?_ ?_
        · intro i _
          fin_cases i <;> assumption
        · rw [Fin.sum_univ_four]
          simp only [bw, Fin.val_zero, Fin.val_one, Fin.val_two, h3val]
          unfold tetBary0
          ring
        · intro i _
          fin_cases i <;> assumption
      rw [Fin.sum_univ_four] at hMemSum
      simp only [bw, bp, Fin.val_zero, Fin.val_one, Fin.val_two, h3val] at hMemSum
      rwa [hReconstruct] at hMemSum

    refine ⟨hColPin, ?_⟩
    intro T C hDetT hConvC hT0 hT1 hT2 hT3 ⟨A, hEqA⟩ ⟨g_r, hEqGr⟩ hU0 hU1 hRad hDiag1 hDiag2 hIn hOut
    let S : Set R3 := polyCellSet (tetCell T)
    have hSubSC : S ⊆ C := hTetCellSubC T C hDetT hConvC hT0 hT1 hT2 hT3
    have hRadS : ∀ r_cut ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col,
        (∀ y ∈ S, plTorusDist (Φ_col y) ≤ r_cut) ∨ (∀ y ∈ S, r_cut ≤ plTorusDist (Φ_col y)) := by
      intro r_cut hr
      rcases hRad r_cut hr with h | h
      · left; exact fun y hy => h y (hSubSC hy)
      · right; exact fun y hy => h y (hSubSC hy)
    have hGrS : ∀ y ∈ S, plTorusDist (Φ_col y) = g_r y := fun y hy => hEqGr (hSubSC hy)

    have hTheta : ∃ g_th : R3 →ᵃ[ℝ] ℝ,
        Set.EqOn (csus_theta Φ_col r₁' r₂' δ_col) g_th S ∧
        ∀ y₁ ∈ S, ∀ y₂ ∈ S, |g_th y₁ - g_th y₂| ≤ 1 / 5 := by
      let r_a := csus_rA r₁' δ_col
      let r_b := csus_rB r₁' δ_col
      let r_c := csus_rC r₂' δ_col
      let r_d := csus_rD r₂' δ_col
      have hba_pos : 0 < r_b - r_a := by dsimp [r_a, r_b, csus_rA, csus_rB]; linarith
      have hdc_pos : 0 < r_d - r_c := by dsimp [r_c, r_d, csus_rC, csus_rD]; linarith
      have hbc_lt : r_b < r_c := by dsimp [r_b, r_c, csus_rB, csus_rC]; linarith
      let aff1D : ℝ → ℝ → (ℝ →ᵃ[ℝ] ℝ) := fun α β =>
        { toFun := fun r => α * r + β
          linear := α • LinearMap.id
          map_vadd' := fun p v => by
            simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
            ring }
      let affScale : ℝ → ℝ → (R3 →ᵃ[ℝ] ℝ) := fun α β => (aff1D α β).comp g_r
      have hAffEval : ∀ α β : ℝ, ∀ y : R3, affScale α β y = α * g_r y + β :=
        fun _ _ _ => rfl
      have hMem_ra : r_a ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
        simp [csus_arr2_radLevels, r_a]
      have hMem_rb : r_b ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
        simp [csus_arr2_radLevels, r_b]
      have hMem_rc : r_c ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
        simp [csus_arr2_radLevels, r_c]
      have hMem_rd : r_d ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
        simp [csus_arr2_radLevels, r_d]
      rcases hRadS r_a hMem_ra with h_le_ra | h_ge_ra
      · refine ⟨AffineMap.const ℝ R3 (0 : ℝ), ?_, ?_⟩
        · intro y hy
          simp only [AffineMap.const_apply]
          have hry : plTorusDist (Φ_col y) ≤ r_a := h_le_ra y hy
          have h1 : (plTorusDist (Φ_col y) - r_a) / (r_b - r_a) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hba_pos)
          have hm1 : max (0 : ℝ) ((plTorusDist (Φ_col y) - r_a) / (r_b - r_a)) = 0 :=
            max_eq_left h1
          change min 1 (min (max 0 ((plTorusDist (Φ_col y) - r_a) / (r_b - r_a)))
            (max 0 ((r_d - plTorusDist (Φ_col y)) / (r_d - r_c)))) = 0
          rw [hm1, min_eq_left (le_max_left 0 _), min_eq_right zero_le_one]
        · intro y₁ _ y₂ _
          simp only [AffineMap.const_apply, sub_self, abs_zero]
          norm_num
      · rcases hRadS r_b hMem_rb with h_le_rb | h_ge_rb
        · let g_th := affScale (r_b - r_a)⁻¹ (-(r_a * (r_b - r_a)⁻¹))
          refine ⟨g_th, ?_, ?_⟩
          · intro y hy
            have hra : r_a ≤ plTorusDist (Φ_col y) := h_ge_ra y hy
            have hrb : plTorusDist (Φ_col y) ≤ r_b := h_le_rb y hy
            have h1_nn : 0 ≤ (plTorusDist (Φ_col y) - r_a) / (r_b - r_a) :=
              div_nonneg (by linarith) (le_of_lt hba_pos)
            have h1_le1 : (plTorusDist (Φ_col y) - r_a) / (r_b - r_a) ≤ 1 :=
              (div_le_one hba_pos).mpr (by linarith)
            have h2_ge1 : 1 ≤ (r_d - plTorusDist (Φ_col y)) / (r_d - r_c) :=
              (one_le_div hdc_pos).mpr (by linarith)
            have h2_max : 1 ≤ max (0 : ℝ) ((r_d - plTorusDist (Φ_col y)) / (r_d - r_c)) :=
              le_trans h2_ge1 (le_max_right 0 _)
            change min 1 (min (max 0 ((plTorusDist (Φ_col y) - r_a) / (r_b - r_a)))
              (max 0 ((r_d - plTorusDist (Φ_col y)) / (r_d - r_c)))) = g_th y
            rw [max_eq_right h1_nn, min_eq_left (le_trans h1_le1 h2_max), min_eq_right h1_le1,
              hGrS y hy, hAffEval]
            ring
          · have hSub5 : ∃ lo hi : ℝ, hi - lo = (1 / 5 : ℝ) * (r_b - r_a) ∧
                ∀ y ∈ S, lo ≤ g_r y ∧ g_r y ≤ hi := by
              let a₁ := r_a + (1 / 5 : ℝ) * (r_b - r_a)
              let a₂ := r_a + (2 / 5 : ℝ) * (r_b - r_a)
              let a₃ := r_a + (3 / 5 : ℝ) * (r_b - r_a)
              let a₄ := r_a + (4 / 5 : ℝ) * (r_b - r_a)
              have hm1 : a₁ ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
                simp [csus_arr2_radLevels, a₁, r_a, r_b]
              have hm2 : a₂ ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
                simp [csus_arr2_radLevels, a₂, r_a, r_b]
              have hm3 : a₃ ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
                simp [csus_arr2_radLevels, a₃, r_a, r_b]
              have hm4 : a₄ ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
                simp [csus_arr2_radLevels, a₄, r_a, r_b]
              rcases hRadS a₁ hm1 with h1_lo | h1_hi
              · exact ⟨r_a, a₁, by dsimp [a₁]; ring,
                  fun y hy => ⟨by rw [← hGrS y hy]; exact h_ge_ra y hy,
                               by rw [← hGrS y hy]; exact h1_lo y hy⟩⟩
              · rcases hRadS a₂ hm2 with h2_lo | h2_hi
                · exact ⟨a₁, a₂, by dsimp [a₁, a₂]; ring,
                    fun y hy => ⟨by rw [← hGrS y hy]; exact h1_hi y hy,
                                 by rw [← hGrS y hy]; exact h2_lo y hy⟩⟩
                · rcases hRadS a₃ hm3 with h3_lo | h3_hi
                  · exact ⟨a₂, a₃, by dsimp [a₂, a₃]; ring,
                      fun y hy => ⟨by rw [← hGrS y hy]; exact h2_hi y hy,
                                   by rw [← hGrS y hy]; exact h3_lo y hy⟩⟩
                  · rcases hRadS a₄ hm4 with h4_lo | h4_hi
                    · exact ⟨a₃, a₄, by dsimp [a₃, a₄]; ring,
                        fun y hy => ⟨by rw [← hGrS y hy]; exact h3_hi y hy,
                                     by rw [← hGrS y hy]; exact h4_lo y hy⟩⟩
                    · exact ⟨a₄, r_b, by dsimp [a₄]; ring,
                        fun y hy => ⟨by rw [← hGrS y hy]; exact h4_hi y hy,
                                     by rw [← hGrS y hy]; exact h_le_rb y hy⟩⟩
            obtain ⟨lo, hi, hWidth, hBds⟩ := hSub5
            intro y₁ hy₁ y₂ hy₂
            obtain ⟨hlo1, hhi1⟩ := hBds y₁ hy₁
            obtain ⟨hlo2, hhi2⟩ := hBds y₂ hy₂
            have hDiff : g_th y₁ - g_th y₂ = (g_r y₁ - g_r y₂) / (r_b - r_a) := by
              dsimp [g_th]; rw [hAffEval, hAffEval]; ring
            have hAbsGr : |g_r y₁ - g_r y₂| ≤ (1 / 5 : ℝ) * (r_b - r_a) :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            rw [hDiff, abs_div, abs_of_pos hba_pos]
            exact (div_le_iff₀ hba_pos).mpr hAbsGr
        · rcases hRadS r_c hMem_rc with h_le_rc | h_ge_rc
          · refine ⟨AffineMap.const ℝ R3 (1 : ℝ), ?_, ?_⟩
            · intro y hy
              simp only [AffineMap.const_apply]
              have hrb : r_b ≤ plTorusDist (Φ_col y) := h_ge_rb y hy
              have hrc : plTorusDist (Φ_col y) ≤ r_c := h_le_rc y hy
              have h1_ge1 : 1 ≤ (plTorusDist (Φ_col y) - r_a) / (r_b - r_a) :=
                (one_le_div hba_pos).mpr (by linarith)
              have h2_ge1 : 1 ≤ (r_d - plTorusDist (Φ_col y)) / (r_d - r_c) :=
                (one_le_div hdc_pos).mpr (by linarith)
              change min 1 (min (max 0 ((plTorusDist (Φ_col y) - r_a) / (r_b - r_a)))
                (max 0 ((r_d - plTorusDist (Φ_col y)) / (r_d - r_c)))) = 1
              exact min_eq_left (le_min (le_trans h1_ge1 (le_max_right 0 _))
                (le_trans h2_ge1 (le_max_right 0 _)))
            · intro y₁ _ y₂ _
              simp only [AffineMap.const_apply, sub_self, abs_zero]
              norm_num
          · rcases hRadS r_d hMem_rd with h_le_rd | h_ge_rd
            · let g_th := affScale (-(r_d - r_c)⁻¹) (r_d * (r_d - r_c)⁻¹)
              refine ⟨g_th, ?_, ?_⟩
              · intro y hy
                have hrc : r_c ≤ plTorusDist (Φ_col y) := h_ge_rc y hy
                have hrd : plTorusDist (Φ_col y) ≤ r_d := h_le_rd y hy
                have h2_nn : 0 ≤ (r_d - plTorusDist (Φ_col y)) / (r_d - r_c) :=
                  div_nonneg (by linarith) (le_of_lt hdc_pos)
                have h2_le1 : (r_d - plTorusDist (Φ_col y)) / (r_d - r_c) ≤ 1 :=
                  (div_le_one hdc_pos).mpr (by linarith)
                have h1_ge1 : 1 ≤ (plTorusDist (Φ_col y) - r_a) / (r_b - r_a) :=
                  (one_le_div hba_pos).mpr (by linarith)
                have h1_max : 1 ≤ max (0 : ℝ) ((plTorusDist (Φ_col y) - r_a) / (r_b - r_a)) :=
                  le_trans h1_ge1 (le_max_right 0 _)
                change min 1 (min (max 0 ((plTorusDist (Φ_col y) - r_a) / (r_b - r_a)))
                  (max 0 ((r_d - plTorusDist (Φ_col y)) / (r_d - r_c)))) = g_th y
                rw [max_eq_right h2_nn, min_eq_right (le_trans h2_le1 h1_max),
                  min_eq_right h2_le1, hGrS y hy, hAffEval]
                ring
              · have hSub5 : ∃ lo hi : ℝ, hi - lo = (1 / 5 : ℝ) * (r_d - r_c) ∧
                    ∀ y ∈ S, lo ≤ g_r y ∧ g_r y ≤ hi := by
                  let c₁ := r_c + (1 / 5 : ℝ) * (r_d - r_c)
                  let c₂ := r_c + (2 / 5 : ℝ) * (r_d - r_c)
                  let c₃ := r_c + (3 / 5 : ℝ) * (r_d - r_c)
                  let c₄ := r_c + (4 / 5 : ℝ) * (r_d - r_c)
                  have hm1 : c₁ ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
                    simp [csus_arr2_radLevels, c₁, r_c, r_d]
                  have hm2 : c₂ ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
                    simp [csus_arr2_radLevels, c₂, r_c, r_d]
                  have hm3 : c₃ ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
                    simp [csus_arr2_radLevels, c₃, r_c, r_d]
                  have hm4 : c₄ ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
                    simp [csus_arr2_radLevels, c₄, r_c, r_d]
                  rcases hRadS c₁ hm1 with h1_lo | h1_hi
                  · exact ⟨r_c, c₁, by dsimp [c₁]; ring,
                      fun y hy => ⟨by rw [← hGrS y hy]; exact h_ge_rc y hy,
                                   by rw [← hGrS y hy]; exact h1_lo y hy⟩⟩
                  · rcases hRadS c₂ hm2 with h2_lo | h2_hi
                    · exact ⟨c₁, c₂, by dsimp [c₁, c₂]; ring,
                        fun y hy => ⟨by rw [← hGrS y hy]; exact h1_hi y hy,
                                     by rw [← hGrS y hy]; exact h2_lo y hy⟩⟩
                    · rcases hRadS c₃ hm3 with h3_lo | h3_hi
                      · exact ⟨c₂, c₃, by dsimp [c₂, c₃]; ring,
                          fun y hy => ⟨by rw [← hGrS y hy]; exact h2_hi y hy,
                                       by rw [← hGrS y hy]; exact h3_lo y hy⟩⟩
                      · rcases hRadS c₄ hm4 with h4_lo | h4_hi
                        · exact ⟨c₃, c₄, by dsimp [c₃, c₄]; ring,
                            fun y hy => ⟨by rw [← hGrS y hy]; exact h3_hi y hy,
                                         by rw [← hGrS y hy]; exact h4_lo y hy⟩⟩
                        · exact ⟨c₄, r_d, by dsimp [c₄]; ring,
                            fun y hy => ⟨by rw [← hGrS y hy]; exact h4_hi y hy,
                                         by rw [← hGrS y hy]; exact h_le_rd y hy⟩⟩
                obtain ⟨lo, hi, hWidth, hBds⟩ := hSub5
                intro y₁ hy₁ y₂ hy₂
                obtain ⟨hlo1, hhi1⟩ := hBds y₁ hy₁
                obtain ⟨hlo2, hhi2⟩ := hBds y₂ hy₂
                have hDiff : g_th y₁ - g_th y₂ = (g_r y₂ - g_r y₁) / (r_d - r_c) := by
                  dsimp [g_th]; rw [hAffEval, hAffEval]; ring
                have hAbsGr : |g_r y₂ - g_r y₁| ≤ (1 / 5 : ℝ) * (r_d - r_c) :=
                  abs_le.mpr ⟨by linarith, by linarith⟩
                rw [hDiff, abs_div, abs_of_pos hdc_pos]
                exact (div_le_iff₀ hdc_pos).mpr hAbsGr
            · refine ⟨AffineMap.const ℝ R3 (0 : ℝ), ?_, ?_⟩
              · intro y hy
                simp only [AffineMap.const_apply]
                have hrd : r_d ≤ plTorusDist (Φ_col y) := h_ge_rd y hy
                have h2 : (r_d - plTorusDist (Φ_col y)) / (r_d - r_c) ≤ 0 :=
                  div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hdc_pos)
                have hm2 : max (0 : ℝ) ((r_d - plTorusDist (Φ_col y)) / (r_d - r_c)) = 0 :=
                  max_eq_left h2
                change min 1 (min (max 0 ((plTorusDist (Φ_col y) - r_a) / (r_b - r_a)))
                  (max 0 ((r_d - plTorusDist (Φ_col y)) / (r_d - r_c)))) = 0
                rw [hm2, min_eq_right (le_max_left 0 _), min_eq_right zero_le_one]
              · intro y₁ _ y₂ _
                simp only [AffineMap.const_apply, sub_self, abs_zero]
                norm_num

    refine ⟨⟨A, hEqA.mono hSubSC⟩, ⟨g_r, hEqGr.mono hSubSC⟩, hTheta, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hU0 with h | h | h
      · left; exact fun y hy => h y (hSubSC hy)
      · right; left; exact fun y hy => h y (hSubSC hy)
      · right; right; exact fun y hy => h y (hSubSC hy)
    · rcases hU1 with h | h
      · left; exact fun y hy => h y (hSubSC hy)
      · right; exact fun y hy => h y (hSubSC hy)
    · intro r_cut hr
      have hr16 : r_cut ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
        simp only [csus_arr2_radLevels, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with h | h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))
      exact hRadS r_cut hr16
    · intro _hLeRB
      refine ⟨?_, ?_, ?_⟩
      · rcases hDiag1 with h | h
        · left; exact fun y hy => h y (hSubSC hy)
        · right; exact fun y hy => h y (hSubSC hy)
      · rcases hDiag2 with h | h
        · left; exact fun y hy => h y (hSubSC hy)
        · right; exact fun y hy => h y (hSubSC hy)
      · intro H hH h hh
        rcases hIn H hH h hh with h0 | h0
        · left; exact fun y hy => h0 y (hSubSC hy)
        · right; exact fun y hy => h0 y (hSubSC hy)
    · intro _hGeRC
      refine ⟨?_, ?_, ?_⟩
      · rcases hDiag1 with h | h
        · left; exact fun y hy => h y (hSubSC hy)
        · right; exact fun y hy => h y (hSubSC hy)
      · rcases hDiag2 with h | h
        · left; exact fun y hy => h y (hSubSC hy)
        · right; exact fun y hy => h y (hSubSC hy)
      · intro H hH h hh
        rcases hOut H hH h hh with h0 | h0
        · left; exact fun y hy => h0 y (hSubSC hy)
        · right; exact fun y hy => h0 y (hSubSC hy)

  obtain ⟨hColPin, hTetCellSlabs⟩ := hPillar3

  refine ⟨hK1_ne, hK1_nodup, hK1_det, hK1_inj, hK1_carr, hSdPsi,
    hVS1_mem, hVS1_full, ?_, ?_⟩
  · intro u hu
    dsimp only
    intro hColOr
    exact hColPin ((sdCombMan K₀).pos u) ((hVS1_mem u).mp hu) hColOr
  · change ∀ t₁ ∈ sdTets K₀, _
    intro t₁ ht₁
    dsimp only
    obtain ⟨t₀, ht₀, hVerts1⟩ := hK1_inC t₁ ht₁
    obtain ⟨C, hConvC, hVerts0, hAffA, hAffGr, hU0, hU1, hRad,
      hDiag1, hDiag2, hIn, hOut⟩ := hTetC t₀ ht₀
    have hV1 := hVerts1 C hConvC hVerts0
    exact hTetCellSlabs
      ((sdCombMan K₀).pos t₁.1, (sdCombMan K₀).pos t₁.2.1,
       (sdCombMan K₀).pos t₁.2.2.1, (sdCombMan K₀).pos t₁.2.2.2)
      C (hK1_det t₁ ht₁) hConvC
      (hV1 t₁.1 (by simp [tetFinset]))
      (hV1 t₁.2.1 (by simp [tetFinset]))
      (hV1 t₁.2.2.1 (by simp [tetFinset]))
      (hV1 t₁.2.2.2 (by simp [tetFinset]))
      hAffA hAffGr hU0 hU1 hRad hDiag1 hDiag2 hIn hOut

