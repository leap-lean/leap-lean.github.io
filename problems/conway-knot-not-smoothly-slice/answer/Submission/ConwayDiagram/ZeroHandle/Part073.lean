import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part029
import Submission.ConwayDiagram.ZeroHandle.Part071
import Submission.ConwayDiagram.ZeroHandle.Part072

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1sb_rel_join_coherent_orientation : ∀ (K₁ : ZHCombMan3) (δ_mesh : ℝ) (M_grid : ℕ) (ℒ : List (Fin K₁.n → ℝ)),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      K₁.tets ≠ [] →
      (K₁.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K₁.tets, (zhTetFinset t).card = 4) →
      (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, t₁ ≠ t₂ → ∀ a b c : Fin K₁.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) →
      FC1SBLocalArrGlueSpec K₁ δ_mesh M_grid ℒ →
      let K' := fc1sbBuildCombMan K₁ M_grid ℒ
      ∀ t₁' ∈ K'.tets, ∀ t₂' ∈ K'.tets, t₁' ≠ t₂' → ∀ a b c : Fin K'.n,
        ¬ (zhTetHasOrientedFace t₁' a b c = true ∧ zhTetHasOrientedFace t₂' a b c = true) :=
by
  classical
  
  have hEvenCycleShift : ∀ {m : ℕ} (u v w a b c d : Fin m) (x : Fin m → R3),
      zhEvenCycle3 u v w a b c = true →
      ({a, b, c, d} : Finset (Fin m)) = {u, v, w, d} ∧
      det3Vec (x b - x a) (x c - x a) (x d - x a) =
        det3Vec (x v - x u) (x w - x u) (x d - x u) := by
    intro m u v w a b c d x h
    rw [zhEvenCycle3, decide_eq_true_iff] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, by simp [det3Vec]; ring⟩
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
    · refine ⟨?_, by simp [det3Vec]; ring⟩
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp

  have hOriFaceSign : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (a b c : Fin m)
      (x : Fin m → R3),
      zhTetHasOrientedFace t a b c = true →
      ∃ d : Fin m,
        zhTetFinset t = {a, b, c, d} ∧
        det3Vec (x b - x a) (x c - x a) (x d - x a) =
          - det3Vec (x t.2.1 - x t.1) (x t.2.2.1 - x t.1) (x t.2.2.2 - x t.1) := by
    intro m t a b c x h
    unfold zhTetHasOrientedFace at h
    simp only [Bool.or_eq_true] at h
    rcases h with ((h1 | h2) | h3) | h4
    · obtain ⟨hset, hdet⟩ := hEvenCycleShift t.2.1 t.2.2.1 t.2.2.2 a b c t.1 x h1
      refine ⟨t.1, ?_, ?_⟩
      · rw [hset]; ext z; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      · rw [hdet]; simp [det3Vec]; ring
    · obtain ⟨hset, hdet⟩ := hEvenCycleShift t.1 t.2.2.2 t.2.2.1 a b c t.2.1 x h2
      refine ⟨t.2.1, ?_, ?_⟩
      · rw [hset]; ext z; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      · rw [hdet]; simp [det3Vec]; ring
    · obtain ⟨hset, hdet⟩ := hEvenCycleShift t.1 t.2.1 t.2.2.2 a b c t.2.2.1 x h3
      refine ⟨t.2.2.1, ?_, ?_⟩
      · rw [hset]; ext z; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      · rw [hdet]; simp [det3Vec]; ring
    · obtain ⟨hset, hdet⟩ := hEvenCycleShift t.1 t.2.2.1 t.2.1 a b c t.2.2.2 x h4
      refine ⟨t.2.2.2, ?_, ?_⟩
      · rw [hset]; ext z; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      · rw [hdet]; simp [det3Vec]; ring

  have hEvenCycleDichot : ∀ {m : ℕ} (x y z v₀ v₁ v₂ : Fin m),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      v₀ ∈ ({x, y, z} : Finset (Fin m)) →
      v₁ ∈ ({x, y, z} : Finset (Fin m)) →
      v₂ ∈ ({x, y, z} : Finset (Fin m)) →
      zhEvenCycle3 x y z v₀ v₁ v₂ = true ∨ zhEvenCycle3 x y z v₀ v₂ v₁ = true := by
    intro m x y z v₀ v₁ v₂ hv01 hv02 hv12 hm0 hm1 hm2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
    simp only [zhEvenCycle3, decide_eq_true_iff]
    rcases hm0 with rfl | rfl | rfl <;>
      rcases hm1 with rfl | rfl | rfl <;>
      rcases hm2 with rfl | rfl | rfl <;>
      first
      | contradiction
      | exact Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)
      | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      | exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      | exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

  have hOriFaceDichot : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (v₀ v₁ v₂ u : Fin m),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      u ∉ ({v₀, v₁, v₂} : Finset (Fin m)) →
      zhTetFinset t = {v₀, v₁, v₂, u} →
      zhTetHasOrientedFace t v₀ v₁ v₂ = true ∨ zhTetHasOrientedFace t v₀ v₂ v₁ = true := by
    intro m t v₀ v₁ v₂ u hv01 hv02 hv12 hu_not hset
    have hv0u : v₀ ≠ u := fun h => hu_not (by simp [h])
    have hv1u : v₁ ≠ u := fun h => hu_not (by simp [h])
    have hv2u : v₂ ≠ u := fun h => hu_not (by simp [h])
    have hu_in : u ∈ zhTetFinset t := by rw [hset]; simp
    have hv0_in : v₀ ∈ zhTetFinset t := by rw [hset]; simp
    have hv1_in : v₁ ∈ zhTetFinset t := by rw [hset]; simp
    have hv2_in : v₂ ∈ zhTetFinset t := by rw [hset]; simp
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_in hv0_in hv1_in hv2_in
    unfold zhTetHasOrientedFace
    simp only [Bool.or_eq_true]
    rcases hu_in with rfl | rfl | rfl | rfl
    · have h0 : v₀ ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)) := by
        rcases hv0_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hv0u | simp
      have h1 : v₁ ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)) := by
        rcases hv1_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hv1u | simp
      have h2 : v₂ ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin m)) := by
        rcases hv2_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hv2u | simp
      rcases hEvenCycleDichot t.2.1 t.2.2.1 t.2.2.2 v₀ v₁ v₂ hv01 hv02 hv12 h0 h1 h2 with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
    · have h0 : v₀ ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin m)) := by
        rcases hv0_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hv0u | simp
      have h1 : v₁ ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin m)) := by
        rcases hv1_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hv1u | simp
      have h2 : v₂ ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin m)) := by
        rcases hv2_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hv2u | simp
      rcases hEvenCycleDichot t.1 t.2.2.2 t.2.2.1 v₀ v₁ v₂ hv01 hv02 hv12 h0 h1 h2 with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
    · have h0 : v₀ ∈ ({t.1, t.2.1, t.2.2.2} : Finset (Fin m)) := by
        rcases hv0_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hv0u | simp
      have h1 : v₁ ∈ ({t.1, t.2.1, t.2.2.2} : Finset (Fin m)) := by
        rcases hv1_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hv1u | simp
      have h2 : v₂ ∈ ({t.1, t.2.1, t.2.2.2} : Finset (Fin m)) := by
        rcases hv2_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hv2u | simp
      rcases hEvenCycleDichot t.1 t.2.1 t.2.2.2 v₀ v₁ v₂ hv01 hv02 hv12 h0 h1 h2 with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr (Or.inl (Or.inr h))
    · have h0 : v₀ ∈ ({t.1, t.2.2.1, t.2.1} : Finset (Fin m)) := by
        rcases hv0_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hv0u | simp
      have h1 : v₁ ∈ ({t.1, t.2.2.1, t.2.1} : Finset (Fin m)) := by
        rcases hv1_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hv1u | simp
      have h2 : v₂ ∈ ({t.1, t.2.2.1, t.2.1} : Finset (Fin m)) := by
        rcases hv2_in with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hv2u | simp
      rcases hEvenCycleDichot t.1 t.2.2.1 t.2.1 v₀ v₁ v₂ hv01 hv02 hv12 h0 h1 h2 with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

  have hDetLinComb : ∀ (A₁ A₂ A₃ u v w : R3),
      det3Vec (u 0 • A₁ + u 1 • A₂ + u 2 • A₃)
              (v 0 • A₁ + v 1 • A₂ + v 2 • A₃)
              (w 0 • A₁ + w 1 • A₂ + w 2 • A₃) =
        det3Vec A₁ A₂ A₃ * det3Vec u v w := by
    intro A₁ A₂ A₃ u v w
    simp [det3Vec]
    ring

  have hCramerInterior : ∀ (x_a x_b x_c y₁ y₂ : R3),
      det3Vec (x_b - x_a) (x_c - x_a) (y₁ - x_a) < 0 →
      det3Vec (x_b - x_a) (x_c - x_a) (y₂ - x_a) < 0 →
      ∃ (lam₁ lam₂ : Fin 4 → ℝ),
        (∀ j : Fin 4, 0 < lam₁ j) ∧ (∑ j : Fin 4, lam₁ j = 1) ∧
        (∀ j : Fin 4, 0 < lam₂ j) ∧ (∑ j : Fin 4, lam₂ j = 1) ∧
        lam₁ 0 • x_a + lam₁ 1 • x_b + lam₁ 2 • x_c + lam₁ 3 • y₁ =
          lam₂ 0 • x_a + lam₂ 1 • x_b + lam₂ 2 • x_c + lam₂ 3 • y₂ := by
    intro x_a x_b x_c y₁ y₂ hD₁ hD₂
    let e₁ : R3 := x_b - x_a
    let e₂ : R3 := x_c - x_a
    let v₁ : R3 := y₁ - x_a
    let v₂ : R3 := y₂ - x_a
    let D₁ : ℝ := det3Vec e₁ e₂ v₁
    let D₂ : ℝ := det3Vec e₁ e₂ v₂
    have hD₁_ne : D₁ ≠ 0 := ne_of_lt hD₁
    have hPoly : D₁ • v₂ =
        (det3Vec v₂ e₂ v₁) • e₁ + (det3Vec e₁ v₂ v₁) • e₂ + D₂ • v₁ := by
      ext i
      fin_cases i <;> (simp [D₁, D₂, det3Vec]; ring)
    let α₁ : ℝ := det3Vec v₂ e₂ v₁ / D₁
    let α₂ : ℝ := det3Vec e₁ v₂ v₁ / D₁
    let γ : ℝ := D₂ / D₁
    have hγ_pos : 0 < γ := div_pos_of_neg_of_neg hD₂ hD₁
    have hEq_D₁ : D₁ • v₂ = D₁ • (α₁ • e₁ + α₂ • e₂ + γ • v₁) := by
      rw [hPoly, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        mul_div_cancel₀ _ hD₁_ne, mul_div_cancel₀ _ hD₁_ne, mul_div_cancel₀ _ hD₁_ne]
    have hv₂_eq : v₂ = α₁ • e₁ + α₂ • e₂ + γ • v₁ := by
      ext i
      have hi := congrArg (fun v : R3 => v i) hEq_D₁
      simp only [PiLp.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ hD₁_ne hi
    let α₀ : ℝ := 1 - α₁ - α₂ - γ
    have hy₂_eq : y₂ = α₀ • x_a + α₁ • x_b + α₂ • x_c + γ • y₁ := by
      have hv : y₂ = x_a + v₂ := by dsimp [v₂]; abel
      rw [hv, hv₂_eq]
      ext i
      simp [α₀, e₁, e₂, v₁]
      ring
    let M : ℝ := 1 + |α₀| + |α₁| + |α₂|
    have hM_ge1 : 1 ≤ M := by
      dsimp [M]
      linarith [abs_nonneg α₀, abs_nonneg α₁, abs_nonneg α₂]
    have h4M_pos : 0 < 4 * M := by linarith
    let ε : ℝ := 1 / (4 * M)
    have hε_pos : 0 < ε := one_div_pos.mpr h4M_pos
    have h4M_ε : 4 * M * ε = 1 := mul_one_div_cancel (ne_of_gt h4M_pos)
    have hPosHelper : ∀ c : ℝ, |c| ≤ M - 1 → 0 < (1 - ε) / 3 + ε * c := by
      intro c hc
      have hmul : 4 * M * ((1 - ε) / 3 + ε * c) = (4 * M - 1) / 3 + c := by
        calc 4 * M * ((1 - ε) / 3 + ε * c)
            = (4 * M - 4 * M * ε) / 3 + (4 * M * ε) * c := by ring
          _ = (4 * M - 1) / 3 + c := by rw [h4M_ε, one_mul]
      have hpos_prod : 0 < 4 * M * ((1 - ε) / 3 + ε * c) := by
        rw [hmul]
        linarith [neg_abs_le c, abs_nonneg c]
      by_contra hle
      have hnonpos : 4 * M * ((1 - ε) / 3 + ε * c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt h4M_pos) (le_of_not_gt hle)
      linarith
    let lam₁ : Fin 4 → ℝ :=
      ![(1 - ε) / 3 + ε * α₀, (1 - ε) / 3 + ε * α₁, (1 - ε) / 3 + ε * α₂, ε * γ]
    let lam₂ : Fin 4 → ℝ :=
      ![(1 - ε) / 3, (1 - ε) / 3, (1 - ε) / 3, ε]
    refine ⟨lam₁, lam₂, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact hPosHelper α₀ (by dsimp [M]; linarith [abs_nonneg α₁, abs_nonneg α₂])
      · exact hPosHelper α₁ (by dsimp [M]; linarith [abs_nonneg α₀, abs_nonneg α₂])
      · exact hPosHelper α₂ (by dsimp [M]; linarith [abs_nonneg α₀, abs_nonneg α₁])
      · exact mul_pos hε_pos hγ_pos
    · rw [Fin.sum_univ_four]
      dsimp [lam₁, α₀]
      ring
    · have h4ε_le : 4 * ε ≤ 4 * M * ε :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε_pos)
      have h1mε_pos : 0 < (1 - ε) / 3 := by linarith
      intro j
      fin_cases j
      · dsimp [lam₂]; exact h1mε_pos
      · dsimp [lam₂]; exact h1mε_pos
      · dsimp [lam₂]; exact h1mε_pos
      · dsimp [lam₂]; exact hε_pos
    · rw [Fin.sum_univ_four]
      dsimp [lam₂]
      ring
    · rw [hy₂_eq]
      ext i
      simp [lam₁, lam₂]
      ring

  have hOrientInStdSpec : ∀ {N : ℕ} (x : Fin N → R3) (p₀ p₁ p₂ p₃ : R3)
      (q : Fin N × Fin N × Fin N × Fin N),
      x q.1 = p₀ → x q.2.1 = p₁ → x q.2.2.1 = p₂ → x q.2.2.2 = p₃ →
      det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) ≠ 0 →
      let t' := fc1sbOrientInStd p₀ p₁ p₂ p₃ q
      zhTetFinset t' = {q.1, q.2.1, q.2.2.1, q.2.2.2} ∧
      0 < det3Vec (x t'.2.1 - x t'.1) (x t'.2.2.1 - x t'.1) (x t'.2.2.2 - x t'.1) ∧
      (q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
       q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2) := by
    intro N x p₀ p₁ p₂ p₃ q hx0 hx1 hx2 hx3 hne
    have hdist : q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; apply hne; have hp : p₁ = p₀ := by rw [← hx1, ← hx0, h]
        rw [hp]; simp [det3Vec]
      · intro h; apply hne; have hp : p₂ = p₀ := by rw [← hx2, ← hx0, h]
        rw [hp]; simp [det3Vec]
      · intro h; apply hne; have hp : p₃ = p₀ := by rw [← hx3, ← hx0, h]
        rw [hp]; simp [det3Vec]
      · intro h; apply hne; have hp : p₁ = p₂ := by rw [← hx1, ← hx2, h]
        rw [hp]; simp [det3Vec]; ring
      · intro h; apply hne; have hp : p₁ = p₃ := by rw [← hx1, ← hx3, h]
        rw [hp]; simp [det3Vec]; ring
      · intro h; apply hne; have hp : p₂ = p₃ := by rw [← hx2, ← hx3, h]
        rw [hp]; simp [det3Vec]; ring
    dsimp only [fc1sbOrientInStd]
    by_cases hpos : 0 < det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀)
    · rw [if_pos hpos]
      refine ⟨rfl, ?_, hdist⟩
      rw [hx0, hx1, hx2, hx3]
      exact hpos
    · rw [if_neg hpos]
      refine ⟨?_, ?_, hdist⟩
      · ext z; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      · dsimp only
        rw [hx0, hx1, hx2, hx3]
        have hlt : det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) < 0 :=
          lt_of_le_of_ne (le_of_not_gt hpos) hne
        have hswap : det3Vec (p₂ - p₀) (p₁ - p₀) (p₃ - p₀) =
            - det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) := by
          simp [det3Vec]; ring
        linarith

  have hExpandSimp4 : ∀ {N : ℕ} (x : Fin N → R3) (q₀ q₁ q₂ q₃ : Fin N) (z : Fin N → ℝ),
      (q₀ ≠ q₁ ∧ q₀ ≠ q₂ ∧ q₀ ≠ q₃ ∧ q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃) →
      z ∈ zhSimplexCarrier N {q₀, q₁, q₂, q₃} →
      z q₀ + z q₁ + z q₂ + z q₃ = 1 ∧
      (∑ q : Fin N, z q • x q) = z q₀ • x q₀ + z q₁ • x q₁ + z q₂ • x q₂ + z q₃ • x q₃ := by
    intro N x q₀ q₁ q₂ q₃ z ⟨h01, h02, h03, h12, h13, h23⟩ hz
    have hsub1 : (∑ q ∈ ({q₀, q₁, q₂, q₃} : Finset (Fin N)), z q) = ∑ q : Fin N, z q :=
      Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hz.2.2 q hq)
    have hsub2 : (∑ q ∈ ({q₀, q₁, q₂, q₃} : Finset (Fin N)), z q • x q) =
        ∑ q : Fin N, z q • x q :=
      Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => by simp [hz.2.2 q hq])
    have hm0 : q₀ ∉ ({q₁, q₂, q₃} : Finset (Fin N)) := by simp [h01, h02, h03]
    have hm1 : q₁ ∉ ({q₂, q₃} : Finset (Fin N)) := by simp [h12, h13]
    have hm2 : q₂ ∉ ({q₃} : Finset (Fin N)) := by simp [h23]
    rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
      Finset.sum_singleton] at hsub1 hsub2
    refine ⟨?_, ?_⟩
    · linarith [hz.2.1]
    · rw [← hsub2]; abel

  have hBuildSimp4 : ∀ {N : ℕ} (x : Fin N → R3) (a b c d : Fin N) (lam : Fin 4 → ℝ)
      (s : Finset (Fin N)),
      s = {a, b, c, d} →
      (∀ j : Fin 4, 0 < lam j) →
      (∑ j : Fin 4, lam j = 1) →
      ∃ z : Fin N → ℝ,
        z ∈ zhSimplexCarrier N s ∧
        (∀ q ∈ s, 0 < z q) ∧
        (∑ q : Fin N, z q • x q) = lam 0 • x a + lam 1 • x b + lam 2 • x c + lam 3 • x d := by
    intro N x a b c d lam s hs hpos hsum
    subst hs
    let z : Fin N → ℝ :=
      lam 0 • Pi.single a (1 : ℝ) + lam 1 • Pi.single b (1 : ℝ) +
      lam 2 • Pi.single c (1 : ℝ) + lam 3 • Pi.single d (1 : ℝ)
    have hnn_single : ∀ (p q : Fin N), 0 ≤ (Pi.single p (1 : ℝ) : Fin N → ℝ) q := by
      intro p q
      by_cases h : q = p
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    have hsum_single_vec : ∀ (c₀ : ℝ) (p : Fin N),
        (∑ q : Fin N, (c₀ * (Pi.single p (1 : ℝ) : Fin N → ℝ) q) • x q) = c₀ • x p := by
      intro c₀ p
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    refine ⟨z, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro q
      dsimp [z]
      have h0 := mul_nonneg (le_of_lt (hpos 0)) (hnn_single a q)
      have h1 := mul_nonneg (le_of_lt (hpos 1)) (hnn_single b q)
      have h2 := mul_nonneg (le_of_lt (hpos 2)) (hnn_single c q)
      have h3 := mul_nonneg (le_of_lt (hpos 3)) (hnn_single d q)
      linarith
    · dsimp [z]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
      rw [Fin.sum_univ_four] at hsum
      exact hsum
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      rcases hq with ⟨hqa, hqb, hqc, hqd⟩
      dsimp [z]
      simp [Pi.single_eq_of_ne hqa, Pi.single_eq_of_ne hqb,
        Pi.single_eq_of_ne hqc, Pi.single_eq_of_ne hqd]
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have h0 := mul_nonneg (le_of_lt (hpos 0)) (hnn_single a q)
      have h1 := mul_nonneg (le_of_lt (hpos 1)) (hnn_single b q)
      have h2 := mul_nonneg (le_of_lt (hpos 2)) (hnn_single c q)
      have h3 := mul_nonneg (le_of_lt (hpos 3)) (hnn_single d q)
      rcases hq with rfl | rfl | rfl | rfl
      · have hp : (lam 0 • Pi.single q (1 : ℝ) : Fin N → ℝ) q = lam 0 := by simp
        dsimp [z] at *; linarith [hpos 0]
      · have hp : (lam 1 • Pi.single q (1 : ℝ) : Fin N → ℝ) q = lam 1 := by simp
        dsimp [z] at *; linarith [hpos 1]
      · have hp : (lam 2 • Pi.single q (1 : ℝ) : Fin N → ℝ) q = lam 2 := by simp
        dsimp [z] at *; linarith [hpos 2]
      · have hp : (lam 3 • Pi.single q (1 : ℝ) : Fin N → ℝ) q = lam 3 := by simp
        dsimp [z] at *; linarith [hpos 3]
    · dsimp [z]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
      rw [hsum_single_vec, hsum_single_vec, hsum_single_vec, hsum_single_vec]

  have hArrPtSignComb2 : ∀ (planes : List (R3 × ℝ)) (p q : R3) (α β : ℝ),
      arrSignLe (arrPtSign planes p) (arrPtSign planes q) →
      0 ≤ α → 0 < β → α + β = 1 →
      arrPtSign planes (α • p + β • q) = arrPtSign planes q := by
    intro planes p q α β hle hα hβ hαβ
    funext i
    have hi := hle i
    dsimp [arrPtSign] at hi ⊢
    set pl := planes[i.val]'i.isLt
    have hlin : inner ℝ pl.1 (α • p + β • q) = α * inner ℝ pl.1 p + β * inner ℝ pl.1 q := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [hlin]
    rcases lt_trichotomy (inner ℝ pl.1 q) pl.2 with hq_lt | hq_eq | hq_gt
    · rw [if_pos hq_lt] at hi ⊢
      have hp_le : inner ℝ pl.1 p ≤ pl.2 := by
        by_cases hp_lt : inner ℝ pl.1 p < pl.2
        · exact le_of_lt hp_lt
        · rw [if_neg hp_lt] at hi
          by_cases hp_eq : inner ℝ pl.1 p = pl.2
          · exact le_of_eq hp_eq
          · rw [if_neg hp_eq] at hi
            rcases hi with h20 | h21
            · nomatch h20
            · nomatch h21
      have hcomb_lt : α * inner ℝ pl.1 p + β * inner ℝ pl.1 q < pl.2 := by
        calc α * inner ℝ pl.1 p + β * inner ℝ pl.1 q
            < α * pl.2 + β * pl.2 :=
              add_lt_add_of_le_of_lt
                (mul_le_mul_of_nonneg_left hp_le hα)
                (mul_lt_mul_of_pos_left hq_lt hβ)
          _ = (α + β) * pl.2 := by ring
          _ = pl.2 := by rw [hαβ, one_mul]
      exact if_pos hcomb_lt
    · have hq_nlt : ¬ inner ℝ pl.1 q < pl.2 := not_lt.mpr (le_of_eq hq_eq.symm)
      rw [if_neg hq_nlt, if_pos hq_eq] at hi ⊢
      have hp_eq : inner ℝ pl.1 p = pl.2 := by
        by_cases hp_lt : inner ℝ pl.1 p < pl.2
        · rw [if_pos hp_lt] at hi
          rcases hi with h01 | h01 <;> nomatch h01
        · rw [if_neg hp_lt] at hi
          by_cases hp_e : inner ℝ pl.1 p = pl.2
          · exact hp_e
          · rw [if_neg hp_e] at hi
            rcases hi with h21 | h21 <;> nomatch h21
      have hcomb_eq : α * inner ℝ pl.1 p + β * inner ℝ pl.1 q = pl.2 := by
        rw [hp_eq, hq_eq]; calc α * pl.2 + β * pl.2 = (α + β) * pl.2 := by ring
          _ = pl.2 := by rw [hαβ, one_mul]
      rw [hcomb_eq, if_neg (lt_irrefl _), if_pos rfl]
    · have hq_nlt : ¬ inner ℝ pl.1 q < pl.2 := not_lt.mpr (le_of_lt hq_gt)
      have hq_neq : inner ℝ pl.1 q ≠ pl.2 := ne_of_gt hq_gt
      rw [if_neg hq_nlt, if_neg hq_neq] at hi ⊢
      have hp_ge : pl.2 ≤ inner ℝ pl.1 p := by
        by_cases hp_lt : inner ℝ pl.1 p < pl.2
        · rw [if_pos hp_lt] at hi
          rcases hi with h02 | h01
          · nomatch h02
          · nomatch h01
        · exact not_lt.mp hp_lt
      have hcomb_gt : pl.2 < α * inner ℝ pl.1 p + β * inner ℝ pl.1 q := by
        calc pl.2 = (α + β) * pl.2 := by rw [hαβ, one_mul]
          _ = α * pl.2 + β * pl.2 := by ring
          _ < α * inner ℝ pl.1 p + β * inner ℝ pl.1 q :=
              add_lt_add_of_le_of_lt
                (mul_le_mul_of_nonneg_left hp_ge hα)
                (mul_lt_mul_of_pos_left hq_gt hβ)
      rw [if_neg (not_lt.mpr (le_of_lt hcomb_gt)), if_neg (ne_of_gt hcomb_gt)]

  have hPeelTopBary : ∀ (planes : List (R3 × ℝ))
      (p p' : R3) (τ τ' : ArrSign planes.length)
      (α β α' β' : ℝ),
      let u := arrBary planes 2 τ
      let u' := arrBary planes 2 τ'
      arrPtSign planes u = τ →
      arrPtSign planes u' = τ' →
      arrSignLe (arrPtSign planes p) τ →
      arrPtSign planes p ≠ τ →
      arrSignLe (arrPtSign planes p') τ' →
      arrPtSign planes p' ≠ τ' →
      0 < α → 0 < β → α + β = 1 →
      0 < α' → 0 < β' → α' + β' = 1 →
      α • p + β • u = α' • p' + β' • u' →
      τ = τ' ∧ β = β' ∧ p = p' := by
    intro planes p p' τ τ' α β α' β' u u' hu hu' hle hne hle' hne'
      hα hβ hαβ hα' hβ' hα'β' hcomb
    have hL : arrPtSign planes (α • p + β • u) = τ := by
      rw [hArrPtSignComb2 planes p u α β (by rwa [hu]) (le_of_lt hα) hβ hαβ, hu]
    have hR : arrPtSign planes (α' • p' + β' • u') = τ' := by
      rw [hArrPtSignComb2 planes p' u' α' β' (by rwa [hu']) (le_of_lt hα') hβ' hα'β', hu']
    have hτ : τ = τ' := by rw [← hL, hcomb, hR]
    have hu_eq : u = u' := congrArg (arrBary planes 2) hτ
    rw [← hu_eq] at hcomb
    have hβ_eq : β = β' := by
      rcases lt_trichotomy β β' with hlt | heq | hgt
      · exfalso
        have hp_eq : p = (α' / α) • p' + ((β' - β) / α) • u := by
          ext i
          have hi := congrArg (fun v : R3 => v i) hcomb
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          exact mul_left_cancel₀ (ne_of_gt hα) (by
            calc α * p i = α' * p' i + (β' - β) * u i := by linarith
              _ = α * (α' / α * p' i + (β' - β) / α * u i) := by
                  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hα),
                    ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hα)])
        have hle_p'u : arrSignLe (arrPtSign planes p') (arrPtSign planes u) := by
          rw [hu, hτ]; exact hle'
        have hsign_p : arrPtSign planes p = τ := by
          rw [hp_eq, hArrPtSignComb2 planes p' u (α' / α) ((β' - β) / α) hle_p'u
            (div_nonneg (le_of_lt hα') (le_of_lt hα)) (div_pos (by linarith) hα)
            (by rw [← add_div, div_eq_iff (ne_of_gt hα)]; linarith), hu]
        exact hne hsign_p
      · exact heq
      · exfalso
        have hp'_eq : p' = (α / α') • p + ((β - β') / α') • u := by
          ext i
          have hi := congrArg (fun v : R3 => v i) hcomb
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          exact mul_left_cancel₀ (ne_of_gt hα') (by
            calc α' * p' i = α * p i + (β - β') * u i := by linarith
              _ = α' * (α / α' * p i + (β - β') / α' * u i) := by
                  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hα'),
                    ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hα')])
        have hle_pu : arrSignLe (arrPtSign planes p) (arrPtSign planes u) := by
          rw [hu]; exact hle
        have hsign_p' : arrPtSign planes p' = τ' := by
          rw [hp'_eq, hArrPtSignComb2 planes p u (α / α') ((β - β') / α') hle_pu
            (div_nonneg (le_of_lt hα) (le_of_lt hα')) (div_pos (by linarith) hα')
            (by rw [← add_div, div_eq_iff (ne_of_gt hα')]; linarith), hu, hτ]
        exact hne' hsign_p'
    have hα_eq : α = α' := by linarith
    have hp_eq : p = p' := by
      ext i
      have hi := congrArg (fun v : R3 => v i) hcomb
      rw [← hβ_eq, ← hα_eq] at hi
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ (ne_of_gt hα) (by linarith)
    exact ⟨hτ, hβ_eq, hp_eq⟩

  have hPeel2 : ∀ (planes : List (R3 × ℝ))
      (τ₀ τ₁ τ'₀ τ'₁ : ArrSign planes.length)
      (α₀ α₁ α'₀ α'₁ : ℝ),
      let u₀ := arrBary planes 2 τ₀
      let u₁ := arrBary planes 2 τ₁
      let u'₀ := arrBary planes 2 τ'₀
      let u'₁ := arrBary planes 2 τ'₁
      arrPtSign planes u₀ = τ₀ →
      arrPtSign planes u₁ = τ₁ →
      arrPtSign planes u'₀ = τ'₀ →
      arrPtSign planes u'₁ = τ'₁ →
      τ₀ ≠ τ₁ → τ'₀ ≠ τ'₁ →
      arrSignLe τ₀ τ₁ → arrSignLe τ'₀ τ'₁ →
      0 < α₀ → 0 < α₁ → α₀ + α₁ = 1 →
      0 < α'₀ → 0 < α'₁ → α'₀ + α'₁ = 1 →
      α₀ • u₀ + α₁ • u₁ = α'₀ • u'₀ + α'₁ • u'₁ →
      τ₀ = τ'₀ ∧ τ₁ = τ'₁ := by
    intro planes τ₀ τ₁ τ'₀ τ'₁ α₀ α₁ α'₀ α'₁ u₀ u₁ u'₀ u'₁
      hu₀ hu₁ hu'₀ hu'₁ hne01 hne'01 hle01 hle'01
      hα₀ hα₁ hsum hα'₀ hα'₁ hsum' hcomb
    obtain ⟨hτ₁, _, hu₀_eq⟩ := hPeelTopBary planes u₀ u'₀ τ₁ τ'₁ α₀ α₁ α'₀ α'₁
      hu₁ hu'₁ (by rwa [hu₀]) (by rwa [hu₀]) (by rwa [hu'₀]) (by rwa [hu'₀])
      hα₀ hα₁ hsum hα'₀ hα'₁ hsum' hcomb
    have hτ₀ : τ₀ = τ'₀ := by rw [← hu₀, hu₀_eq, hu'₀]
    exact ⟨hτ₀, hτ₁⟩

  have hPeel3 : ∀ (planes : List (R3 × ℝ))
      (τ₀ τ₁ τ₂ τ'₀ τ'₁ τ'₂ : ArrSign planes.length)
      (α₀ α₁ α₂ α'₀ α'₁ α'₂ : ℝ),
      let u₀ := arrBary planes 2 τ₀
      let u₁ := arrBary planes 2 τ₁
      let u₂ := arrBary planes 2 τ₂
      let u'₀ := arrBary planes 2 τ'₀
      let u'₁ := arrBary planes 2 τ'₁
      let u'₂ := arrBary planes 2 τ'₂
      arrPtSign planes u₀ = τ₀ →
      arrPtSign planes u₁ = τ₁ →
      arrPtSign planes u₂ = τ₂ →
      arrPtSign planes u'₀ = τ'₀ →
      arrPtSign planes u'₁ = τ'₁ →
      arrPtSign planes u'₂ = τ'₂ →
      τ₀ ≠ τ₁ → τ₁ ≠ τ₂ →
      τ'₀ ≠ τ'₁ → τ'₁ ≠ τ'₂ →
      arrSignLe τ₀ τ₁ → arrSignLe τ₁ τ₂ →
      arrSignLe τ'₀ τ'₁ → arrSignLe τ'₁ τ'₂ →
      0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 →
      0 < α'₀ → 0 < α'₁ → 0 < α'₂ → α'₀ + α'₁ + α'₂ = 1 →
      α₀ • u₀ + α₁ • u₁ + α₂ • u₂ = α'₀ • u'₀ + α'₁ • u'₁ + α'₂ • u'₂ →
      τ₀ = τ'₀ ∧ τ₁ = τ'₁ ∧ τ₂ = τ'₂ := by
    intro planes τ₀ τ₁ τ₂ τ'₀ τ'₁ τ'₂ α₀ α₁ α₂ α'₀ α'₁ α'₂
      u₀ u₁ u₂ u'₀ u'₁ u'₂ hu₀ hu₁ hu₂ hu'₀ hu'₁ hu'₂
      hne01 hne12 hne'01 hne'12 hle01 hle12 hle'01 hle'12
      hα₀ hα₁ hα₂ hsum hα'₀ hα'₁ hα'₂ hsum' hcomb
    let s : ℝ := α₀ + α₁
    let s' : ℝ := α'₀ + α'₁
    have hs : 0 < s := by dsimp [s]; linarith
    have hs' : 0 < s' := by dsimp [s']; linarith
    let p : R3 := (α₀ / s) • u₀ + (α₁ / s) • u₁
    let p' : R3 := (α'₀ / s') • u'₀ + (α'₁ / s') • u'₁
    have hp_sign : arrPtSign planes p = τ₁ := by
      dsimp [p]
      rw [hArrPtSignComb2 planes u₀ u₁ (α₀ / s) (α₁ / s) (by rw [hu₀, hu₁]; exact hle01)
        (div_nonneg (le_of_lt hα₀) (le_of_lt hs)) (div_pos hα₁ hs)
        (by rw [← add_div, div_self (ne_of_gt hs)]), hu₁]
    have hp'_sign : arrPtSign planes p' = τ'₁ := by
      dsimp [p']
      rw [hArrPtSignComb2 planes u'₀ u'₁ (α'₀ / s') (α'₁ / s') (by rw [hu'₀, hu'₁]; exact hle'01)
        (div_nonneg (le_of_lt hα'₀) (le_of_lt hs')) (div_pos hα'₁ hs')
        (by rw [← add_div, div_self (ne_of_gt hs')]), hu'₁]
    have hcomb_sp : s • p + α₂ • u₂ = s' • p' + α'₂ • u'₂ := by
      have hL : s • p = α₀ • u₀ + α₁ • u₁ := by
        dsimp [p]
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ (ne_of_gt hs), mul_div_cancel₀ _ (ne_of_gt hs)]
      have hR : s' • p' = α'₀ • u'₀ + α'₁ • u'₁ := by
        dsimp [p']
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ (ne_of_gt hs'), mul_div_cancel₀ _ (ne_of_gt hs')]
      rw [hL, hR]; exact hcomb
    obtain ⟨hτ₂, _, hp_eq⟩ := hPeelTopBary planes p p' τ₂ τ'₂ s α₂ s' α'₂
      hu₂ hu'₂ (by rwa [hp_sign]) (by rwa [hp_sign]) (by rwa [hp'_sign]) (by rwa [hp'_sign])
      hs hα₂ (by dsimp [s]; linarith) hs' hα'₂ (by dsimp [s']; linarith) hcomb_sp
    obtain ⟨hτ₀, hτ₁⟩ := hPeel2 planes τ₀ τ₁ τ'₀ τ'₁ (α₀ / s) (α₁ / s) (α'₀ / s') (α'₁ / s')
      hu₀ hu₁ hu'₀ hu'₁ hne01 hne'01 hle01 hle'01
      (div_pos hα₀ hs) (div_pos hα₁ hs) (by rw [← add_div, div_self (ne_of_gt hs)])
      (div_pos hα'₀ hs') (div_pos hα'₁ hs') (by rw [← add_div, div_self (ne_of_gt hs')]) hp_eq
    exact ⟨hτ₀, hτ₁, hτ₂⟩

  have hStdBaryAff4 : ∀ (c₀ c₁ c₂ c₃ : ℝ) (P₀ P₁ P₂ P₃ : R3) (r : Fin 4),
      c₀ + c₁ + c₂ + c₃ = 1 →
      fc1sbStdBary (c₀ • P₀ + c₁ • P₁ + c₂ • P₂ + c₃ • P₃) r =
        c₀ * fc1sbStdBary P₀ r + c₁ * fc1sbStdBary P₁ r +
        c₂ * fc1sbStdBary P₂ r + c₃ * fc1sbStdBary P₃ r := by
    intro c₀ c₁ c₂ c₃ P₀ P₁ P₂ P₃ r hc
    fin_cases r <;> simp [fc1sbStdBary] <;> linarith

  have hStdBaryCorner : ∀ (r s : Fin 4),
      fc1sbStdBary (fc1sbStdCorner r) s = if r = s then 1 else 0 := by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [fc1sbStdBary, fc1sbStdCorner, BraidClosure.mkR3]

  have hNodupMapNe : ∀ {α β : Type} {L : List α} {f : α → β} {a b : α},
      (L.map f).Nodup → a ∈ L → b ∈ L → a ≠ b → f a ≠ f b := by
    intro α β L f a b hnd ha hb hne hfeq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hi' : i < (L.map f).length := by simpa using hi
    have hj' : j < (L.map f).length := by simpa using hj
    have hget : (L.map f)[i]'hi' = (L.map f)[j]'hj' := by simpa using hfeq
    have hij : i = j := (hnd.getElem_inj_iff).mp hget
    subst hij
    exact hne rfl

  
  intro K₁ δ_mesh M_grid ℒ hArr _hTetsNe hNodup_K1 hCard4_K1 hCoherent_K1 hLocalGlue
  dsimp only [fc1sbBuildCombMan]

  have hTetDistinct : ∀ t ∈ K₁.tets,
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t ht
    have hc4 : (zhTetFinset t).card = 4 := hCard4_K1 t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have hs : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, h]
      have hle := @Finset.card_le_three _ _ t.2.1 t.2.2.1 t.2.2.2; rw [← hs, hc4] at hle; omega
    · intro h; have hs : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, h]
      have hle := @Finset.card_le_three _ _ t.2.1 t.2.2.1 t.2.2.2; rw [← hs, hc4] at hle; omega
    · intro h; have hs : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, h]
      have hle := @Finset.card_le_three _ _ t.2.1 t.2.2.1 t.2.2.2; rw [← hs, hc4] at hle; omega
    · intro h; have hs : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, h]
      have hle := @Finset.card_le_three _ _ t.1 t.2.2.1 t.2.2.2; rw [← hs, hc4] at hle; omega
    · intro h; have hs : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, h]
      have hle := @Finset.card_le_three _ _ t.1 t.2.2.1 t.2.2.2; rw [← hs, hc4] at hle; omega
    · intro h; have hs : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by ext z; simp [zhTetFinset, h]
      have hle := @Finset.card_le_three _ _ t.1 t.2.1 t.2.2.2; rw [← hs, hc4] at hle; omega

  have hTetProjEmbed : ∀ t ∈ K₁.tets, ∀ u : R3,
      fc1sbTetCoordProj t (zhStdTetEmbed K₁.n t u) = u := by
    intro t ht u
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hTetDistinct t ht
    have he1 : zhStdTetEmbed K₁.n t u t.2.1 = u 0 := by
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_eq_of_ne (Ne.symm h12),
        Pi.single_eq_of_ne h23, Pi.single_eq_of_ne h24]
    have he2 : zhStdTetEmbed K₁.n t u t.2.2.1 = u 1 := by
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_eq_of_ne (Ne.symm h13),
        Pi.single_eq_of_ne (Ne.symm h23), Pi.single_eq_of_ne h34]
    have he3 : zhStdTetEmbed K₁.n t u t.2.2.2 = u 2 := by
      simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_eq_of_ne (Ne.symm h14),
        Pi.single_eq_of_ne (Ne.symm h24), Pi.single_eq_of_ne (Ne.symm h34)]
    ext i
    fin_cases i <;> simp [fc1sbTetCoordProj, BraidClosure.mkR3, he1, he2, he3]

  have hTetEmbedCarrier : ∀ t ∈ K₁.tets, ∀ u ∈ stdTetSet3,
      zhStdTetEmbed K₁.n t u ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
    intro t _ht u ⟨hu0, hu1, hu2, husum⟩
    have hu_c0 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
    have hnn_single : ∀ (p j : Fin K₁.n), 0 ≤ (Pi.single p (1 : ℝ) : Fin K₁.n → ℝ) j := by
      intro p j
      by_cases h : j = p
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      dsimp [zhStdTetEmbed, zhTetBaryComb]
      have h0 := mul_nonneg hu_c0 (hnn_single t.1 j)
      have h1 := mul_nonneg hu0 (hnn_single t.2.1 j)
      have h2 := mul_nonneg hu1 (hnn_single t.2.2.1 j)
      have h3 := mul_nonneg hu2 (hnn_single t.2.2.2 j)
      linarith
    · dsimp [zhStdTetEmbed, zhTetBaryComb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Fintype.sum_pi_single', mul_one]
      ring
    · intro j hj
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases hj with ⟨hj1, hj2, hj3, hj4⟩
      dsimp [zhStdTetEmbed, zhTetBaryComb]
      simp [Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hj2,
        Pi.single_eq_of_ne hj3, Pi.single_eq_of_ne hj4]

  have hTetEmbedProj : ∀ t ∈ K₁.tets, ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
      zhStdTetEmbed K₁.n t (fc1sbTetCoordProj t w) = w := by
    intro t ht w hw
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := hTetDistinct t ht
    have hsub : (∑ j ∈ zhTetFinset t, w j) = ∑ j : Fin K₁.n, w j :=
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hw.2.2 j hj)
    have hm0 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin K₁.n)) := by simp [h12, h13, h14]
    have hm1 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin K₁.n)) := by simp [h23, h24]
    have hm2 : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin K₁.n)) := by simp [h34]
    dsimp [zhTetFinset] at hsub
    rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
      Finset.sum_singleton, hw.2.1] at hsub
    have hp0 : (fc1sbTetCoordProj t w) 0 = w t.2.1 := by simp [fc1sbTetCoordProj, BraidClosure.mkR3]
    have hp1 : (fc1sbTetCoordProj t w) 1 = w t.2.2.1 := by simp [fc1sbTetCoordProj, BraidClosure.mkR3]
    have hp2 : (fc1sbTetCoordProj t w) 2 = w t.2.2.2 := by simp [fc1sbTetCoordProj, BraidClosure.mkR3]
    ext j
    dsimp [zhStdTetEmbed, zhTetBaryComb]
    rw [hp0, hp1, hp2]
    by_cases hj1 : j = t.1
    · subst hj1
      simp [Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13, Pi.single_eq_of_ne h14]
      linarith
    · by_cases hj2 : j = t.2.1
      · subst hj2
        simp [Pi.single_eq_of_ne (Ne.symm h12), Pi.single_eq_of_ne h23, Pi.single_eq_of_ne h24]
      · by_cases hj3 : j = t.2.2.1
        · subst hj3
          simp [Pi.single_eq_of_ne (Ne.symm h13), Pi.single_eq_of_ne (Ne.symm h23),
            Pi.single_eq_of_ne h34]
        · by_cases hj4 : j = t.2.2.2
          · subst hj4
            simp [Pi.single_eq_of_ne (Ne.symm h14), Pi.single_eq_of_ne (Ne.symm h24),
              Pi.single_eq_of_ne (Ne.symm h34)]
          · have hnot : j ∉ zhTetFinset t := by simp [zhTetFinset, hj1, hj2, hj3, hj4]
            rw [hw.2.2 j hnot]
            simp [Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hj2,
              Pi.single_eq_of_ne hj3, Pi.single_eq_of_ne hj4]

  have hCornerMemStd : ∀ r : Fin 4, fc1sbStdCorner r ∈ stdTetSet3 := by
    intro r
    fin_cases r <;> simp [stdTetSet3, fc1sbStdCorner, BraidClosure.mkR3]

  have hTetSlotCorner : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (r : Fin 4),
      zhStdTetEmbed K₁.n t (fc1sbStdCorner r) = Pi.single (fc1sbTetSlot t r) (1 : ℝ) := by
    intro t r
    ext j
    fin_cases r <;> simp [zhStdTetEmbed, zhTetBaryComb, fc1sbStdCorner, fc1sbTetSlot,
      BraidClosure.mkR3]

  
  have hInterTet : ∀ (t₁ t₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
      (w_a w_b w_c w_d₁ w_d₂ : Fin K₁.n → ℝ),
      t₁ ∈ K₁.tets → t₂ ∈ K₁.tets → t₁ ≠ t₂ →
      w_a ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) →
      w_b ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) →
      w_c ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) →
      w_d₁ ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) →
      w_a ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) →
      w_b ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) →
      w_c ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) →
      w_d₂ ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) →
      let π₁ := fc1sbTetCoordProj t₁
      let π₂ := fc1sbTetCoordProj t₂
      det3Vec (π₁ w_b - π₁ w_a) (π₁ w_c - π₁ w_a) (π₁ w_d₁ - π₁ w_a) < 0 →
      det3Vec (π₂ w_b - π₂ w_a) (π₂ w_c - π₂ w_a) (π₂ w_d₂ - π₂ w_a) < 0 →
      False := by
    intro t₁ t₂ w_a w_b w_c w_d₁ w_d₂ ht₁ ht₂ hne_t
      hwa₁ hwb₁ hwc₁ hwd₁ hwa₂ hwb₂ hwc₂ hwd₂ π₁ π₂ hDet₁ hDet₂
    have hSetNe : zhTetFinset t₁ ≠ zhTetFinset t₂ :=
      hNodupMapNe hNodup_K1 ht₁ ht₂ hne_t
    let σ : Finset (Fin K₁.n) := zhTetFinset t₁ ∩ zhTetFinset t₂
    have hCard_t1 : (zhTetFinset t₁).card = 4 := hCard4_K1 t₁ ht₁
    have hCard_t2 : (zhTetFinset t₂).card = 4 := hCard4_K1 t₂ ht₂
    have hσ_le4 : σ.card ≤ 4 := hCard_t1 ▸ Finset.card_le_card Finset.inter_subset_left
    have hσ_ne4 : σ.card ≠ 4 := by
      intro hc4
      have heq1 : σ = zhTetFinset t₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heq2 : σ = zhTetFinset t₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hSetNe (heq1.symm.trans heq2)
    have hSuppσ : ∀ w : Fin K₁.n → ℝ,
        w ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) →
        w ∈ zhSimplexCarrier K₁.n (zhTetFinset t₂) →
        (∀ j ∉ σ, w j = 0) ∧ (∑ j ∈ σ, w j = 1) := by
      intro w hw1 hw2
      have hout : ∀ j ∉ σ, w j = 0 := by
        intro j hj
        rw [Finset.mem_inter, not_and_or] at hj
        rcases hj with hj1 | hj2
        · exact hw1.2.2 j hj1
        · exact hw2.2.2 j hj2
      exact ⟨hout,
        (Finset.sum_subset (Finset.subset_univ σ) (fun j _ hj => hout j hj)).trans hw1.2.1⟩
    obtain ⟨ha_out, ha_sum⟩ := hSuppσ w_a hwa₁ hwa₂
    obtain ⟨hb_out, hb_sum⟩ := hSuppσ w_b hwb₁ hwb₂
    obtain ⟨hc_out, hc_sum⟩ := hSuppσ w_c hwc₁ hwc₂
    have hσ_card3 : σ.card = 3 := by
      by_contra hne3
      have hcases : σ.card = 0 ∨ σ.card = 1 ∨ σ.card = 2 := by omega
      rcases hcases with hc0 | hc1 | hc2
      · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at ha_sum
        linarith
      · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hc1
        rw [hv₀, Finset.sum_singleton] at ha_sum hb_sum
        have hba : w_b = w_a := by
          ext j
          by_cases hj : j = v₀
          · subst hj; rw [hb_sum, ha_sum]
          · rw [hb_out j (by simp [hv₀, hj]), ha_out j (by simp [hv₀, hj])]
        rw [hba, sub_self] at hDet₁
        have hzero : det3Vec 0 (π₁ w_c - π₁ w_a) (π₁ w_d₁ - π₁ w_a) = 0 := by simp [det3Vec]
        linarith
      · obtain ⟨v₀, v₁, hv01, hv_eq⟩ := Finset.card_eq_two.mp hc2
        rw [hv_eq, Finset.sum_pair hv01] at ha_sum hb_sum hc_sum
        let d₀ : Fin K₁.n → ℝ := Pi.single v₁ (1 : ℝ) - Pi.single v₀ (1 : ℝ)
        have hDiff : ∀ w : Fin K₁.n → ℝ,
            (∀ j ∉ σ, w j = 0) → w v₀ + w v₁ = 1 →
            w - w_a = (w v₁ - w_a v₁) • d₀ := by
          intro w hw_out hw_sum
          ext j
          dsimp [d₀]
          by_cases hj0 : j = v₀
          · subst hj0
            simp [Pi.single_eq_of_ne hv01]
            linarith
          · by_cases hj1 : j = v₁
            · subst hj1
              simp [Pi.single_eq_of_ne (Ne.symm hv01)]
            · have hnot : j ∉ σ := by simp [hv_eq, hj0, hj1]
              rw [hw_out j hnot, ha_out j hnot,
                Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hj0]
              ring
        have hπb : π₁ w_b - π₁ w_a = (w_b v₁ - w_a v₁) • π₁ d₀ := by
          rw [← map_sub, hDiff w_b hb_out hb_sum, map_smul]
        have hπc : π₁ w_c - π₁ w_a = (w_c v₁ - w_a v₁) • π₁ d₀ := by
          rw [← map_sub, hDiff w_c hc_out hc_sum, map_smul]
        rw [hπb, hπc] at hDet₁
        have hzero : det3Vec ((w_b v₁ - w_a v₁) • π₁ d₀)
            ((w_c v₁ - w_a v₁) • π₁ d₀) (π₁ w_d₁ - π₁ w_a) = 0 := by
          simp [det3Vec]; ring
        linarith
    obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, hσ_eq⟩ := Finset.card_eq_three.mp hσ_card3
    have hsdiff1 : (zhTetFinset t₁ \ σ).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, hCard_t1, hσ_card3]
    have hsdiff2 : (zhTetFinset t₂ \ σ).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hCard_t2, hσ_card3]
    obtain ⟨u₁, hu₁_sdiff⟩ := Finset.card_eq_one.mp hsdiff1
    obtain ⟨u₂, hu₂_sdiff⟩ := Finset.card_eq_one.mp hsdiff2
    have hu₁_mem : u₁ ∈ zhTetFinset t₁ \ σ := by rw [hu₁_sdiff]; simp
    have hu₂_mem : u₂ ∈ zhTetFinset t₂ \ σ := by rw [hu₂_sdiff]; simp
    have hu₁_not : u₁ ∉ ({v₀, v₁, v₂} : Finset (Fin K₁.n)) := by
      rw [← hσ_eq]; exact (Finset.mem_sdiff.mp hu₁_mem).2
    have hu₂_not : u₂ ∉ ({v₀, v₁, v₂} : Finset (Fin K₁.n)) := by
      rw [← hσ_eq]; exact (Finset.mem_sdiff.mp hu₂_mem).2
    have ht₁_set : zhTetFinset t₁ = {v₀, v₁, v₂, u₁} := by
      have hsub1 : σ ⊆ zhTetFinset t₁ := Finset.inter_subset_left
      have hu := Finset.union_sdiff_of_subset hsub1
      rw [hu₁_sdiff, hσ_eq] at hu
      ext z
      rw [← hu]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have ht₂_set : zhTetFinset t₂ = {v₀, v₁, v₂, u₂} := by
      have hsub2 : σ ⊆ zhTetFinset t₂ := Finset.inter_subset_right
      have hu := Finset.union_sdiff_of_subset hsub2
      rw [hu₂_sdiff, hσ_eq] at hu
      ext z
      rw [← hu]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hu12 : u₁ ≠ u₂ := fun h => hSetNe (by rw [ht₁_set, ht₂_set, h])
    have hDichot₁ := hOriFaceDichot t₁ v₀ v₁ v₂ u₁ hv01 hv02 hv12 hu₁_not ht₁_set
    have hDichot₂ := hOriFaceDichot t₂ v₀ v₁ v₂ u₂ hv01 hv02 hv12 hu₂_not ht₂_set
    let s₁ : ℝ := if zhTetHasOrientedFace t₁ v₀ v₁ v₂ = true then -1 else 1
    let s₂ : ℝ := if zhTetHasOrientedFace t₂ v₀ v₁ v₂ = true then -1 else 1
    have hs12 : s₁ * s₂ = -1 := by
      dsimp [s₁, s₂]
      by_cases hb1 : zhTetHasOrientedFace t₁ v₀ v₁ v₂ = true
      · by_cases hb2 : zhTetHasOrientedFace t₂ v₀ v₁ v₂ = true
        · exact False.elim (hCoherent_K1 t₁ ht₁ t₂ ht₂ hne_t v₀ v₁ v₂ ⟨hb1, hb2⟩)
        · rw [if_pos hb1, if_neg hb2]; norm_num
      · have hr1 : zhTetHasOrientedFace t₁ v₀ v₂ v₁ = true :=
          hDichot₁.resolve_left hb1
        by_cases hb2 : zhTetHasOrientedFace t₂ v₀ v₁ v₂ = true
        · rw [if_neg hb1, if_pos hb2]; norm_num
        · have hr2 : zhTetHasOrientedFace t₂ v₀ v₂ v₁ = true :=
            hDichot₂.resolve_left hb2
          exact False.elim (hCoherent_K1 t₁ ht₁ t₂ ht₂ hne_t v₀ v₂ v₁ ⟨hr1, hr2⟩)
    let E : (Fin K₁.n → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun w => BraidClosure.mkR3 (w v₁) (w v₂) (s₁ * w u₁ + s₂ * w u₂)
        map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring }
    let ePt : Fin K₁.n → R3 := fun q => E (Pi.single q (1 : ℝ))
    have hu₁_ne0 : u₁ ≠ v₀ := fun h => hu₁_not (by simp [h])
    have hu₁_ne1 : u₁ ≠ v₁ := fun h => hu₁_not (by simp [h])
    have hu₁_ne2 : u₁ ≠ v₂ := fun h => hu₁_not (by simp [h])
    have hu₂_ne0 : u₂ ≠ v₀ := fun h => hu₂_not (by simp [h])
    have hu₂_ne1 : u₂ ≠ v₁ := fun h => hu₂_not (by simp [h])
    have hu₂_ne2 : u₂ ≠ v₂ := fun h => hu₂_not (by simp [h])
    have hePt_v0 : ePt v₀ = BraidClosure.mkR3 0 0 0 := by
      ext i; fin_cases i <;> simp [ePt, E, BraidClosure.mkR3,
        Pi.single_eq_of_ne (Ne.symm hv01), Pi.single_eq_of_ne (Ne.symm hv02),
        Pi.single_eq_of_ne hu₁_ne0, Pi.single_eq_of_ne hu₂_ne0]
    have hePt_v1 : ePt v₁ = BraidClosure.mkR3 1 0 0 := by
      ext i; fin_cases i <;> simp [ePt, E, BraidClosure.mkR3,
        Pi.single_eq_of_ne (Ne.symm hv12),
        Pi.single_eq_of_ne hu₁_ne1, Pi.single_eq_of_ne hu₂_ne1]
    have hePt_v2 : ePt v₂ = BraidClosure.mkR3 0 1 0 := by
      ext i; fin_cases i <;> simp [ePt, E, BraidClosure.mkR3,
        Pi.single_eq_of_ne hv12,
        Pi.single_eq_of_ne hu₁_ne2, Pi.single_eq_of_ne hu₂_ne2]
    have hePt_u1 : ePt u₁ = BraidClosure.mkR3 0 0 s₁ := by
      ext i; fin_cases i <;> simp [ePt, E, BraidClosure.mkR3,
        Pi.single_eq_of_ne (Ne.symm hu₁_ne1), Pi.single_eq_of_ne (Ne.symm hu₁_ne2),
        Pi.single_eq_of_ne (Ne.symm hu12)]
    have hePt_u2 : ePt u₂ = BraidClosure.mkR3 0 0 s₂ := by
      ext i; fin_cases i <;> simp [ePt, E, BraidClosure.mkR3,
        Pi.single_eq_of_ne (Ne.symm hu₂_ne1), Pi.single_eq_of_ne (Ne.symm hu₂_ne2),
        Pi.single_eq_of_ne hu12]
    have hUnitDet : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (u : Fin K₁.n) (s : ℝ),
        t ∈ K₁.tets →
        zhTetFinset t = {v₀, v₁, v₂, u} →
        ePt u = BraidClosure.mkR3 0 0 s →
        ((zhTetHasOrientedFace t v₀ v₁ v₂ = true ∧ s = -1) ∨
         (zhTetHasOrientedFace t v₀ v₂ v₁ = true ∧ s = 1)) →
        ∀ w₁ w₂ w₃ w₀ : Fin K₁.n → ℝ,
          w₀ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
          w₁ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
          w₂ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
          w₃ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) →
          let π := fc1sbTetCoordProj t
          det3Vec (E w₁ - E w₀) (E w₂ - E w₀) (E w₃ - E w₀) =
            det3Vec (π w₁ - π w₀) (π w₂ - π w₀) (π w₃ - π w₀) := by
      intro t u s ht hset heu hori w₁ w₂ w₃ w₀ hw₀ hw₁ hw₂ hw₃ π
      have hc4 : (zhTetFinset t).card = 4 := hCard4_K1 t ht
      have hPinU : ∀ d : Fin K₁.n, zhTetFinset t = {v₀, v₁, v₂, d} → d = u := by
        intro d hd_set
        have hd_not : d ∉ ({v₀, v₁, v₂} : Finset (Fin K₁.n)) := by
          intro hd_in
          have hsub : zhTetFinset t ⊆ {v₀, v₁, v₂} := by
            intro z hz
            rw [hd_set] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · exact hd_in
          have hle := (Finset.card_le_card hsub).trans Finset.card_le_three
          rw [hc4] at hle; omega
        have hdin : d ∈ ({v₀, v₁, v₂, u} : Finset (Fin K₁.n)) := by
          rw [← hset, hd_set]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdin
        rcases hdin with rfl | rfl | rfl | rfl
        · exact False.elim (hd_not (by simp))
        · exact False.elim (hd_not (by simp))
        · exact False.elim (hd_not (by simp))
        · rfl
      have hJac : det3Vec (ePt t.2.1 - ePt t.1) (ePt t.2.2.1 - ePt t.1)
          (ePt t.2.2.2 - ePt t.1) = 1 := by
        rcases hori with ⟨hf, hs⟩ | ⟨hf, hs⟩
        · obtain ⟨d, hd_set, hd_det⟩ := hOriFaceSign t v₀ v₁ v₂ ePt hf
          have hL1 : det3Vec
              (BraidClosure.mkR3 1 0 0 - BraidClosure.mkR3 0 0 0)
              (BraidClosure.mkR3 0 1 0 - BraidClosure.mkR3 0 0 0)
              (BraidClosure.mkR3 0 0 (-1 : ℝ) - BraidClosure.mkR3 0 0 0) = -1 := by
            simp [det3Vec, BraidClosure.mkR3]
          rw [hPinU d hd_set, hePt_v0, hePt_v1, hePt_v2, heu, hs, hL1] at hd_det
          linarith
        · obtain ⟨d, hd_set, hd_det⟩ := hOriFaceSign t v₀ v₂ v₁ ePt hf
          have hd_set' : zhTetFinset t = {v₀, v₁, v₂, d} := by
            rw [hd_set]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
          have hL2 : det3Vec
              (BraidClosure.mkR3 0 1 0 - BraidClosure.mkR3 0 0 0)
              (BraidClosure.mkR3 1 0 0 - BraidClosure.mkR3 0 0 0)
              (BraidClosure.mkR3 0 0 (1 : ℝ) - BraidClosure.mkR3 0 0 0) = -1 := by
            simp [det3Vec, BraidClosure.mkR3]
          rw [hPinU d hd_set', hePt_v0, hePt_v1, hePt_v2, heu, hs, hL2] at hd_det
          linarith
      have hDiffE : ∀ w ∈ zhSimplexCarrier K₁.n (zhTetFinset t),
          E w - E w₀ =
            (π w - π w₀) 0 • (ePt t.2.1 - ePt t.1) +
            (π w - π w₀) 1 • (ePt t.2.2.1 - ePt t.1) +
            (π w - π w₀) 2 • (ePt t.2.2.2 - ePt t.1) := by
        intro w hw
        have he1 := hTetEmbedProj t ht w hw
        have he0 := hTetEmbedProj t ht w₀ hw₀
        conv_lhs => rw [← he1, ← he0]
        dsimp [π, zhStdTetEmbed, zhTetBaryComb, ePt]
        simp only [map_add, map_smul]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hDiffE w₁ hw₁, hDiffE w₂ hw₂, hDiffE w₃ hw₃,
        hDetLinComb, hJac, one_mul]
    have hori₁ : (zhTetHasOrientedFace t₁ v₀ v₁ v₂ = true ∧ s₁ = -1) ∨
        (zhTetHasOrientedFace t₁ v₀ v₂ v₁ = true ∧ s₁ = 1) := by
      dsimp [s₁]
      by_cases hb : zhTetHasOrientedFace t₁ v₀ v₁ v₂ = true
      · exact Or.inl ⟨hb, if_pos hb⟩
      · exact Or.inr ⟨hDichot₁.resolve_left hb, if_neg hb⟩
    have hori₂ : (zhTetHasOrientedFace t₂ v₀ v₁ v₂ = true ∧ s₂ = -1) ∨
        (zhTetHasOrientedFace t₂ v₀ v₂ v₁ = true ∧ s₂ = 1) := by
      dsimp [s₂]
      by_cases hb : zhTetHasOrientedFace t₂ v₀ v₁ v₂ = true
      · exact Or.inl ⟨hb, if_pos hb⟩
      · exact Or.inr ⟨hDichot₂.resolve_left hb, if_neg hb⟩
    have hAmb₁ : det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₁ - E w_a) < 0 := by
      rw [hUnitDet t₁ u₁ s₁ ht₁ ht₁_set hePt_u1 hori₁ w_b w_c w_d₁ w_a hwa₁ hwb₁ hwc₁ hwd₁]
      exact hDet₁
    have hAmb₂ : det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₂ - E w_a) < 0 := by
      rw [hUnitDet t₂ u₂ s₂ ht₂ ht₂_set hePt_u2 hori₂ w_b w_c w_d₂ w_a hwa₂ hwb₂ hwc₂ hwd₂]
      exact hDet₂
    have hu₁_not_σ : u₁ ∉ σ := (Finset.mem_sdiff.mp hu₁_mem).2
    have hu₂_not_σ : u₂ ∉ σ := (Finset.mem_sdiff.mp hu₂_mem).2
    have hEa2 : (E w_a) 2 = 0 := by
      simp [E, BraidClosure.mkR3, ha_out u₁ hu₁_not_σ, ha_out u₂ hu₂_not_σ]
    have hEb2 : (E w_b) 2 = 0 := by
      simp [E, BraidClosure.mkR3, hb_out u₁ hu₁_not_σ, hb_out u₂ hu₂_not_σ]
    have hEc2 : (E w_c) 2 = 0 := by
      simp [E, BraidClosure.mkR3, hc_out u₁ hu₁_not_σ, hc_out u₂ hu₂_not_σ]
    have hu₂_not_t1 : u₂ ∉ zhTetFinset t₁ := by
      rw [ht₁_set]; simp [hu₂_ne0, hu₂_ne1, hu₂_ne2, Ne.symm hu12]
    have hu₁_not_t2 : u₁ ∉ zhTetFinset t₂ := by
      rw [ht₂_set]; simp [hu₁_ne0, hu₁_ne1, hu₁_ne2, hu12]
    have hEd1_2 : (E w_d₁) 2 = s₁ * w_d₁ u₁ := by
      simp [E, BraidClosure.mkR3, hwd₁.2.2 u₂ hu₂_not_t1]
    have hEd2_2 : (E w_d₂) 2 = s₂ * w_d₂ u₂ := by
      simp [E, BraidClosure.mkR3, hwd₂.2.2 u₁ hu₁_not_t2]
    let J_abc : ℝ :=
      ((E w_b) 0 - (E w_a) 0) * ((E w_c) 1 - (E w_a) 1) -
      ((E w_b) 1 - (E w_a) 1) * ((E w_c) 0 - (E w_a) 0)
    have hExp₁ : det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₁ - E w_a) =
        J_abc * (s₁ * w_d₁ u₁) := by
      simp [J_abc, det3Vec, hEa2, hEb2, hEc2, hEd1_2]
      ring
    have hExp₂ : det3Vec (E w_b - E w_a) (E w_c - E w_a) (E w_d₂ - E w_a) =
        J_abc * (s₂ * w_d₂ u₂) := by
      simp [J_abc, det3Vec, hEa2, hEb2, hEc2, hEd2_2]
      ring
    have hProdPos : 0 < (J_abc * (s₁ * w_d₁ u₁)) * (J_abc * (s₂ * w_d₂ u₂)) := by
      rw [← hExp₁, ← hExp₂]
      exact mul_pos_of_neg_of_neg hAmb₁ hAmb₂
    have hProdId : (J_abc * (s₁ * w_d₁ u₁)) * (J_abc * (s₂ * w_d₂ u₂)) =
        (s₁ * s₂) * (J_abc ^ 2 * (w_d₁ u₁ * w_d₂ u₂)) := by ring
    rw [hProdId, hs12] at hProdPos
    have hNonneg : 0 ≤ J_abc ^ 2 * (w_d₁ u₁ * w_d₂ u₂) :=
      mul_nonneg (sq_nonneg J_abc) (mul_nonneg (hwd₁.1 u₁) (hwd₂.1 u₂))
    linarith

  
  rcases hLocalGlue with
    ⟨u1, u2, u3, u4, hGlueGrid, u5, u6, u7, hGlueOmega, hGlueOld, u8, hGlueInt, hGlueB1, hGlueB2, u9⟩
  clear u1 u2 u3 u4 u5 u6 u7 u8 u9

  let N : ℕ := fc1sbVertCard K₁ M_grid ℒ
  let vPt : Fin N → (Fin K₁.n → ℝ) := fc1sbVertPt K₁ M_grid ℒ

  have hVertBdry : ∀ (b : Fin K₁.n) (hb : b ∈ fc1sbBdryVerts K₁),
      vPt (fc1sbEmbBdry K₁ M_grid ℒ b hb) = Pi.single b (1 : ℝ) := by
    intro b hb
    dsimp [vPt, fc1sbVertPt, fc1sbEmbBdry]
    rw [Fin.addCases_left, Equiv.symm_apply_apply]

  have hVertOld : ∀ (v : Fin K₁.n),
      vPt (fc1sbMapOldVert K₁ M_grid ℒ v) = Pi.single v (1 : ℝ) := by
    intro v
    have hEq := hGlueOld v
    change (∑ q : Fin N,
      (Pi.single (fc1sbMapOldVert K₁ M_grid ℒ v) (1 : ℝ) : Fin N → ℝ) q • vPt q) =
      Pi.single v (1 : ℝ) at hEq
    rw [Finset.sum_eq_single (fc1sbMapOldVert K₁ M_grid ℒ v)] at hEq
    · simpa using hEq
    · intro q _ hqv
      simp [Pi.single_eq_of_ne hqv]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

  have hSingleTet : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets),
      let x : Fin N → R3 := fun q => fc1sbTetCoordProj t (vPt q)
      (∀ t' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht,
        (∀ q ∈ zhTetFinset t',
          vPt q ∈ zhSimplexCarrier K₁.n (zhTetFinset t) ∧ x q ∈ stdTetSet3) ∧
        0 < det3Vec (x t'.2.1 - x t'.1) (x t'.2.2.1 - x t'.1) (x t'.2.2.2 - x t'.1)) ∧
      (∀ t₁' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht,
       ∀ t₂' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht,
        t₁' ≠ t₂' →
        ∀ z₁ z₂ : Fin N → ℝ,
          z₁ ∈ zhSimplexCarrier N (zhTetFinset t₁') →
          (∀ q ∈ zhTetFinset t₁', 0 < z₁ q) →
          z₂ ∈ zhSimplexCarrier N (zhTetFinset t₂') →
          (∀ q ∈ zhTetFinset t₂', 0 < z₂ q) →
          (∑ q : Fin N, z₁ q • x q) ≠ (∑ q : Fin N, z₂ q • x q)) := by
    intro t ht x
    have hSpec_t : ArrPosetDiamondAndCarrierSpec (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) :=
      hArr _ 2 (2 * M_grid) (hGlueGrid t ht (hCard4_K1 t ht))
    rcases hSpec_t with
      ⟨s1, s2, s3, s4, hArrFaceIff, s5, s6, s7, s8, hArrBarySpec,
       s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, hArrCombMan⟩
    clear s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18
    have hBarySign : ∀ τ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
        arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ ∈ closedCube3 2 ∧
        arrPtSign (zhRefTetPlanes M_grid ℒ t) (arrBary (zhRefTetPlanes M_grid ℒ t) 2 τ) = τ :=
      fun τ hτ => (hArrBarySpec τ hτ).2.2.1
    unfold fc1sbEmitTet
    dsimp only
    split
    · 
      rename_i hB
      let planes_t := zhRefTetPlanes M_grid ℒ t
      let ch_t := zhRefTetChambers M_grid ℒ t
      let K_t := zhRefTetComb M_grid ℒ t
      let emb_t := fc1sbEmbIntTet K₁ M_grid ℒ t ht hB
      obtain ⟨hChNe, hChSpec, g1, hInjEmb⟩ := hGlueInt t ht hB
      clear g1
      have hChReal3 : ∀ τ ∈ ch_t, τ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ = 3 :=
        fun τ hτ => ⟨(hChSpec τ hτ).1, (hChSpec τ hτ).2.1⟩
      obtain ⟨hActIff, c1, c2, hKtPos, c3, hKtNodup, c4, hKtDet, hKtInj, c5⟩ :=
        hArrCombMan ch_t hChNe hChReal3
      clear c1 c2 c3 c4 c5 hArrCombMan
      have hPosInStd : ∀ v : Fin K_t.n, K_t.pos v ∈ stdTetSet3 := by
        intro v
        obtain ⟨hv_act, hv_eq⟩ := hKtPos v
        obtain ⟨hv_real, τ₃, hτ₃_ch, hle⟩ := (hActIff _).mp hv_act
        obtain ⟨hb_cube, hb_sign⟩ := hBarySign _ hv_real
        have hb_face : arrBary planes_t 2 (arrVertOf planes_t 2 ch_t v) ∈
            arrClosedFace planes_t 2 τ₃ :=
          (hArrFaceIff τ₃ (hChSpec τ₃ hτ₃_ch).1 _ hb_cube).mpr (by rwa [hb_sign])
        change (arrBuildCombMan3 planes_t 2 ch_t).pos v ∈ stdTetSet3
        rw [hv_eq]
        exact (hChSpec τ₃ hτ₃_ch).2.2.2 hb_face
      have hEmbPt : ∀ v : Fin K_t.n,
          vPt (emb_t v) = zhStdTetEmbed K₁.n t (K_t.pos v) ∧
          x (emb_t v) = K_t.pos v := by
        intro v
        let w := zhStdTetEmbed K₁.n t (K_t.pos v)
        have hw : w ∈ fc1sbCandPts K₁ M_grid ℒ := by
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
        have hvpt : vPt (emb_t v) = w :=
          hGlueOmega w hw (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩))
        exact ⟨hvpt, by dsimp [x]; rw [hvpt]; exact hTetProjEmbed t ht (K_t.pos v)⟩
      constructor
      · intro t' ht'
        rcases List.mem_map.mp ht' with ⟨s_loc, hs_loc, rfl⟩
        refine ⟨?_, ?_⟩
        · intro q hq
          have hq_im : q ∈ (tetFinset s_loc).image emb_t := by
            simpa [zhTetFinset, tetFinset, zhRefMapTet4] using hq
          rcases Finset.mem_image.mp hq_im with ⟨v, _, rfl⟩
          rw [(hEmbPt v).1, (hEmbPt v).2]
          exact ⟨hTetEmbedCarrier t ht (K_t.pos v) (hPosInStd v), hPosInStd v⟩
        · dsimp [zhRefMapTet4]
          rw [(hEmbPt s_loc.1).2, (hEmbPt s_loc.2.1).2,
            (hEmbPt s_loc.2.2.1).2, (hEmbPt s_loc.2.2.2).2]
          exact hKtDet s_loc hs_loc
      · intro t₁' ht₁' t₂' ht₂' hne' z₁ z₂ hz₁ hz₁_pos hz₂ hz₂_pos hSumEq
        rcases List.mem_map.mp ht₁' with ⟨s₁, hs₁, rfl⟩
        rcases List.mem_map.mp ht₂' with ⟨s₂, hs₂, rfl⟩
        have hs_ne : s₁ ≠ s₂ := fun h => hne' (congrArg (zhRefMapTet4 emb_t) h)
        have hSetNe : tetFinset s₁ ≠ tetFinset s₂ := hNodupMapNe hKtNodup hs₁ hs₂ hs_ne
        let S_img : Finset (Fin N) := (Finset.univ : Finset (Fin K_t.n)).image emb_t
        have hLift : ∀ (s : Fin K_t.n × Fin K_t.n × Fin K_t.n × Fin K_t.n)
            (hs : s ∈ K_t.tets) (z : Fin N → ℝ),
            z ∈ zhSimplexCarrier N (zhTetFinset (zhRefMapTet4 emb_t s)) →
            let z_loc : Fin K_t.n → ℝ := fun v => z (emb_t v)
            z_loc ∈ K_t.carrier ∧ K_t.geomMap z_loc = ∑ q : Fin N, z q • x q := by
          intro s hs z hz z_loc
          have hSubImg : zhTetFinset (zhRefMapTet4 emb_t s) ⊆ S_img := by
            intro q hq
            have hq_im : q ∈ (tetFinset s).image emb_t := by
              simpa [zhTetFinset, tetFinset, zhRefMapTet4] using hq
            exact Finset.image_subset_image (Finset.subset_univ _) hq_im
          have hSum1 : ∑ v : Fin K_t.n, z_loc v = 1 := by
            have h1 : (∑ q ∈ S_img, z q) = ∑ q : Fin N, z q :=
              Finset.sum_subset (Finset.subset_univ _) (fun q _ hq =>
                hz.2.2 q (fun hqin => hq (hSubImg hqin)))
            rw [Finset.sum_image hInjEmb.injOn] at h1
            exact h1.trans hz.2.1
          have hGeom : K_t.geomMap z_loc = ∑ q : Fin N, z q • x q := by
            have h2 : (∑ q ∈ S_img, z q • x q) = ∑ q : Fin N, z q • x q :=
              Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => by
                simp [hz.2.2 q (fun hqin => hq (hSubImg hqin))])
            rw [Finset.sum_image hInjEmb.injOn] at h2
            calc K_t.geomMap z_loc
                = ∑ v : Fin K_t.n, z (emb_t v) • K_t.pos v := rfl
              _ = ∑ v : Fin K_t.n, z (emb_t v) • x (emb_t v) := by
                  refine Finset.sum_congr rfl fun v _ => by rw [(hEmbPt v).2]
              _ = ∑ q : Fin N, z q • x q := h2
          refine ⟨⟨s, hs, fun v => hz.1 (emb_t v), hSum1, fun v hv => hz.2.2 (emb_t v) ?_⟩, hGeom⟩
          intro hmem
          have h_im : emb_t v ∈ (tetFinset s).image emb_t := by
            simpa [zhTetFinset, tetFinset, zhRefMapTet4] using hmem
          rcases Finset.mem_image.mp h_im with ⟨w, hw, hw_eq⟩
          exact hv (hInjEmb hw_eq ▸ hw)
        obtain ⟨hc₁, hg₁⟩ := hLift s₁ hs₁ z₁ hz₁
        obtain ⟨hc₂, hg₂⟩ := hLift s₂ hs₂ z₂ hz₂
        have hz_loc_eq : (fun v => z₁ (emb_t v)) = (fun v => z₂ (emb_t v)) :=
          hKtInj hc₁ hc₂ (hg₁.trans (hSumEq.trans hg₂.symm))
        apply hSetNe
        ext v
        have hIff : ∀ (s : Fin K_t.n × Fin K_t.n × Fin K_t.n × Fin K_t.n) (z : Fin N → ℝ),
            z ∈ zhSimplexCarrier N (zhTetFinset (zhRefMapTet4 emb_t s)) →
            (∀ q ∈ zhTetFinset (zhRefMapTet4 emb_t s), 0 < z q) →
            (v ∈ tetFinset s ↔ 0 < z (emb_t v)) := by
          intro s z hz hz_pos
          have hmem_iff : v ∈ tetFinset s ↔ emb_t v ∈ zhTetFinset (zhRefMapTet4 emb_t s) := by
            constructor
            · intro hv
              have h_im : emb_t v ∈ (tetFinset s).image emb_t := Finset.mem_image_of_mem _ hv
              simpa [zhTetFinset, tetFinset, zhRefMapTet4] using h_im
            · intro hmem
              have h_im : emb_t v ∈ (tetFinset s).image emb_t := by
                simpa [zhTetFinset, tetFinset, zhRefMapTet4] using hmem
              rcases Finset.mem_image.mp h_im with ⟨w, hw, hw_eq⟩
              exact hInjEmb hw_eq ▸ hw
          rw [hmem_iff]
          exact ⟨fun h => hz_pos _ h, fun hpos => by
            by_contra hnot; linarith [hz.2.2 _ hnot]⟩
        rw [hIff s₁ z₁ hz₁ hz₁_pos, hIff s₂ z₂ hz₂ hz₂_pos]
        have hv_eq_z : z₁ (emb_t v) = z₂ (emb_t v) := congrFun hz_loc_eq v
        rw [hv_eq_z]
    · 
      rename_i r₀ hB
      let planes_t := zhRefTetPlanes M_grid ℒ t
      obtain ⟨b1, b2, b3, hFl3Spec⟩ := hGlueB1 t ht r₀ hB
      clear b1 b2 b3
      have hr₀ : fc1sbTetSlot t r₀ ∈ fc1sbBdryVerts K₁ := by
        have hm : r₀ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ : Fin N := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₀) hr₀
      have hb₀_vpt : vPt b₀ = Pi.single (fc1sbTetSlot t r₀) (1 : ℝ) := hVertBdry _ hr₀
      have hb₀_x : x b₀ = fc1sbStdCorner r₀ := by
        dsimp [x]; rw [hb₀_vpt, ← hTetSlotCorner t r₀, hTetProjEmbed t ht]
      have hb₀_carr : vPt b₀ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
        rw [hb₀_vpt, ← hTetSlotCorner t r₀]
        exact hTetEmbedCarrier t ht _ (hCornerMemStd r₀)
      have hFlData : ∀ (t' : Fin N × Fin N × Fin N × Fin N)
          (q_fl : {fl // fl ∈ fc1sbFlags3 K₁ M_grid ℒ t}),
          (let fl := q_fl.1
           let u₀ := arrBary planes_t 2 fl.1
           let u₁ := arrBary planes_t 2 fl.2.1
           let u₂ := arrBary planes_t 2 fl.2.2
           let w₀ := zhStdTetEmbed K₁.n t u₀
           let w₁ := zhStdTetEmbed K₁.n t u₁
           let w₂ := zhStdTetEmbed K₁.n t u₂
           ∃ (hω₀ : zhRefGlobSign ℒ w₀ ∈ fc1sbActiveOmega K₁ M_grid ℒ)
             (hω₁ : zhRefGlobSign ℒ w₁ ∈ fc1sbActiveOmega K₁ M_grid ℒ)
             (hω₂ : zhRefGlobSign ℒ w₂ ∈ fc1sbActiveOmega K₁ M_grid ℒ),
             t' = fc1sbOrientInStd (fc1sbStdCorner r₀) u₀ u₁ u₂
               (b₀, fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₀) hω₀,
                    fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₁) hω₁,
                    fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₂) hω₂)) →
          let fl := q_fl.1
          let u₀ := arrBary planes_t 2 fl.1
          let u₁ := arrBary planes_t 2 fl.2.1
          let u₂ := arrBary planes_t 2 fl.2.2
          ∃ v₀ v₁ v₂ : Fin N,
            vPt v₀ = zhStdTetEmbed K₁.n t u₀ ∧
            vPt v₁ = zhStdTetEmbed K₁.n t u₁ ∧
            vPt v₂ = zhStdTetEmbed K₁.n t u₂ ∧
            x v₀ = u₀ ∧ x v₁ = u₁ ∧ x v₂ = u₂ ∧
            u₀ ∈ stdTetSet3 ∧ u₁ ∈ stdTetSet3 ∧ u₂ ∈ stdTetSet3 ∧
            fc1sbStdBary u₀ r₀ = 0 ∧ fc1sbStdBary u₁ r₀ = 0 ∧ fc1sbStdBary u₂ r₀ = 0 ∧
            zhTetFinset t' = {b₀, v₀, v₁, v₂} ∧
            0 < det3Vec (x t'.2.1 - x t'.1) (x t'.2.2.1 - x t'.1) (x t'.2.2.2 - x t'.1) ∧
            (b₀ ≠ v₀ ∧ b₀ ≠ v₁ ∧ b₀ ≠ v₂ ∧ v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂) := by
        rintro t' ⟨fl, hfl⟩ ⟨hω₀, hω₁, hω₂, rfl⟩
        dsimp only
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2.1
        let u₂ := arrBary planes_t 2 fl.2.2
        let w₀ := zhStdTetEmbed K₁.n t u₀
        let w₁ := zhStdTetEmbed K₁.n t u₁
        let w₂ := zhStdTetEmbed K₁.n t u₂
        let v₀ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₀) hω₀
        let v₁ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₁) hω₁
        let v₂ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₂) hω₂
        have hw_cand : ∀ w ∈ [w₀, w₁, w₂], w ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro w hw_in
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hw_in⟩
        have hv₀ : vPt v₀ = w₀ := hGlueOmega w₀ (hw_cand w₀ (by simp)) hω₀
        have hv₁ : vPt v₁ = w₁ := hGlueOmega w₁ (hw_cand w₁ (by simp)) hω₁
        have hv₂ : vPt v₂ = w₂ := hGlueOmega w₂ (hw_cand w₂ (by simp)) hω₂
        have hx₀ : x v₀ = u₀ := by dsimp [x]; rw [hv₀]; exact hTetProjEmbed t ht u₀
        have hx₁ : x v₁ = u₁ := by dsimp [x]; rw [hv₁]; exact hTetProjEmbed t ht u₁
        have hx₂ : x v₂ = u₂ := by dsimp [x]; rw [hv₂]; exact hTetProjEmbed t ht u₂
        obtain ⟨hu₀_F, hu₁_F, hu₂_F, hdet_ne⟩ := hFl3Spec fl hfl
        obtain ⟨hset, hdet_pos, hdist⟩ :=
          hOrientInStdSpec x (fc1sbStdCorner r₀) u₀ u₁ u₂ (b₀, v₀, v₁, v₂)
            hb₀_x hx₀ hx₁ hx₂ hdet_ne
        exact ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hx₀, hx₁, hx₂,
          hu₀_F.1, hu₁_F.1, hu₂_F.1, hu₀_F.2, hu₁_F.2, hu₂_F.2,
          hset, hdet_pos, hdist⟩
      constructor
      · intro t' ht'
        rcases List.mem_map.mp ht' with ⟨q_fl, _, hq⟩
        obtain ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hx₀, hx₁, hx₂,
          hu₀_s, hu₁_s, hu₂_s, _, _, _, hset, hpos, _⟩ :=
          hFlData t' q_fl ⟨_, _, _, hq.symm⟩
        refine ⟨?_, hpos⟩
        intro q hq_in
        rw [hset] at hq_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_in
        rcases hq_in with rfl | rfl | rfl | rfl
        · exact ⟨hb₀_carr, by rw [hb₀_x]; exact hCornerMemStd r₀⟩
        · exact ⟨by rw [hv₀]; exact hTetEmbedCarrier t ht _ hu₀_s, by rw [hx₀]; exact hu₀_s⟩
        · exact ⟨by rw [hv₁]; exact hTetEmbedCarrier t ht _ hu₁_s, by rw [hx₁]; exact hu₁_s⟩
        · exact ⟨by rw [hv₂]; exact hTetEmbedCarrier t ht _ hu₂_s, by rw [hx₂]; exact hu₂_s⟩
      · intro t₁' ht₁' t₂' ht₂' hne' z₁ z₂ hz₁ hz₁_pos hz₂ hz₂_pos hSumEq
        rcases List.mem_map.mp ht₁' with ⟨q₁, _, hq₁⟩
        rcases List.mem_map.mp ht₂' with ⟨q₂, _, hq₂⟩
        have hfl_ne : q₁.1 ≠ q₂.1 := fun h => hne' (hq₁.symm.trans (by rw [Subtype.ext h]; exact hq₂))
        obtain ⟨v₁0, v₁1, v₁2, _, _, _, hx₁0, hx₁1, hx₁2, _, _, _,
          hb₁0, hb₁1, hb₁2, hset₁, _, hdist₁⟩ := hFlData t₁' q₁ ⟨_, _, _, hq₁.symm⟩
        obtain ⟨v₂0, v₂1, v₂2, _, _, _, hx₂0, hx₂1, hx₂2, _, _, _,
          hb₂0, hb₂1, hb₂2, hset₂, _, hdist₂⟩ := hFlData t₂' q₂ ⟨_, _, _, hq₂.symm⟩
        obtain ⟨hsum_z₁, hexp₁⟩ := hExpandSimp4 x b₀ v₁0 v₁1 v₁2 z₁ hdist₁ (by rwa [← hset₁])
        obtain ⟨hsum_z₂, hexp₂⟩ := hExpandSimp4 x b₀ v₂0 v₂1 v₂2 z₂ hdist₂ (by rwa [← hset₂])
        rw [hb₀_x, hx₁0, hx₁1, hx₁2] at hexp₁
        rw [hb₀_x, hx₂0, hx₂1, hx₂2] at hexp₂
        have hbary₁ : fc1sbStdBary (∑ q : Fin N, z₁ q • x q) r₀ = z₁ b₀ := by
          rw [hexp₁, hStdBaryAff4 _ _ _ _ _ _ _ _ r₀ hsum_z₁,
            hStdBaryCorner r₀ r₀, if_pos rfl, hb₁0, hb₁1, hb₁2]
          ring
        have hbary₂ : fc1sbStdBary (∑ q : Fin N, z₂ q • x q) r₀ = z₂ b₀ := by
          rw [hexp₂, hStdBaryAff4 _ _ _ _ _ _ _ _ r₀ hsum_z₂,
            hStdBaryCorner r₀ r₀, if_pos rfl, hb₂0, hb₂1, hb₂2]
          ring
        have hzb₀ : z₁ b₀ = z₂ b₀ := by rw [← hbary₁, hSumEq, hbary₂]
        have hz₁_pos1 : 0 < z₁ v₁0 := hz₁_pos v₁0 (by rw [hset₁]; simp)
        have hz₁_pos2 : 0 < z₁ v₁1 := hz₁_pos v₁1 (by rw [hset₁]; simp)
        have hz₁_pos3 : 0 < z₁ v₁2 := hz₁_pos v₁2 (by rw [hset₁]; simp)
        have hz₂_pos1 : 0 < z₂ v₂0 := hz₂_pos v₂0 (by rw [hset₂]; simp)
        have hz₂_pos2 : 0 < z₂ v₂1 := hz₂_pos v₂1 (by rw [hset₂]; simp)
        have hz₂_pos3 : 0 < z₂ v₂2 := hz₂_pos v₂2 (by rw [hset₂]; simp)
        let s : ℝ := 1 - z₁ b₀
        have hs_pos : 0 < s := by dsimp [s]; linarith
        have hs_eq₁ : z₁ v₁0 + z₁ v₁1 + z₁ v₁2 = s := by dsimp [s]; linarith
        have hs_eq₂ : z₂ v₂0 + z₂ v₂1 + z₂ v₂2 = s := by dsimp [s]; linarith
        have hComb3 :
            (z₁ v₁0 / s) • arrBary planes_t 2 q₁.1.1 +
            (z₁ v₁1 / s) • arrBary planes_t 2 q₁.1.2.1 +
            (z₁ v₁2 / s) • arrBary planes_t 2 q₁.1.2.2 =
            (z₂ v₂0 / s) • arrBary planes_t 2 q₂.1.1 +
            (z₂ v₂1 / s) • arrBary planes_t 2 q₂.1.2.1 +
            (z₂ v₂2 / s) • arrBary planes_t 2 q₂.1.2.2 := by
          ext i
          have hi := congrArg (fun v : R3 => v i) (hexp₁.symm.trans (hSumEq.trans hexp₂))
          rw [hzb₀] at hi
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          field_simp [ne_of_gt hs_pos]
          linarith
        have hFlMem₁ := Finset.mem_filter.mp q₁.2
        have hChMem₁ := Finset.mem_filter.mp hFlMem₁.2.2.2.1
        have hFlMem₂ := Finset.mem_filter.mp q₂.2
        have hChMem₂ := Finset.mem_filter.mp hFlMem₂.2.2.2.1
        have hne1_01 : q₁.1.1 ≠ q₁.1.2.1 := by
          intro h; have := congrArg (arrRank planes_t) h
          rw [hFlMem₁.2.2.2.2.1, hFlMem₁.2.2.2.2.2.1] at this; omega
        have hne1_12 : q₁.1.2.1 ≠ q₁.1.2.2 := by
          intro h; have := congrArg (arrRank planes_t) h
          rw [hFlMem₁.2.2.2.2.2.1, hChMem₁.2.1] at this; omega
        have hne2_01 : q₂.1.1 ≠ q₂.1.2.1 := by
          intro h; have := congrArg (arrRank planes_t) h
          rw [hFlMem₂.2.2.2.2.1, hFlMem₂.2.2.2.2.2.1] at this; omega
        have hne2_12 : q₂.1.2.1 ≠ q₂.1.2.2 := by
          intro h; have := congrArg (arrRank planes_t) h
          rw [hFlMem₂.2.2.2.2.2.1, hChMem₂.2.1] at this; omega
        obtain ⟨heq0, heq1, heq2⟩ := hPeel3 planes_t
          q₁.1.1 q₁.1.2.1 q₁.1.2.2 q₂.1.1 q₂.1.2.1 q₂.1.2.2
          (z₁ v₁0 / s) (z₁ v₁1 / s) (z₁ v₁2 / s) (z₂ v₂0 / s) (z₂ v₂1 / s) (z₂ v₂2 / s)
          (hBarySign _ hFlMem₁.2.1).2 (hBarySign _ hFlMem₁.2.2.1).2 (hBarySign _ hChMem₁.1).2
          (hBarySign _ hFlMem₂.2.1).2 (hBarySign _ hFlMem₂.2.2.1).2 (hBarySign _ hChMem₂.1).2
          hne1_01 hne1_12 hne2_01 hne2_12
          hFlMem₁.2.2.2.2.2.2.1 hFlMem₁.2.2.2.2.2.2.2
          hFlMem₂.2.2.2.2.2.2.1 hFlMem₂.2.2.2.2.2.2.2
          (div_pos hz₁_pos1 hs_pos) (div_pos hz₁_pos2 hs_pos) (div_pos hz₁_pos3 hs_pos)
          (by rw [← add_div, ← add_div, hs_eq₁, div_self (ne_of_gt hs_pos)])
          (div_pos hz₂_pos1 hs_pos) (div_pos hz₂_pos2 hs_pos) (div_pos hz₂_pos3 hs_pos)
          (by rw [← add_div, ← add_div, hs_eq₂, div_self (ne_of_gt hs_pos)])
          hComb3
        exact hfl_ne (Prod.ext heq0 (Prod.ext heq1 heq2))
    · 
      rename_i r₀ r₁ hB
      let planes_t := zhRefTetPlanes M_grid ℒ t
      have hr₀_ne_r₁ : r₀ ≠ r₁ := by
        have hnd : (fc1sbBSlots K₁ t).Nodup :=
          List.Nodup.filter _ (List.nodup_finRange 4)
        rw [hB] at hnd
        exact (List.nodup_cons.mp hnd).1 ∘ List.mem_singleton.mpr
      obtain ⟨e1, e2, e3, hFl2Spec⟩ := hGlueB2 t ht r₀ r₁ hB
      clear e1 e2 e3
      have hr₀ : fc1sbTetSlot t r₀ ∈ fc1sbBdryVerts K₁ := by
        have hm : r₀ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      have hr₁ : fc1sbTetSlot t r₁ ∈ fc1sbBdryVerts K₁ := by
        have hm : r₁ ∈ fc1sbBSlots K₁ t := by rw [hB]; simp
        exact of_decide_eq_true (List.mem_filter.mp hm).2
      let b₀ : Fin N := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₀) hr₀
      let b₁ : Fin N := fc1sbEmbBdry K₁ M_grid ℒ (fc1sbTetSlot t r₁) hr₁
      have hb₀_vpt : vPt b₀ = Pi.single (fc1sbTetSlot t r₀) (1 : ℝ) := hVertBdry _ hr₀
      have hb₁_vpt : vPt b₁ = Pi.single (fc1sbTetSlot t r₁) (1 : ℝ) := hVertBdry _ hr₁
      have hb₀_x : x b₀ = fc1sbStdCorner r₀ := by
        dsimp [x]; rw [hb₀_vpt, ← hTetSlotCorner t r₀, hTetProjEmbed t ht]
      have hb₁_x : x b₁ = fc1sbStdCorner r₁ := by
        dsimp [x]; rw [hb₁_vpt, ← hTetSlotCorner t r₁, hTetProjEmbed t ht]
      have hb₀_carr : vPt b₀ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
        rw [hb₀_vpt, ← hTetSlotCorner t r₀]
        exact hTetEmbedCarrier t ht _ (hCornerMemStd r₀)
      have hb₁_carr : vPt b₁ ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
        rw [hb₁_vpt, ← hTetSlotCorner t r₁]
        exact hTetEmbedCarrier t ht _ (hCornerMemStd r₁)
      have hFl2Data : ∀ (t' : Fin N × Fin N × Fin N × Fin N)
          (q_fl : {fl // fl ∈ fc1sbFlags2 K₁ M_grid ℒ t}),
          (let fl := q_fl.1
           let u₀ := arrBary planes_t 2 fl.1
           let u₁ := arrBary planes_t 2 fl.2
           let w₀ := zhStdTetEmbed K₁.n t u₀
           let w₁ := zhStdTetEmbed K₁.n t u₁
           ∃ (hω₀ : zhRefGlobSign ℒ w₀ ∈ fc1sbActiveOmega K₁ M_grid ℒ)
             (hω₁ : zhRefGlobSign ℒ w₁ ∈ fc1sbActiveOmega K₁ M_grid ℒ),
             t' = fc1sbOrientInStd (fc1sbStdCorner r₀) (fc1sbStdCorner r₁) u₀ u₁
               (b₀, b₁, fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₀) hω₀,
                        fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₁) hω₁)) →
          let fl := q_fl.1
          let u₀ := arrBary planes_t 2 fl.1
          let u₁ := arrBary planes_t 2 fl.2
          ∃ v₀ v₁ : Fin N,
            vPt v₀ = zhStdTetEmbed K₁.n t u₀ ∧
            vPt v₁ = zhStdTetEmbed K₁.n t u₁ ∧
            x v₀ = u₀ ∧ x v₁ = u₁ ∧
            u₀ ∈ stdTetSet3 ∧ u₁ ∈ stdTetSet3 ∧
            fc1sbStdBary u₀ r₀ = 0 ∧ fc1sbStdBary u₀ r₁ = 0 ∧
            fc1sbStdBary u₁ r₀ = 0 ∧ fc1sbStdBary u₁ r₁ = 0 ∧
            zhTetFinset t' = {b₀, b₁, v₀, v₁} ∧
            0 < det3Vec (x t'.2.1 - x t'.1) (x t'.2.2.1 - x t'.1) (x t'.2.2.2 - x t'.1) ∧
            (b₀ ≠ b₁ ∧ b₀ ≠ v₀ ∧ b₀ ≠ v₁ ∧ b₁ ≠ v₀ ∧ b₁ ≠ v₁ ∧ v₀ ≠ v₁) := by
        rintro t' ⟨fl, hfl⟩ ⟨hω₀, hω₁, rfl⟩
        dsimp only
        let u₀ := arrBary planes_t 2 fl.1
        let u₁ := arrBary planes_t 2 fl.2
        let w₀ := zhStdTetEmbed K₁.n t u₀
        let w₁ := zhStdTetEmbed K₁.n t u₁
        let v₀ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₀) hω₀
        let v₁ := fc1sbEmbOmega K₁ M_grid ℒ (zhRefGlobSign ℒ w₁) hω₁
        have hw_cand : ∀ w ∈ [w₀, w₁], w ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro w hw_in
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl, hw_in⟩
        have hv₀ : vPt v₀ = w₀ := hGlueOmega w₀ (hw_cand w₀ (by simp)) hω₀
        have hv₁ : vPt v₁ = w₁ := hGlueOmega w₁ (hw_cand w₁ (by simp)) hω₁
        have hx₀ : x v₀ = u₀ := by dsimp [x]; rw [hv₀]; exact hTetProjEmbed t ht u₀
        have hx₁ : x v₁ = u₁ := by dsimp [x]; rw [hv₁]; exact hTetProjEmbed t ht u₁
        obtain ⟨hu₀_E, hu₁_E, hdet_ne⟩ := hFl2Spec fl hfl
        obtain ⟨hset, hdet_pos, hdist⟩ :=
          hOrientInStdSpec x (fc1sbStdCorner r₀) (fc1sbStdCorner r₁) u₀ u₁ (b₀, b₁, v₀, v₁)
            hb₀_x hb₁_x hx₀ hx₁ hdet_ne
        exact ⟨v₀, v₁, hv₀, hv₁, hx₀, hx₁,
          hu₀_E.1, hu₁_E.1, hu₀_E.2.1, hu₀_E.2.2, hu₁_E.2.1, hu₁_E.2.2,
          hset, hdet_pos, hdist⟩
      constructor
      · intro t' ht'
        rcases List.mem_map.mp ht' with ⟨q_fl, _, hq⟩
        obtain ⟨v₀, v₁, hv₀, hv₁, hx₀, hx₁, hu₀_s, hu₁_s, _, _, _, _, hset, hpos, _⟩ :=
          hFl2Data t' q_fl ⟨_, _, hq.symm⟩
        refine ⟨?_, hpos⟩
        intro q hq_in
        rw [hset] at hq_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_in
        rcases hq_in with rfl | rfl | rfl | rfl
        · exact ⟨hb₀_carr, by rw [hb₀_x]; exact hCornerMemStd r₀⟩
        · exact ⟨hb₁_carr, by rw [hb₁_x]; exact hCornerMemStd r₁⟩
        · exact ⟨by rw [hv₀]; exact hTetEmbedCarrier t ht _ hu₀_s, by rw [hx₀]; exact hu₀_s⟩
        · exact ⟨by rw [hv₁]; exact hTetEmbedCarrier t ht _ hu₁_s, by rw [hx₁]; exact hu₁_s⟩
      · intro t₁' ht₁' t₂' ht₂' hne' z₁ z₂ hz₁ hz₁_pos hz₂ hz₂_pos hSumEq
        rcases List.mem_map.mp ht₁' with ⟨q₁, _, hq₁⟩
        rcases List.mem_map.mp ht₂' with ⟨q₂, _, hq₂⟩
        have hfl_ne : q₁.1 ≠ q₂.1 := fun h => hne' (hq₁.symm.trans (by rw [Subtype.ext h]; exact hq₂))
        obtain ⟨v₁0, v₁1, _, _, hx₁0, hx₁1, _, _, hb₁0_0, hb₁0_1, hb₁1_0, hb₁1_1,
          hset₁, _, hdist₁⟩ := hFl2Data t₁' q₁ ⟨_, _, hq₁.symm⟩
        obtain ⟨v₂0, v₂1, _, _, hx₂0, hx₂1, _, _, hb₂0_0, hb₂0_1, hb₂1_0, hb₂1_1,
          hset₂, _, hdist₂⟩ := hFl2Data t₂' q₂ ⟨_, _, hq₂.symm⟩
        obtain ⟨hsum_z₁, hexp₁⟩ := hExpandSimp4 x b₀ b₁ v₁0 v₁1 z₁ hdist₁ (by rwa [← hset₁])
        obtain ⟨hsum_z₂, hexp₂⟩ := hExpandSimp4 x b₀ b₁ v₂0 v₂1 z₂ hdist₂ (by rwa [← hset₂])
        rw [hb₀_x, hb₁_x, hx₁0, hx₁1] at hexp₁
        rw [hb₀_x, hb₁_x, hx₂0, hx₂1] at hexp₂
        have hbary₁_0 : fc1sbStdBary (∑ q : Fin N, z₁ q • x q) r₀ = z₁ b₀ := by
          rw [hexp₁, hStdBaryAff4 _ _ _ _ _ _ _ _ r₀ hsum_z₁,
            hStdBaryCorner r₀ r₀, if_pos rfl,
            hStdBaryCorner r₁ r₀, if_neg (Ne.symm hr₀_ne_r₁), hb₁0_0, hb₁1_0]
          ring
        have hbary₂_0 : fc1sbStdBary (∑ q : Fin N, z₂ q • x q) r₀ = z₂ b₀ := by
          rw [hexp₂, hStdBaryAff4 _ _ _ _ _ _ _ _ r₀ hsum_z₂,
            hStdBaryCorner r₀ r₀, if_pos rfl,
            hStdBaryCorner r₁ r₀, if_neg (Ne.symm hr₀_ne_r₁), hb₂0_0, hb₂1_0]
          ring
        have hzb₀ : z₁ b₀ = z₂ b₀ := by rw [← hbary₁_0, hSumEq, hbary₂_0]
        have hbary₁_1 : fc1sbStdBary (∑ q : Fin N, z₁ q • x q) r₁ = z₁ b₁ := by
          rw [hexp₁, hStdBaryAff4 _ _ _ _ _ _ _ _ r₁ hsum_z₁,
            hStdBaryCorner r₀ r₁, if_neg hr₀_ne_r₁,
            hStdBaryCorner r₁ r₁, if_pos rfl, hb₁0_1, hb₁1_1]
          ring
        have hbary₂_1 : fc1sbStdBary (∑ q : Fin N, z₂ q • x q) r₁ = z₂ b₁ := by
          rw [hexp₂, hStdBaryAff4 _ _ _ _ _ _ _ _ r₁ hsum_z₂,
            hStdBaryCorner r₀ r₁, if_neg hr₀_ne_r₁,
            hStdBaryCorner r₁ r₁, if_pos rfl, hb₂0_1, hb₂1_1]
          ring
        have hzb₁ : z₁ b₁ = z₂ b₁ := by rw [← hbary₁_1, hSumEq, hbary₂_1]
        have hz₁_pos2 : 0 < z₁ v₁0 := hz₁_pos v₁0 (by rw [hset₁]; simp)
        have hz₁_pos3 : 0 < z₁ v₁1 := hz₁_pos v₁1 (by rw [hset₁]; simp)
        have hz₂_pos2 : 0 < z₂ v₂0 := hz₂_pos v₂0 (by rw [hset₂]; simp)
        have hz₂_pos3 : 0 < z₂ v₂1 := hz₂_pos v₂1 (by rw [hset₂]; simp)
        let s : ℝ := 1 - z₁ b₀ - z₁ b₁
        have hs_pos : 0 < s := by dsimp [s]; linarith
        have hs_eq₁ : z₁ v₁0 + z₁ v₁1 = s := by dsimp [s]; linarith
        have hs_eq₂ : z₂ v₂0 + z₂ v₂1 = s := by dsimp [s]; linarith
        have hComb2 :
            (z₁ v₁0 / s) • arrBary planes_t 2 q₁.1.1 +
            (z₁ v₁1 / s) • arrBary planes_t 2 q₁.1.2 =
            (z₂ v₂0 / s) • arrBary planes_t 2 q₂.1.1 +
            (z₂ v₂1 / s) • arrBary planes_t 2 q₂.1.2 := by
          ext i
          have hi := congrArg (fun v : R3 => v i) (hexp₁.symm.trans (hSumEq.trans hexp₂))
          rw [hzb₀, hzb₁] at hi
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
          field_simp [ne_of_gt hs_pos]
          linarith
        have hFlMem₁ := Finset.mem_filter.mp q₁.2
        have hChMem₁ := Finset.mem_filter.mp hFlMem₁.2.2.1
        have hFlMem₂ := Finset.mem_filter.mp q₂.2
        have hChMem₂ := Finset.mem_filter.mp hFlMem₂.2.2.1
        have hne1_01 : q₁.1.1 ≠ q₁.1.2 := by
          intro h; have := congrArg (arrRank planes_t) h
          rw [hFlMem₁.2.2.2.1, hChMem₁.2.1] at this; omega
        have hne2_01 : q₂.1.1 ≠ q₂.1.2 := by
          intro h; have := congrArg (arrRank planes_t) h
          rw [hFlMem₂.2.2.2.1, hChMem₂.2.1] at this; omega
        obtain ⟨heq0, heq1⟩ := hPeel2 planes_t
          q₁.1.1 q₁.1.2 q₂.1.1 q₂.1.2
          (z₁ v₁0 / s) (z₁ v₁1 / s) (z₂ v₂0 / s) (z₂ v₂1 / s)
          (hBarySign _ hFlMem₁.2.1).2 (hBarySign _ hChMem₁.1).2
          (hBarySign _ hFlMem₂.2.1).2 (hBarySign _ hChMem₂.1).2
          hne1_01 hne2_01
          hFlMem₁.2.2.2.2 hFlMem₂.2.2.2.2
          (div_pos hz₁_pos2 hs_pos) (div_pos hz₁_pos3 hs_pos)
          (by rw [← add_div, hs_eq₁, div_self (ne_of_gt hs_pos)])
          (div_pos hz₂_pos2 hs_pos) (div_pos hz₂_pos3 hs_pos)
          (by rw [← add_div, hs_eq₂, div_self (ne_of_gt hs_pos)])
          hComb2
        exact hfl_ne (Prod.ext heq0 heq1)
    · 
      let mOld := fc1sbMapOldVert K₁ M_grid ℒ
      have hOldSlot : ∀ r : Fin 4,
          vPt (mOld (fc1sbTetSlot t r)) = Pi.single (fc1sbTetSlot t r) (1 : ℝ) ∧
          x (mOld (fc1sbTetSlot t r)) = fc1sbStdCorner r := by
        intro r
        have hv : vPt (mOld (fc1sbTetSlot t r)) = Pi.single (fc1sbTetSlot t r) (1 : ℝ) :=
          hVertOld (fc1sbTetSlot t r)
        exact ⟨hv, by dsimp [x]; rw [hv, ← hTetSlotCorner t r, hTetProjEmbed t ht]⟩
      constructor
      · intro t' ht'
        simp only [List.mem_singleton] at ht'
        subst ht'
        refine ⟨?_, ?_⟩
        · intro q hq
          simp only [zhTetFinset, zhRefMapTet4, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · change vPt (mOld (fc1sbTetSlot t 0)) ∈ _ ∧ x (mOld (fc1sbTetSlot t 0)) ∈ _
            rw [(hOldSlot 0).1, (hOldSlot 0).2, ← hTetSlotCorner t 0]
            exact ⟨hTetEmbedCarrier t ht _ (hCornerMemStd 0), hCornerMemStd 0⟩
          · change vPt (mOld (fc1sbTetSlot t 1)) ∈ _ ∧ x (mOld (fc1sbTetSlot t 1)) ∈ _
            rw [(hOldSlot 1).1, (hOldSlot 1).2, ← hTetSlotCorner t 1]
            exact ⟨hTetEmbedCarrier t ht _ (hCornerMemStd 1), hCornerMemStd 1⟩
          · change vPt (mOld (fc1sbTetSlot t 2)) ∈ _ ∧ x (mOld (fc1sbTetSlot t 2)) ∈ _
            rw [(hOldSlot 2).1, (hOldSlot 2).2, ← hTetSlotCorner t 2]
            exact ⟨hTetEmbedCarrier t ht _ (hCornerMemStd 2), hCornerMemStd 2⟩
          · change vPt (mOld (fc1sbTetSlot t 3)) ∈ _ ∧ x (mOld (fc1sbTetSlot t 3)) ∈ _
            rw [(hOldSlot 3).1, (hOldSlot 3).2, ← hTetSlotCorner t 3]
            exact ⟨hTetEmbedCarrier t ht _ (hCornerMemStd 3), hCornerMemStd 3⟩
        · change 0 < det3Vec
            (x (mOld (fc1sbTetSlot t 1)) - x (mOld (fc1sbTetSlot t 0)))
            (x (mOld (fc1sbTetSlot t 2)) - x (mOld (fc1sbTetSlot t 0)))
            (x (mOld (fc1sbTetSlot t 3)) - x (mOld (fc1sbTetSlot t 0)))
          rw [(hOldSlot 0).2, (hOldSlot 1).2, (hOldSlot 2).2, (hOldSlot 3).2]
          simp [det3Vec, fc1sbStdCorner, BraidClosure.mkR3]
      · intro t₁' ht₁' t₂' ht₂' hne'
        simp only [List.mem_singleton] at ht₁' ht₂'
        exact absurd (ht₁'.trans ht₂'.symm) hne'

  
  intro t₁' ht₁' t₂' ht₂' hne' a b c ⟨hFace₁, hFace₂⟩
  rcases List.mem_flatMap.mp ht₁' with ⟨⟨t₁, ht₁⟩, _, ht₁'_em⟩
  rcases List.mem_flatMap.mp ht₂' with ⟨⟨t₂, ht₂⟩, _, ht₂'_em⟩
  let x₁ : Fin N → R3 := fun q => fc1sbTetCoordProj t₁ (vPt q)
  let x₂ : Fin N → R3 := fun q => fc1sbTetCoordProj t₂ (vPt q)
  obtain ⟨hLoc₁, hDisj₁⟩ := hSingleTet t₁ ht₁
  obtain ⟨hLoc₂, _⟩ := hSingleTet t₂ ht₂
  obtain ⟨hCarr₁, hVol₁⟩ := hLoc₁ t₁' ht₁'_em
  obtain ⟨hCarr₂, hVol₂⟩ := hLoc₂ t₂' ht₂'_em
  obtain ⟨d₁, hSet₁, hSign₁⟩ := hOriFaceSign t₁' a b c x₁ hFace₁
  obtain ⟨d₂, hSet₂, hSign₂⟩ := hOriFaceSign t₂' a b c x₂ hFace₂
  have hNeg₁ : det3Vec (x₁ b - x₁ a) (x₁ c - x₁ a) (x₁ d₁ - x₁ a) < 0 := by
    rw [hSign₁]; exact neg_lt_zero.mpr hVol₁
  have hNeg₂ : det3Vec (x₂ b - x₂ a) (x₂ c - x₂ a) (x₂ d₂ - x₂ a) < 0 := by
    rw [hSign₂]; exact neg_lt_zero.mpr hVol₂
  by_cases hEq_t : t₁ = t₂
  · subst hEq_t
    have hNeg₂' : det3Vec (x₁ b - x₁ a) (x₁ c - x₁ a) (x₁ d₂ - x₁ a) < 0 := hNeg₂
    obtain ⟨lam₁, lam₂, hpos₁, hsum₁, hpos₂, hsum₂, hCombEq⟩ :=
      hCramerInterior (x₁ a) (x₁ b) (x₁ c) (x₁ d₁) (x₁ d₂) hNeg₁ hNeg₂'
    obtain ⟨z₁, hz₁, hz₁_pos, hz₁_sum⟩ :=
      hBuildSimp4 x₁ a b c d₁ lam₁ (zhTetFinset t₁') hSet₁ hpos₁ hsum₁
    obtain ⟨z₂, hz₂, hz₂_pos, hz₂_sum⟩ :=
      hBuildSimp4 x₁ a b c d₂ lam₂ (zhTetFinset t₂') hSet₂ hpos₂ hsum₂
    exact hDisj₁ t₁' ht₁'_em t₂' ht₂'_em hne' z₁ z₂ hz₁ hz₁_pos hz₂ hz₂_pos
      (hz₁_sum.trans (hCombEq.trans hz₂_sum.symm))
  · exact hInterTet t₁ t₂ (vPt a) (vPt b) (vPt c) (vPt d₁) (vPt d₂) ht₁ ht₂ hEq_t
      (hCarr₁ a (by rw [hSet₁]; simp)).1
      (hCarr₁ b (by rw [hSet₁]; simp)).1
      (hCarr₁ c (by rw [hSet₁]; simp)).1
      (hCarr₁ d₁ (by rw [hSet₁]; simp)).1
      (hCarr₂ a (by rw [hSet₂]; simp)).1
      (hCarr₂ b (by rw [hSet₂]; simp)).1
      (hCarr₂ c (by rw [hSet₂]; simp)).1
      (hCarr₂ d₂ (by rw [hSet₂]; simp)).1
      hNeg₁ hNeg₂


theorem fc1sb_dual_flat_and_bdry_star_charts : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (δ_mesh : ℝ)
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (φ_star : Fin K₁.n → (Fin K₁.n → ℝ) → R3)
      (cells_vt : Fin K₁.n → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3),
      (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
        HasCubeGridPlanes planes R_box N_grid →
        ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
      (∀ (K : ZHCombMan3) (v : Fin K.n) (L_v : (Fin K.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
        (K.tets.map zhTetFinset).Nodup →
        (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
        (∃ t ∈ K.tets, v ∈ zhTetFinset t) →
        0 < δ →
        L_v (Pi.single v 1) = 0 →
        Set.InjOn L_v (K.closedStar v) →
        (∀ t ∈ K.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0) →
        (closedCube3 δ ⊆ L_v '' K.closedStar v →
          ∃ (φ_v : (Fin K.n → ℝ) → R3) (ψ_v : R3 → (Fin K.n → ℝ)),
            ContinuousOn φ_v (K.closedStar v) ∧
            IsZHChartPAOn (closedCube3 1) ψ_v ∧
            (∀ t ∈ K.tets, v ∈ zhTetFinset t →
              IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K.n t)) ∧
            Set.MapsTo φ_v (K.closedStar v) (closedCube3 1) ∧
            Set.MapsTo ψ_v (closedCube3 1) (K.closedStar v) ∧
            (∀ w ∈ K.closedStar v, ψ_v (φ_v w) = w) ∧
            (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
            φ_v (Pi.single v 1) = 0 ∧
            φ_v '' {w ∈ K.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1)) →
      ((∀ (X Y : Set R3) (cells_X : List PolyCell3) (F : R3 → R3),
          IsPolyCellPartition X cells_X →
          X ⊆ Y →
          IsPiecewiseAffineMapOn Y F →
          IsPiecewiseAffineMapOn X F) ∧
        (∀ (X : Set R3) (A A_inv : R3 →ᵃ[ℝ] R3) (F : R3 → R3),
          (∀ x : R3, A_inv (A x) = x) →
          (∀ y : R3, A (A_inv y) = y) →
          IsPiecewiseAffineMapOn X (F ∘ A) →
          IsPiecewiseAffineMapOn (A '' X) F)) →
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 K₁ →
      IsFC1iManifoldShell W₁₁ t₀ K₁ ι₁ f_minus₁ →
      FC1SBdryStarIsolated W₁₁ t₀ K₁ ι₁ →
      FC1SBLocalArrGlueSpec K₁ δ_mesh M_grid ℒ →
      (∀ v : Fin K₁.n, v ∉ fc1sbBdryVerts K₁ →
        ContinuousOn (φ_star v) (K₁.closedStar v) ∧
        Set.InjOn (φ_star v) (K₁.closedStar v) ∧
        Set.MapsTo (φ_star v) (K₁.closedStar v) (closedCube3 1) ∧
        (∃ ψ_v : R3 → (Fin K₁.n → ℝ),
          Set.MapsTo ψ_v (closedCube3 1) (K₁.closedStar v) ∧
          (∀ w ∈ K₁.closedStar v, ψ_v (φ_star v w) = w) ∧
          (∀ x ∈ closedCube3 1, φ_star v (ψ_v x) = x)) ∧
        φ_star v (Pi.single v 1) = 0 ∧
        φ_star v '' {w ∈ K₁.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1 ∧
        (∀ t ∈ fc1sbIntTets K₁, v ∈ zhTetFinset t →
          IsPolyCellPartition stdTetSet3 (cells_vt v t) ∧
          ∀ H ∈ cells_vt v t, ∃ A : R3 →ᵃ[ℝ] R3,
            Set.EqOn (φ_star v ∘ zhStdTetEmbed K₁.n t) A (polyCellSet H))) →
      (∀ t ∈ fc1sbIntTets K₁, ∀ v ∈ zhTetFinset t, ∀ H ∈ cells_vt v t, ∀ p ∈ H,
        p.1 ≠ 0 → p ∈ zhRefTetPlanes M_grid ℒ t) →
      let K' := fc1sbBuildCombMan K₁ M_grid ℒ
      (K'.tets.map zhTetFinset).Nodup →
      (∀ t' ∈ K'.tets, (zhTetFinset t').card = 4) →
      (∀ v' : Fin K'.n, ∃ t' ∈ K'.tets, v' ∈ zhTetFinset t') →
      Set.InjOn (fc1sbIotaRef K₁ M_grid ℒ) K'.carrier →
      (fc1sbIotaRef K₁ M_grid ℒ) '' K'.carrier = K₁.carrier →
      (fc1sbIotaRef K₁ M_grid ℒ) '' K'.bdryCarrier = K₁.bdryCarrier →
      (∀ v' : Fin K'.n,
        (∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') ↔
          ∃ b ∈ fc1sbBdryVerts K₁,
            (fc1sbIotaRef K₁ M_grid ℒ) (Pi.single v' 1) = Pi.single b 1) →
      ∀ v' : Fin K'.n,
        ((∀ f' : Finset (Fin K'.n), K'.isBdryFace f' → v' ∉ f') →
          ∃ (φ_v : (Fin K'.n → ℝ) → R3) (ψ_v : R3 → (Fin K'.n → ℝ)),
            ContinuousOn φ_v (K'.closedStar v') ∧
            IsZHChartPAOn (closedCube3 1) ψ_v ∧
            (∀ t' ∈ K'.tets, v' ∈ zhTetFinset t' →
              IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K'.n t')) ∧
            Set.MapsTo φ_v (K'.closedStar v') (closedCube3 1) ∧
            Set.MapsTo ψ_v (closedCube3 1) (K'.closedStar v') ∧
            (∀ w ∈ K'.closedStar v', ψ_v (φ_v w) = w) ∧
            (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
            φ_v (Pi.single v' 1) = 0 ∧
            φ_v '' {w ∈ K'.closedStar v' | w v' = 0} = closedCube3 1 \ openCube3 1) ∧
        ((∃ f' : Finset (Fin K'.n), K'.isBdryFace f' ∧ v' ∈ f') →
          ∃ (φ_v : (Fin K'.n → ℝ) → R3) (ψ_v : R3 → (Fin K'.n → ℝ)),
            let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
            ContinuousOn φ_v (K'.closedStar v') ∧
            IsZHChartPAOn H_plus ψ_v ∧
            (∀ t' ∈ K'.tets, v' ∈ zhTetFinset t' →
              IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K'.n t')) ∧
            Set.MapsTo φ_v (K'.closedStar v') H_plus ∧
            Set.MapsTo ψ_v H_plus (K'.closedStar v') ∧
            (∀ w ∈ K'.closedStar v', ψ_v (φ_v w) = w) ∧
            (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
            φ_v (Pi.single v' 1) = 0 ∧
            φ_v '' (K'.closedStar v' ∩ K'.bdryCarrier) =
              {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
            φ_v '' {w ∈ K'.closedStar v' | w v' = 0} =
              {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) :=
by
  classical
  intro W₁₁ t₀ K₁ ι₁ f_minus₁ δ_mesh M_grid ℒ φ_star cells_vt
    hArr hStarChart hRestrPull
    hMan_W11 _hBdry_W11 ht0 hMan_K1 hShell₁ hIso₁ hLocalGlue hPhiStar hCellPlanesIn
    K' hNodup_K' hCard4_K' hHasTet_K' hInj_ref hImg_ref hBdry_ref hBdryVertIff

  let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := fc1sbIotaRef K₁ M_grid ℒ

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hMkR3 : ∀ x y z : ℝ,
      (BraidClosure.mkR3 x y z) 0 = x ∧
      (BraidClosure.mkR3 x y z) 1 = y ∧
      (BraidClosure.mkR3 x y z) 2 = z := by
    intro x y z; refine ⟨?_, ?_, ?_⟩ <;> simp [LeanEval.KnotTheory.BraidClosure.mkR3]
  have hSlotEval : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m),
      fc1sbTetSlot t 0 = t.1 ∧ fc1sbTetSlot t 1 = t.2.1 ∧
      fc1sbTetSlot t 2 = t.2.2.1 ∧ fc1sbTetSlot t 3 = t.2.2.2 :=
    fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have hStdBaryEval : ∀ u : R3,
      fc1sbStdBary u 0 = 1 - u 0 - u 1 - u 2 ∧ fc1sbStdBary u 1 = u 0 ∧
      fc1sbStdBary u 2 = u 1 ∧ fc1sbStdBary u 3 = u 2 :=
    fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have hCoordProjEval : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (w : Fin m → ℝ),
      fc1sbTetCoordProj t w 0 = w t.2.1 ∧
      fc1sbTetCoordProj t w 1 = w t.2.2.1 ∧
      fc1sbTetCoordProj t w 2 = w t.2.2.2 :=
    fun t w => hMkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)

  have hPolyConvex : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hPolyClosed : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p ps ih =>
      have hEq : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hBindPart : ∀ (cells : List PolyCell3)
      (hNe : ∀ H ∈ cells, (interior (polyCellSet H)).Nonempty)
      (hDisj : ∀ i j : Fin cells.length, i ≠ j →
        Disjoint (interior (polyCellSet (cells[i.val]'i.isLt)))
                 (interior (polyCellSet (cells[j.val]'j.isLt))))
      (sub : (H : PolyCell3) → H ∈ cells → List PolyCell3)
      (hSub : ∀ (H : PolyCell3) (hH : H ∈ cells), IsPolyCellPartition (polyCellSet H) (sub H hH)),
      let out := cells.attach.flatMap (fun ⟨H, hH⟩ => sub H hH)
      IsPolyCellPartition {x : R3 | ∃ H ∈ cells, x ∈ polyCellSet H} out ∧
      (∀ Q ∈ out, ∃ k : Fin cells.length, polyCellSet Q ⊆ polyCellSet (cells[k.val]'k.isLt)) := by
    intro cells
    induction cells with
    | nil =>
      intro _ _ sub _
      dsimp only
      refine ⟨⟨by simp, fun i => Fin.elim0 i, by ext x; simp⟩, by simp⟩
    | cons H₀ rest ih =>
      intro hNe hDisj sub hSub
      let sub₀ := sub H₀ List.mem_cons_self
      have hPart₀ : IsPolyCellPartition (polyCellSet H₀) sub₀ := hSub H₀ List.mem_cons_self
      have hSub₀ : ∀ Q ∈ sub₀, polyCellSet Q ⊆ polyCellSet H₀ := by
        intro Q hQ x hx; rw [hPart₀.2.2]; exact ⟨Q, hQ, hx⟩
      let sub_rest : (H : PolyCell3) → H ∈ rest → List PolyCell3 :=
        fun H hH => sub H (List.mem_cons_of_mem H₀ hH)
      obtain ⟨hPart_rest, hIdx_rest⟩ := ih
        (fun H hH => hNe H (List.mem_cons_of_mem H₀ hH))
        (fun i j hij => by
          have hd := hDisj ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
            (fun h => hij (Fin.ext (Nat.succ.inj (Fin.mk.inj h))))
          simpa using hd)
        sub_rest
        (fun H hH => hSub H (List.mem_cons_of_mem H₀ hH))
      let out_rest := rest.attach.flatMap (fun ⟨H, hH⟩ => sub_rest H hH)
      have hOutEq : (H₀ :: rest).attach.flatMap (fun ⟨H, hH⟩ => sub H hH) = sub₀ ++ out_rest := by
        rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      dsimp only
      rw [hOutEq]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro Q hQ
        rcases List.mem_append.mp hQ with h1 | h2
        · exact hPart₀.1 Q h1
        · exact hPart_rest.1 Q h2
      · intro i j hij
        by_cases hi : i.val < sub₀.length <;> by_cases hj : j.val < sub₀.length
        · change Disjoint (interior (polyCellSet ((sub₀ ++ out_rest)[i.val]'i.isLt)))
            (interior (polyCellSet ((sub₀ ++ out_rest)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_left hj]
          exact hPart₀.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        · change Disjoint (interior (polyCellSet ((sub₀ ++ out_rest)[i.val]'i.isLt)))
            (interior (polyCellSet ((sub₀ ++ out_rest)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
          obtain ⟨k, hk⟩ := hIdx_rest _ (List.getElem_mem _)
          have hd := hDisj ⟨0, Nat.zero_lt_succ _⟩ ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
            (fun h => Nat.succ_ne_zero k.val (Fin.mk.inj h).symm)
          exact hd.mono (interior_mono (hSub₀ _ (List.getElem_mem hi))) (interior_mono hk)
        · change Disjoint (interior (polyCellSet ((sub₀ ++ out_rest)[i.val]'i.isLt)))
            (interior (polyCellSet ((sub₀ ++ out_rest)[j.val]'j.isLt)))
          rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
          obtain ⟨k, hk⟩ := hIdx_rest _ (List.getElem_mem _)
          have hd := hDisj ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩
            (fun h => Nat.succ_ne_zero k.val (Fin.mk.inj h))
          exact hd.mono (interior_mono hk) (interior_mono (hSub₀ _ (List.getElem_mem hj)))
        · change Disjoint (interior (polyCellSet ((sub₀ ++ out_rest)[i.val]'i.isLt)))
            (interior (polyCellSet ((sub₀ ++ out_rest)[j.val]'j.isLt)))
          have hi2 : i.val - sub₀.length < out_rest.length := by
            have := i.isLt; simp only [List.length_append] at this; omega
          have hj2 : j.val - sub₀.length < out_rest.length := by
            have := j.isLt; simp only [List.length_append] at this; omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hi),
              List.getElem_append_right (Nat.le_of_not_lt hj)]
          refine hPart_rest.2.1 ⟨i.val - sub₀.length, hi2⟩ ⟨j.val - sub₀.length, hj2⟩ ?_
          intro h; have hv := Fin.mk.inj h; exact hij (Fin.ext (by omega))
      · ext x
        simp only [List.mem_cons, exists_eq_or_imp, List.mem_append]
        constructor
        · rintro (hx₀ | hx_rest)
          · rw [hPart₀.2.2] at hx₀
            rcases hx₀ with ⟨Q, hQ, hxQ⟩
            exact ⟨Q, Or.inl hQ, hxQ⟩
          · change x ∈ {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H} at hx_rest
            rw [hPart_rest.2.2] at hx_rest
            rcases hx_rest with ⟨Q, hQ, hxQ⟩
            exact ⟨Q, Or.inr hQ, hxQ⟩
        · rintro ⟨Q, hQ | hQ, hxQ⟩
          · left; rw [hPart₀.2.2]; exact ⟨Q, hQ, hxQ⟩
          · right
            change x ∈ {x : R3 | ∃ H ∈ rest, x ∈ polyCellSet H}
            rw [hPart_rest.2.2]; exact ⟨Q, hQ, hxQ⟩
      · intro Q hQ
        rcases List.mem_append.mp hQ with h1 | h2
        · exact ⟨⟨0, Nat.zero_lt_succ _⟩, hSub₀ Q h1⟩
        · obtain ⟨k, hk⟩ := hIdx_rest Q h2
          exact ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hk⟩

  have hSplitCell : ∀ (H : PolyCell3) (p : R3 × ℝ),
      (interior (polyCellSet H)).Nonempty →
      ∃ sub : List PolyCell3,
        IsPolyCellPartition (polyCellSet H) sub ∧
        (∀ Q ∈ sub, polyCellSet Q ⊆ polyCellSet H) ∧
        (∀ Q ∈ sub,
          (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) := by
    intro H p hIntH
    by_cases hStrad : (∃ x₁ ∈ polyCellSet H, inner ℝ p.1 x₁ < p.2) ∧
        (∃ x₂ ∈ polyCellSet H, p.2 < inner ℝ p.1 x₂)
    · rcases hStrad with ⟨⟨x₁, hx₁H, hx₁lt⟩, ⟨x₂, hx₂H, hx₂gt⟩⟩
      have hp1_ne : p.1 ≠ 0 := by
        intro hp0; rw [hp0, inner_zero_left] at hx₁lt hx₂gt; linarith
      have hp1_norm : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1_ne
      have hClEq : closure (interior (polyCellSet H)) = polyCellSet H :=
        ((hPolyConvex H).closure_interior_eq_closure_of_nonempty_interior hIntH).trans
          (hPolyClosed H).closure_eq
      let H_le : PolyCell3 := H ++ [p]
      let H_ge : PolyCell3 := H ++ [(-p.1, -p.2)]
      have hSet_le : polyCellSet H_le = polyCellSet H ∩ {x : R3 | inner ℝ p.1 x ≤ p.2} := by
        ext x; constructor
        · intro h
          exact ⟨fun q hq => h q (List.mem_append_left _ hq),
            h p (List.mem_append_right _ (List.mem_singleton_self p))⟩
        · rintro ⟨h1, h2⟩ q hq
          rcases List.mem_append.mp hq with hqH | hqp
          · exact h1 q hqH
          · rcases List.mem_singleton.mp hqp with rfl; exact h2
      have hSet_ge : polyCellSet H_ge = polyCellSet H ∩ {x : R3 | p.2 ≤ inner ℝ p.1 x} := by
        ext x; constructor
        · intro h
          refine ⟨fun q hq => h q (List.mem_append_left _ hq), ?_⟩
          have h2 := h (-p.1, -p.2) (List.mem_append_right _ (List.mem_singleton_self _))
          dsimp only at h2
          rw [inner_neg_left] at h2
          exact neg_le_neg_iff.mp h2
        · rintro ⟨h1, h2⟩ q hq
          rcases List.mem_append.mp hq with hqH | hqp
          · exact h1 q hqH
          · rcases List.mem_singleton.mp hqp with rfl
            have h2' : p.2 ≤ inner ℝ p.1 x := h2
            dsimp only; rw [inner_neg_left]; linarith
      have hInt_le : (interior (polyCellSet H_le)).Nonempty := by
        rw [← hClEq] at hx₁H
        have hOpen1 : IsOpen {x : R3 | inner ℝ p.1 x < p.2} :=
          isOpen_lt (continuous_const.inner continuous_id) continuous_const
        obtain ⟨y₁, hy₁_lt, hy₁_int⟩ := (mem_closure_iff.mp hx₁H) _ hOpen1 hx₁lt
        refine ⟨y₁, interior_maximal ?_ (hOpen1.inter isOpen_interior) ⟨hy₁_lt, hy₁_int⟩⟩
        rw [hSet_le]
        intro z hz
        exact ⟨interior_subset hz.2, show inner ℝ p.1 z ≤ p.2 from le_of_lt hz.1⟩
      have hInt_ge : (interior (polyCellSet H_ge)).Nonempty := by
        rw [← hClEq] at hx₂H
        have hOpen2 : IsOpen {x : R3 | p.2 < inner ℝ p.1 x} :=
          isOpen_lt continuous_const (continuous_const.inner continuous_id)
        obtain ⟨y₂, hy₂_gt, hy₂_int⟩ := (mem_closure_iff.mp hx₂H) _ hOpen2 hx₂gt
        refine ⟨y₂, interior_maximal ?_ (hOpen2.inter isOpen_interior) ⟨hy₂_gt, hy₂_int⟩⟩
        rw [hSet_ge]
        intro z hz
        exact ⟨interior_subset hz.2, show p.2 ≤ inner ℝ p.1 z from le_of_lt hz.1⟩
      have hDisj_le_ge : Disjoint (interior (polyCellSet H_le)) (interior (polyCellSet H_ge)) := by
        rw [Set.disjoint_left]
        intro z hz_le hz_ge
        have hz1 : inner ℝ p.1 z ≤ p.2 := by
          have := interior_subset hz_le; rw [hSet_le] at this; exact this.2
        have hz2 : p.2 ≤ inner ℝ p.1 z := by
          have := interior_subset hz_ge; rw [hSet_ge] at this; exact this.2
        have hz_eq : inner ℝ p.1 z = p.2 := le_antisymm hz1 hz2
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_le
        let t_step : ℝ := ε / (2 * (‖p.1‖ + 1))
        have ht_pos : 0 < t_step := div_pos hε (by linarith)
        have hInBall : z + t_step • p.1 ∈ Metric.ball z ε := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hle : t_step * ‖p.1‖ ≤ ε / 2 := by
            dsimp [t_step]
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          linarith
        have hz'_le : inner ℝ p.1 (z + t_step • p.1) ≤ p.2 := by
          have := interior_subset (hBall hInBall); rw [hSet_le] at this; exact this.2
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hz_eq] at hz'_le
        have hpos_prod : 0 < t_step * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hp1_norm)
        linarith
      refine ⟨[H_le, H_ge], ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ2
        · exact hInt_le
        · rcases List.mem_singleton.mp hQ2 with rfl
          exact hInt_ge
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hDisj_le_ge
        · exact hDisj_le_ge.symm
        · exact absurd rfl hij
      · ext x
        constructor
        · intro hx
          rcases le_total (inner ℝ p.1 x) p.2 with hle | hge
          · exact ⟨H_le, List.mem_cons_self, by rw [hSet_le]; exact ⟨hx, hle⟩⟩
          · refine ⟨H_ge, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
            rw [hSet_ge]; exact ⟨hx, hge⟩
        · rintro ⟨Q, hQ, hxQ⟩
          rcases List.mem_cons.mp hQ with rfl | hQ2
          · rw [hSet_le] at hxQ; exact hxQ.1
          · rcases List.mem_singleton.mp hQ2 with rfl
            rw [hSet_ge] at hxQ; exact hxQ.1
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ2
        · rw [hSet_le]; exact Set.inter_subset_left
        · rcases List.mem_singleton.mp hQ2 with rfl
          rw [hSet_ge]; exact Set.inter_subset_left
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ2
        · left; intro x hx; rw [hSet_le] at hx; exact hx.2
        · rcases List.mem_singleton.mp hQ2 with rfl
          right; intro x hx; rw [hSet_ge] at hx; exact hx.2
    · refine ⟨[H], ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro Q hQ; rw [List.mem_singleton.mp hQ]; exact hIntH
      · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
      · ext x; simp
      · intro Q hQ; rw [List.mem_singleton.mp hQ]
      · intro Q hQ; rw [List.mem_singleton.mp hQ]
        by_cases h1 : ∃ x₁ ∈ polyCellSet H, inner ℝ p.1 x₁ < p.2
        · left
          intro x hx; by_contra hgt
          exact hStrad ⟨h1, x, hx, lt_of_not_ge hgt⟩
        · right
          intro x hx; by_contra hlt
          exact h1 ⟨x, hx, lt_of_not_ge hlt⟩

  have hRefiner : ∀ (X : Set R3) (cells : List PolyCell3) (planes : List (R3 × ℝ)),
      IsPolyCellPartition X cells →
      ∃ cells' : List PolyCell3,
        IsPolyCellPartition X cells' ∧
        (∀ Q ∈ cells', ∃ H ∈ cells, polyCellSet Q ⊆ polyCellSet H) ∧
        (∀ Q ∈ cells', ∀ p ∈ planes,
          (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
          (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) := by
    intro X cells planes hPart
    induction planes generalizing cells with
    | nil =>
      exact ⟨cells, hPart, fun Q hQ => ⟨Q, hQ, Set.Subset.rfl⟩, by simp⟩
    | cons p ps ih =>
      let sub : (H : PolyCell3) → H ∈ cells → List PolyCell3 :=
        fun H hH => Classical.choose (hSplitCell H p (hPart.1 H hH))
      have hSubSpec : ∀ (H : PolyCell3) (hH : H ∈ cells),
          IsPolyCellPartition (polyCellSet H) (sub H hH) ∧
          (∀ Q ∈ sub H hH, polyCellSet Q ⊆ polyCellSet H) ∧
          (∀ Q ∈ sub H hH,
            (∀ x ∈ polyCellSet Q, inner ℝ p.1 x ≤ p.2) ∨
            (∀ x ∈ polyCellSet Q, p.2 ≤ inner ℝ p.1 x)) :=
        fun H hH => Classical.choose_spec (hSplitCell H p (hPart.1 H hH))
      obtain ⟨hPart1, _⟩ := hBindPart cells hPart.1 hPart.2.1 sub (fun H hH => (hSubSpec H hH).1)
      let cells₁ := cells.attach.flatMap (fun ⟨H, hH⟩ => sub H hH)
      have hPart1' : IsPolyCellPartition X cells₁ := by
        rwa [← hPart.2.2] at hPart1
      obtain ⟨cells', hPart', hSub', hSign'⟩ := ih cells₁ hPart1'
      refine ⟨cells', hPart', ?_, ?_⟩
      · intro Q hQ
        obtain ⟨Q₁, hQ₁, hQQ₁⟩ := hSub' Q hQ
        rcases List.mem_flatMap.mp hQ₁ with ⟨⟨H, hH⟩, _, hQ₁_sub⟩
        exact ⟨H, hH, hQQ₁.trans ((hSubSpec H hH).2.1 Q₁ hQ₁_sub)⟩
      · intro Q hQ q hq
        rcases List.mem_cons.mp hq with rfl | hq_ps
        · obtain ⟨Q₁, hQ₁, hQQ₁⟩ := hSub' Q hQ
          rcases List.mem_flatMap.mp hQ₁ with ⟨⟨H, hH⟩, _, hQ₁_sub⟩
          rcases (hSubSpec H hH).2.2 Q₁ hQ₁_sub with hle | hge
          · exact Or.inl (fun x hx => hle x (hQQ₁ hx))
          · exact Or.inr (fun x hx => hge x (hQQ₁ hx))
        · exact hSign' Q hQ q hq_ps

  have hAvoidBall : ∀ (ps : List (R3 × ℝ)) (c : R3) (ρ : ℝ), 0 < ρ →
      ∃ (c' : R3) (ρ' : ℝ), 0 < ρ' ∧ Metric.ball c' ρ' ⊆ Metric.ball c ρ ∧
        ∀ p ∈ ps, p.1 ≠ 0 → ∀ y ∈ Metric.ball c' ρ', inner ℝ p.1 y ≠ p.2 := by
    intro ps
    induction ps with
    | nil =>
      intro c ρ hρ
      exact ⟨c, ρ, hρ, Set.Subset.rfl, by simp⟩
    | cons p rest ih =>
      intro c ρ hρ
      have hStep1 : ∃ (c₁ : R3) (ρ₁ : ℝ), 0 < ρ₁ ∧ Metric.ball c₁ ρ₁ ⊆ Metric.ball c ρ ∧
          (p.1 ≠ 0 → ∀ y ∈ Metric.ball c₁ ρ₁, inner ℝ p.1 y ≠ p.2) := by
        by_cases hp0 : p.1 = 0
        · exact ⟨c, ρ, hρ, Set.Subset.rfl, fun h => absurd hp0 h⟩
        · have hp_norm : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
          have hc₁_ex : ∃ c₁ ∈ Metric.ball c ρ, inner ℝ p.1 c₁ ≠ p.2 := by
            by_cases heq : inner ℝ p.1 c = p.2
            · let s := ρ / (2 * ‖p.1‖)
              have hs : 0 < s := div_pos hρ (by linarith)
              refine ⟨c + s • p.1, ?_, ?_⟩
              · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                  Real.norm_of_nonneg (le_of_lt hs)]
                have : s * ‖p.1‖ = ρ / 2 := by
                  dsimp [s]; field_simp [ne_of_gt hp_norm]
                linarith
              · rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, heq]
                have : 0 < s * ‖p.1‖ ^ 2 := mul_pos hs (sq_pos_of_pos hp_norm)
                linarith
            · exact ⟨c, Metric.mem_ball_self hρ, heq⟩
          obtain ⟨c₁, hc₁_ball, hc₁_ne⟩ := hc₁_ex
          have hOpenU : IsOpen (Metric.ball c ρ ∩ {y : R3 | inner ℝ p.1 y ≠ p.2}) :=
            Metric.isOpen_ball.inter
              (isOpen_ne_fun (continuous_const.inner continuous_id) continuous_const)
          obtain ⟨ρ₁, hρ₁, hSub₁⟩ := Metric.isOpen_iff.mp hOpenU c₁ ⟨hc₁_ball, hc₁_ne⟩
          exact ⟨c₁, ρ₁, hρ₁, fun y hy => (hSub₁ hy).1, fun _ y hy => (hSub₁ hy).2⟩
      obtain ⟨c₁, ρ₁, hρ₁, hSub₁, hAvoid_p⟩ := hStep1
      obtain ⟨c', ρ', hρ', hSub', hAvoid_rest⟩ := ih c₁ ρ₁ hρ₁
      refine ⟨c', ρ', hρ', hSub'.trans hSub₁, ?_⟩
      intro q hq hq0 y hy
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · exact hAvoid_p hq0 y (hSub' hy)
      · exact hAvoid_rest q hq_rest hq0 y hy

  
  
  
  have hInnerCross : ∀ a b w : R3, inner ℝ (crossR3 a b) w = det3Vec w a b := by
    intro a b w
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    dsimp [crossR3, det3Vec, BraidClosure.mkR3]
    ring

  have hCramer : ∀ d₁ d₂ d₃ v : R3,
      det3Vec d₁ d₂ d₃ • v =
        det3Vec v d₂ d₃ • d₁ + det3Vec d₁ v d₃ • d₂ + det3Vec d₁ d₂ v • d₃ := by
    intro d₁ d₂ d₃ v
    ext i; fin_cases i <;> (dsimp [det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)

  have hTetAffineEq : ∀ (T S : Tet3) (x : R3),
      tetAffineMap T S x = pssTetEval S (pssTetBaryVec T x) := by
    intro T S x
    have h1 : tetAffineMap T S x = S.1 + tetLinearPart T S (x - T.1) := by
      change tetLinearPart T S x + (S.1 - tetLinearPart T S T.1) = S.1 + tetLinearPart T S (x - T.1)
      rw [(tetLinearPart T S).map_sub]
      abel
    rw [h1]
    ext i
    dsimp [tetLinearPart, pssTetEval, pssTetBaryVec, tetBary0, tetBary1, tetBary2, tetBary3,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hTetEvalBary : ∀ (T : Tet3), 0 < tetDet T → ∀ y : R3,
      pssTetEval T (pssTetBaryVec T y) = y := by
    intro T hDet y
    have hne : tetDet T ≠ 0 := ne_of_gt hDet
    let d₁ := T.2.1 - T.1; let d₂ := T.2.2.1 - T.1; let d₃ := T.2.2.2 - T.1
    let v := y - T.1
    have hb1 : tetBary1 T y = det3Vec v d₂ d₃ / tetDet T := by
      dsimp [tetBary1, tetNormal1]; rw [hInnerCross]
    have hb2 : tetBary2 T y = det3Vec d₁ v d₃ / tetDet T := by
      dsimp [tetBary2, tetNormal2]; rw [hInnerCross]
      congr 1; dsimp [det3Vec, d₁, d₃, v, PiLp.sub_apply]; ring
    have hb3 : tetBary3 T y = det3Vec d₁ d₂ v / tetDet T := by
      dsimp [tetBary3, tetNormal3]; rw [hInnerCross]
      congr 1; dsimp [det3Vec, d₁, d₂, v, PiLp.sub_apply]; ring
    have hcr := hCramer d₁ d₂ d₃ v
    ext i
    have hci := congrArg (fun u : R3 => u i) hcr
    dsimp [pssTetEval, pssTetBaryVec, tetBary0]
    rw [hb1, hb2, hb3]
    dsimp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hci ⊢
    have hdet_eq : tetDet T = det3Vec d₁ d₂ d₃ := rfl
    rw [← hdet_eq] at hci
    field_simp [hne]
    dsimp [v, d₁, d₂, d₃, PiLp.sub_apply] at hci
    linarith

  have hTetBaryEval : ∀ (T : Tet3), 0 < tetDet T → ∀ b : Fin 4 → ℝ,
      ∑ q : Fin 4, b q = 1 → pssTetBaryVec T (pssTetEval T b) = b := by
    intro T hDet b hsum
    have hne : tetDet T ≠ 0 := ne_of_gt hDet
    rw [Fin.sum_univ_four] at hsum
    let d₁ := T.2.1 - T.1; let d₂ := T.2.2.1 - T.1; let d₃ := T.2.2.2 - T.1
    have hdiff : pssTetEval T b - T.1 = b 1 • d₁ + b 2 • d₂ + b 3 • d₃ := by
      ext i; dsimp [pssTetEval, d₁, d₂, d₃, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hb0 : b 0 = 1 - b 1 - b 2 - b 3 := by linarith
      rw [hb0]; ring
    have hb1 : tetBary1 T (pssTetEval T b) = b 1 := by
      dsimp [tetBary1, tetNormal1]; rw [hdiff, hInnerCross]
      have hd : det3Vec (b 1 • d₁ + b 2 • d₂ + b 3 • d₃) d₂ d₃ = b 1 * tetDet T := by
        dsimp [tetDet, d₁, d₂, d₃, det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hd, mul_div_cancel_right₀ _ hne]
    have hb2 : tetBary2 T (pssTetEval T b) = b 2 := by
      dsimp [tetBary2, tetNormal2]; rw [hdiff, hInnerCross]
      have hd : det3Vec (b 1 • d₁ + b 2 • d₂ + b 3 • d₃) d₃ d₁ = b 2 * tetDet T := by
        dsimp [tetDet, d₁, d₂, d₃, det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hd, mul_div_cancel_right₀ _ hne]
    have hb3 : tetBary3 T (pssTetEval T b) = b 3 := by
      dsimp [tetBary3, tetNormal3]; rw [hdiff, hInnerCross]
      have hd : det3Vec (b 1 • d₁ + b 2 • d₂ + b 3 • d₃) d₁ d₂ = b 3 * tetDet T := by
        dsimp [tetDet, d₁, d₂, d₃, det3Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hd, mul_div_cancel_right₀ _ hne]
    funext q; fin_cases q
    · dsimp [pssTetBaryVec, tetBary0]; rw [hb1, hb2, hb3]; linarith
    · dsimp [pssTetBaryVec]; exact hb1
    · dsimp [pssTetBaryVec]; exact hb2
    · dsimp [pssTetBaryVec]; exact hb3

  have hTetCellIff : ∀ (T : Tet3), 0 < tetDet T → ∀ y : R3,
      y ∈ polyCellSet (tetCell T) ↔
        (∀ q : Fin 4, 0 ≤ pssTetBaryVec T y q) ∧ ∑ q : Fin 4, pssTetBaryVec T y q = 1 := by
    intro T hDet y
    have hsum : ∑ q : Fin 4, pssTetBaryVec T y q = 1 := by
      rw [Fin.sum_univ_four]; dsimp [pssTetBaryVec, tetBary0]; ring
    simp only [hsum, and_true, polyCellSet, tetCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    have h1 : inner ℝ (-tetNormal1 T) y ≤ inner ℝ (-tetNormal1 T) T.1 ↔ 0 ≤ tetBary1 T y := by
      rw [inner_neg_left, inner_neg_left, neg_le_neg_iff, ← sub_nonneg, ← inner_sub_right,
        tetBary1, le_div_iff₀ hDet, zero_mul]
    have h2 : inner ℝ (-tetNormal2 T) y ≤ inner ℝ (-tetNormal2 T) T.1 ↔ 0 ≤ tetBary2 T y := by
      rw [inner_neg_left, inner_neg_left, neg_le_neg_iff, ← sub_nonneg, ← inner_sub_right,
        tetBary2, le_div_iff₀ hDet, zero_mul]
    have h3 : inner ℝ (-tetNormal3 T) y ≤ inner ℝ (-tetNormal3 T) T.1 ↔ 0 ≤ tetBary3 T y := by
      rw [inner_neg_left, inner_neg_left, neg_le_neg_iff, ← sub_nonneg, ← inner_sub_right,
        tetBary3, le_div_iff₀ hDet, zero_mul]
    have h0 : inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T ↔ 0 ≤ tetBary0 T y := by
      have hsub : inner ℝ (tetNormal0 T) y - inner ℝ (tetNormal0 T) T.1 =
          (tetBary1 T y + tetBary2 T y + tetBary3 T y) * tetDet T := by
        rw [← inner_sub_right]
        dsimp [tetNormal0, tetBary1, tetBary2, tetBary3]
        rw [inner_add_left, inner_add_left]
        field_simp [ne_of_gt hDet]
      constructor
      · intro h
        have hle : (tetBary1 T y + tetBary2 T y + tetBary3 T y) * tetDet T ≤ 1 * tetDet T := by linarith
        have hle1 := le_of_mul_le_mul_right hle hDet
        dsimp [tetBary0]; linarith
      · intro h
        dsimp [tetBary0] at h
        have hle1 : tetBary1 T y + tetBary2 T y + tetBary3 T y ≤ 1 := by linarith
        have hle := mul_le_mul_of_nonneg_right hle1 (le_of_lt hDet)
        linarith
    change (inner ℝ (-tetNormal1 T) y ≤ inner ℝ (-tetNormal1 T) T.1 ∧
      inner ℝ (-tetNormal2 T) y ≤ inner ℝ (-tetNormal2 T) T.1 ∧
      inner ℝ (-tetNormal3 T) y ≤ inner ℝ (-tetNormal3 T) T.1 ∧
      inner ℝ (tetNormal0 T) y ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T) ↔
      ∀ q : Fin 4, 0 ≤ pssTetBaryVec T y q
    rw [h1, h2, h3, h0]
    constructor
    · rintro ⟨hb1, hb2, hb3, hb0⟩ q
      fin_cases q <;> assumption
    · intro h
      exact ⟨h 1, h 2, h 3, h 0⟩

  let T_std : Tet3 :=
    (BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
     BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1)
  have hDetStd : tetDet T_std = 1 := by
    dsimp [T_std, tetDet, det3Vec, BraidClosure.mkR3, PiLp.sub_apply]; norm_num
  have hDetStdPos : 0 < tetDet T_std := by rw [hDetStd]; norm_num
  have hEvalStd : ∀ u : R3, pssTetEval T_std ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] = u := by
    intro u; ext i; fin_cases i <;>
      (dsimp [T_std, pssTetEval, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hBaryStd : ∀ u : R3, pssTetBaryVec T_std u = ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2] := by
    intro u
    have h := hTetBaryEval T_std hDetStdPos ![1 - u 0 - u 1 - u 2, u 0, u 1, u 2]
      (by rw [Fin.sum_univ_four]; dsimp; ring)
    rwa [hEvalStd u] at h
  have hCellStd : polyCellSet (tetCell T_std) = stdTetSet3 := by
    ext u
    rw [hTetCellIff T_std hDetStdPos u, hBaryStd u]
    constructor
    · rintro ⟨hq, _⟩
      have h0 := hq 0; have h1 := hq 1; have h2 := hq 2; have h3 := hq 3
      dsimp at h0 h1 h2 h3
      exact ⟨h1, h2, h3, by linarith⟩
    · rintro ⟨h1, h2, h3, hsum⟩
      refine ⟨fun q => ?_, by rw [Fin.sum_univ_four]; dsimp; ring⟩
      fin_cases q <;> (dsimp; linarith)
  have hStdConv : Convex ℝ stdTetSet3 := by
    rw [← hCellStd]; exact hPolyConvex (tetCell T_std)
  have hTetAffineInv : ∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S → ∀ x : R3,
      tetAffineMap S T (tetAffineMap T S x) = x := by
    intro T S hDetT hDetS x
    rw [hTetAffineEq T S x, hTetAffineEq S T _]
    have hsum : ∑ q : Fin 4, pssTetBaryVec T x q = 1 := by
      rw [Fin.sum_univ_four]; dsimp [pssTetBaryVec, tetBary0]; ring
    rw [hTetBaryEval S hDetS _ hsum, hTetEvalBary T hDetT x]
  have hTetAffineImg : ∀ (T : Tet3), 0 < tetDet T →
      (tetAffineMap T_std T) '' stdTetSet3 = polyCellSet (tetCell T) := by
    intro T hDetT
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← hCellStd, hTetCellIff T_std hDetStdPos u] at hu
      rw [hTetAffineEq T_std T u, hTetCellIff T hDetT _, hTetBaryEval T hDetT _ hu.2]
      exact hu
    · intro hy
      refine ⟨tetAffineMap T T_std y, ?_, hTetAffineInv T T_std hDetT hDetStdPos y⟩
      rw [← hCellStd, hTetCellIff T_std hDetStdPos _, hTetAffineEq T T_std y]
      rw [hTetCellIff T hDetT y] at hy
      rw [hTetBaryEval T_std hDetStdPos _ hy.2]
      exact hy
  have hOpenTetOpen : IsOpen wtOpenTet3 := by
    have hEq : wtOpenTet3 =
        (({u : R3 | 0 < u 0} ∩ {u : R3 | 0 < u 1}) ∩ {u : R3 | 0 < u 2}) ∩
        {u : R3 | u 0 + u 1 + u 2 < 1} := by
      ext u; simp [wtOpenTet3, and_assoc]
    rw [hEq]
    exact (((isOpen_lt continuous_const (hCont_coord 0)).inter
      (isOpen_lt continuous_const (hCont_coord 1))).inter
      (isOpen_lt continuous_const (hCont_coord 2))).inter
      (isOpen_lt (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2)) continuous_const)
  have hBaryInOpen : wtBary3 ∈ wtOpenTet3 := by
    dsimp [wtOpenTet3, wtBary3, BraidClosure.mkR3]; norm_num
  have hTetIntNonempty : ∀ (T : Tet3), 0 < tetDet T → (interior (polyCellSet (tetCell T))).Nonempty := by
    intro T hDetT
    let U := (tetAffineMap T T_std) ⁻¹' wtOpenTet3
    have hOpenU : IsOpen U := hOpenTetOpen.preimage (tetAffineMap T T_std).continuous_of_finiteDimensional
    have hMemU : tetAffineMap T_std T wtBary3 ∈ U := by
      change tetAffineMap T T_std (tetAffineMap T_std T wtBary3) ∈ wtOpenTet3
      rw [hTetAffineInv T_std T hDetStdPos hDetT wtBary3]
      exact hBaryInOpen
    have hSubU : U ⊆ polyCellSet (tetCell T) := by
      intro y hy
      change tetAffineMap T T_std y ∈ wtOpenTet3 at hy
      have hu_std : tetAffineMap T T_std y ∈ stdTetSet3 :=
        ⟨le_of_lt hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2.1, le_of_lt hy.2.2.2⟩
      rw [← hTetAffineImg T hDetT]
      exact ⟨tetAffineMap T T_std y, hu_std, hTetAffineInv T T_std hDetT hDetStdPos y⟩
    exact ⟨tetAffineMap T_std T wtBary3, interior_maximal hSubU hOpenU hMemU⟩
  have hTetSubConv : ∀ {Y : Set R3} (T : Tet3), 0 < tetDet T → Convex ℝ Y →
      T.1 ∈ Y → T.2.1 ∈ Y → T.2.2.1 ∈ Y → T.2.2.2 ∈ Y →
      polyCellSet (tetCell T) ⊆ Y := by
    intro Y T hDetT hConvY h0 h1 h2 h3 y hy
    rw [hTetCellIff T hDetT y] at hy
    rw [← hTetEvalBary T hDetT y]
    let z : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
    have hz : ∀ q ∈ (Finset.univ : Finset (Fin 4)), z q ∈ Y := by
      intro q _; fin_cases q <;> assumption
    have hmem := hConvY.sum_mem (fun q _ => hy.1 q) hy.2 hz
    rwa [Fin.sum_univ_four] at hmem
  have hPullbackTetPA : ∀ (Y : Set R3) (F : R3 → R3) (T : Tet3),
      0 < tetDet T → Convex ℝ Y →
      T.1 ∈ Y → T.2.1 ∈ Y → T.2.2.1 ∈ Y → T.2.2.2 ∈ Y →
      IsPiecewiseAffineMapOn Y F →
      IsPiecewiseAffineMapOn stdTetSet3 (F ∘ tetAffineMap T_std T) := by
    intro Y F T hDetT hConvY h0 h1 h2 h3 hPA_F
    have hPartT : IsPolyCellPartition (polyCellSet (tetCell T)) [tetCell T] :=
      ⟨fun H hH => by rcases List.mem_singleton.mp hH with rfl; exact hTetIntNonempty T hDetT,
       fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij,
       by ext y; simp⟩
    have hPA_T : IsPiecewiseAffineMapOn (polyCellSet (tetCell T)) F :=
      hRestrPull.1 (polyCellSet (tetCell T)) Y [tetCell T] F hPartT
        (hTetSubConv T hDetT hConvY h0 h1 h2 h3) hPA_F
    have hEqComp : (F ∘ tetAffineMap T_std T) ∘ tetAffineMap T T_std = F := by
      funext y; dsimp; rw [hTetAffineInv T T_std hDetT hDetStdPos y]
    rw [← hEqComp] at hPA_T
    have hPA_img := hRestrPull.2 (polyCellSet (tetCell T))
      (tetAffineMap T T_std) (tetAffineMap T_std T) (F ∘ tetAffineMap T_std T)
      (hTetAffineInv T T_std hDetT hDetStdPos)
      (hTetAffineInv T_std T hDetStdPos hDetT) hPA_T
    have hImgEq : (tetAffineMap T T_std) '' polyCellSet (tetCell T) = stdTetSet3 := by
      rw [← hTetAffineImg T hDetT, ← Set.image_comp]
      have hId : (tetAffineMap T T_std ∘ tetAffineMap T_std T) = id := by
        funext u; exact hTetAffineInv T_std T hDetStdPos hDetT u
      rw [hId, Set.image_id]
    rwa [hImgEq] at hPA_img
  have hTetAffineCorners : ∀ (T : Tet3),
      tetAffineMap T_std T (fc1sbStdCorner 0) = T.1 ∧
      tetAffineMap T_std T (fc1sbStdCorner 1) = T.2.1 ∧
      tetAffineMap T_std T (fc1sbStdCorner 2) = T.2.2.1 ∧
      tetAffineMap T_std T (fc1sbStdCorner 3) = T.2.2.2 := by
    intro T
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [hTetAffineEq T_std T _, hBaryStd _];
       ext i; simp [fc1sbStdCorner, pssTetEval, LeanEval.KnotTheory.BraidClosure.mkR3])

  
  
  
  have hAffExtStd : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (M₁ M₂ : R3 →ᵃ[ℝ] V),
      M₁ (fc1sbStdCorner 0) = M₂ (fc1sbStdCorner 0) →
      M₁ (fc1sbStdCorner 1) = M₂ (fc1sbStdCorner 1) →
      M₁ (fc1sbStdCorner 2) = M₂ (fc1sbStdCorner 2) →
      M₁ (fc1sbStdCorner 3) = M₂ (fc1sbStdCorner 3) →
      ∀ u : R3, M₁ u = M₂ u := by
    intro V _ _ M₁ M₂ h0 h1 h2 h3 u
    have hu_eq : u = u 0 • fc1sbStdCorner 1 + u 1 • fc1sbStdCorner 2 + u 2 • fc1sbStdCorner 3 := by
      ext i; fin_cases i <;> simp [fc1sbStdCorner, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]
    have hc0 : fc1sbStdCorner 0 = 0 := by
      ext i; fin_cases i <;> simp [fc1sbStdCorner, BraidClosure.mkR3]
    rw [hc0] at h0
    have hdecomp : ∀ (M : R3 →ᵃ[ℝ] V) (x : R3), M x = M.linear x + M 0 :=
      fun M x => eq_add_of_sub_eq (congrFun M.decomp' x).symm
    have hl1 : M₁.linear (fc1sbStdCorner 1) = M₂.linear (fc1sbStdCorner 1) := by
      rw [congrFun M₁.decomp' _, congrFun M₂.decomp' _]; change M₁ _ - M₁ 0 = M₂ _ - M₂ 0; rw [h1, h0]
    have hl2 : M₁.linear (fc1sbStdCorner 2) = M₂.linear (fc1sbStdCorner 2) := by
      rw [congrFun M₁.decomp' _, congrFun M₂.decomp' _]; change M₁ _ - M₁ 0 = M₂ _ - M₂ 0; rw [h2, h0]
    have hl3 : M₁.linear (fc1sbStdCorner 3) = M₂.linear (fc1sbStdCorner 3) := by
      rw [congrFun M₁.decomp' _, congrFun M₂.decomp' _]; change M₁ _ - M₁ 0 = M₂ _ - M₂ 0; rw [h3, h0]
    rw [hdecomp M₁ u, hdecomp M₂ u, h0]
    congr 1
    conv_lhs => rw [hu_eq]
    conv_rhs => rw [hu_eq]
    simp only [map_add, map_smul, hl1, hl2, hl3]

  let zhStdTetEmbedLin : ∀ (m : ℕ) (t : Fin m × Fin m × Fin m × Fin m), R3 →ₗ[ℝ] (Fin m → ℝ) :=
    fun m t => {
      toFun := fun u =>
        u 0 • ((Pi.single t.2.1 (1 : ℝ) : Fin m → ℝ) - Pi.single t.1 (1 : ℝ)) +
        u 1 • ((Pi.single t.2.2.1 (1 : ℝ) : Fin m → ℝ) - Pi.single t.1 (1 : ℝ)) +
        u 2 • ((Pi.single t.2.2.2 (1 : ℝ) : Fin m → ℝ) - Pi.single t.1 (1 : ℝ))
      map_add' := fun x y => by ext i; simp [PiLp.add_apply]; ring
      map_smul' := fun c x => by ext i; simp [PiLp.smul_apply, smul_eq_mul]; ring
    }
  let zhStdTetEmbedAff : ∀ (m : ℕ) (t : Fin m × Fin m × Fin m × Fin m), R3 →ᵃ[ℝ] (Fin m → ℝ) :=
    fun m t =>
      (zhStdTetEmbedLin m t).toAffineMap +
        AffineMap.const ℝ R3 (Pi.single t.1 (1 : ℝ) : Fin m → ℝ)
  have hEmbedAffEq : ∀ (m : ℕ) (t : Fin m × Fin m × Fin m × Fin m) (u : R3),
      zhStdTetEmbedAff m t u = zhStdTetEmbed m t u := by
    intro m t u; ext i
    change (zhStdTetEmbedLin m t u + (Pi.single t.1 (1 : ℝ) : Fin m → ℝ)) i = zhStdTetEmbed m t u i
    dsimp [zhStdTetEmbedLin, zhStdTetEmbed, zhTetBaryComb]; ring

  have hEmbedCorner : ∀ (m : ℕ) (t : Fin m × Fin m × Fin m × Fin m) (r : Fin 4),
      zhStdTetEmbed m t (fc1sbStdCorner r) = (Pi.single (fc1sbTetSlot t r) (1 : ℝ) : Fin m → ℝ) := by
    intro m t r; ext i; fin_cases r <;>
      simp [zhStdTetEmbed, zhTetBaryComb, fc1sbStdCorner, fc1sbTetSlot, BraidClosure.mkR3]

  have hStdCornerMem : ∀ r : Fin 4, fc1sbStdCorner r ∈ stdTetSet3 := by
    intro r; fin_cases r <;> (dsimp [stdTetSet3, fc1sbStdCorner, BraidClosure.mkR3]; norm_num)

  have hCard3Le : ∀ {m : ℕ} (a b c : Fin m), ({a, b, c} : Finset (Fin m)).card ≤ 3 := by
    intro m a b c
    calc ({a, b, c} : Finset (Fin m)).card
        ≤ ({b, c} : Finset (Fin m)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin m)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp

  have hCard4Distinct : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro m t hcard
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have hs : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have := (Finset.card_le_card hs).trans (hCard3Le _ _ _); omega
    · intro h; have hs : zhTetFinset t ⊆ {t.1, t.2.1, t.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; tauto
      have := (Finset.card_le_card hs).trans (hCard3Le _ _ _); omega
    · intro h; have hs : zhTetFinset t ⊆ {t.1, t.2.1, t.2.2.1} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; tauto
      have := (Finset.card_le_card hs).trans (hCard3Le _ _ _); omega
    · intro h; have hs : zhTetFinset t ⊆ {t.1, t.2.2.1, t.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; tauto
      have := (Finset.card_le_card hs).trans (hCard3Le _ _ _); omega
    · intro h; have hs : zhTetFinset t ⊆ {t.1, t.2.1, t.2.2.1} := by
        intro x hx; simp [zhTetFinset, ← h] at hx ⊢; tauto
      have := (Finset.card_le_card hs).trans (hCard3Le _ _ _); omega
    · intro h; have hs : zhTetFinset t ⊆ {t.1, t.2.1, t.2.2.1} := by
        intro x hx; simp [zhTetFinset, ← h] at hx ⊢; tauto
      have := (Finset.card_le_card hs).trans (hCard3Le _ _ _); omega

  have hEmbedSlot : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset t).card = 4 → ∀ (u : R3) (r : Fin 4),
      zhStdTetEmbed m t u (fc1sbTetSlot t r) = fc1sbStdBary u r := by
    intro m t hcard u r
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4Distinct t hcard
    fin_cases r <;>
      simp [zhStdTetEmbed, zhTetBaryComb, fc1sbTetSlot, fc1sbStdBary,
        h01, h02, h03, h12, h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03,
        Ne.symm h12, Ne.symm h13, Ne.symm h23]

  have hCoordProj_embed : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset t).card = 4 → ∀ u : R3,
      fc1sbTetCoordProj t (zhStdTetEmbed m t u) = u := by
    intro m t hcard u
    have h1 := hEmbedSlot t hcard u 1
    have h2 := hEmbedSlot t hcard u 2
    have h3 := hEmbedSlot t hcard u 3
    rw [(hSlotEval t).2.1, (hStdBaryEval u).2.1] at h1
    rw [(hSlotEval t).2.2.1, (hStdBaryEval u).2.2.1] at h2
    rw [(hSlotEval t).2.2.2, (hStdBaryEval u).2.2.2] at h3
    have hc := hCoordProjEval t (zhStdTetEmbed m t u)
    ext i; fin_cases i
    · dsimp; exact hc.1.trans h1
    · dsimp; exact hc.2.1.trans h2
    · dsimp; exact hc.2.2.trans h3

  have hEmbedMemSimp : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) {u : R3},
      u ∈ stdTetSet3 → zhStdTetEmbed m t u ∈ zhSimplexCarrier m (zhTetFinset t) := by
    intro m t u hu
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    have hb0 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp [zhStdTetEmbed, zhTetBaryComb]
      have hs : ∀ v : Fin m, 0 ≤ (Pi.single v (1 : ℝ) : Fin m → ℝ) i := by
        intro v; by_cases h : i = v <;> simp [h]
      exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hb0 (hs _)) (mul_nonneg hu0 (hs _)))
        (mul_nonneg hu1 (hs _))) (mul_nonneg hu2 (hs _))
    · have hs1 : ∀ v : Fin m, ∑ i : Fin m, (Pi.single v (1 : ℝ) : Fin m → ℝ) i = 1 :=
        fun v => by simp
      dsimp [zhStdTetEmbed, zhTetBaryComb]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs1]
      ring
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨h0, h1, h2, h3⟩
      simp [zhStdTetEmbed, zhTetBaryComb, h0, h1, h2, h3]

  have hSingleMemSimp : ∀ {m : ℕ} {s : Finset (Fin m)} {v : Fin m},
      v ∈ s → (Pi.single v (1 : ℝ) : Fin m → ℝ) ∈ zhSimplexCarrier m s := by
    intro m s v hv
    refine ⟨?_, by simp, ?_⟩
    · intro i; by_cases h : i = v <;> simp [h]
    · intro i hi
      have hne : i ≠ v := fun h => hi (h ▸ hv)
      exact Pi.single_eq_of_ne hne 1

  have hSimpConv : ∀ {m : ℕ} (s : Finset (Fin m)), Convex ℝ (zhSimplexCarrier m s) := by
    intro m s x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i; exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hx.2.1, hy.2.1]
      linarith
    · intro i hi; simp [hx.2.2 i hi, hy.2.2 i hi]

  have hSimpToEmbed : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset t).card = 4 → ∀ {w : Fin m → ℝ},
      w ∈ zhSimplexCarrier m (zhTetFinset t) →
      fc1sbTetCoordProj t w ∈ stdTetSet3 ∧ zhStdTetEmbed m t (fc1sbTetCoordProj t w) = w := by
    intro m t hcard w hw
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4Distinct t hcard
    have hsum_tet : ∑ i ∈ zhTetFinset t, w i = 1 := by
      rw [← hw.2.1]
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    have hsum4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
      dsimp [zhTetFinset] at hsum_tet
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton] at hsum_tet
      linarith
    have hc := hCoordProjEval t w
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hc.1]; exact hw.1 t.2.1
      · rw [hc.2.1]; exact hw.1 t.2.2.1
      · rw [hc.2.2]; exact hw.1 t.2.2.2
      · rw [hc.1, hc.2.1, hc.2.2]; linarith [hw.1 t.1]
    · ext i
      by_cases hi : i ∈ zhTetFinset t
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [← (hSlotEval t).1, hEmbedSlot t hcard _ 0, (hSlotEval t).1,
              (hStdBaryEval _).1, hc.1, hc.2.1, hc.2.2]
          linarith
        · rw [← (hSlotEval t).2.1, hEmbedSlot t hcard _ 1, (hSlotEval t).2.1,
              (hStdBaryEval _).2.1, hc.1]
        · rw [← (hSlotEval t).2.2.1, hEmbedSlot t hcard _ 2, (hSlotEval t).2.2.1,
              (hStdBaryEval _).2.2.1, hc.2.1]
        · rw [← (hSlotEval t).2.2.2, hEmbedSlot t hcard _ 3, (hSlotEval t).2.2.2,
              (hStdBaryEval _).2.2.2, hc.2.2]
      · rw [hw.2.2 i hi]
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hn0, hn1, hn2, hn3⟩
        simp [zhStdTetEmbed, zhTetBaryComb, hn0, hn1, hn2, hn3]

  have hNodupMapInj : ∀ {α β : Type} (f : α → β) (L : List α),
      (L.map f).Nodup → ∀ {a b : α}, a ∈ L → b ∈ L → f a = f b → a = b := by
    intro α β f L
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons]
      rintro ⟨hx_not_mem, hnd_xs⟩ a b ha hb hfab
      rcases List.mem_cons.mp ha with rfl | ha_xs <;>
        rcases List.mem_cons.mp hb with rfl | hb_xs
      · rfl
      · exfalso; exact hx_not_mem (hfab ▸ List.mem_map_of_mem hb_xs)
      · exfalso; exact hx_not_mem (hfab.symm ▸ List.mem_map_of_mem ha_xs)
      · exact ih hnd_xs ha_xs hb_xs hfab

  have hBdrySubCarr : ∀ (K : ZHCombMan3), K.bdryCarrier ⊆ K.carrier := by
    rintro K w ⟨f, ⟨_, hlen1⟩, hwf⟩
    cases hL : K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil => rw [hL] at hlen1; simp at hlen1
    | cons t rest =>
      have ht_mem : t ∈ K.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hL]; exact List.mem_cons_self
      rw [List.mem_filter] at ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true ht_mem.2
      exact ⟨t, ht_mem.1, hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun hif => hi (hf_sub hif))⟩

  have hSingKernel : ∀ d₁ d₂ d₃ : R3, det3Vec d₁ d₂ d₃ = 0 →
      ∃ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧ c₁ • d₁ + c₂ • d₂ + c₃ • d₃ = 0 := by
    intro d₁ d₂ d₃ hdet0
    by_cases hn : crossR3 d₂ d₃ ≠ 0
    · let n := crossR3 d₂ d₃
      refine ⟨det3Vec n d₂ d₃, -det3Vec n d₁ d₃, -det3Vec n d₂ d₁, ?_, ?_⟩
      · left
        rw [← hInnerCross d₂ d₃ n]
        exact inner_self_eq_zero.not.mpr hn
      · have hcr := hCramer n d₂ d₃ d₁
        rw [hdet0, zero_smul, zero_add] at hcr
        ext i
        have hci := congrArg (fun u : R3 => u i) hcr
        dsimp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hci ⊢
        linarith
    · push Not at hn
      by_cases hd3 : d₃ ≠ 0
      · refine ⟨0, inner ℝ d₃ d₃, -inner ℝ d₂ d₃, ?_, ?_⟩
        · right; left; exact inner_self_eq_zero.not.mpr hd3
        · have hcr0 := congrArg (fun u : R3 => u 0) hn
          have hcr1 := congrArg (fun u : R3 => u 1) hn
          have hcr2 := congrArg (fun u : R3 => u 2) hn
          dsimp [crossR3, BraidClosure.mkR3] at hcr0 hcr1 hcr2
          ext i
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
          fin_cases i
          · dsimp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination d₃.ofLp 1 * hcr2 - d₃.ofLp 2 * hcr1
          · dsimp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination d₃.ofLp 2 * hcr0 - d₃.ofLp 0 * hcr2
          · dsimp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination d₃.ofLp 0 * hcr1 - d₃.ofLp 1 * hcr0
      · push Not at hd3
        refine ⟨0, 0, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
        rw [hd3]; simp

  have hDetNonzero : ∀ (K : ZHCombMan3) (v : Fin K.n) (L_v : (Fin K.n → ℝ) →ₗ[ℝ] R3),
      (∀ t ∈ K.tets, (zhTetFinset t).card = 4) →
      Set.InjOn L_v (K.closedStar v) →
      ∀ t ∈ K.tets, v ∈ zhTetFinset t → pkstTetDetL L_v t ≠ 0 := by
    intro K v L_v hCard4 hInjL t ht hv hdet0
    let d₁ := L_v (Pi.single t.2.1 1) - L_v (Pi.single t.1 1)
    let d₂ := L_v (Pi.single t.2.2.1 1) - L_v (Pi.single t.1 1)
    let d₃ := L_v (Pi.single t.2.2.2 1) - L_v (Pi.single t.1 1)
    obtain ⟨c₁, c₂, c₃, hnz, hcomb⟩ := hSingKernel d₁ d₂ d₃ hdet0
    let M := |c₁| + |c₂| + |c₃|
    have hM_pos : 0 < M := by
      dsimp [M]
      rcases hnz with h1 | h2 | h3
      · linarith [abs_pos.mpr h1, abs_nonneg c₂, abs_nonneg c₃]
      · linarith [abs_nonneg c₁, abs_pos.mpr h2, abs_nonneg c₃]
      · linarith [abs_nonneg c₁, abs_nonneg c₂, abs_pos.mpr h3]
    let η := 1 / (8 * M)
    have hη_pos : 0 < η := div_pos one_pos (by linarith)
    have hηM : η * M = 1 / 8 := by dsimp [η]; field_simp [ne_of_gt hM_pos]
    have hb1 : |η * c₁| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos hη_pos]; nlinarith [abs_nonneg c₂, abs_nonneg c₃]
    have hb2 : |η * c₂| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos hη_pos]; nlinarith [abs_nonneg c₁, abs_nonneg c₃]
    have hb3 : |η * c₃| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos hη_pos]; nlinarith [abs_nonneg c₁, abs_nonneg c₂]
    have hbsum : |η * c₁ + η * c₂ + η * c₃| ≤ 1 / 8 := by
      have htri1 := abs_add_le (η * c₁ + η * c₂) (η * c₃)
      have htri2 := abs_add_le (η * c₁) (η * c₂)
      have hm1 : |η * c₁| = η * |c₁| := by rw [abs_mul, abs_of_pos hη_pos]
      have hm2 : |η * c₂| = η * |c₂| := by rw [abs_mul, abs_of_pos hη_pos]
      have hm3 : |η * c₃| = η * |c₃| := by rw [abs_mul, abs_of_pos hη_pos]
      have hsumM : η * |c₁| + η * |c₂| + η * |c₃| = 1 / 8 := by
        calc η * |c₁| + η * |c₂| + η * |c₃| = η * M := by dsimp [M]; ring
          _ = 1 / 8 := hηM
      linarith
    let u_pos := BraidClosure.mkR3 (1 / 4 + η * c₁) (1 / 4 + η * c₂) (1 / 4 + η * c₃)
    let u_neg := BraidClosure.mkR3 (1 / 4 - η * c₁) (1 / 4 - η * c₂) (1 / 4 - η * c₃)
    have hu_pos : u_pos ∈ stdTetSet3 := by
      have hp := hMkR3 (1 / 4 + η * c₁) (1 / 4 + η * c₂) (1 / 4 + η * c₃)
      change 0 ≤ u_pos 0 ∧ 0 ≤ u_pos 1 ∧ 0 ≤ u_pos 2 ∧ u_pos 0 + u_pos 1 + u_pos 2 ≤ 1
      rw [hp.1, hp.2.1, hp.2.2]
      rw [abs_le] at hb1 hb2 hb3 hbsum
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hu_neg : u_neg ∈ stdTetSet3 := by
      have hn := hMkR3 (1 / 4 - η * c₁) (1 / 4 - η * c₂) (1 / 4 - η * c₃)
      change 0 ≤ u_neg 0 ∧ 0 ≤ u_neg 1 ∧ 0 ≤ u_neg 2 ∧ u_neg 0 + u_neg 1 + u_neg 2 ≤ 1
      rw [hn.1, hn.2.1, hn.2.2]
      rw [abs_le] at hb1 hb2 hb3 hbsum
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hw_pos : zhStdTetEmbed K.n t u_pos ∈ K.closedStar v :=
      ⟨t, ht, hv, hEmbedMemSimp t hu_pos⟩
    have hw_neg : zhStdTetEmbed K.n t u_neg ∈ K.closedStar v :=
      ⟨t, ht, hv, hEmbedMemSimp t hu_neg⟩
    have hL_eval : ∀ u : R3, L_v (zhStdTetEmbed K.n t u) =
        L_v (Pi.single t.1 1) + u 0 • d₁ + u 1 • d₂ + u 2 • d₃ := by
      intro u
      rw [← hEmbedAffEq K.n t u]
      change L_v (zhStdTetEmbedLin K.n t u + (Pi.single t.1 (1 : ℝ) : Fin K.n → ℝ)) = _
      dsimp [zhStdTetEmbedLin, d₁, d₂, d₃]
      simp only [map_add, map_smul, map_sub]
      abel
    have hL_eq : L_v (zhStdTetEmbed K.n t u_pos) = L_v (zhStdTetEmbed K.n t u_neg) := by
      rw [hL_eval u_pos, hL_eval u_neg]
      have hdiff : (L_v (Pi.single t.1 1) + u_pos 0 • d₁ + u_pos 1 • d₂ + u_pos 2 • d₃) -
          (L_v (Pi.single t.1 1) + u_neg 0 • d₁ + u_neg 1 • d₂ + u_neg 2 • d₃) =
          (2 * η) • (c₁ • d₁ + c₂ • d₂ + c₃ • d₃) := by
        dsimp [u_pos, u_neg, BraidClosure.mkR3]
        ext i; dsimp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcomb, smul_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    have hw_eq := hInjL hw_pos hw_neg hL_eq
    have hu_eq : u_pos = u_neg := by
      have := congrArg (fc1sbTetCoordProj t) hw_eq
      rwa [hCoordProj_embed t (hCard4 t ht), hCoordProj_embed t (hCard4 t ht)] at this
    have hc1_0 : c₁ = 0 := by
      have := congrArg (fun u : R3 => u 0) hu_eq
      dsimp [u_pos, u_neg, BraidClosure.mkR3] at this
      nlinarith
    have hc2_0 : c₂ = 0 := by
      have := congrArg (fun u : R3 => u 1) hu_eq
      dsimp [u_pos, u_neg, BraidClosure.mkR3] at this
      nlinarith
    have hc3_0 : c₃ = 0 := by
      have := congrArg (fun u : R3 => u 2) hu_eq
      dsimp [u_pos, u_neg, BraidClosure.mkR3] at this
      nlinarith
    rcases hnz with h | h | h
    · exact h hc1_0
    · exact h hc2_0
    · exact h hc3_0

  
  have hNodup_K1 : (K₁.tets.map zhTetFinset).Nodup := hMan_K1.2.1
  have hCard4_K1 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 := hMan_K1.2.2.1
  have hCard4_W11 : ∀ t ∈ W₁₁.tets, (zhTetFinset t).card = 4 := hMan_W11.2.2.1
  rcases hLocalGlue with ⟨_hδ_pos, _hM_ge1, _hMesh6, _hCoordIn, hGridPlanes,
    _hSignCompat, _hFaceBary, _hGlobInj, hVertOmega, hIotaOldVert, hVertPtInj,
    hGlueInt, hGlue1, hGlue2, _hGlueDiam⟩

  have hIotaSingle : ∀ v' : Fin K'.n,
      ι_ref (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) = fc1sbVertPt K₁ M_grid ℒ v' := by
    intro v'
    change ∑ u : Fin K'.n, (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) u • fc1sbVertPt K₁ M_grid ℒ u = _
    rw [Finset.sum_eq_single v']
    · simp
    · intro u _ huv; rw [Pi.single_eq_of_ne huv, zero_smul]
    · intro h; exact absurd (Finset.mem_univ v') h

  
  have hCandBdryZero : ∀ b ∈ fc1sbBdryVerts K₁, ∀ z ∈ fc1sbCandPts K₁ M_grid ℒ, z b = 0 := by
    intro b hb z hz
    dsimp [fc1sbCandPts] at hz
    rcases List.mem_append.mp hz with hz_left | hz_right
    · rcases List.mem_map.mp hz_left with ⟨v, hv_flt, rfl⟩
      have hv_nbdry : v ∉ fc1sbBdryVerts K₁ := of_decide_eq_true (List.mem_filter.mp hv_flt).2
      have hne : b ≠ v := fun h => hv_nbdry (h ▸ hb)
      exact Pi.single_eq_of_ne hne 1
    · rcases List.mem_flatMap.mp hz_right with ⟨t, ht, hz_t⟩
      by_cases hb_in_t : b ∈ zhTetFinset t
      · have hslot_ex : ∃ r : Fin 4, fc1sbTetSlot t r = b := by
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hb_in_t
          rcases hb_in_t with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        obtain ⟨r_b, hr_b⟩ := hslot_ex
        have hr_in_B : r_b ∈ fc1sbBSlots K₁ t := by
          dsimp [fc1sbBSlots]
          exact List.mem_filter.mpr ⟨List.mem_finRange r_b, decide_eq_true (hr_b.symm ▸ hb)⟩
        rcases hB : fc1sbBSlots K₁ t with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩⟩
        · rw [hB] at hr_in_B; simp at hr_in_B
        · rw [hB] at hz_t hr_in_B
          have hrb_eq : r_b = r₀ := List.mem_singleton.mp hr_in_B
          dsimp only at hz_t
          rcases List.mem_flatMap.mp hz_t with ⟨fl, hfl_list, hz_fl⟩
          have hfl : fl ∈ fc1sbFlags3 K₁ M_grid ℒ t := Finset.mem_toList.mp hfl_list
          have hF2 := (hGlue1 t ht r₀ hB).2.2.2 fl hfl
          rcases List.mem_map.mp hz_fl with ⟨τ, hτ_in, rfl⟩
          rw [← hr_b, hrb_eq, hEmbedSlot t (hCard4_K1 t ht) _ r₀]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl | rfl
          · exact hF2.1.2
          · exact hF2.2.1.2
          · exact hF2.2.2.1.2
        · rw [hB] at hz_t hr_in_B
          dsimp only at hz_t
          rcases List.mem_flatMap.mp hz_t with ⟨fl, hfl_list, hz_fl⟩
          have hfl : fl ∈ fc1sbFlags2 K₁ M_grid ℒ t := Finset.mem_toList.mp hfl_list
          have hE1 := (hGlue2 t ht r₀ r₁ hB).2.2.2 fl hfl
          rcases List.mem_map.mp hz_fl with ⟨τ, hτ_in, rfl⟩
          rw [← hr_b, hEmbedSlot t (hCard4_K1 t ht) _ r_b]
          have hrb_cases : r_b = r₀ ∨ r_b = r₁ := by simpa using hr_in_B
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_in
          rcases hτ_in with rfl | rfl <;> rcases hrb_cases with rfl | rfl
          · exact hE1.1.2.1
          · exact hE1.1.2.2
          · exact hE1.2.1.2.1
          · exact hE1.2.1.2.2
        · rw [hB] at hz_t; simp at hz_t
      · have hz_u : ∃ u : R3, z = zhStdTetEmbed K₁.n t u := by
          rcases hB : fc1sbBSlots K₁ t with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rest⟩⟩⟩
          · rw [hB] at hz_t; dsimp only at hz_t
            rcases List.mem_map.mp hz_t with ⟨u, _, rfl⟩; exact ⟨_, rfl⟩
          · rw [hB] at hz_t; dsimp only at hz_t
            rcases List.mem_flatMap.mp hz_t with ⟨fl, _, hz_fl⟩
            rcases List.mem_map.mp hz_fl with ⟨τ, _, rfl⟩; exact ⟨_, rfl⟩
          · rw [hB] at hz_t; dsimp only at hz_t
            rcases List.mem_flatMap.mp hz_t with ⟨fl, _, hz_fl⟩
            rcases List.mem_map.mp hz_fl with ⟨τ, _, rfl⟩; exact ⟨_, rfl⟩
          · rw [hB] at hz_t; simp at hz_t
        obtain ⟨u, rfl⟩ := hz_u
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hb_in_t
        rcases hb_in_t with ⟨h0, h1, h2, h3⟩
        simp [zhStdTetEmbed, zhTetBaryComb, h0, h1, h2, h3]

  have hVertBdry : ∀ (b : Fin K₁.n) (hb : b ∈ fc1sbBdryVerts K₁),
      fc1sbVertPt K₁ M_grid ℒ (fc1sbEmbBdry K₁ M_grid ℒ b hb) = Pi.single b (1 : ℝ) := by
    intro b hb
    dsimp [fc1sbEmbBdry, fc1sbVertPt]
    rw [Fin.addCases_left]
    simp

  have hBdryCoord : ∀ (b : Fin K₁.n) (hb : b ∈ fc1sbBdryVerts K₁) (w : Fin K'.n → ℝ),
      (ι_ref w) b = w (fc1sbEmbBdry K₁ M_grid ℒ b hb) := by
    intro b hb w
    have hOmegaZero : ∀ j : Fin (fc1sbActiveOmega K₁ M_grid ℒ).card,
        fc1sbOmegaPt K₁ M_grid ℒ j b = 0 := by
      intro j
      have hex : ∃ z ∈ fc1sbCandPts K₁ M_grid ℒ,
          zhRefGlobSign ℒ z = ((fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm j).1 := by
        have hm := ((fc1sbActiveOmega K₁ M_grid ℒ).equivFin.symm j).2
        dsimp [fc1sbActiveOmega] at hm
        exact List.mem_map.mp (List.mem_toFinset.mp hm)
      have hmem : fc1sbOmegaPt K₁ M_grid ℒ j ∈ fc1sbCandPts K₁ M_grid ℒ := by
        change Classical.choose hex ∈ fc1sbCandPts K₁ M_grid ℒ
        exact (Classical.choose_spec hex).1
      exact hCandBdryZero b hb _ hmem
    have hEvalSum : (ι_ref w) b =
        ∑ v : Fin (fc1sbVertCard K₁ M_grid ℒ), w v * fc1sbVertPt K₁ M_grid ℒ v b := by
      change (∑ v : Fin (fc1sbVertCard K₁ M_grid ℒ), w v • fc1sbVertPt K₁ M_grid ℒ v) b = _
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hEvalSum]
    have hSplit : ∑ v : Fin (fc1sbVertCard K₁ M_grid ℒ), w v * fc1sbVertPt K₁ M_grid ℒ v b =
        (∑ i : Fin (fc1sbBdryVerts K₁).card,
          w (Fin.castAdd (fc1sbActiveOmega K₁ M_grid ℒ).card i) *
            fc1sbVertPt K₁ M_grid ℒ (Fin.castAdd (fc1sbActiveOmega K₁ M_grid ℒ).card i) b) +
        (∑ j : Fin (fc1sbActiveOmega K₁ M_grid ℒ).card,
          w (Fin.natAdd (fc1sbBdryVerts K₁).card j) *
            fc1sbVertPt K₁ M_grid ℒ (Fin.natAdd (fc1sbBdryVerts K₁).card j) b) :=
      Fin.sum_univ_add (fun v : Fin ((fc1sbBdryVerts K₁).card + (fc1sbActiveOmega K₁ M_grid ℒ).card) =>
        w v * fc1sbVertPt K₁ M_grid ℒ v b)
    rw [hSplit]
    have hRight : ∑ j : Fin (fc1sbActiveOmega K₁ M_grid ℒ).card,
        w (Fin.natAdd (fc1sbBdryVerts K₁).card j) *
          fc1sbVertPt K₁ M_grid ℒ (Fin.natAdd (fc1sbBdryVerts K₁).card j) b = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      dsimp [fc1sbVertPt]
      rw [Fin.addCases_right, hOmegaZero j, mul_zero]
    rw [hRight, add_zero]
    let i₀ : Fin (fc1sbBdryVerts K₁).card := (fc1sbBdryVerts K₁).equivFin ⟨b, hb⟩
    rw [Finset.sum_eq_single i₀]
    · dsimp [fc1sbVertPt, fc1sbEmbBdry, i₀]
      rw [Fin.addCases_left]
      simp
    · intro i _ hi
      dsimp [fc1sbVertPt]
      rw [Fin.addCases_left]
      have hne : b ≠ ((fc1sbBdryVerts K₁).equivFin.symm i).1 := by
        intro heq
        apply hi
        have hsub : ((fc1sbBdryVerts K₁).equivFin.symm i) = ⟨b, hb⟩ := Subtype.ext heq.symm
        simpa [i₀] using congrArg ((fc1sbBdryVerts K₁).equivFin) hsub
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h

  have hIotaSingleV : ∀ v' : Fin (fc1sbVertCard K₁ M_grid ℒ),
      fc1sbIotaRef K₁ M_grid ℒ (Pi.single v' 1) = fc1sbVertPt K₁ M_grid ℒ v' := by
    intro v'
    change ∑ u : Fin (fc1sbVertCard K₁ M_grid ℒ),
        (Pi.single v' (1 : ℝ) : Fin (fc1sbVertCard K₁ M_grid ℒ) → ℝ) u •
          fc1sbVertPt K₁ M_grid ℒ u = _
    rw [Finset.sum_eq_single v']
    · simp
    · intro u _ huv; rw [Pi.single_eq_of_ne huv, zero_smul]
    · intro h; exact absurd (Finset.mem_univ v') h

  
  let emitPos : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Fin K'.n → R3 :=
    fun t v' => fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ v')
  let emitTet3 : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) →
      (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → Tet3 :=
    fun t t' => (emitPos t t'.1, emitPos t t'.2.1, emitPos t t'.2.2.1, emitPos t t'.2.2.2)
  let emitPosV : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) →
      Fin (fc1sbVertCard K₁ M_grid ℒ) → R3 :=
    fun t v' => fc1sbTetCoordProj t (fc1sbVertPt K₁ M_grid ℒ v')
  let emitTet3V : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) →
      (Fin (fc1sbVertCard K₁ M_grid ℒ) × Fin (fc1sbVertCard K₁ M_grid ℒ) ×
       Fin (fc1sbVertCard K₁ M_grid ℒ) × Fin (fc1sbVertCard K₁ M_grid ℒ)) → Tet3 :=
    fun t t' => (emitPosV t t'.1, emitPosV t t'.2.1, emitPosV t t'.2.2.1, emitPosV t t'.2.2.2)

  have hOrientHelper : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      (zhTetFinset t).card = 4 →
      ∀ (p₀ p₁ p₂ p₃ : R3)
        (q : Fin (fc1sbVertCard K₁ M_grid ℒ) × Fin (fc1sbVertCard K₁ M_grid ℒ) ×
             Fin (fc1sbVertCard K₁ M_grid ℒ) × Fin (fc1sbVertCard K₁ M_grid ℒ))
        {P_extra : Prop},
      p₀ ∈ stdTetSet3 → p₁ ∈ stdTetSet3 → p₂ ∈ stdTetSet3 → p₃ ∈ stdTetSet3 →
      fc1sbVertPt K₁ M_grid ℒ q.1 = zhStdTetEmbed K₁.n t p₀ →
      fc1sbVertPt K₁ M_grid ℒ q.2.1 = zhStdTetEmbed K₁.n t p₁ →
      fc1sbVertPt K₁ M_grid ℒ q.2.2.1 = zhStdTetEmbed K₁.n t p₂ →
      fc1sbVertPt K₁ M_grid ℒ q.2.2.2 = zhStdTetEmbed K₁.n t p₃ →
      det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) ≠ 0 →
      P_extra →
      0 < tetDet (emitTet3V t (fc1sbOrientInStd p₀ p₁ p₂ p₃ q)) ∧
      (emitTet3V t (fc1sbOrientInStd p₀ p₁ p₂ p₃ q)).1 ∈ stdTetSet3 ∧
      (emitTet3V t (fc1sbOrientInStd p₀ p₁ p₂ p₃ q)).2.1 ∈ stdTetSet3 ∧
      (emitTet3V t (fc1sbOrientInStd p₀ p₁ p₂ p₃ q)).2.2.1 ∈ stdTetSet3 ∧
      (emitTet3V t (fc1sbOrientInStd p₀ p₁ p₂ p₃ q)).2.2.2 ∈ stdTetSet3 ∧
      fc1sbVertPt K₁ M_grid ℒ (fc1sbOrientInStd p₀ p₁ p₂ p₃ q).1 =
        zhStdTetEmbed K₁.n t (emitTet3V t (fc1sbOrientInStd p₀ p₁ p₂ p₃ q)).1 ∧
      fc1sbVertPt K₁ M_grid ℒ (fc1sbOrientInStd p₀ p₁ p₂ p₃ q).2.1 =
        zhStdTetEmbed K₁.n t (emitTet3V t (fc1sbOrientInStd p₀ p₁ p₂ p₃ q)).2.1 ∧
      fc1sbVertPt K₁ M_grid ℒ (fc1sbOrientInStd p₀ p₁ p₂ p₃ q).2.2.1 =
        zhStdTetEmbed K₁.n t (emitTet3V t (fc1sbOrientInStd p₀ p₁ p₂ p₃ q)).2.2.1 ∧
      fc1sbVertPt K₁ M_grid ℒ (fc1sbOrientInStd p₀ p₁ p₂ p₃ q).2.2.2 =
        zhStdTetEmbed K₁.n t (emitTet3V t (fc1sbOrientInStd p₀ p₁ p₂ p₃ q)).2.2.2 ∧
      P_extra := by
    intro t hcard p₀ p₁ p₂ p₃ q P_extra hp₀ hp₁ hp₂ hp₃ hv0 hv1 hv2 hv3 hdet_ne hExtra
    have hpos0 : emitPosV t q.1 = p₀ := by
      dsimp [emitPosV]; rw [hv0, hCoordProj_embed t hcard]
    have hpos1 : emitPosV t q.2.1 = p₁ := by
      dsimp [emitPosV]; rw [hv1, hCoordProj_embed t hcard]
    have hpos2 : emitPosV t q.2.2.1 = p₂ := by
      dsimp [emitPosV]; rw [hv2, hCoordProj_embed t hcard]
    have hpos3 : emitPosV t q.2.2.2 = p₃ := by
      dsimp [emitPosV]; rw [hv3, hCoordProj_embed t hcard]
    dsimp only [fc1sbOrientInStd]
    split_ifs with hpos_det
    · dsimp only [emitTet3V]
      rw [hpos0, hpos1, hpos2, hpos3]
      exact ⟨hpos_det, hp₀, hp₁, hp₂, hp₃, hv0, hv1, hv2, hv3, hExtra⟩
    · dsimp only [emitTet3V]
      rw [hpos0, hpos2, hpos1, hpos3]
      have hneg_det : det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos_det) hdet_ne
      have hswap : det3Vec (p₂ - p₀) (p₁ - p₀) (p₃ - p₀) =
          -det3Vec (p₁ - p₀) (p₂ - p₀) (p₃ - p₀) := by
        dsimp [det3Vec]; ring
      refine ⟨?_, hp₀, hp₂, hp₁, hp₃, hv0, hv2, hv1, hv3, hExtra⟩
      change 0 < det3Vec (p₂ - p₀) (p₁ - p₀) (p₃ - p₀)
      linarith

  have hEmitSpec : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (ht : t ∈ K₁.tets)
      (t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      t' ∈ fc1sbEmitTet K₁ M_grid ℒ t ht →
      let T := emitTet3 t t'
      0 < tetDet T ∧
      T.1 ∈ stdTetSet3 ∧ T.2.1 ∈ stdTetSet3 ∧ T.2.2.1 ∈ stdTetSet3 ∧ T.2.2.2 ∈ stdTetSet3 ∧
      (∀ u : R3, ι_ref (zhStdTetEmbed K'.n t' u) = zhStdTetEmbed K₁.n t (tetAffineMap T_std T u)) ∧
      (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref w ∈ zhSimplexCarrier K₁.n (zhTetFinset t)) ∧
      (fc1sbBSlots K₁ t = [] →
        ∃ τ₃ ∈ zhRefTetChambers M_grid ℒ t,
          T.1 ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃ ∧
          T.2.1 ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃ ∧
          T.2.2.1 ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃ ∧
          T.2.2.2 ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃) := by
    intro t ht t' ht'
    have hcard_t : (zhTetFinset t).card = 4 := hCard4_K1 t ht
    have ht'_in_K' : t' ∈ K'.tets := by
      dsimp [K', fc1sbBuildCombMan]
      exact List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, ht'⟩
    have hcard_t' : (zhTetFinset t').card = 4 := hCard4_K' t' ht'_in_K'
    have hCoreV : ∀ (t'_v : Fin (fc1sbVertCard K₁ M_grid ℒ) × Fin (fc1sbVertCard K₁ M_grid ℒ) ×
          Fin (fc1sbVertCard K₁ M_grid ℒ) × Fin (fc1sbVertCard K₁ M_grid ℒ)),
        t'_v ∈ fc1sbEmitTet K₁ M_grid ℒ t ht →
        0 < tetDet (emitTet3V t t'_v) ∧
        (emitTet3V t t'_v).1 ∈ stdTetSet3 ∧ (emitTet3V t t'_v).2.1 ∈ stdTetSet3 ∧
        (emitTet3V t t'_v).2.2.1 ∈ stdTetSet3 ∧ (emitTet3V t t'_v).2.2.2 ∈ stdTetSet3 ∧
        fc1sbVertPt K₁ M_grid ℒ t'_v.1 = zhStdTetEmbed K₁.n t (emitTet3V t t'_v).1 ∧
        fc1sbVertPt K₁ M_grid ℒ t'_v.2.1 = zhStdTetEmbed K₁.n t (emitTet3V t t'_v).2.1 ∧
        fc1sbVertPt K₁ M_grid ℒ t'_v.2.2.1 = zhStdTetEmbed K₁.n t (emitTet3V t t'_v).2.2.1 ∧
        fc1sbVertPt K₁ M_grid ℒ t'_v.2.2.2 = zhStdTetEmbed K₁.n t (emitTet3V t t'_v).2.2.2 ∧
        (fc1sbBSlots K₁ t = [] →
          ∃ τ₃ ∈ zhRefTetChambers M_grid ℒ t,
            (emitTet3V t t'_v).1 ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃ ∧
            (emitTet3V t t'_v).2.1 ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃ ∧
            (emitTet3V t t'_v).2.2.1 ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃ ∧
            (emitTet3V t t'_v).2.2.2 ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃) := by
      intro t'_v ht'_v
      unfold fc1sbEmitTet at ht'_v
      dsimp only at ht'_v
      split at ht'_v
      · 
        rename_i hB
        rcases List.mem_map.mp ht'_v with ⟨q, hq, rfl⟩
        let planes_t := zhRefTetPlanes M_grid ℒ t
        let ch_t := zhRefTetChambers M_grid ℒ t
        let K_t := zhRefTetComb M_grid ℒ t
        obtain ⟨hChNe, hChSpec, _, _⟩ := hGlueInt t ht hB
        have hGrid := hGridPlanes t ht hcard_t
        rcases hArr planes_t 2 (2 * M_grid) hGrid with
          ⟨hA_refl, hA_trans, _, _, hA_memCl, _, _, _, _, hA_bary, _, _, _, _, _, _, _, _, _, _, hA_comb⟩
        rcases hA_comb ch_t hChNe (fun τ hτ => ⟨(hChSpec τ hτ).1, (hChSpec τ hτ).2.1⟩) with
          ⟨_, _, _, hK_pos, _, _, _, hK_det, _, _, _, _, hK_flags, _⟩
        have hEmbVert : ∀ (h0 : fc1sbBSlots K₁ t = []) (u : Fin (zhRefTetComb M_grid ℒ t).n),
            fc1sbVertPt K₁ M_grid ℒ (fc1sbEmbIntTet K₁ M_grid ℒ t ht h0 u) =
              zhStdTetEmbed K₁.n t (K_t.pos u) := by
          intro h0 u
          dsimp [fc1sbEmbIntTet]
          refine hVertOmega (zhStdTetEmbed K₁.n t (K_t.pos u)) ?_ _
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [h0]
          exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
        have hPosEq : ∀ (h0 : fc1sbBSlots K₁ t = []) (u : Fin (zhRefTetComb M_grid ℒ t).n),
            emitPosV t (fc1sbEmbIntTet K₁ M_grid ℒ t ht h0 u) = K_t.pos u := by
          intro h0 u; dsimp [emitPosV]; rw [hEmbVert h0 u, hCoordProj_embed t hcard_t]
        have hTEq : ∀ (h0 : fc1sbBSlots K₁ t = []),
            emitTet3V t (zhRefMapTet4 (fc1sbEmbIntTet K₁ M_grid ℒ t ht h0) q) =
              (K_t.pos q.1, K_t.pos q.2.1, K_t.pos q.2.2.1, K_t.pos q.2.2.2) := by
          intro h0
          dsimp [emitTet3V, zhRefMapTet4]
          rw [hPosEq, hPosEq, hPosEq, hPosEq]
        have hq_mem_map : tetFinset q ∈ K_t.tets.map tetFinset := List.mem_map_of_mem hq
        obtain ⟨_, F, hF_mem, hF_img⟩ := (hK_flags (tetFinset q)).mp hq_mem_map
        have hF_flag : IsArrFlag4 planes_t 2 ch_t F := (Finset.mem_filter.mp hF_mem).2
        let τ₃ := F.2.2.2
        have hτ₃_ch : τ₃ ∈ ch_t := hF_flag.2.2.2.1
        have hτ₃_real : τ₃ ∈ arrRealizable planes_t 2 := (hChSpec τ₃ hτ₃_ch).1
        have hτ₃_sub : arrClosedFace planes_t 2 τ₃ ⊆ stdTetSet3 := (hChSpec τ₃ hτ₃_ch).2.2.2
        have hInCl : ∀ u ∈ tetFinset q, K_t.pos u ∈ arrClosedFace planes_t 2 τ₃ := by
          intro u hu
          let σ_u : ArrSign planes_t.length := arrVertOf planes_t 2 ch_t u
          have hmem_img : σ_u ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) := by
            dsimp [σ_u]; rw [← hF_img]; exact Finset.mem_image_of_mem _ hu
          have hσ_le_real : σ_u ∈ arrRealizable planes_t 2 ∧ arrSignLe σ_u τ₃ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_img
            rcases hmem_img with h | h | h | h <;> rw [h]
            · exact ⟨hF_flag.1,
                hA_trans _ _ _ hF_flag.2.2.2.2.2.2.2.2.1
                  (hA_trans _ _ _ hF_flag.2.2.2.2.2.2.2.2.2.1 hF_flag.2.2.2.2.2.2.2.2.2.2)⟩
            · exact ⟨hF_flag.2.1,
                hA_trans _ _ _ hF_flag.2.2.2.2.2.2.2.2.2.1 hF_flag.2.2.2.2.2.2.2.2.2.2⟩
            · exact ⟨hF_flag.2.2.1, hF_flag.2.2.2.2.2.2.2.2.2.2⟩
            · exact ⟨hτ₃_real, hA_refl τ₃⟩
          have hb_rel : arrBary planes_t 2 σ_u ∈ arrRelInt planes_t 2 σ_u :=
            (hA_bary σ_u hσ_le_real.1).2.2.1
          have hb_in_cl : arrBary planes_t 2 σ_u ∈ arrClosedFace planes_t 2 τ₃ := by
            rw [hA_memCl τ₃ hτ₃_real _ hb_rel.1, hb_rel.2]
            exact hσ_le_real.2
          have hpos_eq : K_t.pos u = arrBary planes_t 2 σ_u := (hK_pos u).2
          exact hpos_eq.symm ▸ hb_in_cl
        have hq0 : K_t.pos q.1 ∈ arrClosedFace planes_t 2 τ₃ := hInCl q.1 (by simp [tetFinset])
        have hq1 : K_t.pos q.2.1 ∈ arrClosedFace planes_t 2 τ₃ := hInCl q.2.1 (by simp [tetFinset])
        have hq2 : K_t.pos q.2.2.1 ∈ arrClosedFace planes_t 2 τ₃ := hInCl q.2.2.1 (by simp [tetFinset])
        have hq3 : K_t.pos q.2.2.2 ∈ arrClosedFace planes_t 2 τ₃ := hInCl q.2.2.2 (by simp [tetFinset])
        rw [hTEq]
        refine ⟨hK_det q hq, hτ₃_sub hq0, hτ₃_sub hq1, hτ₃_sub hq2, hτ₃_sub hq3,
          hEmbVert hB q.1, hEmbVert hB q.2.1, hEmbVert hB q.2.2.1, hEmbVert hB q.2.2.2, ?_⟩
        intro _; exact ⟨τ₃, hτ₃_ch, hq0, hq1, hq2, hq3⟩
      · 
        rename_i r₀ hB
        rcases List.mem_map.mp ht'_v with ⟨⟨fl, hfl⟩, _, rfl⟩
        have hF2 := (hGlue1 t ht r₀ hB).2.2.2 fl hfl
        let planes_t := zhRefTetPlanes M_grid ℒ t
        have hw_cand : ∀ τ ∈ ([fl.1, fl.2.1, fl.2.2] : List _),
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ) ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro τ hτ
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl,
            List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩
        dsimp only
        apply hOrientHelper t hcard_t
        · exact hStdCornerMem r₀
        · exact hF2.1.1
        · exact hF2.2.1.1
        · exact hF2.2.2.1.1
        · dsimp only; rw [hVertBdry, hEmbedCorner]
        · dsimp only; exact hVertOmega _ (hw_cand fl.1 (by simp)) _
        · dsimp only; exact hVertOmega _ (hw_cand fl.2.1 (by simp)) _
        · dsimp only; exact hVertOmega _ (hw_cand fl.2.2 (by simp)) _
        · exact hF2.2.2.2
        · intro h0; rw [hB] at h0; simp at h0
      · 
        rename_i r₀ r₁ hB
        rcases List.mem_map.mp ht'_v with ⟨⟨fl, hfl⟩, _, rfl⟩
        have hE1 := (hGlue2 t ht r₀ r₁ hB).2.2.2 fl hfl
        let planes_t := zhRefTetPlanes M_grid ℒ t
        have hw_cand : ∀ τ ∈ ([fl.1, fl.2] : List _),
            zhStdTetEmbed K₁.n t (arrBary planes_t 2 τ) ∈ fc1sbCandPts K₁ M_grid ℒ := by
          intro τ hτ
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
          simp only [hB]
          exact List.mem_flatMap.mpr ⟨fl, Finset.mem_toList.mpr hfl,
            List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩
        dsimp only
        apply hOrientHelper t hcard_t
        · exact hStdCornerMem r₀
        · exact hStdCornerMem r₁
        · exact hE1.1.1
        · exact hE1.2.1.1
        · dsimp only; rw [hVertBdry, hEmbedCorner]
        · dsimp only; rw [hVertBdry, hEmbedCorner]
        · dsimp only; exact hVertOmega _ (hw_cand fl.1 (by simp)) _
        · dsimp only; exact hVertOmega _ (hw_cand fl.2 (by simp)) _
        · exact hE1.2.2
        · intro h0; rw [hB] at h0; simp at h0
      · 
        rename_i hne0 _ _
        rcases List.mem_singleton.mp ht'_v with rfl
        have hvOld : ∀ r : Fin 4,
            fc1sbVertPt K₁ M_grid ℒ (fc1sbMapOldVert K₁ M_grid ℒ (fc1sbTetSlot t r)) =
              zhStdTetEmbed K₁.n t (fc1sbStdCorner r) := by
          intro r
          rw [← hIotaSingleV, hIotaOldVert, hEmbedCorner]
        have hpOld : ∀ r : Fin 4,
            emitPosV t (fc1sbMapOldVert K₁ M_grid ℒ (fc1sbTetSlot t r)) = fc1sbStdCorner r := by
          intro r; dsimp [emitPosV]; rw [hvOld r, hCoordProj_embed t hcard_t]
        have p0 := hpOld 0; have p1 := hpOld 1; have p2 := hpOld 2; have p3 := hpOld 3
        rw [(hSlotEval t).1] at p0; rw [(hSlotEval t).2.1] at p1
        rw [(hSlotEval t).2.2.1] at p2; rw [(hSlotEval t).2.2.2] at p3
        have hTEq : emitTet3V t (zhRefMapTet4 (fc1sbMapOldVert K₁ M_grid ℒ) t) = T_std := by
          dsimp [emitTet3V, zhRefMapTet4]
          rw [p0, p1, p2, p3]
          rfl
        rw [hTEq]
        have v0 := hvOld 0; have v1 := hvOld 1; have v2 := hvOld 2; have v3 := hvOld 3
        rw [(hSlotEval t).1] at v0; rw [(hSlotEval t).2.1] at v1
        rw [(hSlotEval t).2.2.1] at v2; rw [(hSlotEval t).2.2.2] at v3
        exact ⟨hDetStdPos, hStdCornerMem 0, hStdCornerMem 1, hStdCornerMem 2, hStdCornerMem 3,
          v0, v1, v2, v3, fun h0 => absurd h0 hne0⟩
    have hCore : 0 < tetDet (emitTet3 t t') ∧
        (emitTet3 t t').1 ∈ stdTetSet3 ∧ (emitTet3 t t').2.1 ∈ stdTetSet3 ∧
        (emitTet3 t t').2.2.1 ∈ stdTetSet3 ∧ (emitTet3 t t').2.2.2 ∈ stdTetSet3 ∧
        fc1sbVertPt K₁ M_grid ℒ t'.1 = zhStdTetEmbed K₁.n t (emitTet3 t t').1 ∧
        fc1sbVertPt K₁ M_grid ℒ t'.2.1 = zhStdTetEmbed K₁.n t (emitTet3 t t').2.1 ∧
        fc1sbVertPt K₁ M_grid ℒ t'.2.2.1 = zhStdTetEmbed K₁.n t (emitTet3 t t').2.2.1 ∧
        fc1sbVertPt K₁ M_grid ℒ t'.2.2.2 = zhStdTetEmbed K₁.n t (emitTet3 t t').2.2.2 ∧
        (fc1sbBSlots K₁ t = [] →
          ∃ τ₃ ∈ zhRefTetChambers M_grid ℒ t,
            (emitTet3 t t').1 ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃ ∧
            (emitTet3 t t').2.1 ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃ ∧
            (emitTet3 t t').2.2.1 ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃ ∧
            (emitTet3 t t').2.2.2 ∈ arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 τ₃) :=
      hCoreV t' ht'
    rcases hCore with ⟨hDetT, hT0, hT1, hT2, hT3, hv0, hv1, hv2, hv3, hIntCh⟩
    have hAffEq : ∀ u : R3,
        ι_ref (zhStdTetEmbed K'.n t' u) =
          zhStdTetEmbed K₁.n t (tetAffineMap T_std (emitTet3 t t') u) := by
      let M₁ : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ) := ι_ref.toAffineMap.comp (zhStdTetEmbedAff K'.n t')
      let M₂ : R3 →ᵃ[ℝ] (Fin K₁.n → ℝ) :=
        (zhStdTetEmbedAff K₁.n t).comp (tetAffineMap T_std (emitTet3 t t'))
      have hc := hTetAffineCorners (emitTet3 t t')
      have hM : ∀ u : R3, M₁ u = M₂ u := by
        refine hAffExtStd M₁ M₂ ?_ ?_ ?_ ?_
        · dsimp [M₁, M₂]
          rw [hEmbedAffEq, hEmbedAffEq, hEmbedCorner K'.n t' 0, (hSlotEval t').1, hc.1, hIotaSingle]
          exact hv0
        · dsimp [M₁, M₂]
          rw [hEmbedAffEq, hEmbedAffEq, hEmbedCorner K'.n t' 1, (hSlotEval t').2.1, hc.2.1, hIotaSingle]
          exact hv1
        · dsimp [M₁, M₂]
          rw [hEmbedAffEq, hEmbedAffEq, hEmbedCorner K'.n t' 2, (hSlotEval t').2.2.1, hc.2.2.1, hIotaSingle]
          exact hv2
        · dsimp [M₁, M₂]
          rw [hEmbedAffEq, hEmbedAffEq, hEmbedCorner K'.n t' 3, (hSlotEval t').2.2.2, hc.2.2.2, hIotaSingle]
          exact hv3
      intro u
      have hu := hM u
      dsimp [M₁, M₂] at hu
      rwa [hEmbedAffEq, hEmbedAffEq] at hu
    have hMapSimp : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t'),
        ι_ref w ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
      intro w hw
      obtain ⟨hu_std, hwu⟩ := hSimpToEmbed t' hcard_t' hw
      rw [← hwu, hAffEq]
      have hu_cell : tetAffineMap T_std (emitTet3 t t') (fc1sbTetCoordProj t' w) ∈
          polyCellSet (tetCell (emitTet3 t t')) := by
        rw [← hTetAffineImg _ hDetT]; exact ⟨_, hu_std, rfl⟩
      have hu_in_std : tetAffineMap T_std (emitTet3 t t') (fc1sbTetCoordProj t' w) ∈ stdTetSet3 :=
        hTetSubConv (emitTet3 t t') hDetT hStdConv hT0 hT1 hT2 hT3 hu_cell
      exact hEmbedMemSimp t hu_in_std
    exact ⟨hDetT, hT0, hT1, hT2, hT3, hAffEq, hMapSimp, hIntCh⟩

  
  
  
  have hSimpCompact : ∀ (m : ℕ) (s : Finset (Fin m)), IsCompact (zhSimplexCarrier m s) := by
    intro m s
    let Box : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1)
    have hBoxCompact : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosedSimp : IsClosed (zhSimplexCarrier m s) := by
      have hEq : zhSimplexCarrier m s =
          (((⋂ i : Fin m, {w : Fin m → ℝ | (0 : ℝ) ≤ w i}) ∩
            {w : Fin m → ℝ | ∑ i : Fin m, w i = (1 : ℝ)}) ∩
           (⋂ i : Fin m, ⋂ (_ : i ∉ s), {w : Fin m → ℝ | w i = (0 : ℝ)})) := by
        ext w; simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      exact ((isClosed_iInter fun i =>
          isClosed_le (continuous_const : Continuous fun _ : Fin m → ℝ => (0 : ℝ))
            (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          (continuous_const : Continuous fun _ : Fin m → ℝ => (1 : ℝ)))).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i)
            (continuous_const : Continuous fun _ : Fin m → ℝ => (0 : ℝ)))
    have hSubBox : zhSimplexCarrier m s ⊆ Box := by
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin m, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      linarith [hw.2.1]
    exact IsCompact.of_isClosed_subset hBoxCompact hClosedSimp hSubBox

  have hCarrCompact : ∀ (K : ZHCombMan3), IsCompact K.carrier := by
    intro K
    have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K.tets.toFinset.finite_toSet.isCompact_biUnion
      (fun t _ => hSimpCompact K.n (zhTetFinset t))

  have hStarCompact : ∀ (K : ZHCombMan3) (v : Fin K.n), IsCompact (K.closedStar v) := by
    intro K v
    let S := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).toFinset
    have hEq : K.closedStar v = ⋃ t ∈ S, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [S, ZHCombMan3.closedStar, and_assoc]
    rw [hEq]
    exact S.finite_toSet.isCompact_biUnion (fun t _ => hSimpCompact K.n (zhTetFinset t))

  have hCubeNormLe : ∀ {δ : ℝ}, 0 ≤ δ → ∀ {x : R3}, x ∈ closedCube3 δ → ‖x‖ ≤ 2 * δ := by
    intro δ hδ x hx
    have h0 : (x 0) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact hx 0)
    have h1 : (x 1) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact hx 1)
    have h2 : (x 2) ^ 2 ≤ δ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact hx 2)
    have hsq : ‖x‖ ^ 2 ≤ (2 * δ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg x]

  have hOpenCubeOpen : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 =
        ({x : R3 | |x 0| < 1} ∩ {x : R3 | |x 1| < 1}) ∩ {x : R3 | |x 2| < 1} := by
      ext x
      constructor
      · intro h; exact ⟨⟨h 0, h 1⟩, h 2⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩ i; fin_cases i <;> (dsimp; assumption)
    rw [hEq]
    exact ((isOpen_lt (continuous_abs.comp (hCont_coord 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (hCont_coord 1)) continuous_const)).inter
      (isOpen_lt (continuous_abs.comp (hCont_coord 2)) continuous_const)

  have hClosedCubeClosed : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 =
        ({x : R3 | |x 0| ≤ 1} ∩ {x : R3 | |x 1| ≤ 1}) ∩ {x : R3 | |x 2| ≤ 1} := by
      ext x
      constructor
      · intro h; exact ⟨⟨h 0, h 1⟩, h 2⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩ i; fin_cases i <;> (dsimp; assumption)
    rw [hEq]
    exact ((isClosed_le (continuous_abs.comp (hCont_coord 0)) continuous_const).inter
      (isClosed_le (continuous_abs.comp (hCont_coord 1)) continuous_const)).inter
      (isClosed_le (continuous_abs.comp (hCont_coord 2)) continuous_const)

  have hStdCompact : IsCompact stdTetSet3 := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) ?_ ?_
    · rw [← hCellStd]; exact hPolyClosed (tetCell T_std)
    · intro u hu
      rw [Metric.mem_closedBall, dist_zero_right]
      have hc : u ∈ closedCube3 1 := by
        intro i; fin_cases i <;>
          (dsimp; rw [abs_le]; exact ⟨by linarith [hu.1, hu.2.1, hu.2.2.1], by linarith [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]⟩)
      exact hCubeNormLe (by norm_num) hc |>.trans (by norm_num)

  
  have hCont_ref : Continuous ⇑ι_ref := ι_ref.continuous_of_finiteDimensional
  have : CompactSpace ↥K'.carrier := isCompact_iff_compactSpace.mp (hCarrCompact K')
  let e_carr : ↥K'.carrier ≃ ↥K₁.carrier :=
    Equiv.ofBijective
      (fun x => ⟨ι_ref x.1, by rw [← hImg_ref]; exact ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hInj_ref x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨y, hy⟩ => by
         rw [← hImg_ref] at hy
         rcases hy with ⟨x, hx, rfl⟩
         exact ⟨⟨x, hx⟩, rfl⟩⟩
  have hCont_ecarr : Continuous ⇑e_carr :=
    (hCont_ref.comp continuous_subtype_val).subtype_mk _
  have hCont_ecarr_symm : Continuous ⇑e_carr.symm :=
    hCont_ecarr.continuous_symm_of_equiv_compact_to_t2
  let g_inv : (Fin K₁.n → ℝ) → (Fin K'.n → ℝ) := fun y =>
    if hy : y ∈ K₁.carrier then (e_carr.symm ⟨y, hy⟩).1 else 0
  have hContOn_ginv : ContinuousOn g_inv K₁.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : K₁.carrier.domRestrict g_inv = fun q : ↥K₁.carrier => (e_carr.symm q).1 := by
      funext ⟨q, hq⟩
      change (if hq' : q ∈ K₁.carrier then (e_carr.symm ⟨q, hq'⟩).1 else 0) =
        (e_carr.symm ⟨q, hq⟩).1
      exact dif_pos hq
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_ecarr_symm
  have hGinvMem : ∀ {y : Fin K₁.n → ℝ}, y ∈ K₁.carrier → g_inv y ∈ K'.carrier := by
    intro y hy; dsimp [g_inv]; rw [dif_pos hy]; exact (e_carr.symm ⟨y, hy⟩).2
  have hIotaGinv : ∀ {y : Fin K₁.n → ℝ}, y ∈ K₁.carrier → ι_ref (g_inv y) = y := by
    intro y hy
    dsimp [g_inv]; rw [dif_pos hy]
    exact congrArg Subtype.val (e_carr.apply_symm_apply ⟨y, hy⟩)
  have hGinvIota : ∀ {w : Fin K'.n → ℝ}, w ∈ K'.carrier → g_inv (ι_ref w) = w := by
    intro w hw
    have hy : ι_ref w ∈ K₁.carrier := by rw [← hImg_ref]; exact ⟨w, hw, rfl⟩
    exact hInj_ref (hGinvMem hy) hw (hIotaGinv hy)

  
  
  
  intro v'
  constructor
  · 
    
    
    intro hInt
    obtain ⟨t'_v, ht'_v, hv'_in_tv⟩ := hHasTet_K' v'
    have hv'_carr : (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) ∈ K'.carrier :=
      ⟨t'_v, ht'_v, hSingleMemSimp hv'_in_tv⟩
    let p_v' : Fin K₁.n → ℝ := ι_ref (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ)
    have hp_carr : p_v' ∈ K₁.carrier := by
      rw [← hImg_ref]; exact ⟨_, hv'_carr, rfl⟩
    have hp_nbdry : p_v' ∉ K₁.bdryCarrier := by
      intro hp_bdry
      rw [← hBdry_ref] at hp_bdry
      rcases hp_bdry with ⟨w_b, hw_b, hw_eq⟩
      have hw_eq' : w_b = (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) :=
        hInj_ref (hBdrySubCarr K' hw_b) hv'_carr hw_eq
      rcases hw_b with ⟨f', hf'_bdry, hwf'⟩
      rw [hw_eq'] at hwf'
      have hv'_in_f' : v' ∈ f' := by
        by_contra hnin
        have h0 := hwf'.2.2 v' hnin
        simp at h0
      exact hInt f' hf'_bdry hv'_in_f'

    
    let S_non := (K'.tets.filter (fun t' => decide (v' ∉ zhTetFinset t'))).toFinset
    let Z_v' : Set (Fin K'.n → ℝ) := ⋃ t' ∈ S_non, zhSimplexCarrier K'.n (zhTetFinset t')
    have hZ_compact : IsCompact Z_v' :=
      S_non.finite_toSet.isCompact_biUnion (fun t' _ => hSimpCompact K'.n (zhTetFinset t'))
    have hZ_sub : Z_v' ⊆ K'.carrier := by
      intro w hw
      simp only [Z_v', S_non, Set.mem_iUnion, List.mem_toFinset, List.mem_filter] at hw
      rcases hw with ⟨t', ⟨ht', _⟩, hwt'⟩
      exact ⟨t', ht', hwt'⟩
    have hv'_not_Z : (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) ∉ Z_v' := by
      intro hmem
      simp only [Z_v', S_non, Set.mem_iUnion, List.mem_toFinset, List.mem_filter] at hmem
      rcases hmem with ⟨t', ⟨_, hdec⟩, hwt'⟩
      have hnin : v' ∉ zhTetFinset t' := of_decide_eq_true hdec
      have h0 := hwt'.2.2 v' hnin
      simp at h0
    have hp_not_imgZ : p_v' ∉ ι_ref '' Z_v' := by
      rintro ⟨z, hz, hzeq⟩
      exact hv'_not_Z (hInj_ref (hZ_sub hz) hv'_carr hzeq ▸ hz)
    have hNotZToStar : ∀ {w : Fin K'.n → ℝ}, w ∈ K'.carrier → w ∉ Z_v' → w ∈ K'.closedStar v' := by
      rintro w ⟨t', ht', hwt'⟩ hnotZ
      by_cases hv_in : v' ∈ zhTetFinset t'
      · exact ⟨t', ht', hv_in, hwt'⟩
      · exfalso; apply hnotZ
        simp only [Z_v', S_non, Set.mem_iUnion, List.mem_toFinset, List.mem_filter]
        exact ⟨t', ⟨ht', decide_eq_true hv_in⟩, hwt'⟩

    
    have hFlatEx : ∃ (L_v : (Fin K'.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
        0 < δ ∧ L_v (Pi.single v' 1) = 0 ∧ Set.InjOn L_v (K'.closedStar v') ∧
        closedCube3 δ ⊆ L_v '' K'.closedStar v' := by
      by_cases hCol : ∃ t_col ∈ K₁.tets,
          t_col ∉ fc1sbIntTets K₁ ∧ p_v' ∈ zhSimplexCarrier K₁.n (zhTetFinset t_col)
      · 
        
        
        rcases hCol with ⟨t_col, ht_col, hNotInt, hp_in_col⟩
        have hNotDisj : ¬ Disjoint (zhTetFinset t_col) (fc1sbBdryVerts K₁) := by
          intro hdisj
          apply hNotInt
          dsimp [fc1sbIntTets]
          exact List.mem_filter.mpr ⟨ht_col, decide_eq_true hdisj⟩
        obtain ⟨b_col, hb_in_col, hb_bdry⟩ := Finset.not_disjoint_iff.mp hNotDisj
        have hb_ex : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ b_col ∈ f :=
          (Finset.mem_filter.mp hb_bdry).2
        have hIsoSub := hIso₁ t_col ht_col ⟨b_col, hb_in_col, hb_ex⟩
        have hp_in_hom : ι₁ p_v' ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (11 / 32) :=
          hIsoSub ⟨p_v', hp_in_col, rfl⟩
        rcases hp_in_hom with ⟨u_star, hu_hom, hu_eq⟩
        rcases hu_hom with ⟨v_std, hv_std, hu_star_def⟩
        have hcard_t0 : (zhTetFinset t₀).card = 4 := hCard4_W11 t₀ ht0
        have hu0_ge : 21 / 128 ≤ u_star 0 := by
          rw [hu_star_def]; dsimp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [hv_std.1]
        have hu1_ge : 21 / 128 ≤ u_star 1 := by
          rw [hu_star_def]; dsimp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [hv_std.2.1]
        have hu2_ge : 21 / 128 ≤ u_star 2 := by
          rw [hu_star_def]; dsimp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [hv_std.2.2.1]
        have husum_le : u_star 0 + u_star 1 + u_star 2 ≤ 107 / 128 := by
          rw [hu_star_def]; dsimp [wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [hv_std.2.2.2]
        have hu_open : u_star ∈ wtOpenTet3 :=
          ⟨by linarith, by linarith, by linarith, by linarith⟩
        have hu_not_14 : u_star ∉ wtClosedHomTet (1 / 4) := by
          intro hu_14
          by_cases hu_op14 : u_star ∈ wtOpenHomTet (1 / 4)
          · have hmem_carr : ι₁ p_v' ∈ ι₁ '' K₁.carrier := ⟨p_v', hp_carr, rfl⟩
            rw [hShell₁.2.2.2.1] at hmem_carr
            exact hmem_carr.2 ⟨u_star, hu_op14, hu_eq⟩
          · have hu_bd14 : u_star ∈ wtBdryHomTet (1 / 4) := ⟨hu_14, hu_op14⟩
            have hmem_bd : ι₁ p_v' ∈ ι₁ '' K₁.bdryCarrier := by
              rw [hShell₁.2.2.2.2.1]; exact ⟨u_star, hu_bd14, hu_eq⟩
            rcases hmem_bd with ⟨q_b, hq_b, hq_eq⟩
            have hqp := hShell₁.2.2.1 (hBdrySubCarr K₁ hq_b) hp_carr hq_eq
            exact hp_nbdry (hqp ▸ hq_b)

        
        have hStarInT0 : ∀ w ∈ K'.closedStar v',
            ι₁ (ι_ref w) ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
          rintro w ⟨t', ht', hv'_in_t', hwt'⟩
          let w_mid : Fin K'.n → ℝ :=
            (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ)
          have hw_mid_carr : w_mid ∈ K'.carrier :=
            ⟨t', ht', hSimpConv (zhTetFinset t') hwt' (hSingleMemSimp hv'_in_t')
              (by norm_num) (by norm_num) (by norm_num)⟩
          have hw_carr : w ∈ K'.carrier := ⟨t', ht', hwt'⟩
          have hιw_W : ι₁ (ι_ref w) ∈ W₁₁.carrier := by
            have : ι₁ (ι_ref w) ∈ ι₁ '' K₁.carrier := by
              refine ⟨ι_ref w, ?_, rfl⟩; rw [← hImg_ref]; exact ⟨w, hw_carr, rfl⟩
            rw [hShell₁.2.2.2.1] at this; exact this.1
          have hιmid_W : ι₁ (ι_ref w_mid) ∈ W₁₁.carrier := by
            have : ι₁ (ι_ref w_mid) ∈ ι₁ '' K₁.carrier := by
              refine ⟨ι_ref w_mid, ?_, rfl⟩; rw [← hImg_ref]; exact ⟨w_mid, hw_mid_carr, rfl⟩
            rw [hShell₁.2.2.2.1] at this; exact this.1
          rcases hιw_W with ⟨t_w, _, hιw_simp⟩
          rcases hιmid_W with ⟨t_m, ht_m, hιmid_simp⟩
          have hmid_eval : ι₁ (ι_ref w_mid) =
              (1 / 2 : ℝ) • ι₁ (ι_ref w) + (1 / 2 : ℝ) • zhStdTetEmbed W₁₁.n t₀ u_star := by
            dsimp [w_mid]; rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, ← hu_eq]
          have hSubT0 : zhTetFinset t₀ ⊆ zhTetFinset t_m := by
            intro x hx
            have hx_pos : 0 < zhStdTetEmbed W₁₁.n t₀ u_star x := by
              simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl
              · rw [← (hSlotEval t₀).1, hEmbedSlot t₀ hcard_t0 u_star 0, (hStdBaryEval u_star).1]
                linarith
              · rw [← (hSlotEval t₀).2.1, hEmbedSlot t₀ hcard_t0 u_star 1, (hStdBaryEval u_star).2.1]
                linarith
              · rw [← (hSlotEval t₀).2.2.1, hEmbedSlot t₀ hcard_t0 u_star 2, (hStdBaryEval u_star).2.2.1]
                linarith
              · rw [← (hSlotEval t₀).2.2.2, hEmbedSlot t₀ hcard_t0 u_star 3, (hStdBaryEval u_star).2.2.2]
                linarith
            have hmid_pos : 0 < ι₁ (ι_ref w_mid) x := by
              rw [hmid_eval]; dsimp
              linarith [hιw_simp.1 x]
            by_contra hx_not
            linarith [hιmid_simp.2.2 x hx_not]
          have hEqFin : zhTetFinset t₀ = zhTetFinset t_m :=
            Finset.eq_of_subset_of_card_le hSubT0 (by rw [hcard_t0, hCard4_W11 t_m ht_m])
          refine ⟨hιw_simp.1, hιw_simp.2.1, ?_⟩
          intro j hj
          have hj_m : j ∉ zhTetFinset t_m := by rwa [← hEqFin]
          have hmid0 : ι₁ (ι_ref w_mid) j = 0 := hιmid_simp.2.2 j hj_m
          have hp0 : zhStdTetEmbed W₁₁.n t₀ u_star j = 0 :=
            (hEmbedMemSimp t₀ ⟨le_of_lt hu_open.1, le_of_lt hu_open.2.1,
              le_of_lt hu_open.2.2.1, le_of_lt hu_open.2.2.2⟩).2.2 j hj
          rw [hmid_eval] at hmid0
          dsimp at hmid0
          linarith [hιw_simp.1 j]

        let sumCoords : (Fin K'.n → ℝ) →ₗ[ℝ] ℝ := {
          toFun := fun w => ∑ i : Fin K'.n, w i
          map_add' := fun x y => by simp [Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [Finset.mul_sum]
        }
        let L_v : (Fin K'.n → ℝ) →ₗ[ℝ] R3 :=
          ((fc1sbTetCoordProj t₀).comp (ι₁.comp ι_ref)) - LinearMap.smulRight sumCoords u_star
        have hLv_v : L_v (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) = 0 := by
          have hsum1 : ∑ i : Fin K'.n, (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) i = 1 := by simp
          change fc1sbTetCoordProj t₀ (ι₁ p_v') -
              (∑ i : Fin K'.n, (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) i) • u_star = 0
          rw [← hu_eq, hCoordProj_embed t₀ hcard_t0, hsum1, one_smul, sub_self]
        have hLv_star : ∀ w ∈ K'.closedStar v', L_v w = fc1sbTetCoordProj t₀ (ι₁ (ι_ref w)) - u_star := by
          rintro w ⟨t', _, _, hwt'⟩
          change fc1sbTetCoordProj t₀ (ι₁ (ι_ref w)) - (∑ i : Fin K'.n, w i) • u_star = _
          rw [hwt'.2.1, one_smul]
        have hInj_Lv : Set.InjOn L_v (K'.closedStar v') := by
          intro w₁ hw₁ w₂ hw₂ heq
          rw [hLv_star w₁ hw₁, hLv_star w₂ hw₂, sub_left_inj] at heq
          have hemb₁ := (hSimpToEmbed t₀ hcard_t0 (hStarInT0 w₁ hw₁)).2
          have hemb₂ := (hSimpToEmbed t₀ hcard_t0 (hStarInT0 w₂ hw₂)).2
          have hιeq : ι₁ (ι_ref w₁) = ι₁ (ι_ref w₂) := by
            rw [← hemb₁, ← hemb₂, heq]
          have hw₁_c : w₁ ∈ K'.carrier := by rcases hw₁ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
          have hw₂_c : w₂ ∈ K'.carrier := by rcases hw₂ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
          have h1c : ι_ref w₁ ∈ K₁.carrier := by rw [← hImg_ref]; exact ⟨w₁, hw₁_c, rfl⟩
          have h2c : ι_ref w₂ ∈ K₁.carrier := by rw [← hImg_ref]; exact ⟨w₂, hw₂_c, rfl⟩
          exact hInj_ref hw₁_c hw₂_c (hShell₁.2.2.1 h1c h2c hιeq)

        
        have hClosedHom14 : IsClosed (wtClosedHomTet (1 / 4)) := by
          have hEq : wtClosedHomTet (1 / 4) =
              (fun v : R3 => (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v) '' stdTetSet3 := by
            ext u; simp [wtClosedHomTet, eq_comm]
          rw [hEq]
          have hContHom : Continuous (fun v : R3 => (1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v) :=
            continuous_const.add ((continuous_id' : Continuous fun v : R3 => v).const_smul (1 / 4 : ℝ))
          exact (hStdCompact.image hContHom).isClosed
        let B_Z : Set R3 := (zhStdTetEmbed W₁₁.n t₀) ⁻¹' ((ι₁ ∘ ι_ref) '' Z_v')
        have hClosedBZ : IsClosed B_Z := by
          have hImgComp : IsCompact ((ι₁ ∘ ι_ref) '' Z_v') :=
            hZ_compact.image (ι₁.continuous_of_finiteDimensional.comp hCont_ref)
          have hContEmb : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
            have hEqFn : zhStdTetEmbed W₁₁.n t₀ = ⇑(zhStdTetEmbedAff W₁₁.n t₀) := by
              funext u; exact (hEmbedAffEq W₁₁.n t₀ u).symm
            rw [hEqFn]; exact (zhStdTetEmbedAff W₁₁.n t₀).continuous_of_finiteDimensional
          exact hImgComp.isClosed.preimage hContEmb
        have hu_not_BZ : u_star ∉ B_Z := by
          rintro ⟨z, hz, hzeq⟩
          dsimp at hzeq
          rw [hu_eq] at hzeq
          have hzc : ι_ref z ∈ K₁.carrier := by rw [← hImg_ref]; exact ⟨z, hZ_sub hz, rfl⟩
          have hpeq : ι_ref z = p_v' := hShell₁.2.2.1 hzc hp_carr hzeq
          exact hp_not_imgZ ⟨z, hz, hpeq⟩
        let O_safe : Set R3 := (wtOpenTet3 \ wtClosedHomTet (1 / 4)) \ B_Z
        have hOpenSafe : IsOpen O_safe :=
          (hOpenTetOpen.sdiff hClosedHom14).sdiff hClosedBZ
        have hu_in_safe : u_star ∈ O_safe := ⟨⟨hu_open, hu_not_14⟩, hu_not_BZ⟩
        obtain ⟨ε, hε_pos, hBallSafe⟩ := Metric.isOpen_iff.mp hOpenSafe u_star hu_in_safe
        let δ := ε / 4
        have hδ_pos : 0 < δ := by dsimp [δ]; linarith
        refine ⟨L_v, δ, hδ_pos, hLv_v, hInj_Lv, ?_⟩
        intro x hx
        have hx_norm : ‖x‖ < ε := by
          have := hCubeNormLe (le_of_lt hδ_pos) hx
          dsimp [δ] at this; linarith
        have hy_safe : u_star + x ∈ O_safe := by
          apply hBallSafe
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact hx_norm
        rcases hy_safe with ⟨⟨hy_open, hy_not_14⟩, hy_not_BZ⟩
        have hy_std : u_star + x ∈ stdTetSet3 :=
          ⟨le_of_lt hy_open.1, le_of_lt hy_open.2.1, le_of_lt hy_open.2.2.1, le_of_lt hy_open.2.2.2⟩
        let q_y := zhStdTetEmbed W₁₁.n t₀ (u_star + x)
        have hqy_W : q_y ∈ W₁₁.carrier := ⟨t₀, ht0, hEmbedMemSimp t₀ hy_std⟩
        have hqy_not_op14 : q_y ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4) := by
          rintro ⟨u', hu'_op, hu'_eq⟩
          have hu'_eq' : u' = u_star + x := by
            have := congrArg (fc1sbTetCoordProj t₀) hu'_eq
            rwa [hCoordProj_embed t₀ hcard_t0, hCoordProj_embed t₀ hcard_t0] at this
          rcases hu'_op with ⟨v', hv'_op, rfl⟩
          exact hy_not_14 ⟨v', ⟨le_of_lt hv'_op.1, le_of_lt hv'_op.2.1,
            le_of_lt hv'_op.2.2.1, le_of_lt hv'_op.2.2.2⟩, hu'_eq'.symm⟩
        have hqy_in_K1 : q_y ∈ ι₁ '' K₁.carrier := by
          rw [hShell₁.2.2.2.1]; exact ⟨hqy_W, hqy_not_op14⟩
        rcases hqy_in_K1 with ⟨z_y, hzy_c, hzy_eq⟩
        let w_y := g_inv z_y
        have hwy_c : w_y ∈ K'.carrier := hGinvMem hzy_c
        have hι_wy : ι₁ (ι_ref w_y) = q_y := by rw [hIotaGinv hzy_c, hzy_eq]
        have hwy_not_Z : w_y ∉ Z_v' := by
          intro hwZ
          exact hy_not_BZ ⟨w_y, hwZ, hι_wy⟩
        have hwy_star : w_y ∈ K'.closedStar v' := hNotZToStar hwy_c hwy_not_Z
        refine ⟨w_y, hwy_star, ?_⟩
        rw [hLv_star w_y hwy_star, hι_wy]
        dsimp [q_y]
        rw [hCoordProj_embed t₀ hcard_t0, add_sub_cancel_left]

      · 
        
        
        have hv0_ex : ∃ v₀ : Fin K₁.n, 0 < p_v' v₀ := by
          rcases hp_carr with ⟨t₁, _, hp_simp⟩
          by_contra hall
          push Not at hall
          have hle0 : ∑ i : Fin K₁.n, p_v' i ≤ 0 :=
            Finset.sum_nonpos (fun i _ => hall i)
          linarith [hp_simp.2.1]
        obtain ⟨v₀, hv₀_pos⟩ := hv0_ex
        rcases hp_carr with ⟨t_p, ht_p, hp_simp_tp⟩
        have hv₀_in_tp : v₀ ∈ zhTetFinset t_p := by
          by_contra hnin
          linarith [hp_simp_tp.2.2 v₀ hnin]
        have htp_int : t_p ∈ fc1sbIntTets K₁ := by
          by_contra hnot
          exact hCol ⟨t_p, ht_p, hnot, hp_simp_tp⟩
        have hv₀_nbdry : v₀ ∉ fc1sbBdryVerts K₁ := by
          have hdisj : Disjoint (zhTetFinset t_p) (fc1sbBdryVerts K₁) :=
            of_decide_eq_true (List.mem_filter.mp htp_int).2
          exact Finset.disjoint_left.mp hdisj hv₀_in_tp
        have hp_in_star0 : p_v' ∈ K₁.closedStar v₀ := ⟨t_p, ht_p, hv₀_in_tp, hp_simp_tp⟩

        rcases hPhiStar v₀ hv₀_nbdry with
          ⟨hCont_phi0, hInj_phi0, hMaps_phi0, ⟨ψ₀, hMaps_psi0, _hLeft0, hRight0⟩,
           _hPhi0_v, hPhi0_link, hPhi0_cells⟩
        let y₀ : R3 := φ_star v₀ p_v'
        have hy₀_open : y₀ ∈ openCube3 1 := by
          by_contra hnot
          have hy₀_bd : y₀ ∈ closedCube3 1 \ openCube3 1 := ⟨hMaps_phi0 hp_in_star0, hnot⟩
          rw [← hPhi0_link] at hy₀_bd
          rcases hy₀_bd with ⟨w₀, ⟨hw₀_star, hw₀_zero⟩, hw₀_eq⟩
          have hpeq := hInj_phi0 hw₀_star hp_in_star0 hw₀_eq
          linarith [show p_v' v₀ = 0 from hpeq ▸ hw₀_zero]

        let L_v : (Fin K'.n → ℝ) →ₗ[ℝ] R3 := {
          toFun := fun w => ∑ u : Fin K'.n, w u • (φ_star v₀ (ι_ref (Pi.single u 1)) - y₀)
          map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
        }
        have hLv_single : ∀ u : Fin K'.n,
            L_v (Pi.single u (1 : ℝ) : Fin K'.n → ℝ) = φ_star v₀ (ι_ref (Pi.single u 1)) - y₀ := by
          intro u
          change ∑ j : Fin K'.n, (Pi.single u (1 : ℝ) : Fin K'.n → ℝ) j • _ = _
          rw [Finset.sum_eq_single u]
          · simp
          · intro j _ hju; rw [Pi.single_eq_of_ne hju, zero_smul]
          · intro h; exact absurd (Finset.mem_univ u) h
        have hLv_v : L_v (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) = 0 := by
          rw [hLv_single v']; exact sub_self y₀

        
        have hLv_on_star : ∀ w ∈ K'.closedStar v',
            ι_ref w ∈ K₁.closedStar v₀ ∧ L_v w = φ_star v₀ (ι_ref w) - y₀ := by
          rintro w ⟨t', ht', hv'_in_t', hwt'⟩
          dsimp [K', fc1sbBuildCombMan] at ht'
          rcases List.mem_flatMap.mp ht' with ⟨⟨t, ht⟩, _, ht'_emit⟩
          obtain ⟨hDetT, _, _, _, _, hAff_t', hSimp_t', hIntCh_t'⟩ := hEmitSpec t ht t' ht'_emit
          have hp_in_t : p_v' ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
            hSimp_t' _ (hSingleMemSimp hv'_in_t')
          have hv₀_in_t : v₀ ∈ zhTetFinset t := by
            by_contra hnin; linarith [hp_in_t.2.2 v₀ hnin]
          have ht_int : t ∈ fc1sbIntTets K₁ := by
            by_contra hnot; exact hCol ⟨t, ht, hnot, hp_in_t⟩
          have hB0 : fc1sbBSlots K₁ t = [] := by
            have hdisj : Disjoint (zhTetFinset t) (fc1sbBdryVerts K₁) :=
              of_decide_eq_true (List.mem_filter.mp ht_int).2
            rw [List.eq_nil_iff_forall_not_mem]
            intro r hr
            have hslot_bdry : fc1sbTetSlot t r ∈ fc1sbBdryVerts K₁ :=
              of_decide_eq_true (List.mem_filter.mp hr).2
            have hslot_in_t : fc1sbTetSlot t r ∈ zhTetFinset t := by
              fin_cases r <;> simp [fc1sbTetSlot, zhTetFinset]
            exact Finset.disjoint_left.mp hdisj hslot_in_t hslot_bdry
          obtain ⟨τ₃, hτ₃_ch, hT0_cl, hT1_cl, hT2_cl, hT3_cl⟩ := hIntCh_t' hB0
          let planes_t := zhRefTetPlanes M_grid ℒ t
          obtain ⟨_, hChSpec, _, _⟩ := hGlueInt t ht hB0
          obtain ⟨hτ₃_real, hτ₃_rk3, hb₃_open, _⟩ := hChSpec τ₃ hτ₃_ch
          rcases hArr planes_t 2 (2 * M_grid) (hGridPlanes t ht (hCard4_K1 t ht)) with
            ⟨_, _, _, _, _, _, _, _, _, hA_bary, _, hA_rk3, _, _, _, _, _, _, _, _, _⟩
          let b₃ := arrBary planes_t 2 τ₃
          have hb₃_std : b₃ ∈ stdTetSet3 :=
            ⟨le_of_lt hb₃_open.1, le_of_lt hb₃_open.2.1, le_of_lt hb₃_open.2.2.1, le_of_lt hb₃_open.2.2.2⟩
          have hb₃_rel : b₃ ∈ arrRelInt planes_t 2 τ₃ := (hA_bary τ₃ hτ₃_real).2.2.1
          have hτ₃_no1 : ∀ i : Fin planes_t.length, τ₃ i ≠ 1 := (hA_rk3 τ₃ hτ₃_real hτ₃_rk3).1
          obtain ⟨hPart_vt, hAff_vt⟩ := hPhi0_cells t ht_int hv₀_in_t
          have hb₃_part : b₃ ∈ {x : R3 | ∃ H ∈ cells_vt v₀ t, x ∈ polyCellSet H} := by
            rwa [← hPart_vt.2.2]
          rcases hb₃_part with ⟨H_star, hH_star, hb₃_H⟩
          have hChSubH : arrClosedFace planes_t 2 τ₃ ⊆ polyCellSet H_star := by
            intro x hx p hp
            by_cases hp0 : p.1 = 0
            · have hb_le := hb₃_H p hp
              rw [hp0, inner_zero_left] at hb_le ⊢
              exact hb_le
            · have hp_in_pl : p ∈ planes_t := hCellPlanesIn t ht_int v₀ hv₀_in_t H_star hH_star p hp hp0
              obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp_in_pl
              let idx : Fin planes_t.length := ⟨i, hi⟩
              have hb_le : inner ℝ p.1 b₃ ≤ p.2 := hb₃_H p hp
              have hsign_idx : arrPtSign planes_t b₃ idx = τ₃ idx := congrFun hb₃_rel.2 idx
              have hne1 : τ₃ idx ≠ 1 := hτ₃_no1 idx
              have hlt : inner ℝ p.1 b₃ < p.2 := by
                apply lt_of_le_of_ne hb_le
                intro heq
                apply hne1
                rw [← hsign_idx]
                dsimp [arrPtSign, idx]
                rw [hp_eq, heq, if_neg (lt_irrefl _), if_pos rfl]
              have hτ0 : τ₃ idx = 0 := by
                rw [← hsign_idx]; dsimp [arrPtSign, idx]; rw [hp_eq, if_pos hlt]
              have hx_le := (hx.2 idx).1 (by rw [hτ0]; decide)
              simpa [idx, hp_eq] using hx_le
          obtain ⟨A_H, hEq_AH⟩ := hAff_vt H_star hH_star
          have hcard_t' : (zhTetFinset t').card = 4 :=
            hCard4_K' t' (by dsimp [K', fc1sbBuildCombMan]; exact List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, ht'_emit⟩)
          obtain ⟨hu_std, hwu⟩ := hSimpToEmbed t' hcard_t' hwt'
          refine ⟨⟨t, ht, hv₀_in_t, hSimp_t' w hwt'⟩, ?_⟩
          let T := emitTet3 t t'
          let M₁ : R3 →ᵃ[ℝ] R3 := L_v.toAffineMap.comp (zhStdTetEmbedAff K'.n t')
          let M₂ : R3 →ᵃ[ℝ] R3 :=
            (A_H.comp (tetAffineMap T_std T)) + AffineMap.const ℝ R3 (-y₀)
          have hc := hTetAffineCorners T
          have hM_eq : ∀ u : R3, M₁ u = M₂ u := by
            refine hAffExtStd M₁ M₂ ?_ ?_ ?_ ?_
            · dsimp [M₁, M₂]
              rw [hEmbedAffEq, hEmbedCorner K'.n t' 0, hLv_single]
              have hcin : tetAffineMap T_std T (fc1sbStdCorner 0) ∈ polyCellSet H_star := by
                rw [hc.1]; exact hChSubH hT0_cl
              rw [← hEq_AH hcin]; dsimp
              rw [← hAff_t' (fc1sbStdCorner 0), hEmbedCorner K'.n t' 0]; abel
            · dsimp [M₁, M₂]
              rw [hEmbedAffEq, hEmbedCorner K'.n t' 1, hLv_single]
              have hcin : tetAffineMap T_std T (fc1sbStdCorner 1) ∈ polyCellSet H_star := by
                rw [hc.2.1]; exact hChSubH hT1_cl
              rw [← hEq_AH hcin]; dsimp
              rw [← hAff_t' (fc1sbStdCorner 1), hEmbedCorner K'.n t' 1]; abel
            · dsimp [M₁, M₂]
              rw [hEmbedAffEq, hEmbedCorner K'.n t' 2, hLv_single]
              have hcin : tetAffineMap T_std T (fc1sbStdCorner 2) ∈ polyCellSet H_star := by
                rw [hc.2.2.1]; exact hChSubH hT2_cl
              rw [← hEq_AH hcin]; dsimp
              rw [← hAff_t' (fc1sbStdCorner 2), hEmbedCorner K'.n t' 2]; abel
            · dsimp [M₁, M₂]
              rw [hEmbedAffEq, hEmbedCorner K'.n t' 3, hLv_single]
              have hcin : tetAffineMap T_std T (fc1sbStdCorner 3) ∈ polyCellSet H_star := by
                rw [hc.2.2.2]; exact hChSubH hT3_cl
              rw [← hEq_AH hcin]; dsimp
              rw [← hAff_t' (fc1sbStdCorner 3), hEmbedCorner K'.n t' 3]; abel
          let u_w := fc1sbTetCoordProj t' w
          have hu_in_H : tetAffineMap T_std T u_w ∈ polyCellSet H_star := by
            have hmem_cell : tetAffineMap T_std T u_w ∈ polyCellSet (tetCell T) := by
              rw [← hTetAffineImg T hDetT]; exact ⟨u_w, hu_std, rfl⟩
            exact hTetSubConv T hDetT (hPolyConvex H_star)
              (hChSubH hT0_cl) (hChSubH hT1_cl) (hChSubH hT2_cl) (hChSubH hT3_cl) hmem_cell
          have h1 := hM_eq u_w
          dsimp [M₁, M₂] at h1
          rw [hEmbedAffEq, hwu] at h1
          rw [h1, ← hEq_AH hu_in_H]
          dsimp
          rw [← hAff_t' u_w, hwu]
          abel

        have hInj_Lv : Set.InjOn L_v (K'.closedStar v') := by
          intro w₁ hw₁ w₂ hw₂ heq
          obtain ⟨h1_s0, h1_eq⟩ := hLv_on_star w₁ hw₁
          obtain ⟨h2_s0, h2_eq⟩ := hLv_on_star w₂ hw₂
          rw [h1_eq, h2_eq, sub_left_inj] at heq
          have hw₁_c : w₁ ∈ K'.carrier := by rcases hw₁ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
          have hw₂_c : w₂ ∈ K'.carrier := by rcases hw₂ with ⟨t', ht', _, hw⟩; exact ⟨t', ht', hw⟩
          exact hInj_ref hw₁_c hw₂_c (hInj_phi0 h1_s0 h2_s0 heq)

        
        let S_bad : Set (Fin K₁.n → ℝ) := K₁.closedStar v₀ ∩ (ι_ref '' Z_v')
        have hSbad_compact : IsCompact S_bad :=
          (hZ_compact.image hCont_ref).inter_left (hStarCompact K₁ v₀).isClosed
        let Y_bad : Set R3 := φ_star v₀ '' S_bad
        have hYbad_closed : IsClosed Y_bad :=
          (hSbad_compact.image_of_continuousOn
            (hCont_phi0.mono Set.inter_subset_left)).isClosed
        have hy₀_not_Ybad : y₀ ∉ Y_bad := by
          rintro ⟨q, ⟨hq_s0, hq_Z⟩, hq_eq⟩
          have hqp := hInj_phi0 hq_s0 hp_in_star0 hq_eq
          exact hp_not_imgZ (hqp ▸ hq_Z)
        have hOpenGood : IsOpen (openCube3 1 \ Y_bad) := hOpenCubeOpen.sdiff hYbad_closed
        obtain ⟨ε, hε_pos, hBallGood⟩ := Metric.isOpen_iff.mp hOpenGood y₀ ⟨hy₀_open, hy₀_not_Ybad⟩
        let δ := ε / 4
        have hδ_pos : 0 < δ := by dsimp [δ]; linarith
        refine ⟨L_v, δ, hδ_pos, hLv_v, hInj_Lv, ?_⟩
        intro x hx
        have hx_norm : ‖x‖ < ε := by
          have := hCubeNormLe (le_of_lt hδ_pos) hx
          dsimp [δ] at this; linarith
        have hy_good : y₀ + x ∈ openCube3 1 \ Y_bad := by
          apply hBallGood
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact hx_norm
        have hy_closed : y₀ + x ∈ closedCube3 1 := fun i => le_of_lt (hy_good.1 i)
        let z_x := ψ₀ (y₀ + x)
        have hzx_s0 : z_x ∈ K₁.closedStar v₀ := hMaps_psi0 hy_closed
        have hphi_zx : φ_star v₀ z_x = y₀ + x := hRight0 (y₀ + x) hy_closed
        have hzx_not_Z : z_x ∉ ι_ref '' Z_v' := by
          intro hzZ
          exact hy_good.2 ⟨z_x, ⟨hzx_s0, hzZ⟩, hphi_zx⟩
        have hzx_c : z_x ∈ K₁.carrier := by rcases hzx_s0 with ⟨t, ht, _, hz⟩; exact ⟨t, ht, hz⟩
        let w_x := g_inv z_x
        have hwx_c : w_x ∈ K'.carrier := hGinvMem hzx_c
        have hι_wx : ι_ref w_x = z_x := hIotaGinv hzx_c
        have hwx_not_Z : w_x ∉ Z_v' := by
          intro hwZ; exact hzx_not_Z ⟨w_x, hwZ, hι_wx⟩
        have hwx_star : w_x ∈ K'.closedStar v' := hNotZToStar hwx_c hwx_not_Z
        refine ⟨w_x, hwx_star, ?_⟩
        rw [(hLv_on_star w_x hwx_star).2, hι_wx, hphi_zx, add_sub_cancel_left]

    obtain ⟨L_v, δ, hδ_pos, hLv_v, hInj_Lv, hCubeSub⟩ := hFlatEx
    exact hStarChart K' v' L_v δ hNodup_K' hCard4_K' (hHasTet_K' v')
      hδ_pos hLv_v hInj_Lv (hDetNonzero K' v' L_v hCard4_K' hInj_Lv) hCubeSub

  · 
    
    
    intro hBdry
    obtain ⟨b, hb_mem, hIota_vb⟩ := (hBdryVertIff v').mp hBdry
    have hIota_vb' : ι_ref (Pi.single v' (1 : ℝ) : Fin K'.n → ℝ) = Pi.single b 1 := hIota_vb
    have hv'_eq_emb : v' = fc1sbEmbBdry K₁ M_grid ℒ b hb_mem := by
      apply hVertPtInj
      rw [← hIotaSingle, hIota_vb', hVertBdry]
    have hCoord_vb : ∀ w : Fin K'.n → ℝ, (ι_ref w) b = w v' := by
      intro w; rw [hv'_eq_emb]; exact hBdryCoord b hb_mem w
    have hb_bdry_ex : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ b ∈ f :=
      (Finset.mem_filter.mp hb_mem).2
    obtain ⟨φ_b, ψ_b, hCont_phib, hPA_psib, hPA_phib_tet, hMaps_phib, hMaps_psib,
        hLeft_b, hRight_b, hPhib_b, hPhib_bdry, hPhib_link⟩ :=
      (hMan_K1.2.2.2.2.2.2 b).2 hb_bdry_ex

    let H_plus : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
    have hHplusConv : Convex ℝ H_plus := by
      intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
      refine ⟨?_, ?_⟩
      · intro i
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        calc |c₁ * x i + c₂ * y i|
            ≤ |c₁ * x i| + |c₂ * y i| := abs_add_le _ _
          _ = c₁ * |x i| + c₂ * |y i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
          _ ≤ c₁ * 1 + c₂ * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) hc₁)
                (mul_le_mul_of_nonneg_left (hy.1 i) hc₂)
          _ = 1 := by linarith
      · change 0 ≤ (c₁ • x + c₂ • y) 2
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        exact add_nonneg (mul_nonneg hc₁ hx.2) (mul_nonneg hc₂ hy.2)

    
    have hStarImgEq : ι_ref '' K'.closedStar v' = K₁.closedStar b := by
      ext z
      constructor
      · rintro ⟨w, ⟨t', ht', hv'_in_t', hwt'⟩, rfl⟩
        dsimp [K', fc1sbBuildCombMan] at ht'
        rcases List.mem_flatMap.mp ht' with ⟨⟨t, ht⟩, _, ht'_emit⟩
        obtain ⟨_, _, _, _, _, _, hSimp_t', _⟩ := hEmitSpec t ht t' ht'_emit
        have hb_simp : (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
          rw [← hIota_vb]; exact hSimp_t' _ (hSingleMemSimp hv'_in_t')
        have hb_in_t : b ∈ zhTetFinset t := by
          by_contra hnin
          have h0 := hb_simp.2.2 b hnin
          simp at h0
        exact ⟨t, ht, hb_in_t, hSimp_t' w hwt'⟩
      · rintro ⟨t, ht, hb_in_t, hzt⟩
        have hClosedImg : IsClosed (ι_ref '' K'.closedStar v') :=
          ((hStarCompact K' v').image hCont_ref).isClosed
        rw [← hClosedImg.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        let d_vec : Fin K₁.n → ℝ := (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) - z
        let θ : ℝ := min (1 / 2 : ℝ) (ε / (2 * (‖d_vec‖ + 1)))
        have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by linarith [norm_nonneg d_vec]))
        have hθ_le1 : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
        let z' : Fin K₁.n → ℝ := (1 - θ) • z + θ • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ)
        have hz'_simp : z' ∈ zhSimplexCarrier K₁.n (zhTetFinset t) :=
          hSimpConv (zhTetFinset t) hzt (hSingleMemSimp hb_in_t)
            (by linarith) (le_of_lt hθ_pos) (by ring)
        have hz'_c : z' ∈ K₁.carrier := ⟨t, ht, hz'_simp⟩
        let w' := g_inv z'
        have hw'_c : w' ∈ K'.carrier := hGinvMem hz'_c
        have hι_w' : ι_ref w' = z' := hIotaGinv hz'_c
        have hw'_v_pos : 0 < w' v' := by
          rw [← hCoord_vb w', hι_w']
          change 0 < (1 - θ) * z b + θ * (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) b
          rw [Pi.single_eq_same]
          have hzb : 0 ≤ z b := hzt.1 b
          have h1θ : 0 ≤ 1 - θ := by linarith
          nlinarith
        have hw'_star : w' ∈ K'.closedStar v' := by
          rcases hw'_c with ⟨t', ht', hwt'⟩
          refine ⟨t', ht', ?_, hwt'⟩
          by_contra hnin
          linarith [hwt'.2.2 v' hnin]
        refine ⟨z', ⟨w', hw'_star, hι_w'⟩, ?_⟩
        have hdiff : z - z' = -(θ • d_vec) := by
          ext i; dsimp [z', d_vec]; ring
        rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
        have hθ_bound : θ ≤ ε / (2 * (‖d_vec‖ + 1)) := min_le_right _ _
        have hprod : θ * ‖d_vec‖ ≤ (ε / (2 * (‖d_vec‖ + 1))) * ‖d_vec‖ :=
          mul_le_mul_of_nonneg_right hθ_bound (norm_nonneg d_vec)
        have hlt_half : (ε / (2 * (‖d_vec‖ + 1))) * ‖d_vec‖ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg d_vec])]
          nlinarith [norm_nonneg d_vec]
        linarith

    let φ_v : (Fin K'.n → ℝ) → R3 := φ_b ∘ ι_ref
    let ψ_v : R3 → (Fin K'.n → ℝ) := g_inv ∘ ψ_b

    have hStarSubCarr_K' : K'.closedStar v' ⊆ K'.carrier := by
      rintro w ⟨t', ht', _, hwt'⟩; exact ⟨t', ht', hwt'⟩
    have hStarSubCarr_K1 : K₁.closedStar b ⊆ K₁.carrier := by
      rintro z ⟨t, ht, _, hzt⟩; exact ⟨t, ht, hzt⟩
    have hMaps_iota_star : Set.MapsTo ι_ref (K'.closedStar v') (K₁.closedStar b) := by
      intro w hw; rw [← hStarImgEq]; exact ⟨w, hw, rfl⟩
    have hMaps_ginv_star : Set.MapsTo g_inv (K₁.closedStar b) (K'.closedStar v') := by
      intro z hz
      rw [← hStarImgEq] at hz
      rcases hz with ⟨w, hw, rfl⟩
      rw [hGinvIota (hStarSubCarr_K' hw)]
      exact hw

    
    have hCont_phiv : ContinuousOn φ_v (K'.closedStar v') :=
      hCont_phib.comp hCont_ref.continuousOn hMaps_iota_star

    
    have hPA_phiv_tet : ∀ t' ∈ K'.tets, v' ∈ zhTetFinset t' →
        IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K'.n t') := by
      intro t' ht' hv'_in_t'
      dsimp [K', fc1sbBuildCombMan] at ht'
      rcases List.mem_flatMap.mp ht' with ⟨⟨t, ht⟩, _, ht'_emit⟩
      obtain ⟨hDetT, hT0, hT1, hT2, hT3, hAff_t', hSimp_t', _⟩ := hEmitSpec t ht t' ht'_emit
      have hb_simp : (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) ∈ zhSimplexCarrier K₁.n (zhTetFinset t) := by
        rw [← hIota_vb]; exact hSimp_t' _ (hSingleMemSimp hv'_in_t')
      have hb_in_t : b ∈ zhTetFinset t := by
        by_contra hnin; have h0 := hb_simp.2.2 b hnin; simp at h0
      have hPA_t := hPA_phib_tet t ht hb_in_t
      let T := emitTet3 t t'
      have hFnEq : (φ_v ∘ zhStdTetEmbed K'.n t') =
          (φ_b ∘ zhStdTetEmbed K₁.n t) ∘ tetAffineMap T_std T := by
        funext u; dsimp [φ_v]; rw [hAff_t' u]
      rw [hFnEq]
      exact hPullbackTetPA stdTetSet3 (φ_b ∘ zhStdTetEmbed K₁.n t) T
        hDetT hStdConv hT0 hT1 hT2 hT3 hPA_t

    
    have hMaps_phiv : Set.MapsTo φ_v (K'.closedStar v') H_plus :=
      hMaps_phib.comp hMaps_iota_star
    have hMaps_psiv : Set.MapsTo ψ_v H_plus (K'.closedStar v') :=
      hMaps_ginv_star.comp hMaps_psib
    have hLeft_v : ∀ w ∈ K'.closedStar v', ψ_v (φ_v w) = w := by
      intro w hw
      dsimp [φ_v, ψ_v]
      rw [hLeft_b _ (hMaps_iota_star hw), hGinvIota (hStarSubCarr_K' hw)]
    have hRight_v : ∀ x ∈ H_plus, φ_v (ψ_v x) = x := by
      intro x hx
      dsimp [φ_v, ψ_v]
      rw [hIotaGinv (hStarSubCarr_K1 (hMaps_psib hx)), hRight_b x hx]
    have hPhiv_v : φ_v (Pi.single v' 1) = 0 := by
      dsimp [φ_v]; rw [hIota_vb', hPhib_b]
    have hBdryStarEq : ι_ref '' (K'.closedStar v' ∩ K'.bdryCarrier) =
        K₁.closedStar b ∩ K₁.bdryCarrier := by
      ext z
      constructor
      · rintro ⟨w, ⟨hw_s, hw_bd⟩, rfl⟩
        refine ⟨hMaps_iota_star hw_s, ?_⟩
        rw [← hBdry_ref]; exact ⟨w, hw_bd, rfl⟩
      · rintro ⟨hz_s, hz_bd⟩
        rw [← hBdry_ref] at hz_bd
        rcases hz_bd with ⟨w, hw_bd, rfl⟩
        rw [← hStarImgEq] at hz_s
        rcases hz_s with ⟨w', hw'_s, hw'_eq⟩
        have hww' : w = w' :=
          hInj_ref (hBdrySubCarr K' hw_bd) (hStarSubCarr_K' hw'_s) hw'_eq.symm
        exact ⟨w, ⟨hww' ▸ hw'_s, hw_bd⟩, rfl⟩
    have hPhiv_bdry : φ_v '' (K'.closedStar v' ∩ K'.bdryCarrier) =
        {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := by
      dsimp [φ_v]
      rw [Set.image_comp, hBdryStarEq, hPhib_bdry]
    have hLinkStarEq : ι_ref '' {w ∈ K'.closedStar v' | w v' = 0} =
        {z ∈ K₁.closedStar b | z b = 0} := by
      ext z
      constructor
      · rintro ⟨w, ⟨hw_s, hw0⟩, rfl⟩
        exact ⟨hMaps_iota_star hw_s, by rw [hCoord_vb w, hw0]⟩
      · rintro ⟨hz_s, hzb0⟩
        rw [← hStarImgEq] at hz_s
        rcases hz_s with ⟨w, hw_s, rfl⟩
        exact ⟨w, ⟨hw_s, by rwa [← hCoord_vb w]⟩, rfl⟩
    have hPhiv_link : φ_v '' {w ∈ K'.closedStar v' | w v' = 0} =
        {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2} := by
      dsimp [φ_v]
      rw [Set.image_comp, hLinkStarEq, hPhib_link]

    
    have hCont_psiv : ContinuousOn ψ_v H_plus :=
      hContOn_ginv.comp hPA_psib.1 (fun x hx => hStarSubCarr_K1 (hMaps_psib hx))

    obtain ⟨cells_Hb, hPart_Hb, hAff_Hb⟩ := hPA_psib.2

    
    have hSliceCell : ∀ (C : PolyCell3), C ∈ cells_Hb →
        ∃ sub_C : List PolyCell3,
          IsPolyCellPartition (polyCellSet C) sub_C ∧
          ∀ Q ∈ sub_C, ∃ A_Q : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn ψ_v A_Q (polyCellSet Q) := by
      intro C hC
      have hSub_CHb : polyCellSet C ⊆ H_plus := by
        intro x hx
        change x ∈ {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
        rw [hPart_Hb.2.2]
        exact ⟨C, hC, hx⟩
      obtain ⟨B_C, hEq_BC⟩ := hAff_Hb C hC
      obtain ⟨y_star, hy_star_int⟩ := hPart_Hb.1 C hC
      obtain ⟨r_ball, hr_pos, hBall_C⟩ := Metric.isOpen_iff.mp isOpen_interior y_star hy_star_int
      have hy_star_C : y_star ∈ polyCellSet C := interior_subset hy_star_int
      have hBC_ystar : B_C y_star ∈ K₁.closedStar b := by
        rw [← hEq_BC hy_star_C]; exact hMaps_psib (hSub_CHb hy_star_C)
      rcases hBC_ystar with ⟨t_C, ht_C, hb_in_tC, hBC_ystar_simp⟩
      have hcard_tC : (zhTetFinset t_C).card = 4 := hCard4_K1 t_C ht_C

      
      have hBC_in_tC : ∀ x ∈ polyCellSet C,
          B_C x ∈ zhSimplexCarrier K₁.n (zhTetFinset t_C) := by
        intro x hx
        have hBC_x_s : B_C x ∈ K₁.closedStar b := by
          rw [← hEq_BC hx]; exact hMaps_psib (hSub_CHb hx)
        rcases hBC_x_s with ⟨t_x, _, _, hBC_x_simp⟩
        refine ⟨hBC_x_simp.1, hBC_x_simp.2.1, ?_⟩
        intro j hj
        have hy0 : B_C y_star j = 0 := hBC_ystar_simp.2.2 j hj
        have hxj_ge : 0 ≤ B_C x j := hBC_x_simp.1 j
        by_contra hxj_ne
        have hxj_pos : 0 < B_C x j := lt_of_le_of_ne hxj_ge (Ne.symm hxj_ne)
        let s_step : ℝ := r_ball / (2 * (‖x - y_star‖ + 1))
        have hs_pos : 0 < s_step := div_pos hr_pos (by linarith [norm_nonneg (x - y_star)])
        let y' : R3 := y_star - s_step • (x - y_star)
        have hy'_C : y' ∈ polyCellSet C := by
          apply interior_subset
          apply hBall_C
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : y' - y_star = -(s_step • (x - y_star)) := by dsimp [y']; abel
          rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          have hle : s_step * ‖x - y_star‖ ≤ r_ball / 2 := by
            dsimp [s_step]
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith [norm_nonneg (x - y_star)]) (by norm_num)]
            linarith [norm_nonneg (x - y_star)]
          linarith
        have hBC_y'_ge : 0 ≤ B_C y' j := by
          have hBC_y'_s : B_C y' ∈ K₁.closedStar b := by
            rw [← hEq_BC hy'_C]; exact hMaps_psib (hSub_CHb hy'_C)
          rcases hBC_y'_s with ⟨_, _, _, hs_y'⟩
          exact hs_y'.1 j
        have hAff_y' : B_C y' = (1 + s_step) • B_C y_star - s_step • B_C x := by
          have hd : ∀ z : R3, B_C z = B_C.linear z + B_C 0 :=
            fun z => eq_add_of_sub_eq (congrFun B_C.decomp' z).symm
          rw [hd y', hd y_star, hd x]
          dsimp [y']
          simp only [map_sub, map_smul, smul_add]
          ext k; dsimp; ring
        have hy'_val : B_C y' j = -s_step * B_C x j := by
          rw [hAff_y']; dsimp; rw [hy0]; ring
        have hneg : B_C y' j < 0 := by
          rw [hy'_val]; nlinarith
        linarith

      
      let M_C : R3 →ᵃ[ℝ] R3 := (fc1sbTetCoordProj t_C).toAffineMap.comp B_C
      have hMC_embed : ∀ x ∈ polyCellSet C,
          M_C x ∈ stdTetSet3 ∧ zhStdTetEmbed K₁.n t_C (M_C x) = ψ_b x := by
        intro x hx
        obtain ⟨hm_std, hm_eq⟩ := hSimpToEmbed t_C hcard_tC (hBC_in_tC x hx)
        exact ⟨hm_std, hm_eq.trans (hEq_BC hx).symm⟩
      have hInj_MC_lin : Function.Injective M_C.linear := by
        intro d₁ d₂ hd_eq
        by_contra hne
        let d := d₁ - d₂
        have hd_nz : d ≠ 0 := sub_ne_zero.mpr hne
        have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr hd_nz
        have hlin0 : M_C.linear d = 0 := by simp [d, map_sub, hd_eq]
        let s := r_ball / (2 * ‖d‖)
        have hs_pos : 0 < s := div_pos hr_pos (by linarith)
        have hy_s_C : y_star + s • d ∈ polyCellSet C := by
          apply interior_subset; apply hBall_C
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hs_pos)]
          have : s * ‖d‖ = r_ball / 2 := by dsimp [s]; field_simp [ne_of_gt hd_norm]
          linarith
        have hMC_eq : M_C (y_star + s • d) = M_C y_star := by
          have hd1 := eq_add_of_sub_eq (congrFun M_C.decomp' (y_star + s • d)).symm
          have hd2 := eq_add_of_sub_eq (congrFun M_C.decomp' y_star).symm
          rw [hd1, hd2, map_add, map_smul, hlin0, smul_zero, add_zero]
        have hpsib_eq : ψ_b (y_star + s • d) = ψ_b y_star := by
          rw [← (hMC_embed _ hy_s_C).2, ← (hMC_embed _ hy_star_C).2, hMC_eq]
        have hpt_eq : y_star + s • d = y_star :=
          calc y_star + s • d
              = φ_b (ψ_b (y_star + s • d)) := (hRight_b _ (hSub_CHb hy_s_C)).symm
            _ = φ_b (ψ_b y_star) := by rw [hpsib_eq]
            _ = y_star := hRight_b _ (hSub_CHb hy_star_C)
        have hsd0 : s • d = 0 := by
          have := congrArg (fun x => x - y_star) hpt_eq
          simpa using this
        exact absurd (smul_eq_zero.mp hsd0) (by push Not; exact ⟨ne_of_gt hs_pos, hd_nz⟩)
      let e_MC : R3 ≃ₗ[ℝ] R3 := LinearEquiv.ofInjectiveEndo M_C.linear hInj_MC_lin

      
      let emit_C := fc1sbEmitTet K₁ M_grid ℒ t_C ht_C
      let U_C : Set R3 := ⋃ t' ∈ emit_C.toFinset, polyCellSet (tetCell (emitTet3 t_C t'))
      have hUC_closed : IsClosed U_C :=
        emit_C.toFinset.finite_toSet.isClosed_biUnion (fun _ _ => hPolyClosed _)
      have hOpenInUC : wtOpenTet3 ⊆ U_C := by
        intro u hu_open
        have hu_std : u ∈ stdTetSet3 :=
          ⟨le_of_lt hu_open.1, le_of_lt hu_open.2.1, le_of_lt hu_open.2.2.1, le_of_lt hu_open.2.2.2⟩
        let z := zhStdTetEmbed K₁.n t_C u
        have hz_c : z ∈ K₁.carrier := ⟨t_C, ht_C, hEmbedMemSimp t_C hu_std⟩
        let w := g_inv z
        have hw_c : w ∈ K'.carrier := hGinvMem hz_c
        have hι_w : ι_ref w = z := hIotaGinv hz_c
        rcases hw_c with ⟨t', ht', hwt'⟩
        have hcard_t' : (zhTetFinset t').card = 4 := hCard4_K' t' ht'
        dsimp [K', fc1sbBuildCombMan] at ht'
        rcases List.mem_flatMap.mp ht' with ⟨⟨t₁, ht₁⟩, _, ht'_emit1⟩
        obtain ⟨_, _, _, _, _, _, hSimp_t1, _⟩ := hEmitSpec t₁ ht₁ t' ht'_emit1
        have hz_in_t1 : z ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
          rw [← hι_w]; exact hSimp_t1 w hwt'
        have hSubFin : zhTetFinset t_C ⊆ zhTetFinset t₁ := by
          intro x hx
          have hx_pos : 0 < z x := by
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · dsimp [z]
              rw [← (hSlotEval t_C).1, hEmbedSlot t_C hcard_tC u 0, (hStdBaryEval u).1]
              linarith [hu_open.2.2.2]
            · dsimp [z]
              rw [← (hSlotEval t_C).2.1, hEmbedSlot t_C hcard_tC u 1, (hStdBaryEval u).2.1]
              exact hu_open.1
            · dsimp [z]
              rw [← (hSlotEval t_C).2.2.1, hEmbedSlot t_C hcard_tC u 2, (hStdBaryEval u).2.2.1]
              exact hu_open.2.1
            · dsimp [z]
              rw [← (hSlotEval t_C).2.2.2, hEmbedSlot t_C hcard_tC u 3, (hStdBaryEval u).2.2.2]
              exact hu_open.2.2.1
          by_contra hx_not
          linarith [hz_in_t1.2.2 x hx_not]
        have hEqFin : zhTetFinset t_C = zhTetFinset t₁ :=
          Finset.eq_of_subset_of_card_le hSubFin (by rw [hcard_tC, hCard4_K1 t₁ ht₁])
        have ht_eq : t₁ = t_C :=
          hNodupMapInj zhTetFinset K₁.tets hNodup_K1 ht₁ ht_C hEqFin.symm
        have ht'_emitC : t' ∈ emit_C := by
          have hlist_eq : fc1sbEmitTet K₁ M_grid ℒ t₁ ht₁ = emit_C := by
            dsimp [emit_C]; cases ht_eq; rfl
          exact hlist_eq ▸ ht'_emit1
        have ht'_in_emitC : t' ∈ emit_C.toFinset := List.mem_toFinset.mpr ht'_emitC
        obtain ⟨hDetTC', _, _, _, _, hAff_tC', _, _⟩ := hEmitSpec t_C ht_C t' ht'_emitC
        obtain ⟨hu'_std, hwu'⟩ := hSimpToEmbed t' hcard_t' hwt'
        have hu_eq : u = tetAffineMap T_std (emitTet3 t_C t') (fc1sbTetCoordProj t' w) := by
          have hz_eq : zhStdTetEmbed K₁.n t_C u =
              zhStdTetEmbed K₁.n t_C (tetAffineMap T_std (emitTet3 t_C t') (fc1sbTetCoordProj t' w)) :=
            calc zhStdTetEmbed K₁.n t_C u
                = ι_ref w := hι_w.symm
              _ = ι_ref (zhStdTetEmbed K'.n t' (fc1sbTetCoordProj t' w)) :=
                  congrArg ι_ref hwu'.symm
              _ = zhStdTetEmbed K₁.n t_C (tetAffineMap T_std (emitTet3 t_C t') (fc1sbTetCoordProj t' w)) :=
                  hAff_tC' (fc1sbTetCoordProj t' w)
          have := congrArg (fc1sbTetCoordProj t_C) hz_eq
          rwa [hCoordProj_embed t_C hcard_tC, hCoordProj_embed t_C hcard_tC] at this
        refine Set.mem_iUnion₂.mpr ⟨t', ht'_in_emitC, ?_⟩
        rw [← hTetAffineImg _ hDetTC']
        exact ⟨_, hu'_std, hu_eq.symm⟩

      have hStdSubUC : stdTetSet3 ⊆ U_C := by
        intro u hu_std
        rw [← hUC_closed.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        let d_u := wtBary3 - u
        let θ := min (1 / 2 : ℝ) (ε / (2 * (‖d_u‖ + 1)))
        have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by linarith [norm_nonneg d_u]))
        have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
        let u' := (1 - θ) • u + θ • wtBary3
        have hu'_open : u' ∈ wtOpenTet3 := by
          dsimp [wtOpenTet3, u', wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          refine ⟨by nlinarith [hu_std.1], by nlinarith [hu_std.2.1],
            by nlinarith [hu_std.2.2.1], by nlinarith [hu_std.2.2.2]⟩
        refine ⟨u', hOpenInUC hu'_open, ?_⟩
        have hdiff : u - u' = -(θ • d_u) := by
          ext i; dsimp [u', d_u, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
        have hθ_b : θ ≤ ε / (2 * (‖d_u‖ + 1)) := min_le_right _ _
        have hprod : θ * ‖d_u‖ ≤ (ε / (2 * (‖d_u‖ + 1))) * ‖d_u‖ :=
          mul_le_mul_of_nonneg_right hθ_b (norm_nonneg d_u)
        have hlt_e : (ε / (2 * (‖d_u‖ + 1))) * ‖d_u‖ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [norm_nonneg d_u])]
          nlinarith [norm_nonneg d_u]
        linarith

      
      let planes_C : List (R3 × ℝ) :=
        (emit_C.flatMap (fun t' => tetCell (emitTet3 t_C t'))).map (pullbackPlane3 M_C)
      have hPullIff_le : ∀ (p : R3 × ℝ) (x : R3),
          inner ℝ (pullbackPlane3 M_C p).1 x ≤ (pullbackPlane3 M_C p).2 ↔
            inner ℝ p.1 (M_C x) ≤ p.2 := by
        intro p x
        dsimp [pullbackPlane3]
        rw [LinearMap.adjoint_inner_left, eq_add_of_sub_eq (congrFun M_C.decomp' x).symm,
          inner_add_right]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      have hPullIff_ge : ∀ (p : R3 × ℝ) (x : R3),
          (pullbackPlane3 M_C p).2 ≤ inner ℝ (pullbackPlane3 M_C p).1 x ↔
            p.2 ≤ inner ℝ p.1 (M_C x) := by
        intro p x
        dsimp [pullbackPlane3]
        rw [LinearMap.adjoint_inner_left, eq_add_of_sub_eq (congrFun M_C.decomp' x).symm,
          inner_add_right]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      have hPullNz : ∀ (p : R3 × ℝ), p.1 ≠ 0 → (pullbackPlane3 M_C p).1 ≠ 0 := by
        intro p hp_nz hpull0
        apply hp_nz
        have h0 : inner ℝ (LinearMap.adjoint M_C.linear p.1) (e_MC.symm p.1) = 0 := by
          dsimp [pullbackPlane3] at hpull0; rw [hpull0, inner_zero_left]
        rw [LinearMap.adjoint_inner_left] at h0
        have hev : M_C.linear (e_MC.symm p.1) = p.1 := e_MC.apply_symm_apply p.1
        rw [hev] at h0
        exact inner_self_eq_zero.mp h0

      have hPart_singleC : IsPolyCellPartition (polyCellSet C) [C] :=
        ⟨fun H hH => by rw [List.mem_singleton.mp hH]; exact hPart_Hb.1 C hC,
         fun i j hij => by fin_cases i; fin_cases j; exact absurd rfl hij,
         by ext x; simp⟩
      obtain ⟨sub_C, hPart_subC, hSub_subC, hSign_subC⟩ :=
        hRefiner (polyCellSet C) [C] planes_C hPart_singleC
      refine ⟨sub_C, hPart_subC, ?_⟩
      intro Q hQ
      have hQ_sub_C : polyCellSet Q ⊆ polyCellSet C := by
        obtain ⟨H, hH, hsub⟩ := hSub_subC Q hQ
        rw [List.mem_singleton.mp hH] at hsub; exact hsub
      obtain ⟨x₀, hx₀_int⟩ := hPart_subC.1 Q hQ
      obtain ⟨ρ₀, hρ₀, hBall_Q⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
      obtain ⟨x_star, ρ_star, hρ_star, hSub_ball, hAvoid_Q⟩ := hAvoidBall planes_C x₀ ρ₀ hρ₀
      have hx_star_Q : x_star ∈ polyCellSet Q :=
        interior_subset (hBall_Q (hSub_ball (Metric.mem_ball_self hρ_star)))
      have hMC_xstar_UC : M_C x_star ∈ U_C :=
        hStdSubUC (hMC_embed x_star (hQ_sub_C hx_star_Q)).1
      rcases Set.mem_iUnion₂.mp hMC_xstar_UC with ⟨t_Q, ht_Q_fin, hxstar_in_tQ⟩
      have ht_Q_emit : t_Q ∈ emit_C := List.mem_toFinset.mp ht_Q_fin
      let T_Q := emitTet3 t_C t_Q
      obtain ⟨hDetTQ, _, _, _, _, hAff_tQ, _, _⟩ := hEmitSpec t_C ht_C t_Q ht_Q_emit

      
      have hQ_maps_TQ : ∀ x ∈ polyCellSet Q, M_C x ∈ polyCellSet (tetCell T_Q) := by
        intro x hx p hp
        by_cases hp0 : p.1 = 0
        · have hxs_le : inner ℝ p.1 (M_C x_star) ≤ p.2 := hxstar_in_tQ p hp
          rw [hp0, inner_zero_left] at hxs_le ⊢
          exact hxs_le
        · have hp_in_plC : pullbackPlane3 M_C p ∈ planes_C :=
            List.mem_map_of_mem (List.mem_flatMap.mpr ⟨t_Q, ht_Q_emit, hp⟩)
          have hne_xs : inner ℝ (pullbackPlane3 M_C p).1 x_star ≠ (pullbackPlane3 M_C p).2 :=
            hAvoid_Q _ hp_in_plC (hPullNz p hp0) x_star (Metric.mem_ball_self hρ_star)
          have hle_xs : inner ℝ (pullbackPlane3 M_C p).1 x_star ≤ (pullbackPlane3 M_C p).2 :=
            (hPullIff_le p x_star).mpr (hxstar_in_tQ p hp)
          have hlt_xs : inner ℝ (pullbackPlane3 M_C p).1 x_star < (pullbackPlane3 M_C p).2 :=
            lt_of_le_of_ne hle_xs hne_xs
          rcases hSign_subC Q hQ _ hp_in_plC with hAllLe | hAllGe
          · exact (hPullIff_le p x).mp (hAllLe x hx)
          · linarith [hAllGe x_star hx_star_Q]

      
      let A_Q : R3 →ᵃ[ℝ] (Fin K'.n → ℝ) :=
        (zhStdTetEmbedAff K'.n t_Q).comp ((tetAffineMap T_Q T_std).comp M_C)
      refine ⟨A_Q, ?_⟩
      intro x hx
      have hMC_x_TQ : M_C x ∈ polyCellSet (tetCell T_Q) := hQ_maps_TQ x hx
      let u_x := tetAffineMap T_Q T_std (M_C x)
      have hux_std : u_x ∈ stdTetSet3 := by
        rw [← hCellStd, hTetCellIff T_std hDetStdPos u_x]
        dsimp only [u_x]
        rw [hTetAffineEq T_Q T_std (M_C x)]
        have hy_iff := (hTetCellIff T_Q hDetTQ (M_C x)).mp hMC_x_TQ
        rw [hTetBaryEval T_std hDetStdPos _ hy_iff.2]
        exact hy_iff
      have hAQ_eval : A_Q x = zhStdTetEmbed K'.n t_Q u_x := by
        dsimp [A_Q, u_x]; exact hEmbedAffEq K'.n t_Q u_x
      have ht_Q_in_K' : t_Q ∈ K'.tets := by
        dsimp [K', fc1sbBuildCombMan]
        exact List.mem_flatMap.mpr ⟨⟨t_C, ht_C⟩, List.mem_attach _ _, ht_Q_emit⟩
      have hAQ_c : A_Q x ∈ K'.carrier := by
        rw [hAQ_eval]; exact ⟨t_Q, ht_Q_in_K', hEmbedMemSimp t_Q hux_std⟩
      have hIota_AQ : ι_ref (A_Q x) = ψ_b x := by
        rw [hAQ_eval, hAff_tQ u_x]
        dsimp [u_x]
        rw [hTetAffineInv T_Q T_std hDetTQ hDetStdPos (M_C x)]
        exact (hMC_embed x (hQ_sub_C hx)).2
      have hpsib_c : ψ_b x ∈ K₁.carrier :=
        hStarSubCarr_K1 (hMaps_psib (hSub_CHb (hQ_sub_C hx)))
      change g_inv (ψ_b x) = A_Q x
      rw [← hIota_AQ]
      exact hGinvIota hAQ_c

    
    let subFn : (C : PolyCell3) → C ∈ cells_Hb → List PolyCell3 :=
      fun C hC => Classical.choose (hSliceCell C hC)
    have hSubFnSpec : ∀ (C : PolyCell3) (hC : C ∈ cells_Hb),
        IsPolyCellPartition (polyCellSet C) (subFn C hC) ∧
        ∀ Q ∈ subFn C hC, ∃ A_Q : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn ψ_v A_Q (polyCellSet Q) :=
      fun C hC => Classical.choose_spec (hSliceCell C hC)
    obtain ⟨hPart_glued, _⟩ :=
      hBindPart cells_Hb hPart_Hb.1 hPart_Hb.2.1 subFn (fun C hC => (hSubFnSpec C hC).1)
    let cells_all := cells_Hb.attach.flatMap (fun ⟨C, hC⟩ => subFn C hC)
    have hPart_all : IsPolyCellPartition H_plus cells_all := by
      rwa [← hPart_Hb.2.2] at hPart_glued
    have hPA_psiv : IsZHChartPAOn H_plus ψ_v := by
      refine ⟨hCont_psiv, cells_all, hPart_all, ?_⟩
      intro Q hQ
      rcases List.mem_flatMap.mp hQ with ⟨⟨C, hC⟩, _, hQ_sub⟩
      exact (hSubFnSpec C hC).2 Q hQ_sub

    exact ⟨φ_v, ψ_v, hCont_phiv, hPA_psiv, hPA_phiv_tet, hMaps_phiv, hMaps_psiv,
      hLeft_v, hRight_v, hPhiv_v, hPhiv_bdry, hPhiv_link⟩


theorem fc1sa_bdry_preserving_arr_refinement_man3 : CombDisk2SquareParamProp →
    (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (δ_mesh : ℝ)
      (ℒ_extra : List (Fin K₁.n → ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsFC1iManifoldShell W₁₁ t₀ K₁ ι₁ f_minus₁ →
      FC1SBdryStarIsolated W₁₁ t₀ K₁ ι₁ →
      0 < δ_mesh →
      ∃ (M_grid : ℕ)
        (ℒ : List (Fin K₁.n → ℝ))
        (K' : ZHCombMan3)
        (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K' : Finset (Fin K'.n))
        (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
        FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_mesh ℒ_extra
          M_grid ℒ K' ι_K' f_minus_K' ι_ref :=
by
  classical
  intro _hDiskParam hEquiv hArr W₁₁ t₀ K₁ ι₁ f_minus₁ δ_mesh ℒ_extra
    hMan_W11 hBdry_W11 ht0 hShell₁ hIso₁ hδ_mesh
  obtain ⟨hFC1_K1, hPre_K1, hInj_ι1, hImg_K1, hBdry_K1,
      _hf_minus1_bdry, _hf_minus1_sub, hf_minus1_img, ⟨A_m₁, hAm₁⟩⟩ := id hShell₁
  have hMan_K1 : IsZHOrientablePLMan3 K₁ := (hEquiv K₁).mpr hFC1_K1
  obtain ⟨hTetsNe_K1, hNodup_K1, hCard4_K1, hHasTet_K1, _hFaceMult_K1, hCoherent_K1,
      hCharts_K1⟩ := id hMan_K1

  have hMemIntTets : ∀ {t}, t ∈ fc1sbIntTets K₁ →
      t ∈ K₁.tets ∧ Disjoint (zhTetFinset t) (fc1sbBdryVerts K₁) := by
    intro t ht
    rw [fc1sbIntTets, List.mem_filter] at ht
    exact ⟨ht.1, of_decide_eq_true ht.2⟩

  have hIntChartEx : ∀ v : Fin K₁.n, v ∉ fc1sbBdryVerts K₁ →
      ∃ (φ_v : (Fin K₁.n → ℝ) → R3) (ψ_v : R3 → (Fin K₁.n → ℝ)),
        ContinuousOn φ_v (K₁.closedStar v) ∧
        IsZHChartPAOn (closedCube3 1) ψ_v ∧
        (∀ t ∈ K₁.tets, v ∈ zhTetFinset t →
          IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed K₁.n t)) ∧
        Set.MapsTo φ_v (K₁.closedStar v) (closedCube3 1) ∧
        Set.MapsTo ψ_v (closedCube3 1) (K₁.closedStar v) ∧
        (∀ w ∈ K₁.closedStar v, ψ_v (φ_v w) = w) ∧
        (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
        φ_v (Pi.single v 1) = 0 ∧
        φ_v '' {w ∈ K₁.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1 := by
    intro v hv
    refine (hCharts_K1 v).1 ?_
    intro f hf hvf
    apply hv
    rw [fc1sbBdryVerts, Finset.mem_filter]
    exact ⟨Finset.mem_univ v, f, hf, hvf⟩

  let φ_star : Fin K₁.n → (Fin K₁.n → ℝ) → R3 := fun v =>
    if hv : v ∉ fc1sbBdryVerts K₁ then
      Classical.choose (hIntChartEx v hv)
    else
      fun _ => 0

  have hCellsEx : ∀ (v : Fin K₁.n) (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      v ∉ fc1sbBdryVerts K₁ → t ∈ fc1sbIntTets K₁ → v ∈ zhTetFinset t →
      ∃ cells : List PolyCell3,
        IsPolyCellPartition stdTetSet3 cells ∧
        ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3,
          Set.EqOn (φ_star v ∘ zhStdTetEmbed K₁.n t) A (polyCellSet H) := by
    intro v t hv ht_int hvt
    have hφ_eq : φ_star v = Classical.choose (hIntChartEx v hv) := dif_pos hv
    obtain ⟨_ψ_v, _, _, hPA_t, _⟩ := Classical.choose_spec (hIntChartEx v hv)
    have hPA := hPA_t t (hMemIntTets ht_int).1 hvt
    rw [← hφ_eq] at hPA
    exact hPA.2

  let cells_vt : Fin K₁.n → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → List PolyCell3 :=
    fun v t =>
      if h : v ∉ fc1sbBdryVerts K₁ ∧ t ∈ fc1sbIntTets K₁ ∧ v ∈ zhTetFinset t then
        Classical.choose (hCellsEx v t h.1 h.2.1 h.2.2)
      else
        []

  have hPhiStar : ∀ v : Fin K₁.n, v ∉ fc1sbBdryVerts K₁ →
      ContinuousOn (φ_star v) (K₁.closedStar v) ∧
      Set.InjOn (φ_star v) (K₁.closedStar v) ∧
      Set.MapsTo (φ_star v) (K₁.closedStar v) (closedCube3 1) ∧
      (∃ ψ_v : R3 → (Fin K₁.n → ℝ),
        Set.MapsTo ψ_v (closedCube3 1) (K₁.closedStar v) ∧
        (∀ w ∈ K₁.closedStar v, ψ_v (φ_star v w) = w) ∧
        (∀ x ∈ closedCube3 1, φ_star v (ψ_v x) = x)) ∧
      φ_star v (Pi.single v 1) = 0 ∧
      φ_star v '' {w ∈ K₁.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1 ∧
      (∀ t ∈ fc1sbIntTets K₁, v ∈ zhTetFinset t →
        IsPolyCellPartition stdTetSet3 (cells_vt v t) ∧
        ∀ H ∈ cells_vt v t, ∃ A : R3 →ᵃ[ℝ] R3,
          Set.EqOn (φ_star v ∘ zhStdTetEmbed K₁.n t) A (polyCellSet H)) := by
    intro v hv
    have hφ_eq : φ_star v = Classical.choose (hIntChartEx v hv) := dif_pos hv
    obtain ⟨ψ_v, hCont_φ, _hPA_ψ, _hPA_t, hMaps_φ, hMaps_ψ, hLeft_φ, hRight_φ, hZero_φ, hLink_φ⟩ :=
      Classical.choose_spec (hIntChartEx v hv)
    refine ⟨?_, ?_, ?_, ⟨ψ_v, hMaps_ψ, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hφ_eq]; exact hCont_φ
    · intro w₁ hw₁ w₂ hw₂ hEq
      rw [hφ_eq] at hEq
      calc w₁ = ψ_v (Classical.choose (hIntChartEx v hv) w₁) := (hLeft_φ w₁ hw₁).symm
        _ = ψ_v (Classical.choose (hIntChartEx v hv) w₂) := congrArg ψ_v hEq
        _ = w₂ := hLeft_φ w₂ hw₂
    · rw [hφ_eq]; exact hMaps_φ
    · intro w hw; rw [hφ_eq]; exact hLeft_φ w hw
    · intro x hx; rw [hφ_eq]; exact hRight_φ x hx
    · rw [hφ_eq]; exact hZero_φ
    · rw [hφ_eq]; exact hLink_φ
    · intro t ht_int hvt
      have hcond : v ∉ fc1sbBdryVerts K₁ ∧ t ∈ fc1sbIntTets K₁ ∧ v ∈ zhTetFinset t :=
        ⟨hv, ht_int, hvt⟩
      have hc_eq : cells_vt v t = Classical.choose (hCellsEx v t hv ht_int hvt) := dif_pos hcond
      rw [hc_eq]
      exact Classical.choose_spec (hCellsEx v t hv ht_int hvt)

  let M_grid : ℕ := zhRefGridM δ_mesh
  let ℒ : List (Fin K₁.n → ℝ) :=
    zhRefFuncList K₁.n M_grid (fc1sbIntTets K₁) cells_vt ++ ℒ_extra

  have hM_ge1 : 1 ≤ M_grid := Nat.le_add_left 1 (Nat.ceil (6 / δ_mesh))

  have hMeshBound : 6 < δ_mesh * (M_grid : ℝ) := by
    have hCeil : 6 / δ_mesh ≤ (Nat.ceil (6 / δ_mesh) : ℝ) := Nat.le_ceil (6 / δ_mesh)
    have hLtM : (Nat.ceil (6 / δ_mesh) : ℝ) < (M_grid : ℝ) := by
      dsimp [M_grid, zhRefGridM]
      push_cast
      linarith
    have hDivLt : 6 / δ_mesh < (M_grid : ℝ) := lt_of_le_of_lt hCeil hLtM
    calc (6 : ℝ)
        = δ_mesh * (6 / δ_mesh) := (mul_div_cancel₀ 6 (ne_of_gt hδ_mesh)).symm
      _ < δ_mesh * (M_grid : ℝ) := mul_lt_mul_of_pos_left hDivLt hδ_mesh

  have hCoordSub : ∀ α ∈ zhRefCoordFuncs K₁.n M_grid, α ∈ ℒ := by
    intro α hα
    exact List.mem_append_left _ (List.mem_append_left _ hα)

  have hExtraSub : ∀ α ∈ ℒ_extra, α ∈ ℒ := by
    intro α hα
    exact List.mem_append_right _ hα

  have hCard3_le : ∀ a b c : Fin K₁.n, ({a, b, c} : Finset (Fin K₁.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin K₁.n)).card
        ≤ ({b, c} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin K₁.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by simp

  have hCellPlanesIn : ∀ t ∈ fc1sbIntTets K₁, ∀ v ∈ zhTetFinset t,
      ∀ H ∈ cells_vt v t, ∀ p ∈ H, p.1 ≠ 0 → p ∈ zhRefTetPlanes M_grid ℒ t := by
    intro t ht_int v hvt H hH p hp hp_ne
    have ht : t ∈ K₁.tets := (hMemIntTets ht_int).1
    have hCard4 : (zhTetFinset t).card = 4 := hCard4_K1 t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h13 : t.1 ≠ t.2.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h14 : t.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.2.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro hEq
      have hsub : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by
        ext x; simp [zhTetFinset, hEq]
      have hle := hCard3_le t.1 t.2.1 t.2.2.2
      rw [← hsub, hCard4] at hle; omega
    let α_p : Fin K₁.n → ℝ := fun j =>
      (if j = t.2.1 then p.1 0 else 0) +
      (if j = t.2.2.1 then p.1 1 else 0) +
      (if j = t.2.2.2 then p.1 2 else 0) - p.2
    have hα_cell : α_p ∈ zhRefCellFuncs K₁.n (fc1sbIntTets K₁) cells_vt := by
      refine List.mem_flatMap.mpr ⟨t, ht_int, ?_⟩
      refine List.mem_flatMap.mpr ⟨v, ?_, ?_⟩
      · exact List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hvt⟩
      · exact List.mem_flatMap.mpr ⟨H, hH, List.mem_map.mpr ⟨p, hp, rfl⟩⟩
    have hα_mem : α_p ∈ ℒ :=
      List.mem_append_left _ (List.mem_append_right _ hα_cell)
    have hα1 : α_p t.1 = -p.2 := by
      dsimp [α_p]
      rw [if_neg h12, if_neg h13, if_neg h14]
      ring
    have hα2 : α_p t.2.1 = p.1 0 - p.2 := by
      dsimp [α_p]
      rw [if_pos rfl, if_neg h23, if_neg h24]
      ring
    have hα3 : α_p t.2.2.1 = p.1 1 - p.2 := by
      dsimp [α_p]
      rw [if_neg (Ne.symm h23), if_pos rfl, if_neg h34]
      ring
    have hα4 : α_p t.2.2.2 = p.1 2 - p.2 := by
      dsimp [α_p]
      rw [if_neg (Ne.symm h24), if_neg (Ne.symm h34), if_pos rfl]
      ring
    have hPull : zhRefPullPlane t α_p = p := by
      refine Prod.ext ?_ ?_
      · dsimp [zhRefPullPlane]
        rw [hα1, hα2, hα3, hα4]
        ext i
        fin_cases i <;> simp [BraidClosure.mkR3]
      · dsimp [zhRefPullPlane]
        rw [hα1]
        ring
    exact List.mem_append_right _
      (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨α_p, hα_mem, hPull⟩,
        @decide_eq_true (p.1 ≠ 0) (Classical.propDecidable _) hp_ne⟩)

  have hLocalGlue : FC1SBLocalArrGlueSpec K₁ δ_mesh M_grid ℒ :=
    fc1sb_local_arr_faces_and_bary_glue K₁ δ_mesh M_grid ℒ hArr
      hTetsNe_K1 hNodup_K1 hCard4_K1 hHasTet_K1 hδ_mesh hM_ge1 hMeshBound hCoordSub

  let K' : ZHCombMan3 := fc1sbBuildCombMan K₁ M_grid ℒ
  let ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := fc1sbIotaRef K₁ M_grid ℒ
  let ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι₁.comp ι_ref
  let f_minus_K' : Finset (Fin K'.n) := fc1sbFMinus K₁ f_minus₁ M_grid ℒ

  obtain ⟨hTetsNe_K', hNodup_K', hCard4_K', hHasTet_K', hFaceMult_K',
      hInj_ref, hImg_ref, hBdry_ref,
      hf_minusK'_bdry, hf_minusK'_sub, hf_minusK'_img_ref,
      hBdryFaceIff, hBdryVertIff, hParentTet, hIntTetEmb, hIsoDichot, hEdgeChains⟩ :=
    fc1sb_rel_join_carrier_bij_and_facets W₁₁ t₀ K₁ ι₁ f_minus₁ δ_mesh M_grid ℒ
      hArr hShell₁ hIso₁ hLocalGlue

  have hCoherent_K' : ∀ t₁' ∈ K'.tets, ∀ t₂' ∈ K'.tets, t₁' ≠ t₂' → ∀ a b c : Fin K'.n,
      ¬ (zhTetHasOrientedFace t₁' a b c = true ∧ zhTetHasOrientedFace t₂' a b c = true) :=
    fc1sb_rel_join_coherent_orientation K₁ δ_mesh M_grid ℒ hArr
      hTetsNe_K1 hNodup_K1 hCard4_K1 hCoherent_K1 hLocalGlue

  have hCharts_K' :=
    fc1sb_dual_flat_and_bdry_star_charts W₁₁ t₀ K₁ ι₁ f_minus₁ δ_mesh M_grid ℒ φ_star cells_vt
      hArr
      (fun K v L_v δ h1 h2 h3 h4 h5 h6 h7 =>
        (star_shaped_simplicial_cone_cube_and_halfcube_charts K v L_v δ h1 h2 h3 h4 h5 h6 h7).1)
      poly_cell_partition_restriction_and_pullback
      hMan_W11 hBdry_W11 ht0 hMan_K1 hShell₁ hIso₁ hLocalGlue hPhiStar hCellPlanesIn
      hNodup_K' hCard4_K' hHasTet_K' hInj_ref hImg_ref hBdry_ref hBdryVertIff

  have hMan_K' : IsZHOrientablePLMan3 K' :=
    ⟨hTetsNe_K', hNodup_K', hCard4_K', hHasTet_K', hFaceMult_K', hCoherent_K', hCharts_K'⟩
  have hFC1_K' : IsFC1CombMan3 K' := (hEquiv K').mp hMan_K'

  have hSimpCompact : ∀ s : Finset (Fin K'.n), IsCompact (zhSimplexCarrier K'.n s) := by
    intro s
    let Box : Set (Fin K'.n → ℝ) := Set.pi Set.univ (fun _ : Fin K'.n => Set.Icc (0 : ℝ) 1)
    have hBoxCompact : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosedSimp : IsClosed (zhSimplexCarrier K'.n s) := by
      have hEq : zhSimplexCarrier K'.n s =
          (((⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | (0 : ℝ) ≤ w i}) ∩
            {w : Fin K'.n → ℝ | ∑ i : Fin K'.n, w i = (1 : ℝ)}) ∩
           (⋂ i : Fin K'.n, ⋂ (_ : i ∉ s), {w : Fin K'.n → ℝ | w i = (0 : ℝ)})) := by
        ext w
        simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i =>
          isClosed_le (continuous_const : Continuous fun _ : Fin K'.n → ℝ => (0 : ℝ))
            (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          (continuous_const : Continuous fun _ : Fin K'.n → ℝ => (1 : ℝ)))).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i)
            (continuous_const : Continuous fun _ : Fin K'.n → ℝ => (0 : ℝ)))
    have hSubBox : zhSimplexCarrier K'.n s ⊆ Box := by
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin K'.n, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      linarith [hw.2.1]
    exact IsCompact.of_isClosed_subset hBoxCompact hClosedSimp hSubBox

  have hCompact_K' : IsCompact K'.carrier := by
    have hEq : K'.carrier =
        ⋃ t' ∈ K'.tets.toFinset, zhSimplexCarrier K'.n (zhTetFinset t') := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K'.tets.toFinset.finite_toSet.isCompact_biUnion
      (fun t' _ => hSimpCompact (zhTetFinset t'))

  have hPre_K' : IsPreconnected K'.carrier := by
    have hCont_ref : Continuous ⇑ι_ref := ι_ref.continuous_of_finiteDimensional
    haveI : CompactSpace ↥K'.carrier := isCompact_iff_compactSpace.mp hCompact_K'
    let e_carr : ↥K'.carrier ≃ ↥K₁.carrier :=
      Equiv.ofBijective
        (fun x => ⟨ι_ref x.1, by rw [← hImg_ref]; exact ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun x₁ x₂ h => Subtype.ext (hInj_ref x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨y, hy⟩ => by
           rw [← hImg_ref] at hy
           rcases hy with ⟨x, hx, rfl⟩
           exact ⟨⟨x, hx⟩, rfl⟩⟩
    have hCont_ecarr : Continuous ⇑e_carr :=
      (hCont_ref.comp continuous_subtype_val).subtype_mk _
    have hCont_ecarr_symm : Continuous ⇑e_carr.symm :=
      hCont_ecarr.continuous_symm_of_equiv_compact_to_t2
    let g_inv : (Fin K₁.n → ℝ) → (Fin K'.n → ℝ) := fun y =>
      if hy : y ∈ K₁.carrier then (e_carr.symm ⟨y, hy⟩).1 else 0
    have hContOn_ginv : ContinuousOn g_inv K₁.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : K₁.carrier.domRestrict g_inv = fun q : ↥K₁.carrier => (e_carr.symm q).1 := by
        funext ⟨q, hq⟩
        change (if hq' : q ∈ K₁.carrier then (e_carr.symm ⟨q, hq'⟩).1 else 0) =
          (e_carr.symm ⟨q, hq⟩).1
        exact dif_pos hq
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_ecarr_symm
    have hImg_ginv : g_inv '' K₁.carrier = K'.carrier := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        dsimp [g_inv]
        rw [dif_pos hy]
        exact (e_carr.symm ⟨y, hy⟩).2
      · intro hx
        have hy : ι_ref x ∈ K₁.carrier := by
          rw [← hImg_ref]
          exact ⟨x, hx, rfl⟩
        refine ⟨ι_ref x, hy, ?_⟩
        dsimp [g_inv]
        rw [dif_pos hy]
        exact congrArg Subtype.val (e_carr.symm_apply_apply ⟨x, hx⟩)
    rw [← hImg_ginv]
    exact hPre_K1.image g_inv hContOn_ginv

  have hInj_ιK' : Set.InjOn ι_K' K'.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hw₁_1 : ι_ref w₁ ∈ K₁.carrier := by rw [← hImg_ref]; exact ⟨w₁, hw₁, rfl⟩
    have hw₂_1 : ι_ref w₂ ∈ K₁.carrier := by rw [← hImg_ref]; exact ⟨w₂, hw₂, rfl⟩
    exact hInj_ref hw₁ hw₂ (hInj_ι1 hw₁_1 hw₂_1 hEq)

  have hImg_K' :
      ι_K' '' K'.carrier = W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) := by
    change (ι₁ ∘ ι_ref) '' K'.carrier = _
    rw [Set.image_comp, hImg_ref, hImg_K1]

  have hBdry_K' :
      ι_K' '' K'.bdryCarrier = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) := by
    change (ι₁ ∘ ι_ref) '' K'.bdryCarrier = _
    rw [Set.image_comp, hBdry_ref, hBdry_K1]

  have hf_minusK'_img :
      ι_K' '' zhSimplexCarrier K'.n f_minus_K' =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} := by
    change (ι₁ ∘ ι_ref) '' zhSimplexCarrier K'.n f_minus_K' = _
    rw [Set.image_comp, hf_minusK'_img_ref, hf_minus1_img]

  have hMapOldSpec : ∀ v : Fin K₁.n,
      ι_ref (Pi.single (fc1sbMapOldVert K₁ M_grid ℒ v) 1) = Pi.single v 1 :=
    hLocalGlue.2.2.2.2.2.2.2.2.2.1

  have hGridPlanesK1 : ∀ t ∈ K₁.tets, (zhTetFinset t).card = 4 →
      HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) :=
    hLocalGlue.2.2.2.2.1

  let mOld : Fin K₁.n → Fin K'.n := fc1sbMapOldVert K₁ M_grid ℒ
  let L_lift : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K'.n → ℝ) :=
    { toFun := fun z => ∑ b ∈ f_minus₁, z b • Pi.single (mOld b) (1 : ℝ)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  let A_mK' : R3 →ᵃ[ℝ] (Fin K'.n → ℝ) := L_lift.toAffineMap.comp A_m₁

  have hAmK' : ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
      A_mK' u ∈ zhSimplexCarrier K'.n f_minus_K' ∧
      ι_K' (A_mK' u) = zhStdTetEmbed W₁₁.n t₀ u := by
    intro u hu
    obtain ⟨hz_mem, hz_img⟩ := hAm₁ u hu
    let z : Fin K₁.n → ℝ := A_m₁ u
    have hz_sum_sub : ∑ b ∈ f_minus₁, z b = 1 := by
      have hEqSum : ∑ b ∈ f_minus₁, z b = ∑ b : Fin K₁.n, z b :=
        Finset.sum_subset (Finset.subset_univ f_minus₁) (fun b _ hb => hz_mem.2.2 b hb)
      rw [hEqSum, hz_mem.2.1]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i
        change 0 ≤ (∑ b ∈ f_minus₁, z b • Pi.single (mOld b) (1 : ℝ)) i
        rw [Finset.sum_apply]
        refine Finset.sum_nonneg fun b _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        refine mul_nonneg (hz_mem.1 b) ?_
        by_cases h : i = mOld b
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      · change ∑ i : Fin K'.n, (∑ b ∈ f_minus₁, z b • Pi.single (mOld b) (1 : ℝ)) i = 1
        have hSwap :
            (∑ i : Fin K'.n, (∑ b ∈ f_minus₁, z b • Pi.single (mOld b) (1 : ℝ)) i) =
              ∑ b ∈ f_minus₁, z b * (∑ i : Fin K'.n, Pi.single (mOld b) (1 : ℝ) i) := by
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.mul_sum]
        rw [hSwap]
        have hSingleSum : ∀ b : Fin K₁.n, (∑ i : Fin K'.n, Pi.single (mOld b) (1 : ℝ) i) = 1 :=
          fun b => Fintype.sum_pi_single' (mOld b) (1 : ℝ)
        simp_rw [hSingleSum, mul_one]
        exact hz_sum_sub
      · intro i hi
        change (∑ b ∈ f_minus₁, z b • Pi.single (mOld b) (1 : ℝ)) i = 0
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne : i ≠ mOld b := by
          intro hEq
          apply hi
          rw [hEq]
          exact Finset.mem_image_of_mem mOld hb
        simp [Pi.single_eq_of_ne hne]
    · have hRefEq : ι_ref (L_lift z) = z := by
        change ι_ref (∑ b ∈ f_minus₁, z b • Pi.single (mOld b) (1 : ℝ)) = z
        rw [map_sum]
        have hSumTerm :
            (∑ b ∈ f_minus₁, ι_ref (z b • Pi.single (mOld b) (1 : ℝ))) =
              ∑ b ∈ f_minus₁, z b • (Pi.single b (1 : ℝ) : Fin K₁.n → ℝ) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [map_smul]
          exact congrArg (z b • ·) (hMapOldSpec b)
        rw [hSumTerm]
        ext k
        rw [Finset.sum_apply]
        by_cases hk : k ∈ f_minus₁
        · rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hbk
            simp [Pi.single_eq_of_ne (Ne.symm hbk)]
          · intro hk_not; exact absurd hk hk_not
        · rw [Finset.sum_eq_zero]
          · exact (hz_mem.2.2 k hk).symm
          · intro b hb
            have hkb : k ≠ b := fun hEq => hk (hEq ▸ hb)
            simp [Pi.single_eq_of_ne hkb]
      change ι₁ (ι_ref (L_lift z)) = zhStdTetEmbed W₁₁.n t₀ u
      rw [hRefEq]
      exact hz_img

  have hShell_K' : IsFC1iManifoldShell W₁₁ t₀ K' ι_K' f_minus_K' :=
    ⟨hFC1_K', hPre_K', hInj_ιK', hImg_K', hBdry_K',
     hf_minusK'_bdry, hf_minusK'_sub, hf_minusK'_img, ⟨A_mK', hAmK'⟩⟩

  refine ⟨M_grid, ℒ, K', ι_K', f_minus_K', ι_ref, ?_⟩
  unfold FC1SABdryPreservingArrSpec
  have hVBdry_eq :
      (Finset.univ.filter (fun v : Fin K₁.n => ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f)) =
        fc1sbBdryVerts K₁ := by
    ext v
    simp [fc1sbBdryVerts]
  have hTInt_mem :
      ∀ (V_b : Finset (Fin K₁.n)), V_b = fc1sbBdryVerts K₁ →
        ∀ t, t ∈ K₁.tets.filter (fun t => decide (Disjoint (zhTetFinset t) V_b)) ↔
          t ∈ fc1sbIntTets K₁ := by
    intro V_b hVb t
    subst hVb
    simp [fc1sbIntTets]
  dsimp only
  refine ⟨hShell_K', hM_ge1, hCoordSub, hExtraSub, (fun _ => rfl),
    hInj_ref, hImg_ref, hBdry_ref, hBdryFaceIff, ?_, hParentTet, ?_, ?_, hEdgeChains⟩
  · intro v'
    rw [hBdryVertIff v']
    constructor
    · rintro ⟨b, hb, hEq⟩
      refine ⟨b, ?_, hEq⟩
      rw [Finset.mem_filter]
      rw [fc1sbBdryVerts, Finset.mem_filter] at hb
      exact hb
    · rintro ⟨b, hb, hEq⟩
      refine ⟨b, ?_, hEq⟩
      rw [fc1sbBdryVerts, Finset.mem_filter]
      rw [Finset.mem_filter] at hb
      exact hb
  · intro t ht_in
    have ht_int : t ∈ fc1sbIntTets K₁ := by
      rw [List.mem_filter] at ht_in
      have hdisj_V : Disjoint (zhTetFinset t)
          (Finset.univ.filter (fun v : Fin K₁.n =>
            ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ v ∈ f)) :=
        of_decide_eq_true ht_in.2
      rw [hVBdry_eq] at hdisj_V
      rw [fc1sbIntTets, List.mem_filter]
      exact ⟨ht_in.1, decide_eq_true hdisj_V⟩
    exact ⟨hGridPlanesK1 t (hMemIntTets ht_int).1 (hCard4_K1 t (hMemIntTets ht_int).1),
      hIntTetEmb t ht_int⟩
  · intro t' ht' hNotSub
    obtain ⟨hDist_t', t, ht_int, hRest⟩ := hIsoDichot t' ht' hNotSub
    refine ⟨hDist_t', t, ?_, hRest⟩
    obtain ⟨ht_tets, hdisj⟩ := hMemIntTets ht_int
    rw [List.mem_filter]
    refine ⟨ht_tets, decide_eq_true ?_⟩
    intro s hs1 hs2
    have hs2' : s ⊆ fc1sbBdryVerts K₁ := by
      intro x hx
      have hx_filt := hs2 hx
      rw [Finset.mem_filter] at hx_filt
      rw [fc1sbBdryVerts, Finset.mem_filter]
      exact hx_filt
    exact hdisj hs1 hs2'


theorem fc1sa_flat_star_link_cycle : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (v : Fin N) (Ψ : (Fin N → ℝ) → ℝ × ℝ) (r : ℝ),
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      v ∈ surf2Verts N tris →
      0 < r →
      Ψ (Pi.single v 1) = (0, 0) →
      Set.InjOn Ψ {z : Fin N → ℝ | ∃ f ∈ tris, v ∈ f ∧ z ∈ zhSimplexCarrier N f} →
      (∀ f ∈ tris, v ∈ f → ∃ A : (Fin N → ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn Ψ A (zhSimplexCarrier N f)) →
      {p : ℝ × ℝ | |p.1| < r ∧ |p.2| < r} ⊆
        Ψ '' {z : Fin N → ℝ | ∃ f ∈ tris, v ∈ f ∧ z ∈ zhSimplexCarrier N f} →
      let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 :=
by
  intro N tris v Ψ r hNodup hCard hv hr hΨv hInj hAff hCov lkEdges lkVerts
  classical
  let Star_v : Set (Fin N → ℝ) := {z : Fin N → ℝ | ∃ f ∈ tris, v ∈ f ∧ z ∈ zhSimplexCarrier N f}
  let S_lk : Set (Fin N → ℝ) := {z : Fin N → ℝ | ∃ s ∈ lkEdges, z ∈ zhSimplexCarrier N s}
  let μ : ℝ × ℝ → ℝ := fun p => max (|p.1|) (|p.2|)
  let π_sq : ℝ × ℝ → ℝ × ℝ := fun p => (μ p)⁻¹ • p
  let Q_bdry : Set (ℝ × ℝ) := {q : ℝ × ℝ | μ q = 1}

  
  have hSingleMem : ∀ {s : Finset (Fin N)} {x : Fin N}, x ∈ s →
      Pi.single x (1 : ℝ) ∈ zhSimplexCarrier N s := by
    intro s x hxs
    refine ⟨fun i => ?_, ?_, fun i his => ?_⟩
    · by_cases hix : i = x
      · subst hix; simp
      · rw [Pi.single_eq_of_ne hix]
    · rw [Finset.sum_eq_single x (fun i _ hix => Pi.single_eq_of_ne hix 1)
        (fun h => absurd (Finset.mem_univ x) h), Pi.single_eq_same]
    · have hne : i ≠ x := fun h => his (h ▸ hxs)
      exact Pi.single_eq_of_ne hne 1

  have hComboMem : ∀ {s : Finset (Fin N)} {z₁ z₂ : Fin N → ℝ} {a b : ℝ},
      z₁ ∈ zhSimplexCarrier N s → z₂ ∈ zhSimplexCarrier N s →
      0 ≤ a → 0 ≤ b → a + b = 1 →
      a • z₁ + b • z₂ ∈ zhSimplexCarrier N s := by
    intro s z₁ z₂ a b hz₁ hz₂ ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hz₁.1 i)) (mul_nonneg hb (hz₂.1 i)), ?_,
      fun i his => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hz₁.2.1, hz₂.2.1, mul_one, hab]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz₁.2.2 i his, hz₂.2.2 i his,
        mul_zero, add_zero]

  have hSimpMono : ∀ {s₁ s₂ : Finset (Fin N)}, s₁ ⊆ s₂ →
      zhSimplexCarrier N s₁ ⊆ zhSimplexCarrier N s₂ := by
    intro s₁ s₂ hsub z hz
    exact ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (fun h1 => hi (hsub h1))⟩

  
  have hMemLkEdges : ∀ {s : Finset (Fin N)}, s ∈ lkEdges ↔
      ∃ f ∈ tris, v ∈ f ∧ f \ {v} = s := by
    intro s
    simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]

  obtain ⟨_, f₀, hf₀, hvf₀⟩ := Finset.mem_filter.mp hv
  have hlk_ne : lkEdges ≠ [] := by
    intro hnil
    have hm : f₀ \ {v} ∈ lkEdges := hMemLkEdges.mpr ⟨f₀, hf₀, hvf₀, rfl⟩
    rw [hnil] at hm
    exact List.not_mem_nil hm

  have hev_star : Pi.single v (1 : ℝ) ∈ Star_v :=
    ⟨f₀, hf₀, hvf₀, hSingleMem hvf₀⟩

  have hlk_nodup : lkEdges.Nodup := by
    refine List.Nodup.map_on ?_ (hNodup.filter _)
    intro f₁ hf₁ f₂ hf₂ heq
    have hvf₁ : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
    have hvf₂ : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
    rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at heq
    calc f₁ = insert v (f₁.erase v) := (Finset.insert_erase hvf₁).symm
      _ = insert v (f₂.erase v) := by rw [heq]
      _ = f₂ := Finset.insert_erase hvf₂

  have hlk_card : ∀ s ∈ lkEdges, s.card = 2 := by
    intro s hs
    obtain ⟨f, hf, hvf, rfl⟩ := hMemLkEdges.mp hs
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvf, hCard f hf]

  have hSlk_sub_star : ∀ z ∈ S_lk, z ∈ Star_v ∧ z v = 0 := by
    rintro z ⟨s, hs, hzs⟩
    obtain ⟨f, hf, hvf, rfl⟩ := hMemLkEdges.mp hs
    refine ⟨⟨f, hf, hvf, hSimpMono Finset.sdiff_subset hzs⟩, ?_⟩
    exact hzs.2.2 v (by simp)

  
  have hAffCombo : ∀ {f : Finset (Fin N)} (hf : f ∈ tris) (hvf : v ∈ f)
      {x y : Fin N → ℝ} (hx : x ∈ zhSimplexCarrier N f) (hy : y ∈ zhSimplexCarrier N f)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      Ψ (a • x + b • y) = a • Ψ x + b • Ψ y := by
    intro f hf hvf x y hx hy a b ha hb hab
    obtain ⟨A, hA⟩ := hAff f hf hvf
    have hxy : a • x + b • y ∈ zhSimplexCarrier N f := hComboMem hx hy ha hb hab
    rw [hA hxy, hA hx, hA hy]
    exact Convex.combo_affine_apply hab

  have hConeScale : ∀ {f : Finset (Fin N)} (hf : f ∈ tris) (hvf : v ∈ f)
      {z : Fin N → ℝ} (hz : z ∈ zhSimplexCarrier N f)
      {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1),
      (1 - c) • Pi.single v (1 : ℝ) + c • z ∈ Star_v ∧
      Ψ ((1 - c) • Pi.single v (1 : ℝ) + c • z) = c • Ψ z := by
    intro f hf hvf z hz c hc0 hc1
    have hc_sub : 0 ≤ 1 - c := by linarith
    have hc_sum : (1 - c) + c = 1 := by ring
    have hev_f : Pi.single v (1 : ℝ) ∈ zhSimplexCarrier N f := hSingleMem hvf
    refine ⟨⟨f, hf, hvf, hComboMem hev_f hz hc_sub hc0 hc_sum⟩, ?_⟩
    rw [hAffCombo hf hvf hev_f hz hc_sub hc0 hc_sum, hΨv]
    ext <;> simp

  have hAffSeg : ∀ s ∈ lkEdges, ∀ u ∈ s, ∀ w ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Ψ ((1 - t) • Pi.single u (1 : ℝ) + t • Pi.single w (1 : ℝ)) =
        (1 - t) • Ψ (Pi.single u (1 : ℝ)) + t • Ψ (Pi.single w (1 : ℝ)) := by
    intro s hs u hu w hw t ht
    obtain ⟨f, hf, hvf, rfl⟩ := hMemLkEdges.mp hs
    have huf : u ∈ f := (Finset.mem_sdiff.mp hu).1
    have hwf : w ∈ f := (Finset.mem_sdiff.mp hw).1
    exact hAffCombo hf hvf (hSingleMem huf) (hSingleMem hwf)
      (by linarith [ht.2]) ht.1 (by ring)

  
  have hClosed_simp : ∀ s : Finset (Fin N), IsClosed (zhSimplexCarrier N s) := by
    intro s
    have hEq : zhSimplexCarrier N s =
        ((⋂ i : Fin N, {z : Fin N → ℝ | 0 ≤ z i}) ∩
         {z : Fin N → ℝ | ∑ i : Fin N, z i = 1}) ∩
        (⋂ i : Fin N, ⋂ (_ : i ∉ s), {z : Fin N → ℝ | z i = 0}) := by
      ext z
      simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
    rw [hEq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const)).inter ?_
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const

  have hCompact_simp : ∀ s : Finset (Fin N), IsCompact (zhSimplexCarrier N s) := by
    intro s
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin N => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
      (hClosed_simp s) ?_
    intro z hz i _
    refine ⟨hz.1 i, ?_⟩
    calc z i ≤ ∑ j : Fin N, z j := Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ i)
      _ = 1 := hz.2.1

  have hUnionList : ∀ L : List (Finset (Fin N)),
      (∀ s ∈ L, ContinuousOn Ψ (zhSimplexCarrier N s)) →
      let U := {z : Fin N → ℝ | ∃ s ∈ L, z ∈ zhSimplexCarrier N s}
      IsClosed U ∧ IsCompact U ∧ ContinuousOn Ψ U := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEmpty : {z : Fin N → ℝ | ∃ s ∈ ([] : List (Finset (Fin N))), z ∈ zhSimplexCarrier N s} = ∅ := by
        ext z; simp
      dsimp only
      rw [hEmpty]
      exact ⟨isClosed_empty, isCompact_empty, continuousOn_empty Ψ⟩
    | cons s rest ih =>
      intro hContL
      obtain ⟨hCl_r, hCp_r, hCt_r⟩ := ih (fun s' hs' => hContL s' (List.mem_cons_of_mem s hs'))
      have hEqU : {z : Fin N → ℝ | ∃ s' ∈ s :: rest, z ∈ zhSimplexCarrier N s'} =
          zhSimplexCarrier N s ∪ {z : Fin N → ℝ | ∃ s' ∈ rest, z ∈ zhSimplexCarrier N s'} := by
        ext z; simp only [List.mem_cons, exists_eq_or_imp, Set.mem_ofPred_eq, Set.mem_union]
      dsimp only
      rw [hEqU]
      exact ⟨(hClosed_simp s).union hCl_r, (hCompact_simp s).union hCp_r,
        ContinuousOn.union_of_isClosed (hContL s List.mem_cons_self) hCt_r (hClosed_simp s) hCl_r⟩

  have hCont_each_lk : ∀ s ∈ lkEdges, ContinuousOn Ψ (zhSimplexCarrier N s) := by
    intro s hs
    obtain ⟨f, hf, hvf, rfl⟩ := hMemLkEdges.mp hs
    obtain ⟨A, hA⟩ := hAff f hf hvf
    exact A.continuous_of_finiteDimensional.continuousOn.congr
      (fun z hz => hA (hSimpMono Finset.sdiff_subset hz))

  obtain ⟨_, hCompact_Slk, hCont_Ψ_Slk⟩ := hUnionList lkEdges hCont_each_lk

  
  have hCont_μ : Continuous μ :=
    (continuous_fst.abs).max (continuous_snd.abs)

  have hμ_nonneg : ∀ p : ℝ × ℝ, 0 ≤ μ p :=
    fun p => le_trans (abs_nonneg p.1) (le_max_left _ _)

  have hμ_pos_of_ne : ∀ {p : ℝ × ℝ}, p ≠ (0, 0) → 0 < μ p := by
    intro p hp
    rcases lt_or_eq_of_le (hμ_nonneg p) with hpos | hzero
    · exact hpos
    · exfalso
      have h0 : μ p ≤ 0 := le_of_eq hzero.symm
      have h1 : |p.1| ≤ 0 := le_trans (le_max_left _ _) h0
      have h2 : |p.2| ≤ 0 := le_trans (le_max_right _ _) h0
      have hp1 : p.1 = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
      have hp2 : p.2 = 0 := abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
      exact hp (Prod.ext hp1 hp2)

  have hμ_smul : ∀ {c : ℝ}, 0 < c → ∀ p : ℝ × ℝ, μ (c • p) = c * μ p := by
    intro c hc p
    dsimp only [μ]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hc,
      ← mul_max_of_nonneg (|p.1|) (|p.2|) (le_of_lt hc)]

  have hπ_mem : ∀ {p : ℝ × ℝ}, 0 < μ p → π_sq p ∈ Q_bdry := by
    intro p hp
    change μ ((μ p)⁻¹ • p) = 1
    rw [hμ_smul (inv_pos.mpr hp), inv_mul_cancel₀ (ne_of_gt hp)]

  have hπ_smul : ∀ {c : ℝ}, 0 < c → ∀ {p : ℝ × ℝ}, 0 < μ p → π_sq (c • p) = π_sq p := by
    intro c hc p hp
    dsimp only [π_sq]
    rw [hμ_smul hc p, smul_smul]
    congr 1
    field_simp [ne_of_gt hc, ne_of_gt hp]

  
  have hμΨ_pos : ∀ z ∈ S_lk, 0 < μ (Ψ z) := by
    intro z hz
    obtain ⟨hz_star, hzv⟩ := hSlk_sub_star z hz
    apply hμ_pos_of_ne
    intro hΨ0
    have heq_Ψ : Ψ z = Ψ (Pi.single v (1 : ℝ)) := hΨ0.trans hΨv.symm
    have hzeq : z = Pi.single v (1 : ℝ) := hInj hz_star hev_star heq_Ψ
    have hv1 : z v = 1 := by rw [hzeq, Pi.single_eq_same]
    linarith

  have hMaps_θ : ∀ z ∈ S_lk, π_sq (Ψ z) ∈ Q_bdry :=
    fun z hz => hπ_mem (hμΨ_pos z hz)

  have hCont_θ : ContinuousOn (fun z => π_sq (Ψ z)) S_lk := by
    have hCont_μΨ : ContinuousOn (fun z => μ (Ψ z)) S_lk :=
      hCont_μ.comp_continuousOn hCont_Ψ_Slk
    exact (hCont_μΨ.inv₀ (fun z hz => ne_of_gt (hμΨ_pos z hz))).smul hCont_Ψ_Slk

  have hScaleInj : ∀ {z₁ z₂ : Fin N → ℝ}, z₁ ∈ S_lk → z₂ ∈ S_lk →
      ∀ {c : ℝ}, 0 < c → c ≤ 1 → Ψ z₂ = c • Ψ z₁ → z₁ = z₂ := by
    intro z₁ z₂ hz₁ hz₂ c hc0 hc1 hΨeq
    rcases hz₁ with ⟨s₁, hs₁, hzs₁⟩
    obtain ⟨f₁, hf₁, hvf₁, rfl⟩ := hMemLkEdges.mp hs₁
    have hz₁_f : z₁ ∈ zhSimplexCarrier N f₁ := hSimpMono Finset.sdiff_subset hzs₁
    obtain ⟨hw₁_star, hΨw₁⟩ := hConeScale hf₁ hvf₁ hz₁_f (le_of_lt hc0) hc1
    obtain ⟨hz₂_star, hz₂v⟩ := hSlk_sub_star z₂ hz₂
    have hw_eq : (1 - c) • Pi.single v (1 : ℝ) + c • z₁ = z₂ :=
      hInj hw₁_star hz₂_star (hΨw₁.trans hΨeq.symm)
    have hzv₁ : z₁ v = 0 := hzs₁.2.2 v (by simp)
    have hw_v := congr_fun hw_eq v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      hzv₁, hz₂v, mul_one, mul_zero, add_zero] at hw_v
    have hc_eq_one : c = 1 := by linarith
    rw [← hw_eq, hc_eq_one]
    ext i
    simp

  have hInj_θ : Set.InjOn (fun z => π_sq (Ψ z)) S_lk := by
    intro z₁ hz₁ z₂ hz₂ hθeq
    have hm₁ : 0 < μ (Ψ z₁) := hμΨ_pos z₁ hz₁
    have hm₂ : 0 < μ (Ψ z₂) := hμΨ_pos z₂ hz₂
    dsimp only [π_sq] at hθeq
    rcases le_total (μ (Ψ z₂)) (μ (Ψ z₁)) with hle | hle
    · have hc0 : 0 < μ (Ψ z₂) / μ (Ψ z₁) := div_pos hm₂ hm₁
      have hc1 : μ (Ψ z₂) / μ (Ψ z₁) ≤ 1 := (div_le_one hm₁).mpr hle
      have hΨ2 : Ψ z₂ = (μ (Ψ z₂) / μ (Ψ z₁)) • Ψ z₁ := by
        calc Ψ z₂ = μ (Ψ z₂) • ((μ (Ψ z₂))⁻¹ • Ψ z₂) := by
              rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hm₂), one_smul]
          _ = μ (Ψ z₂) • ((μ (Ψ z₁))⁻¹ • Ψ z₁) := by rw [hθeq]
          _ = (μ (Ψ z₂) / μ (Ψ z₁)) • Ψ z₁ := by rw [smul_smul, div_eq_mul_inv]
      exact hScaleInj hz₁ hz₂ hc0 hc1 hΨ2
    · have hc0 : 0 < μ (Ψ z₁) / μ (Ψ z₂) := div_pos hm₁ hm₂
      have hc1 : μ (Ψ z₁) / μ (Ψ z₂) ≤ 1 := (div_le_one hm₂).mpr hle
      have hΨ1 : Ψ z₁ = (μ (Ψ z₁) / μ (Ψ z₂)) • Ψ z₂ := by
        calc Ψ z₁ = μ (Ψ z₁) • ((μ (Ψ z₁))⁻¹ • Ψ z₁) := by
              rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hm₁), one_smul]
          _ = μ (Ψ z₁) • ((μ (Ψ z₂))⁻¹ • Ψ z₂) := by rw [hθeq]
          _ = (μ (Ψ z₁) / μ (Ψ z₂)) • Ψ z₂ := by rw [smul_smul, div_eq_mul_inv]
      exact (hScaleInj hz₂ hz₁ hc0 hc1 hΨ1).symm

  have hSurj_θ : ∀ q ∈ Q_bdry, ∃ z ∈ S_lk, π_sq (Ψ z) = q := by
    intro q hq
    have hμq : μ q = 1 := hq
    let t : ℝ := r / 2
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have htq_in : t • q ∈ {p : ℝ × ℝ | |p.1| < r ∧ |p.2| < r} := by
      have hq1 : |q.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hμq)
      have hq2 : |q.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hμq)
      refine ⟨?_, ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_pos ht_pos]
        dsimp only [t]; nlinarith
      · simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos ht_pos]
        dsimp only [t]; nlinarith
    obtain ⟨w, ⟨f, hf, hvf, hwf⟩, hΨw⟩ := hCov htq_in
    have hwv_le : w v ≤ 1 := by
      calc w v ≤ ∑ i : Fin N, w i := Finset.single_le_sum (fun i _ => hwf.1 i) (Finset.mem_univ v)
        _ = 1 := hwf.2.1
    have hwv_lt : w v < 1 := by
      rcases lt_or_eq_of_le hwv_le with hlt | heq
      · exact hlt
      · exfalso
        have hsum_erase : ∑ i ∈ Finset.univ.erase v, w i = 0 := by
          have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ v)
          rw [hwf.2.1, heq] at hadd
          linarith
        have hzero_other : ∀ i ∈ Finset.univ.erase v, w i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hwf.1 i)).mp hsum_erase
        have hw_eq_ev : w = Pi.single v (1 : ℝ) := by
          ext i
          by_cases hiv : i = v
          · subst hiv; rw [heq, Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne hiv,
              hzero_other i (Finset.mem_erase.mpr ⟨hiv, Finset.mem_univ i⟩)]
        rw [hw_eq_ev, hΨv] at hΨw
        have hμ_tq : μ (t • q) = t := by rw [hμ_smul ht_pos q, hμq, mul_one]
        have hμ_0 : μ (t • q) = 0 := by rw [← hΨw]; simp [μ]
        linarith
    let sc : ℝ := 1 - w v
    have hsc_pos : 0 < sc := by dsimp only [sc]; linarith
    have hsc_le : sc ≤ 1 := by dsimp only [sc]; linarith [hwf.1 v]
    let z : Fin N → ℝ := fun i => if i = v then 0 else sc⁻¹ * w i
    have hz_mem_sdiff : z ∈ zhSimplexCarrier N (f \ {v}) := by
      refine ⟨fun i => ?_, ?_, fun i his => ?_⟩
      · dsimp only [z]
        split_ifs
        · norm_num
        · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hsc_pos)) (hwf.1 i)
      · rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ v)]
        have hzv : z v = 0 := by simp [z]
        have hsum_z : ∑ i ∈ Finset.univ.erase v, z i =
            sc⁻¹ * ∑ i ∈ Finset.univ.erase v, w i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
          simp [z, hiv]
        have hsum_w : ∑ i ∈ Finset.univ.erase v, w i = sc := by
          have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ v)
          rw [hwf.2.1] at hadd
          dsimp only [sc]; linarith
        rw [hzv, zero_add, hsum_z, hsum_w, inv_mul_cancel₀ (ne_of_gt hsc_pos)]
      · dsimp only [z]
        split_ifs with hiv
        · rfl
        · have hif : i ∉ f := fun hif => his (Finset.mem_sdiff.mpr ⟨hif, by simp [hiv]⟩)
          rw [hwf.2.2 i hif, mul_zero]
    have hz_Slk : z ∈ S_lk := ⟨f \ {v}, hMemLkEdges.mpr ⟨f, hf, hvf, rfl⟩, hz_mem_sdiff⟩
    have hw_decomp : (1 - sc) • Pi.single v (1 : ℝ) + sc • z = w := by
      ext i
      by_cases hiv : i = v
      · subst hiv; simp [z, sc]
      · simp [z, hiv, mul_inv_cancel_left₀ (ne_of_gt hsc_pos)]
    have hΨw_scale : Ψ w = sc • Ψ z := by
      rw [← hw_decomp]
      exact (hConeScale hf hvf (hSimpMono Finset.sdiff_subset hz_mem_sdiff)
        (le_of_lt hsc_pos) hsc_le).2
    have hΨz_eq : Ψ z = (sc⁻¹ * t) • q := by
      calc Ψ z = sc⁻¹ • (sc • Ψ z) := by
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hsc_pos), one_smul]
        _ = sc⁻¹ • (t • q) := by rw [← hΨw_scale, hΨw]
        _ = (sc⁻¹ * t) • q := smul_smul _ _ _
    refine ⟨z, hz_Slk, ?_⟩
    rw [hΨz_eq, hπ_smul (mul_pos (inv_pos.mpr hsc_pos) ht_pos) (by linarith : 0 < μ q)]
    dsimp only [π_sq]
    rw [hμq, inv_one, one_smul]

  
  have : CompactSpace ↥S_lk := isCompact_iff_compactSpace.mp hCompact_Slk
  let f_sub : ↥S_lk → ↥Q_bdry := fun x => ⟨π_sq (Ψ x.1), hMaps_θ x.1 x.2⟩
  have hf_bij : Function.Bijective f_sub := by
    refine ⟨?_, ?_⟩
    · rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
      exact Subtype.ext (hInj_θ hz₁ hz₂ (congr_arg Subtype.val heq))
    · rintro ⟨q, hq⟩
      obtain ⟨z, hz, hzq⟩ := hSurj_θ q hq
      exact ⟨⟨z, hz⟩, Subtype.ext hzq⟩
  let e_lk : ↥S_lk ≃ ↥Q_bdry := Equiv.ofBijective f_sub hf_bij
  have he_cont : Continuous e_lk := by
    have hf_cont : Continuous f_sub :=
      (hCont_θ.comp_continuous continuous_subtype_val (fun x => x.2)).subtype_mk
        (fun x => hMaps_θ x.1 x.2)
    have he_eq : (e_lk : ↥S_lk → ↥Q_bdry) = f_sub := rfl
    rw [he_eq]
    exact hf_cont
  have he_symm_cont : Continuous e_lk.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 he_cont

  let θ_inv : ℝ × ℝ → (Fin N → ℝ) := fun q =>
    if hq : q ∈ Q_bdry then (e_lk.symm ⟨q, hq⟩).1 else 0

  have hCont_θinv : ContinuousOn θ_inv Q_bdry := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom_eq : Q_bdry.domRestrict θ_inv = (fun x : ↥Q_bdry => (e_lk.symm x).1) := by
      ext ⟨q, hq⟩ i
      dsimp only [Set.domRestrict, θ_inv]
      simp only [hq, ↓reduceDIte]
    rw [hdom_eq]
    exact continuous_subtype_val.comp he_symm_cont

  have hMaps_θinv : Set.MapsTo θ_inv Q_bdry S_lk := by
    intro q hq
    dsimp only [θ_inv]
    simp only [hq, ↓reduceDIte]
    exact (e_lk.symm ⟨q, hq⟩).2

  have hLeft_θinv : ∀ z ∈ S_lk, θ_inv (π_sq (Ψ z)) = z := by
    intro z hz
    have hq : π_sq (Ψ z) ∈ Q_bdry := hMaps_θ z hz
    dsimp only [θ_inv]
    simp only [hq, ↓reduceDIte]
    have hsub : (⟨π_sq (Ψ z), hq⟩ : ↥Q_bdry) = e_lk ⟨z, hz⟩ := rfl
    rw [hsub, e_lk.symm_apply_apply]

  have hRight_θinv : ∀ q ∈ Q_bdry, π_sq (Ψ (θ_inv q)) = q := by
    intro q hq
    have hval : θ_inv q = (e_lk.symm ⟨q, hq⟩).1 := by
      dsimp only [θ_inv]; simp only [hq, ↓reduceDIte]
    rw [hval]
    have happ : e_lk (e_lk.symm ⟨q, hq⟩) = ⟨q, hq⟩ := e_lk.apply_symm_apply ⟨q, hq⟩
    exact congr_arg Subtype.val happ

  
  
  
  have hConn : IsSimpleGraphConn lkVerts lkEdges := by
    refine ⟨?_, ?_⟩
    · obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil lkEdges hlk_ne
      have hpos : 0 < s₀.card := by rw [hlk_card s₀ hs₀]; omega
      obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos
      exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, s₀, hs₀, hu₀⟩⟩
    · 
      have hBoxConv : ∀ a₁ b₁ a₂ b₂ : ℝ,
          Convex ℝ {q : ℝ × ℝ | a₁ ≤ q.1 ∧ q.1 ≤ b₁ ∧ a₂ ≤ q.2 ∧ q.2 ≤ b₂} := by
        intro a₁ b₁ a₂ b₂ x hx y hy a b ha hb hab
        rcases hx with ⟨hx1a, hx1b, hx2a, hx2b⟩
        rcases hy with ⟨hy1a, hy1b, hy2a, hy2b⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · calc a₁ = (a + b) * a₁ := by rw [hab, one_mul]
            _ = a * a₁ + b * a₁ := by ring
            _ ≤ a * x.1 + b * y.1 :=
              add_le_add (mul_le_mul_of_nonneg_left hx1a ha) (mul_le_mul_of_nonneg_left hy1a hb)
        · calc a * x.1 + b * y.1
              ≤ a * b₁ + b * b₁ :=
                add_le_add (mul_le_mul_of_nonneg_left hx1b ha) (mul_le_mul_of_nonneg_left hy1b hb)
            _ = (a + b) * b₁ := by ring
            _ = b₁ := by rw [hab, one_mul]
        · calc a₂ = (a + b) * a₂ := by rw [hab, one_mul]
            _ = a * a₂ + b * a₂ := by ring
            _ ≤ a * x.2 + b * y.2 :=
              add_le_add (mul_le_mul_of_nonneg_left hx2a ha) (mul_le_mul_of_nonneg_left hy2a hb)
        · calc a * x.2 + b * y.2
              ≤ a * b₂ + b * b₂ :=
                add_le_add (mul_le_mul_of_nonneg_left hx2b ha) (mul_le_mul_of_nonneg_left hy2b hb)
            _ = (a + b) * b₂ := by ring
            _ = b₂ := by rw [hab, one_mul]
      let E_E : Set (ℝ × ℝ) := {q | 1 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 1}
      let E_N : Set (ℝ × ℝ) := {q | -1 ≤ q.1 ∧ q.1 ≤ 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ 1}
      let E_W : Set (ℝ × ℝ) := {q | -1 ≤ q.1 ∧ q.1 ≤ -1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 1}
      let E_S : Set (ℝ × ℝ) := {q | -1 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2 ∧ q.2 ≤ -1}
      have hPE : IsPreconnected E_E := (hBoxConv 1 1 (-1) 1).isPreconnected
      have hPN : IsPreconnected E_N := (hBoxConv (-1) 1 1 1).isPreconnected
      have hPW : IsPreconnected E_W := (hBoxConv (-1) (-1) (-1) 1).isPreconnected
      have hPS : IsPreconnected E_S := (hBoxConv (-1) 1 (-1) (-1)).isPreconnected
      have hEN : IsPreconnected (E_E ∪ E_N) :=
        hPE.union (1, 1) (by simp [E_E]) (by simp [E_N]) hPN
      have hENW : IsPreconnected ((E_E ∪ E_N) ∪ E_W) :=
        hEN.union (-1, 1) (Or.inr (by simp [E_N])) (by simp [E_W]) hPW
      have hENWS : IsPreconnected (((E_E ∪ E_N) ∪ E_W) ∪ E_S) :=
        hENW.union (-1, -1) (Or.inr (by simp [E_W])) (by simp [E_S]) hPS
      have hQ_eq : Q_bdry = (((E_E ∪ E_N) ∪ E_W) ∪ E_S) := by
        ext q
        simp only [Q_bdry, μ, E_E, E_N, E_W, E_S, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · intro hq
          have h1 : |q.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hq)
          have h2 : |q.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hq)
          rcases abs_le.mp h1 with ⟨hq1a, hq1b⟩
          rcases abs_le.mp h2 with ⟨hq2a, hq2b⟩
          rcases max_choice (|q.1|) (|q.2|) with hm1 | hm2
          · have hq1_abs : |q.1| = 1 := hm1.symm.trans hq
            rcases le_or_gt 0 q.1 with h0 | h0
            · rw [abs_of_nonneg h0] at hq1_abs
              left; left; left; exact ⟨by linarith, by linarith, hq2a, hq2b⟩
            · rw [abs_of_neg h0] at hq1_abs
              left; right; exact ⟨hq1a, by linarith, hq2a, hq2b⟩
          · have hq2_abs : |q.2| = 1 := hm2.symm.trans hq
            rcases le_or_gt 0 q.2 with h0 | h0
            · rw [abs_of_nonneg h0] at hq2_abs
              left; left; right; exact ⟨hq1a, hq1b, by linarith, by linarith⟩
            · rw [abs_of_neg h0] at hq2_abs
              right; exact ⟨hq1a, hq1b, hq2a, by linarith⟩
        · rintro (((hE | hN) | hW) | hS)
          · rcases hE with ⟨h1a, h1b, h2a, h2b⟩
            exact le_antisymm
              (max_le (abs_le.mpr ⟨by linarith, h1b⟩) (abs_le.mpr ⟨h2a, h2b⟩))
              (le_trans (by linarith [le_abs_self q.1]) (le_max_left _ _))
          · rcases hN with ⟨h1a, h1b, h2a, h2b⟩
            exact le_antisymm
              (max_le (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨by linarith, h2b⟩))
              (le_trans (by linarith [le_abs_self q.2]) (le_max_right _ _))
          · rcases hW with ⟨h1a, h1b, h2a, h2b⟩
            exact le_antisymm
              (max_le (abs_le.mpr ⟨h1a, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩))
              (le_trans (by linarith [neg_le_abs q.1]) (le_max_left _ _))
          · rcases hS with ⟨h1a, h1b, h2a, h2b⟩
            exact le_antisymm
              (max_le (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨h2a, by linarith⟩))
              (le_trans (by linarith [neg_le_abs q.2]) (le_max_right _ _))
      have hPreconn_Q : IsPreconnected Q_bdry := by rw [hQ_eq]; exact hENWS
      have hImg_Slk : θ_inv '' Q_bdry = S_lk := by
        apply Set.Subset.antisymm hMaps_θinv.image_subset
        intro z hz
        exact ⟨π_sq (Ψ z), hMaps_θ z hz, hLeft_θinv z hz⟩
      have hPreconn_Slk : IsPreconnected S_lk := by
        rw [← hImg_Slk]
        exact hPreconn_Q.image θ_inv hCont_θinv

      
      intro u₁ hu₁ u₂ hu₂
      let R_adj : Fin N → Fin N → Prop := fun a b => ∃ c ∈ lkEdges, a ∈ c ∧ b ∈ c
      let C₀ : Set (Fin N) := {x : Fin N | Relation.ReflTransGen R_adj u₁ x}
      let O₀ : Set (Fin N → ℝ) := ⋃ x : Fin N, ⋃ (_ : x ∈ C₀), {z : Fin N → ℝ | 0 < z x}
      let O₁ : Set (Fin N → ℝ) := ⋃ x : Fin N, ⋃ (_ : x ∉ C₀), {z : Fin N → ℝ | 0 < z x}
      have hOpen₀ : IsOpen O₀ :=
        isOpen_iUnion fun x => isOpen_iUnion fun _ => isOpen_lt continuous_const (continuous_apply x)
      have hOpen₁ : IsOpen O₁ :=
        isOpen_iUnion fun x => isOpen_iUnion fun _ => isOpen_lt continuous_const (continuous_apply x)
      have hCover : S_lk ⊆ O₀ ∪ O₁ := by
        rintro z ⟨s, _, hzs⟩
        have hex : ∃ i : Fin N, 0 < z i := by
          by_contra hall
          have hzero : ∀ i ∈ (Finset.univ : Finset (Fin N)), z i = 0 := by
            intro i _
            have hle : z i ≤ 0 := not_lt.mp (fun hpos => hall ⟨i, hpos⟩)
            exact le_antisymm hle (hzs.1 i)
          have hsum0 : ∑ i : Fin N, z i = 0 := Finset.sum_eq_zero hzero
          linarith [hzs.2.1]
        obtain ⟨i, hzi⟩ := hex
        by_cases hiC : i ∈ C₀
        · left; exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hiC, hzi⟩⟩
        · right; exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hiC, hzi⟩⟩
      have hDisj : S_lk ∩ (O₀ ∩ O₁) = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨s, hs, hzs⟩, hz0, hz1⟩
        obtain ⟨x₀, hx0_mem⟩ := Set.mem_iUnion.mp hz0
        obtain ⟨hx0C, hx0_pos⟩ := Set.mem_iUnion.mp hx0_mem
        obtain ⟨x₁, hx1_mem⟩ := Set.mem_iUnion.mp hz1
        obtain ⟨hx1nC, hx1_pos⟩ := Set.mem_iUnion.mp hx1_mem
        change 0 < z x₀ at hx0_pos
        change 0 < z x₁ at hx1_pos
        have hx0s : x₀ ∈ s := by
          by_contra hns; linarith [hzs.2.2 x₀ hns]
        have hx1s : x₁ ∈ s := by
          by_contra hns; linarith [hzs.2.2 x₁ hns]
        exact hx1nC (Relation.ReflTransGen.tail hx0C ⟨s, hs, hx0s, hx1s⟩)
      obtain ⟨_, s₁, hs₁, hu₁s₁⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨_, s₂, hs₂, hu₂s₂⟩ := Finset.mem_filter.mp hu₂
      have heu₁ : Pi.single u₁ (1 : ℝ) ∈ S_lk := ⟨s₁, hs₁, hSingleMem hu₁s₁⟩
      have heu₂ : Pi.single u₂ (1 : ℝ) ∈ S_lk := ⟨s₂, hs₂, hSingleMem hu₂s₂⟩
      rcases isPreconnected_iff_subset_of_disjoint.mp hPreconn_Slk O₀ O₁ hOpen₀ hOpen₁ hCover hDisj
        with hSub₀ | hSub₁
      · obtain ⟨x, hx_mem⟩ := Set.mem_iUnion.mp (hSub₀ heu₂)
        obtain ⟨hxC, hx_pos⟩ := Set.mem_iUnion.mp hx_mem
        change 0 < (Pi.single u₂ (1 : ℝ) : Fin N → ℝ) x at hx_pos
        have hxu₂ : x = u₂ := by
          by_contra hne
          rw [Pi.single_eq_of_ne hne] at hx_pos
          linarith
        exact hxu₂ ▸ hxC
      · exfalso
        obtain ⟨x, hx_mem⟩ := Set.mem_iUnion.mp (hSub₁ heu₁)
        obtain ⟨hxnC, hx_pos⟩ := Set.mem_iUnion.mp hx_mem
        change 0 < (Pi.single u₁ (1 : ℝ) : Fin N → ℝ) x at hx_pos
        have hxu₁ : x = u₁ := by
          by_contra hne
          rw [Pi.single_eq_of_ne hne] at hx_pos
          linarith
        exact hxnC (hxu₁ ▸ Relation.ReflTransGen.refl)

  
  
  
  have hDeg2 : ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro u hu
    obtain ⟨_, s_u, hs_u, hus_u⟩ := Finset.mem_filter.mp hu
    have heu_Slk : Pi.single u (1 : ℝ) ∈ S_lk := ⟨s_u, hs_u, hSingleMem hus_u⟩
    let P_u : ℝ × ℝ := Ψ (Pi.single u (1 : ℝ))
    have hμPu_pos : 0 < μ P_u := hμΨ_pos _ heu_Slk
    let D_u : ℝ := P_u.1 ^ 2 + P_u.2 ^ 2
    have hDu_pos : 0 < D_u := by
      have hnn : 0 ≤ D_u := by dsimp only [D_u]; positivity
      rcases lt_or_eq_of_le hnn with hpos | hzero
      · exact hpos
      · exfalso
        dsimp only [D_u] at hzero
        have hp1 : P_u.1 = 0 := by nlinarith
        have hp2 : P_u.2 = 0 := by nlinarith
        have hPu0 : P_u = (0, 0) := Prod.ext hp1 hp2
        have hμ0 : μ P_u = 0 := by rw [hPu0]; simp [μ]
        linarith
    let N_u : ℝ × ℝ := (-P_u.2, P_u.1)
    let α : ℝ × ℝ → ℝ := fun p => P_u.1 * p.1 + P_u.2 * p.2
    let β : ℝ × ℝ → ℝ := fun p => -P_u.2 * p.1 + P_u.1 * p.2

    have hDecomp : ∀ p : ℝ × ℝ, α p • P_u + β p • N_u = D_u • p := by
      intro p
      ext <;> dsimp only [α, β, N_u, D_u, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

    have hEq_of_αβ : ∀ {p q : ℝ × ℝ}, α p = α q → β p = β q → p = q := by
      intro p q hα hβ
      have hD : D_u • p = D_u • q := by
        rw [← hDecomp p, ← hDecomp q, hα, hβ]
      calc p = D_u⁻¹ • (D_u • p) := by
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hDu_pos), one_smul]
        _ = D_u⁻¹ • (D_u • q) := by rw [hD]
        _ = q := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hDu_pos), one_smul]

    
    have hEdgePair : ∀ {s : Finset (Fin N)}, s ∈ lkEdges → u ∈ s →
        ∃ w : Fin N, w ≠ u ∧ s = {u, w} := by
      intro s hs hus
      have hc1 : (s.erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hus, hlk_card s hs]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
      have hwu : w ≠ u := by
        intro heq
        have hmem : u ∈ s.erase u := by rw [hw, heq]; simp
        exact (Finset.mem_erase.mp hmem).1 rfl
      refine ⟨w, hwu, ?_⟩
      calc s = insert u (s.erase u) := (Finset.insert_erase hus).symm
        _ = {u, w} := by rw [hw]

    have hPairCarrier : ∀ {w : Fin N}, w ≠ u →
        ∀ {z : Fin N → ℝ}, z ∈ zhSimplexCarrier N {u, w} →
        z w ∈ Set.Icc (0 : ℝ) 1 ∧
        z = (1 - z w) • Pi.single u (1 : ℝ) + z w • Pi.single w (1 : ℝ) := by
      intro w hwu z hz
      have hsum_uw : z u + z w = 1 := by
        have hsub : ∑ i ∈ ({u, w} : Finset (Fin N)), z i = ∑ i : Fin N, z i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz.2.2 i hi)
        rw [Finset.sum_pair hwu.symm, hz.2.1] at hsub
        exact hsub
      refine ⟨⟨hz.1 w, by linarith [hz.1 u]⟩, ?_⟩
      ext i
      by_cases hiu : i = u
      · subst hiu
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hwu.symm]
        linarith
      · by_cases hiw : i = w
        · subst hiw
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            Pi.single_eq_of_ne hwu]
          ring
        · have hins : i ∉ ({u, w} : Finset (Fin N)) := by simp [hiu, hiw]
          simp only [hz.2.2 i hins, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne hiu, Pi.single_eq_of_ne hiw, mul_zero, add_zero]

    
    have hFactA : ∀ {s : Finset (Fin N)} {w : Fin N},
        s ∈ lkEdges → w ≠ u → s = {u, w} →
        β (Ψ (Pi.single w (1 : ℝ))) ≠ 0 := by
      intro s w hs hwu hsuw hβ0
      have hus : u ∈ s := by rw [hsuw]; simp
      have hws : w ∈ s := by rw [hsuw]; simp
      have hew_Slk : Pi.single w (1 : ℝ) ∈ S_lk := ⟨s, hs, hSingleMem hws⟩
      let P_w : ℝ × ℝ := Ψ (Pi.single w (1 : ℝ))
      let lam : ℝ := α P_w / D_u
      have hPw_eq : P_w = lam • P_u := by
        apply hEq_of_αβ
        · calc α P_w = lam * D_u := by
                dsimp only [lam]; exact (div_mul_cancel₀ _ (ne_of_gt hDu_pos)).symm
            _ = α (lam • P_u) := by
                dsimp only [α, D_u, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        · have hβ_rhs : β (lam • P_u) = 0 := by
            dsimp only [β, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
          rw [hβ0, hβ_rhs]
      rcases le_or_gt lam 0 with hlam_le | hlam_pos
      · have h1lam : 1 ≤ 1 - lam := by linarith
        have h1lam_pos : 0 < 1 - lam := by linarith
        let t : ℝ := (1 - lam)⁻¹
        have ht0 : 0 ≤ t := inv_nonneg.mpr (le_of_lt h1lam_pos)
        have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ h1lam
        let z_t : Fin N → ℝ := (1 - t) • Pi.single u (1 : ℝ) + t • Pi.single w (1 : ℝ)
        have hzt_Slk : z_t ∈ S_lk :=
          ⟨s, hs, hComboMem (hSingleMem hus) (hSingleMem hws) (by linarith) ht0 (by ring)⟩
        have hΨzt : Ψ z_t = (0, 0) := by
          dsimp only [z_t]
          rw [hAffSeg s hs u hus w hws t ⟨ht0, ht1⟩]
          change (1 - t) • P_u + t • P_w = (0, 0)
          rw [hPw_eq, smul_smul, ← add_smul]
          have hcoef : (1 - t) + t * lam = 0 := by
            dsimp only [t]
            field_simp [ne_of_gt h1lam_pos]
            ring
          rw [hcoef, zero_smul]; rfl
        have hμ_pos : 0 < μ (Ψ z_t) := hμΨ_pos z_t hzt_Slk
        rw [hΨzt] at hμ_pos
        simp [μ] at hμ_pos
      · have hπ_eq : π_sq P_w = π_sq P_u := by
          rw [hPw_eq, hπ_smul hlam_pos hμPu_pos]
        have hew_eq_eu : (Pi.single w (1 : ℝ) : Fin N → ℝ) = Pi.single u (1 : ℝ) := by
          calc (Pi.single w (1 : ℝ) : Fin N → ℝ) = θ_inv (π_sq P_w) := (hLeft_θinv _ hew_Slk).symm
            _ = θ_inv (π_sq P_u) := by rw [hπ_eq]
            _ = Pi.single u (1 : ℝ) := hLeft_θinv _ heu_Slk
        have h01 : (0 : ℝ) = 1 := by
          have hval := congr_fun hew_eq_eu u
          rw [Pi.single_eq_of_ne hwu.symm, Pi.single_eq_same] at hval
          exact hval
        linarith

    
    have hFactB : ∀ {ε : ℝ}, (ε = 1 ∨ ε = -1) →
        ∀ {s₁ s₂ : Finset (Fin N)} {w₁ w₂ : Fin N},
          s₁ ∈ lkEdges → w₁ ≠ u → s₁ = {u, w₁} → 0 < ε * β (Ψ (Pi.single w₁ (1 : ℝ))) →
          s₂ ∈ lkEdges → w₂ ≠ u → s₂ = {u, w₂} → 0 < ε * β (Ψ (Pi.single w₂ (1 : ℝ))) →
          s₁ = s₂ := by
      intro ε hε s₁ s₂ w₁ w₂ hs₁ hw₁u hs₁_eq hb₁ hs₂ hw₂u hs₂_eq hb₂
      have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      let P₁ : ℝ × ℝ := Ψ (Pi.single w₁ (1 : ℝ))
      let P₂ : ℝ × ℝ := Ψ (Pi.single w₂ (1 : ℝ))
      let b₁ : ℝ := ε * β P₁
      let b₂ : ℝ := ε * β P₂
      let a₁ : ℝ := α P₁ - D_u
      let a₂ : ℝ := α P₂ - D_u
      let denom : ℝ := 4 * (|a₁| + |a₂| + D_u + 1)
      have hdenom_pos : 0 < denom := by
        dsimp only [denom]
        linarith [abs_nonneg a₁, abs_nonneg a₂]
      let η : ℝ := min b₁ b₂ / denom
      have hmin_pos : 0 < min b₁ b₂ := lt_min hb₁ hb₂
      have hη_pos : 0 < η := div_pos hmin_pos hdenom_pos
      have hη_denom : η * denom = min b₁ b₂ := div_mul_cancel₀ _ (ne_of_gt hdenom_pos)
      let R_ε : ℝ × ℝ := P_u + (ε * η) • N_u
      have hα_R : α R_ε = D_u := by
        dsimp only [α, R_ε, N_u, D_u, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hβ_R : β R_ε = ε * η * D_u := by
        dsimp only [β, R_ε, N_u, D_u, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hμR_pos : 0 < μ R_ε := by
        apply hμ_pos_of_ne
        intro hR0
        have hα0 : α R_ε = 0 := by rw [hR0]; simp [α]
        linarith

      have hRayHit : ∀ {s : Finset (Fin N)} {w : Fin N},
          s ∈ lkEdges → s = {u, w} →
          let P := Ψ (Pi.single w (1 : ℝ))
          let b := ε * β P
          let a := α P - D_u
          0 < b → |a| + D_u ≤ denom / 2 → b ≥ min b₁ b₂ →
          ∃ t : ℝ, 0 < t ∧
            (1 - t) • Pi.single u (1 : ℝ) + t • Pi.single w (1 : ℝ) = θ_inv (π_sq R_ε) := by
        intro s w hs hs_eq P b a hb_pos ha_le hb_ge
        have hus : u ∈ s := by rw [hs_eq]; simp
        have hws : w ∈ s := by rw [hs_eq]; simp
        have hη_prod : η * |a| + η * D_u ≤ min b₁ b₂ / 2 := by
          have hm := mul_le_mul_of_nonneg_left ha_le (le_of_lt hη_pos)
          rw [mul_add] at hm
          linarith
        have hηDu_pos : 0 < η * D_u := mul_pos hη_pos hDu_pos
        have hη_a : η * a ≤ η * |a| :=
          mul_le_mul_of_nonneg_left (le_abs_self a) (le_of_lt hη_pos)
        have hden : 0 < b - η * a := by linarith
        have ht_num_lt : η * D_u < b - η * a := by linarith
        let t : ℝ := (η * D_u) / (b - η * a)
        let c : ℝ := b / (b - η * a)
        have ht_pos : 0 < t := div_pos (mul_pos hη_pos hDu_pos) hden
        have ht_lt_one : t < 1 := (div_lt_one hden).mpr ht_num_lt
        have hc_pos : 0 < c := div_pos hb_pos hden
        let z : Fin N → ℝ := (1 - t) • Pi.single u (1 : ℝ) + t • Pi.single w (1 : ℝ)
        have hz_Slk : z ∈ S_lk :=
          ⟨s, hs, hComboMem (hSingleMem hus) (hSingleMem hws)
            (by linarith) (le_of_lt ht_pos) (by ring)⟩
        have hΨz_aff : Ψ z = (1 - t) • P_u + t • P :=
          hAffSeg s hs u hus w hws t ⟨le_of_lt ht_pos, le_of_lt ht_lt_one⟩
        have hβP : β P = ε * b := by
          dsimp only [b]; rw [← mul_assoc, hε_sq, one_mul]
        have hαP : α P = D_u + a := by dsimp only [a]; ring
        have hΨz_eq : Ψ z = c • R_ε := by
          apply hEq_of_αβ
          · have hα_lhs : α (Ψ z) = (1 - t) * D_u + t * (D_u + a) := by
              rw [hΨz_aff]
              have h1 : α ((1 - t) • P_u + t • P) = (1 - t) * α P_u + t * α P := by
                dsimp only [α, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                ring
              have hαPu : α P_u = D_u := by dsimp only [α, D_u]; ring
              rw [h1, hαPu, hαP]
            have hα_rhs : α (c • R_ε) = c * D_u := by
              have h2 : α (c • R_ε) = c * α R_ε := by
                dsimp only [α, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
              rw [h2, hα_R]
            rw [hα_lhs, hα_rhs]
            dsimp only [t, c]
            field_simp [ne_of_gt hden]
            ring
          · have hβ_lhs : β (Ψ z) = t * (ε * b) := by
              rw [hΨz_aff]
              have h1 : β ((1 - t) • P_u + t • P) = (1 - t) * β P_u + t * β P := by
                dsimp only [β, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                ring
              have hβPu : β P_u = 0 := by dsimp only [β]; ring
              rw [h1, hβPu, hβP]; ring
            have hβ_rhs : β (c • R_ε) = c * (ε * η * D_u) := by
              have h2 : β (c • R_ε) = c * β R_ε := by
                dsimp only [β, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
              rw [h2, hβ_R]
            rw [hβ_lhs, hβ_rhs]
            dsimp only [t, c]
            field_simp [ne_of_gt hden]
        refine ⟨t, ht_pos, ?_⟩
        calc z = θ_inv (π_sq (Ψ z)) := (hLeft_θinv z hz_Slk).symm
          _ = θ_inv (π_sq (c • R_ε)) := by rw [hΨz_eq]
          _ = θ_inv (π_sq R_ε) := by rw [hπ_smul hc_pos hμR_pos]

      obtain ⟨t₁, ht₁_pos, hz₁_eq⟩ := hRayHit hs₁ hs₁_eq hb₁
        (by dsimp only [denom]; linarith [abs_nonneg a₂]) (min_le_left b₁ b₂)
      obtain ⟨t₂, _, hz₂_eq⟩ := hRayHit hs₂ hs₂_eq hb₂
        (by dsimp only [denom]; linarith [abs_nonneg a₁]) (min_le_right b₁ b₂)
      have hz_eq := hz₁_eq.trans hz₂_eq.symm
      have hw_eq : w₁ = w₂ := by
        by_contra hne
        have heval := congr_fun hz_eq w₁
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hw₁u, Pi.single_eq_of_ne hne] at heval
        linarith
      rw [hs₁_eq, hs₂_eq, hw_eq]

    
    have hFactC : ∀ {ε : ℝ}, (ε = 1 ∨ ε = -1) →
        ∃ (s : Finset (Fin N)) (w : Fin N),
          s ∈ lkEdges ∧ w ≠ u ∧ s = {u, w} ∧ 0 < ε * β (Ψ (Pi.single w (1 : ℝ))) := by
      intro ε hε
      have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      let g_raw : ℝ → ℝ × ℝ := fun η => P_u + (ε * η) • N_u
      have hμ_graw : ∀ η : ℝ, 0 < μ (g_raw η) := by
        intro η
        apply hμ_pos_of_ne
        intro hg0
        have hα_g : α (g_raw η) = D_u := by
          dsimp only [α, g_raw, N_u, D_u, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        have hα0 : α (g_raw η) = 0 := by rw [hg0]; simp [α]
        linarith
      let γ : ℝ → ℝ × ℝ := fun η => π_sq (g_raw η)
      have hMaps_γ : ∀ η : ℝ, γ η ∈ Q_bdry := fun η => hπ_mem (hμ_graw η)
      have hCont_graw : Continuous g_raw :=
        continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
      have hCont_γ : Continuous γ :=
        ((hCont_μ.comp hCont_graw).inv₀ (fun η => ne_of_gt (hμ_graw η))).smul hCont_graw
      let φ : ℝ → ℝ := fun η => θ_inv (γ η) u
      have hCont_φ : Continuous φ :=
        (continuous_apply u).comp (hCont_θinv.comp_continuous hCont_γ hMaps_γ)
      have hφ0 : φ 0 = 1 := by
        dsimp only [φ, γ, g_raw]
        simp only [mul_zero, zero_smul, add_zero]
        rw [hLeft_θinv _ heu_Slk, Pi.single_eq_same]
      have hOpen_U : IsOpen {η : ℝ | 0 < φ η} := isOpen_lt continuous_const hCont_φ
      have h0_in_U : (0 : ℝ) ∈ {η : ℝ | 0 < φ η} := by
        simp only [Set.mem_ofPred_eq, hφ0]; norm_num
      obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_U 0 h0_in_U
      let η₀ : ℝ := δ / 2
      have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; linarith
      have hη₀_in : η₀ ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη₀_pos]
        dsimp only [η₀]; linarith
      have hφ_η0 : 0 < φ η₀ := hBall hη₀_in
      let z : Fin N → ℝ := θ_inv (γ η₀)
      have hz_Slk : z ∈ S_lk := hMaps_θinv (hMaps_γ η₀)
      obtain ⟨s, hs, hzs⟩ := hz_Slk
      have hus : u ∈ s := by
        by_contra hnus
        have hzu0 : z u = 0 := hzs.2.2 u hnus
        change 0 < z u at hφ_η0
        linarith
      obtain ⟨w, hwu, hs_eq⟩ := hEdgePair hs hus
      have hws : w ∈ s := by rw [hs_eq]; simp
      have hzs_pair : z ∈ zhSimplexCarrier N {u, w} := hs_eq ▸ hzs
      obtain ⟨hlam_Icc, hz_decomp⟩ := hPairCarrier hwu hzs_pair
      let lam : ℝ := z w
      have hΨz_aff : Ψ z = (1 - lam) • P_u + lam • Ψ (Pi.single w (1 : ℝ)) := by
        rw [hz_decomp]
        exact hAffSeg s hs u hus w hws lam hlam_Icc
      have hβ_lhs : β (Ψ z) = lam * β (Ψ (Pi.single w (1 : ℝ))) := by
        rw [hΨz_aff]
        dsimp only [β, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hRight_z : π_sq (Ψ z) = γ η₀ := hRight_θinv (γ η₀) (hMaps_γ η₀)
      have hmz_pos : 0 < μ (Ψ z) := hμΨ_pos z ⟨s, hs, hzs⟩
      have hmr_pos : 0 < μ (g_raw η₀) := hμ_graw η₀
      let c_ray : ℝ := μ (Ψ z) / μ (g_raw η₀)
      have hc_ray_pos : 0 < c_ray := div_pos hmz_pos hmr_pos
      have hΨz_ray : Ψ z = c_ray • g_raw η₀ := by
        dsimp only [γ, π_sq] at hRight_z
        calc Ψ z = μ (Ψ z) • ((μ (Ψ z))⁻¹ • Ψ z) := by
              rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hmz_pos), one_smul]
          _ = μ (Ψ z) • ((μ (g_raw η₀))⁻¹ • g_raw η₀) := by rw [hRight_z]
          _ = c_ray • g_raw η₀ := by rw [smul_smul]; dsimp only [c_ray]; rw [div_eq_mul_inv]
      have hβ_rhs : β (Ψ z) = c_ray * (ε * η₀ * D_u) := by
        rw [hΨz_ray]
        dsimp only [β, g_raw, N_u, D_u, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hprod_pos : 0 < lam * (ε * β (Ψ (Pi.single w (1 : ℝ)))) := by
        have heq_ε : lam * (ε * β (Ψ (Pi.single w (1 : ℝ)))) = c_ray * η₀ * D_u := by
          calc lam * (ε * β (Ψ (Pi.single w (1 : ℝ))))
              = ε * (lam * β (Ψ (Pi.single w (1 : ℝ)))) := by ring
            _ = ε * (c_ray * (ε * η₀ * D_u)) := by rw [← hβ_lhs, hβ_rhs]
            _ = (ε * ε) * (c_ray * η₀ * D_u) := by ring
            _ = c_ray * η₀ * D_u := by rw [hε_sq, one_mul]
        rw [heq_ε]
        exact mul_pos (mul_pos hc_ray_pos hη₀_pos) hDu_pos
      have hb_pos : 0 < ε * β (Ψ (Pi.single w (1 : ℝ))) := by
        by_contra hle
        have hnp : lam * (ε * β (Ψ (Pi.single w (1 : ℝ)))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hlam_Icc.1 (not_lt.mp hle)
        linarith
      exact ⟨s, w, hs, hwu, hs_eq, hb_pos⟩

    
    obtain ⟨s_pos, w_pos, hs_pos, hw_pos, hs_pos_eq, hb_pos⟩ := hFactC (Or.inl rfl)
    obtain ⟨s_neg, w_neg, hs_neg, hw_neg, hs_neg_eq, hb_neg⟩ := hFactC (Or.inr rfl)
    have hs_ne : s_pos ≠ s_neg := by
      intro heq
      have hmem : w_pos ∈ ({u, w_neg} : Finset (Fin N)) := by
        rw [← hs_neg_eq, ← heq, hs_pos_eq]; simp
      rcases Finset.mem_insert.mp hmem with hwu | hw_eq
      · exact hw_pos hwu
      · rw [Finset.mem_singleton.mp hw_eq] at hb_pos
        linarith
    let M : List (Finset (Fin N)) := lkEdges.filter (fun s => decide (u ∈ s))
    have hM_nodup : M.Nodup := hlk_nodup.filter _
    have hM_finset : M.toFinset = ({s_pos, s_neg} : Finset (Finset (Fin N))) := by
      ext s
      simp only [M, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hus⟩
        obtain ⟨w, hwu, hs_eq⟩ := hEdgePair hs hus
        have hβ_ne : β (Ψ (Pi.single w (1 : ℝ))) ≠ 0 := hFactA hs hwu hs_eq
        rcases lt_trichotomy (β (Ψ (Pi.single w (1 : ℝ)))) 0 with hlt | hzero | hgt
        · right
          exact hFactB (Or.inr rfl) hs hwu hs_eq (by linarith) hs_neg hw_neg hs_neg_eq hb_neg
        · exact absurd hzero hβ_ne
        · left
          exact hFactB (Or.inl rfl) hs hwu hs_eq (by linarith) hs_pos hw_pos hs_pos_eq hb_pos
      · rintro (rfl | rfl)
        · exact ⟨hs_pos, by rw [hs_pos_eq]; simp⟩
        · exact ⟨hs_neg, by rw [hs_neg_eq]; simp⟩
    calc M.length = M.toFinset.card := (List.toFinset_card_of_nodup hM_nodup).symm
      _ = ({s_pos, s_neg} : Finset (Finset (Fin N))).card := by rw [hM_finset]
      _ = 2 := Finset.card_pair hs_ne

  exact ⟨hConn, hDeg2⟩

