import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part18

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem indexed_mesh_star_clopen_injective_and_conforming : ∀ (hWind : WindingEngineSpec)
      (K : ℕ) (V : Fin K → ℝ × ℝ) (σ : ℤ) (Q_sub : List (ℝ × ℝ))
      (bdryIdx : ℕ → Fin K)
      (tris : List (Fin K × Fin K × Fin K))
      (intEdges : List (Fin K × Fin K)),
      (σ = 1 ∨ σ = -1) →
      IsSimplePoly2D Q_sub →
      tris.Nodup →
      (∀ τ ∈ tris, 0 < (σ : ℝ) * det2D (V τ.2.1 - V τ.1) (V τ.2.2 - V τ.1)) →
      (∀ α : Fin K, ∃ τ ∈ tris, α = τ.1 ∨ α = τ.2.1 ∨ α = τ.2.2) →
      (∀ r : Fin Q_sub.length, V (bdryIdx r.val) = Q_sub[r.val]'r.isLt) →
      (let dirEdges := tris.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
       let bdryEdges := (List.range Q_sub.length).map (fun r =>
         (bdryIdx r, bdryIdx ((r + 1) % Q_sub.length)))
       dirEdges.Nodup ∧ dirEdges.Perm (bdryEdges ++ intEdges ++ intEdges.map Prod.swap)) →
      (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q_sub → (wRay Q_sub x = 0 ∨ wRay Q_sub x = σ)) →
      (∀ r : Fin Q_sub.length, ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1,
        let a := Q_sub[r.val]'r.isLt
        let b := Q_sub[(r.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))
        let p₀ := (1 - s₀) • a + s₀ • b
        let nL := (-(b.2 - a.2), b.1 - a.1)
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
          p₀ + η • nL ∉ polyEdgeSet2D Q_sub ∧
          p₀ - η • nL ∉ polyEdgeSet2D Q_sub ∧
          wRay Q_sub (p₀ + η • nL) - wRay Q_sub (p₀ - η • nL) = 1) →
      (∀ τ ∈ tris, triInt2D (V τ.1, V τ.2.1, V τ.2.2) ⊆ jordanInt2D Q_sub) →
      List.Pairwise (fun τ₁ τ₂ =>
        Disjoint (triInt2D (V τ₁.1, V τ₁.2.1, V τ₁.2.2))
                 (triInt2D (V τ₂.1, V τ₂.2.1, V τ₂.2.2))) tris →
      Function.Injective V ∧
      (∀ τ₁ ∈ tris, ∀ τ₂ ∈ tris,
        triHull2D (V τ₁.1, V τ₁.2.1, V τ₁.2.2) ∩ triHull2D (V τ₂.1, V τ₂.2.1, V τ₂.2.2) =
          convexHull ℝ (V '' (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}))) :=
by
  classical
  intro hWind K V σ Q_sub bdryIdx tris intEdges hσ hSimple _hTrisNodup hDet hVertInc hBdry hEdges
    hWRay hJumpOpen hIntSub hPW
  have hσ_ne_zero : σ ≠ 0 := by
    rcases hσ with rfl | rfl <;> decide

  
  
  
  have hNearAvoid : ∀ (c r : ℝ), 0 < r → ∀ (S : Finset ℝ),
      ∃ t : ℝ, |t - c| < r ∧ t ∉ S := by
    intro c r hr S
    let N : ℕ := S.card
    have hDenPos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hDenNe : (N : ℝ) + 2 ≠ 0 := ne_of_gt hDenPos
    let f : ℕ → ℝ := fun k => c + ((k : ℝ) + 1) / ((N : ℝ) + 2) * r
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      dsimp only [f] at heq
      have h1 : ((k₁ : ℝ) + 1) / ((N : ℝ) + 2) * r = ((k₂ : ℝ) + 1) / ((N : ℝ) + 2) * r := by
        linarith
      have h2 : ((k₁ : ℝ) + 1) / ((N : ℝ) + 2) = ((k₂ : ℝ) + 1) / ((N : ℝ) + 2) :=
        mul_right_cancel₀ (ne_of_gt hr) h1
      have h3 : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 := by
        have hm := congrArg (· * ((N : ℝ) + 2)) h2
        rwa [div_mul_cancel₀ _ hDenNe, div_mul_cancel₀ _ hDenNe] at hm
      have h4 : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
      exact Nat.cast_injective h4
    let cand : Finset ℝ := (Finset.range (N + 1)).image f
    have hcard : S.card < cand.card := by
      dsimp only [cand, N]
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
      omega
    obtain ⟨t, ht_cand, ht_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    rcases Finset.mem_image.mp ht_cand with ⟨k, hk_range, rfl⟩
    have hk_lt : k < N + 1 := Finset.mem_range.mp hk_range
    have hk_r : (k : ℝ) + 1 < (N : ℝ) + 2 := by exact_mod_cast Nat.succ_lt_succ hk_lt
    have hfrac_pos : 0 < ((k : ℝ) + 1) / ((N : ℝ) + 2) := div_pos (by positivity) hDenPos
    have hfrac_lt1 : ((k : ℝ) + 1) / ((N : ℝ) + 2) < 1 := (div_lt_one hDenPos).mpr hk_r
    have hprod_pos : 0 < ((k : ℝ) + 1) / ((N : ℝ) + 2) * r := mul_pos hfrac_pos hr
    have hprod_lt : ((k : ℝ) + 1) / ((N : ℝ) + 2) * r < r := by nlinarith
    refine ⟨f k, ?_, ht_notMem⟩
    dsimp only [f]
    rw [add_sub_cancel_left, abs_of_pos hprod_pos]
    exact hprod_lt

  have hSegAvoid : ∀ (p₀ : ℝ × ℝ) (ρ : ℝ), 0 < ρ →
      ∀ (segs : List ((ℝ × ℝ) × (ℝ × ℝ))),
        ∃ p : ℝ × ℝ, dist p p₀ < ρ ∧ ∀ e ∈ segs, p ∉ segment ℝ e.1 e.2 := by
    intro p₀ ρ hρ segs
    obtain ⟨y, hy_dist, hy_notMem⟩ :=
      hNearAvoid p₀.2 ρ hρ ((segs.map (fun e => e.1.2)).toFinset)
    let forbidX : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
      fun e => e.1.1 + ((y - e.1.2) / (e.2.2 - e.1.2)) * (e.2.1 - e.1.1)
    obtain ⟨x, hx_dist, hx_notMem⟩ :=
      hNearAvoid p₀.1 ρ hρ ((segs.map forbidX).toFinset)
    refine ⟨(x, y), ?_, ?_⟩
    · rw [dist_eq_norm, Prod.norm_def]
      dsimp only [Prod.fst_sub, Prod.snd_sub]
      simp only [Real.norm_eq_abs]
      exact max_lt hx_dist hy_dist
    · intro e he hmem
      rcases hmem with ⟨u, v, _, _, huv, hp_eq⟩
      have hx_eq : u * e.1.1 + v * e.2.1 = x := congrArg Prod.fst hp_eq
      have hy_eq : u * e.1.2 + v * e.2.2 = y := congrArg Prod.snd hp_eq
      have hu_eq : u = 1 - v := by linarith
      rw [hu_eq] at hx_eq hy_eq
      by_cases hdy : e.2.2 - e.1.2 = 0
      · have he2 : e.2.2 = e.1.2 := sub_eq_zero.mp hdy
        rw [he2] at hy_eq
        have hy_val : y = e.1.2 := by
          calc y = (1 - v) * e.1.2 + v * e.1.2 := hy_eq.symm
            _ = e.1.2 := by ring
        apply hy_notMem
        rw [List.mem_toFinset]
        exact List.mem_map.mpr ⟨e, he, hy_val.symm⟩
      · have hv_eq : v = (y - e.1.2) / (e.2.2 - e.1.2) := by
          have hv_mul : v * (e.2.2 - e.1.2) = y - e.1.2 := by
            calc v * (e.2.2 - e.1.2) = ((1 - v) * e.1.2 + v * e.2.2) - e.1.2 := by ring
              _ = y - e.1.2 := by rw [hy_eq]
          rw [← hv_mul, mul_div_cancel_right₀ v hdy]
        have hx_val : x = forbidX e := by
          dsimp only [forbidX]
          rw [← hv_eq]
          calc x = (1 - v) * e.1.1 + v * e.2.1 := hx_eq.symm
            _ = e.1.1 + v * (e.2.1 - e.1.1) := by ring
        apply hx_notMem
        rw [List.mem_toFinset]
        exact List.mem_map.mpr ⟨e, he, hx_val.symm⟩

  
  
  
  have hTriTool : ∀ (A B C : ℝ × ℝ),
      0 < (σ : ℝ) * det2D (B - A) (C - A) →
      IsClosed (triHull2D (A, B, C)) ∧
      IsOpen (triInt2D (A, B, C)) ∧
      (∀ q ∈ triHull2D (A, B, C), ∀ r : ℝ, 0 < r →
        ∃ z ∈ Metric.ball q r, z ∈ triInt2D (A, B, C)) ∧
      (∀ q ∈ triHull2D (A, B, C),
        q ∈ triInt2D (A, B, C) ∨ q = A ∨ q = B ∨ q = C ∨
        q ∈ openSegment ℝ A B ∨ q ∈ openSegment ℝ B C ∨ q ∈ openSegment ℝ C A) ∧
      (∃ ρ_A : ℝ, 0 < ρ_A ∧ ∀ q ∈ Metric.ball A ρ_A ∩ triHull2D (A, B, C),
        q = A ∨ q ∈ triInt2D (A, B, C) ∨ q ∈ openSegment ℝ A B ∨ q ∈ openSegment ℝ A C) ∧
      (∀ q ∈ openSegment ℝ A B, ∃ ε_q : ℝ, 0 < ε_q ∧ ∀ z ∈ Metric.ball q ε_q,
        (0 < (σ : ℝ) * det2D (B - A) (z - A) → z ∈ triInt2D (A, B, C)) ∧
        (det2D (B - A) (z - A) = 0 → z ∈ openSegment ℝ A B)) := by
    intro A B C hDetABC
    let D : ℝ := det2D (B - A) (C - A)
    have hD_ne : D ≠ 0 := by
      intro h0
      have : (σ : ℝ) * D = 0 := by rw [h0, mul_zero]
      linarith
    have hAB_ne : A ≠ B := by
      intro hEq
      apply hD_ne
      dsimp only [D, det2D]
      rw [hEq, sub_self]
      simp
    let b₁ : ℝ × ℝ → ℝ := fun z => det2D (z - A) (C - A) / D
    let b₂ : ℝ × ℝ → ℝ := fun z => det2D (B - A) (z - A) / D
    let b₀ : ℝ × ℝ → ℝ := fun z => 1 - b₁ z - b₂ z
    have hb₁_cont : Continuous b₁ := by
      dsimp only [b₁, det2D]
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D
    have hb₂_cont : Continuous b₂ := by
      dsimp only [b₂, det2D]
      exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const D
    have hb₀_cont : Continuous b₀ := (continuous_const.sub hb₁_cont).sub hb₂_cont
    have hRecon : ∀ z : ℝ × ℝ, b₀ z • A + b₁ z • B + b₂ z • C = z := by
      intro z
      have hb1_mul : b₁ z * D = det2D (z - A) (C - A) := div_mul_cancel₀ _ hD_ne
      have hb2_mul : b₂ z * D = det2D (B - A) (z - A) := div_mul_cancel₀ _ hD_ne
      have hb0_mul : b₀ z * D = D - det2D (z - A) (C - A) - det2D (B - A) (z - A) := by
        dsimp only [b₀]; rw [sub_mul, sub_mul, one_mul, hb1_mul, hb2_mul]
      ext
      · apply mul_right_cancel₀ hD_ne
        dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        calc (b₀ z * A.1 + b₁ z * B.1 + b₂ z * C.1) * D
            = (b₀ z * D) * A.1 + (b₁ z * D) * B.1 + (b₂ z * D) * C.1 := by ring
          _ = z.1 * D := by
              rw [hb0_mul, hb1_mul, hb2_mul]
              dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      · apply mul_right_cancel₀ hD_ne
        dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        calc (b₀ z * A.2 + b₁ z * B.2 + b₂ z * C.2) * D
            = (b₀ z * D) * A.2 + (b₁ z * D) * B.2 + (b₂ z * D) * C.2 := by ring
          _ = z.2 * D := by
              rw [hb0_mul, hb1_mul, hb2_mul]
              dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
    have hUniq : ∀ (z : ℝ × ℝ) (c₀ c₁ c₂ : ℝ),
        c₀ + c₁ + c₂ = 1 → c₀ • A + c₁ • B + c₂ • C = z →
        c₀ = b₀ z ∧ c₁ = b₁ z ∧ c₂ = b₂ z := by
      intro z c₀ c₁ c₂ hsum hz
      have hc₀_eq : c₀ = 1 - c₁ - c₂ := by linarith
      have hd1 : det2D (z - A) (C - A) = c₁ * D := by
        rw [← hz, hc₀_eq]
        dsimp only [D, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      have hd2 : det2D (B - A) (z - A) = c₂ * D := by
        rw [← hz, hc₀_eq]
        dsimp only [D, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      have hb1_eq : c₁ = b₁ z := by
        dsimp only [b₁]; rw [hd1, mul_div_cancel_right₀ c₁ hD_ne]
      have hb2_eq : c₂ = b₂ z := by
        dsimp only [b₂]; rw [hd2, mul_div_cancel_right₀ c₂ hD_ne]
      exact ⟨by dsimp only [b₀]; linarith, hb1_eq, hb2_eq⟩
    have hbA : b₀ A = 1 ∧ b₁ A = 0 ∧ b₂ A = 0 := by
      obtain ⟨h0, h1, h2⟩ := hUniq A 1 0 0 (by ring) (by simp)
      exact ⟨h0.symm, h1.symm, h2.symm⟩
    have hbB : b₀ B = 0 ∧ b₁ B = 1 ∧ b₂ B = 0 := by
      obtain ⟨h0, h1, h2⟩ := hUniq B 0 1 0 (by ring) (by simp)
      exact ⟨h0.symm, h1.symm, h2.symm⟩
    have hbC : b₀ C = 0 ∧ b₁ C = 0 ∧ b₂ C = 1 := by
      obtain ⟨h0, h1, h2⟩ := hUniq C 0 0 1 (by ring) (by simp)
      exact ⟨h0.symm, h1.symm, h2.symm⟩
    have hAff : ∀ (x y : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        b₀ (u • x + v • y) = u * b₀ x + v * b₀ y ∧
        b₁ (u • x + v • y) = u * b₁ x + v * b₁ y ∧
        b₂ (u • x + v • y) = u * b₂ x + v * b₂ y := by
      intro x y u v huv
      have hcomb : (u * b₀ x + v * b₀ y) • A + (u * b₁ x + v * b₁ y) • B +
          (u * b₂ x + v * b₂ y) • C = u • x + v • y := by
        calc (u * b₀ x + v * b₀ y) • A + (u * b₁ x + v * b₁ y) • B +
              (u * b₂ x + v * b₂ y) • C
            = u • (b₀ x • A + b₁ x • B + b₂ x • C) +
              v • (b₀ y • A + b₁ y • B + b₂ y • C) := by
              ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          _ = u • x + v • y := by rw [hRecon x, hRecon y]
      have hsum : (u * b₀ x + v * b₀ y) + (u * b₁ x + v * b₁ y) +
          (u * b₂ x + v * b₂ y) = 1 := by
        dsimp only [b₀]; linear_combination huv
      obtain ⟨h0, h1, h2⟩ := hUniq (u • x + v • y) _ _ _ hsum hcomb
      exact ⟨h0.symm, h1.symm, h2.symm⟩
    have hHullIff : ∀ z : ℝ × ℝ,
        z ∈ triHull2D (A, B, C) ↔ 0 ≤ b₀ z ∧ 0 ≤ b₁ z ∧ 0 ≤ b₂ z := by
      intro z
      constructor
      · intro hz
        let S : Set (ℝ × ℝ) := {w | 0 ≤ b₀ w ∧ 0 ≤ b₁ w ∧ 0 ≤ b₂ w}
        have hConvS : Convex ℝ S := by
          intro x hx y hy u v hu hv huv
          obtain ⟨ha0, ha1, ha2⟩ := hAff x y u v huv
          exact ⟨by rw [ha0]; exact add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1),
                 by rw [ha1]; exact add_nonneg (mul_nonneg hu hx.2.1) (mul_nonneg hv hy.2.1),
                 by rw [ha2]; exact add_nonneg (mul_nonneg hu hx.2.2) (mul_nonneg hv hy.2.2)⟩
        have hSubS : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
          intro w hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨by linarith [hbA.1], by linarith [hbA.2.1], by linarith [hbA.2.2]⟩
          · exact ⟨by linarith [hbB.1], by linarith [hbB.2.1], by linarith [hbB.2.2]⟩
          · exact ⟨by linarith [hbC.1], by linarith [hbC.2.1], by linarith [hbC.2.2]⟩
        exact convexHull_min hSubS hConvS hz
      · rintro ⟨h0, h1, h2⟩
        have hA_in : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        have hB_in : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        have hC_in : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
        have hConvH : Convex ℝ (triHull2D (A, B, C)) := convex_convexHull ℝ _
        rcases eq_or_lt_of_le (add_nonneg h1 h2) with hs0 | hs_pos
        · have hb1_0 : b₁ z = 0 := by linarith
          have hb2_0 : b₂ z = 0 := by linarith
          have hb0_1 : b₀ z = 1 := by dsimp only [b₀]; linarith
          have hzA : z = A := by
            rw [← hRecon z, hb0_1, hb1_0, hb2_0]; simp
          rwa [hzA]
        · let s : ℝ := b₁ z + b₂ z
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          let M : ℝ × ℝ := (b₁ z / s) • B + (b₂ z / s) • C
          have hM_in : M ∈ triHull2D (A, B, C) :=
            hConvH hB_in hC_in (div_nonneg h1 (le_of_lt hs_pos))
              (div_nonneg h2 (le_of_lt hs_pos)) (by rw [← add_div, div_self hs_ne])
          have hzM : b₀ z • A + s • M = z := by
            dsimp only [M]
            rw [smul_add, smul_smul, smul_smul,
              mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne, ← add_assoc]
            exact hRecon z
          rw [← hzM]
          exact hConvH hA_in hM_in h0 (le_of_lt hs_pos) (by dsimp only [b₀, s]; ring)
    have hSegAB : ∀ z : ℝ × ℝ, z ∈ segment ℝ A B ↔ 0 ≤ b₀ z ∧ 0 ≤ b₁ z ∧ b₂ z = 0 := by
      intro z; constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        obtain ⟨e0, e1, e2⟩ := hUniq (u • A + v • B) u v 0 (by linarith) (by simp)
        exact ⟨e0 ▸ hu, e1 ▸ hv, e2.symm⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨b₀ z, b₁ z, h0, h1, by dsimp only [b₀]; linarith, ?_⟩
        have hr := hRecon z; rw [h2, zero_smul, add_zero] at hr; exact hr
    have hSegBC : ∀ z : ℝ × ℝ, z ∈ segment ℝ B C ↔ b₀ z = 0 ∧ 0 ≤ b₁ z ∧ 0 ≤ b₂ z := by
      intro z; constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        obtain ⟨e0, e1, e2⟩ := hUniq (u • B + v • C) 0 u v (by linarith) (by simp)
        exact ⟨e0.symm, e1 ▸ hu, e2 ▸ hv⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨b₁ z, b₂ z, h1, h2, by dsimp only [b₀] at h0; linarith, ?_⟩
        have hr := hRecon z; rw [h0, zero_smul, zero_add] at hr; exact hr
    have hSegCA : ∀ z : ℝ × ℝ, z ∈ segment ℝ C A ↔ 0 ≤ b₀ z ∧ b₁ z = 0 ∧ 0 ≤ b₂ z := by
      intro z; constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        obtain ⟨e0, e1, e2⟩ := hUniq (u • C + v • A) v 0 u (by linarith) (by simp [add_comm])
        exact ⟨e0 ▸ hv, e1.symm, e2 ▸ hu⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨b₂ z, b₀ z, h2, h0, by dsimp only [b₀]; linarith, ?_⟩
        have hr := hRecon z; rw [h1, zero_smul, add_zero] at hr
        calc b₂ z • C + b₀ z • A = b₀ z • A + b₂ z • C := add_comm _ _
          _ = z := hr
    have hOpenSegAB : ∀ z : ℝ × ℝ, z ∈ openSegment ℝ A B ↔ 0 < b₀ z ∧ 0 < b₁ z ∧ b₂ z = 0 := by
      intro z; constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        obtain ⟨e0, e1, e2⟩ := hUniq (u • A + v • B) u v 0 (by linarith) (by simp)
        exact ⟨e0 ▸ hu, e1 ▸ hv, e2.symm⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨b₀ z, b₁ z, h0, h1, by dsimp only [b₀]; linarith, ?_⟩
        have hr := hRecon z; rw [h2, zero_smul, add_zero] at hr; exact hr
    have hOpenSegBC : ∀ z : ℝ × ℝ, z ∈ openSegment ℝ B C ↔ b₀ z = 0 ∧ 0 < b₁ z ∧ 0 < b₂ z := by
      intro z; constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        obtain ⟨e0, e1, e2⟩ := hUniq (u • B + v • C) 0 u v (by linarith) (by simp)
        exact ⟨e0.symm, e1 ▸ hu, e2 ▸ hv⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨b₁ z, b₂ z, h1, h2, by dsimp only [b₀] at h0; linarith, ?_⟩
        have hr := hRecon z; rw [h0, zero_smul, zero_add] at hr; exact hr
    have hOpenSegCA : ∀ z : ℝ × ℝ, z ∈ openSegment ℝ C A ↔ 0 < b₀ z ∧ b₁ z = 0 ∧ 0 < b₂ z := by
      intro z; constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        obtain ⟨e0, e1, e2⟩ := hUniq (u • C + v • A) v 0 u (by linarith) (by simp [add_comm])
        exact ⟨e0 ▸ hv, e1.symm, e2 ▸ hu⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨b₂ z, b₀ z, h2, h0, by dsimp only [b₀]; linarith, ?_⟩
        have hr := hRecon z; rw [h1, zero_smul, add_zero] at hr
        calc b₂ z • C + b₀ z • A = b₀ z • A + b₂ z • C := add_comm _ _
          _ = z := hr
    have hIntIff : ∀ z : ℝ × ℝ, z ∈ triInt2D (A, B, C) ↔ 0 < b₀ z ∧ 0 < b₁ z ∧ 0 < b₂ z := by
      intro z
      dsimp only [triInt2D, triEdges2D]
      rw [Set.mem_sdiff, Set.mem_union, Set.mem_union, hHullIff, hSegAB, hSegBC, hSegCA]
      constructor
      · rintro ⟨⟨h0, h1, h2⟩, hnot⟩
        refine ⟨?_, ?_, ?_⟩
        · rcases eq_or_lt_of_le h0 with e0 | p0
          · exfalso; exact hnot (Or.inl (Or.inr ⟨e0.symm, h1, h2⟩))
          · exact p0
        · rcases eq_or_lt_of_le h1 with e1 | p1
          · exfalso; exact hnot (Or.inr ⟨h0, e1.symm, h2⟩)
          · exact p1
        · rcases eq_or_lt_of_le h2 with e2 | p2
          · exfalso; exact hnot (Or.inl (Or.inl ⟨h0, h1, e2.symm⟩))
          · exact p2
      · rintro ⟨p0, p1, p2⟩
        refine ⟨⟨le_of_lt p0, le_of_lt p1, le_of_lt p2⟩, ?_⟩
        rintro ((⟨_, _, e2⟩ | ⟨e0, _, _⟩) | ⟨_, e1, _⟩) <;> linarith
    have hClosedHull : IsClosed (triHull2D (A, B, C)) := by
      have hEq : triHull2D (A, B, C) =
          {z | 0 ≤ b₀ z} ∩ ({z | 0 ≤ b₁ z} ∩ {z | 0 ≤ b₂ z}) := by
        ext z; exact hHullIff z
      rw [hEq]
      exact (isClosed_le continuous_const hb₀_cont).inter
        ((isClosed_le continuous_const hb₁_cont).inter (isClosed_le continuous_const hb₂_cont))
    have hOpenInt : IsOpen (triInt2D (A, B, C)) := by
      have hEq : triInt2D (A, B, C) =
          {z | 0 < b₀ z} ∩ ({z | 0 < b₁ z} ∩ {z | 0 < b₂ z}) := by
        ext z; exact hIntIff z
      rw [hEq]
      exact (isOpen_lt continuous_const hb₀_cont).inter
        ((isOpen_lt continuous_const hb₁_cont).inter (isOpen_lt continuous_const hb₂_cont))
    have hPullIn : ∀ q ∈ triHull2D (A, B, C), ∀ r : ℝ, 0 < r →
        ∃ z ∈ Metric.ball q r, z ∈ triInt2D (A, B, C) := by
      intro q hq r hr
      obtain ⟨hq0, hq1, hq2⟩ := (hHullIff q).mp hq
      let cent : ℝ × ℝ := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      obtain ⟨hc0, hc1, hc2⟩ := hUniq cent (1 / 3) (1 / 3) (1 / 3) (by ring) rfl
      let δ : ℝ := min (1 / 2) (r / (2 * (‖cent - q‖ + 1)))
      have hDenPos : 0 < 2 * (‖cent - q‖ + 1) := by linarith [norm_nonneg (cent - q)]
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr hDenPos)
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_le_r : δ ≤ r / (2 * (‖cent - q‖ + 1)) := min_le_right _ _
      let z : ℝ × ℝ := (1 - δ) • q + δ • cent
      refine ⟨z, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hz_sub : z - q = δ • (cent - q) := by
          dsimp only [z]
          ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        rw [hz_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
        have h1 : δ * (2 * (‖cent - q‖ + 1)) ≤ r := by
          have := mul_le_mul_of_nonneg_right hδ_le_r (le_of_lt hDenPos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hDenPos)] at this
        nlinarith [norm_nonneg (cent - q)]
      · rw [hIntIff]
        obtain ⟨ha0, ha1, ha2⟩ := hAff q cent (1 - δ) δ (by ring)
        rw [ha0, ha1, ha2, ← hc0, ← hc1, ← hc2]
        refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hStrat : ∀ q ∈ triHull2D (A, B, C),
        q ∈ triInt2D (A, B, C) ∨ q = A ∨ q = B ∨ q = C ∨
        q ∈ openSegment ℝ A B ∨ q ∈ openSegment ℝ B C ∨ q ∈ openSegment ℝ C A := by
      intro q hq
      obtain ⟨h0, h1, h2⟩ := (hHullIff q).mp hq
      have hsum : b₀ q + b₁ q + b₂ q = 1 := by dsimp only [b₀]; ring
      rcases eq_or_lt_of_le h0 with e0 | p0
      · rcases eq_or_lt_of_le h1 with e1 | p1
        · rcases eq_or_lt_of_le h2 with e2 | p2
          · exfalso; linarith
          · right; right; right; left
            have hb2_1 : b₂ q = 1 := by linarith
            rw [← hRecon q, ← e0, ← e1, hb2_1]; simp
        · rcases eq_or_lt_of_le h2 with e2 | p2
          · right; right; left
            have hb1_1 : b₁ q = 1 := by linarith
            rw [← hRecon q, ← e0, hb1_1, ← e2]; simp
          · right; right; right; right; right; left
            exact (hOpenSegBC q).mpr ⟨e0.symm, p1, p2⟩
      · rcases eq_or_lt_of_le h1 with e1 | p1
        · rcases eq_or_lt_of_le h2 with e2 | p2
          · right; left
            have hb0_1 : b₀ q = 1 := by linarith
            rw [← hRecon q, hb0_1, ← e1, ← e2]; simp
          · right; right; right; right; right; right
            exact (hOpenSegCA q).mpr ⟨p0, e1.symm, p2⟩
        · rcases eq_or_lt_of_le h2 with e2 | p2
          · right; right; right; right; left
            exact (hOpenSegAB q).mpr ⟨p0, p1, e2.symm⟩
          · left
            exact (hIntIff q).mpr ⟨p0, p1, p2⟩
    have hStarA : ∃ ρ_A : ℝ, 0 < ρ_A ∧ ∀ q ∈ Metric.ball A ρ_A ∩ triHull2D (A, B, C),
        q = A ∨ q ∈ triInt2D (A, B, C) ∨ q ∈ openSegment ℝ A B ∨ q ∈ openSegment ℝ A C := by
      have hOpen_b0 : IsOpen {z : ℝ × ℝ | 0 < b₀ z} := isOpen_lt continuous_const hb₀_cont
      have hA_b0 : A ∈ {z : ℝ × ℝ | 0 < b₀ z} := by change 0 < b₀ A; linarith [hbA.1]
      obtain ⟨ρ_A, hρ_A_pos, hBall_b0⟩ := Metric.isOpen_iff.mp hOpen_b0 A hA_b0
      refine ⟨ρ_A, hρ_A_pos, ?_⟩
      rintro q ⟨hq_ball, hq_hull⟩
      have hq0_pos : 0 < b₀ q := hBall_b0 hq_ball
      rcases hStrat q hq_hull with hInt | rfl | rfl | rfl | hAB | hBC | hCA
      · exact Or.inr (Or.inl hInt)
      · exact Or.inl rfl
      · exfalso; linarith [hbB.1]
      · exfalso; linarith [hbC.1]
      · exact Or.inr (Or.inr (Or.inl hAB))
      · exfalso; linarith [((hOpenSegBC q).mp hBC).1]
      · rw [openSegment_symm ℝ C A] at hCA
        exact Or.inr (Or.inr (Or.inr hCA))
    have hHalfBallAB : ∀ q ∈ openSegment ℝ A B, ∃ ε_q : ℝ, 0 < ε_q ∧ ∀ z ∈ Metric.ball q ε_q,
        (0 < (σ : ℝ) * det2D (B - A) (z - A) → z ∈ triInt2D (A, B, C)) ∧
        (det2D (B - A) (z - A) = 0 → z ∈ openSegment ℝ A B) := by
      intro q hq
      obtain ⟨hq0, hq1, hq2⟩ := (hOpenSegAB q).mp hq
      let N_AB : ℝ := (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2
      have hN_AB : 0 < N_AB := by
        by_contra hle
        apply hAB_ne
        ext
        · nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)]
        · nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)]
      let tProj : ℝ × ℝ → ℝ :=
        fun z => ((z.1 - A.1) * (B.1 - A.1) + (z.2 - A.2) * (B.2 - A.2)) / N_AB
      have ht_cont : Continuous tProj := by
        dsimp only [tProj]
        exact (((continuous_fst.sub continuous_const).mul continuous_const).add
          ((continuous_snd.sub continuous_const).mul continuous_const)).div_const N_AB
      have ht_q : tProj q = b₁ q := by
        have hq_eq : q = (1 - b₁ q) • A + b₁ q • B := by
          have hr := hRecon q
          have hb0_q : b₀ q = 1 - b₁ q := by dsimp only [b₀]; linarith
          rw [hb0_q, hq2, zero_smul, add_zero] at hr
          exact hr.symm
        have hnum : (q.1 - A.1) * (B.1 - A.1) + (q.2 - A.2) * (B.2 - A.2) = b₁ q * N_AB := by
          conv_lhs => rw [hq_eq]
          dsimp only [N_AB, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        dsimp only [tProj]
        rw [hnum, mul_div_cancel_right₀ _ (ne_of_gt hN_AB)]
      have hq1_lt1 : b₁ q < 1 := by
        have hsum : b₀ q + b₁ q + b₂ q = 1 := by dsimp only [b₀]; ring
        linarith
      let O_q : Set (ℝ × ℝ) :=
        {z | 0 < b₀ z} ∩ ({z | 0 < b₁ z} ∩ ({z | 0 < tProj z} ∩ {z | tProj z < 1}))
      have hOpen_Oq : IsOpen O_q :=
        (isOpen_lt continuous_const hb₀_cont).inter
          ((isOpen_lt continuous_const hb₁_cont).inter
            ((isOpen_lt continuous_const ht_cont).inter (isOpen_lt ht_cont continuous_const)))
      have hq_Oq : q ∈ O_q :=
        ⟨hq0, hq1, by change 0 < tProj q; linarith, by change tProj q < 1; linarith⟩
      obtain ⟨ε_q, hε_q_pos, hBall_Oq⟩ := Metric.isOpen_iff.mp hOpen_Oq q hq_Oq
      refine ⟨ε_q, hε_q_pos, ?_⟩
      intro z hz_ball
      obtain ⟨hz0, hz1, hzt0, hzt1⟩ := hBall_Oq hz_ball
      change 0 < b₀ z at hz0
      change 0 < b₁ z at hz1
      change 0 < tProj z at hzt0
      change tProj z < 1 at hzt1
      constructor
      · intro hPosDet
        have hz2 : 0 < b₂ z := by
          have hEq : b₂ z = ((σ : ℝ) * det2D (B - A) (z - A)) / ((σ : ℝ) * D) := by
            dsimp only [b₂]
            have hσ_ne : (σ : ℝ) ≠ 0 := by exact_mod_cast hσ_ne_zero
            exact (mul_div_mul_left _ _ hσ_ne).symm
          rw [hEq]
          exact div_pos hPosDet hDetABC
        exact (hIntIff z).mpr ⟨hz0, hz1, hz2⟩
      · intro hZeroDet
        have hz_col : (1 - tProj z) • A + tProj z • B = z := by
          have hN_ne : N_AB ≠ 0 := ne_of_gt hN_AB
          have ht_mul : tProj z * N_AB =
              (z.1 - A.1) * (B.1 - A.1) + (z.2 - A.2) * (B.2 - A.2) :=
            div_mul_cancel₀ _ hN_ne
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub] at hZeroDet
          ext
          · apply mul_right_cancel₀ hN_ne
            dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            calc ((1 - tProj z) * A.1 + tProj z * B.1) * N_AB
                = A.1 * N_AB + (tProj z * N_AB) * (B.1 - A.1) := by ring
              _ = z.1 * N_AB := by
                  rw [ht_mul]; dsimp only [N_AB]
                  linear_combination (B.2 - A.2) * hZeroDet
          · apply mul_right_cancel₀ hN_ne
            dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            calc ((1 - tProj z) * A.2 + tProj z * B.2) * N_AB
                = A.2 * N_AB + (tProj z * N_AB) * (B.2 - A.2) := by ring
              _ = z.2 * N_AB := by
                  rw [ht_mul]; dsimp only [N_AB]
                  linear_combination -(B.1 - A.1) * hZeroDet
        exact ⟨1 - tProj z, tProj z, by linarith, hzt0, by ring, hz_col⟩
    exact ⟨hClosedHull, hOpenInt, hPullIn, hStrat, hStarA, hHalfBallAB⟩

  
  
  
  let L : ℕ := Q_sub.length
  obtain ⟨hL3, hNeAdj, hInterAdj, hDisjNonAdj⟩ := hSimple
  have hL_pos : 0 < L := by omega
  let E_poly : Fin L → Set (ℝ × ℝ) := fun j =>
    segment ℝ (Q_sub[j.val]'j.isLt)
      (Q_sub[(j.val + 1) % L]'(Nat.mod_lt _ hL_pos))
  have hGetEq : ∀ (i j : ℕ) (hi : i < Q_sub.length) (hj : j < Q_sub.length),
      i = j → Q_sub[i]'hi = Q_sub[j]'hj := by
    rintro i j hi _ rfl; rfl
  have hClosed_E : ∀ j : Fin L, IsClosed (E_poly j) := by
    intro j
    let a_j := Q_sub[j.val]'j.isLt
    let b_j := Q_sub[(j.val + 1) % L]'(Nat.mod_lt _ hL_pos)
    have hEqSeg : E_poly j = (fun t : ℝ => (1 - t) • a_j + t • b_j) '' Set.Icc (0 : ℝ) 1 := by
      ext z
      constructor
      · rintro ⟨u, v, _, hv, huv, rfl⟩
        exact ⟨v, ⟨hv, by linarith⟩, by dsimp only [a_j, b_j]; rw [show 1 - v = u by linarith]⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    rw [hEqSeg]
    exact (isCompact_Icc.image (by fun_prop)).isClosed

  have hBdrySector : ∀ (r : Fin L) (ρ₀ : ℝ), 0 < ρ₀ →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
        IsOpen (Metric.ball (Q_sub[r.val]'r.isLt) ρ ∩ jordanInt2D Q_sub) ∧
        IsPreconnected (Metric.ball (Q_sub[r.val]'r.isLt) ρ ∩ jordanInt2D Q_sub) := by
    intro r ρ₀ hρ₀
    let p : ℝ × ℝ := Q_sub[r.val]'r.isLt
    let r_prev : Fin L := ⟨(r.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩
    let r_next : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ hL_pos⟩
    have hr_prev_succ : (r_prev.val + 1) % L = r.val := by
      dsimp only [r_prev]
      by_cases hr0 : r.val = 0
      · rw [hr0, zero_add]
        have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, show L - 1 + 1 = L from by omega, Nat.mod_self]
      · have h1 : r.val + L - 1 = (r.val - 1) + L := by have := r.isLt; omega
        have hsub_lt : r.val - 1 < L := Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0), Nat.mod_eq_of_lt r.isLt]
    have hr_prev_succ2 : (r_prev.val + 2) % L = r_next.val := by
      dsimp only [r_next]
      calc (r_prev.val + 2) % L
          = ((r_prev.val + 1) + 1) % L := by ring_nf
        _ = ((r_prev.val + 1) % L + 1 % L) % L := Nat.add_mod _ _ _
        _ = (r.val + 1 % L) % L := by rw [hr_prev_succ]
        _ = (r.val + 1) % L := by rw [Nat.mod_eq_of_lt (show 1 < L by omega)]
    have hPred_iff : ∀ j : Fin L, (j.val + 1) % L = r.val → j = r_prev := by
      intro j hj
      apply Fin.ext
      dsimp only [r_prev]
      by_cases hj1 : j.val + 1 < L
      · rw [Nat.mod_eq_of_lt hj1] at hj
        have hEq : r.val + L - 1 = j.val + L := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      · have hj_last : j.val + 1 = L := by have := j.isLt; omega
        rw [hj_last, Nat.mod_self] at hj
        rw [← hj, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
    let p_prev : ℝ × ℝ := Q_sub[r_prev.val]'r_prev.isLt
    let p_next : ℝ × ℝ := Q_sub[r_next.val]'r_next.isLt
    have hp_prev_ne : p_prev ≠ p := by
      have h := hNeAdj r_prev
      dsimp only [p_prev, p]
      rwa [hGetEq _ _ _ _ hr_prev_succ] at h
    have hp_next_ne : p ≠ p_next := hNeAdj r
    let S_non : Set (ℝ × ℝ) := ⋃ j : {j : Fin L // j ≠ r ∧ j ≠ r_prev}, E_poly j.1
    have hClosed_Snon : IsClosed S_non := isClosed_iUnion_of_finite (fun j => hClosed_E j.1)
    have hp_not_Snon : p ∉ S_non := by
      intro hp_mem
      rcases Set.mem_iUnion.mp hp_mem with ⟨⟨j, hj_ne_r, hj_ne_prev⟩, hp_Ej⟩
      dsimp only at hp_Ej
      have hj_ne_val : r.val ≠ j.val := fun h => hj_ne_r (Fin.ext h.symm)
      have hj_succ_ne : (j.val + 1) % L ≠ r.val :=
        fun h => hj_ne_prev (hPred_iff j h)
      have hp_Er : p ∈ E_poly r := left_mem_segment ℝ _ _
      by_cases hr_succ_eq : (r.val + 1) % L = j.val
      · have hj2 : (r.val + 2) % L = (j.val + 1) % L := by
          calc (r.val + 2) % L
              = ((r.val + 1) + 1) % L := by ring_nf
            _ = ((r.val + 1) % L + 1 % L) % L := Nat.add_mod _ _ _
            _ = (j.val + 1 % L) % L := by rw [hr_succ_eq]
            _ = (j.val + 1) % L := by rw [Nat.mod_eq_of_lt (show 1 < L by omega)]
        have hp_Ej' : p ∈ segment ℝ
            (Q_sub[(r.val + 1) % L]'(Nat.mod_lt _ hL_pos))
            (Q_sub[(r.val + 2) % L]'(Nat.mod_lt _ hL_pos)) := by
          dsimp only [E_poly] at hp_Ej
          rwa [hGetEq _ _ _ _ hr_succ_eq, hGetEq _ _ _ _ hj2]
        have hp_inter := hInterAdj r ⟨hp_Er, hp_Ej'⟩
        rw [Set.mem_singleton_iff] at hp_inter
        exact hp_next_ne hp_inter
      · exact Set.disjoint_left.mp (hDisjNonAdj r j hj_ne_val hr_succ_eq hj_succ_ne) hp_Er hp_Ej
    obtain ⟨ρ_poly, hρ_poly_pos, hBall_poly⟩ :=
      Metric.isOpen_iff.mp hClosed_Snon.isOpen_compl p hp_not_Snon
    let u_prev : ℝ × ℝ := p_prev - p
    let u_next : ℝ × ℝ := p_next - p
    have hu_prev_norm : 0 < ‖u_prev‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_prev_ne)
    have hu_next_norm : 0 < ‖u_next‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_next_ne.symm)
    let ρ : ℝ := min ρ₀ (min ρ_poly (min ‖u_prev‖ ‖u_next‖))
    have hρ_pos : 0 < ρ :=
      lt_min hρ₀ (lt_min hρ_poly_pos (lt_min hu_prev_norm hu_next_norm))
    have hρ_le_0 : ρ ≤ ρ₀ := min_le_left _ _
    have hρ_le_poly : ρ ≤ ρ_poly := le_trans (min_le_right _ _) (min_le_left _ _)
    have hρ_le_prev : ρ ≤ ‖u_prev‖ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hρ_le_next : ρ ≤ ‖u_next‖ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    let B : Set (ℝ × ℝ) := Metric.ball p ρ
    have hEprev_eq : E_poly r_prev = segment ℝ p_prev p := by
      dsimp only [E_poly, p_prev, p]
      rw [hGetEq _ _ _ _ hr_prev_succ]
    have hEnext_eq : E_poly r = segment ℝ p p_next := rfl
    have hPolyOnB : ∀ q ∈ B, q ∈ polyEdgeSet2D Q_sub ↔ q ∈ segment ℝ p_prev p ∪ segment ℝ p p_next := by
      intro q hqB
      constructor
      · intro hqE
        rcases Set.mem_iUnion.mp hqE with ⟨j, hqj⟩
        by_cases hjr : j = r
        · subst hjr; exact Or.inr hqj
        · by_cases hjp : j = r_prev
          · subst hjp; rw [← hEprev_eq]; exact Or.inl hqj
          · exfalso
            have hq_poly : dist q p < ρ_poly := lt_of_lt_of_le hqB hρ_le_poly
            exact hBall_poly hq_poly (Set.mem_iUnion.mpr ⟨⟨j, hjr, hjp⟩, hqj⟩)
      · rintro (hq1 | hq2)
        · rw [← hEprev_eq] at hq1; exact Set.mem_iUnion.mpr ⟨r_prev, hq1⟩
        · exact Set.mem_iUnion.mpr ⟨r, hq2⟩
    have hRayPrev : ∀ q ∈ B, q ∈ segment ℝ p_prev p ↔ ∃ t : ℝ, 0 ≤ t ∧ q = p + t • u_prev := by
      intro q hqB
      rw [segment_symm ℝ p_prev p]
      constructor
      · rintro ⟨a, b, _, hb, hab, rfl⟩
        have ha : a = 1 - b := by linarith
        refine ⟨b, hb, ?_⟩
        rw [ha]; dsimp only [u_prev]
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      · rintro ⟨t, ht0, rfl⟩
        have ht_norm : t * ‖u_prev‖ < ‖u_prev‖ := by
          have hd : dist (p + t • u_prev) p < ρ := hqB
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0] at hd
          exact lt_of_lt_of_le hd hρ_le_prev
        have ht1 : t < 1 := by nlinarith
        refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
        dsimp only [u_prev]
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hRayNext : ∀ q ∈ B, q ∈ segment ℝ p p_next ↔ ∃ t : ℝ, 0 ≤ t ∧ q = p + t • u_next := by
      intro q hqB
      constructor
      · rintro ⟨a, b, _, hb, hab, rfl⟩
        have ha : a = 1 - b := by linarith
        refine ⟨b, hb, ?_⟩
        rw [ha]; dsimp only [u_next]
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      · rintro ⟨t, ht0, rfl⟩
        have ht_norm : t * ‖u_next‖ < ‖u_next‖ := by
          have hd : dist (p + t • u_next) p < ρ := hqB
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0] at hd
          exact lt_of_lt_of_le hd hρ_le_next
        have ht1 : t < 1 := by nlinarith
        refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
        dsimp only [u_next]
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hSegPrev_eq : segment ℝ (Q_sub[r_prev.val]'r_prev.isLt)
        (Q_sub[(r_prev.val + 1) % L]'(Nat.mod_lt _ hL_pos)) = segment ℝ p_prev p := by
      dsimp only [p_prev, p]; rw [hGetEq _ _ _ _ hr_prev_succ]
    have hSegNext_eq : segment ℝ (Q_sub[(r_prev.val + 1) % L]'(Nat.mod_lt _ hL_pos))
        (Q_sub[(r_prev.val + 2) % L]'(Nat.mod_lt _ hL_pos)) = segment ℝ p p_next := by
      dsimp only [p, p_next]
      rw [hGetEq _ _ _ _ hr_prev_succ, hGetEq _ _ _ _ hr_prev_succ2]
    have hAdjInter : segment ℝ p_prev p ∩ segment ℝ p p_next ⊆ {p} := by
      intro z hz
      rw [← hSegPrev_eq, ← hSegNext_eq] at hz
      have hz_mem := hInterAdj r_prev hz
      rw [Set.mem_singleton_iff] at hz_mem ⊢
      exact hz_mem.trans (hGetEq _ _ _ _ hr_prev_succ)
    have hSectors : ∃ Sec₁ Sec₂ : Set (ℝ × ℝ),
        IsOpen Sec₁ ∧ IsOpen Sec₂ ∧ IsPreconnected Sec₁ ∧ IsPreconnected Sec₂ ∧
        Disjoint Sec₁ Sec₂ ∧ B \ polyEdgeSet2D Q_sub = Sec₁ ∪ Sec₂ := by
      by_cases hDsec : det2D u_prev u_next = 0
      · let N_next : ℝ := u_next.1 ^ 2 + u_next.2 ^ 2
        have hN_next : 0 < N_next := by
          by_contra hle
          apply hp_next_ne
          ext
          · dsimp only [N_next, u_next, Prod.fst_sub, Prod.snd_sub] at hle
            nlinarith [sq_nonneg (p_next.1 - p.1), sq_nonneg (p_next.2 - p.2)]
          · dsimp only [N_next, u_next, Prod.fst_sub, Prod.snd_sub] at hle
            nlinarith [sq_nonneg (p_next.1 - p.1), sq_nonneg (p_next.2 - p.2)]
        have hN_ne : N_next ≠ 0 := ne_of_gt hN_next
        let κ : ℝ := (u_prev.1 * u_next.1 + u_prev.2 * u_next.2) / N_next
        have hκ_mul : κ * N_next = u_prev.1 * u_next.1 + u_prev.2 * u_next.2 :=
          div_mul_cancel₀ _ hN_ne
        have hu_col : u_prev = κ • u_next := by
          dsimp only [det2D] at hDsec
          ext
          · apply mul_right_cancel₀ hN_ne
            dsimp only [Prod.smul_fst, smul_eq_mul]
            calc u_prev.1 * N_next
                = (κ * N_next) * u_next.1 := by
                    rw [hκ_mul]; dsimp only [N_next]
                    linear_combination u_next.2 * hDsec
              _ = (κ * u_next.1) * N_next := by ring
          · apply mul_right_cancel₀ hN_ne
            dsimp only [Prod.smul_snd, smul_eq_mul]
            calc u_prev.2 * N_next
                = (κ * N_next) * u_next.2 := by
                    rw [hκ_mul]; dsimp only [N_next]
                    linear_combination -u_next.1 * hDsec
              _ = (κ * u_next.2) * N_next := by ring
        have hκ_neg : κ < 0 := by
          by_contra hκ_ge
          have hκ_nonneg : 0 ≤ κ := le_of_not_gt hκ_ge
          rcases eq_or_lt_of_le hκ_nonneg with hκ0 | hκ_pos
          · apply hp_prev_ne
            have hu0 : u_prev = 0 := by rw [hu_col, ← hκ0, zero_smul]
            dsimp only [u_prev] at hu0
            exact sub_eq_zero.mp hu0
          · by_cases hκ_le1 : κ ≤ 1
            · apply hp_prev_ne
              have hp_in_next : p_prev ∈ segment ℝ p p_next := by
                refine ⟨1 - κ, κ, by linarith, le_of_lt hκ_pos, by ring, ?_⟩
                have hp_eq : p_prev = p + u_prev := by dsimp only [u_prev]; abel
                rw [hp_eq, hu_col]; dsimp only [u_next]
                ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
              have hp_in_prev : p_prev ∈ segment ℝ p_prev p := left_mem_segment ℝ _ _
              exact Set.mem_singleton_iff.mp (hAdjInter ⟨hp_in_prev, hp_in_next⟩)
            · have hκ_gt1 : 1 < κ := lt_of_not_ge hκ_le1
              apply hp_next_ne.symm
              let invκ : ℝ := 1 / κ
              have hinv_pos : 0 < invκ := one_div_pos.mpr hκ_pos
              have hinv_lt1 : invκ < 1 := (div_lt_one hκ_pos).mpr hκ_gt1
              have hp_in_prev : p_next ∈ segment ℝ p_prev p := by
                rw [segment_symm ℝ p_prev p]
                refine ⟨1 - invκ, invκ, by linarith, le_of_lt hinv_pos, by ring, ?_⟩
                have hun : invκ • u_prev = u_next := by
                  rw [hu_col, smul_smul]; dsimp only [invκ]
                  rw [one_div_mul_cancel (ne_of_gt hκ_pos), one_smul]
                have hp_eq : p_next = p + u_next := by dsimp only [u_next]; abel
                rw [hp_eq, ← hun]; dsimp only [u_prev]
                ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
              have hp_in_next : p_next ∈ segment ℝ p p_next := right_mem_segment ℝ _ _
              exact Set.mem_singleton_iff.mp (hAdjInter ⟨hp_in_prev, hp_in_next⟩)
        let f_det : ℝ × ℝ → ℝ := fun q => det2D u_next (q - p)
        have hf_cont : Continuous f_det := by dsimp only [f_det, det2D]; fun_prop
        have hf_aff : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
            f_det (a • x + b • y) = a * f_det x + b * f_det y := by
          intro x y a b hab
          have ha : a = 1 - b := by linarith
          rw [ha]; dsimp only [f_det, det2D, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        let Sec₁ : Set (ℝ × ℝ) := B ∩ {q | 0 < f_det q}
        let Sec₂ : Set (ℝ × ℝ) := B ∩ {q | f_det q < 0}
        have hOpen1 : IsOpen Sec₁ :=
          Metric.isOpen_ball.inter (isOpen_lt continuous_const hf_cont)
        have hOpen2 : IsOpen Sec₂ :=
          Metric.isOpen_ball.inter (isOpen_lt hf_cont continuous_const)
        have hConv1 : Convex ℝ Sec₁ := by
          refine (convex_ball p ρ).inter ?_
          intro x hx y hy a b ha hb hab
          change 0 < f_det (a • x + b • y)
          rw [hf_aff x y a b hab]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [zero_mul, zero_add, hb1, one_mul]; exact hy
          · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb (le_of_lt hy))
        have hConv2 : Convex ℝ Sec₂ := by
          refine (convex_ball p ρ).inter ?_
          intro x hx y hy a b ha hb hab
          change f_det (a • x + b • y) < 0
          rw [hf_aff x y a b hab]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [zero_mul, zero_add, hb1, one_mul]; exact hy
          · have h1 : a * f_det x < 0 := mul_neg_of_pos_of_neg ha_pos hx
            have h2 : b * f_det y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy)
            linarith
        have hDisj12 : Disjoint Sec₁ Sec₂ := by
          rw [Set.disjoint_left]
          rintro q ⟨_, h1⟩ ⟨_, h2⟩
          change 0 < f_det q at h1; change f_det q < 0 at h2; linarith
        have hZeroOnB : ∀ q ∈ B,
            q ∈ segment ℝ p_prev p ∪ segment ℝ p p_next ↔ f_det q = 0 := by
          intro q hqB
          rw [Set.mem_union, hRayPrev q hqB, hRayNext q hqB]
          constructor
          · rintro (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩)
            · rw [hu_col]
              dsimp only [f_det, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              ring
            · dsimp only [f_det, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              ring
          · intro hf0
            let τ : ℝ := ((q.1 - p.1) * u_next.1 + (q.2 - p.2) * u_next.2) / N_next
            have hτ_mul : τ * N_next = (q.1 - p.1) * u_next.1 + (q.2 - p.2) * u_next.2 :=
              div_mul_cancel₀ _ hN_ne
            have hq_tau : q = p + τ • u_next := by
              dsimp only [f_det, det2D, Prod.fst_sub, Prod.snd_sub] at hf0
              ext
              · apply mul_right_cancel₀ hN_ne
                dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
                calc q.1 * N_next
                    = p.1 * N_next + (τ * N_next) * u_next.1 := by
                        rw [hτ_mul]; dsimp only [N_next]
                        linear_combination -u_next.2 * hf0
                  _ = (p.1 + τ * u_next.1) * N_next := by ring
              · apply mul_right_cancel₀ hN_ne
                dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                calc q.2 * N_next
                    = p.2 * N_next + (τ * N_next) * u_next.2 := by
                        rw [hτ_mul]; dsimp only [N_next]
                        linear_combination u_next.1 * hf0
                  _ = (p.2 + τ * u_next.2) * N_next := by ring
            by_cases hτ : 0 ≤ τ
            · exact Or.inr ⟨τ, hτ, hq_tau⟩
            · have hτ_lt : τ < 0 := lt_of_not_ge hτ
              refine Or.inl ⟨τ / κ, div_nonneg_of_nonpos (le_of_lt hτ_lt) (le_of_lt hκ_neg), ?_⟩
              rw [hu_col, smul_smul, div_mul_cancel₀ _ (ne_of_lt hκ_neg), hq_tau]
        refine ⟨Sec₁, Sec₂, hOpen1, hOpen2, hConv1.isPreconnected, hConv2.isPreconnected, hDisj12, ?_⟩
        ext q
        constructor
        · rintro ⟨hqB, hqNot⟩
          have hf_ne : f_det q ≠ 0 := by
            intro hf0
            exact hqNot ((hPolyOnB q hqB).mpr ((hZeroOnB q hqB).mpr hf0))
          rcases lt_or_gt_of_ne hf_ne with hneg | hpos
          · exact Or.inr ⟨hqB, hneg⟩
          · exact Or.inl ⟨hqB, hpos⟩
        · rintro (⟨hqB, hpos⟩ | ⟨hqB, hneg⟩)
          · refine ⟨hqB, fun hqE => ?_⟩
            have hf0 := (hZeroOnB q hqB).mp ((hPolyOnB q hqB).mp hqE)
            change 0 < f_det q at hpos; linarith
          · refine ⟨hqB, fun hqE => ?_⟩
            have hf0 := (hZeroOnB q hqB).mp ((hPolyOnB q hqB).mp hqE)
            change f_det q < 0 at hneg; linarith
      · let D_sec : ℝ := det2D u_prev u_next
        let c_prev : ℝ × ℝ → ℝ := fun q => det2D (q - p) u_next / D_sec
        let c_next : ℝ × ℝ → ℝ := fun q => det2D u_prev (q - p) / D_sec
        have hc_prev_cont : Continuous c_prev := by dsimp only [c_prev, det2D]; fun_prop
        have hc_next_cont : Continuous c_next := by dsimp only [c_next, det2D]; fun_prop
        have hSecRecon : ∀ q : ℝ × ℝ, p + c_prev q • u_prev + c_next q • u_next = q := by
          intro q
          have hc1_mul : c_prev q * D_sec = det2D (q - p) u_next := div_mul_cancel₀ _ hDsec
          have hc2_mul : c_next q * D_sec = det2D u_prev (q - p) := div_mul_cancel₀ _ hDsec
          ext
          · apply mul_right_cancel₀ hDsec
            dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            calc (p.1 + c_prev q * u_prev.1 + c_next q * u_next.1) * D_sec
                = p.1 * D_sec + (c_prev q * D_sec) * u_prev.1 + (c_next q * D_sec) * u_next.1 := by
                    ring
              _ = q.1 * D_sec := by
                    rw [hc1_mul, hc2_mul]
                    dsimp only [D_sec, det2D, Prod.fst_sub, Prod.snd_sub]; ring
          · apply mul_right_cancel₀ hDsec
            dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            calc (p.2 + c_prev q * u_prev.2 + c_next q * u_next.2) * D_sec
                = p.2 * D_sec + (c_prev q * D_sec) * u_prev.2 + (c_next q * D_sec) * u_next.2 := by
                    ring
              _ = q.2 * D_sec := by
                    rw [hc1_mul, hc2_mul]
                    dsimp only [D_sec, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        have hSecUniq : ∀ (q : ℝ × ℝ) (a b : ℝ),
            p + a • u_prev + b • u_next = q → a = c_prev q ∧ b = c_next q := by
          intro q a b hq
          have hd1 : det2D (q - p) u_next = a * D_sec := by
            rw [← hq]
            dsimp only [D_sec, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          have hd2 : det2D u_prev (q - p) = b * D_sec := by
            rw [← hq]
            dsimp only [D_sec, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          exact ⟨by dsimp only [c_prev]; rw [hd1, mul_div_cancel_right₀ a hDsec],
                 by dsimp only [c_next]; rw [hd2, mul_div_cancel_right₀ b hDsec]⟩
        have hc_aff : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
            c_prev (a • x + b • y) = a * c_prev x + b * c_prev y ∧
            c_next (a • x + b • y) = a * c_next x + b * c_next y := by
          intro x y a b hab
          have hcomb : p + (a * c_prev x + b * c_prev y) • u_prev +
              (a * c_next x + b * c_next y) • u_next = a • x + b • y := by
            have ha : a = 1 - b := by linarith
            calc p + (a * c_prev x + b * c_prev y) • u_prev +
                  (a * c_next x + b * c_next y) • u_next
                = a • (p + c_prev x • u_prev + c_next x • u_next) +
                  b • (p + c_prev y • u_prev + c_next y • u_next) := by
                  rw [ha]; ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
              _ = a • x + b • y := by rw [hSecRecon x, hSecRecon y]
          obtain ⟨e1, e2⟩ := hSecUniq (a • x + b • y) _ _ hcomb
          exact ⟨e1.symm, e2.symm⟩
        have hPrevIff : ∀ q ∈ B, q ∈ segment ℝ p_prev p ↔ 0 ≤ c_prev q ∧ c_next q = 0 := by
          intro q hqB; rw [hRayPrev q hqB]
          constructor
          · rintro ⟨t, ht0, rfl⟩
            obtain ⟨e1, e2⟩ := hSecUniq (p + t • u_prev) t 0 (by simp)
            exact ⟨e1 ▸ ht0, e2.symm⟩
          · rintro ⟨hc1, hc2⟩
            refine ⟨c_prev q, hc1, ?_⟩
            have hr := hSecRecon q; rw [hc2, zero_smul, add_zero] at hr; exact hr.symm
        have hNextIff : ∀ q ∈ B, q ∈ segment ℝ p p_next ↔ c_prev q = 0 ∧ 0 ≤ c_next q := by
          intro q hqB; rw [hRayNext q hqB]
          constructor
          · rintro ⟨t, ht0, rfl⟩
            obtain ⟨e1, e2⟩ := hSecUniq (p + t • u_next) 0 t (by simp)
            exact ⟨e1.symm, e2 ▸ ht0⟩
          · rintro ⟨hc1, hc2⟩
            refine ⟨c_next q, hc2, ?_⟩
            have hr := hSecRecon q; rw [hc1, zero_smul, add_zero] at hr; exact hr.symm
        let Sec₁ : Set (ℝ × ℝ) := B ∩ ({q | 0 < c_prev q} ∩ {q | 0 < c_next q})
        let Sec₂a : Set (ℝ × ℝ) := B ∩ {q | c_prev q < 0}
        let Sec₂b : Set (ℝ × ℝ) := B ∩ {q | c_next q < 0}
        let Sec₂ : Set (ℝ × ℝ) := Sec₂a ∪ Sec₂b
        have hOpen1 : IsOpen Sec₁ :=
          Metric.isOpen_ball.inter
            ((isOpen_lt continuous_const hc_prev_cont).inter
              (isOpen_lt continuous_const hc_next_cont))
        have hOpen2 : IsOpen Sec₂ :=
          (Metric.isOpen_ball.inter (isOpen_lt hc_prev_cont continuous_const)).union
            (Metric.isOpen_ball.inter (isOpen_lt hc_next_cont continuous_const))
        have hConv1 : Convex ℝ Sec₁ := by
          refine (convex_ball p ρ).inter (Convex.inter ?_ ?_)
          · intro x hx y hy a b ha hb hab
            change 0 < c_prev (a • x + b • y)
            rw [(hc_aff x y a b hab).1]
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              rw [zero_mul, zero_add, hb1, one_mul]; exact hy
            · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb (le_of_lt hy))
          · intro x hx y hy a b ha hb hab
            change 0 < c_next (a • x + b • y)
            rw [(hc_aff x y a b hab).2]
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              rw [zero_mul, zero_add, hb1, one_mul]; exact hy
            · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb (le_of_lt hy))
        have hConv2a : Convex ℝ Sec₂a := by
          refine (convex_ball p ρ).inter ?_
          intro x hx y hy a b ha hb hab
          change c_prev (a • x + b • y) < 0
          rw [(hc_aff x y a b hab).1]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [zero_mul, zero_add, hb1, one_mul]; exact hy
          · linarith [mul_neg_of_pos_of_neg ha_pos hx,
              mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy)]
        have hConv2b : Convex ℝ Sec₂b := by
          refine (convex_ball p ρ).inter ?_
          intro x hx y hy a b ha hb hab
          change c_next (a • x + b • y) < 0
          rw [(hc_aff x y a b hab).2]
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [zero_mul, zero_add, hb1, one_mul]; exact hy
          · linarith [mul_neg_of_pos_of_neg ha_pos hx,
              mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt hy)]
        have hPre2 : IsPreconnected Sec₂ := by
          let δ : ℝ := ρ / (2 * (‖u_prev + u_next‖ + 1))
          have hDen : 0 < 2 * (‖u_prev + u_next‖ + 1) := by
            linarith [norm_nonneg (u_prev + u_next)]
          have hδ_pos : 0 < δ := div_pos hρ_pos hDen
          let w_star : ℝ × ℝ := p + (-δ) • u_prev + (-δ) • u_next
          have hw_B : w_star ∈ B := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hw_sub : w_star - p = (-δ) • (u_prev + u_next) := by
              dsimp only [w_star]; rw [smul_add]; abel
            rw [hw_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
            have hmul : δ * (2 * (‖u_prev + u_next‖ + 1)) = ρ :=
              div_mul_cancel₀ ρ (ne_of_gt hDen)
            nlinarith [norm_nonneg (u_prev + u_next)]
          obtain ⟨ew1, ew2⟩ := hSecUniq w_star (-δ) (-δ) rfl
          have hw_a : w_star ∈ Sec₂a := ⟨hw_B, by change c_prev w_star < 0; linarith⟩
          have hw_b : w_star ∈ Sec₂b := ⟨hw_B, by change c_next w_star < 0; linarith⟩
          exact hConv2a.isPreconnected.union w_star hw_a hw_b hConv2b.isPreconnected
        have hDisj12 : Disjoint Sec₁ Sec₂ := by
          rw [Set.disjoint_left]
          rintro q ⟨_, h1a, h1b⟩ (⟨_, h2a⟩ | ⟨_, h2b⟩)
          · change 0 < c_prev q at h1a; change c_prev q < 0 at h2a; linarith
          · change 0 < c_next q at h1b; change c_next q < 0 at h2b; linarith
        refine ⟨Sec₁, Sec₂, hOpen1, hOpen2, hConv1.isPreconnected, hPre2, hDisj12, ?_⟩
        ext q
        constructor
        · rintro ⟨hqB, hqNot⟩
          have hNotSeg : ¬ ((0 ≤ c_prev q ∧ c_next q = 0) ∨ (c_prev q = 0 ∧ 0 ≤ c_next q)) := by
            rintro (hp1 | hp2)
            · exact hqNot ((hPolyOnB q hqB).mpr (Or.inl ((hPrevIff q hqB).mpr hp1)))
            · exact hqNot ((hPolyOnB q hqB).mpr (Or.inr ((hNextIff q hqB).mpr hp2)))
          rcases lt_trichotomy (c_prev q) 0 with hn1 | hz1 | hp1
          · exact Or.inr (Or.inl ⟨hqB, hn1⟩)
          · rcases lt_trichotomy (c_next q) 0 with hn2 | hz2 | hp2
            · exact Or.inr (Or.inr ⟨hqB, hn2⟩)
            · exfalso; exact hNotSeg (Or.inl ⟨by linarith, hz2⟩)
            · exfalso; exact hNotSeg (Or.inr ⟨hz1, le_of_lt hp2⟩)
          · rcases lt_trichotomy (c_next q) 0 with hn2 | hz2 | hp2
            · exact Or.inr (Or.inr ⟨hqB, hn2⟩)
            · exfalso; exact hNotSeg (Or.inl ⟨le_of_lt hp1, hz2⟩)
            · exact Or.inl ⟨hqB, hp1, hp2⟩
        · rintro (⟨hqB, hp1, hp2⟩ | (⟨hqB, hn1⟩ | ⟨hqB, hn2⟩))
          · refine ⟨hqB, fun hqE => ?_⟩
            rcases (hPolyOnB q hqB).mp hqE with hs1 | hs2
            · have := ((hPrevIff q hqB).mp hs1).2; change 0 < c_next q at hp2; linarith
            · have := ((hNextIff q hqB).mp hs2).1; change 0 < c_prev q at hp1; linarith
          · refine ⟨hqB, fun hqE => ?_⟩
            rcases (hPolyOnB q hqB).mp hqE with hs1 | hs2
            · have := ((hPrevIff q hqB).mp hs1).1; change c_prev q < 0 at hn1; linarith
            · have := ((hNextIff q hqB).mp hs2).1; change c_prev q < 0 at hn1; linarith
          · refine ⟨hqB, fun hqE => ?_⟩
            rcases (hPolyOnB q hqB).mp hqE with hs1 | hs2
            · have := ((hPrevIff q hqB).mp hs1).2; change c_next q < 0 at hn2; linarith
            · have := ((hNextIff q hqB).mp hs2).2; change c_next q < 0 at hn2; linarith
    obtain ⟨Sec₁, Sec₂, hOpen1, hOpen2, hPre1, hPre2, hDisj12, hPartB⟩ := hSectors
    have hDisjPoly1 : Disjoint Sec₁ (polyEdgeSet2D Q_sub) := by
      rw [Set.disjoint_left]
      intro q hq1 hqE
      have hqB_diff : q ∈ B \ polyEdgeSet2D Q_sub := by rw [hPartB]; exact Or.inl hq1
      exact hqB_diff.2 hqE
    have hDisjPoly2 : Disjoint Sec₂ (polyEdgeSet2D Q_sub) := by
      rw [Set.disjoint_left]
      intro q hq2 hqE
      have hqB_diff : q ∈ B \ polyEdgeSet2D Q_sub := by rw [hPartB]; exact Or.inr hq2
      exact hqB_diff.2 hqE
    let s₀ : ℝ := ρ / (2 * (‖u_next‖ + 1))
    have hDen_s0 : 0 < 2 * (‖u_next‖ + 1) := by linarith [norm_nonneg u_next]
    have hs0_pos : 0 < s₀ := div_pos hρ_pos hDen_s0
    have hs0_lt1 : s₀ < 1 := (div_lt_one hDen_s0).mpr (by linarith)
    let p₀ : ℝ × ℝ := (1 - s₀) • p + s₀ • p_next
    let nL : ℝ × ℝ := (-(p_next.2 - p.2), p_next.1 - p.1)
    obtain ⟨η₀, hη₀_pos, hJump⟩ := hJumpOpen r s₀ ⟨hs0_pos, hs0_lt1⟩
    let η : ℝ := min (η₀ / 2) (ρ / (4 * (‖nL‖ + 1)))
    have hDen_nL : 0 < 4 * (‖nL‖ + 1) := by linarith [norm_nonneg nL]
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos hρ_pos hDen_nL)
    have hη_lt0 : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨hz_pos_notE, hz_neg_notE, hw_diff⟩ := hJump η hη_pos hη_lt0
    let z_pos : ℝ × ℝ := p₀ + η • nL
    let z_neg : ℝ × ℝ := p₀ - η • nL
    have hp0_norm : ‖p₀ - p‖ < ρ / 2 := by
      have hp0_sub : p₀ - p = s₀ • u_next := by
        dsimp only [p₀, u_next]
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hp0_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hs0_pos)]
      have hmul : s₀ * (2 * (‖u_next‖ + 1)) = ρ := div_mul_cancel₀ ρ (ne_of_gt hDen_s0)
      nlinarith [norm_nonneg u_next]
    have hηnL_norm : ‖η • nL‖ < ρ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
      have hle : η ≤ ρ / (4 * (‖nL‖ + 1)) := min_le_right _ _
      have hmul : η * (4 * (‖nL‖ + 1)) ≤ ρ := by
        have := mul_le_mul_of_nonneg_right hle (le_of_lt hDen_nL)
        rwa [div_mul_cancel₀ _ (ne_of_gt hDen_nL)] at this
      nlinarith [norm_nonneg nL]
    have hz_pos_B : z_pos ∈ B := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z_pos - p = (p₀ - p) + η • nL := by dsimp only [z_pos]; abel
      rw [hsub]
      linarith [norm_add_le (p₀ - p) (η • nL)]
    have hz_neg_B : z_neg ∈ B := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z_neg - p = (p₀ - p) - η • nL := by dsimp only [z_neg]; abel
      rw [hsub]
      linarith [norm_sub_le (p₀ - p) (η • nL)]
    have hz_pos_mem : z_pos ∈ Sec₁ ∪ Sec₂ := by rw [← hPartB]; exact ⟨hz_pos_B, hz_pos_notE⟩
    have hz_neg_mem : z_neg ∈ Sec₁ ∪ Sec₂ := by rw [← hPartB]; exact ⟨hz_neg_B, hz_neg_notE⟩
    have hw_pos_or := hWRay z_pos hz_pos_notE
    have hw_neg_or := hWRay z_neg hz_neg_notE
    have hw_diff' : wRay Q_sub z_pos - wRay Q_sub z_neg = 1 := hw_diff
    have hExistInOut : ∃ z_in z_out : ℝ × ℝ,
        z_in ∈ Sec₁ ∪ Sec₂ ∧ z_out ∈ Sec₁ ∪ Sec₂ ∧
        wRay Q_sub z_in = σ ∧ wRay Q_sub z_out = 0 := by
      rcases hσ with rfl | rfl
      · refine ⟨z_pos, z_neg, hz_pos_mem, hz_neg_mem, ?_, ?_⟩
        · rcases hw_pos_or with h1 | h1 <;> rcases hw_neg_or with h2 | h2 <;> omega
        · rcases hw_pos_or with h1 | h1 <;> rcases hw_neg_or with h2 | h2 <;> omega
      · refine ⟨z_neg, z_pos, hz_neg_mem, hz_pos_mem, ?_, ?_⟩
        · rcases hw_pos_or with h1 | h1 <;> rcases hw_neg_or with h2 | h2 <;> omega
        · rcases hw_pos_or with h1 | h1 <;> rcases hw_neg_or with h2 | h2 <;> omega
    obtain ⟨z_in, z_out, hzin_mem, hzout_mem, hzin_w, hzout_w⟩ := hExistInOut
    have hConst1 := hWind.2.2.1 Q_sub hL3 Sec₁ hPre1 hDisjPoly1
    have hConst2 := hWind.2.2.1 Q_sub hL3 Sec₂ hPre2 hDisjPoly2
    refine ⟨ρ, hρ_pos, hρ_le_0, ?_⟩
    rcases hzin_mem with hzin1 | hzin2
    · have hzout2 : z_out ∈ Sec₂ := by
        rcases hzout_mem with hzout1 | hzout2
        · exfalso
          have := hConst1 z_in hzin1 z_out hzout1
          rw [hzin_w, hzout_w] at this
          exact hσ_ne_zero this
        · exact hzout2
      have hEqJ : B ∩ jordanInt2D Q_sub = Sec₁ := by
        ext q
        constructor
        · rintro ⟨hqB, hqNotE, hqw⟩
          have hq12 : q ∈ Sec₁ ∪ Sec₂ := by rw [← hPartB]; exact ⟨hqB, hqNotE⟩
          rcases hq12 with hq1 | hq2
          · exact hq1
          · exfalso; exact hqw (by rw [hConst2 q hq2 z_out hzout2, hzout_w])
        · intro hq1
          have hqB_diff : q ∈ B \ polyEdgeSet2D Q_sub := by rw [hPartB]; exact Or.inl hq1
          refine ⟨hqB_diff.1, hqB_diff.2, ?_⟩
          rw [hConst1 q hq1 z_in hzin1, hzin_w]
          exact hσ_ne_zero
      rw [hEqJ]
      exact ⟨hOpen1, hPre1⟩
    · have hzout1 : z_out ∈ Sec₁ := by
        rcases hzout_mem with hzout1 | hzout2
        · exact hzout1
        · exfalso
          have := hConst2 z_in hzin2 z_out hzout2
          rw [hzin_w, hzout_w] at this
          exact hσ_ne_zero this
      have hEqJ : B ∩ jordanInt2D Q_sub = Sec₂ := by
        ext q
        constructor
        · rintro ⟨hqB, hqNotE, hqw⟩
          have hq12 : q ∈ Sec₁ ∪ Sec₂ := by rw [← hPartB]; exact ⟨hqB, hqNotE⟩
          rcases hq12 with hq1 | hq2
          · exfalso; exact hqw (by rw [hConst1 q hq1 z_out hzout1, hzout_w])
          · exact hq2
        · intro hq2
          have hqB_diff : q ∈ B \ polyEdgeSet2D Q_sub := by rw [hPartB]; exact Or.inr hq2
          refine ⟨hqB_diff.1, hqB_diff.2, ?_⟩
          rw [hConst2 q hq2 z_in hzin2, hzin_w]
          exact hσ_ne_zero
      rw [hEqJ]
      exact ⟨hOpen2, hPre2⟩

  have hBdryHalfPlane : ∀ (r : Fin L),
      let a := Q_sub[r.val]'r.isLt
      let b := Q_sub[(r.val + 1) % L]'(Nat.mod_lt _ hL_pos)
      ∀ q ∈ openSegment ℝ a b,
        ∃ ε_e : ℝ, 0 < ε_e ∧ ∀ z ∈ Metric.ball q ε_e,
          z ∈ jordanInt2D Q_sub → 0 < (σ : ℝ) * det2D (b - a) (z - a) := by
    intro r a b q hq
    rcases hq with ⟨u₀, s₀, hu₀_pos, hs₀_pos, hus₀, hq_eq⟩
    have hu₀_eq : u₀ = 1 - s₀ := by linarith
    have hs₀_lt1 : s₀ < 1 := by linarith
    have hq_form : q = (1 - s₀) • a + s₀ • b := by rw [← hu₀_eq, hq_eq]
    have hab_ne : a ≠ b := hNeAdj r
    have hba_norm : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab_ne.symm)
    have hqa_dist : dist q a = s₀ * ‖b - a‖ := by
      rw [dist_eq_norm, hq_form]
      have hsub : (1 - s₀) • a + s₀ • b - a = s₀ • (b - a) := by
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hs₀_pos)]
    have hqb_dist : dist q b = (1 - s₀) * ‖b - a‖ := by
      rw [dist_eq_norm, hq_form]
      have hsub : (1 - s₀) • a + s₀ • b - b = (-(1 - s₀)) • (b - a) := by
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    have hqa_pos : 0 < dist q a := by rw [hqa_dist]; exact mul_pos hs₀_pos hba_norm
    have hqb_pos : 0 < dist q b := by rw [hqb_dist]; exact mul_pos (by linarith) hba_norm
    have hqa_ne : q ≠ a := dist_pos.mp hqa_pos
    have hqb_ne : q ≠ b := dist_pos.mp hqb_pos
    have hq_Er : q ∈ E_poly r := ⟨u₀, s₀, le_of_lt hu₀_pos, le_of_lt hs₀_pos, hus₀, hq_eq⟩
    let S_other : Set (ℝ × ℝ) := ⋃ j : {j : Fin L // j ≠ r}, E_poly j.1
    have hClosed_Sother : IsClosed S_other := isClosed_iUnion_of_finite (fun j => hClosed_E j.1)
    have hq_not_other : q ∉ S_other := by
      intro hq_mem
      rcases Set.mem_iUnion.mp hq_mem with ⟨⟨j, hj_ne⟩, hq_Ej⟩
      dsimp only at hq_Ej
      have hj_ne_val : r.val ≠ j.val := fun h => hj_ne (Fin.ext h.symm)
      by_cases hj_pred : (j.val + 1) % L = r.val
      · have hj2 : (j.val + 2) % L = (r.val + 1) % L := by
          calc (j.val + 2) % L
              = ((j.val + 1) + 1) % L := by ring_nf
            _ = ((j.val + 1) % L + 1 % L) % L := Nat.add_mod _ _ _
            _ = (r.val + 1 % L) % L := by rw [hj_pred]
            _ = (r.val + 1) % L := by rw [Nat.mod_eq_of_lt (show 1 < L by omega)]
        have hq_Er' : q ∈ segment ℝ
            (Q_sub[(j.val + 1) % L]'(Nat.mod_lt _ hL_pos))
            (Q_sub[(j.val + 2) % L]'(Nat.mod_lt _ hL_pos)) := by
          dsimp only [E_poly] at hq_Er
          rwa [hGetEq _ _ _ _ hj_pred, hGetEq _ _ _ _ hj2]
        have hq_inter := hInterAdj j ⟨hq_Ej, hq_Er'⟩
        rw [Set.mem_singleton_iff] at hq_inter
        exact hqa_ne (hq_inter.trans (hGetEq _ _ _ _ hj_pred))
      · by_cases hr_succ : (r.val + 1) % L = j.val
        · have hj2 : (r.val + 2) % L = (j.val + 1) % L := by
            calc (r.val + 2) % L
                = ((r.val + 1) + 1) % L := by ring_nf
              _ = ((r.val + 1) % L + 1 % L) % L := Nat.add_mod _ _ _
              _ = (j.val + 1 % L) % L := by rw [hr_succ]
              _ = (j.val + 1) % L := by rw [Nat.mod_eq_of_lt (show 1 < L by omega)]
          have hq_Ej' : q ∈ segment ℝ
              (Q_sub[(r.val + 1) % L]'(Nat.mod_lt _ hL_pos))
              (Q_sub[(r.val + 2) % L]'(Nat.mod_lt _ hL_pos)) := by
            dsimp only [E_poly] at hq_Ej
            rwa [hGetEq _ _ _ _ hr_succ, hGetEq _ _ _ _ hj2]
          have hq_inter := hInterAdj r ⟨hq_Er, hq_Ej'⟩
          rw [Set.mem_singleton_iff] at hq_inter
          exact hqb_ne hq_inter
        · exact Set.disjoint_left.mp (hDisjNonAdj r j hj_ne_val hr_succ hj_pred) hq_Er hq_Ej
    obtain ⟨ρ_other, hρ_other_pos, hBall_other⟩ :=
      Metric.isOpen_iff.mp hClosed_Sother.isOpen_compl q hq_not_other
    let ε_e : ℝ := min ρ_other (min (dist q a) (dist q b))
    have hε_e_pos : 0 < ε_e := lt_min hρ_other_pos (lt_min hqa_pos hqb_pos)
    have hε_le_other : ε_e ≤ ρ_other := min_le_left _ _
    have hε_le_qa : ε_e ≤ dist q a := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_le_qb : ε_e ≤ dist q b := le_trans (min_le_right _ _) (min_le_right _ _)
    let B_q : Set (ℝ × ℝ) := Metric.ball q ε_e
    have hEdgeOnBq : ∀ z ∈ B_q, z ∈ polyEdgeSet2D Q_sub ↔ z ∈ segment ℝ a b := by
      intro z hzB
      constructor
      · intro hzE
        rcases Set.mem_iUnion.mp hzE with ⟨j, hzj⟩
        by_cases hjr : j = r
        · subst hjr; exact hzj
        · exfalso
          exact hBall_other (lt_of_lt_of_le hzB hε_le_other) (Set.mem_iUnion.mpr ⟨⟨j, hjr⟩, hzj⟩)
      · intro hz_ab
        exact Set.mem_iUnion.mpr ⟨r, hz_ab⟩
    let N_ab : ℝ := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2
    have hN_ab : 0 < N_ab := by
      by_contra hle
      apply hab_ne
      ext
      · dsimp only [N_ab] at hle; nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
      · dsimp only [N_ab] at hle; nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    let f_ab : ℝ × ℝ → ℝ := fun z => det2D (b - a) (z - a)
    have hf_ab_aff : ∀ (x y : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        f_ab (u • x + v • y) = u * f_ab x + v * f_ab y := by
      intro x y u v huv
      have hu : u = 1 - v := by linarith
      rw [hu]; dsimp only [f_ab, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hZeroOnBq : ∀ z ∈ B_q, z ∈ segment ℝ a b ↔ f_ab z = 0 := by
      intro z hzB
      constructor
      · rintro ⟨u, v, _, _, huv, rfl⟩
        have hu : u = 1 - v := by linarith
        rw [hu]; dsimp only [f_ab, det2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      · intro hf0
        let t : ℝ := ((z.1 - a.1) * (b.1 - a.1) + (z.2 - a.2) * (b.2 - a.2)) / N_ab
        have hz_t : z = (1 - t) • a + t • b := by
          have hN_ne : N_ab ≠ 0 := ne_of_gt hN_ab
          have ht_mul : t * N_ab =
              (z.1 - a.1) * (b.1 - a.1) + (z.2 - a.2) * (b.2 - a.2) :=
            div_mul_cancel₀ _ hN_ne
          dsimp only [f_ab, det2D, Prod.fst_sub, Prod.snd_sub] at hf0
          ext
          · apply mul_right_cancel₀ hN_ne
            dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            calc z.1 * N_ab
                = a.1 * N_ab + (t * N_ab) * (b.1 - a.1) := by
                    rw [ht_mul]; dsimp only [N_ab]
                    linear_combination -(b.2 - a.2) * hf0
              _ = ((1 - t) * a.1 + t * b.1) * N_ab := by ring
          · apply mul_right_cancel₀ hN_ne
            dsimp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            calc z.2 * N_ab
                = a.2 * N_ab + (t * N_ab) * (b.2 - a.2) := by
                    rw [ht_mul]; dsimp only [N_ab]
                    linear_combination (b.1 - a.1) * hf0
              _ = ((1 - t) * a.2 + t * b.2) * N_ab := by ring
        have hzq_norm : |t - s₀| * ‖b - a‖ < ε_e := by
          have hd : dist z q < ε_e := hzB
          rw [dist_eq_norm, hz_t, hq_form] at hd
          have hsub : (1 - t) • a + t • b - ((1 - s₀) • a + s₀ • b) = (t - s₀) • (b - a) := by
            ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          rwa [hsub, norm_smul, Real.norm_eq_abs] at hd
        have ht0 : 0 ≤ t := by
          have h1 : |t - s₀| * ‖b - a‖ < s₀ * ‖b - a‖ := by
            linarith [hε_le_qa, hqa_dist]
          have h2 : |t - s₀| < s₀ := by nlinarith
          linarith [(abs_lt.mp h2).1]
        have ht1 : t ≤ 1 := by
          have h1 : |t - s₀| * ‖b - a‖ < (1 - s₀) * ‖b - a‖ := by
            linarith [hε_le_qb, hqb_dist]
          have h2 : |t - s₀| < 1 - s₀ := by nlinarith
          linarith [(abs_lt.mp h2).2]
        exact ⟨1 - t, t, by linarith, ht0, by ring, hz_t.symm⟩
    let H_pos : Set (ℝ × ℝ) := B_q ∩ {z | 0 < f_ab z}
    let H_neg : Set (ℝ × ℝ) := B_q ∩ {z | f_ab z < 0}
    have hConv_Hpos : Convex ℝ H_pos := by
      refine (convex_ball q ε_e).inter ?_
      intro x hx y hy u v hu hv huv
      change 0 < f_ab (u • x + v • y)
      rw [hf_ab_aff x y u v huv]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        rw [zero_mul, zero_add, hv1, one_mul]; exact hy
      · exact add_pos_of_pos_of_nonneg (mul_pos hu_pos hx) (mul_nonneg hv (le_of_lt hy))
    have hConv_Hneg : Convex ℝ H_neg := by
      refine (convex_ball q ε_e).inter ?_
      intro x hx y hy u v hu hv huv
      change f_ab (u • x + v • y) < 0
      rw [hf_ab_aff x y u v huv]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        rw [zero_mul, zero_add, hv1, one_mul]; exact hy
      · linarith [mul_neg_of_pos_of_neg hu_pos hx,
          mul_nonpos_of_nonneg_of_nonpos hv (le_of_lt hy)]
    have hDisj_Hpos : Disjoint H_pos (polyEdgeSet2D Q_sub) := by
      rw [Set.disjoint_left]
      rintro z ⟨hzB, hpos⟩ hzE
      have hf0 := (hZeroOnBq z hzB).mp ((hEdgeOnBq z hzB).mp hzE)
      change 0 < f_ab z at hpos; linarith
    have hDisj_Hneg : Disjoint H_neg (polyEdgeSet2D Q_sub) := by
      rw [Set.disjoint_left]
      rintro z ⟨hzB, hneg⟩ hzE
      have hf0 := (hZeroOnBq z hzB).mp ((hEdgeOnBq z hzB).mp hzE)
      change f_ab z < 0 at hneg; linarith
    let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)
    obtain ⟨η₀, hη₀_pos, hJump⟩ := hJumpOpen r s₀ ⟨hs₀_pos, hs₀_lt1⟩
    let η : ℝ := min (η₀ / 2) (ε_e / (2 * (‖nL‖ + 1)))
    have hDen_nL : 0 < 2 * (‖nL‖ + 1) := by linarith [norm_nonneg nL]
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos hε_e_pos hDen_nL)
    have hη_lt0 : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨hz_pos_notE, hz_neg_notE, hw_diff⟩ := hJump η hη_pos hη_lt0
    rw [← hq_form] at hz_pos_notE hz_neg_notE hw_diff
    let z_pos : ℝ × ℝ := q + η • nL
    let z_neg : ℝ × ℝ := q - η • nL
    have hηnL_lt : ‖η • nL‖ < ε_e := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hη_pos)]
      have hle : η ≤ ε_e / (2 * (‖nL‖ + 1)) := min_le_right _ _
      have hmul : η * (2 * (‖nL‖ + 1)) ≤ ε_e := by
        have := mul_le_mul_of_nonneg_right hle (le_of_lt hDen_nL)
        rwa [div_mul_cancel₀ _ (ne_of_gt hDen_nL)] at this
      nlinarith [norm_nonneg nL]
    have hz_pos_Bq : z_pos ∈ B_q := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : z_pos - q = η • nL := by dsimp only [z_pos]; abel
      rwa [this]
    have hz_neg_Bq : z_neg ∈ B_q := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : z_neg - q = -(η • nL) := by dsimp only [z_neg]; abel
      rw [this, norm_neg]; exact hηnL_lt
    have hz_pos_Hpos : z_pos ∈ H_pos := by
      refine ⟨hz_pos_Bq, ?_⟩
      change 0 < det2D (b - a) (z_pos - a)
      have hval : det2D (b - a) (z_pos - a) = η * N_ab := by
        dsimp only [z_pos, nL, N_ab, det2D]
        rw [hq_form]
        dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hval]; exact mul_pos hη_pos hN_ab
    have hz_neg_Hneg : z_neg ∈ H_neg := by
      refine ⟨hz_neg_Bq, ?_⟩
      change det2D (b - a) (z_neg - a) < 0
      have hval : det2D (b - a) (z_neg - a) = -(η * N_ab) := by
        dsimp only [z_neg, nL, N_ab, det2D]
        rw [hq_form]
        dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hval]; linarith [mul_pos hη_pos hN_ab]
    have hw_pos_or := hWRay z_pos hz_pos_notE
    have hw_neg_or := hWRay z_neg hz_neg_notE
    have hw_diff_q : wRay Q_sub z_pos - wRay Q_sub z_neg = 1 := hw_diff
    refine ⟨ε_e, hε_e_pos, ?_⟩
    intro z hzB ⟨hzNotE, hzw⟩
    have hf_ne : f_ab z ≠ 0 := by
      intro hf0
      exact hzNotE ((hEdgeOnBq z hzB).mpr ((hZeroOnBq z hzB).mpr hf0))
    rcases hσ with rfl | rfl
    · have hw_neg_0 : wRay Q_sub z_neg = 0 := by
        rcases hw_pos_or with h1 | h1 <;> rcases hw_neg_or with h2 | h2 <;> omega
      have hConstNeg := hWind.2.2.1 Q_sub hL3 H_neg hConv_Hneg.isPreconnected hDisj_Hneg
      rcases lt_or_gt_of_ne hf_ne with hlt | hgt
      · exfalso
        exact hzw (by rw [hConstNeg z ⟨hzB, hlt⟩ z_neg hz_neg_Hneg, hw_neg_0])
      · change 0 < f_ab z at hgt
        dsimp only [f_ab] at hgt
        simp only [Int.cast_one, one_mul]
        exact hgt
    · have hw_pos_0 : wRay Q_sub z_pos = 0 := by
        rcases hw_pos_or with h1 | h1 <;> rcases hw_neg_or with h2 | h2 <;> omega
      have hConstPos := hWind.2.2.1 Q_sub hL3 H_pos hConv_Hpos.isPreconnected hDisj_Hpos
      rcases lt_or_gt_of_ne hf_ne with hlt | hgt
      · change f_ab z < 0 at hlt
        dsimp only [f_ab] at hlt
        simp only [Int.cast_neg, Int.cast_one]
        linarith
      · exfalso
        exact hzw (by rw [hConstPos z ⟨hzB, hgt⟩ z_pos hz_pos_Hpos, hw_pos_0])

  
  
  
  have hPuncPreconn : ∀ (p : ℝ × ℝ) (ρ : ℝ), 0 < ρ →
      IsPreconnected (Metric.ball p ρ \ {p}) := by
    intro p ρ hρ
    let Ω_E : Set (ℝ × ℝ) := Metric.ball p ρ ∩ {z | p.1 < z.1}
    let Ω_N : Set (ℝ × ℝ) := Metric.ball p ρ ∩ {z | p.2 < z.2}
    let Ω_W : Set (ℝ × ℝ) := Metric.ball p ρ ∩ {z | z.1 < p.1}
    let Ω_S : Set (ℝ × ℝ) := Metric.ball p ρ ∩ {z | z.2 < p.2}
    have hPE : IsPreconnected Ω_E := by
      refine ((convex_ball p ρ).inter ?_).isPreconnected
      intro x hx y hy a b ha hb hab
      change p.1 < a * x.1 + b * y.1
      calc p.1 = (a + b) * p.1 := by rw [hab, one_mul]
        _ = a * p.1 + b * p.1 := by ring
        _ < a * x.1 + b * y.1 := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            simp only [hb1, zero_mul, zero_add, one_mul]; exact hy
          · linarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_mul_of_nonneg_left (le_of_lt hy) hb]
    have hPN : IsPreconnected Ω_N := by
      refine ((convex_ball p ρ).inter ?_).isPreconnected
      intro x hx y hy a b ha hb hab
      change p.2 < a * x.2 + b * y.2
      calc p.2 = (a + b) * p.2 := by rw [hab, one_mul]
        _ = a * p.2 + b * p.2 := by ring
        _ < a * x.2 + b * y.2 := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            simp only [hb1, zero_mul, zero_add, one_mul]; exact hy
          · linarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_mul_of_nonneg_left (le_of_lt hy) hb]
    have hPW_pre : IsPreconnected Ω_W := by
      refine ((convex_ball p ρ).inter ?_).isPreconnected
      intro x hx y hy a b ha hb hab
      change a * x.1 + b * y.1 < p.1
      calc a * x.1 + b * y.1
          < a * p.1 + b * p.1 := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              simp only [hb1, zero_mul, zero_add, one_mul]; exact hy
            · linarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_mul_of_nonneg_left (le_of_lt hy) hb]
        _ = (a + b) * p.1 := by ring
        _ = p.1 := by rw [hab, one_mul]
    have hPS : IsPreconnected Ω_S := by
      refine ((convex_ball p ρ).inter ?_).isPreconnected
      intro x hx y hy a b ha hb hab
      change a * x.2 + b * y.2 < p.2
      calc a * x.2 + b * y.2
          < a * p.2 + b * p.2 := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              simp only [hb1, zero_mul, zero_add, one_mul]; exact hy
            · linarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_mul_of_nonneg_left (le_of_lt hy) hb]
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    let δ : ℝ := ρ / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hCornerBall : ∀ s₁ s₂ : ℝ, |s₁| = δ → |s₂| = δ → (p.1 + s₁, p.2 + s₂) ∈ Metric.ball p ρ := by
      intro s₁ s₂ hs1 hs2
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      dsimp only [Prod.fst_sub, Prod.snd_sub]
      simp only [add_sub_cancel_left, Real.norm_eq_abs, hs1, hs2, max_self]
      dsimp only [δ]; linarith
    have hEN : IsPreconnected (Ω_E ∪ Ω_N) := by
      refine hPE.union (p.1 + δ, p.2 + δ) ?_ ?_ hPN
      · exact ⟨hCornerBall δ δ (abs_of_pos hδ) (abs_of_pos hδ), by change p.1 < p.1 + δ; linarith⟩
      · exact ⟨hCornerBall δ δ (abs_of_pos hδ) (abs_of_pos hδ), by change p.2 < p.2 + δ; linarith⟩
    have hENW : IsPreconnected ((Ω_E ∪ Ω_N) ∪ Ω_W) := by
      refine hEN.union (p.1 - δ, p.2 + δ) ?_ ?_ hPW_pre
      · right
        have hm : p.1 - δ = p.1 + (-δ) := by ring
        rw [hm]
        exact ⟨hCornerBall (-δ) δ (by rw [abs_neg, abs_of_pos hδ]) (abs_of_pos hδ),
          by change p.2 < p.2 + δ; linarith⟩
      · have hm : p.1 - δ = p.1 + (-δ) := by ring
        rw [hm]
        exact ⟨hCornerBall (-δ) δ (by rw [abs_neg, abs_of_pos hδ]) (abs_of_pos hδ),
          by change p.1 + -δ < p.1; linarith⟩
    have hENWS : IsPreconnected (((Ω_E ∪ Ω_N) ∪ Ω_W) ∪ Ω_S) := by
      refine hENW.union (p.1 - δ, p.2 - δ) ?_ ?_ hPS
      · right
        have hm1 : p.1 - δ = p.1 + (-δ) := by ring
        have hm2 : p.2 - δ = p.2 + (-δ) := by ring
        rw [hm1, hm2]
        exact ⟨hCornerBall (-δ) (-δ) (by rw [abs_neg, abs_of_pos hδ]) (by rw [abs_neg, abs_of_pos hδ]),
          by change p.1 + -δ < p.1; linarith⟩
      · have hm1 : p.1 - δ = p.1 + (-δ) := by ring
        have hm2 : p.2 - δ = p.2 + (-δ) := by ring
        rw [hm1, hm2]
        exact ⟨hCornerBall (-δ) (-δ) (by rw [abs_neg, abs_of_pos hδ]) (by rw [abs_neg, abs_of_pos hδ]),
          by change p.2 + -δ < p.2; linarith⟩
    have hEqPunc : Metric.ball p ρ \ {p} = (((Ω_E ∪ Ω_N) ∪ Ω_W) ∪ Ω_S) := by
      ext z
      constructor
      · rintro ⟨hzB, hzNe⟩
        rw [Set.mem_singleton_iff] at hzNe
        by_cases h1 : z.1 = p.1
        · have h2 : z.2 ≠ p.2 := fun h2 => hzNe (Prod.ext h1 h2)
          rcases lt_or_gt_of_ne h2 with hlt | hgt
          · exact Or.inr ⟨hzB, hlt⟩
          · exact Or.inl (Or.inl (Or.inr ⟨hzB, hgt⟩))
        · rcases lt_or_gt_of_ne h1 with hlt | hgt
          · exact Or.inl (Or.inr ⟨hzB, hlt⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨hzB, hgt⟩))
      · rintro (((⟨hzB, hgt1⟩ | ⟨hzB, hgt2⟩) | ⟨hzB, hlt1⟩) | ⟨hzB, hlt2⟩)
        · refine ⟨hzB, fun hEq => ?_⟩
          rw [Set.mem_singleton_iff] at hEq; change p.1 < z.1 at hgt1; rw [hEq] at hgt1; linarith
        · refine ⟨hzB, fun hEq => ?_⟩
          rw [Set.mem_singleton_iff] at hEq; change p.2 < z.2 at hgt2; rw [hEq] at hgt2; linarith
        · refine ⟨hzB, fun hEq => ?_⟩
          rw [Set.mem_singleton_iff] at hEq; change z.1 < p.1 at hlt1; rw [hEq] at hlt1; linarith
        · refine ⟨hzB, fun hEq => ?_⟩
          rw [Set.mem_singleton_iff] at hEq; change z.2 < p.2 at hlt2; rw [hEq] at hlt2; linarith
    rw [hEqPunc]
    exact hENWS

  have hCycShift : ∀ A B C : ℝ × ℝ,
      det2D (C - B) (A - B) = det2D (B - A) (C - A) ∧
      triHull2D (B, C, A) = triHull2D (A, B, C) ∧
      triInt2D (B, C, A) = triInt2D (A, B, C) := by
    intro A B C
    have h1 : det2D (C - B) (A - B) = det2D (B - A) (C - A) := by
      dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    have hSet : ({B, C, A} : Set (ℝ × ℝ)) = {A, B, C} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h2 : triHull2D (B, C, A) = triHull2D (A, B, C) := by
      dsimp only [triHull2D]; rw [hSet]
    have hEdg : triEdges2D (B, C, A) = triEdges2D (A, B, C) := by
      dsimp only [triEdges2D]
      ext z; simp only [Set.mem_union]; tauto
    have h3 : triInt2D (B, C, A) = triInt2D (A, B, C) := by
      dsimp only [triInt2D]; rw [h2, hEdg]
    exact ⟨h1, h2, h3⟩

  let dirEdges := tris.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
  let bdryEdges := (List.range L).map (fun r => (bdryIdx r, bdryIdx ((r + 1) % L)))
  have hDisjNe : ∀ τ₁ ∈ tris, ∀ τ₂ ∈ tris, τ₁ ≠ τ₂ →
      Disjoint (triInt2D (V τ₁.1, V τ₁.2.1, V τ₁.2.2))
               (triInt2D (V τ₂.1, V τ₂.2.1, V τ₂.2.2)) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hne
    rcases List.mem_iff_getElem.mp hτ₁ with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hτ₂ with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    have hPW_idx := List.pairwise_iff_getElem.mp hPW
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hPW_idx i j hi hj hlt
    · exact (hPW_idx j i hj hi hgt).symm

  have hVertNorm : ∀ (α : Fin K) (τ : Fin K × Fin K × Fin K),
      τ ∈ tris → (α = τ.1 ∨ α = τ.2.1 ∨ α = τ.2.2) →
      ∃ β γ : Fin K,
        0 < (σ : ℝ) * det2D (V β - V α) (V γ - V α) ∧
        triHull2D (V α, V β, V γ) = triHull2D (V τ.1, V τ.2.1, V τ.2.2) ∧
        triInt2D (V α, V β, V γ) = triInt2D (V τ.1, V τ.2.1, V τ.2.2) ∧
        (α, β) ∈ dirEdges ∧ (γ, α) ∈ dirEdges := by
    intro α τ hτ hα
    have hDetτ := hDet τ hτ
    rcases hα with rfl | rfl | rfl
    · refine ⟨τ.2.1, τ.2.2, hDetτ, rfl, rfl, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
      · exact List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
    · obtain ⟨hd1, hh1, hi1⟩ := hCycShift (V τ.1) (V τ.2.1) (V τ.2.2)
      refine ⟨τ.2.2, τ.1, by rwa [hd1], hh1, hi1, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
      · exact List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
    · obtain ⟨hd1, hh1, hi1⟩ := hCycShift (V τ.1) (V τ.2.1) (V τ.2.2)
      obtain ⟨hd2, hh2, hi2⟩ := hCycShift (V τ.2.1) (V τ.2.2) (V τ.1)
      refine ⟨τ.1, τ.2.1, by rwa [hd2, hd1], hh2.trans hh1, hi2.trans hi1, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
      · exact List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩

  have hEdgeDichot : ∀ u v : Fin K, (u, v) ∈ dirEdges →
      ((u, v) ∈ bdryEdges ∧
        (∃ r : Fin L, u = bdryIdx r.val ∧ v = bdryIdx ((r.val + 1) % L)) ∧
        segment ℝ (V u) (V v) ⊆ polyEdgeSet2D Q_sub) ∨
      ((u, v) ∉ bdryEdges ∧
        ∃ τ' ∈ tris, ∃ w : Fin K,
          (u = τ'.1 ∨ u = τ'.2.1 ∨ u = τ'.2.2) ∧
          (v = τ'.1 ∨ v = τ'.2.1 ∨ v = τ'.2.2) ∧
          0 < (σ : ℝ) * det2D (V u - V v) (V w - V v) ∧
          triHull2D (V v, V u, V w) = triHull2D (V τ'.1, V τ'.2.1, V τ'.2.2) ∧
          triInt2D (V v, V u, V w) = triInt2D (V τ'.1, V τ'.2.1, V τ'.2.2)) := by
    intro u v huv
    by_cases hbdry : (u, v) ∈ bdryEdges
    · left
      rcases List.mem_map.mp hbdry with ⟨r_nat, hr_range, hpair⟩
      have hr_lt : r_nat < L := List.mem_range.mp hr_range
      let r_fin : Fin L := ⟨r_nat, hr_lt⟩
      let r_next : Fin L := ⟨(r_nat + 1) % L, Nat.mod_lt _ hL_pos⟩
      have hu_eq : u = bdryIdx r_fin.val := (Prod.mk.inj hpair).1.symm
      have hv_eq : v = bdryIdx ((r_fin.val + 1) % L) := (Prod.mk.inj hpair).2.symm
      refine ⟨hbdry, ⟨r_fin, hu_eq, hv_eq⟩, ?_⟩
      intro z hz
      have hVu : V u = Q_sub[r_fin.val]'r_fin.isLt := by rw [hu_eq]; exact hBdry r_fin
      have hVv : V v = Q_sub[(r_fin.val + 1) % L]'(Nat.mod_lt _ hL_pos) := by
        rw [hv_eq]; exact hBdry r_next
      rw [hVu, hVv] at hz
      exact Set.mem_iUnion.mpr ⟨r_fin, hz⟩
    · right
      refine ⟨hbdry, ?_⟩
      have huv_rhs : (u, v) ∈ bdryEdges ++ intEdges ++ intEdges.map Prod.swap :=
        (hEdges.2.mem_iff).mp huv
      have hvu_rhs : (v, u) ∈ bdryEdges ++ intEdges ++ intEdges.map Prod.swap := by
        rcases List.mem_append.mp huv_rhs with hleft | hswap
        · rcases List.mem_append.mp hleft with hb | hint
          · exfalso; exact hbdry hb
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨(u, v), hint, rfl⟩)
        · rcases List.mem_map.mp hswap with ⟨⟨e1, e2⟩, he_int, hsw_eq⟩
          dsimp only [Prod.swap] at hsw_eq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsw_eq
          exact List.mem_append_left _ (List.mem_append_right _ he_int)
      have hvu_dir : (v, u) ∈ dirEdges := (hEdges.2.mem_iff).mpr hvu_rhs
      rcases List.mem_flatMap.mp hvu_dir with ⟨τ', hτ', hmem3⟩
      have hDet' := hDet τ' hτ'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem3
      rcases hmem3 with h1 | h2 | h3
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        exact ⟨τ', hτ', τ'.2.2, Or.inr (Or.inl rfl), Or.inl rfl, hDet', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        obtain ⟨hd1, hh1, hi1⟩ := hCycShift (V τ'.1) (V τ'.2.1) (V τ'.2.2)
        exact ⟨τ', hτ', τ'.1, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl),
          by rwa [hd1], hh1, hi1⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
        obtain ⟨hd1, hh1, hi1⟩ := hCycShift (V τ'.1) (V τ'.2.1) (V τ'.2.2)
        obtain ⟨hd2, hh2, hi2⟩ := hCycShift (V τ'.2.1) (V τ'.2.2) (V τ'.1)
        exact ⟨τ', hτ', τ'.2.1, Or.inl rfl, Or.inr (Or.inr rfl),
          by rwa [hd2, hd1], hh2.trans hh1, hi2.trans hi1⟩

  
  
  
  have hDiamond : ∀ (u v c : Fin K) (τ : Fin K × Fin K × Fin K),
      τ ∈ tris →
      (u, v) ∈ dirEdges →
      (u, v) ∉ bdryEdges →
      0 < (σ : ℝ) * det2D (V v - V u) (V c - V u) →
      triInt2D (V u, V v, V c) = triInt2D (V τ.1, V τ.2.1, V τ.2.2) →
      ∀ q ∈ openSegment ℝ (V u) (V v),
        ∃ τ' ∈ tris,
          (u = τ'.1 ∨ u = τ'.2.1 ∨ u = τ'.2.2) ∧
          (v = τ'.1 ∨ v = τ'.2.1 ∨ v = τ'.2.2) ∧
          ∃ ε_d : ℝ, 0 < ε_d ∧
            ∀ z ∈ Metric.ball q ε_d,
              z ∈ triInt2D (V τ.1, V τ.2.1, V τ.2.2) ∨
              z ∈ openSegment ℝ (V u) (V v) ∨
              z ∈ triInt2D (V τ'.1, V τ'.2.1, V τ'.2.2) := by
    intro u v c τ _hτ huv_dir huv_notB hDet_uvc hInt_uvc q hq
    rcases hEdgeDichot u v huv_dir with ⟨hb, _, _⟩ | ⟨_, τ', hτ', w, hu_in, hv_in, hDet_vuw, _, hInt_vuw⟩
    · exfalso; exact huv_notB hb
    · obtain ⟨ε₁, hε₁_pos, hHalf₁⟩ :=
        (hTriTool (V u) (V v) (V c) hDet_uvc).2.2.2.2.2 q hq
      have hq_symm : q ∈ openSegment ℝ (V v) (V u) := by
        rwa [openSegment_symm ℝ (V v) (V u)]
      obtain ⟨ε₂, hε₂_pos, hHalf₂⟩ :=
        (hTriTool (V v) (V u) (V w) hDet_vuw).2.2.2.2.2 q hq_symm
      refine ⟨τ', hτ', hu_in, hv_in, min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, ?_⟩
      intro z hz
      have hz1 : z ∈ Metric.ball q ε₁ :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
      have hz2 : z ∈ Metric.ball q ε₂ :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _))
      have hDetFlip : det2D (V u - V v) (z - V v) = -det2D (V v - V u) (z - V u) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rcases lt_trichotomy ((σ : ℝ) * det2D (V v - V u) (z - V u)) 0 with hneg | hzero | hpos
      · right; right
        rw [← hInt_vuw]
        apply (hHalf₂ z hz2).1
        rw [hDetFlip]
        linarith
      · right; left
        apply (hHalf₁ z hz1).2
        rcases mul_eq_zero.mp hzero with hσ0 | hd0
        · exfalso; exact hσ_ne_zero (by exact_mod_cast hσ0)
        · exact hd0
      · left
        rw [← hInt_uvc]
        exact (hHalf₁ z hz1).1 hpos

  have hIntSubHull : ∀ τ : Fin K × Fin K × Fin K,
      triInt2D (V τ.1, V τ.2.1, V τ.2.2) ⊆ triHull2D (V τ.1, V τ.2.1, V τ.2.2) :=
    fun _ _ hz => hz.1

  have hClosedListUnion : ∀ (ts : List (Fin K × Fin K × Fin K)),
      (∀ τ ∈ ts, τ ∈ tris) →
      IsClosed (⋃ τ ∈ ts, triHull2D (V τ.1, V τ.2.1, V τ.2.2)) := by
    intro ts
    induction ts with
    | nil =>
      intro _
      simp
    | cons hd tl ih =>
      intro hSub
      have hEq : (⋃ τ ∈ hd :: tl, triHull2D (V τ.1, V τ.2.1, V τ.2.2)) =
          triHull2D (V hd.1, V hd.2.1, V hd.2.2) ∪
            (⋃ τ ∈ tl, triHull2D (V τ.1, V τ.2.1, V τ.2.2)) := by
        ext z
        simp only [List.mem_cons, Set.mem_iUnion, Set.mem_union]
        exact ⟨fun ⟨i, hi, hz⟩ =>
                 hi.elim (fun h => Or.inl (h ▸ hz)) (fun h => Or.inr ⟨i, h, hz⟩),
               fun h =>
                 h.elim (fun hz => ⟨hd, Or.inl rfl, hz⟩) (fun ⟨i, hi, hz⟩ => ⟨i, Or.inr hi, hz⟩)⟩
      rw [hEq]
      exact (hTriTool _ _ _ (hDet hd (hSub hd (List.mem_cons_self)))).1.union
        (ih (fun τ hτ => hSub τ (List.mem_cons_of_mem hd hτ)))

  have hMasterInc : ∀ (α : Fin K) (τ'' : Fin K × Fin K × Fin K),
      τ'' ∈ tris →
      (V α ∈ triHull2D (V τ''.1, V τ''.2.1, V τ''.2.2) ↔
        (α = τ''.1 ∨ α = τ''.2.1 ∨ α = τ''.2.2)) := by
    intro α τ'' hτ''
    constructor
    · intro hp_in
      let p : ℝ × ℝ := V α
      let incTris := tris.filter (fun τ => decide (α = τ.1 ∨ α = τ.2.1 ∨ α = τ.2.2))
      have hMemInc : ∀ τ, τ ∈ incTris ↔ τ ∈ tris ∧ (α = τ.1 ∨ α = τ.2.1 ∨ α = τ.2.2) := by
        intro τ
        simp only [incTris, List.mem_filter, decide_eq_true_eq]
      let U_α : Set (ℝ × ℝ) := ⋃ τ ∈ incTris, triHull2D (V τ.1, V τ.2.1, V τ.2.2)
      have hSub_Uα : ∀ τ ∈ incTris, triHull2D (V τ.1, V τ.2.1, V τ.2.2) ⊆ U_α :=
        fun τ hτ _ hz => Set.mem_iUnion₂.mpr ⟨τ, hτ, hz⟩
      have hClosed_Uα : IsClosed U_α :=
        hClosedListUnion incTris (fun τ hτ => ((hMemInc τ).mp hτ).1)
      obtain ⟨τ₀, hτ₀_tris, hα_τ₀⟩ := hVertInc α
      have hτ₀_inc : τ₀ ∈ incTris := (hMemInc τ₀).mpr ⟨hτ₀_tris, hα_τ₀⟩
      have hp_τ₀ : p ∈ triHull2D (V τ₀.1, V τ₀.2.1, V τ₀.2.2) := by
        dsimp only [p, triHull2D]
        apply subset_convexHull ℝ
        rcases hα_τ₀ with rfl | rfl | rfl <;> simp
      have hp_Uα : p ∈ U_α := Set.mem_biUnion hτ₀_inc hp_τ₀
      have hStarList : ∀ (ts : List (Fin K × Fin K × Fin K)),
          (∀ τ ∈ ts, τ ∈ incTris) →
          ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
            ∀ τ ∈ ts, ∀ q ∈ Metric.ball p ρ₁ ∩ triHull2D (V τ.1, V τ.2.1, V τ.2.2),
              q = p ∨ q ∈ triInt2D (V τ.1, V τ.2.1, V τ.2.2) ∨
              (∃ β γ : Fin K,
                0 < (σ : ℝ) * det2D (V β - p) (V γ - p) ∧
                triHull2D (p, V β, V γ) = triHull2D (V τ.1, V τ.2.1, V τ.2.2) ∧
                triInt2D (p, V β, V γ) = triInt2D (V τ.1, V τ.2.1, V τ.2.2) ∧
                (α, β) ∈ dirEdges ∧ q ∈ openSegment ℝ p (V β)) ∨
              (∃ β γ : Fin K,
                0 < (σ : ℝ) * det2D (V β - p) (V γ - p) ∧
                triHull2D (p, V β, V γ) = triHull2D (V τ.1, V τ.2.1, V τ.2.2) ∧
                triInt2D (p, V β, V γ) = triInt2D (V τ.1, V τ.2.1, V τ.2.2) ∧
                (γ, α) ∈ dirEdges ∧ q ∈ openSegment ℝ p (V γ)) := by
        intro ts
        induction ts with
        | nil =>
          intro _
          exact ⟨1, zero_lt_one, by simp⟩
        | cons hd tl ih =>
          intro hSub
          obtain ⟨hd_tris, hα_hd⟩ := (hMemInc hd).mp (hSub hd List.mem_cons_self)
          obtain ⟨β, γ, hDet_βγ, hHull_βγ, hInt_βγ, h_αβ, h_γα⟩ :=
            hVertNorm α hd hd_tris hα_hd
          obtain ⟨ρ_hd, hρ_hd_pos, hStar_hd⟩ :=
            (hTriTool p (V β) (V γ) hDet_βγ).2.2.2.2.1
          obtain ⟨ρ_tl, hρ_tl_pos, hStar_tl⟩ :=
            ih (fun τ hτ => hSub τ (List.mem_cons_of_mem hd hτ))
          refine ⟨min ρ_hd ρ_tl, lt_min hρ_hd_pos hρ_tl_pos, ?_⟩
          intro τ hτ_cons q ⟨hq_ball, hq_hull⟩
          rcases List.mem_cons.mp hτ_cons with rfl | hτ_tl
          · have hq_ball1 : q ∈ Metric.ball p ρ_hd :=
              Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hq_ball) (min_le_left _ _))
            rw [← hHull_βγ] at hq_hull
            rcases hStar_hd q ⟨hq_ball1, hq_hull⟩ with rfl | hInt | hSeg1 | hSeg2
            · exact Or.inl rfl
            · rw [hInt_βγ] at hInt; exact Or.inr (Or.inl hInt)
            · exact Or.inr (Or.inr (Or.inl ⟨β, γ, hDet_βγ, hHull_βγ, hInt_βγ, h_αβ, hSeg1⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨β, γ, hDet_βγ, hHull_βγ, hInt_βγ, h_γα, hSeg2⟩))
          · exact hStar_tl τ hτ_tl q
              ⟨Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hq_ball) (min_le_right _ _)),
               hq_hull⟩
      obtain ⟨ρ₁, hρ₁_pos, hStarInc⟩ := hStarList incTris (fun _ h => h)
      have hLocalOpen : ∀ q ∈ Metric.ball p ρ₁ ∩ U_α,
          q ≠ p →
          ((¬ ∃ r : Fin L, bdryIdx r.val = α) ∨ q ∉ polyEdgeSet2D Q_sub) →
          q ∈ interior U_α := by
        rintro q ⟨hq_ball, hq_U⟩ hq_ne hCond
        rcases Set.mem_iUnion₂.mp hq_U with ⟨τ, hτ_inc, hq_hull⟩
        obtain ⟨hτ_tris, _⟩ := (hMemInc τ).mp hτ_inc
        rcases hStarInc τ hτ_inc q ⟨hq_ball, hq_hull⟩ with rfl | hInt | hSpoke1 | hSpoke2
        · exfalso; exact hq_ne rfl
        · exact interior_maximal
            ((hIntSubHull τ).trans (hSub_Uα τ hτ_inc))
            (hTriTool _ _ _ (hDet τ hτ_tris)).2.1 hInt
        · obtain ⟨β, γ, hDet_βγ, hHull_βγ, hInt_βγ, h_αβ, hq_seg⟩ := hSpoke1
          have hnot_bdry : (α, β) ∉ bdryEdges := by
            intro h_in_b
            rcases hEdgeDichot α β h_αβ with ⟨_, ⟨r, hr_α, _⟩, hSegSub⟩ | ⟨hnb, _⟩
            · have hq_in_E : q ∈ polyEdgeSet2D Q_sub :=
                hSegSub (openSegment_subset_segment ℝ p (V β) hq_seg)
              rcases hCond with hNoR | hNotE
              · exact hNoR ⟨r, hr_α.symm⟩
              · exact hNotE hq_in_E
            · exact hnb h_in_b
          obtain ⟨τ', hτ'_tris, hα_τ', _, ε_d, hε_d_pos, hBall_d⟩ :=
            hDiamond α β γ τ hτ_tris h_αβ hnot_bdry hDet_βγ hInt_βγ q hq_seg
          have hτ'_inc : τ' ∈ incTris := (hMemInc τ').mpr ⟨hτ'_tris, hα_τ'⟩
          rw [mem_interior]
          refine ⟨Metric.ball q ε_d, ?_, Metric.isOpen_ball, Metric.mem_ball_self hε_d_pos⟩
          intro z hz
          rcases hBall_d z hz with hz_int1 | hz_seg | hz_int2
          · exact Set.mem_biUnion hτ_inc (hIntSubHull τ hz_int1)
          · have hz_seg_cl : z ∈ segment ℝ p (V β) :=
              openSegment_subset_segment ℝ p (V β) hz_seg
            have hSeg_hull : segment ℝ p (V β) ⊆ triHull2D (p, V β, V γ) := by
              rw [← convexHull_pair]
              exact convexHull_mono (fun w hw => by rcases hw with rfl | rfl <;> simp)
            exact Set.mem_biUnion hτ_inc (hHull_βγ ▸ hSeg_hull hz_seg_cl)
          · exact Set.mem_biUnion hτ'_inc (hIntSubHull τ' hz_int2)
        · obtain ⟨β, γ, hDet_βγ, hHull_βγ, hInt_βγ, h_γα, hq_seg⟩ := hSpoke2
          have hnot_bdry : (γ, α) ∉ bdryEdges := by
            intro h_in_b
            rcases hEdgeDichot γ α h_γα with ⟨_, ⟨r, _, hr_α⟩, hSegSub⟩ | ⟨hnb, _⟩
            · have hq_seg_symm : q ∈ openSegment ℝ (V γ) p := by
                rwa [openSegment_symm ℝ (V γ) p]
              have hq_in_E : q ∈ polyEdgeSet2D Q_sub :=
                hSegSub (openSegment_subset_segment ℝ (V γ) p hq_seg_symm)
              let r_next : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ hL_pos⟩
              rcases hCond with hNoR | hNotE
              · exact hNoR ⟨r_next, hr_α.symm⟩
              · exact hNotE hq_in_E
            · exact hnb h_in_b
          obtain ⟨hd1, _, hi1⟩ := hCycShift p (V β) (V γ)
          obtain ⟨hd2, _, hi2⟩ := hCycShift (V β) (V γ) p
          have hDet_γαβ : 0 < (σ : ℝ) * det2D (p - V γ) (V β - V γ) := by
            rwa [hd2, hd1]
          have hInt_γαβ : triInt2D (V γ, p, V β) = triInt2D (V τ.1, V τ.2.1, V τ.2.2) :=
            (hi2.trans hi1).trans hInt_βγ
          have hq_seg_symm : q ∈ openSegment ℝ (V γ) p := by
            rwa [openSegment_symm ℝ (V γ) p]
          obtain ⟨τ', hτ'_tris, _, hα_τ', ε_d, hε_d_pos, hBall_d⟩ :=
            hDiamond γ α β τ hτ_tris h_γα hnot_bdry hDet_γαβ hInt_γαβ q hq_seg_symm
          have hτ'_inc : τ' ∈ incTris := (hMemInc τ').mpr ⟨hτ'_tris, hα_τ'⟩
          rw [mem_interior]
          refine ⟨Metric.ball q ε_d, ?_, Metric.isOpen_ball, Metric.mem_ball_self hε_d_pos⟩
          intro z hz
          rcases hBall_d z hz with hz_int1 | hz_seg | hz_int2
          · exact Set.mem_biUnion hτ_inc (hIntSubHull τ hz_int1)
          · have hz_seg_cl : z ∈ segment ℝ (V γ) p :=
              openSegment_subset_segment ℝ (V γ) p hz_seg
            rw [segment_symm ℝ (V γ) p] at hz_seg_cl
            have hSeg_hull : segment ℝ p (V γ) ⊆ triHull2D (p, V β, V γ) := by
              rw [← convexHull_pair]
              exact convexHull_mono (fun w hw => by rcases hw with rfl | rfl <;> simp)
            exact Set.mem_biUnion hτ_inc (hHull_βγ ▸ hSeg_hull hz_seg_cl)
          · exact Set.mem_biUnion hτ'_inc (hIntSubHull τ' hz_int2)
      have hDisjIntCompl : Disjoint (interior U_α) (U_αᶜ) := by
        rw [Set.disjoint_left]
        exact fun _ hx hxc => hxc (interior_subset hx)
      have hp_edges_τ₀ : p ∈ triEdges2D (V τ₀.1, V τ₀.2.1, V τ₀.2.2) := by
        dsimp only [p, triEdges2D]
        rcases hα_τ₀ with rfl | rfl | rfl
        · exact Or.inl (Or.inl (left_mem_segment ℝ _ _))
        · exact Or.inl (Or.inr (left_mem_segment ℝ _ _))
        · exact Or.inr (left_mem_segment ℝ _ _)
      have hStarCover : ∃ ρ_star : ℝ, 0 < ρ_star ∧
          Metric.ball p ρ_star ∩ jordanInt2D Q_sub ⊆ U_α := by
        by_cases hBdryVert : ∃ r : Fin L, bdryIdx r.val = α
        · obtain ⟨r, hr_α⟩ := hBdryVert
          have hp_Qr : p = Q_sub[r.val]'r.isLt := by
            dsimp only [p]; rw [← hr_α]; exact hBdry r
          obtain ⟨ρ, hρ_pos, hρ_le1, _, hPre_Sin⟩ := hBdrySector r ρ₁ hρ₁_pos
          rw [← hp_Qr] at hPre_Sin
          let S_in : Set (ℝ × ℝ) := Metric.ball p ρ ∩ jordanInt2D Q_sub
          have hp_poly : p ∈ polyEdgeSet2D Q_sub := by
            rw [hp_Qr]
            exact Set.mem_iUnion.mpr ⟨r, left_mem_segment ℝ _ _⟩
          have hSin_union : S_in ⊆ interior U_α ∪ U_αᶜ := by
            intro q ⟨hq_ball, hq_notE, _⟩
            by_cases hqU : q ∈ U_α
            · left
              have hq_ne : q ≠ p := fun hEq => hq_notE (hEq ▸ hp_poly)
              exact hLocalOpen q
                ⟨Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hq_ball) hρ_le1), hqU⟩
                hq_ne (Or.inr hq_notE)
            · exact Or.inr hqU
          obtain ⟨z₀, hz₀_ball, hz₀_int⟩ :=
            (hTriTool _ _ _ (hDet τ₀ hτ₀_tris)).2.2.1 p hp_τ₀ ρ hρ_pos
          have hz₀_Sin : z₀ ∈ S_in := ⟨hz₀_ball, hIntSub τ₀ hτ₀_tris hz₀_int⟩
          have hz₀_intU : z₀ ∈ interior U_α :=
            interior_maximal
              ((hIntSubHull τ₀).trans (hSub_Uα τ₀ hτ₀_inc))
              (hTriTool _ _ _ (hDet τ₀ hτ₀_tris)).2.1 hz₀_int
          have hSubInt : S_in ⊆ interior U_α :=
            hPre_Sin.subset_left_of_subset_union
              isOpen_interior hClosed_Uα.isOpen_compl hDisjIntCompl hSin_union
              ⟨z₀, hz₀_Sin, hz₀_intU⟩
          exact ⟨ρ, hρ_pos, fun q hq => interior_subset (hSubInt hq)⟩
        · let Ω : Set (ℝ × ℝ) := Metric.ball p ρ₁ \ {p}
          have hPre_Ω : IsPreconnected Ω := hPuncPreconn p ρ₁ hρ₁_pos
          have hΩ_union : Ω ⊆ interior U_α ∪ U_αᶜ := by
            intro q ⟨hq_ball, hq_ne⟩
            rw [Set.mem_singleton_iff] at hq_ne
            by_cases hqU : q ∈ U_α
            · exact Or.inl (hLocalOpen q ⟨hq_ball, hqU⟩ hq_ne (Or.inl hBdryVert))
            · exact Or.inr hqU
          obtain ⟨z₀, hz₀_ball, hz₀_int⟩ :=
            (hTriTool _ _ _ (hDet τ₀ hτ₀_tris)).2.2.1 p hp_τ₀ ρ₁ hρ₁_pos
          have hz₀_ne : z₀ ≠ p := fun hEq => hz₀_int.2 (hEq ▸ hp_edges_τ₀)
          have hz₀_Ω : z₀ ∈ Ω := ⟨hz₀_ball, hz₀_ne⟩
          have hz₀_intU : z₀ ∈ interior U_α :=
            interior_maximal
              ((hIntSubHull τ₀).trans (hSub_Uα τ₀ hτ₀_inc))
              (hTriTool _ _ _ (hDet τ₀ hτ₀_tris)).2.1 hz₀_int
          have hSubInt : Ω ⊆ interior U_α :=
            hPre_Ω.subset_left_of_subset_union
              isOpen_interior hClosed_Uα.isOpen_compl hDisjIntCompl hΩ_union
              ⟨z₀, hz₀_Ω, hz₀_intU⟩
          refine ⟨ρ₁, hρ₁_pos, ?_⟩
          intro q ⟨hq_ball, _⟩
          by_cases hqp : q = p
          · rwa [hqp]
          · exact interior_subset (hSubInt ⟨hq_ball, hqp⟩)
      obtain ⟨ρ_star, hρ_star_pos, hCover⟩ := hStarCover
      obtain ⟨z₀, hz₀_ball, hz₀_int⟩ :=
        (hTriTool _ _ _ (hDet τ'' hτ'')).2.2.1 p hp_in ρ_star hρ_star_pos
      have hOpenTarget : IsOpen (Metric.ball p ρ_star ∩ triInt2D (V τ''.1, V τ''.2.1, V τ''.2.2)) :=
        Metric.isOpen_ball.inter (hTriTool _ _ _ (hDet τ'' hτ'')).2.1
      obtain ⟨r_z, hr_z_pos, hBall_z⟩ :=
        Metric.isOpen_iff.mp hOpenTarget z₀ ⟨hz₀_ball, hz₀_int⟩
      let segsInc : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
        incTris.flatMap (fun τ => [(V τ.1, V τ.2.1), (V τ.2.1, V τ.2.2), (V τ.2.2, V τ.1)])
      obtain ⟨w, hw_dist, hw_avoid⟩ := hSegAvoid z₀ r_z hr_z_pos segsInc
      obtain ⟨hw_ball_p, hw_int_τ''⟩ := hBall_z hw_dist
      have hw_Uα : w ∈ U_α := hCover ⟨hw_ball_p, hIntSub τ'' hτ'' hw_int_τ''⟩
      rcases Set.mem_iUnion₂.mp hw_Uα with ⟨τ, hτ_inc, hw_hull_τ⟩
      have hw_not_edges : w ∉ triEdges2D (V τ.1, V τ.2.1, V τ.2.2) := by
        rintro ((h12 | h23) | h31)
        · exact hw_avoid (V τ.1, V τ.2.1) (List.mem_flatMap.mpr ⟨τ, hτ_inc, by simp⟩) h12
        · exact hw_avoid (V τ.2.1, V τ.2.2) (List.mem_flatMap.mpr ⟨τ, hτ_inc, by simp⟩) h23
        · exact hw_avoid (V τ.2.2, V τ.1) (List.mem_flatMap.mpr ⟨τ, hτ_inc, by simp⟩) h31
      have hw_int_τ : w ∈ triInt2D (V τ.1, V τ.2.1, V τ.2.2) := ⟨hw_hull_τ, hw_not_edges⟩
      obtain ⟨hτ_tris, hα_τ⟩ := (hMemInc τ).mp hτ_inc
      have hEq_τ : τ'' = τ := by
        by_contra hne
        exact Set.disjoint_left.mp (hDisjNe τ'' hτ'' τ hτ_tris hne) hw_int_τ'' hw_int_τ
      rwa [hEq_τ]
    · intro hα
      apply subset_convexHull ℝ
      rcases hα with rfl | rfl | rfl <;> simp

  have hInjV : Function.Injective V := by
    intro α₁ α₂ hV_eq
    obtain ⟨τ, hτ_tris, hα₂_τ⟩ := hVertInc α₂
    have hVα₂_in : V α₂ ∈ triHull2D (V τ.1, V τ.2.1, V τ.2.2) :=
      (hMasterInc α₂ τ hτ_tris).mpr hα₂_τ
    have hVα₁_in : V α₁ ∈ triHull2D (V τ.1, V τ.2.1, V τ.2.2) := by
      rwa [hV_eq]
    have hα₁_τ := (hMasterInc α₁ τ hτ_tris).mp hVα₁_in
    have hDetτ := hDet τ hτ_tris
    have hNe12 : V τ.1 ≠ V τ.2.1 := by
      intro hEq; have : det2D (V τ.2.1 - V τ.1) (V τ.2.2 - V τ.1) = 0 := by
        rw [hEq]; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this, mul_zero] at hDetτ; linarith
    have hNe13 : V τ.1 ≠ V τ.2.2 := by
      intro hEq; have : det2D (V τ.2.1 - V τ.1) (V τ.2.2 - V τ.1) = 0 := by
        rw [hEq]; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this, mul_zero] at hDetτ; linarith
    have hNe23 : V τ.2.1 ≠ V τ.2.2 := by
      intro hEq; have : det2D (V τ.2.1 - V τ.1) (V τ.2.2 - V τ.1) = 0 := by
        rw [hEq]; simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this, mul_zero] at hDetτ; linarith
    rcases hα₁_τ with rfl | rfl | rfl <;> rcases hα₂_τ with rfl | rfl | rfl
    · rfl
    · exfalso; exact hNe12 hV_eq
    · exfalso; exact hNe13 hV_eq
    · exfalso; exact hNe12 hV_eq.symm
    · rfl
    · exfalso; exact hNe23 hV_eq
    · exfalso; exact hNe13 hV_eq.symm
    · exfalso; exact hNe23 hV_eq.symm
    · rfl

  have hEdgeConforming : ∀ (τ₁ τ₂ : Fin K × Fin K × Fin K),
      τ₁ ∈ tris → τ₂ ∈ tris → τ₁ ≠ τ₂ →
      ∀ (a b c₁ : Fin K),
        (a = τ₁.1 ∨ a = τ₁.2.1 ∨ a = τ₁.2.2) →
        (b = τ₁.1 ∨ b = τ₁.2.1 ∨ b = τ₁.2.2) →
        (a, b) ∈ dirEdges →
        0 < (σ : ℝ) * det2D (V b - V a) (V c₁ - V a) →
        triInt2D (V a, V b, V c₁) = triInt2D (V τ₁.1, V τ₁.2.1, V τ₁.2.2) →
        ∀ q ∈ openSegment ℝ (V a) (V b),
          q ∈ triHull2D (V τ₂.1, V τ₂.2.1, V τ₂.2.2) →
          q ∈ convexHull ℝ
            (V '' (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2})) := by
    intro τ₁ τ₂ hτ₁ hτ₂ hne12 a b c₁ ha₁ hb₁ hab_dir hDet_abc hInt_abc q hq_seg hq_hull2
    have hDisj12 := hDisjNe τ₁ hτ₁ τ₂ hτ₂ hne12
    rcases hEdgeDichot a b hab_dir with ⟨_, ⟨r, hr_a, hr_b⟩, _⟩ | ⟨hab_notB, _⟩
    · exfalso
      let r_next : Fin L := ⟨(r.val + 1) % L, Nat.mod_lt _ hL_pos⟩
      have hVa : V a = Q_sub[r.val]'r.isLt := by rw [hr_a]; exact hBdry r
      have hVb : V b = Q_sub[(r.val + 1) % L]'(Nat.mod_lt _ hL_pos) := by
        rw [hr_b]; exact hBdry r_next
      have hq_seg_Q : q ∈ openSegment ℝ
          (Q_sub[r.val]'r.isLt) (Q_sub[(r.val + 1) % L]'(Nat.mod_lt _ hL_pos)) := by
        rwa [← hVa, ← hVb]
      obtain ⟨ε_e, hε_e_pos, hHalf_Q⟩ := hBdryHalfPlane r q hq_seg_Q
      obtain ⟨ε₁, hε₁_pos, hHalf₁⟩ := (hTriTool (V a) (V b) (V c₁) hDet_abc).2.2.2.2.2 q hq_seg
      obtain ⟨z, hz_ball, hz_int2⟩ :=
        (hTriTool _ _ _ (hDet τ₂ hτ₂)).2.2.1 q hq_hull2 (min ε_e ε₁) (lt_min hε_e_pos hε₁_pos)
      have hz_ball_e : z ∈ Metric.ball q ε_e :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) (min_le_left _ _))
      have hz_ball_1 : z ∈ Metric.ball q ε₁ :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hz_ball) (min_le_right _ _))
      have hz_pos_det : 0 < (σ : ℝ) * det2D (V b - V a) (z - V a) := by
        rw [hVa, hVb]
        exact hHalf_Q z hz_ball_e (hIntSub τ₂ hτ₂ hz_int2)
      have hz_int1 : z ∈ triInt2D (V τ₁.1, V τ₁.2.1, V τ₁.2.2) := by
        rw [← hInt_abc]
        exact (hHalf₁ z hz_ball_1).1 hz_pos_det
      exact Set.disjoint_left.mp hDisj12 hz_int1 hz_int2
    · obtain ⟨τ', hτ'_tris, ha_τ', hb_τ', ε_d, hε_d_pos, hBall_d⟩ :=
        hDiamond a b c₁ τ₁ hτ₁ hab_dir hab_notB hDet_abc hInt_abc q hq_seg
      obtain ⟨z₀, hz₀_ball, hz₀_int2⟩ :=
        (hTriTool _ _ _ (hDet τ₂ hτ₂)).2.2.1 q hq_hull2 ε_d hε_d_pos
      have hOpen2 : IsOpen (Metric.ball q ε_d ∩ triInt2D (V τ₂.1, V τ₂.2.1, V τ₂.2.2)) :=
        Metric.isOpen_ball.inter (hTriTool _ _ _ (hDet τ₂ hτ₂)).2.1
      obtain ⟨r_z, hr_z_pos, hBall_z⟩ :=
        Metric.isOpen_iff.mp hOpen2 z₀ ⟨hz₀_ball, hz₀_int2⟩
      obtain ⟨w, hw_dist, hw_avoid⟩ := hSegAvoid z₀ r_z hr_z_pos [(V a, V b)]
      obtain ⟨hw_ball_q, hw_int2⟩ := hBall_z hw_dist
      have hw_not_seg : w ∉ openSegment ℝ (V a) (V b) :=
        fun hw_op => hw_avoid (V a, V b) (by simp) (openSegment_subset_segment ℝ (V a) (V b) hw_op)
      have hw_int_τ' : w ∈ triInt2D (V τ'.1, V τ'.2.1, V τ'.2.2) := by
        rcases hBall_d w hw_ball_q with hw_int1 | hw_op | hw_int'
        · exfalso; exact Set.disjoint_left.mp hDisj12 hw_int1 hw_int2
        · exfalso; exact hw_not_seg hw_op
        · exact hw_int'
      have hEq_τ2 : τ₂ = τ' := by
        by_contra hne2
        exact Set.disjoint_left.mp (hDisjNe τ₂ hτ₂ τ' hτ'_tris hne2) hw_int2 hw_int_τ'
      rw [← hEq_τ2] at ha_τ' hb_τ'
      let S : Set (Fin K) := ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}
      have ha_S : a ∈ S := ⟨by simpa using ha₁, by simpa using ha_τ'⟩
      have hb_S : b ∈ S := ⟨by simpa using hb₁, by simpa using hb_τ'⟩
      have hSubPair : ({V a, V b} : Set (ℝ × ℝ)) ⊆ V '' S := by
        intro x hx
        rcases hx with rfl | rfl
        · exact Set.mem_image_of_mem V ha_S
        · exact Set.mem_image_of_mem V hb_S
      have hq_cl : q ∈ segment ℝ (V a) (V b) := openSegment_subset_segment ℝ (V a) (V b) hq_seg
      rw [← convexHull_pair] at hq_cl
      exact convexHull_mono hSubPair hq_cl

  refine ⟨hInjV, ?_⟩
  intro τ₁ hτ₁ τ₂ hτ₂
  let S : Set (Fin K) := ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}
  apply Set.Subset.antisymm
  · by_cases hEq12 : τ₁ = τ₂
    · subst hEq12
      intro q hq
      have hImgEq : V '' S = ({V τ₁.1, V τ₁.2.1, V τ₁.2.2} : Set (ℝ × ℝ)) := by
        dsimp only [S]
        rw [Set.inter_self]
        simp only [Set.image_insert_eq, Set.image_singleton]
      rw [hImgEq]
      exact hq.1
    · intro q ⟨hq1, hq2⟩
      have hDisj12 := hDisjNe τ₁ hτ₁ τ₂ hτ₂ hEq12
      have hDet1 := hDet τ₁ hτ₁
      rcases (hTriTool _ _ _ hDet1).2.2.2.1 q hq1 with
        hInt1 | hV1 | hV2 | hV3 | hSeg12 | hSeg23 | hSeg31
      · exfalso
        obtain ⟨r₁, hr₁_pos, hBall₁⟩ :=
          Metric.isOpen_iff.mp (hTriTool _ _ _ hDet1).2.1 q hInt1
        obtain ⟨z, hz_ball, hz_int2⟩ :=
          (hTriTool _ _ _ (hDet τ₂ hτ₂)).2.2.1 q hq2 r₁ hr₁_pos
        exact Set.disjoint_left.mp hDisj12 (hBall₁ hz_ball) hz_int2
      · rw [hV1] at hq2 ⊢
        have h1_in2 := (hMasterInc τ₁.1 τ₂ hτ₂).mp hq2
        exact subset_convexHull ℝ (V '' S)
          (Set.mem_image_of_mem V ⟨by simp, by simpa using h1_in2⟩)
      · rw [hV2] at hq2 ⊢
        have h2_in2 := (hMasterInc τ₁.2.1 τ₂ hτ₂).mp hq2
        exact subset_convexHull ℝ (V '' S)
          (Set.mem_image_of_mem V ⟨by simp, by simpa using h2_in2⟩)
      · rw [hV3] at hq2 ⊢
        have h3_in2 := (hMasterInc τ₁.2.2 τ₂ hτ₂).mp hq2
        exact subset_convexHull ℝ (V '' S)
          (Set.mem_image_of_mem V ⟨by simp, by simpa using h3_in2⟩)
      · exact hEdgeConforming τ₁ τ₂ hτ₁ hτ₂ hEq12 τ₁.1 τ₁.2.1 τ₁.2.2
          (Or.inl rfl) (Or.inr (Or.inl rfl))
          (List.mem_flatMap.mpr ⟨τ₁, hτ₁, by simp⟩) hDet1 rfl q hSeg12 hq2
      · obtain ⟨hd1, _, hi1⟩ := hCycShift (V τ₁.1) (V τ₁.2.1) (V τ₁.2.2)
        exact hEdgeConforming τ₁ τ₂ hτ₁ hτ₂ hEq12 τ₁.2.1 τ₁.2.2 τ₁.1
          (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
          (List.mem_flatMap.mpr ⟨τ₁, hτ₁, by simp⟩) (by rwa [hd1]) hi1 q hSeg23 hq2
      · obtain ⟨hd1, _, hi1⟩ := hCycShift (V τ₁.1) (V τ₁.2.1) (V τ₁.2.2)
        obtain ⟨hd2, _, hi2⟩ := hCycShift (V τ₁.2.1) (V τ₁.2.2) (V τ₁.1)
        exact hEdgeConforming τ₁ τ₂ hτ₁ hτ₂ hEq12 τ₁.2.2 τ₁.1 τ₁.2.1
          (Or.inr (Or.inr rfl)) (Or.inl rfl)
          (List.mem_flatMap.mpr ⟨τ₁, hτ₁, by simp⟩) (by rwa [hd2, hd1]) (hi2.trans hi1) q hSeg31 hq2
  · refine convexHull_min ?_
      ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
    rintro x ⟨α, ⟨hα1, hα2⟩, rfl⟩
    refine ⟨subset_convexHull ℝ _ ?_, subset_convexHull ℝ _ ?_⟩
    · rcases hα1 with rfl | rfl | rfl <;> simp
    · rcases hα2 with rfl | rfl | rfl <;> simp


theorem indexed_tri_mesh_winding_conforming : (∀ (Q : List (ℝ × ℝ)) (M_s : ℕ) (ownerK : Fin M_s → Fin Q.length)
       (firstIdx lastIdx : Fin Q.length → Fin M_s),
      3 ≤ Q.length →
      Q.length ≤ M_s →
      Monotone (fun m : Fin M_s => (ownerK m).val) →
      (∀ k : Fin Q.length,
        (firstIdx k).val ≤ (lastIdx k).val ∧
        (∀ m : Fin M_s, ownerK m = k ↔
          (firstIdx k).val ≤ m.val ∧ m.val ≤ (lastIdx k).val)) →
      (∀ h0 : 0 < Q.length, (firstIdx ⟨0, h0⟩).val = 0) →
      (∀ (k : Fin Q.length) (hk1 : k.val + 1 < Q.length),
        (lastIdx k).val + 1 = (firstIdx ⟨k.val + 1, hk1⟩).val) →
      (∀ hL : 0 < Q.length,
        (lastIdx ⟨Q.length - 1, Nat.sub_lt hL Nat.zero_lt_one⟩).val + 1 = M_s) →
      let Q_col := List.ofFn (fun m : Fin M_s => Q[(ownerK m).val]'(ownerK m).isLt)
      polyEdgeSet2D Q_col = polyEdgeSet2D Q ∧
      (∀ x : ℝ × ℝ, wRay Q_col x = wRay Q x) ∧
      jordanDisk2D Q_col = jordanDisk2D Q) ∧
    (∀ (Q : List (ℝ × ℝ)) (subPts : ℕ → List ℝ),
      IsSimplePoly2D Q →
      (∀ m : ℕ, m < Q.length → List.IsChain (· < ·) ((0 : ℝ) :: (subPts m ++ [1]))) →
      let Q_sub := subdivPoly2D Q subPts
      IsSimplePoly2D Q_sub ∧
      polyEdgeSet2D Q_sub = polyEdgeSet2D Q ∧
      (∀ x : ℝ × ℝ, wRay Q_sub x = wRay Q x) ∧
      jordanDisk2D Q_sub = jordanDisk2D Q) ∧
    (∀ (K : ℕ) (V : Fin K → ℝ × ℝ) (σ : ℤ) (Q_sub : List (ℝ × ℝ))
       (bdryIdx : ℕ → Fin K)
       (tris : List (Fin K × Fin K × Fin K))
       (intEdges : List (Fin K × Fin K)),
      (σ = 1 ∨ σ = -1) →
      IsSimplePoly2D Q_sub →
      tris ≠ [] →
      (∀ τ ∈ tris, 0 < (σ : ℝ) * det2D (V τ.2.1 - V τ.1) (V τ.2.2 - V τ.1)) →
      (∀ α : Fin K, ∃ τ ∈ tris, α = τ.1 ∨ α = τ.2.1 ∨ α = τ.2.2) →
      (∀ r : Fin Q_sub.length, V (bdryIdx r.val) = Q_sub[r.val]'r.isLt) →
      (let dirEdges := tris.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
       let bdryEdges := (List.range Q_sub.length).map (fun r =>
         (bdryIdx r, bdryIdx ((r + 1) % Q_sub.length)))
       dirEdges.Nodup ∧ dirEdges.Perm (bdryEdges ++ intEdges ++ intEdges.map Prod.swap)) →
      ((∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Q_sub → (wRay Q_sub x = 0 ∨ wRay Q_sub x = σ)) ∧
       (∃ x₀ ∉ polyEdgeSet2D Q_sub, wRay Q_sub x₀ = σ)) ∧
      Function.Injective V ∧
      tris.Nodup ∧
      List.Pairwise (fun τ₁ τ₂ =>
        Disjoint (triInt2D (V τ₁.1, V τ₁.2.1, V τ₁.2.2))
                 (triInt2D (V τ₂.1, V τ₂.2.1, V τ₂.2.2))) tris ∧
      (⋃ τ ∈ tris, triHull2D (V τ.1, V τ.2.1, V τ.2.2)) = jordanDisk2D Q_sub ∧
      (∀ τ₁ ∈ tris, ∀ τ₂ ∈ tris,
        triHull2D (V τ₁.1, V τ₁.2.1, V τ₁.2.2) ∩ triHull2D (V τ₂.1, V τ₂.2.1, V τ₂.2.2) =
          convexHull ℝ (V '' (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2})))) :=
by
  refine ⟨?_, ?_, ?_⟩
  · 
    intro Q M_s ownerK firstIdx lastIdx h3 hLM _hMono hBlk hFirst0 hStep hLast Q_col
    have h0 : 0 < Q.length := by omega
    have hMs : 0 < M_s := by omega
    have hLenCol : Q_col.length = M_s := List.length_ofFn
    have hLeftLast : ∀ k : Fin Q.length, ownerK (lastIdx k) = k :=
      fun k => ((hBlk k).2 (lastIdx k)).mpr ⟨(hBlk k).1, le_rfl⟩
    have hLeftFirst : ∀ k : Fin Q.length, ownerK (firstIdx k) = k :=
      fun k => ((hBlk k).2 (firstIdx k)).mpr ⟨le_rfl, (hBlk k).1⟩
    have hInjLast : Function.Injective lastIdx :=
      Function.LeftInverse.injective hLeftLast
    let mp1 : Fin M_s → Fin M_s := fun m => ⟨(m.val + 1) % M_s, Nat.mod_lt _ hMs⟩
    let kp1 : Fin Q.length → Fin Q.length := fun k => ⟨(k.val + 1) % Q.length, Nat.mod_lt _ h0⟩
    have hIntra : ∀ m : Fin M_s, m ≠ lastIdx (ownerK m) → ownerK (mp1 m) = ownerK m := by
      intro m hne
      let k := ownerK m
      obtain ⟨hlo, hhi⟩ := ((hBlk k).2 m).mp rfl
      have hne_val : m.val ≠ (lastIdx k).val := fun h => hne (Fin.ext h)
      have hlt : m.val < (lastIdx k).val := Nat.lt_of_le_of_ne hhi hne_val
      have hm1_lt : m.val + 1 < M_s := Nat.lt_of_le_of_lt hlt (lastIdx k).isLt
      have hmp1_val : (mp1 m).val = m.val + 1 := Nat.mod_eq_of_lt hm1_lt
      exact ((hBlk k).2 (mp1 m)).mpr ⟨by omega, by omega⟩
    have hTrans : ∀ k : Fin Q.length, ownerK (mp1 (lastIdx k)) = kp1 k := by
      intro k
      have hmp1_eq : mp1 (lastIdx k) = firstIdx (kp1 k) := by
        by_cases hk1 : k.val + 1 < Q.length
        · have hkp1 : kp1 k = ⟨k.val + 1, hk1⟩ := by
            apply Fin.ext
            exact Nat.mod_eq_of_lt hk1
          rw [hkp1]
          apply Fin.ext
          dsimp only [mp1]
          rw [hStep k hk1]
          exact Nat.mod_eq_of_lt (firstIdx ⟨k.val + 1, hk1⟩).isLt
        · have hk_last : k = ⟨Q.length - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩ := by
            apply Fin.ext
            dsimp only
            have := k.isLt
            omega
          have hkp1_zero : kp1 k = ⟨0, h0⟩ := by
            apply Fin.ext
            dsimp only [kp1]
            have hk_eq : k.val + 1 = Q.length := by
              have := k.isLt
              omega
            rw [hk_eq, Nat.mod_self]
          rw [hkp1_zero]
          apply Fin.ext
          dsimp only [mp1]
          rw [hk_last, hLast h0, Nat.mod_self, hFirst0 h0]
      rw [hmp1_eq]
      exact hLeftFirst (kp1 k)
    let qAt : Fin Q.length → ℝ × ℝ := fun k => Q[k.val]'k.isLt
    let mOf : Fin Q_col.length → Fin M_s := fun i => ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hLenCol⟩
    have hColGet0 : ∀ i : Fin Q_col.length,
        Q_col[i.val]'i.isLt = qAt (ownerK (mOf i)) := by
      intro i
      dsimp only [Q_col, qAt, mOf]
      rw [List.getElem_ofFn]
    have hColGet1 : ∀ i : Fin Q_col.length,
        Q_col[(i.val + 1) % Q_col.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          qAt (ownerK (mp1 (mOf i))) := by
      intro i
      dsimp only [Q_col, qAt]
      rw [List.getElem_ofFn]
      congr 1
      apply congrArg (fun u : Fin M_s => (ownerK u).val)
      apply Fin.ext
      dsimp only [mp1, mOf]
      exact congrArg (fun n => (i.val + 1) % n) List.length_ofFn
    have hEdgeEq : polyEdgeSet2D Q_col = polyEdgeSet2D Q := by
      ext p
      constructor
      · intro hp
        rcases Set.mem_iUnion.mp hp with ⟨i, hp_seg⟩
        rw [hColGet0 i, hColGet1 i] at hp_seg
        let m : Fin M_s := mOf i
        change p ∈ segment ℝ (qAt (ownerK m)) (qAt (ownerK (mp1 m))) at hp_seg
        let k : Fin Q.length := ownerK m
        by_cases hm : m = lastIdx k
        · refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          change p ∈ segment ℝ (qAt k) (qAt (kp1 k))
          have h2 : ownerK (mp1 m) = kp1 k := by rw [hm, hTrans k]
          rwa [h2] at hp_seg
        · have hsame : ownerK (mp1 m) = k := hIntra m hm
          rw [hsame] at hp_seg
          change p ∈ segment ℝ (qAt k) (qAt k) at hp_seg
          rw [segment_same ℝ, Set.mem_singleton_iff] at hp_seg
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          rw [hp_seg]
          exact left_mem_segment ℝ _ _
      · intro hp
        rcases Set.mem_iUnion.mp hp with ⟨k, hp_seg⟩
        change p ∈ segment ℝ (qAt k) (qAt (kp1 k)) at hp_seg
        let i : Fin Q_col.length :=
          ⟨(lastIdx k).val, Nat.lt_of_lt_of_eq (lastIdx k).isLt hLenCol.symm⟩
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [hColGet0 i, hColGet1 i]
        have hm_eq : mOf i = lastIdx k := by apply Fin.ext; rfl
        rw [hm_eq, hLeftLast k, hTrans k]
        exact hp_seg
    have hCrossSame : ∀ (q x : ℝ × ℝ), edgeCrossInt q q x = 0 := by
      intro q x
      have hFalse : ¬ (q.2 ≤ x.2 ∧ x.2 < q.2) :=
        fun h => lt_irrefl q.2 (lt_of_le_of_lt h.1 h.2)
      simp only [edgeCrossInt, hFalse, ↓reduceIte]
    have hwRayEq : ∀ x : ℝ × ℝ, wRay Q_col x = wRay Q x := by
      intro x
      unfold wRay
      rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
      symm
      let e : Fin Q.length → Fin Q_col.length := fun k =>
        ⟨(lastIdx k).val, Nat.lt_of_lt_of_eq (lastIdx k).isLt hLenCol.symm⟩
      refine Finset.sum_of_injOn e ?_ ?_ ?_ ?_
      · intro k₁ _ k₂ _ heq
        have hval : (lastIdx k₁).val = (lastIdx k₂).val :=
          congrArg (fun u : Fin Q_col.length => u.val) heq
        exact hInjLast (Fin.ext hval)
      · intro _ _
        exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro i _ hi_not
        have hm_ne : mOf i ≠ lastIdx (ownerK (mOf i)) := by
          intro hm_eq
          apply hi_not
          refine ⟨ownerK (mOf i), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          apply Fin.ext
          change (lastIdx (ownerK (mOf i))).val = i.val
          rw [← hm_eq]
        rw [hColGet0 i, hColGet1 i, hIntra (mOf i) hm_ne]
        exact hCrossSame _ x
      · intro k _
        rw [hColGet0 (e k), hColGet1 (e k)]
        have hm_eq : mOf (e k) = lastIdx k := by apply Fin.ext; rfl
        rw [hm_eq, hLeftLast k, hTrans k]
    have hDiskEq : jordanDisk2D Q_col = jordanDisk2D Q := by
      ext x
      simp only [jordanDisk2D, jordanInt2D, Set.mem_union, Set.mem_ofPred_eq, hEdgeEq, hwRayEq]
    exact ⟨hEdgeEq, hwRayEq, hDiskEq⟩
  · 
    exact subdiv_poly2d_simple_and_winding_invariance w_ray_engine_and_triangle
  · 
    have hTriEx : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
        ∃ (ε : ℤ) (tris_Q : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
          PolyTriangulationData Q ε tris_Q := by
      intro Q hQ
      obtain ⟨ε, tris_Q, hPT, _⟩ :=
        meisters_polygon_triangulation_and_parabola_homeo w_ray_engine_and_triangle Q hQ
      exact ⟨ε, tris_Q, hPT⟩
    intro K V σ Q_sub bdryIdx tris intEdges hσ hSimple hTrisNe hDet hVertInc hBdry hEdges
    obtain ⟨hW_pair, hNodup, hIntSub, hPW, hCov, hJumpOpen⟩ :=
      indexed_mesh_winding_disjoint_and_coverage w_ray_engine_and_triangle hTriEx
        K V σ Q_sub bdryIdx tris intEdges hσ hSimple hTrisNe hDet hBdry hEdges
    obtain ⟨hInjV, hInter⟩ :=
      indexed_mesh_star_clopen_injective_and_conforming w_ray_engine_and_triangle
        K V σ Q_sub bdryIdx tris intEdges hσ hSimple hNodup hDet hVertInc hBdry hEdges
        hW_pair.1 hJumpOpen hIntSub hPW
    exact ⟨hW_pair, hInjV, hNodup, hPW, hCov, hInter⟩


theorem wedge_star_pocket_clearance_and_polygons : ∀ (K₀ Γ₀ : List (ℝ × ℝ)) (ε₁ : ℝ)
      (σ₂ : ℤ) (centStart : ℕ) (intDom intTgt : List (ℝ × ℝ))
      (idxTris : List (ℕ × ℕ × ℕ)) (φ₀ φ₀_inv : ℝ × ℝ → ℝ × ℝ)
      (M_s : ℕ) (ownerK : Fin M_s → Fin K₀.length)
      (firstIdx lastIdx : Fin K₀.length → Fin M_s)
      (vDom vTgt : Fin M_s → ℝ × ℝ) (ν_par : Fin K₀.length → ℝ)
      (fanBdryV fanBdryC : Fin K₀.length → List ℕ),
      IsSimplePoly2D K₀ →
      IsSimplePoly2D Γ₀ →
      (hLen : K₀.length = Γ₀.length) →
      (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D K₀ → wRay K₀ x = 0 ∨ wRay K₀ x = 1) →
      jordanDisk2D K₀ ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} →
      IsPairedPolyWitness K₀ Γ₀ σ₂ centStart intDom intTgt idxTris φ₀ φ₀_inv →
      WedgeHalfSlabSpec K₀ Γ₀ ε₁ M_s ownerK firstIdx lastIdx vDom vTgt ν_par →
      (∀ k : Fin K₀.length,
        let R := intDom.length
        let M := K₀.length
        let fanV := fanBdryV k
        let fanC := fanBdryC k
        ∃ hlen : fanV.length = fanC.length + 1,
          1 ≤ fanC.length ∧ fanV.Nodup ∧ fanC.Nodup ∧
          fanV[0]'(Nat.lt_of_lt_of_eq (Nat.zero_lt_succ _) hlen.symm) =
            R + (k.val + 1) % M ∧
          fanV[fanC.length]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlen.symm) =
            R + (k.val + M - 1) % M ∧
          ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = R + k.val ∨ b = R + k.val)) ↔
            ∃ j : Fin fanC.length,
              let x := fanV[j.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen.symm)
              let y := fanV[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen.symm)
              let cj := fanC[j.val]'j.isLt
              (c = cj ∧ a = R + k.val ∧ b = x) ∨ (c = cj ∧ a = y ∧ b = R + k.val)) →
      ∃ ε_side ∈ Set.Ioc (0 : ℝ) ε₁,
        ∀ s ∈ Set.Ioc (0 : ℝ) ε_side,
          (let Ks := List.ofFn (fun m : Fin M_s =>
             K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m)
           let firstTgt : Fin Γ₀.length → Fin M_s :=
             fun k => firstIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen.symm⟩
           let lastTgt : Fin Γ₀.length → Fin M_s :=
             fun k => lastIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen.symm⟩
           jordanDisk2D Ks ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
           (∀ k : Fin K₀.length, (1 / 2 : ℝ) < 1 + s * ν_par k) ∧
           (∀ t ∈ idxTris,
             let c := t.1; let u := t.2.1; let v := t.2.2
             let cd := evalIdxVert2D intDom K₀ c
             let ud := evalIdxVert2D intDom K₀ u
             let vd := evalIdxVert2D intDom K₀ v
             let mud := starMidPt2D intDom K₀ c u
             let mvd := starMidPt2D intDom K₀ c v
             let duvd := starEdgeThird2D intDom K₀ M_s firstIdx lastIdx vDom s u v
             let dvud := starEdgeThird2D intDom K₀ M_s firstIdx lastIdx vDom s v u
             let ct := evalIdxVert2D intTgt Γ₀ c
             let ut := evalIdxVert2D intTgt Γ₀ u
             let vt := evalIdxVert2D intTgt Γ₀ v
             let mut_ := starMidPt2D intTgt Γ₀ c u
             let mvt := starMidPt2D intTgt Γ₀ c v
             let duvt := starEdgeThird2D intTgt Γ₀ M_s firstTgt lastTgt vTgt s u v
             let dvut := starEdgeThird2D intTgt Γ₀ M_s firstTgt lastTgt vTgt s v u
             0 < det2D (mud - cd) (duvd - cd) ∧
             0 < det2D (ud - cd) (duvd - mud) ∧
             0 < det2D (dvud - cd) (mvd - cd) ∧
             0 < det2D (vd - cd) (mvd - dvud) ∧
             0 < det2D (duvd - cd) (dvud - cd) ∧
             0 < det2D (ud - cd) (dvud - duvd) ∧
             0 < det2D (vd - cd) (dvud - duvd) ∧
             0 < (σ₂ : ℝ) * det2D (mut_ - ct) (duvt - ct) ∧
             0 < (σ₂ : ℝ) * det2D (ut - ct) (duvt - mut_) ∧
             0 < (σ₂ : ℝ) * det2D (dvut - ct) (mvt - ct) ∧
             0 < (σ₂ : ℝ) * det2D (vt - ct) (mvt - dvut) ∧
             0 < (σ₂ : ℝ) * det2D (duvt - ct) (dvut - ct) ∧
             0 < (σ₂ : ℝ) * det2D (ut - ct) (dvut - duvt) ∧
             0 < (σ₂ : ℝ) * det2D (vt - ct) (dvut - duvt)) ∧
           (∀ k : Fin K₀.length,
             let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen⟩
             let Pk := wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
               (fanBdryV k) (fanBdryC k) k s
             let Pk' := wedgeStarPocket2D intTgt Γ₀ M_s firstTgt lastTgt vTgt
               (fanBdryV k) (fanBdryC k) k_tgt s
             Pk.length = Pk'.length ∧
             IsSimplePoly2D Pk ∧
             IsSimplePoly2D Pk' ∧
             (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Pk → wRay Pk x = 0 ∨ wRay Pk x = 1) ∧
             (∃ y_star : ℝ × ℝ, y_star ∉ polyEdgeSet2D Pk' ∧ wRay Pk' y_star = σ₂))) :=
by
  intro K₀ Γ₀ ε₁ σ₂ centStart intDom intTgt idxTris φ₀ φ₀_inv
    M_s ownerK firstIdx lastIdx vDom vTgt ν_par fanBdryV fanBdryC
    hSimpK₀ hSimpΓ₀ hLen _hwRayK₀ hK₀_sq hPair hWedge hFanBdry

  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  have hMeistersShort : ∀ Q : List (ℝ × ℝ), IsSimplePoly2D Q →
      ∃ (ε : ℤ) (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), PolyTriangulationData Q ε tris := by
    intro Q hS
    obtain ⟨ε, tris, hT, _⟩ := meisters_polygon_triangulation_and_parabola_homeo hWind Q hS
    exact ⟨ε, tris, hT⟩

  
  
  
  
  have hTriHull_iff : ∀ (A B C p : ℝ × ℝ),
      p ∈ triHull2D (A, B, C) ↔
        ∃ c₀ c₁ c₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
          p = c₀ • A + c₁ • B + c₂ • C := by
    intro A B C p
    constructor
    · intro hp
      let S : Set (ℝ × ℝ) := {q | ∃ c₀ c₁ c₂ : ℝ,
        0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧ q = c₀ • A + c₁ • B + c₂ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        rintro q (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha, rfl⟩
               y ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;>
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
          ring
      exact convexHull_min hSub hConvS hp
    · rintro ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hsum, rfl⟩
      have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hConv := convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
      by_cases h12 : c₁ + c₂ = 0
      · have hc₁0 : c₁ = 0 := by linarith
        have hc₂0 : c₂ = 0 := by linarith
        have hc₀1 : c₀ = 1 := by linarith
        rw [hc₀1, hc₁0, hc₂0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact hA
      · have h12_pos : 0 < c₁ + c₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let M := (c₁ / (c₁ + c₂)) • B + (c₂ / (c₁ + c₂)) • C
        have hM : M ∈ triHull2D (A, B, C) :=
          hConv hB hC (div_nonneg hc₁ (le_of_lt h12_pos))
            (div_nonneg hc₂ (le_of_lt h12_pos)) (by field_simp)
        have hEqM : c₀ • A + c₁ • B + c₂ • C = c₀ • A + (c₁ + c₂) • M := by
          dsimp only [M]
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
            field_simp <;> ring
        rw [hEqM]
        exact hConv hA hM hc₀ (le_of_lt h12_pos) (by linarith)

  have hSegCompact : ∀ a b : ℝ × ℝ, IsCompact (segment ℝ a b) := by
    intro a b
    have hEq : segment ℝ a b = (fun θ : ℝ => (1 - θ) • a + θ • b) '' Set.Icc (0 : ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        refine ⟨v, ⟨hv, by linarith⟩, ?_⟩
        dsimp only
        have hu' : 1 - v = u := by linarith
        rw [hu']
      · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
        exact ⟨1 - θ, θ, by linarith, h0, by ring, rfl⟩
    rw [hEq]
    exact isCompact_Icc.image (by fun_prop)

  have hDisjPerturb : ∀ a₀ b₀ c₀ d₀ : ℝ × ℝ,
      Disjoint (segment ℝ a₀ b₀) (segment ℝ c₀ d₀) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ a' b' c' d' : ℝ × ℝ,
          ‖a' - a₀‖ < δ → ‖b' - b₀‖ < δ → ‖c' - c₀‖ < δ → ‖d' - d₀‖ < δ →
          Disjoint (segment ℝ a' b') (segment ℝ c' d') := by
    intro a₀ b₀ c₀ d₀ hDisj
    let K := segment ℝ a₀ b₀ ×ˢ segment ℝ c₀ d₀
    have hComp : IsCompact K := (hSegCompact a₀ b₀).prod (hSegCompact c₀ d₀)
    have hNe : K.Nonempty := ⟨(a₀, c₀), left_mem_segment ℝ a₀ b₀, left_mem_segment ℝ c₀ d₀⟩
    obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hMin⟩ :=
      hComp.exists_isMinOn hNe (continuous_fst.sub continuous_snd).norm.continuousOn
    have hMin' : ∀ p ∈ K, ‖p₀ - q₀‖ ≤ ‖p.1 - p.2‖ := isMinOn_iff.mp hMin
    have hpq_ne : p₀ ≠ q₀ := fun h => Set.disjoint_left.mp hDisj hp₀ (h ▸ hq₀)
    have hd_pos : 0 < ‖p₀ - q₀‖ := norm_sub_pos_iff.mpr hpq_ne
    let δ : ℝ := ‖p₀ - q₀‖ / 3
    refine ⟨δ, by dsimp only [δ]; positivity, ?_⟩
    intro a' b' c' d' ha' hb' hc' hd'
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1 with ⟨u, v, hu, hv, huv, rfl⟩
    rcases hx2 with ⟨u', v', hu', hv', huv', hx_eq⟩
    let x₀ := u • a₀ + v • b₀
    let y₀ := u' • c₀ + v' • d₀
    have hx₀ : x₀ ∈ segment ℝ a₀ b₀ := ⟨u, v, hu, hv, huv, rfl⟩
    have hy₀ : y₀ ∈ segment ℝ c₀ d₀ := ⟨u', v', hu', hv', huv', rfl⟩
    have hle_min : ‖p₀ - q₀‖ ≤ ‖x₀ - y₀‖ := hMin' (x₀, y₀) ⟨hx₀, hy₀⟩
    have hdiff1 : (u • a' + v • b') - x₀ = u • (a' - a₀) + v • (b' - b₀) := by
      dsimp only [x₀]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    have hnorm1 : ‖(u • a' + v • b') - x₀‖ ≤ δ := by
      rw [hdiff1]
      calc ‖u • (a' - a₀) + v • (b' - b₀)‖
          ≤ ‖u • (a' - a₀)‖ + ‖v • (b' - b₀)‖ := norm_add_le _ _
        _ = u * ‖a' - a₀‖ + v * ‖b' - b₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
        _ ≤ u * δ + v * δ := add_le_add (mul_le_mul_of_nonneg_left (le_of_lt ha') hu)
            (mul_le_mul_of_nonneg_left (le_of_lt hb') hv)
        _ = δ := by linear_combination δ * huv
    have hdiff2 : (u' • c' + v' • d') - y₀ = u' • (c' - c₀) + v' • (d' - d₀) := by
      dsimp only [y₀]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    have hnorm2 : ‖(u • a' + v • b') - y₀‖ ≤ δ := by
      rw [← hx_eq, hdiff2]
      calc ‖u' • (c' - c₀) + v' • (d' - d₀)‖
          ≤ ‖u' • (c' - c₀)‖ + ‖v' • (d' - d₀)‖ := norm_add_le _ _
        _ = u' * ‖c' - c₀‖ + v' * ‖d' - d₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hu', Real.norm_of_nonneg hv']
        _ ≤ u' * δ + v' * δ := add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hc') hu')
            (mul_le_mul_of_nonneg_left (le_of_lt hd') hv')
        _ = δ := by linear_combination δ * huv'
    have htri : ‖x₀ - y₀‖ ≤ 2 * δ := by
      calc ‖x₀ - y₀‖
          = ‖(x₀ - (u • a' + v • b')) + ((u • a' + v • b') - y₀)‖ := by abel_nf
        _ ≤ ‖x₀ - (u • a' + v • b')‖ + ‖(u • a' + v • b') - y₀‖ := norm_add_le _ _
        _ = ‖(u • a' + v • b') - x₀‖ + ‖(u • a' + v • b') - y₀‖ := by rw [norm_sub_rev]
        _ ≤ δ + δ := add_le_add hnorm1 hnorm2
        _ = 2 * δ := by ring
    dsimp only [δ] at htri
    linarith

  have hAvoidTriHull : ∀ z a₀ b₀ : ℝ × ℝ,
      z ∉ segment ℝ a₀ b₀ →
      ∃ ρ : ℝ, 0 < ρ ∧
        ∀ A B C : ℝ × ℝ,
          (‖A - a₀‖ < ρ ∨ ‖A - b₀‖ < ρ) →
          (‖B - a₀‖ < ρ ∨ ‖B - b₀‖ < ρ) →
          (‖C - a₀‖ < ρ ∨ ‖C - b₀‖ < ρ) →
          z ∉ triHull2D (A, B, C) := by
    intro z a₀ b₀ hz
    obtain ⟨q_star, hq_star, hMin⟩ :=
      (hSegCompact a₀ b₀).exists_isMinOn ⟨a₀, left_mem_segment ℝ a₀ b₀⟩
        (continuous_const.sub continuous_id).norm.continuousOn
    have hMin' : ∀ q ∈ segment ℝ a₀ b₀, ‖z - q_star‖ ≤ ‖z - q‖ := isMinOn_iff.mp hMin
    have hzq_ne : z ≠ q_star := fun h => hz (h ▸ hq_star)
    have hd_pos : 0 < ‖z - q_star‖ := norm_sub_pos_iff.mpr hzq_ne
    let ρ : ℝ := ‖z - q_star‖ / 2
    refine ⟨ρ, by dsimp only [ρ]; positivity, ?_⟩
    intro A B C hA hB hC hz_hull
    have hPick : ∀ X : ℝ × ℝ, (‖X - a₀‖ < ρ ∨ ‖X - b₀‖ < ρ) →
        ∃ X₀ ∈ segment ℝ a₀ b₀, ‖X - X₀‖ ≤ ρ := by
      intro X hX
      rcases hX with h1 | h2
      · exact ⟨a₀, left_mem_segment ℝ a₀ b₀, le_of_lt h1⟩
      · exact ⟨b₀, right_mem_segment ℝ a₀ b₀, le_of_lt h2⟩
    obtain ⟨A₀, hA₀, hAn⟩ := hPick A hA
    obtain ⟨B₀, hB₀, hBn⟩ := hPick B hB
    obtain ⟨C₀, hC₀, hCn⟩ := hPick C hC
    obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hsum, hz_eq⟩ := (hTriHull_iff A B C z).mp hz_hull
    let q₀ := c₀ • A₀ + c₁ • B₀ + c₂ • C₀
    have hq₀_hull : q₀ ∈ triHull2D (A₀, B₀, C₀) :=
      (hTriHull_iff A₀ B₀ C₀ q₀).mpr ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hsum, rfl⟩
    have hSub_seg : ({A₀, B₀, C₀} : Set (ℝ × ℝ)) ⊆ segment ℝ a₀ b₀ := by
      rintro w (rfl | rfl | rfl) <;> assumption
    have hq₀_seg : q₀ ∈ segment ℝ a₀ b₀ :=
      convexHull_min hSub_seg (convex_segment a₀ b₀) hq₀_hull
    have hle_min : ‖z - q_star‖ ≤ ‖z - q₀‖ := hMin' q₀ hq₀_seg
    have hdiff : z - q₀ = c₀ • (A - A₀) + c₁ • (B - B₀) + c₂ • (C - C₀) := by
      rw [hz_eq]
      dsimp only [q₀]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    have hnorm : ‖z - q₀‖ ≤ ρ := by
      rw [hdiff]
      calc ‖c₀ • (A - A₀) + c₁ • (B - B₀) + c₂ • (C - C₀)‖
          ≤ ‖c₀ • (A - A₀) + c₁ • (B - B₀)‖ + ‖c₂ • (C - C₀)‖ := norm_add_le _ _
        _ ≤ ‖c₀ • (A - A₀)‖ + ‖c₁ • (B - B₀)‖ + ‖c₂ • (C - C₀)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = c₀ * ‖A - A₀‖ + c₁ * ‖B - B₀‖ + c₂ * ‖C - C₀‖ := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hc₀,
              Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
        _ ≤ c₀ * ρ + c₁ * ρ + c₂ * ρ :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hAn hc₀)
              (mul_le_mul_of_nonneg_left hBn hc₁))
              (mul_le_mul_of_nonneg_left hCn hc₂)
        _ = ρ := by linear_combination ρ * hsum
    dsimp only [ρ] at hnorm
    linarith

  have hCornerNe : ∀ A B C : ℝ × ℝ,
      det2D (A - B) (C - B) ≠ 0 →
      segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
    rintro A B C hDet q ⟨⟨u, v, _, _, huv, rfl⟩, ⟨u', v', _, _, huv', hEq⟩⟩
    have hv_eq : v = 1 - u := by linarith
    have hu'_eq : u' = 1 - v' := by linarith
    have h1 : (u • A + v • B).1 = (u' • B + v' • C).1 := congrArg Prod.fst hEq.symm
    have h2 : (u • A + v • B).2 = (u' • B + v' • C).2 := congrArg Prod.snd hEq.symm
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      hv_eq, hu'_eq] at h1 h2
    have hdet0 : u * det2D (A - B) (C - B) = 0 := by
      dsimp only [det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination (C.2 - B.2) * h1 - (C.1 - B.1) * h2
    have hu0 : u = 0 := (mul_eq_zero.mp hdet0).resolve_right hDet
    have hv1 : v = 1 := by linarith
    simp [hu0, hv1]

  have hConeCorner : ∀ (σ : ℤ) (P A B C : ℝ × ℝ),
      (σ = 1 ∨ σ = -1) →
      0 < (σ : ℝ) * det2D (A - P) (B - P) →
      0 < (σ : ℝ) * det2D (B - P) (C - P) →
      segment ℝ A B ∩ segment ℝ B C ⊆ {B} := by
    rintro σ P A B C _ hD1 hD2 q ⟨⟨u, v, hu, _, huv, rfl⟩, ⟨u', v', _, hv', huv', hEq⟩⟩
    have hv_eq : v = 1 - u := by linarith
    have hu'_eq : u' = 1 - v' := by linarith
    have h1 : (u • A + v • B).1 = (u' • B + v' • C).1 := congrArg Prod.fst hEq.symm
    have h2 : (u • A + v • B).2 = (u' • B + v' • C).2 := congrArg Prod.snd hEq.symm
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      hv_eq, hu'_eq] at h1 h2
    have hId : u * det2D (A - P) (B - P) + v' * det2D (B - P) (C - P) = 0 := by
      dsimp only [det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination (B.2 - P.2) * h1 - (B.1 - P.1) * h2
    have hId_s : u * ((σ : ℝ) * det2D (A - P) (B - P)) +
        v' * ((σ : ℝ) * det2D (B - P) (C - P)) = 0 := by
      linear_combination (σ : ℝ) * hId
    have hu0 : u = 0 := by nlinarith
    have hv1 : v = 1 := by linarith
    simp [hu0, hv1]

  have hwRay3 : ∀ A B C x : ℝ × ℝ,
      wRay [A, B, C] x = edgeCrossInt A B x + edgeCrossInt B C x + edgeCrossInt C A x := by
    intro A B C x
    have hfr : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
    unfold wRay
    change ((List.finRange 3).map _).sum = _
    rw [hfr]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h0 : ∀ h, ([A, B, C] : List (ℝ × ℝ))[0]'h = A := fun _ => by simp
    have h1 : ∀ h, ([A, B, C] : List (ℝ × ℝ))[1]'h = B := fun _ => by simp
    have h2 : ∀ h, ([A, B, C] : List (ℝ × ℝ))[2]'h = C := fun _ => by simp
    have h01 : ∀ h, ([A, B, C] : List (ℝ × ℝ))[(0 + 1) % [A, B, C].length]'h = B := fun _ => by simp
    have h12 : ∀ h, ([A, B, C] : List (ℝ × ℝ))[(1 + 1) % [A, B, C].length]'h = C := fun _ => by simp
    have h20 : ∀ h, ([A, B, C] : List (ℝ × ℝ))[(2 + 1) % [A, B, C].length]'h = A := fun _ => by simp
    rw [h0, h01, h1, h12, h2, h20]
    omega

  have hCrossAdd3 : ∀ A B C x : ℝ × ℝ,
      x ∉ triHull2D (A, B, C) →
      edgeCrossInt A B x + edgeCrossInt B C x = edgeCrossInt A C x := by
    intro A B C x hx
    let D := det2D (B - A) (C - A)
    rcases lt_trichotomy D 0 with hlt | hzero | hgt
    · have hpos : 0 < ((-1 : ℤ) : ℝ) * det2D (B - A) (C - A) := by
        dsimp only [D] at hlt
        push_cast
        linarith
      have hw0 : wRay [A, B, C] x = 0 :=
        (hWind.2.2.2.2.1 A B C (-1) (Or.inr rfl) hpos).1 x hx
      rw [hwRay3] at hw0
      have hanti := hWind.1 A C x
      omega
    · by_cases hAB : A = B
      · subst hAB
        have hAA : edgeCrossInt A A x = 0 := by
          unfold edgeCrossInt
          have hnot : ¬ (A.2 ≤ x.2 ∧ x.2 < A.2) := fun ⟨h1, h2⟩ => lt_irrefl A.2 (lt_of_le_of_lt h1 h2)
          simp [hnot]
        rw [hAA, zero_add]
      · have hCol : ∃ t : ℝ, C = (1 - t) • A + t • B := by
          dsimp only [D, det2D] at hzero
          simp only [Prod.fst_sub, Prod.snd_sub] at hzero
          by_cases hx1 : B.1 ≠ A.1
          · have hsub1 : B.1 - A.1 ≠ 0 := sub_ne_zero.mpr hx1
            refine ⟨(C.1 - A.1) / (B.1 - A.1), ?_⟩
            ext
            · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
              field_simp [hsub1]; ring
            · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
              field_simp [hsub1]
              linarith
          · simp only [not_ne_iff] at hx1
            have hx2 : B.2 ≠ A.2 := fun h2 => hAB (Prod.ext hx1.symm h2.symm)
            have hsub2 : B.2 - A.2 ≠ 0 := sub_ne_zero.mpr hx2
            refine ⟨(C.2 - A.2) / (B.2 - A.2), ?_⟩
            ext
            · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
              field_simp [hsub2]
              linarith
            · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
              field_simp [hsub2]; ring
        rcases hCol with ⟨t, hC_eq⟩
        rcases lt_trichotomy t 0 with ht_neg | ht0 | ht_pos
        · have h1t_pos : 0 < 1 - t := by linarith
          have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t_pos
          have hA_seg : A ∈ segment ℝ C B := by
            refine ⟨1 / (1 - t), (-t) / (1 - t), div_nonneg zero_le_one (le_of_lt h1t_pos),
              div_nonneg (by linarith) (le_of_lt h1t_pos), ?_, ?_⟩
            · field_simp [h1t_ne]; ring
            · rw [hC_eq]
              ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
                field_simp [h1t_ne] <;> ring
          have hSub := hWind.2.1 C B A x hA_seg
          have ha1 := hWind.1 A C x
          have ha2 := hWind.1 B C x
          omega
        · subst ht0
          simp only [sub_zero, one_smul, zero_smul, add_zero] at hC_eq
          rw [hC_eq]
          have hAA : edgeCrossInt A A x = 0 := by
            unfold edgeCrossInt
            have hnot : ¬ (A.2 ≤ x.2 ∧ x.2 < A.2) := fun ⟨h1, h2⟩ => lt_irrefl A.2 (lt_of_le_of_lt h1 h2)
            simp only [hnot, ↓reduceIte]
          have ha := hWind.1 A B x
          omega
        · by_cases ht1 : t ≤ 1
          · have hC_seg : C ∈ segment ℝ A B :=
              ⟨1 - t, t, by linarith, le_of_lt ht_pos, by ring, hC_eq.symm⟩
            have hSub := hWind.2.1 A B C x hC_seg
            have ha := hWind.1 B C x
            omega
          · have ht1' : 1 < t := lt_of_not_ge ht1
            have ht_ne : t ≠ 0 := ne_of_gt ht_pos
            have hB_seg : B ∈ segment ℝ A C := by
              refine ⟨1 - 1 / t, 1 / t, ?_, div_nonneg zero_le_one (le_of_lt ht_pos), by ring, ?_⟩
              · rw [sub_nonneg, div_le_one ht_pos]; linarith
              · rw [hC_eq]
                ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
                  field_simp [ht_ne] <;> ring
            exact hWind.2.1 A C B x hB_seg
    · have hpos : 0 < ((1 : ℤ) : ℝ) * det2D (B - A) (C - A) := by
        dsimp only [D] at hgt
        push_cast
        linarith
      have hw0 : wRay [A, B, C] x = 0 :=
        (hWind.2.2.2.2.1 A B C 1 (Or.inl rfl) hpos).1 x hx
      rw [hwRay3] at hw0
      have hanti := hWind.1 A C x
      omega

  
  
  
  
  have hBoxClear : ∀ (hε₁ : 0 < ε₁),
      (∀ s ∈ Set.Ioc (0 : ℝ) ε₁,
        IsSimplePoly2D (List.ofFn (fun m : Fin M_s => K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m))) →
      ∃ ε_box ∈ Set.Ioc (0 : ℝ) ε₁, ∀ s ∈ Set.Ioc (0 : ℝ) ε_box,
        jordanDisk2D (List.ofFn (fun m : Fin M_s => K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m)) ⊆
          {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
        (∀ k : Fin K₀.length, (1 / 2 : ℝ) < 1 + s * ν_par k) := by
    intro hε₁ hSimp_Ks
    have hVertSq : ∀ k : Fin K₀.length,
        |(K₀[k.val]'k.isLt).1| < 1 ∧ |(K₀[k.val]'k.isLt).2| < 1 := by
      intro k
      have hEdge : K₀[k.val]'k.isLt ∈ polyEdgeSet2D K₀ :=
        Set.mem_iUnion.mpr ⟨k, left_mem_segment ℝ _ _⟩
      exact hK₀_sq (Or.inl hEdge)
    have hEv1 : ∀ᶠ s in nhds (0 : ℝ), ∀ m : Fin M_s,
        |(K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m).1| < 1 ∧
        |(K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m).2| < 1 := by
      rw [Filter.eventually_all]
      intro m
      obtain ⟨hx, hy⟩ := hVertSq (ownerK m)
      have hc1 : Continuous (fun s : ℝ => |(K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m).1|) := by
        fun_prop
      have hc2 : Continuous (fun s : ℝ => |(K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m).2|) := by
        fun_prop
      exact Filter.Eventually.and
        (hc1.tendsto 0 (Iio_mem_nhds (by simpa using hx)))
        (hc2.tendsto 0 (Iio_mem_nhds (by simpa using hy)))
    have hEv2 : ∀ᶠ s in nhds (0 : ℝ), ∀ k : Fin K₀.length, (1 / 2 : ℝ) < 1 + s * ν_par k := by
      rw [Filter.eventually_all]
      intro k
      have hc : Continuous (fun s : ℝ => 1 + s * ν_par k) := by fun_prop
      exact hc.tendsto 0 (Ioi_mem_nhds (by norm_num))
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp (hEv1.and hEv2)
    let ε_box : ℝ := min ε₁ (δ₀ / 2)
    refine ⟨ε_box, ⟨lt_min hε₁ (half_pos hδ₀_pos), min_le_left _ _⟩, ?_⟩
    intro s hs
    have hdist : dist s 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      have hle : ε_box ≤ δ₀ / 2 := min_le_right _ _
      linarith [hs.2]
    obtain ⟨hKs_verts, hNu⟩ := hδ₀ hdist
    refine ⟨?_, hNu⟩
    let Ks := List.ofFn (fun m : Fin M_s => K₀[(ownerK m).val]'(ownerK m).isLt + s • vDom m)
    let B_sq : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1}
    have hConvB : Convex ℝ B_sq := by
      rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ u v hu hv huv
      have h1d : ∀ a b : ℝ, |a| < 1 → |b| < 1 → |u * a + v * b| < 1 := by
        intro a b ha hb
        have htri : |u * a + v * b| ≤ u * |a| + v * |b| := by
          calc |u * a + v * b|
              ≤ |u * a| + |v * b| := abs_add_le _ _
            _ = u * |a| + v * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        by_cases hu0 : u = 0
        · have hv1 : v = 1 := by linarith
          rw [hu0, hv1]
          simpa using hb
        · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
          nlinarith
      exact ⟨h1d x.1 y.1 hx1 hy1, h1d x.2 y.2 hx2 hy2⟩
    have hs_in1 : s ∈ Set.Ioc (0 : ℝ) ε₁ := ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩
    obtain ⟨ε_Ks, tris_Ks, hTri⟩ := hMeistersShort Ks (hSimp_Ks s hs_in1)
    have hSub_hull : ∀ t ∈ tris_Ks, triHull2D t ⊆ B_sq := by
      intro t ht
      obtain ⟨ht1, ht2, ht3, _⟩ := hTri.2.1 t ht
      have hMemSq : ∀ q ∈ Ks, q ∈ B_sq := by
        intro q hq
        rcases List.mem_ofFn.mp hq with ⟨m, rfl⟩
        exact hKs_verts m
      refine convexHull_min ?_ hConvB
      rintro q (rfl | rfl | rfl)
      · exact hMemSq t.1 ht1
      · exact hMemSq t.2.1 ht2
      · exact hMemSq t.2.2 ht3
    intro p hp
    have hp_in_U : p ∈ ⋃ t ∈ tris_Ks, triHull2D t := by
      rcases hp with hEdge | ⟨hNotEdge, hwNe⟩
      · exact hTri.2.2.2.1 hEdge
      · obtain ⟨hIff, hCases⟩ := hTri.2.2.2.2.1 p hNotEdge
        rcases hCases with hw0 | hwε
        · exact absurd hw0 hwNe
        · exact hIff.mpr hwε
    rcases Set.mem_iUnion₂.mp hp_in_U with ⟨t, ht, hpt⟩
    exact hSub_hull t ht hpt

  have hDetClear : ∀ (intV bdryV : List (ℝ × ℝ)) (σ : ℤ)
      (firstQ lastQ : Fin bdryV.length → Fin M_s) (vMove : Fin M_s → ℝ × ℝ),
      0 < bdryV.length →
      (σ = 1 ∨ σ = -1) →
      (∀ t ∈ idxTris, let u := evalIdxTri2D intV bdryV t; 0 < (σ : ℝ) * det2D (u.2.1 - u.1) (u.2.2 - u.1)) →
      ∃ ε_det : ℝ, 0 < ε_det ∧ ∀ s ∈ Set.Ioc (0 : ℝ) ε_det, ∀ t ∈ idxTris,
        let c := t.1; let u := t.2.1; let v := t.2.2
        let cq := evalIdxVert2D intV bdryV c
        let uq := evalIdxVert2D intV bdryV u
        let vq := evalIdxVert2D intV bdryV v
        let muq := starMidPt2D intV bdryV c u
        let mvq := starMidPt2D intV bdryV c v
        let duvq := starEdgeThird2D intV bdryV M_s firstQ lastQ vMove s u v
        let dvuq := starEdgeThird2D intV bdryV M_s firstQ lastQ vMove s v u
        0 < (σ : ℝ) * det2D (muq - cq) (duvq - cq) ∧
        0 < (σ : ℝ) * det2D (uq - cq) (duvq - muq) ∧
        0 < (σ : ℝ) * det2D (dvuq - cq) (mvq - cq) ∧
        0 < (σ : ℝ) * det2D (vq - cq) (mvq - dvuq) ∧
        0 < (σ : ℝ) * det2D (duvq - cq) (dvuq - cq) ∧
        0 < (σ : ℝ) * det2D (uq - cq) (dvuq - duvq) ∧
        0 < (σ : ℝ) * det2D (vq - cq) (dvuq - duvq) := by
    intro intV bdryV σ firstQ lastQ vMove hM _ hDet0
    have hStarAff : ∀ u v : ℕ, ∃ w : ℝ × ℝ, ∀ s : ℝ,
        starEdgeThird2D intV bdryV M_s firstQ lastQ vMove s u v =
          ((2 / 3 : ℝ) • evalIdxVert2D intV bdryV u +
           (1 / 3 : ℝ) • evalIdxVert2D intV bdryV v) + s • w := by
      intro u v
      unfold starEdgeThird2D
      simp only [hM, ↓reduceDIte]
      split_ifs with hu hv h1 h2
      · have hgu : bdryV.getD (u - intV.length) (0, 0) = evalIdxVert2D intV bdryV u := by
          unfold evalIdxVert2D
          have hn : ¬ (u < intV.length) := by omega
          simp [hn]
        have hgv : bdryV.getD (v - intV.length) (0, 0) = evalIdxVert2D intV bdryV v := by
          unfold evalIdxVert2D
          have hn : ¬ (v < intV.length) := by omega
          simp [hn]
        refine ⟨(2 / 3 : ℝ) • vMove (lastQ ⟨u - intV.length, by omega⟩) +
                (1 / 3 : ℝ) • vMove (firstQ ⟨v - intV.length, by omega⟩), fun s => ?_⟩
        rw [hgu, hgv]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
          ring
      · have hgu : bdryV.getD (u - intV.length) (0, 0) = evalIdxVert2D intV bdryV u := by
          unfold evalIdxVert2D
          have hn : ¬ (u < intV.length) := by omega
          simp [hn]
        have hgv : bdryV.getD (v - intV.length) (0, 0) = evalIdxVert2D intV bdryV v := by
          unfold evalIdxVert2D
          have hn : ¬ (v < intV.length) := by omega
          simp [hn]
        refine ⟨(2 / 3 : ℝ) • vMove (firstQ ⟨u - intV.length, by omega⟩) +
                (1 / 3 : ℝ) • vMove (lastQ ⟨v - intV.length, by omega⟩), fun s => ?_⟩
        rw [hgu, hgv]
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
          ring
      · exact ⟨(0, 0), fun s => by simp⟩
      · exact ⟨(0, 0), fun s => by simp⟩
      · exact ⟨(0, 0), fun s => by simp⟩

    have hEv : ∀ᶠ s in nhds (0 : ℝ), ∀ i : Fin idxTris.length,
        let t := idxTris[i.val]'i.isLt
        let c := t.1; let u := t.2.1; let v := t.2.2
        let cq := evalIdxVert2D intV bdryV c
        let uq := evalIdxVert2D intV bdryV u
        let vq := evalIdxVert2D intV bdryV v
        let muq := starMidPt2D intV bdryV c u
        let mvq := starMidPt2D intV bdryV c v
        let duvq := starEdgeThird2D intV bdryV M_s firstQ lastQ vMove s u v
        let dvuq := starEdgeThird2D intV bdryV M_s firstQ lastQ vMove s v u
        0 < (σ : ℝ) * det2D (muq - cq) (duvq - cq) ∧
        0 < (σ : ℝ) * det2D (uq - cq) (duvq - muq) ∧
        0 < (σ : ℝ) * det2D (dvuq - cq) (mvq - cq) ∧
        0 < (σ : ℝ) * det2D (vq - cq) (mvq - dvuq) ∧
        0 < (σ : ℝ) * det2D (duvq - cq) (dvuq - cq) ∧
        0 < (σ : ℝ) * det2D (uq - cq) (dvuq - duvq) ∧
        0 < (σ : ℝ) * det2D (vq - cq) (dvuq - duvq) := by
      rw [Filter.eventually_all]
      intro i
      let t := idxTris[i.val]'i.isLt
      have ht : t ∈ idxTris := List.getElem_mem _
      have hBase : 0 < (σ : ℝ) * det2D (evalIdxVert2D intV bdryV t.2.1 - evalIdxVert2D intV bdryV t.1)
          (evalIdxVert2D intV bdryV t.2.2 - evalIdxVert2D intV bdryV t.1) := hDet0 t ht
      obtain ⟨w₁, hw₁⟩ := hStarAff t.2.1 t.2.2
      obtain ⟨w₂, hw₂⟩ := hStarAff t.2.2 t.2.1
      let cq := evalIdxVert2D intV bdryV t.1
      let uq := evalIdxVert2D intV bdryV t.2.1
      let vq := evalIdxVert2D intV bdryV t.2.2
      let muq := starMidPt2D intV bdryV t.1 t.2.1
      let mvq := starMidPt2D intV bdryV t.1 t.2.2
      let duv0 := (2 / 3 : ℝ) • uq + (1 / 3 : ℝ) • vq
      let dvu0 := (2 / 3 : ℝ) • vq + (1 / 3 : ℝ) • uq
      have hPos : ∀ (f : ℝ → ℝ × ℝ) (g : ℝ → ℝ × ℝ),
          Continuous f → Continuous g →
          0 < (σ : ℝ) * det2D (f 0) (g 0) →
          ∀ᶠ s in nhds (0 : ℝ), 0 < (σ : ℝ) * det2D (f s) (g s) := by
        intro f g hcf hcg h0
        have hc : Continuous (fun s : ℝ => (σ : ℝ) * det2D (f s) (g s)) := by
          unfold det2D; fun_prop
        exact hc.tendsto 0 (Ioi_mem_nhds h0)
      have h1 : ∀ᶠ s in nhds (0 : ℝ), 0 < (σ : ℝ) * det2D (muq - cq) ((duv0 + s • w₁) - cq) := by
        refine hPos _ _ (by fun_prop) (by fun_prop) ?_
        have hEq : (σ : ℝ) * det2D (muq - cq) ((duv0 + (0 : ℝ) • w₁) - cq) =
            (2 / 9 : ℝ) * ((σ : ℝ) * det2D (uq - cq) (vq - cq)) := by
          dsimp only [muq, duv0, starMidPt2D, cq, uq, vq, det2D]
          simp only [zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; linarith
      have h2 : ∀ᶠ s in nhds (0 : ℝ), 0 < (σ : ℝ) * det2D (uq - cq) ((duv0 + s • w₁) - muq) := by
        refine hPos _ _ (by fun_prop) (by fun_prop) ?_
        have hEq : (σ : ℝ) * det2D (uq - cq) ((duv0 + (0 : ℝ) • w₁) - muq) =
            (1 / 3 : ℝ) * ((σ : ℝ) * det2D (uq - cq) (vq - cq)) := by
          dsimp only [muq, duv0, starMidPt2D, cq, uq, vq, det2D]
          simp only [zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; linarith
      have h3 : ∀ᶠ s in nhds (0 : ℝ), 0 < (σ : ℝ) * det2D ((dvu0 + s • w₂) - cq) (mvq - cq) := by
        refine hPos _ _ (by fun_prop) (by fun_prop) ?_
        have hEq : (σ : ℝ) * det2D ((dvu0 + (0 : ℝ) • w₂) - cq) (mvq - cq) =
            (2 / 9 : ℝ) * ((σ : ℝ) * det2D (uq - cq) (vq - cq)) := by
          dsimp only [mvq, dvu0, starMidPt2D, cq, uq, vq, det2D]
          simp only [zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; linarith
      have h4 : ∀ᶠ s in nhds (0 : ℝ), 0 < (σ : ℝ) * det2D (vq - cq) (mvq - (dvu0 + s • w₂)) := by
        refine hPos _ _ (by fun_prop) (by fun_prop) ?_
        have hEq : (σ : ℝ) * det2D (vq - cq) (mvq - (dvu0 + (0 : ℝ) • w₂)) =
            (1 / 3 : ℝ) * ((σ : ℝ) * det2D (uq - cq) (vq - cq)) := by
          dsimp only [mvq, dvu0, starMidPt2D, cq, uq, vq, det2D]
          simp only [zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; linarith
      have h5 : ∀ᶠ s in nhds (0 : ℝ), 0 < (σ : ℝ) * det2D ((duv0 + s • w₁) - cq) ((dvu0 + s • w₂) - cq) := by
        refine hPos _ _ (by fun_prop) (by fun_prop) ?_
        have hEq : (σ : ℝ) * det2D ((duv0 + (0 : ℝ) • w₁) - cq) ((dvu0 + (0 : ℝ) • w₂) - cq) =
            (1 / 3 : ℝ) * ((σ : ℝ) * det2D (uq - cq) (vq - cq)) := by
          dsimp only [duv0, dvu0, cq, uq, vq, det2D]
          simp only [zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; linarith
      have h6 : ∀ᶠ s in nhds (0 : ℝ), 0 < (σ : ℝ) * det2D (uq - cq) ((dvu0 + s • w₂) - (duv0 + s • w₁)) := by
        refine hPos _ _ (by fun_prop) (by fun_prop) ?_
        have hEq : (σ : ℝ) * det2D (uq - cq) ((dvu0 + (0 : ℝ) • w₂) - (duv0 + (0 : ℝ) • w₁)) =
            (1 / 3 : ℝ) * ((σ : ℝ) * det2D (uq - cq) (vq - cq)) := by
          dsimp only [duv0, dvu0, cq, uq, vq, det2D]
          simp only [zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; linarith
      have h7 : ∀ᶠ s in nhds (0 : ℝ), 0 < (σ : ℝ) * det2D (vq - cq) ((dvu0 + s • w₂) - (duv0 + s • w₁)) := by
        refine hPos _ _ (by fun_prop) (by fun_prop) ?_
        have hEq : (σ : ℝ) * det2D (vq - cq) ((dvu0 + (0 : ℝ) • w₂) - (duv0 + (0 : ℝ) • w₁)) =
            (1 / 3 : ℝ) * ((σ : ℝ) * det2D (uq - cq) (vq - cq)) := by
          dsimp only [duv0, dvu0, cq, uq, vq, det2D]
          simp only [zero_smul, add_zero, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; linarith
      filter_upwards [h1, h2, h3, h4, h5, h6, h7] with s hs1 hs2 hs3 hs4 hs5 hs6 hs7
      dsimp only
      rw [hw₁ s, hw₂ s]
      exact ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩

    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hEv
    refine ⟨δ₀ / 2, half_pos hδ₀_pos, ?_⟩
    intro s hs t ht
    have hdist : dist s 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2]
    rcases List.mem_iff_getElem.mp ht with ⟨i, hi, rfl⟩
    exact hδ₀ hdist ⟨i, hi⟩

  
  
  
  
  have hZeroFan : ∀ (intV Q₀ : List (ℝ × ℝ)) (σ : ℤ)
      (k : Fin Q₀.length) (fanV fanC : List ℕ)
      (hσ : σ = 1 ∨ σ = -1)
      (hBounds : ∀ t ∈ idxTris,
        centStart ≤ t.1 ∧ t.1 < intV.length ∧
        (t.2.1 < centStart ∨ (intV.length ≤ t.2.1 ∧ t.2.1 < intV.length + Q₀.length)) ∧
        (t.2.2 < centStart ∨ (intV.length ≤ t.2.2 ∧ t.2.2 < intV.length + Q₀.length)) ∧
        t.2.1 ≠ t.2.2)
      (hDet : ∀ t ∈ idxTris,
        let u := evalIdxTri2D intV Q₀ t
        0 < (σ : ℝ) * det2D (u.2.1 - u.1) (u.2.2 - u.1))
      (hInter : ∀ t₁ ∈ idxTris, ∀ t₂ ∈ idxTris,
        triHull2D (evalIdxTri2D intV Q₀ t₁) ∩ triHull2D (evalIdxTri2D intV Q₀ t₂) =
          convexHull ℝ ((evalIdxVert2D intV Q₀) ''
            (({t₁.1, t₁.2.1, t₁.2.2} : Set ℕ) ∩ {t₂.1, t₂.2.1, t₂.2.2})))
      (hlen : fanV.length = fanC.length + 1)
      (hL1 : 1 ≤ fanC.length)
      (hNodupV : fanV.Nodup)
      (hNodupC : fanC.Nodup)
      (hFanMem : ∀ j : Fin fanC.length,
        (fanC[j.val]'j.isLt, intV.length + k.val,
          fanV[j.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen.symm)) ∈ idxTris ∧
        (fanC[j.val]'j.isLt,
          fanV[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen.symm),
          intV.length + k.val) ∈ idxTris),
      let p_k := Q₀[k.val]'k.isLt
      let Z : ℕ → ℕ := fun r => if r % 2 = 0 then fanV.getD (r / 2) 0 else fanC.getD (r / 2) 0
      let U0 : ℕ → ℝ × ℝ := fun r => (2 / 3 : ℝ) • p_k + (1 / 3 : ℝ) • evalIdxVert2D intV Q₀ (Z r)
      let L := fanC.length
      (∀ r < 2 * L, 0 < (σ : ℝ) * det2D (U0 r - p_k) (U0 (r + 1) - p_k)) ∧
      (∀ r < 2 * L, p_k ∉ segment ℝ (U0 r) (U0 (r + 1))) ∧
      (∀ a < 2 * L, ∀ b < 2 * L, a + 2 ≤ b →
        Disjoint (segment ℝ (U0 a) (U0 (a + 1))) (segment ℝ (U0 b) (U0 (b + 1)))) ∧
      (∀ b < 2 * L, 1 ≤ b →
        Disjoint (segment ℝ p_k (U0 0)) (segment ℝ (U0 b) (U0 (b + 1)))) ∧
      (∀ b < 2 * L, b + 2 ≤ 2 * L →
        Disjoint (segment ℝ (U0 (2 * L)) p_k) (segment ℝ (U0 b) (U0 (b + 1)))) ∧
      (∃ z_star : ℝ × ℝ,
        z_star ∉ segment ℝ p_k (U0 0) ∧
        z_star ∉ segment ℝ (U0 (2 * L)) p_k ∧
        (∀ r < 2 * L, z_star ∉ segment ℝ (U0 r) (U0 (r + 1))) ∧
        edgeCrossInt p_k (U0 0) z_star +
          (((List.range (2 * L)).map (fun r => edgeCrossInt (U0 r) (U0 (r + 1)) z_star)).sum) +
          edgeCrossInt (U0 (2 * L)) p_k z_star = σ) := by
    intro intV Q₀ σ k fanV fanC hσ hBounds hDet hInter hlen hL1 hNodupV hNodupC hFanMem
    let R := intV.length
    let M := Q₀.length
    let L := fanC.length
    let p_k := Q₀[k.val]'k.isLt
    let V₀ := evalIdxVert2D intV Q₀
    let H_k : ℝ × ℝ → ℝ × ℝ := fun q => (2 / 3 : ℝ) • p_k + (1 / 3 : ℝ) • q
    let Z : ℕ → ℕ := fun r => if r % 2 = 0 then fanV.getD (r / 2) 0 else fanC.getD (r / 2) 0
    let U0 : ℕ → ℝ × ℝ := fun r => H_k (V₀ (Z r))
    change (∀ r < 2 * L, 0 < (σ : ℝ) * det2D (U0 r - p_k) (U0 (r + 1) - p_k)) ∧
      (∀ r < 2 * L, p_k ∉ segment ℝ (U0 r) (U0 (r + 1))) ∧
      (∀ a < 2 * L, ∀ b < 2 * L, a + 2 ≤ b →
        Disjoint (segment ℝ (U0 a) (U0 (a + 1))) (segment ℝ (U0 b) (U0 (b + 1)))) ∧
      (∀ b < 2 * L, 1 ≤ b →
        Disjoint (segment ℝ p_k (U0 0)) (segment ℝ (U0 b) (U0 (b + 1)))) ∧
      (∀ b < 2 * L, b + 2 ≤ 2 * L →
        Disjoint (segment ℝ (U0 (2 * L)) p_k) (segment ℝ (U0 b) (U0 (b + 1)))) ∧
      (∃ z_star : ℝ × ℝ,
        z_star ∉ segment ℝ p_k (U0 0) ∧
        z_star ∉ segment ℝ (U0 (2 * L)) p_k ∧
        (∀ r < 2 * L, z_star ∉ segment ℝ (U0 r) (U0 (r + 1))) ∧
        edgeCrossInt p_k (U0 0) z_star +
          (((List.range (2 * L)).map (fun r => edgeCrossInt (U0 r) (U0 (r + 1)) z_star)).sum) +
          edgeCrossInt (U0 (2 * L)) p_k z_star = σ)

    have hV0_pk : V₀ (R + k.val) = p_k := by
      dsimp only [V₀, evalIdxVert2D, R, p_k]
      have hn : ¬ (intV.length + k.val < intV.length) := by omega
      have hsub : intV.length + k.val - intV.length = k.val := by omega
      simp only [hn, ↓reduceIte, hsub, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem k.isLt, Option.getD_some]

    have hHk_pk : H_k p_k = p_k := by
      dsimp only [H_k]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
        ring

    have hInj_Hk : Function.Injective H_k := by
      intro x y hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      simp only [H_k, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1 h2
      ext <;> linarith

    have hHk_comb : ∀ (x y : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        H_k (u • x + v • y) = u • H_k x + v • H_k y := by
      intro x y u v huv
      dsimp only [H_k]
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        linear_combination (2 / 3 : ℝ) * p_k.1 * huv.symm
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        linear_combination (2 / 3 : ℝ) * p_k.2 * huv.symm

    have hHk_hull : ∀ S : Set (ℝ × ℝ), H_k '' convexHull ℝ S = convexHull ℝ (H_k '' S) := by
      intro S
      apply Set.Subset.antisymm
      · let C : Set (ℝ × ℝ) := H_k ⁻¹' convexHull ℝ (H_k '' S)
        have hSub : S ⊆ C := fun x hx =>
          subset_convexHull ℝ (H_k '' S) (Set.mem_image_of_mem H_k hx)
        have hConvC : Convex ℝ C := by
          intro x hx y hy u v hu hv huv
          change H_k (u • x + v • y) ∈ convexHull ℝ (H_k '' S)
          rw [hHk_comb x y u v huv]
          exact (convex_convexHull ℝ (H_k '' S)) hx hy hu hv huv
        have hMin := convexHull_min hSub hConvC
        rintro y ⟨x, hx, rfl⟩
        exact hMin hx
      · have hSub : H_k '' S ⊆ H_k '' convexHull ℝ S := Set.image_mono (subset_convexHull ℝ S)
        have hConvImg : Convex ℝ (H_k '' convexHull ℝ S) := by
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
          exact ⟨u • x + v • y, (convex_convexHull ℝ S) hx hy hu hv huv, hHk_comb x y u v huv⟩
        exact convexHull_min hSub hConvImg

    have hZ_even_r : ∀ (r : ℕ) (hm : r % 2 = 0) (hi : r / 2 < fanV.length), Z r = fanV[r / 2]'hi := by
      intro r hm hi
      dsimp only [Z]
      simp only [hm, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some]

    have hZ_odd_r : ∀ (r : ℕ) (hm : r % 2 = 1) (hj : r / 2 < L), Z r = fanC[r / 2]'hj := by
      intro r hm hj
      dsimp only [Z]
      simp only [hm, Nat.one_ne_zero, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj, Option.getD_some]

    let tauOf : ∀ r : ℕ, r < 2 * L → ℕ × ℕ × ℕ := fun r hr =>
      let j : ℕ := r / 2
      have hj : j < L := by omega
      if r % 2 = 0 then
        (fanC[j]'hj, R + k.val, fanV[j]'(by omega))
      else
        (fanC[j]'hj, fanV[j + 1]'(by omega), R + k.val)

    have hTau_mem : ∀ (r : ℕ) (hr : r < 2 * L), tauOf r hr ∈ idxTris := by
      intro r hr
      dsimp only [tauOf]
      split_ifs with hm
      · exact (hFanMem ⟨r / 2, by omega⟩).1
      · exact (hFanMem ⟨r / 2, by omega⟩).2

    have hTau_set : ∀ (r : ℕ) (hr : r < 2 * L),
        ({(tauOf r hr).1, (tauOf r hr).2.1, (tauOf r hr).2.2} : Set ℕ) =
          {R + k.val, Z r, Z (r + 1)} := by
      intro r hr
      dsimp only [tauOf]
      by_cases hm : r % 2 = 0
      · simp only [hm, ↓reduceIte]
        have hz0 : Z r = fanV[r / 2]'(by omega) := hZ_even_r r hm (by omega)
        have hz1 : Z (r + 1) = fanC[(r + 1) / 2]'(by omega) := hZ_odd_r (r + 1) (by omega) (by omega)
        have hd1 : (r + 1) / 2 = r / 2 := by omega
        have hz1' : Z (r + 1) = fanC[r / 2]'(by omega) := by rw [hz1]; congr 1
        rw [hz0, hz1']
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · simp only [hm, ↓reduceIte]
        have hz0 : Z r = fanC[r / 2]'(by omega) := hZ_odd_r r (by omega) (by omega)
        have hz1 : Z (r + 1) = fanV[(r + 1) / 2]'(by omega) := hZ_even_r (r + 1) (by omega) (by omega)
        have hd1 : (r + 1) / 2 = r / 2 + 1 := by omega
        have hz1' : Z (r + 1) = fanV[r / 2 + 1]'(by omega) := by rw [hz1]; congr 1
        rw [hz0, hz1']
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

    have hHull_tau : ∀ (r : ℕ) (hr : r < 2 * L),
        triHull2D (p_k, U0 r, U0 (r + 1)) =
          H_k '' triHull2D (evalIdxTri2D intV Q₀ (tauOf r hr)) := by
      intro r hr
      dsimp only [triHull2D, evalIdxTri2D]
      rw [hHk_hull]
      congr 1
      have hSet := hTau_set r hr
      have hImg1 : H_k '' ({V₀ (tauOf r hr).1, V₀ (tauOf r hr).2.1, V₀ (tauOf r hr).2.2} : Set (ℝ × ℝ)) =
          (H_k ∘ V₀) '' ({(tauOf r hr).1, (tauOf r hr).2.1, (tauOf r hr).2.2} : Set ℕ) := by
        simp only [Set.image_insert_eq, Set.image_singleton, Function.comp_apply]
      change ({p_k, U0 r, U0 (r + 1)} : Set (ℝ × ℝ)) =
        H_k '' ({V₀ (tauOf r hr).1, V₀ (tauOf r hr).2.1, V₀ (tauOf r hr).2.2} : Set (ℝ × ℝ))
      rw [hImg1, hSet]
      simp only [Set.image_insert_eq, Set.image_singleton, Function.comp_apply,
        hV0_pk, hHk_pk, U0]

    have hZ_tier : ∀ r : ℕ, r ≤ 2 * L →
        Z r < R + M ∧ Z r ≠ R + k.val ∧
        (r % 2 = 1 → centStart ≤ Z r ∧ Z r < R) ∧
        (r % 2 = 0 → Z r < centStart ∨ (R ≤ Z r ∧ Z r < R + M)) := by
      intro r hr
      by_cases hm : r % 2 = 0
      · have hz_eq : Z r = fanV[r / 2]'(by omega) := hZ_even_r r hm (by omega)
        have hTier : (Z r < centStart ∨ (R ≤ Z r ∧ Z r < R + M)) ∧ Z r ≠ R + k.val := by
          by_cases hi_lt : r / 2 < L
          · have hb := hBounds _ (hFanMem ⟨r / 2, hi_lt⟩).1
            dsimp only at hb
            rw [← hz_eq] at hb
            exact ⟨hb.2.2.2.1, hb.2.2.2.2.symm⟩
          · have hj_lt : L - 1 < L := by omega
            have hj1 : L - 1 + 1 = r / 2 := by omega
            have hb := hBounds _ (hFanMem ⟨L - 1, hj_lt⟩).2
            dsimp only at hb
            have hveq : fanV[L - 1 + 1]'(by omega) = Z r := by
              rw [hz_eq]; congr 1
            rw [hveq] at hb
            exact ⟨hb.2.2.1, hb.2.2.2.2⟩
        refine ⟨?_, hTier.2, fun hodd => absurd hm (by omega), fun _ => hTier.1⟩
        rcases hTier.1 with h1 | h2
        · have hb0 := hBounds _ (hFanMem ⟨0, by omega⟩).1
          omega
        · exact h2.2
      · have hm1 : r % 2 = 1 := by omega
        have hj : r / 2 < L := by omega
        have hz_eq : Z r = fanC[r / 2]'hj := hZ_odd_r r hm1 hj
        have hb := hBounds _ (hFanMem ⟨r / 2, hj⟩).1
        dsimp only at hb
        rw [← hz_eq] at hb
        refine ⟨by omega, by omega, fun _ => ⟨hb.1, hb.2.1⟩, fun hev => absurd hm1 (by omega)⟩

    have hZ_inj : ∀ r₁ r₂ : ℕ, r₁ ≤ 2 * L → r₂ ≤ 2 * L → Z r₁ = Z r₂ → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂ hEq
      have ht₁ := hZ_tier r₁ hr₁
      have ht₂ := hZ_tier r₂ hr₂
      by_cases hm₁ : r₁ % 2 = 0
      · by_cases hm₂ : r₂ % 2 = 0
        · have hi₁ : r₁ / 2 < fanV.length := by omega
          have hi₂ : r₂ / 2 < fanV.length := by omega
          have hz₁ : Z r₁ = fanV[r₁ / 2]'hi₁ := hZ_even_r r₁ hm₁ hi₁
          have hz₂ : Z r₂ = fanV[r₂ / 2]'hi₂ := hZ_even_r r₂ hm₂ hi₂
          rw [hz₁, hz₂] at hEq
          have hInj := List.nodup_iff_injective_getElem.mp hNodupV
          have hFinEq : (⟨r₁ / 2, hi₁⟩ : Fin fanV.length) = ⟨r₂ / 2, hi₂⟩ := hInj hEq
          have hdiv : r₁ / 2 = r₂ / 2 := congrArg Fin.val hFinEq
          omega
        · have hm₂' : r₂ % 2 = 1 := by omega
          have hc₂ := ht₂.2.2.1 hm₂'
          have hv₁ := ht₁.2.2.2 hm₁
          rw [hEq] at hv₁
          omega
      · have hm₁' : r₁ % 2 = 1 := by omega
        by_cases hm₂ : r₂ % 2 = 0
        · have hc₁ := ht₁.2.2.1 hm₁'
          have hv₂ := ht₂.2.2.2 hm₂
          rw [← hEq] at hv₂
          omega
        · have hm₂' : r₂ % 2 = 1 := by omega
          have hj₁ : r₁ / 2 < L := by omega
          have hj₂ : r₂ / 2 < L := by omega
          have hz₁ : Z r₁ = fanC[r₁ / 2]'hj₁ := hZ_odd_r r₁ hm₁' hj₁
          have hz₂ : Z r₂ = fanC[r₂ / 2]'hj₂ := hZ_odd_r r₂ hm₂' hj₂
          rw [hz₁, hz₂] at hEq
          have hInj := List.nodup_iff_injective_getElem.mp hNodupC
          have hFinEq : (⟨r₁ / 2, hj₁⟩ : Fin fanC.length) = ⟨r₂ / 2, hj₂⟩ := hInj hEq
          have hdiv : r₁ / 2 = r₂ / 2 := congrArg Fin.val hFinEq
          omega

    have hDet_radial : ∀ r < 2 * L, 0 < (σ : ℝ) * det2D (U0 r - p_k) (U0 (r + 1) - p_k) := by
      intro r hr
      have hBase := hDet (tauOf r hr) (hTau_mem r hr)
      dsimp only [evalIdxTri2D] at hBase
      dsimp only [tauOf] at hBase
      by_cases hm : r % 2 = 0
      · simp only [hm, ↓reduceIte] at hBase
        have hz0 : Z r = fanV[r / 2]'(by omega) := hZ_even_r r hm (by omega)
        have hz1 : Z (r + 1) = fanC[(r + 1) / 2]'(by omega) := hZ_odd_r (r + 1) (by omega) (by omega)
        have hd1 : (r + 1) / 2 = r / 2 := by omega
        have hz1' : Z (r + 1) = fanC[r / 2]'(by omega) := by rw [hz1]; congr 1
        change 0 < (σ : ℝ) * det2D (V₀ (R + k.val) - V₀ (fanC[r / 2]'(by omega)))
          (V₀ (fanV[r / 2]'(by omega)) - V₀ (fanC[r / 2]'(by omega))) at hBase
        rw [hV0_pk, ← hz0, ← hz1'] at hBase
        have hEq : (σ : ℝ) * det2D (U0 r - p_k) (U0 (r + 1) - p_k) =
            (1 / 9 : ℝ) * ((σ : ℝ) * det2D (p_k - V₀ (Z (r + 1))) (V₀ (Z r) - V₀ (Z (r + 1)))) := by
          dsimp only [U0, H_k, det2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; linarith
      · simp only [hm, ↓reduceIte] at hBase
        have hz0 : Z r = fanC[r / 2]'(by omega) := hZ_odd_r r (by omega) (by omega)
        have hz1 : Z (r + 1) = fanV[(r + 1) / 2]'(by omega) := hZ_even_r (r + 1) (by omega) (by omega)
        have hd1 : (r + 1) / 2 = r / 2 + 1 := by omega
        have hz1' : Z (r + 1) = fanV[r / 2 + 1]'(by omega) := by rw [hz1]; congr 1
        change 0 < (σ : ℝ) * det2D (V₀ (fanV[r / 2 + 1]'(by omega)) - V₀ (fanC[r / 2]'(by omega)))
          (V₀ (R + k.val) - V₀ (fanC[r / 2]'(by omega))) at hBase
        rw [hV0_pk, ← hz0, ← hz1'] at hBase
        have hEq : (σ : ℝ) * det2D (U0 r - p_k) (U0 (r + 1) - p_k) =
            (1 / 9 : ℝ) * ((σ : ℝ) * det2D (V₀ (Z (r + 1)) - V₀ (Z r)) (p_k - V₀ (Z r))) := by
          dsimp only [U0, H_k, det2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; linarith

    have hPk_not_link : ∀ r < 2 * L, p_k ∉ segment ℝ (U0 r) (U0 (r + 1)) := by
      intro r hr hSeg
      rcases hSeg with ⟨u, v, _, _, huv, hEq⟩
      have hdet0 : det2D (U0 r - p_k) (U0 (r + 1) - p_k) = 0 := by
        by_cases hu0 : u = 0
        · have hv1 : v = 1 := by linarith
          rw [hu0, hv1, zero_smul, one_smul, zero_add] at hEq
          rw [hEq, sub_self]
          dsimp only [det2D]; simp
        · have hv_eq : v = 1 - u := by linarith
          have h1 : (u • U0 r + v • U0 (r + 1)).1 = p_k.1 := congrArg Prod.fst hEq
          have h2 : (u • U0 r + v • U0 (r + 1)).2 = p_k.2 := congrArg Prod.snd hEq
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, hv_eq] at h1 h2
          have hud : u * det2D (U0 r - p_k) (U0 (r + 1) - p_k) = 0 := by
            dsimp only [det2D]
            simp only [Prod.fst_sub, Prod.snd_sub]
            linear_combination ((U0 (r + 1)).2 - p_k.2) * h1 - ((U0 (r + 1)).1 - p_k.1) * h2
          exact (mul_eq_zero.mp hud).resolve_left hu0
      have hpos := hDet_radial r hr
      rw [hdet0, mul_zero] at hpos
      exact lt_irrefl 0 hpos

    have hHull_inter : ∀ (a b : ℕ) (ha : a < 2 * L) (hb : b < 2 * L),
        triHull2D (p_k, U0 a, U0 (a + 1)) ∩ triHull2D (p_k, U0 b, U0 (b + 1)) =
          convexHull ℝ ((H_k ∘ V₀) ''
            (({R + k.val, Z a, Z (a + 1)} : Set ℕ) ∩ {R + k.val, Z b, Z (b + 1)})) := by
      intro a b ha hb
      rw [hHull_tau a ha, hHull_tau b hb, ← Set.image_inter hInj_Hk,
        hInter (tauOf a ha) (hTau_mem a ha) (tauOf b hb) (hTau_mem b hb),
        hHk_hull, Set.image_image, hTau_set a ha, hTau_set b hb]
      rfl

    have hDisj_nonadj : ∀ a < 2 * L, ∀ b < 2 * L, a + 2 ≤ b →
        Disjoint (segment ℝ (U0 a) (U0 (a + 1))) (segment ℝ (U0 b) (U0 (b + 1))) := by
      intro a ha b hb hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      have hSub_a : segment ℝ (U0 a) (U0 (a + 1)) ⊆ triHull2D (p_k, U0 a, U0 (a + 1)) :=
        segment_subset_convexHull (by simp) (by simp)
      have hSub_b : segment ℝ (U0 b) (U0 (b + 1)) ⊆ triHull2D (p_k, U0 b, U0 (b + 1)) :=
        segment_subset_convexHull (by simp) (by simp)
      have hx_int : x ∈ triHull2D (p_k, U0 a, U0 (a + 1)) ∩ triHull2D (p_k, U0 b, U0 (b + 1)) :=
        ⟨hSub_a hxa, hSub_b hxb⟩
      rw [hHull_inter a b ha hb] at hx_int
      have hIdx_eq : (({R + k.val, Z a, Z (a + 1)} : Set ℕ) ∩ {R + k.val, Z b, Z (b + 1)}) =
          {R + k.val} := by
        ext m
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨(rfl | rfl | rfl), (h1 | h2 | h3)⟩
          · rfl
          · exact absurd h2.symm (hZ_tier b (by omega)).2.1
          · exact absurd h3.symm (hZ_tier (b + 1) (by omega)).2.1
          · exact absurd h1 (hZ_tier a (by omega)).2.1
          · have := hZ_inj a b (by omega) (by omega) h2; omega
          · have := hZ_inj a (b + 1) (by omega) (by omega) h3; omega
          · exact absurd h1 (hZ_tier (a + 1) (by omega)).2.1
          · have := hZ_inj (a + 1) b (by omega) (by omega) h2; omega
          · have := hZ_inj (a + 1) (b + 1) (by omega) (by omega) h3; omega
        · rintro rfl
          exact ⟨Or.inl rfl, Or.inl rfl⟩
      rw [hIdx_eq, Set.image_singleton, Function.comp_apply, hV0_pk, hHk_pk, convexHull_singleton] at hx_int
      rw [Set.mem_singleton_iff.mp hx_int] at hxa
      exact hPk_not_link a ha hxa

    have hHull_adj : ∀ (a : ℕ) (ha1 : a + 1 < 2 * L),
        triHull2D (p_k, U0 a, U0 (a + 1)) ∩ triHull2D (p_k, U0 (a + 1), U0 (a + 2)) =
          segment ℝ p_k (U0 (a + 1)) := by
      intro a ha1
      rw [hHull_inter a (a + 1) (by omega) ha1]
      have hIdx_eq : (({R + k.val, Z a, Z (a + 1)} : Set ℕ) ∩
          {R + k.val, Z (a + 1), Z (a + 2)}) = {R + k.val, Z (a + 1)} := by
        ext m
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨(rfl | rfl | rfl), (h1 | h2 | h3)⟩
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl h1
          · have := hZ_inj a (a + 1) (by omega) (by omega) h2; omega
          · have := hZ_inj a (a + 2) (by omega) (by omega) h3; omega
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      rw [hIdx_eq, Set.image_insert_eq, Set.image_singleton, Function.comp_apply, Function.comp_apply,
        hV0_pk, hHk_pk, convexHull_pair]

    have hDisj_out : ∀ b < 2 * L, 1 ≤ b →
        Disjoint (segment ℝ p_k (U0 0)) (segment ℝ (U0 b) (U0 (b + 1))) := by
      intro b hb hb1
      rw [Set.disjoint_left]
      intro x hx0 hxb
      have hx_t0 : x ∈ triHull2D (p_k, U0 0, U0 1) :=
        segment_subset_convexHull (by simp) (by simp) hx0
      have hx_tb : x ∈ triHull2D (p_k, U0 b, U0 (b + 1)) :=
        segment_subset_convexHull (by simp) (by simp) hxb
      have hx_int : x ∈ triHull2D (p_k, U0 0, U0 1) ∩ triHull2D (p_k, U0 b, U0 (b + 1)) :=
        ⟨hx_t0, hx_tb⟩
      by_cases hb_eq1 : b = 1
      · subst hb_eq1
        rw [hHull_adj 0 (by omega)] at hx_int
        have hDet0 : det2D (U0 0 - p_k) (U0 1 - p_k) ≠ 0 := by
          intro h0
          have hp := hDet_radial 0 (by omega)
          rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
        have hx_symm : x ∈ segment ℝ (U0 0) p_k := by rwa [segment_symm] at hx0
        have hx_pk : x = p_k := Set.mem_singleton_iff.mp (hCornerNe (U0 0) p_k (U0 1) hDet0 ⟨hx_symm, hx_int⟩)
        rw [hx_pk] at hxb
        exact hPk_not_link 1 hb hxb
      · have hb2 : 0 + 2 ≤ b := by omega
        rw [hHull_inter 0 b (by omega) hb] at hx_int
        have hIdx_eq : (({R + k.val, Z 0, Z 1} : Set ℕ) ∩ {R + k.val, Z b, Z (b + 1)}) =
            {R + k.val} := by
          ext m
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨(rfl | rfl | rfl), (h1 | h2 | h3)⟩
            · rfl
            · exact absurd h2.symm (hZ_tier b (by omega)).2.1
            · exact absurd h3.symm (hZ_tier (b + 1) (by omega)).2.1
            · exact absurd h1 (hZ_tier 0 (by omega)).2.1
            · have := hZ_inj 0 b (by omega) (by omega) h2; omega
            · have := hZ_inj 0 (b + 1) (by omega) (by omega) h3; omega
            · exact absurd h1 (hZ_tier 1 (by omega)).2.1
            · have := hZ_inj 1 b (by omega) (by omega) h2; omega
            · have := hZ_inj 1 (b + 1) (by omega) (by omega) h3; omega
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [hIdx_eq, Set.image_singleton, Function.comp_apply, hV0_pk, hHk_pk, convexHull_singleton] at hx_int
        rw [Set.mem_singleton_iff.mp hx_int] at hxb
        exact hPk_not_link b hb hxb

    have hDisj_in : ∀ b < 2 * L, b + 2 ≤ 2 * L →
        Disjoint (segment ℝ (U0 (2 * L)) p_k) (segment ℝ (U0 b) (U0 (b + 1))) := by
      intro b hb hb2
      rw [Set.disjoint_left]
      intro x hxin hxb
      have hlast_lt : 2 * L - 1 < 2 * L := by omega
      have hlast_p1 : 2 * L - 1 + 1 = 2 * L := by omega
      have hx_tL : x ∈ triHull2D (p_k, U0 (2 * L - 1), U0 (2 * L - 1 + 1)) := by
        rw [hlast_p1]
        exact segment_subset_convexHull (by simp) (by simp) hxin
      have hx_tb : x ∈ triHull2D (p_k, U0 b, U0 (b + 1)) :=
        segment_subset_convexHull (by simp) (by simp) hxb
      have hx_int : x ∈ triHull2D (p_k, U0 b, U0 (b + 1)) ∩
          triHull2D (p_k, U0 (2 * L - 1), U0 (2 * L - 1 + 1)) := ⟨hx_tb, hx_tL⟩
      by_cases hb_adj : b + 1 = 2 * L - 1
      · have hAdj := hHull_adj b (by omega)
        rw [← hb_adj, hAdj] at hx_int
        have hDetL : det2D (U0 (2 * L) - p_k) (U0 (b + 1) - p_k) ≠ 0 := by
          intro h0
          have hp := hDet_radial (2 * L - 1) hlast_lt
          rw [hlast_p1, ← hb_adj] at hp
          have hskew : det2D (U0 (b + 1) - p_k) (U0 (2 * L) - p_k) =
              -det2D (U0 (2 * L) - p_k) (U0 (b + 1) - p_k) := by
            dsimp only [det2D]; ring
          rw [hskew, h0, neg_zero, mul_zero] at hp
          exact lt_irrefl 0 hp
        have hx_pk : x = p_k :=
          Set.mem_singleton_iff.mp (hCornerNe (U0 (2 * L)) p_k (U0 (b + 1)) hDetL ⟨hxin, hx_int⟩)
        rw [hx_pk] at hxb
        exact hPk_not_link b hb hxb
      · have hb_far : b + 2 ≤ 2 * L - 1 := by omega
        rw [hHull_inter b (2 * L - 1) hb hlast_lt] at hx_int
        have hIdx_eq : (({R + k.val, Z b, Z (b + 1)} : Set ℕ) ∩
            {R + k.val, Z (2 * L - 1), Z (2 * L - 1 + 1)}) = {R + k.val} := by
          ext m
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨(rfl | rfl | rfl), (h1 | h2 | h3)⟩
            · rfl
            · exact absurd h2.symm (hZ_tier (2 * L - 1) (by omega)).2.1
            · exact absurd h3.symm (hZ_tier (2 * L - 1 + 1) (by omega)).2.1
            · exact absurd h1 (hZ_tier b (by omega)).2.1
            · have := hZ_inj b (2 * L - 1) (by omega) (by omega) h2; omega
            · have := hZ_inj b (2 * L - 1 + 1) (by omega) (by omega) h3; omega
            · exact absurd h1 (hZ_tier (b + 1) (by omega)).2.1
            · have := hZ_inj (b + 1) (2 * L - 1) (by omega) (by omega) h2; omega
            · have := hZ_inj (b + 1) (2 * L - 1 + 1) (by omega) (by omega) h3; omega
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [hIdx_eq, Set.image_singleton, Function.comp_apply, hV0_pk, hHk_pk, convexHull_singleton] at hx_int
        rw [Set.mem_singleton_iff.mp hx_int] at hxb
        exact hPk_not_link b hb hxb

    let z_star : ℝ × ℝ := (1 / 3 : ℝ) • p_k + (1 / 3 : ℝ) • U0 0 + (1 / 3 : ℝ) • U0 1
    have hz_hull0 : z_star ∈ triHull2D (p_k, U0 0, U0 1) :=
      (hTriHull_iff p_k (U0 0) (U0 1) z_star).mpr
        ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
    have hDet0_ne : det2D (U0 0 - p_k) (U0 1 - p_k) ≠ 0 := by
      intro h0
      have hp := hDet_radial 0 (by omega)
      rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
    have hBary_uniq : ∀ c₀ c₁ c₂ : ℝ, c₀ + c₁ + c₂ = 1 →
        c₀ • p_k + c₁ • U0 0 + c₂ • U0 1 = z_star →
        c₀ = 1 / 3 ∧ c₁ = 1 / 3 ∧ c₂ = 1 / 3 := by
      intro c₀ c₁ c₂ hsum hEq
      have hc₀_sub : c₀ = 1 - c₁ - c₂ := by linarith
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      dsimp only [z_star] at h1 h2
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, hc₀_sub] at h1 h2
      have hd1 : (c₁ - 1 / 3) * det2D (U0 0 - p_k) (U0 1 - p_k) = 0 := by
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        linear_combination ((U0 1).2 - p_k.2) * h1 - ((U0 1).1 - p_k.1) * h2
      have hd2 : (c₂ - 1 / 3) * det2D (U0 0 - p_k) (U0 1 - p_k) = 0 := by
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        linear_combination -((U0 0).2 - p_k.2) * h1 + ((U0 0).1 - p_k.1) * h2
      have hc₁ : c₁ = 1 / 3 := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hDet0_ne)
      have hc₂ : c₂ = 1 / 3 := sub_eq_zero.mp ((mul_eq_zero.mp hd2).resolve_right hDet0_ne)
      exact ⟨by linarith, hc₁, hc₂⟩

    have hz_not_edges0 : z_star ∉ triEdges2D (p_k, U0 0, U0 1) := by
      rintro ((⟨u, v, _, _, huv, hEq⟩ | ⟨u, v, _, _, huv, hEq⟩) | ⟨u, v, _, _, huv, hEq⟩)
      · have h := hBary_uniq u v 0 (by linarith) (by simpa using hEq)
        linarith [h.2.2]
      · have h := hBary_uniq 0 u v (by linarith) (by simpa [add_assoc] using hEq)
        linarith [h.1]
      · have h := hBary_uniq v 0 u (by linarith)
          (by rw [← hEq]; ext <;> simp [smul_eq_mul] <;> ring)
        linarith [h.2.1]

    have hz_int0 : z_star ∈ triInt2D (p_k, U0 0, U0 1) := ⟨hz_hull0, hz_not_edges0⟩

    have hz_not_hull_ge1 : ∀ r : ℕ, 1 ≤ r → r < 2 * L →
        z_star ∉ triHull2D (p_k, U0 r, U0 (r + 1)) := by
      intro r hr1 hr hz_r
      have hz_inter : z_star ∈ triHull2D (p_k, U0 0, U0 1) ∩ triHull2D (p_k, U0 r, U0 (r + 1)) :=
        ⟨hz_hull0, hz_r⟩
      by_cases hr_eq1 : r = 1
      · subst hr_eq1
        rw [hHull_adj 0 (by omega)] at hz_inter
        apply hz_not_edges0
        right
        rw [segment_symm]
        exact hz_inter
      · rw [hHull_inter 0 r (by omega) hr] at hz_inter
        have hIdx_eq : (({R + k.val, Z 0, Z 1} : Set ℕ) ∩ {R + k.val, Z r, Z (r + 1)}) =
            {R + k.val} := by
          ext m
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨(rfl | rfl | rfl), (h1 | h2 | h3)⟩
            · rfl
            · exact absurd h2.symm (hZ_tier r (by omega)).2.1
            · exact absurd h3.symm (hZ_tier (r + 1) (by omega)).2.1
            · exact absurd h1 (hZ_tier 0 (by omega)).2.1
            · have := hZ_inj 0 r (by omega) (by omega) h2; omega
            · have := hZ_inj 0 (r + 1) (by omega) (by omega) h3; omega
            · exact absurd h1 (hZ_tier 1 (by omega)).2.1
            · have := hZ_inj 1 r (by omega) (by omega) h2; omega
            · have := hZ_inj 1 (r + 1) (by omega) (by omega) h3; omega
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [hIdx_eq, Set.image_singleton, Function.comp_apply, hV0_pk, hHk_pk, convexHull_singleton] at hz_inter
        apply hz_not_edges0
        left; left
        rw [Set.mem_singleton_iff.mp hz_inter]
        exact left_mem_segment ℝ p_k (U0 0)

    have hz_not_out : z_star ∉ segment ℝ p_k (U0 0) :=
      fun h => hz_not_edges0 (Or.inl (Or.inl h))
    have hz_not_in : z_star ∉ segment ℝ (U0 (2 * L)) p_k := by
      intro h
      have h1 : 1 ≤ 2 * L - 1 := by omega
      have hlt : 2 * L - 1 < 2 * L := by omega
      have hp1 : 2 * L - 1 + 1 = 2 * L := by omega
      apply hz_not_hull_ge1 (2 * L - 1) h1 hlt
      rw [hp1]
      exact segment_subset_convexHull (by simp) (by simp) h
    have hz_not_link : ∀ r < 2 * L, z_star ∉ segment ℝ (U0 r) (U0 (r + 1)) := by
      intro r hr h
      by_cases hr0 : r = 0
      · subst hr0
        exact hz_not_edges0 (Or.inl (Or.inr h))
      · exact hz_not_hull_ge1 r (by omega) hr (segment_subset_convexHull (by simp) (by simp) h)

    have hTel : ∀ n : ℕ,
        ((List.range n).map (fun r => wRay [p_k, U0 r, U0 (r + 1)] z_star)).sum =
          edgeCrossInt p_k (U0 0) z_star +
          (((List.range n).map (fun r => edgeCrossInt (U0 r) (U0 (r + 1)) z_star)).sum) -
          edgeCrossInt p_k (U0 n) z_star := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih,
            hwRay3 p_k (U0 m) (U0 (m + 1)) z_star, hWind.1 p_k (U0 (m + 1)) z_star]
        omega

    have hSum_wRay : ((List.range (2 * L)).map (fun r => wRay [p_k, U0 r, U0 (r + 1)] z_star)).sum = σ := by
      have hSplit : 2 * L = 1 + (2 * L - 1) := by omega
      rw [hSplit, List.range_add, List.map_append, List.sum_append]
      have hHead : ((List.range 1).map (fun r => wRay [p_k, U0 r, U0 (r + 1)] z_star)).sum = σ := by
        have hr1 : List.range 1 = [0] := rfl
        rw [hr1, List.map_singleton, List.sum_singleton]
        exact (hWind.2.2.2.2.1 p_k (U0 0) (U0 1) σ hσ (hDet_radial 0 (by omega))).2.1 z_star hz_int0
      have hTail : (((List.range (2 * L - 1)).map (1 + ·)).map
          (fun r => wRay [p_k, U0 r, U0 (r + 1)] z_star)).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        rcases List.mem_map.mp hv with ⟨r, hr_mem, rfl⟩
        rcases List.mem_map.mp hr_mem with ⟨m, hm_mem, rfl⟩
        have hm_lt : m < 2 * L - 1 := List.mem_range.mp hm_mem
        exact (hWind.2.2.2.2.1 p_k (U0 (1 + m)) (U0 (1 + m + 1)) σ hσ
          (hDet_radial (1 + m) (by omega))).1 z_star (hz_not_hull_ge1 (1 + m) (by omega) (by omega))
      rw [hHead, hTail, add_zero]

    have hWind_zero : edgeCrossInt p_k (U0 0) z_star +
        (((List.range (2 * L)).map (fun r => edgeCrossInt (U0 r) (U0 (r + 1)) z_star)).sum) +
        edgeCrossInt (U0 (2 * L)) p_k z_star = σ := by
      have ht := hTel (2 * L)
      rw [hSum_wRay] at ht
      have hanti := hWind.1 p_k (U0 (2 * L)) z_star
      omega

    exact ⟨hDet_radial, hPk_not_link, hDisj_nonadj, hDisj_out, hDisj_in,
      ⟨z_star, hz_not_out, hz_not_in, hz_not_link, hWind_zero⟩⟩

  
  
  
  
  have hPocketS : ∀ (intV Q₀ : List (ℝ × ℝ)) (σ : ℤ)
      (ownerQ : Fin M_s → Fin Q₀.length)
      (firstQ lastQ : Fin Q₀.length → Fin M_s)
      (vMove : Fin M_s → ℝ × ℝ)
      (k : Fin Q₀.length) (fanV fanC : List ℕ) (z_star : ℝ × ℝ)
      (hSimpQ₀ : IsSimplePoly2D Q₀)
      (hMs_ge : Q₀.length ≤ M_s)
      (hε₁ : 0 < ε₁)
      (hσ : σ = 1 ∨ σ = -1)
      (hBlk : ∀ j : Fin Q₀.length,
        (firstQ j).val ≤ (lastQ j).val ∧
        (∀ m : Fin M_s, ownerQ m = j ↔ (firstQ j).val ≤ m.val ∧ m.val ≤ (lastQ j).val))
      (hFirst0 : ∀ h0 : 0 < Q₀.length, (firstQ ⟨0, h0⟩).val = 0)
      (hStep : ∀ (j : Fin Q₀.length) (hj1 : j.val + 1 < Q₀.length),
        (lastQ j).val + 1 = (firstQ ⟨j.val + 1, hj1⟩).val)
      (hLastM : ∀ hL : 0 < Q₀.length,
        (lastQ ⟨Q₀.length - 1, Nat.sub_lt hL Nat.zero_lt_one⟩).val + 1 = M_s)
      (hSimpQs : ∀ s ∈ Set.Ioc (0 : ℝ) ε₁,
        IsSimplePoly2D (List.ofFn (fun m : Fin M_s => Q₀[(ownerQ m).val]'(ownerQ m).isLt + s • vMove m)))
      (hlen : fanV.length = fanC.length + 1)
      (hL1 : 1 ≤ fanC.length)
      (hNodupV : fanV.Nodup)
      (hFan0 : fanV[0]'(Nat.lt_of_lt_of_eq (Nat.zero_lt_succ _) hlen.symm) =
        intV.length + (k.val + 1) % Q₀.length)
      (hFanL : fanV[fanC.length]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlen.symm) =
        intV.length + (k.val + Q₀.length - 1) % Q₀.length),
      let p_k := Q₀[k.val]'k.isLt
      let Z : ℕ → ℕ := fun r => if r % 2 = 0 then fanV.getD (r / 2) 0 else fanC.getD (r / 2) 0
      let U0 : ℕ → ℝ × ℝ := fun r => (2 / 3 : ℝ) • p_k + (1 / 3 : ℝ) • evalIdxVert2D intV Q₀ (Z r)
      let L := fanC.length
      (∀ r < 2 * L, 0 < (σ : ℝ) * det2D (U0 r - p_k) (U0 (r + 1) - p_k)) →
      (∀ r < 2 * L, p_k ∉ segment ℝ (U0 r) (U0 (r + 1))) →
      (∀ a < 2 * L, ∀ b < 2 * L, a + 2 ≤ b →
        Disjoint (segment ℝ (U0 a) (U0 (a + 1))) (segment ℝ (U0 b) (U0 (b + 1)))) →
      (∀ b < 2 * L, 1 ≤ b →
        Disjoint (segment ℝ p_k (U0 0)) (segment ℝ (U0 b) (U0 (b + 1)))) →
      (∀ b < 2 * L, b + 2 ≤ 2 * L →
        Disjoint (segment ℝ (U0 (2 * L)) p_k) (segment ℝ (U0 b) (U0 (b + 1)))) →
      z_star ∉ segment ℝ p_k (U0 0) →
      z_star ∉ segment ℝ (U0 (2 * L)) p_k →
      (∀ r < 2 * L, z_star ∉ segment ℝ (U0 r) (U0 (r + 1))) →
      edgeCrossInt p_k (U0 0) z_star +
        (((List.range (2 * L)).map (fun r => edgeCrossInt (U0 r) (U0 (r + 1)) z_star)).sum) +
        edgeCrossInt (U0 (2 * L)) p_k z_star = σ →
      ∃ ε_k ∈ Set.Ioc (0 : ℝ) ε₁, ∀ s ∈ Set.Ioc (0 : ℝ) ε_k,
        let Pk := wedgeStarPocket2D intV Q₀ M_s firstQ lastQ vMove fanV fanC k s
        IsSimplePoly2D Pk ∧ z_star ∉ polyEdgeSet2D Pk ∧ wRay Pk z_star = σ := by
    intro intV Q₀ σ ownerQ firstQ lastQ vMove k fanV fanC z_star
      hSimpQ₀ hMs_ge hε₁ hσ hBlk hFirst0 hStep hLastM hSimpQs
      hlen hL1 hNodupV hFan0 hFanL
      p_k Z U0 L hDet_rad0 hPk_not_link0 hDisj_nonadj0 hDisj_out0 hDisj_in0
      hz_not_out0 hz_not_in0 hz_not_link0 hWind0
    let R := intV.length
    let M := Q₀.length
    have hM_def : M = Q₀.length := rfl
    have hL_def : L = fanC.length := rfl
    have hM3 : 3 ≤ M := hSimpQ₀.1
    have hM_pos : 0 < M := by omega
    have hMs_pos : 0 < M_s := by omega
    let f_k : ℕ := (firstQ k).val
    let l_k : ℕ := (lastQ k).val
    have hfk_def : f_k = (firstQ k).val := rfl
    have hlk_def : l_k = (lastQ k).val := rfl
    have hfl_le : f_k ≤ l_k := (hBlk k).1
    have hlk_lt : l_k < M_s := (lastQ k).isLt
    let W_k : ℕ := l_k - f_k + 1
    have hWk_def : W_k = l_k - f_k + 1 := rfl
    have hWk_pos : 1 ≤ W_k := by omega
    have hfk_Wk : f_k + W_k = l_k + 1 := by omega
    let N_k : ℕ := W_k + 2 * L + 1
    have hNk_def : N_k = W_k + 2 * L + 1 := rfl
    have hNk_ge4 : 4 ≤ N_k := by omega

    let k_next : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ hM_pos⟩
    let k_prev : Fin M := ⟨(k.val + M - 1) % M, Nat.mod_lt _ hM_pos⟩

    have hk_prev_succ : (k_prev.val + 1) % M = k.val := by
      dsimp only [k_prev]
      by_cases hk0 : k.val = 0
      · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M),
          show M - 1 + 1 = M by omega, Nat.mod_self]
      · have h1 : k.val + M - 1 = (k.val - 1) + M := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < M),
          show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]

    have hk_next_ne_k : k_next ≠ k := by
      intro hEq
      have hv : (k.val + 1) % M = k.val := congrArg Fin.val hEq
      by_cases hk1 : k.val + 1 < M
      · rw [Nat.mod_eq_of_lt hk1] at hv; omega
      · have hk_last : k.val + 1 = M := by omega
        rw [hk_last, Nat.mod_self] at hv; omega

    have hk_prev_ne_k : k_prev ≠ k := by
      intro hEq
      have hv : k_prev.val = k.val := congrArg Fin.val hEq
      have hs := hk_prev_succ
      rw [hv] at hs
      exact hk_next_ne_k (Fin.ext hs)

    have hk_next_ne_prev : k_next.val ≠ k_prev.val := by
      dsimp only [k_next, k_prev]
      by_cases hk0 : k.val = 0
      · rw [hk0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < M),
          Nat.mod_eq_of_lt (by omega : M - 1 < M)]
        omega
      · have h1 : k.val + M - 1 = (k.val - 1) + M := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < M)]
        by_cases hk1 : k.val + 1 < M
        · rw [Nat.mod_eq_of_lt hk1]; omega
        · have hk_last : k.val + 1 = M := by omega
          rw [hk_last, Nat.mod_self]; omega

    have hOwner_first : ∀ j : Fin M, ownerQ (firstQ j) = j :=
      fun j => ((hBlk j).2 (firstQ j)).mpr ⟨le_rfl, (hBlk j).1⟩
    have hOwner_last : ∀ j : Fin M, ownerQ (lastQ j) = j :=
      fun j => ((hBlk j).2 (lastQ j)).mpr ⟨(hBlk j).1, le_rfl⟩

    have hWrap_next : ∀ j : Fin M,
        ((lastQ j).val + 1) % M_s = (firstQ ⟨(j.val + 1) % M, Nat.mod_lt _ hM_pos⟩).val := by
      intro j
      by_cases hj1 : j.val + 1 < M
      · have hmod : (j.val + 1) % M = j.val + 1 := Nat.mod_eq_of_lt hj1
        have hst := hStep j hj1
        have hlt : (firstQ ⟨j.val + 1, hj1⟩).val < M_s := (firstQ ⟨j.val + 1, hj1⟩).isLt
        have hFin : (⟨(j.val + 1) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨j.val + 1, hj1⟩ :=
          Fin.ext hmod
        rw [hFin, hst, Nat.mod_eq_of_lt hlt]
      · have hj_last : j = ⟨M - 1, Nat.sub_lt hM_pos Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        have hmod : (j.val + 1) % M = 0 := by
          rw [show j.val + 1 = M by omega, Nat.mod_self]
        have hFin : (⟨(j.val + 1) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨0, hM_pos⟩ :=
          Fin.ext hmod
        rw [hFin, hFirst0 hM_pos, hj_last, hLastM hM_pos, Nat.mod_self]

    have hLastPrev_succ : ((lastQ k_prev).val + 1) % M_s = f_k := by
      have hw := hWrap_next k_prev
      have hFin : (⟨(k_prev.val + 1) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = k :=
        Fin.ext hk_prev_succ
      rw [hFin] at hw
      exact hw

    have hLastK_succ : (l_k + 1) % M_s = (firstQ k_next).val := hWrap_next k

    let qPt : ℝ → Fin M_s → ℝ × ℝ := fun s m =>
      Q₀[(ownerQ m).val]'(ownerQ m).isLt + s • vMove m
    let U_s : ℝ → ℕ → ℝ × ℝ := fun s r =>
      if r = 0 then
        (2 / 3 : ℝ) • qPt s (lastQ k) + (1 / 3 : ℝ) • qPt s (firstQ k_next)
      else if r = 2 * L then
        (2 / 3 : ℝ) • qPt s (firstQ k) + (1 / 3 : ℝ) • qPt s (lastQ k_prev)
      else
        U0 r
    let V_pk : ℝ → ℕ → ℝ × ℝ := fun s i =>
      if hi : i < W_k then
        qPt s ⟨f_k + i, by omega⟩
      else
        U_s s (i - W_k)

    have hqPt_zero : ∀ m : Fin M_s, qPt 0 m = Q₀[(ownerQ m).val]'(ownerQ m).isLt := by
      intro m; dsimp only [qPt]; simp

    have hqPt_wedge : ∀ (s : ℝ) (i : ℕ) (hi : i < W_k),
        qPt s ⟨f_k + i, by omega⟩ = p_k + s • vMove ⟨f_k + i, by omega⟩ := by
      intro s i hi
      have hown : ownerQ ⟨f_k + i, by omega⟩ = k :=
        ((hBlk k).2 ⟨f_k + i, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
      dsimp only [qPt, p_k]
      rw [hown]

    have hUs_zero : ∀ r ≤ 2 * L, U_s 0 r = U0 r := by
      intro r hr
      dsimp only [U_s]
      split_ifs with hr0 hr2L
      · subst hr0
        dsimp only [U0, Z]
        simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, hqPt_zero, hOwner_last, hOwner_first]
        have hg0 : fanV.getD 0 0 = R + k_next.val := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < fanV.length),
            Option.getD_some, hFan0]
        rw [hg0]
        dsimp only [evalIdxVert2D, R, M, k_next, p_k]
        have hn : ¬ (intV.length + (k.val + 1) % Q₀.length < intV.length) := by omega
        have hsub : intV.length + (k.val + 1) % Q₀.length - intV.length = (k.val + 1) % Q₀.length := by omega
        simp only [hn, ↓reduceIte, hsub, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (Nat.mod_lt _ hM_pos), Option.getD_some]
      · subst hr2L
        dsimp only [U0, Z]
        have hm : (2 * L) % 2 = 0 := by omega
        have hd : (2 * L) / 2 = L := by omega
        simp only [hm, ↓reduceIte, hd, hqPt_zero, hOwner_first, hOwner_last]
        have hgL : fanV.getD L 0 = R + k_prev.val := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : L < fanV.length),
            Option.getD_some, hFanL]
        rw [hgL]
        dsimp only [evalIdxVert2D, R, M, k_prev, p_k]
        have hn : ¬ (intV.length + (k.val + Q₀.length - 1) % Q₀.length < intV.length) := by omega
        have hsub : intV.length + (k.val + Q₀.length - 1) % Q₀.length - intV.length =
            (k.val + Q₀.length - 1) % Q₀.length := by omega
        simp only [hn, ↓reduceIte, hsub, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (Nat.mod_lt _ hM_pos), Option.getD_some]
      · rfl

    have hUs_cont : ∀ r ≤ 2 * L, Continuous (fun s : ℝ => U_s s r) := by
      intro r _
      dsimp only [U_s, qPt]
      split_ifs <;> fun_prop

    have hFilter_eq : (List.finRange M_s).filter (fun m => decide (f_k ≤ m.val ∧ m.val ≤ l_k)) =
        (List.finRange W_k).map (fun r : Fin W_k => (⟨f_k + r.val, by omega⟩ : Fin M_s)) := by
      have hValEq : (((List.finRange M_s).filter
          (fun m => decide (f_k ≤ m.val ∧ m.val ≤ l_k))).map Fin.val) =
          (((List.finRange W_k).map
            (fun r : Fin W_k => (⟨f_k + r.val, by omega⟩ : Fin M_s))).map Fin.val) := by
        have hfr_M : (List.finRange M_s).map Fin.val = List.range M_s := by
          apply List.ext_getElem <;> simp
        have hfr_W : ((List.finRange W_k).map
            (fun r : Fin W_k => (⟨f_k + r.val, by omega⟩ : Fin M_s))).map Fin.val =
            (List.range W_k).map (f_k + ·) := by
          apply List.ext_getElem <;> simp
        let p : ℕ → Bool := fun n => decide (f_k ≤ n ∧ n ≤ l_k)
        have hfm : (((List.finRange M_s).filter (p ∘ Fin.val)).map Fin.val) =
            ((List.finRange M_s).map Fin.val).filter p := by
          rw [List.filter_map]
        change (((List.finRange M_s).filter (p ∘ Fin.val)).map Fin.val) = _
        rw [hfm, hfr_M, hfr_W]
        have hMs_split : M_s = (f_k + W_k) + (M_s - (f_k + W_k)) := by omega
        rw [hMs_split, List.range_add, List.range_add, List.filter_append, List.filter_append]
        have hf1 : (List.range f_k).filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          have ha_lt : a < f_k := List.mem_range.mp ha
          dsimp only [p]
          simp [show ¬ (f_k ≤ a) by omega]
        have hf2 : ((List.range W_k).map (f_k + ·)).filter p = (List.range W_k).map (f_k + ·) := by
          rw [List.filter_eq_self]
          intro a ha
          rcases List.mem_map.mp ha with ⟨r, hr, rfl⟩
          have hr_lt : r < W_k := List.mem_range.mp hr
          dsimp only [p]
          simp [show f_k ≤ f_k + r ∧ f_k + r ≤ l_k by omega]
        have hf3 : ((List.range (M_s - (f_k + W_k))).map (f_k + W_k + ·)).filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          rcases List.mem_map.mp ha with ⟨r, _, rfl⟩
          dsimp only [p]
          simp [show ¬ (f_k + W_k + r ≤ l_k) by omega]
        rw [hf1, hf2, hf3, List.nil_append, List.append_nil]
      apply List.ext_getElem
      · have hl := congrArg List.length hValEq
        simpa using hl
      · intro i hi1 hi2
        apply Fin.ext
        have hg := congrArg (fun xs : List ℕ => xs[i]?) hValEq
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi1,
          List.getElem?_eq_getElem hi2, Option.map_some, Option.some.injEq] at hg
        exact hg

    have hFlatPairs : ∀ {α β : Type} (xs : List α) (g₁ g₂ : α → β),
        let tl := xs.flatMap (fun x => [g₁ x, g₂ x])
        tl.length = 2 * xs.length ∧
        ∀ (m : ℕ) (hm : m < tl.length) (hj : m / 2 < xs.length),
          tl[m]'hm = if m % 2 = 0 then g₁ (xs[m / 2]'hj) else g₂ (xs[m / 2]'hj) := by
      intro α β xs g₁ g₂
      induction xs with
      | nil =>
        refine ⟨by simp, fun m hm => absurd hm (by simp)⟩
      | cons a rest ih =>
        obtain ⟨ih_len, ih_get⟩ := ih
        have hlen_c : ((a :: rest).flatMap (fun x => [g₁ x, g₂ x])).length = 2 * (a :: rest).length := by
          simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
          rw [ih_len]; omega
        refine ⟨hlen_c, ?_⟩
        intro m hm hj
        match m with
        | 0 => simp
        | 1 => simp
        | m' + 2 =>
          have hm'_lt : m' < (rest.flatMap (fun x => [g₁ x, g₂ x])).length := by
            rw [hlen_c] at hm; rw [ih_len]; simp only [List.length_cons] at hm; omega
          have hj'_lt : m' / 2 < rest.length := by
            simp only [List.length_cons] at hj; omega
          have hstep : ((a :: rest).flatMap (fun x => [g₁ x, g₂ x]))[m' + 2]'hm =
              (rest.flatMap (fun x => [g₁ x, g₂ x]))[m']'hm'_lt := rfl
          rw [hstep, ih_get m' hm'_lt hj'_lt]
          have hmod : (m' + 2) % 2 = m' % 2 := by omega
          have hdiv : (m' + 2) / 2 = m' / 2 + 1 := by omega
          have hget_xs : (a :: rest)[(m' + 2) / 2]'hj = rest[m' / 2]'hj'_lt := by
            have h1 : ∀ h, (a :: rest)[m' / 2 + 1]'h = rest[m' / 2]'hj'_lt := fun _ => rfl
            simp [hdiv]
          rw [hmod, hget_xs]

    have hPk_eq : ∀ s : ℝ,
        wedgeStarPocket2D intV Q₀ M_s firstQ lastQ vMove fanV fanC k s =
          List.ofFn (fun i : Fin N_k => V_pk s i.val) := by
      intro s
      unfold wedgeStarPocket2D
      have hQ_pos : 0 < Q₀.length := hM_pos
      have hbase : Q₀.getD k.val (0, 0) = p_k := by
        simp [p_k, List.getD_eq_getElem?_getD]
      let wedgePts := ((List.finRange M_s).filter (fun m =>
        decide ((firstQ k).val ≤ m.val ∧ m.val ≤ (lastQ k).val))).map
          (fun m => Q₀.getD k.val (0, 0) + s • vMove m)
      let linkHead := [starEdgeThird2D intV Q₀ M_s firstQ lastQ vMove s
        (intV.length + k.val) (fanV.getD 0 0)]
      let linkTail := (List.finRange fanC.length).flatMap (fun j =>
        [starMidPt2D intV Q₀ (fanC[j.val]'j.isLt) (intV.length + k.val),
         starEdgeThird2D intV Q₀ M_s firstQ lastQ vMove s
           (intV.length + k.val) (fanV.getD (j.val + 1) 0)])
      change wedgePts ++ linkHead ++ linkTail = List.ofFn (fun i : Fin N_k => V_pk s i.val)
      have hw_eq : wedgePts = List.ofFn (fun r : Fin W_k => qPt s ⟨f_k + r.val, by omega⟩) := by
        dsimp only [wedgePts]
        rw [hbase, hFilter_eq, List.map_map]
        apply List.ext_getElem
        · simp only [List.length_map, List.length_finRange, List.length_ofFn]
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast,
            Function.comp_apply, List.getElem_ofFn]
          exact (hqPt_wedge s i (by simp only [List.length_map, List.length_finRange] at hi1; exact hi1)).symm
      obtain ⟨htl_len, htl_get⟩ := hFlatPairs (List.finRange fanC.length)
        (fun j : Fin fanC.length => starMidPt2D intV Q₀ (fanC[j.val]'j.isLt) (intV.length + k.val))
        (fun j : Fin fanC.length => starEdgeThird2D intV Q₀ M_s firstQ lastQ vMove s
          (intV.length + k.val) (fanV.getD (j.val + 1) 0))
      simp only [List.length_finRange] at htl_len
      have hHead_val : starEdgeThird2D intV Q₀ M_s firstQ lastQ vMove s
          (intV.length + k.val) (fanV.getD 0 0) = U_s s 0 := by
        have hg0 : fanV.getD 0 0 = intV.length + k_next.val := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < fanV.length),
            Option.getD_some, hFan0]
        rw [hg0]
        unfold starEdgeThird2D
        have hu : intV.length ≤ intV.length + k.val ∧ intV.length + k.val < intV.length + Q₀.length :=
          ⟨by omega, by omega⟩
        have hv : intV.length ≤ intV.length + k_next.val ∧
            intV.length + k_next.val < intV.length + Q₀.length :=
          ⟨by omega, by omega⟩
        have hsub1 : intV.length + k.val - intV.length = k.val := by omega
        have hsub2 : intV.length + k_next.val - intV.length = k_next.val := by omega
        have hmod : (k.val + 1) % Q₀.length = k_next.val := rfl
        simp only [hQ_pos, hu, hv, and_self, ↓reduceDIte, hsub1, hsub2, hmod, ↓reduceIte]
        dsimp only [U_s, qPt]
        simp only [↓reduceIte]
        rw [hOwner_last, hOwner_first]
        have hgk : Q₀.getD k.val (0, 0) = Q₀[k.val]'k.isLt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]
        have hgkn : Q₀.getD k_next.val (0, 0) = Q₀[k_next.val]'k_next.isLt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k_next.val < Q₀.length),
              Option.getD_some]
        rw [hgk, hgkn]
      have hTail_even : ∀ (j : Fin fanC.length),
          starEdgeThird2D intV Q₀ M_s firstQ lastQ vMove s
            (intV.length + k.val) (fanV.getD (j.val + 1) 0) = U_s s (2 * (j.val + 1)) := by
        intro j
        have hj1_lt : j.val + 1 < fanV.length := by omega
        have hgj : fanV.getD (j.val + 1) 0 = fanV[j.val + 1]'hj1_lt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1_lt, Option.getD_some]
        rw [hgj]
        by_cases hj_last : j.val + 1 = L
        · have hfv_eq : fanV[j.val + 1]'hj1_lt = intV.length + k_prev.val := by
            have heq : fanV[j.val + 1]'hj1_lt = fanV[L]'(by omega) := by congr 1
            rw [heq, hFanL]
          rw [hfv_eq]
          unfold starEdgeThird2D
          have hu : intV.length ≤ intV.length + k.val ∧ intV.length + k.val < intV.length + Q₀.length :=
            ⟨by omega, by omega⟩
          have hv : intV.length ≤ intV.length + k_prev.val ∧
              intV.length + k_prev.val < intV.length + Q₀.length :=
            ⟨by omega, by omega⟩
          have hsub1 : intV.length + k.val - intV.length = k.val := by omega
          have hsub2 : intV.length + k_prev.val - intV.length = k_prev.val := by omega
          have hmod1 : ¬ ((k.val + 1) % Q₀.length = k_prev.val) := hk_next_ne_prev
          have hmod2 : (k_prev.val + 1) % Q₀.length = k.val := hk_prev_succ
          simp only [hQ_pos, hu, hv, and_self, ↓reduceDIte, hsub1, hsub2, hmod1, hmod2, ↓reduceIte]
          have h2L : 2 * (j.val + 1) = 2 * L := by omega
          rw [h2L]
          dsimp only [U_s]
          have hne0 : 2 * L ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, qPt]
          rw [hOwner_first, hOwner_last]
          have hgk : Q₀.getD k.val (0, 0) = Q₀[k.val]'k.isLt := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.isLt, Option.getD_some]
          have hgkp : Q₀.getD k_prev.val (0, 0) = Q₀[k_prev.val]'k_prev.isLt := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k_prev.val < Q₀.length),
                Option.getD_some]
          rw [hgk, hgkp]
        · have hj_ltL : j.val + 1 < L := by omega
          have hInjV := List.nodup_iff_injective_getElem.mp hNodupV
          have hne0_v : fanV[j.val + 1]'hj1_lt ≠ intV.length + k_next.val := by
            rw [← hFan0]
            intro hEq
            have hFin : (⟨j.val + 1, hj1_lt⟩ : Fin fanV.length) = ⟨0, by omega⟩ := hInjV hEq
            have hv := congrArg Fin.val hFin
            dsimp at hv; omega
          have hneL_v : fanV[j.val + 1]'hj1_lt ≠ intV.length + k_prev.val := by
            rw [← hFanL]
            intro hEq
            have hFin : (⟨j.val + 1, hj1_lt⟩ : Fin fanV.length) = ⟨L, by omega⟩ := hInjV hEq
            have hv := congrArg Fin.val hFin
            dsimp at hv; omega
          have hStatic : starEdgeThird2D intV Q₀ M_s firstQ lastQ vMove s
              (intV.length + k.val) (fanV[j.val + 1]'hj1_lt) =
              (2 / 3 : ℝ) • evalIdxVert2D intV Q₀ (intV.length + k.val) +
              (1 / 3 : ℝ) • evalIdxVert2D intV Q₀ (fanV[j.val + 1]'hj1_lt) := by
            unfold starEdgeThird2D
            simp only [hQ_pos, ↓reduceDIte]
            split_ifs with hu hv hm1 hm2
            · exfalso
              have h1 : intV.length + k.val - intV.length = k.val := by omega
              rw [h1] at hm1
              have hkv_eq : fanV[j.val + 1]'hj1_lt - intV.length = k_next.val := hm1.symm
              exact hne0_v (by omega)
            · exfalso
              have h1 : intV.length + k.val - intV.length = k.val := by omega
              rw [h1] at hm2
              let kv_val := fanV[j.val + 1]'hj1_lt - intV.length
              have hkv_lt : kv_val < Q₀.length := by omega
              have hkv_prev : kv_val = k_prev.val := by
                dsimp only [k_prev, M]
                by_cases hkv1 : kv_val + 1 < Q₀.length
                · change (kv_val + 1) % Q₀.length = k.val at hm2
                  rw [Nat.mod_eq_of_lt hkv1] at hm2
                  have hk_eq : k.val = kv_val + 1 := hm2.symm
                  have h2 : k.val + Q₀.length - 1 = kv_val + Q₀.length := by omega
                  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hkv_lt]
                · have hkv_last : kv_val + 1 = Q₀.length := by omega
                  change (kv_val + 1) % Q₀.length = k.val at hm2
                  have hk0 : k.val = 0 := by rw [← hm2, hkv_last, Nat.mod_self]
                  rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : Q₀.length - 1 < Q₀.length)]
                  omega
              exact hneL_v (by omega)
            · rfl
            · rfl
            · rfl
          rw [hStatic]
          dsimp only [U_s]
          have hr_ne0 : 2 * (j.val + 1) ≠ 0 := by omega
          have hr_ne2L : 2 * (j.val + 1) ≠ 2 * L := by omega
          simp only [hr_ne0, hr_ne2L, ↓reduceIte]
          dsimp only [U0, Z]
          have hm : (2 * (j.val + 1)) % 2 = 0 := by omega
          have hd : (2 * (j.val + 1)) / 2 = j.val + 1 := by omega
          simp only [hm, ↓reduceIte, hd, hgj]
          have hv0_k : evalIdxVert2D intV Q₀ (intV.length + k.val) = p_k := by
            dsimp only [evalIdxVert2D, p_k]
            have hn : ¬ (intV.length + k.val < intV.length) := by omega
            have hsub : intV.length + k.val - intV.length = k.val := by omega
            simp [hn, hsub, List.getD_eq_getElem?_getD]
          rw [hv0_k]
      rw [List.append_assoc, hw_eq]
      apply List.ext_getElem
      · simp only [List.length_append, List.length_ofFn, linkHead, List.length_singleton]
        dsimp only [linkTail, N_k, L]
        rw [htl_len]
        omega
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        dsimp only [V_pk]
        by_cases hiW : i < W_k
        · simp only [hiW, ↓reduceDIte]
          have hiW' : i < (List.ofFn (fun r : Fin W_k => qPt s ⟨f_k + r.val, by omega⟩)).length := by
            rw [List.length_ofFn]; exact hiW
          rw [List.getElem_append_left hiW', List.getElem_ofFn]
        · simp only [hiW, ↓reduceDIte]
          have hgeW : (List.ofFn (fun r : Fin W_k => qPt s ⟨f_k + r.val, by omega⟩)).length ≤ i := by
            rw [List.length_ofFn]; omega
          rw [List.getElem_append_right hgeW]
          simp only [List.length_ofFn]
          let r := i - W_k
          have hr_le : r ≤ 2 * L := by rw [List.length_ofFn] at hi2; omega
          by_cases hr0 : r = 0
          · have hr0' : i - W_k < linkHead.length := by simp [linkHead]; omega
            rw [List.getElem_append_left hr0']
            dsimp only [linkHead]
            have hidx0 : i - W_k = 0 := hr0
            have hg : ∀ h, [starEdgeThird2D intV Q₀ M_s firstQ lastQ vMove s
                (intV.length + k.val) (fanV.getD 0 0)][i - W_k]'h =
                starEdgeThird2D intV Q₀ M_s firstQ lastQ vMove s
                  (intV.length + k.val) (fanV.getD 0 0) := by
              intro h; simp [hidx0]
            rw [hg, hHead_val, hidx0]
          · have hge1 : linkHead.length ≤ i - W_k := by simp [linkHead]; omega
            rw [List.getElem_append_right hge1]
            have hlen_lh : linkHead.length = 1 := rfl
            let m := i - W_k - 1
            have hm_lt : m < linkTail.length := by
              rw [htl_len]; rw [List.length_ofFn] at hi2; omega
            have hj_lt : m / 2 < (List.finRange fanC.length).length := by
              simp only [List.length_finRange]; rw [htl_len] at hm_lt; omega
            have hget_m : linkTail[i - W_k - linkHead.length]'(by omega) = linkTail[m]'hm_lt := by
              congr 1
            rw [hget_m, htl_get m hm_lt hj_lt]
            simp only [List.getElem_finRange, Fin.val_cast]
            by_cases hm2 : m % 2 = 0
            · simp only [hm2, ↓reduceIte]
              have hiW_ne0 : i - W_k ≠ 0 := hr0
              have hr_ne2L : i - W_k ≠ 2 * L := by omega
              dsimp only [U_s]
              simp only [hiW_ne0, hr_ne2L, ↓reduceIte]
              dsimp only [starMidPt2D, U0, Z]
              have hodd : (i - W_k) % 2 = 1 := by omega
              have hdiv : (i - W_k) / 2 = m / 2 := by omega
              have hj_c : m / 2 < fanC.length := by simpa using hj_lt
              simp only [hodd, Nat.one_ne_zero, ↓reduceIte, hdiv,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_c, Option.getD_some]
              have hv0_k : evalIdxVert2D intV Q₀ (intV.length + k.val) = p_k := by
                dsimp only [evalIdxVert2D, p_k]
                have hn : ¬ (intV.length + k.val < intV.length) := by omega
                have hsub : intV.length + k.val - intV.length = k.val := by omega
                simp [hn, hsub, List.getD_eq_getElem?_getD]
              rw [hv0_k]
            · simp only [hm2, ↓reduceIte]
              have hTe := hTail_even ⟨m / 2, by simpa using hj_lt⟩
              dsimp only at hTe
              rw [hTe]
              congr 1
              omega

    let mOfA : ∀ a : ℕ, a ≤ W_k → Fin M_s := fun a ha =>
      if ha0 : a = 0 then lastQ k_prev else ⟨f_k + (a - 1), by omega⟩
    let E_pk : ℝ → ℕ → Set (ℝ × ℝ) := fun s i =>
      segment ℝ (V_pk s i) (V_pk s ((i + 1) % N_k))
    let E_qs : ℝ → Fin M_s → Set (ℝ × ℝ) := fun s m =>
      segment ℝ (qPt s m) (qPt s ⟨(m.val + 1) % M_s, Nat.mod_lt _ hMs_pos⟩)

    have hmOfA_owner : ∀ (a : ℕ) (ha : a ≤ W_k),
        ownerQ (mOfA a ha) = if a = 0 then k_prev else k := by
      intro a ha
      dsimp only [mOfA]
      split_ifs with ha0
      · exact hOwner_last k_prev
      · exact ((hBlk k).2 ⟨f_k + (a - 1), by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩

    have hmOfA_succ : ∀ (a : ℕ) (ha : a < W_k),
        ((mOfA a (by omega)).val + 1) % M_s = (mOfA (a + 1) (by omega)).val := by
      intro a ha
      dsimp only [mOfA]
      by_cases ha0 : a = 0
      · subst ha0
        simp only [↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
        exact hLastPrev_succ
      · have ha1 : a + 1 ≠ 0 := by omega
        simp only [ha0, ha1, ↓reduceDIte]
        have hlt : f_k + (a - 1) + 1 < M_s := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega

    have hmOfA_last_succ : ((mOfA W_k le_rfl).val + 1) % M_s = (firstQ k_next).val := by
      dsimp only [mOfA]
      have hne : W_k ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      have heq : f_k + (W_k - 1) = l_k := by omega
      rw [heq]
      exact hLastK_succ

    have hGroupA_sub : ∀ (s : ℝ) (i : ℕ) (hi : i < N_k) (hA : i < W_k ∨ i = N_k - 1),
        let a : ℕ := if i = N_k - 1 then 0 else i + 1
        have ha : a ≤ W_k := by dsimp only [a]; rcases hA with h1 | h2 <;> split_ifs <;> omega
        E_pk s i ⊆ E_qs s (mOfA a ha) := by
      intro s i hi hA
      rcases hA with hiW | hiLast
      · have hneLast : i ≠ N_k - 1 := by omega
        simp only [hneLast, ↓reduceIte]
        by_cases hiW1 : i < W_k - 1
        · have hip1 : (i + 1) % N_k = i + 1 := Nat.mod_eq_of_lt (by omega)
          have hip1_W : i + 1 < W_k := by omega
          dsimp only [E_pk, V_pk, E_qs, mOfA]
          simp only [hiW, hip1, hip1_W, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          have hmod : (f_k + i + 1) % M_s = f_k + (i + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hFin : (⟨(f_k + i + 1) % M_s, Nat.mod_lt _ hMs_pos⟩ : Fin M_s) =
              ⟨f_k + (i + 1), by omega⟩ := Fin.ext hmod
          rw [hFin]
        · have hi_eq : i = W_k - 1 := by omega
          subst hi_eq
          have hip1 : (W_k - 1 + 1) % N_k = W_k := by
            rw [show W_k - 1 + 1 = W_k by omega, Nat.mod_eq_of_lt (by omega)]
          have h3 : W_k - 1 + 1 ≠ 0 := by omega
          have hm_eq : ∀ ha, mOfA (W_k - 1 + 1) ha = lastQ k := by
            intro ha
            dsimp only [mOfA]
            simp only [h3, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          rw [hm_eq (by omega)]
          dsimp only [E_pk, V_pk, E_qs]
          have h1 : W_k - 1 < W_k := by omega
          have h2 : ¬ (W_k < W_k) := lt_irrefl W_k
          simp only [h1, hip1, h2, ↓reduceDIte, Nat.sub_self, U_s, ↓reduceIte]
          have hfk_eq : f_k + (W_k - 1) = l_k := by omega
          have hFinL : (⟨f_k + (W_k - 1), by omega⟩ : Fin M_s) = lastQ k := Fin.ext hfk_eq
          have hFinN : (⟨((lastQ k).val + 1) % M_s, Nat.mod_lt _ hMs_pos⟩ : Fin M_s) = firstQ k_next :=
            Fin.ext hLastK_succ
          rw [hFinL, hFinN]
          refine (convex_segment (qPt s (lastQ k)) (qPt s (firstQ k_next))).segment_subset
            (left_mem_segment ℝ _ _) ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, rfl⟩
      · subst hiLast
        simp only [↓reduceIte]
        have hip1 : (N_k - 1 + 1) % N_k = 0 := by
          rw [show N_k - 1 + 1 = N_k by omega, Nat.mod_self]
        dsimp only [E_pk, V_pk, E_qs, mOfA]
        have h1 : ¬ (N_k - 1 < W_k) := by omega
        have h2 : 0 < W_k := by omega
        have hsub : N_k - 1 - W_k = 2 * L := by omega
        have h2L_ne0 : 2 * L ≠ 0 := by omega
        simp only [h1, hip1, h2, ↓reduceDIte, hsub, U_s, h2L_ne0, ↓reduceIte, add_zero]
        have hFinF : (⟨f_k, by omega⟩ : Fin M_s) = firstQ k := Fin.ext rfl
        have hFinN : (⟨((lastQ k_prev).val + 1) % M_s, Nat.mod_lt _ hMs_pos⟩ : Fin M_s) = firstQ k :=
          Fin.ext hLastPrev_succ
        rw [hFinF, hFinN]
        refine (convex_segment (qPt s (lastQ k_prev)) (qPt s (firstQ k))).segment_subset
          ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, by abel⟩
          (right_mem_segment ℝ _ _)

    have hGroupA_props : ∀ s ∈ Set.Ioc (0 : ℝ) ε₁,
        (∀ i < N_k, (i < W_k ∨ i = N_k - 1) → V_pk s i ≠ V_pk s ((i + 1) % N_k)) ∧
        (∀ i < N_k, (i < W_k - 1 ∨ i = N_k - 1) →
          E_pk s i ∩ E_pk s ((i + 1) % N_k) ⊆ {V_pk s ((i + 1) % N_k)}) ∧
        (∀ i < N_k, ∀ j < N_k,
          (i < W_k ∨ i = N_k - 1) → (j < W_k ∨ j = N_k - 1) →
          i ≠ j → (i + 1) % N_k ≠ j → (j + 1) % N_k ≠ i →
          Disjoint (E_pk s i) (E_pk s j)) := by
      intro s hs
      let Qs := List.ofFn (fun m : Fin M_s => qPt s m)
      have hSimp : IsSimplePoly2D Qs := hSimpQs s hs
      have hQs_len : Qs.length = M_s := List.length_ofFn
      have hQs_edge : ∀ m : Fin M_s,
          segment ℝ (Qs[m.val]'(by rw [hQs_len]; exact m.isLt))
            (Qs[(m.val + 1) % Qs.length]'(Nat.mod_lt _ (by rw [hQs_len]; exact hMs_pos))) =
            E_qs s m := by
        intro m
        have hg1 : Qs[m.val]'(by rw [hQs_len]; exact m.isLt) = qPt s m := by
          dsimp only [Qs]; rw [List.getElem_ofFn]
        have hg2 : Qs[(m.val + 1) % Qs.length]'(Nat.mod_lt _ (by rw [hQs_len]; exact hMs_pos)) =
            qPt s ⟨(m.val + 1) % M_s, Nat.mod_lt _ hMs_pos⟩ := by
          dsimp only [Qs]; rw [List.getElem_ofFn]; congr 1; apply Fin.ext; dsimp only; rw [List.length_ofFn]
        rw [hg1, hg2]
      have hQs_ne : ∀ m : Fin M_s, qPt s m ≠ qPt s ⟨(m.val + 1) % M_s, Nat.mod_lt _ hMs_pos⟩ := by
        intro m
        have h := hSimp.2.1 ⟨m.val, by rw [hQs_len]; exact m.isLt⟩
        have hg1 : Qs[m.val]'(by rw [hQs_len]; exact m.isLt) = qPt s m := by
          dsimp only [Qs]; rw [List.getElem_ofFn]
        have hg2 : Qs[(m.val + 1) % Qs.length]'(Nat.mod_lt _ (by rw [hQs_len]; exact hMs_pos)) =
            qPt s ⟨(m.val + 1) % M_s, Nat.mod_lt _ hMs_pos⟩ := by
          dsimp only [Qs]; rw [List.getElem_ofFn]; congr 1; apply Fin.ext; dsimp only; rw [List.length_ofFn]
        dsimp only at h
        rwa [hg1, hg2] at h
      refine ⟨?_, ?_, ?_⟩
      · intro i hi hA
        rcases hA with hiW | hiLast
        · by_cases hiW1 : i < W_k - 1
          · have hip1 : (i + 1) % N_k = i + 1 := Nat.mod_eq_of_lt (by omega)
            have hip1_W : i + 1 < W_k := by omega
            dsimp only [V_pk]
            simp only [hiW, hip1, hip1_W, ↓reduceDIte]
            have hne := hQs_ne ⟨f_k + i, by omega⟩
            have hFin : (⟨(f_k + i + 1) % M_s, Nat.mod_lt _ hMs_pos⟩ : Fin M_s) =
                ⟨f_k + (i + 1), by omega⟩ := by
              apply Fin.ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
            rwa [hFin] at hne
          · have hi_eq : i = W_k - 1 := by omega
            subst hi_eq
            have hip1 : (W_k - 1 + 1) % N_k = W_k := by
              rw [show W_k - 1 + 1 = W_k by omega, Nat.mod_eq_of_lt (by omega)]
            dsimp only [V_pk]
            have h1 : W_k - 1 < W_k := by omega
            have h2 : ¬ (W_k < W_k) := lt_irrefl W_k
            simp only [h1, hip1, h2, ↓reduceDIte, Nat.sub_self, U_s, ↓reduceIte]
            have hFinL : (⟨f_k + (W_k - 1), by omega⟩ : Fin M_s) = lastQ k :=
              Fin.ext (by dsimp; omega)
            rw [hFinL]
            intro hEq
            have hne := hQs_ne (lastQ k)
            have hFinN : (⟨((lastQ k).val + 1) % M_s, Nat.mod_lt _ hMs_pos⟩ : Fin M_s) = firstQ k_next :=
              Fin.ext hLastK_succ
            rw [hFinN] at hne
            apply hne
            have h1' := congrArg Prod.fst hEq
            have h2' := congrArg Prod.snd hEq
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1' h2'
            ext <;> linarith
        · subst hiLast
          have hip1 : (N_k - 1 + 1) % N_k = 0 := by
            rw [show N_k - 1 + 1 = N_k by omega, Nat.mod_self]
          dsimp only [V_pk]
          have h1 : ¬ (N_k - 1 < W_k) := by omega
          have h2 : 0 < W_k := by omega
          have hsub : N_k - 1 - W_k = 2 * L := by omega
          have h2L_ne0 : 2 * L ≠ 0 := by omega
          simp only [h1, hip1, h2, ↓reduceDIte, hsub, U_s, h2L_ne0, ↓reduceIte, add_zero]
          have hFinF : (⟨f_k, by omega⟩ : Fin M_s) = firstQ k := Fin.ext rfl
          rw [hFinF]
          intro hEq
          have hne := hQs_ne (lastQ k_prev)
          have hFinN : (⟨((lastQ k_prev).val + 1) % M_s, Nat.mod_lt _ hMs_pos⟩ : Fin M_s) = firstQ k :=
            Fin.ext hLastPrev_succ
          rw [hFinN] at hne
          apply hne
          have h1' := congrArg Prod.fst hEq
          have h2' := congrArg Prod.snd hEq
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h1' h2'
          ext <;> linarith
      · intro i hi hA2
        let a : ℕ := if i = N_k - 1 then 0 else i + 1
        have ha_lt : a < W_k := by
          dsimp only [a]; rcases hA2 with h1 | h2 <;> split_ifs <;> omega
        let i_next := (i + 1) % N_k
        have hi_next_lt : i_next < N_k := Nat.mod_lt _ (by omega)
        have hi_next_W : i_next < W_k := by
          dsimp only [i_next]
          rcases hA2 with h1 | rfl
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show N_k - 1 + 1 = N_k by omega, Nat.mod_self]; omega
        have ha_next : (if i_next = N_k - 1 then 0 else i_next + 1) = a + 1 := by
          have hne : i_next ≠ N_k - 1 := by omega
          simp only [hne, ↓reduceIte]
          dsimp only [i_next, a]
          rcases hA2 with h1 | rfl
          · have hne' : i ≠ N_k - 1 := by omega
            simp only [hne', ↓reduceIte, Nat.mod_eq_of_lt (by omega : i + 1 < N_k)]
          · simp only [↓reduceIte, show N_k - 1 + 1 = N_k by omega, Nat.mod_self]
        have hSub1 : E_pk s i ⊆ E_qs s (mOfA a (by omega)) :=
          hGroupA_sub s i hi (by rcases hA2 with h1 | h2; exact Or.inl (by omega); exact Or.inr h2)
        have hSub2 : E_pk s i_next ⊆ E_qs s (mOfA (a + 1) (by omega)) := by
          have hs2 := hGroupA_sub s i_next hi_next_lt (Or.inl hi_next_W)
          simpa only [ha_next] using hs2
        let m₀ := mOfA a (by omega)
        let m₁ := mOfA (a + 1) (by omega)
        have hm_succ : (m₀.val + 1) % M_s = m₁.val := hmOfA_succ a ha_lt
        have hAdjQs := hSimp.2.2.1 ⟨m₀.val, by rw [hQs_len]; exact m₀.isLt⟩
        have hEd0 := hQs_edge m₀
        have hEd1 := hQs_edge m₁
        have hIdx1 : (m₀.val + 1) % Qs.length = m₁.val := by rw [hQs_len]; exact hm_succ
        have hIdx2 : (m₀.val + 2) % Qs.length = (m₁.val + 1) % Qs.length := by
          rw [hQs_len, show m₀.val + 2 = (m₀.val + 1) + 1 by omega, ← Nat.mod_add_mod, hm_succ]
        have hAdj' : E_qs s m₀ ∩ E_qs s m₁ ⊆ {qPt s m₁} := by
          intro q hq
          have hq' : q ∈ segment ℝ (Qs[m₀.val]'(by rw [hQs_len]; exact m₀.isLt))
              (Qs[(m₀.val + 1) % Qs.length]'(Nat.mod_lt _ (by rw [hQs_len]; exact hMs_pos))) ∩
            segment ℝ (Qs[(m₀.val + 1) % Qs.length]'(Nat.mod_lt _ (by rw [hQs_len]; exact hMs_pos)))
              (Qs[(m₀.val + 2) % Qs.length]'(Nat.mod_lt _ (by rw [hQs_len]; exact hMs_pos))) := by
            rw [hEd0]
            refine ⟨hq.1, ?_⟩
            have hseg2 : segment ℝ (Qs[(m₀.val + 1) % Qs.length]'(Nat.mod_lt _ (by rw [hQs_len]; exact hMs_pos)))
                (Qs[(m₀.val + 2) % Qs.length]'(Nat.mod_lt _ (by rw [hQs_len]; exact hMs_pos))) =
                E_qs s m₁ := by
              rw [← hEd1]
              congr 1 <;> congr 1
            rw [hseg2]; exact hq.2
          have hmem := Set.mem_singleton_iff.mp (hAdjQs hq')
          rw [Set.mem_singleton_iff, hmem]
          dsimp only [Qs]
          rw [List.getElem_ofFn]
          congr 1
          exact Fin.ext hIdx1
        have hV_eq : V_pk s i_next = qPt s m₁ := by
          dsimp only [V_pk]
          simp only [hi_next_W, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp only [m₁, mOfA]
          have ha1_ne : a + 1 ≠ 0 := by omega
          simp only [ha1_ne, ↓reduceDIte, Nat.add_sub_cancel]
          have hne : i_next ≠ N_k - 1 := by omega
          simp only [hne, ↓reduceIte] at ha_next
          omega
        intro q ⟨hq1, hq2⟩
        rw [hV_eq]
        exact hAdj' ⟨hSub1 hq1, hSub2 hq2⟩
      · intro i hi j hj hAi hAj hij hij1 hji1
        let a : ℕ := if i = N_k - 1 then 0 else i + 1
        let b : ℕ := if j = N_k - 1 then 0 else j + 1
        have ha_le : a ≤ W_k := by dsimp only [a]; rcases hAi with h1 | h2 <;> split_ifs <;> omega
        have hb_le : b ≤ W_k := by dsimp only [b]; rcases hAj with h1 | h2 <;> split_ifs <;> omega
        have hab_gap : a + 2 ≤ b ∨ b + 2 ≤ a := by
          by_contra hng
          have hclose : a = b ∨ a + 1 = b ∨ b + 1 = a := by omega
          rcases hclose with hab_eq | hab1 | hba1
          · apply hij
            dsimp only [a, b] at hab_eq
            rcases hAi with h1 | rfl <;> rcases hAj with h2 | rfl
            · have hne1 : i ≠ N_k - 1 := by omega
              have hne2 : j ≠ N_k - 1 := by omega
              simp only [hne1, hne2, ↓reduceIte] at hab_eq; omega
            · have hne1 : i ≠ N_k - 1 := by omega
              simp only [hne1, ↓reduceIte] at hab_eq; omega
            · have hne2 : j ≠ N_k - 1 := by omega
              simp only [hne2, ↓reduceIte] at hab_eq; omega
            · rfl
          · apply hij1
            dsimp only [a, b] at hab1
            rcases hAi with h1 | rfl <;> rcases hAj with h2 | rfl
            · have hne1 : i ≠ N_k - 1 := by omega
              have hne2 : j ≠ N_k - 1 := by omega
              simp only [hne1, hne2, ↓reduceIte] at hab1
              rw [Nat.mod_eq_of_lt (by omega : i + 1 < N_k)]; omega
            · have hne1 : i ≠ N_k - 1 := by omega
              simp only [hne1, ↓reduceIte] at hab1; omega
            · have hne2 : j ≠ N_k - 1 := by omega
              simp only [hne2, ↓reduceIte] at hab1
              have hj0 : j = 0 := by omega
              rw [hj0, show N_k - 1 + 1 = N_k by omega, Nat.mod_self]
            · simp only [↓reduceIte] at hab1; omega
          · apply hji1
            dsimp only [a, b] at hba1
            rcases hAj with h2 | rfl <;> rcases hAi with h1 | rfl
            · have hne1 : i ≠ N_k - 1 := by omega
              have hne2 : j ≠ N_k - 1 := by omega
              simp only [hne1, hne2, ↓reduceIte] at hba1
              rw [Nat.mod_eq_of_lt (by omega : j + 1 < N_k)]; omega
            · have hne2 : j ≠ N_k - 1 := by omega
              simp only [hne2, ↓reduceIte] at hba1; omega
            · have hne1 : i ≠ N_k - 1 := by omega
              simp only [hne1, ↓reduceIte] at hba1
              have hi0 : i = 0 := by omega
              rw [hi0, show N_k - 1 + 1 = N_k by omega, Nat.mod_self]
            · simp only [↓reduceIte] at hba1; omega
        have hDisj_m : ∀ (u v : ℕ) (hu : u ≤ W_k) (hv : v ≤ W_k), u + 2 ≤ v →
            Disjoint (E_qs s (mOfA u hu)) (E_qs s (mOfA v hv)) := by
          intro u v hu hv huv
          let mu := mOfA u hu
          let mv := mOfA v hv
          have hmu_own : ownerQ mu = if u = 0 then k_prev else k := hmOfA_owner u hu
          have hmv_own : ownerQ mv = if v = 0 then k_prev else k := hmOfA_owner v hv
          have hv_ne0 : v ≠ 0 := by omega
          simp only [hv_ne0, ↓reduceIte] at hmv_own
          have hne_uv : mu.val ≠ mv.val := by
            intro hEq
            have hFin : mu = mv := Fin.ext hEq
            by_cases hu0 : u = 0
            · have hown_eq : (if u = 0 then k_prev else k) = k := by
                rw [← hmu_own, hFin, hmv_own]
              simp only [hu0, ↓reduceIte] at hown_eq
              exact hk_prev_ne_k hown_eq
            · dsimp only [mu, mv, mOfA] at hEq
              simp only [hu0, hv_ne0, ↓reduceDIte] at hEq
              omega
          have hne_u1 : (mu.val + 1) % M_s ≠ mv.val := by
            have hu_lt : u < W_k := by omega
            rw [hmOfA_succ u hu_lt]
            dsimp only [mv, mOfA]
            have hu1_ne0 : u + 1 ≠ 0 := by omega
            simp only [hu1_ne0, hv_ne0, ↓reduceDIte]
            omega
          have hne_v1 : (mv.val + 1) % M_s ≠ mu.val := by
            by_cases hv_lt : v < W_k
            · rw [hmOfA_succ v hv_lt]
              intro hEq
              have hFin : mOfA (v + 1) (by omega) = mu := Fin.ext hEq
              have hv1_own := hmOfA_owner (v + 1) (by omega)
              have hv1_ne0 : v + 1 ≠ 0 := by omega
              simp only [hv1_ne0, ↓reduceIte] at hv1_own
              by_cases hu0 : u = 0
              · have hown_eq : (if u = 0 then k_prev else k) = k := by
                  rw [← hmu_own, ← hFin, hv1_own]
                simp only [hu0, ↓reduceIte] at hown_eq
                exact hk_prev_ne_k hown_eq
              · dsimp only [mu, mOfA] at hEq
                simp only [hv1_ne0, hu0, ↓reduceDIte] at hEq
                omega
            · have hv_eq : v = W_k := by omega
              have hsucc_v : (mv.val + 1) % M_s = (firstQ k_next).val := by
                have hm_eq : mv = mOfA W_k le_rfl := by dsimp only [mv]; congr 1
                rw [hm_eq]; exact hmOfA_last_succ
              rw [hsucc_v]
              intro hEq
              have hFin : firstQ k_next = mu := Fin.ext hEq
              have hnext_own : ownerQ (firstQ k_next) = k_next := hOwner_first k_next
              have hown_eq : k_next = (if u = 0 then k_prev else k) := by
                rw [← hnext_own, hFin, hmu_own]
              by_cases hu0 : u = 0
              · simp only [hu0, ↓reduceIte] at hown_eq
                exact hk_next_ne_prev (congrArg Fin.val hown_eq)
              · simp only [hu0, ↓reduceIte] at hown_eq
                exact hk_next_ne_k hown_eq
          let mu_q : Fin Qs.length := ⟨mu.val, by rw [hQs_len]; exact mu.isLt⟩
          let mv_q : Fin Qs.length := ⟨mv.val, by rw [hQs_len]; exact mv.isLt⟩
          have hne_u1_q : (mu_q.val + 1) % Qs.length ≠ mv_q.val := by
            dsimp only [mu_q, mv_q]; rw [hQs_len]; exact hne_u1
          have hne_v1_q : (mv_q.val + 1) % Qs.length ≠ mu_q.val := by
            dsimp only [mv_q, mu_q]; rw [hQs_len]; exact hne_v1
          have hDisjQ := hSimp.2.2.2 mu_q mv_q hne_uv hne_u1_q hne_v1_q
          dsimp only [mu_q, mv_q] at hDisjQ
          rwa [hQs_edge mu, hQs_edge mv] at hDisjQ
        have hSub_i : E_pk s i ⊆ E_qs s (mOfA a ha_le) := hGroupA_sub s i hi hAi
        have hSub_j : E_pk s j ⊆ E_qs s (mOfA b hb_le) := hGroupA_sub s j hj hAj
        rcases hab_gap with hab | hba
        · exact Disjoint.mono hSub_i hSub_j (hDisj_m a b ha_le hb_le hab)
        · exact (Disjoint.mono hSub_j hSub_i (hDisj_m b a hb_le ha_le hba)).symm

    have hEv_rad : ∀ᶠ s in nhds (0 : ℝ), ∀ b : Fin (2 * L),
        0 < (σ : ℝ) * det2D (U_s s b.val - p_k) (U_s s (b.val + 1) - p_k) := by
      rw [Filter.eventually_all]
      intro b
      have hc : Continuous (fun s : ℝ => (σ : ℝ) * det2D (U_s s b.val - p_k) (U_s s (b.val + 1) - p_k)) := by
        unfold det2D
        have hc1 := hUs_cont b.val (by omega)
        have hc2 := hUs_cont (b.val + 1) (by omega)
        fun_prop
      have h0 : 0 < (σ : ℝ) * det2D (U_s 0 b.val - p_k) (U_s 0 (b.val + 1) - p_k) := by
        rw [hUs_zero b.val (by omega), hUs_zero (b.val + 1) (by omega)]
        exact hDet_rad0 b.val b.isLt
      exact hc.tendsto 0 (Ioi_mem_nhds h0)

    have hEv_cor_out : ∀ᶠ s in nhds (0 : ℝ),
        det2D (qPt s (lastQ k) - U_s s 0) (U_s s 1 - U_s s 0) ≠ 0 := by
      have hc : Continuous (fun s : ℝ =>
          -(σ : ℝ) * det2D (qPt s (lastQ k) - U_s s 0) (U_s s 1 - U_s s 0)) := by
        unfold det2D
        have hc0 := hUs_cont 0 (by omega)
        have hc1 := hUs_cont 1 (by omega)
        dsimp only [qPt]
        fun_prop
      have h0 : 0 < -(σ : ℝ) * det2D (qPt 0 (lastQ k) - U_s 0 0) (U_s 0 1 - U_s 0 0) := by
        rw [hqPt_zero, hOwner_last, hUs_zero 0 (by omega), hUs_zero 1 (by omega)]
        have hEq : -(σ : ℝ) * det2D (p_k - U0 0) (U0 1 - U0 0) =
            (σ : ℝ) * det2D (U0 0 - p_k) (U0 1 - p_k) := by
          dsimp only [det2D, p_k]
          simp only [Prod.fst_sub, Prod.snd_sub]
          ring
        rw [hEq]
        exact hDet_rad0 0 (by omega)
      filter_upwards [hc.tendsto 0 (Ioi_mem_nhds h0)] with s hs hzero
      simp only [Set.mem_preimage, Set.mem_Ioi] at hs
      rw [hzero, mul_zero] at hs
      exact lt_irrefl 0 hs

    have hEv_cor_in : ∀ᶠ s in nhds (0 : ℝ),
        det2D (U_s s (2 * L - 1) - U_s s (2 * L)) (qPt s (firstQ k) - U_s s (2 * L)) ≠ 0 := by
      have hc : Continuous (fun s : ℝ =>
          -(σ : ℝ) * det2D (U_s s (2 * L - 1) - U_s s (2 * L)) (qPt s (firstQ k) - U_s s (2 * L))) := by
        unfold det2D
        have hc1 := hUs_cont (2 * L - 1) (by omega)
        have hc2 := hUs_cont (2 * L) le_rfl
        dsimp only [qPt]
        fun_prop
      have h0 : 0 < -(σ : ℝ) * det2D (U_s 0 (2 * L - 1) - U_s 0 (2 * L)) (qPt 0 (firstQ k) - U_s 0 (2 * L)) := by
        rw [hqPt_zero, hOwner_first, hUs_zero (2 * L - 1) (by omega), hUs_zero (2 * L) le_rfl]
        have hEq : -(σ : ℝ) * det2D (U0 (2 * L - 1) - U0 (2 * L)) (p_k - U0 (2 * L)) =
            (σ : ℝ) * det2D (U0 (2 * L - 1) - p_k) (U0 (2 * L - 1 + 1) - p_k) := by
          have hp1 : 2 * L - 1 + 1 = 2 * L := by omega
          rw [hp1]
          dsimp only [det2D, p_k]
          simp only [Prod.fst_sub, Prod.snd_sub]
          ring
        rw [hEq]
        exact hDet_rad0 (2 * L - 1) (by omega)
      filter_upwards [hc.tendsto 0 (Ioi_mem_nhds h0)] with s hs hzero
      simp only [Set.mem_preimage, Set.mem_Ioi] at hs
      rw [hzero, mul_zero] at hs
      exact lt_irrefl 0 hs

    have hEv_seg_pert : ∀ (f₁ f₂ g₁ g₂ : ℝ → ℝ × ℝ),
        Continuous f₁ → Continuous f₂ → Continuous g₁ → Continuous g₂ →
        Disjoint (segment ℝ (f₁ 0) (f₂ 0)) (segment ℝ (g₁ 0) (g₂ 0)) →
        ∀ᶠ s in nhds (0 : ℝ), Disjoint (segment ℝ (f₁ s) (f₂ s)) (segment ℝ (g₁ s) (g₂ s)) := by
      intro f₁ f₂ g₁ g₂ cf₁ cf₂ cg₁ cg₂ hDisj0
      obtain ⟨δ, hδ, hPert⟩ := hDisjPerturb (f₁ 0) (f₂ 0) (g₁ 0) (g₂ 0) hDisj0
      have e1 : ∀ᶠ s in nhds (0 : ℝ), ‖f₁ s - f₁ 0‖ < δ :=
        ((cf₁.sub continuous_const).norm).tendsto 0 (Iio_mem_nhds (by simpa using hδ))
      have e2 : ∀ᶠ s in nhds (0 : ℝ), ‖f₂ s - f₂ 0‖ < δ :=
        ((cf₂.sub continuous_const).norm).tendsto 0 (Iio_mem_nhds (by simpa using hδ))
      have e3 : ∀ᶠ s in nhds (0 : ℝ), ‖g₁ s - g₁ 0‖ < δ :=
        ((cg₁.sub continuous_const).norm).tendsto 0 (Iio_mem_nhds (by simpa using hδ))
      have e4 : ∀ᶠ s in nhds (0 : ℝ), ‖g₂ s - g₂ 0‖ < δ :=
        ((cg₂.sub continuous_const).norm).tendsto 0 (Iio_mem_nhds (by simpa using hδ))
      filter_upwards [e1, e2, e3, e4] with s h1 h2 h3 h4
      exact hPert _ _ _ _ h1 h2 h3 h4

    have hEv_BB_nonadj : ∀ᶠ s in nhds (0 : ℝ), ∀ p : Fin (2 * L) × Fin (2 * L),
        p.1.val + 2 ≤ p.2.val →
        Disjoint (segment ℝ (U_s s p.1.val) (U_s s (p.1.val + 1)))
                 (segment ℝ (U_s s p.2.val) (U_s s (p.2.val + 1))) := by
      rw [Filter.eventually_all]
      intro p
      by_cases hgap : p.1.val + 2 ≤ p.2.val
      · have hEv0 := hEv_seg_pert (fun s => U_s s p.1.val) (fun s => U_s s (p.1.val + 1))
          (fun s => U_s s p.2.val) (fun s => U_s s (p.2.val + 1))
          (hUs_cont _ (by omega)) (hUs_cont _ (by omega))
          (hUs_cont _ (by omega)) (hUs_cont _ (by omega))
          (by rw [hUs_zero _ (by omega), hUs_zero _ (by omega),
                  hUs_zero _ (by omega), hUs_zero _ (by omega)]
              exact hDisj_nonadj0 p.1.val p.1.isLt p.2.val p.2.isLt hgap)
        filter_upwards [hEv0] with s hs _
        exact hs
      · exact Filter.Eventually.of_forall (fun _ h => absurd h hgap)

    have hEv_WB : ∀ᶠ s in nhds (0 : ℝ), ∀ p : Fin (W_k - 1) × Fin (2 * L),
        Disjoint (E_pk s p.1.val) (segment ℝ (U_s s p.2.val) (U_s s (p.2.val + 1))) := by
      rw [Filter.eventually_all]
      intro p
      have hrW : p.1.val < W_k := by omega
      have hr1W : p.1.val + 1 < W_k := by omega
      have hip1 : (p.1.val + 1) % N_k = p.1.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hDisj0 : Disjoint (segment ℝ (qPt 0 ⟨f_k + p.1.val, by omega⟩)
          (qPt 0 ⟨f_k + (p.1.val + 1), by omega⟩))
          (segment ℝ (U_s 0 p.2.val) (U_s 0 (p.2.val + 1))) := by
        rw [hqPt_wedge 0 p.1.val hrW, hqPt_wedge 0 (p.1.val + 1) hr1W]
        simp only [zero_smul, add_zero, segment_same]
        rw [hUs_zero _ (by omega), hUs_zero _ (by omega), Set.disjoint_singleton_left]
        exact hPk_not_link0 p.2.val p.2.isLt
      have hEv0 := hEv_seg_pert
        (fun s => qPt s ⟨f_k + p.1.val, by omega⟩)
        (fun s => qPt s ⟨f_k + (p.1.val + 1), by omega⟩)
        (fun s => U_s s p.2.val) (fun s => U_s s (p.2.val + 1))
        (by dsimp only [qPt]; fun_prop) (by dsimp only [qPt]; fun_prop)
        (hUs_cont _ (by omega)) (hUs_cont _ (by omega)) hDisj0
      filter_upwards [hEv0] with s hs
      dsimp only [E_pk, V_pk]
      simp only [hrW, hip1, hr1W, ↓reduceDIte]
      exact hs

    have hEv_outB : ∀ᶠ s in nhds (0 : ℝ), ∀ b : Fin (2 * L), 1 ≤ b.val →
        Disjoint (E_pk s (W_k - 1)) (segment ℝ (U_s s b.val) (U_s s (b.val + 1))) := by
      rw [Filter.eventually_all]
      intro b
      by_cases hb1 : 1 ≤ b.val
      · have hDisj0 : Disjoint (segment ℝ (qPt 0 (lastQ k)) (U_s 0 0))
            (segment ℝ (U_s 0 b.val) (U_s 0 (b.val + 1))) := by
          rw [hqPt_zero, hOwner_last, hUs_zero 0 (by omega),
              hUs_zero b.val (by omega), hUs_zero (b.val + 1) (by omega)]
          exact hDisj_out0 b.val b.isLt hb1
        have hEv0 := hEv_seg_pert
          (fun s => qPt s (lastQ k)) (fun s => U_s s 0)
          (fun s => U_s s b.val) (fun s => U_s s (b.val + 1))
          (by dsimp only [qPt]; fun_prop) (hUs_cont 0 (by omega))
          (hUs_cont _ (by omega)) (hUs_cont _ (by omega)) hDisj0
        filter_upwards [hEv0] with s hs _
        have hip1 : (W_k - 1 + 1) % N_k = W_k := by
          rw [show W_k - 1 + 1 = W_k by omega, Nat.mod_eq_of_lt (by omega)]
        have h1 : W_k - 1 < W_k := by omega
        have h2 : ¬ (W_k < W_k) := lt_irrefl W_k
        have hFinL : (⟨f_k + (W_k - 1), by omega⟩ : Fin M_s) = lastQ k := Fin.ext (by dsimp; omega)
        dsimp only [E_pk, V_pk]
        simp only [h1, hip1, h2, ↓reduceDIte, Nat.sub_self, hFinL]
        exact hs
      · exact Filter.Eventually.of_forall (fun _ h => absurd h hb1)

    have hEv_inB : ∀ᶠ s in nhds (0 : ℝ), ∀ b : Fin (2 * L), b.val + 2 ≤ 2 * L →
        Disjoint (E_pk s (N_k - 1)) (segment ℝ (U_s s b.val) (U_s s (b.val + 1))) := by
      rw [Filter.eventually_all]
      intro b
      by_cases hb2 : b.val + 2 ≤ 2 * L
      · have hDisj0 : Disjoint (segment ℝ (U_s 0 (2 * L)) (qPt 0 (firstQ k)))
            (segment ℝ (U_s 0 b.val) (U_s 0 (b.val + 1))) := by
          rw [hqPt_zero, hOwner_first, hUs_zero (2 * L) le_rfl,
              hUs_zero b.val (by omega), hUs_zero (b.val + 1) (by omega)]
          exact hDisj_in0 b.val b.isLt hb2
        have hEv0 := hEv_seg_pert
          (fun s => U_s s (2 * L)) (fun s => qPt s (firstQ k))
          (fun s => U_s s b.val) (fun s => U_s s (b.val + 1))
          (hUs_cont (2 * L) le_rfl) (by dsimp only [qPt]; fun_prop)
          (hUs_cont _ (by omega)) (hUs_cont _ (by omega)) hDisj0
        filter_upwards [hEv0] with s hs _
        have hip1 : (N_k - 1 + 1) % N_k = 0 := by
          rw [show N_k - 1 + 1 = N_k by omega, Nat.mod_self]
        have h1 : ¬ (N_k - 1 < W_k) := by omega
        have h2 : 0 < W_k := by omega
        have hsub : N_k - 1 - W_k = 2 * L := by omega
        have hFinF : (⟨f_k, by omega⟩ : Fin M_s) = firstQ k := Fin.ext rfl
        dsimp only [E_pk, V_pk]
        simp only [h1, hip1, h2, ↓reduceDIte, hsub, add_zero, hFinF]
        exact hs
      · exact Filter.Eventually.of_forall (fun _ h => absurd h hb2)

    obtain ⟨ρ₁, hρ₁, hAv₁⟩ := hAvoidTriHull z_star p_k (U0 0) hz_not_out0
    obtain ⟨ρ₂, hρ₂, hAv₂⟩ := hAvoidTriHull z_star (U0 0) (U0 1) (hz_not_link0 0 (by omega))
    obtain ⟨ρ₃, hρ₃, hAv₃⟩ := hAvoidTriHull z_star (U0 (2 * L - 1)) (U0 (2 * L))
      (by have hp1 : 2 * L - 1 + 1 = 2 * L := by omega
          rw [← hp1]; exact hz_not_link0 (2 * L - 1) (by omega))
    obtain ⟨ρ₄, hρ₄, hAv₄⟩ := hAvoidTriHull z_star (U0 (2 * L)) p_k hz_not_in0
    let ρ_min : ℝ := min (min ρ₁ ρ₂) (min ρ₃ ρ₄)
    have hρ_pos : 0 < ρ_min :=
      lt_min (lt_min hρ₁ hρ₂) (lt_min hρ₃ hρ₄)
    have hρ_le1 : ρ_min ≤ ρ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hρ_le2 : ρ_min ≤ ρ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hρ_le3 : ρ_min ≤ ρ₃ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hρ_le4 : ρ_min ≤ ρ₄ := le_trans (min_le_right _ _) (min_le_right _ _)

    have hEv_rho_wedge : ∀ᶠ s in nhds (0 : ℝ), ∀ r : Fin W_k,
        ‖qPt s ⟨f_k + r.val, by omega⟩ - p_k‖ < ρ_min := by
      rw [Filter.eventually_all]
      intro r
      have hc : Continuous (fun s : ℝ => ‖qPt s ⟨f_k + r.val, by omega⟩ - p_k‖) := by
        dsimp only [qPt]; fun_prop
      have h0 : ‖qPt 0 ⟨f_k + r.val, by omega⟩ - p_k‖ < ρ_min := by
        rw [hqPt_wedge 0 r.val r.isLt]; simpa using hρ_pos
      exact hc.tendsto 0 (Iio_mem_nhds h0)

    have hEv_rho_U0 : ∀ᶠ s in nhds (0 : ℝ), ‖U_s s 0 - U0 0‖ < ρ_min := by
      have hc : Continuous (fun s : ℝ => ‖U_s s 0 - U0 0‖) :=
        ((hUs_cont 0 (by omega)).sub continuous_const).norm
      have h0 : ‖U_s 0 0 - U0 0‖ < ρ_min := by
        rw [hUs_zero 0 (by omega)]; simpa using hρ_pos
      exact hc.tendsto 0 (Iio_mem_nhds h0)

    have hEv_rho_U2L : ∀ᶠ s in nhds (0 : ℝ), ‖U_s s (2 * L) - U0 (2 * L)‖ < ρ_min := by
      have hc : Continuous (fun s : ℝ => ‖U_s s (2 * L) - U0 (2 * L)‖) :=
        ((hUs_cont (2 * L) le_rfl).sub continuous_const).norm
      have h0 : ‖U_s 0 (2 * L) - U0 (2 * L)‖ < ρ_min := by
        rw [hUs_zero (2 * L) le_rfl]; simpa using hρ_pos
      exact hc.tendsto 0 (Iio_mem_nhds h0)

    have hEv_all := hEv_rad.and (hEv_cor_out.and (hEv_cor_in.and
      (hEv_BB_nonadj.and (hEv_WB.and (hEv_outB.and (hEv_inB.and
        (hEv_rho_wedge.and (hEv_rho_U0.and hEv_rho_U2L))))))))

    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hEv_all
    let ε_k : ℝ := min ε₁ (δ₀ / 2)
    refine ⟨ε_k, ⟨lt_min hε₁ (half_pos hδ₀_pos), min_le_left _ _⟩, ?_⟩
    intro s hs
    have hs_in1 : s ∈ Set.Ioc (0 : ℝ) ε₁ := ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩
    have hdist : dist s 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      have hle : ε_k ≤ δ₀ / 2 := min_le_right _ _
      linarith [hs.2]
    rcases hδ₀ hdist with ⟨hRad_s, hCorOut_s, hCorIn_s, hBB_s, hWB_s, hOutB_s, hInB_s,
      hRhoW_s, hRhoU0_s, hRhoU2L_s⟩
    obtain ⟨hGA_ne, hGA_adj, hGA_disj⟩ := hGroupA_props s hs_in1

    let Pk := wedgeStarPocket2D intV Q₀ M_s firstQ lastQ vMove fanV fanC k s
    change IsSimplePoly2D Pk ∧ z_star ∉ polyEdgeSet2D Pk ∧ wRay Pk z_star = σ
    have hPk_fn : Pk = List.ofFn (fun i : Fin N_k => V_pk s i.val) := hPk_eq s
    have hPk_len : Pk.length = N_k := by rw [hPk_fn, List.length_ofFn]
    have hPk_get : ∀ (i : ℕ) (hi : i < Pk.length), Pk[i]'hi = V_pk s i := by
      intro i hi
      have hi' : i < (List.ofFn (fun j : Fin N_k => V_pk s j.val)).length := by
        rw [List.length_ofFn]; rw [hPk_len] at hi; exact hi
      have hg : Pk[i]'hi = (List.ofFn (fun j : Fin N_k => V_pk s j.val))[i]'hi' := by
        congr 1
      rw [hg, List.getElem_ofFn]
    have hPk_seg : ∀ i : Fin Pk.length,
        segment ℝ (Pk[i.val]'i.isLt)
          (Pk[(i.val + 1) % Pk.length]'(Nat.mod_lt _ (by omega))) = E_pk s i.val := by
      intro i
      rw [hPk_get i.val i.isLt, hPk_get ((i.val + 1) % Pk.length) (Nat.mod_lt _ (by omega)),
          congrArg (fun n => (i.val + 1) % n) hPk_len]
    have hLink_seg : ∀ (b : ℕ) (hb : b < 2 * L),
        E_pk s (W_k + b) = segment ℝ (U_s s b) (U_s s (b + 1)) := by
      intro b hb
      have h1 : ¬ (W_k + b < W_k) := by omega
      have hip1 : (W_k + b + 1) % N_k = W_k + (b + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : ¬ (W_k + (b + 1) < W_k) := by omega
      dsimp only [E_pk, V_pk]
      simp only [h1, hip1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]

    have hSimplePk : IsSimplePoly2D Pk := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i
        rw [hPk_get i.val i.isLt, hPk_get ((i.val + 1) % Pk.length) (Nat.mod_lt _ (by omega)),
            congrArg (fun n => (i.val + 1) % n) hPk_len]
        have hi_lt : i.val < N_k := hPk_len ▸ i.isLt
        by_cases hA : i.val < W_k ∨ i.val = N_k - 1
        · exact hGA_ne i.val hi_lt hA
        · have hb_lt : i.val - W_k < 2 * L := by omega
          have hi_eq : i.val = W_k + (i.val - W_k) := by omega
          have hip1 : (i.val + 1) % N_k = W_k + (i.val - W_k + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          dsimp only [V_pk]
          have h1 : ¬ (i.val < W_k) := by omega
          have h2 : ¬ (W_k + (i.val - W_k + 1) < W_k) := by omega
          simp only [h1, hip1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
          intro hEq
          have hpos := hRad_s ⟨i.val - W_k, hb_lt⟩
          dsimp only at hpos
          have hd0 : ∀ v : ℝ × ℝ, det2D v v = 0 := fun v => by dsimp [det2D]; ring
          rw [hEq, hd0, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      · intro i
        have hi_lt : i.val < N_k := hPk_len ▸ i.isLt
        let i1 : Fin Pk.length := ⟨(i.val + 1) % Pk.length, Nat.mod_lt _ (by omega)⟩
        have hi1_val : i1.val = (i.val + 1) % N_k := congrArg (fun n => (i.val + 1) % n) hPk_len
        have hSeg1 : segment ℝ (Pk[i.val]'i.isLt) (Pk[i1.val]'i1.isLt) = E_pk s i.val := hPk_seg i
        have hSeg2 : segment ℝ (Pk[i1.val]'i1.isLt)
            (Pk[(i.val + 2) % Pk.length]'(Nat.mod_lt _ (by omega))) =
            E_pk s ((i.val + 1) % N_k) := by
          have hs2 := hPk_seg i1
          have hmod2 : (i1.val + 1) % Pk.length = (i.val + 2) % Pk.length := by
            dsimp only [i1]
            rw [Nat.mod_add_mod]
          have hget2 : Pk[(i1.val + 1) % Pk.length]'(Nat.mod_lt _ (by omega)) =
              Pk[(i.val + 2) % Pk.length]'(Nat.mod_lt _ (by omega)) := by
            congr 1
          rw [hget2] at hs2
          exact hs2.trans (congrArg (E_pk s) hi1_val)
        rw [hSeg1, hSeg2, hPk_get i1.val i1.isLt, hi1_val]
        by_cases hGA2 : i.val < W_k - 1 ∨ i.val = N_k - 1
        · exact hGA_adj i.val hi_lt hGA2
        · by_cases hi_out : i.val = W_k - 1
          · rw [hi_out]
            have hip1 : (W_k - 1 + 1) % N_k = W_k := by
              rw [show W_k - 1 + 1 = W_k by omega, Nat.mod_eq_of_lt (by omega)]
            rw [hip1]
            have hLink0 : E_pk s W_k = segment ℝ (U_s s 0) (U_s s 1) := by
              simpa only [Nat.add_zero] using hLink_seg 0 (by omega)
            have hEout : E_pk s (W_k - 1) = segment ℝ (qPt s (lastQ k)) (U_s s 0) := by
              have h1 : W_k - 1 < W_k := by omega
              have h2 : ¬ (W_k < W_k) := lt_irrefl W_k
              have hFinL : (⟨f_k + (W_k - 1), by omega⟩ : Fin M_s) = lastQ k := Fin.ext (by dsimp; omega)
              dsimp only [E_pk, V_pk]
              simp only [h1, hip1, h2, ↓reduceDIte, Nat.sub_self, hFinL]
            have hVW : V_pk s W_k = U_s s 0 := by
              dsimp only [V_pk]
              have h2 : ¬ (W_k < W_k) := lt_irrefl W_k
              simp only [h2, ↓reduceDIte, Nat.sub_self]
            rw [hEout, hLink0, hVW]
            exact hCornerNe (qPt s (lastQ k)) (U_s s 0) (U_s s 1) hCorOut_s
          · by_cases hi_in : i.val = N_k - 2
            · rw [hi_in]
              have hip1 : (N_k - 2 + 1) % N_k = N_k - 1 := by
                rw [show N_k - 2 + 1 = N_k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
              have hi_eq : N_k - 2 = W_k + (2 * L - 1) := by omega
              have hb_lt : 2 * L - 1 < 2 * L := by omega
              have hp1_2L : 2 * L - 1 + 1 = 2 * L := by omega
              rw [hip1, hi_eq, hLink_seg (2 * L - 1) hb_lt, hp1_2L]
              have h1 : ¬ (N_k - 1 < W_k) := by omega
              have hip2 : (N_k - 1 + 1) % N_k = 0 := by
                rw [show N_k - 1 + 1 = N_k by omega, Nat.mod_self]
              have h2 : 0 < W_k := by omega
              have hsub : N_k - 1 - W_k = 2 * L := by omega
              have hFinF : (⟨f_k, by omega⟩ : Fin M_s) = firstQ k := Fin.ext rfl
              dsimp only [E_pk, V_pk]
              simp only [h1, hip2, h2, ↓reduceDIte, hsub, add_zero, hFinF]
              exact hCornerNe (U_s s (2 * L - 1)) (U_s s (2 * L)) (qPt s (firstQ k)) hCorIn_s
            · let b := i.val - W_k
              have hb_lt : b + 1 < 2 * L := by omega
              have hi_eq : i.val = W_k + b := by omega
              have hip1 : (i.val + 1) % N_k = W_k + (b + 1) := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              have h1 : E_pk s i.val = segment ℝ (U_s s b) (U_s s (b + 1)) := by
                conv_lhs => rw [hi_eq]
                exact hLink_seg b (by omega)
              have h2 : E_pk s ((i.val + 1) % N_k) = segment ℝ (U_s s (b + 1)) (U_s s (b + 2)) := by
                rw [hip1]
                exact hLink_seg (b + 1) hb_lt
              have hV : V_pk s ((i.val + 1) % N_k) = U_s s (b + 1) := by
                rw [hip1]; dsimp only [V_pk]
                have hn : ¬ (W_k + (b + 1) < W_k) := by omega
                simp only [hn, ↓reduceDIte, Nat.add_sub_cancel_left]
              rw [h1, h2, hV]
              exact hConeCorner σ p_k (U_s s b) (U_s s (b + 1)) (U_s s (b + 2)) hσ
                (hRad_s ⟨b, by omega⟩) (hRad_s ⟨b + 1, hb_lt⟩)
      · intro i j hij hij1 hji1
        rw [hPk_seg i, hPk_seg j]
        rw [congrArg (fun n => (i.val + 1) % n) hPk_len] at hij1
        rw [congrArg (fun n => (j.val + 1) % n) hPk_len] at hji1
        have hi_lt : i.val < N_k := hPk_len ▸ i.isLt
        have hj_lt : j.val < N_k := hPk_len ▸ j.isLt
        have hCrossDisj : ∀ u v : ℕ, u < N_k → v < N_k →
            (u < W_k ∨ u = N_k - 1) → (W_k ≤ v ∧ v < N_k - 1) →
            (u + 1) % N_k ≠ v → (v + 1) % N_k ≠ u →
            Disjoint (E_pk s u) (E_pk s v) := by
          intro u v hu hv hAu hBv huv1 hvu1
          let b := v - W_k
          have hb_lt : b < 2 * L := by omega
          have hv_eq : v = W_k + b := by omega
          rw [hv_eq, hLink_seg b hb_lt]
          rcases hAu with huW | rfl
          · by_cases huW1 : u < W_k - 1
            · exact hWB_s (⟨u, huW1⟩, ⟨b, hb_lt⟩)
            · have hu_eq : u = W_k - 1 := by omega
              subst hu_eq
              have hb1 : 1 ≤ b := by
                by_contra hb0
                have hb_z : b = 0 := by omega
                apply huv1
                rw [show W_k - 1 + 1 = W_k by omega, Nat.mod_eq_of_lt (by omega : W_k < N_k), hv_eq, hb_z, add_zero]
              exact hOutB_s ⟨b, hb_lt⟩ hb1
          · have hb2 : b + 2 ≤ 2 * L := by
              by_contra hb_end
              have hb_last : b = 2 * L - 1 := by omega
              apply hvu1
              rw [hv_eq, hb_last, show W_k + (2 * L - 1) + 1 = N_k - 1 by omega,
                  Nat.mod_eq_of_lt (by omega : N_k - 1 < N_k)]
            exact hInB_s ⟨b, hb_lt⟩ hb2
        by_cases hAi : i.val < W_k ∨ i.val = N_k - 1
        · by_cases hAj : j.val < W_k ∨ j.val = N_k - 1
          · exact hGA_disj i.val hi_lt j.val hj_lt hAi hAj hij hij1 hji1
          · exact hCrossDisj i.val j.val hi_lt hj_lt hAi ⟨by omega, by omega⟩ hij1 hji1
        · by_cases hAj : j.val < W_k ∨ j.val = N_k - 1
          · exact (hCrossDisj j.val i.val hj_lt hi_lt hAj ⟨by omega, by omega⟩ hji1 hij1).symm
          · let b₁ := i.val - W_k
            let b₂ := j.val - W_k
            have hb₁_lt : b₁ < 2 * L := by omega
            have hb₂_lt : b₂ < 2 * L := by omega
            have hi_eq : i.val = W_k + b₁ := by omega
            have hj_eq : j.val = W_k + b₂ := by omega
            rw [hi_eq, hj_eq, hLink_seg b₁ hb₁_lt, hLink_seg b₂ hb₂_lt]
            have hgap : b₁ + 2 ≤ b₂ ∨ b₂ + 2 ≤ b₁ := by
              by_contra hng
              have hcl : b₁ = b₂ ∨ b₁ + 1 = b₂ ∨ b₂ + 1 = b₁ := by omega
              rcases hcl with heq | h12 | h21
              · exact hij (by omega)
              · apply hij1
                rw [hi_eq, hj_eq, ← h12, show W_k + b₁ + 1 = W_k + (b₁ + 1) by omega,
                    Nat.mod_eq_of_lt (by omega)]
              · apply hji1
                rw [hi_eq, hj_eq, ← h21, show W_k + b₂ + 1 = W_k + (b₂ + 1) by omega,
                    Nat.mod_eq_of_lt (by omega)]
            rcases hgap with h12 | h21
            · exact hBB_s (⟨b₁, hb₁_lt⟩, ⟨b₂, hb₂_lt⟩) h12
            · exact (hBB_s (⟨b₂, hb₂_lt⟩, ⟨b₁, hb₁_lt⟩) h21).symm

    have hNorm_self : ∀ p : ℝ × ℝ, ‖p - p‖ = 0 := fun p => by simp
    have hAv_wedge : ∀ (r : ℕ) (hr : r < W_k - 1),
        z_star ∉ triHull2D (p_k, qPt s ⟨f_k + r, by omega⟩, qPt s ⟨f_k + (r + 1), by omega⟩) := by
      intro r hr
      exact hAv₁ p_k (qPt s ⟨f_k + r, by omega⟩) (qPt s ⟨f_k + (r + 1), by omega⟩)
        (Or.inl (by rw [hNorm_self]; exact hρ₁))
        (Or.inl (lt_of_lt_of_le (hRhoW_s ⟨r, by omega⟩) hρ_le1))
        (Or.inl (lt_of_lt_of_le (hRhoW_s ⟨r + 1, by omega⟩) hρ_le1))
    have hAv_out1 : z_star ∉ triHull2D (p_k, qPt s (lastQ k), U_s s 0) := by
      have hFinL : lastQ k = ⟨f_k + (W_k - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      exact hAv₁ p_k (qPt s (lastQ k)) (U_s s 0)
        (Or.inl (by rw [hNorm_self]; exact hρ₁))
        (Or.inl (by rw [hFinL]; exact lt_of_lt_of_le (hRhoW_s ⟨W_k - 1, by omega⟩) hρ_le1))
        (Or.inr (lt_of_lt_of_le hRhoU0_s hρ_le1))
    have hAv_out2 : z_star ∉ triHull2D (p_k, U0 0, U_s s 0) :=
      hAv₁ p_k (U0 0) (U_s s 0)
        (Or.inl (by rw [hNorm_self]; exact hρ₁))
        (Or.inr (by rw [hNorm_self]; exact hρ₁))
        (Or.inr (lt_of_lt_of_le hRhoU0_s hρ_le1))
    have hAv_out3 : z_star ∉ triHull2D (U0 0, U_s s 0, U0 1) :=
      hAv₂ (U0 0) (U_s s 0) (U0 1)
        (Or.inl (by rw [hNorm_self]; exact hρ₂))
        (Or.inl (lt_of_lt_of_le hRhoU0_s hρ_le2))
        (Or.inr (by rw [hNorm_self]; exact hρ₂))
    have hAv_in1 : z_star ∉ triHull2D (U0 (2 * L - 1), U0 (2 * L), U_s s (2 * L)) :=
      hAv₃ (U0 (2 * L - 1)) (U0 (2 * L)) (U_s s (2 * L))
        (Or.inl (by rw [hNorm_self]; exact hρ₃))
        (Or.inr (by rw [hNorm_self]; exact hρ₃))
        (Or.inr (lt_of_lt_of_le hRhoU2L_s hρ_le3))
    have hAv_in2 : z_star ∉ triHull2D (U0 (2 * L), U_s s (2 * L), p_k) :=
      hAv₄ (U0 (2 * L)) (U_s s (2 * L)) p_k
        (Or.inl (by rw [hNorm_self]; exact hρ₄))
        (Or.inl (lt_of_lt_of_le hRhoU2L_s hρ_le4))
        (Or.inr (by rw [hNorm_self]; exact hρ₄))
    have hAv_in3 : z_star ∉ triHull2D (U_s s (2 * L), qPt s (firstQ k), p_k) := by
      have hFinF : firstQ k = ⟨f_k + 0, by omega⟩ := Fin.ext rfl
      exact hAv₄ (U_s s (2 * L)) (qPt s (firstQ k)) p_k
        (Or.inl (lt_of_lt_of_le hRhoU2L_s hρ_le4))
        (Or.inr (by rw [hFinF]; exact lt_of_lt_of_le (hRhoW_s ⟨0, by omega⟩) hρ_le4))
        (Or.inr (by rw [hNorm_self]; exact hρ₄))

    have hz_not_Pk : z_star ∉ polyEdgeSet2D Pk := by
      intro hz_edge
      rcases Set.mem_iUnion.mp hz_edge with ⟨i, hi_seg⟩
      rw [hPk_seg i] at hi_seg
      have hi_lt : i.val < N_k := hPk_len ▸ i.isLt
      by_cases hiW1 : i.val < W_k - 1
      · have hip1 : (i.val + 1) % N_k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h1 : i.val < W_k := by omega
        have h2 : i.val + 1 < W_k := by omega
        dsimp only [E_pk, V_pk] at hi_seg
        simp only [h1, hip1, h2, ↓reduceDIte] at hi_seg
        exact hAv_wedge i.val hiW1 (segment_subset_convexHull (by simp) (by simp) hi_seg)
      · by_cases hi_out : i.val = W_k - 1
        · rw [hi_out] at hi_seg
          have hip1 : (W_k - 1 + 1) % N_k = W_k := by
            rw [show W_k - 1 + 1 = W_k by omega, Nat.mod_eq_of_lt (by omega)]
          have h1 : W_k - 1 < W_k := by omega
          have h2 : ¬ (W_k < W_k) := lt_irrefl W_k
          have hFinL : (⟨f_k + (W_k - 1), by omega⟩ : Fin M_s) = lastQ k := Fin.ext (by dsimp; omega)
          dsimp only [E_pk, V_pk] at hi_seg
          simp only [h1, hip1, h2, ↓reduceDIte, Nat.sub_self, hFinL] at hi_seg
          exact hAv_out1 (segment_subset_convexHull (by simp) (by simp) hi_seg)
        · by_cases hi_in : i.val = N_k - 1
          · rw [hi_in] at hi_seg
            have hip1 : (N_k - 1 + 1) % N_k = 0 := by
              rw [show N_k - 1 + 1 = N_k by omega, Nat.mod_self]
            have h1 : ¬ (N_k - 1 < W_k) := by omega
            have h2 : 0 < W_k := by omega
            have hsub : N_k - 1 - W_k = 2 * L := by omega
            have hFinF : (⟨f_k, by omega⟩ : Fin M_s) = firstQ k := Fin.ext rfl
            dsimp only [E_pk, V_pk] at hi_seg
            simp only [h1, hip1, h2, ↓reduceDIte, hsub, add_zero, hFinF] at hi_seg
            exact hAv_in3 (segment_subset_convexHull (by simp) (by simp) hi_seg)
          · let b := i.val - W_k
            have hb_lt : b < 2 * L := by omega
            have hi_eq : i.val = W_k + b := by omega
            rw [hi_eq, hLink_seg b hb_lt] at hi_seg
            by_cases hb0 : b = 0
            · rw [hb0, zero_add] at hi_seg
              have hU1 : U_s s 1 = U0 1 := by
                dsimp only [U_s]
                have hne2L : 1 ≠ 2 * L := by omega
                simp [hne2L]
              rw [hU1] at hi_seg
              exact hAv_out3 (segment_subset_convexHull (by simp) (by simp) hi_seg)
            · by_cases hb_last : b = 2 * L - 1
              · rw [hb_last] at hi_seg
                have hUprev : U_s s (2 * L - 1) = U0 (2 * L - 1) := by
                  dsimp only [U_s]
                  have hne0 : 2 * L - 1 ≠ 0 := by omega
                  have hne2L : 2 * L - 1 ≠ 2 * L := by omega
                  simp [hne0, hne2L]
                have hp1 : 2 * L - 1 + 1 = 2 * L := by omega
                rw [hUprev, hp1] at hi_seg
                exact hAv_in1 (segment_subset_convexHull (by simp) (by simp) hi_seg)
              · have hUb : U_s s b = U0 b := by
                  dsimp only [U_s]
                  have hne2L : b ≠ 2 * L := by omega
                  simp [hb0, hne2L]
                have hUb1 : U_s s (b + 1) = U0 (b + 1) := by
                  dsimp only [U_s]
                  have hne2L : b + 1 ≠ 2 * L := by omega
                  simp [hne2L]
                rw [hUb, hUb1] at hi_seg
                exact hz_not_link0 b hb_lt hi_seg

    have hwRayPk : wRay Pk z_star = σ := by
      let e_fn : ℕ → ℤ := fun i => edgeCrossInt (V_pk s i) (V_pk s ((i + 1) % N_k)) z_star
      have hw_eq_range : wRay Pk z_star = ((List.range N_k).map e_fn).sum := by
        unfold wRay
        congr 1
        apply List.ext_getElem
        · simp only [List.length_map, List.length_finRange, List.length_range, hPk_len]
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getElem_range]
          rw [hPk_get i (by simp only [List.length_map, List.length_finRange] at hi1; exact hi1),
              hPk_get ((i + 1) % Pk.length) (Nat.mod_lt _ (by omega)),
              hPk_len]
      rw [hw_eq_range]
      have hNk_split : N_k = ((W_k - 1) + 1) + 2 * L + 1 := by omega
      rw [hNk_split, List.range_add, List.range_add, List.range_add,
          List.map_append, List.map_append, List.map_append,
          List.sum_append, List.sum_append, List.sum_append]
      have hWedgeTel : ∀ (n : ℕ) (hn : n ≤ W_k - 1),
          ((List.range n).map e_fn).sum =
            edgeCrossInt p_k (qPt s ⟨f_k + n, by omega⟩) z_star -
            edgeCrossInt p_k (qPt s ⟨f_k, by omega⟩) z_star := by
        intro n hn
        induction n with
        | zero => simp
        | succ m ih =>
          have hm_lt : m < W_k - 1 := by omega
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, ih (by omega)]
          have hip1 : (m + 1) % N_k = m + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : m < W_k := by omega
          have h2 : m + 1 < W_k := by omega
          have he_m : e_fn m = edgeCrossInt (qPt s ⟨f_k + m, by omega⟩)
              (qPt s ⟨f_k + (m + 1), by omega⟩) z_star := by
            dsimp only [e_fn, V_pk]
            simp only [h1, hip1, h2, ↓reduceDIte]
          rw [he_m]
          have htri := hCrossAdd3 p_k (qPt s ⟨f_k + m, by omega⟩)
            (qPt s ⟨f_k + (m + 1), by omega⟩) z_star (hAv_wedge m hm_lt)
          omega
      have hSumWedge : ((List.range (W_k - 1)).map e_fn).sum =
          edgeCrossInt p_k (qPt s (lastQ k)) z_star -
          edgeCrossInt p_k (qPt s (firstQ k)) z_star := by
        rw [hWedgeTel (W_k - 1) le_rfl]
        have hFinL : (⟨f_k + (W_k - 1), by omega⟩ : Fin M_s) = lastQ k := Fin.ext (by dsimp; omega)
        have hFinF : (⟨f_k, by omega⟩ : Fin M_s) = firstQ k := Fin.ext rfl
        rw [hFinL, hFinF]
      have hSumOut : (((List.range 1).map (W_k - 1 + ·)).map e_fn).sum =
          edgeCrossInt (qPt s (lastQ k)) (U_s s 0) z_star := by
        have hr1 : List.range 1 = [0] := rfl
        rw [hr1, List.map_singleton, List.map_singleton, List.sum_singleton, add_zero]
        have hip1 : (W_k - 1 + 1) % N_k = W_k := by
          rw [show W_k - 1 + 1 = W_k by omega, Nat.mod_eq_of_lt (by omega)]
        have h1 : W_k - 1 < W_k := by omega
        have h2 : ¬ (W_k < W_k) := lt_irrefl W_k
        have hFinL : (⟨f_k + (W_k - 1), by omega⟩ : Fin M_s) = lastQ k := Fin.ext (by dsimp; omega)
        dsimp only [e_fn, V_pk]
        simp only [h1, hip1, h2, ↓reduceDIte, Nat.sub_self, hFinL]
      have hSumLink : (((List.range (2 * L)).map (W_k - 1 + 1 + ·)).map e_fn).sum =
          edgeCrossInt (U_s s 0) (U0 1) z_star +
          (((List.range (2 * L - 2)).map (fun m => edgeCrossInt (U0 (m + 1)) (U0 (m + 2)) z_star)).sum) +
          edgeCrossInt (U0 (2 * L - 1)) (U_s s (2 * L)) z_star := by
        have hOff : W_k - 1 + 1 = W_k := by omega
        rw [hOff]
        have hMapEq : ((List.range (2 * L)).map (W_k + ·)).map e_fn =
            (List.range (2 * L)).map (fun b => edgeCrossInt (U_s s b) (U_s s (b + 1)) z_star) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro b hb_mem
          have hb : b < 2 * L := List.mem_range.mp hb_mem
          simp only [Function.comp_apply]
          have h1 : ¬ (W_k + b < W_k) := by omega
          have hip1 : (W_k + b + 1) % N_k = W_k + (b + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have h2 : ¬ (W_k + (b + 1) < W_k) := by omega
          dsimp only [e_fn, V_pk]
          simp only [h1, hip1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
        rw [hMapEq]
        have h2L_split : 2 * L = 1 + (2 * L - 2) + 1 := by omega
        conv_lhs => rw [h2L_split]
        rw [List.range_add, List.range_add,
            List.map_append, List.map_append, List.sum_append, List.sum_append]
        have hL0 : ((List.range 1).map (fun b => edgeCrossInt (U_s s b) (U_s s (b + 1)) z_star)).sum =
            edgeCrossInt (U_s s 0) (U0 1) z_star := by
          have hr1 : List.range 1 = [0] := rfl
          rw [hr1, List.map_singleton, List.sum_singleton]
          have hU1 : U_s s 1 = U0 1 := by
            dsimp only [U_s]
            have hne2L : 1 ≠ 2 * L := by omega
            simp only [Nat.one_ne_zero, hne2L, ↓reduceIte]
          rw [zero_add, hU1]
        have hLMid : (((List.range (2 * L - 2)).map (1 + ·)).map (fun b =>
            edgeCrossInt (U_s s b) (U_s s (b + 1)) z_star)).sum =
            ((List.range (2 * L - 2)).map (fun m => edgeCrossInt (U0 (m + 1)) (U0 (m + 2)) z_star)).sum := by
          rw [List.map_map]
          congr 1
          apply List.map_congr_left
          intro m hm_mem
          have hm : m < 2 * L - 2 := List.mem_range.mp hm_mem
          have hUb : U_s s (1 + m) = U0 (m + 1) := by
            have hm1 : 1 + m = m + 1 := by omega
            rw [hm1]
            dsimp only [U_s]
            have hne0 : m + 1 ≠ 0 := by omega
            have hne2L : m + 1 ≠ 2 * L := by omega
            simp only [hne0, hne2L, ↓reduceIte]
          have hUb1 : U_s s (1 + m + 1) = U0 (m + 2) := by
            have hm2 : 1 + m + 1 = m + 2 := by omega
            rw [hm2]
            dsimp only [U_s]
            have hne0 : m + 2 ≠ 0 := by omega
            have hne2L : m + 2 ≠ 2 * L := by omega
            simp only [hne0, hne2L, ↓reduceIte]
          simp only [Function.comp_apply, hUb, hUb1]
        have hLLast : (((List.range 1).map (1 + (2 * L - 2) + ·)).map (fun b =>
            edgeCrossInt (U_s s b) (U_s s (b + 1)) z_star)).sum =
            edgeCrossInt (U0 (2 * L - 1)) (U_s s (2 * L)) z_star := by
          have hr1 : List.range 1 = [0] := rfl
          rw [hr1, List.map_singleton, List.map_singleton, List.sum_singleton, add_zero]
          have heq_b : 1 + (2 * L - 2) = 2 * L - 1 := by omega
          have heq_b1 : 2 * L - 1 + 1 = 2 * L := by omega
          have hUprev : U_s s (2 * L - 1) = U0 (2 * L - 1) := by
            dsimp only [U_s]
            have hne0 : 2 * L - 1 ≠ 0 := by omega
            have hne2L : 2 * L - 1 ≠ 2 * L := by omega
            simp only [hne0, hne2L, ↓reduceIte]
          rw [heq_b, hUprev, heq_b1]
        rw [hL0, hLMid, hLLast]
      have hSumIn : (((List.range 1).map (W_k - 1 + 1 + 2 * L + ·)).map e_fn).sum =
          edgeCrossInt (U_s s (2 * L)) (qPt s (firstQ k)) z_star := by
        have hr1 : List.range 1 = [0] := rfl
        rw [hr1, List.map_singleton, List.map_singleton, List.sum_singleton, add_zero]
        have heqN : W_k - 1 + 1 + 2 * L = N_k - 1 := by omega
        rw [heqN]
        have hip1 : (N_k - 1 + 1) % N_k = 0 := by
          rw [show N_k - 1 + 1 = N_k by omega, Nat.mod_self]
        have h1 : ¬ (N_k - 1 < W_k) := by omega
        have h2 : 0 < W_k := by omega
        have hsub : N_k - 1 - W_k = 2 * L := by omega
        have hFinF : (⟨f_k, by omega⟩ : Fin M_s) = firstQ k := Fin.ext rfl
        dsimp only [e_fn, V_pk]
        simp only [h1, hip1, h2, ↓reduceDIte, hsub, add_zero, hFinF]
      have hZeroLinkSplit : ((List.range (2 * L)).map (fun r => edgeCrossInt (U0 r) (U0 (r + 1)) z_star)).sum =
          edgeCrossInt (U0 0) (U0 1) z_star +
          (((List.range (2 * L - 2)).map (fun m => edgeCrossInt (U0 (m + 1)) (U0 (m + 2)) z_star)).sum) +
          edgeCrossInt (U0 (2 * L - 1)) (U0 (2 * L)) z_star := by
        have h2L_split : 2 * L = 1 + (2 * L - 2) + 1 := by omega
        conv_lhs => rw [h2L_split]
        rw [List.range_add, List.range_add, List.map_append, List.map_append,
            List.sum_append, List.sum_append]
        have hr1 : List.range 1 = [0] := rfl
        rw [hr1, List.map_singleton, List.sum_singleton,
            List.map_singleton, List.map_singleton, List.sum_singleton, add_zero]
        have heq_b : 1 + (2 * L - 2) = 2 * L - 1 := by omega
        have heq_b1 : 2 * L - 1 + 1 = 2 * L := by omega
        rw [heq_b, heq_b1, List.map_map]
        have hMidEq : List.map ((fun r => edgeCrossInt (U0 r) (U0 (r + 1)) z_star) ∘ (1 + ·))
            (List.range (2 * L - 2)) =
            List.map (fun m => edgeCrossInt (U0 (m + 1)) (U0 (m + 2)) z_star)
              (List.range (2 * L - 2)) := by
          apply List.map_congr_left
          intro m _
          simp only [Function.comp_apply]
          have hm1 : 1 + m = m + 1 := by omega
          rw [hm1]
        rw [hMidEq]
      have ht_out1 := hCrossAdd3 p_k (qPt s (lastQ k)) (U_s s 0) z_star hAv_out1
      have ht_out2 := hCrossAdd3 p_k (U0 0) (U_s s 0) z_star hAv_out2
      have ht_out3 := hCrossAdd3 (U0 0) (U_s s 0) (U0 1) z_star hAv_out3
      have ht_in1 := hCrossAdd3 (U0 (2 * L - 1)) (U0 (2 * L)) (U_s s (2 * L)) z_star hAv_in1
      have ht_in2 := hCrossAdd3 (U0 (2 * L)) (U_s s (2 * L)) p_k z_star hAv_in2
      have ht_in3 := hCrossAdd3 (U_s s (2 * L)) (qPt s (firstQ k)) p_k z_star hAv_in3
      have hanti_fk := hWind.1 p_k (qPt s (firstQ k)) z_star
      rw [hSumWedge, hSumOut, hSumLink, hSumIn]
      rw [hZeroLinkSplit] at hWind0
      omega

    exact ⟨hSimplePk, hz_not_Pk, hwRayPk⟩

  
  
  
  
  have hFoldMin : ∀ (xs : List ℝ) (a : ℝ), 0 < a → (∀ x ∈ xs, 0 < x) →
      0 < xs.foldr min a ∧ xs.foldr min a ≤ a ∧ ∀ x ∈ xs, xs.foldr min a ≤ x := by
    intro xs a ha
    induction xs with
    | nil =>
      intro _
      exact ⟨ha, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons hd tl ih =>
      intro hxs
      have hhd : 0 < hd := hxs hd List.mem_cons_self
      obtain ⟨hpos, hle_a, hle_tl⟩ := ih (fun x hx => hxs x (List.mem_cons_of_mem hd hx))
      simp only [List.foldr_cons]
      refine ⟨lt_min hhd hpos, le_trans (min_le_right _ _) hle_a, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (hle_tl x hxtl)

  rcases hPair with ⟨hσ₂, _, hintLen, _, _, hBoundsDom, hConfDom, hDetTgtMap, _, hInterBoth, _⟩
  rcases hWedge with ⟨_, hK₀_3, hMs_ge, hε₁, _, hBlkDom, hFirst0Dom, hStepDom, hLastMDom, _, hSimpSlices⟩

  have hDetDom0 : ∀ t ∈ idxTris,
      let u := evalIdxTri2D intDom K₀ t
      0 < ((1 : ℤ) : ℝ) * det2D (u.2.1 - u.1) (u.2.2 - u.1) := by
    intro t ht
    simp only [Int.cast_one, one_mul]
    exact hConfDom.2.1 (evalIdxTri2D intDom K₀ t) (List.mem_map_of_mem ht)

  have hDetTgt0 : ∀ t ∈ idxTris,
      let u := evalIdxTri2D intTgt Γ₀ t
      0 < (σ₂ : ℝ) * det2D (u.2.1 - u.1) (u.2.2 - u.1) := by
    intro t ht
    exact hDetTgtMap (evalIdxTri2D intTgt Γ₀ t) (List.mem_map_of_mem ht)

  have hBoundsTgt : ∀ t ∈ idxTris,
      centStart ≤ t.1 ∧ t.1 < intTgt.length ∧
      (t.2.1 < centStart ∨ (intTgt.length ≤ t.2.1 ∧ t.2.1 < intTgt.length + Γ₀.length)) ∧
      (t.2.2 < centStart ∨ (intTgt.length ≤ t.2.2 ∧ t.2.2 < intTgt.length + Γ₀.length)) ∧
      t.2.1 ≠ t.2.2 := by
    intro t ht
    rw [hintLen, ← hLen]
    exact hBoundsDom t ht

  let ownerTgt : Fin M_s → Fin Γ₀.length :=
    fun m => ⟨(ownerK m).val, Nat.lt_of_lt_of_eq (ownerK m).isLt hLen⟩
  let firstTgt0 : Fin Γ₀.length → Fin M_s :=
    fun k => firstIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen.symm⟩
  let lastTgt0 : Fin Γ₀.length → Fin M_s :=
    fun k => lastIdx ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen.symm⟩

  have hMs_ge_tgt : Γ₀.length ≤ M_s := hLen ▸ hMs_ge
  have hBlkTgt : ∀ j : Fin Γ₀.length,
      (firstTgt0 j).val ≤ (lastTgt0 j).val ∧
      (∀ m : Fin M_s, ownerTgt m = j ↔ (firstTgt0 j).val ≤ m.val ∧ m.val ≤ (lastTgt0 j).val) := by
    intro j
    let j_dom : Fin K₀.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen.symm⟩
    obtain ⟨h1, h2⟩ := hBlkDom j_dom
    refine ⟨h1, fun m => ?_⟩
    rw [← h2 m]
    constructor
    · intro h; exact Fin.ext (congrArg (fun x : Fin Γ₀.length => x.val) h)
    · intro h; exact Fin.ext (congrArg (fun x : Fin K₀.length => x.val) h)

  have hFirst0Tgt : ∀ h0 : 0 < Γ₀.length, (firstTgt0 ⟨0, h0⟩).val = 0 :=
    fun h0 => hFirst0Dom (Nat.lt_of_lt_of_eq h0 hLen.symm)
  have hStepTgt : ∀ (j : Fin Γ₀.length) (hj1 : j.val + 1 < Γ₀.length),
      (lastTgt0 j).val + 1 = (firstTgt0 ⟨j.val + 1, hj1⟩).val :=
    fun j hj1 => hStepDom ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hLen.symm⟩
      (Nat.lt_of_lt_of_eq hj1 hLen.symm)
  have hLastMTgt : ∀ hL : 0 < Γ₀.length,
      (lastTgt0 ⟨Γ₀.length - 1, Nat.sub_lt hL Nat.zero_lt_one⟩).val + 1 = M_s := by
    intro hL
    have hL0 : 0 < K₀.length := Nat.lt_of_lt_of_eq hL hLen.symm
    have hEqIdx : (⟨Γ₀.length - 1,
        Nat.lt_of_lt_of_eq (Nat.sub_lt hL Nat.zero_lt_one) hLen.symm⟩ : Fin K₀.length) =
        ⟨K₀.length - 1, Nat.sub_lt hL0 Nat.zero_lt_one⟩ := by
      apply Fin.ext; dsimp; omega
    change (lastIdx ⟨Γ₀.length - 1,
      Nat.lt_of_lt_of_eq (Nat.sub_lt hL Nat.zero_lt_one) hLen.symm⟩).val + 1 = M_s
    rw [hEqIdx]
    exact hLastMDom hL0

  have hSimpΓs : ∀ s ∈ Set.Ioc (0 : ℝ) ε₁,
      IsSimplePoly2D (List.ofFn (fun m : Fin M_s =>
        Γ₀[(ownerTgt m).val]'(ownerTgt m).isLt + s • vTgt m)) := by
    intro s hs
    have hS := (hSimpSlices s hs).2.1
    have hEqL : (List.ofFn (fun m : Fin M_s => Γ₀.getD (ownerK m).val (0, 0) + s • vTgt m)) =
        List.ofFn (fun m : Fin M_s => Γ₀[(ownerTgt m).val]'(ownerTgt m).isLt + s • vTgt m) := by
      congr 1; funext m
      have hlt : (ownerK m).val < Γ₀.length := (ownerTgt m).isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rwa [hEqL] at hS

  have hPkLenEq : ∀ (k : Fin K₀.length) (s : ℝ),
      let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen⟩
      (wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom (fanBdryV k) (fanBdryC k) k s).length =
      (wedgeStarPocket2D intTgt Γ₀ M_s firstTgt0 lastTgt0 vTgt (fanBdryV k) (fanBdryC k) k_tgt s).length := by
    intro k s k_tgt
    have hfk_eq : firstTgt0 k_tgt = firstIdx k := rfl
    have hlk_eq : lastTgt0 k_tgt = lastIdx k := rfl
    unfold wedgeStarPocket2D
    simp only [List.length_append, List.length_map, List.length_singleton, hfk_eq, hlk_eq]
    congr 1
    rw [List.length_flatMap, List.length_flatMap]
    rfl

  obtain ⟨ε_box, hε_box, hBoxProp⟩ :=
    hBoxClear hε₁ (fun s hs => (hSimpSlices s hs).1)
  obtain ⟨ε_det_dom, hε_det_dom, hDetDomS⟩ :=
    hDetClear intDom K₀ 1 firstIdx lastIdx vDom (by omega) (Or.inl rfl) hDetDom0
  obtain ⟨ε_det_tgt, hε_det_tgt, hDetTgtS⟩ :=
    hDetClear intTgt Γ₀ σ₂ firstTgt0 lastTgt0 vTgt (by omega) hσ₂ hDetTgt0

  have hPocketBoth : ∀ k : Fin K₀.length,
      let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen⟩
      ∃ ε_k ∈ Set.Ioc (0 : ℝ) ε₁,
        ∀ s ∈ Set.Ioc (0 : ℝ) ε_k,
          let Pk := wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
            (fanBdryV k) (fanBdryC k) k s
          let Pk' := wedgeStarPocket2D intTgt Γ₀ M_s firstTgt0 lastTgt0 vTgt
            (fanBdryV k) (fanBdryC k) k_tgt s
          IsSimplePoly2D Pk ∧
          IsSimplePoly2D Pk' ∧
          (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Pk → wRay Pk x = 0 ∨ wRay Pk x = 1) ∧
          (∃ y_star : ℝ × ℝ, y_star ∉ polyEdgeSet2D Pk' ∧ wRay Pk' y_star = σ₂) := by
    intro k k_tgt
    obtain ⟨hlen_k, hL1_k, hNodupV_k, hNodupC_k, hFan0_k, hFanL_k, hFanIff_k⟩ := hFanBdry k
    have hFanMemDom : ∀ j : Fin (fanBdryC k).length,
        ((fanBdryC k)[j.val]'j.isLt, intDom.length + k.val,
          (fanBdryV k)[j.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen_k.symm)) ∈ idxTris ∧
        ((fanBdryC k)[j.val]'j.isLt,
          (fanBdryV k)[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen_k.symm),
          intDom.length + k.val) ∈ idxTris := by
      intro j
      exact ⟨((hFanIff_k _ _ _).mpr ⟨j, Or.inl ⟨rfl, rfl, rfl⟩⟩).1,
             ((hFanIff_k _ _ _).mpr ⟨j, Or.inr ⟨rfl, rfl, rfl⟩⟩).1⟩
    have hFanMemTgt : ∀ j : Fin (fanBdryC k).length,
        ((fanBdryC k)[j.val]'j.isLt, intTgt.length + k_tgt.val,
          (fanBdryV k)[j.val]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen_k.symm)) ∈ idxTris ∧
        ((fanBdryC k)[j.val]'j.isLt,
          (fanBdryV k)[j.val + 1]'(Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen_k.symm),
          intTgt.length + k_tgt.val) ∈ idxTris := by
      intro j
      dsimp only [k_tgt]
      rw [hintLen]
      exact hFanMemDom j
    have hFan0Tgt : (fanBdryV k)[0]'(Nat.lt_of_lt_of_eq (Nat.zero_lt_succ _) hlen_k.symm) =
        intTgt.length + (k_tgt.val + 1) % Γ₀.length := by
      dsimp only [k_tgt]
      rw [hintLen, ← hLen]
      exact hFan0_k
    have hFanLTgt : (fanBdryV k)[(fanBdryC k).length]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlen_k.symm) =
        intTgt.length + (k_tgt.val + Γ₀.length - 1) % Γ₀.length := by
      dsimp only [k_tgt]
      rw [hintLen, ← hLen]
      exact hFanL_k

    obtain ⟨hDRad_d, hNPk_d, hDNon_d, hDOut_d, hDIn_d, ⟨x_star, hx_out, hx_in, hx_lnk, hx_w0⟩⟩ :=
      hZeroFan intDom K₀ 1 k (fanBdryV k) (fanBdryC k) (Or.inl rfl)
        hBoundsDom hDetDom0 (fun t₁ ht₁ t₂ ht₂ => (hInterBoth t₁ ht₁ t₂ ht₂).1)
        hlen_k hL1_k hNodupV_k hNodupC_k hFanMemDom
    obtain ⟨ε_dom_k, hε_dom_k, hDomPk⟩ :=
      hPocketS intDom K₀ 1 ownerK firstIdx lastIdx vDom k (fanBdryV k) (fanBdryC k) x_star
        hSimpK₀ hMs_ge hε₁ (Or.inl rfl) hBlkDom hFirst0Dom hStepDom hLastMDom
        (fun s hs => (hSimpSlices s hs).1)
        hlen_k hL1_k hNodupV_k hFan0_k hFanL_k
        hDRad_d hNPk_d hDNon_d hDOut_d hDIn_d hx_out hx_in hx_lnk hx_w0

    obtain ⟨hDRad_t, hNPk_t, hDNon_t, hDOut_t, hDIn_t, ⟨y_star, hy_out, hy_in, hy_lnk, hy_w0⟩⟩ :=
      hZeroFan intTgt Γ₀ σ₂ k_tgt (fanBdryV k) (fanBdryC k) hσ₂
        hBoundsTgt hDetTgt0 (fun t₁ ht₁ t₂ ht₂ => (hInterBoth t₁ ht₁ t₂ ht₂).2)
        hlen_k hL1_k hNodupV_k hNodupC_k hFanMemTgt
    obtain ⟨ε_tgt_k, hε_tgt_k, hTgtPk⟩ :=
      hPocketS intTgt Γ₀ σ₂ ownerTgt firstTgt0 lastTgt0 vTgt k_tgt (fanBdryV k) (fanBdryC k) y_star
        hSimpΓ₀ hMs_ge_tgt hε₁ hσ₂ hBlkTgt hFirst0Tgt hStepTgt hLastMTgt hSimpΓs
        hlen_k hL1_k hNodupV_k hFan0Tgt hFanLTgt
        hDRad_t hNPk_t hDNon_t hDOut_t hDIn_t hy_out hy_in hy_lnk hy_w0

    refine ⟨min ε_dom_k ε_tgt_k,
      ⟨lt_min hε_dom_k.1 hε_tgt_k.1, le_trans (min_le_left _ _) hε_dom_k.2⟩, ?_⟩
    intro s hs
    obtain ⟨hSimpPk, hx_not_Pk, hx_wPk⟩ :=
      hDomPk s ⟨hs.1, le_trans hs.2 (min_le_left _ _)⟩
    obtain ⟨hSimpPk', hy_not_Pk', hy_wPk'⟩ :=
      hTgtPk s ⟨hs.1, le_trans hs.2 (min_le_right _ _)⟩
    refine ⟨hSimpPk, hSimpPk', ?_, ⟨y_star, hy_not_Pk', hy_wPk'⟩⟩
    obtain ⟨ε_Pk, tris_Pk, hTriPk⟩ := hMeistersShort _ hSimpPk
    have hε_eq1 : ε_Pk = 1 := by
      rcases (hTriPk.2.2.2.2.1 x_star hx_not_Pk).2 with h0 | hε
      · rw [hx_wPk] at h0; norm_num at h0
      · rw [hx_wPk] at hε; exact hε.symm
    intro x hx_not
    rw [← hε_eq1]
    exact (hTriPk.2.2.2.2.1 x hx_not).2

  let ε_pk : Fin K₀.length → ℝ := fun k => Classical.choose (hPocketBoth k)
  have hε_pk_spec : ∀ k : Fin K₀.length,
      let k_tgt : Fin Γ₀.length := ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen⟩
      ε_pk k ∈ Set.Ioc (0 : ℝ) ε₁ ∧
      ∀ s ∈ Set.Ioc (0 : ℝ) (ε_pk k),
        let Pk := wedgeStarPocket2D intDom K₀ M_s firstIdx lastIdx vDom
          (fanBdryV k) (fanBdryC k) k s
        let Pk' := wedgeStarPocket2D intTgt Γ₀ M_s firstTgt0 lastTgt0 vTgt
          (fanBdryV k) (fanBdryC k) k_tgt s
        IsSimplePoly2D Pk ∧
        IsSimplePoly2D Pk' ∧
        (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Pk → wRay Pk x = 0 ∨ wRay Pk x = 1) ∧
        (∃ y_star : ℝ × ℝ, y_star ∉ polyEdgeSet2D Pk' ∧ wRay Pk' y_star = σ₂) :=
    fun k => Classical.choose_spec (hPocketBoth k)

  let ε_pockets : ℝ := ((List.finRange K₀.length).map ε_pk).foldr min ε₁
  obtain ⟨hε_pockets_pos, _, hε_pockets_le⟩ :=
    hFoldMin ((List.finRange K₀.length).map ε_pk) ε₁ hε₁ (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      exact (hε_pk_spec k).1.1)

  let ε_side : ℝ := min (min ε_box ε_pockets) (min ε_det_dom ε_det_tgt)
  refine ⟨ε_side,
    ⟨lt_min (lt_min hε_box.1 hε_pockets_pos) (lt_min hε_det_dom hε_det_tgt),
     le_trans (min_le_left _ _) (le_trans (min_le_left _ _) hε_box.2)⟩, ?_⟩
  intro s hs
  have hs_box : s ∈ Set.Ioc (0 : ℝ) ε_box :=
    ⟨hs.1, le_trans hs.2 (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  have hs_pockets : s ≤ ε_pockets :=
    le_trans hs.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hs_det_dom : s ∈ Set.Ioc (0 : ℝ) ε_det_dom :=
    ⟨hs.1, le_trans hs.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have hs_det_tgt : s ∈ Set.Ioc (0 : ℝ) ε_det_tgt :=
    ⟨hs.1, le_trans hs.2 (le_trans (min_le_right _ _) (min_le_right _ _))⟩

  obtain ⟨hSq_s, hNu_s⟩ := hBoxProp s hs_box
  refine ⟨hSq_s, hNu_s, ?_, ?_⟩
  · intro t ht
    have hD7 := hDetDomS s hs_det_dom t ht
    dsimp only at hD7
    simp only [Int.cast_one, one_mul] at hD7
    have hT7 := hDetTgtS s hs_det_tgt t ht
    dsimp only at hT7
    exact ⟨hD7.1, hD7.2.1, hD7.2.2.1, hD7.2.2.2.1, hD7.2.2.2.2.1, hD7.2.2.2.2.2.1, hD7.2.2.2.2.2.2,
           hT7.1, hT7.2.1, hT7.2.2.1, hT7.2.2.2.1, hT7.2.2.2.2.1, hT7.2.2.2.2.2.1, hT7.2.2.2.2.2.2⟩
  · intro k
    have hle_k : ε_pockets ≤ ε_pk k :=
      hε_pockets_le (ε_pk k) (List.mem_map_of_mem (List.mem_finRange k))
    have hs_k : s ∈ Set.Ioc (0 : ℝ) (ε_pk k) := ⟨hs.1, le_trans hs_pockets hle_k⟩
    obtain ⟨hS1, hS2, hw1, hy2⟩ := (hε_pk_spec k).2 s hs_k
    exact ⟨hPkLenEq k s, hS1, hS2, hw1, hy2⟩


theorem paired_witness_spoke_chord_and_edge_twins : ∀ (P₁ P₂ : List (ℝ × ℝ)) (σ₂ : ℤ) (centStart : ℕ) (intDom intTgt : List (ℝ × ℝ))
      (idxTris : List (ℕ × ℕ × ℕ)) (φ φ_inv : ℝ × ℝ → ℝ × ℝ),
      3 ≤ P₁.length →
      P₁.length = P₂.length →
      IsPairedPolyWitness P₁ P₂ σ₂ centStart intDom intTgt idxTris φ φ_inv →
      (let R := intDom.length
       let M := P₁.length
       let activeV := (idxTris.flatMap (fun t => [t.1, t.2.1, t.2.2])).dedup
       let dirEdges := idxTris.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])
       let bdryEdges := (List.range M).map (fun r => (R + r, R + (r + 1) % M))
       (∀ v ∈ activeV, v < R + M ∧
         φ (evalIdxVert2D intDom P₁ v) = evalIdxVert2D intTgt P₂ v ∧
         evalIdxVert2D intDom P₁ v ∈ jordanDisk2D P₁) ∧
       (∀ c u v₁ v₂ : ℕ, (c, u, v₁) ∈ idxTris → (c, u, v₂) ∈ idxTris → v₁ = v₂) ∧
       (∀ c u₁ u₂ v : ℕ, (c, u₁, v) ∈ idxTris → (c, u₂, v) ∈ idxTris → u₁ = u₂) ∧
       (∀ c u v : ℕ, (c, u, v) ∈ idxTris → ∃ y : ℕ, (c, y, u) ∈ idxTris) ∧
       (∀ c y u : ℕ, (c, y, u) ∈ idxTris → ∃ v : ℕ, (c, u, v) ∈ idxTris) ∧
       (∀ c u v : ℕ, (c, u, v) ∈ idxTris → (c, v, u) ∉ idxTris) ∧
       (∀ c₁ c₂ u v : ℕ, (c₁, u, v) ∈ idxTris → (c₂, u, v) ∈ idxTris → c₁ = c₂) ∧
       dirEdges.Nodup ∧
       bdryEdges.Nodup ∧
       (∀ e ∈ dirEdges, e.1 ≠ e.2) ∧
       (∀ e ∈ bdryEdges, e ∈ dirEdges ∧ Prod.swap e ∉ dirEdges) ∧
       (∀ e ∈ dirEdges, e ∉ bdryEdges → Prod.swap e ∈ dirEdges)) :=
by
  intro P₁ P₂ σ₂ centStart intDom intTgt idxTris φ φ_inv _hM_ge3 _hLenEq hWit
  intro R M activeV dirEdges bdryEdges
  rcases hWit with ⟨_hσ₂, hCentLt, _hIntTgtLen, _hIdxNe, hIdxNodup, hIdxBounds,
    _hConfDom, _hDetTgt, _hPWTgt, _hInter, _hInjDom, _hInjTgt, hCovDom, _hCovTgt,
    hBdryTwin, hIntTwin, hFanInt, hFanBdry, _hContφ, _hContφInv, _hMapsφ, _hMapsφInv,
    _hLeftφ, _hRightφ, hBaryφ, _hEdgeφ⟩

  let IsCent : ℕ → Prop := fun x => centStart ≤ x ∧ x < R
  have hTier : ∀ t ∈ idxTris,
      IsCent t.1 ∧ ¬ IsCent t.2.1 ∧ ¬ IsCent t.2.2 ∧
      t.1 < R + M ∧ t.2.1 < R + M ∧ t.2.2 < R + M ∧
      (t.2.1 < centStart ∨ (R ≤ t.2.1 ∧ t.2.1 < R + M)) ∧
      (t.2.2 < centStart ∨ (R ≤ t.2.2 ∧ t.2.2 < R + M)) ∧
      t.2.1 ≠ t.2.2 := by
    intro t ht
    obtain ⟨hc1, hc2, hu, hv, hne⟩ := hIdxBounds t ht
    have hnotu : ¬ IsCent t.2.1 := by
      dsimp only [IsCent, R, M] at hu ⊢; omega
    have hnotv : ¬ IsCent t.2.2 := by
      dsimp only [IsCent, R, M] at hv ⊢; omega
    have hcLt : t.1 < R + M := by
      dsimp only [R, M] at hc2 ⊢; omega
    have huLt : t.2.1 < R + M := by
      dsimp only [R, M] at hCentLt hu ⊢; omega
    have hvLt : t.2.2 < R + M := by
      dsimp only [R, M] at hCentLt hv ⊢; omega
    exact ⟨⟨hc1, hc2⟩, hnotu, hnotv, hcLt, huLt, hvLt, hu, hv, hne⟩

  have hC1 : ∀ v ∈ activeV, v < R + M ∧
      φ (evalIdxVert2D intDom P₁ v) = evalIdxVert2D intTgt P₂ v ∧
      evalIdxVert2D intDom P₁ v ∈ jordanDisk2D P₁ := by
    intro v hv
    rcases List.mem_flatMap.mp (List.mem_dedup.mp hv) with ⟨t, ht, hv_in⟩
    obtain ⟨_, _, _, hcLt, huLt, hvLt, _, _, _⟩ := hTier t ht
    let d := evalIdxTri2D intDom P₁ t
    have hd_mem : d ∈ idxTris.map (evalIdxTri2D intDom P₁) := List.mem_map_of_mem ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_in
    rcases hv_in with rfl | rfl | rfl
    · refine ⟨hcLt, ?_, ?_⟩
      · have hb := hBaryφ t ht 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
        dsimp only [evalIdxTri2D] at hb
        simpa only [one_smul, zero_smul, add_zero] using hb
      · rw [← hCovDom]
        refine Set.mem_iUnion₂.mpr ⟨d, hd_mem, ?_⟩
        exact subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) (Or.inl rfl)
    · refine ⟨huLt, ?_, ?_⟩
      · have hb := hBaryφ t ht 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
        dsimp only [evalIdxTri2D] at hb
        simpa only [zero_smul, one_smul, zero_add, add_zero] using hb
      · rw [← hCovDom]
        refine Set.mem_iUnion₂.mpr ⟨d, hd_mem, ?_⟩
        exact subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) (Or.inr (Or.inl rfl))
    · refine ⟨hvLt, ?_, ?_⟩
      · have hb := hBaryφ t ht 0 0 1 le_rfl le_rfl zero_le_one (by norm_num)
        dsimp only [evalIdxTri2D] at hb
        simpa only [zero_smul, one_smul, zero_add] using hb
      · rw [← hCovDom]
        refine Set.mem_iUnion₂.mpr ⟨d, hd_mem, ?_⟩
        exact subset_convexHull ℝ ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) (Or.inr (Or.inr rfl))

  have hFanLocal : ∀ p : ℕ, (p < centStart ∨ (R ≤ p ∧ p < R + M)) →
      ∃ (fanV fanC : List ℕ) (xIdx yIdx : Fin fanC.length → Fin fanV.length),
        fanV.Nodup ∧ fanC.Nodup ∧
        (∀ j : Fin fanC.length, xIdx j ≠ yIdx j) ∧
        ∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = p ∨ b = p)) ↔
          ∃ j : Fin fanC.length,
            (c = fanC[j.val]'j.isLt ∧ a = p ∧ b = fanV[(xIdx j).val]'(xIdx j).isLt) ∨
            (c = fanC[j.val]'j.isLt ∧ a = fanV[(yIdx j).val]'(yIdx j).isLt ∧ b = p) := by
    intro p hp
    rcases hp with hp_int | hp_bdry
    · obtain ⟨fanV, fanC, hlen, h3, hVNodup, hCNodup, hIff⟩ := hFanInt p hp_int
      let xIdx : Fin fanC.length → Fin fanV.length :=
        fun j => ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen.symm⟩
      let yIdx : Fin fanC.length → Fin fanV.length :=
        fun j => ⟨(j.val + 1) % fanC.length,
          Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hlen.symm⟩
      refine ⟨fanV, fanC, xIdx, yIdx, hVNodup, hCNodup, ?_, hIff⟩
      intro j hEq
      have hval : j.val = (j.val + 1) % fanC.length := congrArg Fin.val hEq
      have hjLt : j.val < fanC.length := j.isLt
      by_cases hlt : j.val + 1 < fanC.length
      · rw [Nat.mod_eq_of_lt hlt] at hval
        omega
      · have heqL : j.val + 1 = fanC.length := by omega
        rw [heqL, Nat.mod_self] at hval
        omega
    · have hkLt : p - R < P₁.length := by dsimp only [R, M] at hp_bdry; omega
      let k : Fin P₁.length := ⟨p - R, hkLt⟩
      have hk_eq : intDom.length + k.val = p := by dsimp only [k, R, M] at hp_bdry ⊢; omega
      obtain ⟨fanV, fanC, hlen, _h1, hVNodup, hCNodup, _h0, _hL, hIff⟩ := hFanBdry k
      let xIdx : Fin fanC.length → Fin fanV.length :=
        fun j => ⟨j.val, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt j.isLt) hlen.symm⟩
      let yIdx : Fin fanC.length → Fin fanV.length :=
        fun j => ⟨j.val + 1, Nat.lt_of_lt_of_eq (Nat.succ_lt_succ j.isLt) hlen.symm⟩
      refine ⟨fanV, fanC, xIdx, yIdx, hVNodup, hCNodup, ?_, ?_⟩
      · intro j hEq
        have hval : j.val = j.val + 1 := congrArg Fin.val hEq
        omega
      · intro c a b
        simpa only [hk_eq] using hIff c a b

  have hOutSlot : ∀ {p : ℕ} {fanV fanC : List ℕ} {xIdx yIdx : Fin fanC.length → Fin fanV.length},
      (∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = p ∨ b = p)) ↔
        ∃ j : Fin fanC.length,
          (c = fanC[j.val]'j.isLt ∧ a = p ∧ b = fanV[(xIdx j).val]'(xIdx j).isLt) ∨
          (c = fanC[j.val]'j.isLt ∧ a = fanV[(yIdx j).val]'(yIdx j).isLt ∧ b = p)) →
      ∀ {c v : ℕ}, (c, p, v) ∈ idxTris →
        ∃ j : Fin fanC.length,
          c = fanC[j.val]'j.isLt ∧
          v = fanV[(xIdx j).val]'(xIdx j).isLt ∧
          (c, fanV[(yIdx j).val]'(yIdx j).isLt, p) ∈ idxTris := by
    intro p fanV fanC xIdx yIdx hIff c v hmem
    have hpv_ne : p ≠ v := (hTier (c, p, v) hmem).2.2.2.2.2.2.2.2
    obtain ⟨j, hj⟩ := (hIff c p v).mp ⟨hmem, Or.inl rfl⟩
    rcases hj with ⟨hc, _, hv⟩ | ⟨_, _, hvp⟩
    · refine ⟨j, hc, hv, ?_⟩
      exact ((hIff c (fanV[(yIdx j).val]'(yIdx j).isLt) p).mpr ⟨j, Or.inr ⟨hc, rfl, rfl⟩⟩).1
    · exact False.elim (hpv_ne hvp.symm)

  have hInSlot : ∀ {p : ℕ} {fanV fanC : List ℕ} {xIdx yIdx : Fin fanC.length → Fin fanV.length},
      (∀ c a b : ℕ, ((c, a, b) ∈ idxTris ∧ (a = p ∨ b = p)) ↔
        ∃ j : Fin fanC.length,
          (c = fanC[j.val]'j.isLt ∧ a = p ∧ b = fanV[(xIdx j).val]'(xIdx j).isLt) ∨
          (c = fanC[j.val]'j.isLt ∧ a = fanV[(yIdx j).val]'(yIdx j).isLt ∧ b = p)) →
      ∀ {c y : ℕ}, (c, y, p) ∈ idxTris →
        ∃ j : Fin fanC.length,
          c = fanC[j.val]'j.isLt ∧
          y = fanV[(yIdx j).val]'(yIdx j).isLt ∧
          (c, p, fanV[(xIdx j).val]'(xIdx j).isLt) ∈ idxTris := by
    intro p fanV fanC xIdx yIdx hIff c y hmem
    have hyp_ne : y ≠ p := (hTier (c, y, p) hmem).2.2.2.2.2.2.2.2
    obtain ⟨j, hj⟩ := (hIff c y p).mp ⟨hmem, Or.inr rfl⟩
    rcases hj with ⟨_, hyp, _⟩ | ⟨hc, hy, _⟩
    · exact False.elim (hyp_ne hyp)
    · refine ⟨j, hc, hy, ?_⟩
      exact ((hIff c p (fanV[(xIdx j).val]'(xIdx j).isLt)).mpr ⟨j, Or.inl ⟨hc, rfl, rfl⟩⟩).1

  have hC2 : ∀ c u v₁ v₂ : ℕ, (c, u, v₁) ∈ idxTris → (c, u, v₂) ∈ idxTris → v₁ = v₂ := by
    intro c u v₁ v₂ h₁ h₂
    have hu := (hTier (c, u, v₁) h₁).2.2.2.2.2.2.1
    obtain ⟨fanV, fanC, xIdx, yIdx, _, hCNodup, _, hIff⟩ := hFanLocal u hu
    obtain ⟨j₁, hc₁, hv₁, _⟩ := hOutSlot hIff h₁
    obtain ⟨j₂, hc₂, hv₂, _⟩ := hOutSlot hIff h₂
    have hj_eq : j₁ = j₂ := Fin.ext (hCNodup.getElem_inj_iff.mp (hc₁.symm.trans hc₂))
    rw [hv₁, hv₂, hj_eq]

  have hC3 : ∀ c u₁ u₂ v : ℕ, (c, u₁, v) ∈ idxTris → (c, u₂, v) ∈ idxTris → u₁ = u₂ := by
    intro c u₁ u₂ v h₁ h₂
    have hv := (hTier (c, u₁, v) h₁).2.2.2.2.2.2.2.1
    obtain ⟨fanV, fanC, xIdx, yIdx, _, hCNodup, _, hIff⟩ := hFanLocal v hv
    obtain ⟨j₁, hc₁, hu₁, _⟩ := hInSlot hIff h₁
    obtain ⟨j₂, hc₂, hu₂, _⟩ := hInSlot hIff h₂
    have hj_eq : j₁ = j₂ := Fin.ext (hCNodup.getElem_inj_iff.mp (hc₁.symm.trans hc₂))
    rw [hu₁, hu₂, hj_eq]

  have hC4 : ∀ c u v : ℕ, (c, u, v) ∈ idxTris → ∃ y : ℕ, (c, y, u) ∈ idxTris := by
    intro c u v h
    have hu := (hTier (c, u, v) h).2.2.2.2.2.2.1
    obtain ⟨fanV, fanC, xIdx, yIdx, _, _, _, hIff⟩ := hFanLocal u hu
    obtain ⟨j, _, _, hy_mem⟩ := hOutSlot hIff h
    exact ⟨fanV[(yIdx j).val]'(yIdx j).isLt, hy_mem⟩

  have hC5 : ∀ c y u : ℕ, (c, y, u) ∈ idxTris → ∃ v : ℕ, (c, u, v) ∈ idxTris := by
    intro c y u h
    have hu := (hTier (c, y, u) h).2.2.2.2.2.2.2.1
    obtain ⟨fanV, fanC, xIdx, yIdx, _, _, _, hIff⟩ := hFanLocal u hu
    obtain ⟨j, _, _, hv_mem⟩ := hInSlot hIff h
    exact ⟨fanV[(xIdx j).val]'(xIdx j).isLt, hv_mem⟩

  have hC6 : ∀ c u v : ℕ, (c, u, v) ∈ idxTris → (c, v, u) ∉ idxTris := by
    intro c u v h₁ h₂
    have hu := (hTier (c, u, v) h₁).2.2.2.2.2.2.1
    obtain ⟨fanV, fanC, xIdx, yIdx, hVNodup, hCNodup, hxyNe, hIff⟩ := hFanLocal u hu
    obtain ⟨j₁, hc₁, hv₁, _⟩ := hOutSlot hIff h₁
    obtain ⟨j₂, hc₂, hv₂, _⟩ := hInSlot hIff h₂
    have hj_eq : j₁ = j₂ := Fin.ext (hCNodup.getElem_inj_iff.mp (hc₁.symm.trans hc₂))
    subst hj_eq
    have hxy_eq : xIdx j₁ = yIdx j₁ :=
      Fin.ext (hVNodup.getElem_inj_iff.mp (hv₁.symm.trans hv₂))
    exact hxyNe j₁ hxy_eq

  have hC7 : ∀ c₁ c₂ u v : ℕ, (c₁, u, v) ∈ idxTris → (c₂, u, v) ∈ idxTris → c₁ = c₂ := by
    intro c₁ c₂ u v h₁ h₂
    by_cases hFwd : ∃ k : Fin P₁.length, u = intDom.length + k.val ∧
        v = intDom.length + (k.val + 1) % P₁.length
    · rcases hFwd with ⟨k, rfl, rfl⟩
      obtain ⟨c, _, hc_uniq⟩ := (hBdryTwin k).1
      exact (hc_uniq c₁ h₁).trans (hc_uniq c₂ h₂).symm
    · obtain ⟨c', hc'_in, _⟩ := hIntTwin c₁ u v h₁ hFwd
      have hNotFwdRev : ¬ ∃ k : Fin P₁.length, v = intDom.length + k.val ∧
          u = intDom.length + (k.val + 1) % P₁.length := by
        rintro ⟨k, rfl, rfl⟩
        exact (hBdryTwin k).2 c₁ h₁
      obtain ⟨c'', _, hc''_uniq⟩ := hIntTwin c' v u hc'_in hNotFwdRev
      exact (hc''_uniq c₁ h₁).trans (hc''_uniq c₂ h₂).symm

  let triEdges : ℕ × ℕ × ℕ → List (ℕ × ℕ) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

  have hC10 : ∀ e ∈ dirEdges, e.1 ≠ e.2 := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨⟨c, u, v⟩, ht, he_in⟩
    obtain ⟨hc, hnotu, hnotv, _, _, _, _, _, hne⟩ := hTier (c, u, v) ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
    rcases he_in with rfl | rfl | rfl
    · intro hEq; dsimp at hEq; exact hnotu (hEq ▸ hc)
    · exact hne
    · intro hEq; dsimp at hEq; exact hnotv (hEq.symm ▸ hc)

  have hTriEdgesNodup : ∀ t ∈ idxTris, (triEdges t).Nodup := by
    rintro ⟨c, u, v⟩ ht
    obtain ⟨hc, hnotu, hnotv, _⟩ := hTier (c, u, v) ht
    dsimp only at hc hnotu hnotv
    dsimp only [triEdges]
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.nodup_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (hEq | hEq)
      · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
        exact hnotu hc
      · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
        exact hnotv hc
    · simp only [List.mem_singleton]
      intro hEq
      obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
      exact hnotv hc

  have hTriRecov : ∀ t₁ ∈ idxTris, ∀ t₂ ∈ idxTris, ∀ e : ℕ × ℕ,
      e ∈ triEdges t₁ → e ∈ triEdges t₂ → t₁ = t₂ := by
    rintro ⟨c₁, u₁, v₁⟩ ht₁ ⟨c₂, u₂, v₂⟩ ht₂ e he₁ he₂
    obtain ⟨hc₁, hnotu₁, hnotv₁, _⟩ := hTier (c₁, u₁, v₁) ht₁
    obtain ⟨hc₂, hnotu₂, hnotv₂, _⟩ := hTier (c₂, u₂, v₂) ht₂
    dsimp only at hc₁ hnotu₁ hnotv₁ hc₂ hnotu₂ hnotv₂
    simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with hEq | hEq | hEq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rw [hC2 c₁ u₁ v₁ v₂ ht₁ ht₂]
    · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
      exact False.elim (hnotu₂ hc₁)
    · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
      exact False.elim (hnotv₂ hc₁)
    · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
      exact False.elim (hnotu₁ hc₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rw [hC7 c₁ c₂ u₁ v₁ ht₁ ht₂]
    · obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
      exact False.elim (hnotv₁ hc₂)
    · obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
      exact False.elim (hnotv₁ hc₂)
    · obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
      exact False.elim (hnotv₂ hc₁)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rw [hC3 c₁ u₁ u₂ v₁ ht₁ ht₂]

  have hC8 : dirEdges.Nodup := by
    change (idxTris.flatMap triEdges).Nodup
    rw [List.nodup_flatMap]
    refine ⟨hTriEdgesNodup, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [Function.onFun, List.disjoint_left]
    intro e he_i he_j
    have hEq := hTriRecov (idxTris[i]'hi) (List.getElem_mem hi)
      (idxTris[j]'hj) (List.getElem_mem hj) e he_i he_j
    exact Nat.ne_of_lt hij (hIdxNodup.getElem_inj_iff.mp hEq)

  have hC9 : bdryEdges.Nodup := by
    refine List.Nodup.map (fun r₁ r₂ hEq => ?_) List.nodup_range
    have h1 : R + r₁ = R + r₂ := congrArg Prod.fst hEq
    omega

  have hC11 : ∀ e ∈ bdryEdges, e ∈ dirEdges ∧ Prod.swap e ∉ dirEdges := by
    intro e he
    rcases List.mem_map.mp he with ⟨r, hr_mem, rfl⟩
    have hr : r < P₁.length := List.mem_range.mp hr_mem
    let k : Fin P₁.length := ⟨r, hr⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hc, _⟩ := (hBdryTwin k).1
      exact List.mem_flatMap.mpr ⟨(c, R + r, R + (r + 1) % M), hc, by simp⟩
    · intro hSwap
      rcases List.mem_flatMap.mp hSwap with ⟨⟨c, u, v⟩, ht, he_in⟩
      have hcLtR : c < intDom.length := (hIdxBounds (c, u, v) ht).2.1
      simp only [Prod.swap, List.mem_cons, List.not_mem_nil, or_false] at he_in
      rcases he_in with hEq | hEq | hEq
      · have h1 : R + (r + 1) % M = c := congrArg Prod.fst hEq
        dsimp only [R] at h1
        omega
      · obtain ⟨hu_eq, hv_eq⟩ := Prod.mk.inj hEq
        dsimp only [R, M] at hu_eq hv_eq
        rw [← hu_eq, ← hv_eq] at ht
        exact (hBdryTwin k).2 c ht
      · have h2 : R + r = c := congrArg Prod.snd hEq
        dsimp only [R] at h2
        omega

  have hC12 : ∀ e ∈ dirEdges, e ∉ bdryEdges → Prod.swap e ∈ dirEdges := by
    intro e he he_nb
    rcases List.mem_flatMap.mp he with ⟨⟨c, u, v⟩, ht, he_in⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
    rcases he_in with rfl | rfl | rfl
    · obtain ⟨y, hy⟩ := hC4 c u v ht
      exact List.mem_flatMap.mpr ⟨(c, y, u), hy, by simp [Prod.swap]⟩
    · have hNotFwd : ¬ ∃ k : Fin P₁.length, u = intDom.length + k.val ∧
          v = intDom.length + (k.val + 1) % P₁.length := by
        rintro ⟨k, rfl, rfl⟩
        exact he_nb (List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩)
      obtain ⟨c', hc', _⟩ := hIntTwin c u v ht hNotFwd
      exact List.mem_flatMap.mpr ⟨(c', v, u), hc', by simp [Prod.swap]⟩
    · obtain ⟨w, hw⟩ := hC5 c u v ht
      exact List.mem_flatMap.mpr ⟨(c, v, w), hw, by simp [Prod.swap]⟩

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12⟩

