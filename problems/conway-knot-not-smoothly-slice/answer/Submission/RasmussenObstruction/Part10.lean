import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part09

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem aligned_grid_subtri_classify : ∀ (polys₀ : List (List R3)) (i : Fin polys₀.length) (M : List R3)
      (A B C : R3) (K : ℕ) (δ₀ : ℝ) (G : ℕ → ℕ → R3)
      (pre suf : List (ℕ × ℕ)) (p_L p_M p_R : ℕ × ℕ)
      (s : ℕ → ℕ) (Y₁ Y₂ : List (List R3)) (iY : Fin Y₁.length),
      IsRegularPolygonalLink polys₀ →
      1 ≤ M.length →
      polys₀[i.val]'i.isLt = M ++ [A, C] →
      det2XY A B C ≠ 0 →
      LocalRadiusSpec polys₀ i M.length (projXY B) δ₀ →
      ValidTriGrid3D polys₀ i M A B C K δ₀ G →
      ValidShellPath polys₀ i M.length K (projXY B) G (pre ++ [p_L, p_R] ++ suf) →
      p_M.1 + p_M.2 ≤ K →
      p_M.1 + 2 * p_M.2 = p_L.1 + 2 * p_L.2 + 1 →
      p_R.1 + 2 * p_R.2 = p_L.1 + 2 * p_L.2 + 2 →
      ValidSubTri3D polys₀ i M.length (projXY B) δ₀
        (G p_L.1 p_L.2) (G p_M.1 p_M.2) (G p_R.1 p_R.2) →
      let X₁ := gridLinkAt polys₀ i M G (pre ++ [p_L, p_R] ++ suf)
      let PrefAll := M ++ pre.map (fun p => G p.1 p.2)
      let Pref := PrefAll.dropLast
      let W_prev := PrefAll.getD (PrefAll.length - 1) 0
      let Suf := suf.map (fun p => G p.1 p.2)
      Y₁ = rotLink X₁ (fun c => s c.val) →
      s i.val = Pref.length →
      (∀ c < X₁.length, s c < (X₁.getD c []).length) →
      iY.val = i.val →
      CommonTriRegular Y₁ Y₂ iY [W_prev]
        (G p_L.1 p_L.2) (G p_M.1 p_M.2) (G p_R.1 p_R.2) (Suf ++ Pref) →
      AtomicRegularStep Y₁ Y₂ ∨ LocalSubTriExpand Y₁ Y₂ :=
by
  
  
  
  have mem_triHull2D_bary : ∀ (v₀ v₁ v₂ z : ℝ × ℝ),
      z ∈ triHull2D (v₀, v₁, v₂) →
      ∃ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        z = α₀ • v₀ + α₁ • v₁ + α₂ • v₂ := by
    intro v₀ v₁ v₂ z hz
    have h_sub : triHull2D (v₀, v₁, v₂) ⊆
        {p : ℝ × ℝ | ∃ α₀ α₁ α₂ : ℝ,
          0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          p = α₀ • v₀ + α₁ • v₁ + α₂ • v₂} := by
      apply convexHull_min
      · intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
          y ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ t₁ t₂ ht₁ ht₂ hsum_t
        refine ⟨t₁ * a₀ + t₂ * b₀, t₁ * a₁ + t₂ * b₁, t₁ * a₂ + t₂ * b₂,
          add_nonneg (mul_nonneg ht₁ ha₀) (mul_nonneg ht₂ hb₀),
          add_nonneg (mul_nonneg ht₁ ha₁) (mul_nonneg ht₂ hb₁),
          add_nonneg (mul_nonneg ht₁ ha₂) (mul_nonneg ht₂ hb₂), ?_, ?_⟩
        · calc (t₁ * a₀ + t₂ * b₀) + (t₁ * a₁ + t₂ * b₁) + (t₁ * a₂ + t₂ * b₂)
              = t₁ * (a₀ + a₁ + a₂) + t₂ * (b₀ + b₁ + b₂) := by ring
            _ = t₁ * 1 + t₂ * 1 := by rw [hsum_a, hsum_b]
            _ = 1 := by linarith
        · ext <;>
          · dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
    exact h_sub hz

  have triHull2D_rot : ∀ (u v w : ℝ × ℝ),
      triHull2D (w, u, v) = triHull2D (u, v, w) := by
    intro u v w
    unfold triHull2D
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl) <;> simp
    · rintro (rfl | rfl | rfl) <;> simp

  
  
  
  have h2d_phi : ∀ (K : ℕ) (a b c q_L q_M q_R : ℝ × ℝ),
      let Φ := gridPhi2D K a b c
      let T := triHull2D (q_L, q_M, q_R)
      Φ q_L < Φ q_M → Φ q_M < Φ q_R →
      (∀ p : ℝ × ℝ, (Φ p < Φ q_L ∨ Φ q_R < Φ p) → p ∉ T) ∧
      (∀ u : ℝ × ℝ, Φ u < Φ q_L → segment ℝ u q_L ∩ T = {q_L}) ∧
      (∀ w : ℝ × ℝ, Φ q_R < Φ w → segment ℝ q_R w ∩ T = {q_R}) ∧
      (∀ u w : ℝ × ℝ,
        ((Φ u < Φ q_L ∧ Φ w < Φ q_L) ∨ (Φ q_R < Φ u ∧ Φ q_R < Φ w)) →
        Disjoint (segment ℝ u w) T) := by
    intro K a b c q_L q_M q_R Φ T hLM hMR
    have phi_aff : ∀ (p q : ℝ × ℝ) (t : ℝ),
        Φ ((1 - t) • p + t • q) = (1 - t) * Φ p + t * Φ q := by
      intro p q t
      dsimp only [Φ, gridPhi2D, baryCoordB, baryCoordC, det2D,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have phi_bary3 : ∀ (α₀ α₁ α₂ : ℝ), α₀ + α₁ + α₂ = 1 →
        Φ (α₀ • q_L + α₁ • q_M + α₂ • q_R) = α₀ * Φ q_L + α₁ * Φ q_M + α₂ * Φ q_R := by
      intro α₀ α₁ α₂ hsum
      have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
      subst hα₀
      dsimp only [Φ, gridPhi2D, baryCoordB, baryCoordC, det2D,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have mem_T_bounds : ∀ z ∈ T,
        Φ q_L ≤ Φ z ∧ Φ z ≤ Φ q_R ∧ (Φ z = Φ q_L → z = q_L) ∧ (Φ z = Φ q_R → z = q_R) := by
      intro z hz
      obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩ := mem_triHull2D_bary q_L q_M q_R z hz
      have hΦz := phi_bary3 α₀ α₁ α₂ hsum
      have h_d1 : 0 ≤ α₁ * (Φ q_M - Φ q_L) := mul_nonneg hα₁ (by linarith)
      have h_d2 : 0 ≤ α₂ * (Φ q_R - Φ q_L) := mul_nonneg hα₂ (by linarith)
      have h_u0 : 0 ≤ α₀ * (Φ q_R - Φ q_L) := mul_nonneg hα₀ (by linarith)
      have h_u1 : 0 ≤ α₁ * (Φ q_R - Φ q_M) := mul_nonneg hα₁ (by linarith)
      have h_id_lo : Φ (α₀ • q_L + α₁ • q_M + α₂ • q_R) - Φ q_L =
          α₁ * (Φ q_M - Φ q_L) + α₂ * (Φ q_R - Φ q_L) := by
        rw [hΦz]; linear_combination Φ q_L * hsum
      have h_id_hi : Φ q_R - Φ (α₀ • q_L + α₁ • q_M + α₂ • q_R) =
          α₀ * (Φ q_R - Φ q_L) + α₁ * (Φ q_R - Φ q_M) := by
        rw [hΦz]; linear_combination -Φ q_R * hsum
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · intro heq
        have hα₁_0 : α₁ = 0 := by
          by_contra hne
          have hpos : 0 < α₁ * (Φ q_M - Φ q_L) :=
            mul_pos (lt_of_le_of_ne hα₁ (Ne.symm hne)) (by linarith)
          linarith
        have hα₂_0 : α₂ = 0 := by
          by_contra hne
          have hpos : 0 < α₂ * (Φ q_R - Φ q_L) :=
            mul_pos (lt_of_le_of_ne hα₂ (Ne.symm hne)) (by linarith)
          linarith
        have hα₀_1 : α₀ = 1 := by linarith
        rw [hα₀_1, hα₁_0, hα₂_0]
        simp
      · intro heq
        have hα₀_0 : α₀ = 0 := by
          by_contra hne
          have hpos : 0 < α₀ * (Φ q_R - Φ q_L) :=
            mul_pos (lt_of_le_of_ne hα₀ (Ne.symm hne)) (by linarith)
          linarith
        have hα₁_0 : α₁ = 0 := by
          by_contra hne
          have hpos : 0 < α₁ * (Φ q_R - Φ q_M) :=
            mul_pos (lt_of_le_of_ne hα₁ (Ne.symm hne)) (by linarith)
          linarith
        have hα₂_1 : α₂ = 1 := by linarith
        rw [hα₀_0, hα₁_0, hα₂_1]
        simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp hz
      have hb := mem_T_bounds p hz
      rcases hp with h | h <;> linarith [hb.1, hb.2.1]
    · intro u hu
      apply Set.Subset.antisymm
      · rintro z ⟨hz_seg, hz_T⟩
        have hb := mem_T_bounds z hz_T
        rw [segment_eq_image] at hz_seg
        rcases hz_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only at *
        have hΦ := phi_aff u q_L θ
        have hθ_one : θ = 1 := by
          by_contra hne
          have hpos : 0 < (1 - θ) * (Φ q_L - Φ u) :=
            mul_pos (by linarith [lt_of_le_of_ne hθ1 hne]) (by linarith)
          linarith [hb.1]
        subst hθ_one
        simp
      · intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact ⟨right_mem_segment ℝ u q_L,
          subset_convexHull ℝ ({q_L, q_M, q_R} : Set (ℝ × ℝ)) (by simp)⟩
    · intro w hw
      apply Set.Subset.antisymm
      · rintro z ⟨hz_seg, hz_T⟩
        have hb := mem_T_bounds z hz_T
        rw [segment_eq_image] at hz_seg
        rcases hz_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only at *
        have hΦ := phi_aff q_R w θ
        have hθ_zero : θ = 0 := by
          by_contra hne
          have hpos : 0 < θ * (Φ w - Φ q_R) :=
            mul_pos (lt_of_le_of_ne hθ0 (Ne.symm hne)) (by linarith)
          linarith [hb.2.1]
        subst hθ_zero
        simp
      · intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact ⟨left_mem_segment ℝ q_R w,
          subset_convexHull ℝ ({q_L, q_M, q_R} : Set (ℝ × ℝ)) (by simp)⟩
    · intro u w huw
      rw [Set.disjoint_left]
      intro z hz_seg hz_T
      have hb := mem_T_bounds z hz_T
      rw [segment_eq_image] at hz_seg
      rcases hz_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      dsimp only at *
      have hΦ := phi_aff u w θ
      have h1θ : 0 ≤ 1 - θ := by linarith
      rcases huw with ⟨hu, hw⟩ | ⟨hu, hw⟩
      · rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
        · linarith [hb.1]
        · have h_a : 0 ≤ (1 - θ) * (Φ q_L - Φ u) := mul_nonneg h1θ (by linarith)
          have h_b : 0 < θ * (Φ q_L - Φ w) := mul_pos hθ_pos (by linarith)
          linarith [hb.1]
      · rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
        · linarith [hb.2.1]
        · have h_a : 0 ≤ (1 - θ) * (Φ u - Φ q_R) := mul_nonneg h1θ (by linarith)
          have h_b : 0 < θ * (Φ w - Φ q_R) := mul_pos hθ_pos (by linarith)
          linarith [hb.2.1]

  
  
  
  have h2d_exit : ∀ (u₀ u₁ u₂ w : ℝ × ℝ),
      det2D (u₁ - u₀) (u₂ - u₀) ≠ 0 →
      w ∉ triHull2D (u₀, u₁, u₂) →
      det2D (u₀ - w) (u₁ - w) ≠ 0 →
      det2D (u₀ - w) (u₂ - w) ≠ 0 →
      segment ℝ w u₀ ∩ triHull2D (u₀, u₁, u₂) = {u₀} ∨
        (segment ℝ w u₀ ∩ openSegment ℝ u₁ u₂).Nonempty := by
    intro u₀ u₁ u₂ w hd hw_out hdet1 hdet2
    by_cases h_eq : segment ℝ w u₀ ∩ triHull2D (u₀, u₁, u₂) = {u₀}
    · exact Or.inl h_eq
    · right
      have hu₀_in : u₀ ∈ segment ℝ w u₀ ∩ triHull2D (u₀, u₁, u₂) :=
        ⟨right_mem_segment ℝ w u₀, subset_convexHull ℝ ({u₀, u₁, u₂} : Set (ℝ × ℝ)) (by simp)⟩
      have h_ex : ∃ y ∈ segment ℝ w u₀ ∩ triHull2D (u₀, u₁, u₂), y ≠ u₀ := by
        by_contra h_all
        apply h_eq
        apply Set.Subset.antisymm
        · intro y hy
          rw [Set.mem_singleton_iff]
          by_contra hne
          exact h_all ⟨y, hy, hne⟩
        · intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          exact hu₀_in
      rcases h_ex with ⟨y, ⟨hy_seg, hy_T⟩, hy_ne⟩
      rw [segment_eq_image] at hy_seg
      rcases hy_seg with ⟨s₀, ⟨hs₀_0, hs₀_1⟩, hy_s₀⟩
      dsimp only at hy_s₀
      have hs₀_ne1 : s₀ ≠ 1 := by
        intro hs1
        apply hy_ne
        rw [← hy_s₀, hs1]
        simp
      set t₀ : ℝ := 1 - s₀
      have ht₀_pos : 0 < t₀ := by
        dsimp only [t₀]
        linarith [lt_of_le_of_ne hs₀_1 hs₀_ne1]
      have hy_t₀ : y = (1 - t₀) • u₀ + t₀ • w := by
        rw [← hy_s₀]
        dsimp only [t₀]
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      
      set β : ℝ := baryCoordB u₀ u₁ u₂ w
      set γ : ℝ := baryCoordC u₀ u₁ u₂ w
      have hw_decomp : w = u₀ + β • (u₁ - u₀) + γ • (u₂ - u₀) := by
        have lin_div : ∀ (x y₁ a₁ y₂ a₂ target : ℝ),
            x * det2D (u₁ - u₀) (u₂ - u₀) + y₁ * a₁ + y₂ * a₂ = target * det2D (u₁ - u₀) (u₂ - u₀) →
            target = x + (y₁ / det2D (u₁ - u₀) (u₂ - u₀)) * a₁ +
              (y₂ / det2D (u₁ - u₀) (u₂ - u₀)) * a₂ := by
          intro x y₁ a₁ y₂ a₂ target h
          apply mul_right_cancel₀ hd
          calc target * det2D (u₁ - u₀) (u₂ - u₀)
              = x * det2D (u₁ - u₀) (u₂ - u₀) + y₁ * a₁ + y₂ * a₂ := h.symm
            _ = x * det2D (u₁ - u₀) (u₂ - u₀) +
                (y₁ / det2D (u₁ - u₀) (u₂ - u₀) * det2D (u₁ - u₀) (u₂ - u₀)) * a₁ +
                (y₂ / det2D (u₁ - u₀) (u₂ - u₀) * det2D (u₁ - u₀) (u₂ - u₀)) * a₂ := by
                rw [div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
            _ = (x + (y₁ / det2D (u₁ - u₀) (u₂ - u₀)) * a₁ +
                (y₂ / det2D (u₁ - u₀) (u₂ - u₀)) * a₂) * det2D (u₁ - u₀) (u₂ - u₀) := by ring
        ext <;>
        · dsimp only [β, γ, baryCoordB, baryCoordC, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          apply lin_div
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
          ring
      
      obtain ⟨α₀, α₁, α₂, _, hα₁_nonneg, hα₂_nonneg, hα_sum, hy_α⟩ :=
        mem_triHull2D_bary u₀ u₁ u₂ y hy_T
      have hα₀_eq : α₀ = 1 - α₁ - α₂ := by linarith
      have hy_eq2 : (1 - t₀) • u₀ + t₀ • (u₀ + β • (u₁ - u₀) + γ • (u₂ - u₀)) =
          (1 - α₁ - α₂) • u₀ + α₁ • u₁ + α₂ • u₂ := by
        rw [← hw_decomp, ← hy_t₀, hy_α, hα₀_eq]
      have hy_fst := congrArg Prod.fst hy_eq2
      have hy_snd := congrArg Prod.snd hy_eq2
      dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hy_fst hy_snd
      have hβ_prod : (t₀ * β - α₁) * det2D (u₁ - u₀) (u₂ - u₀) = 0 := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
        linear_combination (u₂.2 - u₀.2) * hy_fst - (u₂.1 - u₀.1) * hy_snd
      have hγ_prod : (t₀ * γ - α₂) * det2D (u₁ - u₀) (u₂ - u₀) = 0 := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
        linear_combination -(u₁.2 - u₀.2) * hy_fst + (u₁.1 - u₀.1) * hy_snd
      have ht₀β : t₀ * β = α₁ := sub_eq_zero.mp ((mul_eq_zero.mp hβ_prod).resolve_right hd)
      have ht₀γ : t₀ * γ = α₂ := sub_eq_zero.mp ((mul_eq_zero.mp hγ_prod).resolve_right hd)
      have hβ_nonneg : 0 ≤ β := by
        by_contra hneg
        have : t₀ * β < 0 := mul_neg_of_pos_of_neg ht₀_pos (lt_of_not_ge hneg)
        linarith
      have hγ_nonneg : 0 ≤ γ := by
        by_contra hneg
        have : t₀ * γ < 0 := mul_neg_of_pos_of_neg ht₀_pos (lt_of_not_ge hneg)
        linarith
      have hβ_pos : 0 < β := by
        rcases eq_or_lt_of_le hβ_nonneg with hβ0 | hβ_gt
        · exfalso
          apply hdet2
          rw [hw_decomp, ← hβ0]
          dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        · exact hβ_gt
      have hγ_pos : 0 < γ := by
        rcases eq_or_lt_of_le hγ_nonneg with hγ0 | hγ_gt
        · exfalso
          apply hdet1
          rw [hw_decomp, ← hγ0]
          dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        · exact hγ_gt
      set S : ℝ := β + γ
      have hS_pos : 0 < S := by dsimp [S]; linarith
      have hS_gt1 : 1 < S := by
        by_contra hS_le1
        have hS_le : S ≤ 1 := le_of_not_gt hS_le1
        apply hw_out
        have hconv : Convex ℝ (triHull2D (u₀, u₁, u₂)) := convex_convexHull ℝ _
        have hu₀_mem : u₀ ∈ triHull2D (u₀, u₁, u₂) :=
          subset_convexHull ℝ ({u₀, u₁, u₂} : Set (ℝ × ℝ)) (by simp)
        have hu₁_mem : u₁ ∈ triHull2D (u₀, u₁, u₂) :=
          subset_convexHull ℝ ({u₀, u₁, u₂} : Set (ℝ × ℝ)) (by simp)
        have hu₂_mem : u₂ ∈ triHull2D (u₀, u₁, u₂) :=
          subset_convexHull ℝ ({u₀, u₁, u₂} : Set (ℝ × ℝ)) (by simp)
        have hq'_mem : (β / S) • u₁ + (γ / S) • u₂ ∈ triHull2D (u₀, u₁, u₂) := by
          refine hconv hu₁_mem hu₂_mem (div_nonneg hβ_pos.le hS_pos.le)
            (div_nonneg hγ_pos.le hS_pos.le) ?_
          dsimp only [S]
          rw [← add_div, div_self hS_pos.ne']
        have hw_comb : w = (1 - S) • u₀ + S • ((β / S) • u₁ + (γ / S) • u₂) := by
          rw [hw_decomp]
          ext <;>
          · dsimp only [S, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            field_simp [hS_pos.ne']
            ring
        rw [hw_comb]
        exact hconv hu₀_mem hq'_mem (by linarith) hS_pos.le (by ring)
      set t_star : ℝ := 1 / S
      have ht_star_pos : 0 < t_star := div_pos zero_lt_one hS_pos
      have ht_star_lt1 : t_star < 1 := (div_lt_one hS_pos).mpr hS_gt1
      refine ⟨(1 - t_star) • u₀ + t_star • w, ?_, ?_⟩
      · rw [segment_eq_image]
        refine ⟨1 - t_star, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      · rw [openSegment_eq_image]
        refine ⟨γ / S, ⟨div_pos hγ_pos hS_pos, (div_lt_one hS_pos).mpr (by dsimp [S]; linarith)⟩, ?_⟩
        dsimp only [t_star, S]
        rw [hw_decomp]
        ext <;>
        · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          field_simp [hS_pos.ne']
          ring

  
  
  
  have h_sync : ∀ (polys₀ : List (List R3)) (i : Fin polys₀.length) (M : List R3)
      (A B C : R3) (K : ℕ) (G : ℕ → ℕ → R3)
      (pre suf : List (ℕ × ℕ)) (p_L p_R : ℕ × ℕ)
      (s : ℕ → ℕ) (Y₁ : List (List R3)) (iY : Fin Y₁.length),
      (∀ P ∈ polys₀, 3 ≤ P.length) →
      1 ≤ M.length →
      3 ≤ K →
      polys₀[i.val]'i.isLt = M ++ [A, C] →
      G 0 0 = A →
      G 0 K = C →
      ValidShellPath polys₀ i M.length K (projXY B) G (pre ++ [p_L, p_R] ++ suf) →
      p_R.1 + 2 * p_R.2 = p_L.1 + 2 * p_L.2 + 2 →
      let X₁ := gridLinkAt polys₀ i M G (pre ++ [p_L, p_R] ++ suf)
      let PrefAll := M ++ pre.map (fun p => G p.1 p.2)
      let Pref := PrefAll.dropLast
      Y₁ = rotLink X₁ (fun c => s c.val) →
      s i.val = Pref.length →
      (∀ c < X₁.length, s c < (X₁.getD c []).length) →
      iY.val = i.val →
      Y₁.length = polys₀.length ∧
      p_L.1 + p_L.2 ≤ K ∧
      p_R.1 + p_R.2 ≤ K ∧
      (pre = [] ↔ p_L = (0, 0)) ∧
      (suf = [] ↔ p_R = (0, K)) ∧
      ¬ (p_L = (0, 0) ∧ p_R = (0, K)) ∧
      (pre = [] →
        (Y₁[iY.val]'iY.isLt).getD 0 0 = (polys₀.getD i.val []).getD (M.length - 1) 0 ∧
        polyEdgeSeg2D Y₁ iY.val 0 =
          segment ℝ (projXY ((polys₀.getD i.val []).getD (M.length - 1) 0)) (projXY A)) ∧
      (pre ≠ [] →
        ∃ p_prev : ℕ × ℕ,
          p_prev.1 + p_prev.2 ≤ K ∧
          p_prev.1 + 2 * p_prev.2 < p_L.1 + 2 * p_L.2 ∧
          polyEdgeSeg2D Y₁ iY.val 0 =
            segment ℝ (projXY (G p_prev.1 p_prev.2)) (projXY (G p_L.1 p_L.2))) ∧
      (suf = [] →
        (Y₁[iY.val]'iY.isLt).getD (3 % (Y₁[iY.val]'iY.isLt).length) 0 =
          (polys₀.getD i.val []).getD 0 0 ∧
        polyEdgeSeg2D Y₁ iY.val 2 =
          segment ℝ (projXY C) (projXY ((polys₀.getD i.val []).getD 0 0))) ∧
      (suf ≠ [] →
        ∃ p_next : ℕ × ℕ,
          p_next.1 + p_next.2 ≤ K ∧
          p_R.1 + 2 * p_R.2 < p_next.1 + 2 * p_next.2 ∧
          polyEdgeSeg2D Y₁ iY.val 2 =
            segment ℝ (projXY (G p_R.1 p_R.2)) (projXY (G p_next.1 p_next.2))) ∧
      (∃ bgMap : ℕ × ℕ → Option (ℕ × ℕ),
        (∀ c < Y₁.length, ∀ k < (Y₁.getD c []).length,
          (c, k) ≠ (iY.val, 1) → (c, k) ≠ (iY.val, 2) →
          (∃ p : ℕ × ℕ,
            p.1 + p.2 ≤ K ∧
            (p.1 + 2 * p.2 < p_L.1 + 2 * p_L.2 ∨ p_R.1 + 2 * p_R.2 < p.1 + 2 * p.2) ∧
            (Y₁.getD c []).getD k 0 = G p.1 p.2) ∨
          (∃ k₀ < (polys₀.getD c []).length,
            (c = i.val → k₀ < M.length) ∧
            (Y₁.getD c []).getD k 0 = (polys₀.getD c []).getD k₀ 0 ∧
            (pre ≠ [] → suf ≠ [] →
              let Pv := Y₁.getD c []
              let P₀ := polys₀.getD c []
              let k_in := (k + Pv.length - 1) % Pv.length
              let k₀_in := (k₀ + P₀.length - 1) % P₀.length
              IsNonIncBgEdgeIdx Y₁ iY 1 c k_in ∧
              IsNonIncBgEdgeIdx Y₁ iY 1 c k ∧
              Pv.getD k_in 0 = P₀.getD k₀_in 0 ∧
              Pv.getD ((k + 1) % Pv.length) 0 = P₀.getD ((k₀ + 1) % P₀.length) 0 ∧
              bgMap (c, k_in) = some (c, k₀_in) ∧
              bgMap (c, k) = some (c, k₀)))) ∧
        (∀ c k, IsNonIncBgEdgeIdx Y₁ iY 1 c k →
          match bgMap (c, k) with
          | none =>
              ∃ p q : ℕ × ℕ,
                p.1 + p.2 ≤ K ∧ q.1 + q.2 ≤ K ∧
                ((p.1 + 2 * p.2 < p_L.1 + 2 * p_L.2 ∧ q.1 + 2 * q.2 < p_L.1 + 2 * p_L.2) ∨
                 (p_R.1 + 2 * p_R.2 < p.1 + 2 * p.2 ∧ p_R.1 + 2 * p_R.2 < q.1 + 2 * q.2)) ∧
                polyEdgeSeg2D Y₁ c k = segment ℝ (projXY (G p.1 p.2)) (projXY (G q.1 q.2))
          | some p₀ =>
              IsBgEdgeIdx polys₀ i M.length p₀.1 p₀.2 ∧
              (pre = [] → p₀ ≠ (i.val, M.length - 1)) ∧
              (suf = [] → p₀ ≠ (i.val, M.length + 1)) ∧
              polyEdgeSeg2D Y₁ c k = polyEdgeSeg2D polys₀ p₀.1 p₀.2) ∧
        (∀ c₁ k₁ c₂ k₂ p₀,
          IsNonIncBgEdgeIdx Y₁ iY 1 c₁ k₁ →
          IsNonIncBgEdgeIdx Y₁ iY 1 c₂ k₂ →
          bgMap (c₁, k₁) = some p₀ →
          bgMap (c₂, k₂) = some p₀ →
          (c₁, k₁) = (c₂, k₂))) := by
    intro polys₀ i M A B C K G pre suf p_L p_R s Y₁ iY
      hLen3 hM_len hK_ge3 hP₀_i hG00 hG0K hPath hfR
      X₁ PrefAll Pref hY₁ hs_i hs_lt hiY
    rcases hPath with ⟨hPath_len2, hPath_0, hPath_last, hPath_leK, hPath_step⟩
    set path₁ : List (ℕ × ℕ) := pre ++ [p_L, p_R] ++ suf
    have hpath₁_len : path₁.length = pre.length + 2 + suf.length := by
      simp [path₁]
      omega

    
    have getD_eq_getElem : ∀ {α : Type} (L : List α) (d : α) (k : ℕ) (hk : k < L.length),
        L.getD k d = L[k]'hk := by
      intro α L d k hk
      simp [List.getD, List.getElem?_eq_getElem hk]

    
    have rotPoly_len : ∀ (P : List R3) (s₀ : ℕ), s₀ < P.length → (rotPoly P s₀).length = P.length := by
      intro P s₀ hs₀
      simp [rotPoly]
      omega

    have rotPoly_getD : ∀ (P : List R3) (s₀ k : ℕ),
        s₀ < P.length → k < P.length →
        (rotPoly P s₀).getD k 0 = P.getD ((k + s₀) % P.length) 0 := by
      intro P s₀ k hs₀ hk
      dsimp only [rotPoly]
      have hk_app : k < (P.drop s₀ ++ P.take s₀).length := by simp; omega
      have hmod_lt : (k + s₀) % P.length < P.length := Nat.mod_lt _ (by omega)
      rw [getD_eq_getElem (P.drop s₀ ++ P.take s₀) 0 k hk_app, getD_eq_getElem P 0 _ hmod_lt]
      by_cases h_left : k < (P.drop s₀).length
      · rw [List.getElem_append_left h_left, List.getElem_drop]
        have hlt : k + s₀ < P.length := by simp at h_left; omega
        have heq_idx : s₀ + k = (k + s₀) % P.length := by
          rw [Nat.mod_eq_of_lt hlt]
          omega
        congr 1
      · have h_ge : (P.drop s₀).length ≤ k := Nat.le_of_not_lt h_left
        rw [List.getElem_append_right h_ge, List.getElem_take]
        have hdrop_len : (P.drop s₀).length = P.length - s₀ := List.length_drop
        have hge_n : P.length ≤ k + s₀ := by omega
        have hlt_sub : k + s₀ - P.length < P.length := by omega
        have hmod_eq : (k + s₀) % P.length = k - (P.drop s₀).length := by
          rw [Nat.mod_eq_sub_mod hge_n, Nat.mod_eq_of_lt hlt_sub, hdrop_len]
          omega
        congr 1
        exact hmod_eq.symm

    have mod_succ_shift : ∀ (n s₀ k : ℕ),
        (((k + 1) % n) + s₀) % n = (((k + s₀) % n) + 1) % n := by
      intro n s₀ k
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1
      omega

    have mod_pred_shift : ∀ (n s₀ k : ℕ), 1 ≤ n →
        (((k + n - 1) % n) + s₀) % n = (((k + s₀) % n) + n - 1) % n := by
      intro n s₀ k hn1
      have h1 : k + n - 1 = k + (n - 1) := Nat.add_sub_assoc hn1 k
      have h2 : (k + s₀) % n + n - 1 = (k + s₀) % n + (n - 1) :=
        Nat.add_sub_assoc hn1 ((k + s₀) % n)
      rw [h1, h2, Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1
      omega

    have mod_shift_inj : ∀ (n s₀ k₁ k₂ : ℕ),
        s₀ < n → k₁ < n → k₂ < n →
        (k₁ + s₀) % n = (k₂ + s₀) % n → k₁ = k₂ := by
      intro n s₀ k₁ k₂ hs₀ hk₁ hk₂ heq
      have h_inv : ∀ k < n, ((k + s₀) % n + (n - s₀)) % n = k := by
        intro k hk
        rw [Nat.mod_add_mod]
        have hsum : k + s₀ + (n - s₀) = k + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      have h := congrArg (fun x => (x + (n - s₀)) % n) heq
      rwa [h_inv k₁ hk₁, h_inv k₂ hk₂] at h

    
    have hX₁_len : X₁.length = polys₀.length := by simp [X₁, gridLinkAt]
    have hY₁_len : Y₁.length = polys₀.length := by simp [hY₁, rotLink, hX₁_len]

    have hP₀_i_getD : polys₀.getD i.val [] = M ++ [A, C] := by
      rw [getD_eq_getElem polys₀ [] i.val i.isLt, hP₀_i]
    have hP₀_i_len : (polys₀.getD i.val []).length = M.length + 2 := by
      rw [hP₀_i_getD]; simp

    have hX₁_i_getD : X₁.getD i.val [] = M ++ path₁.map (fun p => G p.1 p.2) := by
      have hiX : i.val < X₁.length := hX₁_len.symm ▸ i.isLt
      rw [getD_eq_getElem X₁ [] i.val hiX]
      simp [X₁, gridLinkAt, path₁]

    have hX₁_other_getD : ∀ c < polys₀.length, c ≠ i.val →
        X₁.getD c [] = polys₀.getD c [] := by
      intro c hc hne
      have hcX : c < X₁.length := hX₁_len.symm ▸ hc
      rw [getD_eq_getElem X₁ [] c hcX, getD_eq_getElem polys₀ [] c hc]
      simp [X₁, gridLinkAt, List.getElem_set_ne (Ne.symm hne)]

    have hX₁_comp_len3 : ∀ c < polys₀.length, 3 ≤ (X₁.getD c []).length := by
      intro c hc
      by_cases hci : c = i.val
      · subst hci
        rw [hX₁_i_getD]
        simp only [List.length_append, List.length_map, hpath₁_len]
        omega
      · rw [hX₁_other_getD c hc hci, getD_eq_getElem polys₀ [] c hc]
        exact hLen3 _ (List.getElem_mem hc)

    have hY₁_comp_eq : ∀ c < polys₀.length,
        Y₁.getD c [] = rotPoly (X₁.getD c []) (s c) := by
      intro c hc
      have hcY : c < Y₁.length := hY₁_len.symm ▸ hc
      have hcX : c < X₁.length := hX₁_len.symm ▸ hc
      rw [getD_eq_getElem Y₁ [] c hcY, getD_eq_getElem X₁ [] c hcX]
      simp [hY₁, rotLink]

    have hY₁_comp_len : ∀ c < polys₀.length,
        (Y₁.getD c []).length = (X₁.getD c []).length := by
      intro c hc
      rw [hY₁_comp_eq c hc]
      exact rotPoly_len _ _ (hs_lt c (hX₁_len.symm ▸ hc))

    have hY₁_vert_eq : ∀ c < polys₀.length, ∀ k < (X₁.getD c []).length,
        (Y₁.getD c []).getD k 0 =
          (X₁.getD c []).getD ((k + s c) % (X₁.getD c []).length) 0 := by
      intro c hc k hk
      rw [hY₁_comp_eq c hc]
      exact rotPoly_getD _ _ _ (hs_lt c (hX₁_len.symm ▸ hc)) hk

    have hY₁_edge_eq : ∀ c < polys₀.length, ∀ k < (X₁.getD c []).length,
        polyEdgeSeg2D Y₁ c k =
          polyEdgeSeg2D X₁ c ((k + s c) % (X₁.getD c []).length) := by
      intro c hc k hk
      set nc := (X₁.getD c []).length
      have hnc_pos : 0 < nc := by have := hX₁_comp_len3 c hc; omega
      have hlen_eq : (Y₁.getD c []).length = nc := hY₁_comp_len c hc
      have hk1_lt : (k + 1) % nc < nc := Nat.mod_lt _ hnc_pos
      unfold polyEdgeSeg2D
      dsimp only
      rw [hlen_eq, hY₁_vert_eq c hc k hk, hY₁_vert_eq c hc ((k + 1) % nc) hk1_lt,
        mod_succ_shift nc (s c) k]

    
    have hpath₁_mono : ∀ r₁ r₂ : ℕ, r₁ < r₂ → r₂ < path₁.length →
        (path₁.getD r₁ (0, 0)).1 + 2 * (path₁.getD r₁ (0, 0)).2 <
          (path₁.getD r₂ (0, 0)).1 + 2 * (path₁.getD r₂ (0, 0)).2 := by
      intro r₁ r₂ hlt
      induction hlt with
      | refl =>
          intro hr₂
          exact (hPath_step r₁ hr₂).1
      | step h_le ih =>
          rename_i m
          intro hm1
          have hm_lt : m < path₁.length := Nat.lt_of_succ_lt hm1
          exact lt_trans (ih hm_lt) (hPath_step m hm1).1

    have hpL_idx : path₁.getD pre.length (0, 0) = p_L := by
      have hlt1 : pre.length < (pre ++ [p_L, p_R]).length := by simp
      have hlt2 : pre.length < path₁.length := by omega
      rw [getD_eq_getElem path₁ (0, 0) pre.length hlt2]
      dsimp only [path₁]
      rw [List.getElem_append_left hlt1, List.getElem_append_right (le_refl pre.length)]
      simp

    have hpR_idx : path₁.getD (pre.length + 1) (0, 0) = p_R := by
      have hlt1 : pre.length + 1 < (pre ++ [p_L, p_R]).length := by simp
      have hlt2 : pre.length + 1 < path₁.length := by omega
      rw [getD_eq_getElem path₁ (0, 0) (pre.length + 1) hlt2]
      dsimp only [path₁]
      rw [List.getElem_append_left hlt1,
          List.getElem_append_right (Nat.le_succ pre.length)]
      simp

    have hpL_le : p_L.1 + p_L.2 ≤ K := hPath_leK p_L (by simp [path₁])
    have hpR_le : p_R.1 + p_R.2 ≤ K := hPath_leK p_R (by simp [path₁])

    have hPre_iff : pre = [] ↔ p_L = (0, 0) := by
      constructor
      · intro hnil
        have h0 := hpL_idx
        have hp0 : pre.length = 0 := by simp [hnil]
        rw [hp0, hPath_0] at h0
        exact h0.symm
      · intro hpL0
        by_contra hne
        have hpos : 0 < pre.length := List.length_pos_of_ne_nil hne
        have hlt := hpath₁_mono 0 pre.length hpos (by omega)
        rw [hPath_0, hpL_idx, hpL0] at hlt
        omega

    have hSuf_iff : suf = [] ↔ p_R = (0, K) := by
      constructor
      · intro hnil
        have hlast := hPath_last
        have hl_eq : path₁.length - 1 = pre.length + 1 := by
          simp [hpath₁_len, hnil]
        rw [hl_eq, hpR_idx] at hlast
        exact hlast
      · intro hpRK
        by_contra hne
        have hpos : 0 < suf.length := List.length_pos_of_ne_nil hne
        have hlt_idx : pre.length + 1 < path₁.length - 1 := by omega
        have hlt := hpath₁_mono (pre.length + 1) (path₁.length - 1) hlt_idx (by omega)
        rw [hpR_idx, hPath_last, hpRK] at hlt
        omega

    have hNotBoth : ¬ (p_L = (0, 0) ∧ p_R = (0, K)) := by
      rintro ⟨hpL0, hpRK⟩
      rw [hpL0, hpRK] at hfR
      omega

    
    set ni := (X₁.getD i.val []).length
    have hni_eq : ni = M.length + pre.length + 2 + suf.length := by
      dsimp only [ni]
      rw [hX₁_i_getD]
      simp only [List.length_append, List.length_map, hpath₁_len]
      omega
    have hPref_len : Pref.length = M.length + pre.length - 1 := by
      dsimp only [Pref, PrefAll]
      simp [List.length_dropLast]
    have hsi_eq : s i.val = M.length + pre.length - 1 := hs_i.trans hPref_len

    have hX₁_i_M : ∀ (k : ℕ) (hk : k < M.length),
        (X₁.getD i.val []).getD k 0 = M[k]'hk := by
      intro k hk
      have hk_ni : k < ni := by omega
      rw [getD_eq_getElem (X₁.getD i.val []) 0 k hk_ni]
      have h_eq : (X₁.getD i.val [])[k]'hk_ni = (M ++ path₁.map (fun p => G p.1 p.2))[k]'(by
          simp [hpath₁_len]; omega) := by
        congr 1
      rw [h_eq, List.getElem_append_left hk]

    have hP₀_i_M : ∀ (k : ℕ) (hk : k < M.length),
        (polys₀.getD i.val []).getD k 0 = M[k]'hk := by
      intro k hk
      have hk_p : k < (polys₀.getD i.val []).length := by omega
      rw [getD_eq_getElem (polys₀.getD i.val []) 0 k hk_p]
      have h_eq : (polys₀.getD i.val [])[k]'hk_p = (M ++ [A, C])[k]'(by simp; omega) := by
        congr 1
      rw [h_eq, List.getElem_append_left hk]

    have hP₀_i_A : (polys₀.getD i.val []).getD M.length 0 = A := by
      rw [hP₀_i_getD, getD_eq_getElem _ 0 M.length (by simp)]
      simp

    have hP₀_i_C : (polys₀.getD i.val []).getD (M.length + 1) 0 = C := by
      rw [hP₀_i_getD, getD_eq_getElem _ 0 (M.length + 1) (by simp)]
      rw [List.getElem_append_right (Nat.le_succ M.length)]
      simp

    have hX₁_i_G : ∀ r < path₁.length,
        (X₁.getD i.val []).getD (M.length + r) 0 =
          G (path₁.getD r (0, 0)).1 (path₁.getD r (0, 0)).2 := by
      intro r hr
      have hmr_ni : M.length + r < ni := by omega
      rw [getD_eq_getElem (X₁.getD i.val []) 0 (M.length + r) hmr_ni,
          getD_eq_getElem path₁ (0, 0) r hr]
      have h_eq : (X₁.getD i.val [])[M.length + r]'hmr_ni =
          (M ++ path₁.map (fun p => G p.1 p.2))[M.length + r]'(by simp; omega) := by
        congr 1
      rw [h_eq, List.getElem_append_right (Nat.le_add_right M.length r)]
      simp

    have hY₁_iY_get : Y₁[iY.val]'iY.isLt = Y₁.getD i.val [] := by
      symm
      rw [← hiY]
      exact getD_eq_getElem Y₁ [] iY.val iY.isLt

    
    have hEdge0_pre_nil : pre = [] →
        (Y₁[iY.val]'iY.isLt).getD 0 0 = (polys₀.getD i.val []).getD (M.length - 1) 0 ∧
        polyEdgeSeg2D Y₁ iY.val 0 =
          segment ℝ (projXY ((polys₀.getD i.val []).getD (M.length - 1) 0)) (projXY A) := by
      intro hnil
      have hpL0 : p_L = (0, 0) := hPre_iff.mp hnil
      have hpr_len : pre.length = 0 := by simp [hnil]
      have h0_mod : (0 + s i.val) % ni = M.length - 1 := by
        rw [hsi_eq, hpr_len, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      have h1_mod : ((M.length - 1) + 1) % ni = M.length := by
        have hsub1 : M.length - 1 + 1 = M.length := by omega
        rw [hsub1, Nat.mod_eq_of_lt (by omega)]
      have hv0 : (X₁.getD i.val []).getD (M.length - 1) 0 =
          (polys₀.getD i.val []).getD (M.length - 1) 0 := by
        rw [hX₁_i_M (M.length - 1) (by omega), hP₀_i_M (M.length - 1) (by omega)]
      have hv1 : (X₁.getD i.val []).getD M.length 0 = A := by
        have h := hX₁_i_G 0 (by omega)
        rw [Nat.add_zero, hPath_0, hG00] at h
        exact h
      constructor
      · rw [hY₁_iY_get, hY₁_vert_eq i.val i.isLt 0 (by omega), h0_mod, hv0]
      · rw [hiY, hY₁_edge_eq i.val i.isLt 0 (by omega), h0_mod]
        unfold polyEdgeSeg2D
        dsimp only
        change segment ℝ (projXY ((X₁.getD i.val []).getD (M.length - 1) 0))
          (projXY ((X₁.getD i.val []).getD (((M.length - 1) + 1) % ni) 0)) = _
        rw [h1_mod, hv0, hv1]

    have hEdge0_pre_ne : pre ≠ [] →
        ∃ p_prev : ℕ × ℕ,
          p_prev.1 + p_prev.2 ≤ K ∧
          p_prev.1 + 2 * p_prev.2 < p_L.1 + 2 * p_L.2 ∧
          polyEdgeSeg2D Y₁ iY.val 0 =
            segment ℝ (projXY (G p_prev.1 p_prev.2)) (projXY (G p_L.1 p_L.2)) := by
      intro hne
      have hpr_pos : 0 < pre.length := List.length_pos_of_ne_nil hne
      set r_prev := pre.length - 1
      set p_prev := path₁.getD r_prev (0, 0)
      have hr_lt : r_prev < pre.length := by omega
      have hr_path : r_prev < path₁.length := by omega
      have hp_mem : p_prev ∈ path₁ := by
        dsimp only [p_prev]
        rw [getD_eq_getElem path₁ (0, 0) r_prev hr_path]
        exact List.getElem_mem hr_path
      have hf_lt : p_prev.1 + 2 * p_prev.2 < p_L.1 + 2 * p_L.2 := by
        have h := hpath₁_mono r_prev pre.length hr_lt (by omega)
        rwa [hpL_idx] at h
      have h0_mod : (0 + s i.val) % ni = M.length + r_prev := by
        rw [Nat.zero_add, hsi_eq]
        have heq_idx : M.length + pre.length - 1 = M.length + r_prev := by omega
        rw [heq_idx, Nat.mod_eq_of_lt (by omega)]
      have h1_mod : ((M.length + r_prev) + 1) % ni = M.length + pre.length := by
        have heq_idx : M.length + r_prev + 1 = M.length + pre.length := by omega
        rw [heq_idx, Nat.mod_eq_of_lt (by omega)]
      refine ⟨p_prev, hPath_leK p_prev hp_mem, hf_lt, ?_⟩
      rw [hiY, hY₁_edge_eq i.val i.isLt 0 (by omega), h0_mod]
      unfold polyEdgeSeg2D
      dsimp only
      change segment ℝ (projXY ((X₁.getD i.val []).getD (M.length + r_prev) 0))
        (projXY ((X₁.getD i.val []).getD (((M.length + r_prev) + 1) % ni) 0)) = _
      rw [h1_mod, hX₁_i_G r_prev hr_path, hX₁_i_G pre.length (by omega), hpL_idx]

    have hEdge2_suf_nil : suf = [] →
        (Y₁[iY.val]'iY.isLt).getD (3 % (Y₁[iY.val]'iY.isLt).length) 0 =
          (polys₀.getD i.val []).getD 0 0 ∧
        polyEdgeSeg2D Y₁ iY.val 2 =
          segment ℝ (projXY C) (projXY ((polys₀.getD i.val []).getD 0 0)) := by
      intro hnil
      have hpRK : p_R = (0, K) := hSuf_iff.mp hnil
      have hsuf_len : suf.length = 0 := by simp [hnil]
      have hni_3 : ni = s i.val + 3 := by omega
      have hY_len_ni : (Y₁[iY.val]'iY.isLt).length = ni := by
        rw [hY₁_iY_get, hY₁_comp_len i.val i.isLt]
      have h3_mod_lt : 3 % ni < ni := Nat.mod_lt 3 (by omega)
      have h3_shift_mod : (3 % ni + s i.val) % ni = 0 := by
        rw [Nat.mod_add_mod]
        have hsum : 3 + s i.val = ni := by omega
        rw [hsum, Nat.mod_self]
      have h2_mod : (2 + s i.val) % ni = M.length + (pre.length + 1) := by
        have hsum : 2 + s i.val = M.length + (pre.length + 1) := by omega
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      have h2_next_mod : ((M.length + (pre.length + 1)) + 1) % ni = 0 := by
        have hsum : M.length + (pre.length + 1) + 1 = ni := by omega
        rw [hsum, Nat.mod_self]
      have hv0 : (X₁.getD i.val []).getD 0 0 = (polys₀.getD i.val []).getD 0 0 := by
        rw [hX₁_i_M 0 hM_len, hP₀_i_M 0 hM_len]
      have hvR : (X₁.getD i.val []).getD (M.length + (pre.length + 1)) 0 = C := by
        rw [hX₁_i_G (pre.length + 1) (by omega), hpR_idx, hpRK, hG0K]
      constructor
      · rw [hY_len_ni, hY₁_iY_get, hY₁_vert_eq i.val i.isLt (3 % ni) h3_mod_lt,
            h3_shift_mod, hv0]
      · rw [hiY, hY₁_edge_eq i.val i.isLt 2 (by omega), h2_mod]
        unfold polyEdgeSeg2D
        dsimp only
        change segment ℝ (projXY ((X₁.getD i.val []).getD (M.length + (pre.length + 1)) 0))
          (projXY ((X₁.getD i.val []).getD (((M.length + (pre.length + 1)) + 1) % ni) 0)) = _
        rw [h2_next_mod, hvR, hv0]

    have hEdge2_suf_ne : suf ≠ [] →
        ∃ p_next : ℕ × ℕ,
          p_next.1 + p_next.2 ≤ K ∧
          p_R.1 + 2 * p_R.2 < p_next.1 + 2 * p_next.2 ∧
          polyEdgeSeg2D Y₁ iY.val 2 =
            segment ℝ (projXY (G p_R.1 p_R.2)) (projXY (G p_next.1 p_next.2)) := by
      intro hne
      have hsuf_pos : 0 < suf.length := List.length_pos_of_ne_nil hne
      set r_next := pre.length + 2
      set p_next := path₁.getD r_next (0, 0)
      have hr_path : r_next < path₁.length := by omega
      have hp_mem : p_next ∈ path₁ := by
        dsimp only [p_next]
        rw [getD_eq_getElem path₁ (0, 0) r_next hr_path]
        exact List.getElem_mem hr_path
      have hf_lt : p_R.1 + 2 * p_R.2 < p_next.1 + 2 * p_next.2 := by
        have h := hpath₁_mono (pre.length + 1) r_next (by omega) hr_path
        rwa [hpR_idx] at h
      have h2_mod : (2 + s i.val) % ni = M.length + (pre.length + 1) := by
        have hsum : 2 + s i.val = M.length + (pre.length + 1) := by omega
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      have h2_next_mod : ((M.length + (pre.length + 1)) + 1) % ni = M.length + r_next := by
        have hsum : M.length + (pre.length + 1) + 1 = M.length + r_next := by omega
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      refine ⟨p_next, hPath_leK p_next hp_mem, hf_lt, ?_⟩
      rw [hiY, hY₁_edge_eq i.val i.isLt 2 (by omega), h2_mod]
      unfold polyEdgeSeg2D
      dsimp only
      change segment ℝ (projXY ((X₁.getD i.val []).getD (M.length + (pre.length + 1)) 0))
        (projXY ((X₁.getD i.val []).getD (((M.length + (pre.length + 1)) + 1) % ni) 0)) = _
      rw [h2_next_mod, hX₁_i_G (pre.length + 1) (by omega), hpR_idx, hX₁_i_G r_next hr_path]

    
    let bgMap : ℕ × ℕ → Option (ℕ × ℕ) := fun ck =>
      let c := ck.1
      let k := ck.2
      let nc := (X₁.getD c []).length
      let k' := (k + s c) % nc
      if c ≠ i.val then some (c, k')
      else if k' < M.length then some (i.val, k')
      else if k' = nc - 1 then some (i.val, M.length + 1)
      else none

    have bgMap_ne : ∀ c k, c ≠ i.val →
        bgMap (c, k) = some (c, (k + s c) % (X₁.getD c []).length) := by
      intro c k hci
      dsimp only [bgMap]
      split_ifs
      rfl

    have bgMap_i_lt : ∀ k, (k + s i.val) % ni < M.length →
        bgMap (i.val, k) = some (i.val, (k + s i.val) % ni) := by
      intro k hlt
      dsimp only [bgMap]
      split_ifs with h1
      · exact False.elim (h1 rfl)
      · rfl

    have bgMap_i_last : ∀ k, ¬ ((k + s i.val) % ni < M.length) →
        (k + s i.val) % ni = ni - 1 →
        bgMap (i.val, k) = some (i.val, M.length + 1) := by
      intro k hnlt hlast
      dsimp only [bgMap]
      split_ifs with h1
      · exact False.elim (h1 rfl)
      · rfl

    have bgMap_i_none : ∀ k, ¬ ((k + s i.val) % ni < M.length) →
        (k + s i.val) % ni ≠ ni - 1 →
        bgMap (i.val, k) = none := by
      intro k hnlt hnlast
      dsimp only [bgMap]
      split_ifs with h1
      · exact False.elim (h1 rfl)
      · rfl

    have nonInc_i_iff : ∀ k < ni,
        IsNonIncBgEdgeIdx Y₁ iY 1 i.val k ↔
          (k + s i.val) % ni ≠ s i.val ∧
          (k + s i.val) % ni ≠ s i.val + 1 ∧
          (k + s i.val) % ni ≠ s i.val + 2 := by
      intro k hk
      have hY_len_ni : (Y₁.getD i.val []).length = ni := hY₁_comp_len i.val i.isLt
      have hs_ni : s i.val < ni := hs_lt i.val (hX₁_len.symm ▸ i.isLt)
      have h0 : (0 + s i.val) % ni = s i.val := by rw [Nat.zero_add, Nat.mod_eq_of_lt hs_ni]
      have h1 : (1 + s i.val) % ni = s i.val + 1 := by
        rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
      have h2 : (2 + s i.val) % ni = s i.val + 2 := by
        rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
      unfold IsNonIncBgEdgeIdx
      rw [hiY, hY₁_len, hY_len_ni]
      refine ⟨fun ⟨_, _, hne0, hne1, hne2⟩ => ⟨?_, ?_, ?_⟩, fun ⟨hm0, hm1, hm2⟩ =>
        ⟨i.isLt, hk, ?_, ?_, ?_⟩⟩
      · intro heq
        have hk0 : k = 0 := mod_shift_inj ni (s i.val) k 0 hs_ni hk (by omega) (heq.trans h0.symm)
        exact hne0 (Prod.ext rfl hk0)
      · intro heq
        have hk1 : k = 1 := mod_shift_inj ni (s i.val) k 1 hs_ni hk (by omega) (heq.trans h1.symm)
        exact hne1 (Prod.ext rfl hk1)
      · intro heq
        have hk2 : k = 2 := mod_shift_inj ni (s i.val) k 2 hs_ni hk (by omega) (heq.trans h2.symm)
        exact hne2 (Prod.ext rfl hk2)
      · intro hpair
        have hk0 : k = 0 := (Prod.mk.inj hpair).2
        rw [hk0] at hm0
        exact hm0 h0
      · intro hpair
        have hk1 : k = 1 := (Prod.mk.inj hpair).2
        rw [hk1] at hm1
        exact hm1 h1
      · intro hpair
        have hk2 : k = 2 := (Prod.mk.inj hpair).2
        rw [hk2] at hm2
        exact hm2 h2

    refine ⟨hY₁_len, hpL_le, hpR_le, hPre_iff, hSuf_iff, hNotBoth,
      hEdge0_pre_nil, hEdge0_pre_ne, hEdge2_suf_nil, hEdge2_suf_ne,
      ⟨bgMap, ?_, ?_, ?_⟩⟩
    
    · intro c hcY k hkY hne1 hne2
      have hc : c < polys₀.length := hY₁_len ▸ hcY
      set nc := (X₁.getD c []).length
      have hnc3 : 3 ≤ nc := hX₁_comp_len3 c hc
      have hk : k < nc := by dsimp only [nc]; rwa [← hY₁_comp_len c hc]
      set k' := (k + s c) % nc
      have hk'_lt : k' < nc := Nat.mod_lt _ (by omega)
      by_cases h_grid : c = i.val ∧ M.length ≤ k'
      · left
        rcases h_grid with ⟨rfl, hk'_ge⟩
        have hs_ni : s i.val < ni := hs_lt i.val (hX₁_len.symm ▸ i.isLt)
        have hk'_ne1 : k' ≠ M.length + pre.length := by
          intro heq
          apply hne1
          rw [hiY]
          have h1_mod : (1 + s i.val) % ni = M.length + pre.length := by
            have : 1 + s i.val = M.length + pre.length := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have hk_eq : k = 1 := mod_shift_inj ni (s i.val) k 1 hs_ni hk (by omega)
            (heq.trans h1_mod.symm)
          exact Prod.ext rfl hk_eq
        have hk'_ne2 : k' ≠ M.length + pre.length + 1 := by
          intro heq
          apply hne2
          rw [hiY]
          have h2_mod : (2 + s i.val) % ni = M.length + pre.length + 1 := by
            have : 2 + s i.val = M.length + pre.length + 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          have hk_eq : k = 2 := mod_shift_inj ni (s i.val) k 2 hs_ni hk (by omega)
            (heq.trans h2_mod.symm)
          exact Prod.ext rfl hk_eq
        set r := k' - M.length
        have hr_lt : r < path₁.length := by dsimp [r, nc] at *; omega
        have hk'_eq : k' = M.length + r := by omega
        set p := path₁.getD r (0, 0)
        have hp_mem : p ∈ path₁ := by
          dsimp only [p]
          rw [getD_eq_getElem path₁ (0, 0) r hr_lt]
          exact List.getElem_mem hr_lt
        refine ⟨p, hPath_leK p hp_mem, ?_, ?_⟩
        · have hr_cases : r < pre.length ∨ pre.length + 1 < r := by omega
          rcases hr_cases with hr_lo | hr_hi
          · left
            have h := hpath₁_mono r pre.length hr_lo (by omega)
            rwa [hpL_idx] at h
          · right
            have h := hpath₁_mono (pre.length + 1) r hr_hi hr_lt
            rwa [hpR_idx] at h
        · rw [hY₁_vert_eq i.val i.isLt k hk]
          change (X₁.getD i.val []).getD k' 0 = _
          rw [hk'_eq, hX₁_i_G r hr_lt]
      · right
        by_cases hci : c = i.val
        · subst hci
          have hk'_lt_M : k' < M.length := Nat.lt_of_not_le (fun hle => h_grid ⟨rfl, hle⟩)
          have hk'_ni_eq : (k + s i.val) % ni = k' := rfl
          have hk'_lt_P₀ : k' < (polys₀.getD i.val []).length := by omega
          refine ⟨k', hk'_lt_P₀, fun _ => hk'_lt_M, ?_, ?_⟩
          · rw [hY₁_vert_eq i.val i.isLt k hk]
            change (X₁.getD i.val []).getD k' 0 = _
            rw [hX₁_i_M k' hk'_lt_M, hP₀_i_M k' hk'_lt_M]
          · intro hPre_ne hSuf_ne
            have hpr_pos : 0 < pre.length := List.length_pos_of_ne_nil hPre_ne
            have hsuf_pos : 0 < suf.length := List.length_pos_of_ne_nil hSuf_ne
            dsimp only
            set Pv := Y₁.getD i.val []
            set P₀ := polys₀.getD i.val []
            have hPv_len : Pv.length = ni := hY₁_comp_len i.val i.isLt
            have hP₀_len : P₀.length = M.length + 2 := hP₀_i_len
            set k_in := (k + Pv.length - 1) % Pv.length
            set k₀_in := (k' + P₀.length - 1) % P₀.length
            have hk_in_lt : k_in < ni := by
              rw [← hPv_len]; exact Nat.mod_lt _ (by omega)
            have hk_in_shift : (k_in + s i.val) % ni = (k' + ni - 1) % ni := by
              dsimp only [k_in]
              rw [hPv_len]
              exact mod_pred_shift ni (s i.val) k (by omega)
            have hk1_lt : (k + 1) % Pv.length < ni := by
              rw [← hPv_len]; exact Nat.mod_lt _ (by omega)
            have hk1_shift : (((k + 1) % Pv.length) + s i.val) % ni = k' + 1 := by
              rw [hPv_len, mod_succ_shift ni (s i.val) k, hk'_ni_eq, Nat.mod_eq_of_lt (by omega)]
            have hk'_next_P₀ : (k' + 1) % P₀.length = k' + 1 := by
              rw [hP₀_len, Nat.mod_eq_of_lt (by omega)]
            have hv_out : Pv.getD ((k + 1) % Pv.length) 0 = P₀.getD ((k' + 1) % P₀.length) 0 := by
              rw [hY₁_vert_eq i.val i.isLt ((k + 1) % Pv.length) hk1_lt]
              change (X₁.getD i.val []).getD ((((k + 1) % Pv.length) + s i.val) % ni) 0 = _
              rw [hk1_shift, hk'_next_P₀]
              by_cases hk'1 : k' + 1 < M.length
              · rw [hX₁_i_M (k' + 1) hk'1, hP₀_i_M (k' + 1) hk'1]
              · have hk'1_eq : k' + 1 = M.length := by omega
                rw [hk'1_eq, hP₀_i_A]
                have h := hX₁_i_G 0 (by omega)
                rw [Nat.add_zero, hPath_0, hG00] at h
                exact h
            have hbg_k : bgMap (i.val, k) = some (i.val, k') :=
              bgMap_i_lt k hk'_lt_M
            have hk_noninc : IsNonIncBgEdgeIdx Y₁ iY 1 i.val k := by
              rw [nonInc_i_iff k hk]
              change k' ≠ s i.val ∧ k' ≠ s i.val + 1 ∧ k' ≠ s i.val + 2
              omega
            by_cases hk'0 : k' = 0
            · have hk_in_s_val : (k_in + s i.val) % ni = ni - 1 := by
                rw [hk_in_shift, hk'0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              have hk₀_in_val : k₀_in = M.length + 1 := by
                dsimp only [k₀_in]
                rw [hk'0, hP₀_len, Nat.zero_add]
                have hsub : M.length + 2 - 1 = M.length + 1 := by omega
                rw [hsub, Nat.mod_eq_of_lt (by omega)]
              have hk_in_noninc : IsNonIncBgEdgeIdx Y₁ iY 1 i.val k_in := by
                rw [nonInc_i_iff k_in hk_in_lt, hk_in_s_val]
                omega
              have hv_in : Pv.getD k_in 0 = P₀.getD k₀_in 0 := by
                rw [hY₁_vert_eq i.val i.isLt k_in hk_in_lt]
                change (X₁.getD i.val []).getD ((k_in + s i.val) % ni) 0 = _
                rw [hk_in_s_val, hk₀_in_val, hP₀_i_C]
                have hni_last : ni - 1 = M.length + (path₁.length - 1) := by omega
                rw [hni_last, hX₁_i_G (path₁.length - 1) (by omega), hPath_last, hG0K]
              have hbg_in : bgMap (i.val, k_in) = some (i.val, k₀_in) := by
                rw [hk₀_in_val]
                exact bgMap_i_last k_in (by omega) hk_in_s_val
              exact ⟨hk_in_noninc, hk_noninc, hv_in, hv_out, hbg_in, hbg_k⟩
            · have hk_in_s_val : (k_in + s i.val) % ni = k' - 1 := by
                rw [hk_in_shift]
                have hsum : k' + ni - 1 = (k' - 1) + ni := by omega
                rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hk₀_in_val : k₀_in = k' - 1 := by
                dsimp only [k₀_in]
                have hsum : k' + P₀.length - 1 = (k' - 1) + P₀.length := by omega
                rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hk'1_lt_M : k' - 1 < M.length := by omega
              have hk_in_noninc : IsNonIncBgEdgeIdx Y₁ iY 1 i.val k_in := by
                rw [nonInc_i_iff k_in hk_in_lt, hk_in_s_val]
                omega
              have hv_in : Pv.getD k_in 0 = P₀.getD k₀_in 0 := by
                rw [hY₁_vert_eq i.val i.isLt k_in hk_in_lt]
                change (X₁.getD i.val []).getD ((k_in + s i.val) % ni) 0 = _
                rw [hk_in_s_val, hk₀_in_val, hX₁_i_M (k' - 1) hk'1_lt_M,
                  hP₀_i_M (k' - 1) hk'1_lt_M]
              have hbg_in : bgMap (i.val, k_in) = some (i.val, k₀_in) := by
                have hlt : (k_in + s i.val) % ni < M.length := hk_in_s_val.symm ▸ hk'1_lt_M
                rw [bgMap_i_lt k_in hlt, hk_in_s_val, hk₀_in_val]
              exact ⟨hk_in_noninc, hk_noninc, hv_in, hv_out, hbg_in, hbg_k⟩
        · have hP₀_eq : X₁.getD c [] = polys₀.getD c [] := hX₁_other_getD c hc hci
          have hk'_lt_P₀ : k' < (polys₀.getD c []).length := hP₀_eq ▸ hk'_lt
          refine ⟨k', hk'_lt_P₀, fun h => False.elim (hci h), ?_, ?_⟩
          · rw [hY₁_vert_eq c hc k hk, ← hP₀_eq]
          · intro _ _
            dsimp only
            set Pv := Y₁.getD c []
            set P₀ := polys₀.getD c []
            have hPv_nc : Pv.length = nc := hY₁_comp_len c hc
            have hP₀_nc : P₀.length = nc := hP₀_eq.symm ▸ rfl
            set k_in := (k + Pv.length - 1) % Pv.length
            set k₀_in := (k' + P₀.length - 1) % P₀.length
            have hk_in_lt : k_in < nc := by rw [← hPv_nc]; exact Nat.mod_lt _ (by omega)
            have hk_in_shift : (k_in + s c) % nc = k₀_in := by
              dsimp only [k_in, k₀_in]
              rw [hPv_nc, hP₀_nc]
              exact mod_pred_shift nc (s c) k (by omega)
            have hk1_lt : (k + 1) % Pv.length < nc := by
              rw [← hPv_nc]; exact Nat.mod_lt _ (by omega)
            have hk1_shift : (((k + 1) % Pv.length) + s c) % nc = (k' + 1) % P₀.length := by
              rw [hPv_nc, hP₀_nc]
              exact mod_succ_shift nc (s c) k
            have hciY : c ≠ iY.val := hiY.symm ▸ hci
            have hk_in_noninc : IsNonIncBgEdgeIdx Y₁ iY 1 c k_in := by
              refine ⟨hcY, hPv_nc.symm ▸ hk_in_lt, ?_, ?_, ?_⟩ <;>
                (intro heq; exact hciY (Prod.mk.inj heq).1)
            have hk_noninc : IsNonIncBgEdgeIdx Y₁ iY 1 c k := by
              refine ⟨hcY, hkY, ?_, ?_, ?_⟩ <;>
                (intro heq; exact hciY (Prod.mk.inj heq).1)
            refine ⟨hk_in_noninc, hk_noninc, ?_, ?_, ?_, ?_⟩
            · rw [hY₁_vert_eq c hc k_in hk_in_lt]
              change (X₁.getD c []).getD ((k_in + s c) % nc) 0 = _
              rw [hk_in_shift, hP₀_eq]
            · rw [hY₁_vert_eq c hc ((k + 1) % Pv.length) hk1_lt]
              change (X₁.getD c []).getD ((((k + 1) % Pv.length) + s c) % nc) 0 = _
              rw [hk1_shift, hP₀_eq]
            · rw [bgMap_ne c k_in hci]
              exact congrArg (fun x => some (c, x)) hk_in_shift
            · exact bgMap_ne c k hci

    
    · intro c k hNonInc
      have hcY : c < Y₁.length := hNonInc.1
      have hc : c < polys₀.length := hY₁_len ▸ hcY
      set nc := (X₁.getD c []).length
      have hnc3 : 3 ≤ nc := hX₁_comp_len3 c hc
      have hk : k < nc := by dsimp only [nc]; have := hNonInc.2.1; rwa [← hY₁_comp_len c hc]
      set k' := (k + s c) % nc
      have hk'_lt : k' < nc := Nat.mod_lt _ (by omega)
      by_cases hci : c ≠ i.val
      · have hbg : bgMap (c, k) = some (c, k') := bgMap_ne c k hci
        rw [hbg]
        dsimp only
        have hP₀_eq : X₁.getD c [] = polys₀.getD c [] := hX₁_other_getD c hc hci
        refine ⟨⟨hc, hP₀_eq ▸ hk'_lt, fun h => hci (Prod.mk.inj h).1⟩,
          fun _ h => hci (Prod.mk.inj h).1,
          fun _ h => hci (Prod.mk.inj h).1, ?_⟩
        rw [hY₁_edge_eq c hc k hk]
        change polyEdgeSeg2D X₁ c k' = polyEdgeSeg2D polys₀ c k'
        unfold polyEdgeSeg2D
        dsimp only
        rw [hP₀_eq]
      · have hci' : c = i.val := Classical.not_not.mp hci
        subst hci'
        have ⟨hm0, hm1, hm2⟩ := (nonInc_i_iff k hk).mp hNonInc
        change k' ≠ s i.val at hm0
        change k' ≠ s i.val + 1 at hm1
        change k' ≠ s i.val + 2 at hm2
        by_cases hk'_M : k' < M.length
        · have hbg : bgMap (i.val, k) = some (i.val, k') := bgMap_i_lt k hk'_M
          rw [hbg]
          dsimp only
          refine ⟨⟨i.isLt, by omega, by intro h; have := (Prod.mk.inj h).2; omega⟩,
            ?_, ?_, ?_⟩
          · intro hnil heq
            have hk'_eq : k' = M.length - 1 := (Prod.mk.inj heq).2
            have hpr0 : pre.length = 0 := by simp [hnil]
            omega
          · intro _ heq
            have hk'_eq : k' = M.length + 1 := (Prod.mk.inj heq).2
            omega
          · rw [hY₁_edge_eq i.val i.isLt k hk]
            change polyEdgeSeg2D X₁ i.val k' = polyEdgeSeg2D polys₀ i.val k'
            unfold polyEdgeSeg2D
            dsimp only
            have hmod_ni : (k' + 1) % ni = k' + 1 := Nat.mod_eq_of_lt (by omega)
            have hmod_P₀ : (k' + 1) % (polys₀.getD i.val []).length = k' + 1 :=
              Nat.mod_eq_of_lt (by omega)
            change segment ℝ (projXY ((X₁.getD i.val []).getD k' 0))
                (projXY ((X₁.getD i.val []).getD ((k' + 1) % ni) 0)) =
              segment ℝ (projXY ((polys₀.getD i.val []).getD k' 0))
                (projXY ((polys₀.getD i.val []).getD
                  ((k' + 1) % (polys₀.getD i.val []).length) 0))
            rw [hmod_ni, hmod_P₀, hX₁_i_M k' hk'_M, hP₀_i_M k' hk'_M]
            by_cases hk'1 : k' + 1 < M.length
            · rw [hX₁_i_M (k' + 1) hk'1, hP₀_i_M (k' + 1) hk'1]
            · have hk'1_eq : k' + 1 = M.length := by omega
              rw [hk'1_eq, hP₀_i_A]
              have h := hX₁_i_G 0 (by omega)
              rw [Nat.add_zero, hPath_0, hG00] at h
              rw [h]
        · by_cases hk'_last : k' = ni - 1
          · have hbg : bgMap (i.val, k) = some (i.val, M.length + 1) :=
              bgMap_i_last k hk'_M hk'_last
            rw [hbg]
            dsimp only
            refine ⟨⟨i.isLt, by omega, by intro h; have := (Prod.mk.inj h).2; omega⟩,
              ?_, ?_, ?_⟩
            · intro _ heq
              have := (Prod.mk.inj heq).2
              omega
            · intro hnil _
              have hsuf0 : suf.length = 0 := by simp [hnil]
              omega
            · rw [hY₁_edge_eq i.val i.isLt k hk]
              change polyEdgeSeg2D X₁ i.val k' = polyEdgeSeg2D polys₀ i.val (M.length + 1)
              unfold polyEdgeSeg2D
              dsimp only
              have hmod_ni : (k' + 1) % ni = 0 := by
                have hsum : k' + 1 = ni := by omega
                rw [hsum, Nat.mod_self]
              have hmod_P₀ : (M.length + 1 + 1) % (polys₀.getD i.val []).length = 0 := by
                rw [hP₀_i_len, Nat.mod_self]
              change segment ℝ (projXY ((X₁.getD i.val []).getD k' 0))
                  (projXY ((X₁.getD i.val []).getD ((k' + 1) % ni) 0)) =
                segment ℝ (projXY ((polys₀.getD i.val []).getD (M.length + 1) 0))
                  (projXY ((polys₀.getD i.val []).getD
                    ((M.length + 1 + 1) % (polys₀.getD i.val []).length) 0))
              rw [hmod_ni, hmod_P₀, hX₁_i_M 0 hM_len, hP₀_i_M 0 hM_len, hP₀_i_C]
              have hk'_eq : k' = M.length + (path₁.length - 1) := by omega
              rw [hk'_eq, hX₁_i_G (path₁.length - 1) (by omega), hPath_last, hG0K]
          · have hbg : bgMap (i.val, k) = none := bgMap_i_none k hk'_M hk'_last
            rw [hbg]
            dsimp only
            set r := k' - M.length
            have hk'_eq : k' = M.length + r := by omega
            have hr1_lt : r + 1 < path₁.length := by dsimp [r, nc] at *; omega
            have hr_lt : r < path₁.length := Nat.lt_of_succ_lt hr1_lt
            set p := path₁.getD r (0, 0)
            set q := path₁.getD (r + 1) (0, 0)
            have hp_mem : p ∈ path₁ := by
              dsimp only [p]
              rw [getD_eq_getElem path₁ (0, 0) r hr_lt]
              exact List.getElem_mem hr_lt
            have hq_mem : q ∈ path₁ := by
              dsimp only [q]
              rw [getD_eq_getElem path₁ (0, 0) (r + 1) hr1_lt]
              exact List.getElem_mem hr1_lt
            refine ⟨p, q, hPath_leK p hp_mem, hPath_leK q hq_mem, ?_, ?_⟩
            · have hr_cases : r + 1 < pre.length ∨ pre.length + 2 ≤ r := by omega
              rcases hr_cases with hr_lo | hr_hi
              · left
                have hq_lt := hpath₁_mono (r + 1) pre.length hr_lo (by omega)
                rw [hpL_idx] at hq_lt
                have hp_lt_q := (hPath_step r hr1_lt).1
                exact ⟨lt_trans hp_lt_q hq_lt, hq_lt⟩
              · right
                have hp_gt := hpath₁_mono (pre.length + 1) r (by omega) hr_lt
                rw [hpR_idx] at hp_gt
                have hp_lt_q := (hPath_step r hr1_lt).1
                exact ⟨hp_gt, lt_trans hp_gt hp_lt_q⟩
            · rw [hY₁_edge_eq i.val i.isLt k hk]
              change polyEdgeSeg2D X₁ i.val k' = _
              unfold polyEdgeSeg2D
              dsimp only
              have hmod_ni : (k' + 1) % ni = M.length + (r + 1) := by
                have hsum : k' + 1 = M.length + (r + 1) := by omega
                rw [hsum, Nat.mod_eq_of_lt (by omega)]
              change segment ℝ (projXY ((X₁.getD i.val []).getD k' 0))
                (projXY ((X₁.getD i.val []).getD ((k' + 1) % ni) 0)) = _
              rw [hmod_ni, hk'_eq, hX₁_i_G r hr_lt, hX₁_i_G (r + 1) hr1_lt]

    
    · intro c₁ k₁ c₂ k₂ p₀ hN₁ hN₂ hb₁ hb₂
      have hc₁ : c₁ < polys₀.length := hY₁_len ▸ hN₁.1
      have hc₂ : c₂ < polys₀.length := hY₁_len ▸ hN₂.1
      have hk₁ : k₁ < (X₁.getD c₁ []).length := (hY₁_comp_len c₁ hc₁) ▸ hN₁.2.1
      have hk₂ : k₂ < (X₁.getD c₂ []).length := (hY₁_comp_len c₂ hc₂) ▸ hN₂.2.1
      have hfst : ∀ c k, bgMap (c, k) = some p₀ → p₀.1 = c := by
        intro c k hb
        dsimp only [bgMap] at hb
        split_ifs at hb with h1 h2 h3
        · injection hb with h; rw [← h]
        · have h1' : c = i.val := Classical.not_not.mp h1; injection hb with h; rw [← h, h1']
        · have h1' : c = i.val := Classical.not_not.mp h1; injection hb with h; rw [← h, h1']
      have hc_eq : c₁ = c₂ := (hfst c₁ k₁ hb₁).symm.trans (hfst c₂ k₂ hb₂)
      subst hc_eq
      set nc := (X₁.getD c₁ []).length
      have hs_c : s c₁ < nc := hs_lt c₁ (hX₁_len.symm ▸ hc₁)
      have hk'_eq : (k₁ + s c₁) % nc = (k₂ + s c₁) % nc := by
        by_cases hci : c₁ ≠ i.val
        · rw [bgMap_ne c₁ k₁ hci] at hb₁
          rw [bgMap_ne c₁ k₂ hci] at hb₂
          have heq := hb₁.trans hb₂.symm
          injection heq with hp
          exact (Prod.mk.inj hp).2
        · have hci' : c₁ = i.val := Classical.not_not.mp hci
          subst hci'
          by_cases h1a : (k₁ + s i.val) % ni < M.length
          · rw [bgMap_i_lt k₁ h1a] at hb₁
            by_cases h2a : (k₂ + s i.val) % ni < M.length
            · rw [bgMap_i_lt k₂ h2a] at hb₂
              have heq := hb₁.trans hb₂.symm
              injection heq with hp
              exact (Prod.mk.inj hp).2
            · by_cases h2b : (k₂ + s i.val) % ni = ni - 1
              · rw [bgMap_i_last k₂ h2a h2b] at hb₂
                exfalso
                have heq := hb₁.trans hb₂.symm
                injection heq with hp
                have := (Prod.mk.inj hp).2
                omega
              · rw [bgMap_i_none k₂ h2a h2b] at hb₂
                cases hb₂
          · by_cases h1b : (k₁ + s i.val) % ni = ni - 1
            · rw [bgMap_i_last k₁ h1a h1b] at hb₁
              by_cases h2a : (k₂ + s i.val) % ni < M.length
              · rw [bgMap_i_lt k₂ h2a] at hb₂
                exfalso
                have heq := hb₁.trans hb₂.symm
                injection heq with hp
                have := (Prod.mk.inj hp).2
                omega
              · by_cases h2b : (k₂ + s i.val) % ni = ni - 1
                · exact h1b.trans h2b.symm
                · rw [bgMap_i_none k₂ h2a h2b] at hb₂
                  cases hb₂
            · rw [bgMap_i_none k₁ h1a h1b] at hb₁
              cases hb₁
      exact Prod.ext rfl (mod_shift_inj nc (s c₁) k₁ k₂ hs_c hk₁ hk₂ hk'_eq)

  
  
  
  have h_clear : ∀ (polys₀ : List (List R3)) (i : Fin polys₀.length) (M : List R3)
      (A B C : R3) (δ₀ : ℝ) (q_L q_M q_R : ℝ × ℝ),
      IsRegularPolygonalLink polys₀ →
      1 ≤ M.length →
      polys₀[i.val]'i.isLt = M ++ [A, C] →
      LocalRadiusSpec polys₀ i M.length (projXY B) δ₀ →
      ‖q_M - q_L‖ ≤ δ₀ →
      ‖q_R - q_M‖ ≤ δ₀ →
      ‖q_R - q_L‖ ≤ δ₀ →
      IsBgClearChord2D polys₀ i M.length (projXY B) q_L q_M →
      IsBgClearChord2D polys₀ i M.length (projXY B) q_M q_R →
      IsBgClearChord2D polys₀ i M.length (projXY B) q_L q_R →
      let T2D := triHull2D (q_L, q_M, q_R)
      (q_L = projXY A →
        (∀ c₀ < polys₀.length, ∀ k₀ < (polys₀.getD c₀ []).length,
          (c₀, k₀) ≠ (i.val, M.length) →
          projXY ((polys₀.getD c₀ []).getD k₀ 0) ∉ T2D) ∧
        (∀ c₀ k₀, IsBgEdgeIdx polys₀ i M.length c₀ k₀ →
          (c₀, k₀) ≠ (i.val, M.length - 1) →
          Disjoint (polyEdgeSeg2D polys₀ c₀ k₀) T2D)) ∧
      (q_R = projXY C →
        (∀ c₀ < polys₀.length, ∀ k₀ < (polys₀.getD c₀ []).length,
          (c₀, k₀) ≠ (i.val, M.length + 1) →
          projXY ((polys₀.getD c₀ []).getD k₀ 0) ∉ T2D) ∧
        (∀ c₀ k₀, IsBgEdgeIdx polys₀ i M.length c₀ k₀ →
          (c₀, k₀) ≠ (i.val, M.length + 1) →
          Disjoint (polyEdgeSeg2D polys₀ c₀ k₀) T2D)) ∧
      ((q_L = projXY B ∨ IsBgClearPt2D polys₀ i M.length (projXY B) q_L) →
       (q_M = projXY B ∨ IsBgClearPt2D polys₀ i M.length (projXY B) q_M) →
       (q_R = projXY B ∨ IsBgClearPt2D polys₀ i M.length (projXY B) q_R) →
        (∀ c₀ < polys₀.length, ∀ k₀ < (polys₀.getD c₀ []).length,
          let P₀ := polys₀.getD c₀ []
          let k₀_in := (k₀ + P₀.length - 1) % P₀.length
          projXY (P₀.getD k₀ 0) ∈ T2D →
          projXY (P₀.getD k₀ 0) ∈ triInt2D (q_L, q_M, q_R) ∧
          projXY (P₀.getD k₀_in 0) ∉ T2D ∧
          projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ∉ T2D ∧
          (∀ c_e k_e, IsBgEdgeIdx polys₀ i M.length c_e k_e →
            (c_e, k_e) ≠ (c₀, k₀_in) → (c_e, k_e) ≠ (c₀, k₀) →
            Disjoint (polyEdgeSeg2D polys₀ c_e k_e) T2D)) ∧
        (∀ c₁ k₁ c₂ k₂ c₃ k₃,
          IsBgEdgeIdx polys₀ i M.length c₁ k₁ →
          IsBgEdgeIdx polys₀ i M.length c₂ k₂ →
          IsBgEdgeIdx polys₀ i M.length c₃ k₃ →
          (c₁, k₁) ≠ (c₂, k₂) → (c₁, k₁) ≠ (c₃, k₃) → (c₂, k₂) ≠ (c₃, k₃) →
          ¬ ((polyEdgeSeg2D polys₀ c₁ k₁ ∩ T2D).Nonempty ∧
             (polyEdgeSeg2D polys₀ c₂ k₂ ∩ T2D).Nonempty ∧
             (polyEdgeSeg2D polys₀ c₃ k₃ ∩ T2D).Nonempty)) ∧
        (∀ c₁ k₁ c₂ k₂,
          IsBgEdgeIdx polys₀ i M.length c₁ k₁ →
          IsBgEdgeIdx polys₀ i M.length c₂ k₂ →
          (c₁, k₁) ≠ (c₂, k₂) →
          ∀ x₁₂ ∈ T2D,
            x₁₂ ∈ polyEdgeSeg2D polys₀ c₁ k₁ →
            x₁₂ ∈ polyEdgeSeg2D polys₀ c₂ k₂ →
            x₁₂ ∈ triInt2D (q_L, q_M, q_R))) := by
    intro polys₀ i M A B C δ₀ q_L q_M q_R
      hReg₀ hM_len hP₀_i hRad hML hRM hRL hChLM hChMR hChLR T2D
    rcases hReg₀ with ⟨⟨_, hSimple₀, _⟩, hNonVert₀, hVertAvoid₀, _⟩
    rcases hRad with ⟨hδ₀_pos, hRad_no3, hRad_vdist, hRad_vB, hRad_eB, hRad_ve, _⟩

    
    have hT_sub_vert : ∀ v ∈ ({q_L, q_M, q_R} : Set (ℝ × ℝ)),
        T2D ⊆ Metric.closedBall v δ₀ := by
      intro v hv
      apply convexHull_min _ (convex_closedBall v δ₀)
      intro u hu
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hu
      rcases hv with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl
      · simpa using hδ₀_pos.le
      · exact hML
      · exact hRL
      · rw [norm_sub_rev]; exact hML
      · simpa using hδ₀_pos.le
      · exact hRM
      · rw [norm_sub_rev]; exact hRL
      · rw [norm_sub_rev]; exact hRM
      · simpa using hδ₀_pos.le

    have hDiam : ∀ x ∈ T2D, ∀ y ∈ T2D, ‖x - y‖ ≤ δ₀ := by
      intro x hx y hy
      have h_sub : T2D ⊆ Metric.closedBall x δ₀ := by
        apply convexHull_min _ (convex_closedBall x δ₀)
        intro v hv
        have hx_ball := hT_sub_vert v hv hx
        rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball ⊢
        rwa [norm_sub_rev]
      have hy_ball := h_sub hy
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy_ball
      exact hy_ball

    have hqL_mem : q_L ∈ T2D :=
      subset_convexHull ℝ ({q_L, q_M, q_R} : Set (ℝ × ℝ)) (by simp)
    have hqM_mem : q_M ∈ T2D :=
      subset_convexHull ℝ ({q_L, q_M, q_R} : Set (ℝ × ℝ)) (by simp)
    have hqR_mem : q_R ∈ T2D :=
      subset_convexHull ℝ ({q_L, q_M, q_R} : Set (ℝ × ℝ)) (by simp)

    
    have getD_eq_getElem : ∀ {α : Type} (L : List α) (d : α) (k : ℕ) (hk : k < L.length),
        L.getD k d = L[k]'hk := by
      intro α L d k hk
      simp [List.getD, List.getElem?_eq_getElem hk]

    have plCurve_vert : ∀ (V : List R3) (k : ℕ) (hk : k < V.length),
        plCurve V (k : ℝ) = V[k]'hk := by
      intro V k hk
      have hV_ne : V.length ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV_ne)
      have hfl : Int.floor ((k : ℝ) / (V.length : ℝ)) = 0 := by
        rw [Int.floor_eq_zero_iff]
        exact ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
          (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hk)⟩
      unfold plCurve
      simp only [hV_ne, ↓reduceDIte]
      have hs : (k : ℝ) - (V.length : ℝ) * (Int.floor ((k : ℝ) / (V.length : ℝ)) : ℝ) = (k : ℝ) := by
        rw [hfl]; simp
      have hnat : (Int.floor (k : ℝ)).toNat = k := by simp
      have hmod : k % V.length = k := Nat.mod_eq_of_lt hk
      simp only [hs, hnat, hmod]
      simp

    have vert_proj_inj : ∀ c₁ < polys₀.length, ∀ k₁ < (polys₀.getD c₁ []).length,
        ∀ c₂ < polys₀.length, ∀ k₂ < (polys₀.getD c₂ []).length,
        (c₁, k₁) ≠ (c₂, k₂) →
        projXY ((polys₀.getD c₁ []).getD k₁ 0) ≠
          projXY ((polys₀.getD c₂ []).getD k₂ 0) := by
      intro c₁ hc₁ k₁ hk₁ c₂ hc₂ k₂ hk₂ hne heq
      rw [getD_eq_getElem polys₀ [] c₁ hc₁] at hk₁ heq
      rw [getD_eq_getElem polys₀ [] c₂ hc₂] at hk₂ heq
      rw [getD_eq_getElem _ 0 k₁ hk₁, getD_eq_getElem _ 0 k₂ hk₂] at heq
      have hs_mem : (k₂ : ℝ) ∈ Set.Ico (0 : ℝ) ((polys₀[c₂]'hc₂).length : ℝ) :=
        ⟨Nat.cast_nonneg k₂, Nat.cast_lt.mpr hk₂⟩
      rw [← plCurve_vert (polys₀[c₂]'hc₂) k₂ hk₂] at heq
      obtain ⟨hfin, hk_eq⟩ := hVertAvoid₀ ⟨c₁, hc₁⟩ ⟨k₁, hk₁⟩ ⟨c₂, hc₂⟩ (k₂ : ℝ) hs_mem heq
      have hc_eq : c₁ = c₂ := congrArg Fin.val hfin
      have hk_nat : k₂ = k₁ := Nat.cast_injective hk_eq
      exact hne (Prod.ext hc_eq hk_nat.symm)

    have seg_det_zero : ∀ (p₁ p₂ z : ℝ × ℝ), z ∈ segment ℝ p₁ p₂ →
        det2D (p₂ - p₁) (z - p₁) = 0 := by
      intro p₁ p₂ z hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, _, rfl⟩
      dsimp only [det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

    have hP₀_i_getD : polys₀.getD i.val [] = M ++ [A, C] := by
      rw [getD_eq_getElem polys₀ [] i.val i.isLt, hP₀_i]
    have hP₀_i_len : (polys₀.getD i.val []).length = M.length + 2 := by
      rw [hP₀_i_getD]; simp
    have hP₀_A : (polys₀.getD i.val []).getD M.length 0 = A := by
      rw [hP₀_i_getD, getD_eq_getElem _ 0 M.length (by simp)]; simp
    have hP₀_C : (polys₀.getD i.val []).getD (M.length + 1) 0 = C := by
      rw [hP₀_i_getD, getD_eq_getElem _ 0 (M.length + 1) (by simp),
          List.getElem_append_right (Nat.le_succ M.length)]
      simp

    refine ⟨?_, ?_, ?_⟩
    
    · intro hqL_A
      have ha_mem : projXY A ∈ T2D := hqL_A ▸ hqL_mem
      constructor
      · intro c₀ hc₀ k₀ hk₀ hne hv_T
        have hv_ne : projXY ((polys₀.getD c₀ []).getD k₀ 0) ≠ projXY A := by
          have h := vert_proj_inj c₀ hc₀ k₀ hk₀ i.val i.isLt M.length (by omega) hne
          rwa [hP₀_A] at h
        have hv_bg : IsBgVertOrB2D polys₀ (projXY B) (projXY ((polys₀.getD c₀ []).getD k₀ 0)) :=
          Or.inr ⟨c₀, hc₀, k₀, hk₀, rfl⟩
        have ha_bg : IsBgVertOrB2D polys₀ (projXY B) (projXY A) :=
          Or.inr ⟨i.val, i.isLt, M.length, by omega, congrArg projXY hP₀_A.symm⟩
        have hgt := hRad_vdist _ _ hv_bg ha_bg hv_ne
        have hle := hDiam _ hv_T _ ha_mem
        linarith
      · intro c₀ k₀ hBg hne_prev
        rw [Set.disjoint_left]
        intro q hq_seg hq_T
        have h_noninc : ¬ (i.val = c₀ ∧
            (M.length = k₀ ∨ M.length = (k₀ + 1) % (polys₀.getD c₀ []).length)) := by
          rintro ⟨rfl, rfl | hm_eq⟩
          · exact hBg.2.2 rfl
          · have hk₀_lt : k₀ < M.length + 2 := hP₀_i_len ▸ hBg.2.1
            have hk₀_ne_m : k₀ ≠ M.length := fun h => hBg.2.2 (Prod.ext rfl h)
            have hk₀_ne_prev : k₀ ≠ M.length - 1 := fun h => hne_prev (Prod.ext rfl h)
            rw [hP₀_i_len] at hm_eq
            by_cases hk₀_last : k₀ = M.length + 1
            · rw [hk₀_last, Nat.mod_self] at hm_eq
              omega
            · have hk₀1_lt : k₀ + 1 < M.length + 2 := by omega
              rw [Nat.mod_eq_of_lt hk₀1_lt] at hm_eq
              omega
        have hgt := hRad_ve i.val i.isLt M.length (by omega) c₀ k₀ hBg h_noninc q hq_seg
        rw [hP₀_A] at hgt
        have hle := hDiam q hq_T (projXY A) ha_mem
        linarith

    
    · intro hqR_C
      have hc_mem : projXY C ∈ T2D := hqR_C ▸ hqR_mem
      constructor
      · intro c₀ hc₀ k₀ hk₀ hne hv_T
        have hv_ne : projXY ((polys₀.getD c₀ []).getD k₀ 0) ≠ projXY C := by
          have h := vert_proj_inj c₀ hc₀ k₀ hk₀ i.val i.isLt (M.length + 1) (by omega) hne
          rwa [hP₀_C] at h
        have hv_bg : IsBgVertOrB2D polys₀ (projXY B) (projXY ((polys₀.getD c₀ []).getD k₀ 0)) :=
          Or.inr ⟨c₀, hc₀, k₀, hk₀, rfl⟩
        have hc_bg : IsBgVertOrB2D polys₀ (projXY B) (projXY C) :=
          Or.inr ⟨i.val, i.isLt, M.length + 1, by omega, congrArg projXY hP₀_C.symm⟩
        have hgt := hRad_vdist _ _ hv_bg hc_bg hv_ne
        have hle := hDiam _ hv_T _ hc_mem
        linarith
      · intro c₀ k₀ hBg hne_next
        rw [Set.disjoint_left]
        intro q hq_seg hq_T
        have h_noninc : ¬ (i.val = c₀ ∧
            (M.length + 1 = k₀ ∨ M.length + 1 = (k₀ + 1) % (polys₀.getD c₀ []).length)) := by
          rintro ⟨rfl, rfl | hm_eq⟩
          · exact hne_next rfl
          · have hk₀_lt : k₀ < M.length + 2 := hP₀_i_len ▸ hBg.2.1
            have hk₀_ne_m : k₀ ≠ M.length := fun h => hBg.2.2 (Prod.ext rfl h)
            have hk₀_ne_m1 : k₀ ≠ M.length + 1 := fun h => hne_next (Prod.ext rfl h)
            have hk₀1_lt : k₀ + 1 < M.length + 2 := by omega
            rw [hP₀_i_len, Nat.mod_eq_of_lt hk₀1_lt] at hm_eq
            omega
        have hgt := hRad_ve i.val i.isLt (M.length + 1) (by omega) c₀ k₀ hBg h_noninc q hq_seg
        rw [hP₀_C] at hgt
        have hle := hDiam q hq_T (projXY C) hc_mem
        linarith

    
    · intro hClrL hClrM hClrR
      refine ⟨?_, ?_, ?_⟩
      
      · intro c₀ hc₀ k₀ hk₀
        dsimp only
        set P₀ := polys₀.getD c₀ []
        set k₀_in := (k₀ + P₀.length - 1) % P₀.length
        set v_pt := projXY (P₀.getD k₀ 0)
        intro hv_T
        have hP₀_eq : P₀ = polys₀[c₀]'hc₀ := getD_eq_getElem polys₀ [] c₀ hc₀
        have hP₀_len3 : 3 ≤ P₀.length := by
          rw [hP₀_eq]
          exact (hSimple₀ _ (List.getElem_mem hc₀)).1
        have hv_bg : IsBgVertOrB2D polys₀ (projXY B) v_pt :=
          Or.inr ⟨c₀, hc₀, k₀, hk₀, rfl⟩
        have hv_ne_vert : ∀ q_s ∈ ({q_L, q_M, q_R} : Set (ℝ × ℝ)),
            (q_s = projXY B ∨ IsBgClearPt2D polys₀ i M.length (projXY B) q_s) →
            v_pt ≠ q_s := by
          intro q_s hqs_set hqs_clr heq
          have hqs_T : q_s ∈ T2D := subset_convexHull ℝ ({q_L, q_M, q_R} : Set (ℝ × ℝ)) hqs_set
          rcases hqs_clr with rfl | hclr
          · have hgt := hRad_vB c₀ hc₀ k₀ hk₀
            have hle := hDiam v_pt hv_T (projXY B) hqs_T
            linarith
          · rw [← heq] at hclr
            exact hclr.1 hv_bg
        have hv_ne_L : v_pt ≠ q_L := hv_ne_vert q_L (by simp) hClrL
        have hv_ne_M : v_pt ≠ q_M := hv_ne_vert q_M (by simp) hClrM
        have hv_ne_R : v_pt ≠ q_R := hv_ne_vert q_R (by simp) hClrR
        have hv_int : v_pt ∈ triInt2D (q_L, q_M, q_R) := by
          refine ⟨hv_T, ?_⟩
          unfold triEdges2D
          rintro ((hsegLM | hsegMR) | hsegRL)
          · exact hChLM.2.1 v_pt hv_bg hv_ne_L hv_ne_M (seg_det_zero q_L q_M v_pt hsegLM)
          · exact hChMR.2.1 v_pt hv_bg hv_ne_M hv_ne_R (seg_det_zero q_M q_R v_pt hsegMR)
          · rw [segment_symm ℝ q_R q_L] at hsegRL
            exact hChLR.2.1 v_pt hv_bg hv_ne_L hv_ne_R (seg_det_zero q_L q_R v_pt hsegRL)
        have hk₀_in_lt : k₀_in < P₀.length := Nat.mod_lt _ (by omega)
        have hk₀_in_succ : (k₀_in + 1) % P₀.length = k₀ := by
          by_cases hk0 : k₀ = 0
          · have hk₀_in_eq : k₀_in = P₀.length - 1 := by
              dsimp only [k₀_in]
              rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [hk₀_in_eq]
            have hsum : P₀.length - 1 + 1 = P₀.length := by omega
            rw [hsum, Nat.mod_self, hk0]
          · have hk₀_in_eq : k₀_in = k₀ - 1 := by
              dsimp only [k₀_in]
              have hsum : k₀ + P₀.length - 1 = (k₀ - 1) + P₀.length := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hk₀_in_eq]
            have hsum2 : k₀ - 1 + 1 = k₀ := by omega
            rw [hsum2, Nat.mod_eq_of_lt hk₀]
        have hu_in_ne : projXY (P₀.getD k₀_in 0) ≠ v_pt := by
          dsimp only [v_pt]
          rw [getD_eq_getElem P₀ 0 k₀_in hk₀_in_lt, getD_eq_getElem P₀ 0 k₀ hk₀]
          have hnv := hNonVert₀ P₀ (hP₀_eq ▸ List.getElem_mem hc₀) ⟨k₀_in, hk₀_in_lt⟩
          dsimp only at hnv
          intro heq
          apply hnv
          symm
          simpa [hk₀_in_succ] using heq
        have hk₀_out_lt : (k₀ + 1) % P₀.length < P₀.length := Nat.mod_lt _ (by omega)
        have hu_out_ne : projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ≠ v_pt := by
          dsimp only [v_pt]
          rw [getD_eq_getElem P₀ 0 _ hk₀_out_lt, getD_eq_getElem P₀ 0 k₀ hk₀]
          exact hNonVert₀ P₀ (hP₀_eq ▸ List.getElem_mem hc₀) ⟨k₀, hk₀⟩
        have hu_in_out : projXY (P₀.getD k₀_in 0) ∉ T2D := by
          intro h_in_T
          have hu_bg : IsBgVertOrB2D polys₀ (projXY B) (projXY (P₀.getD k₀_in 0)) :=
            Or.inr ⟨c₀, hc₀, k₀_in, hk₀_in_lt, rfl⟩
          have hgt := hRad_vdist _ _ hu_bg hv_bg hu_in_ne
          have hle := hDiam _ h_in_T v_pt hv_T
          linarith
        have hu_out_out : projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ∉ T2D := by
          intro h_out_T
          have hu_bg : IsBgVertOrB2D polys₀ (projXY B)
              (projXY (P₀.getD ((k₀ + 1) % P₀.length) 0)) :=
            Or.inr ⟨c₀, hc₀, (k₀ + 1) % P₀.length, hk₀_out_lt, rfl⟩
          have hgt := hRad_vdist _ _ hu_bg hv_bg hu_out_ne
          have hle := hDiam _ h_out_T v_pt hv_T
          linarith
        refine ⟨hv_int, hu_in_out, hu_out_out, ?_⟩
        intro c_e k_e hBg_e hne_in hne_out
        rw [Set.disjoint_left]
        intro q hq_seg hq_T
        have h_noninc : ¬ (c₀ = c_e ∧
            (k₀ = k_e ∨ k₀ = (k_e + 1) % (polys₀.getD c_e []).length)) := by
          rintro ⟨rfl, rfl | hk_mod⟩
          · exact hne_out rfl
          · apply hne_in
            congr 1
            have hke_lt : k_e < P₀.length := hBg_e.2.1
            symm
            dsimp only [k₀_in]
            by_cases hke_last : k_e + 1 = P₀.length
            · rw [hke_last, Nat.mod_self] at hk_mod
              rw [hk_mod, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
              omega
            · have hke1_lt : k_e + 1 < P₀.length := by omega
              rw [Nat.mod_eq_of_lt hke1_lt] at hk_mod
              have hsum : k₀ + P₀.length - 1 = k_e + P₀.length := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hke_lt]
        have hgt := hRad_ve c₀ hc₀ k₀ hk₀ c_e k_e hBg_e h_noninc q hq_seg
        have hle := hDiam q hq_T v_pt hv_T
        linarith

      
      · intro c₁ k₁ c₂ k₂ c₃ k₃ hB₁ hB₂ hB₃ h12 h13 h23
        rintro ⟨⟨p₁, hp₁_E, hp₁_T⟩, ⟨p₂, hp₂_E, hp₂_T⟩, ⟨p₃, hp₃_E, hp₃_T⟩⟩
        have hgt := hRad_no3 c₁ k₁ c₂ k₂ c₃ k₃ hB₁ hB₂ hB₃ h12 h13 h23
          p₁ hp₁_E p₂ hp₂_E p₃ hp₃_E
        have hle1 := hDiam p₁ hp₁_T p₂ hp₂_T
        have hle2 := hDiam p₂ hp₂_T p₃ hp₃_T
        linarith

      
      · intro c₁ k₁ c₂ k₂ hB₁ hB₂ hne x₁₂ hx_T hx_E₁ hx_E₂
        have hx_ne_vert : ∀ q_s : ℝ × ℝ,
            (q_s = projXY B ∨ IsBgClearPt2D polys₀ i M.length (projXY B) q_s) →
            x₁₂ ≠ q_s := by
          intro q_s hqs_clr heq
          rcases hqs_clr with rfl | hclr
          · have hgt := hRad_eB c₁ k₁ hB₁ x₁₂ hx_E₁
            rw [heq, sub_self, norm_zero] at hgt
            linarith
          · have hdet_ne := hclr.2 c₁ k₁ hB₁
            dsimp only at hdet_ne
            rw [← heq] at hdet_ne
            exact hdet_ne (seg_det_zero _ _ x₁₂ hx_E₁)
        have hx_ne_L : x₁₂ ≠ q_L := hx_ne_vert q_L hClrL
        have hx_ne_M : x₁₂ ≠ q_M := hx_ne_vert q_M hClrM
        have hx_ne_R : x₁₂ ≠ q_R := hx_ne_vert q_R hClrR
        refine ⟨hx_T, ?_⟩
        unfold triEdges2D
        rintro ((hsegLM | hsegMR) | hsegRL)
        · exact hChLM.2.2.2 c₁ k₁ c₂ k₂ hB₁ hB₂ hne x₁₂ hx_E₁ hx_E₂ hx_ne_L hx_ne_M
            (seg_det_zero q_L q_M x₁₂ hsegLM)
        · exact hChMR.2.2.2 c₁ k₁ c₂ k₂ hB₁ hB₂ hne x₁₂ hx_E₁ hx_E₂ hx_ne_M hx_ne_R
            (seg_det_zero q_M q_R x₁₂ hsegMR)
        · rw [segment_symm ℝ q_R q_L] at hsegRL
          exact hChLR.2.2.2 c₁ k₁ c₂ k₂ hB₁ hB₂ hne x₁₂ hx_E₁ hx_E₂ hx_ne_L hx_ne_R
            (seg_det_zero q_L q_R x₁₂ hsegRL)

  
  
  
  intro polys₀ i M A B C K δ₀ G pre suf p_L p_M p_R s Y₁ Y₂ iY
    hReg₀ hM_len hP₀_i hDet hRad hGrid hPath hpM_le hfM hfR hSub
    X₁ PrefAll Pref W_prev Suf hY₁ hs_i hs_lt hiY hCom

  set P_L : R3 := G p_L.1 p_L.2
  set P_M : R3 := G p_M.1 p_M.2
  set P_R : R3 := G p_R.1 p_R.2
  set q_L : ℝ × ℝ := projXY P_L
  set q_M : ℝ × ℝ := projXY P_M
  set q_R : ℝ × ℝ := projXY P_R
  set T2D : Set (ℝ × ℝ) := triHull2D (q_L, q_M, q_R)
  set Φ : ℝ × ℝ → ℝ := gridPhi2D K (projXY A) (projXY B) (projXY C)

  rcases hGrid with ⟨hK_ge3, hG00, hGK0, hG0K, hG_pt, _, _⟩
  rcases hSub with ⟨hDetSub, hSideML, hSideRM, hSideRL, hChLM, hChMR, hChLR⟩

  have hLen3 : ∀ P ∈ polys₀, 3 ≤ P.length :=
    fun P hP => (hReg₀.1.2.1 P hP).1

  obtain ⟨hY₁_len, hpL_le, hpR_le, hPre_iff, hSuf_iff, hNotBoth,
    hEdge0_nil, hEdge0_ne, hEdge2_nil, hEdge2_ne,
    ⟨bgMap, hVertSync, hEdgeSync, hBgInj⟩⟩ :=
    h_sync polys₀ i M A B C K G pre suf p_L p_R s Y₁ iY
      hLen3 hM_len hK_ge3 hP₀_i hG00 hG0K hPath hfR
      hY₁ hs_i hs_lt hiY

  
  have phi_lt_of_f_lt : ∀ p q : ℕ × ℕ,
      p.1 + p.2 ≤ K → q.1 + q.2 ≤ K → p.1 + 2 * p.2 < q.1 + 2 * q.2 →
      Φ (projXY (G p.1 p.2)) < Φ (projXY (G q.1 q.2)) := by
    intro p q hp_le hq_le hf_lt
    have hp_phi := (hG_pt p.1 p.2 hp_le).2.2
    have hq_phi := (hG_pt q.1 q.2 hq_le).2.2
    have hf_step : ((p.1 + 2 * p.2 : ℕ) : ℝ) + 1 ≤ ((q.1 + 2 * q.2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hf_lt)
    rw [abs_lt] at hp_phi hq_phi
    dsimp only [Φ] at *
    linarith

  have hΦ_LM : Φ q_L < Φ q_M := phi_lt_of_f_lt p_L p_M hpL_le hpM_le (by omega)
  have hΦ_MR : Φ q_M < Φ q_R := phi_lt_of_f_lt p_M p_R hpM_le hpR_le (by omega)

  obtain ⟨hPhiOut_raw, hSegL, hSegR, hSegDisj⟩ :=
    h2d_phi K (projXY A) (projXY B) (projXY C) q_L q_M q_R hΦ_LM hΦ_MR

  have hPhiOut : ∀ p : ℕ × ℕ, p.1 + p.2 ≤ K →
      (p.1 + 2 * p.2 < p_L.1 + 2 * p_L.2 ∨ p_R.1 + 2 * p_R.2 < p.1 + 2 * p.2) →
      projXY (G p.1 p.2) ∉ T2D := by
    intro p hp_le hf_out
    apply hPhiOut_raw (projXY (G p.1 p.2))
    rcases hf_out with hlo | hhi
    · exact Or.inl (phi_lt_of_f_lt p p_L hp_le hpL_le hlo)
    · exact Or.inr (phi_lt_of_f_lt p_R p hpR_le hp_le hhi)

  have hPrev_ne : pre ≠ [] → polyEdgeSeg2D Y₁ iY.val 0 ∩ T2D = {q_L} := by
    intro hne
    obtain ⟨p_prev, hp_le, hf_lt, heq_seg⟩ := hEdge0_ne hne
    rw [heq_seg]
    exact hSegL (projXY (G p_prev.1 p_prev.2)) (phi_lt_of_f_lt p_prev p_L hp_le hpL_le hf_lt)

  have hNext_ne : suf ≠ [] → polyEdgeSeg2D Y₁ iY.val 2 ∩ T2D = {q_R} := by
    intro hne
    obtain ⟨p_next, hp_le, hf_lt, heq_seg⟩ := hEdge2_ne hne
    rw [heq_seg]
    exact hSegR (projXY (G p_next.1 p_next.2)) (phi_lt_of_f_lt p_R p_next hpR_le hp_le hf_lt)

  have hNoneDisj : ∀ c k, IsNonIncBgEdgeIdx Y₁ iY 1 c k →
      bgMap (c, k) = none → Disjoint (polyEdgeSeg2D Y₁ c k) T2D := by
    intro c k hNonInc hnone
    have hsync := hEdgeSync c k hNonInc
    rw [hnone] at hsync
    dsimp only at hsync
    rcases hsync with ⟨p, q, hp_le, hq_le, h_sides, heq_seg⟩
    rw [heq_seg]
    apply hSegDisj (projXY (G p.1 p.2)) (projXY (G q.1 q.2))
    rcases h_sides with ⟨hp_lo, hq_lo⟩ | ⟨hp_hi, hq_hi⟩
    · exact Or.inl ⟨phi_lt_of_f_lt p p_L hp_le hpL_le hp_lo,
        phi_lt_of_f_lt q p_L hq_le hpL_le hq_lo⟩
    · exact Or.inr ⟨phi_lt_of_f_lt p_R p hpR_le hp_le hp_hi,
        phi_lt_of_f_lt p_R q hpR_le hq_le hq_hi⟩

  obtain ⟨hCornerA, hCornerC, hIntClear⟩ :=
    h_clear polys₀ i M A B C δ₀ q_L q_M q_R
      hReg₀ hM_len hP₀_i hRad hSideML hSideRM hSideRL hChLM hChMR hChLR

  have hP₀_i_getD : polys₀.getD i.val [] = M ++ [A, C] := by
    simp [List.getD, hP₀_i]
  have hP₀_i_len : (polys₀.getD i.val []).length = M.length + 2 := by
    rw [hP₀_i_getD]; simp
  have hP₀_A : (polys₀.getD i.val []).getD M.length 0 = A := by
    rw [hP₀_i_getD, List.getD, List.getElem?_eq_getElem (by simp)]; simp
  have hP₀_C : (polys₀.getD i.val []).getD (M.length + 1) 0 = C := by
    rw [hP₀_i_getD, List.getD, List.getElem?_eq_getElem (by simp)]
    simp only [Option.getD_some]
    rw [List.getElem_append_right (Nat.le_succ M.length)]
    simp

  
  have mk_preserving_of_disj :
      polyEdgeSeg2D Y₁ iY.val 0 ∩ T2D = {q_L} →
      polyEdgeSeg2D Y₁ iY.val 2 ∩ T2D = {q_R} →
      (∀ c < Y₁.length, ∀ k < (Y₁.getD c []).length,
        (c, k) ≠ (iY.val, 1) → (c, k) ≠ (iY.val, 2) →
        projXY ((Y₁.getD c []).getD k 0) ∉ T2D) →
      (∀ c k, IsNonIncBgEdgeIdx Y₁ iY 1 c k → Disjoint (polyEdgeSeg2D Y₁ c k) T2D) →
      AtomicRegularStep Y₁ Y₂ := by
    intro hPrev hNext hNoVert hBgDisj
    refine AtomicRegularStep.preservingTri iY [W_prev] P_L P_M P_R (Suf ++ Pref)
      hCom hPrev hNext (Or.inl ⟨hNoVert, ?_, ?_⟩)
    · intro c k hBg hNonempty
      exact False.elim ((Set.not_disjoint_iff_nonempty_inter.mpr hNonempty) (hBgDisj c k hBg))
    · intro c₁ k₁ _ _ hBg₁ _ _
      exact Disjoint.mono_left (Set.inter_subset_left)
        (Disjoint.mono_right (Set.inter_subset_right) (hBgDisj c₁ k₁ hBg₁))

  
  by_cases hPre : pre = []
  · 
    
    
    left
    have hpL0 : p_L = (0, 0) := hPre_iff.mp hPre
    have hSuf_ne : suf ≠ [] := fun hSuf => hNotBoth ⟨hpL0, hSuf_iff.mp hSuf⟩
    have hPL_A : P_L = A := by dsimp only [P_L]; rw [hpL0, hG00]
    have hqL_A : q_L = projXY A := congrArg projXY hPL_A
    obtain ⟨hVertOutA, hEdgeDisjA⟩ := hCornerA hqL_A
    have hNext : polyEdgeSeg2D Y₁ iY.val 2 ∩ T2D = {q_R} := hNext_ne hSuf_ne

    have hBgDisj : ∀ c k, IsNonIncBgEdgeIdx Y₁ iY 1 c k →
        Disjoint (polyEdgeSeg2D Y₁ c k) T2D := by
      intro c k hNonInc
      cases hbg : bgMap (c, k) with
      | none => exact hNoneDisj c k hNonInc hbg
      | some p₀ =>
          have hs := hEdgeSync c k hNonInc
          rw [hbg] at hs
          obtain ⟨hBg₀, hne_prev, _, heq_seg⟩ := hs
          rw [heq_seg]
          exact hEdgeDisjA p₀.1 p₀.2 hBg₀ (hne_prev hPre)

    have hNoVert : ∀ c < Y₁.length, ∀ k < (Y₁.getD c []).length,
        (c, k) ≠ (iY.val, 1) → (c, k) ≠ (iY.val, 2) →
        projXY ((Y₁.getD c []).getD k 0) ∉ T2D := by
      intro c hcY k hkY hne1 hne2
      rcases hVertSync c hcY k hkY hne1 hne2 with ⟨p, hp_le, hf_out, hv_eq⟩ |
          ⟨k₀, hk₀, hk₀_M, hv_eq, _⟩
      · rw [hv_eq]
        exact hPhiOut p hp_le hf_out
      · rw [hv_eq]
        have hc₀ : c < polys₀.length := hY₁_len ▸ hcY
        have hne_A : (c, k₀) ≠ (i.val, M.length) := by
          rintro ⟨rfl, rfl⟩
          exact Nat.lt_irrefl M.length (hk₀_M rfl)
        exact hVertOutA c hc₀ k₀ hk₀ hne_A

    obtain ⟨hv0_eq, hseg0_eq⟩ := hEdge0_nil hPre
    set u_A : ℝ × ℝ := projXY ((polys₀.getD i.val []).getD (M.length - 1) 0)
    have hu_A_out : u_A ∉ T2D :=
      hVertOutA i.val i.isLt (M.length - 1) (by omega)
        (by intro h; have := (Prod.mk.inj h).2; omega)
    have hY_v0_out : projXY ((Y₁[iY.val]'iY.isLt).getD 0 0) ∉ T2D := by
      rw [hv0_eq]; exact hu_A_out

    
    have hfL0 : p_L.1 + 2 * p_L.2 = 0 := by rw [hpL0]; rfl
    have hClrM : IsBgClearPt2D polys₀ i M.length (projXY B) q_M :=
      (hG_pt p_M.1 p_M.2 hpM_le).2.1
        (by rintro h; injection h with h1 h2; omega)
        (by rintro h; injection h with h1 h2; omega)
        (by rintro h; injection h with h1 h2; omega)
    have hClrR : IsBgClearPt2D polys₀ i M.length (projXY B) q_R :=
      (hG_pt p_R.1 p_R.2 hpR_le).2.1
        (by rintro h; injection h with h1 h2; omega)
        (by rintro h; injection h with h1 h2; omega)
        (by rintro h; injection h with h1 h2; omega)
    have hBg_prev : IsBgEdgeIdx polys₀ i M.length i.val (M.length - 1) :=
      ⟨i.isLt, by omega, by intro h; have := (Prod.mk.inj h).2; omega⟩
    have hmod_prev : (M.length - 1 + 1) % (polys₀.getD i.val []).length = M.length := by
      have hsum : M.length - 1 + 1 = M.length := by omega
      rw [hsum, hP₀_i_len, Nat.mod_eq_of_lt (by omega)]
    have hdet_uM : det2D (q_L - u_A) (q_M - u_A) ≠ 0 := by
      have h := hClrM.2 i.val (M.length - 1) hBg_prev
      dsimp only at h
      rwa [hmod_prev, hP₀_A, ← hqL_A] at h
    have hdet_uR : det2D (q_L - u_A) (q_R - u_A) ≠ 0 := by
      have h := hClrR.2 i.val (M.length - 1) hBg_prev
      dsimp only at h
      rwa [hmod_prev, hP₀_A, ← hqL_A] at h

    have hDet2D_sub : det2D (q_M - q_L) (q_R - q_L) ≠ 0 := hDetSub
    rcases h2d_exit q_L q_M q_R u_A hDet2D_sub hu_A_out hdet_uM hdet_uR with hHit0 | hExit0
    · have hPrev : polyEdgeSeg2D Y₁ iY.val 0 ∩ T2D = {q_L} := by
        rwa [hseg0_eq, ← hqL_A]
      exact mk_preserving_of_disj hPrev hNext hNoVert hBgDisj
    · refine AtomicRegularStep.r1Tri iY [W_prev] P_L P_M P_R (Suf ++ Pref)
        hCom hBgDisj (Or.inl ⟨hNext, hY_v0_out, ?_⟩)
      dsimp only [List.length_singleton, Nat.sub_self]
      rwa [hseg0_eq, ← hqL_A]

  · by_cases hSuf : suf = []
    · 
      
      
      left
      have hpRK : p_R = (0, K) := hSuf_iff.mp hSuf
      have hPR_C : P_R = C := by dsimp only [P_R]; rw [hpRK, hG0K]
      have hqR_C : q_R = projXY C := congrArg projXY hPR_C
      obtain ⟨hVertOutC, hEdgeDisjC⟩ := hCornerC hqR_C
      have hPrev : polyEdgeSeg2D Y₁ iY.val 0 ∩ T2D = {q_L} := hPrev_ne hPre

      have hBgDisj : ∀ c k, IsNonIncBgEdgeIdx Y₁ iY 1 c k →
          Disjoint (polyEdgeSeg2D Y₁ c k) T2D := by
        intro c k hNonInc
        cases hbg : bgMap (c, k) with
        | none => exact hNoneDisj c k hNonInc hbg
        | some p₀ =>
            have hs := hEdgeSync c k hNonInc
            rw [hbg] at hs
            obtain ⟨hBg₀, _, hne_next, heq_seg⟩ := hs
            rw [heq_seg]
            exact hEdgeDisjC p₀.1 p₀.2 hBg₀ (hne_next hSuf)

      have hNoVert : ∀ c < Y₁.length, ∀ k < (Y₁.getD c []).length,
          (c, k) ≠ (iY.val, 1) → (c, k) ≠ (iY.val, 2) →
          projXY ((Y₁.getD c []).getD k 0) ∉ T2D := by
        intro c hcY k hkY hne1 hne2
        rcases hVertSync c hcY k hkY hne1 hne2 with ⟨p, hp_le, hf_out, hv_eq⟩ |
            ⟨k₀, hk₀, hk₀_M, hv_eq, _⟩
        · rw [hv_eq]
          exact hPhiOut p hp_le hf_out
        · rw [hv_eq]
          have hc₀ : c < polys₀.length := hY₁_len ▸ hcY
          have hne_C : (c, k₀) ≠ (i.val, M.length + 1) := by
            rintro ⟨rfl, rfl⟩
            have := hk₀_M rfl
            omega
          exact hVertOutC c hc₀ k₀ hk₀ hne_C

      obtain ⟨hv3_eq, hseg2_eq⟩ := hEdge2_nil hSuf
      set w_C : ℝ × ℝ := projXY ((polys₀.getD i.val []).getD 0 0)
      have hw_C_out : w_C ∉ T2D :=
        hVertOutC i.val i.isLt 0 (by omega)
          (by intro h; have := (Prod.mk.inj h).2; omega)
      have hY_v3_out :
          projXY ((Y₁[iY.val]'iY.isLt).getD (3 % (Y₁[iY.val]'iY.isLt).length) 0) ∉ T2D := by
        rw [hv3_eq]; exact hw_C_out

      
      have hfRK : p_R.1 + 2 * p_R.2 = 2 * K := by rw [hpRK]; omega
      have hClrL : IsBgClearPt2D polys₀ i M.length (projXY B) q_L :=
        (hG_pt p_L.1 p_L.2 hpL_le).2.1
          (by rintro h; injection h with h1 h2; omega)
          (by rintro h; injection h with h1 h2; omega)
          (by rintro h; injection h with h1 h2; omega)
      have hClrM : IsBgClearPt2D polys₀ i M.length (projXY B) q_M :=
        (hG_pt p_M.1 p_M.2 hpM_le).2.1
          (by rintro h; injection h with h1 h2; omega)
          (by rintro h; injection h with h1 h2; omega)
          (by rintro h; injection h with h1 h2; omega)
      have hBg_next : IsBgEdgeIdx polys₀ i M.length i.val (M.length + 1) :=
        ⟨i.isLt, by omega, by intro h; have := (Prod.mk.inj h).2; omega⟩
      have hmod_next : (M.length + 1 + 1) % (polys₀.getD i.val []).length = 0 := by
        rw [hP₀_i_len, Nat.mod_self]
      have hdet_wL : det2D (q_R - w_C) (q_L - w_C) ≠ 0 := by
        have h := hClrL.2 i.val (M.length + 1) hBg_next
        dsimp only at h
        rw [hmod_next, hP₀_C, ← hqR_C] at h
        have h_eq : det2D (q_R - w_C) (q_L - w_C) = -det2D (w_C - q_R) (q_L - q_R) := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        rw [h_eq]
        exact neg_ne_zero.mpr h
      have hdet_wM : det2D (q_R - w_C) (q_M - w_C) ≠ 0 := by
        have h := hClrM.2 i.val (M.length + 1) hBg_next
        dsimp only at h
        rw [hmod_next, hP₀_C, ← hqR_C] at h
        have h_eq : det2D (q_R - w_C) (q_M - w_C) = -det2D (w_C - q_R) (q_M - q_R) := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        rw [h_eq]
        exact neg_ne_zero.mpr h

      have hDet2D_rot : det2D (q_L - q_R) (q_M - q_R) ≠ 0 := by
        have h_eq : det2D (q_L - q_R) (q_M - q_R) = det2XY P_L P_M P_R := by
          dsimp only [det2D, det2XY, q_L, q_M, q_R, Prod.fst_sub, Prod.snd_sub]
          ring
        rw [h_eq]
        exact hDetSub
      have hT_rot : triHull2D (q_R, q_L, q_M) = T2D := triHull2D_rot q_L q_M q_R
      have hw_C_out_rot : w_C ∉ triHull2D (q_R, q_L, q_M) := hT_rot.symm ▸ hw_C_out

      rcases h2d_exit q_R q_L q_M w_C hDet2D_rot hw_C_out_rot hdet_wL hdet_wM with
        hHit2 | hExit2
      · have hNext : polyEdgeSeg2D Y₁ iY.val 2 ∩ T2D = {q_R} := by
          rw [hT_rot, segment_symm ℝ w_C q_R] at hHit2
          rw [hseg2_eq, ← hqR_C]
          exact hHit2
        exact mk_preserving_of_disj hPrev hNext hNoVert hBgDisj
      · refine AtomicRegularStep.r1Tri iY [W_prev] P_L P_M P_R (Suf ++ Pref)
          hCom hBgDisj (Or.inr ⟨hPrev, hY_v3_out, ?_⟩)
        dsimp only [List.length_singleton]
        rw [segment_symm ℝ w_C q_R] at hExit2
        rw [hseg2_eq, ← hqR_C]
        exact hExit2

    · 
      
      
      right
      have hPrev : polyEdgeSeg2D Y₁ iY.val 0 ∩ T2D = {q_L} := hPrev_ne hPre
      have hNext : polyEdgeSeg2D Y₁ iY.val 2 ∩ T2D = {q_R} := hNext_ne hSuf
      have hpL_ne0 : p_L ≠ (0, 0) := fun h => hPre (hPre_iff.mpr h)
      have hpR_neK : p_R ≠ (0, K) := fun h => hSuf (hSuf_iff.mpr h)
      have hfL_pos : 1 ≤ p_L.1 + 2 * p_L.2 := by
        rcases p_L with ⟨rL, cL⟩
        by_contra hle
        apply hpL_ne0
        ext <;> dsimp <;> omega
      have hfR_lt_2K : p_R.1 + 2 * p_R.2 < 2 * K := by
        rcases p_R with ⟨rR, cR⟩
        dsimp only at hpR_le
        by_contra hge
        apply hpR_neK
        ext <;> dsimp <;> omega

      have pt_clr_or_B : ∀ p : ℕ × ℕ, p.1 + p.2 ≤ K →
          1 ≤ p.1 + 2 * p.2 → p.1 + 2 * p.2 < 2 * K →
          projXY (G p.1 p.2) = projXY B ∨
            IsBgClearPt2D polys₀ i M.length (projXY B) (projXY (G p.1 p.2)) := by
        rintro ⟨rp, cp⟩ hp_le hf_lo hf_hi
        dsimp only at hp_le hf_lo hf_hi ⊢
        by_cases hpB : (rp, cp) = (K, 0)
        · left
          injection hpB with hr hc
          subst hr hc
          rw [hGK0]
        · right
          exact (hG_pt rp cp hp_le).2.1
            (by rintro h; injection h with h1 h2; omega)
            hpB
            (by rintro h; injection h with h1 h2; omega)

      obtain ⟨hClearV, hClearNo3, hClear2X⟩ := hIntClear
        (pt_clr_or_B p_L hpL_le hfL_pos (by omega))
        (pt_clr_or_B p_M hpM_le (by omega) (by omega))
        (pt_clr_or_B p_R hpR_le (by omega) hfR_lt_2K)

      refine ⟨iY, [W_prev], P_L, P_M, P_R, Suf ++ Pref, hCom, hPrev, hNext, ?_⟩
      by_cases hHasVert :
          ∃ c_v < Y₁.length, ∃ k_v < (Y₁.getD c_v []).length,
            (c_v, k_v) ≠ (iY.val, 1) ∧ (c_v, k_v) ≠ (iY.val, 2) ∧
            projXY ((Y₁.getD c_v []).getD k_v 0) ∈ T2D
      · 
        left
        rcases hHasVert with ⟨c_v, hc_v, k_v, hk_v, hne1, hne2, hv_in_T⟩
        rcases hVertSync c_v hc_v k_v hk_v hne1 hne2 with ⟨p, hp_le, hf_out, hv_eq⟩ |
            ⟨k₀, hk₀, _, hv_eq, hSyncV⟩
        · exfalso
          rw [hv_eq] at hv_in_T
          exact hPhiOut p hp_le hf_out hv_in_T
        · obtain ⟨hNonInc_in, hNonInc_out, hv_in_eq, hv_out_eq, hbg_in, hbg_out⟩ :=
            hSyncV hPre hSuf
          have hc_v₀ : c_v < polys₀.length := hY₁_len ▸ hc_v
          have hv₀_in_T : projXY ((polys₀.getD c_v []).getD k₀ 0) ∈ T2D := hv_eq ▸ hv_in_T
          obtain ⟨hv_int, hu_in_out, hu_out_out, hOtherDisj₀⟩ :=
            hClearV c_v hc_v₀ k₀ hk₀ hv₀_in_T
          refine ⟨c_v, k_v, hc_v, hk_v, hv_eq.symm ▸ hv_int,
            hNonInc_in, hNonInc_out, hv_in_eq.symm ▸ hu_in_out, hv_out_eq.symm ▸ hu_out_out, ?_⟩
          intro c k hBg hne_in hne_out
          cases hbg : bgMap (c, k) with
          | none => exact hNoneDisj c k hBg hbg
          | some p₀ =>
              have hs := hEdgeSync c k hBg
              rw [hbg] at hs
              obtain ⟨hBg₀, _, _, heq_seg⟩ := hs
              rw [heq_seg]
              refine hOtherDisj₀ p₀.1 p₀.2 hBg₀ ?_ ?_
              · intro hp_eq
                apply hne_in
                have hp_eq' : p₀ = (c_v, (k₀ + (polys₀.getD c_v []).length - 1) %
                    (polys₀.getD c_v []).length) :=
                  Prod.ext (Prod.mk.inj hp_eq).1 (Prod.mk.inj hp_eq).2
                exact hBgInj c k c_v _ p₀ hBg hNonInc_in hbg (hp_eq'.symm ▸ hbg_in)
              · intro hp_eq
                apply hne_out
                have hp_eq' : p₀ = (c_v, k₀) :=
                  Prod.ext (Prod.mk.inj hp_eq).1 (Prod.mk.inj hp_eq).2
                exact hBgInj c k c_v k_v p₀ hBg hNonInc_out hbg (hp_eq'.symm ▸ hbg_out)

      · 
        right
        have hNoVert : ∀ c < Y₁.length, ∀ k < (Y₁.getD c []).length,
            (c, k) ≠ (iY.val, 1) → (c, k) ≠ (iY.val, 2) →
            projXY ((Y₁.getD c []).getD k 0) ∉ T2D := by
          intro c hc k hk hne1 hne2 hv_in
          exact hHasVert ⟨c, hc, k, hk, hne1, hne2, hv_in⟩

        let Act : ℕ × ℕ → Prop := fun p =>
          IsNonIncBgEdgeIdx Y₁ iY 1 p.1 p.2 ∧ (polyEdgeSeg2D Y₁ p.1 p.2 ∩ T2D).Nonempty

        have act_to_bg : ∀ p : ℕ × ℕ, Act p →
            ∃ q : ℕ × ℕ, bgMap p = some q ∧
              IsBgEdgeIdx polys₀ i M.length q.1 q.2 ∧
              polyEdgeSeg2D Y₁ p.1 p.2 = polyEdgeSeg2D polys₀ q.1 q.2 := by
          intro p ⟨hBg, hNonempty⟩
          rcases p with ⟨c, k⟩
          cases hbg : bgMap (c, k) with
          | none =>
              exfalso
              exact (Set.not_disjoint_iff_nonempty_inter.mpr hNonempty)
                (hNoneDisj c k hBg hbg)
          | some q =>
              have hs := hEdgeSync c k hBg
              rw [hbg] at hs
              exact ⟨q, rfl, hs.1, hs.2.2.2⟩

        have no_three_act : ∀ p₁ p₂ p₃ : ℕ × ℕ,
            Act p₁ → Act p₂ → Act p₃ →
            p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → False := by
          intro p₁ p₂ p₃ hA₁ hA₂ hA₃ h12 h13 h23
          obtain ⟨q₁, hb₁, hB₁, hE₁⟩ := act_to_bg p₁ hA₁
          obtain ⟨q₂, hb₂, hB₂, hE₂⟩ := act_to_bg p₂ hA₂
          obtain ⟨q₃, hb₃, hB₃, hE₃⟩ := act_to_bg p₃ hA₃
          have hq12 : q₁ ≠ q₂ := fun heq =>
            h12 (hBgInj p₁.1 p₁.2 p₂.1 p₂.2 q₁ hA₁.1 hA₂.1 hb₁ (heq ▸ hb₂))
          have hq13 : q₁ ≠ q₃ := fun heq =>
            h13 (hBgInj p₁.1 p₁.2 p₃.1 p₃.2 q₁ hA₁.1 hA₃.1 hb₁ (heq ▸ hb₃))
          have hq23 : q₂ ≠ q₃ := fun heq =>
            h23 (hBgInj p₂.1 p₂.2 p₃.1 p₃.2 q₂ hA₂.1 hA₃.1 hb₂ (heq ▸ hb₃))
          exact hClearNo3 q₁.1 q₁.2 q₂.1 q₂.2 q₃.1 q₃.2 hB₁ hB₂ hB₃ hq12 hq13 hq23
            ⟨hE₁ ▸ hA₁.2, hE₂ ▸ hA₂.2, hE₃ ▸ hA₃.2⟩

        refine ⟨hNoVert, ?_⟩
        by_cases hEx1 : ∃ p₁ : ℕ × ℕ, Act p₁
        · obtain ⟨p₁, hp₁⟩ := hEx1
          by_cases hEx2 : ∃ p₂ : ℕ × ℕ, Act p₂ ∧ p₂ ≠ p₁
          · obtain ⟨p₂, hp₂, hne21⟩ := hEx2
            refine ⟨p₁.1, p₁.2, p₂.1, p₂.2, ?_, ?_⟩
            · intro c k hBg hNonempty
              by_cases h_eq1 : (c, k) = (p₁.1, p₁.2)
              · exact Or.inl h_eq1
              · by_cases h_eq2 : (c, k) = (p₂.1, p₂.2)
                · exact Or.inr h_eq2
                · exfalso
                  exact no_three_act p₁ p₂ (c, k) hp₁ hp₂ ⟨hBg, hNonempty⟩
                    hne21.symm
                    (fun h => h_eq1 h.symm)
                    (fun h => h_eq2 h.symm)
            · intro _ _ hne12 _ _
              by_cases hDisj :
                  Disjoint (polyEdgeSeg2D Y₁ p₁.1 p₁.2 ∩ T2D)
                    (polyEdgeSeg2D Y₁ p₂.1 p₂.2 ∩ T2D)
              · exact Or.inl hDisj
              · right
                rw [Set.not_disjoint_iff] at hDisj
                rcases hDisj with ⟨x₁₂, ⟨hx₁, hxT⟩, ⟨hx₂, _⟩⟩
                obtain ⟨q₁, hb₁, hB₁, hE₁⟩ := act_to_bg p₁ hp₁
                obtain ⟨q₂, hb₂, hB₂, hE₂⟩ := act_to_bg p₂ hp₂
                have hq12 : q₁ ≠ q₂ := fun heq =>
                  hne12 (hBgInj p₁.1 p₁.2 p₂.1 p₂.2 q₁ hp₁.1 hp₂.1 hb₁ (heq ▸ hb₂))
                refine ⟨x₁₂, hClear2X q₁.1 q₁.2 q₂.1 q₂.2 hB₁ hB₂ hq12 x₁₂ hxT
                  (hE₁ ▸ hx₁) (hE₂ ▸ hx₂), hx₁, hx₂⟩
          · refine ⟨p₁.1, p₁.2, p₁.1, p₁.2, ?_, ?_⟩
            · intro c k hBg hNonempty
              left
              by_contra hne
              exact hEx2 ⟨(c, k), ⟨hBg, hNonempty⟩, hne⟩
            · intro _ _ hne; exact False.elim (hne rfl)
        · refine ⟨0, 0, 0, 0, ?_, ?_⟩
          · intro c k hBg hNonempty
            exact False.elim (hEx1 ⟨(c, k), hBg, hNonempty⟩)
          · intro _ _ hne; exact False.elim (hne rfl)


theorem combinatorial_grid_shelling_chain : ∀ (polys₀ : List (List R3)) (i : Fin polys₀.length) (M : List R3)
      (A B C : R3) (K : ℕ) (δ₀ : ℝ) (G : ℕ → ℕ → R3)
      (R : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop),
      ValidTriGrid3D polys₀ i M A B C K δ₀ G →
      (∀ u v : List (ℕ × ℕ), R u v → R v u) →
      (∀ (pre suf : List (ℕ × ℕ)) (p_L p_M p_R : ℕ × ℕ),
        ValidShellPath polys₀ i M.length K (projXY B) G (pre ++ [p_L, p_R] ++ suf) →
        ValidShellPath polys₀ i M.length K (projXY B) G (pre ++ [p_L, p_M, p_R] ++ suf) →
        p_M.1 + p_M.2 ≤ K →
        p_M.1 + 2 * p_M.2 = p_L.1 + 2 * p_L.2 + 1 →
        p_R.1 + 2 * p_R.2 = p_L.1 + 2 * p_L.2 + 2 →
        ValidSubTri3D polys₀ i M.length (projXY B) δ₀
          (G p_L.1 p_L.2) (G p_M.1 p_M.2) (G p_R.1 p_R.2) →
        R (pre ++ [p_L, p_R] ++ suf) (pre ++ [p_L, p_M, p_R] ++ suf)) →
      Relation.ReflTransGen R
        ((List.range (K + 1)).map (fun k => (0, k)))
        ((List.range K).map (fun r => (r, 0)) ++
          (List.range (K + 1)).map (fun j => (K - j, j))) :=
by
  intro polys₀ i M A B C K δ₀ G R hGrid hSymm hStep
  have hK3 : 3 ≤ K := hGrid.1
  have hUp : ∀ r c_idx : ℕ, r + c_idx < K →
      ValidSubTri3D polys₀ i M.length (projXY B) δ₀
        (G r c_idx) (G (r + 1) c_idx) (G r (c_idx + 1)) :=
    hGrid.2.2.2.2.2.1
  have hDn : ∀ r c_idx : ℕ, 1 ≤ c_idx → r + c_idx < K →
      ValidSubTri3D polys₀ i M.length (projXY B) δ₀
        (G (r + 1) (c_idx - 1)) (G r c_idx) (G (r + 1) c_idx) :=
    hGrid.2.2.2.2.2.2

  let StepEdge : (ℕ × ℕ) → (ℕ × ℕ) → Prop := fun p q =>
    ∃ r₀ c₀ : ℕ, r₀ + c₀ < K ∧
      ((p = (r₀, c₀) ∧ q = (r₀ + 1, c₀)) ∨
       (p = (r₀ + 1, c₀) ∧ q = (r₀, c₀ + 1)) ∨
       (p = (r₀, c₀) ∧ q = (r₀, c₀ + 1)))

  have stepEdge_props : ∀ {p q : ℕ × ℕ}, StepEdge p q →
      q.1 + q.2 ≤ K ∧
      p.1 + 2 * p.2 < q.1 + 2 * q.2 ∧
      IsBgClearChord2D polys₀ i M.length (projXY B) (projXY (G p.1 p.2)) (projXY (G q.1 q.2)) := by
    intro p q ⟨r₀, c₀, hrc, hcases⟩
    obtain ⟨_, _, _, _, h12, h23, h13⟩ := hUp r₀ c₀ hrc
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by omega, by omega, h12⟩
    · exact ⟨by omega, by omega, h23⟩
    · exact ⟨by omega, by omega, h13⟩

  have walk_single : ∀ u : ℕ × ℕ, cgs_IsWalkSeg StepEdge u u [u] :=
    fun _ => ⟨rfl, rfl⟩

  have walk_cons : ∀ {u x v : ℕ × ℕ} {w : List (ℕ × ℕ)},
      StepEdge u x → cgs_IsWalkSeg StepEdge x v w → cgs_IsWalkSeg StepEdge u v (u :: w) := by
    intro u x v w hux hw
    cases w with
    | nil => exact False.elim hw
    | cons z tl =>
      cases tl with
      | nil =>
        dsimp only [cgs_IsWalkSeg] at hw ⊢
        rcases hw with ⟨rfl, rfl⟩
        exact ⟨rfl, hux, rfl, rfl⟩
      | cons y rest =>
        dsimp only [cgs_IsWalkSeg] at hw ⊢
        rcases hw with ⟨rfl, hxy, hrest⟩
        exact ⟨rfl, hux, rfl, hxy, hrest⟩

  have walk_append : ∀ {w₁ w₂ : List (ℕ × ℕ)} {u m n v : ℕ × ℕ},
      cgs_IsWalkSeg StepEdge u m w₁ → StepEdge m n → cgs_IsWalkSeg StepEdge n v w₂ →
      cgs_IsWalkSeg StepEdge u v (w₁ ++ w₂) := by
    intro w₁ w₂
    induction w₁ with
    | nil =>
      intro u m n v h₁ _ _
      exact False.elim h₁
    | cons x tl ih =>
      cases tl with
      | nil =>
        intro u m n v h₁ hmn h₂
        dsimp only [cgs_IsWalkSeg] at h₁
        rcases h₁ with ⟨rfl, rfl⟩
        exact walk_cons hmn h₂
      | cons y rest =>
        intro u m n v h₁ hmn h₂
        dsimp only [cgs_IsWalkSeg] at h₁
        rcases h₁ with ⟨rfl, hxy, hrest⟩
        exact walk_cons hxy (ih hrest hmn h₂)

  have walk_head : ∀ {w : List (ℕ × ℕ)} {u v : ℕ × ℕ},
      cgs_IsWalkSeg StepEdge u v w → w.getD 0 (0, 0) = u := by
    intro w u v hw
    cases w with
    | nil => exact False.elim hw
    | cons x tl =>
      cases tl with
      | nil =>
        dsimp only [cgs_IsWalkSeg] at hw
        exact hw.1
      | cons y rest =>
        dsimp only [cgs_IsWalkSeg] at hw
        exact hw.1

  have walk_last : ∀ {w : List (ℕ × ℕ)} {u v : ℕ × ℕ},
      cgs_IsWalkSeg StepEdge u v w → w.getD (w.length - 1) (0, 0) = v := by
    intro w
    induction w with
    | nil =>
      intro u v hw
      exact False.elim hw
    | cons x tl ih =>
      cases tl with
      | nil =>
        intro u v hw
        dsimp only [cgs_IsWalkSeg] at hw
        exact hw.2
      | cons y rest =>
        intro u v hw
        dsimp only [cgs_IsWalkSeg] at hw
        simpa using ih hw.2.2

  have walk_len : ∀ {w : List (ℕ × ℕ)} {u v : ℕ × ℕ},
      u ≠ v → cgs_IsWalkSeg StepEdge u v w → 2 ≤ w.length := by
    intro w u v hne hw
    cases w with
    | nil => exact False.elim hw
    | cons x tl =>
      cases tl with
      | nil =>
        dsimp only [cgs_IsWalkSeg] at hw
        rcases hw with ⟨rfl, rfl⟩
        exact False.elim (hne rfl)
      | cons y rest =>
        simp

  have walk_mem_le : ∀ {w : List (ℕ × ℕ)} {u v : ℕ × ℕ},
      u.1 + u.2 ≤ K → cgs_IsWalkSeg StepEdge u v w → ∀ p ∈ w, p.1 + p.2 ≤ K := by
    intro w
    induction w with
    | nil =>
      intro u v _ hw
      exact False.elim hw
    | cons x tl ih =>
      cases tl with
      | nil =>
        intro u v hu hw p hp
        dsimp only [cgs_IsWalkSeg] at hw
        rcases hw with ⟨rfl, _⟩
        simp only [List.mem_singleton] at hp
        rwa [hp]
      | cons y rest =>
        intro u v hu hw p hp
        dsimp only [cgs_IsWalkSeg] at hw
        rcases hw with ⟨rfl, hxy, hrest⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hu
        · exact ih (stepEdge_props hxy).1 hrest p hp'

  have walk_edge : ∀ {w : List (ℕ × ℕ)} {u v : ℕ × ℕ} {idx : ℕ},
      cgs_IsWalkSeg StepEdge u v w → idx + 1 < w.length →
      StepEdge (w.getD idx (0, 0)) (w.getD (idx + 1) (0, 0)) := by
    intro w
    induction w with
    | nil =>
      intro u v idx hw _
      exact False.elim hw
    | cons x tl ih =>
      cases tl with
      | nil =>
        intro u v idx _ hlt
        simp at hlt
      | cons y rest =>
        intro u v idx hw hlt
        dsimp only [cgs_IsWalkSeg] at hw
        rcases hw with ⟨rfl, hxy, hrest⟩
        cases idx with
        | zero =>
          simpa using hxy
        | succ idx' =>
          have hlt' : idx' + 1 < (y :: rest).length := by simpa using hlt
          simpa using ih hrest hlt'

  have walk_valid : ∀ {w : List (ℕ × ℕ)},
      cgs_IsWalkSeg StepEdge (0, 0) (0, K) w →
      ValidShellPath polys₀ i M.length K (projXY B) G w := by
    intro w hw
    have hne : ((0 : ℕ), (0 : ℕ)) ≠ (0, K) := by
      intro h
      have hK0 : 0 = K := (Prod.mk.inj h).2
      omega
    refine ⟨walk_len hne hw, walk_head hw, walk_last hw, walk_mem_le (by omega) hw, ?_⟩
    intro r hr
    obtain ⟨_, hlt, hclr⟩ := stepEdge_props (walk_edge hw hr)
    exact ⟨hlt, hclr⟩

  let leftSpine : ℕ → List (ℕ × ℕ) := fun r => (List.range r).map (fun j => (j, 0))

  have leftSpine_succ : ∀ r : ℕ, leftSpine (r + 1) = leftSpine r ++ [(r, 0)] := by
    intro r
    simp [leftSpine, List.range_succ]

  have horizFrom_snoc : ∀ (n r c : ℕ),
      cgs_horizFrom r c n ++ [(r, c + n)] = cgs_horizFrom r c (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro r c
      simp [cgs_horizFrom]
    | succ n ih =>
      intro r c
      simp only [cgs_horizFrom, List.cons_append]
      rw [show c + (n + 1) = (c + 1) + n by omega, ih r (c + 1)]
      rfl

  have horizFrom_diag_eq_htd : ∀ (m r c : ℕ),
      cgs_horizFrom r c m ++ ((r, c + m) :: cgs_diagTail r (c + m)) = (r, c) :: cgs_htdTail r c m := by
    intro m
    induction m with
    | zero =>
      intro r c
      simp [cgs_horizFrom, cgs_htdTail]
    | succ m ih =>
      intro r c
      simp only [cgs_horizFrom, cgs_htdTail, List.cons_append]
      rw [show c + (m + 1) = (c + 1) + m by omega, ih r (c + 1)]

  have step_down : ∀ r c : ℕ, r + c < K → StepEdge (r, c) (r + 1, c) :=
    fun r c h => ⟨r, c, h, Or.inl ⟨rfl, rfl⟩⟩

  have step_diag : ∀ r c : ℕ, r + c < K → StepEdge (r + 1, c) (r, c + 1) :=
    fun r c h => ⟨r, c, h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

  have step_right : ∀ r c : ℕ, r + c < K → StepEdge (r, c) (r, c + 1) :=
    fun r c h => ⟨r, c, h, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

  have walk_spine : ∀ r : ℕ, r ≤ K →
      cgs_IsWalkSeg StepEdge (0, 0) (r, 0) (leftSpine r ++ [(r, 0)]) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact walk_single (0, 0)
    | succ r ih =>
      intro hr
      rw [leftSpine_succ]
      exact walk_append (ih (by omega)) (step_down r 0 (by omega)) (walk_single (r + 1, 0))

  have walk_prefix_spine : ∀ {r : ℕ} {w : List (ℕ × ℕ)},
      r ≤ K → cgs_IsWalkSeg StepEdge (r, 0) (0, K) w →
      cgs_IsWalkSeg StepEdge (0, 0) (0, K) (leftSpine r ++ w) := by
    intro r w hr hw
    cases r with
    | zero => simpa [leftSpine] using hw
    | succ r =>
      rw [leftSpine_succ]
      exact walk_append (walk_spine r (by omega)) (step_down r 0 (by omega)) hw

  have walk_horiz : ∀ (l r₀ c₀ : ℕ), r₀ + c₀ + l ≤ K →
      cgs_IsWalkSeg StepEdge (r₀, c₀) (r₀, c₀ + l) (cgs_horizFrom r₀ c₀ (l + 1)) := by
    intro l
    induction l with
    | zero =>
      intro r₀ c₀ _
      simpa [cgs_horizFrom] using walk_single (r₀, c₀)
    | succ l ih =>
      intro r₀ c₀ hle
      simp only [cgs_horizFrom]
      rw [show c₀ + (l + 1) = (c₀ + 1) + l by omega]
      exact walk_cons (step_right r₀ c₀ (by omega)) (ih r₀ (c₀ + 1) (by omega))

  have walk_diag : ∀ (r c : ℕ), r + c = K →
      cgs_IsWalkSeg StepEdge (r, c) (0, K) ((r, c) :: cgs_diagTail r c) := by
    intro r
    induction r with
    | zero =>
      intro c hc
      have hcK : c = K := by omega
      subst hcK
      simpa [cgs_diagTail] using walk_single (0, c)
    | succ r ih =>
      intro c hc
      simp only [cgs_diagTail]
      exact walk_cons (step_diag r c (by omega)) (ih (c + 1) (by omega))

  have walk_htd : ∀ (d r c : ℕ), r + c + d = K →
      cgs_IsWalkSeg StepEdge (r, c) (0, K) ((r, c) :: cgs_htdTail r c d) := by
    intro d
    induction d with
    | zero =>
      intro r c hrc
      simpa [cgs_htdTail] using walk_diag r c (by omega)
    | succ d ih =>
      intro r c hrc
      simp only [cgs_htdTail]
      exact walk_cons (step_right r c (by omega)) (ih r (c + 1) (by omega))

  let rowState : ℕ → ℕ → List (ℕ × ℕ) := fun r m =>
    leftSpine r ++ ((r, 0) :: cgs_htdTail r 0 m)
  let colState : ℕ → ℕ → ℕ → List (ℕ × ℕ) := fun r c d =>
    leftSpine r ++ [(r, 0)] ++ cgs_horizFrom (r + 1) 0 c ++
      [(r + 1, c), (r, c + 1)] ++ cgs_htdTail r (c + 1) d
  let colMid : ℕ → ℕ → ℕ → List (ℕ × ℕ) := fun r c d =>
    leftSpine r ++ [(r, 0)] ++ cgs_horizFrom (r + 1) 0 c ++
      [(r + 1, c), (r, c + 1), (r + 1, c + 1), (r, c + 2)] ++ cgs_htdTail r (c + 2) d

  have valid_rowState : ∀ {r m : ℕ}, r + m = K →
      ValidShellPath polys₀ i M.length K (projXY B) G (rowState r m) := by
    intro r m hrm
    exact walk_valid (walk_prefix_spine (by omega) (walk_htd m r 0 (by omega)))

  have valid_colState : ∀ {r c d : ℕ}, r + c + d + 1 = K →
      ValidShellPath polys₀ i M.length K (projXY B) G (colState r c d) := by
    intro r c d hrcd
    have h_eq : colState r c d =
        leftSpine (r + 1) ++
          (cgs_horizFrom (r + 1) 0 (c + 1) ++ ((r, c + 1) :: cgs_htdTail r (c + 1) d)) := by
      dsimp only [colState]
      rw [leftSpine_succ]
      have hsnoc := horizFrom_snoc c (r + 1) 0
      simp only [Nat.zero_add] at hsnoc
      rw [← hsnoc]
      simp [List.append_assoc]
    rw [h_eq]
    have hw_h : cgs_IsWalkSeg StepEdge (r + 1, 0) (r + 1, c) (cgs_horizFrom (r + 1) 0 (c + 1)) := by
      simpa using walk_horiz c (r + 1) 0 (by omega)
    have hw_t : cgs_IsWalkSeg StepEdge (r, c + 1) (0, K) ((r, c + 1) :: cgs_htdTail r (c + 1) d) :=
      walk_htd d r (c + 1) (by omega)
    exact walk_valid (walk_prefix_spine (by omega)
      (walk_append hw_h (step_diag r c (by omega)) hw_t))

  have valid_colMid : ∀ {r c d : ℕ}, r + c + d + 2 = K →
      ValidShellPath polys₀ i M.length K (projXY B) G (colMid r c d) := by
    intro r c d hrcd
    have h_eq : colMid r c d =
        leftSpine (r + 1) ++
          (cgs_horizFrom (r + 1) 0 (c + 1) ++
            ((r, c + 1) :: (r + 1, c + 1) :: (r, c + 2) :: cgs_htdTail r (c + 2) d)) := by
      dsimp only [colMid]
      rw [leftSpine_succ]
      have hsnoc := horizFrom_snoc c (r + 1) 0
      simp only [Nat.zero_add] at hsnoc
      rw [← hsnoc]
      simp [List.append_assoc]
    rw [h_eq]
    have hw_h : cgs_IsWalkSeg StepEdge (r + 1, 0) (r + 1, c) (cgs_horizFrom (r + 1) 0 (c + 1)) := by
      simpa using walk_horiz c (r + 1) 0 (by omega)
    have hw_t2 : cgs_IsWalkSeg StepEdge (r, c + 2) (0, K) ((r, c + 2) :: cgs_htdTail r (c + 2) d) :=
      walk_htd d r (c + 2) (by omega)
    have hw_t1 : cgs_IsWalkSeg StepEdge (r + 1, c + 1) (0, K)
        ((r + 1, c + 1) :: (r, c + 2) :: cgs_htdTail r (c + 2) d) :=
      walk_cons (step_diag r (c + 1) (by omega)) hw_t2
    have hw_t0 : cgs_IsWalkSeg StepEdge (r, c + 1) (0, K)
        ((r, c + 1) :: (r + 1, c + 1) :: (r, c + 2) :: cgs_htdTail r (c + 2) d) :=
      walk_cons (step_down r (c + 1) (by omega)) hw_t1
    exact walk_valid (walk_prefix_spine (by omega)
      (walk_append hw_h (step_diag r c (by omega)) hw_t0))

  have colState_end_eq : ∀ r m : ℕ, colState r m 0 = rowState (r + 1) m := by
    intro r m
    dsimp only [colState, rowState, cgs_htdTail]
    have h_diag : [(r + 1, m), (r, m + 1)] ++ cgs_diagTail r (m + 1) =
        (r + 1, m) :: cgs_diagTail (r + 1) m := rfl
    have h_htd := horizFrom_diag_eq_htd m (r + 1) 0
    simp only [Nat.zero_add] at h_htd
    calc leftSpine r ++ [(r, 0)] ++ cgs_horizFrom (r + 1) 0 m ++
          [(r + 1, m), (r, m + 1)] ++ cgs_diagTail r (m + 1)
        = (leftSpine r ++ [(r, 0)]) ++
            (cgs_horizFrom (r + 1) 0 m ++ ([(r + 1, m), (r, m + 1)] ++ cgs_diagTail r (m + 1))) := by
            simp [List.append_assoc]
      _ = leftSpine (r + 1) ++ ((r + 1, 0) :: cgs_htdTail (r + 1) 0 m) := by
            rw [← leftSpine_succ, h_diag, h_htd]

  have step_row_entry : ∀ {r m : ℕ}, r + m + 1 = K →
      R (rowState r (m + 1)) (colState r 0 m) := by
    intro r m hrm
    have h₁ : rowState r (m + 1) =
        leftSpine r ++ [(r, 0), (r, 1)] ++ cgs_htdTail r 1 m := by
      simp [rowState, cgs_htdTail, List.append_assoc]
    have h₂ : colState r 0 m =
        leftSpine r ++ [(r, 0), (r + 1, 0), (r, 1)] ++ cgs_htdTail r 1 m := by
      simp [colState, cgs_horizFrom, List.append_assoc]
    have hv₁ := valid_rowState (show r + (m + 1) = K by omega)
    have hv₂ := valid_colState (show r + 0 + m + 1 = K by omega)
    rw [h₁] at hv₁ ⊢
    rw [h₂] at hv₂ ⊢
    exact hStep (leftSpine r) (cgs_htdTail r 1 m) (r, 0) (r + 1, 0) (r, 1)
      hv₁ hv₂ (by omega) (by omega) (by omega) (hUp r 0 (by omega))

  have step_col_zigzag : ∀ {r c d : ℕ}, r + c + d + 2 = K →
      Relation.ReflTransGen R (colState r c (d + 1)) (colState r (c + 1) d) := by
    intro r c d hrcd
    set A_pre := leftSpine r ++ [(r, 0)] ++ cgs_horizFrom (r + 1) 0 c
    set B_suf := cgs_htdTail r (c + 2) d
    have h_fwd : R (colState r c (d + 1)) (colMid r c d) := by
      have h₁ : colState r c (d + 1) =
          (A_pre ++ [(r + 1, c)]) ++ [(r, c + 1), (r, c + 2)] ++ B_suf := by
        simp [colState, A_pre, B_suf, cgs_htdTail, List.append_assoc]
      have h₂ : colMid r c d =
          (A_pre ++ [(r + 1, c)]) ++ [(r, c + 1), (r + 1, c + 1), (r, c + 2)] ++ B_suf := by
        simp [colMid, A_pre, B_suf, List.append_assoc]
      have hv₁ := valid_colState (show r + c + (d + 1) + 1 = K by omega)
      have hv₂ := valid_colMid hrcd
      rw [h₁] at hv₁ ⊢
      rw [h₂] at hv₂ ⊢
      exact hStep (A_pre ++ [(r + 1, c)]) B_suf (r, c + 1) (r + 1, c + 1) (r, c + 2)
        hv₁ hv₂ (by omega) (by omega) (by omega) (hUp r (c + 1) (by omega))
    have h_bwd : R (colMid r c d) (colState r (c + 1) d) := by
      apply hSymm
      have hsnoc := horizFrom_snoc c (r + 1) 0
      simp only [Nat.zero_add] at hsnoc
      have h₁ : colState r (c + 1) d =
          A_pre ++ [(r + 1, c), (r + 1, c + 1)] ++ ([(r, c + 2)] ++ B_suf) := by
        dsimp only [colState, A_pre, B_suf]
        rw [← hsnoc]
        simp [List.append_assoc]
      have h₂ : colMid r c d =
          A_pre ++ [(r + 1, c), (r, c + 1), (r + 1, c + 1)] ++ ([(r, c + 2)] ++ B_suf) := by
        simp [colMid, A_pre, B_suf, List.append_assoc]
      have hv₁ := valid_colState (show r + (c + 1) + d + 1 = K by omega)
      have hv₂ := valid_colMid hrcd
      rw [h₁] at hv₁ ⊢
      rw [h₂] at hv₂ ⊢
      have hSubDn : ValidSubTri3D polys₀ i M.length (projXY B) δ₀
          (G (r + 1) c) (G r (c + 1)) (G (r + 1) (c + 1)) := by
        simpa using hDn r (c + 1) (by omega) (by omega)
      exact hStep A_pre ([(r, c + 2)] ++ B_suf) (r + 1, c) (r, c + 1) (r + 1, c + 1)
        hv₁ hv₂ (by omega) (by omega) (by omega) hSubDn
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single h_fwd) h_bwd

  have col_sweep : ∀ (d r c : ℕ), r + c + d + 1 = K →
      Relation.ReflTransGen R (colState r c d) (colState r (c + d) 0) := by
    intro d
    induction d with
    | zero =>
      intro r c _
      simpa using Relation.ReflTransGen.refl
    | succ d ih =>
      intro r c hrcd
      have h_step := step_col_zigzag (show r + c + d + 2 = K by omega)
      have h_rest := ih r (c + 1) (by omega)
      rw [show (c + 1) + d = c + (d + 1) by omega] at h_rest
      exact Relation.ReflTransGen.trans h_step h_rest

  have row_sweep : ∀ (m r : ℕ), r + m = K →
      Relation.ReflTransGen R (rowState r m) (rowState (r + m) 0) := by
    intro m
    induction m with
    | zero =>
      intro r _
      simpa using Relation.ReflTransGen.refl
    | succ m ih =>
      intro r hrm
      have h_ent := Relation.ReflTransGen.single
        (step_row_entry (show r + m + 1 = K by omega))
      have h_cols := col_sweep m r 0 (by omega)
      simp only [Nat.zero_add, colState_end_eq] at h_cols
      have h_rest := ih (r + 1) (by omega)
      rw [show (r + 1) + m = r + (m + 1) by omega] at h_rest
      exact Relation.ReflTransGen.trans h_ent (Relation.ReflTransGen.trans h_cols h_rest)

  have h_main : Relation.ReflTransGen R (rowState 0 K) (rowState K 0) := by
    simpa using row_sweep K 0 (by omega)

  have horizFrom_eq_range : ∀ (n c : ℕ),
      cgs_horizFrom 0 c n = (List.range n).map (fun k => (0, c + k)) := by
    intro n
    induction n with
    | zero =>
      intro c
      simp [cgs_horizFrom]
    | succ n ih =>
      intro c
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [cgs_horizFrom, Nat.add_zero, Function.comp_def]
      congr 1
      rw [ih (c + 1)]
      apply List.map_congr_left
      intro k _
      exact Prod.ext rfl (by omega)

  have start_eq : rowState 0 K = (List.range (K + 1)).map (fun k => (0, k)) := by
    have h_htd := (horizFrom_diag_eq_htd K 0 0).symm
    simp only [Nat.zero_add, cgs_diagTail] at h_htd
    calc rowState 0 K
        = (0, 0) :: cgs_htdTail 0 0 K := by simp [rowState, leftSpine]
      _ = cgs_horizFrom 0 0 K ++ [(0, K)] := h_htd
      _ = cgs_horizFrom 0 0 (K + 1) := by simpa using horizFrom_snoc K 0 0
      _ = (List.range (K + 1)).map (fun k => (0, k)) := by
            simpa using horizFrom_eq_range (K + 1) 0

  have diagTail_eq_range : ∀ (r c : ℕ),
      (r, c) :: cgs_diagTail r c = (List.range (r + 1)).map (fun j => (r - j, c + j)) := by
    intro r
    induction r with
    | zero =>
      intro c
      simp [cgs_diagTail]
    | succ r ih =>
      intro c
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [cgs_diagTail, Nat.sub_zero, Nat.add_zero, Function.comp_def]
      congr 1
      rw [ih (c + 1)]
      apply List.map_congr_left
      intro j _
      exact Prod.ext (by omega) (by omega)

  have end_eq : rowState K 0 =
      (List.range K).map (fun r => (r, 0)) ++
        (List.range (K + 1)).map (fun j => (K - j, j)) := by
    dsimp only [rowState, leftSpine, cgs_htdTail]
    congr 1
    simpa using diagTail_eq_range K 0

  rwa [start_eq, end_eq] at h_main


theorem monotone_grid_shelling_to_subtriangles : ∀ (polys₀ : List (List R3)) (i : Fin polys₀.length) (M : List R3)
      (A B C : R3) (K : ℕ) (δ₀ : ℝ) (G : ℕ → ℕ → R3),
      IsRegularPolygonalLink polys₀ →
      1 ≤ M.length →
      polys₀[i.val]'i.isLt = M ++ [A, C] →
      det2XY A B C ≠ 0 →
      plPolyImage (polys₀[i.val]'i.isLt) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
      (∀ j : Fin polys₀.length, j ≠ i →
        Disjoint (plPolyImage (polys₀[j.val]'j.isLt)) (convexHull ℝ ({A, B, C} : Set R3))) →
      LocalRadiusSpec polys₀ i M.length (projXY B) δ₀ →
      ValidTriGrid3D polys₀ i M A B C K δ₀ G →
      Relation.ReflTransGen SubTriStep
        (polys₀.set i.val (M ++ (List.range (K + 1)).map (fun k => G 0 k)))
        (polys₀.set i.val
          (M ++ (List.range K).map (fun r => G r 0) ++
            (List.range (K + 1)).map (fun j => G (K - j) j))) :=
by
  intro polys₀ i M A B C K δ₀ G hReg₀ hM_len hP₀_i hDet hInt₀ hDisj₀ hRad hGrid

  have sym_to_sub : ∀ {X Y : List (List R3)},
      Relation.ReflTransGen SymAtomicRegularStep X Y →
      Relation.ReflTransGen SubTriStep X Y := by
    intro X Y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (Or.inl hbc)

  have sub_step_symm : ∀ {X Y : List (List R3)}, SubTriStep X Y → SubTriStep Y X := by
    intro X Y h
    rcases h with (hFwd | hBwd) | hLocFwd | hLocBwd
    · exact Or.inl (Or.inr hFwd)
    · exact Or.inl (Or.inl hBwd)
    · exact Or.inr (Or.inr hLocFwd)
    · exact Or.inr (Or.inl hLocBwd)

  have sub_chain_symm : ∀ {X Y : List (List R3)},
      Relation.ReflTransGen SubTriStep X Y →
      Relation.ReflTransGen SubTriStep Y X := by
    intro X Y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (sub_step_symm hbc)) ih

  have dropLast_append_getD_last : ∀ {α : Type} (l : List α) (d : α),
      l ≠ [] → l.dropLast ++ [l.getD (l.length - 1) d] = l := by
    intro α l d hl
    induction l with
    | nil => exact False.elim (hl rfl)
    | cons x tl ih =>
        cases tl with
        | nil => rfl
        | cons y tl' =>
            have hstep := congrArg (List.cons x) (ih (List.cons_ne_nil y tl'))
            simpa [List.getD] using hstep

  obtain ⟨hPathReg, hPathSub⟩ :=
    monotone_shell_path_regular polys₀ i M A B C K δ₀ G
      hReg₀ hM_len hP₀_i hDet hInt₀ hDisj₀ hRad hGrid

  let R : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop := fun u v =>
    Relation.ReflTransGen SubTriStep
      (gridLinkAt polys₀ i M G u)
      (gridLinkAt polys₀ i M G v)

  have hR_symm : ∀ u v : List (ℕ × ℕ), R u v → R v u :=
    fun _ _ h => sub_chain_symm h

  have hR_flatten : ∀ {u v : List (ℕ × ℕ)},
      Relation.ReflTransGen R u v → R u v := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.trans ih hbc

  have hR_step : ∀ (pre suf : List (ℕ × ℕ)) (p_L p_M p_R : ℕ × ℕ),
      ValidShellPath polys₀ i M.length K (projXY B) G (pre ++ [p_L, p_R] ++ suf) →
      ValidShellPath polys₀ i M.length K (projXY B) G (pre ++ [p_L, p_M, p_R] ++ suf) →
      p_M.1 + p_M.2 ≤ K →
      p_M.1 + 2 * p_M.2 = p_L.1 + 2 * p_L.2 + 1 →
      p_R.1 + 2 * p_R.2 = p_L.1 + 2 * p_L.2 + 2 →
      ValidSubTri3D polys₀ i M.length (projXY B) δ₀
        (G p_L.1 p_L.2) (G p_M.1 p_M.2) (G p_R.1 p_R.2) →
      R (pre ++ [p_L, p_R] ++ suf) (pre ++ [p_L, p_M, p_R] ++ suf) := by
    intro pre suf p_L p_M p_R hPath₁ hPath₂ hpM_le hfM hfR hSub
    set path₁ : List (ℕ × ℕ) := pre ++ [p_L, p_R] ++ suf
    set path₂ : List (ℕ × ℕ) := pre ++ [p_L, p_M, p_R] ++ suf
    set X₁ : List (List R3) := gridLinkAt polys₀ i M G path₁
    set X₂ : List (List R3) := gridLinkAt polys₀ i M G path₂
    set P_L : R3 := G p_L.1 p_L.2
    set P_M : R3 := G p_M.1 p_M.2
    set P_R : R3 := G p_R.1 p_R.2
    set PrefAll : List R3 := M ++ pre.map (fun p => G p.1 p.2)
    set Pref : List R3 := PrefAll.dropLast
    set W_prev : R3 := PrefAll.getD (PrefAll.length - 1) 0
    set Suf : List R3 := suf.map (fun p => G p.1 p.2)

    have hRegX₁ : IsRegularPolygonalLink X₁ := hPathReg path₁ hPath₁
    have hRegX₂ : IsRegularPolygonalLink X₂ := hPathReg path₂ hPath₂
    obtain ⟨hInt_sub, hMid_prev⟩ :=
      hPathSub pre suf p_L p_M p_R hPath₁ hpM_le hfM hfR hSub

    have hlen_X₁ : X₁.length = polys₀.length := by simp [X₁, gridLinkAt]
    have hlen_X₂ : X₂.length = polys₀.length := by simp [X₂, gridLinkAt]
    have hlen : X₁.length = X₂.length := hlen_X₁.trans hlen_X₂.symm
    let i₁ : Fin X₁.length := ⟨i.val, hlen_X₁.symm ▸ i.isLt⟩

    have hPrefAll_ne : PrefAll ≠ [] := by
      have hpos : 0 < PrefAll.length := by
        simp only [PrefAll, List.length_append]
        omega
      intro hnil
      rw [hnil] at hpos
      simp at hpos
    have hPrefAll_eq : PrefAll = Pref ++ [W_prev] :=
      (dropLast_append_getD_last PrefAll (0 : R3) hPrefAll_ne).symm

    have hX₁_raw : X₁[i₁.val]'i₁.isLt = M ++ path₁.map (fun p => G p.1 p.2) := by
      simp [X₁, gridLinkAt, i₁]
    have hX₂_raw : X₂[i₁.val]'(hlen ▸ i₁.isLt) = M ++ path₂.map (fun p => G p.1 p.2) := by
      simp [X₂, gridLinkAt, i₁]

    have hX₁_i : X₁[i₁.val]'i₁.isLt = Pref ++ [W_prev, P_L, P_R] ++ Suf := by
      rw [hX₁_raw]
      have hmap : path₁.map (fun p => G p.1 p.2) =
          pre.map (fun p => G p.1 p.2) ++ [P_L, P_R] ++ Suf := by
        simp [path₁, P_L, P_R, Suf, List.append_assoc]
      calc M ++ path₁.map (fun p => G p.1 p.2)
          = PrefAll ++ [P_L, P_R] ++ Suf := by
              rw [hmap]
              simp [PrefAll, List.append_assoc]
        _ = Pref ++ [W_prev, P_L, P_R] ++ Suf := by
              rw [hPrefAll_eq]
              simp [List.append_assoc]

    have hX₂_i : X₂[i₁.val]'(hlen ▸ i₁.isLt) = Pref ++ [W_prev, P_L, P_M, P_R] ++ Suf := by
      rw [hX₂_raw]
      have hmap : path₂.map (fun p => G p.1 p.2) =
          pre.map (fun p => G p.1 p.2) ++ [P_L, P_M, P_R] ++ Suf := by
        simp [path₂, P_L, P_M, P_R, Suf, List.append_assoc]
      calc M ++ path₂.map (fun p => G p.1 p.2)
          = PrefAll ++ [P_L, P_M, P_R] ++ Suf := by
              rw [hmap]
              simp [PrefAll, List.append_assoc]
        _ = Pref ++ [W_prev, P_L, P_M, P_R] ++ Suf := by
              rw [hPrefAll_eq]
              simp [List.append_assoc]

    have hOtherX : ∀ j : Fin X₁.length, j ≠ i₁ →
        X₁[j.val]'j.isLt = X₂[j.val]'(hlen ▸ j.isLt) := by
      intro j hj
      have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      simp [X₁, X₂, gridLinkAt, List.getElem_set_ne hne]

    have hIntX₁ : plPolyImage (X₁[i₁.val]'i₁.isLt) ∩
        convexHull ℝ ({P_L, P_M, P_R} : Set R3) = segment ℝ P_L P_R := by
      rw [hX₁_raw]
      exact hInt_sub

    have hpL_le : p_L.1 + p_L.2 ≤ K := hPath₁.2.2.2.1 p_L (by simp [path₁])
    have hpR_le : p_R.1 + p_R.2 ≤ K := hPath₁.2.2.2.1 p_R (by simp [path₁])
    have hPL_mem : P_L ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      (hGrid.2.2.2.2.1 p_L.1 p_L.2 hpL_le).1
    have hPM_mem : P_M ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      (hGrid.2.2.2.2.1 p_M.1 p_M.2 hpM_le).1
    have hPR_mem : P_R ∈ convexHull ℝ ({A, B, C} : Set R3) :=
      (hGrid.2.2.2.2.1 p_R.1 p_R.2 hpR_le).1
    have hSubHull : convexHull ℝ ({P_L, P_M, P_R} : Set R3) ⊆
        convexHull ℝ ({A, B, C} : Set R3) := by
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hPL_mem
      · exact hPM_mem
      · exact hPR_mem

    have hDisjX₁ : ∀ j : Fin X₁.length, j ≠ i₁ →
        Disjoint (plPolyImage (X₁[j.val]'j.isLt))
          (convexHull ℝ ({P_L, P_M, P_R} : Set R3)) := by
      intro j hj
      have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      have hj₀ : j.val < polys₀.length := hlen_X₁ ▸ j.isLt
      have hget : X₁[j.val]'j.isLt = polys₀[j.val]'hj₀ := by
        simp [X₁, gridLinkAt, List.getElem_set_ne hne]
      rw [hget]
      have hj_ne_i : (⟨j.val, hj₀⟩ : Fin polys₀.length) ≠ i :=
        fun heq => hne (congrArg Fin.val heq).symm
      exact Disjoint.mono_right hSubHull (hDisj₀ ⟨j.val, hj₀⟩ hj_ne_i)

    have hMidOther : ∀ c : Fin X₁.length, c ≠ i₁ →
        let Pc := X₁[c.val]'c.isLt
        let q₀ := projXY (Pc.getD 0 0)
        let q₁ := projXY (Pc.getD 1 0)
        let q₂ := projXY (Pc.getD 2 0)
        2 * δ₀ < ‖((q₀.1 + q₁.1) / 2, (q₀.2 + q₁.2) / 2) -
                  ((q₁.1 + q₂.1) / 2, (q₁.2 + q₂.2) / 2)‖ := by
      intro c hc
      have hne : i.val ≠ c.val := fun heq => hc (Fin.ext heq.symm)
      have hc₀ : c.val < polys₀.length := hlen_X₁ ▸ c.isLt
      have hPc : X₁[c.val]'c.isLt = polys₀.getD c.val [] := by
        simp [X₁, gridLinkAt, List.getElem_set_ne hne, List.getD,
          List.getElem?_eq_getElem hc₀]
      have hbound := hRad.2.2.2.2.2.2 c.val hc₀ hne.symm
      dsimp only at hbound ⊢
      rwa [hPc]

    have ⟨hDetSub, hSideML, hSideRM, hSideRL, _, _, _⟩ := hSub
    obtain ⟨s, iY, hiY_val, hs_i, hs_lt, hCh₁, hCh₂, hCom⟩ :=
      subtri_cyclic_midpoint_align X₁ X₂ hlen i₁ Pref W_prev P_L P_M P_R Suf δ₀
        hRegX₁ hRegX₂ hX₁_i hX₂_i hOtherX hDetSub hIntX₁ hDisjX₁
        hRad.1 hSideML hSideRM hSideRL hMid_prev hMidOther

    have hiY_i : iY.val = i.val := hiY_val

    have hClass := aligned_grid_subtri_classify
      polys₀ i M A B C K δ₀ G pre suf p_L p_M p_R s
      (rotLink X₁ (fun c => s c.val)) (rotLink X₂ (fun c => s c.val)) iY
      hReg₀ hM_len hP₀_i hDet hRad hGrid hPath₁ hpM_le hfM hfR hSub
      rfl hs_i hs_lt hiY_i hCom

    have hSubStepY : SubTriStep
        (rotLink X₁ (fun c => s c.val))
        (rotLink X₂ (fun c => s c.val)) := by
      rcases hClass with hAtom | hLoc
      · exact Or.inl (Or.inl hAtom)
      · exact Or.inr (Or.inl hLoc)

    exact Relation.ReflTransGen.trans (sym_to_sub hCh₁)
      (Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single hSubStepY)
        (sub_chain_symm (sym_to_sub hCh₂)))

  have hComb := combinatorial_grid_shelling_chain
    polys₀ i M A B C K δ₀ G R hGrid hR_symm hR_step
  have hFlat : R
      ((List.range (K + 1)).map (fun k => (0, k)))
      ((List.range K).map (fun r => (r, 0)) ++
        (List.range (K + 1)).map (fun j => (K - j, j))) :=
    hR_flatten hComb

  dsimp only [R, gridLinkAt] at hFlat
  have hStart :
      M ++ ((List.range (K + 1)).map (fun k => ((0 : ℕ), k))).map (fun p : ℕ × ℕ => G p.1 p.2) =
        M ++ (List.range (K + 1)).map (fun k => G 0 k) := by
    simp only [List.map_map]
    rfl
  have hEnd :
      M ++ (((List.range K).map (fun r => (r, (0 : ℕ))) ++
          (List.range (K + 1)).map (fun j => (K - j, j))).map (fun p : ℕ × ℕ => G p.1 p.2)) =
        M ++ (List.range K).map (fun r => G r 0) ++
          (List.range (K + 1)).map (fun j => G (K - j) j) := by
    simp only [List.map_append, List.map_map, List.append_assoc]
    rfl
  rwa [hStart, hEnd] at hFlat


theorem regular_tri_to_local_subtriangles : ∀ (polys₁ polys₂ : List (List R3)),
      RegularTriangleExpand polys₁ polys₂ →
      Relation.ReflTransGen
        (fun X Y => SymAtomicRegularStep X Y ∨ LocalSubTriExpand X Y ∨ LocalSubTriExpand Y X)
        polys₁ polys₂ :=
by
  intro polys₁ polys₂ hExp
  change Relation.ReflTransGen SubTriStep polys₁ polys₂

  have sym_to_sub : ∀ {X Y : List (List R3)},
      Relation.ReflTransGen SymAtomicRegularStep X Y →
      Relation.ReflTransGen SubTriStep X Y := by
    intro X Y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (Or.inl hbc)

  have sub_step_symm : ∀ {X Y : List (List R3)}, SubTriStep X Y → SubTriStep Y X := by
    intro X Y h
    rcases h with (hFwd | hBwd) | hLocFwd | hLocBwd
    · exact Or.inl (Or.inr hFwd)
    · exact Or.inl (Or.inl hBwd)
    · exact Or.inr (Or.inr hLocFwd)
    · exact Or.inr (Or.inl hLocBwd)

  have sub_chain_symm : ∀ {X Y : List (List R3)},
      Relation.ReflTransGen SubTriStep X Y →
      Relation.ReflTransGen SubTriStep Y X := by
    intro X Y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (sub_step_symm hbc)) ih

  have projXY_add : ∀ x y : R3, projXY (x + y) = projXY x + projXY y := by
    intro x y
    ext <;> simp [projXY]

  have projXY_smul : ∀ (r : ℝ) (x : R3), projXY (r • x) = r • projXY x := by
    intro r x
    ext <;> simp [projXY]

  have lin_div_eq : ∀ (x y₁ a₁ y₂ a₂ d target : ℝ),
      d ≠ 0 → x * d + y₁ * a₁ + y₂ * a₂ = target * d →
      target = x + (y₁ / d) * a₁ + (y₂ / d) * a₂ := by
    intro x y₁ a₁ y₂ a₂ d target hd h
    apply mul_right_cancel₀ hd
    calc target * d
        = x * d + y₁ * a₁ + y₂ * a₂ := h.symm
      _ = x * d + (y₁ / d * d) * a₁ + (y₂ / d * d) * a₂ := by
          rw [div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
      _ = (x + (y₁ / d) * a₁ + (y₂ / d) * a₂) * d := by ring

  have bary_decomp_2D : ∀ (u w v p : ℝ × ℝ),
      det2D (w - u) (v - u) ≠ 0 →
      p = u + baryCoordB u w v p • (w - u) + baryCoordC u w v p • (v - u) := by
    intro u w v p hdet
    have hdet' : (w.1 - u.1) * (v.2 - u.2) - (w.2 - u.2) * (v.1 - u.1) ≠ 0 := hdet
    ext <;>
    · dsimp only [baryCoordB, baryCoordC, det2D, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact lin_div_eq _ _ _ _ _ _ _ hdet' (by ring)

  have bary_unique_2D : ∀ (a b c p : ℝ × ℝ) (β γ : ℝ),
      det2D (b - a) (c - a) ≠ 0 →
      p = a + β • (b - a) + γ • (c - a) →
      baryCoordB a b c p = β ∧ baryCoordC a b c p = γ := by
    intro a b c p β γ hdet hp
    have hdet' : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0 := hdet
    subst hp
    constructor <;>
    · dsimp only [baryCoordB, baryCoordC, det2D, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact (div_eq_iff hdet').mpr (by ring)

  have bary_affine_2D : ∀ (a b c p q : ℝ × ℝ) (t₁ t₂ : ℝ),
      t₁ + t₂ = 1 →
      baryCoordB a b c (t₁ • p + t₂ • q) = t₁ * baryCoordB a b c p + t₂ * baryCoordB a b c q ∧
      baryCoordC a b c (t₁ • p + t₂ • q) = t₁ * baryCoordC a b c p + t₂ * baryCoordC a b c q ∧
      baryCoordA a b c (t₁ • p + t₂ • q) = t₁ * baryCoordA a b c p + t₂ * baryCoordA a b c q := by
    intro a b c p q t₁ t₂ ht
    have ht₂ : t₂ = 1 - t₁ := by linarith
    subst ht₂
    have hB : baryCoordB a b c (t₁ • p + (1 - t₁) • q) =
        t₁ * baryCoordB a b c p + (1 - t₁) * baryCoordB a b c q := by
      dsimp only [baryCoordB, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hC : baryCoordC a b c (t₁ • p + (1 - t₁) • q) =
        t₁ * baryCoordC a b c p + (1 - t₁) * baryCoordC a b c q := by
      dsimp only [baryCoordC, det2D, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨hB, hC, ?_⟩
    dsimp only [baryCoordA]
    rw [hB, hC]
    ring

  have convex_bary_le_zero : ∀ (a b c : ℝ × ℝ) (wA wB wC : ℝ),
      Convex ℝ {x : R3 |
        wA * baryCoordA a b c (projXY x) +
        wB * baryCoordB a b c (projXY x) +
        wC * baryCoordC a b c (projXY x) ≤ 0} := by
    intro a b c wA wB wC x hx y hy t₁ t₂ ht₁ ht₂ ht
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [projXY_add, projXY_smul, projXY_smul]
    obtain ⟨hB, hC, hA⟩ := bary_affine_2D a b c (projXY x) (projXY y) t₁ t₂ ht
    rw [hA, hB, hC]
    nlinarith

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          V.getD ((Int.floor t).toNat % V.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V h t ht
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    rw [dif_neg h]
    dsimp only
    have hs : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    simp only [hs, getElem_eq_getD_zero]

  have plCurve_edge_alpha : ∀ (V : List R3) (m : ℕ) (hm1 : m + 1 < V.length)
      (α : ℝ), α ∈ Set.Ico (0 : ℝ) 1 →
      plCurve V ((m : ℝ) + α) =
        (1 - α) • (V[m]'(Nat.lt_of_succ_lt hm1)) + α • (V[m + 1]'hm1) := by
    intro V m hm1 α ⟨hα0, hα1⟩
    have hm1_r : (m : ℝ) + 1 < (V.length : ℝ) := by exact_mod_cast hm1
    have ht_mem : (m : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨by positivity, by linarith⟩
    have hV_ne : V.length ≠ 0 := by omega
    rw [plCurve_Ico_eq V hV_ne ((m : ℝ) + α) ht_mem]
    have hfl : Int.floor ((m : ℝ) + α) = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hnat : (Int.floor ((m : ℝ) + α)).toNat = m := by
      rw [hfl]
      exact Int.toNat_natCast m
    have hmod0 : m % V.length = m := Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hm1)
    have hmod1 : (m + 1) % V.length = m + 1 := Nat.mod_eq_of_lt hm1
    rw [hnat, hmod0, hmod1, ← getElem_eq_getD_zero V m (Nat.lt_of_succ_lt hm1),
        ← getElem_eq_getD_zero V (m + 1) hm1]
    have hsub : (m : ℝ) + α - (m : ℝ) = α := by ring
    rw [hsub]

  have plCurve_vert : ∀ (V : List R3) (m : ℕ) (hm : m < V.length),
      plCurve V (m : ℝ) = V[m]'hm := by
    intro V m hm
    have ht_mem : (m : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨Nat.cast_nonneg m, Nat.cast_lt.mpr hm⟩
    have hV_ne : V.length ≠ 0 := by omega
    rw [plCurve_Ico_eq V hV_ne (m : ℝ) ht_mem]
    have hnat : (Int.floor (m : ℝ)).toNat = m := by simp
    have hmod0 : m % V.length = m := Nat.mod_eq_of_lt hm
    rw [hnat, hmod0, ← getElem_eq_getD_zero V m hm]
    simp

  have seg_sub_plPolyImage : ∀ (L₁ : List R3) (U V : R3) (L₂ : List R3),
      segment ℝ U V ⊆ plPolyImage (L₁ ++ [U, V] ++ L₂) := by
    intro L₁ U V L₂ x hx
    set P := L₁ ++ [U, V] ++ L₂
    set m := L₁.length
    have hm1 : m + 1 < P.length := by simp [P, m]
    have hPm : P[m]'(Nat.lt_of_succ_lt hm1) = U := by
      simp [P, m]
    have hPm1 : P[m + 1]'hm1 = V := by
      have h1 : (L₁ ++ [U, V])[m + 1]'(by simp [m]) = V := by
        rw [List.getElem_append_right (by simp [m])]
        simp [m]
      rw [List.getElem_append_left (by simp [m])]
      exact h1
    rw [segment_eq_image] at hx
    rcases hx with ⟨α, ⟨hα0, hα1⟩, hα_eq⟩
    dsimp only at hα_eq
    subst hα_eq
    rcases lt_or_eq_of_le hα1 with hα_lt | rfl
    · refine ⟨(m : ℝ) + α, ?_, ?_⟩
      · have hm1_r : (m : ℝ) + 1 < (P.length : ℝ) := by exact_mod_cast hm1
        exact ⟨by positivity, by linarith⟩
      · rw [plCurve_edge_alpha P m hm1 α ⟨hα0, hα_lt⟩, hPm, hPm1]
    · refine ⟨((m + 1 : ℕ) : ℝ), ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hm1⟩, ?_⟩
      rw [plCurve_vert P (m + 1) hm1, hPm1]
      simp

  have mem_plPolyImage_append_inter : ∀ (M N : List R3) (A B C : R3),
      1 ≤ M.length →
      2 ≤ N.length →
      (∀ h0 : 0 < N.length, N[0]'h0 = A) →
      (∀ hL : N.length - 1 < N.length, N[N.length - 1]'hL = C) →
      IsSimplePoly (M ++ [A, C]) →
      plPolyImage (M ++ [A, C]) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
      ∀ x ∈ plPolyImage (M ++ N), x ∈ convexHull ℝ ({A, B, C} : Set R3) →
        x = C ∨ ∃ (r : ℕ) (hr : r + 1 < N.length),
          x ∈ segment ℝ (N[r]'(Nat.lt_of_succ_lt hr)) (N[r + 1]'hr) := by
    intro M N A B C hM1 hN2 hN0 hNL hSimple0 hInt0 x hx_img hx_conv
    rcases hx_img with ⟨t, ht_mem, rfl⟩
    set P := M ++ N
    set P₀ := M ++ [A, C]
    have hP_len : P.length = M.length + N.length := List.length_append
    have hP₀_len : P₀.length = M.length + 2 := List.length_append
    have hP_ne : P.length ≠ 0 := by omega
    have hP₀_ne : P₀.length ≠ 0 := by omega
    have hz_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht_mem.1
    have hz_lt : Int.floor t < (P.length : ℤ) := Int.floor_lt.mpr ht_mem.2
    set k : ℕ := (Int.floor t).toNat
    have hk_z : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hz_nonneg
    have hk_lt : k < P.length := by omega
    have hk_le_t : (k : ℝ) ≤ t := by
      have := Int.floor_le t
      exact_mod_cast (hk_z.symm ▸ this)
    have ht_lt_k1 : t < (k : ℝ) + 1 := by
      have := Int.lt_floor_add_one t
      exact_mod_cast (hk_z.symm ▸ this)
    set α : ℝ := t - (k : ℝ)
    have hα0 : 0 ≤ α := by dsimp [α]; linarith
    have hα1 : α < 1 := by dsimp [α]; linarith
    have h_val : plCurve P t =
        (1 - α) • P.getD (k % P.length) 0 + α • P.getD ((k + 1) % P.length) 0 :=
      plCurve_Ico_eq P hP_ne t ht_mem
    have hk_mod : k % P.length = k := Nat.mod_eq_of_lt hk_lt

    have ext_hit_C : ∀ s : ℝ,
        s ∈ Set.Ico (0 : ℝ) (P₀.length : ℝ) →
        (s < (M.length : ℝ) ∨ ((M.length + 1 : ℕ) : ℝ) ≤ s) →
        plCurve P₀ s ∈ convexHull ℝ ({A, B, C} : Set R3) →
        plCurve P₀ s = C := by
      intro s hs_mem hs_out hs_conv
      have hs_seg : plCurve P₀ s ∈ segment ℝ A C := by
        rw [← hInt0]
        exact ⟨⟨s, hs_mem, rfl⟩, hs_conv⟩
      rw [segment_eq_image] at hs_seg
      rcases hs_seg with ⟨β, ⟨hβ0, hβ1⟩, hβ_eq⟩
      dsimp only at hβ_eq
      rcases lt_or_eq_of_le hβ1 with hβ_lt | rfl
      · exfalso
        have hm1_P₀ : M.length + 1 < P₀.length := by omega
        have hP₀_m : P₀[M.length]'(Nat.lt_of_succ_lt hm1_P₀) = A := by simp [P₀]
        have hP₀_m1 : P₀[M.length + 1]'hm1_P₀ = C := by simp [P₀]
        set s' : ℝ := (M.length : ℝ) + β
        have hs'_mem : s' ∈ Set.Ico (0 : ℝ) (P₀.length : ℝ) := by
          have : (M.length : ℝ) + 1 < (P₀.length : ℝ) := by exact_mod_cast hm1_P₀
          exact ⟨by dsimp [s']; positivity, by dsimp [s']; linarith⟩
        have hs'_eq : plCurve P₀ s' = plCurve P₀ s := by
          rw [plCurve_edge_alpha P₀ M.length hm1_P₀ β ⟨hβ0, hβ_lt⟩, hP₀_m, hP₀_m1, hβ_eq]
        have h_eq_param := hSimple0.2 s' hs'_mem s hs_mem hs'_eq
        rcases hs_out with hs_lo | hs_hi
        · dsimp [s'] at h_eq_param; linarith
        · have : ((M.length + 1 : ℕ) : ℝ) = (M.length : ℝ) + 1 := by push_cast; ring
          dsimp [s'] at h_eq_param; linarith
      · rw [← hβ_eq]
        simp

    by_cases hk_M : k < M.length
    · left
      have ht_M : t < (M.length : ℝ) := by
        have hk1_M : (k : ℝ) + 1 ≤ (M.length : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt hk_M)
        linarith
      have ht_P₀ : t ∈ Set.Ico (0 : ℝ) (P₀.length : ℝ) := by
        have hM_P₀ : (M.length : ℝ) < (P₀.length : ℝ) := by
          exact_mod_cast (show M.length < P₀.length by omega)
        exact ⟨ht_mem.1, lt_trans ht_M hM_P₀⟩
      have h_eq_P₀ : plCurve P t = plCurve P₀ t := by
        rw [h_val, plCurve_Ico_eq P₀ hP₀_ne t ht_P₀]
        have hk_mod₀ : k % P₀.length = k := Nat.mod_eq_of_lt (by omega)
        have hk1_mod : (k + 1) % P.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        have hk1_mod₀ : (k + 1) % P₀.length = k + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hk_mod, hk_mod₀, hk1_mod, hk1_mod₀,
            ← getElem_eq_getD_zero P k hk_lt,
            ← getElem_eq_getD_zero P₀ k (by omega),
            ← getElem_eq_getD_zero P (k + 1) (by omega),
            ← getElem_eq_getD_zero P₀ (k + 1) (by omega)]
        have hv0 : P[k]'hk_lt = P₀[k]'(by omega) := by
          simp [P, P₀, List.getElem_append_left hk_M]
        have hv1 : P[k + 1]'(by omega) = P₀[k + 1]'(by omega) := by
          by_cases hk1 : k + 1 < M.length
          · simp [P, P₀, List.getElem_append_left hk1]
          · have hkeq : k + 1 = M.length := by omega
            simp only [P, P₀, hkeq, List.getElem_append_right (le_refl M.length), Nat.sub_self]
            rw [hN0 (by omega)]
            rfl
        rw [hv0, hv1]
      rw [h_eq_P₀] at hx_conv ⊢
      exact ext_hit_C t ht_P₀ (Or.inl ht_M) hx_conv
    · by_cases hk_int : k < M.length + N.length - 1
      · right
        set r := k - M.length
        have hr1 : r + 1 < N.length := by omega
        have hk_eq : k = M.length + r := by omega
        have hk1_mod : (k + 1) % P.length = M.length + (r + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        refine ⟨r, hr1, ?_⟩
        rw [h_val, hk_mod, hk1_mod,
            ← getElem_eq_getD_zero P k hk_lt,
            ← getElem_eq_getD_zero P (M.length + (r + 1)) (by omega)]
        have hPr : P[k]'hk_lt = N[r]'(Nat.lt_of_succ_lt hr1) := by
          simp [P, hk_eq, List.getElem_append_right (Nat.le_add_right M.length r)]
        have hPr1 : P[M.length + (r + 1)]'(by omega) = N[r + 1]'hr1 := by
          simp [P, List.getElem_append_right (Nat.le_add_right M.length (r + 1))]
        rw [hPr, hPr1, segment_eq_image]
        exact ⟨α, ⟨hα0, hα1.le⟩, rfl⟩
      · left
        have hk_last : k = M.length + N.length - 1 := by omega
        have hk1_mod : (k + 1) % P.length = 0 := by
          have : k + 1 = P.length := by omega
          rw [this, Nat.mod_self]
        set s : ℝ := ((M.length + 1 : ℕ) : ℝ) + α
        have hs_mem : s ∈ Set.Ico (0 : ℝ) (P₀.length : ℝ) := by
          have h1 : ((M.length + 1 : ℕ) : ℝ) + 1 = (P₀.length : ℝ) := by
            rw [hP₀_len]; push_cast; ring
          exact ⟨by dsimp [s]; positivity, by dsimp [s]; linarith⟩
        have hs_hi : ((M.length + 1 : ℕ) : ℝ) ≤ s := by dsimp [s]; linarith
        have h_eq_P₀ : plCurve P t = plCurve P₀ s := by
          rw [h_val, hk_mod, hk1_mod,
              ← getElem_eq_getD_zero P k hk_lt,
              ← getElem_eq_getD_zero P 0 (by omega),
              plCurve_Ico_eq P₀ hP₀_ne s hs_mem]
          have hfl_s : Int.floor s = ((M.length + 1 : ℕ) : ℤ) := by
            rw [Int.floor_eq_iff]
            exact ⟨by dsimp [s]; push_cast; linarith, by dsimp [s]; push_cast; linarith⟩
          have hnat_s : (Int.floor s).toNat = M.length + 1 := by
            rw [hfl_s]
            exact Int.toNat_natCast (M.length + 1)
          have hmod_s0 : (M.length + 1) % P₀.length = M.length + 1 := Nat.mod_eq_of_lt (by omega)
          have hmod_s1 : (M.length + 1 + 1) % P₀.length = 0 := by
            rw [hP₀_len, Nat.mod_self]
          have hsub_s : s - ((M.length + 1 : ℕ) : ℝ) = α := by dsimp [s]; ring
          rw [hnat_s, hmod_s0, hmod_s1, hsub_s,
              ← getElem_eq_getD_zero P₀ (M.length + 1) (by omega),
              ← getElem_eq_getD_zero P₀ 0 (by omega)]
          have hv0 : P[k]'hk_lt = P₀[M.length + 1]'(by omega) := by
            have hPk : P[k]'hk_lt = C := by
              have hge : M.length ≤ k := by omega
              simp only [P, List.getElem_append_right hge]
              have hsub_eq : k - M.length = N.length - 1 := by omega
              simpa [hsub_eq] using hNL (by omega)
            have hP₀k : P₀[M.length + 1]'(by omega) = C := by simp [P₀]
            rw [hPk, hP₀k]
          have hv1 : P[0]'(by omega) = P₀[0]'(by omega) := by
            simp [P, P₀, List.getElem_append_left hM1]
          rw [hv0, hv1]
        rw [h_eq_P₀] at hx_conv ⊢
        exact ext_hit_C s hs_mem (Or.inr hs_hi) hx_conv

  obtain ⟨polys₀, polys₂', hlen, i, M, A, B, C,
    hCh₁, hCh₂, hReg₀, hReg₂', hM_len, hP₀_i, hP₂_i,
    hOther, hDet, hInt₀, hDisj₀⟩ :=
    tail_align_and_midpoint_elimination polys₁ polys₂ hExp

  have hSimple₀_i : IsSimplePoly (M ++ [A, C]) := by
    rw [← hP₀_i]
    exact hReg₀.1.2.1 _ (List.getElem_mem i.isLt)

  have hInt₀_MAC : plPolyImage (M ++ [A, C]) ∩ convexHull ℝ ({A, B, C} : Set R3) =
      segment ℝ A C := by
    simpa [hP₀_i] using hInt₀

  have hOther_eq : ∀ j : Fin polys₀.length, j ≠ i →
      polys₀[j.val]'j.isLt = polys₂'[j.val]'(hlen ▸ j.isLt) :=
    fun j hj => (hOther j hj).1

  have hNoCol₀ : ∀ c : Fin polys₀.length, c ≠ i →
      ¬ AllMidpointsCollinear (polys₀[c.val]'c.isLt) :=
    fun c hc => (hOther c hc).2

  have hS4 := local_radius_and_interior_grid_construction
    polys₀ polys₂' hlen i M A B C hReg₀ hReg₂' hM_len hP₀_i hP₂_i hOther_eq hDet
  obtain ⟨δ₀, hRad⟩ := hS4.1
  have hδ₀_pos : 0 < δ₀ := hRad.1

  set a := projXY A
  set b := projXY B
  set c := projXY C
  have hDet2D : det2D (b - a) (c - a) ≠ 0 := hDet

  have hbary_a : baryCoordB a b c a = 0 ∧ baryCoordC a b c a = 0 ∧ baryCoordA a b c a = 1 := by
    obtain ⟨hB, hC⟩ := bary_unique_2D a b c a 0 0 hDet2D (by simp)
    exact ⟨hB, hC, by simp [baryCoordA, hB, hC]⟩

  have hbary_b : baryCoordB a b c b = 1 ∧ baryCoordC a b c b = 0 ∧ baryCoordA a b c b = 0 := by
    obtain ⟨hB, hC⟩ := bary_unique_2D a b c b 1 0 hDet2D (by simp)
    exact ⟨hB, hC, by simp [baryCoordA, hB, hC]⟩

  have hbary_c : baryCoordB a b c c = 0 ∧ baryCoordC a b c c = 1 ∧ baryCoordA a b c c = 0 := by
    obtain ⟨hB, hC⟩ := bary_unique_2D a b c c 0 1 hDet2D (by simp)
    exact ⟨hB, hC, by simp [baryCoordA, hB, hC]⟩

  set sideSum := 2 * (‖b - a‖ + ‖c - a‖)
  set K : ℕ := max 3 (Nat.ceil (sideSum / δ₀))
  have hK_ge3 : 3 ≤ K := le_max_left 3 _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : 0 < K := by omega
    exact Nat.cast_pos.mpr this
  have hK_diam : sideSum ≤ (K : ℝ) * δ₀ := by
    have h1 : sideSum / δ₀ ≤ (Nat.ceil (sideSum / δ₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (sideSum / δ₀) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_max_right 3 (Nat.ceil (sideSum / δ₀))
    exact (div_le_iff₀ hδ₀_pos).mp (le_trans h1 h2)

  set η_max : ℝ := 1 / (40 * (K : ℝ))
  have hη_pos : 0 < η_max := by dsimp [η_max]; positivity

  have hA_mem_ABC : A ∈ convexHull ℝ ({A, B, C} : Set R3) :=
    subset_convexHull ℝ ({A, B, C} : Set R3) (by simp)
  have hB_mem_ABC : B ∈ convexHull ℝ ({A, B, C} : Set R3) :=
    subset_convexHull ℝ ({A, B, C} : Set R3) (by simp)
  have hC_mem_ABC : C ∈ convexHull ℝ ({A, B, C} : Set R3) :=
    subset_convexHull ℝ ({A, B, C} : Set R3) (by simp)
  have hSegAC_sub_ABC : segment ℝ A C ⊆ convexHull ℝ ({A, B, C} : Set R3) :=
    (convex_convexHull ℝ ({A, B, C} : Set R3)).segment_subset hA_mem_ABC hC_mem_ABC

  
  set anchor₁ : Set (ℝ × ℝ) := {a, b, c}
  have hAnchor₁_fin : anchor₁.Finite := by
    dsimp [anchor₁]
    exact ((Set.finite_singleton c).insert b).insert a

  obtain ⟨gAC, hgAC_0, hgAC_K, hgAC_int, hReg_start, hCh_AC⟩ :=
    parabolic_edge_subdivision polys₀ polys₀ i i M.length K M A B C []
      b anchor₁ η_max hReg₀ hReg₀ hM_len hM_len hK_ge3 hη_pos hAnchor₁_fin
      hNoCol₀ (by simpa using hP₀_i) hDet hInt₀ hDisj₀

  
  set W₂ : R3 := (1 / 2 : ℝ) • (A + C)
  have hW₂_proj : projXY W₂ = (1 / 2 : ℝ) • (a + c) := by
    dsimp [W₂, a, c]
    rw [projXY_smul, projXY_add]
  have hW₂_mem_ABC : W₂ ∈ convexHull ℝ ({A, B, C} : Set R3) := by
    apply hSegAC_sub_ABC
    rw [segment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp [W₂]
    rw [smul_add]
    norm_num
  have hConv₂_sub_ABC : convexHull ℝ ({A, W₂, B} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hA_mem_ABC
    · exact hW₂_mem_ABC
    · exact hB_mem_ABC
  have hDet₂ : det2XY A W₂ B ≠ 0 := by
    have h_eq : det2XY A W₂ B = -(1 / 2 : ℝ) * det2XY A B C := by
      unfold det2XY
      rw [hW₂_proj]
      dsimp only [a, b, c, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h_eq]
    exact mul_ne_zero (by norm_num) hDet

  let i₂ : Fin polys₂'.length := ⟨i.val, hlen ▸ i.isLt⟩
  have hNoCol₂ : ∀ c_idx : Fin polys₂'.length, c_idx ≠ i₂ →
      ¬ AllMidpointsCollinear (polys₂'[c_idx.val]'c_idx.isLt) := by
    intro c_idx hc
    let c₀ : Fin polys₀.length := ⟨c_idx.val, hlen.symm ▸ c_idx.isLt⟩
    have hc₀ : c₀ ≠ i := by
      intro heq
      apply hc
      have hv0 := congrArg Fin.val heq
      exact Fin.ext hv0
    rw [← hOther_eq c₀ hc₀]
    exact hNoCol₀ c₀ hc₀

  have hDisj₂ : ∀ j : Fin polys₂'.length, j ≠ i₂ →
      Disjoint (plPolyImage (polys₂'[j.val]'j.isLt)) (convexHull ℝ ({A, W₂, B} : Set R3)) := by
    intro j hj
    let j₀ : Fin polys₀.length := ⟨j.val, hlen.symm ▸ j.isLt⟩
    have hj₀ : j₀ ≠ i := by
      intro heq
      apply hj
      have hv0 := congrArg Fin.val heq
      exact Fin.ext hv0
    rw [← hOther_eq j₀ hj₀]
    exact Disjoint.mono_right hConv₂_sub_ABC (hDisj₀ j₀ hj₀)

  have hP₂_split : polys₂'[i₂.val]'i₂.isLt = M ++ [A, B] ++ [C] := by
    simpa [i₂] using hP₂_i

  have hInt₂ : plPolyImage (polys₂'[i₂.val]'i₂.isLt) ∩ convexHull ℝ ({A, W₂, B} : Set R3) =
      segment ℝ A B := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx_img, hx_conv₂⟩
      rw [show polys₂'[i₂.val]'i₂.isLt = M ++ [A, B, C] from hP₂_i] at hx_img
      have hx_conv₀ : x ∈ convexHull ℝ ({A, B, C} : Set R3) := hConv₂_sub_ABC hx_conv₂
      have h_ineq : (-1 : ℝ) * baryCoordA a b c (projXY x) +
          0 * baryCoordB a b c (projXY x) +
          1 * baryCoordC a b c (projXY x) ≤ 0 := by
        have h_sub : convexHull ℝ ({A, W₂, B} : Set R3) ⊆
            {z : R3 | (-1 : ℝ) * baryCoordA a b c (projXY z) +
              0 * baryCoordB a b c (projXY z) +
              1 * baryCoordC a b c (projXY z) ≤ 0} := by
          apply convexHull_min _ (convex_bary_le_zero a b c (-1) 0 1)
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · change (-1 : ℝ) * baryCoordA a b c a +
              0 * baryCoordB a b c a + 1 * baryCoordC a b c a ≤ 0
            rw [hbary_a.1, hbary_a.2.1, hbary_a.2.2]
            linarith
          · simp only [Set.mem_setOf_eq, hW₂_proj]
            have hw₂_eq : (1 / 2 : ℝ) • (a + c) = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • c := smul_add _ a c
            rw [hw₂_eq]
            obtain ⟨hB, hC, hA⟩ := bary_affine_2D a b c a c (1 / 2) (1 / 2) (by norm_num)
            rw [hA, hB, hC, hbary_a.1, hbary_a.2.1, hbary_a.2.2,
                hbary_c.1, hbary_c.2.1, hbary_c.2.2]
            linarith
          · change (-1 : ℝ) * baryCoordA a b c b +
              0 * baryCoordB a b c b + 1 * baryCoordC a b c b ≤ 0
            rw [hbary_b.1, hbary_b.2.1, hbary_b.2.2]
            linarith
        exact h_sub hx_conv₂
      have h_cases := mem_plPolyImage_append_inter M [A, B, C] A B C hM_len (by simp)
        (fun _ => rfl) (fun _ => rfl) hSimple₀_i hInt₀_MAC x hx_img hx_conv₀
      rcases h_cases with hxC | ⟨r, hr, hxr⟩
      · exfalso
        rw [hxC] at h_ineq
        change (-1 : ℝ) * baryCoordA a b c c +
          0 * baryCoordB a b c c + 1 * baryCoordC a b c c ≤ 0 at h_ineq
        rw [hbary_c.1, hbary_c.2.1, hbary_c.2.2] at h_ineq
        linarith
      · have hr_cases : r = 0 ∨ r = 1 := by simp at hr; omega
        rcases hr_cases with rfl | rfl
        · simpa using hxr
        · have hx_BC : x ∈ segment ℝ B C := by simpa using hxr
          rw [segment_eq_image] at hx_BC
          rcases hx_BC with ⟨t, ⟨ht0, ht1⟩, hxt⟩
          dsimp only at hxt
          rw [← hxt, projXY_add, projXY_smul, projXY_smul] at h_ineq
          obtain ⟨hB, hC, hA⟩ := bary_affine_2D a b c b c (1 - t) t (by ring)
          rw [hA, hB, hC, hbary_b.1, hbary_b.2.1, hbary_b.2.2,
              hbary_c.1, hbary_c.2.1, hbary_c.2.2] at h_ineq
          have ht_zero : t = 0 := by linarith
          rw [← hxt, ht_zero]
          simpa using right_mem_segment ℝ A B
    · refine Set.subset_inter ?_ ?_
      · rw [hP₂_split]
        exact seg_sub_plPolyImage M A B [C]
      · exact (convex_convexHull ℝ ({A, W₂, B} : Set R3)).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

  set anchor₂ : Set (ℝ × ℝ) :=
    anchor₁ ∪ Set.range (fun j : Fin (K + 1) => projXY (gAC j.val))
  have hAnchor₂_fin : anchor₂.Finite :=
    hAnchor₁_fin.union (Set.finite_range _)

  obtain ⟨gAB, hgAB_0, hgAB_K, hgAB_int, hReg_AB, hCh_AB⟩ :=
    parabolic_edge_subdivision polys₂' polys₀ i₂ i M.length K M A W₂ B [C]
      b anchor₂ η_max hReg₂' hReg₀ hM_len hM_len hK_ge3 hη_pos hAnchor₂_fin
      hNoCol₂ hP₂_split hDet₂ hInt₂ hDisj₂

  have hgAB_bary : ∀ k : ℕ, 1 ≤ k → k < K →
      |baryCoordB a b c (projXY (gAB k)) - (k : ℝ) / (K : ℝ)| < 1 / (40 * (K : ℝ)) ∧
      baryCoordC a b c (projXY (gAB k)) ∈ Set.Ioo (0 : ℝ) (1 / (80 * (K : ℝ))) := by
    intro k hk1 hkK
    obtain ⟨_, hμV, hμW, _, _, _⟩ := hgAB_int k hk1 hkK
    set p := projXY (gAB k)
    set μW := baryCoordB a (projXY W₂) b p
    set μV := baryCoordC a (projXY W₂) b p
    have hdet₂' : det2D (projXY W₂ - a) (b - a) ≠ 0 := hDet₂
    have hp_eq : p = a + μW • (projXY W₂ - a) + μV • (b - a) :=
      bary_decomp_2D a (projXY W₂) b p hdet₂'
    have hp_abc : p = a + μV • (b - a) + (μW / 2) • (c - a) := by
      rw [hp_eq, hW₂_proj]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    obtain ⟨hlB, hlC⟩ := bary_unique_2D a b c p μV (μW / 2) hDet2D hp_abc
    rw [hlB, hlC]
    refine ⟨hμV, ⟨by linarith [hμW.1], ?_⟩⟩
    have hη_eq : η_max / 2 = 1 / (80 * (K : ℝ)) := by dsimp [η_max]; ring
    linarith [hμW.2, hη_eq]

  have hgAB_sep : ∀ r : ℕ, r < K →
      0 < 3 * baryCoordA a b c (projXY (gAB r)) - baryCoordC a b c (projXY (gAB r)) := by
    intro r hrK
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · rw [hgAB_0]
      change 0 < 3 * baryCoordA a b c a - baryCoordC a b c a
      rw [hbary_a.2.1, hbary_a.2.2]
      norm_num
    · obtain ⟨hB_approx, hC_ioo⟩ := hgAB_bary r hr_pos hrK
      set lB := baryCoordB a b c (projXY (gAB r))
      set lC := baryCoordC a b c (projXY (gAB r))
      have hr_le : (r : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hrK)
      have hr_div : (r : ℝ) / (K : ℝ) ≤ 1 - 1 / (K : ℝ) := by
        rw [div_le_iff₀ hK_pos]
        have : (1 - 1 / (K : ℝ)) * (K : ℝ) = (K : ℝ) - 1 := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hK_pos.ne']
        linarith
      have hlB_hi : lB < 1 - 39 / (40 * (K : ℝ)) := by
        have h1 := (abs_lt.mp hB_approx).2
        have h2 : 1 / (K : ℝ) - 1 / (40 * (K : ℝ)) = 39 / (40 * (K : ℝ)) := by ring
        linarith
      have hlC_hi : lC < 1 / (80 * (K : ℝ)) := hC_ioo.2
      have h_pos : 0 < 1 / (80 * (K : ℝ)) := by positivity
      dsimp only [baryCoordA]
      change 0 < 3 * (1 - lB - lC) - lC
      have h3 : 3 * (39 / (40 * (K : ℝ))) - 4 * (1 / (80 * (K : ℝ))) =
          230 * (1 / (80 * (K : ℝ))) := by ring
      linarith

  
  set polys₂_AB := polys₂'.set i₂.val (M ++ (List.range (K + 1)).map gAB ++ [C])
  set W₃ : R3 := (1 / 4 : ℝ) • A + (3 / 4 : ℝ) • C
  have hW₃_proj : projXY W₃ = (1 / 4 : ℝ) • a + (3 / 4 : ℝ) • c := by
    dsimp [W₃, a, c]
    rw [projXY_add, projXY_smul, projXY_smul]
  have hW₃_mem_ABC : W₃ ∈ convexHull ℝ ({A, B, C} : Set R3) := by
    apply hSegAC_sub_ABC
    rw [segment_eq_image]
    refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp [W₃]
    norm_num
  have hConv₃_sub_ABC : convexHull ℝ ({B, W₃, C} : Set R3) ⊆ convexHull ℝ ({A, B, C} : Set R3) := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hB_mem_ABC
    · exact hW₃_mem_ABC
    · exact hC_mem_ABC
  have hDet₃ : det2XY B W₃ C ≠ 0 := by
    have h_eq : det2XY B W₃ C = -(1 / 4 : ℝ) * det2XY A B C := by
      unfold det2XY
      rw [hW₃_proj]
      dsimp only [a, b, c, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h_eq]
    exact mul_ne_zero (by norm_num) hDet

  have hlen_AB : polys₂_AB.length = polys₂'.length := List.length_set
  let i_AB : Fin polys₂_AB.length := ⟨i₂.val, by rw [hlen_AB]; exact i₂.isLt⟩
  set L₁_BC : List R3 := M ++ (List.range K).map gAB
  have hL₁_BC_len : 1 ≤ L₁_BC.length := by
    simp only [L₁_BC, List.length_append]
    omega

  have hRange_gAB : (List.range (K + 1)).map gAB = (List.range K).map gAB ++ [B] := by
    rw [List.range_succ, List.map_append, List.map_singleton, hgAB_K]

  have hP_AB_i : polys₂_AB[i_AB.val]'i_AB.isLt = L₁_BC ++ [B, C] ++ [] := by
    simp only [polys₂_AB, i_AB, List.getElem_set_self, hRange_gAB, L₁_BC, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append]

  have hNoCol_AB : ∀ c_idx : Fin polys₂_AB.length, c_idx ≠ i_AB →
      ¬ AllMidpointsCollinear (polys₂_AB[c_idx.val]'c_idx.isLt) := by
    intro c_idx hc
    have hne : i₂.val ≠ c_idx.val := fun heq => hc (Fin.ext heq.symm)
    have hget : polys₂_AB[c_idx.val]'c_idx.isLt = polys₂'[c_idx.val]'(hlen_AB ▸ c_idx.isLt) := by
      simp [polys₂_AB, hne]
    rw [hget]
    refine hNoCol₂ ⟨c_idx.val, hlen_AB ▸ c_idx.isLt⟩ ?_
    intro heq
    apply hc
    have hv0 := congrArg Fin.val heq
    exact Fin.ext hv0

  have hDisj_AB : ∀ j : Fin polys₂_AB.length, j ≠ i_AB →
      Disjoint (plPolyImage (polys₂_AB[j.val]'j.isLt)) (convexHull ℝ ({B, W₃, C} : Set R3)) := by
    intro j hj
    have hne : i₂.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
    have hget : polys₂_AB[j.val]'j.isLt = polys₂'[j.val]'(hlen_AB ▸ j.isLt) := by
      simp [polys₂_AB, hne]
    rw [hget]
    let j₀ : Fin polys₀.length := ⟨j.val, hlen.symm ▸ (hlen_AB ▸ j.isLt)⟩
    have hj₀ : j₀ ≠ i := by
      intro heq
      apply hj
      have hv0 := congrArg Fin.val heq
      exact Fin.ext hv0
    rw [← hOther_eq j₀ hj₀]
    exact Disjoint.mono_right hConv₃_sub_ABC (hDisj₀ j₀ hj₀)

  have hInt₃ : plPolyImage (polys₂_AB[i_AB.val]'i_AB.isLt) ∩ convexHull ℝ ({B, W₃, C} : Set R3) =
      segment ℝ B C := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx_img, hx_conv₃⟩
      set N_AB : List R3 := (List.range K).map gAB ++ [B, C]
      have hP_AB_N : polys₂_AB[i_AB.val]'i_AB.isLt = M ++ N_AB := by
        simpa [L₁_BC, N_AB, List.append_assoc] using hP_AB_i
      rw [hP_AB_N] at hx_img
      have hx_conv₀ : x ∈ convexHull ℝ ({A, B, C} : Set R3) := hConv₃_sub_ABC hx_conv₃
      have h_ineq : 3 * baryCoordA a b c (projXY x) +
          0 * baryCoordB a b c (projXY x) +
          (-1 : ℝ) * baryCoordC a b c (projXY x) ≤ 0 := by
        have h_sub : convexHull ℝ ({B, W₃, C} : Set R3) ⊆
            {z : R3 | 3 * baryCoordA a b c (projXY z) +
              0 * baryCoordB a b c (projXY z) +
              (-1 : ℝ) * baryCoordC a b c (projXY z) ≤ 0} := by
          apply convexHull_min _ (convex_bary_le_zero a b c 3 0 (-1))
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · change 3 * baryCoordA a b c b +
              0 * baryCoordB a b c b + (-1 : ℝ) * baryCoordC a b c b ≤ 0
            rw [hbary_b.1, hbary_b.2.1, hbary_b.2.2]
            linarith
          · simp only [Set.mem_setOf_eq, hW₃_proj]
            obtain ⟨hB, hC, hA⟩ := bary_affine_2D a b c a c (1 / 4) (3 / 4) (by norm_num)
            rw [hA, hB, hC, hbary_a.1, hbary_a.2.1, hbary_a.2.2,
                hbary_c.1, hbary_c.2.1, hbary_c.2.2]
            linarith
          · change 3 * baryCoordA a b c c +
              0 * baryCoordB a b c c + (-1 : ℝ) * baryCoordC a b c c ≤ 0
            rw [hbary_c.1, hbary_c.2.1, hbary_c.2.2]
            linarith
        exact h_sub hx_conv₃
      have hN_len : N_AB.length = K + 2 := by simp [N_AB]
      have hN0 : ∀ h0 : 0 < N_AB.length, N_AB[0]'h0 = A := by
        intro _
        have hK0 : 0 < ((List.range K).map gAB).length := by simp; omega
        rw [List.getElem_append_left hK0]
        simp [hgAB_0]
      have hNL : ∀ hL : N_AB.length - 1 < N_AB.length, N_AB[N_AB.length - 1]'hL = C := by
        intro _
        have hsub : N_AB.length - 1 = K + 1 := by omega
        simp only [hsub, N_AB]
        rw [List.getElem_append_right (by simp)]
        simp
      have h_cases := mem_plPolyImage_append_inter M N_AB A B C hM_len (by omega)
        hN0 hNL hSimple₀_i hInt₀_MAC x hx_img hx_conv₀
      rcases h_cases with hxC | ⟨r, hr, hxr⟩
      · rw [hxC]
        exact right_mem_segment ℝ B C
      · have hr_lt : r < K + 1 := by omega
        by_cases hrK : r < K
        · by_cases hrK1 : r + 1 < K
          · exfalso
            have hNr : N_AB[r]'(Nat.lt_of_succ_lt hr) = gAB r := by
              dsimp only [N_AB]
              rw [List.getElem_append_left (by simp [hrK])]
              simp
            have hNr1 : N_AB[r + 1]'hr = gAB (r + 1) := by
              dsimp only [N_AB]
              rw [List.getElem_append_left (by simp [hrK1])]
              simp
            rw [hNr, hNr1, segment_eq_image] at hxr
            rcases hxr with ⟨t, ⟨ht0, ht1⟩, hxt⟩
            dsimp only at hxt
            rw [← hxt, projXY_add, projXY_smul, projXY_smul] at h_ineq
            obtain ⟨_, hC, hA⟩ :=
              bary_affine_2D a b c (projXY (gAB r)) (projXY (gAB (r + 1))) (1 - t) t (by ring)
            have hp0 := hgAB_sep r hrK
            have hp1 := hgAB_sep (r + 1) hrK1
            rw [hA, hC] at h_ineq
            have h_comb :
                (1 - t) * (3 * baryCoordA a b c (projXY (gAB r)) -
                  baryCoordC a b c (projXY (gAB r))) +
                t * (3 * baryCoordA a b c (projXY (gAB (r + 1))) -
                  baryCoordC a b c (projXY (gAB (r + 1)))) ≤ 0 := by
              linarith
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · linarith
            · have h_t1 : 0 ≤ (1 - t) * (3 * baryCoordA a b c (projXY (gAB r)) -
                  baryCoordC a b c (projXY (gAB r))) :=
                mul_nonneg (by linarith) hp0.le
              have h_t2 : 0 < t * (3 * baryCoordA a b c (projXY (gAB (r + 1))) -
                  baryCoordC a b c (projXY (gAB (r + 1)))) :=
                mul_pos ht_pos hp1
              linarith
          · have hr_eq : r = K - 1 := by omega
            have hNr : N_AB[r]'(Nat.lt_of_succ_lt hr) = gAB (K - 1) := by
              subst hr_eq
              dsimp only [N_AB]
              rw [List.getElem_append_left (by simp; omega)]
              simp
            have hNr1 : N_AB[r + 1]'hr = B := by
              have hr1_eq : r + 1 = K := by omega
              simp only [hr1_eq, N_AB]
              rw [List.getElem_append_right (by simp)]
              simp
            rw [hNr, hNr1, segment_eq_image] at hxr
            rcases hxr with ⟨t, ⟨ht0, ht1⟩, hxt⟩
            dsimp only at hxt
            rw [← hxt, projXY_add, projXY_smul, projXY_smul] at h_ineq
            obtain ⟨_, hC, hA⟩ :=
              bary_affine_2D a b c (projXY (gAB (K - 1))) b (1 - t) t (by ring)
            have hp0 := hgAB_sep (K - 1) (by omega)
            rw [hA, hC, hbary_b.2.1, hbary_b.2.2] at h_ineq
            have ht_one : t = 1 := by
              by_contra hne
              have hlt : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 hne]
              have hpos : 0 < (1 - t) * (3 * baryCoordA a b c (projXY (gAB (K - 1))) -
                  baryCoordC a b c (projXY (gAB (K - 1)))) := mul_pos hlt hp0
              linarith
            rw [← hxt, ht_one]
            simpa using left_mem_segment ℝ B C
        · have hr_eq : r = K := by omega
          have hNr : N_AB[r]'(Nat.lt_of_succ_lt hr) = B := by
            subst hr_eq
            simp only [N_AB]
            rw [List.getElem_append_right (by simp)]
            simp
          have hNr1 : N_AB[r + 1]'hr = C := by
            have hr1_eq : r + 1 = K + 1 := by omega
            simp only [hr1_eq, N_AB]
            rw [List.getElem_append_right (by simp)]
            simp
          rwa [hNr, hNr1] at hxr
    · refine Set.subset_inter ?_ ?_
      · rw [hP_AB_i]
        exact seg_sub_plPolyImage L₁_BC B C []
      · exact (convex_convexHull ℝ ({B, W₃, C} : Set R3)).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

  set anchor₃ : Set (ℝ × ℝ) :=
    anchor₂ ∪ Set.range (fun j : Fin (K + 1) => projXY (gAB j.val))
  have hAnchor₃_fin : anchor₃.Finite :=
    hAnchor₂_fin.union (Set.finite_range _)

  obtain ⟨gBC, hgBC_0, hgBC_K, hgBC_int, hReg_BC, hCh_BC⟩ :=
    parabolic_edge_subdivision polys₂_AB polys₀ i_AB i M.length K L₁_BC B W₃ C []
      b anchor₃ η_max hReg_AB hReg₀ hL₁_BC_len hM_len hK_ge3 hη_pos hAnchor₃_fin
      hNoCol_AB hP_AB_i hDet₃ hInt₃ hDisj_AB

  have hgBC_bary : ∀ k : ℕ, 1 ≤ k → k < K →
      |baryCoordB a b c (projXY (gBC k)) - ((K - k : ℕ) : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
      |baryCoordC a b c (projXY (gBC k)) - (k : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) := by
    intro k hk1 hkK
    obtain ⟨_, hμV, hμW, _, _, _⟩ := hgBC_int k hk1 hkK
    set p := projXY (gBC k)
    set μW := baryCoordB b (projXY W₃) c p
    set μV := baryCoordC b (projXY W₃) c p
    have hdet₃' : det2D (projXY W₃ - b) (c - b) ≠ 0 := hDet₃
    have hp_eq : p = b + μW • (projXY W₃ - b) + μV • (c - b) :=
      bary_decomp_2D b (projXY W₃) c p hdet₃'
    have hp_abc : p = a + (1 - μW - μV) • (b - a) + (μV + (3 / 4 : ℝ) * μW) • (c - a) := by
      rw [hp_eq, hW₃_proj]
      ext <;>
      · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    obtain ⟨hlB, hlC⟩ :=
      bary_unique_2D a b c p (1 - μW - μV) (μV + (3 / 4 : ℝ) * μW) hDet2D hp_abc
    rw [hlB, hlC]
    have hsub_cast : ((K - k : ℕ) : ℝ) / (K : ℝ) = 1 - (k : ℝ) / (K : ℝ) := by
      have hk_le : k ≤ K := le_of_lt hkK
      rw [Nat.cast_sub hk_le, sub_div, div_self hK_pos.ne']
    rw [hsub_cast]
    have hμV_lo := (abs_lt.mp hμV).1
    have hμV_hi := (abs_lt.mp hμV).2
    have hμW_lo := hμW.1
    have hμW_hi : μW < 1 / (40 * (K : ℝ)) := hμW.2
    have h_sum : 1 / (40 * (K : ℝ)) + 1 / (40 * (K : ℝ)) = 1 / (20 * (K : ℝ)) := by ring
    constructor
    · rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    · rw [abs_lt]
      exact ⟨by linarith, by linarith⟩

  
  have hBdy_props : ∀ k : ℕ, 1 ≤ k → k < K →
      gAC k ∈ convexHull ℝ ({A, B, C} : Set R3) ∧
      gAB k ∈ convexHull ℝ ({A, B, C} : Set R3) ∧
      gBC k ∈ convexHull ℝ ({A, B, C} : Set R3) ∧
      |baryCoordC a b c (projXY (gAC k)) - (k : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
      baryCoordB a b c (projXY (gAC k)) ∈ Set.Ioo (0 : ℝ) (1 / (40 * (K : ℝ))) ∧
      |baryCoordB a b c (projXY (gAB k)) - (k : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
      baryCoordC a b c (projXY (gAB k)) ∈ Set.Ioo (0 : ℝ) (1 / (40 * (K : ℝ))) ∧
      |baryCoordB a b c (projXY (gBC k)) - ((K - k : ℕ) : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
      |baryCoordC a b c (projXY (gBC k)) - (k : ℝ) / (K : ℝ)| < 1 / (20 * (K : ℝ)) ∧
      IsBgClearPt2D polys₀ i M.length b (projXY (gAC k)) ∧
      IsBgClearPt2D polys₀ i M.length b (projXY (gAB k)) ∧
      IsBgClearPt2D polys₀ i M.length b (projXY (gBC k)) := by
    intro k hk1 hkK
    obtain ⟨hAC_c, hAC_C, hAC_B, _, hAC_clr, _⟩ := hgAC_int k hk1 hkK
    obtain ⟨hAB_c, _, _, _, hAB_clr, _⟩ := hgAB_int k hk1 hkK
    obtain ⟨hBC_c, _, _, _, hBC_clr, _⟩ := hgBC_int k hk1 hkK
    obtain ⟨hAB_B, hAB_C⟩ := hgAB_bary k hk1 hkK
    obtain ⟨hBC_B, hBC_C⟩ := hgBC_bary k hk1 hkK
    have h40_lt_20 : 1 / (40 * (K : ℝ)) < 1 / (20 * (K : ℝ)) := by
      have hpos : 0 < 1 / (40 * (K : ℝ)) := by positivity
      have heq : 1 / (20 * (K : ℝ)) = 2 * (1 / (40 * (K : ℝ))) := by ring
      linarith
    have h80_lt_40 : 1 / (80 * (K : ℝ)) < 1 / (40 * (K : ℝ)) := by
      have hpos : 0 < 1 / (80 * (K : ℝ)) := by positivity
      have heq : 1 / (40 * (K : ℝ)) = 2 * (1 / (80 * (K : ℝ))) := by ring
      linarith
    exact ⟨hAC_c, hConv₂_sub_ABC hAB_c, hConv₃_sub_ABC hBC_c,
      lt_trans hAC_C h40_lt_20, hAC_B,
      lt_trans hAB_B h40_lt_20, ⟨hAB_C.1, lt_trans hAB_C.2 h80_lt_40⟩,
      hBC_B, hBC_C, hAC_clr, hAB_clr, hBC_clr⟩

  have hBdy_chords : ∀ p q : ℝ × ℝ,
      (∃ k : ℕ, 1 ≤ k ∧ k < K ∧
        (p = projXY (gAC k) ∨ p = projXY (gAB k) ∨ p = projXY (gBC k))) →
      q ∈ ({a, b, c} : Set (ℝ × ℝ)) ∪
          Set.range (fun k : Fin (K + 1) => projXY (gAC k.val)) ∪
          Set.range (fun k : Fin (K + 1) => projXY (gAB k.val)) ∪
          Set.range (fun k : Fin (K + 1) => projXY (gBC k.val)) →
      p ≠ q →
      IsBgClearChord2D polys₀ i M.length b p q ∧
      IsBgClearChord2D polys₀ i M.length b q p := by
    intro p q ⟨k, hk1, hkK, hp⟩ hq hpq
    have hq_cases :
        q ∈ anchor₁ ∨
        (∃ j : Fin (K + 1), q = projXY (gAC j.val)) ∨
        (∃ j : Fin (K + 1), q = projXY (gAB j.val)) ∨
        (∃ j : Fin (K + 1), q = projXY (gBC j.val)) := by
      rcases hq with ((hq1 | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
      · exact Or.inl hq1
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))
    rcases hp with rfl | rfl | rfl
    · rcases hq_cases with hq1 | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have h := (hgAC_int k hk1 hkK).2.2.2.2.2 q (Or.inl hq1) hpq.symm
        exact ⟨h.2, h.1⟩
      · have h := (hgAC_int k hk1 hkK).2.2.2.2.2 (projXY (gAC j.val))
          (Or.inr ⟨j.val, Nat.le_of_lt_succ j.isLt, rfl⟩) hpq.symm
        exact ⟨h.2, h.1⟩
      · rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
        · have hq_eq : projXY (gAB j.val) = a := by rw [hj0, hgAB_0]
          rw [hq_eq] at hpq ⊢
          have h := (hgAC_int k hk1 hkK).2.2.2.2.2 a (Or.inl (by simp [anchor₁])) hpq.symm
          exact ⟨h.2, h.1⟩
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hjK | hj_eqK
          · have hk_mem : projXY (gAC k) ∈ anchor₂ :=
              Or.inr ⟨⟨k, by omega⟩, rfl⟩
            exact (hgAB_int j.val hj_pos hjK).2.2.2.2.2 (projXY (gAC k)) (Or.inl hk_mem) hpq
          · have hq_eq : projXY (gAB j.val) = b := by rw [hj_eqK, hgAB_K]
            rw [hq_eq] at hpq ⊢
            have h := (hgAC_int k hk1 hkK).2.2.2.2.2 b (Or.inl (by simp [anchor₁])) hpq.symm
            exact ⟨h.2, h.1⟩
      · rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
        · have hq_eq : projXY (gBC j.val) = b := by rw [hj0, hgBC_0]
          rw [hq_eq] at hpq ⊢
          have h := (hgAC_int k hk1 hkK).2.2.2.2.2 b (Or.inl (by simp [anchor₁])) hpq.symm
          exact ⟨h.2, h.1⟩
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hjK | hj_eqK
          · have hk_mem : projXY (gAC k) ∈ anchor₃ :=
              Or.inl (Or.inr ⟨⟨k, by omega⟩, rfl⟩)
            exact (hgBC_int j.val hj_pos hjK).2.2.2.2.2 (projXY (gAC k)) (Or.inl hk_mem) hpq
          · have hq_eq : projXY (gBC j.val) = c := by rw [hj_eqK, hgBC_K]
            rw [hq_eq] at hpq ⊢
            have h := (hgAC_int k hk1 hkK).2.2.2.2.2 c (Or.inl (by simp [anchor₁])) hpq.symm
            exact ⟨h.2, h.1⟩
    · rcases hq_cases with hq1 | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have h := (hgAB_int k hk1 hkK).2.2.2.2.2 q (Or.inl (Or.inl hq1)) hpq.symm
        exact ⟨h.2, h.1⟩
      · have h := (hgAB_int k hk1 hkK).2.2.2.2.2 (projXY (gAC j.val))
          (Or.inl (Or.inr ⟨j, rfl⟩)) hpq.symm
        exact ⟨h.2, h.1⟩
      · have h := (hgAB_int k hk1 hkK).2.2.2.2.2 (projXY (gAB j.val))
          (Or.inr ⟨j.val, Nat.le_of_lt_succ j.isLt, rfl⟩) hpq.symm
        exact ⟨h.2, h.1⟩
      · rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
        · have hq_eq : projXY (gBC j.val) = b := by rw [hj0, hgBC_0]
          rw [hq_eq] at hpq ⊢
          have h := (hgAB_int k hk1 hkK).2.2.2.2.2 b
            (Or.inl (Or.inl (by simp [anchor₁]))) hpq.symm
          exact ⟨h.2, h.1⟩
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hjK | hj_eqK
          · have hk_mem : projXY (gAB k) ∈ anchor₃ :=
              Or.inr ⟨⟨k, by omega⟩, rfl⟩
            exact (hgBC_int j.val hj_pos hjK).2.2.2.2.2 (projXY (gAB k)) (Or.inl hk_mem) hpq
          · have hq_eq : projXY (gBC j.val) = c := by rw [hj_eqK, hgBC_K]
            rw [hq_eq] at hpq ⊢
            have h := (hgAB_int k hk1 hkK).2.2.2.2.2 c
              (Or.inl (Or.inl (by simp [anchor₁]))) hpq.symm
            exact ⟨h.2, h.1⟩
    · rcases hq_cases with hq1 | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have h := (hgBC_int k hk1 hkK).2.2.2.2.2 q
          (Or.inl (Or.inl (Or.inl hq1))) hpq.symm
        exact ⟨h.2, h.1⟩
      · have h := (hgBC_int k hk1 hkK).2.2.2.2.2 (projXY (gAC j.val))
          (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))) hpq.symm
        exact ⟨h.2, h.1⟩
      · have h := (hgBC_int k hk1 hkK).2.2.2.2.2 (projXY (gAB j.val))
          (Or.inl (Or.inr ⟨j, rfl⟩)) hpq.symm
        exact ⟨h.2, h.1⟩
      · have h := (hgBC_int k hk1 hkK).2.2.2.2.2 (projXY (gBC j.val))
          (Or.inr ⟨j.val, Nat.le_of_lt_succ j.isLt, rfl⟩) hpq.symm
        exact ⟨h.2, h.1⟩

  obtain ⟨G, hG_bdy, hG_valid⟩ :=
    hS4.2 δ₀ K gAC gAB gBC hRad hK_ge3 hK_diam
      hgAC_0 hgAC_K hgAB_0 hgAB_K hgBC_0 hgBC_K hBdy_props hBdy_chords

  have hShell := monotone_grid_shelling_to_subtriangles
    polys₀ i M A B C K δ₀ G hReg₀ hM_len hP₀_i hDet hInt₀ hDisj₀ hRad hG_valid

  have hStart_eq :
      polys₀.set i.val (M ++ (List.range (K + 1)).map gAC ++ []) =
        polys₀.set i.val (M ++ (List.range (K + 1)).map (fun k => G 0 k)) := by
    congr 1
    rw [List.append_nil]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    exact (hG_bdy k (Nat.le_of_lt_succ hk)).1.symm

  have hEnd_eq :
      polys₀.set i.val
        (M ++ (List.range K).map (fun r => G r 0) ++
          (List.range (K + 1)).map (fun j => G (K - j) j)) =
      polys₂_AB.set i_AB.val (L₁_BC ++ (List.range (K + 1)).map gBC ++ []) := by
    have hComp_eq :
        M ++ (List.range K).map (fun r => G r 0) ++
          (List.range (K + 1)).map (fun j => G (K - j) j) =
        L₁_BC ++ (List.range (K + 1)).map gBC ++ [] := by
      rw [List.append_nil]
      dsimp only [L₁_BC]
      have h1 : (List.range K).map (fun r => G r 0) = (List.range K).map gAB := by
        apply List.map_congr_left
        intro r hr
        rw [List.mem_range] at hr
        exact (hG_bdy r (le_of_lt hr)).2.1
      have h2 : (List.range (K + 1)).map (fun j => G (K - j) j) = (List.range (K + 1)).map gBC := by
        apply List.map_congr_left
        intro j hj
        rw [List.mem_range] at hj
        exact (hG_bdy j (Nat.le_of_lt_succ hj)).2.2
      rw [h1, h2]
    rw [hComp_eq]
    apply List.ext_getElem
    · simp [polys₂_AB, hlen]
    · intro m hm₁ hm₂
      by_cases hmi : m = i.val
      · subst hmi
        simp [i_AB, i₂]
      · have hne₀ : i.val ≠ m := Ne.symm hmi
        have hne_AB : i_AB.val ≠ m := hne₀
        have hne₂ : i₂.val ≠ m := hne₀
        simp only [List.getElem_set_ne hne₀, List.getElem_set_ne hne_AB, polys₂_AB,
          List.getElem_set_ne hne₂]
        have hm₀ : m < polys₀.length := by simpa using hm₁
        exact hOther_eq ⟨m, hm₀⟩ (fun heq => hmi (congrArg Fin.val heq))

  rw [← hStart_eq, hEnd_eq] at hShell

  have hStep1 : Relation.ReflTransGen SubTriStep polys₁ polys₀ := sym_to_sub hCh₁
  have hStep2 : Relation.ReflTransGen SubTriStep polys₀
      (polys₀.set i.val (M ++ (List.range (K + 1)).map gAC ++ [])) := sym_to_sub hCh_AC
  have hStep4 : Relation.ReflTransGen SubTriStep
      (polys₂_AB.set i_AB.val (L₁_BC ++ (List.range (K + 1)).map gBC ++ [])) polys₂_AB :=
    sub_chain_symm (sym_to_sub hCh_BC)
  have hStep5 : Relation.ReflTransGen SubTriStep polys₂_AB polys₂' :=
    sub_chain_symm (sym_to_sub hCh_AB)
  have hStep6 : Relation.ReflTransGen SubTriStep polys₂' polys₂ :=
    sub_chain_symm (sym_to_sub hCh₂)

  exact Relation.ReflTransGen.trans hStep1
    (Relation.ReflTransGen.trans hStep2
      (Relation.ReflTransGen.trans hShell
        (Relation.ReflTransGen.trans hStep4
          (Relation.ReflTransGen.trans hStep5 hStep6))))


theorem direct_subtriangle_to_atomic_step : ∀ (polys₁ polys₂ : List (List R3)),
      DirectSubTriStep polys₁ polys₂ →
      AtomicRegularStep polys₁ polys₂ :=
by
  have getD_nil_eq : ∀ (L : List (List R3)) (c : ℕ) (hc : c < L.length),
      L.getD c [] = L[c]'hc := by
    intro L c hc
    simp [List.getD, List.getElem?_eq_getElem hc]

  have getElem_eq_getD_zero : ∀ (P : List R3) (k : ℕ) (hk : k < P.length),
      P[k]'hk = P.getD k 0 := by
    intro P k hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have projXY_lin : ∀ (α β : ℝ) (u v : R3),
      projXY (α • u + β • v) = α • projXY u + β • projXY v := by
    intro α β u v
    ext <;> simp [projXY]

  have plCurve_Ico_eq : ∀ (V : List R3) (h : V.length ≠ 0) (t : ℝ),
      t ∈ Set.Ico (0 : ℝ) (V.length : ℝ) →
      plCurve V t =
        (1 - (t - ((Int.floor t).toNat : ℝ))) •
          V.getD ((Int.floor t).toNat % V.length) 0 +
        (t - ((Int.floor t).toNat : ℝ)) •
          V.getD (((Int.floor t).toNat + 1) % V.length) 0 := by
    intro V h t ht
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hfl : Int.floor (t / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht.1 hn_pos.le, (div_lt_one hn_pos).mpr ht.2⟩
    unfold plCurve
    rw [dif_neg h]
    dsimp only
    have hs : t - (V.length : ℝ) * (Int.floor (t / (V.length : ℝ)) : ℝ) = t := by
      rw [hfl]
      simp
    simp only [hs, getElem_eq_getD_zero]

  have plCurve_nat_eq : ∀ (V : List R3) (k : ℕ) (hk : k < V.length),
      (k : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      plCurve V (k : ℝ) = V.getD k 0 := by
    intro V k hk
    have hV_ne : V.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hk)
    have hs : (k : ℝ) ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨Nat.cast_nonneg k, Nat.cast_lt.mpr hk⟩
    have hfl : (Int.floor (k : ℝ)).toNat = k := by
      rw [Int.floor_natCast]
      exact Int.toNat_natCast k
    have hk_mod : k % V.length = k := Nat.mod_eq_of_lt hk
    refine ⟨hs, ?_⟩
    rw [plCurve_Ico_eq V hV_ne (k : ℝ) hs, hfl, hk_mod, sub_self, sub_zero, one_smul, zero_smul, add_zero]

  have plCurve_edge_projXY : ∀ (V : List R3) (k : ℕ) (hk : k < V.length) {α : ℝ},
      α ∈ Set.Ioo (0 : ℝ) 1 →
      (k : ℝ) + α ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) ∧
      (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) ∧
      projXY (plCurve V ((k : ℝ) + α)) =
        (1 - α) • projXY (V.getD k 0) + α • projXY (V.getD ((k + 1) % V.length) 0) := by
    intro V k hk α hα
    have hV_ne : V.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hk)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (k : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast hk
    have hs_ioo : (k : ℝ) + α ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) :=
      ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hs_ico : (k : ℝ) + α ∈ Set.Ico (0 : ℝ) (V.length : ℝ) :=
      ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hfl : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by push_cast; linarith [hα.1], by push_cast; linarith [hα.2]⟩
    have hnat : (Int.floor ((k : ℝ) + α)).toNat = k := by
      rw [hfl]
      exact Int.toNat_natCast k
    have hk_mod : k % V.length = k := Nat.mod_eq_of_lt hk
    have hsub : (k : ℝ) + α - (((Int.floor ((k : ℝ) + α)).toNat : ℕ) : ℝ) = α := by
      rw [hnat]
      ring
    refine ⟨hs_ioo, hs_ico, ?_⟩
    rw [plCurve_Ico_eq V hV_ne ((k : ℝ) + α) hs_ico, hsub, hnat, hk_mod, projXY_lin]

  have nat_add_ioo_ne_nat : ∀ (k m : ℕ) {α : ℝ},
      α ∈ Set.Ioo (0 : ℝ) 1 → (k : ℝ) + α ≠ (m : ℝ) := by
    intro k m α ⟨h0, h1⟩ heq
    by_cases hkm : k ≤ m
    · have hkm1 : k + 1 ≤ m := by
        by_contra hlt
        have heqk : k = m := by omega
        subst heqk
        linarith
      have hr : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm1
      linarith
    · have hmk1 : m + 1 ≤ k := by omega
      have hr : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk1
      linarith

  have mem_segment_iff_icc : ∀ (u v q : ℝ × ℝ),
      q ∈ segment ℝ u v ↔ ∃ α ∈ Set.Icc (0 : ℝ) 1, (1 - α) • u + α • v = q := by
    intro u v q
    rw [segment_eq_image]
    simp only [Set.mem_image]

  have mem_openSegment_iff_ioo : ∀ (u v q : ℝ × ℝ),
      q ∈ openSegment ℝ u v ↔ ∃ α ∈ Set.Ioo (0 : ℝ) 1, (1 - α) • u + α • v = q := by
    intro u v q
    rw [openSegment_eq_image]
    simp only [Set.mem_image]

  have exists_plCurve_of_mem_edgeSeg : ∀ (V : List R3) (k : ℕ) (hk : k < V.length) (q : ℝ × ℝ),
      q ∈ segment ℝ (projXY (V.getD k 0)) (projXY (V.getD ((k + 1) % V.length) 0)) →
      ∃ s ∈ Set.Ico (0 : ℝ) (V.length : ℝ),
        projXY (plCurve V s) = q ∧
        ∀ n : ℕ, s = (n : ℝ) → n = k ∨ n = (k + 1) % V.length := by
    intro V k hk q hq
    rw [mem_segment_iff_icc] at hq
    rcases hq with ⟨α, ⟨hα0, hα1⟩, heq⟩
    by_cases h0 : α = 0
    · subst h0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
      obtain ⟨hs, hpl⟩ := plCurve_nat_eq V k hk
      refine ⟨(k : ℝ), hs, by rw [hpl, heq], ?_⟩
      intro n hn
      exact Or.inl (Nat.cast_inj.mp hn).symm
    · by_cases h1 : α = 1
      · subst h1
        simp only [sub_self, zero_smul, one_smul, zero_add] at heq
        let k₁ := (k + 1) % V.length
        have hk₁ : k₁ < V.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hk)
        obtain ⟨hs, hpl⟩ := plCurve_nat_eq V k₁ hk₁
        refine ⟨(k₁ : ℝ), hs, by rw [hpl]; exact heq, ?_⟩
        intro n hn
        exact Or.inr (Nat.cast_inj.mp hn).symm
      · have hα_ioo : α ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hα0 (Ne.symm h0), lt_of_le_of_ne hα1 h1⟩
        obtain ⟨_, hs_ico, hpl⟩ := plCurve_edge_projXY V k hk hα_ioo
        refine ⟨(k : ℝ) + α, hs_ico, by rw [hpl, heq], ?_⟩
        intro n hn
        exact False.elim (nat_add_ioo_ne_nat k n hα_ioo hn)

  have mem_triHull2D_iff : ∀ (p0 p1 p2 q : ℝ × ℝ),
      q ∈ triHull2D (p0, p1, p2) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          α • p0 + β • p1 + γ • p2 = q := by
    intro p0 p1 p2 q
    unfold triHull2D
    dsimp only
    constructor
    · intro hq
      let S : Set (ℝ × ℝ) := {z | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • p0 + β • p1 + γ • p2 = z}
      have hsub : ({p0, p1, p2} : Set (ℝ × ℝ)) ⊆ S := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hconv : Convex ℝ S := by
        intro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, hx⟩
              y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, hy⟩
              u v hu hv huv
        refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        rw [← hx, ← hy]
        ext <;> simp <;> ring
      exact convexHull_min hsub hconv hq
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hp0 : p0 ∈ convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hp1 : p1 ∈ convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hp2 : p2 ∈ convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hc := convex_convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ))
      by_cases hbc : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        subst hβ0; subst hγ0; subst hα1
        simpa using hp0
      · have hbc_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
        have hq_bc : (β / (β + γ)) • p1 + (γ / (β + γ)) • p2 ∈
            convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
          hc hp1 hp2 (div_nonneg hβ hbc_pos.le) (div_nonneg hγ hbc_pos.le)
            (by field_simp [hbc])
        have h_all : α • p0 + (β + γ) • ((β / (β + γ)) • p1 + (γ / (β + γ)) • p2) ∈
            convexHull ℝ ({p0, p1, p2} : Set (ℝ × ℝ)) :=
          hc hp0 hq_bc hα hbc_pos.le (by linarith)
        have heq_vec : α • p0 + (β + γ) • ((β / (β + γ)) • p1 + (γ / (β + γ)) • p2) =
            α • p0 + β • p1 + γ • p2 := by
          ext <;> simp <;> field_simp [hbc] <;> ring
        rwa [heq_vec] at h_all

  have bary_unique : ∀ (p0 p1 p2 : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      ∀ (α β γ : ℝ), α + β + γ = 1 →
      bary2DA p0 p1 p2 (α • p0 + β • p1 + γ • p2) = α ∧
      bary2DB p0 p1 p2 (α • p0 + β • p1 + γ • p2) = β ∧
      bary2DC p0 p1 p2 (α • p0 + β • p1 + γ • p2) = γ := by
    intro p0 p1 p2 hD α β γ hsum
    have hα : α = 1 - β - γ := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold bary2DA
      rw [div_eq_iff hD, hα]
      unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring
    · unfold bary2DB
      rw [div_eq_iff hD, hα]
      unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring
    · unfold bary2DC
      rw [div_eq_iff hD, hα]
      unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      ring

  have bary_sum : ∀ (p0 p1 p2 z : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      bary2DA p0 p1 p2 z + bary2DB p0 p1 p2 z + bary2DC p0 p1 p2 z = 1 := by
    intro p0 p1 p2 z hD
    unfold bary2DA bary2DB bary2DC
    rw [← add_div, ← add_div, div_eq_iff hD]
    unfold det2D
    simp only [Prod.fst_sub, Prod.snd_sub, one_mul]
    ring

  have bary_comb : ∀ (p0 p1 p2 z : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      bary2DA p0 p1 p2 z • p0 + bary2DB p0 p1 p2 z • p1 + bary2DC p0 p1 p2 z • p2 = z := by
    intro p0 p1 p2 z hD
    unfold bary2DA bary2DB bary2DC
    ext <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        div_mul_eq_mul_div, ← add_div]
      rw [div_eq_iff hD]
      unfold det2D
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring

  have bary_aff : ∀ (p0 p1 p2 p q : ℝ × ℝ) (t : ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      bary2DA p0 p1 p2 ((1 - t) • p + t • q) =
        bary2DA p0 p1 p2 p + (bary2DA p0 p1 p2 q - bary2DA p0 p1 p2 p) * t ∧
      bary2DB p0 p1 p2 ((1 - t) • p + t • q) =
        bary2DB p0 p1 p2 p + (bary2DB p0 p1 p2 q - bary2DB p0 p1 p2 p) * t ∧
      bary2DC p0 p1 p2 ((1 - t) • p + t • q) =
        bary2DC p0 p1 p2 p + (bary2DC p0 p1 p2 q - bary2DC p0 p1 p2 p) * t := by
    intro p0 p1 p2 p q t hD
    refine ⟨?_, ?_, ?_⟩
    · unfold bary2DA det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      field_simp [hD]
      ring
    · unfold bary2DB det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      field_simp [hD]
      ring
    · unfold bary2DC det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      field_simp [hD]
      ring

  have mem_triHull2D_bary_iff : ∀ (p0 p1 p2 z : ℝ × ℝ), det2D (p1 - p0) (p2 - p0) ≠ 0 →
      (z ∈ triHull2D (p0, p1, p2) ↔
        0 ≤ bary2DA p0 p1 p2 z ∧ 0 ≤ bary2DB p0 p1 p2 z ∧ 0 ≤ bary2DC p0 p1 p2 z) := by
    intro p0 p1 p2 z hD
    rw [mem_triHull2D_iff]
    constructor
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      obtain ⟨hA, hB, hC⟩ := bary_unique p0 p1 p2 hD α β γ hsum
      rw [hA, hB, hC]
      exact ⟨hα, hβ, hγ⟩
    · rintro ⟨hA, hB, hC⟩
      exact ⟨bary2DA p0 p1 p2 z, bary2DB p0 p1 p2 z, bary2DC p0 p1 p2 z,
        hA, hB, hC, bary_sum p0 p1 p2 z hD, bary_comb p0 p1 p2 z hD⟩

  have bary_zero_openSegment : ∀ (p0 p1 p2 z : ℝ × ℝ),
      det2D (p1 - p0) (p2 - p0) ≠ 0 →
      z ∈ triHull2D (p0, p1, p2) →
      z ≠ p0 → z ≠ p1 → z ≠ p2 →
      (bary2DA p0 p1 p2 z = 0 → z ∈ openSegment ℝ p1 p2) ∧
      (bary2DB p0 p1 p2 z = 0 → z ∈ openSegment ℝ p0 p2) ∧
      (bary2DC p0 p1 p2 z = 0 → z ∈ openSegment ℝ p0 p1) := by
    intro p0 p1 p2 z hD hz hne0 hne1 hne2
    obtain ⟨hA, hB, hC⟩ := (mem_triHull2D_bary_iff p0 p1 p2 z hD).mp hz
    have hsum := bary_sum p0 p1 p2 z hD
    refine ⟨?_, ?_, ?_⟩
    · intro hA0
      have hcomb := bary_comb p0 p1 p2 z hD
      have hB_ne0 : bary2DB p0 p1 p2 z ≠ 0 := by
        intro hB0
        have hC1 : bary2DC p0 p1 p2 z = 1 := by linarith
        rw [hA0, hB0, hC1] at hcomb
        simp at hcomb
        exact hne2 hcomb.symm
      have hC_ne0 : bary2DC p0 p1 p2 z ≠ 0 := by
        intro hC0
        have hB1 : bary2DB p0 p1 p2 z = 1 := by linarith
        rw [hA0, hB1, hC0] at hcomb
        simp at hcomb
        exact hne1 hcomb.symm
      rw [mem_openSegment_iff_ioo]
      refine ⟨bary2DC p0 p1 p2 z,
        ⟨lt_of_le_of_ne hC (Ne.symm hC_ne0), by linarith [lt_of_le_of_ne hB (Ne.symm hB_ne0)]⟩, ?_⟩
      have hB_eq : bary2DB p0 p1 p2 z = 1 - bary2DC p0 p1 p2 z := by linarith
      rw [hA0, zero_smul, zero_add, hB_eq] at hcomb
      exact hcomb
    · intro hB0
      have hcomb := bary_comb p0 p1 p2 z hD
      have hA_ne0 : bary2DA p0 p1 p2 z ≠ 0 := by
        intro hA0
        have hC1 : bary2DC p0 p1 p2 z = 1 := by linarith
        rw [hA0, hB0, hC1] at hcomb
        simp at hcomb
        exact hne2 hcomb.symm
      have hC_ne0 : bary2DC p0 p1 p2 z ≠ 0 := by
        intro hC0
        have hA1 : bary2DA p0 p1 p2 z = 1 := by linarith
        rw [hA1, hB0, hC0] at hcomb
        simp at hcomb
        exact hne0 hcomb.symm
      rw [mem_openSegment_iff_ioo]
      refine ⟨bary2DC p0 p1 p2 z,
        ⟨lt_of_le_of_ne hC (Ne.symm hC_ne0), by linarith [lt_of_le_of_ne hA (Ne.symm hA_ne0)]⟩, ?_⟩
      have hA_eq : bary2DA p0 p1 p2 z = 1 - bary2DC p0 p1 p2 z := by linarith
      rw [hB0, zero_smul, add_zero, hA_eq] at hcomb
      exact hcomb
    · intro hC0
      have hcomb := bary_comb p0 p1 p2 z hD
      have hA_ne0 : bary2DA p0 p1 p2 z ≠ 0 := by
        intro hA0
        have hB1 : bary2DB p0 p1 p2 z = 1 := by linarith
        rw [hA0, hB1, hC0] at hcomb
        simp at hcomb
        exact hne1 hcomb.symm
      have hB_ne0 : bary2DB p0 p1 p2 z ≠ 0 := by
        intro hB0
        have hA1 : bary2DA p0 p1 p2 z = 1 := by linarith
        rw [hA1, hB0, hC0] at hcomb
        simp at hcomb
        exact hne0 hcomb.symm
      rw [mem_openSegment_iff_ioo]
      refine ⟨bary2DB p0 p1 p2 z,
        ⟨lt_of_le_of_ne hB (Ne.symm hB_ne0), by linarith [lt_of_le_of_ne hA (Ne.symm hA_ne0)]⟩, ?_⟩
      have hA_eq : bary2DA p0 p1 p2 z = 1 - bary2DB p0 p1 p2 z := by linarith
      rw [hC0, zero_smul, add_zero, hA_eq] at hcomb
      exact hcomb

  have upper_lt_one_of_neg_sum : ∀ (α β t₀ : ℝ),
      t₀ < 1 → 0 ≤ α + β * t₀ → α + β < 0 → (if β < 0 then α / (-β) else 1) < 1 := by
    intro α β t₀ ht₀1 h0 hq
    have hβ : β < 0 := by nlinarith
    rw [if_pos hβ]
    have hpos : 0 < -β := by linarith
    by_contra hge
    push_neg at hge
    have hm : 1 * (-β) ≤ α / (-β) * (-β) := mul_le_mul_of_nonneg_right hge hpos.le
    rw [div_mul_cancel₀ α (ne_of_gt hpos)] at hm
    linarith

  have upper_ge_of_nonneg_at : ∀ (α β t₀ : ℝ),
      t₀ ≤ 1 → 0 ≤ α + β * t₀ → t₀ ≤ (if β < 0 then α / (-β) else 1) := by
    intro α β t₀ ht₀1 h0
    split_ifs with hβ
    · have hpos : 0 < -β := by linarith
      by_contra hlt
      push_neg at hlt
      have hm : α / (-β) * (-β) < t₀ * (-β) := mul_lt_mul_of_pos_right hlt hpos
      rw [div_mul_cancel₀ α (ne_of_gt hpos)] at hm
      linarith
    · exact ht₀1

  have lower_le_of_nonneg_at : ∀ (α β t₀ : ℝ),
      0 ≤ t₀ → 0 ≤ α + β * t₀ → (if 0 < β then (-α) / β else 0) ≤ t₀ := by
    intro α β t₀ ht₀0 h0
    split_ifs with hβ
    · by_contra hgt
      push_neg at hgt
      have hm : t₀ * β < (-α) / β * β := mul_lt_mul_of_pos_right hgt hβ
      rw [div_mul_cancel₀ (-α) (ne_of_gt hβ)] at hm
      linarith
    · exact ht₀0

  have lower_pos_of_neg_start : ∀ (α β t₀ : ℝ),
      0 < t₀ → 0 ≤ α + β * t₀ → α < 0 → 0 < (if 0 < β then (-α) / β else 0) := by
    intro α β t₀ ht₀0 h0 hα
    have hβ : 0 < β := by nlinarith
    rw [if_pos hβ]
    exact div_pos (by linarith) hβ

  have chord_interval_nonneg : ∀ (α β t₀ t : ℝ),
      0 ≤ α + β * t₀ →
      (if 0 < β then (-α) / β else 0) ≤ t →
      t ≤ (if β < 0 then α / (-β) else 1) →
      0 ≤ α + β * t := by
    intro α β t₀ t h0 hlo hhi
    by_cases hpos : 0 < β
    · rw [if_pos hpos] at hlo
      have hm : (-α) / β * β ≤ t * β := mul_le_mul_of_nonneg_right hlo hpos.le
      rw [div_mul_cancel₀ (-α) (ne_of_gt hpos)] at hm
      linarith
    · by_cases hneg : β < 0
      · rw [if_pos hneg] at hhi
        have hp : 0 < -β := by linarith
        have hm : t * (-β) ≤ α / (-β) * (-β) := mul_le_mul_of_nonneg_right hhi hp.le
        rw [div_mul_cancel₀ α (ne_of_gt hp)] at hm
        linarith
      · have hzero : β = 0 := by linarith
        subst hzero
        linarith

  have upper_vanish_of_eq : ∀ (α β t : ℝ),
      t < 1 → t = (if β < 0 then α / (-β) else 1) → β < 0 ∧ α + β * t = 0 := by
    intro α β t ht1 heq
    have hβ : β < 0 := by
      by_contra hge
      rw [if_neg hge] at heq
      linarith
    rw [if_pos hβ] at heq
    refine ⟨hβ, ?_⟩
    rw [heq]
    have hne : β ≠ 0 := ne_of_lt hβ
    have hne_neg : -β ≠ 0 := by linarith
    field_simp [hne, hne_neg]
    ring

  have lower_vanish_of_eq : ∀ (α β t : ℝ),
      0 < t → t = (if 0 < β then (-α) / β else 0) → 0 < β ∧ α + β * t = 0 := by
    intro α β t ht0 heq
    have hβ : 0 < β := by
      by_contra hle
      rw [if_neg hle] at heq
      linarith
    rw [if_pos hβ] at heq
    refine ⟨hβ, ?_⟩
    rw [heq]
    have hne : β ≠ 0 := ne_of_gt hβ
    field_simp [hne]
    ring

  have tri_ray_exit_2d : ∀ (a b c p q : ℝ × ℝ),
      det2D (b - a) (c - a) ≠ 0 →
      p ∈ triHull2D (a, b, c) →
      q ∉ triHull2D (a, b, c) →
      a ∉ segment ℝ p q →
      b ∉ segment ℝ p q →
      c ∉ segment ℝ p q →
      (segment ℝ p q ∩ openSegment ℝ a c).Nonempty ∨
      (segment ℝ p q ∩ (openSegment ℝ a b ∪ openSegment ℝ b c)).Nonempty := by
    intro a b c p q hD hp hq ha hb hc
    let αA := bary2DA a b c p
    let αB := bary2DB a b c p
    let αC := bary2DC a b c p
    let βA := bary2DA a b c q - αA
    let βB := bary2DB a b c q - αB
    let βC := bary2DC a b c q - αC
    obtain ⟨hαA, hαB, hαC⟩ := (mem_triHull2D_bary_iff a b c p hD).mp hp
    have hq_neg : αA + βA < 0 ∨ αB + βB < 0 ∨ αC + βC < 0 := by
      rw [mem_triHull2D_bary_iff a b c q hD] at hq
      by_contra hall
      push_neg at hall
      exact hq ⟨by dsimp [αA, βA] at hall; linarith,
                by dsimp [αB, βB] at hall; linarith,
                by dsimp [αC, βC] at hall; linarith⟩
    let hA : ℝ := if βA < 0 then αA / (-βA) else 1
    let hB : ℝ := if βB < 0 then αB / (-βB) else 1
    let hC : ℝ := if βC < 0 then αC / (-βC) else 1
    let tmax : ℝ := min hA (min hB hC)
    have hhA0 : 0 ≤ hA := upper_ge_of_nonneg_at αA βA 0 (by norm_num) (by linarith)
    have hhB0 : 0 ≤ hB := upper_ge_of_nonneg_at αB βB 0 (by norm_num) (by linarith)
    have hhC0 : 0 ≤ hC := upper_ge_of_nonneg_at αC βC 0 (by norm_num) (by linarith)
    have htmax0 : 0 ≤ tmax := le_min hhA0 (le_min hhB0 hhC0)
    have htmax1 : tmax < 1 := by
      rcases hq_neg with hnA | hnB | hnC
      · exact lt_of_le_of_lt (min_le_left _ _)
          (upper_lt_one_of_neg_sum αA βA 0 (by norm_num) (by linarith) hnA)
      · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
          (upper_lt_one_of_neg_sum αB βB 0 (by norm_num) (by linarith) hnB)
      · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _))
          (upper_lt_one_of_neg_sum αC βC 0 (by norm_num) (by linarith) hnC)
    let z := (1 - tmax) • p + tmax • q
    have hz_seg : z ∈ segment ℝ p q := by
      rw [mem_segment_iff_icc]
      exact ⟨tmax, ⟨htmax0, htmax1.le⟩, rfl⟩
    obtain ⟨hAffA, hAffB, hAffC⟩ := bary_aff a b c p q tmax hD
    have hzA_eq : bary2DA a b c z = αA + βA * tmax := hAffA
    have hzB_eq : bary2DB a b c z = αB + βB * tmax := hAffB
    have hzC_eq : bary2DC a b c z = αC + βC * tmax := hAffC
    have hz_T : z ∈ triHull2D (a, b, c) := by
      rw [mem_triHull2D_bary_iff a b c z hD, hzA_eq, hzB_eq, hzC_eq]
      exact ⟨chord_interval_nonneg αA βA 0 tmax (by linarith)
               (le_trans (lower_le_of_nonneg_at αA βA 0 le_rfl (by linarith)) htmax0)
               (min_le_left _ _),
             chord_interval_nonneg αB βB 0 tmax (by linarith)
               (le_trans (lower_le_of_nonneg_at αB βB 0 le_rfl (by linarith)) htmax0)
               (le_trans (min_le_right _ _) (min_le_left _ _)),
             chord_interval_nonneg αC βC 0 tmax (by linarith)
               (le_trans (lower_le_of_nonneg_at αC βC 0 le_rfl (by linarith)) htmax0)
               (le_trans (min_le_right _ _) (min_le_right _ _))⟩
    obtain ⟨hSideBC, hSideAC, hSideAB⟩ :=
      bary_zero_openSegment a b c z hD hz_T
        (fun h => ha (h ▸ hz_seg)) (fun h => hb (h ▸ hz_seg)) (fun h => hc (h ▸ hz_seg))
    rcases min_choice hA (min hB hC) with heqA | heqBC
    · have h0A := (upper_vanish_of_eq αA βA tmax htmax1 heqA).2
      exact Or.inr ⟨z, hz_seg, Or.inr (hSideBC (hzA_eq.trans h0A))⟩
    · rcases min_choice hB hC with heqB | heqC
      · have h0B := (upper_vanish_of_eq αB βB tmax htmax1 (heqBC.trans heqB)).2
        exact Or.inl ⟨z, hz_seg, hSideAC (hzB_eq.trans h0B)⟩
      · have h0C := (upper_vanish_of_eq αC βC tmax htmax1 (heqBC.trans heqC)).2
        exact Or.inr ⟨z, hz_seg, Or.inl (hSideAB (hzC_eq.trans h0C))⟩

  have tri_chord_two_open_sides_2d : ∀ (a b c p q : ℝ × ℝ),
      let T2D := triHull2D (a, b, c)
      let E := segment ℝ p q
      det2D (b - a) (c - a) ≠ 0 →
      p ∉ T2D →
      q ∉ T2D →
      a ∉ E →
      b ∉ E →
      c ∉ E →
      (E ∩ T2D).Nonempty →
      ((E ∩ openSegment ℝ a b).Nonempty ∧ (E ∩ openSegment ℝ b c).Nonempty) ∨
      ((E ∩ openSegment ℝ a b).Nonempty ∧ (E ∩ openSegment ℝ a c).Nonempty) ∨
      ((E ∩ openSegment ℝ b c).Nonempty ∧ (E ∩ openSegment ℝ a c).Nonempty) := by
    dsimp only
    intro a b c p q hD hp hq ha hb hc ⟨z₀, hz₀_E, hz₀_T⟩
    rw [mem_segment_iff_icc] at hz₀_E
    rcases hz₀_E with ⟨t₀, ⟨ht₀0, ht₀1⟩, hz₀_eq⟩
    have ht₀_ne0 : t₀ ≠ 0 := by
      rintro rfl; simp at hz₀_eq; subst hz₀_eq; exact hp hz₀_T
    have ht₀_ne1 : t₀ ≠ 1 := by
      rintro rfl; simp at hz₀_eq; subst hz₀_eq; exact hq hz₀_T
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀0 (Ne.symm ht₀_ne0)
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀1 ht₀_ne1
    let αA := bary2DA a b c p
    let αB := bary2DB a b c p
    let αC := bary2DC a b c p
    let βA := bary2DA a b c q - αA
    let βB := bary2DB a b c q - αB
    let βC := bary2DC a b c q - αC
    obtain ⟨hAff0A, hAff0B, hAff0C⟩ := bary_aff a b c p q t₀ hD
    rw [hz₀_eq] at hAff0A hAff0B hAff0C
    obtain ⟨hz₀A, hz₀B, hz₀C⟩ := (mem_triHull2D_bary_iff a b c z₀ hD).mp hz₀_T
    have h0A : 0 ≤ αA + βA * t₀ := hAff0A ▸ hz₀A
    have h0B : 0 ≤ αB + βB * t₀ := hAff0B ▸ hz₀B
    have h0C : 0 ≤ αC + βC * t₀ := hAff0C ▸ hz₀C
    have hp_neg : αA < 0 ∨ αB < 0 ∨ αC < 0 := by
      rw [mem_triHull2D_bary_iff a b c p hD] at hp
      by_contra hall
      push_neg at hall
      exact hp hall
    have hq_neg : αA + βA < 0 ∨ αB + βB < 0 ∨ αC + βC < 0 := by
      rw [mem_triHull2D_bary_iff a b c q hD] at hq
      by_contra hall
      push_neg at hall
      exact hq ⟨by dsimp [αA, βA] at hall; linarith,
                by dsimp [αB, βB] at hall; linarith,
                by dsimp [αC, βC] at hall; linarith⟩
    let ℓA : ℝ := if 0 < βA then (-αA) / βA else 0
    let ℓB : ℝ := if 0 < βB then (-αB) / βB else 0
    let ℓC : ℝ := if 0 < βC then (-αC) / βC else 0
    let hA : ℝ := if βA < 0 then αA / (-βA) else 1
    let hB : ℝ := if βB < 0 then αB / (-βB) else 1
    let hC : ℝ := if βC < 0 then αC / (-βC) else 1
    let tmin : ℝ := max ℓA (max ℓB ℓC)
    let tmax : ℝ := min hA (min hB hC)
    have htmin_le_t₀ : tmin ≤ t₀ :=
      max_le (lower_le_of_nonneg_at αA βA t₀ ht₀0 h0A)
        (max_le (lower_le_of_nonneg_at αB βB t₀ ht₀0 h0B)
          (lower_le_of_nonneg_at αC βC t₀ ht₀0 h0C))
    have ht₀_le_tmax : t₀ ≤ tmax :=
      le_min (upper_ge_of_nonneg_at αA βA t₀ ht₀1 h0A)
        (le_min (upper_ge_of_nonneg_at αB βB t₀ ht₀1 h0B)
          (upper_ge_of_nonneg_at αC βC t₀ ht₀1 h0C))
    have htmin_le_tmax : tmin ≤ tmax := le_trans htmin_le_t₀ ht₀_le_tmax
    have htmin_pos : 0 < tmin := by
      rcases hp_neg with hnA | hnB | hnC
      · exact lt_of_lt_of_le (lower_pos_of_neg_start αA βA t₀ ht₀_pos h0A hnA)
          (le_max_left _ _)
      · exact lt_of_lt_of_le (lower_pos_of_neg_start αB βB t₀ ht₀_pos h0B hnB)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact lt_of_lt_of_le (lower_pos_of_neg_start αC βC t₀ ht₀_pos h0C hnC)
          (le_trans (le_max_right _ _) (le_max_right _ _))
    have htmax_lt1 : tmax < 1 := by
      rcases hq_neg with hnA | hnB | hnC
      · exact lt_of_le_of_lt (min_le_left _ _)
          (upper_lt_one_of_neg_sum αA βA t₀ ht₀_lt1 h0A hnA)
      · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _))
          (upper_lt_one_of_neg_sum αB βB t₀ ht₀_lt1 h0B hnB)
      · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _))
          (upper_lt_one_of_neg_sum αC βC t₀ ht₀_lt1 h0C hnC)
    have hPt_in_ET : ∀ t : ℝ, tmin ≤ t → t ≤ tmax →
        let z := (1 - t) • p + t • q
        z ∈ segment ℝ p q ∧ z ∈ triHull2D (a, b, c) ∧
        (bary2DA a b c z = 0 → (segment ℝ p q ∩ openSegment ℝ b c).Nonempty) ∧
        (bary2DB a b c z = 0 → (segment ℝ p q ∩ openSegment ℝ a c).Nonempty) ∧
        (bary2DC a b c z = 0 → (segment ℝ p q ∩ openSegment ℝ a b).Nonempty) := by
      intro t ht_lo ht_hi
      let z := (1 - t) • p + t • q
      have hz_seg : z ∈ segment ℝ p q := by
        rw [mem_segment_iff_icc]
        exact ⟨t, ⟨le_trans htmin_pos.le ht_lo, le_trans ht_hi htmax_lt1.le⟩, rfl⟩
      obtain ⟨hAffA, hAffB, hAffC⟩ := bary_aff a b c p q t hD
      have hz_T : z ∈ triHull2D (a, b, c) := by
        rw [mem_triHull2D_bary_iff a b c z hD, hAffA, hAffB, hAffC]
        exact ⟨chord_interval_nonneg αA βA t₀ t h0A
                 (le_trans (le_max_left _ _) ht_lo) (le_trans ht_hi (min_le_left _ _)),
               chord_interval_nonneg αB βB t₀ t h0B
                 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_lo)
                 (le_trans ht_hi (le_trans (min_le_right _ _) (min_le_left _ _))),
               chord_interval_nonneg αC βC t₀ t h0C
                 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht_lo)
                 (le_trans ht_hi (le_trans (min_le_right _ _) (min_le_right _ _)))⟩
      obtain ⟨hBC, hAC, hAB⟩ := bary_zero_openSegment a b c z hD hz_T
        (fun h => ha (h ▸ hz_seg)) (fun h => hb (h ▸ hz_seg)) (fun h => hc (h ▸ hz_seg))
      exact ⟨hz_seg, hz_T,
        fun h0 => ⟨z, hz_seg, hBC h0⟩,
        fun h0 => ⟨z, hz_seg, hAC h0⟩,
        fun h0 => ⟨z, hz_seg, hAB h0⟩⟩
    have hEntry :
        (0 < βA ∧ (segment ℝ p q ∩ openSegment ℝ b c).Nonempty) ∨
        (0 < βB ∧ (segment ℝ p q ∩ openSegment ℝ a c).Nonempty) ∨
        (0 < βC ∧ (segment ℝ p q ∩ openSegment ℝ a b).Nonempty) := by
      obtain ⟨_, _, hBC, hAC, hAB⟩ := hPt_in_ET tmin le_rfl htmin_le_tmax
      obtain ⟨hAffA, hAffB, hAffC⟩ := bary_aff a b c p q tmin hD
      rcases max_choice ℓA (max ℓB ℓC) with heqA | heqBC
      · obtain ⟨hβA, h0⟩ := lower_vanish_of_eq αA βA tmin htmin_pos heqA
        exact Or.inl ⟨hβA, hBC (hAffA.trans h0)⟩
      · rcases max_choice ℓB ℓC with heqB | heqC
        · obtain ⟨hβB, h0⟩ := lower_vanish_of_eq αB βB tmin htmin_pos (heqBC.trans heqB)
          exact Or.inr (Or.inl ⟨hβB, hAC (hAffB.trans h0)⟩)
        · obtain ⟨hβC, h0⟩ := lower_vanish_of_eq αC βC tmin htmin_pos (heqBC.trans heqC)
          exact Or.inr (Or.inr ⟨hβC, hAB (hAffC.trans h0)⟩)
    have hExit :
        (βA < 0 ∧ (segment ℝ p q ∩ openSegment ℝ b c).Nonempty) ∨
        (βB < 0 ∧ (segment ℝ p q ∩ openSegment ℝ a c).Nonempty) ∨
        (βC < 0 ∧ (segment ℝ p q ∩ openSegment ℝ a b).Nonempty) := by
      obtain ⟨_, _, hBC, hAC, hAB⟩ := hPt_in_ET tmax htmin_le_tmax le_rfl
      obtain ⟨hAffA, hAffB, hAffC⟩ := bary_aff a b c p q tmax hD
      rcases min_choice hA (min hB hC) with heqA | heqBC
      · obtain ⟨hβA, h0⟩ := upper_vanish_of_eq αA βA tmax htmax_lt1 heqA
        exact Or.inl ⟨hβA, hBC (hAffA.trans h0)⟩
      · rcases min_choice hB hC with heqB | heqC
        · obtain ⟨hβB, h0⟩ := upper_vanish_of_eq αB βB tmax htmax_lt1 (heqBC.trans heqB)
          exact Or.inr (Or.inl ⟨hβB, hAC (hAffB.trans h0)⟩)
        · obtain ⟨hβC, h0⟩ := upper_vanish_of_eq αC βC tmax htmax_lt1 (heqBC.trans heqC)
          exact Or.inr (Or.inr ⟨hβC, hAB (hAffC.trans h0)⟩)
    rcases hEntry with ⟨hPosA, hBC₁⟩ | ⟨hPosB, hAC₁⟩ | ⟨hPosC, hAB₁⟩ <;>
      rcases hExit with ⟨hNegA, hBC₂⟩ | ⟨hNegB, hAC₂⟩ | ⟨hNegC, hAB₂⟩
    · linarith
    · exact Or.inr (Or.inr ⟨hBC₁, hAC₂⟩)
    · exact Or.inl ⟨hAB₂, hBC₁⟩
    · exact Or.inr (Or.inr ⟨hBC₂, hAC₁⟩)
    · linarith
    · exact Or.inr (Or.inl ⟨hAB₂, hAC₁⟩)
    · exact Or.inl ⟨hAB₁, hBC₂⟩
    · exact Or.inr (Or.inl ⟨hAB₁, hAC₂⟩)
    · linarith

  intro polys₁ polys₂ ⟨i, L₁, A, B, C, L₂, hCom, hPrev, hNext, hBranch⟩
  set a := projXY A
  set b := projXY B
  set c := projXY C
  set T2D := triHull2D (a, b, c)
  set m := L₁.length
  have hCom_copy := hCom
  rcases hCom_copy with ⟨hReg₁, hReg₂, hm1, hDetABC, ⟨hlen, hOther, hP₁_eq, hP₂_eq⟩, _, _, _⟩
  have hD : det2D (b - a) (c - a) ≠ 0 := hDetABC
  let i₂ : Fin polys₂.length := ⟨i.val, hlen ▸ i.isLt⟩
  have hm_lt_P₁ : m < (polys₁[i.val]'i.isLt).length := by simp [hP₁_eq, m]
  have hm1_lt_P₁ : m + 1 < (polys₁[i.val]'i.isLt).length := by simp [hP₁_eq, m]
  have hm1_lt_P₂ : m + 1 < (polys₂[i₂.val]'i₂.isLt).length := by simp [i₂, hP₂_eq, m]
  have hP₁_at_m : (polys₁[i.val]'i.isLt)[m]'hm_lt_P₁ = A := by
    have hge : L₁.length ≤ m := le_rfl
    simp only [hP₁_eq, List.append_assoc, List.cons_append, List.nil_append,
      List.getElem_append_right hge, show m - L₁.length = 0 from Nat.sub_self _,
      List.getElem_cons_zero]
  have hP₁_at_m1 : (polys₁[i.val]'i.isLt)[m + 1]'hm1_lt_P₁ = C := by
    have hge : L₁.length ≤ m + 1 := Nat.le_succ _
    simp only [hP₁_eq, List.append_assoc, List.cons_append, List.nil_append,
      List.getElem_append_right hge, show m + 1 - L₁.length = 1 by omega,
      List.getElem_cons_succ, List.getElem_cons_zero]
  have hP₂_at_m1 : (polys₂[i₂.val]'i₂.isLt)[m + 1]'hm1_lt_P₂ = B := by
    have hge : L₁.length ≤ m + 1 := Nat.le_succ _
    simp only [i₂, hP₂_eq, List.append_assoc, List.cons_append, List.nil_append,
      List.getElem_append_right hge, show m + 1 - L₁.length = 1 by omega,
      List.getElem_cons_succ, List.getElem_cons_zero]

  have noninc_bg_edge_avoidance : ∀ {c₀ k₀ : ℕ},
      IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ →
      (a ∉ polyEdgeSeg2D polys₁ c₀ k₀ ∧
       b ∉ polyEdgeSeg2D polys₁ c₀ k₀ ∧
       c ∉ polyEdgeSeg2D polys₁ c₀ k₀) ∧
      ((∀ c' < polys₁.length, ∀ k' < (polys₁.getD c' []).length,
          (c', k') ≠ (i.val, m) → (c', k') ≠ (i.val, m + 1) →
          projXY ((polys₁.getD c' []).getD k' 0) ∉ T2D) →
        let P₀ := polys₁.getD c₀ []
        projXY (P₀.getD k₀ 0) ∉ T2D ∧
        projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ∉ T2D) := by
    intro c₀ k₀ ⟨hc₀, hk₀, hne_m1, hne_m, hne_m1p⟩
    have hP₀_eq : polys₁.getD c₀ [] = polys₁[c₀]'hc₀ := getD_nil_eq polys₁ c₀ hc₀
    have hP₀_len3 : 3 ≤ (polys₁.getD c₀ []).length := by
      rw [hP₀_eq]
      exact (hReg₁.1.2.1 (polys₁[c₀]'hc₀) (List.getElem_mem _)).1
    have hmod_lt : (k₀ + 1) % (polys₁.getD c₀ []).length < (polys₁.getD c₀ []).length :=
      Nat.mod_lt _ (by omega)
    have hne_nxt_m : (c₀, (k₀ + 1) % (polys₁.getD c₀ []).length) ≠ (i.val, m) := by
      intro heq
      have hc_eq : c₀ = i.val := (Prod.mk.inj heq).1
      have hm_eq : (k₀ + 1) % (polys₁.getD c₀ []).length = m := (Prod.mk.inj heq).2
      by_cases hlt : k₀ + 1 < (polys₁.getD c₀ []).length
      · rw [Nat.mod_eq_of_lt hlt] at hm_eq
        exact hne_m1 (Prod.ext hc_eq (by omega))
      · have heq_len : k₀ + 1 = (polys₁.getD c₀ []).length := by omega
        rw [heq_len, Nat.mod_self] at hm_eq
        omega
    have hne_nxt_m1 : (c₀, (k₀ + 1) % (polys₁.getD c₀ []).length) ≠ (i.val, m + 1) := by
      intro heq
      have hc_eq : c₀ = i.val := (Prod.mk.inj heq).1
      have hm_eq : (k₀ + 1) % (polys₁.getD c₀ []).length = m + 1 := (Prod.mk.inj heq).2
      by_cases hlt : k₀ + 1 < (polys₁.getD c₀ []).length
      · rw [Nat.mod_eq_of_lt hlt] at hm_eq
        exact hne_m (Prod.ext hc_eq (by omega))
      · have heq_len : k₀ + 1 = (polys₁.getD c₀ []).length := by omega
        rw [heq_len, Nat.mod_self] at hm_eq
        omega
    have hk₀' : k₀ < (polys₁[c₀]'hc₀).length := hP₀_eq ▸ hk₀
    have hex_polys₂ :
        ∃ (c₂' : Fin polys₂.length) (k₂' : Fin (polys₂[c₂'.val]'c₂'.isLt).length),
          (c₂'.val, k₂'.val) ≠ (i.val, m + 1) ∧
          (c₂'.val, (k₂'.val + 1) % (polys₂[c₂'.val]'c₂'.isLt).length) ≠ (i.val, m + 1) ∧
          (polys₂[c₂'.val]'c₂'.isLt).getD k₂'.val 0 = (polys₁.getD c₀ []).getD k₀ 0 ∧
          (polys₂[c₂'.val]'c₂'.isLt).getD
              ((k₂'.val + 1) % (polys₂[c₂'.val]'c₂'.isLt).length) 0 =
            (polys₁.getD c₀ []).getD ((k₀ + 1) % (polys₁.getD c₀ []).length) 0 := by
      let c₂' : Fin polys₂.length := ⟨c₀, hlen ▸ hc₀⟩
      rw [hP₀_eq]
      by_cases hci : c₀ = i.val
      · subst hci
        have hPi₁ : polys₁[i.val]'hc₀ = L₁ ++ [A, C] ++ L₂ := hP₁_eq
        have hPi₂ : polys₂[c₂'.val]'c₂'.isLt = L₁ ++ [A, B, C] ++ L₂ := hP₂_eq
        have hlen₁ : (polys₁[i.val]'hc₀).length = m + 2 + L₂.length := by
          simp [hPi₁, m]; omega
        have hlen₂ : (polys₂[c₂'.val]'c₂'.isLt).length = m + 3 + L₂.length := by
          simp [hPi₂, m]; omega
        have hk₀_split : k₀ < m - 1 ∨ m + 1 < k₀ := by
          by_cases h1 : k₀ < m - 1
          · exact Or.inl h1
          · by_cases h2 : m + 1 < k₀
            · exact Or.inr h2
            · have hcases : k₀ = m - 1 ∨ k₀ = m ∨ k₀ = m + 1 := by omega
              rcases hcases with hc1 | hc2 | hc3
              · exact False.elim (hne_m1 (Prod.ext rfl hc1))
              · exact False.elim (hne_m (Prod.ext rfl hc2))
              · exact False.elim (hne_m1p (Prod.ext rfl hc3))
        rcases hk₀_split with hlt_m1 | hgt_m1
        · have hk₂_lt : k₀ < (polys₂[c₂'.val]'c₂'.isLt).length := by omega
          have hmod₂ : (k₀ + 1) % (polys₂[c₂'.val]'c₂'.isLt).length = k₀ + 1 :=
            Nat.mod_eq_of_lt (by omega)
          have hmod₁ : (k₀ + 1) % (polys₁[i.val]'hc₀).length = k₀ + 1 :=
            Nat.mod_eq_of_lt (by omega)
          refine ⟨c₂', ⟨k₀, hk₂_lt⟩, ?_, ?_, ?_, ?_⟩
          · intro heq; have hv := (Prod.mk.inj heq).2; dsimp only at hv; omega
          · intro heq; have hv := (Prod.mk.inj heq).2; dsimp only at hv; rw [hmod₂] at hv; omega
          · dsimp only
            rw [← getElem_eq_getD_zero _ _ hk₂_lt, ← getElem_eq_getD_zero _ _ hk₀']
            have hk_L₁ : k₀ < L₁.length := by omega
            simp only [hPi₂, hPi₁, List.append_assoc, List.getElem_append_left hk_L₁]
          · dsimp only
            rw [hmod₂, hmod₁,
                ← getElem_eq_getD_zero _ (k₀ + 1) (by omega),
                ← getElem_eq_getD_zero _ (k₀ + 1) (by omega)]
            have hk1_L₁ : k₀ + 1 < L₁.length := by omega
            simp only [hPi₂, hPi₁, List.append_assoc, List.getElem_append_left hk1_L₁]
        · have hk₂_lt : k₀ + 1 < (polys₂[c₂'.val]'c₂'.isLt).length := by omega
          refine ⟨c₂', ⟨k₀ + 1, hk₂_lt⟩, ?_, ?_, ?_, ?_⟩
          · intro heq; have hv := (Prod.mk.inj heq).2; dsimp only at hv; omega
          · intro heq
            have hv := (Prod.mk.inj heq).2
            dsimp only at hv
            by_cases hk1_lt : k₀ + 1 < (polys₁[i.val]'hc₀).length
            · have hmod₂ : (k₀ + 1 + 1) % (polys₂[c₂'.val]'c₂'.isLt).length = k₀ + 2 :=
                Nat.mod_eq_of_lt (by omega)
              rw [hmod₂] at hv; omega
            · have heq₂ : k₀ + 1 + 1 = (polys₂[c₂'.val]'c₂'.isLt).length := by omega
              rw [heq₂, Nat.mod_self] at hv; omega
          · dsimp only
            rw [← getElem_eq_getD_zero _ (k₀ + 1) hk₂_lt, ← getElem_eq_getD_zero _ k₀ hk₀']
            have hge₂ : (L₁ ++ [A, B, C]).length ≤ k₀ + 1 := by simp; omega
            have hge₁ : (L₁ ++ [A, C]).length ≤ k₀ := by simp; omega
            simp only [hPi₂, hPi₁]
            rw [List.getElem_append_right hge₂, List.getElem_append_right hge₁]
            congr 1
            simp
          · dsimp only
            by_cases hk1_lt : k₀ + 1 < (polys₁[i.val]'hc₀).length
            · have hmod₂ : (k₀ + 1 + 1) % (polys₂[c₂'.val]'c₂'.isLt).length = k₀ + 2 :=
                Nat.mod_eq_of_lt (by omega)
              have hmod₁ : (k₀ + 1) % (polys₁[i.val]'hc₀).length = k₀ + 1 :=
                Nat.mod_eq_of_lt hk1_lt
              rw [hmod₂, hmod₁,
                  ← getElem_eq_getD_zero _ (k₀ + 2) (by omega),
                  ← getElem_eq_getD_zero _ (k₀ + 1) hk1_lt]
              have hge₂ : (L₁ ++ [A, B, C]).length ≤ k₀ + 2 := by simp; omega
              have hge₁ : (L₁ ++ [A, C]).length ≤ k₀ + 1 := by simp; omega
              simp only [hPi₂, hPi₁]
              rw [List.getElem_append_right hge₂, List.getElem_append_right hge₁]
              congr 1
              simp
            · have heq₁ : k₀ + 1 = (polys₁[i.val]'hc₀).length := by omega
              have heq₂ : k₀ + 1 + 1 = (polys₂[c₂'.val]'c₂'.isLt).length := by omega
              rw [heq₂, heq₁, Nat.mod_self, Nat.mod_self,
                  ← getElem_eq_getD_zero _ 0 (by omega),
                  ← getElem_eq_getD_zero _ 0 (by omega)]
              have h0_L₁ : 0 < L₁.length := by omega
              simp only [hPi₂, hPi₁, List.append_assoc, List.getElem_append_left h0_L₁]
      · have hj_ne : (⟨c₀, hc₀⟩ : Fin polys₁.length) ≠ i := fun heq => hci (congrArg Fin.val heq)
        have hEqComp : polys₁[c₀]'hc₀ = polys₂[c₂'.val]'c₂'.isLt := hOther ⟨c₀, hc₀⟩ hj_ne
        have hk₂_lt : k₀ < (polys₂[c₂'.val]'c₂'.isLt).length := hEqComp ▸ hk₀'
        refine ⟨c₂', ⟨k₀, hk₂_lt⟩,
          fun heq => hci (Prod.mk.inj heq).1,
          fun heq => hci (Prod.mk.inj heq).1, ?_, ?_⟩
        · dsimp only [c₂']; rw [← hEqComp]
        · dsimp only [c₂']; rw [← hEqComp]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro ha_seg
      unfold polyEdgeSeg2D at ha_seg
      dsimp only at ha_seg
      rw [hP₀_eq] at ha_seg
      obtain ⟨s, hs, hpl, hnat⟩ := exists_plCurve_of_mem_edgeSeg (polys₁[c₀]'hc₀) k₀ hk₀' a ha_seg
      have hxy : projXY ((polys₁[i.val]'i.isLt)[m]'hm_lt_P₁) =
          projXY (plCurve (polys₁[c₀]'hc₀) s) := by
        rw [hP₁_at_m, hpl]
      obtain ⟨hi_eq, hs_eq⟩ := hReg₁.2.2.1 i ⟨m, hm_lt_P₁⟩ ⟨c₀, hc₀⟩ s hs hxy
      have hc_eq : c₀ = i.val := (congrArg Fin.val hi_eq).symm
      rcases hnat m hs_eq with rfl | hm_nxt
      · exact hne_m (Prod.ext hc_eq rfl)
      · rw [← hP₀_eq] at hm_nxt
        exact hne_nxt_m (Prod.ext hc_eq hm_nxt.symm)
    · intro hb_seg
      obtain ⟨c₂', k₂', hne₂_cur, hne₂_nxt, hv0, hv1⟩ := hex_polys₂
      unfold polyEdgeSeg2D at hb_seg
      dsimp only at hb_seg
      rw [← hv0, ← hv1] at hb_seg
      obtain ⟨s, hs, hpl, hnat⟩ :=
        exists_plCurve_of_mem_edgeSeg (polys₂[c₂'.val]'c₂'.isLt) k₂'.val k₂'.isLt b hb_seg
      have hxy : projXY ((polys₂[i₂.val]'i₂.isLt)[m + 1]'hm1_lt_P₂) =
          projXY (plCurve (polys₂[c₂'.val]'c₂'.isLt) s) := by
        rw [hP₂_at_m1, hpl]
      obtain ⟨hi_eq, hs_eq⟩ := hReg₂.2.2.1 i₂ ⟨m + 1, hm1_lt_P₂⟩ c₂' s hs hxy
      have hc_eq : c₂'.val = i.val := (congrArg Fin.val hi_eq).symm
      rcases hnat (m + 1) hs_eq with hm_cur | hm_nxt
      · exact hne₂_cur (Prod.ext hc_eq hm_cur.symm)
      · exact hne₂_nxt (Prod.ext hc_eq hm_nxt.symm)
    · intro hc_seg
      unfold polyEdgeSeg2D at hc_seg
      dsimp only at hc_seg
      rw [hP₀_eq] at hc_seg
      obtain ⟨s, hs, hpl, hnat⟩ := exists_plCurve_of_mem_edgeSeg (polys₁[c₀]'hc₀) k₀ hk₀' c hc_seg
      have hxy : projXY ((polys₁[i.val]'i.isLt)[m + 1]'hm1_lt_P₁) =
          projXY (plCurve (polys₁[c₀]'hc₀) s) := by
        rw [hP₁_at_m1, hpl]
      obtain ⟨hi_eq, hs_eq⟩ := hReg₁.2.2.1 i ⟨m + 1, hm1_lt_P₁⟩ ⟨c₀, hc₀⟩ s hs hxy
      have hc_eq : c₀ = i.val := (congrArg Fin.val hi_eq).symm
      rcases hnat (m + 1) hs_eq with rfl | hm_nxt
      · exact hne_m1p (Prod.ext hc_eq rfl)
      · rw [← hP₀_eq] at hm_nxt
        exact hne_nxt_m1 (Prod.ext hc_eq hm_nxt.symm)
    · intro hNoVert
      exact ⟨hNoVert c₀ hc₀ k₀ hk₀ hne_m hne_m1p,
             hNoVert c₀ hc₀ _ hmod_lt hne_nxt_m hne_nxt_m1⟩

  rcases hBranch with
    ⟨c_v, k_v, hc_v, hk_v, hv_int, hBg_in, hBg_out, hOut_in, hOut_nxt, hOtherDisj⟩ |
    ⟨hNoVert, hSub⟩
  · set Pv := polys₁.getD c_v []
    let k_in := (k_v + Pv.length - 1) % Pv.length
    have hkin_succ : (k_in + 1) % Pv.length = k_v := by
      dsimp only [k_in]
      by_cases hkv0 : k_v = 0
      · subst hkv0
        rw [Nat.zero_add]
        have hmod1 : (Pv.length - 1) % Pv.length = Pv.length - 1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod1, show Pv.length - 1 + 1 = Pv.length by omega, Nat.mod_self]
      · have hadd : k_v + Pv.length - 1 = (k_v - 1) + Pv.length := by omega
        have hmod1 : ((k_v - 1) + Pv.length) % Pv.length = k_v - 1 := by
          rw [Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hadd, hmod1, show k_v - 1 + 1 = k_v by omega]
        exact Nat.mod_eq_of_lt hk_v
    have hSeg_in : polyEdgeSeg2D polys₁ c_v k_in =
        segment ℝ (projXY (Pv.getD k_v 0)) (projXY (Pv.getD k_in 0)) := by
      unfold polyEdgeSeg2D
      dsimp only
      change segment ℝ (projXY (Pv.getD k_in 0)) (projXY (Pv.getD ((k_in + 1) % Pv.length) 0)) = _
      rw [hkin_succ, segment_symm ℝ]
    have hv_T : projXY (Pv.getD k_v 0) ∈ T2D := hv_int.1
    obtain ⟨⟨ha_in, hb_in, hc_in⟩, _⟩ := noninc_bg_edge_avoidance hBg_in
    obtain ⟨⟨ha_out, hb_out, hc_out⟩, _⟩ := noninc_bg_edge_avoidance hBg_out
    have hExit_in :
        (polyEdgeSeg2D polys₁ c_v k_in ∩ openSegment ℝ a c).Nonempty ∨
        (polyEdgeSeg2D polys₁ c_v k_in ∩ (openSegment ℝ a b ∪ openSegment ℝ b c)).Nonempty := by
      rw [hSeg_in] at ha_in hb_in hc_in ⊢
      exact tri_ray_exit_2d a b c (projXY (Pv.getD k_v 0)) (projXY (Pv.getD k_in 0))
        hD hv_T hOut_in ha_in hb_in hc_in
    have hExit_out :
        (polyEdgeSeg2D polys₁ c_v k_v ∩ openSegment ℝ a c).Nonempty ∨
        (polyEdgeSeg2D polys₁ c_v k_v ∩ (openSegment ℝ a b ∪ openSegment ℝ b c)).Nonempty :=
      tri_ray_exit_2d a b c
        (projXY (Pv.getD k_v 0)) (projXY (Pv.getD ((k_v + 1) % Pv.length) 0))
        hD hv_T hOut_nxt ha_out hb_out hc_out
    rcases hExit_in with hIn_AC | hIn_ABBC <;> rcases hExit_out with hOut_AC | hOut_ABBC
    · exact AtomicRegularStep.r2Tri i L₁ A B C L₂ hCom hPrev hNext
        (Or.inr ⟨c_v, k_v, hc_v, hk_v, hv_int, hBg_in, hBg_out, hOut_in, hOut_nxt,
          hOtherDisj, Or.inl ⟨hIn_AC, hOut_AC⟩⟩)
    · exact AtomicRegularStep.preservingTri i L₁ A B C L₂ hCom hPrev hNext
        (Or.inr ⟨c_v, k_v, hc_v, hk_v, hv_int, hBg_in, hBg_out, hOut_in, hOut_nxt,
          hOtherDisj, Or.inl ⟨hIn_AC, hOut_ABBC⟩⟩)
    · exact AtomicRegularStep.preservingTri i L₁ A B C L₂ hCom hPrev hNext
        (Or.inr ⟨c_v, k_v, hc_v, hk_v, hv_int, hBg_in, hBg_out, hOut_in, hOut_nxt,
          hOtherDisj, Or.inr ⟨hOut_AC, hIn_ABBC⟩⟩)
    · exact AtomicRegularStep.r2Tri i L₁ A B C L₂ hCom hPrev hNext
        (Or.inr ⟨c_v, k_v, hc_v, hk_v, hv_int, hBg_in, hBg_out, hOut_in, hOut_nxt,
          hOtherDisj, Or.inr ⟨hIn_ABBC, hOut_ABBC⟩⟩)
  · rcases hSub with hAtMostOne | ⟨hAllBase, hPairDisj⟩ |
      ⟨c₁, k₁, c₂, k₂, hBg₁, hBg₂, hNePair, hCross, hBase₁, hBase₂, hOtherDisj⟩
    · by_cases hAny : ∃ c₀ k₀ : ℕ,
          IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ ∧
          (polyEdgeSeg2D polys₁ c₀ k₀ ∩ T2D).Nonempty
      · rcases hAny with ⟨c₀, k₀, hBg₀, hNe₀⟩
        obtain ⟨⟨ha₀, hb₀, hc₀⟩, hEnd₀⟩ := noninc_bg_edge_avoidance hBg₀
        obtain ⟨hp₀, hq₀⟩ := hEnd₀ hNoVert
        have hSides₀ := tri_chord_two_open_sides_2d a b c
          (projXY ((polys₁.getD c₀ []).getD k₀ 0))
          (projXY ((polys₁.getD c₀ []).getD ((k₀ + 1) % (polys₁.getD c₀ []).length) 0))
          hD hp₀ hq₀ ha₀ hb₀ hc₀ hNe₀
        by_cases hHitAC : (polyEdgeSeg2D polys₁ c₀ k₀ ∩ openSegment ℝ a c).Nonempty
        · have hHitABBC :
              (polyEdgeSeg2D polys₁ c₀ k₀ ∩ (openSegment ℝ a b ∪ openSegment ℝ b c)).Nonempty := by
            rcases hSides₀ with ⟨⟨x, hxE, hxAB⟩, _⟩ | ⟨⟨x, hxE, hxAB⟩, _⟩ | ⟨⟨x, hxE, hxBC⟩, _⟩
            · exact ⟨x, hxE, Or.inl hxAB⟩
            · exact ⟨x, hxE, Or.inl hxAB⟩
            · exact ⟨x, hxE, Or.inr hxBC⟩
          refine AtomicRegularStep.preservingTri i L₁ A B C L₂ hCom hPrev hNext
            (Or.inl ⟨hNoVert, ?_, ?_⟩)
          · intro c' k' hBg' hNe'
            have heq := hAtMostOne c' k' c₀ k₀ hBg' hBg₀ hNe' hNe₀
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨hHitAC, hHitABBC⟩
          · intro c₁ k₁ c₂ k₂ hBg₁ hBg₂ hne
            rw [Set.disjoint_left]
            intro x ⟨hx₁, hxT⟩ ⟨hx₂, _⟩
            exact hne (hAtMostOne c₁ k₁ c₂ k₂ hBg₁ hBg₂ ⟨x, hx₁, hxT⟩ ⟨x, hx₂, hxT⟩)
        · have hHitAB_BC :
              (polyEdgeSeg2D polys₁ c₀ k₀ ∩ openSegment ℝ a b).Nonempty ∧
              (polyEdgeSeg2D polys₁ c₀ k₀ ∩ openSegment ℝ b c).Nonempty := by
            rcases hSides₀ with h1 | ⟨_, hAC⟩ | ⟨_, hAC⟩
            · exact h1
            · exact False.elim (hHitAC hAC)
            · exact False.elim (hHitAC hAC)
          have hDisjAC : Disjoint (polyEdgeSeg2D polys₁ c₀ k₀) (segment ℝ a c) := by
            rw [← insert_endpoints_openSegment ℝ a c, Set.disjoint_left]
            intro x hxE hxSeg
            rcases hxSeg with rfl | rfl | hxOpen
            · exact ha₀ hxE
            · exact hc₀ hxE
            · exact hHitAC ⟨x, hxE, hxOpen⟩
          have hOtherDisj : ∀ c' k', IsNonIncBgEdgeIdx polys₁ i m c' k' → (c', k') ≠ (c₀, k₀) →
              Disjoint (polyEdgeSeg2D polys₁ c' k') T2D := by
            intro c' k' hBg' hne
            rw [Set.disjoint_left]
            intro x hx' hxT
            exact hne (hAtMostOne c' k' c₀ k₀ hBg' hBg₀ ⟨x, hx', hxT⟩ hNe₀)
          exact AtomicRegularStep.r2Tri i L₁ A B C L₂ hCom hPrev hNext
            (Or.inl ⟨c₀, k₀, hBg₀, hp₀, hq₀, hDisjAC, hHitAB_BC.1, hHitAB_BC.2, hOtherDisj⟩)
      · refine AtomicRegularStep.preservingTri i L₁ A B C L₂ hCom hPrev hNext
          (Or.inl ⟨hNoVert, ?_, ?_⟩)
        · intro c' k' hBg' hNe'
          exact False.elim (hAny ⟨c', k', hBg', hNe'⟩)
        · intro c₁ k₁ c₂ k₂ hBg₁ _ _
          rw [Set.disjoint_left]
          intro x ⟨hx₁, hxT⟩ _
          exact hAny ⟨c₁, k₁, hBg₁, ⟨x, hx₁, hxT⟩⟩
    · refine AtomicRegularStep.preservingTri i L₁ A B C L₂ hCom hPrev hNext
        (Or.inl ⟨hNoVert, ?_, hPairDisj⟩)
      intro c' k' hBg' hNe'
      obtain ⟨⟨ha', hb', hc'⟩, hEnd'⟩ := noninc_bg_edge_avoidance hBg'
      obtain ⟨hp', hq'⟩ := hEnd' hNoVert
      have hSides' := tri_chord_two_open_sides_2d a b c
        (projXY ((polys₁.getD c' []).getD k' 0))
        (projXY ((polys₁.getD c' []).getD ((k' + 1) % (polys₁.getD c' []).length) 0))
        hD hp' hq' ha' hb' hc' hNe'
      refine ⟨hAllBase c' k' hBg' hNe', ?_⟩
      rcases hSides' with ⟨⟨x, hxE, hxAB⟩, _⟩ | ⟨⟨x, hxE, hxAB⟩, _⟩ | ⟨⟨x, hxE, hxBC⟩, _⟩
      · exact ⟨x, hxE, Or.inl hxAB⟩
      · exact ⟨x, hxE, Or.inl hxAB⟩
      · exact ⟨x, hxE, Or.inr hxBC⟩
    · exact AtomicRegularStep.r3Tri i L₁ A B C L₂ hCom hPrev hNext c₁ k₁ c₂ k₂
        hBg₁ hBg₂ hNePair
        ((noninc_bg_edge_avoidance hBg₁).2 hNoVert)
        ((noninc_bg_edge_avoidance hBg₂).2 hNoVert)
        hCross hBase₁ hBase₂ hOtherDisj

