import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05
import Submission.Shared.Part04
import Submission.ConwayDiagram.SharedPL.Part65

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem freudenthal_2d_slice_bijection_and_mesh_transfer (R₀ y_L y_R μ₀ η : ℝ) (Q_src Q_dst : List (ℝ × ℝ))
    (idxTris : List (ℕ × ℕ × ℕ × ℤ))
    (hR₀ : 2 < R₀)
    (hμ₀ : 0 < μ₀)
    (hη : 0 ≤ η)
    (hSmall : 64 * R₀ * η ≤ μ₀)
    (hLen : Q_dst.length = Q_src.length)
    (hSimple_dst : IsSimplePoly2D Q_dst)
    (hBound_src : ∀ p ∈ Q_src, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2)
    (hBound_dst : ∀ p ∈ Q_dst, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2)
    (hDist : ∀ m : ℕ, dist (Q_dst.getD m (0, 0)) (Q_src.getD m (0, 0)) ≤ η)
    (hMesh_src : IsIndexedSquareMesh2D R₀ y_L y_R Q_src idxTris)
    (hDet_src : ∀ e ∈ idxTris,
      μ₀ ≤ det2D ((idxTri2D (slabMeshVerts2D R₀ y_L y_R Q_src) e).2.1 -
                    (idxTri2D (slabMeshVerts2D R₀ y_L y_R Q_src) e).1)
                 ((idxTri2D (slabMeshVerts2D R₀ y_L y_R Q_src) e).2.2 -
                    (idxTri2D (slabMeshVerts2D R₀ y_L y_R Q_src) e).1)) :
    let V_src := slabMeshVerts2D R₀ y_L y_R Q_src
    let V_dst := slabMeshVerts2D R₀ y_L y_R Q_dst
    IsIndexedSquareMesh2D R₀ y_L y_R Q_dst idxTris ∧
    ∃ G : ℝ → ℝ × ℝ → ℝ × ℝ,
      ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        Function.Bijective (fun p => p + G lam p) ∧
        (∀ p : ℝ × ℝ, ¬ (|p.1| < R₀ ∧ |p.2| < R₀) → G lam p = (0, 0)) ∧
        ∀ e ∈ idxTris, ∀ β_i β_j β_k : ℝ,
          0 ≤ β_i → 0 ≤ β_j → 0 ≤ β_k → β_i + β_j + β_k = 1 →
          G lam (β_i • V_src.getD e.1 (0, 0) + β_j • V_src.getD e.2.1 (0, 0) +
                 β_k • V_src.getD e.2.2.1 (0, 0)) =
            freudenthalTriDisp2D V_src V_dst e.1 e.2.1 e.2.2.1 lam β_i β_j β_k :=
by
  intro V_src V_dst
  rcases hMesh_src with ⟨hy_L, hy_R, hNodup_src, hIdxNe, hTri_src, hDisj_src, hCov_src,
    hInter_src, hPolyEdges_src⟩
  have hR₀_pos : 0 < R₀ := by linarith
  have hR₀_nonneg : 0 ≤ R₀ := le_of_lt hR₀_pos
  have hVLen : V_dst.length = V_src.length := by
    simp [V_src, V_dst, slabMeshVerts2D, hLen]

  have hVFixed : ∀ m : ℕ, Q_src.length ≤ m → V_dst.getD m (0, 0) = V_src.getD m (0, 0) := by
    intro m hm
    have hm_dst : Q_dst.length ≤ m := by omega
    dsimp only [V_src, V_dst, slabMeshVerts2D]
    rw [List.getD_append_right _ _ _ _ hm_dst, List.getD_append_right _ _ _ _ hm, hLen]

  have hVDist : ∀ m : ℕ, dist (V_dst.getD m (0, 0)) (V_src.getD m (0, 0)) ≤ η := by
    intro m
    by_cases hm : m < Q_src.length
    · have hm_dst : m < Q_dst.length := by omega
      dsimp only [V_src, V_dst, slabMeshVerts2D]
      rw [List.getD_append _ _ _ _ hm_dst, List.getD_append _ _ _ _ hm]
      exact hDist m
    · rw [hVFixed m (by omega), dist_self]
      exact hη

  have hGetDBoundOfMem : ∀ (L : List (ℝ × ℝ)),
      (∀ p ∈ L, p ∈ closedSquare2 R₀) →
      ∀ m : ℕ, L.getD m (0, 0) ∈ closedSquare2 R₀ := by
    intro L
    induction L with
    | nil =>
      intro _ m
      simp [closedSquare2, hR₀_nonneg]
    | cons p ps ih =>
      intro hL m
      cases m with
      | zero => exact hL p List.mem_cons_self
      | succ m' => exact ih (fun q hq => hL q (List.mem_cons_of_mem p hq)) m'

  have hVBound_src : ∀ m : ℕ, V_src.getD m (0, 0) ∈ closedSquare2 R₀ := by
    apply hGetDBoundOfMem
    intro p hp
    simp only [V_src, slabMeshVerts2D, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with hpQ | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := hBound_src p hpQ
      exact ⟨by linarith, by linarith⟩
    · simp [closedSquare2, abs_of_pos hR₀_pos]
    · simp [closedSquare2, abs_of_pos hR₀_pos]
    · simp [closedSquare2, abs_of_pos hR₀_pos]
    · simp [closedSquare2, abs_of_pos hR₀_pos]
    · exact ⟨by simp [abs_of_pos hR₀_pos], by linarith⟩
    · exact ⟨by simp [abs_of_pos hR₀_pos], by linarith⟩

  have hVBound_dst : ∀ m : ℕ, V_dst.getD m (0, 0) ∈ closedSquare2 R₀ := by
    apply hGetDBoundOfMem
    intro p hp
    simp only [V_dst, slabMeshVerts2D, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with hpQ | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := hBound_dst p hpQ
      exact ⟨by linarith, by linarith⟩
    · simp [closedSquare2, abs_of_pos hR₀_pos]
    · simp [closedSquare2, abs_of_pos hR₀_pos]
    · simp [closedSquare2, abs_of_pos hR₀_pos]
    · simp [closedSquare2, abs_of_pos hR₀_pos]
    · exact ⟨by simp [abs_of_pos hR₀_pos], by linarith⟩
    · exact ⟨by simp [abs_of_pos hR₀_pos], by linarith⟩

  have hDiffBound : ∀ {p q : ℝ × ℝ},
      p ∈ closedSquare2 R₀ → q ∈ closedSquare2 R₀ →
      |(p - q).1| ≤ 2 * R₀ ∧ |(p - q).2| ≤ 2 * R₀ := by
    rintro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    refine ⟨?_, ?_⟩
    · calc |p.1 - q.1| ≤ |p.1| + |q.1| := abs_sub _ _
        _ ≤ 2 * R₀ := by linarith
    · calc |p.2 - q.2| ≤ |p.2| + |q.2| := abs_sub _ _
        _ ≤ 2 * R₀ := by linarith

  have hTriDetSign : ∀ (V : List (ℝ × ℝ)) (e : ℕ × ℕ × ℕ × ℤ),
      (e.2.2.2 = 1 ∨ e.2.2.2 = -1) →
      det2D ((idxTri2D V e).2.1 - (idxTri2D V e).1)
            ((idxTri2D V e).2.2 - (idxTri2D V e).1) =
        (e.2.2.2 : ℝ) *
          det2D (V.getD e.2.1 (0, 0) - V.getD e.1 (0, 0))
                (V.getD e.2.2.1 (0, 0) - V.getD e.1 (0, 0)) := by
    intro V e hσ
    rcases hσ with h1 | hm1
    · simp only [idxTri2D, h1, show (0 : ℤ) < 1 by decide, ↓reduceIte,
        Int.cast_one, one_mul]
    · simp only [idxTri2D, hm1, show ¬ (0 : ℤ) < -1 by decide, ↓reduceIte,
        Int.cast_neg, Int.cast_one, det2D, Prod.fst_sub, Prod.snd_sub]
      ring

  have hDet_dst : ∀ e ∈ idxTris,
      0 < det2D ((idxTri2D V_dst e).2.1 - (idxTri2D V_dst e).1)
                ((idxTri2D V_dst e).2.2 - (idxTri2D V_dst e).1) := by
    intro e he
    have hσ : e.2.2.2 = 1 ∨ e.2.2.2 = -1 := (hTri_src e he).2.2.2.1
    let u := V_dst.getD e.2.1 (0, 0) - V_dst.getD e.1 (0, 0)
    let v := V_dst.getD e.2.2.1 (0, 0) - V_dst.getD e.1 (0, 0)
    let u₀ := V_src.getD e.2.1 (0, 0) - V_src.getD e.1 (0, 0)
    let v₀ := V_src.getD e.2.2.1 (0, 0) - V_src.getD e.1 (0, 0)
    obtain ⟨hu1, hu2⟩ := hDiffBound (hVBound_dst e.2.1) (hVBound_dst e.1)
    obtain ⟨hv01, hv02⟩ := hDiffBound (hVBound_src e.2.2.1) (hVBound_src e.1)
    have hdu : dist u u₀ ≤ 2 * η := by
      rw [dist_eq_norm, show u - u₀ =
          (V_dst.getD e.2.1 (0, 0) - V_src.getD e.2.1 (0, 0)) -
          (V_dst.getD e.1 (0, 0) - V_src.getD e.1 (0, 0)) by dsimp [u, u₀]; abel]
      have hsub := norm_sub_le (V_dst.getD e.2.1 (0, 0) - V_src.getD e.2.1 (0, 0))
        (V_dst.getD e.1 (0, 0) - V_src.getD e.1 (0, 0))
      simp only [← dist_eq_norm] at hsub ⊢
      linarith [hVDist e.2.1, hVDist e.1]
    have hdv : dist v v₀ ≤ 2 * η := by
      rw [dist_eq_norm, show v - v₀ =
          (V_dst.getD e.2.2.1 (0, 0) - V_src.getD e.2.2.1 (0, 0)) -
          (V_dst.getD e.1 (0, 0) - V_src.getD e.1 (0, 0)) by dsimp [v, v₀]; abel]
      have hsub := norm_sub_le (V_dst.getD e.2.2.1 (0, 0) - V_src.getD e.2.2.1 (0, 0))
        (V_dst.getD e.1 (0, 0) - V_src.getD e.1 (0, 0))
      simp only [← dist_eq_norm] at hsub ⊢
      linarith [hVDist e.2.2.1, hVDist e.1]
    have hRaw : |det2D u v - det2D u₀ v₀| ≤ 16 * R₀ * η := by
      have hId : det2D u v - det2D u₀ v₀ =
          ((u.1 - u₀.1) * v₀.2 - (u.2 - u₀.2) * v₀.1) +
          (u.1 * (v.2 - v₀.2) - u.2 * (v.1 - v₀.1)) := by
        unfold det2D; ring
      have hdu1 : |u.1 - u₀.1| ≤ dist u u₀ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hdu2 : |u.2 - u₀.2| ≤ dist u u₀ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
      have hdv1 : |v.1 - v₀.1| ≤ dist v v₀ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hdv2 : |v.2 - v₀.2| ≤ dist v v₀ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
      have hp1 : |(u.1 - u₀.1) * v₀.2| ≤ (2 * η) * (2 * R₀) := by
        rw [abs_mul]; exact mul_le_mul (le_trans hdu1 hdu) hv02 (abs_nonneg _) (by positivity)
      have hp2 : |(u.2 - u₀.2) * v₀.1| ≤ (2 * η) * (2 * R₀) := by
        rw [abs_mul]; exact mul_le_mul (le_trans hdu2 hdu) hv01 (abs_nonneg _) (by positivity)
      have hp3 : |u.1 * (v.2 - v₀.2)| ≤ (2 * R₀) * (2 * η) := by
        rw [abs_mul]; exact mul_le_mul hu1 (le_trans hdv2 hdv) (abs_nonneg _) (by positivity)
      have hp4 : |u.2 * (v.1 - v₀.1)| ≤ (2 * R₀) * (2 * η) := by
        rw [abs_mul]; exact mul_le_mul hu2 (le_trans hdv1 hdv) (abs_nonneg _) (by positivity)
      have ht1 := abs_add_le ((u.1 - u₀.1) * v₀.2 - (u.2 - u₀.2) * v₀.1)
        (u.1 * (v.2 - v₀.2) - u.2 * (v.1 - v₀.1))
      have ht2 := abs_sub ((u.1 - u₀.1) * v₀.2) ((u.2 - u₀.2) * v₀.1)
      have ht3 := abs_sub (u.1 * (v.2 - v₀.2)) (u.2 * (v.1 - v₀.1))
      rw [hId]
      linarith
    have hSigned : |(e.2.2.2 : ℝ) * det2D u v - (e.2.2.2 : ℝ) * det2D u₀ v₀| ≤ 16 * R₀ * η := by
      rcases hσ with h1 | hm1
      · simpa only [h1, Int.cast_one, one_mul] using hRaw
      · have hneg : ((e.2.2.2 : ℝ) * det2D u v - (e.2.2.2 : ℝ) * det2D u₀ v₀) =
            -(det2D u v - det2D u₀ v₀) := by rw [hm1]; push_cast; ring
        rw [hneg, abs_neg]
        exact hRaw
    have hBase : μ₀ ≤ (e.2.2.2 : ℝ) * det2D u₀ v₀ := by
      have h0 := hDet_src e he
      change μ₀ ≤ det2D ((idxTri2D V_src e).2.1 - (idxTri2D V_src e).1)
        ((idxTri2D V_src e).2.2 - (idxTri2D V_src e).1) at h0
      rwa [hTriDetSign V_src e hσ] at h0
    rw [hTriDetSign V_dst e hσ]
    have hLo := (abs_le.mp hSigned).1
    have hnn : 0 ≤ R₀ * η := mul_nonneg hR₀_nonneg hη
    linarith

  let triD : (ℕ × ℕ × ℕ × ℤ) → ℝ := fun e =>
    det2D (V_src.getD e.2.1 (0, 0) - V_src.getD e.1 (0, 0))
          (V_src.getD e.2.2.1 (0, 0) - V_src.getD e.1 (0, 0))

  have hDe_abs : ∀ e ∈ idxTris, μ₀ ≤ |triD e| := by
    intro e he
    have hσ : e.2.2.2 = 1 ∨ e.2.2.2 = -1 := (hTri_src e he).2.2.2.1
    have h0 := hDet_src e he
    change μ₀ ≤ det2D ((idxTri2D V_src e).2.1 - (idxTri2D V_src e).1)
      ((idxTri2D V_src e).2.2 - (idxTri2D V_src e).1) at h0
    rw [hTriDetSign V_src e hσ] at h0
    rcases hσ with h1 | hm1
    · rw [h1, Int.cast_one, one_mul] at h0
      exact le_trans h0 (le_abs_self _)
    · rw [hm1, Int.cast_neg, Int.cast_one, neg_one_mul] at h0
      exact le_trans h0 (neg_le_abs _)

  have hDe_ne : ∀ e ∈ idxTris, triD e ≠ 0 := by
    intro e he h0
    have hle := hDe_abs e he
    rw [h0, abs_zero] at hle
    linarith

  have hConvSq : Convex ℝ (closedSquare2 R₀) := by
    intro p hp q hq a b ha hb hab
    have hCoord : ∀ {x y : ℝ}, |x| ≤ R₀ → |y| ≤ R₀ → |a * x + b * y| ≤ R₀ := by
      intro x y hx hy
      calc |a * x + b * y|
          ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R₀ + b * R₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (a + b) * R₀ := by ring
        _ = R₀ := by rw [hab, one_mul]
    exact ⟨hCoord hp.1 hq.1, hCoord hp.2 hq.2⟩

  have hSubHull3 : ∀ (u₀ u₁ u₂ : ℝ × ℝ) (U : Set (ℝ × ℝ)),
      U ⊆ ({u₀, u₁, u₂} : Set (ℝ × ℝ)) →
      convexHull ℝ U =
        {p : ℝ × ℝ | ∃ β₀ β₁ β₂ : ℝ,
          0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
          (u₀ ∉ U → β₀ = 0) ∧ (u₁ ∉ U → β₁ = 0) ∧ (u₂ ∉ U → β₂ = 0) ∧
          p = β₀ • u₀ + β₁ • u₁ + β₂ • u₂} := by
    intro u₀ u₁ u₂ U hU
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · intro z hz
        have hz3 := hU hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz3
        rcases hz3 with rfl | rfl | rfl
        · refine ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring,
            fun h => absurd hz h, fun _ => rfl, fun _ => rfl, ?_⟩
          simp
        · refine ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring,
            fun _ => rfl, fun h => absurd hz h, fun _ => rfl, ?_⟩
          simp
        · refine ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring,
            fun _ => rfl, fun _ => rfl, fun h => absurd hz h, ?_⟩
          simp
      · rintro p ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, hαu₀, hαu₁, hαu₂, rfl⟩
          q ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγsum, hγu₀, hγu₁, hγu₂, rfl⟩ a b ha hb hab
        refine ⟨a * α₀ + b * γ₀, a * α₁ + b * γ₁, a * α₂ + b * γ₂,
          by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
        · calc (a * α₀ + b * γ₀) + (a * α₁ + b * γ₁) + (a * α₂ + b * γ₂)
              = a * (α₀ + α₁ + α₂) + b * (γ₀ + γ₁ + γ₂) := by ring
            _ = a * 1 + b * 1 := by rw [hαsum, hγsum]
            _ = 1 := by linarith
        · intro hu; rw [hαu₀ hu, hγu₀ hu]; ring
        · intro hu; rw [hαu₁ hu, hγu₁ hu]; ring
        · intro hu; rw [hαu₂ hu, hγu₂ hu]; ring
        · ext <;> simp <;> ring
    · rintro p ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hsum, hu₀, hu₁, hu₂, rfl⟩
      have hConvH : Convex ℝ (convexHull ℝ U) := convex_convexHull ℝ U
      have hSubH : U ⊆ convexHull ℝ U := subset_convexHull ℝ U
      have hMem₀ : 0 < β₀ → u₀ ∈ convexHull ℝ U := fun hpos =>
        hSubH (by by_contra h; linarith [hu₀ h])
      have hMem₁ : 0 < β₁ → u₁ ∈ convexHull ℝ U := fun hpos =>
        hSubH (by by_contra h; linarith [hu₁ h])
      have hMem₂ : 0 < β₂ → u₂ ∈ convexHull ℝ U := fun hpos =>
        hSubH (by by_contra h; linarith [hu₂ h])
      rcases eq_or_lt_of_le (add_nonneg hβ₁ hβ₂) with h12_zero | h12_pos
      · have hβ₁0 : β₁ = 0 := by linarith
        have hβ₂0 : β₂ = 0 := by linarith
        have hβ₀1 : β₀ = 1 := by linarith
        have hβ₀_pos : 0 < β₀ := by linarith
        simpa [hβ₀1, hβ₁0, hβ₂0] using hMem₀ hβ₀_pos
      · let q₁₂ : ℝ × ℝ := (β₁ / (β₁ + β₂)) • u₁ + (β₂ / (β₁ + β₂)) • u₂
        have hq₁₂ : q₁₂ ∈ convexHull ℝ U := by
          rcases eq_or_lt_of_le hβ₁ with rfl | hβ₁_pos
          · have hβ₂_pos : 0 < β₂ := by linarith
            have hq_eq : q₁₂ = u₂ := by
              dsimp only [q₁₂]
              rw [zero_div, zero_smul, zero_add, zero_add, div_self (ne_of_gt hβ₂_pos), one_smul]
            rw [hq_eq]
            exact hMem₂ hβ₂_pos
          · rcases eq_or_lt_of_le hβ₂ with rfl | hβ₂_pos
            · have hq_eq : q₁₂ = u₁ := by
                dsimp only [q₁₂]
                rw [add_zero, div_self (ne_of_gt hβ₁_pos), one_smul, zero_div, zero_smul, add_zero]
              rw [hq_eq]
              exact hMem₁ hβ₁_pos
            · exact hConvH (hMem₁ hβ₁_pos) (hMem₂ hβ₂_pos)
                (div_nonneg (le_of_lt hβ₁_pos) (le_of_lt h12_pos))
                (div_nonneg (le_of_lt hβ₂_pos) (le_of_lt h12_pos))
                (by field_simp [ne_of_gt h12_pos])
        rcases eq_or_lt_of_le hβ₀ with rfl | hβ₀_pos
        · have h12_one : β₁ + β₂ = 1 := by linarith
          have hp_eq : (0 : ℝ) • u₀ + β₁ • u₁ + β₂ • u₂ = q₁₂ := by
            dsimp only [q₁₂]
            rw [h12_one, div_one, div_one, zero_smul, zero_add]
          rw [hp_eq]
          exact hq₁₂
        · have hp_eq : β₀ • u₀ + β₁ • u₁ + β₂ • u₂ = β₀ • u₀ + (β₁ + β₂) • q₁₂ := by
            dsimp only [q₁₂]
            ext <;> simp <;> field_simp [ne_of_gt h12_pos] <;> ring
          rw [hp_eq]
          exact hConvH (hMem₀ hβ₀_pos) hq₁₂ (le_of_lt hβ₀_pos) (le_of_lt h12_pos) (by linarith)

  have hTriVertSet : ∀ (V : List (ℝ × ℝ)) (e : ℕ × ℕ × ℕ × ℤ),
      (e.2.2.2 = 1 ∨ e.2.2.2 = -1) →
      ({(idxTri2D V e).1, (idxTri2D V e).2.1, (idxTri2D V e).2.2} : Set (ℝ × ℝ)) =
        {V.getD e.1 (0, 0), V.getD e.2.1 (0, 0), V.getD e.2.2.1 (0, 0)} := by
    intro V e hσ
    rcases hσ with h1 | hm1
    · simp only [idxTri2D, h1, show (0 : ℤ) < 1 by decide, ↓reduceIte]
    · simp only [idxTri2D, hm1, show ¬ (0 : ℤ) < -1 by decide, ↓reduceIte]
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

  have hTriHullEq : ∀ (V : List (ℝ × ℝ)) (e : ℕ × ℕ × ℕ × ℤ),
      (e.2.2.2 = 1 ∨ e.2.2.2 = -1) →
      triHull2D (idxTri2D V e) =
        {p : ℝ × ℝ | ∃ β₀ β₁ β₂ : ℝ,
          0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
          p = β₀ • V.getD e.1 (0, 0) + β₁ • V.getD e.2.1 (0, 0) + β₂ • V.getD e.2.2.1 (0, 0)} := by
    intro V e hσ
    unfold triHull2D
    rw [hTriVertSet V e hσ, hSubHull3 _ _ _ _ Set.Subset.rfl]
    ext p
    simp

  have hTriSubSq_src : ∀ e ∈ idxTris, triHull2D (idxTri2D V_src e) ⊆ closedSquare2 R₀ := by
    intro e he
    have hσ : e.2.2.2 = 1 ∨ e.2.2.2 = -1 := (hTri_src e he).2.2.2.1
    unfold triHull2D
    rw [hTriVertSet V_src e hσ]
    refine convexHull_min ?_ hConvSq
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact hVBound_src e.1
    · exact hVBound_src e.2.1
    · exact hVBound_src e.2.2.1

  let baryJ : (ℕ × ℕ × ℕ × ℤ) → ℝ × ℝ → ℝ := fun e p =>
    det2D (p - V_src.getD e.1 (0, 0)) (V_src.getD e.2.2.1 (0, 0) - V_src.getD e.1 (0, 0)) / triD e
  let baryK : (ℕ × ℕ × ℕ × ℤ) → ℝ × ℝ → ℝ := fun e p =>
    det2D (V_src.getD e.2.1 (0, 0) - V_src.getD e.1 (0, 0)) (p - V_src.getD e.1 (0, 0)) / triD e
  let baryI : (ℕ × ℕ × ℕ × ℤ) → ℝ × ℝ → ℝ := fun e p =>
    1 - baryJ e p - baryK e p

  have hBarySum : ∀ (e : ℕ × ℕ × ℕ × ℤ) (p : ℝ × ℝ),
      baryI e p + baryJ e p + baryK e p = 1 := by
    intro e p; dsimp only [baryI]; ring

  have hBaryRecon : ∀ e ∈ idxTris, ∀ p : ℝ × ℝ,
      baryI e p • V_src.getD e.1 (0, 0) +
        baryJ e p • V_src.getD e.2.1 (0, 0) +
        baryK e p • V_src.getD e.2.2.1 (0, 0) = p := by
    intro e he p
    have hne := hDe_ne e he
    let a := V_src.getD e.1 (0, 0)
    let b := V_src.getD e.2.1 (0, 0)
    let c := V_src.getD e.2.2.1 (0, 0)
    let D := triD e
    let Nj := det2D (p - a) (c - a)
    let Nk := det2D (b - a) (p - a)
    change (1 - Nj / D - Nk / D) • a + (Nj / D) • b + (Nk / D) • c = p
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      calc (1 - Nj / D - Nk / D) * a.1 + Nj / D * b.1 + Nk / D * c.1
          = (D / D - Nj / D - Nk / D) * a.1 + Nj / D * b.1 + Nk / D * c.1 := by
            rw [div_self hne]
        _ = ((D - Nj - Nk) * a.1 + Nj * b.1 + Nk * c.1) / D := by ring
        _ = p.1 := (div_eq_iff hne).mpr (by
            dsimp only [D, Nj, Nk, triD, det2D, a, b, c]
            simp only [Prod.fst_sub, Prod.snd_sub]
            ring)
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      calc (1 - Nj / D - Nk / D) * a.2 + Nj / D * b.2 + Nk / D * c.2
          = (D / D - Nj / D - Nk / D) * a.2 + Nj / D * b.2 + Nk / D * c.2 := by
            rw [div_self hne]
        _ = ((D - Nj - Nk) * a.2 + Nj * b.2 + Nk * c.2) / D := by ring
        _ = p.2 := (div_eq_iff hne).mpr (by
            dsimp only [D, Nj, Nk, triD, det2D, a, b, c]
            simp only [Prod.fst_sub, Prod.snd_sub]
            ring)

  have hBaryUniq : ∀ e ∈ idxTris, ∀ (w_i w_j w_k : ℝ) (p : ℝ × ℝ),
      w_i + w_j + w_k = 1 →
      p = w_i • V_src.getD e.1 (0, 0) +
          w_j • V_src.getD e.2.1 (0, 0) +
          w_k • V_src.getD e.2.2.1 (0, 0) →
      baryI e p = w_i ∧ baryJ e p = w_j ∧ baryK e p = w_k := by
    intro e he w_i w_j w_k p hw hp
    have hne := hDe_ne e he
    have hwi : w_i = 1 - w_j - w_k := by linarith
    have hj : baryJ e p = w_j := by
      dsimp only [baryJ]
      refine (div_eq_iff hne).mpr ?_
      dsimp only [triD, det2D]
      rw [hp, hwi]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hk : baryK e p = w_k := by
      dsimp only [baryK]
      refine (div_eq_iff hne).mpr ?_
      dsimp only [triD, det2D]
      rw [hp, hwi]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    exact ⟨by dsimp only [baryI]; linarith, hj, hk⟩

  have hBaryAff : ∀ e ∈ idxTris, ∀ (s t : ℝ) (p q : ℝ × ℝ), s + t = 1 →
      baryI e (s • p + t • q) = s * baryI e p + t * baryI e q ∧
      baryJ e (s • p + t • q) = s * baryJ e p + t * baryJ e q ∧
      baryK e (s • p + t • q) = s * baryK e p + t * baryK e q := by
    intro e he s t p q hst
    apply hBaryUniq e he
    · calc (s * baryI e p + t * baryI e q) + (s * baryJ e p + t * baryJ e q) +
            (s * baryK e p + t * baryK e q)
          = s * (baryI e p + baryJ e p + baryK e p) +
            t * (baryI e q + baryJ e q + baryK e q) := by ring
        _ = s * 1 + t * 1 := by rw [hBarySum, hBarySum]
        _ = 1 := by linarith
    · have hp := hBaryRecon e he p
      have hq := hBaryRecon e he q
      calc s • p + t • q
          = s • (baryI e p • V_src.getD e.1 (0, 0) + baryJ e p • V_src.getD e.2.1 (0, 0) +
                 baryK e p • V_src.getD e.2.2.1 (0, 0)) +
            t • (baryI e q • V_src.getD e.1 (0, 0) + baryJ e q • V_src.getD e.2.1 (0, 0) +
                 baryK e q • V_src.getD e.2.2.1 (0, 0)) := by rw [hp, hq]
        _ = (s * baryI e p + t * baryI e q) • V_src.getD e.1 (0, 0) +
            (s * baryJ e p + t * baryJ e q) • V_src.getD e.2.1 (0, 0) +
            (s * baryK e p + t * baryK e q) • V_src.getD e.2.2.1 (0, 0) := by
            ext <;> simp <;> ring

  have hBaryNonneg : ∀ e ∈ idxTris, ∀ p ∈ triHull2D (idxTri2D V_src e),
      0 ≤ baryI e p ∧ 0 ≤ baryJ e p ∧ 0 ≤ baryK e p := by
    intro e he p hp
    rw [hTriHullEq V_src e (hTri_src e he).2.2.2.1] at hp
    rcases hp with ⟨β₀, β₁, β₂, h0, h1, h2, hsum, hpeq⟩
    obtain ⟨hi, hj, hk⟩ := hBaryUniq e he β₀ β₁ β₂ p hsum hpeq
    exact ⟨hi ▸ h0, hj ▸ h1, hk ▸ h2⟩

  let N : ℕ := V_src.length
  let gamma : (ℕ × ℕ × ℕ × ℤ) → ℝ × ℝ → ℕ → ℝ := fun e q m =>
    (if m = e.1 then baryI e q else 0) +
    (if m = e.2.1 then baryJ e q else 0) +
    (if m = e.2.2.1 then baryK e q else 0)
  let F_univ : ℝ → (ℕ → ℝ) → ℝ × ℝ := fun lam γ =>
    ∑ m ∈ Finset.range N,
      (min lam (∑ r ∈ (Finset.range N).filter (fun r => m ≤ r), γ r) -
       min lam (∑ r ∈ (Finset.range N).filter (fun r => m < r), γ r)) •
        (V_dst.getD m (0, 0) - V_src.getD m (0, 0))
  let dispTri : (ℕ × ℕ × ℕ × ℤ) → ℝ → ℝ × ℝ → ℝ × ℝ := fun e lam q =>
    freudenthalTriDisp2D V_src V_dst e.1 e.2.1 e.2.2.1 lam (baryI e q) (baryJ e q) (baryK e q)

  have hSumGamma : ∀ (e : ℕ × ℕ × ℕ × ℤ) (q : ℝ × ℝ) (S : Finset ℕ),
      ∑ r ∈ S, gamma e q r =
        (if e.1 ∈ S then baryI e q else 0) +
        (if e.2.1 ∈ S then baryJ e q else 0) +
        (if e.2.2.1 ∈ S then baryK e q else 0) := by
    intro e q S
    dsimp only [gamma]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' S e.1 (fun _ => baryI e q),
        Finset.sum_ite_eq' S e.2.1 (fun _ => baryJ e q),
        Finset.sum_ite_eq' S e.2.2.1 (fun _ => baryK e q)]

  have hUnivEq : ∀ e ∈ idxTris, ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ q : ℝ × ℝ,
      dispTri e lam q = F_univ lam (gamma e q) := by
    intro e he lam hlam q
    obtain ⟨hij, hjk, hkN_raw, _, _⟩ := hTri_src e he
    have hkN : e.2.2.1 < N := hkN_raw
    have hiN : e.1 < N := Nat.lt_trans hij (Nat.lt_trans hjk hkN)
    have hjN : e.2.1 < N := Nat.lt_trans hjk hkN
    let term : ℕ → ℝ × ℝ := fun m =>
      (min lam (∑ r ∈ (Finset.range N).filter (fun r => m ≤ r), gamma e q r) -
       min lam (∑ r ∈ (Finset.range N).filter (fun r => m < r), gamma e q r)) •
        (V_dst.getD m (0, 0) - V_src.getD m (0, 0))
    have hSub : ({e.1, e.2.1, e.2.2.1} : Finset ℕ) ⊆ Finset.range N := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      rcases hx with rfl | rfl | rfl <;> assumption
    have hZeroOut : ∀ m ∈ Finset.range N, m ∉ ({e.1, e.2.1, e.2.2.1} : Finset ℕ) →
        term m = 0 := by
      intro m _ hm_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
      rcases hm_not with ⟨hmi, hmj, hmk⟩
      have hEqSum :
          (∑ r ∈ (Finset.range N).filter (fun r => m ≤ r), gamma e q r) =
          (∑ r ∈ (Finset.range N).filter (fun r => m < r), gamma e q r) := by
        rw [hSumGamma, hSumGamma]
        simp only [Finset.mem_filter, Finset.mem_range,
          show (e.1 < N ∧ m ≤ e.1) ↔ (e.1 < N ∧ m < e.1) by omega,
          show (e.2.1 < N ∧ m ≤ e.2.1) ↔ (e.2.1 < N ∧ m < e.2.1) by omega,
          show (e.2.2.1 < N ∧ m ≤ e.2.2.1) ↔ (e.2.2.1 < N ∧ m < e.2.2.1) by omega]
      dsimp only [term]
      rw [hEqSum, sub_self, zero_smul]
    have hCollapse : F_univ lam (gamma e q) = term e.1 + term e.2.1 + term e.2.2.1 := by
      change ∑ m ∈ Finset.range N, term m = _
      rw [← Finset.sum_subset hSub hZeroOut]
      have hi_not : e.1 ∉ ({e.2.1, e.2.2.1} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hj_not : e.2.1 ∉ ({e.2.2.1} : Finset ℕ) := by
        simp only [Finset.mem_singleton]; omega
      rw [Finset.sum_insert hi_not, Finset.sum_insert hj_not, Finset.sum_singleton, add_assoc]
    have hTi : term e.1 =
        (lam - min lam (baryJ e q + baryK e q)) •
          (V_dst.getD e.1 (0, 0) - V_src.getD e.1 (0, 0)) := by
      dsimp only [term]
      rw [hSumGamma, hSumGamma]
      simp only [Finset.mem_filter, Finset.mem_range, hiN, hjN, hkN, true_and,
        le_rfl, Nat.le_of_lt hij, Nat.le_of_lt (Nat.lt_trans hij hjk), ↓reduceIte,
        lt_irrefl, hij, Nat.lt_trans hij hjk, zero_add]
      rw [hBarySum e q, min_eq_left hlam.2]
    have hTj : term e.2.1 =
        (min lam (baryJ e q + baryK e q) - min lam (baryK e q)) •
          (V_dst.getD e.2.1 (0, 0) - V_src.getD e.2.1 (0, 0)) := by
      dsimp only [term]
      rw [hSumGamma, hSumGamma]
      simp only [Finset.mem_filter, Finset.mem_range, hiN, hjN, hkN, true_and,
        show ¬ e.2.1 ≤ e.1 by omega, le_rfl, Nat.le_of_lt hjk, ↓reduceIte,
        show ¬ e.2.1 < e.1 by omega, lt_irrefl, hjk, zero_add]
    have hTk : term e.2.2.1 =
        (min lam (baryK e q)) •
          (V_dst.getD e.2.2.1 (0, 0) - V_src.getD e.2.2.1 (0, 0)) := by
      dsimp only [term]
      rw [hSumGamma, hSumGamma]
      simp only [Finset.mem_filter, Finset.mem_range, hiN, hjN, hkN, true_and,
        show ¬ e.2.2.1 ≤ e.1 by omega, show ¬ e.2.2.1 ≤ e.2.1 by omega, le_rfl, ↓reduceIte,
        show ¬ e.2.2.1 < e.1 by omega, show ¬ e.2.2.1 < e.2.1 by omega, lt_irrefl,
        zero_add, min_eq_right hlam.1, sub_zero]
    rw [hCollapse, hTi, hTj, hTk]
    rfl

  have hGammaVert : ∀ e ∈ idxTris, ∀ r : ℕ,
      r ∈ ({e.1, e.2.1, e.2.2.1} : Set ℕ) →
      ∀ m : ℕ, gamma e (V_src.getD r (0, 0)) m = if m = r then 1 else 0 := by
    intro e he r hr m
    obtain ⟨hij, hjk, _, _, _⟩ := hTri_src e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · obtain ⟨hI, hJ, hK⟩ := hBaryUniq e he 1 0 0 (V_src.getD e.1 (0, 0)) (by ring) (by simp)
      dsimp only [gamma]
      rw [hI, hJ, hK]
      simp only [ite_self, add_zero]
    · obtain ⟨hI, hJ, hK⟩ := hBaryUniq e he 0 1 0 (V_src.getD e.2.1 (0, 0)) (by ring) (by simp)
      dsimp only [gamma]
      rw [hI, hJ, hK]
      simp only [ite_self, zero_add, add_zero]
    · obtain ⟨hI, hJ, hK⟩ := hBaryUniq e he 0 0 1 (V_src.getD e.2.2.1 (0, 0)) (by ring) (by simp)
      dsimp only [gamma]
      rw [hI, hJ, hK]
      simp only [ite_self, zero_add]

  have hOverlap : ∀ e₁ ∈ idxTris, ∀ e₂ ∈ idxTris, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∀ p : ℝ × ℝ, p ∈ triHull2D (idxTri2D V_src e₁) → p ∈ triHull2D (idxTri2D V_src e₂) →
      dispTri e₁ lam p = dispTri e₂ lam p := by
    intro e₁ he₁ e₂ he₂ lam hlam p hp₁ hp₂
    rw [hUnivEq e₁ he₁ lam hlam p, hUnivEq e₂ he₂ lam hlam p]
    suffices hEq : gamma e₁ p = gamma e₂ p by rw [hEq]
    funext m
    let E_m : Set (ℝ × ℝ) := {q : ℝ × ℝ | gamma e₁ q m = gamma e₂ q m}
    have hConvE : Convex ℝ E_m := by
      intro q₁ hq₁ q₂ hq₂ s t _ _ hst
      change gamma e₁ (s • q₁ + t • q₂) m = gamma e₂ (s • q₁ + t • q₂) m
      have hAffG : ∀ e ∈ idxTris,
          gamma e (s • q₁ + t • q₂) m = s * gamma e q₁ m + t * gamma e q₂ m := by
        intro e he
        obtain ⟨haI, haJ, haK⟩ := hBaryAff e he s t q₁ q₂ hst
        dsimp only [gamma]
        rw [haI, haJ, haK]
        split_ifs <;> ring
      rw [hAffG e₁ he₁, hAffG e₂ he₂]
      change gamma e₁ q₁ m = gamma e₂ q₁ m at hq₁
      change gamma e₁ q₂ m = gamma e₂ q₂ m at hq₂
      rw [hq₁, hq₂]
    have hpInter : p ∈ triHull2D (idxTri2D V_src e₁) ∩ triHull2D (idxTri2D V_src e₂) := ⟨hp₁, hp₂⟩
    rw [hInter_src e₁ he₁ e₂ he₂] at hpInter
    refine convexHull_min ?_ hConvE hpInter
    rintro v ⟨hv₁, hv₂⟩
    obtain ⟨hij₁, hjk₁, hkN₁_raw, _, _⟩ := hTri_src e₁ he₁
    obtain ⟨hij₂, hjk₂, hkN₂_raw, _, _⟩ := hTri_src e₂ he₂
    have hkN₁ : e₁.2.2.1 < V_src.length := hkN₁_raw
    have hkN₂ : e₂.2.2.1 < V_src.length := hkN₂_raw
    have hIdx₁ : ∃ r₁ ∈ ({e₁.1, e₁.2.1, e₁.2.2.1} : Set ℕ),
        r₁ < V_src.length ∧ v = V_src.getD r₁ (0, 0) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv₁
      rcases hv₁ with rfl | rfl | rfl
      · exact ⟨e₁.1, by simp, by omega, rfl⟩
      · exact ⟨e₁.2.1, by simp, by omega, rfl⟩
      · exact ⟨e₁.2.2.1, by simp, hkN₁, rfl⟩
    have hIdx₂ : ∃ r₂ ∈ ({e₂.1, e₂.2.1, e₂.2.2.1} : Set ℕ),
        r₂ < V_src.length ∧ v = V_src.getD r₂ (0, 0) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv₂
      rcases hv₂ with rfl | rfl | rfl
      · exact ⟨e₂.1, by simp, by omega, rfl⟩
      · exact ⟨e₂.2.1, by simp, by omega, rfl⟩
      · exact ⟨e₂.2.2.1, by simp, hkN₂, rfl⟩
    rcases hIdx₁ with ⟨r₁, hr₁, hr₁_lt, hv_eq₁⟩
    rcases hIdx₂ with ⟨r₂, hr₂, hr₂_lt, hv_eq₂⟩
    have hr_eq : r₁ = r₂ := by
      have hElemEq : V_src[r₁]'hr₁_lt = V_src[r₂]'hr₂_lt := by
        rw [← List.getD_eq_getElem V_src (0, 0) hr₁_lt,
            ← List.getD_eq_getElem V_src (0, 0) hr₂_lt, ← hv_eq₁, ← hv_eq₂]
      exact (hNodup_src.getElem_inj_iff).mp hElemEq
    change gamma e₁ v m = gamma e₂ v m
    rw [hv_eq₁, hGammaVert e₁ he₁ r₁ hr₁ m, ← hv_eq₁, hv_eq₂, hGammaVert e₂ he₂ r₂ hr₂ m, hr_eq]

  let clamp1D : ℝ → ℝ := fun x => max (-R₀) (min R₀ x)
  let clampSq : ℝ × ℝ → ℝ × ℝ := fun p => (clamp1D p.1, clamp1D p.2)

  have hClamp1DBound : ∀ x : ℝ, |clamp1D x| ≤ R₀ := by
    intro x
    dsimp only [clamp1D]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

  have hClampMem : ∀ p : ℝ × ℝ, clampSq p ∈ closedSquare2 R₀ :=
    fun p => ⟨hClamp1DBound p.1, hClamp1DBound p.2⟩

  have hClampId : ∀ p ∈ closedSquare2 R₀, clampSq p = p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases abs_le.mp hx with ⟨hx1, hx2⟩
    rcases abs_le.mp hy with ⟨hy1, hy2⟩
    dsimp only [clampSq, clamp1D]
    rw [min_eq_right hx2, max_eq_right hx1, min_eq_right hy2, max_eq_right hy1]

  have hClampIdem : ∀ p : ℝ × ℝ, clampSq (clampSq p) = clampSq p :=
    fun p => hClampId (clampSq p) (hClampMem p)

  have hMinLip : ∀ (c x y : ℝ), |min c x - min c y| ≤ |x - y| := by
    intro c x y
    rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
    · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hx, min_eq_right hy, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [min_eq_right hx, min_eq_left hy, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [min_eq_right hx, min_eq_right hy]

  have hMaxLip : ∀ (c x y : ℝ), |max c x - max c y| ≤ |x - y| := by
    intro c x y
    rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [max_eq_left hx, max_eq_right hy, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _

  have hClampLip : ∀ p q : ℝ × ℝ, dist (clampSq p) (clampSq q) ≤ dist p q := by
    intro p q
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only [clampSq, clamp1D]
    exact max_le
      (le_trans (hMaxLip (-R₀) (min R₀ p.1) (min R₀ q.1))
        (le_trans (hMinLip R₀ p.1 q.1) (le_max_left _ _)))
      (le_trans (hMaxLip (-R₀) (min R₀ p.2) (min R₀ q.2))
        (le_trans (hMinLip R₀ p.2 q.2) (le_max_right _ _)))

  let G : ℝ → ℝ × ℝ → ℝ × ℝ := fun lam p =>
    match idxTris.find? (fun e =>
      @decide (clampSq p ∈ triHull2D (idxTri2D V_src e)) (Classical.propDecidable _)) with
    | some e => dispTri e lam (clampSq p)
    | none => (0, 0)

  have hG_clamp : ∀ (lam : ℝ) (p : ℝ × ℝ), G lam (clampSq p) = G lam p := by
    intro lam p
    dsimp only [G]
    rw [hClampIdem p]

  have hG_eval : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ (p : ℝ × ℝ), ∀ e ∈ idxTris,
      clampSq p ∈ triHull2D (idxTri2D V_src e) →
      G lam p = dispTri e lam (clampSq p) := by
    intro lam hlam p e he hp_mem
    dsimp only [G]
    cases hFind : idxTris.find? (fun e' =>
        @decide (clampSq p ∈ triHull2D (idxTri2D V_src e')) (Classical.propDecidable _)) with
    | none =>
      exfalso
      have hNone := (List.find?_eq_none.mp hFind) e he
      exact hNone (@decide_eq_true _ (Classical.propDecidable _) hp_mem)
    | some e_star =>
      have he_star : e_star ∈ idxTris := List.mem_of_find?_eq_some hFind
      have hSome := List.find?_some hFind
      have hp_star : clampSq p ∈ triHull2D (idxTri2D V_src e_star) := by
        simpa using hSome
      exact hOverlap e_star he_star e he lam hlam (clampSq p) hp_star hp_mem

  have hG_out : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
      ¬ (|p.1| < R₀ ∧ |p.2| < R₀) → G lam p = (0, 0) := by
    intro lam hlam p hp_out
    have hClampBdry : ∀ x : ℝ, ¬ (|x| < R₀) → |clamp1D x| = R₀ := by
      intro x hx
      have hge : R₀ ≤ |x| := le_of_not_gt hx
      dsimp only [clamp1D]
      rcases le_abs.mp hge with hx_pos | hx_neg
      · rw [min_eq_left hx_pos, max_eq_right (by linarith), abs_of_pos hR₀_pos]
      · have hx_le : x ≤ -R₀ := by linarith
        rw [min_eq_right (by linarith), max_eq_left hx_le, abs_neg, abs_of_pos hR₀_pos]
    have hq_bdry : |(clampSq p).1| = R₀ ∨ |(clampSq p).2| = R₀ := by
      by_cases h1 : |p.1| < R₀
      · right; exact hClampBdry p.2 (fun h2 => hp_out ⟨h1, h2⟩)
      · left; exact hClampBdry p.1 h1
    let q := clampSq p
    have hq_mem : q ∈ ⋃ e ∈ idxTris, triHull2D (idxTri2D V_src e) := by
      rw [hCov_src]; exact hClampMem p
    simp only [Set.mem_iUnion] at hq_mem
    rcases hq_mem with ⟨e, he, hq_tri⟩
    rw [hG_eval lam hlam p e he hq_tri]
    obtain ⟨hβI_nn, hβJ_nn, hβK_nn⟩ := hBaryNonneg e he q hq_tri
    have hq_recon := hBaryRecon e he q
    have hVertInPoly : ∀ r : ℕ, r < Q_src.length →
        |(V_src.getD r (0, 0)).1| < R₀ ∧ |(V_src.getD r (0, 0)).2| < R₀ := by
      intro r hr
      have hrV : r < V_src.length := by
        dsimp only [V_src, slabMeshVerts2D]; rw [List.length_append]; omega
      have hmem : V_src.getD r (0, 0) ∈ Q_src := by
        dsimp only [V_src, slabMeshVerts2D]
        rw [List.getD_append _ _ _ _ hr, List.getD_eq_getElem Q_src (0, 0) hr]
        exact List.getElem_mem hr
      obtain ⟨h1, h2⟩ := hBound_src _ hmem
      exact ⟨by linarith, by linarith⟩
    have hStrictHull : ∀ {α₀ α₁ α₂ : ℝ} {v₀ v₁ v₂ : ℝ × ℝ},
        0 < α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        (|v₀.1| < R₀ ∧ |v₀.2| < R₀) →
        v₁ ∈ closedSquare2 R₀ → v₂ ∈ closedSquare2 R₀ →
        |(α₀ • v₀ + α₁ • v₁ + α₂ • v₂).1| < R₀ ∧ |(α₀ • v₀ + α₁ • v₁ + α₂ • v₂).2| < R₀ := by
      rintro α₀ α₁ α₂ v₀ v₁ v₂ hα₀ hα₁ hα₂ hsum ⟨hv01, hv02⟩ ⟨hv11, hv12⟩ ⟨hv21, hv22⟩
      have hCoord : ∀ {x₀ x₁ x₂ : ℝ}, |x₀| < R₀ → |x₁| ≤ R₀ → |x₂| ≤ R₀ →
          |α₀ * x₀ + α₁ * x₁ + α₂ * x₂| < R₀ := by
        intro x₀ x₁ x₂ hx₀ hx₁ hx₂
        calc |α₀ * x₀ + α₁ * x₁ + α₂ * x₂|
            ≤ |α₀ * x₀ + α₁ * x₁| + |α₂ * x₂| := abs_add_le _ _
          _ ≤ (|α₀ * x₀| + |α₁ * x₁|) + |α₂ * x₂| := add_le_add (abs_add_le _ _) le_rfl
          _ = α₀ * |x₀| + α₁ * |x₁| + α₂ * |x₂| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα₀, abs_of_nonneg hα₁, abs_of_nonneg hα₂]
          _ < α₀ * R₀ + α₁ * R₀ + α₂ * R₀ := by
              have h0 : α₀ * |x₀| < α₀ * R₀ := mul_lt_mul_of_pos_left hx₀ hα₀
              have h1 : α₁ * |x₁| ≤ α₁ * R₀ := mul_le_mul_of_nonneg_left hx₁ hα₁
              have h2 : α₂ * |x₂| ≤ α₂ * R₀ := mul_le_mul_of_nonneg_left hx₂ hα₂
              linarith
          _ = (α₀ + α₁ + α₂) * R₀ := by ring
          _ = R₀ := by rw [hsum, one_mul]
      exact ⟨hCoord hv01 hv11 hv21, hCoord hv02 hv12 hv22⟩
    have hTermI : (lam - min lam (baryJ e q + baryK e q)) •
        (V_dst.getD e.1 (0, 0) - V_src.getD e.1 (0, 0)) = (0, 0) := by
      by_cases hi : e.1 < Q_src.length
      · rcases eq_or_lt_of_le hβI_nn with hI0 | hI_pos
        · have hJK1 : baryJ e q + baryK e q = 1 := by linarith [hBarySum e q]
          rw [hJK1, min_eq_left hlam.2, sub_self, zero_smul]; rfl
        · exfalso
          have hlt := hStrictHull hI_pos hβJ_nn hβK_nn (hBarySum e q) (hVertInPoly e.1 hi)
            (hVBound_src e.2.1) (hVBound_src e.2.2.1)
          rw [hq_recon] at hlt
          rcases hq_bdry with hq1 | hq2 <;> linarith [hlt.1, hlt.2]
      · rw [hVFixed e.1 (by omega), sub_self, smul_zero]; rfl
    have hTermJ : (min lam (baryJ e q + baryK e q) - min lam (baryK e q)) •
        (V_dst.getD e.2.1 (0, 0) - V_src.getD e.2.1 (0, 0)) = (0, 0) := by
      by_cases hj : e.2.1 < Q_src.length
      · rcases eq_or_lt_of_le hβJ_nn with hJ0 | hJ_pos
        · rw [← hJ0, zero_add, sub_self, zero_smul]; rfl
        · exfalso
          have hlt := hStrictHull hJ_pos hβI_nn hβK_nn
            (by linarith [hBarySum e q]) (hVertInPoly e.2.1 hj)
            (hVBound_src e.1) (hVBound_src e.2.2.1)
          have hq_perm : baryJ e q • V_src.getD e.2.1 (0, 0) +
              baryI e q • V_src.getD e.1 (0, 0) + baryK e q • V_src.getD e.2.2.1 (0, 0) = q := by
            calc baryJ e q • V_src.getD e.2.1 (0, 0) +
                  baryI e q • V_src.getD e.1 (0, 0) + baryK e q • V_src.getD e.2.2.1 (0, 0)
                = baryI e q • V_src.getD e.1 (0, 0) +
                  baryJ e q • V_src.getD e.2.1 (0, 0) + baryK e q • V_src.getD e.2.2.1 (0, 0) := by
                  abel
              _ = q := hq_recon
          rw [hq_perm] at hlt
          rcases hq_bdry with hq1 | hq2 <;> linarith [hlt.1, hlt.2]
      · rw [hVFixed e.2.1 (by omega), sub_self, smul_zero]; rfl
    have hTermK : (min lam (baryK e q)) •
        (V_dst.getD e.2.2.1 (0, 0) - V_src.getD e.2.2.1 (0, 0)) = (0, 0) := by
      by_cases hk : e.2.2.1 < Q_src.length
      · rcases eq_or_lt_of_le hβK_nn with hK0 | hK_pos
        · rw [← hK0, min_eq_right hlam.1, zero_smul]; rfl
        · exfalso
          have hlt := hStrictHull hK_pos hβI_nn hβJ_nn
            (by linarith [hBarySum e q]) (hVertInPoly e.2.2.1 hk)
            (hVBound_src e.1) (hVBound_src e.2.1)
          have hq_perm : baryK e q • V_src.getD e.2.2.1 (0, 0) +
              baryI e q • V_src.getD e.1 (0, 0) + baryJ e q • V_src.getD e.2.1 (0, 0) = q := by
            calc baryK e q • V_src.getD e.2.2.1 (0, 0) +
                  baryI e q • V_src.getD e.1 (0, 0) + baryJ e q • V_src.getD e.2.1 (0, 0)
                = baryI e q • V_src.getD e.1 (0, 0) +
                  baryJ e q • V_src.getD e.2.1 (0, 0) + baryK e q • V_src.getD e.2.2.1 (0, 0) := by
                  abel
              _ = q := hq_recon
          rw [hq_perm] at hlt
          rcases hq_bdry with hq1 | hq2 <;> linarith [hlt.1, hlt.2]
      · rw [hVFixed e.2.2.1 (by omega), sub_self, smul_zero]; rfl
    dsimp only [dispTri, freudenthalTriDisp2D]
    change (lam - min lam (baryJ e q + baryK e q)) •
        (V_dst.getD e.1 (0, 0) - V_src.getD e.1 (0, 0)) +
      (min lam (baryJ e q + baryK e q) - min lam (baryK e q)) •
        (V_dst.getD e.2.1 (0, 0) - V_src.getD e.2.1 (0, 0)) +
      (min lam (baryK e q)) •
        (V_dst.getD e.2.2.1 (0, 0) - V_src.getD e.2.2.1 (0, 0)) = (0, 0)
    rw [hTermI, hTermJ, hTermK]
    simp

  have hG_tri : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ idxTris, ∀ β_i β_j β_k : ℝ,
      0 ≤ β_i → 0 ≤ β_j → 0 ≤ β_k → β_i + β_j + β_k = 1 →
      G lam (β_i • V_src.getD e.1 (0, 0) + β_j • V_src.getD e.2.1 (0, 0) +
             β_k • V_src.getD e.2.2.1 (0, 0)) =
        freudenthalTriDisp2D V_src V_dst e.1 e.2.1 e.2.2.1 lam β_i β_j β_k := by
    intro lam hlam e he β_i β_j β_k hβi hβj hβk hsum
    let p := β_i • V_src.getD e.1 (0, 0) + β_j • V_src.getD e.2.1 (0, 0) +
             β_k • V_src.getD e.2.2.1 (0, 0)
    have hp_tri : p ∈ triHull2D (idxTri2D V_src e) := by
      rw [hTriHullEq V_src e (hTri_src e he).2.2.2.1]
      exact ⟨β_i, β_j, β_k, hβi, hβj, hβk, hsum, rfl⟩
    have hp_clamp : clampSq p = p := hClampId p (hTriSubSq_src e he hp_tri)
    rw [hG_eval lam hlam p e he (hp_clamp.symm ▸ hp_tri), hp_clamp]
    obtain ⟨hI, hJ, hK⟩ := hBaryUniq e he β_i β_j β_k p hsum rfl
    dsimp only [dispTri]
    rw [hI, hJ, hK]

  have hG_locLip : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ idxTris,
      ∀ p ∈ triHull2D (idxTri2D V_src e), ∀ q ∈ triHull2D (idxTri2D V_src e),
      dist (G lam p) (G lam q) ≤ (1 / 4 : ℝ) * dist p q := by
    intro lam hlam e he p hp q hq
    have hp_c : clampSq p = p := hClampId p (hTriSubSq_src e he hp)
    have hq_c : clampSq q = q := hClampId q (hTriSubSq_src e he hq)
    rw [hG_eval lam hlam p e he (hp_c.symm ▸ hp), hp_c,
        hG_eval lam hlam q e he (hq_c.symm ▸ hq), hq_c]
    have hDe_ge := hDe_abs e he
    have hne := hDe_ne e he
    let a := V_src.getD e.1 (0, 0)
    let b := V_src.getD e.2.1 (0, 0)
    let c := V_src.getD e.2.2.1 (0, 0)
    have hDetLipBound : ∀ u : ℝ × ℝ, |u.1| ≤ 2 * R₀ → |u.2| ≤ 2 * R₀ →
        |det2D u (p - q)| ≤ 4 * R₀ * dist p q ∧ |det2D (p - q) u| ≤ 4 * R₀ * dist p q := by
      intro u hu1 hu2
      have hd1 : |(p - q).1| ≤ dist p q := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hd2 : |(p - q).2| ≤ dist p q := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
      have h1 : |det2D u (p - q)| ≤ 4 * R₀ * dist p q := by
        unfold det2D
        have hp1 : |u.1 * (p - q).2| ≤ (2 * R₀) * dist p q := by
          rw [abs_mul]; exact mul_le_mul hu1 hd2 (abs_nonneg _) (by positivity)
        have hp2 : |u.2 * (p - q).1| ≤ (2 * R₀) * dist p q := by
          rw [abs_mul]; exact mul_le_mul hu2 hd1 (abs_nonneg _) (by positivity)
        linarith [abs_sub (u.1 * (p - q).2) (u.2 * (p - q).1)]
      have h2 : |det2D (p - q) u| = |det2D u (p - q)| := by
        have hneg : det2D (p - q) u = -det2D u (p - q) := by unfold det2D; ring
        rw [hneg, abs_neg]
      exact ⟨h1, h2 ▸ h1⟩
    obtain ⟨hba1, hba2⟩ := hDiffBound (hVBound_src e.2.1) (hVBound_src e.1)
    obtain ⟨hcb1, hcb2⟩ := hDiffBound (hVBound_src e.2.2.1) (hVBound_src e.2.1)
    let L_w : ℝ := 4 * R₀ * dist p q / μ₀
    have hK_diff : |baryK e p - baryK e q| ≤ L_w := by
      have hEq : baryK e p - baryK e q = det2D (b - a) (p - q) / triD e := by
        dsimp only [baryK]
        rw [← sub_div]
        congr 1
        simp only [det2D, a, b, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [hEq, abs_div]
      calc |det2D (b - a) (p - q)| / |triD e|
          ≤ (4 * R₀ * dist p q) / |triD e| :=
            div_le_div_of_nonneg_right (hDetLipBound (b - a) hba1 hba2).1 (abs_nonneg _)
        _ ≤ L_w := div_le_div_of_nonneg_left (by positivity) hμ₀ hDe_ge
    have hJK_diff : |(baryJ e p + baryK e p) - (baryJ e q + baryK e q)| ≤ L_w := by
      have hEq : (baryJ e p + baryK e p) - (baryJ e q + baryK e q) =
          det2D (p - q) (c - b) / triD e := by
        dsimp only [baryJ, baryK]
        rw [← add_div, ← add_div, ← sub_div]
        congr 1
        simp only [det2D, a, b, c, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [hEq, abs_div]
      calc |det2D (p - q) (c - b)| / |triD e|
          ≤ (4 * R₀ * dist p q) / |triD e| :=
            div_le_div_of_nonneg_right (hDetLipBound (c - b) hcb1 hcb2).2 (abs_nonneg _)
        _ ≤ L_w := div_le_div_of_nonneg_left (by positivity) hμ₀ hDe_ge
    let wk_p := min lam (baryK e p)
    let wk_q := min lam (baryK e q)
    let mjk_p := min lam (baryJ e p + baryK e p)
    let mjk_q := min lam (baryJ e q + baryK e q)
    have hwk : |wk_p - wk_q| ≤ L_w := le_trans (hMinLip lam _ _) hK_diff
    have hmjk : |mjk_p - mjk_q| ≤ L_w := le_trans (hMinLip lam _ _) hJK_diff
    have hwi : |(lam - mjk_p) - (lam - mjk_q)| ≤ L_w := by
      have hsub : (lam - mjk_p) - (lam - mjk_q) = -(mjk_p - mjk_q) := by ring
      rw [hsub, abs_neg]; exact hmjk
    have hwj : |(mjk_p - wk_p) - (mjk_q - wk_q)| ≤ 2 * L_w := by
      have hsub : (mjk_p - wk_p) - (mjk_q - wk_q) = (mjk_p - mjk_q) - (wk_p - wk_q) := by ring
      rw [hsub]; linarith [abs_sub (mjk_p - mjk_q) (wk_p - wk_q)]
    let di := V_dst.getD e.1 (0, 0) - V_src.getD e.1 (0, 0)
    let dj := V_dst.getD e.2.1 (0, 0) - V_src.getD e.2.1 (0, 0)
    let dk := V_dst.getD e.2.2.1 (0, 0) - V_src.getD e.2.2.1 (0, 0)
    have hdi : ‖di‖ ≤ η := by rw [← dist_eq_norm]; exact hVDist e.1
    have hdj : ‖dj‖ ≤ η := by rw [← dist_eq_norm]; exact hVDist e.2.1
    have hdk : ‖dk‖ ≤ η := by rw [← dist_eq_norm]; exact hVDist e.2.2.1
    have hLw_nn : 0 ≤ L_w := by dsimp only [L_w]; positivity
    have hDispSub : dispTri e lam p - dispTri e lam q =
        ((lam - mjk_p) - (lam - mjk_q)) • di +
        ((mjk_p - wk_p) - (mjk_q - wk_q)) • dj +
        (wk_p - wk_q) • dk := by
      dsimp only [dispTri, freudenthalTriDisp2D, wk_p, wk_q, mjk_p, mjk_q, di, dj, dk]
      ext <;> simp <;> ring
    rw [dist_eq_norm, hDispSub]
    have hNorm : ‖((lam - mjk_p) - (lam - mjk_q)) • di +
        ((mjk_p - wk_p) - (mjk_q - wk_q)) • dj + (wk_p - wk_q) • dk‖ ≤ 4 * L_w * η := by
      calc ‖((lam - mjk_p) - (lam - mjk_q)) • di +
            ((mjk_p - wk_p) - (mjk_q - wk_q)) • dj + (wk_p - wk_q) • dk‖
          ≤ ‖((lam - mjk_p) - (lam - mjk_q)) • di + ((mjk_p - wk_p) - (mjk_q - wk_q)) • dj‖ +
            ‖(wk_p - wk_q) • dk‖ := norm_add_le _ _
        _ ≤ (‖((lam - mjk_p) - (lam - mjk_q)) • di‖ +
            ‖((mjk_p - wk_p) - (mjk_q - wk_q)) • dj‖) +
            ‖(wk_p - wk_q) • dk‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = |(lam - mjk_p) - (lam - mjk_q)| * ‖di‖ +
            |(mjk_p - wk_p) - (mjk_q - wk_q)| * ‖dj‖ +
            |wk_p - wk_q| * ‖dk‖ := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ L_w * η + (2 * L_w) * η + L_w * η :=
            add_le_add
              (add_le_add (mul_le_mul hwi hdi (norm_nonneg _) hLw_nn)
                (mul_le_mul hwj hdj (norm_nonneg _) (by positivity)))
              (mul_le_mul hwk hdk (norm_nonneg _) hLw_nn)
        _ = 4 * L_w * η := by ring
    have hRatio : 16 * R₀ * η / μ₀ ≤ 1 / 4 := (div_le_iff₀ hμ₀).mpr (by linarith)
    calc ‖((lam - mjk_p) - (lam - mjk_q)) • di +
          ((mjk_p - wk_p) - (mjk_q - wk_q)) • dj + (wk_p - wk_q) • dk‖
        ≤ 4 * L_w * η := hNorm
      _ = (16 * R₀ * η / μ₀) * dist p q := by dsimp only [L_w]; ring
      _ ≤ (1 / 4 : ℝ) * dist p q := mul_le_mul_of_nonneg_right hRatio dist_nonneg

  have hClosedTri : ∀ t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D t) := by
    intro t
    exact Set.Finite.isClosed_convexHull ℝ (by simp)

  have hG_sqLip : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ closedSquare2 R₀, ∀ q ∈ closedSquare2 R₀,
      dist (G lam p) (G lam q) ≤ (1 / 4 : ℝ) * dist p q := by
    intro lam hlam p hp q hq
    let γ : ℝ → ℝ × ℝ := fun s => (1 - s) • p + s • q
    let K : ℝ := (1 / 4 : ℝ) * dist p q
    have hCont_γ : Continuous γ := by
      dsimp only [γ]
      exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hDist_γ : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t| * dist p q := by
      intro s t
      have hsub : γ s - γ t = (t - s) • (p - q) := by
        dsimp only [γ]; ext <;> simp <;> ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm, ← dist_eq_norm]
    let I : Fin idxTris.length → Set ℝ := fun idx =>
      {s : ℝ | γ s ∈ triHull2D (idxTri2D V_src (idxTris[idx.val]'idx.isLt))}
    have hClosed_I : ∀ idx : Fin idxTris.length, IsClosed (I idx) :=
      fun idx => (hClosedTri _).preimage hCont_γ
    have hLip_I : ∀ idx : Fin idxTris.length, ∀ s ∈ I idx, ∀ t ∈ I idx,
        dist (G lam (γ s)) (G lam (γ t)) ≤ K * |s - t| := by
      intro idx s hs t ht
      have hmem : idxTris[idx.val]'idx.isLt ∈ idxTris := List.getElem_mem idx.isLt
      calc dist (G lam (γ s)) (G lam (γ t))
          ≤ (1 / 4 : ℝ) * dist (γ s) (γ t) := hG_locLip lam hlam _ hmem (γ s) hs (γ t) ht
        _ = K * |s - t| := by rw [hDist_γ]; dsimp only [K]; ring
    have hSegInd : ∀ (n : ℕ) (S : Finset (Fin idxTris.length)), S.card = n →
        ∀ s₀ s₁ : ℝ, s₀ ≤ s₁ →
        (Set.Icc s₀ s₁ ⊆ ⋃ idx ∈ (S : Set (Fin idxTris.length)), I idx) →
        dist (G lam (γ s₀)) (G lam (γ s₁)) ≤ K * (s₁ - s₀) := by
      intro n
      induction n with
      | zero =>
        intro S hcard s₀ s₁ hs₀₁ hSub
        rw [Finset.card_eq_zero.mp hcard] at hSub
        have h0 := hSub ⟨le_rfl, hs₀₁⟩
        simp at h0
      | succ n ih =>
        intro S hcard s₀ s₁ hs₀₁ hSub
        rcases eq_or_lt_of_le hs₀₁ with rfl | hlt
        · simp
        · have hs₀_mem := hSub ⟨le_rfl, le_of_lt hlt⟩
          simp only [Set.mem_iUnion, Finset.mem_coe] at hs₀_mem
          rcases hs₀_mem with ⟨i₀, hi₀_S, hs₀_I⟩
          let A : Set ℝ := I i₀ ∩ Set.Icc s₀ s₁
          have hA_closed : IsClosed A := (hClosed_I i₀).inter isClosed_Icc
          have hA_ne : A.Nonempty := ⟨s₀, hs₀_I, le_rfl, le_of_lt hlt⟩
          have hA_bdd : BddAbove A := ⟨s₁, fun t ht => ht.2.2⟩
          let m : ℝ := sSup A
          obtain ⟨hm_I, hs₀_m, hm_s₁⟩ : m ∈ I i₀ ∧ s₀ ≤ m ∧ m ≤ s₁ := by
            obtain ⟨h1, h2, h3⟩ := hA_closed.csSup_mem hA_ne hA_bdd
            exact ⟨h1, h2, h3⟩
          have hDist₁ : dist (G lam (γ s₀)) (G lam (γ m)) ≤ K * (m - s₀) := by
            calc dist (G lam (γ s₀)) (G lam (γ m))
                ≤ K * |s₀ - m| := hLip_I i₀ s₀ hs₀_I m hm_I
              _ = K * (m - s₀) := by
                  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs₀_m)]
          rcases eq_or_lt_of_le hm_s₁ with hm_eq | hm_lt
          · rw [← hm_eq]; exact hDist₁
          · let S' := S.erase i₀
            have hS'_card : S'.card = n := by
              rw [Finset.card_erase_of_mem hi₀_S, hcard]; omega
            have hIoc_sub : Set.Ioc m s₁ ⊆ ⋃ j ∈ (S' : Set (Fin idxTris.length)), I j := by
              intro t ⟨hmt, hts₁⟩
              have ht_Icc : t ∈ Set.Icc s₀ s₁ := ⟨le_of_lt (lt_of_le_of_lt hs₀_m hmt), hts₁⟩
              have ht_cov := hSub ht_Icc
              simp only [Set.mem_iUnion, Finset.mem_coe] at ht_cov ⊢
              rcases ht_cov with ⟨j, hj_S, ht_I⟩
              have hj_ne : j ≠ i₀ := by
                intro hjeq
                rw [hjeq] at ht_I
                have hle : t ≤ m := le_csSup hA_bdd ⟨ht_I, ht_Icc⟩
                linarith
              exact ⟨j, Finset.mem_erase.mpr ⟨hj_ne, hj_S⟩, ht_I⟩
            have hClosed_U : IsClosed (⋃ j ∈ (S' : Set (Fin idxTris.length)), I j) :=
              (S'.finite_toSet).isClosed_biUnion (fun j _ => hClosed_I j)
            have hIcc_sub : Set.Icc m s₁ ⊆ ⋃ j ∈ (S' : Set (Fin idxTris.length)), I j := by
              rw [← closure_Ioc (ne_of_lt hm_lt)]
              exact closure_minimal hIoc_sub hClosed_U
            have hDist₂ : dist (G lam (γ m)) (G lam (γ s₁)) ≤ K * (s₁ - m) :=
              ih S' hS'_card m s₁ (le_of_lt hm_lt) hIcc_sub
            calc dist (G lam (γ s₀)) (G lam (γ s₁))
                ≤ dist (G lam (γ s₀)) (G lam (γ m)) + dist (G lam (γ m)) (G lam (γ s₁)) :=
                  dist_triangle _ _ _
              _ ≤ K * (m - s₀) + K * (s₁ - m) := add_le_add hDist₁ hDist₂
              _ = K * (s₁ - s₀) := by ring
    have hUnivCov : Set.Icc (0 : ℝ) 1 ⊆
        ⋃ idx ∈ ((Finset.univ : Finset (Fin idxTris.length)) : Set (Fin idxTris.length)), I idx := by
      intro s ⟨hs0, hs1⟩
      have hγ_sq : γ s ∈ closedSquare2 R₀ :=
        hConvSq hp hq (sub_nonneg.mpr hs1) hs0 (by ring)
      rw [← hCov_src] at hγ_sq
      simp only [Set.mem_iUnion] at hγ_sq ⊢
      rcases hγ_sq with ⟨e, he, hγ_e⟩
      rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, hidx⟩, Finset.mem_coe.mpr (Finset.mem_univ _), hγ_e⟩
    have hRes := hSegInd idxTris.length Finset.univ (by simp) 0 1 zero_le_one hUnivCov
    have hγ0 : γ 0 = p := by dsimp only [γ]; simp
    have hγ1 : γ 1 = q := by dsimp only [γ]; simp
    rw [hγ0, hγ1] at hRes
    dsimp only [K] at hRes
    linarith

  have hG_globLip : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ p q : ℝ × ℝ,
      dist (G lam p) (G lam q) ≤ (1 / 4 : ℝ) * dist p q := by
    intro lam hlam p q
    rw [← hG_clamp lam p, ← hG_clamp lam q]
    calc dist (G lam (clampSq p)) (G lam (clampSq q))
        ≤ (1 / 4 : ℝ) * dist (clampSq p) (clampSq q) :=
          hG_sqLip lam hlam (clampSq p) (hClampMem p) (clampSq q) (hClampMem q)
      _ ≤ (1 / 4 : ℝ) * dist p q :=
          mul_le_mul_of_nonneg_left (hClampLip p q) (by norm_num)

  have hG_bij : ∀ lam ∈ Set.Icc (0 : ℝ) 1, Function.Bijective (fun p => p + G lam p) := by
    intro lam hlam
    refine ⟨?_, ?_⟩
    · intro p q hEq
      dsimp only at hEq
      have hsub : p - q = G lam q - G lam p := by
        calc p - q = (p + G lam p) - (q + G lam q) + (G lam q - G lam p) := by abel
          _ = G lam q - G lam p := by rw [hEq, sub_self, zero_add]
      have hd : dist p q ≤ (1 / 4 : ℝ) * dist p q := by
        calc dist p q = ‖p - q‖ := dist_eq_norm p q
          _ = ‖G lam q - G lam p‖ := by rw [hsub]
          _ = dist (G lam q) (G lam p) := (dist_eq_norm _ _).symm
          _ = dist (G lam p) (G lam q) := dist_comm _ _
          _ ≤ (1 / 4 : ℝ) * dist p q := hG_globLip lam hlam p q
      exact dist_eq_zero.mp (by linarith [dist_nonneg (x := p) (y := q)])
    · intro w
      let Φ_w : ℝ × ℝ → ℝ × ℝ := fun u => w - G lam u
      have hLip_Φ : LipschitzWith (1 / 4 : NNReal) Φ_w := by
        apply LipschitzWith.of_dist_le_mul
        intro u v
        have hEq : dist (Φ_w u) (Φ_w v) = dist (G lam u) (G lam v) := by
          rw [dist_eq_norm, show Φ_w u - Φ_w v = G lam v - G lam u by dsimp [Φ_w]; abel,
              ← dist_eq_norm, dist_comm]
        rw [hEq]
        simpa using hG_globLip lam hlam u v
      have hContr : ContractingWith (1 / 4 : NNReal) Φ_w := ⟨by norm_num, hLip_Φ⟩
      let u_star := ContractingWith.fixedPoint Φ_w hContr
      have hFix : w - G lam u_star = u_star := hContr.fixedPoint_isFixedPt
      refine ⟨u_star, ?_⟩
      calc u_star + G lam u_star = (w - G lam u_star) + G lam u_star := by rw [hFix]
        _ = w := sub_add_cancel w (G lam u_star)

  
  have hOne_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let F₁ : ℝ × ℝ → ℝ × ℝ := fun p => p + G 1 p
  have hBij₁ : Function.Bijective F₁ := hG_bij 1 hOne_Icc

  have hOut₁ : ∀ p : ℝ × ℝ, p ∉ closedSquare2 R₀ → F₁ p = p := by
    intro p hp
    have hnot : ¬ (|p.1| < R₀ ∧ |p.2| < R₀) :=
      fun h => hp ⟨le_of_lt h.1, le_of_lt h.2⟩
    dsimp only [F₁]
    rw [hG_out 1 hOne_Icc p hnot]
    simp

  have hBary₁ : ∀ e ∈ idxTris, ∀ β_i β_j β_k : ℝ,
      0 ≤ β_i → 0 ≤ β_j → 0 ≤ β_k → β_i + β_j + β_k = 1 →
      F₁ (β_i • V_src.getD e.1 (0, 0) + β_j • V_src.getD e.2.1 (0, 0) +
          β_k • V_src.getD e.2.2.1 (0, 0)) =
        β_i • V_dst.getD e.1 (0, 0) + β_j • V_dst.getD e.2.1 (0, 0) +
          β_k • V_dst.getD e.2.2.1 (0, 0) := by
    intro e he β_i β_j β_k hβi hβj hβk hsum
    dsimp only [F₁]
    rw [hG_tri 1 hOne_Icc e he β_i β_j β_k hβi hβj hβk hsum]
    dsimp only [freudenthalTriDisp2D]
    rw [min_eq_right (show β_k ≤ 1 by linarith),
        min_eq_right (show β_j + β_k ≤ 1 by linarith)]
    have hwi : 1 - (β_j + β_k) = β_i := by linarith
    have hwj : β_j + β_k - β_k = β_j := by ring
    rw [hwi, hwj]
    ext <;> simp <;> ring

  have hNodup_dst : V_dst.Nodup := by
    have hNodup_Q : Q_dst.Nodup := by
      rcases hSimple_dst with ⟨_, hNeAdj, _, hDisjNonAdj⟩
      rw [List.nodup_iff_injective_getElem]
      intro i j hEq
      dsimp only at hEq
      by_contra h_ne
      have hval_ne : i.val ≠ j.val := Fin.val_ne_of_ne h_ne
      by_cases h1 : (i.val + 1) % Q_dst.length = j.val
      · apply hNeAdj i
        have hj_eq : Q_dst[(i.val + 1) % Q_dst.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            Q_dst[j.val]'j.isLt := by simp only [h1]
        rw [hj_eq, ← hEq]
      · by_cases h2 : (j.val + 1) % Q_dst.length = i.val
        · apply hNeAdj j
          have hi_eq : Q_dst[(j.val + 1) % Q_dst.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
              Q_dst[i.val]'i.isLt := by simp only [h2]
          rw [hi_eq, hEq]
        · have hDisj := hDisjNonAdj i j hval_ne h1 h2
          have hmem₁ : Q_dst[i.val]'i.isLt ∈
              segment ℝ (Q_dst[i.val]'i.isLt)
                (Q_dst[(i.val + 1) % Q_dst.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) :=
            left_mem_segment ℝ _ _
          have hmem₂ : Q_dst[i.val]'i.isLt ∈
              segment ℝ (Q_dst[j.val]'j.isLt)
                (Q_dst[(j.val + 1) % Q_dst.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
            rw [hEq]; exact left_mem_segment ℝ _ _
          exact Set.disjoint_left.mp hDisj hmem₁ hmem₂
    have hyL_lo : -R₀ < y_L := by linarith [(abs_lt.mp hy_L).1]
    have hyL_hi : y_L < R₀ := by linarith [(abs_lt.mp hy_L).2]
    have hyR_lo : -R₀ < y_R := by linarith [(abs_lt.mp hy_R).1]
    have hyR_hi : y_R < R₀ := by linarith [(abs_lt.mp hy_R).2]
    have hNodup_tail :
        [(-R₀, -R₀), (R₀, -R₀), (R₀, R₀), (-R₀, R₀), (-R₀, y_L), (R₀, y_R)].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, or_false, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        (intro h; have hc1 := congrArg Prod.fst h; have hc2 := congrArg Prod.snd h;
         dsimp only at hc1 hc2; linarith)
    dsimp only [V_dst, slabMeshVerts2D]
    rw [List.nodup_append]
    refine ⟨hNodup_Q, hNodup_tail, ?_⟩
    intro p hp q hq hpq
    obtain ⟨hp1, _⟩ := hBound_dst p hp
    rw [hpq] at hp1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [abs_neg, abs_of_pos hR₀_pos] at hp1 <;> linarith

  have hF₁_verts : ∀ e ∈ idxTris,
      F₁ (V_src.getD e.1 (0, 0)) = V_dst.getD e.1 (0, 0) ∧
      F₁ (V_src.getD e.2.1 (0, 0)) = V_dst.getD e.2.1 (0, 0) ∧
      F₁ (V_src.getD e.2.2.1 (0, 0)) = V_dst.getD e.2.2.1 (0, 0) := by
    intro e he
    refine ⟨?_, ?_, ?_⟩
    · simpa using hBary₁ e he 1 0 0 zero_le_one le_rfl le_rfl (by ring)
    · simpa using hBary₁ e he 0 1 0 le_rfl zero_le_one le_rfl (by ring)
    · simpa using hBary₁ e he 0 0 1 le_rfl le_rfl zero_le_one (by ring)

  have hF₁_idxTri : ∀ e ∈ idxTris,
      F₁ (idxTri2D V_src e).1 = (idxTri2D V_dst e).1 ∧
      F₁ (idxTri2D V_src e).2.1 = (idxTri2D V_dst e).2.1 ∧
      F₁ (idxTri2D V_src e).2.2 = (idxTri2D V_dst e).2.2 := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hF₁_verts e he
    rcases (hTri_src e he).2.2.2.1 with hσ1 | hσm1
    · simp only [idxTri2D, hσ1, show (0 : ℤ) < 1 by decide, ↓reduceIte]
      exact ⟨h1, h2, h3⟩
    · simp only [idxTri2D, hσm1, show ¬ (0 : ℤ) < -1 by decide, ↓reduceIte]
      exact ⟨h1, h3, h2⟩

  have hF₁_subHull : ∀ e ∈ idxTris, ∀ U : Set (ℝ × ℝ),
      U ⊆ ({V_src.getD e.1 (0, 0), V_src.getD e.2.1 (0, 0), V_src.getD e.2.2.1 (0, 0)} :
        Set (ℝ × ℝ)) →
      F₁ '' convexHull ℝ U = convexHull ℝ (F₁ '' U) := by
    intro e he U hU
    obtain ⟨hv1, hv2, hv3⟩ := hF₁_verts e he
    have hU' : F₁ '' U ⊆
        ({V_dst.getD e.1 (0, 0), V_dst.getD e.2.1 (0, 0), V_dst.getD e.2.2.1 (0, 0)} :
          Set (ℝ × ℝ)) := by
      rintro _ ⟨x, hx, rfl⟩
      have hx3 := hU hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx3 ⊢
      rcases hx3 with rfl | rfl | rfl
      · exact Or.inl hv1
      · exact Or.inr (Or.inl hv2)
      · exact Or.inr (Or.inr hv3)
    rw [hSubHull3 _ _ _ U hU, hSubHull3 _ _ _ (F₁ '' U) hU']
    ext q
    constructor
    · rintro ⟨p, ⟨β₀, β₁, β₂, h0, h1, h2, hsum, hu0, hu1, hu2, rfl⟩, rfl⟩
      refine ⟨β₀, β₁, β₂, h0, h1, h2, hsum, ?_, ?_, ?_,
        hBary₁ e he β₀ β₁ β₂ h0 h1 h2 hsum⟩
      · intro hnot; exact hu0 (fun hm => hnot (hv1 ▸ Set.mem_image_of_mem F₁ hm))
      · intro hnot; exact hu1 (fun hm => hnot (hv2 ▸ Set.mem_image_of_mem F₁ hm))
      · intro hnot; exact hu2 (fun hm => hnot (hv3 ▸ Set.mem_image_of_mem F₁ hm))
    · rintro ⟨β₀, β₁, β₂, h0, h1, h2, hsum, hu0', hu1', hu2', rfl⟩
      refine ⟨β₀ • V_src.getD e.1 (0, 0) + β₁ • V_src.getD e.2.1 (0, 0) +
        β₂ • V_src.getD e.2.2.1 (0, 0),
        ⟨β₀, β₁, β₂, h0, h1, h2, hsum, ?_, ?_, ?_, rfl⟩,
        hBary₁ e he β₀ β₁ β₂ h0 h1 h2 hsum⟩
      · intro hnot; exact hu0' (by rw [← hv1, hBij₁.1.mem_set_image]; exact hnot)
      · intro hnot; exact hu1' (by rw [← hv2, hBij₁.1.mem_set_image]; exact hnot)
      · intro hnot; exact hu2' (by rw [← hv3, hBij₁.1.mem_set_image]; exact hnot)

  have hF₁_triHull : ∀ e ∈ idxTris,
      F₁ '' triHull2D (idxTri2D V_src e) = triHull2D (idxTri2D V_dst e) := by
    intro e he
    have hσ := (hTri_src e he).2.2.2.1
    unfold triHull2D
    rw [hTriVertSet V_src e hσ, hTriVertSet V_dst e hσ,
        hF₁_subHull e he _ Set.Subset.rfl]
    obtain ⟨h1, h2, h3⟩ := hF₁_verts e he
    simp only [Set.image_insert_eq, Set.image_singleton, h1, h2, h3]

  have hF₁_triInt : ∀ e ∈ idxTris,
      F₁ '' triInt2D (idxTri2D V_src e) = triInt2D (idxTri2D V_dst e) := by
    intro e he
    have hσ := (hTri_src e he).2.2.2.1
    let t := idxTri2D V_src e
    let t' := idxTri2D V_dst e
    obtain ⟨ht1, ht2, ht3⟩ := hF₁_idxTri e he
    have hPairEq : ∀ x y : ℝ × ℝ,
        convexHull ℝ ({x, y} : Set (ℝ × ℝ)) = segment ℝ x y :=
      fun x y => convexHull_pair x y
    have hSubPair : ∀ u v : ℝ × ℝ,
        ({u, v} : Set (ℝ × ℝ)) ⊆ ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) →
        F₁ '' segment ℝ u v = segment ℝ (F₁ u) (F₁ v) := by
      intro u v huv
      rw [hTriVertSet V_src e hσ] at huv
      rw [← hPairEq u v, hF₁_subHull e he {u, v} huv, Set.image_pair, hPairEq]
    have hEdges : F₁ '' triEdges2D t = triEdges2D t' := by
      dsimp only [triEdges2D]
      rw [Set.image_union, Set.image_union,
          hSubPair t.1 t.2.1 (by intro x hx; simp at hx ⊢; tauto),
          hSubPair t.2.1 t.2.2 (by intro x hx; simp at hx ⊢; tauto),
          hSubPair t.2.2 t.1 (by intro x hx; simp at hx ⊢; tauto),
          ht1, ht2, ht3]
    dsimp only [triInt2D]
    rw [Set.image_sdiff hBij₁.1, hF₁_triHull e he, hEdges]

  have hDisj_dst : List.Pairwise
      (fun e₁ e₂ => Disjoint (triInt2D (idxTri2D V_dst e₁)) (triInt2D (idxTri2D V_dst e₂)))
      idxTris := by
    have hAux : ∀ (L : List (ℕ × ℕ × ℕ × ℤ)),
        (∀ e ∈ L, F₁ '' triInt2D (idxTri2D V_src e) = triInt2D (idxTri2D V_dst e)) →
        List.Pairwise (fun e₁ e₂ =>
          Disjoint (triInt2D (idxTri2D V_src e₁)) (triInt2D (idxTri2D V_src e₂))) L →
        List.Pairwise (fun e₁ e₂ =>
          Disjoint (triInt2D (idxTri2D V_dst e₁)) (triInt2D (idxTri2D V_dst e₂))) L := by
      intro L hImg hPW
      induction hPW with
      | nil => exact List.Pairwise.nil
      | @cons a l ha _ ih =>
        refine List.Pairwise.cons (fun b hb => ?_)
          (ih (fun e he => hImg e (List.mem_cons_of_mem a he)))
        rw [← hImg a List.mem_cons_self, ← hImg b (List.mem_cons_of_mem a hb)]
        exact Set.disjoint_image_of_injective hBij₁.1 (ha b hb)
    exact hAux idxTris hF₁_triInt hDisj_src

  have hCov_dst : (⋃ e ∈ idxTris, triHull2D (idxTri2D V_dst e)) = closedSquare2 R₀ := by
    apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun e he => ?_
      unfold triHull2D
      rw [hTriVertSet V_dst e (hTri_src e he).2.2.2.1]
      refine convexHull_min ?_ hConvSq
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact hVBound_dst e.1
      · exact hVBound_dst e.2.1
      · exact hVBound_dst e.2.2.1
    · intro q hq
      obtain ⟨p, rfl⟩ := hBij₁.2 q
      have hp_sq : p ∈ closedSquare2 R₀ := by
        by_contra hp_out
        rw [hOut₁ p hp_out] at hq
        exact hp_out hq
      rw [← hCov_src] at hp_sq
      simp only [Set.mem_iUnion] at hp_sq ⊢
      rcases hp_sq with ⟨e, he, hp_e⟩
      exact ⟨e, he, hF₁_triHull e he ▸ Set.mem_image_of_mem F₁ hp_e⟩

  have hInter_dst : ∀ e₁ ∈ idxTris, ∀ e₂ ∈ idxTris,
      triHull2D (idxTri2D V_dst e₁) ∩ triHull2D (idxTri2D V_dst e₂) =
        convexHull ℝ
          (({V_dst.getD e₁.1 (0, 0), V_dst.getD e₁.2.1 (0, 0),
             V_dst.getD e₁.2.2.1 (0, 0)} : Set (ℝ × ℝ)) ∩
           {V_dst.getD e₂.1 (0, 0), V_dst.getD e₂.2.1 (0, 0),
            V_dst.getD e₂.2.2.1 (0, 0)}) := by
    intro e₁ he₁ e₂ he₂
    let S₁ : Set (ℝ × ℝ) :=
      {V_src.getD e₁.1 (0, 0), V_src.getD e₁.2.1 (0, 0), V_src.getD e₁.2.2.1 (0, 0)}
    let S₂ : Set (ℝ × ℝ) :=
      {V_src.getD e₂.1 (0, 0), V_src.getD e₂.2.1 (0, 0), V_src.getD e₂.2.2.1 (0, 0)}
    obtain ⟨h1a, h1b, h1c⟩ := hF₁_verts e₁ he₁
    obtain ⟨h2a, h2b, h2c⟩ := hF₁_verts e₂ he₂
    have hImgS₁ : F₁ '' S₁ =
        {V_dst.getD e₁.1 (0, 0), V_dst.getD e₁.2.1 (0, 0), V_dst.getD e₁.2.2.1 (0, 0)} := by
      dsimp only [S₁]; simp only [Set.image_insert_eq, Set.image_singleton, h1a, h1b, h1c]
    have hImgS₂ : F₁ '' S₂ =
        {V_dst.getD e₂.1 (0, 0), V_dst.getD e₂.2.1 (0, 0), V_dst.getD e₂.2.2.1 (0, 0)} := by
      dsimp only [S₂]; simp only [Set.image_insert_eq, Set.image_singleton, h2a, h2b, h2c]
    calc triHull2D (idxTri2D V_dst e₁) ∩ triHull2D (idxTri2D V_dst e₂)
        = (F₁ '' triHull2D (idxTri2D V_src e₁)) ∩ (F₁ '' triHull2D (idxTri2D V_src e₂)) := by
          rw [hF₁_triHull e₁ he₁, hF₁_triHull e₂ he₂]
      _ = F₁ '' (triHull2D (idxTri2D V_src e₁) ∩ triHull2D (idxTri2D V_src e₂)) :=
          (Set.image_inter hBij₁.1).symm
      _ = F₁ '' convexHull ℝ (S₁ ∩ S₂) := by rw [hInter_src e₁ he₁ e₂ he₂]
      _ = convexHull ℝ (F₁ '' (S₁ ∩ S₂)) :=
          hF₁_subHull e₁ he₁ (S₁ ∩ S₂) Set.inter_subset_left
      _ = convexHull ℝ ((F₁ '' S₁) ∩ (F₁ '' S₂)) := by rw [Set.image_inter hBij₁.1]
      _ = _ := by rw [hImgS₁, hImgS₂]

  have hPolyEdges_dst : ∀ m : Fin Q_dst.length, ∃ e ∈ idxTris,
      ({m.val, (m.val + 1) % Q_dst.length} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2.1} : Set ℕ) := by
    intro m
    let m' : Fin Q_src.length := ⟨m.val, hLen ▸ m.isLt⟩
    obtain ⟨e, he, hsub⟩ := hPolyEdges_src m'
    change ({m.val, (m.val + 1) % Q_src.length} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2.1} : Set ℕ) at hsub
    rw [← hLen] at hsub
    exact ⟨e, he, hsub⟩

  have hMesh_dst : IsIndexedSquareMesh2D R₀ y_L y_R Q_dst idxTris := by
    refine ⟨hy_L, hy_R, hNodup_dst, hIdxNe, ?_, hDisj_dst, hCov_dst, hInter_dst, hPolyEdges_dst⟩
    intro e he
    obtain ⟨h1, h2, h3, h4, _⟩ := hTri_src e he
    exact ⟨h1, h2, hVLen.symm ▸ h3, h4, hDet_dst e he⟩

  exact ⟨hMesh_dst, G, fun lam hlam => ⟨hG_bij lam hlam, hG_out lam hlam, hG_tri lam hlam⟩⟩


theorem level_preserving_subslab_box_pl_extension (hBoxExt : BoxTetExtensionSpec)
    (hTetProps : ∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S →
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      (interior (polyCellSet (tetCell T))).Nonempty ∧
      Set.MapsTo (tetAffineMap T S) (polyCellSet (tetCell T)) (polyCellSet (tetCell S)) ∧
      (tetAffineMap T S T.1 = S.1 ∧ tetAffineMap T S T.2.1 = S.2.1 ∧
       tetAffineMap T S T.2.2.1 = S.2.2.1 ∧ tetAffineMap T S T.2.2.2 = S.2.2.2) ∧
      ∀ x : R3, tetAffineMap S T (tetAffineMap T S x) = x)
    (hStaticPart : ∀ (R₀ y_L y_R t₁ t₂ z_hi : ℝ) (Q : List (ℝ × ℝ))
      (idxTris : List (ℕ × ℕ × ℕ × ℤ)) (v_top : R3),
      2 < R₀ → t₁ < t₂ → t₂ ≤ z_hi → z_hi < v_top 2 →
      |v_top 0| < R₀ / 2 → |v_top 1| < R₀ / 2 →
      IsIndexedSquareMesh2D R₀ y_L y_R Q idxTris →
      let V := slabMeshVerts2D R₀ y_L y_R Q
      let L := subslabFullPairList R₀ y_L y_R V V idxTris t₁ t₂ z_hi v_top
      L ≠ [] ∧
      (∀ p ∈ L, 0 < tetDet p.2) ∧
      IsPolyCellPartition (box3D R₀ t₁ (v_top 2 + 1)) (L.map (fun p => tetCell p.2)))
    (R₀ y_L y_R t₁ t₂ z_hi : ℝ) (Q₁ Q₂ : List (ℝ × ℝ))
    (idxTris : List (ℕ × ℕ × ℕ × ℤ)) (v_top : R3) (G : ℝ → ℝ × ℝ → ℝ × ℝ)
    (hR₀ : 2 < R₀)
    (ht₁₂ : t₁ < t₂)
    (ht₂_hi : t₂ ≤ z_hi)
    (hz_top : z_hi < v_top 2)
    (hv_x : |v_top 0| < R₀ / 2)
    (hv_y : |v_top 1| < R₀ / 2)
    (hLen : Q₂.length = Q₁.length)
    (hMesh₁ : IsIndexedSquareMesh2D R₀ y_L y_R Q₁ idxTris)
    (hDet₂ : ∀ e ∈ idxTris,
      0 < det2D ((idxTri2D (slabMeshVerts2D R₀ y_L y_R Q₂) e).2.1 -
                   (idxTri2D (slabMeshVerts2D R₀ y_L y_R Q₂) e).1)
                ((idxTri2D (slabMeshVerts2D R₀ y_L y_R Q₂) e).2.2 -
                   (idxTri2D (slabMeshVerts2D R₀ y_L y_R Q₂) e).1))
    (hDetMid : ∀ e ∈ idxTris,
      0 < (e.2.2.2 : ℝ) *
        det2D ((slabMeshVerts2D R₀ y_L y_R Q₁).getD e.2.1 (0, 0) -
                 (slabMeshVerts2D R₀ y_L y_R Q₁).getD e.1 (0, 0))
              ((slabMeshVerts2D R₀ y_L y_R Q₂).getD e.2.2.1 (0, 0) -
                 (slabMeshVerts2D R₀ y_L y_R Q₂).getD e.2.1 (0, 0)))
    (hG_bij : ∀ lam ∈ Set.Icc (0 : ℝ) 1, Function.Bijective (fun p => p + G lam p))
    (hG_out : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
      ¬ (|p.1| < R₀ ∧ |p.2| < R₀) → G lam p = (0, 0))
    (hG_tri : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ idxTris, ∀ β_i β_j β_k : ℝ,
      0 ≤ β_i → 0 ≤ β_j → 0 ≤ β_k → β_i + β_j + β_k = 1 →
      G lam (β_i • (slabMeshVerts2D R₀ y_L y_R Q₁).getD e.1 (0, 0) +
             β_j • (slabMeshVerts2D R₀ y_L y_R Q₁).getD e.2.1 (0, 0) +
             β_k • (slabMeshVerts2D R₀ y_L y_R Q₁).getD e.2.2.1 (0, 0)) =
        freudenthalTriDisp2D (slabMeshVerts2D R₀ y_L y_R Q₁)
          (slabMeshVerts2D R₀ y_L y_R Q₂) e.1 e.2.1 e.2.2.1 lam β_i β_j β_k) :
    ∃ Φ Φ_inv : R3 → R3,
      IsGlobalPLHomeoR3 Φ Φ_inv ∧
      ∀ y : R3, Φ_inv y = subslabLevelInvMap t₁ t₂ z_hi v_top G y :=
by
  let _ := hLen
  have hR₀_pos : 0 < R₀ := by linarith

  
  
  
  
  have hBoxTransfer : ∀ (z_a z_b : ℝ) (L_p : List (Tet3 × Tet3)) (H_f : R3 → R3),
      z_a < z_b →
      L_p ≠ [] →
      (∀ p ∈ L_p, 0 < tetDet p.1 ∧ 0 < tetDet p.2) →
      IsPolyCellPartition (box3D R₀ z_a z_b) (L_p.map (fun p => tetCell p.2)) →
      Function.Bijective H_f →
      (∀ y : R3, y ∉ openBox3D R₀ z_a z_b → H_f y = y) →
      (∀ p ∈ L_p, ∀ y ∈ polyCellSet (tetCell p.2), H_f y = tetAffineMap p.2 p.1 y) →
      ∃ Φ Φ_inv : R3 → R3, IsGlobalPLHomeoR3 Φ Φ_inv ∧ ∀ y : R3, Φ_inv y = H_f y := by
    intro z_a z_b L_p H_f hzab hNe hDetP hPart₂ hBijH hOutH hCellH
    have hGetMap : ∀ {α : Type} (f : α → PolyCell3) (xs : List α) (k : Fin (xs.map f).length),
        (xs.map f)[k] = f (xs[k.val]'(by simpa only [List.length_map] using k.isLt)) := by
      intro α f xs k
      simp
    have hCont_coord : ∀ i : Fin 3, Continuous (fun y : R3 => y i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hOpenSubBox : openBox3D R₀ z_a z_b ⊆ box3D R₀ z_a z_b :=
      fun _ hy => ⟨le_of_lt hy.1, le_of_lt hy.2.1, le_of_lt hy.2.2.1, le_of_lt hy.2.2.2⟩
    have hClosed_B : IsClosed (box3D R₀ z_a z_b) := by
      have hEq : box3D R₀ z_a z_b = {y : R3 | |y 0| ≤ R₀} ∩ ({y : R3 | |y 1| ≤ R₀} ∩
          ({y : R3 | z_a ≤ y 2} ∩ {y : R3 | y 2 ≤ z_b})) := by
        ext y; rfl
      rw [hEq]
      exact (isClosed_le (hCont_coord 0).abs continuous_const).inter
        ((isClosed_le (hCont_coord 1).abs continuous_const).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (hCont_coord 2) continuous_const)))
    have hOpen_O : IsOpen (openBox3D R₀ z_a z_b) := by
      have hEq : openBox3D R₀ z_a z_b = {y : R3 | |y 0| < R₀} ∩ ({y : R3 | |y 1| < R₀} ∩
          ({y : R3 | z_a < y 2} ∩ {y : R3 | y 2 < z_b})) := by
        ext y; rfl
      rw [hEq]
      exact (isOpen_lt (hCont_coord 0).abs continuous_const).inter
        ((isOpen_lt (hCont_coord 1).abs continuous_const).inter
          ((isOpen_lt continuous_const (hCont_coord 2)).inter
            (isOpen_lt (hCont_coord 2) continuous_const)))
    have hClosed_compl : IsClosed ((openBox3D R₀ z_a z_b)ᶜ) := hOpen_O.isClosed_compl
    have hUnionUniv : box3D R₀ z_a z_b ∪ (openBox3D R₀ z_a z_b)ᶜ = Set.univ := by
      ext y
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hy : y ∈ openBox3D R₀ z_a z_b
      · exact Or.inl (hOpenSubBox hy)
      · exact Or.inr hy
    have hCompact_B : IsCompact (box3D R₀ z_a z_b) := by
      let M : ℝ := 2 * R₀ + |z_a| + |z_b| + 1
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) M) hClosed_B ?_
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy0 : |y 0| ≤ R₀ := hy.1
      have hy1 : |y 1| ≤ R₀ := hy.2.1
      have hy2 : |y 2| ≤ |z_a| + |z_b| := by
        have hlo : -(|z_a| + |z_b|) ≤ y 2 := by
          linarith [neg_abs_le z_a, abs_nonneg z_b, hy.2.2.1]
        have hhi : y 2 ≤ |z_a| + |z_b| := by
          linarith [le_abs_self z_b, abs_nonneg z_a, hy.2.2.2]
        exact abs_le.mpr ⟨hlo, hhi⟩
      have hnorm_sq : ‖y‖ ^ 2 = ∑ i : Fin 3, ‖y.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) y
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖y.ofLp 0‖ ^ 2 = |y 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖y.ofLp 1‖ ^ 2 = |y 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖y.ofLp 2‖ ^ 2 = |y 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsum_le : |y 0| + |y 1| + |y 2| ≤ M := by dsimp only [M]; linarith
      have hnn0 : 0 ≤ |y 0| := abs_nonneg _
      have hnn1 : 0 ≤ |y 1| := abs_nonneg _
      have hnn2 : 0 ≤ |y 2| := abs_nonneg _
      have hnn_y : 0 ≤ ‖y‖ := norm_nonneg y
      nlinarith [hnorm_sq, h0', h1', h2', hsum_le, hnn0, hnn1, hnn2, hnn_y]
    have hClosedCell : ∀ c : PolyCell3, IsClosed (polyCellSet c) := by
      intro c
      induction c with
      | nil =>
        have hEq : polyCellSet [] = Set.univ := by ext y; simp [polyCellSet]
        rw [hEq]; exact isClosed_univ
      | cons q qs ih =>
        have hEq : polyCellSet (q :: qs) = {y : R3 | inner ℝ q.1 y ≤ q.2} ∩ polyCellSet qs := by
          ext y; simp [polyCellSet]
        rw [hEq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
    have hContList : ∀ (g : R3 → R3) (M : List PolyCell3),
        (∀ c ∈ M, ContinuousOn g (polyCellSet c)) →
        IsClosed {x : R3 | ∃ H ∈ M, x ∈ polyCellSet H} ∧
        ContinuousOn g {x : R3 | ∃ H ∈ M, x ∈ polyCellSet H} := by
      intro g M
      induction M with
      | nil =>
        intro _
        have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
          ext x; simp
        rw [hEq]
        exact ⟨isClosed_empty, continuousOn_empty g⟩
      | cons c cs ih =>
        intro hM
        obtain ⟨ih_cl, ih_cont⟩ := ih (fun c' hc' => hM c' (List.mem_cons_of_mem c hc'))
        have hEq : {x : R3 | ∃ H ∈ c :: cs, x ∈ polyCellSet H} =
            polyCellSet c ∪ {x : R3 | ∃ H ∈ cs, x ∈ polyCellSet H} := by
          ext x
          simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, Set.mem_union]
        rw [hEq]
        exact ⟨(hClosedCell c).union ih_cl,
          (hM c List.mem_cons_self).union_of_isClosed ih_cont (hClosedCell c) ih_cl⟩
    have hContOn_B : ContinuousOn H_f (box3D R₀ z_a z_b) := by
      have hEach : ∀ c ∈ L_p.map (fun p => tetCell p.2), ContinuousOn H_f (polyCellSet c) := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨p, hp, hc_eq⟩
        rw [← hc_eq]
        have hAffCont : Continuous ⇑(tetAffineMap p.2 p.1) :=
          AffineMap.continuous_of_finiteDimensional (tetAffineMap p.2 p.1)
        exact ContinuousOn.congr hAffCont.continuousOn (hCellH p hp)
      rw [hPart₂.2.2]
      generalize L_p.map (fun p => tetCell p.2) = cells₂ at hEach ⊢
      exact (hContList H_f cells₂ hEach).2
    have hContOn_compl : ContinuousOn H_f ((openBox3D R₀ z_a z_b)ᶜ) :=
      continuousOn_id.congr (fun y hy => hOutH y hy)
    have hCont_H : Continuous H_f := by
      rw [← continuousOn_univ, ← hUnionUniv]
      exact hContOn_B.union_of_isClosed hContOn_compl hClosed_B hClosed_compl
    let e : R3 ≃ R3 := Equiv.ofBijective H_f hBijH
    have he_symm_out : ∀ x : R3, x ∉ openBox3D R₀ z_a z_b → e.symm x = x := by
      intro x hx
      have hx_eq : e x = x := hOutH x hx
      calc e.symm x = e.symm (e x) := by rw [hx_eq]
        _ = x := e.symm_apply_apply x
    have hMaps_e : ∀ y ∈ box3D R₀ z_a z_b, e y ∈ box3D R₀ z_a z_b := by
      intro y hy
      by_contra hnot
      have hout : e y ∉ openBox3D R₀ z_a z_b := fun hO => hnot (hOpenSubBox hO)
      have hfix : e (e y) = e y := hOutH (e y) hout
      have heq : e y = y := e.injective hfix
      rw [heq] at hnot
      exact hnot hy
    have hMaps_symm : ∀ x ∈ box3D R₀ z_a z_b, e.symm x ∈ box3D R₀ z_a z_b := by
      intro x hx
      by_contra hnot
      have hout : e.symm x ∉ openBox3D R₀ z_a z_b := fun hO => hnot (hOpenSubBox hO)
      have hfix : e (e.symm x) = e.symm x := hOutH (e.symm x) hout
      rw [e.apply_symm_apply x] at hfix
      rw [← hfix] at hnot
      exact hnot hx
    let e_B : ↥(box3D R₀ z_a z_b) ≃ ↥(box3D R₀ z_a z_b) := {
      toFun := fun y => ⟨e y.1, hMaps_e y.1 y.2⟩
      invFun := fun x => ⟨e.symm x.1, hMaps_symm x.1 x.2⟩
      left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
    }
    have : CompactSpace ↥(box3D R₀ z_a z_b) := isCompact_iff_compactSpace.mp hCompact_B
    have hCont_eB : Continuous e_B :=
      (hCont_H.comp continuous_subtype_val).subtype_mk (fun y => hMaps_e y.1 y.2)
    have hCont_eB_symm : Continuous e_B.symm :=
      hCont_eB.continuous_symm_of_equiv_compact_to_t2
    have hContOn_symm_B : ContinuousOn e.symm (box3D R₀ z_a z_b) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hDomEq : (box3D R₀ z_a z_b).domRestrict e.symm = Subtype.val ∘ e_B.symm := rfl
      rw [hDomEq]
      exact continuous_subtype_val.comp hCont_eB_symm
    have hContOn_symm_compl : ContinuousOn e.symm ((openBox3D R₀ z_a z_b)ᶜ) :=
      continuousOn_id.congr (fun x hx => he_symm_out x hx)
    have hCont_symm : Continuous e.symm := by
      rw [← continuousOn_univ, ← hUnionUniv]
      exact hContOn_symm_B.union_of_isClosed hContOn_symm_compl hClosed_B hClosed_compl
    let H_homeo : R3 ≃ₜ R3 := {
      toEquiv := e
      continuous_toFun := hCont_H
      continuous_invFun := hCont_symm
    }
    have hCellDual : ∀ p ∈ L_p,
        H_homeo '' polyCellSet (tetCell p.2) = polyCellSet (tetCell p.1) ∧
        ∀ x ∈ polyCellSet (tetCell p.1), H_homeo.symm x = tetAffineMap p.1 p.2 x := by
      intro p hp
      obtain ⟨h1, h2⟩ := hDetP p hp
      have hMaps21 := (hTetProps p.2 p.1 h2 h1).2.2.1
      have hMaps12 := (hTetProps p.1 p.2 h1 h2).2.2.1
      have hInv12 := (hTetProps p.1 p.2 h1 h2).2.2.2.2
      have hSymmEq : ∀ x ∈ polyCellSet (tetCell p.1), H_homeo.symm x = tetAffineMap p.1 p.2 x := by
        intro x hx
        have hy : tetAffineMap p.1 p.2 x ∈ polyCellSet (tetCell p.2) := hMaps12 hx
        have hHy : H_homeo (tetAffineMap p.1 p.2 x) = x := by
          change H_f (tetAffineMap p.1 p.2 x) = x
          rw [hCellH p hp _ hy, hInv12 x]
        calc H_homeo.symm x = H_homeo.symm (H_homeo (tetAffineMap p.1 p.2 x)) := by rw [hHy]
          _ = tetAffineMap p.1 p.2 x := H_homeo.symm_apply_apply _
      refine ⟨Set.Subset.antisymm ?_ ?_, hSymmEq⟩
      · rintro _ ⟨y, hy, rfl⟩
        change H_f y ∈ polyCellSet (tetCell p.1)
        rw [hCellH p hp y hy]
        exact hMaps21 hy
      · intro x hx
        refine ⟨tetAffineMap p.1 p.2 x, hMaps12 hx, ?_⟩
        change H_f (tetAffineMap p.1 p.2 x) = x
        rw [hCellH p hp _ (hMaps12 hx), hInv12 x]
    have hPart₁ : IsPolyCellPartition (box3D R₀ z_a z_b) (L_p.map (fun p => tetCell p.1)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_map.mp hc with ⟨p, hp, hc_eq⟩
        rw [← hc_eq]
        have h1 := (hDetP p hp).1
        exact (hTetProps p.1 p.1 h1 h1).2.1
      · intro i j hij
        have hi_lt : i.val < L_p.length := by simpa only [List.length_map] using i.isLt
        have hj_lt : j.val < L_p.length := by simpa only [List.length_map] using j.isLt
        have hpi : L_p[i.val]'hi_lt ∈ L_p := List.getElem_mem hi_lt
        have hpj : L_p[j.val]'hj_lt ∈ L_p := List.getElem_mem hj_lt
        rw [hGetMap, hGetMap, ← (hCellDual _ hpi).1, ← (hCellDual _ hpj).1,
            ← H_homeo.image_interior, ← H_homeo.image_interior]
        let i₂ : Fin (L_p.map (fun p => tetCell p.2)).length :=
          ⟨i.val, by simpa only [List.length_map] using hi_lt⟩
        let j₂ : Fin (L_p.map (fun p => tetCell p.2)).length :=
          ⟨j.val, by simpa only [List.length_map] using hj_lt⟩
        have hij₂ : i₂ ≠ j₂ := fun hEq => hij (Fin.ext (Fin.mk.inj hEq))
        have hDisj₂ := hPart₂.2.1 i₂ j₂ hij₂
        rw [hGetMap, hGetMap] at hDisj₂
        rw [Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
        have huv : u = v := H_homeo.injective hEq.symm
        exact Set.disjoint_left.mp hDisj₂ hu (huv ▸ hv)
      · ext x
        constructor
        · intro hx
          have hy_B : H_homeo.symm x ∈ box3D R₀ z_a z_b := hMaps_symm x hx
          rw [hPart₂.2.2] at hy_B
          rcases hy_B with ⟨c, hc, hy_c⟩
          rcases List.mem_map.mp hc with ⟨p, hp, hc_eq⟩
          rw [← hc_eq] at hy_c
          refine ⟨tetCell p.1, List.mem_map_of_mem hp, ?_⟩
          rw [← (hCellDual p hp).1]
          exact ⟨H_homeo.symm x, hy_c, H_homeo.apply_symm_apply x⟩
        · rintro ⟨c, hc, hx_c⟩
          rcases List.mem_map.mp hc with ⟨p, hp, hc_eq⟩
          rw [← hc_eq, ← (hCellDual p hp).1] at hx_c
          rcases hx_c with ⟨y, hy, rfl⟩
          have hy_B : y ∈ box3D R₀ z_a z_b := by
            rw [hPart₂.2.2]
            exact ⟨tetCell p.2, List.mem_map_of_mem hp, hy⟩
          exact hMaps_e y hy_B
    obtain ⟨Φ, Φ_inv, hPL, _, hEqInv, hEqOut⟩ :=
      hBoxExt R₀ z_a z_b L_p hR₀_pos hzab hNe hDetP hPart₁ hPart₂
        (fun p hp q hq x hxp hxq => by
          rw [← (hCellDual p hp).2 x hxp, ← (hCellDual q hq).2 x hxq])
        (fun p hp q hq y hyp hyq => by
          rw [← hCellH p hp y hyp, ← hCellH q hq y hyq])
        (fun p hp x hx => by
          rw [← (hCellDual p hp).2 x hx.1]
          exact he_symm_out x hx.2.2)
    refine ⟨Φ, Φ_inv, hPL, ?_⟩
    intro y
    by_cases hy : y ∈ box3D R₀ z_a z_b
    · have hy_set : y ∈ {w : R3 | ∃ c ∈ L_p.map (fun p => tetCell p.2), w ∈ polyCellSet c} := by
        rwa [← hPart₂.2.2]
      rcases hy_set with ⟨c, hc, hy_c⟩
      rcases List.mem_map.mp hc with ⟨p, hp, hc_eq⟩
      rw [← hc_eq] at hy_c
      rw [hEqInv p hp hy_c, ← hCellH p hp y hy_c]
    · have hy_not_O : y ∉ openBox3D R₀ z_a z_b := fun hO => hy (hOpenSubBox hO)
      rw [(hEqOut y hy_not_O).2, hOutH y hy_not_O]

  
  
  
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hMkEta : ∀ u : R3, BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
    intro u
    ext i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hR3Ext : ∀ (u v : R3), u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    rw [← hMkEta u, ← hMkEta v, h0, h1, h2]
  have hMkEqIff : ∀ (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ),
      BraidClosure.mkR3 x₁ y₁ z₁ = BraidClosure.mkR3 x₂ y₂ z₂ ↔
        x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
    intro x₁ y₁ z₁ x₂ y₂ z₂
    constructor
    · intro h
      exact ⟨by simpa [hMk0] using congrArg (fun u : R3 => u 0) h,
             by simpa [hMk1] using congrArg (fun u : R3 => u 1) h,
             by simpa [hMk2] using congrArg (fun u : R3 => u 2) h⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  have hConvIcc : ∀ {u v a b : ℝ}, u ≤ v → 0 ≤ a → 0 ≤ b → a + b = 1 →
      u ≤ a * u + b * v ∧ a * u + b * v ≤ v := by
    intro u v a b huv ha hb hab
    have h1 : a * u + b * u = u := by linear_combination u * hab
    have h2 : a * v + b * v = v := by linear_combination v * hab
    exact ⟨by linarith [mul_le_mul_of_nonneg_left huv hb, h1],
           by linarith [mul_le_mul_of_nonneg_left huv ha, h2]⟩

  have hConv4 : ∀ (T : Tet3) (y : R3),
      y ∈ convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) →
      ∃ w₀ w₁ w₂ w₃ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
        y = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2 := by
    intro T
    let C : Set R3 := {y | ∃ w₀ w₁ w₂ w₃ : ℝ,
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
      y = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2}
    have hSub : ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ⊆ C := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, 0, le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 0, 1, le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    have hConvC : Convex ℝ C := by
      rintro y ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hsum, rfl⟩
        y' ⟨u₀, u₁, u₂, u₃, hu₀, hu₁, hu₂, hu₃, hsum', rfl⟩ a b ha hb hab
      refine ⟨a * w₀ + b * u₀, a * w₁ + b * u₁, a * w₂ + b * u₂, a * w₃ + b * u₃,
        by positivity, by positivity, by positivity, by positivity,
        by linear_combination a * hsum + b * hsum' + hab, ?_⟩
      ext idx
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    exact fun y hy => convexHull_min hSub hConvC hy

  have hAff4 : ∀ (A : R3 →ᵃ[ℝ] R3) (T S : Tet3),
      (A T.1 = S.1 ∧ A T.2.1 = S.2.1 ∧ A T.2.2.1 = S.2.2.1 ∧ A T.2.2.2 = S.2.2.2) →
      ∀ (w₀ w₁ w₂ w₃ : ℝ), w₀ + w₁ + w₂ + w₃ = 1 →
        A (w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2.1 + w₃ • T.2.2.2) =
          w₀ • S.1 + w₁ • S.2.1 + w₂ • S.2.2.1 + w₃ • S.2.2.2 := by
    intro A T S ⟨h0, h1, h2, h3⟩ w₀ w₁ w₂ w₃ hsum
    have hw₀_eq : w₀ = 1 - w₁ - w₂ - w₃ := by linarith
    have hDecomp : ∀ (X : Tet3),
        w₀ • X.1 + w₁ • X.2.1 + w₂ • X.2.2.1 + w₃ • X.2.2.2 =
          (w₁ • (X.2.1 -ᵥ X.1) + w₂ • (X.2.2.1 -ᵥ X.1) + w₃ • (X.2.2.2 -ᵥ X.1)) +ᵥ X.1 := by
      intro X
      rw [hw₀_eq]
      simp only [vsub_eq_sub, vadd_eq_add, sub_smul, one_smul, smul_sub]
      abel
    rw [hDecomp T, AffineMap.map_vadd, map_add, map_add, map_smul, map_smul, map_smul,
        AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub,
        h0, h1, h2, h3, ← hDecomp S]

  
  
  
  let V₁ : List (ℝ × ℝ) := slabMeshVerts2D R₀ y_L y_R Q₁
  let V₂ : List (ℝ × ℝ) := slabMeshVerts2D R₀ y_L y_R Q₂
  let L : List (Tet3 × Tet3) := subslabFullPairList R₀ y_L y_R V₁ V₂ idxTris t₁ t₂ z_hi v_top
  let L₀ : List (Tet3 × Tet3) := subslabFullPairList R₀ y_L y_R V₁ V₁ idxTris t₁ t₂ z_hi v_top
  let H : R3 → R3 := subslabLevelInvMap t₁ t₂ z_hi v_top G

  have hKfSnd : ∀ (U_lo U_hi W_lo W_hi : List (ℝ × ℝ))
      (ts : List (ℕ × ℕ × ℕ × ℤ)) (z_a z_b : ℝ),
      (kfLayerPairList U_lo U_hi V₁ V₁ ts z_a z_b).map Prod.snd =
        (kfLayerPairList W_lo W_hi V₁ V₁ ts z_a z_b).map Prod.snd := by
    intro U_lo U_hi W_lo W_hi ts z_a z_b
    induction ts with
    | nil => rfl
    | cons e es ih =>
      simp only [kfLayerPairList, List.flatMap_cons, List.map_append]
      congr 1
      split_ifs <;> rfl

  have hConeSnd :
      (coneLayerPairList R₀ y_L y_R V₂ V₁ idxTris z_hi v_top).map Prod.snd =
        (coneLayerPairList R₀ y_L y_R V₁ V₁ idxTris z_hi v_top).map Prod.snd := by
    simp only [coneLayerPairList, List.map_append, List.map_map]
    rfl

  have hSnd : L.map Prod.snd = L₀.map Prod.snd := by
    dsimp only [L, L₀, subslabFullPairList]
    by_cases hlt : t₂ < z_hi
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte, List.map_append,
        hKfSnd V₁ V₂ V₁ V₁ idxTris t₁ t₂,
        hKfSnd V₂ V₂ V₁ V₁ idxTris t₂ z_hi, hConeSnd]
    · simp only [decide_eq_true_eq, hlt, ↓reduceIte, List.map_append,
        hKfSnd V₁ V₂ V₁ V₁ idxTris t₁ t₂, hConeSnd]

  obtain ⟨hL₀_ne, hDet₀, hPart₀⟩ :=
    hStaticPart R₀ y_L y_R t₁ t₂ z_hi Q₁ idxTris v_top hR₀ ht₁₂ ht₂_hi hz_top hv_x hv_y hMesh₁

  have hL_ne : L ≠ [] := by
    intro hNil
    have hMapNil : L₀.map Prod.snd = [] := by rw [← hSnd, hNil, List.map_nil]
    exact hL₀_ne (List.map_eq_nil_iff.mp hMapNil)

  have hDet₂_all : ∀ p ∈ L, 0 < tetDet p.2 := by
    intro p hp
    have hMem : p.2 ∈ L₀.map Prod.snd := by
      rw [← hSnd]
      exact List.mem_map_of_mem hp
    rcases List.mem_map.mp hMem with ⟨q, hq, hq_eq⟩
    rw [← hq_eq]
    exact hDet₀ q hq

  have hCellsEq : L.map (fun p => tetCell p.2) = L₀.map (fun p => tetCell p.2) := by
    have h1 : (L.map Prod.snd).map tetCell = L.map (fun p => tetCell p.2) := by
      simp only [List.map_map]; rfl
    have h2 : (L₀.map Prod.snd).map tetCell = L₀.map (fun p => tetCell p.2) := by
      simp only [List.map_map]; rfl
    rw [← h1, hSnd, h2]

  have hPart₂ : IsPolyCellPartition (box3D R₀ t₁ (v_top 2 + 1)) (L.map (fun p => tetCell p.2)) := by
    rw [hCellsEq]
    exact hPart₀

  have hσ : ∀ e ∈ idxTris, e.2.2.2 = 1 ∨ e.2.2.2 = -1 :=
    fun e he => (hMesh₁.2.2.2.2.1 e he).2.2.2.1
  have hDet₁ : ∀ e ∈ idxTris,
      0 < det2D ((idxTri2D V₁ e).2.1 - (idxTri2D V₁ e).1)
                ((idxTri2D V₁ e).2.2 - (idxTri2D V₁ e).1) :=
    fun e he => (hMesh₁.2.2.2.2.1 e he).2.2.2.2

  have hTriDetSign : ∀ (V : List (ℝ × ℝ)) (e : ℕ × ℕ × ℕ × ℤ),
      (e.2.2.2 = 1 ∨ e.2.2.2 = -1) →
      det2D ((idxTri2D V e).2.1 - (idxTri2D V e).1)
            ((idxTri2D V e).2.2 - (idxTri2D V e).1) =
        (e.2.2.2 : ℝ) *
          det2D (V.getD e.2.1 (0, 0) - V.getD e.1 (0, 0))
                (V.getD e.2.2.1 (0, 0) - V.getD e.1 (0, 0)) := by
    intro V e hse
    rcases hse with h1 | hm1
    · simp only [idxTri2D, h1, show (0 : ℤ) < 1 by decide, ↓reduceIte, Int.cast_one, one_mul]
    · simp only [idxTri2D, hm1, show ¬ (0 : ℤ) < -1 by decide, ↓reduceIte,
        Int.cast_neg, Int.cast_one, det2D, Prod.fst_sub, Prod.snd_sub]
      ring

  have hPrismDet : ∀ (a₀ b₀ c₀ a₁ b₁ c₁ : ℝ × ℝ) (z_a z_b : ℝ),
      tetDet (liftPt2D z_a a₀, liftPt2D z_a b₀, liftPt2D z_a c₀, liftPt2D z_b c₁) =
        (z_b - z_a) * det2D (b₀ - a₀) (c₀ - a₀) ∧
      tetDet (liftPt2D z_a a₀, liftPt2D z_a b₀, liftPt2D z_b c₁, liftPt2D z_b b₁) =
        (z_b - z_a) * det2D (b₀ - a₀) (c₁ - b₁) ∧
      tetDet (liftPt2D z_a a₀, liftPt2D z_b a₁, liftPt2D z_b b₁, liftPt2D z_b c₁) =
        (z_b - z_a) * det2D (b₁ - a₁) (c₁ - a₁) ∧
      tetDet (liftPt2D z_a a₀, liftPt2D z_a b₀, liftPt2D z_b c₁, liftPt2D z_a c₀) =
        -(z_b - z_a) * det2D (b₀ - a₀) (c₀ - a₀) ∧
      tetDet (liftPt2D z_a a₀, liftPt2D z_a b₀, liftPt2D z_b b₁, liftPt2D z_b c₁) =
        -(z_b - z_a) * det2D (b₀ - a₀) (c₁ - b₁) ∧
      tetDet (liftPt2D z_a a₀, liftPt2D z_b a₁, liftPt2D z_b c₁, liftPt2D z_b b₁) =
        -(z_b - z_a) * det2D (b₁ - a₁) (c₁ - a₁) := by
    intro a₀ b₀ c₀ a₁ b₁ c₁ z_a z_b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [tetDet, det3Vec, liftPt2D, PiLp.sub_apply, hMk0, hMk1, hMk2,
        det2D, Prod.fst_sub, Prod.snd_sub]
      ring

  have hKfDetPos : ∀ (U_lo U_hi : List (ℝ × ℝ)) (z_a z_b : ℝ),
      z_a < z_b →
      (∀ e ∈ idxTris,
        0 < (e.2.2.2 : ℝ) * det2D (U_lo.getD e.2.1 (0, 0) - U_lo.getD e.1 (0, 0))
                                  (U_lo.getD e.2.2.1 (0, 0) - U_lo.getD e.1 (0, 0)) ∧
        0 < (e.2.2.2 : ℝ) * det2D (U_lo.getD e.2.1 (0, 0) - U_lo.getD e.1 (0, 0))
                                  (U_hi.getD e.2.2.1 (0, 0) - U_hi.getD e.2.1 (0, 0)) ∧
        0 < (e.2.2.2 : ℝ) * det2D (U_hi.getD e.2.1 (0, 0) - U_hi.getD e.1 (0, 0))
                                  (U_hi.getD e.2.2.1 (0, 0) - U_hi.getD e.1 (0, 0))) →
      ∀ p ∈ kfLayerPairList U_lo U_hi V₁ V₁ idxTris z_a z_b, 0 < tetDet p.1 := by
    intro U_lo U_hi z_a z_b hzab hE p hp
    have hdz : 0 < z_b - z_a := sub_pos.mpr hzab
    rcases List.mem_flatMap.mp hp with ⟨e, he, hp_e⟩
    obtain ⟨hd1, hd2, hd3⟩ := hE e he
    obtain ⟨hP1, hP2, hP3, hN1, hN2, hN3⟩ := hPrismDet
      (U_lo.getD e.1 (0, 0)) (U_lo.getD e.2.1 (0, 0)) (U_lo.getD e.2.2.1 (0, 0))
      (U_hi.getD e.1 (0, 0)) (U_hi.getD e.2.1 (0, 0)) (U_hi.getD e.2.2.1 (0, 0)) z_a z_b
    rcases hσ e he with hse | hse
    · simp only [hse, show (0 : ℤ) < 1 by decide, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hp_e
      simp only [hse, Int.cast_one, one_mul] at hd1 hd2 hd3
      rcases hp_e with rfl | rfl | rfl
      · rw [hP1]; exact mul_pos hdz hd1
      · rw [hP2]; exact mul_pos hdz hd2
      · rw [hP3]; exact mul_pos hdz hd3
    · simp only [hse, show ¬ (0 : ℤ) < -1 by decide, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hp_e
      simp only [hse, Int.cast_neg, Int.cast_one, neg_one_mul] at hd1 hd2 hd3
      rcases hp_e with rfl | rfl | rfl
      · rw [hN1, show -(z_b - z_a) * det2D _ _ = (z_b - z_a) * -det2D _ _ by ring]
        exact mul_pos hdz hd1
      · rw [hN2, show -(z_b - z_a) * det2D _ _ = (z_b - z_a) * -det2D _ _ by ring]
        exact mul_pos hdz hd2
      · rw [hN3, show -(z_b - z_a) * det2D _ _ = (z_b - z_a) * -det2D _ _ by ring]
        exact mul_pos hdz hd3

  have hDet₁_all : ∀ p ∈ L, 0 < tetDet p.1 := by
    intro p hp
    have hp_orig : p ∈ L := hp
    dsimp only [L, subslabFullPairList] at hp
    rcases List.mem_append.mp hp with hp12 | hp3
    · rcases List.mem_append.mp hp12 with hp1 | hp2
      · refine hKfDetPos V₁ V₂ t₁ t₂ ht₁₂ (fun e he => ⟨?_, hDetMid e he, ?_⟩) p hp1
        · rw [← hTriDetSign V₁ e (hσ e he)]; exact hDet₁ e he
        · rw [← hTriDetSign V₂ e (hσ e he)]; exact hDet₂ e he
      · by_cases hlt : t₂ < z_hi
        · simp only [decide_eq_true_eq, hlt, ↓reduceIte] at hp2
          refine hKfDetPos V₂ V₂ t₂ z_hi hlt (fun e he => ?_) p hp2
          have hdV₂ : 0 < (e.2.2.2 : ℝ) *
              det2D (V₂.getD e.2.1 (0, 0) - V₂.getD e.1 (0, 0))
                    (V₂.getD e.2.2.1 (0, 0) - V₂.getD e.1 (0, 0)) := by
            rw [← hTriDetSign V₂ e (hσ e he)]
            exact hDet₂ e he
          have hSame : det2D (V₂.getD e.2.1 (0, 0) - V₂.getD e.1 (0, 0))
                             (V₂.getD e.2.2.1 (0, 0) - V₂.getD e.2.1 (0, 0)) =
                       det2D (V₂.getD e.2.1 (0, 0) - V₂.getD e.1 (0, 0))
                             (V₂.getD e.2.2.1 (0, 0) - V₂.getD e.1 (0, 0)) := by
            simp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
          exact ⟨hdV₂, by rwa [hSame], hdV₂⟩
        · simp only [decide_eq_true_eq, hlt, ↓reduceIte, List.not_mem_nil] at hp2
    · dsimp only [coneLayerPairList] at hp3
      rcases List.mem_append.mp hp3 with hp_bot | hp_bdry
      · rcases List.mem_map.mp hp_bot with ⟨e, he, rfl⟩
        let d := idxTri2D V₂ e
        have hConeId :
            tetDet (v_top, liftPt2D z_hi d.1, liftPt2D z_hi d.2.2, liftPt2D z_hi d.2.1) =
              (v_top 2 - z_hi) * det2D (d.2.1 - d.1) (d.2.2 - d.1) := by
          simp only [tetDet, det3Vec, liftPt2D, PiLp.sub_apply, hMk0, hMk1, hMk2,
            det2D, Prod.fst_sub, Prod.snd_sub]
          ring
        change 0 < tetDet (v_top, liftPt2D z_hi d.1, liftPt2D z_hi d.2.2, liftPt2D z_hi d.2.1)
        rw [hConeId]
        exact mul_pos (sub_pos.mpr hz_top) (hDet₂ e he)
      · rcases List.mem_map.mp hp_bdry with ⟨cT, _, rfl⟩
        exact hDet₂_all (cT, cT) hp_orig

  have hDet_all : ∀ p ∈ L, 0 < tetDet p.1 ∧ 0 < tetDet p.2 :=
    fun p hp => ⟨hDet₁_all p hp, hDet₂_all p hp⟩

  
  
  
  have hSwap34 : ∀ (S₀ S₁ S₂ S₃ T₀ T₁ T₂ T₃ : R3),
      (∀ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₀ + w₁ + w₂ + w₃ = 1 →
        H (w₀ • T₀ + w₁ • T₁ + w₂ • T₂ + w₃ • T₃) =
          w₀ • S₀ + w₁ • S₁ + w₂ • S₂ + w₃ • S₃) →
      ∀ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₀ + w₁ + w₂ + w₃ = 1 →
        H (w₀ • T₀ + w₁ • T₁ + w₂ • T₃ + w₃ • T₂) =
          w₀ • S₀ + w₁ • S₁ + w₂ • S₃ + w₃ • S₂ := by
    intro S₀ S₁ S₂ S₃ T₀ T₁ T₂ T₃ hBase w₀ w₁ w₂ w₃ hw₀ hw₁ hw₂ hw₃ hsum
    have hT : w₀ • T₀ + w₁ • T₁ + w₂ • T₃ + w₃ • T₂ = w₀ • T₀ + w₁ • T₁ + w₃ • T₂ + w₂ • T₃ := by
      abel
    have hS : w₀ • S₀ + w₁ • S₁ + w₂ • S₃ + w₃ • S₂ = w₀ • S₀ + w₁ • S₁ + w₃ • S₂ + w₂ • S₃ := by
      abel
    rw [hT, hS]
    exact hBase w₀ w₁ w₃ w₂ hw₀ hw₁ hw₃ hw₂ (by linarith)

  have hH_b1 : ∀ y : R3, (y 2 ≤ t₁ ∨ v_top 2 ≤ y 2) → H y = y := by
    intro y hCond
    dsimp only [H, subslabLevelInvMap]
    simp only [decide_eq_true_eq, hCond, ↓reduceIte]

  have hH_b2 : ∀ y : R3, t₁ < y 2 → y 2 ≤ t₂ →
      H y = let g := G ((y 2 - t₁) / (t₂ - t₁)) (y 0, y 1)
            BraidClosure.mkR3 (y 0 + g.1) (y 1 + g.2) (y 2) := by
    intro y hlo hhi
    have hnot1 : ¬ (y 2 ≤ t₁ ∨ v_top 2 ≤ y 2) := by
      rintro (h1 | h2) <;> linarith
    dsimp only [H, subslabLevelInvMap]
    simp only [decide_eq_true_eq, hnot1, hhi, ↓reduceIte]

  have hH_mid : ∀ y : R3, t₂ ≤ y 2 → y 2 ≤ z_hi →
      H y = let g := G 1 (y 0, y 1)
            BraidClosure.mkR3 (y 0 + g.1) (y 1 + g.2) (y 2) := by
    intro y hlo hhi
    have hnot1 : ¬ (y 2 ≤ t₁ ∨ v_top 2 ≤ y 2) := by
      rintro (h1 | h2) <;> linarith
    dsimp only [H, subslabLevelInvMap]
    by_cases hy2 : y 2 ≤ t₂
    · have hEq : y 2 = t₂ := le_antisymm hy2 hlo
      have hDiv : (y 2 - t₁) / (t₂ - t₁) = 1 := by
        rw [hEq]
        exact div_self (sub_ne_zero.mpr (ne_of_gt ht₁₂))
      simp only [decide_eq_true_eq, hnot1, hy2, ↓reduceIte, hDiv]
    · simp only [decide_eq_true_eq, hnot1, hy2, hhi, ↓reduceIte]

  have hH_b4 : ∀ y : R3, z_hi < y 2 → y 2 < v_top 2 →
      H y = let s := (v_top 2 - y 2) / (v_top 2 - z_hi)
            let q := (v_top 0 + (y 0 - v_top 0) / s, v_top 1 + (y 1 - v_top 1) / s)
            let g := G 1 q
            BraidClosure.mkR3 (y 0 + s * g.1) (y 1 + s * g.2) (y 2) := by
    intro y hlo hhi
    have hnot1 : ¬ (y 2 ≤ t₁ ∨ v_top 2 ≤ y 2) := by
      rintro (h1 | h2) <;> linarith
    have hnot2 : ¬ (y 2 ≤ t₂) := by linarith
    have hnot3 : ¬ (y 2 ≤ z_hi) := by linarith
    dsimp only [H, subslabLevelInvMap]
    simp only [decide_eq_true_eq, hnot1, hnot2, hnot3, ↓reduceIte]

  have hDisp1 : ∀ (i j k : ℕ) (β_i β_j β_k : ℝ),
      0 ≤ β_i → 0 ≤ β_j → 0 ≤ β_k → β_i + β_j + β_k = 1 →
      freudenthalTriDisp2D V₁ V₂ i j k 1 β_i β_j β_k =
        β_i • (V₂.getD i (0, 0) - V₁.getD i (0, 0)) +
        β_j • (V₂.getD j (0, 0) - V₁.getD j (0, 0)) +
        β_k • (V₂.getD k (0, 0) - V₁.getD k (0, 0)) := by
    intro i j k β_i β_j β_k _ hbj hbk hbsum
    dsimp only [freudenthalTriDisp2D]
    rw [min_eq_right (by linarith : β_k ≤ 1),
        min_eq_right (by linarith : β_j + β_k ≤ 1),
        show 1 - (β_j + β_k) = β_i by linarith,
        show β_j + β_k - β_k = β_j by ring]

  have hLatCone : ∀ (idx : Fin 3) (sgn : ℝ) (U₁ U₂ U₃ : R3),
      (idx = 0 ∨ idx = 1) → (sgn = 1 ∨ sgn = -1) →
      z_hi ≤ U₁ 2 → z_hi ≤ U₂ 2 → z_hi ≤ U₃ 2 →
      U₁ idx = sgn * R₀ → U₂ idx = sgn * R₀ → U₃ idx = sgn * R₀ →
      ∀ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₀ + w₁ + w₂ + w₃ = 1 →
        H (w₀ • v_top + w₁ • U₁ + w₂ • U₂ + w₃ • U₃) =
          w₀ • v_top + w₁ • U₁ + w₂ • U₂ + w₃ • U₃ := by
    intro idx sgn U₁ U₂ U₃ hidx hsgn hU1z hU2z hU3z hU1c hU2c hU3c
      w₀ w₁ w₂ w₃ hw₀ hw₁ hw₂ hw₃ hsum
    let y : R3 := w₀ • v_top + w₁ • U₁ + w₂ • U₂ + w₃ • U₃
    have hv_idx : |v_top idx| < R₀ / 2 := by
      rcases hidx with rfl | rfl
      · exact hv_x
      · exact hv_y
    have hy2 : y 2 = w₀ * v_top 2 + w₁ * U₁ 2 + w₂ * U₂ 2 + w₃ * U₃ 2 := rfl
    have h1z : w₁ * z_hi ≤ w₁ * U₁ 2 := mul_le_mul_of_nonneg_left hU1z hw₁
    have h2z : w₂ * z_hi ≤ w₂ * U₂ 2 := mul_le_mul_of_nonneg_left hU2z hw₂
    have h3z : w₃ * z_hi ≤ w₃ * U₃ 2 := mul_le_mul_of_nonneg_left hU3z hw₃
    have hsumz : w₀ * z_hi + w₁ * z_hi + w₂ * z_hi + w₃ * z_hi = z_hi := by
      linear_combination z_hi * hsum
    have hy2_ge_hi : z_hi ≤ y 2 := by
      have h0z : w₀ * z_hi ≤ w₀ * v_top 2 := mul_le_mul_of_nonneg_left (le_of_lt hz_top) hw₀
      linarith [hy2, h0z, h1z, h2z, h3z, hsumz]
    by_cases hv_le : v_top 2 ≤ y 2
    · exact hH_b1 y (Or.inr hv_le)
    · have hy2_lt_top : y 2 < v_top 2 := not_le.mp hv_le
      rcases eq_or_lt_of_le hy2_ge_hi with hy2_eq | hy2_gt
      · have hw0_zero : w₀ = 0 := by
          by_contra hw0_ne
          have hw0_pos : 0 < w₀ := lt_of_le_of_ne hw₀ (Ne.symm hw0_ne)
          have h0z_lt : w₀ * z_hi < w₀ * v_top 2 := mul_lt_mul_of_pos_left hz_top hw0_pos
          linarith [hy2, hy2_eq, h0z_lt, h1z, h2z, h3z, hsumz]
        have hw_sum_one : w₁ + w₂ + w₃ = 1 := by linarith
        have hy_idx : y idx = sgn * R₀ := by
          have hc : y idx = w₀ * v_top idx + w₁ * U₁ idx + w₂ * U₂ idx + w₃ * U₃ idx := rfl
          rw [hc, hU1c, hU2c, hU3c, hw0_zero]
          linear_combination sgn * R₀ * hw_sum_one
        have habs_idx : |y idx| = R₀ := by
          rw [hy_idx, abs_mul, abs_of_pos hR₀_pos]
          rcases hsgn with rfl | rfl <;> simp
        have hOutXY : ¬ (|y 0| < R₀ ∧ |y 1| < R₀) := by
          rintro ⟨h0, h1⟩
          rcases hidx with rfl | rfl <;> linarith
        change H y = y
        rw [hH_mid y (by linarith) (le_of_eq hy2_eq.symm)]
        dsimp only
        rw [hG_out 1 ⟨zero_le_one, le_rfl⟩ (y 0, y 1) hOutXY]
        simp only [add_zero, hMkEta]
      · let s : ℝ := (v_top 2 - y 2) / (v_top 2 - z_hi)
        let w_sum : ℝ := w₁ + w₂ + w₃
        have hw_sum_eq : w₀ = 1 - w_sum := by dsimp only [w_sum]; linarith
        have hden_pos : 0 < v_top 2 - z_hi := sub_pos.mpr hz_top
        have hs_pos : 0 < s := div_pos (sub_pos.mpr hy2_lt_top) hden_pos
        have hs_le_w : s ≤ w_sum := by
          have hnum_le : v_top 2 - y 2 ≤ w_sum * (v_top 2 - z_hi) := by
            have hy2' : y 2 = v_top 2 - w_sum * v_top 2 + w₁ * U₁ 2 + w₂ * U₂ 2 + w₃ * U₃ 2 := by
              rw [hy2, hw_sum_eq]; ring
            have hBase : w_sum * (v_top 2 - z_hi) =
                w_sum * v_top 2 - (w₁ * z_hi + w₂ * z_hi + w₃ * z_hi) := by
              dsimp only [w_sum]; ring
            linarith [hy2', hBase, h1z, h2z, h3z]
          exact (div_le_iff₀ hden_pos).mpr hnum_le
        let q : ℝ × ℝ := (v_top 0 + (y 0 - v_top 0) / s, v_top 1 + (y 1 - v_top 1) / s)
        let q_idx : ℝ := v_top idx + (y idx - v_top idx) / s
        have hy_diff_idx : y idx - v_top idx = w_sum * (sgn * R₀ - v_top idx) := by
          have hc : y idx = w₀ * v_top idx + w₁ * U₁ idx + w₂ * U₂ idx + w₃ * U₃ idx := rfl
          rw [hc, hU1c, hU2c, hU3c, hw_sum_eq]
          dsimp only [w_sum]
          ring
        have hρ_ge : 1 ≤ w_sum / s := (one_le_div hs_pos).mpr hs_le_w
        have hq_idx_eq : q_idx = v_top idx + (w_sum / s) * (sgn * R₀ - v_top idx) := by
          dsimp only [q_idx]
          rw [hy_diff_idx, mul_div_right_comm]
        have hq_idx_ge : R₀ ≤ |q_idx| := by
          obtain ⟨hv_lo, hv_hi⟩ := abs_lt.mp hv_idx
          rcases hsgn with rfl | rfl
          · have hpos_d : 0 ≤ 1 * R₀ - v_top idx := by linarith
            have hge : R₀ ≤ q_idx := by
              rw [hq_idx_eq]
              linarith [mul_le_mul_of_nonneg_right hρ_ge hpos_d]
            exact le_trans hge (le_abs_self _)
          · have hneg_d : 0 ≤ -((-1) * R₀ - v_top idx) := by linarith
            have hle : q_idx ≤ -R₀ := by
              have hmul := mul_le_mul_of_nonneg_right hρ_ge hneg_d
              rw [hq_idx_eq]
              linarith
            exact le_trans (by linarith) (neg_le_abs _)
        have hOutQ : ¬ (|q.1| < R₀ ∧ |q.2| < R₀) := by
          rintro ⟨hq1, hq2⟩
          rcases hidx with rfl | rfl
          · have hq_eq : q.1 = q_idx := rfl
            rw [hq_eq] at hq1; linarith
          · have hq_eq : q.2 = q_idx := rfl
            rw [hq_eq] at hq2; linarith
        change H y = y
        rw [hH_b4 y hy2_gt hy2_lt_top]
        change (let g := G 1 q; BraidClosure.mkR3 (y 0 + s * g.1) (y 1 + s * g.2) (y 2)) = y
        rw [hG_out 1 ⟨zero_le_one, le_rfl⟩ q hOutQ]
        simp only [mul_zero, add_zero, hMkEta]

  have hBaryEq : ∀ p ∈ L, ∀ w₀ w₁ w₂ w₃ : ℝ,
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₀ + w₁ + w₂ + w₃ = 1 →
      H (w₀ • p.2.1 + w₁ • p.2.2.1 + w₂ • p.2.2.2.1 + w₃ • p.2.2.2.2) =
        w₀ • p.1.1 + w₁ • p.1.2.1 + w₂ • p.1.2.2.1 + w₃ • p.1.2.2.2 := by
    intro p hp
    dsimp only [L, subslabFullPairList] at hp
    rcases List.mem_append.mp hp with hp12 | hp3
    · rcases List.mem_append.mp hp12 with hp1 | hp2
      · 
        rcases List.mem_flatMap.mp hp1 with ⟨e, he, hp_e⟩
        let a₁ := V₁.getD e.1 (0, 0)
        let b₁ := V₁.getD e.2.1 (0, 0)
        let c₁ := V₁.getD e.2.2.1 (0, 0)
        let a₂ := V₂.getD e.1 (0, 0)
        let b₂ := V₂.getD e.2.1 (0, 0)
        let c₂ := V₂.getD e.2.2.1 (0, 0)
        let A₀ := liftPt2D t₁ a₁; let B₀ := liftPt2D t₁ b₁; let C₀ := liftPt2D t₁ c₁
        let A₁ := liftPt2D t₂ a₂; let B₁ := liftPt2D t₂ b₂; let C₁ := liftPt2D t₂ c₂
        let A₁' := liftPt2D t₂ a₁; let B₁' := liftPt2D t₂ b₁; let C₁' := liftPt2D t₂ c₁
        have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
        have hT1 : ∀ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ →
            w₀ + w₁ + w₂ + w₃ = 1 →
            H (w₀ • A₀ + w₁ • B₀ + w₂ • C₀ + w₃ • C₁') =
              w₀ • A₀ + w₁ • B₀ + w₂ • C₀ + w₃ • C₁ := by
          intro w₀ w₁ w₂ w₃ hw₀ hw₁ hw₂ hw₃ hsum
          let y := w₀ • A₀ + w₁ • B₀ + w₂ • C₀ + w₃ • C₁'
          have hy2 : y 2 = t₁ + w₃ * (t₂ - t₁) := by
            change w₀ * t₁ + w₁ * t₁ + w₂ * t₁ + w₃ * t₂ = t₁ + w₃ * (t₂ - t₁)
            linear_combination t₁ * hsum
          rcases eq_or_lt_of_le hw₃ with rfl | hw₃_pos
          · have hy2_le : y 2 ≤ t₁ := by rw [hy2, zero_mul, add_zero]
            change H y = w₀ • A₀ + w₁ • B₀ + w₂ • C₀ + (0 : ℝ) • C₁
            rw [hH_b1 y (Or.inl hy2_le)]
            dsimp only [y]
            simp
          · have hlo : t₁ < y 2 := by rw [hy2]; linarith [mul_pos hw₃_pos hdt_pos]
            have hhi : y 2 ≤ t₂ := by
              rw [hy2]
              linarith [mul_le_mul_of_nonneg_right (show w₃ ≤ 1 by linarith) (le_of_lt hdt_pos)]
            have hlam_eq : (y 2 - t₁) / (t₂ - t₁) = w₃ := by
              rw [hy2, add_sub_cancel_left, mul_div_cancel_right₀ _ (ne_of_gt hdt_pos)]
            have hy_xy : (y 0, y 1) = w₀ • a₁ + w₁ • b₁ + (w₂ + w₃) • c₁ := by
              ext <;> simp only [y, A₀, B₀, C₀, C₁', liftPt2D, PiLp.add_apply, PiLp.smul_apply,
                hMk0, hMk1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              ring
            have hG_eval : G w₃ (y 0, y 1) = w₃ • (c₂ - c₁) := by
              rw [hy_xy, hG_tri w₃ ⟨le_of_lt hw₃_pos, by linarith⟩ e he w₀ w₁ (w₂ + w₃)
                hw₀ hw₁ (by linarith) (by linarith)]
              dsimp only [freudenthalTriDisp2D]
              rw [min_eq_left (by linarith : w₃ ≤ w₂ + w₃),
                  min_eq_left (by linarith : w₃ ≤ w₁ + (w₂ + w₃)),
                  sub_self, zero_smul, zero_add, zero_smul, zero_add]
            change H y = w₀ • A₀ + w₁ • B₀ + w₂ • C₀ + w₃ • C₁
            rw [hH_b2 y hlo hhi, hlam_eq]
            dsimp only
            rw [hG_eval]
            apply hR3Ext <;>
              simp only [y, A₀, B₀, C₀, C₁, C₁', liftPt2D, PiLp.add_apply, PiLp.smul_apply,
                hMk0, hMk1, hMk2, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
                smul_eq_mul] <;>
              ring
        have hT2 : ∀ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ →
            w₀ + w₁ + w₂ + w₃ = 1 →
            H (w₀ • A₀ + w₁ • B₀ + w₂ • C₁' + w₃ • B₁') =
              w₀ • A₀ + w₁ • B₀ + w₂ • C₁ + w₃ • B₁ := by
          intro w₀ w₁ w₂ w₃ hw₀ hw₁ hw₂ hw₃ hsum
          let y := w₀ • A₀ + w₁ • B₀ + w₂ • C₁' + w₃ • B₁'
          have hy2 : y 2 = t₁ + (w₂ + w₃) * (t₂ - t₁) := by
            change w₀ * t₁ + w₁ * t₁ + w₂ * t₂ + w₃ * t₂ = t₁ + (w₂ + w₃) * (t₂ - t₁)
            linear_combination t₁ * hsum
          rcases eq_or_lt_of_le (show 0 ≤ w₂ + w₃ by linarith) with hlam0 | hlam_pos
          · have hw₂0 : w₂ = 0 := by linarith
            have hw₃0 : w₃ = 0 := by linarith
            have hy2_le : y 2 ≤ t₁ := by rw [hy2, ← hlam0, zero_mul, add_zero]
            change H y = w₀ • A₀ + w₁ • B₀ + w₂ • C₁ + w₃ • B₁
            rw [hH_b1 y (Or.inl hy2_le)]
            dsimp only [y]
            rw [hw₂0, hw₃0]
            simp
          · have hlo : t₁ < y 2 := by rw [hy2]; linarith [mul_pos hlam_pos hdt_pos]
            have hhi : y 2 ≤ t₂ := by
              rw [hy2]
              linarith [mul_le_mul_of_nonneg_right (show w₂ + w₃ ≤ 1 by linarith) (le_of_lt hdt_pos)]
            have hlam_eq : (y 2 - t₁) / (t₂ - t₁) = w₂ + w₃ := by
              rw [hy2, add_sub_cancel_left, mul_div_cancel_right₀ _ (ne_of_gt hdt_pos)]
            have hy_xy : (y 0, y 1) = w₀ • a₁ + (w₁ + w₃) • b₁ + w₂ • c₁ := by
              ext <;> simp only [y, A₀, B₀, B₁', C₁', liftPt2D, PiLp.add_apply, PiLp.smul_apply,
                hMk0, hMk1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              ring
            have hG_eval : G (w₂ + w₃) (y 0, y 1) = w₃ • (b₂ - b₁) + w₂ • (c₂ - c₁) := by
              rw [hy_xy, hG_tri (w₂ + w₃) ⟨le_of_lt hlam_pos, by linarith⟩ e he
                w₀ (w₁ + w₃) w₂ hw₀ (by linarith) hw₂ (by linarith)]
              dsimp only [freudenthalTriDisp2D]
              rw [min_eq_right (by linarith : w₂ ≤ w₂ + w₃),
                  min_eq_left (by linarith : w₂ + w₃ ≤ (w₁ + w₃) + w₂),
                  sub_self, zero_smul, zero_add, add_sub_cancel_left]
            change H y = w₀ • A₀ + w₁ • B₀ + w₂ • C₁ + w₃ • B₁
            rw [hH_b2 y hlo hhi, hlam_eq]
            dsimp only
            rw [hG_eval]
            apply hR3Ext <;>
              simp only [y, A₀, B₀, B₁, C₁, B₁', C₁', liftPt2D, PiLp.add_apply, PiLp.smul_apply,
                hMk0, hMk1, hMk2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
              ring
        have hT3 : ∀ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ →
            w₀ + w₁ + w₂ + w₃ = 1 →
            H (w₀ • A₀ + w₁ • A₁' + w₂ • B₁' + w₃ • C₁') =
              w₀ • A₀ + w₁ • A₁ + w₂ • B₁ + w₃ • C₁ := by
          intro w₀ w₁ w₂ w₃ hw₀ hw₁ hw₂ hw₃ hsum
          let y := w₀ • A₀ + w₁ • A₁' + w₂ • B₁' + w₃ • C₁'
          have hy2 : y 2 = t₁ + (w₁ + w₂ + w₃) * (t₂ - t₁) := by
            change w₀ * t₁ + w₁ * t₂ + w₂ * t₂ + w₃ * t₂ = t₁ + (w₁ + w₂ + w₃) * (t₂ - t₁)
            linear_combination t₁ * hsum
          rcases eq_or_lt_of_le (show 0 ≤ w₁ + w₂ + w₃ by linarith) with hlam0 | hlam_pos
          · have hw₁0 : w₁ = 0 := by linarith
            have hw₂0 : w₂ = 0 := by linarith
            have hw₃0 : w₃ = 0 := by linarith
            have hy2_le : y 2 ≤ t₁ := by rw [hy2, ← hlam0, zero_mul, add_zero]
            change H y = w₀ • A₀ + w₁ • A₁ + w₂ • B₁ + w₃ • C₁
            rw [hH_b1 y (Or.inl hy2_le)]
            dsimp only [y]
            rw [hw₁0, hw₂0, hw₃0]
            simp
          · have hlo : t₁ < y 2 := by rw [hy2]; linarith [mul_pos hlam_pos hdt_pos]
            have hhi : y 2 ≤ t₂ := by
              rw [hy2]
              linarith [mul_le_mul_of_nonneg_right (show w₁ + w₂ + w₃ ≤ 1 by linarith) (le_of_lt hdt_pos)]
            have hlam_eq : (y 2 - t₁) / (t₂ - t₁) = w₁ + w₂ + w₃ := by
              rw [hy2, add_sub_cancel_left, mul_div_cancel_right₀ _ (ne_of_gt hdt_pos)]
            have hy_xy : (y 0, y 1) = (w₀ + w₁) • a₁ + w₂ • b₁ + w₃ • c₁ := by
              ext <;> simp only [y, A₀, A₁', B₁', C₁', liftPt2D, PiLp.add_apply, PiLp.smul_apply,
                hMk0, hMk1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              ring
            have hG_eval : G (w₁ + w₂ + w₃) (y 0, y 1) =
                w₁ • (a₂ - a₁) + w₂ • (b₂ - b₁) + w₃ • (c₂ - c₁) := by
              rw [hy_xy, hG_tri (w₁ + w₂ + w₃) ⟨le_of_lt hlam_pos, by linarith⟩ e he
                (w₀ + w₁) w₂ w₃ (by linarith) hw₂ hw₃ (by linarith)]
              dsimp only [freudenthalTriDisp2D]
              rw [min_eq_right (by linarith : w₃ ≤ w₁ + w₂ + w₃),
                  min_eq_right (by linarith : w₂ + w₃ ≤ w₁ + w₂ + w₃),
                  add_sub_cancel_right, show w₁ + w₂ + w₃ - (w₂ + w₃) = w₁ by ring]
            change H y = w₀ • A₀ + w₁ • A₁ + w₂ • B₁ + w₃ • C₁
            rw [hH_b2 y hlo hhi, hlam_eq]
            dsimp only
            rw [hG_eval]
            apply hR3Ext <;>
              simp only [y, A₀, A₁, B₁, C₁, A₁', B₁', C₁', liftPt2D, PiLp.add_apply, PiLp.smul_apply,
                hMk0, hMk1, hMk2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
              ring
        by_cases hpos : 0 < e.2.2.2
        · simp only [hpos, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp_e
          rcases hp_e with rfl | rfl | rfl
          · exact hT1
          · exact hT2
          · exact hT3
        · simp only [hpos, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp_e
          rcases hp_e with rfl | rfl | rfl
          · exact hSwap34 A₀ B₀ C₀ C₁ A₀ B₀ C₀ C₁' hT1
          · exact hSwap34 A₀ B₀ C₁ B₁ A₀ B₀ C₁' B₁' hT2
          · exact hSwap34 A₀ A₁ B₁ C₁ A₀ A₁' B₁' C₁' hT3
      · 
        by_cases hlt : t₂ < z_hi
        · simp only [decide_eq_true_eq, hlt, ↓reduceIte] at hp2
          rcases List.mem_flatMap.mp hp2 with ⟨e, he, hp_e⟩
          let a₁ := V₁.getD e.1 (0, 0)
          let b₁ := V₁.getD e.2.1 (0, 0)
          let c₁ := V₁.getD e.2.2.1 (0, 0)
          let a₂ := V₂.getD e.1 (0, 0)
          let b₂ := V₂.getD e.2.1 (0, 0)
          let c₂ := V₂.getD e.2.2.1 (0, 0)
          let A₀ := liftPt2D t₂ a₂; let B₀ := liftPt2D t₂ b₂; let C₀ := liftPt2D t₂ c₂
          let A₁ := liftPt2D z_hi a₂; let B₁ := liftPt2D z_hi b₂; let C₁ := liftPt2D z_hi c₂
          let A₀' := liftPt2D t₂ a₁; let B₀' := liftPt2D t₂ b₁; let C₀' := liftPt2D t₂ c₁
          let A₁' := liftPt2D z_hi a₁; let B₁' := liftPt2D z_hi b₁; let C₁' := liftPt2D z_hi c₁
          have hL2T1 : ∀ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ →
              w₀ + w₁ + w₂ + w₃ = 1 →
              H (w₀ • A₀' + w₁ • B₀' + w₂ • C₀' + w₃ • C₁') =
                w₀ • A₀ + w₁ • B₀ + w₂ • C₀ + w₃ • C₁ := by
            intro w₀ w₁ w₂ w₃ hw₀ hw₁ hw₂ hw₃ hsum
            let y := w₀ • A₀' + w₁ • B₀' + w₂ • C₀' + w₃ • C₁'
            have hy2 : y 2 = (w₀ + w₁ + w₂) * t₂ + w₃ * z_hi := by
              change w₀ * t₂ + w₁ * t₂ + w₂ * t₂ + w₃ * z_hi = (w₀ + w₁ + w₂) * t₂ + w₃ * z_hi
              ring
            obtain ⟨hlo2, hhi2⟩ := hConvIcc (le_of_lt hlt)
              (by linarith : 0 ≤ w₀ + w₁ + w₂) hw₃ (by linarith)
            have hy_xy : (y 0, y 1) = w₀ • a₁ + w₁ • b₁ + (w₂ + w₃) • c₁ := by
              ext <;> simp only [y, A₀', B₀', C₀', C₁', liftPt2D, PiLp.add_apply, PiLp.smul_apply,
                hMk0, hMk1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              ring
            change H y = w₀ • A₀ + w₁ • B₀ + w₂ • C₀ + w₃ • C₁
            rw [hH_mid y (by rwa [hy2]) (by rwa [hy2])]
            dsimp only
            rw [hy_xy, hG_tri 1 ⟨zero_le_one, le_rfl⟩ e he w₀ w₁ (w₂ + w₃)
              hw₀ hw₁ (by linarith) (by linarith),
              hDisp1 e.1 e.2.1 e.2.2.1 w₀ w₁ (w₂ + w₃) hw₀ hw₁ (by linarith) (by linarith)]
            apply hR3Ext <;>
              simp only [y, a₁, b₁, c₁, a₂, b₂, c₂, A₀, B₀, C₀, C₁, A₀', B₀', C₀', C₁',
                liftPt2D, PiLp.add_apply, PiLp.smul_apply, hMk0, hMk1, hMk2,
                Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
              ring
          have hL2T2 : ∀ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ →
              w₀ + w₁ + w₂ + w₃ = 1 →
              H (w₀ • A₀' + w₁ • B₀' + w₂ • C₁' + w₃ • B₁') =
                w₀ • A₀ + w₁ • B₀ + w₂ • C₁ + w₃ • B₁ := by
            intro w₀ w₁ w₂ w₃ hw₀ hw₁ hw₂ hw₃ hsum
            let y := w₀ • A₀' + w₁ • B₀' + w₂ • C₁' + w₃ • B₁'
            have hy2 : y 2 = (w₀ + w₁) * t₂ + (w₂ + w₃) * z_hi := by
              change w₀ * t₂ + w₁ * t₂ + w₂ * z_hi + w₃ * z_hi = (w₀ + w₁) * t₂ + (w₂ + w₃) * z_hi
              ring
            obtain ⟨hlo2, hhi2⟩ := hConvIcc (le_of_lt hlt)
              (by linarith : 0 ≤ w₀ + w₁) (by linarith : 0 ≤ w₂ + w₃) (by linarith)
            have hy_xy : (y 0, y 1) = w₀ • a₁ + (w₁ + w₃) • b₁ + w₂ • c₁ := by
              ext <;> simp only [y, A₀', B₀', B₁', C₁', liftPt2D, PiLp.add_apply, PiLp.smul_apply,
                hMk0, hMk1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              ring
            change H y = w₀ • A₀ + w₁ • B₀ + w₂ • C₁ + w₃ • B₁
            rw [hH_mid y (by rwa [hy2]) (by rwa [hy2])]
            dsimp only
            rw [hy_xy, hG_tri 1 ⟨zero_le_one, le_rfl⟩ e he w₀ (w₁ + w₃) w₂
              hw₀ (by linarith) hw₂ (by linarith),
              hDisp1 e.1 e.2.1 e.2.2.1 w₀ (w₁ + w₃) w₂ hw₀ (by linarith) hw₂ (by linarith)]
            apply hR3Ext <;>
              simp only [y, a₁, b₁, c₁, a₂, b₂, c₂, A₀, B₀, B₁, C₁, A₀', B₀', B₁', C₁',
                liftPt2D, PiLp.add_apply, PiLp.smul_apply, hMk0, hMk1, hMk2,
                Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
              ring
          have hL2T3 : ∀ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ →
              w₀ + w₁ + w₂ + w₃ = 1 →
              H (w₀ • A₀' + w₁ • A₁' + w₂ • B₁' + w₃ • C₁') =
                w₀ • A₀ + w₁ • A₁ + w₂ • B₁ + w₃ • C₁ := by
            intro w₀ w₁ w₂ w₃ hw₀ hw₁ hw₂ hw₃ hsum
            let y := w₀ • A₀' + w₁ • A₁' + w₂ • B₁' + w₃ • C₁'
            have hy2 : y 2 = w₀ * t₂ + (w₁ + w₂ + w₃) * z_hi := by
              change w₀ * t₂ + w₁ * z_hi + w₂ * z_hi + w₃ * z_hi = w₀ * t₂ + (w₁ + w₂ + w₃) * z_hi
              ring
            obtain ⟨hlo2, hhi2⟩ := hConvIcc (le_of_lt hlt)
              hw₀ (by linarith : 0 ≤ w₁ + w₂ + w₃) (by linarith)
            have hy_xy : (y 0, y 1) = (w₀ + w₁) • a₁ + w₂ • b₁ + w₃ • c₁ := by
              ext <;> simp only [y, A₀', A₁', B₁', C₁', liftPt2D, PiLp.add_apply, PiLp.smul_apply,
                hMk0, hMk1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
              ring
            change H y = w₀ • A₀ + w₁ • A₁ + w₂ • B₁ + w₃ • C₁
            rw [hH_mid y (by rwa [hy2]) (by rwa [hy2])]
            dsimp only
            rw [hy_xy, hG_tri 1 ⟨zero_le_one, le_rfl⟩ e he (w₀ + w₁) w₂ w₃
              (by linarith) hw₂ hw₃ (by linarith),
              hDisp1 e.1 e.2.1 e.2.2.1 (w₀ + w₁) w₂ w₃ (by linarith) hw₂ hw₃ (by linarith)]
            apply hR3Ext <;>
              simp only [y, a₁, b₁, c₁, a₂, b₂, c₂, A₀, A₁, B₁, C₁, A₀', A₁', B₁', C₁',
                liftPt2D, PiLp.add_apply, PiLp.smul_apply, hMk0, hMk1, hMk2,
                Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
              ring
          by_cases hpos : 0 < e.2.2.2
          · simp only [hpos, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp_e
            rcases hp_e with rfl | rfl | rfl
            · exact hL2T1
            · exact hL2T2
            · exact hL2T3
          · simp only [hpos, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp_e
            rcases hp_e with rfl | rfl | rfl
            · exact hSwap34 A₀ B₀ C₀ C₁ A₀' B₀' C₀' C₁' hL2T1
            · exact hSwap34 A₀ B₀ C₁ B₁ A₀' B₀' C₁' B₁' hL2T2
            · exact hSwap34 A₀ A₁ B₁ C₁ A₀' A₁' B₁' C₁' hL2T3
        · simp only [decide_eq_true_eq, hlt, ↓reduceIte, List.not_mem_nil] at hp2
    · 
      dsimp only [coneLayerPairList] at hp3
      rcases List.mem_append.mp hp3 with hp_bot | hp_bdry
      · 
        rcases List.mem_map.mp hp_bot with ⟨e, he, rfl⟩
        intro w₀ w₁ w₂ w₃ hw₀ hw₁ hw₂ hw₃ hsum
        let d := idxTri2D V₂ e
        let t := idxTri2D V₁ e
        let y := w₀ • v_top + w₁ • liftPt2D z_hi t.1 +
          w₂ • liftPt2D z_hi t.2.2 + w₃ • liftPt2D z_hi t.2.1
        let s_w : ℝ := w₁ + w₂ + w₃
        have hs_w_nn : 0 ≤ s_w := by dsimp only [s_w]; linarith
        have hs_w_le : s_w ≤ 1 := by dsimp only [s_w]; linarith
        have hy2 : y 2 = v_top 2 - s_w * (v_top 2 - z_hi) := by
          change w₀ * v_top 2 + w₁ * z_hi + w₂ * z_hi + w₃ * z_hi =
            v_top 2 - (w₁ + w₂ + w₃) * (v_top 2 - z_hi)
          linear_combination v_top 2 * hsum
        rcases eq_or_lt_of_le hs_w_nn with hs0 | hs_pos
        · have hs0' : w₁ + w₂ + w₃ = 0 := by dsimp only [s_w] at hs0; linarith
          have hw₁0 : w₁ = 0 := by linarith
          have hw₂0 : w₂ = 0 := by linarith
          have hw₃0 : w₃ = 0 := by linarith
          have hy2_ge : v_top 2 ≤ y 2 := by rw [hy2, ← hs0, zero_mul, sub_zero]
          change H y = w₀ • v_top + w₁ • liftPt2D z_hi d.1 +
            w₂ • liftPt2D z_hi d.2.2 + w₃ • liftPt2D z_hi d.2.1
          rw [hH_b1 y (Or.inr hy2_ge)]
          dsimp only [y]
          rw [hw₁0, hw₂0, hw₃0]
          simp
        · have hs_ne : s_w ≠ 0 := ne_of_gt hs_pos
          let q_w : ℝ × ℝ := (w₁ / s_w) • t.1 + (w₂ / s_w) • t.2.2 + (w₃ / s_w) • t.2.1
          have hβ1 : 0 ≤ w₁ / s_w := div_nonneg hw₁ (le_of_lt hs_pos)
          have hβ2 : 0 ≤ w₂ / s_w := div_nonneg hw₂ (le_of_lt hs_pos)
          have hβ3 : 0 ≤ w₃ / s_w := div_nonneg hw₃ (le_of_lt hs_pos)
          have hG_qw : s_w • G 1 q_w =
              w₁ • (d.1 - t.1) + w₂ • (d.2.2 - t.2.2) + w₃ • (d.2.1 - t.2.1) := by
            rcases hσ e he with hse | hse
            · have ht_eq : t = (V₁.getD e.1 (0, 0), V₁.getD e.2.1 (0, 0), V₁.getD e.2.2.1 (0, 0)) := by
                simp only [t, idxTri2D, hse, show (0 : ℤ) < 1 by decide, ↓reduceIte]
              have hd_eq : d = (V₂.getD e.1 (0, 0), V₂.getD e.2.1 (0, 0), V₂.getD e.2.2.1 (0, 0)) := by
                simp only [d, idxTri2D, hse, show (0 : ℤ) < 1 by decide, ↓reduceIte]
              have hqw_reord : q_w =
                  (w₁ / s_w) • V₁.getD e.1 (0, 0) +
                  (w₃ / s_w) • V₁.getD e.2.1 (0, 0) +
                  (w₂ / s_w) • V₁.getD e.2.2.1 (0, 0) := by
                dsimp only [q_w]; rw [ht_eq]; abel
              have hβsum : w₁ / s_w + w₃ / s_w + w₂ / s_w = 1 := by
                rw [← add_div, ← add_div, show w₁ + w₃ + w₂ = s_w by dsimp only [s_w]; ring,
                    div_self hs_ne]
              rw [hqw_reord, hG_tri 1 ⟨zero_le_one, le_rfl⟩ e he
                (w₁ / s_w) (w₃ / s_w) (w₂ / s_w) hβ1 hβ3 hβ2 hβsum,
                hDisp1 e.1 e.2.1 e.2.2.1 (w₁ / s_w) (w₃ / s_w) (w₂ / s_w) hβ1 hβ3 hβ2 hβsum,
                ht_eq, hd_eq]
              simp only [smul_add, smul_smul, mul_div_cancel₀ _ hs_ne]
              abel
            · have ht_eq : t = (V₁.getD e.1 (0, 0), V₁.getD e.2.2.1 (0, 0), V₁.getD e.2.1 (0, 0)) := by
                simp only [t, idxTri2D, hse, show ¬ (0 : ℤ) < -1 by decide, ↓reduceIte]
              have hd_eq : d = (V₂.getD e.1 (0, 0), V₂.getD e.2.2.1 (0, 0), V₂.getD e.2.1 (0, 0)) := by
                simp only [d, idxTri2D, hse, show ¬ (0 : ℤ) < -1 by decide, ↓reduceIte]
              have hqw_reord : q_w =
                  (w₁ / s_w) • V₁.getD e.1 (0, 0) +
                  (w₂ / s_w) • V₁.getD e.2.1 (0, 0) +
                  (w₃ / s_w) • V₁.getD e.2.2.1 (0, 0) := by
                dsimp only [q_w]; rw [ht_eq]
              have hβsum : w₁ / s_w + w₂ / s_w + w₃ / s_w = 1 := by
                rw [← add_div, ← add_div, div_self hs_ne]
              rw [hqw_reord, hG_tri 1 ⟨zero_le_one, le_rfl⟩ e he
                (w₁ / s_w) (w₂ / s_w) (w₃ / s_w) hβ1 hβ2 hβ3 hβsum,
                hDisp1 e.1 e.2.1 e.2.2.1 (w₁ / s_w) (w₂ / s_w) (w₃ / s_w) hβ1 hβ2 hβ3 hβsum,
                ht_eq, hd_eq]
              simp only [smul_add, smul_smul, mul_div_cancel₀ _ hs_ne]
          rcases eq_or_lt_of_le hs_w_le with hs1 | hs_lt
          · have hw₀0 : w₀ = 0 := by dsimp only [s_w] at hs1; linarith
            have hy2_hi : y 2 = z_hi := by rw [hy2, hs1]; ring
            have hy_xy : (y 0, y 1) = q_w := by
              ext <;> simp only [y, q_w, hs1, div_one, hw₀0, zero_smul, zero_add,
                liftPt2D, PiLp.add_apply, PiLp.smul_apply, hMk0, hMk1,
                Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            have hG1 : G 1 q_w =
                w₁ • (d.1 - t.1) + w₂ • (d.2.2 - t.2.2) + w₃ • (d.2.1 - t.2.1) := by
              simpa only [hs1, one_smul] using hG_qw
            change H y = w₀ • v_top + w₁ • liftPt2D z_hi d.1 +
              w₂ • liftPt2D z_hi d.2.2 + w₃ • liftPt2D z_hi d.2.1
            rw [hH_mid y (by linarith) (le_of_eq hy2_hi)]
            dsimp only
            rw [hy_xy, hG1]
            apply hR3Ext <;>
              simp only [y, hw₀0, liftPt2D, PiLp.add_apply, PiLp.smul_apply, hMk0, hMk1, hMk2,
                Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
              ring
          · have hden_pos : 0 < v_top 2 - z_hi := sub_pos.mpr hz_top
            have hy2_gt : z_hi < y 2 := by
              rw [hy2]
              linarith [mul_lt_mul_of_pos_right hs_lt hden_pos]
            have hy2_lt : y 2 < v_top 2 := by
              rw [hy2]
              linarith [mul_pos hs_pos hden_pos]
            have hs_eq : (v_top 2 - y 2) / (v_top 2 - z_hi) = s_w := by
              rw [hy2]
              field_simp [ne_of_gt hden_pos]
              ring
            have hq_eq : (v_top 0 + (y 0 - v_top 0) / s_w,
                          v_top 1 + (y 1 - v_top 1) / s_w) = q_w := by
              have hw₀_eq : w₀ = 1 - s_w := by dsimp only [s_w]; linarith
              ext <;> simp only [y, q_w, hw₀_eq, liftPt2D, PiLp.add_apply, PiLp.smul_apply,
                hMk0, hMk1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul] <;>
              (field_simp [hs_ne]; ring)
            change H y = w₀ • v_top + w₁ • liftPt2D z_hi d.1 +
              w₂ • liftPt2D z_hi d.2.2 + w₃ • liftPt2D z_hi d.2.1
            rw [hH_b4 y hy2_gt hy2_lt]
            simp only [hs_eq, hq_eq]
            have hG_fst : s_w * (G 1 q_w).1 =
                w₁ * (d.1.1 - t.1.1) + w₂ * (d.2.2.1 - t.2.2.1) + w₃ * (d.2.1.1 - t.2.1.1) := by
              simpa only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul] using
                congrArg Prod.fst hG_qw
            have hG_snd : s_w * (G 1 q_w).2 =
                w₁ * (d.1.2 - t.1.2) + w₂ * (d.2.2.2 - t.2.2.2) + w₃ * (d.2.1.2 - t.2.1.2) := by
              simpa only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul] using
                congrArg Prod.snd hG_qw
            rw [hG_fst, hG_snd]
            apply hR3Ext <;>
              simp only [y, liftPt2D, PiLp.add_apply, PiLp.smul_apply, hMk0, hMk1, hMk2,
                smul_eq_mul] <;>
              ring
      · 
        rcases List.mem_map.mp hp_bdry with ⟨cT, hcT, rfl⟩
        have hTopCone : ∀ (U₁ U₂ U₃ : R3),
            U₁ 2 = v_top 2 + 1 → U₂ 2 = v_top 2 + 1 → U₃ 2 = v_top 2 + 1 →
            ∀ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₀ + w₁ + w₂ + w₃ = 1 →
              H (w₀ • v_top + w₁ • U₁ + w₂ • U₂ + w₃ • U₃) =
                w₀ • v_top + w₁ • U₁ + w₂ • U₂ + w₃ • U₃ := by
          intro U₁ U₂ U₃ h1 h2 h3 w₀ w₁ w₂ w₃ _ hw₁ hw₂ hw₃ hsum
          apply hH_b1
          right
          change v_top 2 ≤ w₀ * v_top 2 + w₁ * U₁ 2 + w₂ * U₂ 2 + w₃ * U₃ 2
          rw [h1, h2, h3]
          have hId : w₀ * v_top 2 + w₁ * (v_top 2 + 1) + w₂ * (v_top 2 + 1) +
              w₃ * (v_top 2 + 1) = v_top 2 + w₁ + w₂ + w₃ := by
            linear_combination v_top 2 * hsum
          rw [hId]
          linarith
        dsimp only [coneBdryTets3D] at hcT
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcT
        have hz_le_top : z_hi ≤ v_top 2 + 1 := by linarith
        rcases hcT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hTopCone _ _ _ rfl rfl rfl
        · exact hTopCone _ _ _ rfl rfl rfl
        · exact hLatCone 1 (-1) _ _ _ (Or.inr rfl) (Or.inr rfl) le_rfl le_rfl hz_le_top
            (by simp [hMk1]) (by simp [hMk1]) (by simp [hMk1])
        · exact hLatCone 1 (-1) _ _ _ (Or.inr rfl) (Or.inr rfl) le_rfl hz_le_top hz_le_top
            (by simp [hMk1]) (by simp [hMk1]) (by simp [hMk1])
        · exact hLatCone 1 1 _ _ _ (Or.inr rfl) (Or.inl rfl) le_rfl le_rfl hz_le_top
            (by simp [hMk1]) (by simp [hMk1]) (by simp [hMk1])
        · exact hLatCone 1 1 _ _ _ (Or.inr rfl) (Or.inl rfl) le_rfl hz_le_top hz_le_top
            (by simp [hMk1]) (by simp [hMk1]) (by simp [hMk1])
        · exact hLatCone 0 (-1) _ _ _ (Or.inl rfl) (Or.inr rfl) le_rfl le_rfl hz_le_top
            (by simp [hMk0]) (by simp [hMk0]) (by simp [hMk0])
        · exact hLatCone 0 (-1) _ _ _ (Or.inl rfl) (Or.inr rfl) le_rfl le_rfl hz_le_top
            (by simp [hMk0]) (by simp [hMk0]) (by simp [hMk0])
        · exact hLatCone 0 (-1) _ _ _ (Or.inl rfl) (Or.inr rfl) le_rfl hz_le_top hz_le_top
            (by simp [hMk0]) (by simp [hMk0]) (by simp [hMk0])
        · exact hLatCone 0 1 _ _ _ (Or.inl rfl) (Or.inl rfl) le_rfl le_rfl hz_le_top
            (by simp [hMk0]) (by simp [hMk0]) (by simp [hMk0])
        · exact hLatCone 0 1 _ _ _ (Or.inl rfl) (Or.inl rfl) le_rfl le_rfl hz_le_top
            (by simp [hMk0]) (by simp [hMk0]) (by simp [hMk0])
        · exact hLatCone 0 1 _ _ _ (Or.inl rfl) (Or.inl rfl) le_rfl hz_le_top hz_le_top
            (by simp [hMk0]) (by simp [hMk0]) (by simp [hMk0])

  have hCellEq : ∀ p ∈ L, ∀ y ∈ polyCellSet (tetCell p.2),
      H y = tetAffineMap p.2 p.1 y := by
    intro p hp y hy
    obtain ⟨h1, h2⟩ := hDet_all p hp
    obtain ⟨hHull, _, _, hVerts, _⟩ := hTetProps p.2 p.1 h2 h1
    rw [hHull] at hy
    obtain ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hsum, rfl⟩ := hConv4 p.2 y hy
    rw [hAff4 (tetAffineMap p.2 p.1) p.2 p.1 hVerts w₀ w₁ w₂ w₃ hsum]
    exact hBaryEq p hp w₀ w₁ w₂ w₃ hw₀ hw₁ hw₂ hw₃ hsum

  
  
  
  let ψ : ℝ → ℝ × ℝ → ℝ × ℝ := fun z p =>
    if @decide (z ≤ t₁ ∨ v_top 2 ≤ z) (Classical.propDecidable _) then p
    else if @decide (z ≤ t₂) (Classical.propDecidable _) then
      p + G ((z - t₁) / (t₂ - t₁)) p
    else if @decide (z ≤ z_hi) (Classical.propDecidable _) then
      p + G 1 p
    else
      let s := (v_top 2 - z) / (v_top 2 - z_hi)
      let q := (v_top 0 + (p.1 - v_top 0) / s, v_top 1 + (p.2 - v_top 1) / s)
      let g := G 1 q
      (p.1 + s * g.1, p.2 + s * g.2)

  have hH_ψ : ∀ y : R3,
      H y = BraidClosure.mkR3 (ψ (y 2) (y 0, y 1)).1 (ψ (y 2) (y 0, y 1)).2 (y 2) := by
    intro y
    dsimp only [H, subslabLevelInvMap, ψ]
    split_ifs
    · exact (hMkEta y).symm
    · rfl
    · rfl
    · rfl

  have hBij_ψ : ∀ z : ℝ, Function.Bijective (ψ z) := by
    intro z
    dsimp only [ψ]
    split_ifs with hc1 hc2 hc3
    · exact Function.bijective_id
    · simp only [decide_eq_true_eq] at hc1 hc2
      rcases not_or.mp hc1 with ⟨hgt1_raw, _⟩
      have hgt1 : t₁ < z := not_le.mp hgt1_raw
      have hlam : (z - t₁) / (t₂ - t₁) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
      exact hG_bij _ hlam
    · exact hG_bij 1 ⟨zero_le_one, le_rfl⟩
    · simp only [decide_eq_true_eq] at hc1 hc3
      rcases not_or.mp hc1 with ⟨_, hlt_top_raw⟩
      have hlt_top : z < v_top 2 := not_le.mp hlt_top_raw
      have hgt_hi : z_hi < z := not_le.mp hc3
      let s : ℝ := (v_top 2 - z) / (v_top 2 - z_hi)
      have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      let τ_inv : ℝ × ℝ → ℝ × ℝ := fun p =>
        (v_top 0 + (p.1 - v_top 0) / s, v_top 1 + (p.2 - v_top 1) / s)
      let τ : ℝ × ℝ → ℝ × ℝ := fun q =>
        (v_top 0 + s * (q.1 - v_top 0), v_top 1 + s * (q.2 - v_top 1))
      have hL_τ : Function.LeftInverse τ_inv τ := by
        intro q
        dsimp only [τ_inv, τ]
        ext <;> (field_simp [hs_ne]; ring)
      have hR_τ : Function.RightInverse τ_inv τ := by
        intro p
        dsimp only [τ_inv, τ]
        ext <;> (field_simp [hs_ne]; ring)
      have hBij_τ : Function.Bijective τ := ⟨hL_τ.injective, hR_τ.surjective⟩
      have hBij_τinv : Function.Bijective τ_inv := ⟨hR_τ.injective, hL_τ.surjective⟩
      have hCompEq :
          (fun p : ℝ × ℝ =>
            let q := (v_top 0 + (p.1 - v_top 0) / s, v_top 1 + (p.2 - v_top 1) / s)
            let g := G 1 q
            (p.1 + s * g.1, p.2 + s * g.2)) =
          τ ∘ (fun q => q + G 1 q) ∘ τ_inv := by
        funext p
        dsimp only [Function.comp_apply, τ, τ_inv]
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> (field_simp [hs_ne]; ring)
      rw [hCompEq]
      exact hBij_τ.comp ((hG_bij 1 ⟨zero_le_one, le_rfl⟩).comp hBij_τinv)

  have hBij_H : Function.Bijective H := by
    refine ⟨?_, ?_⟩
    · intro y₁ y₂ hEq
      rw [hH_ψ y₁, hH_ψ y₂, hMkEqIff] at hEq
      obtain ⟨h0, h1, h2⟩ := hEq
      have hψ_eq : ψ (y₁ 2) (y₁ 0, y₁ 1) = ψ (y₁ 2) (y₂ 0, y₂ 1) := by
        rw [h2] at h0 h1 ⊢
        exact Prod.ext h0 h1
      have hp_eq := (hBij_ψ (y₁ 2)).1 hψ_eq
      exact hR3Ext y₁ y₂ (congrArg Prod.fst hp_eq) (congrArg Prod.snd hp_eq) h2
    · intro x
      obtain ⟨p, hp⟩ := (hBij_ψ (x 2)).2 (x 0, x 1)
      refine ⟨BraidClosure.mkR3 p.1 p.2 (x 2), ?_⟩
      rw [hH_ψ, hMk0, hMk1, hMk2, Prod.mk.eta, hp]
      exact hMkEta x

  have hOut_H : ∀ y : R3, y ∉ openBox3D R₀ t₁ (v_top 2 + 1) → H y = y := by
    intro y hy_out
    by_cases hc1 : y 2 ≤ t₁ ∨ v_top 2 ≤ y 2
    · exact hH_b1 y hc1
    · rcases not_or.mp hc1 with ⟨hgt1_raw, hlt_top_raw⟩
      have hgt1 : t₁ < y 2 := not_le.mp hgt1_raw
      have hlt_top : y 2 < v_top 2 := not_le.mp hlt_top_raw
      have hOutXY : ¬ (|y 0| < R₀ ∧ |y 1| < R₀) := by
        rintro ⟨hx0, hx1⟩
        exact hy_out ⟨hx0, hx1, hgt1, by linarith⟩
      by_cases hc2 : y 2 ≤ t₂
      · rw [hH_b2 y hgt1 hc2]
        have hlam : (y 2 - t₁) / (t₂ - t₁) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        dsimp only
        rw [hG_out _ hlam (y 0, y 1) hOutXY]
        simp only [add_zero, hMkEta]
      · by_cases hc3 : y 2 ≤ z_hi
        · rw [hH_mid y (le_of_lt (not_le.mp hc2)) hc3]
          dsimp only
          rw [hG_out 1 ⟨zero_le_one, le_rfl⟩ (y 0, y 1) hOutXY]
          simp only [add_zero, hMkEta]
        · have hy2_gt : z_hi < y 2 := not_le.mp hc3
          rw [hH_b4 y hy2_gt hlt_top]
          let s : ℝ := (v_top 2 - y 2) / (v_top 2 - z_hi)
          have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
          have hs_lt1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have h1s_pos : 0 < 1 - s := by linarith
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          let q : ℝ × ℝ := (v_top 0 + (y 0 - v_top 0) / s, v_top 1 + (y 1 - v_top 1) / s)
          have hOutQ : ¬ (|q.1| < R₀ ∧ |q.2| < R₀) := by
            rintro ⟨hq1, hq2⟩
            have hy0_eq : y 0 = (1 - s) * v_top 0 + s * q.1 := by
              dsimp only [q]; field_simp [hs_ne]; ring
            have hy1_eq : y 1 = (1 - s) * v_top 1 + s * q.2 := by
              dsimp only [q]; field_simp [hs_ne]; ring
            have hy0_lt : |y 0| < R₀ := by
              rw [hy0_eq]
              calc |(1 - s) * v_top 0 + s * q.1|
                  ≤ |(1 - s) * v_top 0| + |s * q.1| := abs_add_le _ _
                _ = (1 - s) * |v_top 0| + s * |q.1| := by
                    rw [abs_mul, abs_mul, abs_of_pos h1s_pos, abs_of_pos hs_pos]
                _ < (1 - s) * R₀ + s * R₀ :=
                    add_lt_add (mul_lt_mul_of_pos_left (by linarith) h1s_pos)
                      (mul_lt_mul_of_pos_left hq1 hs_pos)
                _ = R₀ := by ring
            have hy1_lt : |y 1| < R₀ := by
              rw [hy1_eq]
              calc |(1 - s) * v_top 1 + s * q.2|
                  ≤ |(1 - s) * v_top 1| + |s * q.2| := abs_add_le _ _
                _ = (1 - s) * |v_top 1| + s * |q.2| := by
                    rw [abs_mul, abs_mul, abs_of_pos h1s_pos, abs_of_pos hs_pos]
                _ < (1 - s) * R₀ + s * R₀ :=
                    add_lt_add (mul_lt_mul_of_pos_left (by linarith) h1s_pos)
                      (mul_lt_mul_of_pos_left hq2 hs_pos)
                _ = R₀ := by ring
            exact hOutXY ⟨hy0_lt, hy1_lt⟩
          change (let g := G 1 q; BraidClosure.mkR3 (y 0 + s * g.1) (y 1 + s * g.2) (y 2)) = y
          rw [hG_out 1 ⟨zero_le_one, le_rfl⟩ q hOutQ]
          simp only [mul_zero, add_zero, hMkEta]

  change ∃ Φ Φ_inv : R3 → R3, IsGlobalPLHomeoR3 Φ Φ_inv ∧ ∀ y : R3, Φ_inv y = H y
  generalize L = L_fin at hL_ne hDet_all hPart₂ hCellEq
  generalize H = H_fin at hBij_H hOut_H hCellEq ⊢
  exact hBoxTransfer t₁ (v_top 2 + 1) L_fin H_fin (by linarith) hL_ne hDet_all hPart₂ hBij_H hOut_H hCellEq


theorem positive_parallel_trapezoid_hybrid_sweep_image (S : Set R3) (R₀ a b z_hi y_L y_R θ₁ θ₂ : ℝ)
    (P_a P_b : List (ℝ × ℝ)) (idxTris : List (ℕ × ℕ × ℕ × ℤ)) (v_top : R3)
    (G : ℝ → ℝ × ℝ → ℝ × ℝ) (Φ Φ_inv : R3 → R3)
    (hFlow : ValidSlabPolygonFlow S R₀ a b P_a P_b)
    (hb_hi : b ≤ z_hi)
    (hz_top : z_hi < v_top 2)
    (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1)
    (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hθ₁₂ : θ₁ < θ₂)
    (hMesh₁ : IsIndexedSquareMesh2D R₀ y_L y_R (lerpChain2D P_a P_b θ₁) idxTris)
    (hG_tri : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ idxTris, ∀ β_i β_j β_k : ℝ,
      0 ≤ β_i → 0 ≤ β_j → 0 ≤ β_k → β_i + β_j + β_k = 1 →
      G lam (β_i • (slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ₁)).getD e.1 (0, 0) +
             β_j • (slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ₁)).getD e.2.1 (0, 0) +
             β_k • (slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ₁)).getD e.2.2.1 (0, 0)) =
        freudenthalTriDisp2D (slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ₁))
          (slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ₂)) e.1 e.2.1 e.2.2.1 lam β_i β_j β_k)
    (hLeft : ∀ x : R3, Φ_inv (Φ x) = x)
    (hRight : ∀ y : R3, Φ (Φ_inv y) = y)
    (hΦ_inv : ∀ y : R3,
      Φ_inv y = subslabLevelInvMap ((1 - θ₁) * a + θ₁ * b) ((1 - θ₂) * a + θ₂ * b) z_hi v_top G y) :
    Φ '' hybridSweepSurf S (lerpChain2D P_a P_b θ₂) ((1 - θ₂) * a + θ₂ * b) z_hi v_top =
      hybridSweepSurf S (lerpChain2D P_a P_b θ₁) ((1 - θ₁) * a + θ₁ * b) z_hi v_top :=
by
  have _ := hLeft
  rcases hFlow with ⟨_, hab, hlen, hn3, _, _, hPar, hSlices⟩
  rcases hMesh₁ with ⟨_, _, _, _, hTri₁, _, _, _, hPolyCov₁⟩
  let Q₁ : List (ℝ × ℝ) := lerpChain2D P_a P_b θ₁
  let Q₂ : List (ℝ × ℝ) := lerpChain2D P_a P_b θ₂
  let V₁ : List (ℝ × ℝ) := slabMeshVerts2D R₀ y_L y_R Q₁
  let V₂ : List (ℝ × ℝ) := slabMeshVerts2D R₀ y_L y_R Q₂
  let t₁ : ℝ := (1 - θ₁) * a + θ₁ * b
  let t₂ : ℝ := (1 - θ₂) * a + θ₂ * b

  have hLerpLen : ∀ θ : ℝ, (lerpChain2D P_a P_b θ).length = P_a.length := by
    intro θ
    simp [lerpChain2D, List.length_zipWith, ← hlen]

  have hZipGetD : ∀ (L₁ L₂ : List (ℝ × ℝ)), L₁.length = L₂.length →
      ∀ (θ : ℝ) (m : ℕ),
        (lerpChain2D L₁ L₂ θ).getD m (0, 0) =
          (1 - θ) • L₁.getD m (0, 0) + θ • L₂.getD m (0, 0) := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ hL θ m
      cases L₂ with
      | nil => simp [lerpChain2D]
      | cons _ _ => simp at hL
    | cons u us ih =>
      intro L₂ hL θ m
      cases L₂ with
      | nil => simp at hL
      | cons v vs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
        cases m with
        | zero => rfl
        | succ m' => exact ih vs hL θ m'

  have hLerpNested : ∀ (lam : ℝ) (m : ℕ),
      (lerpChain2D P_a P_b ((1 - lam) * θ₁ + lam * θ₂)).getD m (0, 0) =
        (1 - lam) • Q₁.getD m (0, 0) + lam • Q₂.getD m (0, 0) := by
    intro lam m
    dsimp only [Q₁, Q₂]
    rw [hZipGetD P_a P_b hlen, hZipGetD P_a P_b hlen, hZipGetD P_a P_b hlen]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  have hMeshGetD : ∀ (θ : ℝ) (m : ℕ), m < P_a.length →
      (slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ)).getD m (0, 0) =
        (lerpChain2D P_a P_b θ).getD m (0, 0) := by
    intro θ m hm
    dsimp only [slabMeshVerts2D]
    have hm' : m < (lerpChain2D P_a P_b θ).length := by rwa [hLerpLen]
    exact List.getD_append _ _ _ _ hm'

  have hLift2 : ∀ (z : ℝ) (p : ℝ × ℝ), liftPt2D z p 2 = z := fun _ _ => rfl
  have hLiftXY : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p 0, liftPt2D z p 1) = p := fun _ _ => rfl
  have hLiftEta : ∀ y : R3, liftPt2D (y 2) (y 0, y 1) = y := by
    intro y
    ext i
    fin_cases i <;> rfl

  have hEdgeDisp : ∀ (lam α : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 → α ∈ Set.Icc (0 : ℝ) 1 →
      ∀ e ∈ idxTris, ∀ r s : ℕ, r < s → s < P_a.length →
      ({r, s} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2.1} : Set ℕ) →
      G lam ((1 - α) • Q₁.getD r (0, 0) + α • Q₁.getD s (0, 0)) =
        (lam - min lam α) • (Q₂.getD r (0, 0) - Q₁.getD r (0, 0)) +
        (min lam α) • (Q₂.getD s (0, 0) - Q₁.getD s (0, 0)) := by
    intro lam α hlam hα e he r s hrs hs_lt hsub
    have hr_lt : r < P_a.length := Nat.lt_trans hrs hs_lt
    have hVr1 : V₁.getD r (0, 0) = Q₁.getD r (0, 0) := hMeshGetD θ₁ r hr_lt
    have hVs1 : V₁.getD s (0, 0) = Q₁.getD s (0, 0) := hMeshGetD θ₁ s hs_lt
    have hVr2 : V₂.getD r (0, 0) = Q₂.getD r (0, 0) := hMeshGetD θ₂ r hr_lt
    have hVs2 : V₂.getD s (0, 0) = Q₂.getD s (0, 0) := hMeshGetD θ₂ s hs_lt
    have hOrd := hTri₁ e he
    have hij : e.1 < e.2.1 := hOrd.1
    have hjk : e.2.1 < e.2.2.1 := hOrd.2.1
    have hr_mem : r = e.1 ∨ r = e.2.1 ∨ r = e.2.2.1 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hsub (by simp)
    have hs_mem : s = e.1 ∨ s = e.2.1 ∨ s = e.2.2.1 := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hsub (by simp)
    have hα0 : 0 ≤ α := hα.1
    have h1α0 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    rcases hr_mem with rfl | rfl | rfl <;> rcases hs_mem with rfl | rfl | rfl
    · omega
    · have hG := hG_tri lam hlam e he (1 - α) α 0 h1α0 hα0 le_rfl (by ring)
      rw [← hVr1, ← hVs1, ← hVr2, ← hVs2]
      have hArg : (1 - α) • V₁.getD e.1 (0, 0) + α • V₁.getD e.2.1 (0, 0) =
          (1 - α) • V₁.getD e.1 (0, 0) + α • V₁.getD e.2.1 (0, 0) +
          (0 : ℝ) • V₁.getD e.2.2.1 (0, 0) := by simp
      rw [hArg]
      dsimp only [V₁, V₂, Q₁, Q₂]
      rw [hG]
      dsimp only [freudenthalTriDisp2D]
      rw [min_eq_right hlam.1, add_zero, sub_zero, zero_smul, add_zero]
    · have hG := hG_tri lam hlam e he (1 - α) 0 α h1α0 le_rfl hα0 (by ring)
      rw [← hVr1, ← hVs1, ← hVr2, ← hVs2]
      have hArg : (1 - α) • V₁.getD e.1 (0, 0) + α • V₁.getD e.2.2.1 (0, 0) =
          (1 - α) • V₁.getD e.1 (0, 0) + (0 : ℝ) • V₁.getD e.2.1 (0, 0) +
          α • V₁.getD e.2.2.1 (0, 0) := by simp
      rw [hArg]
      dsimp only [V₁, V₂, Q₁, Q₂]
      rw [hG]
      dsimp only [freudenthalTriDisp2D]
      rw [zero_add, sub_self, zero_smul, add_zero]
    · omega
    · omega
    · have hG := hG_tri lam hlam e he 0 (1 - α) α le_rfl h1α0 hα0 (by ring)
      rw [← hVr1, ← hVs1, ← hVr2, ← hVs2]
      have hArg : (1 - α) • V₁.getD e.2.1 (0, 0) + α • V₁.getD e.2.2.1 (0, 0) =
          (0 : ℝ) • V₁.getD e.1 (0, 0) + (1 - α) • V₁.getD e.2.1 (0, 0) +
          α • V₁.getD e.2.2.1 (0, 0) := by simp
      rw [hArg]
      dsimp only [V₁, V₂, Q₁, Q₂]
      rw [hG]
      dsimp only [freudenthalTriDisp2D]
      have hsum1 : 1 - α + α = 1 := sub_add_cancel 1 α
      rw [hsum1, min_eq_left hlam.2, sub_self, zero_smul, zero_add]
    · omega
    · omega
    · omega

  have hParSegImage : ∀ (p₁ q₁ p₂ q₂ : ℝ × ℝ) (κ_t lam : ℝ) (F : ℝ × ℝ → ℝ × ℝ),
      0 < κ_t →
      q₂ - p₂ = κ_t • (q₁ - p₁) →
      lam ∈ Set.Icc (0 : ℝ) 1 →
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        F ((1 - α) • p₁ + α • q₁) =
          (1 - α) • p₁ + α • q₁ +
          (lam - min lam α) • (p₂ - p₁) +
          (min lam α) • (q₂ - q₁)) →
      F '' segment ℝ p₁ q₁ =
        segment ℝ ((1 - lam) • p₁ + lam • p₂) ((1 - lam) • q₁ + lam • q₂) := by
    intro p₁ q₁ p₂ q₂ κ_t lam F hκ_pos hq₂_sub hlam hF_eval
    let p_lam : ℝ × ℝ := (1 - lam) • p₁ + lam • p₂
    let q_lam : ℝ × ℝ := (1 - lam) • q₁ + lam • q₂
    let γ_lam : ℝ := (1 - lam) + lam * κ_t
    have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
    have hγ_pos : 0 < γ_lam := by
      dsimp only [γ_lam]
      rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
      · simp
      · have hprod : 0 < lam * κ_t := mul_pos hlam_pos hκ_pos
        linarith
    have hγ_ne : γ_lam ≠ 0 := ne_of_gt hγ_pos
    have hκ_ne : κ_t ≠ 0 := ne_of_gt hκ_pos
    have hq₂_1 : q₂.1 = p₂.1 + κ_t * (q₁.1 - p₁.1) := by
      have h1 := congr_arg Prod.fst hq₂_sub
      simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at h1
      linarith
    have hq₂_2 : q₂.2 = p₂.2 + κ_t * (q₁.2 - p₁.2) := by
      have h2 := congr_arg Prod.snd hq₂_sub
      simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at h2
      linarith
    let β_fn : ℝ → ℝ := fun α => (α + min lam α * (κ_t - 1)) / γ_lam
    have hReparam : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        F ((1 - α) • p₁ + α • q₁) = (1 - β_fn α) • p_lam + β_fn α • q_lam := by
      intro α hα
      rw [hF_eval α hα]
      dsimp only [β_fn, p_lam, q_lam]
      ext
      · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, hq₂_1]
        field_simp [hγ_ne]
        dsimp only [γ_lam]
        ring
      · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, hq₂_2]
        field_simp [hγ_ne]
        dsimp only [γ_lam]
        ring
    change F '' segment ℝ p₁ q₁ = segment ℝ p_lam q_lam
    rw [segment_eq_image ℝ p₁ q₁, segment_eq_image ℝ p_lam q_lam]
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      refine ⟨β_fn α, ?_, (hReparam α hα).symm⟩
      dsimp only [β_fn]
      rcases le_total α lam with hle | hge
      · rw [min_eq_right hle]
        have hnum : α + α * (κ_t - 1) = α * κ_t := by ring
        rw [hnum]
        have hnum_nn : 0 ≤ α * κ_t := mul_nonneg hα.1 (le_of_lt hκ_pos)
        have hnum_le : α * κ_t ≤ γ_lam := by
          dsimp only [γ_lam]
          have h1 : α * κ_t ≤ lam * κ_t := mul_le_mul_of_nonneg_right hle (le_of_lt hκ_pos)
          linarith
        exact ⟨div_nonneg hnum_nn (le_of_lt hγ_pos), (div_le_one hγ_pos).mpr hnum_le⟩
      · rw [min_eq_left hge]
        have hnum : α + lam * (κ_t - 1) = (α - lam) + lam * κ_t := by ring
        rw [hnum]
        have hnum_nn : 0 ≤ (α - lam) + lam * κ_t :=
          add_nonneg (sub_nonneg.mpr hge) (mul_nonneg hlam.1 (le_of_lt hκ_pos))
        have hnum_le : (α - lam) + lam * κ_t ≤ γ_lam := by
          dsimp only [γ_lam]
          linarith [hα.2]
        exact ⟨div_nonneg hnum_nn (le_of_lt hγ_pos), (div_le_one hγ_pos).mpr hnum_le⟩
    · rintro _ ⟨β₀, hβ₀, rfl⟩
      rcases le_total (β₀ * γ_lam) (lam * κ_t) with hle | hge
      · let α₀ : ℝ := (β₀ * γ_lam) / κ_t
        have hα₀_nn : 0 ≤ α₀ :=
          div_nonneg (mul_nonneg hβ₀.1 (le_of_lt hγ_pos)) (le_of_lt hκ_pos)
        have hα₀_le_lam : α₀ ≤ lam := (div_le_iff₀ hκ_pos).mpr hle
        have hα₀_Icc : α₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hα₀_nn, le_trans hα₀_le_lam hlam.2⟩
        have hβ_eq : β_fn α₀ = β₀ := by
          dsimp only [β_fn]
          rw [min_eq_right hα₀_le_lam]
          dsimp only [α₀]
          field_simp [hκ_ne, hγ_ne]
          ring
        refine ⟨(1 - α₀) • p₁ + α₀ • q₁, ⟨α₀, hα₀_Icc, rfl⟩, ?_⟩
        rw [hReparam α₀ hα₀_Icc, hβ_eq]
      · let α₀ : ℝ := β₀ * γ_lam - lam * (κ_t - 1)
        have hlam_le_α₀ : lam ≤ α₀ := by
          dsimp only [α₀]
          linarith
        have hα₀_le_1 : α₀ ≤ 1 := by
          have hmul_le : β₀ * γ_lam ≤ 1 * γ_lam :=
            mul_le_mul_of_nonneg_right hβ₀.2 (le_of_lt hγ_pos)
          dsimp only [α₀, γ_lam] at hmul_le ⊢
          linarith
        have hα₀_Icc : α₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hlam.1 hlam_le_α₀, hα₀_le_1⟩
        have hβ_eq : β_fn α₀ = β₀ := by
          dsimp only [β_fn]
          rw [min_eq_left hlam_le_α₀]
          dsimp only [α₀]
          field_simp [hγ_ne]
          ring
        refine ⟨(1 - α₀) • p₁ + α₀ • q₁, ⟨α₀, hα₀_Icc, rfl⟩, ?_⟩
        rw [hReparam α₀ hα₀_Icc, hβ_eq]

  have hEdgeImgSingle : ∀ (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (m : Fin P_a.length),
        let m' : ℕ := (m.val + 1) % P_a.length
        let θ : ℝ := (1 - lam) * θ₁ + lam * θ₂
        let Q_θ : List (ℝ × ℝ) := lerpChain2D P_a P_b θ
        (fun p => p + G lam p) '' segment ℝ (Q₁.getD m.val (0, 0)) (Q₁.getD m' (0, 0)) =
          segment ℝ (Q_θ.getD m.val (0, 0)) (Q_θ.getD m' (0, 0)) := by
    intro lam hlam m
    dsimp only
    let n : ℕ := P_a.length
    let m' : ℕ := (m.val + 1) % n
    let θ : ℝ := (1 - lam) * θ₁ + lam * θ₂
    let Q_θ : List (ℝ × ℝ) := lerpChain2D P_a P_b θ
    have hn_pos : 0 < n := by dsimp only [n]; omega
    have hm'_lt : m' < n := Nat.mod_lt _ hn_pos
    have hm_ne_m' : m.val ≠ m' := by
      dsimp only [m', n]
      by_cases hlt : m.val + 1 < P_a.length
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : m.val + 1 = P_a.length := by omega
        rw [heq, Nat.mod_self]; omega
    let r : ℕ := min m.val m'
    let s : ℕ := max m.val m'
    have hrs : r < s := by
      dsimp only [r, s]
      rcases lt_trichotomy m.val m' with hlt | heq | hgt
      · rwa [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      · exact absurd heq hm_ne_m'
      · rwa [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
    have hs_lt : s < P_a.length := by
      dsimp only [s]
      exact max_lt m.isLt hm'_lt
    have hi_b : m.val < P_b.length := by rw [← hlen]; exact m.isLt
    have hj_b : m' < P_b.length := by rw [← hlen]; exact hm'_lt
    obtain ⟨κ_m, hκ_m, hPar_m⟩ := hPar m hi_b hj_b
    rw [← List.getD_eq_getElem P_b (0, 0) hj_b,
        ← List.getD_eq_getElem P_b (0, 0) hi_b,
        ← List.getD_eq_getElem P_a (0, 0) hm'_lt,
        ← List.getD_eq_getElem P_a (0, 0) m.isLt] at hPar_m
    have hSortedSegAndPar :
        (∀ L : List (ℝ × ℝ),
          segment ℝ (L.getD m.val (0, 0)) (L.getD m' (0, 0)) =
            segment ℝ (L.getD r (0, 0)) (L.getD s (0, 0))) ∧
        ({r, s} : Set ℕ) = ({m.val, m'} : Set ℕ) ∧
        P_b.getD s (0, 0) - P_b.getD r (0, 0) =
          κ_m • (P_a.getD s (0, 0) - P_a.getD r (0, 0)) := by
      rcases lt_or_gt_of_ne hm_ne_m' with hlt | hgt
      · have hr_eq : r = m.val := min_eq_left (le_of_lt hlt)
        have hs_eq : s = m' := max_eq_right (le_of_lt hlt)
        rw [hr_eq, hs_eq]
        exact ⟨fun _ => rfl, rfl, hPar_m⟩
      · have hr_eq : r = m' := min_eq_right (le_of_lt hgt)
        have hs_eq : s = m.val := max_eq_left (le_of_lt hgt)
        rw [hr_eq, hs_eq]
        refine ⟨fun _ => segment_symm ℝ _ _, Set.pair_comm m' m.val, ?_⟩
        calc P_b.getD m.val (0, 0) - P_b.getD m' (0, 0)
            = -(P_b.getD m' (0, 0) - P_b.getD m.val (0, 0)) := (neg_sub _ _).symm
          _ = -(κ_m • (P_a.getD m' (0, 0) - P_a.getD m.val (0, 0))) := by rw [hPar_m]
          _ = κ_m • (P_a.getD m.val (0, 0) - P_a.getD m' (0, 0)) := by
              rw [← smul_neg, neg_sub]
    obtain ⟨hSegSwap, hPairEq, hPar_rs⟩ := hSortedSegAndPar
    have hQ_diff : ∀ θ' : ℝ,
        (lerpChain2D P_a P_b θ').getD s (0, 0) - (lerpChain2D P_a P_b θ').getD r (0, 0) =
          ((1 - θ') + θ' * κ_m) • (P_a.getD s (0, 0) - P_a.getD r (0, 0)) := by
      intro θ'
      rw [hZipGetD P_a P_b hlen θ' s, hZipGetD P_a P_b hlen θ' r]
      calc ((1 - θ') • P_a.getD s (0, 0) + θ' • P_b.getD s (0, 0)) -
             ((1 - θ') • P_a.getD r (0, 0) + θ' • P_b.getD r (0, 0))
          = (1 - θ') • (P_a.getD s (0, 0) - P_a.getD r (0, 0)) +
              θ' • (P_b.getD s (0, 0) - P_b.getD r (0, 0)) := by
              rw [smul_sub, smul_sub]; abel
        _ = (1 - θ') • (P_a.getD s (0, 0) - P_a.getD r (0, 0)) +
              θ' • (κ_m • (P_a.getD s (0, 0) - P_a.getD r (0, 0))) := by rw [hPar_rs]
        _ = ((1 - θ') + θ' * κ_m) • (P_a.getD s (0, 0) - P_a.getD r (0, 0)) := by
              rw [smul_smul, ← add_smul]
    let c₁ : ℝ := (1 - θ₁) + θ₁ * κ_m
    let c₂ : ℝ := (1 - θ₂) + θ₂ * κ_m
    have hc₁_pos : 0 < c₁ := by
      dsimp only [c₁]
      rcases eq_or_lt_of_le hθ₁.1 with rfl | hpos
      · simp
      · have hp : 0 < θ₁ * κ_m := mul_pos hpos hκ_m
        linarith [hθ₁.2]
    have hc₂_pos : 0 < c₂ := by
      dsimp only [c₂]
      rcases eq_or_lt_of_le hθ₂.1 with rfl | hpos
      · simp
      · have hp : 0 < θ₂ * κ_m := mul_pos hpos hκ_m
        linarith [hθ₂.2]
    have hc₁_ne : c₁ ≠ 0 := ne_of_gt hc₁_pos
    let κ_t : ℝ := c₂ / c₁
    have hκ_t_pos : 0 < κ_t := div_pos hc₂_pos hc₁_pos
    have hQ₁₂_par : Q₂.getD s (0, 0) - Q₂.getD r (0, 0) =
        κ_t • (Q₁.getD s (0, 0) - Q₁.getD r (0, 0)) := by
      dsimp only [Q₁, Q₂, κ_t]
      rw [hQ_diff θ₂, hQ_diff θ₁, smul_smul, div_mul_cancel₀ c₂ hc₁_ne]
    let m₁ : Fin Q₁.length := ⟨m.val, by dsimp only [Q₁]; rw [hLerpLen]; exact m.isLt⟩
    obtain ⟨e, he, he_sub⟩ := hPolyCov₁ m₁
    have hm1_mod : (m₁.val + 1) % Q₁.length = m' := by
      dsimp only [m₁, m', n, Q₁]
      rw [hLerpLen]
    rw [hm1_mod] at he_sub
    have hrs_sub : ({r, s} : Set ℕ) ⊆ ({e.1, e.2.1, e.2.2.1} : Set ℕ) := by
      rwa [hPairEq]
    change (fun p => p + G lam p) '' segment ℝ (Q₁.getD m.val (0, 0)) (Q₁.getD m' (0, 0)) =
      segment ℝ (Q_θ.getD m.val (0, 0)) (Q_θ.getD m' (0, 0))
    rw [hSegSwap Q₁, hSegSwap Q_θ]
    have hApp := hParSegImage (Q₁.getD r (0, 0)) (Q₁.getD s (0, 0))
      (Q₂.getD r (0, 0)) (Q₂.getD s (0, 0)) κ_t lam (fun p => p + G lam p)
      hκ_t_pos hQ₁₂_par hlam
      (fun α hα => by
        rw [hEdgeDisp lam α hlam hα e he r s hrs hs_lt hrs_sub, ← add_assoc])
    rw [← hLerpNested lam r, ← hLerpNested lam s] at hApp
    exact hApp

  have hPolyEdgeImg : ∀ (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
      (fun p => p + G lam p) '' polyEdgeSet2D Q₁ =
        polyEdgeSet2D (lerpChain2D P_a P_b ((1 - lam) * θ₁ + lam * θ₂)) := by
    intro lam hlam
    let θ : ℝ := (1 - lam) * θ₁ + lam * θ₂
    let Q_θ : List (ℝ × ℝ) := lerpChain2D P_a P_b θ
    have hLen₁ : Q₁.length = P_a.length := hLerpLen θ₁
    have hLenθ : Q_θ.length = P_a.length := hLerpLen θ
    change (fun p => p + G lam p) '' polyEdgeSet2D Q₁ = polyEdgeSet2D Q_θ
    apply Set.Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hp ⊢
      rcases hp with ⟨i₁, hp_seg⟩
      let m : Fin P_a.length := ⟨i₁.val, hLen₁ ▸ i₁.isLt⟩
      let iθ : Fin Q_θ.length := ⟨i₁.val, by rw [hLenθ]; exact m.isLt⟩
      have hi₁_lt : i₁.val < Q₁.length := i₁.isLt
      have hj₁_lt : (i₁.val + 1) % Q₁.length < Q₁.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)
      rw [← List.getD_eq_getElem Q₁ (0, 0) hi₁_lt,
          ← List.getD_eq_getElem Q₁ (0, 0) hj₁_lt] at hp_seg
      have hmod₁ : (i₁.val + 1) % Q₁.length = (m.val + 1) % P_a.length :=
        congrArg (fun L => (i₁.val + 1) % L) hLen₁
      rw [hmod₁] at hp_seg
      have hmem : p + G lam p ∈
          (fun x => x + G lam x) '' segment ℝ (Q₁.getD m.val (0, 0))
            (Q₁.getD ((m.val + 1) % P_a.length) (0, 0)) :=
        ⟨p, hp_seg, rfl⟩
      rw [hEdgeImgSingle lam hlam m] at hmem
      refine ⟨iθ, ?_⟩
      have hiθ_lt : iθ.val < Q_θ.length := iθ.isLt
      have hjθ_lt : (iθ.val + 1) % Q_θ.length < Q_θ.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt iθ.isLt)
      rw [← List.getD_eq_getElem Q_θ (0, 0) hiθ_lt,
          ← List.getD_eq_getElem Q_θ (0, 0) hjθ_lt]
      have hmodθ : (iθ.val + 1) % Q_θ.length = (m.val + 1) % P_a.length :=
        congrArg (fun L => (i₁.val + 1) % L) hLenθ
      rwa [hmodθ]
    · intro q hq
      simp only [polyEdgeSet2D, Set.mem_iUnion] at hq
      rcases hq with ⟨iθ, hq_seg⟩
      let m : Fin P_a.length := ⟨iθ.val, hLenθ ▸ iθ.isLt⟩
      let i₁ : Fin Q₁.length := ⟨iθ.val, by rw [hLen₁]; exact m.isLt⟩
      have hiθ_lt : iθ.val < Q_θ.length := iθ.isLt
      have hjθ_lt : (iθ.val + 1) % Q_θ.length < Q_θ.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt iθ.isLt)
      rw [← List.getD_eq_getElem Q_θ (0, 0) hiθ_lt,
          ← List.getD_eq_getElem Q_θ (0, 0) hjθ_lt] at hq_seg
      have hmodθ : (iθ.val + 1) % Q_θ.length = (m.val + 1) % P_a.length :=
        congrArg (fun L => (iθ.val + 1) % L) hLenθ
      rw [hmodθ, ← hEdgeImgSingle lam hlam m] at hq_seg
      rcases hq_seg with ⟨p, hp_seg, rfl⟩
      refine ⟨p, ?_, rfl⟩
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      refine ⟨i₁, ?_⟩
      have hi₁_lt : i₁.val < Q₁.length := i₁.isLt
      have hj₁_lt : (i₁.val + 1) % Q₁.length < Q₁.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)
      rw [← List.getD_eq_getElem Q₁ (0, 0) hi₁_lt,
          ← List.getD_eq_getElem Q₁ (0, 0) hj₁_lt]
      have hmod₁ : (i₁.val + 1) % Q₁.length = (m.val + 1) % P_a.length :=
        congrArg (fun L => (iθ.val + 1) % L) hLen₁
      rwa [hmod₁]

  have hPolyEdgeImg1 : (fun p => p + G 1 p) '' polyEdgeSet2D Q₁ = polyEdgeSet2D Q₂ := by
    have h := hPolyEdgeImg 1 ⟨zero_le_one, le_rfl⟩
    have hθ_one : (1 - (1 : ℝ)) * θ₁ + (1 : ℝ) * θ₂ = θ₂ := by ring
    rwa [hθ_one] at h

  have ht₁₂ : t₁ < t₂ := by
    have hdiff : t₂ - t₁ = (θ₂ - θ₁) * (b - a) := by dsimp only [t₁, t₂]; ring
    have hpos : 0 < (θ₂ - θ₁) * (b - a) := mul_pos (sub_pos.mpr hθ₁₂) (sub_pos.mpr hab)
    linarith
  have ht₁₂_ne : t₂ - t₁ ≠ 0 := ne_of_gt (sub_pos.mpr ht₁₂)
  have ht₂_hi : t₂ ≤ z_hi := by
    have hdiff : b - t₂ = (1 - θ₂) * (b - a) := by dsimp only [t₂]; ring
    have hnn : 0 ≤ (1 - θ₂) * (b - a) :=
      mul_nonneg (sub_nonneg.mpr hθ₂.2) (le_of_lt (sub_pos.mpr hab))
    linarith
  have hv_hi_ne : v_top 2 - z_hi ≠ 0 := ne_of_gt (sub_pos.mpr hz_top)

  have hΦ_lo : ∀ y : R3, y 2 ≤ t₁ → Φ_inv y = y := by
    intro y hy
    rw [hΦ_inv y]
    change subslabLevelInvMap t₁ t₂ z_hi v_top G y = y
    unfold subslabLevelInvMap
    have h1 : y 2 ≤ t₁ ∨ v_top 2 ≤ y 2 := Or.inl hy
    rw [@decide_eq_true _ (Classical.propDecidable _) h1]
    simp

  have hΦ_slab : ∀ y : R3, t₁ < y 2 → y 2 ≤ t₂ →
      Φ_inv y = liftPt2D (y 2) ((y 0, y 1) + G ((y 2 - t₁) / (t₂ - t₁)) (y 0, y 1)) := by
    intro y hy1 hy2
    rw [hΦ_inv y]
    change subslabLevelInvMap t₁ t₂ z_hi v_top G y = _
    unfold subslabLevelInvMap
    have hn1 : ¬ (y 2 ≤ t₁ ∨ v_top 2 ≤ y 2) := by
      rintro (hlo | hhi) <;> linarith
    rw [@decide_eq_false _ (Classical.propDecidable _) hn1,
        @decide_eq_true _ (Classical.propDecidable _) hy2]
    simp [liftPt2D]

  have hΦ_mid : ∀ y : R3, t₂ ≤ y 2 → y 2 ≤ z_hi →
      Φ_inv y = liftPt2D (y 2) ((y 0, y 1) + G 1 (y 0, y 1)) := by
    intro y hy2 hy_hi
    rcases eq_or_lt_of_le hy2 with hEq | hLt
    · rw [hΦ_slab y (by linarith) (le_of_eq hEq.symm), ← hEq, div_self ht₁₂_ne]
    · rw [hΦ_inv y]
      change subslabLevelInvMap t₁ t₂ z_hi v_top G y = _
      unfold subslabLevelInvMap
      have hn1 : ¬ (y 2 ≤ t₁ ∨ v_top 2 ≤ y 2) := by
        rintro (hlo | hhi) <;> linarith
      have hn2 : ¬ (y 2 ≤ t₂) := not_le.mpr hLt
      rw [@decide_eq_false _ (Classical.propDecidable _) hn1,
          @decide_eq_false _ (Classical.propDecidable _) hn2,
          @decide_eq_true _ (Classical.propDecidable _) hy_hi]
      simp [liftPt2D]

  have hΦ_cone : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ,
      Φ_inv ((1 - s) • v_top + s • liftPt2D z_hi p) =
        (1 - s) • v_top + s • liftPt2D z_hi (p + G 1 p) := by
    intro s hs p
    let y : R3 := (1 - s) • v_top + s • liftPt2D z_hi p
    change Φ_inv y = (1 - s) • v_top + s • liftPt2D z_hi (p + G 1 p)
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hy_eq : y = v_top := by dsimp only [y]; simp
      rw [hy_eq, hΦ_inv v_top]
      change subslabLevelInvMap t₁ t₂ z_hi v_top G v_top = _
      unfold subslabLevelInvMap
      have h1 : v_top 2 ≤ t₁ ∨ v_top 2 ≤ v_top 2 := Or.inr le_rfl
      rw [@decide_eq_true _ (Classical.propDecidable _) h1]
      simp
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt1
      · have hy_eq : y = liftPt2D z_hi p := by dsimp only [y]; simp
        rw [hy_eq, hΦ_mid (liftPt2D z_hi p) (by rw [hLift2]; exact ht₂_hi) (by rw [hLift2]),
            hLift2, hLiftXY]
        simp
      · have hy0 : y 0 = (1 - s) * v_top 0 + s * p.1 := rfl
        have hy1 : y 1 = (1 - s) * v_top 1 + s * p.2 := rfl
        have hy2 : y 2 = (1 - s) * v_top 2 + s * z_hi := rfl
        have hy2_gt_hi : z_hi < y 2 := by
          rw [hy2]
          have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt1
          nlinarith
        have hy2_lt_top : y 2 < v_top 2 := by
          rw [hy2]
          nlinarith
        have hn1 : ¬ (y 2 ≤ t₁ ∨ v_top 2 ≤ y 2) := by
          rintro (hlo | hhi) <;> linarith
        have hn2 : ¬ (y 2 ≤ t₂) := by linarith
        have hn3_z : ¬ (y 2 ≤ z_hi) := not_le.mpr hy2_gt_hi
        rw [hΦ_inv y]
        change subslabLevelInvMap t₁ t₂ z_hi v_top G y = _
        dsimp only [subslabLevelInvMap]
        rw [@decide_eq_false _ (Classical.propDecidable _) hn1,
            @decide_eq_false _ (Classical.propDecidable _) hn2,
            @decide_eq_false _ (Classical.propDecidable _) hn3_z]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        have hs_rec : (v_top 2 - y 2) / (v_top 2 - z_hi) = s := by
          rw [hy2]
          field_simp [hv_hi_ne]
          ring
        have hq_rec : (v_top 0 + (y 0 - v_top 0) / s, v_top 1 + (y 1 - v_top 1) / s) = p := by
          rw [hy0, hy1]
          ext
          · dsimp only
            field_simp [hs_ne]
            ring
          · dsimp only
            field_simp [hs_ne]
            ring
        rw [hs_rec, hq_rec]
        ext i
        fin_cases i
        · change y 0 + s * (G 1 p).1 = (1 - s) * v_top 0 + s * (p.1 + (G 1 p).1)
          rw [hy0]; ring
        · change y 1 + s * (G 1 p).2 = (1 - s) * v_top 1 + s * (p.2 + (G 1 p).2)
          rw [hy1]; ring
        · change y 2 = (1 - s) * v_top 2 + s * z_hi
          exact hy2

  have hSlabHeightParam : ∀ z : ℝ, t₁ < z → z ≤ t₂ →
      let lam : ℝ := (z - t₁) / (t₂ - t₁)
      let θ : ℝ := (1 - lam) * θ₁ + lam * θ₂
      lam ∈ Set.Icc (0 : ℝ) 1 ∧
      θ ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - θ) * a + θ * b = z := by
    intro z hz1 hz2
    let lam : ℝ := (z - t₁) / (t₂ - t₁)
    let θ : ℝ := (1 - lam) * θ₁ + lam * θ₂
    have hlam_nn : 0 ≤ lam :=
      div_nonneg (le_of_lt (sub_pos.mpr hz1)) (le_of_lt (sub_pos.mpr ht₁₂))
    have hlam_le : lam ≤ 1 :=
      (div_le_one (sub_pos.mpr ht₁₂)).mpr (sub_le_sub_right hz2 t₁)
    have h1lam_nn : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le
    have hθ_nn : 0 ≤ θ :=
      add_nonneg (mul_nonneg h1lam_nn hθ₁.1) (mul_nonneg hlam_nn hθ₂.1)
    have hθ_le : θ ≤ 1 := by
      calc θ = (1 - lam) * θ₁ + lam * θ₂ := rfl
        _ ≤ (1 - lam) * 1 + lam * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hθ₁.2 h1lam_nn)
            (mul_le_mul_of_nonneg_left hθ₂.2 hlam_nn)
        _ = 1 := by ring
    have hz_eq : (1 - θ) * a + θ * b = z := by
      have hlin : (1 - θ) * a + θ * b = (1 - lam) * t₁ + lam * t₂ := by
        dsimp only [θ, t₁, t₂]
        ring
      rw [hlin]
      dsimp only [lam]
      field_simp [ht₁₂_ne]
      ring
    exact ⟨⟨hlam_nn, hlam_le⟩, ⟨hθ_nn, hθ_le⟩, hz_eq⟩

  let Surf₁ : Set R3 := hybridSweepSurf S Q₁ t₁ z_hi v_top
  let Surf₂ : Set R3 := hybridSweepSurf S Q₂ t₂ z_hi v_top
  have hInvSurf : Φ_inv '' Surf₁ = Surf₂ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      rcases hy with (hy_lo | hy_mid) | hy_cone
      · rw [hΦ_lo y hy_lo.2]
        exact Or.inl (Or.inl ⟨hy_lo.1, le_trans hy_lo.2 (le_of_lt ht₁₂)⟩)
      · rcases hy_mid with ⟨hy_t1, hy_zhi, hy_xy⟩
        rcases le_or_gt (y 2) t₂ with hy_le_t2 | hy_gt_t2
        · rcases eq_or_lt_of_le hy_t1 with hy_eq_t1 | hy_gt_t1
          · rw [hΦ_lo y (le_of_eq hy_eq_t1.symm)]
            have hy_lift : y ∈ liftPt2D t₁ '' polyEdgeSet2D Q₁ := by
              refine ⟨(y 0, y 1), hy_xy, ?_⟩
              rw [hy_eq_t1, hLiftEta y]
            have hSlice1 := (hSlices θ₁ hθ₁).2
            change S ∩ {w : R3 | w 2 = t₁} = liftPt2D t₁ '' polyEdgeSet2D Q₁ at hSlice1
            rw [← hSlice1] at hy_lift
            exact Or.inl (Or.inl ⟨hy_lift.1, le_trans (le_of_eq hy_eq_t1.symm) (le_of_lt ht₁₂)⟩)
          · obtain ⟨hlam, hθ, hz_eq⟩ := hSlabHeightParam (y 2) hy_gt_t1 hy_le_t2
            let lam : ℝ := (y 2 - t₁) / (t₂ - t₁)
            let θ : ℝ := (1 - lam) * θ₁ + lam * θ₂
            rw [hΦ_slab y hy_gt_t1 hy_le_t2]
            have hxy_img : (y 0, y 1) + G lam (y 0, y 1) ∈
                polyEdgeSet2D (lerpChain2D P_a P_b θ) := by
              rw [← hPolyEdgeImg lam hlam]
              exact ⟨(y 0, y 1), hy_xy, rfl⟩
            have hLift_mem : liftPt2D (y 2) ((y 0, y 1) + G lam (y 0, y 1)) ∈
                liftPt2D ((1 - θ) * a + θ * b) '' polyEdgeSet2D (lerpChain2D P_a P_b θ) := by
              rw [hz_eq]
              exact ⟨(y 0, y 1) + G lam (y 0, y 1), hxy_img, rfl⟩
            rw [← (hSlices θ hθ).2] at hLift_mem
            exact Or.inl (Or.inl ⟨hLift_mem.1, by rw [hLift2]; exact hy_le_t2⟩)
        · rw [hΦ_mid y (le_of_lt hy_gt_t2) hy_zhi]
          refine Or.inl (Or.inr ⟨by rw [hLift2]; exact le_of_lt hy_gt_t2,
            by rw [hLift2]; exact hy_zhi, ?_⟩)
          rw [hLiftXY, ← hPolyEdgeImg1]
          exact ⟨(y 0, y 1), hy_xy, rfl⟩
      · simp only [coneSet3D, Set.mem_iUnion] at hy_cone
        rcases hy_cone with ⟨_, ⟨p, hp, rfl⟩, hy_seg⟩
        rw [segment_eq_image ℝ] at hy_seg
        rcases hy_seg with ⟨s, hs, rfl⟩
        rw [hΦ_cone s hs p]
        right
        simp only [coneSet3D, Set.mem_iUnion]
        refine ⟨liftPt2D z_hi (p + G 1 p), ⟨p + G 1 p, ?_, rfl⟩, ?_⟩
        · rw [← hPolyEdgeImg1]
          exact ⟨p, hp, rfl⟩
        · rw [segment_eq_image ℝ]
          exact ⟨s, hs, rfl⟩
    · intro w hw
      rcases hw with (hw_lo | hw_mid) | hw_cone
      · rcases le_or_gt (w 2) t₁ with hw_le_t1 | hw_gt_t1
        · refine ⟨w, Or.inl (Or.inl ⟨hw_lo.1, hw_le_t1⟩), hΦ_lo w hw_le_t1⟩
        · obtain ⟨hlam, hθ, hz_eq⟩ := hSlabHeightParam (w 2) hw_gt_t1 hw_lo.2
          let lam : ℝ := (w 2 - t₁) / (t₂ - t₁)
          let θ : ℝ := (1 - lam) * θ₁ + lam * θ₂
          have hw_slice : w ∈ S ∩ {u : R3 | u 2 = (1 - θ) * a + θ * b} :=
            ⟨hw_lo.1, hz_eq.symm⟩
          rw [(hSlices θ hθ).2] at hw_slice
          rcases hw_slice with ⟨q, hq, hq_lift⟩
          rw [← hPolyEdgeImg lam hlam] at hq
          rcases hq with ⟨p, hp, rfl⟩
          let y : R3 := liftPt2D (w 2) p
          have hy_B1 : y ∈ Surf₁ := by
            refine Or.inl (Or.inr ⟨by dsimp only [y]; rw [hLift2]; exact le_of_lt hw_gt_t1,
              by dsimp only [y]; rw [hLift2]; exact le_trans hw_lo.2 ht₂_hi, ?_⟩)
            dsimp only [y]
            rw [hLiftXY]
            exact hp
          refine ⟨y, hy_B1, ?_⟩
          have hy_slab := hΦ_slab y (by dsimp only [y]; rw [hLift2]; exact hw_gt_t1)
            (by dsimp only [y]; rw [hLift2]; exact hw_lo.2)
          dsimp only [y] at hy_slab ⊢
          rw [hy_slab, hLift2, hLiftXY]
          rw [hz_eq] at hq_lift
          exact hq_lift
      · rcases hw_mid with ⟨hw_t2, hw_zhi, hw_xy⟩
        rw [← hPolyEdgeImg1] at hw_xy
        rcases hw_xy with ⟨p, hp, hp_eq⟩
        dsimp only at hp_eq
        let y : R3 := liftPt2D (w 2) p
        have hy_B1 : y ∈ Surf₁ := by
          refine Or.inl (Or.inr ⟨by dsimp only [y]; rw [hLift2]; linarith,
            by dsimp only [y]; rw [hLift2]; exact hw_zhi, ?_⟩)
          dsimp only [y]
          rw [hLiftXY]
          exact hp
        refine ⟨y, hy_B1, ?_⟩
        rw [hΦ_mid y (by dsimp only [y]; rw [hLift2]; exact hw_t2)
              (by dsimp only [y]; rw [hLift2]; exact hw_zhi)]
        dsimp only [y]
        rw [hLift2, hLiftXY, hp_eq, hLiftEta w]
      · simp only [coneSet3D, Set.mem_iUnion] at hw_cone
        rcases hw_cone with ⟨_, ⟨q, hq, rfl⟩, hw_seg⟩
        rw [segment_eq_image ℝ] at hw_seg
        rcases hw_seg with ⟨s, hs, rfl⟩
        rw [← hPolyEdgeImg1] at hq
        rcases hq with ⟨p, hp, rfl⟩
        let y : R3 := (1 - s) • v_top + s • liftPt2D z_hi p
        have hy_C1 : y ∈ Surf₁ := by
          right
          simp only [coneSet3D, Set.mem_iUnion]
          refine ⟨liftPt2D z_hi p, ⟨p, hp, rfl⟩, ?_⟩
          rw [segment_eq_image ℝ]
          exact ⟨s, hs, rfl⟩
        exact ⟨y, hy_C1, hΦ_cone s hs p⟩

  change Φ '' Surf₂ = Surf₁
  rw [← hInvSurf, Set.image_image]
  simp only [hRight, Set.image_id']


theorem subslab_perturbation_hybrid_sweep_step (hBoxExt : BoxTetExtensionSpec)
    (hTetProps : ∀ (T S : Tet3), 0 < tetDet T → 0 < tetDet S →
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      (interior (polyCellSet (tetCell T))).Nonempty ∧
      Set.MapsTo (tetAffineMap T S) (polyCellSet (tetCell T)) (polyCellSet (tetCell S)) ∧
      (tetAffineMap T S T.1 = S.1 ∧ tetAffineMap T S T.2.1 = S.2.1 ∧
       tetAffineMap T S T.2.2.1 = S.2.2.1 ∧ tetAffineMap T S T.2.2.2 = S.2.2.2) ∧
      ∀ x : R3, tetAffineMap S T (tetAffineMap T S x) = x)
    (hStaticPart : ∀ (R₀ y_L y_R t₁ t₂ z_hi : ℝ) (Q : List (ℝ × ℝ))
      (idxTris : List (ℕ × ℕ × ℕ × ℤ)) (v_top : R3),
      2 < R₀ → t₁ < t₂ → t₂ ≤ z_hi → z_hi < v_top 2 →
      |v_top 0| < R₀ / 2 → |v_top 1| < R₀ / 2 →
      IsIndexedSquareMesh2D R₀ y_L y_R Q idxTris →
      let V := slabMeshVerts2D R₀ y_L y_R Q
      let L := subslabFullPairList R₀ y_L y_R V V idxTris t₁ t₂ z_hi v_top
      L ≠ [] ∧
      (∀ p ∈ L, 0 < tetDet p.2) ∧
      IsPolyCellPartition (box3D R₀ t₁ (v_top 2 + 1)) (L.map (fun p => tetCell p.2)))
    (S : Set R3) (R₀ a b z_hi y_L y_R θ_star : ℝ)
    (P_a P_b : List (ℝ × ℝ)) (idxTris : List (ℕ × ℕ × ℕ × ℤ)) (v_top : R3)
    (hFlow : ValidSlabPolygonFlow S R₀ a b P_a P_b)
    (hb_hi : b ≤ z_hi)
    (hz_top : z_hi < v_top 2)
    (hv_x : |v_top 0| < R₀ / 2)
    (hv_y : |v_top 1| < R₀ / 2)
    (hθ_star : θ_star ∈ Set.Icc (0 : ℝ) 1)
    (hMesh : IsIndexedSquareMesh2D R₀ y_L y_R (lerpChain2D P_a P_b θ_star) idxTris) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ θ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ θ₂ ∈ Set.Icc (0 : ℝ) 1,
        |θ₁ - θ_star| < δ → |θ₂ - θ_star| < δ → θ₁ < θ₂ →
        ∃ Φ Φ_inv : R3 → R3,
          IsGlobalPLHomeoR3 Φ Φ_inv ∧
          Φ '' hybridSweepSurf S (lerpChain2D P_a P_b θ₂) ((1 - θ₂) * a + θ₂ * b) z_hi v_top =
            hybridSweepSurf S (lerpChain2D P_a P_b θ₁) ((1 - θ₁) * a + θ₁ * b) z_hi v_top :=
by
  have hFlow' := hFlow
  rcases hFlow' with ⟨hR₀, hab, hlen, _, hBa, hBb, _, hSlices⟩
  have hMesh' := hMesh
  rcases hMesh' with ⟨hy_L, hy_R, _, hIdxNe, hTriStar, _, _, _, _⟩
  have hR₀_pos : 0 < R₀ := by linarith
  have hR₀_nonneg : 0 ≤ R₀ := le_of_lt hR₀_pos

  
  have hLerpLen : ∀ θ : ℝ, (lerpChain2D P_a P_b θ).length = P_a.length := by
    intro θ
    simp [lerpChain2D, List.length_zipWith, ← hlen]

  have hZipGetD : ∀ (L₁ L₂ : List (ℝ × ℝ)), L₁.length = L₂.length →
      ∀ (θ : ℝ) (m : ℕ),
        (List.zipWith (fun u v : ℝ × ℝ => (1 - θ) • u + θ • v) L₁ L₂).getD m (0, 0) =
          (1 - θ) • L₁.getD m (0, 0) + θ • L₂.getD m (0, 0) := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ hL θ m
      cases L₂ with
      | nil => simp
      | cons _ _ => simp at hL
    | cons u us ih =>
      intro L₂ hL θ m
      cases L₂ with
      | nil => simp at hL
      | cons v vs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
        cases m with
        | zero => rfl
        | succ m' => exact ih vs hL θ m'

  have hConvAbsLt : ∀ {u v B θ : ℝ}, 0 ≤ θ → θ ≤ 1 → |u| < B → |v| < B →
      |(1 - θ) * u + θ * v| < B := by
    intro u v B θ hθ0 hθ1 hu hv
    have h1θ : 0 ≤ 1 - θ := by linarith
    have htri : |(1 - θ) * u + θ * v| ≤ (1 - θ) * |u| + θ * |v| := by
      calc |(1 - θ) * u + θ * v|
          ≤ |(1 - θ) * u| + |θ * v| := abs_add_le _ _
        _ = (1 - θ) * |u| + θ * |v| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg hθ0]
    rcases lt_or_eq_of_le hθ0 with hθ_pos | rfl
    · have h1 : (1 - θ) * |u| ≤ (1 - θ) * B := mul_le_mul_of_nonneg_left (le_of_lt hu) h1θ
      have h2 : θ * |v| < θ * B := mul_lt_mul_of_pos_left hv hθ_pos
      linarith
    · simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact hu

  have hZipBound : ∀ (L₁ L₂ : List (ℝ × ℝ)) (θ : ℝ),
      θ ∈ Set.Icc (0 : ℝ) 1 →
      (∀ p ∈ L₁, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      (∀ p ∈ L₂, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      ∀ q ∈ List.zipWith (fun u v : ℝ × ℝ => (1 - θ) • u + θ • v) L₁ L₂,
        |q.1| < R₀ / 2 ∧ |q.2| < R₀ / 2 := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ θ _ _ _ q hq
      simp at hq
    | cons u us ih =>
      intro L₂ θ hθ hB1 hB2 q hq
      cases L₂ with
      | nil => simp at hq
      | cons v vs =>
        simp only [List.zipWith_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq_rest
        · obtain ⟨hu1, hu2⟩ := hB1 u List.mem_cons_self
          obtain ⟨hv1, hv2⟩ := hB2 v List.mem_cons_self
          exact ⟨hConvAbsLt hθ.1 hθ.2 hu1 hv1, hConvAbsLt hθ.1 hθ.2 hu2 hv2⟩
        · exact ih vs θ hθ (fun p hp => hB1 p (List.mem_cons_of_mem u hp))
            (fun p hp => hB2 p (List.mem_cons_of_mem v hp)) q hq_rest

  have hLerpBound : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∀ q ∈ lerpChain2D P_a P_b θ, |q.1| < R₀ / 2 ∧ |q.2| < R₀ / 2 :=
    fun θ hθ => hZipBound P_a P_b θ hθ hBa hBb

  have hGetDBoundOfMem : ∀ (L : List (ℝ × ℝ)),
      (∀ p ∈ L, |p.1| ≤ R₀ ∧ |p.2| ≤ R₀) →
      ∀ m : ℕ, |(L.getD m (0, 0)).1| ≤ R₀ ∧ |(L.getD m (0, 0)).2| ≤ R₀ := by
    intro L
    induction L with
    | nil =>
      intro _ m
      simp [hR₀_nonneg]
    | cons p ps ih =>
      intro hL m
      cases m with
      | zero => exact hL p List.mem_cons_self
      | succ m' => exact ih (fun q hq => hL q (List.mem_cons_of_mem p hq)) m'

  have hVertBound : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℕ,
      |((slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ)).getD m (0, 0)).1| ≤ R₀ ∧
      |((slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ)).getD m (0, 0)).2| ≤ R₀ := by
    intro θ hθ
    apply hGetDBoundOfMem
    intro p hp
    simp only [slabMeshVerts2D, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hpQ | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := hLerpBound θ hθ p hpQ
      exact ⟨by linarith, by linarith⟩
    · simp [abs_of_pos hR₀_pos]
    · simp [abs_of_pos hR₀_pos]
    · simp [abs_of_pos hR₀_pos]
    · simp [abs_of_pos hR₀_pos]
    · exact ⟨by simp [abs_of_pos hR₀_pos], by linarith⟩
    · exact ⟨by simp [abs_of_pos hR₀_pos], by linarith⟩

  
  have hGetD_ge : ∀ (L : List (ℝ × ℝ)) (m : ℕ), L.length ≤ m → L.getD m (0, 0) = (0, 0) := by
    intro L
    induction L with
    | nil => intro m _; simp
    | cons _ ps ih =>
      intro m hm
      cases m with
      | zero => simp at hm
      | succ m' =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at hm
        exact ih m' hm

  let speedTerms : List ℝ :=
    (List.range P_a.length).map (fun m => dist (P_b.getD m (0, 0)) (P_a.getD m (0, 0)))
  let V_inf : ℝ := 1 + speedTerms.sum
  have hSpeedNonneg : ∀ x ∈ speedTerms, (0 : ℝ) ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    exact dist_nonneg
  have hV_one : 1 ≤ V_inf := by
    have hsum : 0 ≤ speedTerms.sum := List.sum_nonneg hSpeedNonneg
    dsimp only [V_inf]
    linarith
  have hV_pos : 0 < V_inf := by linarith

  have hDistPaPb : ∀ m : ℕ, dist (P_b.getD m (0, 0)) (P_a.getD m (0, 0)) ≤ V_inf := by
    intro m
    by_cases hm : m < P_a.length
    · have hmem : dist (P_b.getD m (0, 0)) (P_a.getD m (0, 0)) ∈ speedTerms :=
        List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
      have hle : dist (P_b.getD m (0, 0)) (P_a.getD m (0, 0)) ≤ speedTerms.sum :=
        List.single_le_sum hSpeedNonneg _ hmem
      dsimp only [V_inf]
      linarith
    · have hma : P_a.length ≤ m := by omega
      have hmb : P_b.length ≤ m := by omega
      rw [hGetD_ge P_a m hma, hGetD_ge P_b m hmb, dist_self]
      linarith

  have hLerpDist : ∀ (θ' θ'' : ℝ) (m : ℕ),
      dist ((lerpChain2D P_a P_b θ').getD m (0, 0))
           ((lerpChain2D P_a P_b θ'').getD m (0, 0)) ≤ V_inf * |θ' - θ''| := by
    intro θ' θ'' m
    dsimp only [lerpChain2D]
    rw [hZipGetD P_a P_b hlen θ' m, hZipGetD P_a P_b hlen θ'' m]
    let u := P_a.getD m (0, 0)
    let v := P_b.getD m (0, 0)
    change dist ((1 - θ') • u + θ' • v) ((1 - θ'') • u + θ'' • v) ≤ V_inf * |θ' - θ''|
    have hvu : dist v u ≤ V_inf := hDistPaPb m
    have hd1 : |v.1 - u.1| ≤ dist v u := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact le_max_left _ _
    have hd2 : |v.2 - u.2| ≤ dist v u := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact le_max_right _ _
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hc1 : (((1 - θ') • u + θ' • v).1 - ((1 - θ'') • u + θ'' • v).1) =
        (θ' - θ'') * (v.1 - u.1) := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    have hc2 : (((1 - θ') • u + θ' • v).2 - ((1 - θ'') • u + θ'' • v).2) =
        (θ' - θ'') * (v.2 - u.2) := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hc1, hc2, abs_mul, abs_mul]
    have h1 : |θ' - θ''| * |v.1 - u.1| ≤ V_inf * |θ' - θ''| := by
      calc |θ' - θ''| * |v.1 - u.1|
          ≤ |θ' - θ''| * dist v u := mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
        _ ≤ |θ' - θ''| * V_inf := mul_le_mul_of_nonneg_left hvu (abs_nonneg _)
        _ = V_inf * |θ' - θ''| := mul_comm _ _
    have h2 : |θ' - θ''| * |v.2 - u.2| ≤ V_inf * |θ' - θ''| := by
      calc |θ' - θ''| * |v.2 - u.2|
          ≤ |θ' - θ''| * dist v u := mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)
        _ ≤ |θ' - θ''| * V_inf := mul_le_mul_of_nonneg_left hvu (abs_nonneg _)
        _ = V_inf * |θ' - θ''| := mul_comm _ _
    exact max_le h1 h2

  have hVertDist : ∀ (θ' θ'' : ℝ) (m : ℕ),
      dist ((slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ')).getD m (0, 0))
           ((slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ'')).getD m (0, 0)) ≤
        V_inf * |θ' - θ''| := by
    intro θ' θ'' m
    dsimp only [slabMeshVerts2D]
    by_cases hm : m < P_a.length
    · have hm' : m < (lerpChain2D P_a P_b θ').length := by rwa [hLerpLen]
      have hm'' : m < (lerpChain2D P_a P_b θ'').length := by rwa [hLerpLen]
      rw [List.getD_append _ _ _ _ hm', List.getD_append _ _ _ _ hm'']
      exact hLerpDist θ' θ'' m
    · have hm_ge : P_a.length ≤ m := by omega
      have hm' : (lerpChain2D P_a P_b θ').length ≤ m := by rwa [hLerpLen]
      have hm'' : (lerpChain2D P_a P_b θ'').length ≤ m := by rwa [hLerpLen]
      rw [List.getD_append_right _ _ _ _ hm', List.getD_append_right _ _ _ _ hm'',
          hLerpLen θ', hLerpLen θ'', dist_self]
      exact mul_nonneg (le_of_lt hV_pos) (abs_nonneg _)

  
  let V_star := slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ_star)
  let triDet : List (ℝ × ℝ) → (ℕ × ℕ × ℕ × ℤ) → ℝ := fun V e =>
    det2D ((idxTri2D V e).2.1 - (idxTri2D V e).1) ((idxTri2D V e).2.2 - (idxTri2D V e).1)

  have hListPosMin : ∀ (L : List (ℕ × ℕ × ℕ × ℤ)) (f : (ℕ × ℕ × ℕ × ℤ) → ℝ),
      L ≠ [] → (∀ e ∈ L, 0 < f e) →
      ∃ μ : ℝ, 0 < μ ∧ ∀ e ∈ L, μ ≤ f e := by
    intro L f
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons e₀ rest ih =>
      intro _ hpos
      cases rest with
      | nil =>
        refine ⟨f e₀, hpos e₀ List.mem_cons_self, ?_⟩
        intro e he
        rcases List.mem_singleton.mp he with rfl
        exact le_rfl
      | cons e₁ rs =>
        obtain ⟨μ_r, hμ_r_pos, hμ_r_le⟩ :=
          ih (List.cons_ne_nil e₁ rs) (fun e he => hpos e (List.mem_cons_of_mem e₀ he))
        refine ⟨min (f e₀) μ_r, lt_min (hpos e₀ List.mem_cons_self) hμ_r_pos, ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he_rest
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (hμ_r_le e he_rest)

  obtain ⟨μ_star, hμ_pos, hμ_le⟩ :=
    hListPosMin idxTris (triDet V_star) hIdxNe (fun e he => (hTriStar e he).2.2.2.2)

  let δ : ℝ := μ_star / (256 * R₀ * V_inf)
  have hδ_pos : 0 < δ := div_pos hμ_pos (by positivity)
  have hδ_eq : 256 * R₀ * V_inf * δ = μ_star := by
    dsimp only [δ]
    field_simp [ne_of_gt hR₀_pos, ne_of_gt hV_pos]

  
  have hTriDetSign : ∀ (V : List (ℝ × ℝ)) (e : ℕ × ℕ × ℕ × ℤ),
      (e.2.2.2 = 1 ∨ e.2.2.2 = -1) →
      triDet V e = (e.2.2.2 : ℝ) *
        det2D (V.getD e.2.1 (0, 0) - V.getD e.1 (0, 0))
              (V.getD e.2.2.1 (0, 0) - V.getD e.1 (0, 0)) := by
    intro V e hσ
    rcases hσ with h1 | hm1
    · simp only [triDet, idxTri2D, h1, show (0 : ℤ) < 1 by decide, ↓reduceIte,
        Int.cast_one, one_mul]
    · simp only [triDet, idxTri2D, hm1, show ¬ (0 : ℤ) < -1 by decide, ↓reduceIte,
        Int.cast_neg, Int.cast_one, det2D, Prod.fst_sub, Prod.snd_sub]
      ring

  have hDetPerturb : ∀ (σ : ℤ) (u v u₀ v₀ : ℝ × ℝ),
      (σ = 1 ∨ σ = -1) →
      |u.1| ≤ 2 * R₀ → |u.2| ≤ 2 * R₀ →
      |v₀.1| ≤ 2 * R₀ → |v₀.2| ≤ 2 * R₀ →
      |(σ : ℝ) * det2D u v - (σ : ℝ) * det2D u₀ v₀| ≤
        4 * R₀ * (dist u u₀ + dist v v₀) := by
    intro σ u v u₀ v₀ hσ hu1 hu2 hv01 hv02
    have hRaw : |det2D u v - det2D u₀ v₀| ≤ 4 * R₀ * (dist u u₀ + dist v v₀) := by
      have hId : det2D u v - det2D u₀ v₀ =
          ((u.1 - u₀.1) * v₀.2 - (u.2 - u₀.2) * v₀.1) +
          (u.1 * (v.2 - v₀.2) - u.2 * (v.1 - v₀.1)) := by
        unfold det2D
        ring
      have hdu1 : |u.1 - u₀.1| ≤ dist u u₀ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hdu2 : |u.2 - u₀.2| ≤ dist u u₀ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
      have hdv1 : |v.1 - v₀.1| ≤ dist v v₀ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hdv2 : |v.2 - v₀.2| ≤ dist v v₀ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
      have hp1 : |(u.1 - u₀.1) * v₀.2| ≤ dist u u₀ * (2 * R₀) := by
        rw [abs_mul]
        exact mul_le_mul hdu1 hv02 (abs_nonneg _) dist_nonneg
      have hp2 : |(u.2 - u₀.2) * v₀.1| ≤ dist u u₀ * (2 * R₀) := by
        rw [abs_mul]
        exact mul_le_mul hdu2 hv01 (abs_nonneg _) dist_nonneg
      have hp3 : |u.1 * (v.2 - v₀.2)| ≤ (2 * R₀) * dist v v₀ := by
        rw [abs_mul]
        exact mul_le_mul hu1 hdv2 (abs_nonneg _) (by positivity)
      have hp4 : |u.2 * (v.1 - v₀.1)| ≤ (2 * R₀) * dist v v₀ := by
        rw [abs_mul]
        exact mul_le_mul hu2 hdv1 (abs_nonneg _) (by positivity)
      have htri1 : |((u.1 - u₀.1) * v₀.2 - (u.2 - u₀.2) * v₀.1) +
          (u.1 * (v.2 - v₀.2) - u.2 * (v.1 - v₀.1))| ≤
          |(u.1 - u₀.1) * v₀.2 - (u.2 - u₀.2) * v₀.1| +
          |u.1 * (v.2 - v₀.2) - u.2 * (v.1 - v₀.1)| := abs_add_le _ _
      have htri2 : |(u.1 - u₀.1) * v₀.2 - (u.2 - u₀.2) * v₀.1| ≤
          |(u.1 - u₀.1) * v₀.2| + |(u.2 - u₀.2) * v₀.1| := abs_sub _ _
      have htri3 : |u.1 * (v.2 - v₀.2) - u.2 * (v.1 - v₀.1)| ≤
          |u.1 * (v.2 - v₀.2)| + |u.2 * (v.1 - v₀.1)| := abs_sub _ _
      rw [hId]
      linarith
    rcases hσ with rfl | rfl
    · simpa only [Int.cast_one, one_mul] using hRaw
    · have hneg : ((-1 : ℤ) : ℝ) * det2D u v - ((-1 : ℤ) : ℝ) * det2D u₀ v₀ =
          -(det2D u v - det2D u₀ v₀) := by push_cast; ring
      rw [hneg, abs_neg]
      exact hRaw

  have hDistSub : ∀ (p q p₀ q₀ : ℝ × ℝ),
      dist (p - q) (p₀ - q₀) ≤ dist p p₀ + dist q q₀ := by
    intro p q p₀ q₀
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show (p - q) - (p₀ - q₀) = (p - p₀) - (q - q₀) by abel]
    exact norm_sub_le _ _

  have hDiffBound : ∀ {p q : ℝ × ℝ},
      |p.1| ≤ R₀ → |p.2| ≤ R₀ → |q.1| ≤ R₀ → |q.2| ≤ R₀ →
      |(p - q).1| ≤ 2 * R₀ ∧ |(p - q).2| ≤ 2 * R₀ := by
    intro p q hp1 hp2 hq1 hq2
    refine ⟨?_, ?_⟩
    · calc |p.1 - q.1| ≤ |p.1| + |q.1| := abs_sub _ _
        _ ≤ 2 * R₀ := by linarith
    · calc |p.2 - q.2| ≤ |p.2| + |q.2| := abs_sub _ _
        _ ≤ 2 * R₀ := by linarith

  
  refine ⟨δ, hδ_pos, ?_⟩
  intro θ₁ hθ₁ θ₂ hθ₂ hdist₁ hdist₂ hθ₁₂

  let Q₁ := lerpChain2D P_a P_b θ₁
  let Q₂ := lerpChain2D P_a P_b θ₂
  let V₁ := slabMeshVerts2D R₀ y_L y_R Q₁
  let V₂ := slabMeshVerts2D R₀ y_L y_R Q₂

  have hVertDist_θ : ∀ (θ' : ℝ), |θ' - θ_star| < δ → ∀ m : ℕ,
      dist ((slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ')).getD m (0, 0))
           (V_star.getD m (0, 0)) ≤ V_inf * δ := by
    intro θ' hθ' m
    exact le_trans (hVertDist θ' θ_star m)
      (mul_le_mul_of_nonneg_left (le_of_lt hθ') (le_of_lt hV_pos))

  
  have hPureDetLower : ∀ (θ' : ℝ), θ' ∈ Set.Icc (0 : ℝ) 1 → |θ' - θ_star| < δ →
      ∀ e ∈ idxTris, (15 / 16 : ℝ) * μ_star ≤
        triDet (slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ')) e := by
    intro θ' hθ'_Icc hθ'_lt e he
    let V' := slabMeshVerts2D R₀ y_L y_R (lerpChain2D P_a P_b θ')
    have hσ : e.2.2.2 = 1 ∨ e.2.2.2 = -1 := (hTriStar e he).2.2.2.1
    obtain ⟨ha'1, ha'2⟩ := hVertBound θ' hθ'_Icc e.1
    obtain ⟨hb'1, hb'2⟩ := hVertBound θ' hθ'_Icc e.2.1
    obtain ⟨ha01, ha02⟩ := hVertBound θ_star hθ_star e.1
    obtain ⟨hc01, hc02⟩ := hVertBound θ_star hθ_star e.2.2.1
    obtain ⟨hub1, hub2⟩ := hDiffBound hb'1 hb'2 ha'1 ha'2
    obtain ⟨hvc1, hvc2⟩ := hDiffBound hc01 hc02 ha01 ha02
    have hdu : dist (V'.getD e.2.1 (0, 0) - V'.getD e.1 (0, 0))
        (V_star.getD e.2.1 (0, 0) - V_star.getD e.1 (0, 0)) ≤ 2 * V_inf * δ := by
      have h := hDistSub (V'.getD e.2.1 (0, 0)) (V'.getD e.1 (0, 0))
        (V_star.getD e.2.1 (0, 0)) (V_star.getD e.1 (0, 0))
      have h1 := hVertDist_θ θ' hθ'_lt e.2.1
      have h2 := hVertDist_θ θ' hθ'_lt e.1
      linarith
    have hdv : dist (V'.getD e.2.2.1 (0, 0) - V'.getD e.1 (0, 0))
        (V_star.getD e.2.2.1 (0, 0) - V_star.getD e.1 (0, 0)) ≤ 2 * V_inf * δ := by
      have h := hDistSub (V'.getD e.2.2.1 (0, 0)) (V'.getD e.1 (0, 0))
        (V_star.getD e.2.2.1 (0, 0)) (V_star.getD e.1 (0, 0))
      have h1 := hVertDist_θ θ' hθ'_lt e.2.2.1
      have h2 := hVertDist_θ θ' hθ'_lt e.1
      linarith
    have hPert := hDetPerturb e.2.2.2
      (V'.getD e.2.1 (0, 0) - V'.getD e.1 (0, 0))
      (V'.getD e.2.2.1 (0, 0) - V'.getD e.1 (0, 0))
      (V_star.getD e.2.1 (0, 0) - V_star.getD e.1 (0, 0))
      (V_star.getD e.2.2.1 (0, 0) - V_star.getD e.1 (0, 0))
      hσ hub1 hub2 hvc1 hvc2
    rw [← hTriDetSign V' e hσ, ← hTriDetSign V_star e hσ] at hPert
    have hBound4 : 4 * R₀ *
        (dist (V'.getD e.2.1 (0, 0) - V'.getD e.1 (0, 0))
              (V_star.getD e.2.1 (0, 0) - V_star.getD e.1 (0, 0)) +
         dist (V'.getD e.2.2.1 (0, 0) - V'.getD e.1 (0, 0))
              (V_star.getD e.2.2.1 (0, 0) - V_star.getD e.1 (0, 0))) ≤
        16 * R₀ * V_inf * δ := by
      have hsum : dist (V'.getD e.2.1 (0, 0) - V'.getD e.1 (0, 0))
            (V_star.getD e.2.1 (0, 0) - V_star.getD e.1 (0, 0)) +
          dist (V'.getD e.2.2.1 (0, 0) - V'.getD e.1 (0, 0))
            (V_star.getD e.2.2.1 (0, 0) - V_star.getD e.1 (0, 0)) ≤ 4 * V_inf * δ := by linarith
      have hm := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 4 * R₀ by positivity)
      linarith
    have hBase : μ_star ≤ triDet V_star e := hμ_le e he
    have hAbsLo := (abs_le.mp hPert).1
    linarith [hδ_eq]

  have hDet₁_half : ∀ e ∈ idxTris, μ_star / 2 ≤ triDet V₁ e := by
    intro e he
    have h15 := hPureDetLower θ₁ hθ₁ hdist₁ e he
    linarith [hμ_pos]

  have hDet₂_pos : ∀ e ∈ idxTris, 0 < triDet V₂ e := by
    intro e he
    have h15 := hPureDetLower θ₂ hθ₂ hdist₂ e he
    linarith [hμ_pos]

  
  have hDetMid_pos : ∀ e ∈ idxTris,
      0 < (e.2.2.2 : ℝ) *
        det2D (V₁.getD e.2.1 (0, 0) - V₁.getD e.1 (0, 0))
              (V₂.getD e.2.2.1 (0, 0) - V₂.getD e.2.1 (0, 0)) := by
    intro e he
    have hσ : e.2.2.2 = 1 ∨ e.2.2.2 = -1 := (hTriStar e he).2.2.2.1
    obtain ⟨ha11, ha12⟩ := hVertBound θ₁ hθ₁ e.1
    obtain ⟨hb11, hb12⟩ := hVertBound θ₁ hθ₁ e.2.1
    obtain ⟨hb01, hb02⟩ := hVertBound θ_star hθ_star e.2.1
    obtain ⟨hc01, hc02⟩ := hVertBound θ_star hθ_star e.2.2.1
    obtain ⟨hub1, hub2⟩ := hDiffBound hb11 hb12 ha11 ha12
    obtain ⟨hvcb1, hvcb2⟩ := hDiffBound hc01 hc02 hb01 hb02
    have hdu : dist (V₁.getD e.2.1 (0, 0) - V₁.getD e.1 (0, 0))
        (V_star.getD e.2.1 (0, 0) - V_star.getD e.1 (0, 0)) ≤ 2 * V_inf * δ := by
      have h := hDistSub (V₁.getD e.2.1 (0, 0)) (V₁.getD e.1 (0, 0))
        (V_star.getD e.2.1 (0, 0)) (V_star.getD e.1 (0, 0))
      have h1 := hVertDist_θ θ₁ hdist₁ e.2.1
      have h2 := hVertDist_θ θ₁ hdist₁ e.1
      linarith
    have hdv : dist (V₂.getD e.2.2.1 (0, 0) - V₂.getD e.2.1 (0, 0))
        (V_star.getD e.2.2.1 (0, 0) - V_star.getD e.2.1 (0, 0)) ≤ 2 * V_inf * δ := by
      have h := hDistSub (V₂.getD e.2.2.1 (0, 0)) (V₂.getD e.2.1 (0, 0))
        (V_star.getD e.2.2.1 (0, 0)) (V_star.getD e.2.1 (0, 0))
      have h1 := hVertDist_θ θ₂ hdist₂ e.2.2.1
      have h2 := hVertDist_θ θ₂ hdist₂ e.2.1
      linarith
    have hPert := hDetPerturb e.2.2.2
      (V₁.getD e.2.1 (0, 0) - V₁.getD e.1 (0, 0))
      (V₂.getD e.2.2.1 (0, 0) - V₂.getD e.2.1 (0, 0))
      (V_star.getD e.2.1 (0, 0) - V_star.getD e.1 (0, 0))
      (V_star.getD e.2.2.1 (0, 0) - V_star.getD e.2.1 (0, 0))
      hσ hub1 hub2 hvcb1 hvcb2
    have hSameStar : det2D (V_star.getD e.2.1 (0, 0) - V_star.getD e.1 (0, 0))
        (V_star.getD e.2.2.1 (0, 0) - V_star.getD e.2.1 (0, 0)) =
        det2D (V_star.getD e.2.1 (0, 0) - V_star.getD e.1 (0, 0))
          (V_star.getD e.2.2.1 (0, 0) - V_star.getD e.1 (0, 0)) := by
      simp only [det2D, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [hSameStar, ← hTriDetSign V_star e hσ] at hPert
    have hBound4 : 4 * R₀ *
        (dist (V₁.getD e.2.1 (0, 0) - V₁.getD e.1 (0, 0))
              (V_star.getD e.2.1 (0, 0) - V_star.getD e.1 (0, 0)) +
         dist (V₂.getD e.2.2.1 (0, 0) - V₂.getD e.2.1 (0, 0))
              (V_star.getD e.2.2.1 (0, 0) - V_star.getD e.2.1 (0, 0))) ≤
        16 * R₀ * V_inf * δ := by
      have hsum : dist (V₁.getD e.2.1 (0, 0) - V₁.getD e.1 (0, 0))
            (V_star.getD e.2.1 (0, 0) - V_star.getD e.1 (0, 0)) +
          dist (V₂.getD e.2.2.1 (0, 0) - V₂.getD e.2.1 (0, 0))
            (V_star.getD e.2.2.1 (0, 0) - V_star.getD e.2.1 (0, 0)) ≤ 4 * V_inf * δ := by linarith
      have hm := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 4 * R₀ by positivity)
      linarith
    have hBase : μ_star ≤ triDet V_star e := hμ_le e he
    have hAbsLo := (abs_le.mp hPert).1
    linarith [hδ_eq, hμ_pos]

  
  have hMesh₁ : IsIndexedSquareMesh2D R₀ y_L y_R Q₁ idxTris := by
    refine (freudenthal_2d_slice_bijection_and_mesh_transfer
      R₀ y_L y_R μ_star (V_inf * δ) (lerpChain2D P_a P_b θ_star) Q₁ idxTris
      hR₀ hμ_pos (by positivity) (by linarith [hδ_eq, hμ_pos])
      (by rw [hLerpLen, hLerpLen])
      (hSlices θ₁ hθ₁).1
      (hLerpBound θ_star hθ_star)
      (hLerpBound θ₁ hθ₁)
      ?_ hMesh hμ_le).1
    intro m
    exact le_trans (hLerpDist θ₁ θ_star m)
      (mul_le_mul_of_nonneg_left (le_of_lt hdist₁) (le_of_lt hV_pos))

  
  have hDist₁₂ : |θ₂ - θ₁| ≤ 2 * δ := by
    have htri : |θ₂ - θ₁| ≤ |θ₂ - θ_star| + |θ₁ - θ_star| := by
      calc |θ₂ - θ₁| = |(θ₂ - θ_star) - (θ₁ - θ_star)| := by ring_nf
        _ ≤ |θ₂ - θ_star| + |θ₁ - θ_star| := abs_sub _ _
    linarith

  obtain ⟨_, G, hG_props⟩ :=
    freudenthal_2d_slice_bijection_and_mesh_transfer
      R₀ y_L y_R (μ_star / 2) (2 * V_inf * δ) Q₁ Q₂ idxTris
      hR₀ (half_pos hμ_pos) (by positivity) (by linarith [hδ_eq])
      (by dsimp only [Q₁, Q₂]; rw [hLerpLen, hLerpLen])
      (hSlices θ₂ hθ₂).1
      (hLerpBound θ₁ hθ₁)
      (hLerpBound θ₂ hθ₂)
      (fun m => by
        calc dist (Q₂.getD m (0, 0)) (Q₁.getD m (0, 0))
            ≤ V_inf * |θ₂ - θ₁| := hLerpDist θ₂ θ₁ m
          _ ≤ V_inf * (2 * δ) := mul_le_mul_of_nonneg_left hDist₁₂ (le_of_lt hV_pos)
          _ = 2 * V_inf * δ := by ring)
      hMesh₁ hDet₁_half

  
  let t₁ : ℝ := (1 - θ₁) * a + θ₁ * b
  let t₂ : ℝ := (1 - θ₂) * a + θ₂ * b
  have ht₁₂ : t₁ < t₂ := by
    have hdiff : t₂ - t₁ = (θ₂ - θ₁) * (b - a) := by
      dsimp only [t₁, t₂]
      ring
    have hpos : 0 < (θ₂ - θ₁) * (b - a) :=
      mul_pos (sub_pos.mpr hθ₁₂) (sub_pos.mpr hab)
    linarith
  have ht₂_hi : t₂ ≤ z_hi := by
    have h1θ₂ : 0 ≤ 1 - θ₂ := by linarith [hθ₂.2]
    have hle_b : t₂ ≤ b := by
      have hdiff : b - t₂ = (1 - θ₂) * (b - a) := by
        dsimp only [t₂]
        ring
      have hnn : 0 ≤ (1 - θ₂) * (b - a) := mul_nonneg h1θ₂ (le_of_lt (sub_pos.mpr hab))
      linarith
    exact le_trans hle_b hb_hi

  obtain ⟨Φ, Φ_inv, hPL, hΦ_inv⟩ :=
    level_preserving_subslab_box_pl_extension
      hBoxExt hTetProps hStaticPart
      R₀ y_L y_R t₁ t₂ z_hi Q₁ Q₂ idxTris v_top G
      hR₀ ht₁₂ ht₂_hi hz_top hv_x hv_y
      (by dsimp only [Q₁, Q₂]; rw [hLerpLen, hLerpLen])
      hMesh₁ hDet₂_pos hDetMid_pos
      (fun lam hlam => (hG_props lam hlam).1)
      (fun lam hlam => (hG_props lam hlam).2.1)
      (fun lam hlam => (hG_props lam hlam).2.2)

  
  have hImg : Φ '' hybridSweepSurf S Q₂ t₂ z_hi v_top = hybridSweepSurf S Q₁ t₁ z_hi v_top :=
    positive_parallel_trapezoid_hybrid_sweep_image
      S R₀ a b z_hi y_L y_R θ₁ θ₂ P_a P_b idxTris v_top G Φ Φ_inv
      hFlow hb_hi hz_top hθ₁ hθ₂ hθ₁₂ hMesh₁
      (fun lam hlam => (hG_props lam hlam).2.2)
      hPL.2.2.1 hPL.2.2.2.1 hΦ_inv

  exact ⟨Φ, Φ_inv, hPL, hImg⟩


theorem slab_polygon_flow_hybrid_sweep_step (hPL_comp : ∀ (Φ₁ Φ₁_inv Φ₂ Φ₂_inv : R3 → R3),
      IsGlobalPLHomeoR3 Φ₁ Φ₁_inv →
      IsGlobalPLHomeoR3 Φ₂ Φ₂_inv →
      IsGlobalPLHomeoR3 (Φ₂ ∘ Φ₁) (Φ₁_inv ∘ Φ₂_inv))
    (hBoxExt : BoxTetExtensionSpec)
    (hPoly2D : RelPolyHomeo2DSpec)
    (S : Set R3) (R₀ a b z_hi : ℝ) (P_a P_b : List (ℝ × ℝ)) (v_top : R3)
    (hFlow : ValidSlabPolygonFlow S R₀ a b P_a P_b)
    (hb_hi : b ≤ z_hi)
    (hz_top : z_hi < v_top 2)
    (hv_x : |v_top 0| < R₀ / 2)
    (hv_y : |v_top 1| < R₀ / 2) :
    ∃ Φ Φ_inv : R3 → R3,
      IsGlobalPLHomeoR3 Φ Φ_inv ∧
      Φ '' hybridSweepSurf S P_b b z_hi v_top = hybridSweepSurf S P_a a z_hi v_top :=
by
  classical
  
  have hInnerMkR3 : ∀ (u v w : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 u v w) x = u * x 0 + v * x 1 + w * x 2 := by
    intro u v w x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hCubeCellEq : ∀ R : ℝ, polyCellSet (pullbackCubePlanes R) = closedCube3 R := by
    intro R
    ext x
    change (∀ p ∈ pullbackCubePlanes R, inner ℝ p.1 x ≤ p.2) ↔ (∀ i : Fin 3, |x i| ≤ R)
    simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, hInnerMkR3]
    constructor
    · rintro ⟨h0p, h0m, h1p, h1m, h2p, h2m⟩ i
      fin_cases i
      · change |x 0| ≤ R; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |x 1| ≤ R; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change |x 2| ≤ R; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro hx
      obtain ⟨h0a, h0b⟩ := abs_le.mp (hx 0)
      obtain ⟨h1a, h1b⟩ := abs_le.mp (hx 1)
      obtain ⟨h2a, h2b⟩ := abs_le.mp (hx 2)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hOpenCube : ∀ R : ℝ, IsOpen (openCube3 R) := by
    intro R
    have hEq : openCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| < R} := by
      ext x
      simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hPA_id : ∀ R : ℝ, 0 < R → IsPiecewiseAffineMapOn (closedCube3 R) (fun x => x) := by
    intro R hR
    refine ⟨continuousOn_id, [pullbackCubePlanes R], ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rw [List.mem_singleton.mp hH, hCubeCellEq R]
      have hSub : openCube3 R ⊆ closedCube3 R := fun _ hx i => le_of_lt (hx i)
      have hZero : (0 : R3) ∈ openCube3 R := fun i => by simp [hR]
      exact ⟨0, interior_maximal hSub (hOpenCube R) hZero⟩
    · intro i j hij
      exfalso
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact hij (Fin.ext (by omega))
    · ext x
      change x ∈ closedCube3 R ↔ ∃ H ∈ [pullbackCubePlanes R], x ∈ polyCellSet H
      simp only [List.mem_singleton, exists_eq_left, hCubeCellEq R]
    · intro H _
      exact ⟨AffineMap.id ℝ R3, fun _ _ => rfl⟩
  have hPL_id : IsGlobalPLHomeoR3 (fun x => x) (fun x => x) :=
    ⟨continuous_id, continuous_id, fun _ => rfl, fun _ => rfl,
      fun R hR => ⟨hPA_id R hR, hPA_id R hR⟩⟩
  have hPL_symm : ∀ {Φ Φ_inv : R3 → R3},
      IsGlobalPLHomeoR3 Φ Φ_inv → IsGlobalPLHomeoR3 Φ_inv Φ := by
    rintro Φ Φ_inv ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, h4, h3, fun R hR => ⟨(h5 R hR).2, (h5 R hR).1⟩⟩

  let Surf : ℝ → Set R3 := fun θ =>
    hybridSweepSurf S (lerpChain2D P_a P_b θ) ((1 - θ) * a + θ * b) z_hi v_top
  let Rel : ℝ → ℝ → Prop := fun θ₁ θ₂ =>
    ∃ Φ Φ_inv : R3 → R3, IsGlobalPLHomeoR3 Φ Φ_inv ∧ Φ '' Surf θ₂ = Surf θ₁

  have hRelRefl : ∀ θ : ℝ, Rel θ θ := by
    intro θ
    refine ⟨fun x => x, fun x => x, hPL_id, ?_⟩
    exact Set.image_id' _
  have hRelSymm : ∀ {θ₁ θ₂ : ℝ}, Rel θ₁ θ₂ → Rel θ₂ θ₁ := by
    rintro θ₁ θ₂ ⟨Φ, Φ_inv, hPL, hImg⟩
    refine ⟨Φ_inv, Φ, hPL_symm hPL, ?_⟩
    rw [← hImg, Set.image_image]
    simp only [hPL.2.2.1, Set.image_id']
  have hRelTrans : ∀ {θ₁ θ₂ θ₃ : ℝ}, Rel θ₁ θ₂ → Rel θ₂ θ₃ → Rel θ₁ θ₃ := by
    rintro θ₁ θ₂ θ₃ ⟨Φ₁, Φ₁_inv, hPL₁, hImg₁⟩ ⟨Φ₂, Φ₂_inv, hPL₂, hImg₂⟩
    refine ⟨Φ₁ ∘ Φ₂, Φ₂_inv ∘ Φ₁_inv, hPL_comp Φ₂ Φ₂_inv Φ₁ Φ₁_inv hPL₂ hPL₁, ?_⟩
    rw [Set.image_comp, hImg₂, hImg₁]

  rcases hFlow with ⟨hR₀, _, hlen, _, hBa, hBb, hPar, hSlices⟩
  have hFlowFull : ValidSlabPolygonFlow S R₀ a b P_a P_b :=
    ⟨hR₀, ‹a < b›, hlen, ‹3 ≤ P_a.length›, hBa, hBb, hPar, hSlices⟩

  have hZipZero : ∀ (L₁ L₂ : List (ℝ × ℝ)), L₁.length = L₂.length →
      List.zipWith (fun u v : ℝ × ℝ => (1 - (0 : ℝ)) • u + (0 : ℝ) • v) L₁ L₂ = L₁ := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ hL
      cases L₂ <;> simp at hL ⊢
    | cons u us ih =>
      intro L₂ hL
      cases L₂ with
      | nil => simp at hL
      | cons v vs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
        rw [List.zipWith_cons_cons, ih vs hL]
        simp
  have hZipOne : ∀ (L₁ L₂ : List (ℝ × ℝ)), L₁.length = L₂.length →
      List.zipWith (fun u v : ℝ × ℝ => (1 - (1 : ℝ)) • u + (1 : ℝ) • v) L₁ L₂ = L₂ := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ hL
      cases L₂ <;> simp at hL ⊢
    | cons u us ih =>
      intro L₂ hL
      cases L₂ with
      | nil => simp at hL
      | cons v vs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
        rw [List.zipWith_cons_cons, ih vs hL]
        simp
  have hSurf0 : Surf 0 = hybridSweepSurf S P_a a z_hi v_top := by
    dsimp only [Surf, lerpChain2D]
    rw [hZipZero P_a P_b hlen]
    have hz0 : (1 - (0 : ℝ)) * a + (0 : ℝ) * b = a := by ring
    rw [hz0]
  have hSurf1 : Surf 1 = hybridSweepSurf S P_b b z_hi v_top := by
    dsimp only [Surf, lerpChain2D]
    rw [hZipOne P_a P_b hlen]
    have hz1 : (1 - (1 : ℝ)) * a + (1 : ℝ) * b = b := by ring
    rw [hz1]

  
  have hConvAbsLt : ∀ {u v B θ : ℝ}, 0 ≤ θ → θ ≤ 1 → |u| < B → |v| < B →
      |(1 - θ) * u + θ * v| < B := by
    intro u v B θ hθ0 hθ1 hu hv
    have h1θ : 0 ≤ 1 - θ := by linarith
    have htri : |(1 - θ) * u + θ * v| ≤ (1 - θ) * |u| + θ * |v| := by
      calc |(1 - θ) * u + θ * v|
          ≤ |(1 - θ) * u| + |θ * v| := abs_add_le _ _
        _ = (1 - θ) * |u| + θ * |v| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg hθ0]
    rcases lt_or_eq_of_le hθ0 with hθ_pos | rfl
    · have h1 : (1 - θ) * |u| ≤ (1 - θ) * B := mul_le_mul_of_nonneg_left (le_of_lt hu) h1θ
      have h2 : θ * |v| < θ * B := mul_lt_mul_of_pos_left hv hθ_pos
      linarith
    · simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact hu
  have hZipBound : ∀ (L₁ L₂ : List (ℝ × ℝ)) (θ : ℝ),
      θ ∈ Set.Icc (0 : ℝ) 1 →
      (∀ p ∈ L₁, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      (∀ p ∈ L₂, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      ∀ q ∈ List.zipWith (fun u v : ℝ × ℝ => (1 - θ) • u + θ • v) L₁ L₂,
        |q.1| < R₀ / 2 ∧ |q.2| < R₀ / 2 := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ θ _ _ _ q hq
      simp at hq
    | cons u us ih =>
      intro L₂ θ hθ hB1 hB2 q hq
      cases L₂ with
      | nil => simp at hq
      | cons v vs =>
        simp only [List.zipWith_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq_rest
        · obtain ⟨hu1, hu2⟩ := hB1 u List.mem_cons_self
          obtain ⟨hv1, hv2⟩ := hB2 v List.mem_cons_self
          exact ⟨hConvAbsLt hθ.1 hθ.2 hu1 hv1, hConvAbsLt hθ.1 hθ.2 hu2 hv2⟩
        · exact ih vs θ hθ (fun p hp => hB1 p (List.mem_cons_of_mem u hp))
            (fun p hp => hB2 p (List.mem_cons_of_mem v hp)) q hq_rest

  obtain ⟨hTetProps, hStaticPart⟩ := static_box_kf_and_cone_tet_partition
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle

  have hLocalStep : ∀ t : ℝ, ∃ δ : ℝ, 0 < δ ∧
      (t ∈ Set.Icc (0 : ℝ) 1 →
        ∀ θ₁ ∈ Set.Icc (0 : ℝ) 1, ∀ θ₂ ∈ Set.Icc (0 : ℝ) 1,
          |θ₁ - t| < δ → |θ₂ - t| < δ → Rel θ₁ θ₂) := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · have hSimp_t : IsSimplePoly2D (lerpChain2D P_a P_b t) := (hSlices t ht).1
      have hBound_t : ∀ p ∈ lerpChain2D P_a P_b t, |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2 :=
        hZipBound P_a P_b t ht hBa hBb
      obtain ⟨y_L, y_R, idxTris, hMesh_t⟩ :=
        square_conforming_mesh_around_simple_polygon hWind hPoly2D R₀
          (lerpChain2D P_a P_b t) hR₀ hSimp_t hBound_t
      obtain ⟨δ, hδ_pos, hδ_step⟩ :=
        subslab_perturbation_hybrid_sweep_step hBoxExt hTetProps hStaticPart
          S R₀ a b z_hi y_L y_R t P_a P_b idxTris v_top
          hFlowFull hb_hi hz_top hv_x hv_y ht hMesh_t
      refine ⟨δ, hδ_pos, fun _ θ₁ hθ₁ θ₂ hθ₂ hd1 hd2 => ?_⟩
      rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
      · exact hδ_step θ₁ hθ₁ θ₂ hθ₂ hd1 hd2 hlt
      · exact hRelRefl θ₁
      · exact hRelSymm (hδ_step θ₂ hθ₂ θ₁ hθ₁ hd2 hd1 hgt)
    · exact ⟨1, zero_lt_one, fun ht_mem => absurd ht_mem ht⟩
  choose δF hδF_pos hδF_rel using hLocalStep

  let Reach : ℝ → Prop := fun t => Rel 0 t
  let U₁ : Set ℝ := ⋃ t ∈ {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ Reach t}, Metric.ball t (δF t / 2)
  let U₂ : Set ℝ := ⋃ t ∈ {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ Reach t}, Metric.ball t (δF t / 2)
  have hOpen_U₁ : IsOpen U₁ := isOpen_biUnion fun t _ => Metric.isOpen_ball
  have hOpen_U₂ : IsOpen U₂ := isOpen_biUnion fun t _ => Metric.isOpen_ball
  have hDisj_U : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [U₁, U₂, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq] at hx₁ hx₂
    rcases hx₁ with ⟨t₁, ⟨ht₁_Icc, hReach₁⟩, hx_t₁⟩
    rcases hx₂ with ⟨t₂, ⟨ht₂_Icc, hNotReach₂⟩, hx_t₂⟩
    have hDist_t : |t₁ - t₂| < δF t₁ / 2 + δF t₂ / 2 := by
      have htri : |t₁ - t₂| ≤ |x - t₁| + |x - t₂| := by
        calc |t₁ - t₂| = |(t₁ - x) + (x - t₂)| := by ring_nf
          _ ≤ |t₁ - x| + |x - t₂| := abs_add_le _ _
          _ = |x - t₁| + |x - t₂| := by rw [abs_sub_comm]
      linarith
    rcases le_total (δF t₁) (δF t₂) with hle | hge
    · have h1 : |t₁ - t₂| < δF t₂ := by linarith
      have h2 : |t₂ - t₂| < δF t₂ := by simp [hδF_pos t₂]
      exact hNotReach₂ (hRelTrans hReach₁ (hδF_rel t₂ ht₂_Icc t₁ ht₁_Icc t₂ ht₂_Icc h1 h2))
    · have h1 : |t₁ - t₁| < δF t₁ := by simp [hδF_pos t₁]
      have h2 : |t₂ - t₁| < δF t₁ := by rw [abs_sub_comm]; linarith
      exact hNotReach₂ (hRelTrans hReach₁ (hδF_rel t₁ ht₁_Icc t₁ ht₁_Icc t₂ ht₂_Icc h1 h2))
  have hCover_Icc : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
    intro t ht
    have ht_ball : t ∈ Metric.ball t (δF t / 2) := by
      rw [Metric.mem_ball, dist_self]
      exact half_pos (hδF_pos t)
    by_cases hR : Reach t
    · left
      exact Set.mem_biUnion ⟨ht, hR⟩ ht_ball
    · right
      exact Set.mem_biUnion ⟨ht, hR⟩ ht_ball
  have hZero_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hOne_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hNonemp_Icc : (Set.Icc (0 : ℝ) 1 ∩ U₁).Nonempty := by
    refine ⟨0, hZero_Icc, ?_⟩
    refine Set.mem_biUnion ⟨hZero_Icc, hRelRefl 0⟩ ?_
    rw [Metric.mem_ball, dist_self]
    exact half_pos (hδF_pos 0)
  have hSub_U₁ : Set.Icc (0 : ℝ) 1 ⊆ U₁ :=
    isPreconnected_Icc.subset_left_of_subset_union hOpen_U₁ hOpen_U₂ hDisj_U hCover_Icc hNonemp_Icc
  have hOne_U₁ : (1 : ℝ) ∈ U₁ := hSub_U₁ hOne_Icc
  simp only [U₁, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq] at hOne_U₁
  rcases hOne_U₁ with ⟨t_star, ⟨ht_star_Icc, hReach_star⟩, h1_dist⟩
  have hδ_star : 0 < δF t_star := hδF_pos t_star
  have hRel_star_1 : Rel t_star 1 :=
    hδF_rel t_star ht_star_Icc t_star ht_star_Icc 1 hOne_Icc
      (by simp [hδ_star]) (by linarith)
  obtain ⟨Φ, Φ_inv, hPL, hImg⟩ := hRelTrans hReach_star hRel_star_1
  rw [hSurf1, hSurf0] at hImg
  exact ⟨Φ, Φ_inv, hPL, hImg⟩


theorem unit_sq_span_chain_subdiv_and_half_polys : (∀ (K : ℕ) (yL_tgt yR_tgt : ℝ),
      2 ≤ K →
      |yL_tgt| < 1 →
      |yR_tgt| < 1 →
      let I_sq := subdivSegChain2D K (-1, yL_tgt) (1, yR_tgt)
      I_sq.length = K ∧
      (∀ h0 : 0 < I_sq.length, I_sq[0]'h0 = (-1, yL_tgt)) ∧
      (∀ hL : I_sq.length - 1 < I_sq.length, I_sq[I_sq.length - 1]'hL = (1, yR_tgt)) ∧
      polyChainSet2D I_sq = segment ℝ (-1, yL_tgt) (1, yR_tgt) ∧
      IsUnitSqSpanChain I_sq) ∧
    (∀ C : List (ℝ × ℝ),
      IsUnitSqSpanChain C →
      IsPosOrientedSimplePoly2D (unitSqTopPoly C) ∧
      IsPosOrientedSimplePoly2D (unitSqBotPoly C)) :=
by
  classical

  
  
  
  have hGetIdx : ∀ {α : Type} {L : List α} {m n : ℕ} {hm : m < L.length} {hn : n < L.length},
      m = n → L[m]'hm = L[n]'hn := by
    rintro _ _ _ _ _ _ rfl; rfl

  have hIdxArith : ∀ (K idx : ℕ), 2 ≤ K → idx < K - 1 →
      idx < K ∧ idx + 1 < K ∧ idx < K + 2 ∧ idx + 1 < K + 2 ∧ 0 < K + 2 ∧
      (K - 2 - idx) < K - 1 ∧
      K - 1 - (K - 2 - idx) = idx + 1 ∧
      K - 2 - (K - 2 - idx) = idx ∧
      K - 1 - (idx + 1) = K - 2 - idx ∧
      K - 1 - idx = (K - 2 - idx) + 1 := by
    intro K idx h2 hlt; omega

  have hPairIdxArith : ∀ (K a b : ℕ), 2 ≤ K → a < K - 1 → b < K - 1 →
      (a + 1 = b → (K - 2 - b) + 1 = K - 2 - a ∧ K - 2 - a = K - 1 - b) ∧
      (a + 1 < b → (K - 2 - b) + 1 < K - 2 - a) := by
    intro K a b h2 ha hb; omega

  have hMapChain : ∀ (f : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (C : List (ℝ × ℝ)),
      ⇑f '' polyChainSet2D C = polyChainSet2D (C.map f) := by
    intro f C
    unfold polyChainSet2D
    rw [Set.image_iUnion]
    ext q
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hq⟩
      refine ⟨⟨i.val, by simp⟩, ?_⟩
      rw [image_segment ℝ f] at hq
      simpa only [List.getElem_map] using hq
    · rintro ⟨i, hq⟩
      refine ⟨⟨i.val, by simpa using i.isLt⟩, ?_⟩
      rw [image_segment ℝ f]
      simpa only [List.getElem_map] using hq

  
  
  
  have hPart1 : ∀ (K : ℕ) (yL_tgt yR_tgt : ℝ),
      2 ≤ K →
      |yL_tgt| < 1 →
      |yR_tgt| < 1 →
      let I_sq := subdivSegChain2D K (-1, yL_tgt) (1, yR_tgt)
      I_sq.length = K ∧
      (∀ h0 : 0 < I_sq.length, I_sq[0]'h0 = (-1, yL_tgt)) ∧
      (∀ hL : I_sq.length - 1 < I_sq.length, I_sq[I_sq.length - 1]'hL = (1, yR_tgt)) ∧
      polyChainSet2D I_sq = segment ℝ (-1, yL_tgt) (1, yR_tgt) ∧
      IsUnitSqSpanChain I_sq := by
    intro K yL_tgt yR_tgt hK2 hyL_tgt_lt hyR_tgt_lt
    dsimp only
    let qL_tgt : ℝ × ℝ := (-1, yL_tgt)
    let qR_tgt : ℝ × ℝ := (1, yR_tgt)
    let N_seg : ℕ := K - 1
    have hN_pos : 0 < N_seg := by omega
    have hN_rpos : (0 : ℝ) < (N_seg : ℝ) := Nat.cast_pos.mpr hN_pos
    have hN_rne : (N_seg : ℝ) ≠ 0 := ne_of_gt hN_rpos
    have hI_len : (subdivSegChain2D K qL_tgt qR_tgt).length = K := by
      simp [subdivSegChain2D]
    have hI_get : ∀ (j : ℕ) (hj : j < (subdivSegChain2D K qL_tgt qR_tgt).length),
        (subdivSegChain2D K qL_tgt qR_tgt)[j]'hj =
          (1 - (j : ℝ) / (N_seg : ℝ)) • qL_tgt + ((j : ℝ) / (N_seg : ℝ)) • qR_tgt := by
      intro j hj
      simp [subdivSegChain2D, N_seg]
    generalize subdivSegChain2D K (-1, yL_tgt) (1, yR_tgt) = I_sq at hI_len hI_get ⊢
    have hI_0 : ∀ h0I : 0 < I_sq.length, I_sq[0]'h0I = qL_tgt := by
      intro h0I
      rw [hI_get]
      simp
    have hI_last : ∀ hLI : I_sq.length - 1 < I_sq.length, I_sq[I_sq.length - 1]'hLI = qR_tgt := by
      intro hLI
      rw [hI_get]
      have hidx : I_sq.length - 1 = N_seg := by omega
      rw [hidx, div_self hN_rne]
      simp
    have hChordFst : ∀ s : ℝ, ((1 - s) • qL_tgt + s • qR_tgt).1 = 2 * s - 1 := by
      intro s; dsimp [qL_tgt, qR_tgt]; ring
    have hChordInj : ∀ s₁ s₂ : ℝ,
        (1 - s₁) • qL_tgt + s₁ • qR_tgt = (1 - s₂) • qL_tgt + s₂ • qR_tgt → s₁ = s₂ := by
      intro s₁ s₂ heq
      have h1 := congrArg Prod.fst heq
      rw [hChordFst, hChordFst] at h1
      linarith
    have hISegChar : ∀ (i : ℕ) (hi : i < K - 1) (p : ℝ × ℝ),
        p ∈ segment ℝ (I_sq[i]'(by omega)) (I_sq[i + 1]'(by omega)) ↔
          ∃ s ∈ Set.Icc ((i : ℝ) / (N_seg : ℝ)) (((i + 1 : ℕ) : ℝ) / (N_seg : ℝ)),
            p = (1 - s) • qL_tgt + s • qR_tgt := by
      intro i hi p
      rw [segment_eq_image]
      constructor
      · rintro ⟨α, ⟨hα0, hα1⟩, rfl⟩
        rw [hI_get i (by omega), hI_get (i + 1) (by omega)]
        let t₀ : ℝ := (i : ℝ) / (N_seg : ℝ)
        let t₁ : ℝ := ((i + 1 : ℕ) : ℝ) / (N_seg : ℝ)
        have ht_le : t₀ ≤ t₁ := by
          dsimp [t₀, t₁]
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (le_of_lt hN_rpos)
        refine ⟨(1 - α) * t₀ + α * t₁, ⟨?_, ?_⟩, ?_⟩
        · calc t₀ = (1 - α) * t₀ + α * t₀ := by ring
            _ ≤ (1 - α) * t₀ + α * t₁ :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left ht_le hα0)
        · calc (1 - α) * t₀ + α * t₁
              ≤ (1 - α) * t₁ + α * t₁ :=
                add_le_add (mul_le_mul_of_nonneg_left ht_le (by linarith)) le_rfl
            _ = t₁ := by ring
        · ext <;> dsimp [t₀, t₁, qL_tgt, qR_tgt] <;> ring
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        let α : ℝ := (s - (i : ℝ) / (N_seg : ℝ)) * (N_seg : ℝ)
        have hα0 : 0 ≤ α := mul_nonneg (by linarith) (le_of_lt hN_rpos)
        have hα1 : α ≤ 1 := by
          dsimp [α]
          have hs1' : s * (N_seg : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
            linarith [(le_div_iff₀ hN_rpos).mp hs1]
          have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
          have hmul : (s - (i : ℝ) / (N_seg : ℝ)) * (N_seg : ℝ) =
              s * (N_seg : ℝ) - (i : ℝ) := by
            field_simp [hN_rne]
          linarith
        refine ⟨α, ⟨hα0, hα1⟩, ?_⟩
        rw [hI_get i (by omega), hI_get (i + 1) (by omega)]
        have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
        ext <;> dsimp [α, qL_tgt, qR_tgt] <;> rw [hcast] <;> field_simp [hN_rne] <;> ring
    have hI_chainSet : polyChainSet2D I_sq = segment ℝ qL_tgt qR_tgt := by
      ext p
      rw [segment_eq_image]
      simp only [polyChainSet2D, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨i, hp⟩
        have hiK : i.val < K - 1 := by omega
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := (hISegChar i.val hiK p).mp hp
        have ht0 : 0 ≤ (i.val : ℝ) / (N_seg : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_rpos)
        have ht1 : ((i.val + 1 : ℕ) : ℝ) / (N_seg : ℝ) ≤ 1 :=
          (div_le_one hN_rpos).mpr (by exact_mod_cast (show i.val + 1 ≤ N_seg by omega))
        exact ⟨s, ⟨by linarith, by linarith⟩, rfl⟩
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        rcases eq_or_lt_of_le hs1 with rfl | hslt
        · refine ⟨⟨K - 2, by omega⟩, ?_⟩
          rw [hISegChar (K - 2) (by omega)]
          have htop : ((K - 2 + 1 : ℕ) : ℝ) / (N_seg : ℝ) = 1 := by
            have heqN : K - 2 + 1 = N_seg := by omega
            rw [heqN, div_self hN_rne]
          refine ⟨1, ⟨?_, le_of_eq htop.symm⟩, rfl⟩
          exact (div_le_one hN_rpos).mpr (by exact_mod_cast (show K - 2 ≤ N_seg by omega))
        · let u : ℝ := s * (N_seg : ℝ)
          have hu0 : 0 ≤ u := mul_nonneg hs0 (le_of_lt hN_rpos)
          have huN : u < (N_seg : ℝ) := by
            dsimp [u]
            calc s * (N_seg : ℝ) < 1 * (N_seg : ℝ) := mul_lt_mul_of_pos_right hslt hN_rpos
              _ = (N_seg : ℝ) := one_mul _
          let m : ℕ := (Int.floor u).toNat
          have hfl0 : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
          have hm_int : (m : ℤ) = Int.floor u := Int.toNat_of_nonneg hfl0
          have hm_real : (m : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hm_int
          have hm_le_u : (m : ℝ) ≤ u := by rw [hm_real]; exact Int.floor_le u
          have hu_lt_m1 : u < (m : ℝ) + 1 := by rw [hm_real]; exact Int.lt_floor_add_one u
          have hm_lt_N : m < N_seg := by
            have hlt_real : (m : ℝ) < (N_seg : ℝ) := lt_of_le_of_lt hm_le_u huN
            exact_mod_cast hlt_real
          refine ⟨⟨m, by omega⟩, ?_⟩
          rw [hISegChar m (by omega)]
          refine ⟨s, ⟨?_, ?_⟩, rfl⟩
          · exact (div_le_iff₀ hN_rpos).mpr hm_le_u
          · rw [le_div_iff₀ hN_rpos]
            have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            linarith
    have hSpan_I : IsUnitSqSpanChain I_sq := by
      refine ⟨by omega, fun h0I hLI => ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [hI_0]; exact ⟨rfl, hyL_tgt_lt⟩
      · rw [hI_last]; exact ⟨rfl, hyR_tgt_lt⟩
      · rw [hI_0, hI_last, hI_chainSet]
        rintro p ⟨hp_seg, hp_not_end⟩
        rw [segment_eq_image] at hp_seg
        rcases hp_seg with ⟨s, ⟨hs0, hs1⟩, rfl⟩
        have hs_ne0 : s ≠ 0 := by
          intro h0s; subst h0s; simp at hp_not_end
        have hs_ne1 : s ≠ 1 := by
          intro h1s; subst h1s; simp at hp_not_end
        have hs_pos : 0 < s := lt_of_le_of_ne hs0 hs_ne0.symm
        have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 hs_ne1
        refine ⟨?_, ?_⟩
        · rw [hChordFst, abs_lt]
          exact ⟨by linarith, by linarith⟩
        · change |(1 - s) * yL_tgt + s * yR_tgt| < 1
          calc |(1 - s) * yL_tgt + s * yR_tgt|
              ≤ |(1 - s) * yL_tgt| + |s * yR_tgt| := abs_add_le _ _
            _ = (1 - s) * |yL_tgt| + s * |yR_tgt| := by
                rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos hs_pos]
            _ < (1 - s) * 1 + s * 1 :=
                add_lt_add (mul_lt_mul_of_pos_left hyL_tgt_lt (by linarith))
                  (mul_lt_mul_of_pos_left hyR_tgt_lt hs_pos)
            _ = 1 := by ring
      · intro i j
        have hiK : i.val < K - 1 := by omega
        have hjK : j.val < K - 1 := by omega
        refine ⟨?_, ?_, ?_⟩
        · intro heq
          rw [hI_get i.val (by omega), hI_get (i.val + 1) (by omega)] at heq
          have ht_eq := hChordInj _ _ heq
          have hnum : (i.val : ℝ) = ((i.val + 1 : ℕ) : ℝ) := by
            field_simp [hN_rne] at ht_eq; exact ht_eq
          have hnat : i.val = i.val + 1 := by exact_mod_cast hnum
          omega
        · intro hij
          ext p
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hp1, hp2⟩
            obtain ⟨s₁, ⟨_, hs₁_hi⟩, rfl⟩ := (hISegChar i.val hiK p).mp hp1
            obtain ⟨s₂, ⟨hs₂_lo, _⟩, hp_eq⟩ := (hISegChar j.val hjK _).mp hp2
            have hs_eq : s₁ = s₂ := hChordInj s₁ s₂ hp_eq
            have hts : ((i.val + 1 : ℕ) : ℝ) / (N_seg : ℝ) = ((j.val : ℝ) / (N_seg : ℝ)) := by
              rw [hij]
            have hs_val : s₁ = (j.val : ℝ) / (N_seg : ℝ) := by linarith
            rw [hs_val, hI_get j.val (by omega)]
          · rintro rfl
            refine ⟨?_, left_mem_segment ℝ _ _⟩
            have hc : I_sq[j.val]'(by omega) = I_sq[i.val + 1]'(by omega) := by
              apply hGetIdx; omega
            rw [hc]
            exact right_mem_segment ℝ _ _
        · intro hij
          rw [Set.disjoint_left]
          intro p hp1 hp2
          obtain ⟨s₁, ⟨_, hs₁_hi⟩, rfl⟩ := (hISegChar i.val hiK p).mp hp1
          obtain ⟨s₂, ⟨hs₂_lo, _⟩, hp_eq⟩ := (hISegChar j.val hjK _).mp hp2
          have hs_eq : s₁ = s₂ := hChordInj s₁ s₂ hp_eq
          have hlt_t : ((i.val + 1 : ℕ) : ℝ) / (N_seg : ℝ) < (j.val : ℝ) / (N_seg : ℝ) :=
            div_lt_div_of_pos_right (by exact_mod_cast hij) hN_rpos
          linarith
    exact ⟨hI_len, hI_0, hI_last, hI_chainSet, hSpan_I⟩

  
  
  
  have hChainPtBounds : ∀ {C : List (ℝ × ℝ)} (hC : IsUnitSqSpanChain C),
      ∀ p ∈ polyChainSet2D C,
        |p.2| < 1 ∧ |p.1| ≤ 1 ∧
        (p.1 = -1 → p = C[0]'(by have := hC.1; omega)) ∧
        (p.1 = 1 → p = C[C.length - 1]'(by have := hC.1; omega)) := by
    intro C hC p hp
    have h2 : 2 ≤ C.length := hC.1
    obtain ⟨haL, haR, hInt, _⟩ := hC.2 (by omega) (by omega)
    let aL := C[0]'(by omega)
    let aR := C[C.length - 1]'(by omega)
    by_cases hEnd : p ∈ ({aL, aR} : Set (ℝ × ℝ))
    · rcases hEnd with rfl | rfl
      · exact ⟨haL.2, by rw [haL.1]; norm_num, fun _ => rfl, fun h1 => by linarith [haL.1]⟩
      · exact ⟨haR.2, by rw [haR.1]; norm_num, fun h1 => by linarith [haR.1], fun _ => rfl⟩
    · obtain ⟨hp1, hp2⟩ := hInt ⟨hp, hEnd⟩
      obtain ⟨hp1a, hp1b⟩ := abs_lt.mp hp1
      exact ⟨hp2, le_of_lt hp1, fun h => by linarith, fun h => by linarith⟩

  have hEndSegIdx : ∀ {C : List (ℝ × ℝ)} (hC : IsUnitSqSpanChain C) (r : Fin (C.length - 1)),
      let s_r := segment ℝ (C[r.val]'(by have := hC.1; omega))
        (C[r.val + 1]'(by have := hC.1; omega))
      (C[0]'(by have := hC.1; omega) ∈ s_r → r.val = 0) ∧
      (C[C.length - 1]'(by have := hC.1; omega) ∈ s_r → r.val = C.length - 2) := by
    intro C hC r
    have h2 : 2 ≤ C.length := hC.1
    obtain ⟨_, _, _, hSegs⟩ := hC.2 (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · intro hmem
      by_cases hr0 : r.val = 0
      · exact hr0
      · by_cases hr1 : r.val = 1
        · have h0_in : C[0]'(by omega) ∈ segment ℝ (C[0]'(by omega)) (C[1]'(by omega)) :=
            left_mem_segment ℝ _ _
          have hinter := (hSegs ⟨0, by omega⟩ r).2.1 (by dsimp; omega)
          have hin : C[0]'(by omega) ∈ ({C[r.val]'(by omega)} : Set (ℝ × ℝ)) := by
            rw [← hinter]; exact ⟨h0_in, hmem⟩
          have h1 : C[0]'(by omega) = C[r.val]'(by omega) := hin
          have hc : C[r.val]'(by omega) = C[0 + 1]'(by omega) := by apply hGetIdx; omega
          exact absurd (h1.trans hc) (hSegs ⟨0, by omega⟩ ⟨0, by omega⟩).1
        · have h0_in : C[0]'(by omega) ∈ segment ℝ (C[0]'(by omega)) (C[0 + 1]'(by omega)) :=
            left_mem_segment ℝ _ _
          have hdisj := (hSegs ⟨0, by omega⟩ r).2.2 (by dsimp; omega)
          exact False.elim (Set.disjoint_left.mp hdisj h0_in hmem)
    · intro hmem
      by_cases hrL : r.val = C.length - 2
      · exact hrL
      · by_cases hrL1 : r.val + 1 = C.length - 2
        · have hlast_in : C[C.length - 1]'(by omega) ∈
              segment ℝ (C[C.length - 2]'(by omega)) (C[(C.length - 2) + 1]'(by omega)) := by
            have hc : C[C.length - 1]'(by omega) = C[(C.length - 2) + 1]'(by omega) := by
              apply hGetIdx; omega
            rw [hc]; exact right_mem_segment ℝ _ _
          have hinter := (hSegs r ⟨C.length - 2, by omega⟩).2.1 hrL1
          have hin : C[C.length - 1]'(by omega) ∈ ({C[C.length - 2]'(by omega)} : Set (ℝ × ℝ)) := by
            rw [← hinter]; exact ⟨hmem, hlast_in⟩
          have h1 : C[C.length - 1]'(by omega) = C[C.length - 2]'(by omega) := hin
          have hc : C[C.length - 1]'(by omega) = C[(C.length - 2) + 1]'(by omega) := by
            apply hGetIdx; omega
          exact absurd (h1.symm.trans hc)
            (hSegs ⟨C.length - 2, by omega⟩ ⟨C.length - 2, by omega⟩).1
        · have hlast_in : C[C.length - 1]'(by omega) ∈
              segment ℝ (C[C.length - 2]'(by omega)) (C[(C.length - 2) + 1]'(by omega)) := by
            have hc : C[C.length - 1]'(by omega) = C[(C.length - 2) + 1]'(by omega) := by
              apply hGetIdx; omega
            rw [hc]; exact right_mem_segment ℝ _ _
          have hdisj := (hSegs r ⟨C.length - 2, by omega⟩).2.2 (by dsimp; omega)
          exact False.elim (Set.disjoint_left.mp hdisj hmem hlast_in)

  have hVertFstLt1 : ∀ {C : List (ℝ × ℝ)} (hC : IsUnitSqSpanChain C) (m : ℕ)
      (hm : m < C.length - 1),
      (C[m]'(by omega)).1 < 1 := by
    intro C hC m hm
    have h2 : 2 ≤ C.length := hC.1
    obtain ⟨_, _, _, hSegs⟩ := hC.2 (by omega) (by omega)
    have hmem_seg : C[m]'(by omega) ∈
        segment ℝ (C[m]'(by omega)) (C[m + 1]'(by omega)) := left_mem_segment ℝ _ _
    have hmem_ch : C[m]'(by omega) ∈ polyChainSet2D C :=
      Set.mem_iUnion.mpr ⟨⟨m, hm⟩, hmem_seg⟩
    have hb := hChainPtBounds hC _ hmem_ch
    have hle1 : (C[m]'(by omega)).1 ≤ 1 := (abs_le.mp hb.2.1).2
    rcases lt_or_eq_of_le hle1 with hlt | heq1
    · exact hlt
    · exfalso
      have heq_aR : C[m]'(by omega) = C[C.length - 1]'(by omega) := hb.2.2.2 heq1
      have haR_seg : C[C.length - 1]'(by omega) ∈
          segment ℝ (C[m]'(by omega)) (C[m + 1]'(by omega)) := heq_aR ▸ hmem_seg
      have hm_idx : m = C.length - 2 := (hEndSegIdx hC ⟨m, hm⟩).2 haR_seg
      have hc : C[C.length - 1]'(by omega) = C[m + 1]'(by omega) := by
        apply hGetIdx; omega
      exact (hSegs ⟨m, hm⟩ ⟨m, hm⟩).1 (heq_aR.trans hc)

  have hTopLen : ∀ C : List (ℝ × ℝ), (unitSqTopPoly C).length = C.length + 2 := by
    intro C; simp [unitSqTopPoly]

  have hTopGet : ∀ (C : List (ℝ × ℝ)) (k : ℕ) (hk : k < (unitSqTopPoly C).length),
      (∀ hk_ch : k < C.length, (unitSqTopPoly C)[k]'hk = C[k]'hk_ch) ∧
      (k = C.length → (unitSqTopPoly C)[k]'hk = (1, 1)) ∧
      (k = C.length + 1 → (unitSqTopPoly C)[k]'hk = (-1, 1)) := by
    intro C k
    unfold unitSqTopPoly
    intro hk
    refine ⟨fun hk_ch => List.getElem_append_left hk_ch, ?_, ?_⟩
    · rintro rfl
      rw [List.getElem_append_right (le_refl _)]
      simp
    · rintro rfl
      rw [List.getElem_append_right (by omega)]
      simp

  have hBotLen : ∀ C : List (ℝ × ℝ), (unitSqBotPoly C).length = C.length + 2 := by
    intro C; simp [unitSqBotPoly]

  have hBotGet : ∀ (C : List (ℝ × ℝ)) (k : ℕ) (hk : k < (unitSqBotPoly C).length),
      (∀ hk_ch : k < C.length,
        (unitSqBotPoly C)[k]'hk = C[C.length - 1 - k]'(by omega)) ∧
      (k = C.length → (unitSqBotPoly C)[k]'hk = (-1, -1)) ∧
      (k = C.length + 1 → (unitSqBotPoly C)[k]'hk = (1, -1)) := by
    intro C k
    unfold unitSqBotPoly
    intro hk
    have hRevLen : C.reverse.length = C.length := List.length_reverse
    refine ⟨?_, ?_, ?_⟩
    · intro hk_ch
      rw [List.getElem_append_left (by omega), List.getElem_reverse]
    · rintro rfl
      rw [List.getElem_append_right (by omega)]
      simp [hRevLen]
    · rintro rfl
      rw [List.getElem_append_right (by omega)]
      simp [hRevLen]

  have hTopEdge : ∀ {C : List (ℝ × ℝ)} (h2 : 2 ≤ C.length) (r : ℕ)
      (hr : r < (unitSqTopPoly C).length),
      let q_cur := (unitSqTopPoly C)[r]'hr
      let q_nxt := (unitSqTopPoly C)[(r + 1) % (unitSqTopPoly C).length]'(Nat.mod_lt _
        (by rw [hTopLen]; omega))
      (∀ hr_ch : r < C.length - 1,
        q_cur = C[r]'(by omega) ∧ q_nxt = C[r + 1]'(by omega)) ∧
      (r = C.length - 1 → q_cur = C[C.length - 1]'(by omega) ∧ q_nxt = (1, 1)) ∧
      (r = C.length → q_cur = (1, 1) ∧ q_nxt = (-1, 1)) ∧
      (r = C.length + 1 → q_cur = (-1, 1) ∧ q_nxt = C[0]'(by omega)) := by
    intro C h2 r hr
    have hM : (unitSqTopPoly C).length = C.length + 2 := hTopLen C
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hr_ch
      have hmod : (r + 1) % (unitSqTopPoly C).length = r + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨(hTopGet C r hr).1 (by omega), ?_⟩
      have hc : (unitSqTopPoly C)[(r + 1) % (unitSqTopPoly C).length]'(by omega) =
          (unitSqTopPoly C)[r + 1]'(by omega) := by apply hGetIdx; exact hmod
      exact hc.trans ((hTopGet C (r + 1) (by omega)).1 (by omega))
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length - 1 + 1) % (unitSqTopPoly C).length = C.length := by
        rw [show C.length - 1 + 1 = C.length by omega]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨(hTopGet C (C.length - 1) hr).1 (by omega), ?_⟩
      have hc : (unitSqTopPoly C)[(C.length - 1 + 1) % (unitSqTopPoly C).length]'(by omega) =
          (unitSqTopPoly C)[C.length]'(by omega) := by apply hGetIdx; exact hmod
      exact hc.trans ((hTopGet C C.length (by omega)).2.1 rfl)
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length + 1) % (unitSqTopPoly C).length = C.length + 1 :=
        Nat.mod_eq_of_lt (by omega)
      refine ⟨(hTopGet C C.length hr).2.1 rfl, ?_⟩
      have hc : (unitSqTopPoly C)[(C.length + 1) % (unitSqTopPoly C).length]'(by omega) =
          (unitSqTopPoly C)[C.length + 1]'(by omega) := by apply hGetIdx; exact hmod
      exact hc.trans ((hTopGet C (C.length + 1) (by omega)).2.2 rfl)
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length + 1 + 1) % (unitSqTopPoly C).length = 0 := by
        rw [show C.length + 1 + 1 = (unitSqTopPoly C).length by omega, Nat.mod_self]
      refine ⟨(hTopGet C (C.length + 1) hr).2.2 rfl, ?_⟩
      have hc : (unitSqTopPoly C)[(C.length + 1 + 1) % (unitSqTopPoly C).length]'(by omega) =
          (unitSqTopPoly C)[0]'(by omega) := by apply hGetIdx; exact hmod
      exact hc.trans ((hTopGet C 0 (by omega)).1 (by omega))

  
  
  
  have hSimpleTop : ∀ {C : List (ℝ × ℝ)},
      IsUnitSqSpanChain C → IsSimplePoly2D (unitSqTopPoly C) := by
    intro C hC
    have h2 : 2 ≤ C.length := hC.1
    obtain ⟨haL, haR, hInt, hSegs⟩ := hC.2 (by omega) (by omega)
    have hM : (unitSqTopPoly C).length = C.length + 2 := hTopLen C
    have haL_lt1 : (C[0]'(by omega)).2 < 1 := (abs_lt.mp haL.2).2
    have haR_lt1 : (C[C.length - 1]'(by omega)).2 < 1 := (abs_lt.mp haR.2).2
    have hSegFst : ∀ {a b p : ℝ × ℝ} {x₀ : ℝ}, a.1 = x₀ → b.1 = x₀ → p ∈ segment ℝ a b →
        p.1 = x₀ := by
      intro a b p x₀ ha hb hp
      rw [segment_eq_image] at hp
      rcases hp with ⟨α, _, rfl⟩
      change (1 - α) * a.1 + α * b.1 = x₀
      rw [ha, hb]; ring
    have hSegSnd : ∀ {a b p : ℝ × ℝ} {y₀ : ℝ}, a.2 = y₀ → b.2 = y₀ → p ∈ segment ℝ a b →
        p.2 = y₀ := by
      intro a b p y₀ ha hb hp
      rw [segment_eq_image] at hp
      rcases hp with ⟨α, _, rfl⟩
      change (1 - α) * a.2 + α * b.2 = y₀
      rw [ha, hb]; ring
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      have hi_lt : i.val < C.length + 2 := by linarith [i.isLt]
      obtain ⟨hch, hK1, hK, hK2⟩ := hTopEdge h2 i.val i.isLt
      by_cases hi : i.val < C.length - 1
      · obtain ⟨e1, e2⟩ := hch hi
        rw [e1, e2]
        exact (hSegs ⟨i.val, hi⟩ ⟨i.val, hi⟩).1
      · by_cases hi1 : i.val = C.length - 1
        · obtain ⟨e1, e2⟩ := hK1 hi1
          rw [e1, e2]; intro heq
          have h2eq := congrArg Prod.snd heq; dsimp at h2eq; linarith
        · by_cases hi2 : i.val = C.length
          · obtain ⟨e1, e2⟩ := hK hi2
            rw [e1, e2]; intro heq
            have h1eq := congrArg Prod.fst heq; norm_num at h1eq
          · have hi3 : i.val = C.length + 1 := by omega
            obtain ⟨e1, e2⟩ := hK2 hi3
            rw [e1, e2]; intro heq
            have h2eq := congrArg Prod.snd heq; dsimp at h2eq; linarith
    · intro i p ⟨hp1, hp2⟩
      rw [Set.mem_singleton_iff]
      have hi_lt : i.val < C.length + 2 := by linarith [i.isLt]
      have hinext_lt : (i.val + 1) % (unitSqTopPoly C).length < (unitSqTopPoly C).length :=
        Nat.mod_lt _ (by omega)
      have hmod2 : (i.val + 2) % (unitSqTopPoly C).length =
          ((i.val + 1) % (unitSqTopPoly C).length + 1) % (unitSqTopPoly C).length := by
        by_cases hlt1 : i.val + 1 < (unitSqTopPoly C).length
        · rw [Nat.mod_eq_of_lt hlt1]
        · have heq1 : i.val + 1 = (unitSqTopPoly C).length := by omega
          rw [show i.val + 2 = (unitSqTopPoly C).length + 1 by omega,
            heq1, Nat.mod_self, zero_add, Nat.add_mod_left]
      have hc2 : (unitSqTopPoly C)[(i.val + 2) % (unitSqTopPoly C).length]'(Nat.mod_lt _ (by omega)) =
          (unitSqTopPoly C)[((i.val + 1) % (unitSqTopPoly C).length + 1) %
            (unitSqTopPoly C).length]'(Nat.mod_lt _ (by omega)) := by
        apply hGetIdx; exact hmod2
      rw [hc2] at hp2
      obtain ⟨hch1, hK1_1, hK_1, hK2_1⟩ := hTopEdge h2 i.val i.isLt
      obtain ⟨hch2, hK1_2, hK_2, hK2_2⟩ :=
        hTopEdge h2 ((i.val + 1) % (unitSqTopPoly C).length) hinext_lt
      by_cases hi_lt2 : i.val < C.length - 2
      · have hi_lt1 : i.val < C.length - 1 := by omega
        have hinext_eq : (i.val + 1) % (unitSqTopPoly C).length = i.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        obtain ⟨e1a, e1b⟩ := hch1 hi_lt1
        obtain ⟨e2a, e2b⟩ := hch2 (by omega)
        rw [e1a, e1b] at hp1
        rw [e2a, e2b] at hp2
        have hc_a : C[(i.val + 1) % (unitSqTopPoly C).length]'(by omega) =
            C[i.val + 1]'(by omega) := by apply hGetIdx; exact hinext_eq
        have hc_b : C[(i.val + 1) % (unitSqTopPoly C).length + 1]'(by omega) =
            C[(i.val + 1) + 1]'(by omega) := by
          apply hGetIdx; rw [hinext_eq]
        rw [hc_a, hc_b] at hp2
        have hinter := (hSegs ⟨i.val, hi_lt1⟩ ⟨i.val + 1, by omega⟩).2.1 rfl
        have hmem : p ∈ ({C[i.val + 1]'(by omega)} : Set (ℝ × ℝ)) := by
          rw [← hinter]; exact ⟨hp1, hp2⟩
        rw [Set.mem_singleton_iff] at hmem
        exact hmem.trans e1b.symm
      · by_cases hi_eq2 : i.val = C.length - 2
        · have hinext_eq : (i.val + 1) % (unitSqTopPoly C).length = C.length - 1 := by
            rw [show i.val + 1 = C.length - 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          obtain ⟨e1a, e1b⟩ := hch1 (by omega)
          obtain ⟨e2a, e2b⟩ := hK1_2 hinext_eq
          rw [e1a, e1b] at hp1
          rw [e2a, e2b] at hp2
          have hp_ch : p ∈ polyChainSet2D C :=
            Set.mem_iUnion.mpr ⟨⟨i.val, by omega⟩, hp1⟩
          have hp_x1 : p.1 = 1 := hSegFst haR.1 rfl hp2
          have hp_eq := (hChainPtBounds hC p hp_ch).2.2.2 hp_x1
          exact hp_eq.trans e2a.symm
        · by_cases hi_eq1 : i.val = C.length - 1
          · have hinext_eq : (i.val + 1) % (unitSqTopPoly C).length = C.length := by
              rw [show i.val + 1 = C.length by omega]
              exact Nat.mod_eq_of_lt (by omega)
            obtain ⟨e1a, e1b⟩ := hK1_1 hi_eq1
            obtain ⟨e2a, e2b⟩ := hK_2 hinext_eq
            rw [e1a, e1b] at hp1
            rw [e2a, e2b] at hp2
            have hpx : p.1 = 1 := hSegFst haR.1 rfl hp1
            have hpy : p.2 = 1 := hSegSnd rfl rfl hp2
            exact (Prod.ext hpx hpy).trans e1b.symm
          · by_cases hi_eqK : i.val = C.length
            · have hinext_eq : (i.val + 1) % (unitSqTopPoly C).length = C.length + 1 := by
                rw [hi_eqK]; exact Nat.mod_eq_of_lt (by omega)
              obtain ⟨e1a, e1b⟩ := hK_1 hi_eqK
              obtain ⟨e2a, e2b⟩ := hK2_2 hinext_eq
              rw [e1a, e1b] at hp1
              rw [e2a, e2b] at hp2
              have hpy : p.2 = 1 := hSegSnd rfl rfl hp1
              have hpx : p.1 = -1 := hSegFst rfl haL.1 hp2
              exact (Prod.ext hpx hpy).trans e1b.symm
            · have hi_eqK1 : i.val = C.length + 1 := by omega
              have hinext_eq : (i.val + 1) % (unitSqTopPoly C).length = 0 := by
                rw [show i.val + 1 = (unitSqTopPoly C).length by omega, Nat.mod_self]
              obtain ⟨e1a, e1b⟩ := hK2_1 hi_eqK1
              obtain ⟨e2a, e2b⟩ := hch2 (by omega)
              rw [e1a, e1b] at hp1
              rw [e2a, e2b] at hp2
              have hpx : p.1 = -1 := hSegFst rfl haL.1 hp1
              have hc_a : C[(i.val + 1) % (unitSqTopPoly C).length]'(by omega) =
                  C[0]'(by omega) := by apply hGetIdx; exact hinext_eq
              have hc_b : C[(i.val + 1) % (unitSqTopPoly C).length + 1]'(by omega) =
                  C[0 + 1]'(by omega) := by
                apply hGetIdx; rw [hinext_eq]
              rw [hc_a, hc_b] at hp2
              have hp_ch : p ∈ polyChainSet2D C :=
                Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, hp2⟩
              have hp_eq := (hChainPtBounds hC p hp_ch).2.2.1 hpx
              exact hp_eq.trans e1b.symm
    · have hOrdered : ∀ i j : Fin (unitSqTopPoly C).length,
          i.val < j.val →
          (i.val + 1) % (unitSqTopPoly C).length ≠ j.val →
          (j.val + 1) % (unitSqTopPoly C).length ≠ i.val →
          Disjoint
            (segment ℝ ((unitSqTopPoly C)[i.val]'i.isLt)
              ((unitSqTopPoly C)[(i.val + 1) % (unitSqTopPoly C).length]'(Nat.mod_lt _ (by omega))))
            (segment ℝ ((unitSqTopPoly C)[j.val]'j.isLt)
              ((unitSqTopPoly C)[(j.val + 1) % (unitSqTopPoly C).length]'(Nat.mod_lt _ (by omega)))) := by
        intro i j hij hni hnj
        have hi_lt : i.val < C.length + 2 := by linarith [i.isLt]
        have hj_lt : j.val < C.length + 2 := by linarith [j.isLt]
        have hi1_lt : i.val + 1 < j.val := by
          have hmod_i : (i.val + 1) % (unitSqTopPoly C).length = i.val + 1 :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod_i] at hni
          omega
        have hnot_wrap : ¬ (i.val = 0 ∧ j.val = C.length + 1) := by
          rintro ⟨hi0, hjK1⟩
          apply hnj
          rw [hjK1, hi0, show C.length + 1 + 1 = (unitSqTopPoly C).length by omega, Nat.mod_self]
        obtain ⟨hchi, hK1i, _, _⟩ := hTopEdge h2 i.val i.isLt
        obtain ⟨hchj, hK1j, hKj, hK2j⟩ := hTopEdge h2 j.val j.isLt
        by_cases hj_ch : j.val < C.length - 1
        · have hi_ch : i.val < C.length - 1 := by omega
          obtain ⟨ei1, ei2⟩ := hchi hi_ch
          obtain ⟨ej1, ej2⟩ := hchj hj_ch
          rw [ei1, ei2, ej1, ej2]
          exact (hSegs ⟨i.val, hi_ch⟩ ⟨j.val, hj_ch⟩).2.2 hi1_lt
        · rw [Set.disjoint_left]
          intro p hpi hpj
          by_cases hj1 : j.val = C.length - 1
          · have hi_ch : i.val < C.length - 1 := by omega
            obtain ⟨ei1, ei2⟩ := hchi hi_ch
            obtain ⟨ej1, ej2⟩ := hK1j hj1
            rw [ei1, ei2] at hpi
            rw [ej1, ej2] at hpj
            have hpx : p.1 = 1 := hSegFst haR.1 rfl hpj
            have hp_ch : p ∈ polyChainSet2D C := Set.mem_iUnion.mpr ⟨⟨i.val, hi_ch⟩, hpi⟩
            have hp_eq := (hChainPtBounds hC p hp_ch).2.2.2 hpx
            rw [hp_eq] at hpi
            have hi_idx : i.val = C.length - 2 := (hEndSegIdx hC ⟨i.val, hi_ch⟩).2 hpi
            omega
          · by_cases hj2 : j.val = C.length
            · have hi_ch : i.val < C.length - 1 := by omega
              obtain ⟨ei1, ei2⟩ := hchi hi_ch
              obtain ⟨ej1, ej2⟩ := hKj hj2
              rw [ei1, ei2] at hpi
              rw [ej1, ej2] at hpj
              have hp_ch : p ∈ polyChainSet2D C := Set.mem_iUnion.mpr ⟨⟨i.val, hi_ch⟩, hpi⟩
              have hpy_lt : |p.2| < 1 := (hChainPtBounds hC p hp_ch).1
              have hpy1 : p.2 = 1 := hSegSnd rfl rfl hpj
              rw [hpy1, abs_one] at hpy_lt
              linarith
            · have hj3 : j.val = C.length + 1 := by omega
              obtain ⟨ej1, ej2⟩ := hK2j hj3
              rw [ej1, ej2] at hpj
              have hpx_m1 : p.1 = -1 := hSegFst rfl haL.1 hpj
              by_cases hi_ch : i.val < C.length - 1
              · obtain ⟨ei1, ei2⟩ := hchi hi_ch
                rw [ei1, ei2] at hpi
                have hp_ch : p ∈ polyChainSet2D C := Set.mem_iUnion.mpr ⟨⟨i.val, hi_ch⟩, hpi⟩
                have hp_eq := (hChainPtBounds hC p hp_ch).2.2.1 hpx_m1
                rw [hp_eq] at hpi
                have hi_idx : i.val = 0 := (hEndSegIdx hC ⟨i.val, hi_ch⟩).1 hpi
                exact hnot_wrap ⟨hi_idx, hj3⟩
              · have hi_eq : i.val = C.length - 1 := by omega
                obtain ⟨ei1, ei2⟩ := hK1i hi_eq
                rw [ei1, ei2] at hpi
                have hpx_p1 : p.1 = 1 := hSegFst haR.1 rfl hpi
                linarith
      intro i j hij hni hnj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hOrdered i j hlt hni hnj
      · exact (hOrdered j i hgt hnj hni).symm

  
  
  
  let neg_aff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := {
    toFun := fun p => -p
    linear := -LinearMap.id
    map_vadd' := fun p v => by ext <;> simp <;> ring
  }
  have hNegInj : Function.Injective neg_aff := neg_injective

  have hSimpleNeg : ∀ {P : List (ℝ × ℝ)}, IsSimplePoly2D P → IsSimplePoly2D (P.map neg_aff) := by
    intro P ⟨h3, hne, hadj, hdisj⟩
    refine ⟨by simp [h3], ?_, ?_, ?_⟩
    · intro i
      have hi : i.val < P.length := by simpa using i.isLt
      simp only [List.length_map, List.getElem_map]
      intro heq
      exact hne ⟨i.val, hi⟩ (hNegInj heq)
    · intro i
      have hi : i.val < P.length := by simpa using i.isLt
      simp only [List.length_map, List.getElem_map]
      rw [← image_segment ℝ neg_aff, ← image_segment ℝ neg_aff, ← Set.image_inter hNegInj]
      rintro _ ⟨q, hq, rfl⟩
      have hq' := hadj ⟨i.val, hi⟩ hq
      simpa using congrArg neg_aff hq'
    · intro i j hij hni hnj
      have hi : i.val < P.length := by simpa using i.isLt
      have hj : j.val < P.length := by simpa using j.isLt
      simp only [List.length_map] at hni hnj
      simp only [List.length_map, List.getElem_map]
      rw [← image_segment ℝ neg_aff, ← image_segment ℝ neg_aff]
      exact Set.disjoint_image_of_injective hNegInj (hdisj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hni hnj)

  have hSimpleBot : ∀ {C : List (ℝ × ℝ)},
      IsUnitSqSpanChain C → IsSimplePoly2D (unitSqBotPoly C) := by
    intro C hC
    have h2 : 2 ≤ C.length := hC.1
    have h0_C : 0 < C.length := Nat.lt_of_lt_of_le (by norm_num) h2
    have hLast_C : C.length - 1 < C.length := Nat.sub_lt h0_C zero_lt_one
    obtain ⟨haL, haR, hInt, hSegs⟩ := hC.2 h0_C hLast_C
    let C' := C.reverse.map neg_aff
    have hLen' : C'.length = C.length := by simp [C']
    have hSubLast : C.length - 1 - (C'.length - 1) = 0 := by rw [hLen', Nat.sub_self]
    have hGet' : ∀ (k : ℕ) (hk : k < C'.length),
        C'[k]'hk = -(C[C.length - 1 - k]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hLast_C)) := by
      intro k hk
      simp [C', neg_aff, List.getElem_reverse]
    have hChainEq : polyChainSet2D C' = ⇑neg_aff '' polyChainSet2D C := by
      rw [hMapChain neg_aff C]
      ext p
      simp only [polyChainSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hp⟩
        have hi : i.val < C.length - 1 := by rw [← hLen']; exact i.isLt
        obtain ⟨hi_C, hi1_C, _, _, _, hr_lt, _, _, hc1, hc2⟩ := hIdxArith C.length i.val h2 hi
        refine ⟨⟨C.length - 2 - i.val, by simpa using hr_lt⟩, ?_⟩
        rw [hGet' i.val (Nat.lt_of_lt_of_eq hi_C hLen'.symm),
          hGet' (i.val + 1) (Nat.lt_of_lt_of_eq hi1_C hLen'.symm),
          segment_symm] at hp
        simpa [List.getElem_map, neg_aff, hc1, hc2] using hp
      · rintro ⟨r, hp⟩
        have hr : r.val < C.length - 1 := by simpa using r.isLt
        obtain ⟨_, _, _, _, _, hrev_lt, hsub1, hsub2, _, _⟩ := hIdxArith C.length r.val h2 hr
        obtain ⟨hrev_C, hrev1_C, _, _, _, _, _, _, hc1, _⟩ :=
          hIdxArith C.length (C.length - 2 - r.val) h2 hrev_lt
        refine ⟨⟨C.length - 2 - r.val, by rw [hLen']; exact hrev_lt⟩, ?_⟩
        rw [hGet' (C.length - 2 - r.val) (Nat.lt_of_lt_of_eq hrev_C hLen'.symm),
          hGet' ((C.length - 2 - r.val) + 1) (Nat.lt_of_lt_of_eq hrev1_C hLen'.symm),
          segment_symm]
        have heq1 : C.length - 1 - ((C.length - 2 - r.val) + 1) = r.val := hc1.trans hsub2
        have heq2 : C.length - 1 - (C.length - 2 - r.val) = r.val + 1 := hsub1
        simpa [List.getElem_map, neg_aff, heq1, heq2] using hp
    have hSpanC' : IsUnitSqSpanChain C' := by
      refine ⟨by rw [hLen']; exact h2, fun h0_C' hLast_C' => ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [hGet' 0 h0_C']
        refine ⟨?_, ?_⟩
        · simp [haR.1]
        · simpa using haR.2
      · rw [hGet' (C'.length - 1) hLast_C']
        have hc : C[C.length - 1 - (C'.length - 1)]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hLast_C) =
            C[0]'h0_C := by
          apply hGetIdx; exact hSubLast
        rw [hc]
        refine ⟨?_, ?_⟩
        · simp [haL.1]
        · simpa using haL.2
      · have hEndsEq : ({C'[0]'h0_C', C'[C'.length - 1]'hLast_C'} : Set (ℝ × ℝ)) =
            ⇑neg_aff '' {C[0]'h0_C, C[C.length - 1]'hLast_C} := by
          rw [hGet' 0 h0_C', hGet' (C'.length - 1) hLast_C']
          have hc : C[C.length - 1 - (C'.length - 1)]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hLast_C) =
              C[0]'h0_C := by
            apply hGetIdx; exact hSubLast
          rw [hc]
          ext q; simp [neg_aff, or_comm]
        rw [hChainEq, hEndsEq, ← Set.image_sdiff hNegInj]
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨hp1, hp2⟩ := hInt hp
        simpa [neg_aff] using And.intro hp1 hp2
      · intro i j
        have hi : i.val < C.length - 1 := by rw [← hLen']; exact i.isLt
        have hj : j.val < C.length - 1 := by rw [← hLen']; exact j.isLt
        obtain ⟨hi_C, hi1_C, _, _, _, hri_lt, _, _, hci1, hci2⟩ := hIdxArith C.length i.val h2 hi
        obtain ⟨hj_C, hj1_C, _, _, _, hrj_lt, _, _, hcj1, hcj2⟩ := hIdxArith C.length j.val h2 hj
        obtain ⟨hri_C, hri1_C, _, _, _, _, _, _, _, _⟩ :=
          hIdxArith C.length (C.length - 2 - i.val) h2 hri_lt
        obtain ⟨hrj_C, hrj1_C, _, _, _, _, _, _, _, _⟩ :=
          hIdxArith C.length (C.length - 2 - j.val) h2 hrj_lt
        obtain ⟨hPairEq, hPairLt⟩ := hPairIdxArith C.length i.val j.val h2 hi hj
        have hi_C' : i.val < C'.length := Nat.lt_of_lt_of_eq hi_C hLen'.symm
        have hi1_C' : i.val + 1 < C'.length := Nat.lt_of_lt_of_eq hi1_C hLen'.symm
        have hj_C' : j.val < C'.length := Nat.lt_of_lt_of_eq hj_C hLen'.symm
        have hj1_C' : j.val + 1 < C'.length := Nat.lt_of_lt_of_eq hj1_C hLen'.symm
        have hsi : segment ℝ (C'[i.val]'hi_C') (C'[i.val + 1]'hi1_C') =
            ⇑neg_aff '' segment ℝ (C[C.length - 2 - i.val]'hri_C)
              (C[(C.length - 2 - i.val) + 1]'hri1_C) := by
          rw [hGet' i.val hi_C', hGet' (i.val + 1) hi1_C',
            segment_symm, image_segment ℝ neg_aff]
          simp [neg_aff, hci1, hci2]
        have hsj : segment ℝ (C'[j.val]'hj_C') (C'[j.val + 1]'hj1_C') =
            ⇑neg_aff '' segment ℝ (C[C.length - 2 - j.val]'hrj_C)
              (C[(C.length - 2 - j.val) + 1]'hrj1_C) := by
          rw [hGet' j.val hj_C', hGet' (j.val + 1) hj1_C',
            segment_symm, image_segment ℝ neg_aff]
          simp [neg_aff, hcj1, hcj2]
        refine ⟨?_, ?_, ?_⟩
        · rw [hGet' i.val hi_C', hGet' (i.val + 1) hi1_C']
          intro heq
          have heq' := hNegInj heq
          have hc1 : C[C.length - 1 - (i.val + 1)]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hLast_C) =
              C[C.length - 2 - i.val]'hri_C := by apply hGetIdx; exact hci1
          have hc2 : C[C.length - 1 - i.val]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hLast_C) =
              C[(C.length - 2 - i.val) + 1]'hri1_C := by apply hGetIdx; exact hci2
          exact (hSegs ⟨C.length - 2 - i.val, hri_lt⟩ ⟨C.length - 2 - i.val, hri_lt⟩).1
            (hc1.symm.trans (heq'.symm.trans hc2))
        · intro hij
          obtain ⟨hadj_rev, hidx_eq⟩ := hPairEq hij
          rw [hsi, hsj, ← Set.image_inter hNegInj, Set.inter_comm,
            (hSegs ⟨C.length - 2 - j.val, hrj_lt⟩ ⟨C.length - 2 - i.val, hri_lt⟩).2.1 hadj_rev,
            hGet' j.val hj_C']
          have hc : C[C.length - 2 - i.val]'hri_C =
              C[C.length - 1 - j.val]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hLast_C) := by
            apply hGetIdx; exact hidx_eq
          simp [neg_aff, hc]
        · intro hij
          rw [hsi, hsj]
          exact Set.disjoint_image_of_injective hNegInj
            ((hSegs ⟨C.length - 2 - j.val, hrj_lt⟩ ⟨C.length - 2 - i.val, hri_lt⟩).2.2
              (hPairLt hij)).symm
    have hBotEq : unitSqBotPoly C = (unitSqTopPoly C').map neg_aff := by
      unfold unitSqBotPoly unitSqTopPoly
      dsimp only [C']
      rw [List.map_append, List.map_map]
      have hcomp : (⇑neg_aff ∘ ⇑neg_aff) = id := funext fun p => neg_neg p
      rw [hcomp, List.map_id]
      simp [neg_aff]
    rw [hBotEq]
    exact hSimpleNeg (hSimpleTop hSpanC')

  
  
  
  refine ⟨hPart1, fun C hC => ?_⟩
  have h2 : 2 ≤ C.length := hC.1
  obtain ⟨haL, haR, _, _⟩ := hC.2 (by omega) (by omega)
  have haR_lt1 : (C[C.length - 1]'(by omega)).2 < 1 := (abs_lt.mp haR.2).2
  have haR_gt_m1 : -1 < (C[C.length - 1]'(by omega)).2 := (abs_lt.mp haR.2).1

  have hPosTop : IsPosOrientedSimplePoly2D (unitSqTopPoly C) := by
    have hM : (unitSqTopPoly C).length = C.length + 2 := hTopLen C
    let i₀ : Fin (unitSqTopPoly C).length := ⟨C.length, by omega⟩
    have hi₀_eq : (unitSqTopPoly C)[i₀.val]'i₀.isLt = (1, 1) :=
      (hTopGet C C.length i₀.isLt).2.1 rfl
    refine ⟨hSimpleTop hC, i₀, ?_, ?_⟩
    · intro j hj_ne
      have hj_val_ne : j.val ≠ C.length := fun hv => hj_ne (Fin.ext hv)
      have hj_lt : j.val < C.length + 2 := by linarith [j.isLt]
      rw [hi₀_eq]
      by_cases hj_ch : j.val < C.length - 1
      · rw [(hTopGet C j.val j.isLt).1 (by omega)]
        exact Or.inl (hVertFstLt1 hC j.val hj_ch)
      · by_cases hj_last : j.val = C.length - 1
        · have hc : (unitSqTopPoly C)[j.val]'j.isLt = C[C.length - 1]'(by omega) := by
            have h1 := (hTopGet C j.val j.isLt).1 (by omega)
            have h2' : C[j.val]'(by omega) = C[C.length - 1]'(by omega) := by
              apply hGetIdx; exact hj_last
            exact h1.trans h2'
          rw [hc]
          exact Or.inr ⟨haR.1, haR_lt1⟩
        · have hj_K1 : j.val = C.length + 1 := by omega
          rw [(hTopGet C j.val j.isLt).2.2 hj_K1]
          exact Or.inl (by norm_num)
    · dsimp only
      have hip_mod : (i₀.val + (unitSqTopPoly C).length - 1) % (unitSqTopPoly C).length =
          C.length - 1 := by
        have hsum : i₀.val + (unitSqTopPoly C).length - 1 =
            (C.length - 1) + (unitSqTopPoly C).length := by
          change C.length + (unitSqTopPoly C).length - 1 =
            (C.length - 1) + (unitSqTopPoly C).length
          omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hinext_mod : (i₀.val + 1) % (unitSqTopPoly C).length = C.length + 1 :=
        Nat.mod_eq_of_lt (by change C.length + 1 < (unitSqTopPoly C).length; omega)
      have hip_eq : (unitSqTopPoly C)[(i₀.val + (unitSqTopPoly C).length - 1) %
          (unitSqTopPoly C).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)) =
          C[C.length - 1]'(by omega) := by
        have hc : (unitSqTopPoly C)[(i₀.val + (unitSqTopPoly C).length - 1) %
            (unitSqTopPoly C).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)) =
            (unitSqTopPoly C)[C.length - 1]'(by omega) := by
          apply hGetIdx; exact hip_mod
        exact hc.trans ((hTopGet C (C.length - 1) (by omega)).1 (by omega))
      have hinext_eq : (unitSqTopPoly C)[(i₀.val + 1) %
          (unitSqTopPoly C).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)) = (-1, 1) := by
        have hc : (unitSqTopPoly C)[(i₀.val + 1) %
            (unitSqTopPoly C).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)) =
            (unitSqTopPoly C)[C.length + 1]'(by omega) := by
          apply hGetIdx; exact hinext_mod
        exact hc.trans ((hTopGet C (C.length + 1) (by omega)).2.2 rfl)
      rw [hi₀_eq, hip_eq, hinext_eq]
      dsimp [det2D]
      rw [haR.1]
      linarith

  have hPosBot : IsPosOrientedSimplePoly2D (unitSqBotPoly C) := by
    have hM : (unitSqBotPoly C).length = C.length + 2 := hBotLen C
    let i₀ : Fin (unitSqBotPoly C).length := ⟨0, by omega⟩
    have hi₀_eq : (unitSqBotPoly C)[i₀.val]'i₀.isLt = C[C.length - 1]'(by omega) := by
      have h1 := (hBotGet C 0 i₀.isLt).1 (by omega)
      have h2' : C[C.length - 1 - 0]'(by omega) = C[C.length - 1]'(by omega) := by
        apply hGetIdx; omega
      exact h1.trans h2'
    refine ⟨hSimpleBot hC, i₀, ?_, ?_⟩
    · intro j hj_ne
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun hv => hj_ne (Fin.ext hv))
      have hj_lt : j.val < C.length + 2 := by linarith [j.isLt]
      rw [hi₀_eq]
      by_cases hj_ch : j.val < C.length
      · rw [(hBotGet C j.val j.isLt).1 hj_ch]
        have hlt1 := hVertFstLt1 hC (C.length - 1 - j.val) (by omega)
        exact Or.inl (by linarith [haR.1])
      · by_cases hj_K : j.val = C.length
        · rw [(hBotGet C j.val j.isLt).2.1 hj_K]
          exact Or.inl (by dsimp; linarith [haR.1])
        · have hj_K1 : j.val = C.length + 1 := by omega
          rw [(hBotGet C j.val j.isLt).2.2 hj_K1]
          exact Or.inr ⟨haR.1.symm, haR_gt_m1⟩
    · dsimp only
      have hip_mod : (i₀.val + (unitSqBotPoly C).length - 1) % (unitSqBotPoly C).length =
          C.length + 1 := by
        have hsum : i₀.val + (unitSqBotPoly C).length - 1 = C.length + 1 := by
          change 0 + (unitSqBotPoly C).length - 1 = C.length + 1
          omega
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      have hinext_mod : (i₀.val + 1) % (unitSqBotPoly C).length = 1 :=
        Nat.mod_eq_of_lt (by change 0 + 1 < (unitSqBotPoly C).length; omega)
      have hip_eq : (unitSqBotPoly C)[(i₀.val + (unitSqBotPoly C).length - 1) %
          (unitSqBotPoly C).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)) = (1, -1) := by
        have hc : (unitSqBotPoly C)[(i₀.val + (unitSqBotPoly C).length - 1) %
            (unitSqBotPoly C).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)) =
            (unitSqBotPoly C)[C.length + 1]'(by omega) := by
          apply hGetIdx; exact hip_mod
        exact hc.trans ((hBotGet C (C.length + 1) (by omega)).2.2 rfl)
      have hinext_eq : (unitSqBotPoly C)[(i₀.val + 1) %
          (unitSqBotPoly C).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)) =
          C[C.length - 2]'(by omega) := by
        have hc : (unitSqBotPoly C)[(i₀.val + 1) %
            (unitSqBotPoly C).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)) =
            (unitSqBotPoly C)[1]'(by omega) := by
          apply hGetIdx; exact hinext_mod
        have h1 := (hBotGet C 1 (by omega)).1 (by omega)
        have h2' : C[C.length - 1 - 1]'(by omega) = C[C.length - 2]'(by omega) := by
          apply hGetIdx; omega
        exact hc.trans (h1.trans h2')
      rw [hi₀_eq, hip_eq, hinext_eq]
      have hPrev_lt1 : (C[C.length - 2]'(by omega)).1 < 1 :=
        hVertFstLt1 hC (C.length - 2) (by omega)
      dsimp [det2D]
      rw [haR.1]
      have hdet_simp : (1 - 1) * ((C[C.length - 2]'(by omega)).2 - -1) -
          ((C[C.length - 1]'(by omega)).2 - -1) * ((C[C.length - 2]'(by omega)).1 - 1) =
          ((C[C.length - 1]'(by omega)).2 + 1) * (1 - (C[C.length - 2]'(by omega)).1) := by
        ring
      rw [hdet_simp]
      exact mul_pos (by linarith) (by linarith)

  exact ⟨hPosTop, hPosBot⟩


theorem unit_sq_half_triangulation_partition : WindingEngineSpec →
    ∀ (C : List (ℝ × ℝ)) (tris_t tris_b : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsUnitSqSpanChain C →
      PolyTriangulationData (unitSqTopPoly C) 1 tris_t →
      PolyTriangulationData (unitSqBotPoly C) 1 tris_b →
      ((⋃ t ∈ tris_t, triHull2D t) ∪ (⋃ t ∈ tris_b, triHull2D t) = closedSquare2 1) ∧
      ((⋃ t ∈ tris_t, triHull2D t) ∩ (⋃ t ∈ tris_b, triHull2D t) = polyChainSet2D C) :=
by
  intro hWind
  classical
  have hEdgeCrossSwap : ∀ a b x : ℝ × ℝ, edgeCrossInt b a x = -edgeCrossInt a b x := hWind.1
  clear hWind

  have hGetIdx : ∀ {α : Type} {L : List α} {m n : ℕ} {hm : m < L.length} {hn : n < L.length},
      m = n → L[m]'hm = L[n]'hn := by
    rintro _ _ _ _ _ _ rfl; rfl

  have hFinEdgeEq : ∀ (Q : List (ℝ × ℝ)) (x : ℝ × ℝ) (j : Fin Q.length) (r : ℕ)
      (hr : r < Q.length) (hjr : j.val = r),
      edgeCrossInt (Q[j.val]'j.isLt)
        (Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) x =
      edgeCrossInt (Q[r]'hr)
        (Q[(r + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr))) x := by
    rintro Q x ⟨jv, hjl⟩ r hr rfl
    rfl

  have hIdxArith : ∀ (K idx : ℕ), 2 ≤ K → idx < K - 1 →
      idx < K ∧ idx + 1 < K ∧ idx < K + 2 ∧ idx + 1 < K + 2 ∧ 0 < K + 2 ∧
      (K - 2 - idx) < K - 1 ∧
      K - 1 - (K - 2 - idx) = idx + 1 ∧
      K - 2 - (K - 2 - idx) = idx ∧
      K - 1 - (idx + 1) = K - 2 - idx ∧
      K - 1 - idx = (K - 2 - idx) + 1 := by
    intro K idx h2 hlt; omega

  have hTopEdge : ∀ {C : List (ℝ × ℝ)} (h2 : 2 ≤ C.length) (r : ℕ)
      (hr : r < (unitSqTopPoly C).length),
      let q_cur := (unitSqTopPoly C)[r]'hr
      let q_nxt := (unitSqTopPoly C)[(r + 1) % (unitSqTopPoly C).length]'(Nat.mod_lt _
        (by simp [unitSqTopPoly]))
      (∀ hr_ch : r < C.length - 1,
        q_cur = C[r]'(by omega) ∧ q_nxt = C[r + 1]'(by omega)) ∧
      (r = C.length - 1 → q_cur = C[C.length - 1]'(by omega) ∧ q_nxt = (1, 1)) ∧
      (r = C.length → q_cur = (1, 1) ∧ q_nxt = (-1, 1)) ∧
      (r = C.length + 1 → q_cur = (-1, 1) ∧ q_nxt = C[0]'(by omega)) := by
    unfold unitSqTopPoly
    intro C h2 r hr
    have hM : (C ++ [(1, 1), (-1, 1)]).length = C.length + 2 := by simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hr_ch
      have hmod : (r + 1) % (C ++ [(1, 1), (-1, 1)]).length = r + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨List.getElem_append_left (by omega), ?_⟩
      have hc : (C ++ [(1, 1), (-1, 1)])[(r + 1) % (C ++ [(1, 1), (-1, 1)]).length]'(by omega) =
          (C ++ [(1, 1), (-1, 1)])[r + 1]'(by omega) := by apply hGetIdx; exact hmod
      rw [hc, List.getElem_append_left (by omega)]
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length - 1 + 1) % (C ++ [(1, 1), (-1, 1)]).length = C.length := by
        rw [show C.length - 1 + 1 = C.length by omega]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨List.getElem_append_left (by omega), ?_⟩
      have hc : (C ++ [(1, 1), (-1, 1)])[(C.length - 1 + 1) % (C ++ [(1, 1), (-1, 1)]).length]'(by omega) =
          (C ++ [(1, 1), (-1, 1)])[C.length]'(by omega) := by apply hGetIdx; exact hmod
      rw [hc, List.getElem_append_right (le_refl _)]
      simp
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length + 1) % (C ++ [(1, 1), (-1, 1)]).length = C.length + 1 :=
        Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_right (le_refl _)]; simp
      · have hc : (C ++ [(1, 1), (-1, 1)])[(C.length + 1) % (C ++ [(1, 1), (-1, 1)]).length]'(by omega) =
            (C ++ [(1, 1), (-1, 1)])[C.length + 1]'(by omega) := by apply hGetIdx; exact hmod
        rw [hc, List.getElem_append_right (by omega)]
        simp
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length + 1 + 1) % (C ++ [(1, 1), (-1, 1)]).length = 0 := by
        rw [show C.length + 1 + 1 = (C ++ [(1, 1), (-1, 1)]).length by omega, Nat.mod_self]
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]; simp
      · have hc : (C ++ [(1, 1), (-1, 1)])[(C.length + 1 + 1) % (C ++ [(1, 1), (-1, 1)]).length]'(by omega) =
            (C ++ [(1, 1), (-1, 1)])[0]'(by omega) := by apply hGetIdx; exact hmod
        rw [hc, List.getElem_append_left (by omega)]

  have hBotEdge : ∀ {C : List (ℝ × ℝ)} (h2 : 2 ≤ C.length) (r : ℕ)
      (hr : r < (unitSqBotPoly C).length),
      let q_cur := (unitSqBotPoly C)[r]'hr
      let q_nxt := (unitSqBotPoly C)[(r + 1) % (unitSqBotPoly C).length]'(Nat.mod_lt _
        (by simp [unitSqBotPoly]))
      (∀ hr_ch : r < C.length - 1,
        q_cur = C[C.length - 1 - r]'(by omega) ∧ q_nxt = C[C.length - 2 - r]'(by omega)) ∧
      (r = C.length - 1 → q_cur = C[0]'(by omega) ∧ q_nxt = (-1, -1)) ∧
      (r = C.length → q_cur = (-1, -1) ∧ q_nxt = (1, -1)) ∧
      (r = C.length + 1 → q_cur = (1, -1) ∧ q_nxt = C[C.length - 1]'(by omega)) := by
    unfold unitSqBotPoly
    intro C h2 r hr
    have hM : (C.reverse ++ [(-1, -1), (1, -1)]).length = C.length + 2 := by simp
    have hRevLen : C.reverse.length = C.length := List.length_reverse
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hr_ch
      have hmod : (r + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length = r + 1 := Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_left (by omega), List.getElem_reverse]
      · have hc : (C.reverse ++ [(-1, -1), (1, -1)])[(r + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length]'(by omega) =
            (C.reverse ++ [(-1, -1), (1, -1)])[r + 1]'(by omega) := by apply hGetIdx; exact hmod
        rw [hc, List.getElem_append_left (by omega), List.getElem_reverse]
        apply hGetIdx; omega
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length - 1 + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length = C.length := by
        rw [show C.length - 1 + 1 = C.length by omega]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_left (by omega), List.getElem_reverse]
        apply hGetIdx; omega
      · have hc : (C.reverse ++ [(-1, -1), (1, -1)])[(C.length - 1 + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length]'(by omega) =
            (C.reverse ++ [(-1, -1), (1, -1)])[C.length]'(by omega) := by apply hGetIdx; exact hmod
        rw [hc, List.getElem_append_right (by omega)]
        simp [hRevLen]
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length = C.length + 1 :=
        Nat.mod_eq_of_lt (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]; simp [hRevLen]
      · have hc : (C.reverse ++ [(-1, -1), (1, -1)])[(C.length + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length]'(by omega) =
            (C.reverse ++ [(-1, -1), (1, -1)])[C.length + 1]'(by omega) := by apply hGetIdx; exact hmod
        rw [hc, List.getElem_append_right (by omega)]
        simp [hRevLen]
    · intro hr_eq
      subst hr_eq
      have hmod : (C.length + 1 + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length = 0 := by
        rw [show C.length + 1 + 1 = (C.reverse ++ [(-1, -1), (1, -1)]).length by omega, Nat.mod_self]
      refine ⟨?_, ?_⟩
      · rw [List.getElem_append_right (by omega)]
        simp [hRevLen]
      · have hc : (C.reverse ++ [(-1, -1), (1, -1)])[(C.length + 1 + 1) % (C.reverse ++ [(-1, -1), (1, -1)]).length]'(by omega) =
            (C.reverse ++ [(-1, -1), (1, -1)])[0]'(by omega) := by apply hGetIdx; exact hmod
        rw [hc, List.getElem_append_left (by omega), List.getElem_reverse]
        apply hGetIdx; omega

  have hWRayTop : ∀ {C : List (ℝ × ℝ)} (h2 : 2 ≤ C.length) (x : ℝ × ℝ),
      wRay (unitSqTopPoly C) x =
        (∑ i : Fin (C.length - 1),
          edgeCrossInt (C[i.val]'(by omega)) (C[i.val + 1]'(by omega)) x) +
        edgeCrossInt (C[C.length - 1]'(by omega)) (1, 1) x +
        edgeCrossInt (1, 1) (-1, 1) x +
        edgeCrossInt (-1, 1) (C[0]'(by omega)) x := by
    intro C h2 x
    unfold wRay
    rw [← Fin.sum_univ_def]
    have hM : (unitSqTopPoly C).length = C.length + 2 := by simp [unitSqTopPoly]
    have hLen : (unitSqTopPoly C).length = (C.length - 1) + 3 := by omega
    rw [← (finCongr hLen).symm.sum_comp, Fin.sum_univ_add, Fin.sum_univ_three]
    have hSumCh : (∑ i : Fin (C.length - 1),
        edgeCrossInt ((unitSqTopPoly C)[((finCongr hLen).symm (Fin.castAdd 3 i)).val]'(by omega))
          ((unitSqTopPoly C)[(((finCongr hLen).symm (Fin.castAdd 3 i)).val + 1) %
            (unitSqTopPoly C).length]'(Nat.mod_lt _ (by omega))) x) =
        ∑ i : Fin (C.length - 1),
          edgeCrossInt (C[i.val]'(by omega)) (C[i.val + 1]'(by omega)) x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_M : i.val < (unitSqTopPoly C).length := by omega
      rw [hFinEdgeEq (unitSqTopPoly C) x _ i.val hi_M rfl]
      obtain ⟨hch, _, _, _⟩ := hTopEdge h2 i.val hi_M
      obtain ⟨e1, e2⟩ := hch i.isLt
      rw [e1, e2]
    have hM1 : C.length - 1 < (unitSqTopPoly C).length := by omega
    have hM2 : C.length < (unitSqTopPoly C).length := by omega
    have hM3 : C.length + 1 < (unitSqTopPoly C).length := by omega
    obtain ⟨_, hK1, _, _⟩ := hTopEdge h2 (C.length - 1) hM1
    obtain ⟨eK1a, eK1b⟩ := hK1 rfl
    obtain ⟨_, _, hK, _⟩ := hTopEdge h2 C.length hM2
    obtain ⟨eKa, eKb⟩ := hK rfl
    obtain ⟨_, _, _, hK2⟩ := hTopEdge h2 (C.length + 1) hM3
    obtain ⟨eK2a, eK2b⟩ := hK2 rfl
    rw [hSumCh,
      hFinEdgeEq (unitSqTopPoly C) x ((finCongr hLen).symm (Fin.natAdd (C.length - 1) 0))
        (C.length - 1) hM1 rfl,
      hFinEdgeEq (unitSqTopPoly C) x ((finCongr hLen).symm (Fin.natAdd (C.length - 1) 1))
        C.length hM2 (by dsimp; omega),
      hFinEdgeEq (unitSqTopPoly C) x ((finCongr hLen).symm (Fin.natAdd (C.length - 1) 2))
        (C.length + 1) hM3 (by dsimp; omega),
      eK1a, eK1b, eKa, eKb, eK2a, eK2b]
    ring

  have hWRayBot : ∀ {C : List (ℝ × ℝ)} (h2 : 2 ≤ C.length) (x : ℝ × ℝ),
      wRay (unitSqBotPoly C) x =
        -(∑ i : Fin (C.length - 1),
          edgeCrossInt (C[i.val]'(by omega)) (C[i.val + 1]'(by omega)) x) +
        edgeCrossInt (C[0]'(by omega)) (-1, -1) x +
        edgeCrossInt (-1, -1) (1, -1) x +
        edgeCrossInt (1, -1) (C[C.length - 1]'(by omega)) x := by
    intro C h2 x
    unfold wRay
    rw [← Fin.sum_univ_def]
    have hM : (unitSqBotPoly C).length = C.length + 2 := by simp [unitSqBotPoly]
    have hLen : (unitSqBotPoly C).length = (C.length - 1) + 3 := by omega
    rw [← (finCongr hLen).symm.sum_comp, Fin.sum_univ_add, Fin.sum_univ_three]
    have hSumCh : (∑ r : Fin (C.length - 1),
        edgeCrossInt ((unitSqBotPoly C)[((finCongr hLen).symm (Fin.castAdd 3 r)).val]'(by omega))
          ((unitSqBotPoly C)[(((finCongr hLen).symm (Fin.castAdd 3 r)).val + 1) %
            (unitSqBotPoly C).length]'(Nat.mod_lt _ (by omega))) x) =
        -(∑ i : Fin (C.length - 1),
          edgeCrossInt (C[i.val]'(by omega)) (C[i.val + 1]'(by omega)) x) := by
      rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (C.length - 1))),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨hi_C, hi1_C, _, _, _, hrev_lt, hsub1, hsub2, hrev_eq, _⟩ :=
        hIdxArith C.length i.val h2 i.isLt
      obtain ⟨_, _, hrev_C2, _, _, _, _, _, _, _⟩ :=
        hIdxArith C.length (C.length - 2 - i.val) h2 hrev_lt
      have hr_M : C.length - 2 - i.val < (unitSqBotPoly C).length := hM.symm ▸ hrev_C2
      have hrev_val : ((finCongr hLen).symm (Fin.castAdd 3 (Fin.revPerm i))).val =
          C.length - 2 - i.val := by
        change (Fin.revPerm i).val = C.length - 2 - i.val
        rw [Fin.revPerm_apply, Fin.val_rev]
        exact hrev_eq
      rw [hFinEdgeEq (unitSqBotPoly C) x _ (C.length - 2 - i.val) hr_M hrev_val]
      obtain ⟨hch, _, _, _⟩ := hBotEdge h2 (C.length - 2 - i.val) hr_M
      obtain ⟨e1, e2⟩ := hch hrev_lt
      rw [e1, e2]
      have hc1 : C[C.length - 1 - (C.length - 2 - i.val)]'(by rw [hsub1]; exact hi1_C) =
          C[i.val + 1]'hi1_C := by
        apply hGetIdx; exact hsub1
      have hc2 : C[C.length - 2 - (C.length - 2 - i.val)]'(by rw [hsub2]; exact hi_C) =
          C[i.val]'hi_C := by
        apply hGetIdx; exact hsub2
      rw [hc1, hc2, hEdgeCrossSwap]
    have hM1 : C.length - 1 < (unitSqBotPoly C).length := by omega
    have hM2 : C.length < (unitSqBotPoly C).length := by omega
    have hM3 : C.length + 1 < (unitSqBotPoly C).length := by omega
    obtain ⟨_, hK1, _, _⟩ := hBotEdge h2 (C.length - 1) hM1
    obtain ⟨eK1a, eK1b⟩ := hK1 rfl
    obtain ⟨_, _, hK, _⟩ := hBotEdge h2 C.length hM2
    obtain ⟨eKa, eKb⟩ := hK rfl
    obtain ⟨_, _, _, hK2⟩ := hBotEdge h2 (C.length + 1) hM3
    obtain ⟨eK2a, eK2b⟩ := hK2 rfl
    rw [hSumCh,
      hFinEdgeEq (unitSqBotPoly C) x ((finCongr hLen).symm (Fin.natAdd (C.length - 1) 0))
        (C.length - 1) hM1 rfl,
      hFinEdgeEq (unitSqBotPoly C) x ((finCongr hLen).symm (Fin.natAdd (C.length - 1) 1))
        C.length hM2 (by dsimp; omega),
      hFinEdgeEq (unitSqBotPoly C) x ((finCongr hLen).symm (Fin.natAdd (C.length - 1) 2))
        (C.length + 1) hM3 (by dsimp; omega),
      eK1a, eK1b, eKa, eKb, eK2a, eK2b]
    ring

  have hEdgeCrossVertUp : ∀ {a b x : ℝ × ℝ}, a.1 = b.1 → a.2 < b.2 →
      edgeCrossInt a b x = if a.2 ≤ x.2 ∧ x.2 < b.2 ∧ x.1 < a.1 then 1 else 0 := by
    intro a b x hab1 hab2
    unfold edgeCrossInt
    by_cases hband : a.2 ≤ x.2 ∧ x.2 < b.2
    · have hdy : 0 < b.2 - a.2 := by linarith
      by_cases hlt : x.1 < a.1
      · have hprod : (x.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x.2 - a.2) := by
          rw [← hab1, sub_self, zero_mul]
          exact mul_neg_of_neg_of_pos (by linarith) hdy
        simp [hband, hlt, hprod]
      · have hprod : ¬ ((x.1 - a.1) * (b.2 - a.2) < (b.1 - a.1) * (x.2 - a.2)) := by
          rw [← hab1, sub_self, zero_mul, not_lt]
          exact mul_nonneg (by linarith) (le_of_lt hdy)
        simp [hband, hlt, hprod]
    · have hn2 : ¬ (b.2 ≤ x.2 ∧ x.2 < a.2) := by intro h; linarith
      have hband3 : ¬ (a.2 ≤ x.2 ∧ x.2 < b.2 ∧ x.1 < a.1) := fun h => hband ⟨h.1, h.2.1⟩
      simp [hband, hn2, hband3]

  have hConvSq1 : Convex ℝ (closedSquare2 1) := by
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_⟩
    · change |a * p.1 + b * q.1| ≤ 1
      calc |a * p.1 + b * q.1| ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
        _ = a * |p.1| + b * |q.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp.1 ha)
            (mul_le_mul_of_nonneg_left hq.1 hb)
        _ = 1 := by linarith
    · change |a * p.2 + b * q.2| ≤ 1
      calc |a * p.2 + b * q.2| ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
        _ = a * |p.2| + b * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
            (mul_le_mul_of_nonneg_left hq.2 hb)
        _ = 1 := by linarith

  have hTriHullBary : ∀ (a b c p : ℝ × ℝ),
      p ∈ triHull2D (a, b, c) →
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          p = α • a + β • b + γ • c := by
    intro a b c p hp
    let S_bary : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ q = α • a + β • b + γ • c}
    have hConv : Convex ℝ S_bary := by
      rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
        y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ u v hu hv huv
      refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
        by positivity, by positivity, by positivity,
        by linear_combination u * hsum₁ + v * hsum₂ + huv, ?_⟩
      ext <;> dsimp <;> ring
    have hSub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S_bary := by
      rintro q (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    exact convexHull_min hSub hConv hp

  intro C tris_t tris_b hC hPT_t hPT_b
  have h2 : 2 ≤ C.length := hC.1
  have h0 : 0 < C.length := by omega
  have hL : C.length - 1 < C.length := by omega
  obtain ⟨haL, haR, hInt, _⟩ := hC.2 h0 hL
  clear hC
  let aL : ℝ × ℝ := C[0]'h0
  let aR : ℝ × ℝ := C[C.length - 1]'hL
  obtain ⟨haL_lo, haL_hi⟩ := abs_lt.mp haL.2
  obtain ⟨haR_lo, haR_hi⟩ := abs_lt.mp haR.2

  have hChainVertMem : ∀ v ∈ C, v ∈ polyChainSet2D C := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨m, hm, rfl⟩
    unfold polyChainSet2D
    rw [Set.mem_iUnion]
    by_cases hm' : m < C.length - 1
    · exact ⟨⟨m, hm'⟩, left_mem_segment ℝ _ _⟩
    · have hm_eq : m = (C.length - 2) + 1 := by omega
      have hm2 : C.length - 2 < C.length - 1 := by omega
      refine ⟨⟨C.length - 2, hm2⟩, ?_⟩
      have hc : C[m]'hm = C[(C.length - 2) + 1]'(Nat.add_lt_of_lt_sub hm2) := by
        apply hGetIdx; exact hm_eq
      rw [hc]
      exact right_mem_segment ℝ _ _

  have hChainPtBounds : ∀ p ∈ polyChainSet2D C,
      |p.2| < 1 ∧ |p.1| ≤ 1 ∧
      (p.1 = -1 → p = aL) ∧
      (p.1 = 1 → p = aR) := by
    intro p hp
    by_cases hEnd : p ∈ ({aL, aR} : Set (ℝ × ℝ))
    · rcases hEnd with rfl | rfl
      · exact ⟨haL.2, by rw [haL.1]; norm_num, fun _ => rfl, fun h1 => by linarith [haL.1]⟩
      · exact ⟨haR.2, by rw [haR.1]; norm_num, fun h1 => by linarith [haR.1], fun _ => rfl⟩
    · obtain ⟨hp1, hp2⟩ := hInt ⟨hp, hEnd⟩
      obtain ⟨hp1a, hp1b⟩ := abs_lt.mp hp1
      exact ⟨hp2, le_of_lt hp1, fun h => by linarith, fun h => by linarith⟩

  have hWRaySumOpen : ∀ x : ℝ × ℝ,
      |x.1| < 1 → |x.2| < 1 →
      wRay (unitSqTopPoly C) x + wRay (unitSqBotPoly C) x = 1 := by
    intro x hx1 hx2
    obtain ⟨hx1_lo, hx1_hi⟩ := abs_lt.mp hx1
    obtain ⟨hx2_lo, hx2_hi⟩ := abs_lt.mp hx2
    rw [hWRayTop h2 x, hWRayBot h2 x]
    have hHoriz1 : edgeCrossInt (1, 1) (-1, 1) x = 0 := by
      unfold edgeCrossInt; dsimp; split_ifs <;> linarith
    have hHoriz2 : edgeCrossInt (-1, -1) (1, -1) x = 0 := by
      unfold edgeCrossInt; dsimp; split_ifs <;> linarith
    have hWest1 : edgeCrossInt (-1, 1) aL x = 0 := by
      rw [hEdgeCrossSwap, hEdgeCrossVertUp haL.1 (by linarith)]
      have hcond : ¬ (aL.2 ≤ x.2 ∧ x.2 < ((-1 : ℝ), (1 : ℝ)).2 ∧ x.1 < aL.1) := by
        rw [haL.1]; intro h; linarith [h.2.2]
      split_ifs; norm_num
    have hWest2 : edgeCrossInt aL (-1, -1) x = 0 := by
      rw [hEdgeCrossSwap, hEdgeCrossVertUp haL.1.symm (by linarith)]
      have hcond : ¬ (((-1 : ℝ), (-1 : ℝ)).2 ≤ x.2 ∧ x.2 < aL.2 ∧
          x.1 < ((-1 : ℝ), (-1 : ℝ)).1) := by
        dsimp; intro h; linarith [h.2.2]
      split_ifs; norm_num
    rw [hHoriz1, hHoriz2, hWest1, hWest2]
    rcases lt_or_ge x.2 aR.2 with hlt | hge
    · have hEastTop : edgeCrossInt aR (1, 1) x = 0 := by
        rw [hEdgeCrossVertUp haR.1 (by linarith)]
        have hcond : ¬ (aR.2 ≤ x.2 ∧ x.2 < ((1 : ℝ), (1 : ℝ)).2 ∧ x.1 < aR.1) :=
          fun h => by linarith [h.1]
        split_ifs; norm_num
      have hEastBot : edgeCrossInt (1, -1) aR x = 1 := by
        rw [hEdgeCrossVertUp haR.1.symm (by linarith)]
        have hcond : ((1 : ℝ), (-1 : ℝ)).2 ≤ x.2 ∧ x.2 < aR.2 ∧ x.1 < ((1 : ℝ), (-1 : ℝ)).1 :=
          ⟨le_of_lt hx2_lo, hlt, hx1_hi⟩
        split_ifs; norm_num
      rw [hEastTop, hEastBot]; ring
    · have hEastTop : edgeCrossInt aR (1, 1) x = 1 := by
        rw [hEdgeCrossVertUp haR.1 (by linarith)]
        have hcond : aR.2 ≤ x.2 ∧ x.2 < ((1 : ℝ), (1 : ℝ)).2 ∧ x.1 < aR.1 := by
          rw [haR.1]; exact ⟨hge, hx2_hi, hx1_hi⟩
        split_ifs; norm_num
      have hEastBot : edgeCrossInt (1, -1) aR x = 0 := by
        rw [hEdgeCrossVertUp haR.1.symm (by linarith)]
        have hcond : ¬ (((1 : ℝ), (-1 : ℝ)).2 ≤ x.2 ∧ x.2 < aR.2 ∧
            x.1 < ((1 : ℝ), (-1 : ℝ)).1) := fun h => by linarith [h.2.1]
        split_ifs; norm_num
      rw [hEastTop, hEastBot]; ring

  have hVertTopProps : ∀ v ∈ unitSqTopPoly C,
      v ∈ closedSquare2 1 ∧ -1 < v.2 ∧
      (v.1 = -1 → aL.2 ≤ v.2) ∧ (v.1 = 1 → aR.2 ≤ v.2) := by
    intro v hv
    simp only [unitSqTopPoly, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hvC | rfl | rfl
    · obtain ⟨hy, hx, hx_m1, hx_p1⟩ := hChainPtBounds v (hChainVertMem v hvC)
      refine ⟨⟨hx, le_of_lt hy⟩, (abs_lt.mp hy).1, ?_, ?_⟩
      · intro h1; rw [hx_m1 h1]
      · intro h1; rw [hx_p1 h1]
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, fun _ => le_of_lt haR_hi⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, fun _ => le_of_lt haL_hi, by norm_num⟩

  have hVertBotProps : ∀ w ∈ unitSqBotPoly C,
      w ∈ closedSquare2 1 ∧ w.2 < 1 ∧
      (w.1 = -1 → w.2 ≤ aL.2) ∧ (w.1 = 1 → w.2 ≤ aR.2) := by
    intro w hw
    simp only [unitSqBotPoly, List.mem_append, List.mem_reverse,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hwC | rfl | rfl
    · obtain ⟨hy, hx, hx_m1, hx_p1⟩ := hChainPtBounds w (hChainVertMem w hwC)
      refine ⟨⟨hx, le_of_lt hy⟩, (abs_lt.mp hy).2, ?_, ?_⟩
      · intro h1; rw [hx_m1 h1]
      · intro h1; rw [hx_p1 h1]
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, fun _ => le_of_lt haL_lo, by norm_num⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, fun _ => le_of_lt haR_lo⟩

  have hChainSubTop : polyChainSet2D C ⊆ polyEdgeSet2D (unitSqTopPoly C) := by
    intro p hp
    simp only [polyChainSet2D, Set.mem_iUnion] at hp
    rcases hp with ⟨i, hpi⟩
    simp only [polyEdgeSet2D, Set.mem_iUnion]
    obtain ⟨_, _, hi_K2, _, _, _, _, _, _, _⟩ := hIdxArith C.length i.val h2 i.isLt
    have hM : (unitSqTopPoly C).length = C.length + 2 := by simp [unitSqTopPoly]
    refine ⟨⟨i.val, hM.symm ▸ hi_K2⟩, ?_⟩
    obtain ⟨hch, _, _, _⟩ := hTopEdge h2 i.val (hM.symm ▸ hi_K2)
    obtain ⟨e1, e2⟩ := hch i.isLt
    rwa [e1, e2]

  have hChainSubBot : polyChainSet2D C ⊆ polyEdgeSet2D (unitSqBotPoly C) := by
    intro p hp
    simp only [polyChainSet2D, Set.mem_iUnion] at hp
    rcases hp with ⟨i, hpi⟩
    simp only [polyEdgeSet2D, Set.mem_iUnion]
    obtain ⟨hi_K, hi1_K, _, _, _, hrev_lt, hsub1, hsub2, _, _⟩ :=
      hIdxArith C.length i.val h2 i.isLt
    obtain ⟨_, _, hrev_K2, _, _, _, _, _, _, _⟩ :=
      hIdxArith C.length (C.length - 2 - i.val) h2 hrev_lt
    have hM : (unitSqBotPoly C).length = C.length + 2 := by simp [unitSqBotPoly]
    refine ⟨⟨C.length - 2 - i.val, hM.symm ▸ hrev_K2⟩, ?_⟩
    obtain ⟨hch, _, _, _⟩ := hBotEdge h2 (C.length - 2 - i.val) (hM.symm ▸ hrev_K2)
    obtain ⟨e1, e2⟩ := hch hrev_lt
    rw [e1, e2, segment_symm]
    have hc1 : C[C.length - 2 - (C.length - 2 - i.val)]'(by rw [hsub2]; exact hi_K) =
        C[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) := by
      apply hGetIdx; exact hsub2
    have hc2 : C[C.length - 1 - (C.length - 2 - i.val)]'(by rw [hsub1]; exact hi1_K) =
        C[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) := by
      apply hGetIdx; exact hsub1
    rwa [hc1, hc2]

  have hOpenNotEdgeTop : ∀ x : ℝ × ℝ, |x.1| < 1 → |x.2| < 1 → x ∉ polyChainSet2D C →
      x ∉ polyEdgeSet2D (unitSqTopPoly C) := by
    intro x hx1 hx2 hx_nch hmem
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hmem
    rcases hmem with ⟨i, hseg⟩
    have hM : (unitSqTopPoly C).length = C.length + 2 := by simp [unitSqTopPoly]
    have hi_lt : i.val < C.length + 2 := hM ▸ i.isLt
    obtain ⟨hch, hK1, hK, hK2⟩ := hTopEdge h2 i.val i.isLt
    by_cases hi : i.val < C.length - 1
    · obtain ⟨e1, e2⟩ := hch hi
      rw [e1, e2] at hseg
      exact hx_nch (Set.mem_iUnion.mpr ⟨⟨i.val, hi⟩, hseg⟩)
    · rw [segment_eq_image] at hseg
      rcases hseg with ⟨α, _, heq⟩
      by_cases hi1 : i.val = C.length - 1
      · obtain ⟨e1, e2⟩ := hK1 hi1
        rw [e1, e2] at heq
        have h1 := congrArg Prod.fst heq; dsimp at h1; rw [haR.1] at h1
        have h1' : x.1 = 1 := by linarith
        rw [h1', abs_one] at hx1; linarith
      · by_cases hi2 : i.val = C.length
        · obtain ⟨e1, e2⟩ := hK hi2
          rw [e1, e2] at heq
          have h2' := congrArg Prod.snd heq; dsimp at h2'
          have h2'' : x.2 = 1 := by linarith
          rw [h2'', abs_one] at hx2; linarith
        · have hi3 : i.val = C.length + 1 := by omega
          obtain ⟨e1, e2⟩ := hK2 hi3
          rw [e1, e2] at heq
          have h1 := congrArg Prod.fst heq; dsimp at h1; rw [haL.1] at h1
          have h1' : x.1 = -1 := by linarith
          rw [h1', abs_neg, abs_one] at hx1; linarith

  have hOpenNotEdgeBot : ∀ x : ℝ × ℝ, |x.1| < 1 → |x.2| < 1 → x ∉ polyChainSet2D C →
      x ∉ polyEdgeSet2D (unitSqBotPoly C) := by
    intro x hx1 hx2 hx_nch hmem
    simp only [polyEdgeSet2D, Set.mem_iUnion] at hmem
    rcases hmem with ⟨i, hseg⟩
    have hM : (unitSqBotPoly C).length = C.length + 2 := by simp [unitSqBotPoly]
    have hi_lt : i.val < C.length + 2 := hM ▸ i.isLt
    obtain ⟨hch, hK1, hK, hK2⟩ := hBotEdge h2 i.val i.isLt
    by_cases hi : i.val < C.length - 1
    · obtain ⟨_, _, _, _, _, hrev_lt, _, _, _, hsub_last⟩ :=
        hIdxArith C.length i.val h2 hi
      obtain ⟨e1, e2⟩ := hch hi
      rw [e1, e2, segment_symm] at hseg
      have hc : C[C.length - 1 - i.val]'(by rw [hsub_last]; exact Nat.add_lt_of_lt_sub hrev_lt) =
          C[(C.length - 2 - i.val) + 1]'(Nat.add_lt_of_lt_sub hrev_lt) := by
        apply hGetIdx; exact hsub_last
      rw [hc] at hseg
      exact hx_nch (Set.mem_iUnion.mpr ⟨⟨C.length - 2 - i.val, hrev_lt⟩, hseg⟩)
    · rw [segment_eq_image] at hseg
      rcases hseg with ⟨α, _, heq⟩
      by_cases hi1 : i.val = C.length - 1
      · obtain ⟨e1, e2⟩ := hK1 hi1
        rw [e1, e2] at heq
        have h1 := congrArg Prod.fst heq; dsimp at h1; rw [haL.1] at h1
        have h1' : x.1 = -1 := by linarith
        rw [h1', abs_neg, abs_one] at hx1; linarith
      · by_cases hi2 : i.val = C.length
        · obtain ⟨e1, e2⟩ := hK hi2
          rw [e1, e2] at heq
          have h2' := congrArg Prod.snd heq; dsimp at h2'
          have h2'' : x.2 = -1 := by linarith
          rw [h2'', abs_neg, abs_one] at hx2; linarith
        · have hi3 : i.val = C.length + 1 := by omega
          obtain ⟨e1, e2⟩ := hK2 hi3
          rw [e1, e2] at heq
          have h1 := congrArg Prod.fst heq; dsimp at h1; rw [haR.1] at h1
          have h1' : x.1 = 1 := by linarith
          rw [h1', abs_one] at hx1; linarith

  have hCapEdgeTop : segment ℝ aR (1, 1) ⊆ ⋃ t ∈ tris_t, triHull2D t ∧
      segment ℝ (1, 1) (-1, 1) ⊆ ⋃ t ∈ tris_t, triHull2D t ∧
      segment ℝ (-1, 1) aL ⊆ ⋃ t ∈ tris_t, triHull2D t := by
    have hM : (unitSqTopPoly C).length = C.length + 2 := by simp [unitSqTopPoly]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; apply hPT_t.2.2.2.1; simp only [polyEdgeSet2D, Set.mem_iUnion]
      obtain ⟨_, hK1, _, _⟩ := hTopEdge h2 (C.length - 1) (by omega)
      obtain ⟨e1, e2⟩ := hK1 rfl
      exact ⟨⟨C.length - 1, by omega⟩, by rwa [e1, e2]⟩
    · intro x hx; apply hPT_t.2.2.2.1; simp only [polyEdgeSet2D, Set.mem_iUnion]
      obtain ⟨_, _, hK, _⟩ := hTopEdge h2 C.length (by omega)
      obtain ⟨e1, e2⟩ := hK rfl
      exact ⟨⟨C.length, by omega⟩, by rwa [e1, e2]⟩
    · intro x hx; apply hPT_t.2.2.2.1; simp only [polyEdgeSet2D, Set.mem_iUnion]
      obtain ⟨_, _, _, hK2⟩ := hTopEdge h2 (C.length + 1) (by omega)
      obtain ⟨e1, e2⟩ := hK2 rfl
      exact ⟨⟨C.length + 1, by omega⟩, by rwa [e1, e2]⟩

  have hCapEdgeBot : segment ℝ aL (-1, -1) ⊆ ⋃ t ∈ tris_b, triHull2D t ∧
      segment ℝ (-1, -1) (1, -1) ⊆ ⋃ t ∈ tris_b, triHull2D t ∧
      segment ℝ (1, -1) aR ⊆ ⋃ t ∈ tris_b, triHull2D t := by
    have hM : (unitSqBotPoly C).length = C.length + 2 := by simp [unitSqBotPoly]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx; apply hPT_b.2.2.2.1; simp only [polyEdgeSet2D, Set.mem_iUnion]
      obtain ⟨_, hK1, _, _⟩ := hBotEdge h2 (C.length - 1) (by omega)
      obtain ⟨e1, e2⟩ := hK1 rfl
      exact ⟨⟨C.length - 1, by omega⟩, by rwa [e1, e2]⟩
    · intro x hx; apply hPT_b.2.2.2.1; simp only [polyEdgeSet2D, Set.mem_iUnion]
      obtain ⟨_, _, hK, _⟩ := hBotEdge h2 C.length (by omega)
      obtain ⟨e1, e2⟩ := hK rfl
      exact ⟨⟨C.length, by omega⟩, by rwa [e1, e2]⟩
    · intro x hx; apply hPT_b.2.2.2.1; simp only [polyEdgeSet2D, Set.mem_iUnion]
      obtain ⟨_, _, _, hK2⟩ := hBotEdge h2 (C.length + 1) (by omega)
      obtain ⟨e1, e2⟩ := hK2 rfl
      exact ⟨⟨C.length + 1, by omega⟩, by rwa [e1, e2]⟩

  refine ⟨?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro x (hx | hx)
      · simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨t, ht, hxt⟩
        obtain ⟨vt1, vt2, vt3, _⟩ := hPT_t.2.1 t ht
        refine convexHull_min ?_ hConvSq1 hxt
        rintro q (rfl | rfl | rfl)
        · exact (hVertTopProps _ vt1).1
        · exact (hVertTopProps _ vt2).1
        · exact (hVertTopProps _ vt3).1
      · simp only [Set.mem_iUnion] at hx
        rcases hx with ⟨t, ht, hxt⟩
        obtain ⟨vt1, vt2, vt3, _⟩ := hPT_b.2.1 t ht
        refine convexHull_min ?_ hConvSq1 hxt
        rintro q (rfl | rfl | rfl)
        · exact (hVertBotProps _ vt1).1
        · exact (hVertBotProps _ vt2).1
        · exact (hVertBotProps _ vt3).1
    · intro x ⟨hx1, hx2⟩
      rcases lt_or_eq_of_le hx1 with hx1_lt | hx1_eq
      · rcases lt_or_eq_of_le hx2 with hx2_lt | hx2_eq
        · by_cases hx_ch : x ∈ polyChainSet2D C
          · exact Or.inl (hPT_t.2.2.2.1 (hChainSubTop hx_ch))
          · have hnt := hOpenNotEdgeTop x hx1_lt hx2_lt hx_ch
            have hnb := hOpenNotEdgeBot x hx1_lt hx2_lt hx_ch
            obtain ⟨hiff_t, hor_t⟩ := hPT_t.2.2.2.2.1 x hnt
            obtain ⟨hiff_b, _⟩ := hPT_b.2.2.2.2.1 x hnb
            have hsum := hWRaySumOpen x hx1_lt hx2_lt
            rcases hor_t with ht0 | ht1
            · right; apply hiff_b.mpr; omega
            · left; exact hiff_t.mpr ht1
        · rcases eq_or_eq_neg_of_abs_eq hx2_eq with hy1 | hym1
          · left; apply hCapEdgeTop.2.1; rw [segment_eq_image]
            obtain ⟨hx1a, hx1b⟩ := abs_le.mp hx1
            refine ⟨(1 - x.1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
            ext <;> dsimp <;> linarith
          · right; apply hCapEdgeBot.2.1; rw [segment_eq_image]
            obtain ⟨hx1a, hx1b⟩ := abs_le.mp hx1
            refine ⟨(x.1 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
            ext <;> dsimp <;> linarith
      · obtain ⟨hx2a, hx2b⟩ := abs_le.mp hx2
        rcases eq_or_eq_neg_of_abs_eq hx1_eq with hx_p1 | hx_m1
        · rcases le_total x.2 aR.2 with hle | hge
          · right; apply hCapEdgeBot.2.2; rw [segment_eq_image]
            have hpos : 0 < aR.2 + 1 := by linarith
            refine ⟨(x.2 + 1) / (aR.2 + 1),
              ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
            ext
            · change (1 - (x.2 + 1) / (aR.2 + 1)) * 1 + ((x.2 + 1) / (aR.2 + 1)) * aR.1 = x.1
              rw [haR.1, hx_p1]; ring
            · change (1 - (x.2 + 1) / (aR.2 + 1)) * (-1) + ((x.2 + 1) / (aR.2 + 1)) * aR.2 = x.2
              field_simp [ne_of_gt hpos]; ring
          · left; apply hCapEdgeTop.1; rw [segment_eq_image]
            have hpos : 0 < 1 - aR.2 := by linarith
            refine ⟨(x.2 - aR.2) / (1 - aR.2),
              ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
            ext
            · change (1 - (x.2 - aR.2) / (1 - aR.2)) * aR.1 +
                ((x.2 - aR.2) / (1 - aR.2)) * 1 = x.1
              rw [haR.1, hx_p1]; ring
            · change (1 - (x.2 - aR.2) / (1 - aR.2)) * aR.2 +
                ((x.2 - aR.2) / (1 - aR.2)) * 1 = x.2
              field_simp [ne_of_gt hpos]; ring
        · rcases le_total aL.2 x.2 with hge | hle
          · left; apply hCapEdgeTop.2.2; rw [segment_eq_image]
            have hpos : 0 < 1 - aL.2 := by linarith
            refine ⟨(1 - x.2) / (1 - aL.2),
              ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
            ext
            · change (1 - (1 - x.2) / (1 - aL.2)) * (-1) +
                ((1 - x.2) / (1 - aL.2)) * aL.1 = x.1
              rw [haL.1, hx_m1]; ring
            · change (1 - (1 - x.2) / (1 - aL.2)) * 1 +
                ((1 - x.2) / (1 - aL.2)) * aL.2 = x.2
              field_simp [ne_of_gt hpos]; ring
          · right; apply hCapEdgeBot.1; rw [segment_eq_image]
            have hpos : 0 < aL.2 + 1 := by linarith
            refine ⟨(aL.2 - x.2) / (aL.2 + 1),
              ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
            ext
            · change (1 - (aL.2 - x.2) / (aL.2 + 1)) * aL.1 +
                ((aL.2 - x.2) / (aL.2 + 1)) * (-1) = x.1
              rw [haL.1, hx_m1]; ring
            · change (1 - (aL.2 - x.2) / (aL.2 + 1)) * aL.2 +
                ((aL.2 - x.2) / (aL.2 + 1)) * (-1) = x.2
              field_simp [ne_of_gt hpos]; ring
  · apply Set.Subset.antisymm
    · rintro x ⟨hx_t, hx_b⟩
      by_cases hOpen : |x.1| < 1 ∧ |x.2| < 1
      · by_contra hx_nch
        have hnt := hOpenNotEdgeTop x hOpen.1 hOpen.2 hx_nch
        have hnb := hOpenNotEdgeBot x hOpen.1 hOpen.2 hx_nch
        have hw_t : wRay (unitSqTopPoly C) x = 1 := (hPT_t.2.2.2.2.1 x hnt).1.mp hx_t
        have hw_b : wRay (unitSqBotPoly C) x = 1 := (hPT_b.2.2.2.2.1 x hnb).1.mp hx_b
        have hsum := hWRaySumOpen x hOpen.1 hOpen.2
        omega
      · simp only [Set.mem_iUnion] at hx_t hx_b
        rcases hx_t with ⟨t₁, ht₁, hxt₁⟩
        rcases hx_b with ⟨t₂, ht₂, hxt₂⟩
        obtain ⟨vt1, vt2, vt3, _⟩ := hPT_t.2.1 t₁ ht₁
        obtain ⟨wb1, wb2, wb3, _⟩ := hPT_b.2.1 t₂ ht₂
        have hT1 := hVertTopProps t₁.1 vt1
        have hT2 := hVertTopProps t₁.2.1 vt2
        have hT3 := hVertTopProps t₁.2.2 vt3
        have hB1 := hVertBotProps t₂.1 wb1
        have hB2 := hVertBotProps t₂.2.1 wb2
        have hB3 := hVertBotProps t₂.2.2 wb3
        rcases hTriHullBary t₁.1 t₁.2.1 t₁.2.2 x hxt₁ with
          ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hsumα, hx_eqα⟩
        rcases hTriHullBary t₂.1 t₂.2.1 t₂.2.2 x hxt₂ with
          ⟨β₁, β₂, β₃, hβ₁, hβ₂, hβ₃, hsumβ, hx_eqβ⟩
        have hx1_α : x.1 = α₁ * t₁.1.1 + α₂ * t₁.2.1.1 + α₃ * t₁.2.2.1 :=
          congrArg Prod.fst hx_eqα
        have hx2_α : x.2 = α₁ * t₁.1.2 + α₂ * t₁.2.1.2 + α₃ * t₁.2.2.2 :=
          congrArg Prod.snd hx_eqα
        have hx1_β : x.1 = β₁ * t₂.1.1 + β₂ * t₂.2.1.1 + β₃ * t₂.2.2.1 :=
          congrArg Prod.fst hx_eqβ
        have hx2_β : x.2 = β₁ * t₂.1.2 + β₂ * t₂.2.1.2 + β₃ * t₂.2.2.2 :=
          congrArg Prod.snd hx_eqβ
        have hConvStrictLo : ∀ {w₁ w₂ w₃ y₁ y₂ y₃ bnd z : ℝ},
            0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
            z = w₁ * y₁ + w₂ * y₂ + w₃ * y₃ →
            bnd < y₁ → bnd < y₂ → bnd < y₃ → bnd < z := by
          intro w₁ w₂ w₃ y₁ y₂ y₃ bnd z hw₁ hw₂ hw₃ hwsum hz hy₁ hy₂ hy₃
          have hdiff : z - bnd = w₁ * (y₁ - bnd) + w₂ * (y₂ - bnd) + w₃ * (y₃ - bnd) := by
            linear_combination hz + bnd * hwsum
          rcases eq_or_lt_of_le hw₁ with rfl | hpos₁
          · rcases eq_or_lt_of_le hw₂ with rfl | hpos₂
            · have hw₃1 : w₃ = 1 := by linarith
              rw [hw₃1] at hdiff; linarith
            · have hm2 : 0 < w₂ * (y₂ - bnd) := mul_pos hpos₂ (by linarith)
              have hm3 : 0 ≤ w₃ * (y₃ - bnd) := mul_nonneg hw₃ (by linarith)
              linarith
          · have hm1 : 0 < w₁ * (y₁ - bnd) := mul_pos hpos₁ (by linarith)
            have hm2 : 0 ≤ w₂ * (y₂ - bnd) := mul_nonneg hw₂ (by linarith)
            have hm3 : 0 ≤ w₃ * (y₃ - bnd) := mul_nonneg hw₃ (by linarith)
            linarith
        have hx2_gt_m1 : -1 < x.2 :=
          hConvStrictLo hα₁ hα₂ hα₃ hsumα hx2_α hT1.2.1 hT2.2.1 hT3.2.1
        have hx2_lt_p1 : x.2 < 1 := by
          have hneg := hConvStrictLo hβ₁ hβ₂ hβ₃ hsumβ
            (show -x.2 = β₁ * (-t₂.1.2) + β₂ * (-t₂.2.1.2) + β₃ * (-t₂.2.2.2) by
              rw [hx2_β]; ring)
            (show -1 < -t₂.1.2 by linarith [hB1.2.1])
            (show -1 < -t₂.2.1.2 by linarith [hB2.2.1])
            (show -1 < -t₂.2.2.2 by linarith [hB3.2.1])
          linarith
        have hx2_abs : |x.2| < 1 := abs_lt.mpr ⟨hx2_gt_m1, hx2_lt_p1⟩
        obtain ⟨t1a, t1b⟩ := abs_le.mp hT1.1.1
        obtain ⟨t2a, t2b⟩ := abs_le.mp hT2.1.1
        obtain ⟨t3a, t3b⟩ := abs_le.mp hT3.1.1
        obtain ⟨w1a, w1b⟩ := abs_le.mp hB1.1.1
        obtain ⟨w2a, w2b⟩ := abs_le.mp hB2.1.1
        obtain ⟨w3a, w3b⟩ := abs_le.mp hB3.1.1
        have hx1_le1 : |x.1| ≤ 1 := by
          have hlo_id : x.1 + 1 = α₁ * (t₁.1.1 + 1) + α₂ * (t₁.2.1.1 + 1) +
              α₃ * (t₁.2.2.1 + 1) := by
            linear_combination hx1_α - hsumα
          have hhi_id : 1 - x.1 = α₁ * (1 - t₁.1.1) + α₂ * (1 - t₁.2.1.1) +
              α₃ * (1 - t₁.2.2.1) := by
            linear_combination -hx1_α - hsumα
          have h1p : 0 ≤ α₁ * (t₁.1.1 + 1) := mul_nonneg hα₁ (by linarith)
          have h2p : 0 ≤ α₂ * (t₁.2.1.1 + 1) := mul_nonneg hα₂ (by linarith)
          have h3p : 0 ≤ α₃ * (t₁.2.2.1 + 1) := mul_nonneg hα₃ (by linarith)
          have h1m : 0 ≤ α₁ * (1 - t₁.1.1) := mul_nonneg hα₁ (by linarith)
          have h2m : 0 ≤ α₂ * (1 - t₁.2.1.1) := mul_nonneg hα₂ (by linarith)
          have h3m : 0 ≤ α₃ * (1 - t₁.2.2.1) := mul_nonneg hα₃ (by linarith)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hx1_eq1 : |x.1| = 1 := by
          rcases lt_or_eq_of_le hx1_le1 with hlt | heq
          · exact False.elim (hOpen ⟨hlt, hx2_abs⟩)
          · exact heq
        have hPinWeight : ∀ (w u vy y₀ : ℝ), 0 ≤ w → w * u = 0 →
            (u = 0 → y₀ ≤ vy) → 0 ≤ w * (vy - y₀) := by
          intro w u vy y₀ hw hwu hpin
          rcases eq_or_lt_of_le hw with rfl | hw_pos
          · simp
          · have hu0 : u = 0 := (mul_eq_zero.mp hwu).resolve_left (ne_of_gt hw_pos)
            exact mul_nonneg hw (by linarith [hpin hu0])
        have hPinWeightHi : ∀ (w u vy y₀ : ℝ), 0 ≤ w → w * u = 0 →
            (u = 0 → vy ≤ y₀) → w * (vy - y₀) ≤ 0 := by
          intro w u vy y₀ hw hwu hpin
          rcases eq_or_lt_of_le hw with rfl | hw_pos
          · simp
          · have hu0 : u = 0 := (mul_eq_zero.mp hwu).resolve_left (ne_of_gt hw_pos)
            exact mul_nonpos_of_nonneg_of_nonpos hw (by linarith [hpin hu0])
        rcases eq_or_eq_neg_of_abs_eq hx1_eq1 with hx_p1 | hx_m1
        · have hsum0_t : α₁ * (1 - t₁.1.1) + α₂ * (1 - t₁.2.1.1) + α₃ * (1 - t₁.2.2.1) = 0 := by
            have h1 := hx1_α; rw [hx_p1] at h1
            calc α₁ * (1 - t₁.1.1) + α₂ * (1 - t₁.2.1.1) + α₃ * (1 - t₁.2.2.1)
                = (α₁ + α₂ + α₃) - (α₁ * t₁.1.1 + α₂ * t₁.2.1.1 + α₃ * t₁.2.2.1) := by ring
              _ = 1 - 1 := by rw [hsumα, ← h1]
              _ = 0 := sub_self 1
          have hn1 : 0 ≤ α₁ * (1 - t₁.1.1) := mul_nonneg hα₁ (by linarith)
          have hn2 : 0 ≤ α₂ * (1 - t₁.2.1.1) := mul_nonneg hα₂ (by linarith)
          have hn3 : 0 ≤ α₃ * (1 - t₁.2.2.1) := mul_nonneg hα₃ (by linarith)
          have hp1 : 0 ≤ α₁ * (t₁.1.2 - aR.2) :=
            hPinWeight α₁ (1 - t₁.1.1) t₁.1.2 aR.2 hα₁ (by linarith)
              (fun h0 => hT1.2.2.2 (by linarith))
          have hp2 : 0 ≤ α₂ * (t₁.2.1.2 - aR.2) :=
            hPinWeight α₂ (1 - t₁.2.1.1) t₁.2.1.2 aR.2 hα₂ (by linarith)
              (fun h0 => hT2.2.2.2 (by linarith))
          have hp3 : 0 ≤ α₃ * (t₁.2.2.2 - aR.2) :=
            hPinWeight α₃ (1 - t₁.2.2.1) t₁.2.2.2 aR.2 hα₃ (by linarith)
              (fun h0 => hT3.2.2.2 (by linarith))
          have hexp_t : x.2 - aR.2 = α₁ * (t₁.1.2 - aR.2) + α₂ * (t₁.2.1.2 - aR.2) +
              α₃ * (t₁.2.2.2 - aR.2) := by
            linear_combination hx2_α + aR.2 * hsumα
          have hy_ge : aR.2 ≤ x.2 := by linarith
          have hsum0_b : β₁ * (1 - t₂.1.1) + β₂ * (1 - t₂.2.1.1) + β₃ * (1 - t₂.2.2.1) = 0 := by
            have h1 := hx1_β; rw [hx_p1] at h1
            calc β₁ * (1 - t₂.1.1) + β₂ * (1 - t₂.2.1.1) + β₃ * (1 - t₂.2.2.1)
                = (β₁ + β₂ + β₃) - (β₁ * t₂.1.1 + β₂ * t₂.2.1.1 + β₃ * t₂.2.2.1) := by ring
              _ = 1 - 1 := by rw [hsumβ, ← h1]
              _ = 0 := sub_self 1
          have mb1 : 0 ≤ β₁ * (1 - t₂.1.1) := mul_nonneg hβ₁ (by linarith)
          have mb2 : 0 ≤ β₂ * (1 - t₂.2.1.1) := mul_nonneg hβ₂ (by linarith)
          have mb3 : 0 ≤ β₃ * (1 - t₂.2.2.1) := mul_nonneg hβ₃ (by linarith)
          have qb1 : β₁ * (t₂.1.2 - aR.2) ≤ 0 :=
            hPinWeightHi β₁ (1 - t₂.1.1) t₂.1.2 aR.2 hβ₁ (by linarith)
              (fun h0 => hB1.2.2.2 (by linarith))
          have qb2 : β₂ * (t₂.2.1.2 - aR.2) ≤ 0 :=
            hPinWeightHi β₂ (1 - t₂.2.1.1) t₂.2.1.2 aR.2 hβ₂ (by linarith)
              (fun h0 => hB2.2.2.2 (by linarith))
          have qb3 : β₃ * (t₂.2.2.2 - aR.2) ≤ 0 :=
            hPinWeightHi β₃ (1 - t₂.2.2.1) t₂.2.2.2 aR.2 hβ₃ (by linarith)
              (fun h0 => hB3.2.2.2 (by linarith))
          have hexp_b : x.2 - aR.2 = β₁ * (t₂.1.2 - aR.2) + β₂ * (t₂.2.1.2 - aR.2) +
              β₃ * (t₂.2.2.2 - aR.2) := by
            linear_combination hx2_β + aR.2 * hsumβ
          have hy_le : x.2 ≤ aR.2 := by linarith
          have hx_eq_aR : x = aR := Prod.ext (hx_p1.trans haR.1.symm) (le_antisymm hy_le hy_ge)
          rw [hx_eq_aR]
          exact hChainVertMem aR (List.getElem_mem _)
        · have hsum0_t : α₁ * (t₁.1.1 + 1) + α₂ * (t₁.2.1.1 + 1) + α₃ * (t₁.2.2.1 + 1) = 0 := by
            have h1 := hx1_α; rw [hx_m1] at h1
            calc α₁ * (t₁.1.1 + 1) + α₂ * (t₁.2.1.1 + 1) + α₃ * (t₁.2.2.1 + 1)
                = (α₁ * t₁.1.1 + α₂ * t₁.2.1.1 + α₃ * t₁.2.2.1) + (α₁ + α₂ + α₃) := by ring
              _ = -1 + 1 := by rw [← h1, hsumα]
              _ = 0 := by ring
          have hn1 : 0 ≤ α₁ * (t₁.1.1 + 1) := mul_nonneg hα₁ (by linarith)
          have hn2 : 0 ≤ α₂ * (t₁.2.1.1 + 1) := mul_nonneg hα₂ (by linarith)
          have hn3 : 0 ≤ α₃ * (t₁.2.2.1 + 1) := mul_nonneg hα₃ (by linarith)
          have hp1 : 0 ≤ α₁ * (t₁.1.2 - aL.2) :=
            hPinWeight α₁ (t₁.1.1 + 1) t₁.1.2 aL.2 hα₁ (by linarith)
              (fun h0 => hT1.2.2.1 (by linarith))
          have hp2 : 0 ≤ α₂ * (t₁.2.1.2 - aL.2) :=
            hPinWeight α₂ (t₁.2.1.1 + 1) t₁.2.1.2 aL.2 hα₂ (by linarith)
              (fun h0 => hT2.2.2.1 (by linarith))
          have hp3 : 0 ≤ α₃ * (t₁.2.2.2 - aL.2) :=
            hPinWeight α₃ (t₁.2.2.1 + 1) t₁.2.2.2 aL.2 hα₃ (by linarith)
              (fun h0 => hT3.2.2.1 (by linarith))
          have hexp_t : x.2 - aL.2 = α₁ * (t₁.1.2 - aL.2) + α₂ * (t₁.2.1.2 - aL.2) +
              α₃ * (t₁.2.2.2 - aL.2) := by
            linear_combination hx2_α + aL.2 * hsumα
          have hy_ge : aL.2 ≤ x.2 := by linarith
          have hsum0_b : β₁ * (t₂.1.1 + 1) + β₂ * (t₂.2.1.1 + 1) + β₃ * (t₂.2.2.1 + 1) = 0 := by
            have h1 := hx1_β; rw [hx_m1] at h1
            calc β₁ * (t₂.1.1 + 1) + β₂ * (t₂.2.1.1 + 1) + β₃ * (t₂.2.2.1 + 1)
                = (β₁ * t₂.1.1 + β₂ * t₂.2.1.1 + β₃ * t₂.2.2.1) + (β₁ + β₂ + β₃) := by ring
              _ = -1 + 1 := by rw [← h1, hsumβ]
              _ = 0 := by ring
          have mb1 : 0 ≤ β₁ * (t₂.1.1 + 1) := mul_nonneg hβ₁ (by linarith)
          have mb2 : 0 ≤ β₂ * (t₂.2.1.1 + 1) := mul_nonneg hβ₂ (by linarith)
          have mb3 : 0 ≤ β₃ * (t₂.2.2.1 + 1) := mul_nonneg hβ₃ (by linarith)
          have qb1 : β₁ * (t₂.1.2 - aL.2) ≤ 0 :=
            hPinWeightHi β₁ (t₂.1.1 + 1) t₂.1.2 aL.2 hβ₁ (by linarith)
              (fun h0 => hB1.2.2.1 (by linarith))
          have qb2 : β₂ * (t₂.2.1.2 - aL.2) ≤ 0 :=
            hPinWeightHi β₂ (t₂.2.1.1 + 1) t₂.2.1.2 aL.2 hβ₂ (by linarith)
              (fun h0 => hB2.2.2.1 (by linarith))
          have qb3 : β₃ * (t₂.2.2.2 - aL.2) ≤ 0 :=
            hPinWeightHi β₃ (t₂.2.2.1 + 1) t₂.2.2.2 aL.2 hβ₃ (by linarith)
              (fun h0 => hB3.2.2.1 (by linarith))
          have hexp_b : x.2 - aL.2 = β₁ * (t₂.1.2 - aL.2) + β₂ * (t₂.2.1.2 - aL.2) +
              β₃ * (t₂.2.2.2 - aL.2) := by
            linear_combination hx2_β + aL.2 * hsumβ
          have hy_le : x.2 ≤ aL.2 := by linarith
          have hx_eq_aL : x = aL := Prod.ext (hx_m1.trans haL.1.symm) (le_antisymm hy_le hy_ge)
          rw [hx_eq_aL]
          exact hChainVertMem aL (List.getElem_mem _)
    · intro p hp
      exact ⟨hPT_t.2.2.2.1 (hChainSubTop hp), hPT_b.2.2.2.1 (hChainSubBot hp)⟩

