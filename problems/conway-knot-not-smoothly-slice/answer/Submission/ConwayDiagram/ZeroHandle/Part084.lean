import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part083

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1tp_pa_uniform_torus_ori_and_normalize : ∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁)) (L_a L_b : ℕ)
      (mTris_raw : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Ψ₀ : ℝ × ℝ → (Fin N₁ → ℝ)),
      let Q4 := fc1tpSymmSqPoly (4 * L_a) (4 * L_b)
      IsClosedOriSurf2 N₁ tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      3 ≤ L_a → 3 ≤ L_b →
      convexHull ℝ {q : ℝ × ℝ | q ∈ Q4} = closedSquare2 (1 / 2) →
      ((polyDirEdges Q4).map (fun e : (ℝ × ℝ) × (ℝ × ℝ) => ((-e.2.1, e.2.2), (-e.1.1, e.1.2)))).Perm
        (polyDirEdges Q4) →
      IsConformingPolyTri2D Q4 mTris_raw →
      (∀ T ∈ mTris_raw,
        |(T.2.1 - T.1).1| ≤ 1 / 4 ∧ |(T.2.1 - T.1).2| ≤ 1 / 4 ∧
        |(T.2.2 - T.1).1| ≤ 1 / 4 ∧ |(T.2.2 - T.1).2| ≤ 1 / 4 ∧
        |(T.2.2 - T.2.1).1| ≤ 1 / 4 ∧ |(T.2.2 - T.2.1).2| ≤ 1 / 4) →
      ContinuousOn Ψ₀ (closedSquare2 (1 / 2)) →
      Ψ₀ '' (closedSquare2 (1 / 2)) = surf2Carrier N₁ (tris_ori.map dTriFinset) →
      Set.InjOn Ψ₀ fc1tpHalfFundSq →
      (∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Ψ₀ (x, -(1 / 2 : ℝ)) = Ψ₀ (x, (1 / 2 : ℝ))) →
      (∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Ψ₀ (-(1 / 2 : ℝ), y) = Ψ₀ ((1 / 2 : ℝ), y)) →
      (∀ T ∈ mTris_raw,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ₀ A (triHull2D T)) ∧
        Set.InjOn Ψ₀ (triHull2D T) ∧
        (∃ σ ∈ tris_ori, ∀ q ∈ tri2Verts T, Ψ₀ q ∈ simplexCarrier N₁ (dTriFinset σ))) →
      ∃ (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)),
        IsFC1TPUnitSqPeriodicMesh tris_ori L_a L_b mTris Ψ :=
by
  classical
  intro N₁ tris_ori L_a L_b mTris_raw Ψ₀ Q4 hOri hNodup _hLa _hLb
    hHull4 hPermQ4 hConf hBnd hContΨ₀ hImgΨ₀ hInjFund hPerSN hPerWE hTriΨ₀
  let simpDet : (ℝ × ℝ → (Fin N₁ → ℝ)) → CombTri N₁ → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
    fun Ψ σ T =>
      let p0 := Ψ T.1
      let p1 := Ψ T.2.1
      let p2 := Ψ T.2.2
      det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
            (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2)

  
  have hPillar1 :
      (∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (σ : CombTri N₁),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ₀ A (triHull2D T)) →
        Set.InjOn Ψ₀ (triHull2D T) →
        σ ∈ tris_ori →
        (∀ q ∈ tri2Verts T, Ψ₀ q ∈ simplexCarrier N₁ (dTriFinset σ)) →
        simpDet Ψ₀ σ T ≠ 0) ∧
      (∀ (T₁ T₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (σ₁ σ₂ : CombTri N₁),
        0 < det2D (T₁.2.1 - T₁.1) (T₁.2.2 - T₁.1) →
        0 < det2D (T₂.2.1 - T₂.1) (T₂.2.2 - T₂.1) →
        (∀ q ∈ tri2Verts T₁, q ∈ closedSquare2 (1 / 2)) →
        (∀ q ∈ tri2Verts T₂, q ∈ closedSquare2 (1 / 2)) →
        tri2Verts T₁ ≠ tri2Verts T₂ →
        triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) →
        (∃ A₁ : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ₀ A₁ (triHull2D T₁)) →
        Set.InjOn Ψ₀ (triHull2D T₁) →
        σ₁ ∈ tris_ori →
        (∀ q ∈ tri2Verts T₁, Ψ₀ q ∈ simplexCarrier N₁ (dTriFinset σ₁)) →
        (∃ A₂ : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ₀ A₂ (triHull2D T₂)) →
        Set.InjOn Ψ₀ (triHull2D T₂) →
        σ₂ ∈ tris_ori →
        (∀ q ∈ tri2Verts T₂, Ψ₀ q ∈ simplexCarrier N₁ (dTriFinset σ₂)) →
        (∃ a ∈ tri2Verts T₁ ∩ tri2Verts T₂, ∃ b ∈ tri2Verts T₁ ∩ tri2Verts T₂, a ≠ b) →
        0 < simpDet Ψ₀ σ₁ T₁ * simpDet Ψ₀ σ₂ T₂) := by
    have hTriHull_iff : ∀ (q₀ q₁ q₂ p : ℝ × ℝ),
        p ∈ convexHull ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ)) ↔
          ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            p = w₀ • q₀ + w₁ • q₁ + w₂ • q₂ := by
      intro q₀ q₁ q₂ p
      constructor
      · intro hp
        let S : Set (ℝ × ℝ) := {z | ∃ w₀ w₁ w₂ : ℝ,
          0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧ z = w₀ • q₀ + w₁ • q₁ + w₂ • q₂}
        have hSub : ({q₀, q₁, q₂} : Set (ℝ × ℝ)) ⊆ S := by
          intro z hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        have hConvS : Convex ℝ S := by
          rintro x ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, rfl⟩
                 y ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, rfl⟩ a b ha hb hab
          refine ⟨a * u₀ + b * v₀, a * u₁ + b * v₁, a * u₂ + b * v₂,
            add_nonneg (mul_nonneg ha hu₀) (mul_nonneg hb hv₀),
            add_nonneg (mul_nonneg ha hu₁) (mul_nonneg hb hv₁),
            add_nonneg (mul_nonneg ha hu₂) (mul_nonneg hb hv₂),
            by nlinarith, ?_⟩
          ext <;> simp <;> ring
        exact convexHull_min hSub hConvS hp
      · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩
        have hConv := convex_convexHull ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ))
        have h0 : q₀ ∈ convexHull ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
        have h1 : q₁ ∈ convexHull ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
        have h2 : q₂ ∈ convexHull ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
        by_cases hs0 : w₁ + w₂ = 0
        · have hw1_0 : w₁ = 0 := by linarith
          have hw2_0 : w₂ = 0 := by linarith
          have hw0_1 : w₀ = 1 := by linarith
          simpa [hw0_1, hw1_0, hw2_0] using h0
        · have hs_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm hs0)
          let s := w₁ + w₂
          have hq' : (w₁ / s) • q₁ + (w₂ / s) • q₂ ∈ convexHull ℝ ({q₀, q₁, q₂} : Set (ℝ × ℝ)) :=
            hConv h1 h2 (div_nonneg hw₁ (le_of_lt hs_pos)) (div_nonneg hw₂ (le_of_lt hs_pos))
              (by rw [← add_div, div_self hs0])
          have hEq : w₀ • q₀ + w₁ • q₁ + w₂ • q₂ =
              w₀ • q₀ + s • ((w₁ / s) • q₁ + (w₂ / s) • q₂) := by
            ext <;> simp [s] <;> field_simp [hs0] <;> ring
          rw [hEq]
          exact hConv h0 hq' hw₀ (le_of_lt hs_pos) (by dsimp [s]; linarith)

    have hAff3 : ∀ (A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ)) (q₀ q₁ q₂ : ℝ × ℝ) (w₀ w₁ w₂ : ℝ),
        w₀ + w₁ + w₂ = 1 →
        A (w₀ • q₀ + w₁ • q₁ + w₂ • q₂) = w₀ • A q₀ + w₁ • A q₁ + w₂ • A q₂ := by
      intro A q₀ q₁ q₂ w₀ w₁ w₂ hw
      have hw₀ : w₀ = 1 - w₁ - w₂ := by linarith
      let v : ℝ × ℝ := w₁ • (q₁ -ᵥ q₀) + w₂ • (q₂ -ᵥ q₀)
      have hp : w₀ • q₀ + w₁ • q₁ + w₂ • q₂ = v +ᵥ q₀ := by
        ext <;> simp [v, hw₀, vsub_eq_sub, vadd_eq_add] <;> ring
      rw [hp, A.map_vadd, map_add, map_smul, map_smul,
          A.linear_apply_vsub, A.linear_apply_vsub, hw₀]
      simp only [vsub_eq_sub, vadd_eq_add, sub_smul, one_smul, smul_sub]
      abel

    have hStrictFund : ∀ (q₀ q₁ q₂ : ℝ × ℝ) (w₀ w₁ w₂ : ℝ),
        q₀ ∈ closedSquare2 (1 / 2) → q₁ ∈ closedSquare2 (1 / 2) → q₂ ∈ closedSquare2 (1 / 2) →
        det2D (q₁ - q₀) (q₂ - q₀) ≠ 0 →
        0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
        (w₀ • q₀ + w₁ • q₁ + w₂ • q₂) ∈ fc1tpHalfFundSq := by
      intro q₀ q₁ q₂ w₀ w₁ w₂ hq₀ hq₁ hq₂ hdet hw₀ hw₁ hw₂ hwsum
      rcases abs_le.mp hq₀.1 with ⟨hq01a, hq01b⟩
      rcases abs_le.mp hq₀.2 with ⟨hq02a, hq02b⟩
      rcases abs_le.mp hq₁.1 with ⟨hq11a, hq11b⟩
      rcases abs_le.mp hq₁.2 with ⟨hq12a, hq12b⟩
      rcases abs_le.mp hq₂.1 with ⟨hq21a, hq21b⟩
      rcases abs_le.mp hq₂.2 with ⟨hq22a, hq22b⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp
        by_contra hle
        have h0 : q₀.1 = -(1 / 2 : ℝ) := by nlinarith
        have h1 : q₁.1 = -(1 / 2 : ℝ) := by nlinarith
        have h2 : q₂.1 = -(1 / 2 : ℝ) := by nlinarith
        apply hdet
        simp [det2D, h0, h1, h2]
      · dsimp; nlinarith
      · dsimp
        by_contra hle
        have h0 : q₀.2 = -(1 / 2 : ℝ) := by nlinarith
        have h1 : q₁.2 = -(1 / 2 : ℝ) := by nlinarith
        have h2 : q₂.2 = -(1 / 2 : ℝ) := by nlinarith
        apply hdet
        simp [det2D, h0, h1, h2]
      · dsimp; nlinarith

    have hSimpConv : ∀ s : Finset (Fin N₁), Convex ℝ (simplexCarrier N₁ s) := by
      intro s x hx z hz a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hz.1 i)), ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2.1, hz.2.1]
        linarith
      · intro i hi
        simp [hx.2.2 i hi, hz.2.2 i hi]

    have hHullToSimp : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (s : Finset (Fin N₁))
        (A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ)),
        Set.EqOn Ψ₀ A (triHull2D T) →
        (∀ q ∈ tri2Verts T, Ψ₀ q ∈ simplexCarrier N₁ s) →
        ∀ p ∈ triHull2D T, Ψ₀ p ∈ simplexCarrier N₁ s := by
      intro T s A hEq hVerts p hp
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩ := (hTriHull_iff T.1 T.2.1 T.2.2 p).mp hp
      have h0 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have h1 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have h2 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      rw [hEq hp, hAff3 A T.1 T.2.1 T.2.2 w₀ w₁ w₂ hwsum, ← hEq h0, ← hEq h1, ← hEq h2]
      have hs0 : Ψ₀ T.1 ∈ simplexCarrier N₁ s := hVerts T.1 (by simp [tri2Verts])
      have hs1 : Ψ₀ T.2.1 ∈ simplexCarrier N₁ s := hVerts T.2.1 (by simp [tri2Verts])
      have hs2 : Ψ₀ T.2.2 ∈ simplexCarrier N₁ s := hVerts T.2.2 (by simp [tri2Verts])
      by_cases hs : w₁ + w₂ = 0
      · have hw1_0 : w₁ = 0 := by linarith
        have hw2_0 : w₂ = 0 := by linarith
        have hw0_1 : w₀ = 1 := by linarith
        simpa [hw0_1, hw1_0, hw2_0] using hs0
      · have hs_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm hs)
        let t := w₁ + w₂
        have h12 : (w₁ / t) • Ψ₀ T.2.1 + (w₂ / t) • Ψ₀ T.2.2 ∈ simplexCarrier N₁ s :=
          hSimpConv s hs1 hs2 (div_nonneg hw₁ (le_of_lt hs_pos)) (div_nonneg hw₂ (le_of_lt hs_pos))
            (by rw [← add_div, div_self hs])
        have hComb : w₀ • Ψ₀ T.1 + w₁ • Ψ₀ T.2.1 + w₂ • Ψ₀ T.2.2 =
            w₀ • Ψ₀ T.1 + t • ((w₁ / t) • Ψ₀ T.2.1 + (w₂ / t) • Ψ₀ T.2.2) := by
          ext i; simp [t]; field_simp [hs]; ring
        rw [hComb]
        exact hSimpConv s hs0 h12 hw₀ (le_of_lt hs_pos) (by dsimp [t]; linarith)

    have hSimpSum3 : ∀ (σ : CombTri N₁),
        σ.1 ≠ σ.2.1 → σ.2.1 ≠ σ.2.2 → σ.2.2 ≠ σ.1 →
        ∀ y ∈ simplexCarrier N₁ (dTriFinset σ),
          y σ.1 + y σ.2.1 + y σ.2.2 = 1 := by
      intro σ h01 h12 h20 y hy
      have hSub : ∑ i ∈ dTriFinset σ, y i = 1 := by
        rw [← hy.2.1]
        exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hy.2.2 i hi)
      have h0_not : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin N₁)) := by simp [h01, h20.symm]
      have h1_not : σ.2.1 ∉ ({σ.2.2} : Finset (Fin N₁)) := by simp [h12]
      dsimp [dTriFinset] at hSub
      rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_singleton, ← add_assoc] at hSub
      exact hSub

    have hSimpProjInj : ∀ (σ : CombTri N₁), σ ∈ tris_ori →
        ∀ y₁ ∈ simplexCarrier N₁ (dTriFinset σ),
        ∀ y₂ ∈ simplexCarrier N₁ (dTriFinset σ),
        y₁ σ.2.1 = y₂ σ.2.1 → y₁ σ.2.2 = y₂ σ.2.2 → y₁ = y₂ := by
      intro σ hσ y₁ hy₁ y₂ hy₂ heq1 heq2
      obtain ⟨h01, h12, h20⟩ := hOri.2.2.2.1 σ hσ
      have hs1 := hSimpSum3 σ h01 h12 h20 y₁ hy₁
      have hs2 := hSimpSum3 σ h01 h12 h20 y₂ hy₂
      ext i
      by_cases hi : i ∈ dTriFinset σ
      · simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · linarith
        · exact heq1
        · exact heq2
      · rw [hy₁.2.2 i hi, hy₂.2.2 i hi]

    have hSimpDetCycDom : ∀ (σ : CombTri N₁) (q₀ q₁ q₂ : ℝ × ℝ),
        simpDet Ψ₀ σ (q₁, q₂, q₀) = simpDet Ψ₀ σ (q₀, q₁, q₂) ∧
        simpDet Ψ₀ σ (q₂, q₀, q₁) = simpDet Ψ₀ σ (q₀, q₁, q₂) := by
      intro σ q₀ q₁ q₂
      dsimp [simpDet, det2D]
      constructor <;> ring

    have hSimpDetCycTgt : ∀ (s₀ s₁ s₂ : Fin N₁) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        s₀ ≠ s₁ → s₁ ≠ s₂ → s₂ ≠ s₀ →
        (∀ q ∈ tri2Verts T, Ψ₀ q ∈ simplexCarrier N₁ ({s₀, s₁, s₂} : Finset (Fin N₁))) →
        simpDet Ψ₀ (s₁, s₂, s₀) T = simpDet Ψ₀ (s₀, s₁, s₂) T ∧
        simpDet Ψ₀ (s₂, s₀, s₁) T = simpDet Ψ₀ (s₀, s₁, s₂) T := by
      intro s₀ s₁ s₂ T h01 h12 h20 hVerts
      have hp0 := hSimpSum3 (s₀, s₁, s₂) h01 h12 h20 (Ψ₀ T.1) (hVerts T.1 (by simp [tri2Verts]))
      have hp1 := hSimpSum3 (s₀, s₁, s₂) h01 h12 h20 (Ψ₀ T.2.1) (hVerts T.2.1 (by simp [tri2Verts]))
      have hp2 := hSimpSum3 (s₀, s₁, s₂) h01 h12 h20 (Ψ₀ T.2.2) (hVerts T.2.2 (by simp [tri2Verts]))
      dsimp at hp0 hp1 hp2
      have e0 : Ψ₀ T.1 s₀ = 1 - Ψ₀ T.1 s₁ - Ψ₀ T.1 s₂ := by linarith
      have e1 : Ψ₀ T.2.1 s₀ = 1 - Ψ₀ T.2.1 s₁ - Ψ₀ T.2.1 s₂ := by linarith
      have e2 : Ψ₀ T.2.2 s₀ = 1 - Ψ₀ T.2.2 s₁ - Ψ₀ T.2.2 s₂ := by linarith
      dsimp [simpDet, det2D]
      rw [e0, e1, e2]
      constructor <;> ring

    have hLocalNe : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (σ : CombTri N₁),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ₀ A (triHull2D T)) →
        Set.InjOn Ψ₀ (triHull2D T) →
        σ ∈ tris_ori →
        (∀ q ∈ tri2Verts T, Ψ₀ q ∈ simplexCarrier N₁ (dTriFinset σ)) →
        simpDet Ψ₀ σ T ≠ 0 := by
      intro T σ hdetT ⟨A, hEqA⟩ hInjT hσ hVerts hZero
      let u : ℝ × ℝ := (Ψ₀ T.2.1 σ.2.1 - Ψ₀ T.1 σ.2.1, Ψ₀ T.2.1 σ.2.2 - Ψ₀ T.1 σ.2.2)
      let v : ℝ × ℝ := (Ψ₀ T.2.2 σ.2.1 - Ψ₀ T.1 σ.2.1, Ψ₀ T.2.2 σ.2.2 - Ψ₀ T.1 σ.2.2)
      have huv_det : u.1 * v.2 - u.2 * v.1 = 0 := hZero
      have hKer : ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
          c₁ * u.1 + c₂ * v.1 = 0 ∧ c₁ * u.2 + c₂ * v.2 = 0 := by
        by_cases hu1 : u.1 = 0
        · by_cases hu2 : u.2 = 0
          · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hu1], by simp [hu2]⟩
          · refine ⟨-v.2, u.2, Or.inr hu2, ?_, by ring⟩
            rw [hu1] at huv_det ⊢
            linarith
        · exact ⟨-v.1, u.1, Or.inr hu1, by ring, by linear_combination huv_det⟩
      obtain ⟨c₁, c₂, hc_ne, hker1, hker2⟩ := hKer
      let denom : ℝ := 4 * (|c₁| + |c₂| + 1)
      have hdenom_pos : 0 < denom := by
        dsimp [denom]; linarith [abs_nonneg c₁, abs_nonneg c₂]
      let δ : ℝ := 1 / denom
      have hδ_pos : 0 < δ := div_pos one_pos hdenom_pos
      have hδ_sum : δ * (|c₁| + |c₂|) < 1 / 4 := by
        dsimp [δ, denom]
        rw [one_div_mul_eq_div, div_lt_iff₀ hdenom_pos]
        linarith [abs_nonneg c₁, abs_nonneg c₂]
      have hc1_bd : |δ * c₁| < 1 / 4 := by
        rw [abs_mul, abs_of_pos hδ_pos]
        have h0 : 0 ≤ δ * |c₂| := mul_nonneg (le_of_lt hδ_pos) (abs_nonneg c₂)
        have hs : δ * |c₁| + δ * |c₂| < 1 / 4 := by rwa [mul_add] at hδ_sum
        linarith
      have hc2_bd : |δ * c₂| < 1 / 4 := by
        rw [abs_mul, abs_of_pos hδ_pos]
        have h0 : 0 ≤ δ * |c₁| := mul_nonneg (le_of_lt hδ_pos) (abs_nonneg c₁)
        have hs : δ * |c₁| + δ * |c₂| < 1 / 4 := by rwa [mul_add] at hδ_sum
        linarith
      have hc12_bd : |δ * c₁ + δ * c₂| < 1 / 4 := by
        calc |δ * c₁ + δ * c₂| ≤ |δ * c₁| + |δ * c₂| := abs_add_le _ _
          _ = δ * (|c₁| + |c₂|) := by rw [abs_mul, abs_mul, abs_of_pos hδ_pos]; ring
          _ < 1 / 4 := hδ_sum
      let x₀ : ℝ × ℝ := (1 / 3 : ℝ) • T.1 + (1 / 3 : ℝ) • T.2.1 + (1 / 3 : ℝ) • T.2.2
      let x₁ : ℝ × ℝ := (1 / 3 - δ * c₁ - δ * c₂) • T.1 +
        (1 / 3 + δ * c₁) • T.2.1 + (1 / 3 + δ * c₂) • T.2.2
      have hx₀_mem : x₀ ∈ triHull2D T :=
        (hTriHull_iff T.1 T.2.1 T.2.2 x₀).mpr
          ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
      have hx₁_mem : x₁ ∈ triHull2D T := by
        rcases abs_lt.mp hc1_bd with ⟨h1a, _⟩
        rcases abs_lt.mp hc2_bd with ⟨h2a, _⟩
        rcases abs_lt.mp hc12_bd with ⟨_, h12b⟩
        exact (hTriHull_iff T.1 T.2.1 T.2.2 x₁).mpr
          ⟨1 / 3 - δ * c₁ - δ * c₂, 1 / 3 + δ * c₁, 1 / 3 + δ * c₂,
            by linarith, by linarith, by linarith, by ring, rfl⟩
      have hx_ne : x₁ ≠ x₀ := by
        intro hEq
        have hd1 : det2D (x₁ - x₀) (T.2.2 - T.1) = (δ * c₁) * det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
          dsimp [x₁, x₀, det2D]; ring
        have hd2 : det2D (T.2.1 - T.1) (x₁ - x₀) = (δ * c₂) * det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
          dsimp [x₁, x₀, det2D]; ring
        rw [hEq, sub_self] at hd1 hd2
        have h0a : det2D (0 : ℝ × ℝ) (T.2.2 - T.1) = 0 := by simp [det2D]
        have h0b : det2D (T.2.1 - T.1) (0 : ℝ × ℝ) = 0 := by simp [det2D]
        rw [h0a] at hd1; rw [h0b] at hd2
        have hc1_0 : c₁ = 0 :=
          ((mul_eq_zero.mp hd1.symm).resolve_right (ne_of_gt hdetT) |> mul_eq_zero.mp).resolve_left
            (ne_of_gt hδ_pos)
        have hc2_0 : c₂ = 0 :=
          ((mul_eq_zero.mp hd2.symm).resolve_right (ne_of_gt hdetT) |> mul_eq_zero.mp).resolve_left
            (ne_of_gt hδ_pos)
        rcases hc_ne with h | h <;> exact h (by assumption)
      have h0_mem : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have h1_mem : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have h2_mem : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hΨx₀ : Ψ₀ x₀ = (1 / 3 : ℝ) • Ψ₀ T.1 + (1 / 3 : ℝ) • Ψ₀ T.2.1 + (1 / 3 : ℝ) • Ψ₀ T.2.2 := by
        rw [hEqA hx₀_mem, hAff3 A T.1 T.2.1 T.2.2 _ _ _ (by norm_num),
            ← hEqA h0_mem, ← hEqA h1_mem, ← hEqA h2_mem]
      have hΨx₁ : Ψ₀ x₁ = (1 / 3 - δ * c₁ - δ * c₂) • Ψ₀ T.1 +
          (1 / 3 + δ * c₁) • Ψ₀ T.2.1 + (1 / 3 + δ * c₂) • Ψ₀ T.2.2 := by
        rw [hEqA hx₁_mem, hAff3 A T.1 T.2.1 T.2.2 _ _ _ (by ring),
            ← hEqA h0_mem, ← hEqA h1_mem, ← hEqA h2_mem]
      have hCoord1 : Ψ₀ x₁ σ.2.1 = Ψ₀ x₀ σ.2.1 := by
        rw [hΨx₁, hΨx₀]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [u, v] at hker1
        linear_combination δ * hker1
      have hCoord2 : Ψ₀ x₁ σ.2.2 = Ψ₀ x₀ σ.2.2 := by
        rw [hΨx₁, hΨx₀]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [u, v] at hker2
        linear_combination δ * hker2
      have hΨ_eq : Ψ₀ x₁ = Ψ₀ x₀ :=
        hSimpProjInj σ hσ (Ψ₀ x₁) (hHullToSimp T (dTriFinset σ) A hEqA hVerts x₁ hx₁_mem)
          (Ψ₀ x₀) (hHullToSimp T (dTriFinset σ) A hEqA hVerts x₀ hx₀_mem) hCoord1 hCoord2
      exact hx_ne (hInjT hx₁_mem hx₀_mem hΨ_eq)

    refine ⟨hLocalNe, ?_⟩
    intro T₁ T₂ σ₁ σ₂ hdet₁ hdet₂ hSq₁ hSq₂ hVertsNe hInterHull
      ⟨A₁, hEqA₁⟩ hInj₁ hσ₁ hVertsσ₁ ⟨A₂, hEqA₂⟩ hInj₂ hσ₂ hVertsσ₂ ⟨a₀, ha₀, b₀, hb₀, hab₀⟩
    have hExtract3 : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (σ : CombTri N₁) (a b : ℝ × ℝ),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        a ∈ tri2Verts T → b ∈ tri2Verts T → a ≠ b →
        ∃ c : ℝ × ℝ,
          tri2Verts T = ({a, b, c} : Set (ℝ × ℝ)) ∧
          a ≠ c ∧ b ≠ c ∧
          ((0 < det2D (b - a) (c - a) ∧ simpDet Ψ₀ σ T = simpDet Ψ₀ σ (a, b, c)) ∨
           (det2D (b - a) (c - a) < 0 ∧ simpDet Ψ₀ σ T = simpDet Ψ₀ σ (b, a, c))) := by
      intro T σ a b hdet ha hb hab
      have hv01 : T.1 ≠ T.2.1 := fun h => by rw [h] at hdet; simp [det2D] at hdet
      have hv12 : T.2.1 ≠ T.2.2 := fun h => by
        have : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by rw [h]; dsimp [det2D]; ring
        linarith
      have hv20 : T.2.2 ≠ T.1 := fun h => by rw [h] at hdet; simp [det2D] at hdet
      have hSetCyc1 : ({T.2.1, T.2.2, T.1} : Set (ℝ × ℝ)) = {T.1, T.2.1, T.2.2} := by ext z; simp; tauto
      have hSetCyc2 : ({T.2.2, T.1, T.2.1} : Set (ℝ × ℝ)) = {T.1, T.2.1, T.2.2} := by ext z; simp; tauto
      have hSetSwap0 : ({T.2.1, T.1, T.2.2} : Set (ℝ × ℝ)) = {T.1, T.2.1, T.2.2} := by ext z; simp; tauto
      have hSetSwap1 : ({T.2.2, T.2.1, T.1} : Set (ℝ × ℝ)) = {T.1, T.2.1, T.2.2} := by ext z; simp; tauto
      have hSetSwap2 : ({T.1, T.2.2, T.2.1} : Set (ℝ × ℝ)) = {T.1, T.2.1, T.2.2} := by ext z; simp; tauto
      simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · refine ⟨T.2.2, rfl, hv20.symm, hv12, Or.inl ⟨hdet, rfl⟩⟩
      · refine ⟨T.2.1, hSetSwap2.symm, hv01, hv12.symm, Or.inr ⟨?_, ?_⟩⟩
        · have : det2D (T.2.2 - T.1) (T.2.1 - T.1) = - det2D (T.2.1 - T.1) (T.2.2 - T.1) := by dsimp [det2D]; ring
          linarith
        · exact (hSimpDetCycDom σ T.1 T.2.1 T.2.2).2.symm
      · refine ⟨T.2.2, hSetSwap0.symm, hv12, hv20.symm, Or.inr ⟨?_, rfl⟩⟩
        have : det2D (T.1 - T.2.1) (T.2.2 - T.2.1) = - det2D (T.2.1 - T.1) (T.2.2 - T.1) := by dsimp [det2D]; ring
        linarith
      · exact absurd rfl hab
      · refine ⟨T.1, hSetCyc1.symm, hv01.symm, hv20, Or.inl ⟨?_, ?_⟩⟩
        · have : det2D (T.2.2 - T.2.1) (T.1 - T.2.1) = det2D (T.2.1 - T.1) (T.2.2 - T.1) := by dsimp [det2D]; ring
          linarith
        · exact (hSimpDetCycDom σ T.1 T.2.1 T.2.2).1.symm
      · refine ⟨T.2.1, hSetCyc2.symm, hv12.symm, hv01, Or.inl ⟨?_, ?_⟩⟩
        · have : det2D (T.1 - T.2.2) (T.2.1 - T.2.2) = det2D (T.2.1 - T.1) (T.2.2 - T.1) := by dsimp [det2D]; ring
          linarith
        · exact (hSimpDetCycDom σ T.1 T.2.1 T.2.2).2.symm
      · refine ⟨T.1, hSetSwap1.symm, hv20, hv01.symm, Or.inr ⟨?_, ?_⟩⟩
        · have : det2D (T.2.1 - T.2.2) (T.1 - T.2.2) = - det2D (T.2.1 - T.1) (T.2.2 - T.1) := by dsimp [det2D]; ring
          linarith
        · exact (hSimpDetCycDom σ T.1 T.2.1 T.2.2).1.symm
      · exact absurd rfl hab

    obtain ⟨c₁, hV₁_eq, ha₀c₁, hb₀c₁, hOriT₁⟩ := hExtract3 T₁ σ₁ a₀ b₀ hdet₁ ha₀.1 hb₀.1 hab₀
    obtain ⟨c₂, hV₂_eq, ha₀c₂, hb₀c₂, hOriT₂⟩ := hExtract3 T₂ σ₂ a₀ b₀ hdet₂ ha₀.2 hb₀.2 hab₀

    have hInterAB : tri2Verts T₁ ∩ tri2Verts T₂ = ({a₀, b₀} : Set (ℝ × ℝ)) := by
      rw [hV₁_eq, hV₂_eq]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, h2⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases h2 with hca | hcb | rfl
          · exact absurd hca.symm ha₀c₁
          · exact absurd hcb.symm hb₀c₁
          · exfalso; apply hVertsNe; rw [hV₁_eq, hV₂_eq]
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩

    have hOppPlanar : det2D (b₀ - a₀) (c₁ - a₀) * det2D (b₀ - a₀) (c₂ - a₀) < 0 := by
      have hΔ₁_ne : det2D (b₀ - a₀) (c₁ - a₀) ≠ 0 := by rcases hOriT₁ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have hΔ₂_ne : det2D (b₀ - a₀) (c₂ - a₀) ≠ 0 := by rcases hOriT₂ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      by_contra hnot
      have hnot' : 0 ≤ det2D (b₀ - a₀) (c₁ - a₀) * det2D (b₀ - a₀) (c₂ - a₀) := not_lt.mp hnot
      have hpos_prod : 0 < det2D (b₀ - a₀) (c₁ - a₀) * det2D (b₀ - a₀) (c₂ - a₀) :=
        lt_of_le_of_ne hnot' (mul_ne_zero hΔ₁_ne hΔ₂_ne).symm
      let Δ₁ := det2D (b₀ - a₀) (c₁ - a₀)
      let Δ₂ := det2D (b₀ - a₀) (c₂ - a₀)
      let β₀ : ℝ := Δ₂ / Δ₁
      have hβ₀_pos : 0 < β₀ := by
        dsimp [β₀]
        rcases mul_pos_iff.mp hpos_prod with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos h2 h1
        · exact div_pos_of_neg_of_neg h2 h1
      let α₀ : ℝ := det2D (c₂ - a₀) (c₁ - a₀) / Δ₁
      have hCramer : c₂ - a₀ = α₀ • (b₀ - a₀) + β₀ • (c₁ - a₀) := by
        have hΔ₁_ne' : Δ₁ ≠ 0 := hΔ₁_ne
        ext
        · dsimp [α₀, β₀]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ₁_ne']
          dsimp [Δ₁, Δ₂, det2D]; ring
        · dsimp [α₀, β₀]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ₁_ne']
          dsimp [Δ₁, Δ₂, det2D]; ring
      let denom₀ : ℝ := 4 * (1 + |α₀| + β₀)
      have hdenom₀_pos : 0 < denom₀ := by dsimp [denom₀]; linarith [abs_nonneg α₀]
      let δ₀ : ℝ := 1 / denom₀
      have hδ₀_pos : 0 < δ₀ := div_pos one_pos hdenom₀_pos
      have hδ₀_lt : δ₀ < 1 / 4 := by
        dsimp [δ₀, denom₀]; rw [div_lt_iff₀ hdenom₀_pos]; linarith [abs_nonneg α₀]
      have hδ₀_sum : δ₀ * (|α₀| + β₀) < 1 / 4 := by
        dsimp [δ₀, denom₀]; rw [one_div_mul_eq_div, div_lt_iff₀ hdenom₀_pos]; linarith [abs_nonneg α₀]
      have hδ₀_α : |δ₀ * α₀| < 1 / 4 := by
        rw [abs_mul, abs_of_pos hδ₀_pos]
        have h0 : 0 ≤ δ₀ * β₀ := mul_nonneg (le_of_lt hδ₀_pos) (le_of_lt hβ₀_pos)
        have hs : δ₀ * |α₀| + δ₀ * β₀ < 1 / 4 := by rwa [mul_add] at hδ₀_sum
        linarith
      have hδ₀_αβ : δ₀ * (α₀ + β₀) < 1 / 4 :=
        lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (add_le_add_left (le_abs_self α₀) β₀) (le_of_lt hδ₀_pos))
          hδ₀_sum
      let p_star : ℝ × ℝ := ((1 - δ₀) / 2) • a₀ + ((1 - δ₀) / 2) • b₀ + δ₀ • c₂
      have hp_T₂ : p_star ∈ triHull2D T₂ := by
        change p_star ∈ convexHull ℝ (tri2Verts T₂)
        rw [hV₂_eq]
        exact (hTriHull_iff a₀ b₀ c₂ p_star).mpr
          ⟨(1 - δ₀) / 2, (1 - δ₀) / 2, δ₀, by linarith, by linarith, le_of_lt hδ₀_pos, by ring, rfl⟩
      have hp_eq₁ : p_star = ((1 - δ₀) / 2 + δ₀ * (1 - α₀ - β₀)) • a₀ +
          ((1 - δ₀) / 2 + δ₀ * α₀) • b₀ + (δ₀ * β₀) • c₁ := by
        have hc₂ : c₂ = a₀ + α₀ • (b₀ - a₀) + β₀ • (c₁ - a₀) := by
          ext <;> [have := congrArg Prod.fst hCramer; have := congrArg Prod.snd hCramer] <;>
            dsimp at this ⊢ <;> linarith
        dsimp [p_star]
        rw [hc₂]
        ext <;> simp <;> ring
      have hp_T₁ : p_star ∈ triHull2D T₁ := by
        change p_star ∈ convexHull ℝ (tri2Verts T₁)
        rw [hV₁_eq, hp_eq₁]
        rcases abs_lt.mp hδ₀_α with ⟨hα_lo, _⟩
        exact (hTriHull_iff a₀ b₀ c₁ _).mpr
          ⟨(1 - δ₀) / 2 + δ₀ * (1 - α₀ - β₀), (1 - δ₀) / 2 + δ₀ * α₀, δ₀ * β₀,
            by linarith, by linarith, le_of_lt (mul_pos hδ₀_pos hβ₀_pos), by ring, rfl⟩
      have hp_ab : p_star ∈ convexHull ℝ ({a₀, b₀} : Set (ℝ × ℝ)) := by
        rw [← hInterAB, ← hInterHull]
        exact ⟨hp_T₁, hp_T₂⟩
      let L_zero : Set (ℝ × ℝ) := {z | det2D (b₀ - a₀) (z - a₀) = 0}
      have hSub_L : ({a₀, b₀} : Set (ℝ × ℝ)) ⊆ L_zero := by
        intro z hz; rcases hz with rfl | rfl
        · simp [L_zero, det2D]
        · dsimp [L_zero, det2D]; ring
      have hConv_L : Convex ℝ L_zero := by
        intro x hx y hy u v _ _ huv
        change det2D (b₀ - a₀) ((u • x + v • y) - a₀) = 0
        have hv_eq : v = 1 - u := by linarith
        have hx' : det2D (b₀ - a₀) (x - a₀) = 0 := hx
        have hy' : det2D (b₀ - a₀) (y - a₀) = 0 := hy
        have hId : det2D (b₀ - a₀) ((u • x + (1 - u) • y) - a₀) =
            u * det2D (b₀ - a₀) (x - a₀) + (1 - u) * det2D (b₀ - a₀) (y - a₀) := by
          dsimp [det2D]; ring
        rw [hv_eq, hId, hx', hy']
        ring
      have hp_det0 : det2D (b₀ - a₀) (p_star - a₀) = 0 := convexHull_min hSub_L hConv_L hp_ab
      have hp_det_eq : det2D (b₀ - a₀) (p_star - a₀) = δ₀ * Δ₂ := by dsimp [p_star, Δ₂, det2D]; ring
      rw [hp_det_eq] at hp_det0
      exact mul_ne_zero (ne_of_gt hδ₀_pos) hΔ₂_ne hp_det0

    have hCanon : ∃ a b : ℝ × ℝ,
        a ≠ b ∧
        tri2Verts T₁ = ({a, b, c₁} : Set (ℝ × ℝ)) ∧
        tri2Verts T₂ = ({a, b, c₂} : Set (ℝ × ℝ)) ∧
        0 < det2D (b - a) (c₁ - a) ∧
        simpDet Ψ₀ σ₁ T₁ = simpDet Ψ₀ σ₁ (a, b, c₁) ∧
        det2D (b - a) (c₂ - a) < 0 ∧
        simpDet Ψ₀ σ₂ T₂ = simpDet Ψ₀ σ₂ (b, a, c₂) := by
      rcases hOriT₁ with ⟨h1_pos, hD1⟩ | ⟨h1_neg, hD1⟩
      · rcases hOriT₂ with ⟨h2_pos, _⟩ | ⟨h2_neg, hD2⟩
        · exfalso; nlinarith
        · exact ⟨a₀, b₀, hab₀, hV₁_eq, hV₂_eq, h1_pos, hD1, h2_neg, hD2⟩
      · rcases hOriT₂ with ⟨h2_pos, hD2⟩ | ⟨h2_neg, _⟩
        · have hSwapSet₁ : ({a₀, b₀, c₁} : Set (ℝ × ℝ)) = {b₀, a₀, c₁} := by ext z; simp; tauto
          have hSwapSet₂ : ({a₀, b₀, c₂} : Set (ℝ × ℝ)) = {b₀, a₀, c₂} := by ext z; simp; tauto
          have hd1' : 0 < det2D (a₀ - b₀) (c₁ - b₀) := by
            have : det2D (a₀ - b₀) (c₁ - b₀) = - det2D (b₀ - a₀) (c₁ - a₀) := by dsimp [det2D]; ring
            linarith
          have hd2' : det2D (a₀ - b₀) (c₂ - b₀) < 0 := by
            have : det2D (a₀ - b₀) (c₂ - b₀) = - det2D (b₀ - a₀) (c₂ - a₀) := by dsimp [det2D]; ring
            linarith
          exact ⟨b₀, a₀, hab₀.symm, hV₁_eq.trans hSwapSet₁, hV₂_eq.trans hSwapSet₂,
            hd1', hD1, hd2', hD2⟩
        · exfalso; nlinarith

    obtain ⟨a, b, hab, hVT₁, hVT₂, hdet_abc₁, hEqD₁, hdet_abc₂, hEqD₂⟩ := hCanon
    have ha_T₁ : a ∈ tri2Verts T₁ := by rw [hVT₁]; simp
    have hb_T₁ : b ∈ tri2Verts T₁ := by rw [hVT₁]; simp
    have hc₁_T₁ : c₁ ∈ tri2Verts T₁ := by rw [hVT₁]; simp
    have ha_T₂ : a ∈ tri2Verts T₂ := by rw [hVT₂]; simp
    have hb_T₂ : b ∈ tri2Verts T₂ := by rw [hVT₂]; simp
    have hc₂_T₂ : c₂ ∈ tri2Verts T₂ := by rw [hVT₂]; simp

    have hD₁_ne : simpDet Ψ₀ σ₁ T₁ ≠ 0 := hLocalNe T₁ σ₁ hdet₁ ⟨A₁, hEqA₁⟩ hInj₁ hσ₁ hVertsσ₁
    have hD₂_ne : simpDet Ψ₀ σ₂ T₂ ≠ 0 := hLocalNe T₂ σ₂ hdet₂ ⟨A₂, hEqA₂⟩ hInj₂ hσ₂ hVertsσ₂

    by_cases hσ_eq : σ₁ = σ₂
    · subst hσ_eq
      by_contra hnot_pos
      have hnot_pos' : simpDet Ψ₀ σ₁ T₁ * simpDet Ψ₀ σ₁ T₂ ≤ 0 := not_lt.mp hnot_pos
      have hprod_neg : simpDet Ψ₀ σ₁ T₁ * simpDet Ψ₀ σ₁ T₂ < 0 :=
        lt_of_le_of_ne hnot_pos' (mul_ne_zero hD₁_ne hD₂_ne)
      let P : ℝ × ℝ → ℝ × ℝ := fun q => (Ψ₀ q σ₁.2.1, Ψ₀ q σ₁.2.2)
      let D₁ := simpDet Ψ₀ σ₁ (a, b, c₁)
      let D₂ := simpDet Ψ₀ σ₁ (b, a, c₂)
      have hD₁_val : simpDet Ψ₀ σ₁ T₁ = D₁ := hEqD₁
      have hD₂_val : simpDet Ψ₀ σ₁ T₂ = D₂ := hEqD₂
      rw [hD₁_val, hD₂_val] at hprod_neg
      rw [hD₁_val] at hD₁_ne
      rw [hD₂_val] at hD₂_ne
      have hD₂_P : D₂ = - det2D (P b - P a) (P c₂ - P a) := by dsimp [D₂, simpDet, P, det2D]; ring
      let β : ℝ := - D₂ / D₁
      have hβ_pos : 0 < β := by
        dsimp [β]
        have hpos : 0 < D₁ * (- D₂) := by linarith
        rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos h2 h1
        · exact div_pos_of_neg_of_neg h2 h1
      let α : ℝ := det2D (P c₂ - P a) (P c₁ - P a) / D₁
      have hCramerP : P c₂ - P a = α • (P b - P a) + β • (P c₁ - P a) := by
        have hβ_eq : β = det2D (P b - P a) (P c₂ - P a) / D₁ := by dsimp [β]; rw [hD₂_P, neg_neg]
        rw [hβ_eq]
        ext
        · dsimp [α]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD₁_ne]
          dsimp [D₁, simpDet, P, det2D]; ring
        · dsimp [α]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD₁_ne]
          dsimp [D₁, simpDet, P, det2D]; ring
      let denom : ℝ := 4 * (1 + |α| + β)
      have hdenom_pos : 0 < denom := by dsimp [denom]; linarith [abs_nonneg α]
      let δ : ℝ := 1 / denom
      have hδ_pos : 0 < δ := div_pos one_pos hdenom_pos
      have hδ_lt : δ < 1 / 4 := by dsimp [δ, denom]; rw [div_lt_iff₀ hdenom_pos]; linarith [abs_nonneg α]
      have hδ_sum : δ * (|α| + β) < 1 / 4 := by
        dsimp [δ, denom]; rw [one_div_mul_eq_div, div_lt_iff₀ hdenom_pos]; linarith [abs_nonneg α]
      have hδ_α : |δ * α| < 1 / 4 := by
        rw [abs_mul, abs_of_pos hδ_pos]
        have h0 : 0 ≤ δ * β := mul_nonneg (le_of_lt hδ_pos) (le_of_lt hβ_pos)
        have hs : δ * |α| + δ * β < 1 / 4 := by rwa [mul_add] at hδ_sum
        linarith
      have hδ_αβ : δ * (α + β) < 1 / 4 :=
        lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (add_le_add_left (le_abs_self α) β) (le_of_lt hδ_pos))
          hδ_sum
      let w₁₀ : ℝ := (1 - δ) / 2 + δ * (1 - α - β)
      let w₁₁ : ℝ := (1 - δ) / 2 + δ * α
      let w₁₂ : ℝ := δ * β
      let w₂₀ : ℝ := (1 - δ) / 2
      let w₂₁ : ℝ := (1 - δ) / 2
      let w₂₂ : ℝ := δ
      have hw₁₀_pos : 0 < w₁₀ := by dsimp [w₁₀]; linarith
      have hw₁₁_pos : 0 < w₁₁ := by rcases abs_lt.mp hδ_α with ⟨hlo, _⟩; dsimp [w₁₁]; linarith
      have hw₁₂_pos : 0 < w₁₂ := mul_pos hδ_pos hβ_pos
      have hw₁_sum : w₁₀ + w₁₁ + w₁₂ = 1 := by dsimp [w₁₀, w₁₁, w₁₂]; ring
      have hw₂₀_pos : 0 < w₂₀ := by dsimp [w₂₀]; linarith
      have hw₂₁_pos : 0 < w₂₁ := by dsimp [w₂₁]; linarith
      have hw₂_sum : w₂₀ + w₂₁ + w₂₂ = 1 := by dsimp [w₂₀, w₂₁, w₂₂]; ring
      let x₁ : ℝ × ℝ := w₁₀ • a + w₁₁ • b + w₁₂ • c₁
      let x₂ : ℝ × ℝ := w₂₀ • a + w₂₁ • b + w₂₂ • c₂
      have hx₁_T₁ : x₁ ∈ triHull2D T₁ := by
        change x₁ ∈ convexHull ℝ (tri2Verts T₁); rw [hVT₁]
        exact (hTriHull_iff a b c₁ x₁).mpr
          ⟨w₁₀, w₁₁, w₁₂, le_of_lt hw₁₀_pos, le_of_lt hw₁₁_pos, le_of_lt hw₁₂_pos, hw₁_sum, rfl⟩
      have hx₂_T₂ : x₂ ∈ triHull2D T₂ := by
        change x₂ ∈ convexHull ℝ (tri2Verts T₂); rw [hVT₂]
        exact (hTriHull_iff a b c₂ x₂).mpr
          ⟨w₂₀, w₂₁, w₂₂, le_of_lt hw₂₀_pos, le_of_lt hw₂₁_pos, le_of_lt hδ_pos, hw₂_sum, rfl⟩
      have hx₁_fund : x₁ ∈ fc1tpHalfFundSq :=
        hStrictFund a b c₁ w₁₀ w₁₁ w₁₂ (hSq₁ a ha_T₁) (hSq₁ b hb_T₁) (hSq₁ c₁ hc₁_T₁)
          (ne_of_gt hdet_abc₁) hw₁₀_pos hw₁₁_pos hw₁₂_pos hw₁_sum
      have hx₂_fund : x₂ ∈ fc1tpHalfFundSq :=
        hStrictFund a b c₂ w₂₀ w₂₁ w₂₂ (hSq₂ a ha_T₂) (hSq₂ b hb_T₂) (hSq₂ c₂ hc₂_T₂)
          (ne_of_lt hdet_abc₂) hw₂₀_pos hw₂₁_pos hδ_pos hw₂_sum
      have hx_ne : x₁ ≠ x₂ := by
        intro hEq
        have hd1 : det2D (b - a) (x₁ - a) = w₁₂ * det2D (b - a) (c₁ - a) := by
          have hw0_eq : w₁₀ = 1 - w₁₁ - w₁₂ := by linarith
          dsimp [x₁, det2D]; rw [hw0_eq]; ring
        have hd2 : det2D (b - a) (x₂ - a) = w₂₂ * det2D (b - a) (c₂ - a) := by
          have hw0_eq : w₂₀ = 1 - w₂₁ - w₂₂ := by linarith
          dsimp [x₂, det2D]; rw [hw0_eq]; ring
        have hpos1 : 0 < det2D (b - a) (x₁ - a) := by rw [hd1]; exact mul_pos hw₁₂_pos hdet_abc₁
        have hneg2 : det2D (b - a) (x₂ - a) < 0 := by rw [hd2]; exact mul_neg_of_pos_of_neg hδ_pos hdet_abc₂
        rw [hEq] at hpos1; linarith
      have ha_h₁ : a ∈ triHull2D T₁ := subset_convexHull ℝ _ ha_T₁
      have hb_h₁ : b ∈ triHull2D T₁ := subset_convexHull ℝ _ hb_T₁
      have hc₁_h₁ : c₁ ∈ triHull2D T₁ := subset_convexHull ℝ _ hc₁_T₁
      have ha_h₂ : a ∈ triHull2D T₂ := subset_convexHull ℝ _ ha_T₂
      have hb_h₂ : b ∈ triHull2D T₂ := subset_convexHull ℝ _ hb_T₂
      have hc₂_h₂ : c₂ ∈ triHull2D T₂ := subset_convexHull ℝ _ hc₂_T₂
      have hΨx₁ : Ψ₀ x₁ = w₁₀ • Ψ₀ a + w₁₁ • Ψ₀ b + w₁₂ • Ψ₀ c₁ := by
        rw [hEqA₁ hx₁_T₁, hAff3 A₁ a b c₁ w₁₀ w₁₁ w₁₂ hw₁_sum,
            ← hEqA₁ ha_h₁, ← hEqA₁ hb_h₁, ← hEqA₁ hc₁_h₁]
      have hΨx₂ : Ψ₀ x₂ = w₂₀ • Ψ₀ a + w₂₁ • Ψ₀ b + w₂₂ • Ψ₀ c₂ := by
        rw [hEqA₂ hx₂_T₂, hAff3 A₂ a b c₂ w₂₀ w₂₁ w₂₂ hw₂_sum,
            ← hEqA₂ ha_h₂, ← hEqA₂ hb_h₂, ← hEqA₂ hc₂_h₂]
      have hPx_eq : P x₁ = P x₂ := by
        have hPc₂_1 : (P c₂).1 = (P a).1 + α * ((P b).1 - (P a).1) + β * ((P c₁).1 - (P a).1) := by
          have := congrArg Prod.fst hCramerP; dsimp at this ⊢; linarith
        have hPc₂_2 : (P c₂).2 = (P a).2 + α * ((P b).2 - (P a).2) + β * ((P c₁).2 - (P a).2) := by
          have := congrArg Prod.snd hCramerP; dsimp at this ⊢; linarith
        dsimp [P] at hPc₂_1 hPc₂_2 ⊢
        rw [hΨx₁, hΨx₂]
        ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
          [rw [hPc₂_1]; rw [hPc₂_2]] <;> dsimp [w₁₀, w₁₁, w₁₂, w₂₀, w₂₁, w₂₂] <;> ring
      have hΨ_eq : Ψ₀ x₁ = Ψ₀ x₂ :=
        hSimpProjInj σ₁ hσ₁ (Ψ₀ x₁) (hHullToSimp T₁ (dTriFinset σ₁) A₁ hEqA₁ hVertsσ₁ x₁ hx₁_T₁)
          (Ψ₀ x₂) (hHullToSimp T₂ (dTriFinset σ₁) A₂ hEqA₂ hVertsσ₂ x₂ hx₂_T₂)
          (congrArg Prod.fst hPx_eq) (congrArg Prod.snd hPx_eq)
      exact hx_ne (hInjFund hx₁_fund hx₂_fund hΨ_eq)
    · let I_σ : Finset (Fin N₁) := dTriFinset σ₁ ∩ dTriFinset σ₂
      have hΨa_I : Ψ₀ a ∈ simplexCarrier N₁ I_σ := by
        have h1 := hVertsσ₁ a ha_T₁; have h2 := hVertsσ₂ a ha_T₂
        refine ⟨h1.1, h1.2.1, fun i hi => ?_⟩
        rw [Finset.mem_inter, not_and_or] at hi
        rcases hi with hni1 | hni2 <;> [exact h1.2.2 i hni1; exact h2.2.2 i hni2]
      have hΨb_I : Ψ₀ b ∈ simplexCarrier N₁ I_σ := by
        have h1 := hVertsσ₁ b hb_T₁; have h2 := hVertsσ₂ b hb_T₂
        refine ⟨h1.1, h1.2.1, fun i hi => ?_⟩
        rw [Finset.mem_inter, not_and_or] at hi
        rcases hi with hni1 | hni2 <;> [exact h1.2.2 i hni1; exact h2.2.2 i hni2]
      have hΨab_ne : Ψ₀ a ≠ Ψ₀ b := fun hEq =>
        hab (hInj₁ (subset_convexHull ℝ _ ha_T₁) (subset_convexHull ℝ _ hb_T₁) hEq)
      have hCard_σ₁ : (dTriFinset σ₁).card = 3 := by
        obtain ⟨h01, h12, h20⟩ := hOri.2.2.2.1 σ₁ hσ₁
        dsimp [dTriFinset]
        rw [Finset.card_insert_of_notMem (by simp [h01, h20.symm]),
            Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      have hCard_σ₂ : (dTriFinset σ₂).card = 3 := by
        obtain ⟨h01, h12, h20⟩ := hOri.2.2.2.1 σ₂ hσ₂
        dsimp [dTriFinset]
        rw [Finset.card_insert_of_notMem (by simp [h01, h20.symm]),
            Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      have hI_nonempty : I_σ.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hsum := hΨa_I.2.1
        have hall0 : ∀ i : Fin N₁, Ψ₀ a i = 0 := fun i =>
          hΨa_I.2.2 i (by rw [hempty]; exact Finset.notMem_empty i)
        simp [hall0] at hsum
      have hI_ne1 : I_σ.card ≠ 1 := by
        intro h1
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        apply hΨab_ne
        have hza : Ψ₀ a u = 1 := by
          rw [← hΨa_I.2.1]; symm
          exact Finset.sum_eq_single u
            (fun i _ hiu => hΨa_I.2.2 i (by rw [hu]; simp [hiu]))
            (fun hnu => absurd (Finset.mem_univ u) hnu)
        have hzb : Ψ₀ b u = 1 := by
          rw [← hΨb_I.2.1]; symm
          exact Finset.sum_eq_single u
            (fun i _ hiu => hΨb_I.2.2 i (by rw [hu]; simp [hiu]))
            (fun hnu => absurd (Finset.mem_univ u) hnu)
        ext i
        by_cases hiu : i = u
        · subst hiu; rw [hza, hzb]
        · rw [hΨa_I.2.2 i (by rw [hu]; simp [hiu]), hΨb_I.2.2 i (by rw [hu]; simp [hiu])]
      have hI_le3 : I_σ.card ≤ 3 :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hCard_σ₁)
      have hI_ne3 : I_σ.card ≠ 3 := by
        intro h3
        have hEq1 : I_σ = dTriFinset σ₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hEq2 : I_σ = dTriFinset σ₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hFinEq : dTriFinset σ₁ = dTriFinset σ₂ := hEq1.symm.trans hEq2
        obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hσ₁
        obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hσ₂
        have hi_eq : i₁ = i₂ := by
          have hmap_eq : (tris_ori.map dTriFinset)[i₁]'(by simpa using hi₁) =
              (tris_ori.map dTriFinset)[i₂]'(by simpa using hi₂) := by simpa using hFinEq
          exact (List.Nodup.getElem_inj_iff hNodup).mp hmap_eq
        exact hσ_eq (by subst hi_eq; rfl)
      have hI_ge1 : 1 ≤ I_σ.card := Finset.card_pos.mpr hI_nonempty
      have hI_card2 : I_σ.card = 2 := by omega
      obtain ⟨u, v, huv, hI_uv⟩ := Finset.card_eq_two.mp hI_card2

      have hCombCyc : ∀ (σ : CombTri N₁) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
          σ ∈ tris_ori →
          (∀ q ∈ tri2Verts T, Ψ₀ q ∈ simplexCarrier N₁ (dTriFinset σ)) →
          u ∈ dTriFinset σ → v ∈ dTriFinset σ →
          ∃ w ∈ dTriFinset σ, w ≠ u ∧ w ≠ v ∧
            ((simpDet Ψ₀ σ T = simpDet Ψ₀ (u, v, w) T ∧
              (u, v) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)]) ∨
             (simpDet Ψ₀ σ T = simpDet Ψ₀ (v, u, w) T ∧
              (v, u) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)])) := by
        intro σ T hσ hVT hu_mem hv_mem
        obtain ⟨h01, h12, h20⟩ := hOri.2.2.2.1 σ hσ
        have hSet120 : ({σ.2.1, σ.2.2, σ.1} : Finset (Fin N₁)) = dTriFinset σ := by ext x; simp [dTriFinset]; tauto
        have hSet201 : ({σ.2.2, σ.1, σ.2.1} : Finset (Fin N₁)) = dTriFinset σ := by ext x; simp [dTriFinset]; tauto
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
        rcases hu_mem with rfl | rfl | rfl <;> rcases hv_mem with rfl | rfl | rfl
        · exact absurd rfl huv
        · refine ⟨σ.2.2, by simp [dTriFinset], h20, h12.symm, Or.inl ⟨rfl, by simp⟩⟩
        · refine ⟨σ.2.1, by simp [dTriFinset], h01.symm, h12, Or.inr ⟨?_, by simp⟩⟩
          exact (hSimpDetCycTgt σ.2.2 σ.1 σ.2.1 T h20 h01 h12 (by rw [hSet201]; exact hVT)).1
        · refine ⟨σ.2.2, by simp [dTriFinset], h12.symm, h20, Or.inr ⟨rfl, by simp⟩⟩
        · exact absurd rfl huv
        · refine ⟨σ.1, by simp [dTriFinset], h01, h20.symm, Or.inl ⟨?_, by simp⟩⟩
          exact (hSimpDetCycTgt σ.2.1 σ.2.2 σ.1 T h12 h20 h01 (by rw [hSet120]; exact hVT)).2
        · refine ⟨σ.2.1, by simp [dTriFinset], h12, h01.symm, Or.inl ⟨?_, by simp⟩⟩
          exact (hSimpDetCycTgt σ.2.2 σ.1 σ.2.1 T h20 h01 h12 (by rw [hSet201]; exact hVT)).1
        · refine ⟨σ.1, by simp [dTriFinset], h20.symm, h01, Or.inr ⟨?_, by simp⟩⟩
          exact (hSimpDetCycTgt σ.2.1 σ.2.2 σ.1 T h12 h20 h01 (by rw [hSet120]; exact hVT)).2
        · exact absurd rfl huv

      have hu_I : u ∈ I_σ := by rw [hI_uv]; simp
      have hv_I : v ∈ I_σ := by rw [hI_uv]; simp
      have hVerts_abc₁ : ∀ q ∈ tri2Verts (a, b, c₁), Ψ₀ q ∈ simplexCarrier N₁ (dTriFinset σ₁) := by
        intro q hq; apply hVertsσ₁ q; rw [hVT₁]; simpa [tri2Verts] using hq
      have hVerts_bac₂ : ∀ q ∈ tri2Verts (b, a, c₂), Ψ₀ q ∈ simplexCarrier N₁ (dTriFinset σ₂) := by
        intro q hq; apply hVertsσ₂ q; rw [hVT₂]
        simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto

      obtain ⟨w₁, _, hw₁u, hw₁v, hDir₁⟩ :=
        hCombCyc σ₁ (a, b, c₁) hσ₁ hVerts_abc₁ (Finset.mem_inter.mp hu_I).1 (Finset.mem_inter.mp hv_I).1
      obtain ⟨w₂, _, hw₂u, hw₂v, hDir₂⟩ :=
        hCombCyc σ₂ (b, a, c₂) hσ₂ hVerts_bac₂ (Finset.mem_inter.mp hu_I).2 (Finset.mem_inter.mp hv_I).2

      have hNoSameDir : ∀ (L : List (CombTri N₁)) (e : Fin N₁ × Fin N₁),
          (combDirEdges L).Nodup →
          σ₁ ∈ L → σ₂ ∈ L →
          e ∈ [(σ₁.1, σ₁.2.1), (σ₁.2.1, σ₁.2.2), (σ₁.2.2, σ₁.1)] →
          e ∈ [(σ₂.1, σ₂.2.1), (σ₂.2.1, σ₂.2.2), (σ₂.2.2, σ₂.1)] → False := by
        intro L e hNd h1 h2 he1 he2
        induction L with
        | nil => cases h1
        | cons hd tl ih =>
          have hEqDir : combDirEdges (hd :: tl) =
              [(hd.1, hd.2.1), (hd.2.1, hd.2.2), (hd.2.2, hd.1)] ++ combDirEdges tl := rfl
          rw [hEqDir, List.nodup_append] at hNd
          rcases hNd with ⟨_, hNd_tl, hDisj⟩
          rcases List.mem_cons.mp h1 with rfl | h1_tl <;>
            rcases List.mem_cons.mp h2 with rfl | h2_tl
          · exact hσ_eq rfl
          · exact hDisj e he1 e (List.mem_flatMap.mpr ⟨σ₂, h2_tl, he2⟩) rfl
          · exact hDisj e he2 e (List.mem_flatMap.mpr ⟨σ₁, h1_tl, he1⟩) rfl
          · exact ih hNd_tl h1_tl h2_tl

      have hΨa_uv : Ψ₀ a u + Ψ₀ a v = 1 := by
        rw [hI_uv] at hΨa_I
        have hSub : ∑ i ∈ ({u, v} : Finset (Fin N₁)), Ψ₀ a i = 1 := by
          rw [← hΨa_I.2.1]
          exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hΨa_I.2.2 i hi)
        rwa [Finset.sum_pair huv] at hSub
      have hΨb_uv : Ψ₀ b u + Ψ₀ b v = 1 := by
        rw [hI_uv] at hΨb_I
        have hSub : ∑ i ∈ ({u, v} : Finset (Fin N₁)), Ψ₀ b i = 1 := by
          rw [← hΨb_I.2.1]
          exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hΨb_I.2.2 i hi)
        rwa [Finset.sum_pair huv] at hSub
      have hΨa_w₁ : Ψ₀ a w₁ = 0 := by rw [hI_uv] at hΨa_I; exact hΨa_I.2.2 w₁ (by simp [hw₁u, hw₁v])
      have hΨb_w₁ : Ψ₀ b w₁ = 0 := by rw [hI_uv] at hΨb_I; exact hΨb_I.2.2 w₁ (by simp [hw₁u, hw₁v])
      have hΨa_w₂ : Ψ₀ a w₂ = 0 := by rw [hI_uv] at hΨa_I; exact hΨa_I.2.2 w₂ (by simp [hw₂u, hw₂v])
      have hΨb_w₂ : Ψ₀ b w₂ = 0 := by rw [hI_uv] at hΨb_I; exact hΨb_I.2.2 w₂ (by simp [hw₂u, hw₂v])
      have hc₁_nn : 0 ≤ Ψ₀ c₁ w₁ := (hVertsσ₁ c₁ hc₁_T₁).1 w₁
      have hc₂_nn : 0 ≤ Ψ₀ c₂ w₂ := (hVertsσ₂ c₂ hc₂_T₂).1 w₂

      rcases hDir₁ with ⟨hDet₁_uv, he₁_uv⟩ | ⟨hDet₁_vu, he₁_vu⟩ <;>
        rcases hDir₂ with ⟨hDet₂_uv, he₂_uv⟩ | ⟨hDet₂_vu, he₂_vu⟩
      · exfalso; exact hNoSameDir tris_ori (u, v) hOri.2.2.2.2.1 hσ₁ hσ₂ he₁_uv he₂_uv
      · have h1_calc : simpDet Ψ₀ σ₁ T₁ = (Ψ₀ b v - Ψ₀ a v) * Ψ₀ c₁ w₁ := by
          rw [hEqD₁, hDet₁_uv]; dsimp [simpDet, det2D]; rw [hΨa_w₁, hΨb_w₁]; ring
        have h2_calc : simpDet Ψ₀ σ₂ T₂ = (Ψ₀ b v - Ψ₀ a v) * Ψ₀ c₂ w₂ := by
          rw [hEqD₂, hDet₂_vu]; dsimp [simpDet, det2D]; rw [hΨa_w₂, hΨb_w₂]
          have hu_diff : Ψ₀ a u - Ψ₀ b u = Ψ₀ b v - Ψ₀ a v := by linarith
          rw [hu_diff]; ring
        rw [h1_calc, h2_calc]; rw [h1_calc] at hD₁_ne; rw [h2_calc] at hD₂_ne
        have hdiff_ne : Ψ₀ b v - Ψ₀ a v ≠ 0 := left_ne_zero_of_mul hD₁_ne
        have hc₁_pos : 0 < Ψ₀ c₁ w₁ := lt_of_le_of_ne hc₁_nn (right_ne_zero_of_mul hD₁_ne).symm
        have hc₂_pos : 0 < Ψ₀ c₂ w₂ := lt_of_le_of_ne hc₂_nn (right_ne_zero_of_mul hD₂_ne).symm
        have hsq_pos : 0 < (Ψ₀ b v - Ψ₀ a v) ^ 2 := sq_pos_of_ne_zero hdiff_ne
        have hProdEq : ((Ψ₀ b v - Ψ₀ a v) * Ψ₀ c₁ w₁) * ((Ψ₀ b v - Ψ₀ a v) * Ψ₀ c₂ w₂) =
            (Ψ₀ b v - Ψ₀ a v) ^ 2 * Ψ₀ c₁ w₁ * Ψ₀ c₂ w₂ := by ring
        rw [hProdEq]; exact mul_pos (mul_pos hsq_pos hc₁_pos) hc₂_pos
      · have h1_calc : simpDet Ψ₀ σ₁ T₁ = (Ψ₀ b u - Ψ₀ a u) * Ψ₀ c₁ w₁ := by
          rw [hEqD₁, hDet₁_vu]; dsimp [simpDet, det2D]; rw [hΨa_w₁, hΨb_w₁]; ring
        have h2_calc : simpDet Ψ₀ σ₂ T₂ = (Ψ₀ b u - Ψ₀ a u) * Ψ₀ c₂ w₂ := by
          rw [hEqD₂, hDet₂_uv]; dsimp [simpDet, det2D]; rw [hΨa_w₂, hΨb_w₂]
          have hv_diff : Ψ₀ a v - Ψ₀ b v = Ψ₀ b u - Ψ₀ a u := by linarith
          rw [hv_diff]; ring
        rw [h1_calc, h2_calc]; rw [h1_calc] at hD₁_ne; rw [h2_calc] at hD₂_ne
        have hdiff_ne : Ψ₀ b u - Ψ₀ a u ≠ 0 := left_ne_zero_of_mul hD₁_ne
        have hc₁_pos : 0 < Ψ₀ c₁ w₁ := lt_of_le_of_ne hc₁_nn (right_ne_zero_of_mul hD₁_ne).symm
        have hc₂_pos : 0 < Ψ₀ c₂ w₂ := lt_of_le_of_ne hc₂_nn (right_ne_zero_of_mul hD₂_ne).symm
        have hsq_pos : 0 < (Ψ₀ b u - Ψ₀ a u) ^ 2 := sq_pos_of_ne_zero hdiff_ne
        have hProdEq : ((Ψ₀ b u - Ψ₀ a u) * Ψ₀ c₁ w₁) * ((Ψ₀ b u - Ψ₀ a u) * Ψ₀ c₂ w₂) =
            (Ψ₀ b u - Ψ₀ a u) ^ 2 * Ψ₀ c₁ w₁ * Ψ₀ c₂ w₂ := by ring
        rw [hProdEq]; exact mul_pos (mul_pos hsq_pos hc₁_pos) hc₂_pos
      · exfalso; exact hNoSameDir tris_ori (v, u) hOri.2.2.2.2.1 hσ₁ hσ₂ he₁_vu he₂_vu

  
  let σOf : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → CombTri N₁ :=
    fun T => if hT : T ∈ mTris_raw then Classical.choose (hTriΨ₀ T hT).2.2
             else (⟨0, hOri.1⟩, ⟨0, hOri.1⟩, ⟨0, hOri.1⟩)
  let val : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun T => simpDet Ψ₀ (σOf T) T

  have hσOf_spec : ∀ T ∈ mTris_raw,
      σOf T ∈ tris_ori ∧ ∀ q ∈ tri2Verts T, Ψ₀ q ∈ simplexCarrier N₁ (dTriFinset (σOf T)) := by
    intro T hT
    dsimp [σOf]
    rw [dif_pos hT]
    exact Classical.choose_spec (hTriΨ₀ T hT).2.2

  have hSqVerts : ∀ T ∈ mTris_raw, ∀ q ∈ tri2Verts T, q ∈ closedSquare2 (1 / 2) := by
    intro T hT q hq
    rw [← hHull4, hConf.2.2.2.2.1]
    exact ⟨T, hT, subset_convexHull ℝ _ hq⟩

  have hValNe : ∀ T ∈ mTris_raw, val T ≠ 0 := fun T hT =>
    hPillar1.1 T (σOf T) (hConf.1 T hT) (hTriΨ₀ T hT).1 (hTriΨ₀ T hT).2.1
      (hσOf_spec T hT).1 (hσOf_spec T hT).2

  have hEdge : ∀ T₁ ∈ mTris_raw, ∀ T₂ ∈ mTris_raw, T₁ ≠ T₂ →
      (∃ a ∈ tri2Verts T₁ ∩ tri2Verts T₂, ∃ b ∈ tri2Verts T₁ ∩ tri2Verts T₂, a ≠ b) →
      0 < val T₁ * val T₂ := by
    intro T₁ hT₁ T₂ hT₂ hne hShared
    obtain ⟨r, hr, hTr⟩ := List.mem_iff_getElem.mp hT₁
    obtain ⟨s, hs, hTs⟩ := List.mem_iff_getElem.mp hT₂
    have hrs : (⟨r, hr⟩ : Fin mTris_raw.length) ≠ ⟨s, hs⟩ := by
      intro hEq; apply hne
      have hv : r = s := Fin.mk.inj hEq
      subst hv; rw [← hTr, ← hTs]
    have hVNe : tri2Verts T₁ ≠ tri2Verts T₂ := by
      rw [← hTr, ← hTs]
      exact hConf.2.1 ⟨r, hr⟩ ⟨s, hs⟩ hrs
    exact hPillar1.2 T₁ T₂ (σOf T₁) (σOf T₂)
      (hConf.1 T₁ hT₁) (hConf.1 T₂ hT₂)
      (hSqVerts T₁ hT₁) (hSqVerts T₂ hT₂)
      hVNe (hConf.2.2.1 T₁ hT₁ T₂ hT₂)
      (hTriΨ₀ T₁ hT₁).1 (hTriΨ₀ T₁ hT₁).2.1 (hσOf_spec T₁ hT₁).1 (hσOf_spec T₁ hT₁).2
      (hTriΨ₀ T₂ hT₂).1 (hTriΨ₀ T₂ hT₂).2.1 (hσOf_spec T₂ hT₂).1 (hσOf_spec T₂ hT₂).2
      hShared

  
  have hPillar2 : mTris_raw ≠ [] ∧
      ((∀ T ∈ mTris_raw, 0 < val T) ∨ (∀ T ∈ mTris_raw, val T < 0)) := by
    have hCov : closedSquare2 (1 / 2) = {p : ℝ × ℝ | ∃ T ∈ mTris_raw, p ∈ triHull2D T} :=
      hHull4.symm.trans hConf.2.2.2.2.1
    have h00_sq : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 (1 / 2) := by simp [closedSquare2]
    have h00_cov : ((0 : ℝ), (0 : ℝ)) ∈ {p : ℝ × ℝ | ∃ T ∈ mTris_raw, p ∈ triHull2D T} := by rwa [← hCov]
    obtain ⟨T_init, hT_init, _⟩ := h00_cov
    have hNeNil : mTris_raw ≠ [] := List.ne_nil_of_mem hT_init
    refine ⟨hNeNil, ?_⟩

    have hInSq : ∀ T ∈ mTris_raw, ∀ p ∈ triHull2D T, p ∈ closedSquare2 (1 / 2) := by
      intro T hT p hp; rw [hCov]; exact ⟨T, hT, hp⟩

    have hAvoid : ∀ S : Finset ℝ, ∃ t ∈ Set.Ioo (0 : ℝ) (1 / 4), t ∉ S := by
      intro S
      by_contra hall
      let N := S.card
      let denom : ℝ := 4 * ((N : ℝ) + 2)
      have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
      let g : Fin (N + 1) → ℝ := fun k => ((k.val : ℝ) + 1) / denom
      have hg_Ioo : ∀ k : Fin (N + 1), g k ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
        intro k
        have hk_lt : (k.val : ℝ) < (N : ℝ) + 1 := by exact_mod_cast k.isLt
        refine ⟨div_pos (by positivity) hdenom_pos, ?_⟩
        dsimp [g, denom]; rw [div_lt_iff₀ hdenom_pos]; linarith
      have hg_inj : Function.Injective g := by
        intro k₁ k₂ hEq
        have hmul := congrArg (· * denom) hEq
        dsimp [g] at hmul
        rw [div_mul_cancel₀ _ (ne_of_gt hdenom_pos), div_mul_cancel₀ _ (ne_of_gt hdenom_pos)] at hmul
        have hcast : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
        exact Fin.ext (Nat.cast_injective hcast)
      have hSub : (Finset.univ : Finset (Fin (N + 1))).image g ⊆ S := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩
        by_contra hnotS
        exact hall ⟨g k, hg_Ioo k, hnotS⟩
      have hCardLe := Finset.card_le_card hSub
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin] at hCardLe
      dsimp [N] at hCardLe; omega

    let V_fin : Finset (ℝ × ℝ) := (mTris_raw.flatMap (fun T => [T.1, T.2.1, T.2.2])).toFinset
    have hV_mem : ∀ T ∈ mTris_raw, ∀ q ∈ tri2Verts T, q ∈ V_fin := fun T hT q hq =>
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨T, hT, by simpa [tri2Verts] using hq⟩)
    have hV_unpack : ∀ v ∈ V_fin, ∃ T ∈ mTris_raw, v ∈ tri2Verts T := by
      intro v hv
      rcases List.mem_flatMap.mp (List.mem_toFinset.mp hv) with ⟨T, hT, hvT⟩
      exact ⟨T, hT, by simpa [tri2Verts] using hvT⟩

    let Ω : Set (ℝ × ℝ) := {p | |p.1| < 1 / 2 ∧ |p.2| < 1 / 2 ∧ p ∉ (V_fin : Set (ℝ × ℝ))}

    have hPreΩ : IsPreconnected Ω := by
      refine isPreconnected_of_forall_pair fun p hp q hq => ?_
      let S_y : Finset ℝ := ({p.2, q.2} : Finset ℝ) ∪ V_fin.image Prod.snd
      obtain ⟨y₀, hy₀_Ioo, hy₀_not⟩ := hAvoid S_y
      have hy₀_ne_p : y₀ ≠ p.2 := fun h => hy₀_not (by simp [S_y, h])
      have hy₀_ne_q : y₀ ≠ q.2 := fun h => hy₀_not (by simp [S_y, h])
      let badTheta : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun base v =>
        base.1 + (v.1 - base.1) * (y₀ - base.2) / (v.2 - base.2)
      let S_θ : Finset ℝ := V_fin.image (badTheta p) ∪ V_fin.image (badTheta q)
      obtain ⟨θ, hθ_Ioo, hθ_not⟩ := hAvoid S_θ
      have hθ_p : ∀ v ∈ V_fin, θ ≠ badTheta p v := fun v hv h =>
        hθ_not (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv) |> fun hm => h ▸ hm)
      have hθ_q : ∀ v ∈ V_fin, θ ≠ badTheta q v := fun v hv h =>
        hθ_not (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv) |> fun hm => h ▸ hm)
      let r : ℝ × ℝ := (θ, y₀)
      have hSegSub : ∀ base : ℝ × ℝ, base ∈ Ω → y₀ ≠ base.2 →
          (∀ v ∈ V_fin, θ ≠ badTheta base v) → segment ℝ base r ⊆ Ω := by
        intro base hbase hy_ne hθ_ne z hz
        rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
        rcases abs_lt.mp hbase.1 with ⟨hb1a, hb1b⟩
        rcases abs_lt.mp hbase.2.1 with ⟨hb2a, hb2b⟩
        have hr1a : -(1 / 2 : ℝ) < r.1 := by dsimp [r]; linarith [hθ_Ioo.1]
        have hr1b : r.1 < 1 / 2 := by dsimp [r]; linarith [hθ_Ioo.2]
        have hr2a : -(1 / 2 : ℝ) < r.2 := by dsimp [r]; linarith [hy₀_Ioo.1]
        have hr2b : r.2 < 1 / 2 := by dsimp [r]; linarith [hy₀_Ioo.2]
        refine ⟨?_, ?_, ?_⟩
        · rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            exact abs_lt.mpr ⟨by dsimp; subst hb1; linarith, by dsimp; subst hb1; linarith⟩
          · have h1 := mul_lt_mul_of_pos_left hb1a ha_pos
            have h2 := mul_lt_mul_of_pos_left hb1b ha_pos
            have h3 := mul_le_mul_of_nonneg_left (le_of_lt hr1a) hb
            have h4 := mul_le_mul_of_nonneg_left (le_of_lt hr1b) hb
            exact abs_lt.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩
        · rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            exact abs_lt.mpr ⟨by dsimp; subst hb1; linarith, by dsimp; subst hb1; linarith⟩
          · have h1 := mul_lt_mul_of_pos_left hb2a ha_pos
            have h2 := mul_lt_mul_of_pos_left hb2b ha_pos
            have h3 := mul_le_mul_of_nonneg_left (le_of_lt hr2a) hb
            have h4 := mul_le_mul_of_nonneg_left (le_of_lt hr2b) hb
            exact abs_lt.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩
        · intro hzV
          have hv_mem : a • base + b • r ∈ V_fin := hzV
          set v := a • base + b • r
          have ha_eq : a = 1 - b := by linarith
          have hv1 : v.1 - base.1 = b * (θ - base.1) := by dsimp [v, r]; rw [ha_eq]; ring
          have hv2 : v.2 - base.2 = b * (y₀ - base.2) := by dsimp [v, r]; rw [ha_eq]; ring
          have hcol : (v.1 - base.1) * (y₀ - base.2) = (v.2 - base.2) * (θ - base.1) := by rw [hv1, hv2]; ring
          by_cases hz2 : v.2 = base.2
          · rw [hz2, sub_self, zero_mul] at hcol
            have hv1_0 : v.1 - base.1 = 0 := (mul_eq_zero.mp hcol).resolve_right (sub_ne_zero.mpr hy_ne)
            have hv_eq_base : v = base := Prod.ext (by linarith) hz2
            exact hbase.2.2 (hv_eq_base ▸ hv_mem)
          · have hne2 : v.2 - base.2 ≠ 0 := sub_ne_zero.mpr hz2
            have hθ_eq : θ = badTheta base v := by dsimp [badTheta]; field_simp [hne2]; linarith
            exact hθ_ne v hv_mem hθ_eq
      have hpr : segment ℝ p r ⊆ Ω := hSegSub p hp hy₀_ne_p hθ_p
      have hrq : segment ℝ r q ⊆ Ω := by rw [segment_symm]; exact hSegSub q hq hy₀_ne_q hθ_q
      refine ⟨segment ℝ p r ∪ segment ℝ r q, Set.union_subset hpr hrq,
        Or.inl (left_mem_segment ℝ p r), Or.inr (right_mem_segment ℝ r q), ?_⟩
      exact (convex_segment p r).isPreconnected.union r
        (right_mem_segment ℝ p r) (left_mem_segment ℝ r q) (convex_segment r q).isPreconnected

    let baryOf (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
      (1 / 3 : ℝ) • T.1 + (1 / 3 : ℝ) • T.2.1 + (1 / 3 : ℝ) • T.2.2
    have hBaryHull : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), baryOf T ∈ triHull2D T := by
      intro T
      have hConv := convex_convexHull ℝ (tri2Verts T)
      have h0 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have h1 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have h2 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have h12 : (1 / 2 : ℝ) • T.2.1 + (1 / 2 : ℝ) • T.2.2 ∈ triHull2D T :=
        hConv h1 h2 (by norm_num) (by norm_num) (by norm_num)
      have hEq : baryOf T = (1 / 3 : ℝ) • T.1 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • T.2.1 + (1 / 2 : ℝ) • T.2.2) := by
        dsimp [baryOf]; ext <;> simp <;> ring
      rw [hEq]; exact hConv h0 h12 (by norm_num) (by norm_num) (by norm_num)

    have hBaryOwner : ∀ T ∈ mTris_raw,
        (∀ T' ∈ mTris_raw, baryOf T ∈ triHull2D T' → T' = T) ∧ baryOf T ∈ Ω := by
      intro T hT
      have hD_pos : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hConf.1 T hT
      let D := det2D (T.2.1 - T.1) (T.2.2 - T.1)
      let lam1 : ℝ × ℝ → ℝ := fun z => det2D (z - T.1) (T.2.2 - T.1)
      let lam2 : ℝ × ℝ → ℝ := fun z => det2D (T.2.1 - T.1) (z - T.1)
      let lam0 : ℝ × ℝ → ℝ := fun z => D - lam1 z - lam2 z
      have hlam0_b : lam0 (baryOf T) = D / 3 := by dsimp [lam0, lam1, lam2, D, baryOf, det2D]; ring
      have hlam1_b : lam1 (baryOf T) = D / 3 := by dsimp [lam1, D, baryOf, det2D]; ring
      have hlam2_b : lam2 (baryOf T) = D / 3 := by dsimp [lam2, D, baryOf, det2D]; ring
      have hb_not_verts : baryOf T ∉ tri2Verts T := by
        simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (hEq | hEq | hEq)
        · have : lam1 (baryOf T) = 0 := by rw [hEq]; simp [lam1, det2D]
          linarith
        · have : lam2 (baryOf T) = 0 := by rw [hEq]; dsimp [lam2, det2D]; ring
          linarith
        · have : lam1 (baryOf T) = 0 := by rw [hEq]; dsimp [lam1, det2D]; ring
          linarith
      have hUnique : ∀ T' ∈ mTris_raw, baryOf T ∈ triHull2D T' → T' = T := by
        intro T' hT' hbT'
        by_contra hne
        obtain ⟨r, hr, hTr⟩ := List.mem_iff_getElem.mp hT
        obtain ⟨s, hs, hTs⟩ := List.mem_iff_getElem.mp hT'
        have hrs_ne : (⟨r, hr⟩ : Fin mTris_raw.length) ≠ ⟨s, hs⟩ := by
          intro hEq; apply hne
          have hrs_val : r = s := Fin.mk.inj hEq
          subst hrs_val; rw [← hTr, ← hTs]
        have hVertsNe : tri2Verts T ≠ tri2Verts T' := by
          rw [← hTr, ← hTs]; exact hConf.2.1 ⟨r, hr⟩ ⟨s, hs⟩ hrs_ne
        have hv01 : T.1 ≠ T.2.1 := fun h => by rw [h] at hD_pos; simp [det2D] at hD_pos
        have hv12 : T.2.1 ≠ T.2.2 := fun h => by
          have : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by rw [h]; dsimp [det2D]; ring
          linarith
        have hv20 : T.2.2 ≠ T.1 := fun h => by rw [h] at hD_pos; simp [det2D] at hD_pos
        have hNotSub : ¬ (T.1 ∈ tri2Verts T' ∧ T.2.1 ∈ tri2Verts T' ∧ T.2.2 ∈ tri2Verts T') := by
          rintro ⟨hm0, hm1, hm2⟩
          let F₁ : Finset (ℝ × ℝ) := {T.1, T.2.1, T.2.2}
          let F₂ : Finset (ℝ × ℝ) := {T'.1, T'.2.1, T'.2.2}
          have hF₁_card : F₁.card = 3 := by
            dsimp [F₁]
            rw [Finset.card_insert_of_notMem (by simp [hv01, hv20.symm]),
                Finset.card_insert_of_notMem (by simp [hv12]), Finset.card_singleton]
          have hF₂_card : F₂.card ≤ 3 := by
            dsimp [F₂]
            exact le_trans (Finset.card_insert_le _ _)
              (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
          have hSubF : F₁ ⊆ F₂ := by
            intro z hz
            have hz_set : z ∈ tri2Verts T' := by
              simp only [F₁, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            simpa [F₂, tri2Verts] using hz_set
          have hFEq : F₁ = F₂ := Finset.eq_of_subset_of_card_le hSubF (by omega)
          have hSetEq : (F₁ : Set (ℝ × ℝ)) = (F₂ : Set (ℝ × ℝ)) :=
            congrArg (fun S : Finset (ℝ × ℝ) => (S : Set (ℝ × ℝ))) hFEq
          simp only [F₁, F₂, Finset.coe_insert, Finset.coe_singleton] at hSetEq
          exact hVertsNe hSetEq
        have hb_inter : baryOf T ∈ convexHull ℝ (tri2Verts T ∩ tri2Verts T') := by
          rw [← hConf.2.2.1 T hT T' hT']; exact ⟨hBaryHull T, hbT'⟩
        have hConvZero : ∀ (f : ℝ × ℝ → ℝ),
            (∀ x y u v, u + v = 1 → f (u • x + v • y) = u * f x + v * f y) →
            Convex ℝ {z | f z = 0} := by
          intro f hf x hx y hy u v _ _ huv
          change f (u • x + v • y) = 0; rw [hf x y u v huv, hx, hy]; ring
        by_cases h0_in : T.1 ∈ tri2Verts T'
        · by_cases h1_in : T.2.1 ∈ tri2Verts T'
          · have h2_not : T.2.2 ∉ tri2Verts T' := fun h2_in => hNotSub ⟨h0_in, h1_in, h2_in⟩
            have hZeroOn : tri2Verts T ∩ tri2Verts T' ⊆ {z | lam2 z = 0} := by
              intro z ⟨hzT, hzT'⟩
              simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hzT
              rcases hzT with rfl | rfl | rfl
              · change lam2 T.1 = 0; simp [lam2, det2D]
              · change lam2 T.2.1 = 0; dsimp [lam2, det2D]; ring
              · exact absurd hzT' h2_not
            have hAff_lam2 : ∀ x y u v, u + v = 1 → lam2 (u • x + v • y) = u * lam2 x + v * lam2 y := by
              intro x y u v huv; have hv_eq : v = 1 - u := by linarith
              rw [hv_eq]; dsimp [lam2, det2D]; ring
            have hb0 : lam2 (baryOf T) = 0 := convexHull_min hZeroOn (hConvZero lam2 hAff_lam2) hb_inter
            linarith
          · have hZeroOn : tri2Verts T ∩ tri2Verts T' ⊆ {z | lam1 z = 0} := by
              intro z ⟨hzT, hzT'⟩
              simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hzT
              rcases hzT with rfl | rfl | rfl
              · change lam1 T.1 = 0; simp [lam1, det2D]
              · exact absurd hzT' h1_in
              · change lam1 T.2.2 = 0; dsimp [lam1, det2D]; ring
            have hAff_lam1 : ∀ x y u v, u + v = 1 → lam1 (u • x + v • y) = u * lam1 x + v * lam1 y := by
              intro x y u v huv; have hv_eq : v = 1 - u := by linarith
              rw [hv_eq]; dsimp [lam1, det2D]; ring
            have hb0 : lam1 (baryOf T) = 0 := convexHull_min hZeroOn (hConvZero lam1 hAff_lam1) hb_inter
            linarith
        · have hZeroOn : tri2Verts T ∩ tri2Verts T' ⊆ {z | lam0 z = 0} := by
            intro z ⟨hzT, hzT'⟩
            simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hzT
            rcases hzT with rfl | rfl | rfl
            · exact absurd hzT' h0_in
            · change lam0 T.2.1 = 0; dsimp [lam0, lam1, lam2, D, det2D]; ring
            · change lam0 T.2.2 = 0; dsimp [lam0, lam1, lam2, D, det2D]; ring
          have hAff_lam0 : ∀ x y u v, u + v = 1 → lam0 (u • x + v • y) = u * lam0 x + v * lam0 y := by
            intro x y u v huv; have hv_eq : v = 1 - u := by linarith
            rw [hv_eq]; dsimp [lam0, lam1, lam2, D, det2D]; ring
          have hb0 : lam0 (baryOf T) = 0 := convexHull_min hZeroOn (hConvZero lam0 hAff_lam0) hb_inter
          linarith
      refine ⟨hUnique, ?_, ?_, ?_⟩
      · have hq0 := hInSq T hT T.1 (subset_convexHull ℝ _ (by simp))
        have hq1 := hInSq T hT T.2.1 (subset_convexHull ℝ _ (by simp))
        have hq2 := hInSq T hT T.2.2 (subset_convexHull ℝ _ (by simp))
        rcases abs_le.mp hq0.1 with ⟨h0a, h0b⟩
        rcases abs_le.mp hq1.1 with ⟨h1a, h1b⟩
        rcases abs_le.mp hq2.1 with ⟨h2a, h2b⟩
        rw [abs_lt]
        refine ⟨?_, ?_⟩
        · by_contra hle; dsimp [baryOf] at hle
          have e0 : T.1.1 = -(1 / 2 : ℝ) := by linarith
          have e1 : T.2.1.1 = -(1 / 2 : ℝ) := by linarith
          have e2 : T.2.2.1 = -(1 / 2 : ℝ) := by linarith
          have : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by simp [det2D, e0, e1, e2]
          linarith
        · by_contra hge; dsimp [baryOf] at hge
          have e0 : T.1.1 = (1 / 2 : ℝ) := by linarith
          have e1 : T.2.1.1 = (1 / 2 : ℝ) := by linarith
          have e2 : T.2.2.1 = (1 / 2 : ℝ) := by linarith
          have : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by simp [det2D, e0, e1, e2]
          linarith
      · have hq0 := hInSq T hT T.1 (subset_convexHull ℝ _ (by simp))
        have hq1 := hInSq T hT T.2.1 (subset_convexHull ℝ _ (by simp))
        have hq2 := hInSq T hT T.2.2 (subset_convexHull ℝ _ (by simp))
        rcases abs_le.mp hq0.2 with ⟨h0a, h0b⟩
        rcases abs_le.mp hq1.2 with ⟨h1a, h1b⟩
        rcases abs_le.mp hq2.2 with ⟨h2a, h2b⟩
        rw [abs_lt]
        refine ⟨?_, ?_⟩
        · by_contra hle; dsimp [baryOf] at hle
          have e0 : T.1.2 = -(1 / 2 : ℝ) := by linarith
          have e1 : T.2.1.2 = -(1 / 2 : ℝ) := by linarith
          have e2 : T.2.2.2 = -(1 / 2 : ℝ) := by linarith
          have : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by simp [det2D, e0, e1, e2]
          linarith
        · by_contra hge; dsimp [baryOf] at hge
          have e0 : T.1.2 = (1 / 2 : ℝ) := by linarith
          have e1 : T.2.1.2 = (1 / 2 : ℝ) := by linarith
          have e2 : T.2.2.2 = (1 / 2 : ℝ) := by linarith
          have : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by simp [det2D, e0, e1, e2]
          linarith
      · intro hbV
        obtain ⟨T', hT', hb_verts'⟩ := hV_unpack (baryOf T) hbV
        have hEqT := hUnique T' hT' (subset_convexHull ℝ _ hb_verts')
        exact hb_not_verts (hEqT ▸ hb_verts')

    have hClosedTri : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D T) := by
      intro T
      let K_box : Set (ℝ × ℝ × ℝ) :=
        Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      let Δ : Set (ℝ × ℝ × ℝ) :=
        {w | 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2 ∧ w.1 + w.2.1 + w.2.2 = 1}
      have hCompBox : IsCompact K_box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have hClosedΔ : IsClosed Δ :=
        (isClosed_le continuous_const continuous_fst).inter
          ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
            ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
              (isClosed_eq
                ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
                  (continuous_snd.comp continuous_snd))
                continuous_const)))
      have hSubΔ : Δ ⊆ K_box := by
        rintro ⟨w₀, w₁, w₂⟩ ⟨h0, h1, h2, hsum⟩
        exact ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
      have hCompΔ : IsCompact Δ := IsCompact.of_isClosed_subset hCompBox hClosedΔ hSubΔ
      let f_T : ℝ × ℝ × ℝ → ℝ × ℝ := fun w => w.1 • T.1 + w.2.1 • T.2.1 + w.2.2 • T.2.2
      have hCont_fT : Continuous f_T :=
        ((continuous_fst.smul continuous_const).add
          ((continuous_fst.comp continuous_snd).smul continuous_const)).add
          ((continuous_snd.comp continuous_snd).smul continuous_const)
      have hImgEq : triHull2D T = f_T '' Δ := by
        ext p
        constructor
        · intro hp
          have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ f_T '' Δ := by
            intro z hz; rcases hz with rfl | rfl | rfl
            · exact ⟨(1, 0, 0), ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by simp [f_T]⟩
            · exact ⟨(0, 1, 0), ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by simp [f_T]⟩
            · exact ⟨(0, 0, 1), ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by simp [f_T]⟩
          have hConv : Convex ℝ (f_T '' Δ) := by
            rintro _ ⟨⟨u₀, u₁, u₂⟩, ⟨hu₀, hu₁, hu₂, husum⟩, rfl⟩
                   _ ⟨⟨v₀, v₁, v₂⟩, ⟨hv₀, hv₁, hv₂, hvsum⟩, rfl⟩ a b ha hb hab
            refine ⟨(a * u₀ + b * v₀, a * u₁ + b * v₁, a * u₂ + b * v₂),
              ⟨add_nonneg (mul_nonneg ha hu₀) (mul_nonneg hb hv₀),
               add_nonneg (mul_nonneg ha hu₁) (mul_nonneg hb hv₁),
               add_nonneg (mul_nonneg ha hu₂) (mul_nonneg hb hv₂), by nlinarith⟩, ?_⟩
            ext <;> simp [f_T] <;> ring
          exact convexHull_min hSub hConv hp
        · rintro ⟨⟨w₀, w₁, w₂⟩, ⟨hw₀, hw₁, hw₂, hwsum⟩, rfl⟩
          dsimp [f_T]
          have hConv := convex_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))
          have h0 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
          have h1 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
          have h2 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
          by_cases hs0 : w₁ + w₂ = 0
          · have hw1_0 : w₁ = 0 := by linarith
            have hw2_0 : w₂ = 0 := by linarith
            have hw0_1 : w₀ = 1 := by linarith
            simpa [hw0_1, hw1_0, hw2_0] using h0
          · have hs_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm hs0)
            let s := w₁ + w₂
            have hq' : (w₁ / s) • T.2.1 + (w₂ / s) • T.2.2 ∈ triHull2D T :=
              hConv h1 h2 (div_nonneg hw₁ (le_of_lt hs_pos)) (div_nonneg hw₂ (le_of_lt hs_pos))
                (by rw [← add_div, div_self hs0])
            have hEq : w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2 =
                w₀ • T.1 + s • ((w₁ / s) • T.2.1 + (w₂ / s) • T.2.2) := by
              ext <;> simp [s] <;> field_simp [hs0] <;> ring
            rw [hEq]
            exact hConv h0 hq' hw₀ (le_of_lt hs_pos) (by dsimp [s]; linarith)
      rw [hImgEq]; exact (hCompΔ.image hCont_fT).isClosed

    have hClosedListUnion : ∀ (P : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Prop)
        (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        IsClosed {x : ℝ × ℝ | ∃ T ∈ L, P T ∧ x ∈ triHull2D T} := by
      intro P L
      induction L with
      | nil =>
        have : {x : ℝ × ℝ | ∃ T ∈ ([] : List _), P T ∧ x ∈ triHull2D T} = ∅ := by ext x; simp
        rw [this]; exact isClosed_empty
      | cons hd tl ih =>
        by_cases hP : P hd
        · have hEq : {x : ℝ × ℝ | ∃ T ∈ hd :: tl, P T ∧ x ∈ triHull2D T} =
              triHull2D hd ∪ {x : ℝ × ℝ | ∃ T ∈ tl, P T ∧ x ∈ triHull2D T} := by
            ext x; simp [List.mem_cons, hP]
          rw [hEq]; exact (hClosedTri hd).union ih
        · have hEq : {x : ℝ × ℝ | ∃ T ∈ hd :: tl, P T ∧ x ∈ triHull2D T} =
              {x : ℝ × ℝ | ∃ T ∈ tl, P T ∧ x ∈ triHull2D T} := by
            ext x; simp [List.mem_cons, hP]
          rw [hEq]; exact ih

    let K_pos : Set (ℝ × ℝ) := {x | ∃ T ∈ mTris_raw, 0 < val T ∧ x ∈ triHull2D T}
    let K_neg : Set (ℝ × ℝ) := {x | ∃ T ∈ mTris_raw, val T < 0 ∧ x ∈ triHull2D T}
    have hCl_pos : IsClosed K_pos := hClosedListUnion (fun T => 0 < val T) mTris_raw
    have hCl_neg : IsClosed K_neg := hClosedListUnion (fun T => val T < 0) mTris_raw

    have hΩ_sub : Ω ⊆ K_pos ∪ K_neg := by
      intro x hx
      have hx_sq : x ∈ closedSquare2 (1 / 2) := ⟨le_of_lt hx.1, le_of_lt hx.2.1⟩
      rw [hCov] at hx_sq
      obtain ⟨T, hT, hxT⟩ := hx_sq
      rcases lt_or_gt_of_ne (hValNe T hT) with hneg | hpos
      · exact Or.inr ⟨T, hT, hneg, hxT⟩
      · exact Or.inl ⟨T, hT, hpos, hxT⟩

    have hΩ_disj : Ω ∩ (K_pos ∩ K_neg) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hxΩ, ⟨T₁, hT₁, hpos₁, hxT₁⟩, ⟨T₂, hT₂, hneg₂, hxT₂⟩⟩
      have hne12 : T₁ ≠ T₂ := fun hEq => by subst hEq; linarith
      let I := tri2Verts T₁ ∩ tri2Verts T₂
      have hxI : x ∈ convexHull ℝ I := by rw [← hConf.2.2.1 T₁ hT₁ T₂ hT₂]; exact ⟨hxT₁, hxT₂⟩
      have hI_ne : I.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, convexHull_empty] at hxI; exact hxI
      obtain ⟨a, ha⟩ := hI_ne
      have hxa_ne : x ≠ a := fun hEq => hxΩ.2.2 (hEq ▸ hV_mem T₁ hT₁ a ha.1)
      have hExistsB : ∃ b ∈ I, a ≠ b := by
        by_contra hAllA
        have hIEq : I = {a} := by
          ext z; constructor
          · intro hz
            by_contra hza
            exact hAllA ⟨z, hz, Ne.symm hza⟩
          · intro hz; rw [Set.mem_singleton_iff.mp hz]; exact ha
        rw [hIEq, convexHull_singleton] at hxI; exact hxa_ne hxI
      obtain ⟨b, hb, hab⟩ := hExistsB
      have hpos_prod := hEdge T₁ hT₁ T₂ hT₂ hne12 ⟨a, ha, b, hb, hab⟩
      have hneg_prod : val T₁ * val T₂ < 0 := mul_neg_of_pos_of_neg hpos₁ hneg₂
      linarith

    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPreΩ K_pos K_neg hCl_pos hCl_neg hΩ_sub hΩ_disj
      with hSubPos | hSubNeg
    · left; intro T hT
      obtain ⟨hUnique, hbΩ⟩ := hBaryOwner T hT
      obtain ⟨T', hT', hpos', hbT'⟩ := hSubPos hbΩ
      rw [← hUnique T' hT' hbT']; exact hpos'
    · right; intro T hT
      obtain ⟨hUnique, hbΩ⟩ := hBaryOwner T hT
      obtain ⟨T', hT', hneg', hbT'⟩ := hSubNeg hbΩ
      rw [← hUnique T' hT' hbT']; exact hneg'

  
  have hPillar4 : ∀ (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)),
      closedSquare2 (1 / 2) = {p : ℝ × ℝ | ∃ T ∈ mTris, p ∈ triHull2D T} →
      Ψ '' (closedSquare2 (1 / 2)) = surf2Carrier N₁ (tris_ori.map dTriFinset) →
      (∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Ψ (x, -(1 / 2 : ℝ)) = Ψ (x, (1 / 2 : ℝ))) →
      (∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Ψ (-(1 / 2 : ℝ), y) = Ψ ((1 / 2 : ℝ), y)) →
      (∀ T ∈ mTris,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ A (triHull2D T)) ∧
        (∃ σ ∈ tris_ori,
          (∀ q ∈ tri2Verts T, Ψ q ∈ simplexCarrier N₁ (dTriFinset σ)) ∧
          0 < simpDet Ψ σ T)) →
      ∀ v : Fin N₁, ∃ T ∈ mTris, ∃ q ∈ tri2Verts T, q ∈ fc1tpHalfFundSq ∧ Ψ q = Pi.single v 1 := by
    intro mTris Ψ hCovM hImgM hSNM hWEM hTriM v
    obtain ⟨us, _, _, hus_len, hPermLk⟩ := hOri.2.2.2.2.2.2.1 v
    have h0_lt : 0 < us.length := by omega
    let i₀ : Fin us.length := ⟨0, h0_lt⟩
    let arrow₀ : Fin N₁ × Fin N₁ :=
      (us[0]'h0_lt, us[(0 + 1) % us.length]'(Nat.mod_lt _ h0_lt))
    have harrow_rhs : arrow₀ ∈ (List.finRange us.length).map (fun i =>
        (us[i.val]'i.isLt, us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
      List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩
    have harrow_lk : arrow₀ ∈ combLinkArrows tris_ori v := hPermLk.mem_iff.mpr harrow_rhs
    obtain ⟨σ₀, hσ₀_mem, hσ₀_opt⟩ := List.mem_filterMap.mp harrow_lk
    have hv_in_σ₀ : v ∈ dTriFinset σ₀ := by
      by_cases h1 : v = σ₀.1
      · subst h1; simp [dTriFinset]
      · by_cases h2 : v = σ₀.2.1
        · subst h2; simp [dTriFinset]
        · by_cases h3 : v = σ₀.2.2
          · subst h3; simp [dTriFinset]
          · simp [h1, h2, h3] at hσ₀_opt
    have hSingle_carr : (Pi.single v (1 : ℝ) : Fin N₁ → ℝ) ∈
        surf2Carrier N₁ (tris_ori.map dTriFinset) := by
      refine ⟨dTriFinset σ₀, List.mem_map_of_mem hσ₀_mem, ?_, ?_, ?_⟩
      · intro i; by_cases hiv : i = v <;> simp [hiv]
      · rw [Finset.sum_eq_single v (fun i _ hiv => by simp [hiv])
          (fun hnv => absurd (Finset.mem_univ v) hnv)]
        simp
      · intro i hi
        by_cases hiv : i = v
        · subst hiv; exact absurd hv_in_σ₀ hi
        · simp [hiv]
    rw [← hImgM] at hSingle_carr
    obtain ⟨p₀, hp₀_sq, hp₀_Ψ⟩ := hSingle_carr

    rcases abs_le.mp hp₀_sq.1 with ⟨hp01a, hp01b⟩
    rcases abs_le.mp hp₀_sq.2 with ⟨hp02a, hp02b⟩
    let qx : ℝ := if p₀.1 = -(1 / 2 : ℝ) then (1 / 2 : ℝ) else p₀.1
    let qy : ℝ := if p₀.2 = -(1 / 2 : ℝ) then (1 / 2 : ℝ) else p₀.2
    let q : ℝ × ℝ := (qx, qy)
    have hqx_gt : -(1 / 2 : ℝ) < qx := by
      dsimp [qx]; split_ifs with h <;> [norm_num; exact lt_of_le_of_ne hp01a (Ne.symm h)]
    have hqx_le : qx ≤ 1 / 2 := by dsimp [qx]; split_ifs <;> [norm_num; exact hp01b]
    have hqy_gt : -(1 / 2 : ℝ) < qy := by
      dsimp [qy]; split_ifs with h <;> [norm_num; exact lt_of_le_of_ne hp02a (Ne.symm h)]
    have hqy_le : qy ≤ 1 / 2 := by dsimp [qy]; split_ifs <;> [norm_num; exact hp02b]
    have hq_fund : q ∈ fc1tpHalfFundSq := ⟨hqx_gt, hqx_le, hqy_gt, hqy_le⟩
    have hq_sq : q ∈ closedSquare2 (1 / 2) :=
      ⟨abs_le.mpr ⟨le_of_lt hqx_gt, hqx_le⟩, abs_le.mpr ⟨le_of_lt hqy_gt, hqy_le⟩⟩
    have hΨ_mid : Ψ (qx, p₀.2) = Ψ p₀ := by
      dsimp [qx]; split_ifs with hx
      · have hwe := (hWEM p₀.2 ⟨hp02a, hp02b⟩).symm
        rw [← Prod.eta p₀, hx]; exact hwe
      · rw [Prod.eta p₀]
    have hΨ_q : Ψ q = Pi.single v 1 := by
      dsimp [q, qy]; split_ifs with hy
      · rw [← hSNM qx ⟨le_of_lt hqx_gt, hqx_le⟩, ← hy, hΨ_mid, hp₀_Ψ]
      · rw [hΨ_mid, hp₀_Ψ]

    rw [hCovM] at hq_sq
    obtain ⟨T, hT, hq_hull⟩ := hq_sq
    have hq_comb : ∃ lam₀ lam₁ lam₂ : ℝ,
        0 ≤ lam₀ ∧ 0 ≤ lam₁ ∧ 0 ≤ lam₂ ∧ lam₀ + lam₁ + lam₂ = 1 ∧
        q = lam₀ • T.1 + lam₁ • T.2.1 + lam₂ • T.2.2 := by
      let S : Set (ℝ × ℝ) := {z | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧ z = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2}
      have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ S := by
        intro z hz; rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro x ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, rfl⟩
               y ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, rfl⟩ a b ha hb hab
        refine ⟨a * u₀ + b * v₀, a * u₁ + b * v₁, a * u₂ + b * v₂,
          add_nonneg (mul_nonneg ha hu₀) (mul_nonneg hb hv₀),
          add_nonneg (mul_nonneg ha hu₁) (mul_nonneg hb hv₁),
          add_nonneg (mul_nonneg ha hu₂) (mul_nonneg hb hv₂), by nlinarith, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hSub hConvS hq_hull
    obtain ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁, hlam₂, hlam_sum, hq_eq⟩ := hq_comb
    obtain ⟨⟨A, hEqA⟩, ⟨σ, _, hVertsσ, hDetPos⟩⟩ := hTriM T hT
    have h0_mem : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have h1_mem : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have h2_mem : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have hΨq_comb : Ψ q = lam₀ • Ψ T.1 + lam₁ • Ψ T.2.1 + lam₂ • Ψ T.2.2 := by
      have hlam₀_eq : lam₀ = 1 - lam₁ - lam₂ := by linarith
      let u_vec : ℝ × ℝ := lam₁ • (T.2.1 -ᵥ T.1) + lam₂ • (T.2.2 -ᵥ T.1)
      have hq_vadd : q = u_vec +ᵥ T.1 := by
        rw [hq_eq]; ext <;> simp [u_vec, hlam₀_eq, vsub_eq_sub, vadd_eq_add] <;> ring
      rw [hEqA hq_hull, hq_vadd, A.map_vadd, map_add, map_smul, map_smul,
          A.linear_apply_vsub, A.linear_apply_vsub,
          ← hEqA h0_mem, ← hEqA h1_mem, ← hEqA h2_mem, hlam₀_eq]
      simp only [vsub_eq_sub, vadd_eq_add, sub_smul, one_smul, smul_sub]; abel

    have hSimpExtreme : ∀ z ∈ simplexCarrier N₁ (dTriFinset σ),
        z v ≤ 1 ∧ (z v = 1 → z = Pi.single v 1) := by
      intro z hz
      have hle1 : z v ≤ 1 :=
        (Finset.single_le_sum (fun i _ => hz.1 i) (Finset.mem_univ v)).trans_eq hz.2.1
      refine ⟨hle1, fun hzv => ?_⟩
      ext j
      by_cases hjv : j = v
      · subst hjv; simp [hzv]
      · rw [Pi.single_eq_of_ne hjv]
        have hpair : z v + z j ≤ 1 := by
          rw [← Finset.sum_pair (Ne.symm hjv), ← hz.2.1]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hz.1 i)
        have hzj_nn : 0 ≤ z j := hz.1 j
        linarith

    obtain ⟨hz0_le, hz0_ext⟩ := hSimpExtreme (Ψ T.1) (hVertsσ T.1 (by simp [tri2Verts]))
    obtain ⟨hz1_le, hz1_ext⟩ := hSimpExtreme (Ψ T.2.1) (hVertsσ T.2.1 (by simp [tri2Verts]))
    obtain ⟨hz2_le, hz2_ext⟩ := hSimpExtreme (Ψ T.2.2) (hVertsσ T.2.2 (by simp [tri2Verts]))

    have hEval_v : lam₀ * Ψ T.1 v + lam₁ * Ψ T.2.1 v + lam₂ * Ψ T.2.2 v = 1 := by
      have hv := congrFun (hΨ_q.symm.trans hΨq_comb) v
      simpa [Pi.single_eq_same] using hv.symm

    have hSomeOne : Ψ T.1 v = 1 ∨ Ψ T.2.1 v = 1 ∨ Ψ T.2.2 v = 1 := by
      by_contra hnone
      rcases not_or.mp hnone with ⟨hne0, hnone12⟩
      rcases not_or.mp hnone12 with ⟨hne1, hne2⟩
      have hlt0 : Ψ T.1 v < 1 := lt_of_le_of_ne hz0_le hne0
      have hlt1 : Ψ T.2.1 v < 1 := lt_of_le_of_ne hz1_le hne1
      have hlt2 : Ψ T.2.2 v < 1 := lt_of_le_of_ne hz2_le hne2
      rcases eq_or_lt_of_le hlam₀ with rfl | h0p
      · rcases eq_or_lt_of_le hlam₁ with rfl | h1p
        · have h2p : lam₂ = 1 := by linarith
          subst h2p; linarith
        · have m1 := mul_lt_mul_of_pos_left hlt1 h1p
          have m2 := mul_le_mul_of_nonneg_left (le_of_lt hlt2) hlam₂
          linarith
      · have m0 := mul_lt_mul_of_pos_left hlt0 h0p
        have m1 := mul_le_mul_of_nonneg_left (le_of_lt hlt1) hlam₁
        have m2 := mul_le_mul_of_nonneg_left (le_of_lt hlt2) hlam₂
        linarith

    have hVertChoice : ∃ (q_star : ℝ × ℝ) (β₁ β₂ : ℝ),
        q_star ∈ tri2Verts T ∧
        q_star = (1 - β₁ - β₂) • T.1 + β₁ • T.2.1 + β₂ • T.2.2 ∧
        Ψ q_star = (1 - β₁ - β₂) • Ψ T.1 + β₁ • Ψ T.2.1 + β₂ • Ψ T.2.2 ∧
        Ψ q_star = Pi.single v 1 := by
      rcases hSomeOne with h0 | h1 | h2
      · exact ⟨T.1, 0, 0, by simp [tri2Verts], by simp, by simp, hz0_ext h0⟩
      · exact ⟨T.2.1, 1, 0, by simp [tri2Verts], by simp, by simp, hz1_ext h1⟩
      · exact ⟨T.2.2, 0, 1, by simp [tri2Verts], by simp, by simp, hz2_ext h2⟩

    obtain ⟨q_star, β₁, β₂, hq_star_mem, hq_star_eq, hΨ_star_comb, hΨ_star_eq⟩ := hVertChoice
    have hΨ_eq_star : Ψ q = Ψ q_star := hΨ_q.trans hΨ_star_eq.symm
    have hlam₀_eq : lam₀ = 1 - lam₁ - lam₂ := by linarith
    let u_s : ℝ × ℝ := (Ψ T.2.1 σ.2.1 - Ψ T.1 σ.2.1, Ψ T.2.1 σ.2.2 - Ψ T.1 σ.2.2)
    let w_s : ℝ × ℝ := (Ψ T.2.2 σ.2.1 - Ψ T.1 σ.2.1, Ψ T.2.2 σ.2.2 - Ψ T.1 σ.2.2)
    have hDet_uw : 0 < det2D u_s w_s := hDetPos
    have hLin1 : (lam₁ - β₁) * u_s.1 + (lam₂ - β₂) * w_s.1 = 0 := by
      have hc1 := congrFun hΨ_eq_star σ.2.1
      rw [hΨq_comb, hΨ_star_comb, hlam₀_eq] at hc1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc1
      dsimp [u_s, w_s]; linarith
    have hLin2 : (lam₁ - β₁) * u_s.2 + (lam₂ - β₂) * w_s.2 = 0 := by
      have hc2 := congrFun hΨ_eq_star σ.2.2
      rw [hΨq_comb, hΨ_star_comb, hlam₀_eq] at hc2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc2
      dsimp [u_s, w_s]; linarith
    have hCram1 : (lam₁ - β₁) * det2D u_s w_s = 0 := by
      dsimp [det2D]; linear_combination w_s.2 * hLin1 - w_s.1 * hLin2
    have hCram2 : (lam₂ - β₂) * det2D u_s w_s = 0 := by
      dsimp [det2D]; linear_combination -u_s.2 * hLin1 + u_s.1 * hLin2
    have hβ₁_eq : lam₁ = β₁ := by nlinarith
    have hβ₂_eq : lam₂ = β₂ := by nlinarith
    have hq_eq_star : q = q_star := by rw [hq_eq, hq_star_eq, hlam₀_eq, hβ₁_eq, hβ₂_eq]
    exact ⟨T, hT, q, hq_eq_star ▸ hq_star_mem, hq_fund, hΨ_q⟩

  
  obtain ⟨hNeNil, hSign⟩ := hPillar2
  rcases hSign with hAllPos | hAllNeg
  · 
    have hCovRaw : closedSquare2 (1 / 2) = {p : ℝ × ℝ | ∃ T ∈ mTris_raw, p ∈ triHull2D T} :=
      hHull4.symm.trans hConf.2.2.2.2.1
    have hTriPos : ∀ T ∈ mTris_raw,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ₀ A (triHull2D T)) ∧
        (∃ σ ∈ tris_ori,
          (∀ q ∈ tri2Verts T, Ψ₀ q ∈ simplexCarrier N₁ (dTriFinset σ)) ∧
          0 < simpDet Ψ₀ σ T) := fun T hT =>
      ⟨(hTriΨ₀ T hT).1, σOf T, (hσOf_spec T hT).1, (hσOf_spec T hT).2, hAllPos T hT⟩
    refine ⟨mTris_raw, Ψ₀, hNeNil, ?_, ?_, hConf.2.2.1, hCovRaw,
      hConf.2.2.2.2.2.1, hConf.2.2.2.2.2.2, hContΨ₀, hImgΨ₀, hInjFund, hPerSN, hPerWE,
      hPillar4 mTris_raw Ψ₀ hCovRaw hImgΨ₀ hPerSN hPerWE hTriPos, hTriPos⟩
    · intro T hT
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hBnd T hT
      exact ⟨b1, b2, b3, b4, b5, b6, hConf.1 T hT⟩
    · intro r s hrs
      exact ⟨hConf.2.1 r s hrs, hConf.2.2.2.1 r s hrs⟩
  · 
    let reflX : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, p.2)
    let reflTri : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
      fun T => (reflX T.1, reflX T.2.2, reflX T.2.1)
    let mTris := mTris_raw.map reflTri
    let Ψ : ℝ × ℝ → (Fin N₁ → ℝ) := fun p => Ψ₀ (reflX p)

    have hReflInv : Function.Involutive reflX := fun p => by ext <;> simp [reflX]
    have hReflInj : Function.Injective reflX := hReflInv.injective
    let reflXLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := reflX
        map_add' := fun p q => by
          ext
          · dsimp [reflX]; ring
          · rfl
        map_smul' := fun r p => by
          ext
          · dsimp [reflX]; ring
          · rfl }
    let reflXHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toFun := reflX
        invFun := reflX
        left_inv := hReflInv
        right_inv := hReflInv
        continuous_toFun := continuous_fst.neg.prodMk continuous_snd
        continuous_invFun := continuous_fst.neg.prodMk continuous_snd }

    have hReflVerts : ∀ T, tri2Verts (reflTri T) = reflX '' tri2Verts T := by
      intro T; ext q
      simp only [tri2Verts, reflTri, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨T.1, Or.inl rfl, rfl⟩
        · exact ⟨T.2.2, Or.inr (Or.inr rfl), rfl⟩
        · exact ⟨T.2.1, Or.inr (Or.inl rfl), rfl⟩
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)

    have hReflHull : ∀ T, triHull2D (reflTri T) = reflX '' triHull2D T := by
      intro T
      change convexHull ℝ (tri2Verts (reflTri T)) = ⇑reflXLin '' convexHull ℝ (tri2Verts T)
      rw [hReflVerts T, LinearMap.image_convexHull]; rfl

    have hReflInt : ∀ T, interior (triHull2D (reflTri T)) = reflX '' interior (triHull2D T) := by
      intro T; rw [hReflHull T]; exact (reflXHomeo.image_interior (triHull2D T)).symm

    have hReflSq : ∀ p : ℝ × ℝ, reflX p ∈ closedSquare2 (1 / 2) ↔ p ∈ closedSquare2 (1 / 2) := by
      intro p; simp [closedSquare2, reflX]

    let revRefl : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) :=
      fun e => ((-e.2.1, e.2.2), (-e.1.1, e.1.2))
    have hTriEdgesPerm : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (triDirEdges (L.map reflTri)).Perm ((triDirEdges L).map revRefl) := by
      intro L
      induction L with
      | nil => exact List.Perm.nil
      | cons T tl ih =>
        have hHead : [(reflX T.1, reflX T.2.2), (reflX T.2.2, reflX T.2.1), (reflX T.2.1, reflX T.1)].Perm
            [(reflX T.2.1, reflX T.1), (reflX T.2.2, reflX T.2.1), (reflX T.1, reflX T.2.2)] :=
          List.reverse_perm'.mpr
            (List.Perm.refl [(reflX T.2.1, reflX T.1), (reflX T.2.2, reflX T.2.1), (reflX T.1, reflX T.2.2)])
        simpa [triDirEdges, reflTri, revRefl, reflX] using hHead.append ih

    obtain ⟨intEdges, hPermRaw⟩ := hConf.2.2.2.2.2.2
    have hPerm7 : (triDirEdges mTris).Perm
        (polyDirEdges Q4 ++ intEdges.map revRefl ++ (intEdges.map revRefl).map Prod.swap) := by
      have h1 := (hTriEdgesPerm mTris_raw).trans (hPermRaw.map revRefl)
      simp only [List.map_append, List.map_map] at h1
      have hSwapComm : (revRefl ∘ Prod.swap) = (Prod.swap ∘ revRefl) := by funext e; rfl
      rw [hSwapComm, ← List.map_map] at h1
      exact h1.trans ((hPermQ4.append List.Perm.rfl).append List.Perm.rfl)

    have hCovRefl : closedSquare2 (1 / 2) = {p : ℝ × ℝ | ∃ T ∈ mTris, p ∈ triHull2D T} := by
      have hCovRaw : closedSquare2 (1 / 2) = {p : ℝ × ℝ | ∃ T ∈ mTris_raw, p ∈ triHull2D T} :=
        hHull4.symm.trans hConf.2.2.2.2.1
      ext p; constructor
      · intro hp
        have hp' : reflX p ∈ {q : ℝ × ℝ | ∃ T ∈ mTris_raw, q ∈ triHull2D T} := by
          rw [← hCovRaw, hReflSq]; exact hp
        rcases hp' with ⟨T, hT, hpT⟩
        refine ⟨reflTri T, List.mem_map_of_mem hT, ?_⟩
        rw [hReflHull T]; exact ⟨reflX p, hpT, hReflInv p⟩
      · rintro ⟨T', hT', hpT'⟩
        rcases List.mem_map.mp hT' with ⟨T, hT, rfl⟩
        rw [hReflHull T] at hpT'
        rcases hpT' with ⟨q, hq, rfl⟩
        rw [hReflSq, hCovRaw]; exact ⟨T, hT, hq⟩

    have hImgRefl : Ψ '' (closedSquare2 (1 / 2)) = surf2Carrier N₁ (tris_ori.map dTriFinset) := by
      have hSqImg : reflX '' closedSquare2 (1 / 2) = closedSquare2 (1 / 2) := by
        ext p; constructor
        · rintro ⟨q, hq, rfl⟩; exact (hReflSq q).mpr hq
        · intro hp; exact ⟨reflX p, (hReflSq p).mpr hp, hReflInv p⟩
      change (Ψ₀ ∘ reflX) '' closedSquare2 (1 / 2) = surf2Carrier N₁ (tris_ori.map dTriFinset)
      rw [Set.image_comp, hSqImg, hImgΨ₀]

    have hSNRefl : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Ψ (x, -(1 / 2 : ℝ)) = Ψ (x, (1 / 2 : ℝ)) := by
      intro x hx
      exact hPerSN (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

    have hWERefl : ∀ y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Ψ (-(1 / 2 : ℝ), y) = Ψ ((1 / 2 : ℝ), y) := by
      intro y hy; dsimp [Ψ, reflX]; simpa using (hPerWE y hy).symm

    have hTriRefl : ∀ T' ∈ mTris,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ A (triHull2D T')) ∧
        (∃ σ ∈ tris_ori,
          (∀ q ∈ tri2Verts T', Ψ q ∈ simplexCarrier N₁ (dTriFinset σ)) ∧
          0 < simpDet Ψ σ T') := by
      intro T' hT'
      rcases List.mem_map.mp hT' with ⟨T, hT, rfl⟩
      obtain ⟨A, hEqA⟩ := (hTriΨ₀ T hT).1
      have hDetNeg : simpDet Ψ₀ (σOf T) T < 0 := hAllNeg T hT
      refine ⟨⟨A.comp reflXLin.toAffineMap, ?_⟩, ⟨σOf T, (hσOf_spec T hT).1, ?_, ?_⟩⟩
      · intro p hp
        rw [hReflHull T] at hp
        rcases hp with ⟨q, hq, rfl⟩
        dsimp [Ψ]
        change Ψ₀ (reflX (reflX q)) = A (reflX (reflX q))
        rw [hReflInv q]; exact hEqA hq
      · intro q hq
        rw [hReflVerts T] at hq
        rcases hq with ⟨x, hx, rfl⟩
        dsimp [Ψ]; rw [hReflInv x]; exact (hσOf_spec T hT).2 x hx
      · dsimp [simpDet, Ψ, reflTri] at hDetNeg ⊢
        rw [hReflInv T.1, hReflInv T.2.2, hReflInv T.2.1]
        dsimp [det2D] at hDetNeg ⊢
        linarith

    refine ⟨mTris, Ψ, fun h => hNeNil (List.map_eq_nil_iff.mp h), ?_, ?_, ?_, hCovRefl, ?_,
      ⟨intEdges.map revRefl, hPerm7⟩,
      hContΨ₀.comp reflXHomeo.continuous.continuousOn (fun p hp => (hReflSq p).mpr hp),
      hImgRefl, ?_, hSNRefl, hWERefl,
      hPillar4 mTris Ψ hCovRefl hImgRefl hSNRefl hWERefl hTriRefl, hTriRefl⟩
    · intro T' hT'
      rcases List.mem_map.mp hT' with ⟨T, hT, rfl⟩
      obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hBnd T hT
      have hdet := hConf.1 T hT
      refine ⟨?_, hb4, ?_, hb2, ?_, ?_, ?_⟩
      · have : ((reflTri T).2.1 - (reflTri T).1).1 = -((T.2.2 - T.1).1) := by dsimp [reflTri, reflX]; ring
        rw [this, abs_neg]; exact hb3
      · have : ((reflTri T).2.2 - (reflTri T).1).1 = -((T.2.1 - T.1).1) := by dsimp [reflTri, reflX]; ring
        rw [this, abs_neg]; exact hb1
      · have : ((reflTri T).2.2 - (reflTri T).2.1).1 = (T.2.2 - T.2.1).1 := by dsimp [reflTri, reflX]; ring
        rw [this]; exact hb5
      · have : ((reflTri T).2.2 - (reflTri T).2.1).2 = -((T.2.2 - T.2.1).2) := by dsimp [reflTri, reflX]; ring
        rw [this, abs_neg]; exact hb6
      · have : det2D ((reflTri T).2.1 - (reflTri T).1) ((reflTri T).2.2 - (reflTri T).1) =
            det2D (T.2.1 - T.1) (T.2.2 - T.1) := by dsimp [reflTri, reflX, det2D]; ring
        linarith
    · intro r s hrs
      have hr0 : r.val < mTris_raw.length := by simpa [mTris] using r.isLt
      have hs0 : s.val < mTris_raw.length := by simpa [mTris] using s.isLt
      have hrs0 : (⟨r.val, hr0⟩ : Fin mTris_raw.length) ≠ ⟨s.val, hs0⟩ :=
        fun h => hrs (Fin.ext (Fin.mk.inj h))
      have hget_r : mTris[r.val]'r.isLt = reflTri (mTris_raw[r.val]'hr0) := List.getElem_map _
      have hget_s : mTris[s.val]'s.isLt = reflTri (mTris_raw[s.val]'hs0) := List.getElem_map _
      rw [hget_r, hget_s]
      refine ⟨?_, ?_⟩
      · rw [hReflVerts, hReflVerts]
        intro hEq
        exact hConf.2.1 ⟨r.val, hr0⟩ ⟨s.val, hs0⟩ hrs0 (Set.image_injective.mpr hReflInj hEq)
      · rw [hReflInt, hReflInt, Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
        have : x = y := hReflInj hxy.symm
        subst this
        exact Set.disjoint_left.mp (hConf.2.2.2.1 ⟨r.val, hr0⟩ ⟨s.val, hs0⟩ hrs0) hx hy
    · intro T'₁ hT'₁ T'₂ hT'₂
      rcases List.mem_map.mp hT'₁ with ⟨T₁, hT₁, rfl⟩
      rcases List.mem_map.mp hT'₂ with ⟨T₂, hT₂, rfl⟩
      rw [hReflHull T₁, hReflHull T₂, ← Set.image_inter hReflInj,
          hConf.2.2.1 T₁ hT₁ T₂ hT₂, hReflVerts T₁, hReflVerts T₂, ← Set.image_inter hReflInj]
      change ⇑reflXLin '' convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) =
        convexHull ℝ (⇑reflXLin '' (tri2Verts T₁ ∩ tri2Verts T₂))
      exact LinearMap.image_convexHull reflXLin (tri2Verts T₁ ∩ tri2Verts T₂)
    · intro i
      let e_i : (ℝ × ℝ) × (ℝ × ℝ) :=
        (Q4[i.val]'i.isLt, Q4[(i.val + 1) % Q4.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      have he_poly : e_i ∈ polyDirEdges Q4 := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      have he_rhs : e_i ∈ polyDirEdges Q4 ++ intEdges.map revRefl ++ (intEdges.map revRefl).map Prod.swap :=
        List.mem_append_left _ (List.mem_append_left _ he_poly)
      have he_tri : e_i ∈ triDirEdges mTris := hPerm7.mem_iff.mpr he_rhs
      rcases List.mem_flatMap.mp he_tri with ⟨T, hT, heT⟩
      refine ⟨T, hT, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heT
      rcases heT with hEq | hEq | hEq <;>
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩ <;>
        rw [h1, h2] <;>
        simp [tri2Verts]
    · let wrapReflX : ℝ × ℝ → ℝ × ℝ :=
        fun p => (if p.1 = (1 / 2 : ℝ) then (1 / 2 : ℝ) else -p.1, p.2)
      have hWrapMem : ∀ p ∈ fc1tpHalfFundSq, wrapReflX p ∈ fc1tpHalfFundSq := by
        intro p hp
        rcases hp with ⟨hp1a, hp1b, hp2a, hp2b⟩
        dsimp [wrapReflX, fc1tpHalfFundSq]
        split_ifs with h12
        · exact ⟨by norm_num, by norm_num, hp2a, hp2b⟩
        · have hlt : p.1 < 1 / 2 := lt_of_le_of_ne hp1b h12
          exact ⟨by linarith, by linarith, hp2a, hp2b⟩
      have hWrapInv : ∀ p ∈ fc1tpHalfFundSq, wrapReflX (wrapReflX p) = p := by
        intro p hp
        rcases hp with ⟨hp1a, hp1b, _, _⟩
        ext
        · dsimp [wrapReflX]
          split_ifs with h1 h2
          · linarith
          · exact absurd rfl h2
          · linarith
          · linarith
        · rfl
      have hWrapΨ : ∀ p ∈ fc1tpHalfFundSq, Ψ p = Ψ₀ (wrapReflX p) := by
        intro p hp
        rcases hp with ⟨_, _, hp2a, hp2b⟩
        dsimp [Ψ, reflX, wrapReflX]
        split_ifs with h12
        · rw [h12]
          have hEq := hPerWE p.2 ⟨le_of_lt hp2a, hp2b⟩
          simpa using hEq
        · rfl
      intro p₁ hp₁ p₂ hp₂ hEq
      rw [hWrapΨ p₁ hp₁, hWrapΨ p₂ hp₂] at hEq
      have hwEq : wrapReflX p₁ = wrapReflX p₂ :=
        hInjFund (hWrapMem p₁ hp₁) (hWrapMem p₂ hp₂) hEq
      calc p₁ = wrapReflX (wrapReflX p₁) := (hWrapInv p₁ hp₁).symm
        _ = wrapReflX (wrapReflX p₂) := by rw [hwEq]
        _ = p₂ := hWrapInv p₂ hp₂


theorem fc1tp_symm_square_mid2_mesh : (WindingEngineSpec →
      ∀ (L_a L_b : ℕ), 3 ≤ L_a → 3 ≤ L_b →
        IsWeakConvexCCW (fc1tpSymmSqPoly L_a L_b) ∧
        (fc1tpSymmSqPoly L_a L_b).length = 2 * L_a + 2 * L_b) ∧
    (∀ (N₁ : ℕ) (tris_ori : List (CombTri N₁))
      (L_a L_b N_D : ℕ) (tris_D : List (Finset (Fin N_D))) (cyc_D : List (Fin N_D))
      (π_gl : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (pTris₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → (Fin N_D → ℝ)),
      IsClosedOriSurf2 N₁ tris_ori →
      (tris_ori.map dTriFinset).Nodup →
      IsFC1TPPeriodicCombDisk tris_ori L_a L_b N_D tris_D cyc_D π_gl →
      ConvexDiskParamData N_D tris_D cyc_D (fc1tpSymmSqPoly L_a L_b) pTris₀ Φ →
      ∃ (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)),
        IsFC1TPUnitSqPeriodicMesh tris_ori L_a L_b mTris Ψ) :=
by
  constructor
  · intro _hWind L_a L_b hLa hLb
    obtain ⟨hLen, hWeak, _, _, _⟩ := fc1tp_symm_sq_poly_geom_and_weak_convex L_a L_b hLa hLb
    exact ⟨hWeak, hLen⟩
  · intro N₁ tris_ori L_a L_b N_D tris_D cyc_D π_gl pTris₀ Φ hOri hNodup hDiskPer hConvData
    have ⟨hLa, hLb, _, _, _, _, _, hDiskTri, _, _, _⟩ := hDiskPer
    have ⟨hQLen, hDet0, hVertsNe0, hInter0, hDisj0, hCov0, hBdrySeg0, hPerm0,
      _, hInjΦ, _, hTriΦ, _, _⟩ := hConvData
    have h2La : 3 ≤ 2 * L_a := by omega
    have h2Lb : 3 ≤ 2 * L_b := by omega
    have h4La : 3 ≤ 4 * L_a := by omega
    have h4Lb : 3 ≤ 4 * L_b := by omega
    obtain ⟨_, _, hHull1, hEdge1, _⟩ :=
      fc1tp_symm_sq_poly_geom_and_weak_convex L_a L_b hLa hLb
    obtain ⟨_, _, hHull2, _, _⟩ :=
      fc1tp_symm_sq_poly_geom_and_weak_convex (2 * L_a) (2 * L_b) h2La h2Lb
    obtain ⟨_, _, hHull4, _, hPermQ4⟩ :=
      fc1tp_symm_sq_poly_geom_and_weak_convex (4 * L_a) (4 * L_b) h4La h4Lb
    have hConf0 : IsConformingPolyTri2D (fc1tpSymmSqPoly L_a L_b) pTris₀ := by
      refine ⟨hDet0, hVertsNe0, hInter0, hDisj0, hCov0, ?_, hPerm0⟩
      have hget : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < (fc1tpSymmSqPoly L_a L_b).length)
          (h₂ : k₂ < (fc1tpSymmSqPoly L_a L_b).length),
          k₁ = k₂ → (fc1tpSymmSqPoly L_a L_b)[k₁]'h₁ = (fc1tpSymmSqPoly L_a L_b)[k₂]'h₂ := by
        rintro k₁ _ h₁ h₂ rfl
        rfl
      intro r
      let rv : ℕ := r.val
      let i : Fin cyc_D.length := ⟨rv, hQLen ▸ r.isLt⟩
      have hjQ : (i.val + 1) % cyc_D.length < (fc1tpSymmSqPoly L_a L_b).length :=
        lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQLen.symm
      obtain ⟨T, hT, hq0, hq1⟩ := hBdrySeg0 i r.isLt hjQ
      refine ⟨T, hT, hq0, ?_⟩
      have hidx : (r.val + 1) % (fc1tpSymmSqPoly L_a L_b).length = (i.val + 1) % cyc_D.length :=
        congrArg ((rv + 1) % ·) hQLen
      rw [hget _ _ _ hjQ hidx]
      exact hq1
    have hVertInSq : ∀ T ∈ pTris₀, ∀ q ∈ tri2Verts T, q ∈ closedSquare2 (1 / 2) := by
      intro T hT q hq
      have hq_hull : q ∈ triHull2D T := subset_convexHull ℝ (tri2Verts T) hq
      have hq_cov : q ∈ {p : ℝ × ℝ | ∃ T ∈ pTris₀, p ∈ triHull2D T} := ⟨T, hT, hq_hull⟩
      rw [← hCov0, hHull1] at hq_cov
      exact hq_cov
    have hDiffLe1 : ∀ u v : ℝ × ℝ,
        u ∈ closedSquare2 (1 / 2) → v ∈ closedSquare2 (1 / 2) →
        |(u - v).1| ≤ 1 ∧ |(u - v).2| ≤ 1 := by
      intro u v hu hv
      rcases abs_le.mp hu.1 with ⟨hu1a, hu1b⟩
      rcases abs_le.mp hu.2 with ⟨hu2a, hu2b⟩
      rcases abs_le.mp hv.1 with ⟨hv1a, hv1b⟩
      rcases abs_le.mp hv.2 with ⟨hv2a, hv2b⟩
      exact ⟨abs_le.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩,
             abs_le.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩⟩
    have hBnd0 : ∀ T ∈ pTris₀,
        |(T.2.1 - T.1).1| ≤ 1 ∧ |(T.2.1 - T.1).2| ≤ 1 ∧
        |(T.2.2 - T.1).1| ≤ 1 ∧ |(T.2.2 - T.1).2| ≤ 1 ∧
        |(T.2.2 - T.2.1).1| ≤ 1 ∧ |(T.2.2 - T.2.1).2| ≤ 1 := by
      intro T hT
      have hv0 : T.1 ∈ closedSquare2 (1 / 2) :=
        hVertInSq T hT T.1 (by simp [tri2Verts])
      have hv1 : T.2.1 ∈ closedSquare2 (1 / 2) :=
        hVertInSq T hT T.2.1 (by simp [tri2Verts])
      have hv2 : T.2.2 ∈ closedSquare2 (1 / 2) :=
        hVertInSq T hT T.2.2 (by simp [tri2Verts])
      obtain ⟨h10x, h10y⟩ := hDiffLe1 T.2.1 T.1 hv1 hv0
      obtain ⟨h20x, h20y⟩ := hDiffLe1 T.2.2 T.1 hv2 hv0
      obtain ⟨h21x, h21y⟩ := hDiffLe1 T.2.2 T.2.1 hv2 hv1
      exact ⟨h10x, h10y, h20x, h20y, h21x, h21y⟩
    obtain ⟨hConf1, hBnd1, hSub1⟩ :=
      fc1tp_mid_subdiv_once_conforming_step L_a L_b 1 pTris₀ hLa hLb hHull1 hHull2 hConf0 hBnd0
    let mTris₁ := fc1tpMidSubdivOnce pTris₀
    have h4a_eq : 2 * (2 * L_a) = 4 * L_a := by omega
    have h4b_eq : 2 * (2 * L_b) = 4 * L_b := by omega
    have hHull4' :
        convexHull ℝ {q : ℝ × ℝ | q ∈ fc1tpSymmSqPoly (2 * (2 * L_a)) (2 * (2 * L_b))} =
          closedSquare2 (1 / 2) := by
      rw [h4a_eq, h4b_eq]
      exact hHull4
    obtain ⟨hConf2_raw, hBnd2_raw, hSub2⟩ :=
      fc1tp_mid_subdiv_once_conforming_step (2 * L_a) (2 * L_b) ((1 : ℝ) / 2) mTris₁
        h2La h2Lb hHull2 hHull4' hConf1 hBnd1
    let mTris_raw := fc1tpMidSubdivOnce mTris₁
    have hConf2 : IsConformingPolyTri2D (fc1tpSymmSqPoly (4 * L_a) (4 * L_b)) mTris_raw := by
      rwa [h4a_eq, h4b_eq] at hConf2_raw
    have hBnd2 : ∀ T ∈ mTris_raw,
        |(T.2.1 - T.1).1| ≤ 1 / 4 ∧ |(T.2.1 - T.1).2| ≤ 1 / 4 ∧
        |(T.2.2 - T.1).1| ≤ 1 / 4 ∧ |(T.2.2 - T.1).2| ≤ 1 / 4 ∧
        |(T.2.2 - T.2.1).1| ≤ 1 / 4 ∧ |(T.2.2 - T.2.1).2| ≤ 1 / 4 := by
      intro T hT
      have h := hBnd2_raw T hT
      norm_num at h
      exact h
    let Ψ₀ : ℝ × ℝ → (Fin N₁ → ℝ) := fun p => π_gl (Φ p)
    obtain ⟨hContΨ₀, hImgΨ₀, hInjFundΨ₀, hPerSN, hPerWE⟩ :=
      fc1tp_disk_pushforward_periodicity_and_fund_inj
        N₁ tris_ori L_a L_b N_D tris_D cyc_D π_gl pTris₀ Φ
        hHull1 hEdge1 hDiskPer hConvData
    have hTriΨ₀ : ∀ T ∈ mTris_raw,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ₀ A (triHull2D T)) ∧
        Set.InjOn Ψ₀ (triHull2D T) ∧
        (∃ σ ∈ tris_ori, ∀ q ∈ tri2Verts T, Ψ₀ q ∈ simplexCarrier N₁ (dTriFinset σ)) := by
      intro T hT
      obtain ⟨T₁, hT₁, hSubT₁⟩ := hSub2 T hT
      obtain ⟨T₀, hT₀, hSubT₀⟩ := hSub1 T₁ hT₁
      have hSub : triHull2D T ⊆ triHull2D T₀ := hSubT₁.trans hSubT₀
      obtain ⟨⟨A₀, hEqA₀⟩, ⟨f, hf_mem, hf_sub⟩⟩ := hTriΦ T₀ hT₀
      obtain ⟨hInjπ_f, σ, hσ_mem, hσ_verts⟩ := hDiskTri f hf_mem
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨π_gl.toAffineMap.comp A₀, ?_⟩
        intro p hp
        dsimp only [Ψ₀, AffineMap.comp_apply, LinearMap.coe_toAffineMap]
        rw [hEqA₀ (hSub hp)]
      · have hSubHull : triHull2D T ⊆ convexHull ℝ {q : ℝ × ℝ | q ∈ fc1tpSymmSqPoly L_a L_b} := by
          intro p hp
          rw [hCov0]
          exact ⟨T₀, hT₀, hSub hp⟩
        have hMaps : Set.MapsTo Φ (triHull2D T) (simplexCarrier N_D f) := by
          intro p hp
          exact hf_sub (Set.mem_image_of_mem Φ (hSub hp))
        exact hInjπ_f.comp (hInjΦ.mono hSubHull) hMaps
      · refine ⟨σ, hσ_mem, ?_⟩
        intro q hq
        have hq_hull : q ∈ triHull2D T := subset_convexHull ℝ (tri2Verts T) hq
        have hy : Φ q ∈ simplexCarrier N_D f :=
          hf_sub (Set.mem_image_of_mem Φ (hSub hq_hull))
        rcases hy with ⟨hy_nn, hy_sum, hy_supp⟩
        have hy_sum_f : ∑ i ∈ f, Φ q i = 1 := by
          rw [← hy_sum]
          exact Finset.sum_subset (Finset.subset_univ f) (fun i _ hi => hy_supp i hi)
        have hy_decomp : Φ q = ∑ i ∈ f, (Φ q i) • Pi.single i (1 : ℝ) := by
          ext j
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          by_cases hj : j ∈ f
          · rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [hij.symm]
            · intro hjf; exact absurd hj hjf
          · rw [hy_supp j hj]
            symm
            exact Finset.sum_eq_zero (fun i hi => by
              have hne : j ≠ i := fun h => hj (h ▸ hi)
              simp [hne])
        have hΨq_eq : Ψ₀ q = ∑ i ∈ f, (Φ q i) • π_gl (Pi.single i (1 : ℝ)) := by
          dsimp only [Ψ₀]
          conv_lhs => rw [hy_decomp]
          rw [map_sum]
          exact Finset.sum_congr rfl (fun i _ => π_gl.map_smul (Φ q i) (Pi.single i 1))
        have hConvSimp : Convex ℝ (simplexCarrier N₁ (dTriFinset σ)) := by
          intro x hx z hz a b ha hb hab
          rcases hx with ⟨hx_nn, hx_sum, hx_supp⟩
          rcases hz with ⟨hz_nn, hz_sum, hz_supp⟩
          refine ⟨fun k => add_nonneg (mul_nonneg ha (hx_nn k)) (mul_nonneg hb (hz_nn k)), ?_, ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hx_sum, hz_sum]
            linarith
          · intro k hk
            simp [hx_supp k hk, hz_supp k hk]
        rw [hΨq_eq]
        exact hConvSimp.sum_mem (fun i _ => hy_nn i) hy_sum_f (fun i hi => hσ_verts i hi)
    exact fc1tp_pa_uniform_torus_ori_and_normalize
      N₁ tris_ori L_a L_b mTris_raw Ψ₀
      hOri hNodup hLa hLb hHull4 hPermQ4 hConf2 hBnd2
      hContΨ₀ hImgΨ₀ hInjFundΨ₀ hPerSN hPerWE hTriΨ₀

