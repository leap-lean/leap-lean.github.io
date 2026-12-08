import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cube_rim_and_caps_plane_subdiv_and_frame_unfold (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
    (E_Δ : R3 → R3) (S : List AnnTri3)
    (hPA_E : IsPiecewiseAffineMapOn (closedCube3 1) E_Δ)
    (hInj_E : Set.InjOn E_Δ (closedCube3 1))
    (hOri_S : IsOrientedTriSurf2 S)
    (hRim_in_S :
      E_Δ '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1} ⊆ annSurfCarrier S) :
    ∃ (T_top T_rim T_bot : List AnnTri3) (Λ_rim : R3 → R3),
      T_top ≠ [] ∧
      T_bot ≠ [] ∧
      IsOrientedTriSurf2 T_top ∧
      IsOrientedTriSurf2 T_rim ∧
      IsOrientedTriSurf2 T_bot ∧
      IsPreconnected (annSurfCarrier T_top) ∧
      IsPreconnected (annSurfCarrier T_bot) ∧
      annSurfCarrier T_top = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 1} ∧
      annSurfCarrier T_bot = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = -1} ∧
      annSurfCarrier T_rim = {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1} ∧
      annBdryCarrier T_top =
        {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ x 2 = 1} ∧
      annBdryCarrier T_bot =
        {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ x 2 = -1} ∧
      annBdryCarrier T_rim = annBdryCarrier T_top ∪ annBdryCarrier T_bot ∧
      annNegTwoChi T_top = -2 ∧
      annNegTwoChi T_bot = -2 ∧
      (∀ τ ∈ T_top ++ T_rim ++ T_bot, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ)) ∧
      (∀ τ ∈ T_rim, ∃ t ∈ S, E_Δ '' annTriSet τ ⊆ annTriSet t) ∧
      Set.BijOn Λ_rim {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1}
        (planarFrame 0 1 2) ∧
      Λ_rim '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ |x 2| = 1} =
        planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 ∧
      (∀ τ ∈ T_rim, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Λ_rim B (annTriSet τ)) :=
by
  have _ := hInj_E
  
  
  
  have hMk0 : ∀ a b c : ℝ, BraidClosure.mkR3 a b c 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, BraidClosure.mkR3 a b c 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, BraidClosure.mkR3 a b c 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hExtR3 : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hInner : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hInnerMk : ∀ (a b c : ℝ) (y : R3),
      inner ℝ (BraidClosure.mkR3 a b c) y = a * y 0 + b * y 1 + c * y 2 := by
    intro a b c y
    rw [hInner, hMk0, hMk1, hMk2]
  have hComb3 : ∀ {C : Set R3}, Convex ℝ C → ∀ {a b c : R3},
      a ∈ C → b ∈ C → c ∈ C →
      ∀ {α₀ α₁ α₂ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      α₀ • a + α₁ • b + α₂ • c ∈ C := by
    intro C hC a b c ha hb hc α₀ α₁ α₂ h0 h1 h2 hsum
    by_cases hs : α₁ + α₂ = 0
    · have h1z : α₁ = 0 := by linarith
      have h2z : α₂ = 0 := by linarith
      have h0o : α₀ = 1 := by linarith
      rw [h0o, h1z, h2z, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact ha
    · have hs_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm hs)
      have hq : (α₁ / (α₁ + α₂)) • b + (α₂ / (α₁ + α₂)) • c ∈ C :=
        hC hb hc (div_nonneg h1 (le_of_lt hs_pos)) (div_nonneg h2 (le_of_lt hs_pos))
          (by rw [← add_div, div_self hs])
      have hp : α₀ • a + (α₁ + α₂) • ((α₁ / (α₁ + α₂)) • b + (α₂ / (α₁ + α₂)) • c) ∈ C :=
        hC ha hq h0 (le_of_lt hs_pos) (by linarith)
      rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs,
        mul_div_cancel₀ _ hs, ← add_assoc] at hp
  have hMemTriIff : ∀ (t : AnnTri3) (x : R3),
      x ∈ annTriSet t ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          x = α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2 := by
    intro t x
    constructor
    · intro hx
      let B : Set R3 := {y : R3 | ∃ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        y = α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2}
      have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ B := by
        rintro y (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvB : Convex ℝ B := by
        rintro p ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαs, rfl⟩
               q ⟨β₀, β₁, β₂, hβ0, hβ1, hβ2, hβs, rfl⟩ u v hu hv huv
        refine ⟨u * α₀ + v * β₀, u * α₁ + v * β₁, u * α₂ + v * β₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        apply hExtR3 <;> simp <;> ring
      exact convexHull_min hSub hConvB hx
    · rintro ⟨α₀, α₁, α₂, h0, h1, h2, hsum, rfl⟩
      exact hComb3 (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) h0 h1 h2 hsum
  have hCentroidMem : ∀ τ : AnnTri3, triCentroid τ ∈ annTriSet τ := by
    intro τ
    rw [hMemTriIff]
    refine ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    dsimp [triCentroid]
    rw [smul_add, smul_add]
  have hConvHalfLe : ∀ (w : R3) (b : ℝ), Convex ℝ {y : R3 | inner ℝ w y ≤ b} := by
    intro w b x hx y hy α β hα hβ hαβ
    change inner ℝ w (α • x + β • y) ≤ b
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : inner ℝ w x ≤ b := hx
    have hy' : inner ℝ w y ≤ b := hy
    calc α * inner ℝ w x + β * inner ℝ w y
        ≤ α * b + β * b := add_le_add (mul_le_mul_of_nonneg_left hx' hα)
            (mul_le_mul_of_nonneg_left hy' hβ)
      _ = (α + β) * b := by ring
      _ = b := by rw [hαβ, one_mul]
  have hConvHalfGe : ∀ (w : R3) (b : ℝ), Convex ℝ {y : R3 | b ≤ inner ℝ w y} := by
    intro w b x hx y hy α β hα hβ hαβ
    change b ≤ inner ℝ w (α • x + β • y)
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : b ≤ inner ℝ w x := hx
    have hy' : b ≤ inner ℝ w y := hy
    calc b = (α + β) * b := by rw [hαβ, one_mul]
      _ = α * b + β * b := by ring
      _ ≤ α * inner ℝ w x + β * inner ℝ w y :=
          add_le_add (mul_le_mul_of_nonneg_left hx' hα)
            (mul_le_mul_of_nonneg_left hy' hβ)
  have hNotCollinearOfCross : ∀ {a b c : R3},
      crossR3 (b - a) (c - a) ≠ 0 → ¬ Collinear ℝ ({a, b, c} : Set R3) := by
    intro a b c hcr hCol
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set R3))).mp hCol
    obtain ⟨rb, hrb⟩ := hv b (by simp)
    obtain ⟨rc, hrc⟩ := hv c (by simp)
    have hba : b - a = rb • v := by
      change b = rb • v + a at hrb
      exact sub_eq_of_eq_add hrb
    have hca : c - a = rc • v := by
      change c = rc • v + a at hrc
      exact sub_eq_of_eq_add hrc
    apply hcr
    apply hExtR3
    · rw [crossR3, hMk0, hba, hca]; simp; ring
    · rw [crossR3, hMk1, hba, hca]; simp; ring
    · rw [crossR3, hMk2, hba, hca]; simp; ring
  have hInterOriginSep : ∀ (t₁ t₂ : AnnTri3) (w : R3),
      (∀ u ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3), inner ℝ w u ≤ 0) →
      (∀ v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3), 0 ≤ inner ℝ w v) →
      (∀ u ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3),
        inner ℝ w u = 0 → u ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) →
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ t₂ w h1 h2 h3
    apply Set.Subset.antisymm
    · rintro x ⟨hx1, hx2⟩
      have hwx_nonneg : 0 ≤ inner ℝ w x :=
        convexHull_min h2 (hConvHalfGe w 0) hx2
      obtain ⟨α₀, α₁, α₂, hα0, hα1, hα2, hαs, rfl⟩ := (hMemTriIff t₁ x).mp hx1
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right] at hwx_nonneg
      have hs0 : inner ℝ w t₁.1 ≤ 0 := h1 t₁.1 (by simp)
      have hs1 : inner ℝ w t₁.2.1 ≤ 0 := h1 t₁.2.1 (by simp)
      have hs2 : inner ℝ w t₁.2.2 ≤ 0 := h1 t₁.2.2 (by simp)
      have hp0 : α₀ * inner ℝ w t₁.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0 hs0
      have hp1 : α₁ * inner ℝ w t₁.2.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα1 hs1
      have hp2 : α₂ * inner ℝ w t₁.2.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα2 hs2
      have hz0 : α₀ ≠ 0 → inner ℝ w t₁.1 = 0 := fun hne =>
        (mul_eq_zero.mp (by linarith)).resolve_left hne
      have hz1 : α₁ ≠ 0 → inner ℝ w t₁.2.1 = 0 := fun hne =>
        (mul_eq_zero.mp (by linarith)).resolve_left hne
      have hz2 : α₂ ≠ 0 → inner ℝ w t₁.2.2 = 0 := fun hne =>
        (mul_eq_zero.mp (by linarith)).resolve_left hne
      let S₁₂ : Set R3 := ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)
      have hq_ex : ∃ q : R3, q ∈ S₁₂ := by
        by_cases h0z : α₀ = 0
        · by_cases h1z : α₁ = 0
          · have h2z : α₂ ≠ 0 := by linarith
            exact ⟨t₁.2.2, by simp, h3 t₁.2.2 (by simp) (hz2 h2z)⟩
          · exact ⟨t₁.2.1, by simp, h3 t₁.2.1 (by simp) (hz1 h1z)⟩
        · exact ⟨t₁.1, by simp, h3 t₁.1 (by simp) (hz0 h0z)⟩
      obtain ⟨q, hq⟩ := hq_ex
      let p₀' : R3 := if α₀ = 0 then q else t₁.1
      let p₁' : R3 := if α₁ = 0 then q else t₁.2.1
      let p₂' : R3 := if α₂ = 0 then q else t₁.2.2
      have hp₀'_mem : p₀' ∈ convexHull ℝ S₁₂ := by
        dsimp [p₀']; split_ifs with h
        · exact subset_convexHull ℝ S₁₂ hq
        · exact subset_convexHull ℝ S₁₂ ⟨by simp, h3 t₁.1 (by simp) (hz0 h)⟩
      have hp₁'_mem : p₁' ∈ convexHull ℝ S₁₂ := by
        dsimp [p₁']; split_ifs with h
        · exact subset_convexHull ℝ S₁₂ hq
        · exact subset_convexHull ℝ S₁₂ ⟨by simp, h3 t₁.2.1 (by simp) (hz1 h)⟩
      have hp₂'_mem : p₂' ∈ convexHull ℝ S₁₂ := by
        dsimp [p₂']; split_ifs with h
        · exact subset_convexHull ℝ S₁₂ hq
        · exact subset_convexHull ℝ S₁₂ ⟨by simp, h3 t₁.2.2 (by simp) (hz2 h)⟩
      have hEqComb : α₀ • t₁.1 + α₁ • t₁.2.1 + α₂ • t₁.2.2 =
          α₀ • p₀' + α₁ • p₁' + α₂ • p₂' := by
        congr 1
        · congr 1
          · dsimp [p₀']; split_ifs with h <;> simp [h]
          · dsimp [p₁']; split_ifs with h <;> simp [h]
        · dsimp [p₂']; split_ifs with h <;> simp [h]
      rw [hEqComb]
      exact hComb3 (convex_convexHull ℝ S₁₂) hp₀'_mem hp₁'_mem hp₂'_mem hα0 hα1 hα2 hαs
    · intro x hx
      exact ⟨convexHull_mono Set.inter_subset_left hx,
        convexHull_mono Set.inter_subset_right hx⟩

  
  
  
  have hPart1 : ∃ (T_top₀ T_rim₀ T_bot₀ : List AnnTri3),
      T_top₀ ≠ [] ∧ T_bot₀ ≠ [] ∧
      IsOrientedTriSurf2 T_top₀ ∧ IsOrientedTriSurf2 T_rim₀ ∧ IsOrientedTriSurf2 T_bot₀ ∧
      IsPreconnected (annSurfCarrier T_top₀) ∧ IsPreconnected (annSurfCarrier T_bot₀) ∧
      annSurfCarrier T_top₀ = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 1} ∧
      annSurfCarrier T_bot₀ = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = -1} ∧
      annSurfCarrier T_rim₀ = {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1} ∧
      annBdryCarrier T_top₀ =
        {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ x 2 = 1} ∧
      annBdryCarrier T_bot₀ =
        {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ x 2 = -1} ∧
      annBdryCarrier T_rim₀ = annBdryCarrier T_top₀ ∪ annBdryCarrier T_bot₀ ∧
      annNegTwoChi T_top₀ = -2 ∧ annNegTwoChi T_bot₀ = -2 := by
    let mapTriZ : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → AnnTri3 :=
      fun t => (z3ToR3 t.1, z3ToR3 t.2.1, z3ToR3 t.2.2)
    let mapEdgeZ : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → R3 × R3 :=
      fun e => (z3ToR3 e.1, z3ToR3 e.2)
    let capZ : ℤ → List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
      fun z => [((-1, -1, z), (1, -1, z), (1, 1, z)),
                ((-1, -1, z), (1, 1, z), (-1, 1, z))]
    let rimZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
      [((-1, -1, -1), (1, -1, -1), (1, -1, 1)),
       ((-1, -1, -1), (1, -1, 1), (-1, -1, 1)),
       ((1, -1, -1), (1, 1, -1), (1, 1, 1)),
       ((1, -1, -1), (1, 1, 1), (1, -1, 1)),
       ((1, 1, -1), (-1, 1, -1), (-1, 1, 1)),
       ((1, 1, -1), (-1, 1, 1), (1, 1, 1)),
       ((-1, 1, -1), (-1, -1, -1), (-1, -1, 1)),
       ((-1, 1, -1), (-1, -1, 1), (-1, 1, 1))]
    let T_top₀ : List AnnTri3 := (capZ 1).map mapTriZ
    let T_bot₀ : List AnnTri3 := (capZ (-1)).map mapTriZ
    let T_rim₀ : List AnnTri3 := rimZ.map mapTriZ
    let capBdryList : ℤ → List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
      fun z => [((-1, -1, z), (1, -1, z)), ((1, -1, z), (1, 1, z)),
                ((1, 1, z), (-1, 1, z)), ((-1, 1, z), (-1, -1, z))]
    let rimBdryList : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
      [((-1, -1, -1), (1, -1, -1)), ((1, -1, 1), (-1, -1, 1)),
       ((1, -1, -1), (1, 1, -1)), ((1, 1, 1), (1, -1, 1)),
       ((1, 1, -1), (-1, 1, -1)), ((-1, 1, 1), (1, 1, 1)),
       ((-1, 1, -1), (-1, -1, -1)), ((-1, -1, 1), (-1, 1, 1))]
    have hComb : IsOrientedTriSurf2 T_top₀ ∧ IsOrientedTriSurf2 T_rim₀ ∧ IsOrientedTriSurf2 T_bot₀ ∧
        annNegTwoChi T_top₀ = -2 ∧ annNegTwoChi T_bot₀ = -2 ∧
        annBdryEdges T_top₀ = (capBdryList 1).map mapEdgeZ ∧
        annBdryEdges T_bot₀ = (capBdryList (-1)).map mapEdgeZ ∧
        annBdryEdges T_rim₀ = rimBdryList.map mapEdgeZ := by
      have hz3_inj : Function.Injective z3ToR3 := by
        intro p q hpq
        have h0 : (p.1 : ℝ) = (q.1 : ℝ) := by
          simpa [z3ToR3, hMk0] using congrArg (fun v : R3 => v 0) hpq
        have h1 : (p.2.1 : ℝ) = (q.2.1 : ℝ) := by
          simpa [z3ToR3, hMk1] using congrArg (fun v : R3 => v 1) hpq
        have h2 : (p.2.2 : ℝ) = (q.2.2 : ℝ) := by
          simpa [z3ToR3, hMk2] using congrArg (fun v : R3 => v 2) hpq
        exact Prod.ext (Int.cast_injective h0)
          (Prod.ext (Int.cast_injective h1) (Int.cast_injective h2))
      have hMapTri_inj : Function.Injective mapTriZ := by
        intro a b hab
        exact Prod.ext (hz3_inj (congrArg Prod.fst hab))
          (Prod.ext (hz3_inj (congrArg (fun x => x.2.1) hab))
            (hz3_inj (congrArg (fun x => x.2.2) hab)))
      have hMapEdge_inj : Function.Injective mapEdgeZ := by
        intro a b hab
        exact Prod.ext (hz3_inj (congrArg Prod.fst hab)) (hz3_inj (congrArg Prod.snd hab))
      let subZ3 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
        fun a b => (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
      let crossZ3 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) :=
        fun u v =>
          (u.2.1 * v.2.2 - u.2.2 * v.2.1,
           u.2.2 * v.1 - u.1 * v.2.2,
           u.1 * v.2.1 - u.2.1 * v.1)
      let dotZ3 : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ :=
        fun w u => w.1 * u.1 + w.2.1 * u.2.1 + w.2.2 * u.2.2
      have hDotZ3 : ∀ w u : ℤ × ℤ × ℤ,
          inner ℝ (z3ToR3 w) (z3ToR3 u) = (dotZ3 w u : ℝ) := by
        intro w u
        dsimp [z3ToR3, dotZ3]
        rw [hInnerMk, hMk0, hMk1, hMk2]
        push_cast
        ring
      have hCrossZ3 : ∀ a b c : ℤ × ℤ × ℤ,
          crossR3 (z3ToR3 b - z3ToR3 a) (z3ToR3 c - z3ToR3 a) =
            z3ToR3 (crossZ3 (subZ3 b a) (subZ3 c a)) := by
        intro a b c
        apply hExtR3 <;> simp [crossR3, z3ToR3, crossZ3, subZ3, hMk0, hMk1, hMk2]
      let dirEdgesZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
          List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
        fun KZ => KZ.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
      let bdryEdgesZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
          List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
        fun KZ => (dirEdgesZ KZ).filter fun e => decide ((e.2, e.1) ∉ dirEdgesZ KZ)
      let linkArrowsZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
          (ℤ × ℤ × ℤ) → List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
        fun KZ q => KZ.filterMap fun t =>
          if q = t.1 then some (t.2.1, t.2.2)
          else if q = t.2.1 then some (t.2.2, t.1)
          else if q = t.2.2 then some (t.1, t.2.1)
          else none
      let openChainEdgesZ : List (ℤ × ℤ × ℤ) → List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
        fun us => (List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
           us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))
      let validOriginSepZ : ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
          ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) → (ℤ × ℤ × ℤ) → Bool :=
        fun τ₁ τ₂ w =>
          ([τ₁.1, τ₁.2.1, τ₁.2.2].all fun u => decide (dotZ3 w u ≤ 0)) &&
          ([τ₂.1, τ₂.2.1, τ₂.2.2].all fun v => decide (0 ≤ dotZ3 w v)) &&
          ([τ₁.1, τ₁.2.1, τ₁.2.2].all fun u =>
            decide (dotZ3 w u = 0 → u ∈ [τ₂.1, τ₂.2.1, τ₂.2.2]))
      let defTriZ : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
        ((0, 0, 0), (0, 0, 0), (0, 0, 0))
      let validZMeshBool : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) →
          List (ℤ × ℤ × ℤ) → List (List (ℤ × ℤ × ℤ)) → List (ℤ × ℤ × ℤ) → Bool :=
        fun KZ VZ fansZ sepsZ =>
          decide KZ.Nodup &&
          decide (dirEdgesZ KZ).Nodup &&
          decide VZ.Nodup &&
          (KZ.all fun t => decide (t.1 ∈ VZ ∧ t.2.1 ∈ VZ ∧ t.2.2 ∈ VZ)) &&
          (VZ.all fun q => decide (q ∈ KZ.flatMap (fun t => [t.1, t.2.1, t.2.2]))) &&
          (KZ.all fun t => decide (crossZ3 (subZ3 t.2.1 t.1) (subZ3 t.2.2 t.1) ≠ (0, 0, 0))) &&
          ((List.range KZ.length).all fun i =>
            (List.range KZ.length).all fun j =>
              if i < j then
                sepsZ.any fun w => validOriginSepZ (KZ.getD i defTriZ) (KZ.getD j defTriZ) w
              else true) &&
          (VZ.all fun q =>
            fansZ.any fun us =>
              decide (2 ≤ us.length) && decide us.Nodup && decide (q ∉ us) &&
              (linkArrowsZ KZ q).isPerm (openChainEdgesZ us))
      have hDirEdgesMap : ∀ KZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)),
          annDirEdges (KZ.map mapTriZ) = (dirEdgesZ KZ).map mapEdgeZ := by
        intro KZ
        induction KZ with
        | nil => rfl
        | cons t ts ih =>
            simp only [List.map_cons, annDirEdges, dirEdgesZ, List.flatMap_cons, List.map_append]
            exact congrArg _ ih
      have hBdryEdgesMap : ∀ KZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)),
          annBdryEdges (KZ.map mapTriZ) = (bdryEdgesZ KZ).map mapEdgeZ := by
        intro KZ
        dsimp [annBdryEdges, bdryEdgesZ]
        rw [hDirEdgesMap, List.filter_map]
        congr 1
        apply List.filter_congr
        intro e _
        dsimp only [Function.comp, mapEdgeZ]
        have hiff : (z3ToR3 e.2, z3ToR3 e.1) ∉ (dirEdgesZ KZ).map mapEdgeZ ↔
            (e.2, e.1) ∉ dirEdgesZ KZ := by
          change mapEdgeZ (e.2, e.1) ∉ (dirEdgesZ KZ).map mapEdgeZ ↔ (e.2, e.1) ∉ dirEdgesZ KZ
          rw [List.mem_map_of_injective hMapEdge_inj]
        by_cases h : (e.2, e.1) ∉ dirEdgesZ KZ
        · have h' : (z3ToR3 e.2, z3ToR3 e.1) ∉ (dirEdgesZ KZ).map mapEdgeZ := hiff.mpr h
          rw [@decide_eq_true _ (Classical.propDecidable _) h', decide_eq_true h]
        · have h' : ¬ (z3ToR3 e.2, z3ToR3 e.1) ∉ (dirEdgesZ KZ).map mapEdgeZ := fun hc => h (hiff.mp hc)
          rw [@decide_eq_false _ (Classical.propDecidable _) h', decide_eq_false h]
      have hLinkArrowsMap : ∀ (KZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)))
          (q : ℤ × ℤ × ℤ),
          annLinkArrows (KZ.map mapTriZ) (z3ToR3 q) = (linkArrowsZ KZ q).map mapEdgeZ := by
        intro KZ q
        induction KZ with
        | nil => rfl
        | cons t ts ih =>
            simp only [List.map_cons, annLinkArrows, linkArrowsZ, List.filterMap_cons]
            dsimp only [annLinkArrows, linkArrowsZ] at ih
            have h1 : @decide (z3ToR3 q = (mapTriZ t).1) (Classical.propDecidable _) =
                decide (q = t.1) := by
              by_cases h : q = t.1
              · subst h; simp [mapTriZ]
              · have h' : z3ToR3 q ≠ (mapTriZ t).1 := fun hc => h (hz3_inj hc)
                rw [@decide_eq_false _ (Classical.propDecidable _) h', decide_eq_false h]
            have h2 : @decide (z3ToR3 q = (mapTriZ t).2.1) (Classical.propDecidable _) =
                decide (q = t.2.1) := by
              by_cases h : q = t.2.1
              · subst h; simp [mapTriZ]
              · have h' : z3ToR3 q ≠ (mapTriZ t).2.1 := fun hc => h (hz3_inj hc)
                rw [@decide_eq_false _ (Classical.propDecidable _) h', decide_eq_false h]
            have h3 : @decide (z3ToR3 q = (mapTriZ t).2.2) (Classical.propDecidable _) =
                decide (q = t.2.2) := by
              by_cases h : q = t.2.2
              · subst h; simp [mapTriZ]
              · have h' : z3ToR3 q ≠ (mapTriZ t).2.2 := fun hc => h (hz3_inj hc)
                rw [@decide_eq_false _ (Classical.propDecidable _) h', decide_eq_false h]
            rw [h1, h2, h3, ih]
            by_cases eq1 : q = t.1
            · subst eq1; simp [mapTriZ, mapEdgeZ]
            · by_cases eq2 : q = t.2.1
              · subst eq2; simp [eq1, mapTriZ, mapEdgeZ]
              · by_cases eq3 : q = t.2.2
                · subst eq3; simp [eq1, eq2, mapTriZ, mapEdgeZ]
                · simp [eq1, eq2, eq3]
      have hZMeshLift : ∀ (KZ : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)))
          (VZ : List (ℤ × ℤ × ℤ)) (fansZ : List (List (ℤ × ℤ × ℤ))) (sepsZ : List (ℤ × ℤ × ℤ)),
          validZMeshBool KZ VZ fansZ sepsZ = true →
          IsOrientedTriSurf2 (KZ.map mapTriZ) ∧
          (annSurfVerts (KZ.map mapTriZ)).length = VZ.length := by
        intro KZ VZ fansZ sepsZ hValid
        dsimp [validZMeshBool] at hValid
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hValid
        rcases hValid with ⟨⟨⟨⟨⟨⟨⟨hNodupK, hNodupDir⟩, hNodupV⟩, hSubV⟩, hSupV⟩, hCross⟩, hSeps⟩, hFans⟩
        have hPermVerts : (annSurfVerts (KZ.map mapTriZ)).Perm (VZ.map z3ToR3) := by
          have hN1 : (annSurfVerts (KZ.map mapTriZ)).Nodup := by
            dsimp [annSurfVerts]; exact @List.nodup_dedup R3 (Classical.decEq R3) _
          have hN2 : (VZ.map z3ToR3).Nodup := hNodupV.map hz3_inj
          rw [@List.perm_ext_iff_of_nodup R3 _ _ hN1 hN2]
          intro v
          dsimp [annSurfVerts]
          rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap, List.mem_map]
          constructor
          · rintro ⟨t, htK, hv_t⟩
            rcases List.mem_map.mp htK with ⟨τ, hτ, rfl⟩
            rcases hSubV τ hτ with ⟨hτ1, hτ2, hτ3⟩
            simp only [mapTriZ, List.mem_cons, List.not_mem_nil, or_false] at hv_t
            rcases hv_t with rfl | rfl | rfl
            · exact ⟨τ.1, hτ1, rfl⟩
            · exact ⟨τ.2.1, hτ2, rfl⟩
            · exact ⟨τ.2.2, hτ3, rfl⟩
          · rintro ⟨q, hqV, rfl⟩
            have hqF := hSupV q hqV
            rw [List.mem_flatMap] at hqF
            rcases hqF with ⟨τ, hτ, hq_τ⟩
            refine ⟨mapTriZ τ, List.mem_map_of_mem hτ, ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_τ ⊢
            rcases hq_τ with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        refine ⟨⟨hNodupK.map hMapTri_inj, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hDirEdgesMap]
          exact hNodupDir.map hMapEdge_inj
        · intro t ht
          rcases List.mem_map.mp ht with ⟨τ, hτ, rfl⟩
          apply hNotCollinearOfCross
          dsimp [mapTriZ]
          rw [hCrossZ3]
          intro hZero
          have hz0 : z3ToR3 (0, 0, 0) = 0 := by
            apply hExtR3 <;> simp [z3ToR3, hMk0, hMk1, hMk2]
          rw [← hz0] at hZero
          exact hCross τ hτ (hz3_inj hZero)
        · intro t₁ ht₁ t₂ ht₂
          rw [List.mem_iff_getElem] at ht₁ ht₂
          rcases ht₁ with ⟨i, hi, rfl⟩
          rcases ht₂ with ⟨j, hj, rfl⟩
          simp only [List.length_map] at hi hj
          have hSepPair : ∀ a b : ℕ, (ha : a < KZ.length) → (hb : b < KZ.length) → a < b →
              annTriSet (mapTriZ (KZ[a]'ha)) ∩ annTriSet (mapTriZ (KZ[b]'hb)) =
                convexHull ℝ
                  (({(mapTriZ (KZ[a]'ha)).1, (mapTriZ (KZ[a]'ha)).2.1, (mapTriZ (KZ[a]'ha)).2.2} : Set R3) ∩
                   ({(mapTriZ (KZ[b]'hb)).1, (mapTriZ (KZ[b]'hb)).2.1, (mapTriZ (KZ[b]'hb)).2.2} : Set R3)) := by
            intro a b ha hb hab
            have hStep := hSeps a (List.mem_range.mpr ha) b (List.mem_range.mpr hb)
            split_ifs at hStep
            rw [List.any_eq_true] at hStep
            rcases hStep with ⟨w, _, hwValid⟩
            have hga : KZ.getD a defTriZ = KZ[a]'ha := List.getD_eq_getElem KZ defTriZ ha
            have hgb : KZ.getD b defTriZ = KZ[b]'hb := List.getD_eq_getElem KZ defTriZ hb
            rw [hga, hgb] at hwValid
            dsimp [validOriginSepZ] at hwValid
            simp only [Bool.and_eq_true, and_true, decide_eq_true_eq] at hwValid
            rcases hwValid with ⟨⟨⟨hw1a, hw1b, hw1c⟩, ⟨hw2a, hw2b, hw2c⟩⟩, ⟨hw3a, hw3b, hw3c⟩⟩
            apply hInterOriginSep _ _ (z3ToR3 w)
            · rintro u (rfl | rfl | rfl)
              · dsimp [mapTriZ]; rw [hDotZ3]; exact_mod_cast hw1a
              · dsimp [mapTriZ]; rw [hDotZ3]; exact_mod_cast hw1b
              · dsimp [mapTriZ]; rw [hDotZ3]; exact_mod_cast hw1c
            · rintro v (rfl | rfl | rfl)
              · dsimp [mapTriZ]; rw [hDotZ3]; exact_mod_cast hw2a
              · dsimp [mapTriZ]; rw [hDotZ3]; exact_mod_cast hw2b
              · dsimp [mapTriZ]; rw [hDotZ3]; exact_mod_cast hw2c
            · have hMemSet : ∀ q : ℤ × ℤ × ℤ, q ∈ [KZ[b].1, KZ[b].2.1, KZ[b].2.2] →
                  z3ToR3 q ∈ ({(mapTriZ KZ[b]).1, (mapTriZ KZ[b]).2.1, (mapTriZ KZ[b]).2.2} : Set R3) := by
                rintro q hq
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl | rfl <;> simp [mapTriZ]
              rintro u (rfl | rfl | rfl) hu0
              · dsimp [mapTriZ] at hu0; rw [hDotZ3] at hu0
                exact hMemSet _ (hw3a (by exact_mod_cast hu0))
              · dsimp [mapTriZ] at hu0; rw [hDotZ3] at hu0
                exact hMemSet _ (hw3b (by exact_mod_cast hu0))
              · dsimp [mapTriZ] at hu0; rw [hDotZ3] at hu0
                exact hMemSet _ (hw3c (by exact_mod_cast hu0))
          simp only [List.getElem_map]
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact hSepPair i j hi hj hij
          · rw [Set.inter_self, Set.inter_self]; rfl
          · rw [Set.inter_comm (annTriSet _),
                Set.inter_comm ({(mapTriZ KZ[i]).1, (mapTriZ KZ[i]).2.1, (mapTriZ KZ[i]).2.2} : Set R3)]
            exact hSepPair j i hj hi hji
        · intro v hv
          have hv' : v ∈ VZ.map z3ToR3 := hPermVerts.subset hv
          rcases List.mem_map.mp hv' with ⟨q, hqV, rfl⟩
          rcases hFans q hqV with ⟨usZ, _, ⟨⟨hLen2, hNodupUs⟩, hNotMemUs⟩, hIsPerm⟩
          have hPermZ : (linkArrowsZ KZ q).Perm (openChainEdgesZ usZ) := List.isPerm_iff.mp hIsPerm
          refine ⟨usZ.map z3ToR3, hNodupUs.map hz3_inj, ?_, Or.inr ⟨?_, ?_⟩⟩
          · intro hIn
            rcases List.mem_map.mp hIn with ⟨q', hq', hqq'⟩
            exact hNotMemUs (hz3_inj hqq' ▸ hq')
          · rw [List.length_map]; exact hLen2
          · rw [hLinkArrowsMap]
            have hChainEq : (openChainEdgesZ usZ).map mapEdgeZ =
                (List.finRange ((usZ.map z3ToR3).length - 1)).map (fun i =>
                  ((usZ.map z3ToR3)[i.val]'(by omega), (usZ.map z3ToR3)[i.val + 1]'(by omega))) := by
              apply List.ext_getElem
              · simp [openChainEdgesZ]
              · intro n hn1 hn2
                simp [openChainEdgesZ, mapEdgeZ]
            rw [← hChainEq]
            exact hPermZ.map mapEdgeZ
        · rw [hPermVerts.length_eq, List.length_map]
      let capVertsZ : ℤ → List (ℤ × ℤ × ℤ) :=
        fun z => [(-1, -1, z), (1, -1, z), (1, 1, z), (-1, 1, z)]
      let capFansZ : ℤ → List (List (ℤ × ℤ × ℤ)) :=
        fun z => [[(1, -1, z), (1, 1, z), (-1, 1, z)],
                  [(1, 1, z), (-1, -1, z)],
                  [(-1, 1, z), (-1, -1, z), (1, -1, z)],
                  [(-1, -1, z), (1, 1, z)]]
      let rimVertsZ : List (ℤ × ℤ × ℤ) :=
        [(-1, -1, -1), (1, -1, -1), (1, 1, -1), (-1, 1, -1),
         (-1, -1, 1),  (1, -1, 1),  (1, 1, 1),  (-1, 1, 1)]
      let rimFansZ : List (List (ℤ × ℤ × ℤ)) :=
        [[(1, -1, -1), (1, -1, 1), (-1, -1, 1), (-1, 1, -1)],
         [(1, 1, -1), (1, 1, 1), (1, -1, 1), (-1, -1, -1)],
         [(-1, 1, -1), (-1, 1, 1), (1, 1, 1), (1, -1, -1)],
         [(-1, -1, -1), (-1, -1, 1), (-1, 1, 1), (1, 1, -1)],
         [(-1, 1, 1), (-1, 1, -1), (-1, -1, -1), (1, -1, 1)],
         [(-1, -1, 1), (-1, -1, -1), (1, -1, -1), (1, 1, 1)],
         [(1, -1, 1), (1, -1, -1), (1, 1, -1), (-1, 1, 1)],
         [(1, 1, 1), (1, 1, -1), (-1, 1, -1), (-1, -1, 1)]]
      let rimSepsZ : List (ℤ × ℤ × ℤ) :=
        [(-1, 0, 1), (1, 2, -1), (1, 1, 0), (0, 1, 0), (-2, 1, 1), (-1, 1, 1),
         (1, 1, -1), (2, 1, -1), (-1, 1, 0), (-1, 2, 1), (0, -1, 1), (-2, 1, -1),
         (-1, 0, 0), (-1, 1, -1), (-1, 2, -1), (1, 0, 1), (-1, -2, -1), (-1, -1, 0),
         (-1, -1, -1), (-2, -1, -1), (0, 1, 1)]
      obtain ⟨hOri_top₀, hVLen_top₀⟩ :=
        hZMeshLift (capZ 1) (capVertsZ 1) (capFansZ 1) [(-1, 1, 0)] (by decide)
      obtain ⟨hOri_bot₀, hVLen_bot₀⟩ :=
        hZMeshLift (capZ (-1)) (capVertsZ (-1)) (capFansZ (-1)) [(-1, 1, 0)] (by decide)
      obtain ⟨hOri_rim₀, _⟩ :=
        hZMeshLift rimZ rimVertsZ rimFansZ rimSepsZ (by decide)
      have hBdryZ_top : bdryEdgesZ (capZ 1) = capBdryList 1 := by decide
      have hBdryZ_bot : bdryEdgesZ (capZ (-1)) = capBdryList (-1) := by decide
      have hBdryZ_rim : bdryEdgesZ rimZ = rimBdryList := by decide
      have hBE_top : annBdryEdges T_top₀ = (capBdryList 1).map mapEdgeZ := by
        dsimp [T_top₀]; rw [hBdryEdgesMap, hBdryZ_top]
      have hBE_bot : annBdryEdges T_bot₀ = (capBdryList (-1)).map mapEdgeZ := by
        dsimp [T_bot₀]; rw [hBdryEdgesMap, hBdryZ_bot]
      have hBE_rim : annBdryEdges T_rim₀ = rimBdryList.map mapEdgeZ := by
        dsimp [T_rim₀]; rw [hBdryEdgesMap, hBdryZ_rim]
      have hChi_top₀ : annNegTwoChi T_top₀ = -2 := by
        dsimp [annNegTwoChi]; rw [hBE_top, hVLen_top₀]
        norm_num [T_top₀, capZ, capBdryList, capVertsZ]
      have hChi_bot₀ : annNegTwoChi T_bot₀ = -2 := by
        dsimp [annNegTwoChi]; rw [hBE_bot, hVLen_bot₀]
        norm_num [T_bot₀, capZ, capBdryList, capVertsZ]
      exact ⟨hOri_top₀, hOri_rim₀, hOri_bot₀, hChi_top₀, hChi_bot₀, hBE_top, hBE_bot, hBE_rim⟩

    rcases hComb with ⟨hOri_top₀, hOri_rim₀, hOri_bot₀, hChi_top₀, hChi_bot₀,
      hBE_top, hBE_bot, hBE_rim⟩
    have hNe_top₀ : T_top₀ ≠ [] := by simp [T_top₀, capZ]
    have hNe_bot₀ : T_bot₀ ≠ [] := by simp [T_bot₀, capZ]

    have hUnitSq2Tri : ∀ (F : ℝ → ℝ → R3),
        (∀ (α₀ α₁ α₂ u₀ v₀ u₁ v₁ u₂ v₂ : ℝ), α₀ + α₁ + α₂ = 1 →
          α₀ • F u₀ v₀ + α₁ • F u₁ v₁ + α₂ • F u₂ v₂ =
            F (α₀ * u₀ + α₁ * u₁ + α₂ * u₂) (α₀ * v₀ + α₁ * v₁ + α₂ * v₂)) →
        ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
          F u v ∈ annTriSet (F (-1) (-1), F 1 (-1), F 1 1) ∨
          F u v ∈ annTriSet (F (-1) (-1), F 1 1, F (-1) 1) := by
      intro F hF u v hu hv
      rcases abs_le.mp hu with ⟨hu1, hu2⟩
      rcases abs_le.mp hv with ⟨hv1, hv2⟩
      rcases le_total v u with hvu | huv
      · left
        rw [hMemTriIff]
        refine ⟨(1 - u) / 2, (u - v) / 2, (1 + v) / 2,
          by linarith, by linarith, by linarith, by ring, ?_⟩
        rw [hF _ _ _ _ _ _ _ _ _ (by ring)]
        have harg1 : (1 - u) / 2 * -1 + (u - v) / 2 * 1 + (1 + v) / 2 * 1 = u := by ring
        have harg2 : (1 - u) / 2 * -1 + (u - v) / 2 * -1 + (1 + v) / 2 * 1 = v := by ring
        rw [harg1, harg2]
      · right
        rw [hMemTriIff]
        refine ⟨(1 - v) / 2, (1 + u) / 2, (v - u) / 2,
          by linarith, by linarith, by linarith, by ring, ?_⟩
        rw [hF _ _ _ _ _ _ _ _ _ (by ring)]
        have harg1 : (1 - v) / 2 * -1 + (1 + u) / 2 * 1 + (v - u) / 2 * -1 = u := by ring
        have harg2 : (1 - v) / 2 * -1 + (1 + u) / 2 * 1 + (v - u) / 2 * 1 = v := by ring
        rw [harg1, harg2]

    have hBoxFaceConv : ∀ (k : Fin 3) (σ : ℝ), |σ| = 1 →
        Convex ℝ {x : R3 | x ∈ closedCube3 1 ∧ x k = σ} := by
      intro k σ hσ x ⟨hxC, hxk⟩ y ⟨hyC, hyk⟩ α β hα hβ hαβ
      refine ⟨?_, ?_⟩
      · intro i
        change |α * x i + β * y i| ≤ 1
        have htri : |α * x i + β * y i| ≤ α * |x i| + β * |y i| := by
          calc |α * x i + β * y i|
              ≤ |α * x i| + |β * y i| := abs_add_le _ _
            _ = α * |x i| + β * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
        have hxi : |x i| ≤ 1 := hxC i
        have hyi : |y i| ≤ 1 := hyC i
        calc |α * x i + β * y i|
            ≤ α * |x i| + β * |y i| := htri
          _ ≤ α * 1 + β * 1 := add_le_add (mul_le_mul_of_nonneg_left hxi hα)
                (mul_le_mul_of_nonneg_left hyi hβ)
          _ = 1 := by linarith
      · change α * x k + β * y k = σ
        rw [hxk, hyk]
        calc α * σ + β * σ = (α + β) * σ := by ring
          _ = σ := by rw [hαβ, one_mul]

    have hCapCarrier : ∀ (z : ℤ), (z = 1 ∨ z = -1) →
        annSurfCarrier ((capZ z).map mapTriZ) =
          {x : R3 | x ∈ closedCube3 1 ∧ x 2 = (z : ℝ)} := by
      intro z hz
      have hz_abs : |(z : ℝ)| = 1 := by rcases hz with rfl | rfl <;> norm_num
      apply Set.Subset.antisymm
      · rintro x ⟨t, ht, hxt⟩
        refine convexHull_min ?_ (hBoxFaceConv 2 (z : ℝ) hz_abs) hxt
        have hVertIn : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
            z3ToR3 (a, b, z) ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = (z : ℝ)} := by
          intro a b ha hb
          refine ⟨?_, by simp [z3ToR3, hMk2]⟩
          intro i; fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, z3ToR3, hMk0]
            rcases ha with rfl | rfl <;> norm_num
          · simp only [Fin.mk_one, Fin.isValue, z3ToR3, hMk1]
            rcases hb with rfl | rfl <;> norm_num
          · simp only [Fin.reduceFinMk, Fin.isValue, z3ToR3, hMk2]
            exact le_of_eq hz_abs
        simp only [capZ, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at ht
        rcases ht with rfl | rfl <;>
        · rintro y (rfl | rfl | rfl) <;>
          exact hVertIn _ _ (by decide) (by decide)
      · rintro x ⟨hxC, hx2⟩
        let F : ℝ → ℝ → R3 := fun u v => BraidClosure.mkR3 u v (z : ℝ)
        have hFx : F (x 0) (x 1) = x := by
          apply hExtR3
          · exact hMk0 _ _ _
          · exact hMk1 _ _ _
          · rw [hMk2, hx2]
        have hFAff : ∀ (α₀ α₁ α₂ u₀ v₀ u₁ v₁ u₂ v₂ : ℝ), α₀ + α₁ + α₂ = 1 →
            α₀ • F u₀ v₀ + α₁ • F u₁ v₁ + α₂ • F u₂ v₂ =
              F (α₀ * u₀ + α₁ * u₁ + α₂ * u₂) (α₀ * v₀ + α₁ * v₁ + α₂ * v₂) := by
          intro α₀ α₁ α₂ u₀ v₀ u₁ v₁ u₂ v₂ hsum
          apply hExtR3
          · simp [F, hMk0]
          · simp [F, hMk1]
          · simp [F, hMk2]; calc α₀ * (z : ℝ) + α₁ * (z : ℝ) + α₂ * (z : ℝ)
                = (α₀ + α₁ + α₂) * (z : ℝ) := by ring
              _ = (z : ℝ) := by rw [hsum, one_mul]
        have hTri := hUnitSq2Tri F hFAff (x 0) (x 1) (hxC 0) (hxC 1)
        rw [hFx] at hTri
        have hCorners : F (-1) (-1) = z3ToR3 (-1, -1, z) ∧ F 1 (-1) = z3ToR3 (1, -1, z) ∧
            F 1 1 = z3ToR3 (1, 1, z) ∧ F (-1) 1 = z3ToR3 (-1, 1, z) := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2])
        rw [hCorners.1, hCorners.2.1, hCorners.2.2.1, hCorners.2.2.2] at hTri
        rcases hTri with h1 | h2
        · exact ⟨mapTriZ ((-1, -1, z), (1, -1, z), (1, 1, z)), by simp [capZ], h1⟩
        · exact ⟨mapTriZ ((-1, -1, z), (1, 1, z), (-1, 1, z)), by simp [capZ], h2⟩

    have hCar_top₀ : annSurfCarrier T_top₀ = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 1} := by
      simpa [T_top₀] using hCapCarrier 1 (Or.inl rfl)
    have hCar_bot₀ : annSurfCarrier T_bot₀ = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = -1} := by
      simpa [T_bot₀] using hCapCarrier (-1) (Or.inr rfl)

    have hPre_top₀ : IsPreconnected (annSurfCarrier T_top₀) := by
      rw [hCar_top₀]
      exact (hBoxFaceConv 2 1 (by norm_num)).isPreconnected
    have hPre_bot₀ : IsPreconnected (annSurfCarrier T_bot₀) := by
      rw [hCar_bot₀]
      exact (hBoxFaceConv 2 (-1) (by norm_num)).isPreconnected

    have hCar_rim₀ : annSurfCarrier T_rim₀ =
        {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1} := by
      apply Set.Subset.antisymm
      · rintro x ⟨t, ht, hxt⟩
        have hRimVert : ∀ a b c : ℤ,
            (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
            ∀ (k : Fin 3) (σ : ℝ), (k = 0 ∧ σ = (a : ℝ) ∨ k = 1 ∧ σ = (b : ℝ)) →
              z3ToR3 (a, b, c) ∈ {y : R3 | y ∈ closedCube3 1 ∧ y k = σ} := by
          intro a b c ha hb hc k σ hkσ
          refine ⟨?_, ?_⟩
          · intro i; fin_cases i
            · simp only [Fin.zero_eta, Fin.isValue, z3ToR3, hMk0]; rcases ha with rfl | rfl <;> norm_num
            · simp only [Fin.mk_one, Fin.isValue, z3ToR3, hMk1]; rcases hb with rfl | rfl <;> norm_num
            · simp only [Fin.reduceFinMk, Fin.isValue, z3ToR3, hMk2]; rcases hc with rfl | rfl <;> norm_num
          · rcases hkσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [z3ToR3, hMk0]
            · simp [z3ToR3, hMk1]
        have hFaceSubRim : ∀ (k : Fin 3) (σ : ℝ), (k = 0 ∨ k = 1) → |σ| = 1 →
            {y : R3 | y ∈ closedCube3 1 ∧ y k = σ} ⊆
              {y : R3 | y ∈ closedCube3 1 ∧ max (|y 0|) (|y 1|) = 1} := by
          rintro k σ hk hσ y ⟨hyC, hyk⟩
          refine ⟨hyC, le_antisymm (max_le (hyC 0) (hyC 1)) ?_⟩
          rcases hk with rfl | rfl
          · rw [hyk, hσ]; exact le_max_left _ _
          · rw [hyk, hσ]; exact le_max_right _ _
        dsimp [T_rim₀, rimZ] at ht
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine hFaceSubRim 1 (-1) (Or.inr rfl) (by norm_num)
            (convexHull_min ?_ (hBoxFaceConv 1 (-1) (by norm_num)) hxt)
          rintro y (rfl | rfl | rfl) <;>
            exact hRimVert _ _ _ (by decide) (by decide) (by decide) 1 (-1) (Or.inr ⟨rfl, by norm_num⟩)
        · refine hFaceSubRim 1 (-1) (Or.inr rfl) (by norm_num)
            (convexHull_min ?_ (hBoxFaceConv 1 (-1) (by norm_num)) hxt)
          rintro y (rfl | rfl | rfl) <;>
            exact hRimVert _ _ _ (by decide) (by decide) (by decide) 1 (-1) (Or.inr ⟨rfl, by norm_num⟩)
        · refine hFaceSubRim 0 1 (Or.inl rfl) (by norm_num)
            (convexHull_min ?_ (hBoxFaceConv 0 1 (by norm_num)) hxt)
          rintro y (rfl | rfl | rfl) <;>
            exact hRimVert _ _ _ (by decide) (by decide) (by decide) 0 1 (Or.inl ⟨rfl, by norm_num⟩)
        · refine hFaceSubRim 0 1 (Or.inl rfl) (by norm_num)
            (convexHull_min ?_ (hBoxFaceConv 0 1 (by norm_num)) hxt)
          rintro y (rfl | rfl | rfl) <;>
            exact hRimVert _ _ _ (by decide) (by decide) (by decide) 0 1 (Or.inl ⟨rfl, by norm_num⟩)
        · refine hFaceSubRim 1 1 (Or.inr rfl) (by norm_num)
            (convexHull_min ?_ (hBoxFaceConv 1 1 (by norm_num)) hxt)
          rintro y (rfl | rfl | rfl) <;>
            exact hRimVert _ _ _ (by decide) (by decide) (by decide) 1 1 (Or.inr ⟨rfl, by norm_num⟩)
        · refine hFaceSubRim 1 1 (Or.inr rfl) (by norm_num)
            (convexHull_min ?_ (hBoxFaceConv 1 1 (by norm_num)) hxt)
          rintro y (rfl | rfl | rfl) <;>
            exact hRimVert _ _ _ (by decide) (by decide) (by decide) 1 1 (Or.inr ⟨rfl, by norm_num⟩)
        · refine hFaceSubRim 0 (-1) (Or.inl rfl) (by norm_num)
            (convexHull_min ?_ (hBoxFaceConv 0 (-1) (by norm_num)) hxt)
          rintro y (rfl | rfl | rfl) <;>
            exact hRimVert _ _ _ (by decide) (by decide) (by decide) 0 (-1) (Or.inl ⟨rfl, by norm_num⟩)
        · refine hFaceSubRim 0 (-1) (Or.inl rfl) (by norm_num)
            (convexHull_min ?_ (hBoxFaceConv 0 (-1) (by norm_num)) hxt)
          rintro y (rfl | rfl | rfl) <;>
            exact hRimVert _ _ _ (by decide) (by decide) (by decide) 0 (-1) (Or.inl ⟨rfl, by norm_num⟩)
      · rintro x ⟨hxC, hMax⟩
        rcases max_eq_iff.mp hMax with ⟨h0_eq, _⟩ | ⟨h1_eq, _⟩
        · rcases eq_or_eq_neg_of_abs_eq h0_eq with hx0 | hx0
          · 
            let F : ℝ → ℝ → R3 := fun u v => BraidClosure.mkR3 1 u v
            have hFAff : ∀ (α₀ α₁ α₂ u₀ v₀ u₁ v₁ u₂ v₂ : ℝ), α₀ + α₁ + α₂ = 1 →
                α₀ • F u₀ v₀ + α₁ • F u₁ v₁ + α₂ • F u₂ v₂ =
                  F (α₀ * u₀ + α₁ * u₁ + α₂ * u₂) (α₀ * v₀ + α₁ * v₁ + α₂ * v₂) := by
              intro α₀ α₁ α₂ u₀ v₀ u₁ v₁ u₂ v₂ hsum
              apply hExtR3 <;> simp [F, hMk0, hMk1, hMk2]
              linarith
            have hTri := hUnitSq2Tri F hFAff (x 1) (x 2) (hxC 1) (hxC 2)
            have hFx : F (x 1) (x 2) = x := by apply hExtR3 <;> simp [F, hMk0, hMk1, hMk2, hx0]
            have hC1 : F (-1) (-1) = z3ToR3 (1, -1, -1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            have hC2 : F 1 (-1) = z3ToR3 (1, 1, -1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            have hC3 : F 1 1 = z3ToR3 (1, 1, 1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            have hC4 : F (-1) 1 = z3ToR3 (1, -1, 1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            rw [hFx, hC1, hC2, hC3, hC4] at hTri
            rcases hTri with h1 | h2
            · exact ⟨mapTriZ ((1, -1, -1), (1, 1, -1), (1, 1, 1)), by simp [T_rim₀, rimZ], h1⟩
            · exact ⟨mapTriZ ((1, -1, -1), (1, 1, 1), (1, -1, 1)), by simp [T_rim₀, rimZ], h2⟩
          · 
            let F : ℝ → ℝ → R3 := fun u v => BraidClosure.mkR3 (-1) (-u) v
            have hFAff : ∀ (α₀ α₁ α₂ u₀ v₀ u₁ v₁ u₂ v₂ : ℝ), α₀ + α₁ + α₂ = 1 →
                α₀ • F u₀ v₀ + α₁ • F u₁ v₁ + α₂ • F u₂ v₂ =
                  F (α₀ * u₀ + α₁ * u₁ + α₂ * u₂) (α₀ * v₀ + α₁ * v₁ + α₂ * v₂) := by
              intro α₀ α₁ α₂ u₀ v₀ u₁ v₁ u₂ v₂ hsum
              apply hExtR3 <;> simp [F, hMk0, hMk1, hMk2] <;> linarith
            have hTri := hUnitSq2Tri F hFAff (-x 1) (x 2) (by simpa using hxC 1) (hxC 2)
            have hFx : F (-x 1) (x 2) = x := by apply hExtR3 <;> simp [F, hMk0, hMk1, hMk2, hx0]
            have hC1 : F (-1) (-1) = z3ToR3 (-1, 1, -1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            have hC2 : F 1 (-1) = z3ToR3 (-1, -1, -1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            have hC3 : F 1 1 = z3ToR3 (-1, -1, 1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            have hC4 : F (-1) 1 = z3ToR3 (-1, 1, 1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            rw [hFx, hC1, hC2, hC3, hC4] at hTri
            rcases hTri with h1 | h2
            · exact ⟨mapTriZ ((-1, 1, -1), (-1, -1, -1), (-1, -1, 1)), by simp [T_rim₀, rimZ], h1⟩
            · exact ⟨mapTriZ ((-1, 1, -1), (-1, -1, 1), (-1, 1, 1)), by simp [T_rim₀, rimZ], h2⟩
        · rcases eq_or_eq_neg_of_abs_eq h1_eq with hx1 | hx1
          · 
            let F : ℝ → ℝ → R3 := fun u v => BraidClosure.mkR3 (-u) 1 v
            have hFAff : ∀ (α₀ α₁ α₂ u₀ v₀ u₁ v₁ u₂ v₂ : ℝ), α₀ + α₁ + α₂ = 1 →
                α₀ • F u₀ v₀ + α₁ • F u₁ v₁ + α₂ • F u₂ v₂ =
                  F (α₀ * u₀ + α₁ * u₁ + α₂ * u₂) (α₀ * v₀ + α₁ * v₁ + α₂ * v₂) := by
              intro α₀ α₁ α₂ u₀ v₀ u₁ v₁ u₂ v₂ hsum
              apply hExtR3 <;> simp [F, hMk0, hMk1, hMk2] <;> linarith
            have hTri := hUnitSq2Tri F hFAff (-x 0) (x 2) (by simpa using hxC 0) (hxC 2)
            have hFx : F (-x 0) (x 2) = x := by apply hExtR3 <;> simp [F, hMk0, hMk1, hMk2, hx1]
            have hC1 : F (-1) (-1) = z3ToR3 (1, 1, -1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            have hC2 : F 1 (-1) = z3ToR3 (-1, 1, -1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            have hC3 : F 1 1 = z3ToR3 (-1, 1, 1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            have hC4 : F (-1) 1 = z3ToR3 (1, 1, 1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            rw [hFx, hC1, hC2, hC3, hC4] at hTri
            rcases hTri with h1 | h2
            · exact ⟨mapTriZ ((1, 1, -1), (-1, 1, -1), (-1, 1, 1)), by simp [T_rim₀, rimZ], h1⟩
            · exact ⟨mapTriZ ((1, 1, -1), (-1, 1, 1), (1, 1, 1)), by simp [T_rim₀, rimZ], h2⟩
          · 
            let F : ℝ → ℝ → R3 := fun u v => BraidClosure.mkR3 u (-1) v
            have hFAff : ∀ (α₀ α₁ α₂ u₀ v₀ u₁ v₁ u₂ v₂ : ℝ), α₀ + α₁ + α₂ = 1 →
                α₀ • F u₀ v₀ + α₁ • F u₁ v₁ + α₂ • F u₂ v₂ =
                  F (α₀ * u₀ + α₁ * u₁ + α₂ * u₂) (α₀ * v₀ + α₁ * v₁ + α₂ * v₂) := by
              intro α₀ α₁ α₂ u₀ v₀ u₁ v₁ u₂ v₂ hsum
              apply hExtR3 <;> simp [F, hMk0, hMk1, hMk2]; linarith
            have hTri := hUnitSq2Tri F hFAff (x 0) (x 2) (hxC 0) (hxC 2)
            have hFx : F (x 0) (x 2) = x := by apply hExtR3 <;> simp [F, hMk0, hMk1, hMk2, hx1]
            have hC1 : F (-1) (-1) = z3ToR3 (-1, -1, -1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            have hC2 : F 1 (-1) = z3ToR3 (1, -1, -1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            have hC3 : F 1 1 = z3ToR3 (1, -1, 1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            have hC4 : F (-1) 1 = z3ToR3 (-1, -1, 1) := by apply hExtR3 <;> simp [F, z3ToR3, hMk0, hMk1, hMk2]
            rw [hFx, hC1, hC2, hC3, hC4] at hTri
            rcases hTri with h1 | h2
            · exact ⟨mapTriZ ((-1, -1, -1), (1, -1, -1), (1, -1, 1)), by simp [T_rim₀, rimZ], h1⟩
            · exact ⟨mapTriZ ((-1, -1, -1), (1, -1, 1), (-1, -1, 1)), by simp [T_rim₀, rimZ], h2⟩

    have hCapBdryCarrier : ∀ (z : ℤ), (z = 1 ∨ z = -1) →
        ∀ K : List AnnTri3, annBdryEdges K = (capBdryList z).map mapEdgeZ →
        annBdryCarrier K =
          {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ x 2 = (z : ℝ)} := by
      intro z hz K hBE
      have hz_abs : |(z : ℝ)| = 1 := by rcases hz with rfl | rfl <;> norm_num
      dsimp [annBdryCarrier, capBdryList] at hBE ⊢
      rw [hBE]
      apply Set.Subset.antisymm
      · rintro x ⟨e, he, hxe⟩
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · rcases hxe with ⟨u, v, hu, hv, huv, rfl⟩
          dsimp only [mapEdgeZ]
          let pt : R3 := u • z3ToR3 (-1, -1, z) + v • z3ToR3 (1, -1, z)
          have hx0 : |pt 0| ≤ 1 := by
            dsimp [pt]
            simp only [z3ToR3, hMk0, Int.cast_neg, Int.cast_one]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hx1 : pt 1 = -1 := by
            dsimp [pt]; simp [z3ToR3, hMk1]; linarith
          have hx2 : pt 2 = (z : ℝ) := by
            dsimp [pt]; simp [z3ToR3, hMk2]
            calc u * (z : ℝ) + v * (z : ℝ) = (u + v) * (z : ℝ) := by ring
              _ = (z : ℝ) := by rw [huv, one_mul]
          refine ⟨?_, ?_, hx2⟩
          · intro i; fin_cases i
            · exact hx0
            · change |pt 1| ≤ 1; rw [hx1]; norm_num
            · change |pt 2| ≤ 1; rw [hx2, hz_abs]
          · change max (|pt 0|) (|pt 1|) = 1
            rw [hx1, abs_neg, abs_one, max_eq_right hx0]
        · rcases hxe with ⟨u, v, hu, hv, huv, rfl⟩
          dsimp only [mapEdgeZ]
          let pt : R3 := u • z3ToR3 (1, -1, z) + v • z3ToR3 (1, 1, z)
          have hx0 : pt 0 = 1 := by
            dsimp [pt]; simp [z3ToR3, hMk0]; linarith
          have hx1 : |pt 1| ≤ 1 := by
            dsimp [pt]
            simp only [z3ToR3, hMk1, Int.cast_neg, Int.cast_one]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hx2 : pt 2 = (z : ℝ) := by
            dsimp [pt]; simp [z3ToR3, hMk2]
            calc u * (z : ℝ) + v * (z : ℝ) = (u + v) * (z : ℝ) := by ring
              _ = (z : ℝ) := by rw [huv, one_mul]
          refine ⟨?_, ?_, hx2⟩
          · intro i; fin_cases i
            · change |pt 0| ≤ 1; rw [hx0]; norm_num
            · exact hx1
            · change |pt 2| ≤ 1; rw [hx2, hz_abs]
          · change max (|pt 0|) (|pt 1|) = 1
            rw [hx0, abs_one, max_eq_left hx1]
        · rcases hxe with ⟨u, v, hu, hv, huv, rfl⟩
          dsimp only [mapEdgeZ]
          let pt : R3 := u • z3ToR3 (1, 1, z) + v • z3ToR3 (-1, 1, z)
          have hx0 : |pt 0| ≤ 1 := by
            dsimp [pt]
            simp only [z3ToR3, hMk0, Int.cast_neg, Int.cast_one]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hx1 : pt 1 = 1 := by
            dsimp [pt]; simp [z3ToR3, hMk1]; linarith
          have hx2 : pt 2 = (z : ℝ) := by
            dsimp [pt]; simp [z3ToR3, hMk2]
            calc u * (z : ℝ) + v * (z : ℝ) = (u + v) * (z : ℝ) := by ring
              _ = (z : ℝ) := by rw [huv, one_mul]
          refine ⟨?_, ?_, hx2⟩
          · intro i; fin_cases i
            · exact hx0
            · change |pt 1| ≤ 1; rw [hx1]; norm_num
            · change |pt 2| ≤ 1; rw [hx2, hz_abs]
          · change max (|pt 0|) (|pt 1|) = 1
            rw [hx1, abs_one, max_eq_right hx0]
        · rcases hxe with ⟨u, v, hu, hv, huv, rfl⟩
          dsimp only [mapEdgeZ]
          let pt : R3 := u • z3ToR3 (-1, 1, z) + v • z3ToR3 (-1, -1, z)
          have hx0 : pt 0 = -1 := by
            dsimp [pt]; simp [z3ToR3, hMk0]; linarith
          have hx1 : |pt 1| ≤ 1 := by
            dsimp [pt]
            simp only [z3ToR3, hMk1, Int.cast_neg, Int.cast_one]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hx2 : pt 2 = (z : ℝ) := by
            dsimp [pt]; simp [z3ToR3, hMk2]
            calc u * (z : ℝ) + v * (z : ℝ) = (u + v) * (z : ℝ) := by ring
              _ = (z : ℝ) := by rw [huv, one_mul]
          refine ⟨?_, ?_, hx2⟩
          · intro i; fin_cases i
            · change |pt 0| ≤ 1; rw [hx0]; norm_num
            · exact hx1
            · change |pt 2| ≤ 1; rw [hx2, hz_abs]
          · change max (|pt 0|) (|pt 1|) = 1
            rw [hx0, abs_neg, abs_one, max_eq_left hx1]
      · rintro x ⟨hxC, hMax, hx2⟩
        rcases abs_le.mp (hxC 0) with ⟨hx0a, hx0b⟩
        rcases abs_le.mp (hxC 1) with ⟨hx1a, hx1b⟩
        rcases max_eq_iff.mp hMax with ⟨h0_eq, _⟩ | ⟨h1_eq, _⟩
        · rcases eq_or_eq_neg_of_abs_eq h0_eq with hx0 | hx0
          · refine ⟨mapEdgeZ ((1, -1, z), (1, 1, z)), by simp,
              (1 - x 1) / 2, (1 + x 1) / 2, by linarith, by linarith, by ring, ?_⟩
            apply hExtR3 <;> simp [mapEdgeZ, z3ToR3, hMk0, hMk1, hMk2, hx0, hx2] <;> ring
          · refine ⟨mapEdgeZ ((-1, 1, z), (-1, -1, z)), by simp,
              (1 + x 1) / 2, (1 - x 1) / 2, by linarith, by linarith, by ring, ?_⟩
            apply hExtR3 <;> simp [mapEdgeZ, z3ToR3, hMk0, hMk1, hMk2, hx0, hx2] <;> ring
        · rcases eq_or_eq_neg_of_abs_eq h1_eq with hx1 | hx1
          · refine ⟨mapEdgeZ ((1, 1, z), (-1, 1, z)), by simp,
              (1 + x 0) / 2, (1 - x 0) / 2, by linarith, by linarith, by ring, ?_⟩
            apply hExtR3 <;> simp [mapEdgeZ, z3ToR3, hMk0, hMk1, hMk2, hx1, hx2] <;> ring
          · refine ⟨mapEdgeZ ((-1, -1, z), (1, -1, z)), by simp,
              (1 - x 0) / 2, (1 + x 0) / 2, by linarith, by linarith, by ring, ?_⟩
            apply hExtR3 <;> simp [mapEdgeZ, z3ToR3, hMk0, hMk1, hMk2, hx1, hx2] <;> ring

    have hBdry_top₀ : annBdryCarrier T_top₀ =
        {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ x 2 = 1} := by
      simpa using hCapBdryCarrier 1 (Or.inl rfl) T_top₀ hBE_top
    have hBdry_bot₀ : annBdryCarrier T_bot₀ =
        {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ x 2 = -1} := by
      simpa using hCapBdryCarrier (-1) (Or.inr rfl) T_bot₀ hBE_bot

    have hBdry_rim₀ : annBdryCarrier T_rim₀ = annBdryCarrier T_top₀ ∪ annBdryCarrier T_bot₀ := by
      apply Set.Subset.antisymm
      · rintro y ⟨e, he, hye⟩
        rw [hBE_rim] at he
        simp only [rimBdryList, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · right; exact ⟨_, by rw [hBE_bot]; simp [capBdryList], hye⟩
        · left
          refine ⟨mapEdgeZ ((-1, -1, 1), (1, -1, 1)), by rw [hBE_top]; simp [capBdryList], ?_⟩
          dsimp [mapEdgeZ] at hye ⊢; rwa [segment_symm]
        · right; exact ⟨_, by rw [hBE_bot]; simp [capBdryList], hye⟩
        · left
          refine ⟨mapEdgeZ ((1, -1, 1), (1, 1, 1)), by rw [hBE_top]; simp [capBdryList], ?_⟩
          dsimp [mapEdgeZ] at hye ⊢; rwa [segment_symm]
        · right; exact ⟨_, by rw [hBE_bot]; simp [capBdryList], hye⟩
        · left
          refine ⟨mapEdgeZ ((1, 1, 1), (-1, 1, 1)), by rw [hBE_top]; simp [capBdryList], ?_⟩
          dsimp [mapEdgeZ] at hye ⊢; rwa [segment_symm]
        · right; exact ⟨_, by rw [hBE_bot]; simp [capBdryList], hye⟩
        · left
          refine ⟨mapEdgeZ ((-1, 1, 1), (-1, -1, 1)), by rw [hBE_top]; simp [capBdryList], ?_⟩
          dsimp [mapEdgeZ] at hye ⊢; rwa [segment_symm]
      · rintro y (⟨e, he, hye⟩ | ⟨e, he, hye⟩)
        · rw [hBE_top] at he
          simp only [capBdryList, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl
          · refine ⟨mapEdgeZ ((1, -1, 1), (-1, -1, 1)), by rw [hBE_rim]; simp [rimBdryList], ?_⟩
            dsimp [mapEdgeZ] at hye ⊢; rwa [segment_symm]
          · refine ⟨mapEdgeZ ((1, 1, 1), (1, -1, 1)), by rw [hBE_rim]; simp [rimBdryList], ?_⟩
            dsimp [mapEdgeZ] at hye ⊢; rwa [segment_symm]
          · refine ⟨mapEdgeZ ((-1, 1, 1), (1, 1, 1)), by rw [hBE_rim]; simp [rimBdryList], ?_⟩
            dsimp [mapEdgeZ] at hye ⊢; rwa [segment_symm]
          · refine ⟨mapEdgeZ ((-1, -1, 1), (-1, 1, 1)), by rw [hBE_rim]; simp [rimBdryList], ?_⟩
            dsimp [mapEdgeZ] at hye ⊢; rwa [segment_symm]
        · rw [hBE_bot] at he
          simp only [capBdryList, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl <;>
            exact ⟨_, by rw [hBE_rim]; simp [rimBdryList], hye⟩
    exact ⟨T_top₀, T_rim₀, T_bot₀, hNe_top₀, hNe_bot₀, hOri_top₀, hOri_rim₀, hOri_bot₀,
      hPre_top₀, hPre_bot₀, hCar_top₀, hCar_bot₀, hCar_rim₀,
      hBdry_top₀, hBdry_bot₀, hBdry_rim₀, hChi_top₀, hChi_bot₀⟩

  obtain ⟨T_top₀, T_rim₀, T_bot₀, hNe_top₀, hNe_bot₀, hOri_top₀, hOri_rim₀, hOri_bot₀,
    hPre_top₀, hPre_bot₀, hCar_top₀, hCar_bot₀, hCar_rim₀,
    hBdry_top₀, hBdry_bot₀, hBdry_rim₀, hChi_top₀, hChi_bot₀⟩ := hPart1
  clear hInterOriginSep hNotCollinearOfCross

  
  
  
  have hPart2 : ∃ (Λ_rim : R3 → R3) (planes_Λ : List (R3 × ℝ)),
      Set.BijOn Λ_rim {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1}
        (planarFrame 0 1 2) ∧
      Λ_rim '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ |x 2| = 1} =
        planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 ∧
      (∀ C : Set R3, C ⊆ closedCube3 1 →
        (∀ p ∈ planes_Λ,
          (∀ y ∈ C, inner ℝ p.1 y ≤ p.2) ∨ (∀ y ∈ C, p.2 ≤ inner ℝ p.1 y)) →
        ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Λ_rim B C) := by
    let phi_fl : ℝ → ℝ → ℝ := fun δ t => t + max (-δ) (min δ t)
    let psi_fl : ℝ → ℝ → ℝ := fun δ w => w - max (-δ) (min δ (w / 2))
    let Λ_rim : R3 → R3 := fun x =>
      BraidClosure.mkR3 (2 + phi_fl ((x 2 + 1) / 2) (x 0)) 0 (phi_fl ((x 2 + 1) / 2) (x 1))
    let Λ_rim_inv : R3 → R3 := fun u =>
      let s := max (|u 0 - 2|) (|u 2|)
      BraidClosure.mkR3 (psi_fl (s - 1) (u 0 - 2)) (psi_fl (s - 1) (u 2)) (2 * s - 3)
    let planes_Λ : List (R3 × ℝ) :=
      [(BraidClosure.mkR3 2 0 (-1), 1),
       (BraidClosure.mkR3 2 0 1, -1),
       (BraidClosure.mkR3 0 2 (-1), 1),
       (BraidClosure.mkR3 0 2 1, -1)]

    have hPhi_lo : ∀ {δ t : ℝ}, 0 ≤ δ → t ≤ -δ → phi_fl δ t = t - δ := by
      intro δ t hδ ht
      dsimp [phi_fl]
      rw [min_eq_right (by linarith), max_eq_left ht]
      ring
    have hPhi_mid : ∀ {δ t : ℝ}, -δ ≤ t → t ≤ δ → phi_fl δ t = 2 * t := by
      intro δ t ht1 ht2
      dsimp [phi_fl]
      rw [min_eq_right ht2, max_eq_right ht1]
      ring
    have hPhi_hi : ∀ {δ t : ℝ}, 0 ≤ δ → δ ≤ t → phi_fl δ t = t + δ := by
      intro δ t hδ ht
      dsimp [phi_fl]
      rw [min_eq_left ht, max_eq_right (by linarith)]
    have hPhi_strictMono : ∀ δ : ℝ, StrictMono (phi_fl δ) := by
      intro δ t₁ t₂ hlt
      dsimp [phi_fl]
      exact add_lt_add_of_lt_of_le hlt
        (max_le_max_left (-δ) (min_le_min_left δ (le_of_lt hlt)))
    have hPsi_phi : ∀ {δ : ℝ}, 0 ≤ δ → ∀ t : ℝ, psi_fl δ (phi_fl δ t) = t := by
      intro δ hδ t
      rcases le_total t (-δ) with ht1 | ht1
      · rw [hPhi_lo hδ ht1]
        dsimp [psi_fl]
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rcases le_total t δ with ht2 | ht2
        · rw [hPhi_mid ht1 ht2]
          dsimp [psi_fl]
          have hdiv : 2 * t / 2 = t := by ring
          rw [hdiv, min_eq_right ht2, max_eq_right ht1]
          ring
        · rw [hPhi_hi hδ ht2]
          dsimp [psi_fl]
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          ring
    have hPhi_psi : ∀ {δ : ℝ}, 0 ≤ δ → ∀ w : ℝ, phi_fl δ (psi_fl δ w) = w := by
      intro δ hδ w
      rcases le_total w (-2 * δ) with hw1 | hw1
      · have hpsi : psi_fl δ w = w + δ := by
          dsimp [psi_fl]
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          ring
        rw [hpsi, hPhi_lo hδ (by linarith)]
        ring
      · rcases le_total w (2 * δ) with hw2 | hw2
        · have hpsi : psi_fl δ w = w / 2 := by
            dsimp [psi_fl]
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
            ring
          rw [hpsi, hPhi_mid (by linarith) (by linarith)]
          ring
        · have hpsi : psi_fl δ w = w - δ := by
            dsimp [psi_fl]
            rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          rw [hpsi, hPhi_hi hδ (by linarith)]
          ring
    have hPhi_odd : ∀ {δ : ℝ}, 0 ≤ δ → ∀ t : ℝ, phi_fl δ (-t) = -phi_fl δ t := by
      intro δ hδ t
      rcases le_total t (-δ) with ht1 | ht1
      · rw [hPhi_lo hδ ht1, hPhi_hi hδ (by linarith)]; ring
      · rcases le_total t δ with ht2 | ht2
        · rw [hPhi_mid ht1 ht2, hPhi_mid (by linarith) (by linarith)]; ring
        · rw [hPhi_hi hδ ht2, hPhi_lo hδ (by linarith)]; ring
    have hPhi_abs : ∀ {δ : ℝ}, 0 ≤ δ → ∀ t : ℝ, |phi_fl δ t| = phi_fl δ |t| := by
      intro δ hδ t
      have h0 : phi_fl δ 0 = 0 := by rw [hPhi_mid (by linarith) hδ]; ring
      rcases le_or_gt 0 t with ht | ht
      · have hnonneg : 0 ≤ phi_fl δ t := by
          rw [← h0]; exact (hPhi_strictMono δ).monotone ht
        rw [abs_of_nonneg ht, abs_of_nonneg hnonneg]
      · have hnt : 0 ≤ -t := by linarith
        have hnonneg : 0 ≤ phi_fl δ (-t) := by
          rw [← h0]; exact (hPhi_strictMono δ).monotone hnt
        have heq : phi_fl δ t = -phi_fl δ (-t) := by
          have := hPhi_odd hδ (-t)
          rw [neg_neg] at this
          linarith
        rw [abs_of_neg ht, heq, abs_neg, abs_of_nonneg hnonneg]
    have hPsi_abs : ∀ {δ : ℝ}, 0 ≤ δ → ∀ w : ℝ, |psi_fl δ w| = psi_fl δ |w| := by
      intro δ hδ w
      apply (hPhi_strictMono δ).injective
      rw [← hPhi_abs hδ, hPhi_psi hδ, hPhi_psi hδ]
    have hPhi_max : ∀ (δ a b : ℝ), phi_fl δ (max a b) = max (phi_fl δ a) (phi_fl δ b) :=
      fun δ a b => (hPhi_strictMono δ).monotone.map_max
    have hPsi_max : ∀ {δ : ℝ}, 0 ≤ δ → ∀ a b : ℝ,
        psi_fl δ (max a b) = max (psi_fl δ a) (psi_fl δ b) := by
      intro δ hδ a b
      apply (hPhi_strictMono δ).injective
      rw [hPhi_psi hδ, hPhi_max, hPhi_psi hδ, hPhi_psi hδ]

    let R_rim : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1}
    have hΛ_norm_on_rim : ∀ x ∈ R_rim,
        max (|(Λ_rim x) 0 - 2|) (|(Λ_rim x) 2|) = (3 + x 2) / 2 ∧ (Λ_rim x) 1 = 0 := by
      rintro x ⟨hxC, hxMax⟩
      rcases abs_le.mp (hxC 2) with ⟨hx2a, hx2b⟩
      let δ : ℝ := (x 2 + 1) / 2
      have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
      have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
      refine ⟨?_, hMk1 _ _ _⟩
      dsimp [Λ_rim]
      rw [hMk0, hMk2, add_sub_cancel_left, hPhi_abs hδ0, hPhi_abs hδ0, ← hPhi_max,
        hxMax, hPhi_hi hδ0 hδ1]
      ring

    have hMaps_Λ : Set.MapsTo Λ_rim R_rim (planarFrame 0 1 2) := by
      intro x hx
      obtain ⟨hNorm, hY⟩ := hΛ_norm_on_rim x hx
      rcases abs_le.mp (hx.1 2) with ⟨hx2a, hx2b⟩
      dsimp [planarFrame]
      rw [hNorm, hY]
      exact ⟨by linarith, by linarith, rfl⟩

    have hLeft_Λ : Set.LeftInvOn Λ_rim_inv Λ_rim R_rim := by
      intro x hx
      obtain ⟨hNorm, _⟩ := hΛ_norm_on_rim x hx
      rcases abs_le.mp (hx.1 2) with ⟨hx2a, _⟩
      have hδ0 : 0 ≤ (x 2 + 1) / 2 := by linarith
      dsimp [Λ_rim_inv]
      rw [hNorm]
      have hs1 : (3 + x 2) / 2 - 1 = (x 2 + 1) / 2 := by ring
      have hs2 : 2 * ((3 + x 2) / 2) - 3 = x 2 := by ring
      rw [hs1, hs2]
      apply hExtR3
      · rw [hMk0]; dsimp [Λ_rim]; rw [hMk0, add_sub_cancel_left, hPsi_phi hδ0]
      · rw [hMk1]; dsimp [Λ_rim]; rw [hMk2, hPsi_phi hδ0]
      · rw [hMk2]

    have hMaps_Λinv : Set.MapsTo Λ_rim_inv (planarFrame 0 1 2) R_rim := by
      rintro u ⟨hs1, hs2, _⟩
      let s : ℝ := max (|u 0 - 2|) (|u 2|)
      have hs_lo : 1 ≤ s := hs1
      have hs_hi : s ≤ 2 := hs2
      have hδ0 : 0 ≤ s - 1 := by linarith
      have hδ1 : s - 1 ≤ 1 := by linarith
      have hMaxX : max (|(Λ_rim_inv u) 0|) (|(Λ_rim_inv u) 1|) = 1 := by
        dsimp [Λ_rim_inv]
        rw [hMk0, hMk1]
        change max (|psi_fl (s - 1) (u 0 - 2)|) (|psi_fl (s - 1) (u 2)|) = 1
        rw [hPsi_abs hδ0, hPsi_abs hδ0, ← hPsi_max hδ0]
        change psi_fl (s - 1) s = 1
        have hs_eq : s = phi_fl (s - 1) 1 := by rw [hPhi_hi hδ0 hδ1]; ring
        calc psi_fl (s - 1) s = psi_fl (s - 1) (phi_fl (s - 1) 1) :=
              congrArg (psi_fl (s - 1)) hs_eq
          _ = 1 := hPsi_phi hδ0 1
      refine ⟨?_, hMaxX⟩
      intro i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]
        exact le_trans (le_max_left _ _) (le_of_eq hMaxX)
      · simp only [Fin.mk_one, Fin.isValue]
        exact le_trans (le_max_right _ _) (le_of_eq hMaxX)
      · simp only [Fin.reduceFinMk, Fin.isValue, Λ_rim_inv, hMk2]
        change |2 * s - 3| ≤ 1
        exact abs_le.mpr ⟨by linarith, by linarith⟩

    have hRight_Λ : Set.RightInvOn Λ_rim_inv Λ_rim (planarFrame 0 1 2) := by
      rintro u ⟨hs1, _, hu1⟩
      let s : ℝ := max (|u 0 - 2|) (|u 2|)
      have hδ0 : 0 ≤ s - 1 := by dsimp [s]; linarith
      have hx2_δ : ((Λ_rim_inv u) 2 + 1) / 2 = s - 1 := by
        dsimp [Λ_rim_inv, s]; rw [hMk2]; ring
      apply hExtR3
      · dsimp [Λ_rim]; rw [hMk0, hx2_δ]; dsimp [Λ_rim_inv]; rw [hMk0]
        change 2 + phi_fl (s - 1) (psi_fl (s - 1) (u 0 - 2)) = u 0
        rw [hPhi_psi hδ0]; ring
      · dsimp [Λ_rim]; rw [hMk1, hu1]
      · dsimp [Λ_rim]; rw [hMk2, hx2_δ]; dsimp [Λ_rim_inv]; rw [hMk1]
        change phi_fl (s - 1) (psi_fl (s - 1) (u 2)) = u 2
        exact hPhi_psi hδ0 (u 2)

    have hBij_Λ : Set.BijOn Λ_rim R_rim (planarFrame 0 1 2) :=
      Set.BijOn.mk hMaps_Λ hLeft_Λ.injOn (hRight_Λ.surjOn hMaps_Λinv)

    have hBdry_Λ : Λ_rim '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ |x 2| = 1} =
        planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, ⟨hxC, hxMax, hx2_abs⟩, rfl⟩
        obtain ⟨hNorm, hY⟩ := hΛ_norm_on_rim x ⟨hxC, hxMax⟩
        rcases eq_or_eq_neg_of_abs_eq hx2_abs with hx2 | hx2
        · right; exact ⟨by rw [hNorm, hx2]; norm_num, hY⟩
        · left; exact ⟨by rw [hNorm, hx2]; norm_num, hY⟩
      · intro u hu
        have huFrame : u ∈ planarFrame 0 1 2 := by
          rcases hu with ⟨hs, hu1⟩ | ⟨hs, hu1⟩
          · exact ⟨by linarith, by linarith, hu1⟩
          · exact ⟨by linarith, by linarith, hu1⟩
        refine ⟨Λ_rim_inv u, ?_, hRight_Λ huFrame⟩
        have hxRim := hMaps_Λinv huFrame
        refine ⟨hxRim.1, hxRim.2, ?_⟩
        dsimp [Λ_rim_inv]; rw [hMk2]
        rcases hu with ⟨hs, _⟩ | ⟨hs, _⟩
        · rw [hs]; norm_num
        · rw [hs]; norm_num

    have hFlareAff1D : ∀ (C : Set R3), C ⊆ closedCube3 1 → ∀ i : Fin 3,
        ((∀ y ∈ C, 2 * y i - y 2 ≤ 1) ∨ (∀ y ∈ C, 1 ≤ 2 * y i - y 2)) →
        ((∀ y ∈ C, 2 * y i + y 2 ≤ -1) ∨ (∀ y ∈ C, -1 ≤ 2 * y i + y 2)) →
        ∃ a b c : ℝ, ∀ y ∈ C, phi_fl ((y 2 + 1) / 2) (y i) = a * y i + b * y 2 + c := by
      intro C hC i hP1 hP2
      rcases hP1 with h1_le | h1_ge
      · rcases hP2 with h2_le | h2_ge
        · refine ⟨1, -(1 / 2), -(1 / 2), ?_⟩
          intro y hy
          rcases abs_le.mp (hC hy 2) with ⟨hy2a, _⟩
          have hle := h2_le y hy
          rw [hPhi_lo (by linarith) (by linarith)]; ring
        · refine ⟨2, 0, 0, ?_⟩
          intro y hy
          have hle := h1_le y hy
          have hge := h2_ge y hy
          rw [hPhi_mid (by linarith) (by linarith)]; ring
      · refine ⟨1, 1 / 2, 1 / 2, ?_⟩
        intro y hy
        rcases abs_le.mp (hC hy 2) with ⟨hy2a, _⟩
        have hge := h1_ge y hy
        rw [hPhi_hi (by linarith) (by linarith)]; ring

    have hAff_Λ_set : ∀ C : Set R3, C ⊆ closedCube3 1 →
        (∀ p ∈ planes_Λ,
          (∀ y ∈ C, inner ℝ p.1 y ≤ p.2) ∨ (∀ y ∈ C, p.2 ≤ inner ℝ p.1 y)) →
        ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Λ_rim B C := by
      intro C hC hSign
      have hP0p := hSign (BraidClosure.mkR3 2 0 (-1), 1) (by simp [planes_Λ])
      have hP0m := hSign (BraidClosure.mkR3 2 0 1, -1) (by simp [planes_Λ])
      have hP1p := hSign (BraidClosure.mkR3 0 2 (-1), 1) (by simp [planes_Λ])
      have hP1m := hSign (BraidClosure.mkR3 0 2 1, -1) (by simp [planes_Λ])
      have hS0p : (∀ y ∈ C, 2 * y 0 - y 2 ≤ 1) ∨ (∀ y ∈ C, 1 ≤ 2 * y 0 - y 2) := by
        rcases hP0p with h | h
        · left; intro y hy; have := h y hy; rw [hInnerMk] at this; linarith
        · right; intro y hy; have := h y hy; rw [hInnerMk] at this; linarith
      have hS0m : (∀ y ∈ C, 2 * y 0 + y 2 ≤ -1) ∨ (∀ y ∈ C, -1 ≤ 2 * y 0 + y 2) := by
        rcases hP0m with h | h
        · left; intro y hy; have := h y hy; rw [hInnerMk] at this; linarith
        · right; intro y hy; have := h y hy; rw [hInnerMk] at this; linarith
      have hS1p : (∀ y ∈ C, 2 * y 1 - y 2 ≤ 1) ∨ (∀ y ∈ C, 1 ≤ 2 * y 1 - y 2) := by
        rcases hP1p with h | h
        · left; intro y hy; have := h y hy; rw [hInnerMk] at this; linarith
        · right; intro y hy; have := h y hy; rw [hInnerMk] at this; linarith
      have hS1m : (∀ y ∈ C, 2 * y 1 + y 2 ≤ -1) ∨ (∀ y ∈ C, -1 ≤ 2 * y 1 + y 2) := by
        rcases hP1m with h | h
        · left; intro y hy; have := h y hy; rw [hInnerMk] at this; linarith
        · right; intro y hy; have := h y hy; rw [hInnerMk] at this; linarith
      obtain ⟨a₀, b₀, c₀, hEq0⟩ := hFlareAff1D C hC 0 hS0p hS0m
      obtain ⟨a₁, b₁, c₁, hEq1⟩ := hFlareAff1D C hC 1 hS1p hS1m
      let L : R3 →ₗ[ℝ] R3 := {
        toFun := fun y => BraidClosure.mkR3 (a₀ * y 0 + b₀ * y 2) 0 (a₁ * y 1 + b₁ * y 2)
        map_add' := fun x y => by
          apply hExtR3 <;> simp [hMk0, hMk1, hMk2] <;> ring
        map_smul' := fun r x => by
          apply hExtR3 <;> simp [hMk0, hMk1, hMk2] <;> ring
      }
      let B : R3 →ᵃ[ℝ] R3 := L.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 (2 + c₀) 0 c₁)
      refine ⟨B, ?_⟩
      intro y hy
      apply hExtR3
      · dsimp [Λ_rim, B, L]; rw [hMk0, hEq0 y hy, hMk0, hMk0]; ring
      · dsimp [Λ_rim, B, L]; rw [hMk1, hMk1, hMk1]; ring
      · dsimp [Λ_rim, B, L]; rw [hMk2, hEq1 y hy, hMk2, hMk2]
    exact ⟨Λ_rim, planes_Λ, hBij_Λ, hBdry_Λ, hAff_Λ_set⟩

  obtain ⟨Λ_rim, planes_Λ, hBij_Λ, hBdry_Λ, hAff_Λ_set⟩ := hPart2
  let R_rim : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1}

  
  
  
  have hHalfspaceCentroid : ∀ (τ : AnnTri3) (w : R3) (b : ℝ),
      ((∀ y ∈ annTriSet τ, inner ℝ w y ≤ b) ∨ (∀ y ∈ annTriSet τ, b ≤ inner ℝ w y)) →
      inner ℝ w (triCentroid τ) ≤ b →
      ∀ y ∈ annTriSet τ, inner ℝ w y ≤ b := by
    intro τ w b hSign hCent
    rcases hSign with hle | hge
    · exact hle
    · have h0 : b ≤ inner ℝ w τ.1 := hge τ.1 (subset_convexHull ℝ _ (by simp))
      have h1 : b ≤ inner ℝ w τ.2.1 := hge τ.2.1 (subset_convexHull ℝ _ (by simp))
      have h2 : b ≤ inner ℝ w τ.2.2 := hge τ.2.2 (subset_convexHull ℝ _ (by simp))
      dsimp [triCentroid] at hCent
      rw [inner_smul_right, inner_add_right, inner_add_right] at hCent
      have hv0 : inner ℝ w τ.1 ≤ b := by linarith
      have hv1 : inner ℝ w τ.2.1 ≤ b := by linarith
      have hv2 : inner ℝ w τ.2.2 ≤ b := by linarith
      refine convexHull_min ?_ (hConvHalfLe w b)
      rintro y (rfl | rfl | rfl)
      · exact hv0
      · exact hv1
      · exact hv2

  let triHalfspaces : AnnTri3 → List (R3 × ℝ) := fun t =>
    let q₀ := t.1
    let u := t.2.1 - q₀
    let v := t.2.2 - q₀
    let n := crossR3 u v
    let D := inner ℝ n n
    let w₁ := crossR3 v n
    let w₂ := crossR3 n u
    [(n, inner ℝ n q₀),
     (-n, inner ℝ (-n) q₀),
     (-w₁, inner ℝ (-w₁) q₀),
     (-w₂, inner ℝ (-w₂) q₀),
     (w₁ + w₂, inner ℝ (w₁ + w₂) q₀ + D)]

  have hTriHalfspacesIff : ∀ t : AnnTri3,
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      ∀ z : R3, z ∈ annTriSet t ↔ ∀ p ∈ triHalfspaces t, inner ℝ p.1 z ≤ p.2 := by
    rintro ⟨q₀, q₁, q₂⟩ hNonCol z
    let u := q₁ - q₀
    let v := q₂ - q₀
    let n := crossR3 u v
    let D := inner ℝ n n
    let w₁ := crossR3 v n
    let w₂ := crossR3 n u
    have hTH : triHalfspaces (q₀, q₁, q₂) =
        [(n, inner ℝ n q₀),
         (-n, inner ℝ (-n) q₀),
         (-w₁, inner ℝ (-w₁) q₀),
         (-w₂, inner ℝ (-w₂) q₀),
         (w₁ + w₂, inner ℝ (w₁ + w₂) q₀ + D)] := rfl
    have hSq3Zero : ∀ a b c : ℝ, a * a + b * b + c * c ≤ 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
      intro a b c hle
      have ha := mul_self_nonneg a
      have hb := mul_self_nonneg b
      have hc := mul_self_nonneg c
      have ha0 : a * a = 0 := le_antisymm (by linarith) ha
      have hb0 : b * b = 0 := le_antisymm (by linarith) hb
      have hc0 : c * c = 0 := le_antisymm (by linarith) hc
      exact ⟨mul_self_eq_zero.mp ha0, mul_self_eq_zero.mp hb0, mul_self_eq_zero.mp hc0⟩
    have hD_pos : 0 < D := by
      have hD_eq : D = n 0 * n 0 + n 1 * n 1 + n 2 * n 2 := hInner n n
      have hD_nonneg : 0 ≤ D := by
        rw [hD_eq]
        exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
      rcases lt_or_eq_of_le hD_nonneg with hpos | hzero
      · exact hpos
      · exfalso
        have hn_le : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 ≤ 0 := by linarith
        obtain ⟨hn0, hn1, hn2⟩ := hSq3Zero (n 0) (n 1) (n 2) hn_le
        let U : ℝ := u 0 * u 0 + u 1 * u 1 + u 2 * u 2
        have hU_nonneg : 0 ≤ U :=
          add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
        rcases lt_or_eq_of_le hU_nonneg with hU_pos | hU_zero
        · have hU_ne : U ≠ 0 := ne_of_gt hU_pos
          let c : ℝ := (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) / U
          have hid0 : U * v 0 - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 0 =
              u 2 * n 1 - u 1 * n 2 := by
            dsimp [U, n]; rw [crossR3, hMk1, hMk2]; ring
          have hid1 : U * v 1 - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 1 =
              u 0 * n 2 - u 2 * n 0 := by
            dsimp [U, n]; rw [crossR3, hMk2, hMk0]; ring
          have hid2 : U * v 2 - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 2 =
              u 1 * n 0 - u 0 * n 1 := by
            dsimp [U, n]; rw [crossR3, hMk0, hMk1]; ring
          rw [hn1, hn2] at hid0
          rw [hn2, hn0] at hid1
          rw [hn0, hn1] at hid2
          have hv_eq : v = c • u := by
            apply hExtR3
            · dsimp [c]; rw [div_mul_eq_mul_div, eq_div_iff hU_ne]; linarith
            · dsimp [c]; rw [div_mul_eq_mul_div, eq_div_iff hU_ne]; linarith
            · dsimp [c]; rw [div_mul_eq_mul_div, eq_div_iff hU_ne]; linarith
          apply hNonCol
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨q₀, u, ?_⟩
          rintro p (hp | hp | hp)
          · rw [hp]; exact ⟨0, by simp⟩
          · rw [hp]; refine ⟨1, ?_⟩
            change q₁ = (1 : ℝ) • u + q₀
            rw [one_smul]; dsimp [u]; exact (sub_add_cancel q₁ q₀).symm
          · rw [hp]; refine ⟨c, ?_⟩
            change q₂ = c • u + q₀
            rw [← hv_eq]; dsimp [v]; exact (sub_add_cancel q₂ q₀).symm
        · have hu_le : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 ≤ 0 := by
            dsimp [U] at hU_zero; linarith
          obtain ⟨hu0, hu1, hu2⟩ := hSq3Zero (u 0) (u 1) (u 2) hu_le
          have hu_eq : u = 0 := hExtR3 hu0 hu1 hu2
          have hq1_eq : q₁ = q₀ := sub_eq_zero.mp hu_eq
          apply hNonCol
          have hSetEq : ({q₀, q₁, q₂} : Set R3) = {q₀, q₂} := by
            rw [hq1_eq]; ext y; simp
          change ¬ Collinear ℝ ({q₀, q₁, q₂} : Set R3) at hNonCol
          rw [hSetEq]
          exact collinear_pair ℝ q₀ q₂
    have hnu : inner ℝ n u = 0 := by
      dsimp [n]; rw [crossR3, hInnerMk]; ring
    have hnv : inner ℝ n v = 0 := by
      dsimp [n]; rw [crossR3, hInnerMk]; ring
    have hw1u : inner ℝ w₁ u = D := by
      dsimp [w₁, D, n]; rw [crossR3, crossR3, hInnerMk, hInnerMk, hMk0, hMk1, hMk2]; ring
    have hw1v : inner ℝ w₁ v = 0 := by
      dsimp [w₁, n]; rw [crossR3, crossR3, hInnerMk, hMk0, hMk1, hMk2]; ring
    have hw2u : inner ℝ w₂ u = 0 := by
      dsimp [w₂, n]; rw [crossR3, crossR3, hInnerMk, hMk0, hMk1, hMk2]; ring
    have hw2v : inner ℝ w₂ v = D := by
      dsimp [w₂, D, n]; rw [crossR3, crossR3, hInnerMk, hInnerMk, hMk0, hMk1, hMk2]; ring
    constructor
    · intro hz p hp
      refine convexHull_min ?_ (hConvHalfLe p.1 p.2) hz
      have hq1 : q₁ = q₀ + u := by dsimp [u]; abel
      have hq2 : q₂ = q₀ + v := by dsimp [v]; abel
      rw [hTH] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rintro y (hy | hy | hy)
      · rw [hy]
        change inner ℝ p.1 q₀ ≤ p.2
        rcases hp with rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only; linarith)
      · rw [hy]
        change inner ℝ p.1 q₁ ≤ p.2
        rw [hq1]
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · dsimp only; rw [inner_add_right, hnu]; linarith
        · dsimp only; rw [inner_add_right, inner_neg_left, inner_neg_left, hnu]; linarith
        · dsimp only; rw [inner_add_right, inner_neg_left, inner_neg_left, hw1u]; linarith
        · dsimp only; rw [inner_add_right, inner_neg_left, inner_neg_left, hw2u]; linarith
        · dsimp only; simp only [inner_add_right, inner_add_left, hw1u, hw2u]; linarith
      · rw [hy]
        change inner ℝ p.1 q₂ ≤ p.2
        rw [hq2]
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · dsimp only; rw [inner_add_right, hnv]; linarith
        · dsimp only; rw [inner_add_right, inner_neg_left, inner_neg_left, hnv]; linarith
        · dsimp only; rw [inner_add_right, inner_neg_left, inner_neg_left, hw1v]; linarith
        · dsimp only; rw [inner_add_right, inner_neg_left, inner_neg_left, hw2v]; linarith
        · dsimp only; simp only [inner_add_right, inner_add_left, hw1v, hw2v]; linarith
    · intro hz
      rw [hTH] at hz
      let x : R3 := z - q₀
      have hI1 := hz (n, inner ℝ n q₀) (by simp)
      have hI2 := hz (-n, inner ℝ (-n) q₀) (by simp)
      have hI3 := hz (-w₁, inner ℝ (-w₁) q₀) (by simp)
      have hI4 := hz (-w₂, inner ℝ (-w₂) q₀) (by simp)
      have hI5 := hz (w₁ + w₂, inner ℝ (w₁ + w₂) q₀ + D) (by simp)
      dsimp only at hI1 hI2 hI3 hI4 hI5
      have hnx : inner ℝ n x = 0 := by
        dsimp [x]
        rw [inner_sub_right]
        rw [inner_neg_left, inner_neg_left] at hI2
        linarith
      have hw1x : 0 ≤ inner ℝ w₁ x := by
        dsimp [x]
        rw [inner_sub_right]
        rw [inner_neg_left, inner_neg_left] at hI3
        linarith
      have hw2x : 0 ≤ inner ℝ w₂ x := by
        dsimp [x]
        rw [inner_sub_right]
        rw [inner_neg_left, inner_neg_left] at hI4
        linarith
      have hw12x : inner ℝ w₁ x + inner ℝ w₂ x ≤ D := by
        dsimp [x]
        rw [inner_sub_right, inner_sub_right]
        rw [inner_add_left, inner_add_left] at hI5
        linarith
      have hPoly0 : D * x 0 = inner ℝ w₁ x * u 0 + inner ℝ w₂ x * v 0 + inner ℝ n x * n 0 := by
        dsimp [D, w₁, w₂, n]
        rw [crossR3, crossR3, crossR3, hInnerMk, hInnerMk, hInnerMk, hInnerMk,
          hMk0, hMk1, hMk2]
        ring
      have hPoly1 : D * x 1 = inner ℝ w₁ x * u 1 + inner ℝ w₂ x * v 1 + inner ℝ n x * n 1 := by
        dsimp [D, w₁, w₂, n]
        rw [crossR3, crossR3, crossR3, hInnerMk, hInnerMk, hInnerMk, hInnerMk,
          hMk0, hMk1, hMk2]
        ring
      have hPoly2 : D * x 2 = inner ℝ w₁ x * u 2 + inner ℝ w₂ x * v 2 + inner ℝ n x * n 2 := by
        dsimp [D, w₁, w₂, n]
        rw [crossR3, crossR3, crossR3, hInnerMk, hInnerMk, hInnerMk, hInnerMk,
          hMk0, hMk1, hMk2]
        ring
      rw [hnx, zero_mul, add_zero] at hPoly0 hPoly1 hPoly2
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      let lam₁ : ℝ := inner ℝ w₁ x / D
      let lam₂ : ℝ := inner ℝ w₂ x / D
      let lam₀ : ℝ := 1 - lam₁ - lam₂
      have hlam1 : 0 ≤ lam₁ := div_nonneg hw1x (le_of_lt hD_pos)
      have hlam2 : 0 ≤ lam₂ := div_nonneg hw2x (le_of_lt hD_pos)
      have hlam0 : 0 ≤ lam₀ := by
        dsimp [lam₀, lam₁, lam₂]
        have hsum_le : (inner ℝ w₁ x + inner ℝ w₂ x) / D ≤ 1 :=
          (div_le_one hD_pos).mpr hw12x
        rw [add_div] at hsum_le
        linarith
      rw [hMemTriIff]
      refine ⟨lam₀, lam₁, lam₂, hlam0, hlam1, hlam2, by dsimp [lam₀]; ring, ?_⟩
      apply hExtR3
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [lam₀, lam₁, lam₂]
        dsimp [x, u, v] at hPoly0 ⊢
        field_simp [hD_ne]
        linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [lam₀, lam₁, lam₂]
        dsimp [x, u, v] at hPoly1 ⊢
        field_simp [hD_ne]
        linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [lam₀, lam₁, lam₂]
        dsimp [x, u, v] at hPoly2 ⊢
        field_simp [hD_ne]
        linarith

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let pullbackPlane : (R3 →ᵃ[ℝ] R3) → (R3 × ℝ) → (R3 × ℝ) := fun A p =>
    (BraidClosure.mkR3
       (inner ℝ p.1 (A.linear e₀))
       (inner ℝ p.1 (A.linear e₁))
       (inner ℝ p.1 (A.linear e₂)),
     p.2 - inner ℝ p.1 (A 0))

  have hPullbackEval : ∀ (A : R3 →ᵃ[ℝ] R3) (p : R3 × ℝ) (y : R3),
      inner ℝ (pullbackPlane A p).1 y = inner ℝ p.1 (A y) - inner ℝ p.1 (A 0) := by
    intro A p y
    have hy_basis : y = y 0 • e₀ + y 1 • e₁ + y 2 • e₂ := by
      apply hExtR3 <;> simp [e₀, e₁, e₂, hMk0, hMk1, hMk2]
    have hAy : A y = A.linear y + A 0 := by
      have hm := A.map_vadd 0 y
      simpa using hm
    have hLy : A.linear y = y 0 • A.linear e₀ + y 1 • A.linear e₁ + y 2 • A.linear e₂ := by
      conv_lhs => rw [hy_basis]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
    dsimp [pullbackPlane]
    rw [hInnerMk, hAy, hLy, inner_add_right, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right]
    ring

  obtain ⟨_, cells, hPart, hAffCells⟩ := hPA_E
  let A_of : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
    if hH : H ∈ cells then Classical.choose (hAffCells H hH) else AffineMap.id ℝ R3
  have hEqOn_A : ∀ H ∈ cells, Set.EqOn E_Δ (A_of H) (polyCellSet H) := by
    intro H hH
    dsimp [A_of]
    simp only [hH, ↓reduceDIte]
    exact Classical.choose_spec (hAffCells H hH)

  let planes_ES : List (R3 × ℝ) :=
    cells.flatten ++
    cells.flatMap (fun H =>
      S.flatMap (fun t => (triHalfspaces t).map (pullbackPlane (A_of H))))

  have hRef_ES : ∀ τ : AnnTri3,
      annTriSet τ ⊆ closedCube3 1 →
      (∀ p ∈ planes_ES,
        (∀ y ∈ annTriSet τ, inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ annTriSet τ, p.2 ≤ inner ℝ p.1 y)) →
      (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ)) ∧
      (E_Δ (triCentroid τ) ∈ annSurfCarrier S →
        ∃ t ∈ S, E_Δ '' annTriSet τ ⊆ annTriSet t) := by
    intro τ hSub hSignES
    have hCentCube : triCentroid τ ∈ closedCube3 1 := hSub (hCentroidMem τ)
    rw [hPart.2.2] at hCentCube
    rcases hCentCube with ⟨H₀, hH₀, hCentH₀⟩
    have hSubH₀ : annTriSet τ ⊆ polyCellSet H₀ := by
      intro y hy p hp
      have hp_in : p ∈ planes_ES :=
        List.mem_append_left _ (List.mem_flatten.mpr ⟨H₀, hH₀, hp⟩)
      exact hHalfspaceCentroid τ p.1 p.2 (hSignES p hp_in) (hCentH₀ p hp) y hy
    have hEq_τ : Set.EqOn E_Δ (A_of H₀) (annTriSet τ) :=
      (hEqOn_A H₀ hH₀).mono hSubH₀
    refine ⟨⟨A_of H₀, hEq_τ⟩, ?_⟩
    rintro ⟨t, htS, hCent_t⟩
    refine ⟨t, htS, ?_⟩
    have hNonCol_t : ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := hOri_S.2.2.1 t htS
    have hACent_t : A_of H₀ (triCentroid τ) ∈ annTriSet t := by
      rwa [← hEq_τ (hCentroidMem τ)]
    rintro _ ⟨y, hyτ, rfl⟩
    rw [hEq_τ hyτ, hTriHalfspacesIff t hNonCol_t]
    intro hp hhp
    have hpb_in : pullbackPlane (A_of H₀) hp ∈ planes_ES := by
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨H₀, hH₀, ?_⟩
      rw [List.mem_flatMap]
      exact ⟨t, htS, List.mem_map_of_mem hhp⟩
    have hCentHP : inner ℝ hp.1 (A_of H₀ (triCentroid τ)) ≤ hp.2 :=
      (hTriHalfspacesIff t hNonCol_t _).mp hACent_t hp hhp
    have hCentPB : inner ℝ (pullbackPlane (A_of H₀) hp).1 (triCentroid τ) ≤
        (pullbackPlane (A_of H₀) hp).2 := by
      rw [hPullbackEval]; dsimp [pullbackPlane]; linarith
    have hyPB : inner ℝ (pullbackPlane (A_of H₀) hp).1 y ≤ (pullbackPlane (A_of H₀) hp).2 :=
      hHalfspaceCentroid τ _ _ (hSignES _ hpb_in) hCentPB y hyτ
    rw [hPullbackEval] at hyPB
    dsimp [pullbackPlane] at hyPB
    linarith

  
  
  
  let planes_all : List (R3 × ℝ) := planes_ES ++ planes_Λ
  let T_top : List AnnTri3 := cutSurfByPlanes planes_all T_top₀
  let T_rim : List AnnTri3 := cutSurfByPlanes planes_all T_rim₀
  let T_bot : List AnnTri3 := cutSurfByPlanes planes_all T_bot₀

  obtain ⟨hNe_top_imp, hOri_top, hCar_top_eq, hBdry_top_eq, hChi_top_eq, _, hSign_top⟩ :=
    hCutPlanes planes_all T_top₀ hOri_top₀
  obtain ⟨_, hOri_rim, hCar_rim_eq, hBdry_rim_eq, _, _, hSign_rim⟩ :=
    hCutPlanes planes_all T_rim₀ hOri_rim₀
  obtain ⟨hNe_bot_imp, hOri_bot, hCar_bot_eq, hBdry_bot_eq, hChi_bot_eq, _, hSign_bot⟩ :=
    hCutPlanes planes_all T_bot₀ hOri_bot₀

  have hCar_top : annSurfCarrier T_top = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 1} :=
    hCar_top_eq.trans hCar_top₀
  have hCar_bot : annSurfCarrier T_bot = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = -1} :=
    hCar_bot_eq.trans hCar_bot₀
  have hCar_rim : annSurfCarrier T_rim = {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1} :=
    hCar_rim_eq.trans hCar_rim₀

  have hSubCube_top : ∀ τ ∈ T_top, annTriSet τ ⊆ closedCube3 1 := by
    intro τ hτ y hy
    have hyCar : y ∈ annSurfCarrier T_top := ⟨τ, hτ, hy⟩
    rw [hCar_top] at hyCar
    exact hyCar.1
  have hSubCube_rim : ∀ τ ∈ T_rim, annTriSet τ ⊆ closedCube3 1 := by
    intro τ hτ y hy
    have hyCar : y ∈ annSurfCarrier T_rim := ⟨τ, hτ, hy⟩
    rw [hCar_rim] at hyCar
    exact hyCar.1
  have hSubCube_bot : ∀ τ ∈ T_bot, annTriSet τ ⊆ closedCube3 1 := by
    intro τ hτ y hy
    have hyCar : y ∈ annSurfCarrier T_bot := ⟨τ, hτ, hy⟩
    rw [hCar_bot] at hyCar
    exact hyCar.1

  refine ⟨T_top, T_rim, T_bot, Λ_rim,
    hNe_top_imp hNe_top₀,
    hNe_bot_imp hNe_bot₀,
    hOri_top,
    hOri_rim,
    hOri_bot,
    by rw [hCar_top_eq]; exact hPre_top₀,
    by rw [hCar_bot_eq]; exact hPre_bot₀,
    hCar_top,
    hCar_bot,
    hCar_rim,
    hBdry_top_eq.trans hBdry_top₀,
    hBdry_bot_eq.trans hBdry_bot₀,
    by rw [hBdry_rim_eq, hBdry_top_eq, hBdry_bot_eq]; exact hBdry_rim₀,
    hChi_top_eq.trans hChi_top₀,
    hChi_bot_eq.trans hChi_bot₀,
    ?_, ?_, hBij_Λ, hBdry_Λ, ?_⟩
  · intro τ hτ
    simp only [List.mem_append] at hτ
    rcases hτ with (hτ | hτ) | hτ
    · exact (hRef_ES τ (hSubCube_top τ hτ)
        (fun p hp => hSign_top τ hτ p (List.mem_append_left _ hp))).1
    · exact (hRef_ES τ (hSubCube_rim τ hτ)
        (fun p hp => hSign_rim τ hτ p (List.mem_append_left _ hp))).1
    · exact (hRef_ES τ (hSubCube_bot τ hτ)
        (fun p hp => hSign_bot τ hτ p (List.mem_append_left _ hp))).1
  · intro τ hτ
    have hCentRim : triCentroid τ ∈ R_rim := by
      change triCentroid τ ∈ {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1}
      rw [← hCar_rim]
      exact ⟨τ, hτ, hCentroidMem τ⟩
    have hECentS : E_Δ (triCentroid τ) ∈ annSurfCarrier S :=
      hRim_in_S ⟨triCentroid τ, hCentRim, rfl⟩
    exact (hRef_ES τ (hSubCube_rim τ hτ)
      (fun p hp => hSign_rim τ hτ p (List.mem_append_left _ hp))).2 hECentS
  · intro τ hτ
    exact hAff_Λ_set (annTriSet τ) (hSubCube_rim τ hτ)
      (fun p hp => hSign_rim τ hτ p (List.mem_append_right _ hp))


theorem rim_band_planar_frame_unfold_bdry_and_zero_chi (hFrameZero : ∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ →
      r₁ < r₂ →
      IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0)
    (E_Δ Λ_rim : R3 → R3)
    (T_rim S_band : List AnnTri3)
    (hInj_E : Set.InjOn E_Δ (closedCube3 1))
    (hCar_rim : annSurfCarrier T_rim = sreCubeRimSet)
    (hAff_E_rim : ∀ τ ∈ T_rim, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ))
    (hBij_Λ : Set.BijOn Λ_rim sreCubeRimSet (planarFrame 0 1 2))
    (hBdry_Λ :
      Λ_rim '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ |x 2| = 1} =
        planarFrameBdry 0 1 ∪ planarFrameBdry 0 2)
    (hAff_Λ : ∀ τ ∈ T_rim, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Λ_rim B (annTriSet τ))
    (hNodup_band : S_band.Nodup)
    (hDirNodup_band : (annDirEdges S_band).Nodup)
    (hNonCol_band : ∀ σ ∈ S_band, ¬ Collinear ℝ ({σ.1, σ.2.1, σ.2.2} : Set R3))
    (hNoPillow_band : ∀ σ₁ ∈ S_band, ∀ σ₂ ∈ S_band, σ₁ ≠ σ₂ →
      ({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ≠ {σ₂.1, σ₂.2.1, σ₂.2.2})
    (hConf_band : ∀ σ₁ ∈ S_band, ∀ σ₂ ∈ S_band,
      annTriSet σ₁ ∩ annTriSet σ₂ =
        convexHull ℝ (({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ∩ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3)))
    (hCar_band : annSurfCarrier S_band = E_Δ '' sreCubeRimSet)
    (hSub_band : ∀ σ ∈ S_band, ∃ τ ∈ T_rim, annTriSet σ ⊆ E_Δ '' annTriSet τ) :
    (∀ e ∈ annBdryEdges S_band, segment ℝ e.1 e.2 ⊆ E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1))) ∧
    annBdryCarrier S_band = E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) ∧
    (∀ v ∈ annSurfVerts S_band, ∀ u₁ u₂ u₃ : R3,
      u₁ ≠ u₂ → u₂ ≠ u₃ → u₁ ≠ u₃ →
      ((v, u₁) ∈ annBdryEdges S_band ∨ (u₁, v) ∈ annBdryEdges S_band) →
      ((v, u₂) ∈ annBdryEdges S_band ∨ (u₂, v) ∈ annBdryEdges S_band) →
      ¬ ((v, u₃) ∈ annBdryEdges S_band ∨ (u₃, v) ∈ annBdryEdges S_band)) ∧
    (IsOrientedTriSurf2 S_band → annNegTwoChi S_band = 0) :=
by
  
  
  
  have h_s1 : ∃ (Φ_unf : R3 → R3) (F_band : List AnnTri3),
      Set.BijOn Φ_unf (E_Δ '' sreCubeRimSet) (planarFrame 0 1 2) ∧
      Φ_unf '' (E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1))) =
        planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 ∧
      F_band.Nodup ∧
      (annDirEdges F_band).Nodup ∧
      (∀ T ∈ F_band, ¬ Collinear ℝ ({T.1, T.2.1, T.2.2} : Set R3)) ∧
      (∀ T₁ ∈ F_band, ∀ T₂ ∈ F_band, T₁ ≠ T₂ →
        ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ≠ {T₂.1, T₂.2.1, T₂.2.2}) ∧
      (∀ T₁ ∈ F_band, ∀ T₂ ∈ F_band,
        annTriSet T₁ ∩ annTriSet T₂ =
          convexHull ℝ (({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3))) ∧
      annSurfCarrier F_band = planarFrame 0 1 2 ∧
      (∀ T ∈ F_band, ∀ p ∈ annTriSet T, ∀ q ∈ annTriSet T, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        (1 - lam) • p + lam • q ∈ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 →
        segment ℝ p q ⊆ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2) ∧
      (∀ v ∈ annSurfVerts S_band, v ∈ E_Δ '' sreCubeRimSet ∧ Φ_unf v ∈ annSurfVerts F_band) ∧
      annBdryEdges F_band = (annBdryEdges S_band).map (Prod.map Φ_unf Φ_unf) ∧
      (∀ e ∈ annBdryEdges S_band,
        e.1 ∈ E_Δ '' sreCubeRimSet ∧ e.2 ∈ E_Δ '' sreCubeRimSet ∧
        segment ℝ e.1 e.2 ⊆ E_Δ '' sreCubeRimSet ∧
        Φ_unf '' segment ℝ e.1 e.2 = segment ℝ (Φ_unf e.1) (Φ_unf e.2)) ∧
      Φ_unf '' annBdryCarrier S_band = annBdryCarrier F_band ∧
      annNegTwoChi F_band = annNegTwoChi S_band ∧
      (IsOrientedTriSurf2 S_band → IsOrientedTriSurf2 F_band) := by
    classical
    let E_inv : R3 → R3 := Function.invFunOn E_Δ (closedCube3 1)
    let Φ_unf : R3 → R3 := Λ_rim ∘ E_inv
    let mapTri : AnnTri3 → AnnTri3 := fun σ => (Φ_unf σ.1, Φ_unf σ.2.1, Φ_unf σ.2.2)
    let F_band : List AnnTri3 := S_band.map mapTri
    have hRim_sub_cube : sreCubeRimSet ⊆ closedCube3 1 := fun _ hx => hx.1
    have hLeftInv : ∀ x ∈ closedCube3 1, E_inv (E_Δ x) = x :=
      fun x hx => Set.InjOn.leftInvOn_invFunOn hInj_E hx
    have hΦ_apply : ∀ x ∈ sreCubeRimSet, Φ_unf (E_Δ x) = Λ_rim x := by
      intro x hx
      dsimp only [Φ_unf, Function.comp_apply]
      rw [hLeftInv x (hRim_sub_cube hx)]
    have hBij_Einv : Set.BijOn E_inv (E_Δ '' sreCubeRimSet) sreCubeRimSet := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [hLeftInv x (hRim_sub_cube hx)]
        exact hx
      · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hEq
        rw [hLeftInv x₁ (hRim_sub_cube hx₁), hLeftInv x₂ (hRim_sub_cube hx₂)] at hEq
        rw [hEq]
      · intro x hx
        exact ⟨E_Δ x, Set.mem_image_of_mem _ hx, hLeftInv x (hRim_sub_cube hx)⟩
    have hBij_Φ : Set.BijOn Φ_unf (E_Δ '' sreCubeRimSet) (planarFrame 0 1 2) :=
      hBij_Λ.comp hBij_Einv
    have hInj_Φ : Set.InjOn Φ_unf (E_Δ '' sreCubeRimSet) := hBij_Φ.injOn
    have hCapSet_eq :
        {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ |x 2| = 1} =
          sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_union, sreCubeCapBdry]
      have habs : |x 2| = 1 ↔ x 2 = 1 ∨ x 2 = -1 := abs_eq (by norm_num)
      rw [habs]
      tauto
    have hCap_sub_rim : sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1) ⊆ sreCubeRimSet := by
      rintro x (hx | hx) <;> exact ⟨hx.1, hx.2.1⟩
    have hCapImg :
        Φ_unf '' (E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1))) =
          planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
      rw [← Set.image_comp]
      have hEqOn : Set.EqOn (Φ_unf ∘ E_Δ) Λ_rim (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) :=
        fun x hx => hΦ_apply x (hCap_sub_rim hx)
      rw [hEqOn.image_eq, ← hCapSet_eq, hBdry_Λ]
    have hΛ_bdry_iff : ∀ x ∈ sreCubeRimSet,
        Λ_rim x ∈ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 ↔ |x 2| = 1 := by
      intro x hx
      rw [← hBdry_Λ]
      constructor
      · rintro ⟨x', hx', hEq⟩
        have hx'_rim : x' ∈ sreCubeRimSet := ⟨hx'.1, hx'.2.1⟩
        have hxx' : x' = x := hBij_Λ.injOn hx'_rim hx hEq
        rw [← hxx']
        exact hx'.2.2
      · intro hx2
        exact ⟨x, ⟨hx.1, hx.2, hx2⟩, rfl⟩
    have hAff_comb : ∀ (f : R3 →ᵃ[ℝ] R3) (x₁ x₂ : R3) (a b : ℝ), a + b = 1 →
        f (a • x₁ + b • x₂) = a • f x₁ + b • f x₂ := by
      intro f x₁ x₂ a b hab
      have ha : a = 1 - b := by linarith
      have h_eq : a • x₁ + b • x₂ = AffineMap.lineMap x₁ x₂ b := by
        rw [AffineMap.lineMap_apply_module, ha]
      rw [h_eq, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ha]
    have hRimTri_sub : ∀ τ ∈ T_rim, annTriSet τ ⊆ sreCubeRimSet := by
      intro τ hτ y hy
      rw [← hCar_rim]
      exact ⟨τ, hτ, hy⟩
    have hCell_conv : ∀ τ ∈ T_rim, Convex ℝ (E_Δ '' annTriSet τ) ∧
        ∀ z₁ ∈ E_Δ '' annTriSet τ, ∀ z₂ ∈ E_Δ '' annTriSet τ,
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        Φ_unf (a • z₁ + b • z₂) = a • Φ_unf z₁ + b • Φ_unf z₂ := by
      intro τ hτ
      obtain ⟨A, hA⟩ := hAff_E_rim τ hτ
      obtain ⟨B, hB⟩ := hAff_Λ τ hτ
      have hSub_rim : annTriSet τ ⊆ sreCubeRimSet := hRimTri_sub τ hτ
      have hConv_τ : Convex ℝ (annTriSet τ) := convex_convexHull ℝ _
      constructor
      · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
        have hx : a • x₁ + b • x₂ ∈ annTriSet τ := hConv_τ hx₁ hx₂ ha hb hab
        refine ⟨a • x₁ + b • x₂, hx, ?_⟩
        rw [hA hx, hAff_comb A x₁ x₂ a b hab, ← hA hx₁, ← hA hx₂]
      · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
        have hx : a • x₁ + b • x₂ ∈ annTriSet τ := hConv_τ hx₁ hx₂ ha hb hab
        have hE_eq : a • E_Δ x₁ + b • E_Δ x₂ = E_Δ (a • x₁ + b • x₂) := by
          rw [hA hx, hAff_comb A x₁ x₂ a b hab, ← hA hx₁, ← hA hx₂]
        rw [hE_eq, hΦ_apply _ (hSub_rim hx), hΦ_apply _ (hSub_rim hx₁), hΦ_apply _ (hSub_rim hx₂),
          hB hx, hAff_comb B x₁ x₂ a b hab, ← hB hx₁, ← hB hx₂]
    have hCell_hull : ∀ τ ∈ T_rim, ∀ s : Set R3, s ⊆ E_Δ '' annTriSet τ →
        Φ_unf '' convexHull ℝ s = convexHull ℝ (Φ_unf '' s) := by
      intro τ hτ s hs
      obtain ⟨hConvK, hComb⟩ := hCell_conv τ hτ
      apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        have hSubC : convexHull ℝ s ⊆
            {w : R3 | w ∈ E_Δ '' annTriSet τ ∧ Φ_unf w ∈ convexHull ℝ (Φ_unf '' s)} := by
          refine convexHull_min ?_ ?_
          · intro w hw
            exact ⟨hs hw, subset_convexHull ℝ (Φ_unf '' s) (Set.mem_image_of_mem _ hw)⟩
          · rintro w₁ ⟨hw₁, hφ₁⟩ w₂ ⟨hw₂, hφ₂⟩ a b ha hb hab
            refine ⟨hConvK hw₁ hw₂ ha hb hab, ?_⟩
            rw [hComb w₁ hw₁ w₂ hw₂ a b ha hb hab]
            exact (convex_convexHull ℝ _) hφ₁ hφ₂ ha hb hab
        exact (hSubC hz).2
      · have hD_sub : convexHull ℝ s ⊆ E_Δ '' annTriSet τ := convexHull_min hs hConvK
        have hConvD : Convex ℝ (Φ_unf '' convexHull ℝ s) := by
          rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
          refine ⟨a • z₁ + b • z₂, (convex_convexHull ℝ s) hz₁ hz₂ ha hb hab, ?_⟩
          exact hComb z₁ (hD_sub hz₁) z₂ (hD_sub hz₂) a b ha hb hab
        exact convexHull_min (Set.image_mono (subset_convexHull ℝ s)) hConvD
    have hTri_img : ∀ σ ∈ S_band, Φ_unf '' annTriSet σ = annTriSet (mapTri σ) := by
      intro σ hσ
      obtain ⟨τ, hτ, hSub⟩ := hSub_band σ hσ
      have hV_sub : ({σ.1, σ.2.1, σ.2.2} : Set R3) ⊆ E_Δ '' annTriSet τ :=
        (subset_convexHull ℝ _).trans hSub
      dsimp only [annTriSet, mapTri]
      rw [hCell_hull τ hτ _ hV_sub]
      simp only [Set.image_insert_eq, Set.image_singleton]
    have hHullPair : ∀ a b : R3, convexHull ℝ ({a, b} : Set R3) = segment ℝ a b := by
      intro a b
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ (convex_segment a b)
        intro w hw
        rcases hw with rfl | rfl
        · exact left_mem_segment ℝ w b
        · exact right_mem_segment ℝ a w
      · exact (convex_convexHull ℝ ({a, b} : Set R3)).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    have hSeg_img_tri : ∀ σ ∈ S_band, ∀ a ∈ annTriSet σ, ∀ b ∈ annTriSet σ,
        Φ_unf '' segment ℝ a b = segment ℝ (Φ_unf a) (Φ_unf b) := by
      intro σ hσ a ha b hb
      obtain ⟨τ, hτ, hSub⟩ := hSub_band σ hσ
      have hpair : ({a, b} : Set R3) ⊆ E_Δ '' annTriSet τ := by
        rintro w (rfl | rfl) <;> [exact hSub ha; exact hSub hb]
      rw [← hHullPair a b, hCell_hull τ hτ _ hpair,
        Set.image_insert_eq, Set.image_singleton, hHullPair]
    have hVerts_mem_rim : ∀ σ ∈ S_band,
        σ.1 ∈ E_Δ '' sreCubeRimSet ∧ σ.2.1 ∈ E_Δ '' sreCubeRimSet ∧ σ.2.2 ∈ E_Δ '' sreCubeRimSet := by
      intro σ hσ
      rw [← hCar_band]
      exact ⟨⟨σ, hσ, subset_convexHull ℝ _ (by simp)⟩,
        ⟨σ, hσ, subset_convexHull ℝ _ (by simp)⟩,
        ⟨σ, hσ, subset_convexHull ℝ _ (by simp)⟩⟩
    have hMapTri_inj : ∀ σ₁ ∈ S_band, ∀ σ₂ ∈ S_band, mapTri σ₁ = mapTri σ₂ → σ₁ = σ₂ := by
      intro σ₁ hσ₁ σ₂ hσ₂ hEq
      have hv₁ := hVerts_mem_rim σ₁ hσ₁
      have hv₂ := hVerts_mem_rim σ₂ hσ₂
      rcases σ₁ with ⟨a₁, b₁, c₁⟩
      rcases σ₂ with ⟨a₂, b₂, c₂⟩
      dsimp only at hv₁ hv₂
      dsimp only [mapTri] at hEq
      injection hEq with h1 h23
      injection h23 with h2 h3
      rw [hInj_Φ hv₁.1 hv₂.1 h1, hInj_Φ hv₁.2.1 hv₂.2.1 h2, hInj_Φ hv₁.2.2 hv₂.2.2 h3]
    have hNodup_F : F_band.Nodup := hNodup_band.map_on hMapTri_inj
    have hDirEdges_eq : annDirEdges F_band = (annDirEdges S_band).map (Prod.map Φ_unf Φ_unf) := by
      dsimp only [annDirEdges, F_band, mapTri]
      rw [List.flatMap_map, List.map_flatMap]
      congr 1
    have hDirEdge_mem_props : ∀ e ∈ annDirEdges S_band,
        e.1 ∈ E_Δ '' sreCubeRimSet ∧ e.2 ∈ E_Δ '' sreCubeRimSet ∧
        segment ℝ e.1 e.2 ⊆ E_Δ '' sreCubeRimSet ∧
        Φ_unf '' segment ℝ e.1 e.2 = segment ℝ (Φ_unf e.1) (Φ_unf e.2) := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨σ, hσ, he_σ⟩
      have hv := hVerts_mem_rim σ hσ
      have hSub_car : annTriSet σ ⊆ E_Δ '' sreCubeRimSet := by
        intro y hy; rw [← hCar_band]; exact ⟨σ, hσ, hy⟩
      have h1_tri : σ.1 ∈ annTriSet σ := subset_convexHull ℝ _ (by simp)
      have h2_tri : σ.2.1 ∈ annTriSet σ := subset_convexHull ℝ _ (by simp)
      have h3_tri : σ.2.2 ∈ annTriSet σ := subset_convexHull ℝ _ (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_σ
      rcases he_σ with rfl | rfl | rfl
      · exact ⟨hv.1, hv.2.1,
          ((convex_convexHull ℝ _).segment_subset h1_tri h2_tri).trans hSub_car,
          hSeg_img_tri σ hσ σ.1 h1_tri σ.2.1 h2_tri⟩
      · exact ⟨hv.2.1, hv.2.2,
          ((convex_convexHull ℝ _).segment_subset h2_tri h3_tri).trans hSub_car,
          hSeg_img_tri σ hσ σ.2.1 h2_tri σ.2.2 h3_tri⟩
      · exact ⟨hv.2.2, hv.1,
          ((convex_convexHull ℝ _).segment_subset h3_tri h1_tri).trans hSub_car,
          hSeg_img_tri σ hσ σ.2.2 h3_tri σ.1 h1_tri⟩
    have hMapEdge_inj_on_dir : ∀ e₁ ∈ annDirEdges S_band, ∀ e₂ ∈ annDirEdges S_band,
        Prod.map Φ_unf Φ_unf e₁ = Prod.map Φ_unf Φ_unf e₂ → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ hEq
      have hp₁ := hDirEdge_mem_props e₁ he₁
      have hp₂ := hDirEdge_mem_props e₂ he₂
      rcases e₁ with ⟨a₁, b₁⟩
      rcases e₂ with ⟨a₂, b₂⟩
      dsimp only at hp₁ hp₂
      dsimp only [Prod.map] at hEq
      injection hEq with h1 h2
      rw [hInj_Φ hp₁.1 hp₂.1 h1, hInj_Φ hp₁.2.1 hp₂.2.1 h2]
    have hDirNodup_F : (annDirEdges F_band).Nodup := by
      rw [hDirEdges_eq]
      exact hDirNodup_band.map_on hMapEdge_inj_on_dir
    have hNonCol_F : ∀ T ∈ F_band, ¬ Collinear ℝ ({T.1, T.2.1, T.2.2} : Set R3) := by
      intro T hT hCol
      rcases List.mem_map.mp hT with ⟨σ, hσ, rfl⟩
      obtain ⟨τ, hτ, hSub⟩ := hSub_band σ hσ
      obtain ⟨_, hComb⟩ := hCell_conv τ hτ
      have hSub_rim : E_Δ '' annTriSet τ ⊆ E_Δ '' sreCubeRimSet :=
        Set.image_mono (hRimTri_sub τ hτ)
      have ha₀_K : σ.1 ∈ E_Δ '' annTriSet τ := hSub (subset_convexHull ℝ _ (by simp))
      have ha₁_K : σ.2.1 ∈ E_Δ '' annTriSet τ := hSub (subset_convexHull ℝ _ (by simp))
      have ha₂_K : σ.2.2 ∈ E_Δ '' annTriSet τ := hSub (subset_convexHull ℝ _ (by simp))
      have hne01 : σ.1 ≠ σ.2.1 := by
        intro hEq; apply hNonCol_band σ hσ; rw [hEq]
        simpa using collinear_pair ℝ σ.2.1 σ.2.2
      have hne12 : σ.2.1 ≠ σ.2.2 := by
        intro hEq; apply hNonCol_band σ hσ; rw [hEq]
        have hSet : ({σ.1, σ.2.2, σ.2.2} : Set R3) = {σ.1, σ.2.2} := by
          ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hSet]; exact collinear_pair ℝ σ.1 σ.2.2
      have hne02 : σ.1 ≠ σ.2.2 := by
        intro hEq; apply hNonCol_band σ hσ; rw [hEq]
        have hSet : ({σ.2.2, σ.2.1, σ.2.2} : Set R3) = {σ.2.2, σ.2.1} := by
          ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hSet]; exact collinear_pair ℝ σ.2.2 σ.2.1
      dsimp only [mapTri] at hCol
      rw [collinear_iff_of_mem (by simp : Φ_unf σ.1 ∈ ({Φ_unf σ.1, Φ_unf σ.2.1, Φ_unf σ.2.2} : Set R3))] at hCol
      obtain ⟨v, hv⟩ := hCol
      obtain ⟨r₁, hr₁⟩ := hv (Φ_unf σ.2.1) (by simp)
      obtain ⟨r₂, hr₂⟩ := hv (Φ_unf σ.2.2) (by simp)
      have hr₀ : Φ_unf σ.1 = (0 : ℝ) • v +ᵥ Φ_unf σ.1 := by simp
      have hr₁_ne : r₁ ≠ 0 := by
        intro h0; subst h0; simp at hr₁
        exact hne01 (hInj_Φ (hSub_rim ha₀_K) (hSub_rim ha₁_K) hr₁.symm)
      have hr₂_ne : r₂ ≠ 0 := by
        intro h0; subst h0; simp at hr₂
        exact hne02 (hInj_Φ (hSub_rim ha₀_K) (hSub_rim ha₂_K) hr₂.symm)
      have hr₁₂_ne : r₁ ≠ r₂ := by
        intro h12; subst h12
        have hEq : Φ_unf σ.2.1 = Φ_unf σ.2.2 := hr₁.trans hr₂.symm
        exact hne12 (hInj_Φ (hSub_rim ha₁_K) (hSub_rim ha₂_K) hEq)
      have hOrderFalse : ∀ (x y z : R3) (cx cy cz : ℝ),
          x ∈ E_Δ '' annTriSet τ → y ∈ E_Δ '' annTriSet τ → z ∈ E_Δ '' annTriSet τ →
          ({σ.1, σ.2.1, σ.2.2} : Set R3) ⊆ {x, y, z} →
          Φ_unf x = cx • v +ᵥ Φ_unf σ.1 →
          Φ_unf y = cy • v +ᵥ Φ_unf σ.1 →
          Φ_unf z = cz • v +ᵥ Φ_unf σ.1 →
          cx < cy → cy < cz → False := by
        intro x y z cx cy cz hx hy hz hSubXYZ hφx hφy hφz hxy hyz
        let lam : ℝ := (cy - cx) / (cz - cx)
        have hczx : 0 < cz - cx := by linarith
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt hczx)
        have h1lam0 : 0 ≤ 1 - lam := by
          have hlt : lam ≤ 1 := (div_le_one hczx).mpr (by linarith)
          linarith
        have hw_K : (1 - lam) • x + lam • z ∈ E_Δ '' annTriSet τ :=
          (hCell_conv τ hτ).1 hx hz h1lam0 hlam0 (by ring)
        have hφw : Φ_unf ((1 - lam) • x + lam • z) = Φ_unf y := by
          rw [hComb x hx z hz (1 - lam) lam h1lam0 hlam0 (by ring), hφx, hφz, hφy]
          simp only [vadd_eq_add]
          have hscalar : (1 - lam) * cx + lam * cz = cy := by
            dsimp only [lam]
            field_simp [ne_of_gt hczx]
            ring
          calc (1 - lam) • (cx • v + Φ_unf σ.1) + lam • (cz • v + Φ_unf σ.1)
              = ((1 - lam) * cx + lam * cz) • v + ((1 - lam) + lam) • Φ_unf σ.1 := by module
            _ = cy • v + Φ_unf σ.1 := by rw [hscalar]; norm_num
        have hwy : (1 - lam) • x + lam • z = y :=
          hInj_Φ (hSub_rim hw_K) (hSub_rim hy) hφw
        have hColXYZ : Collinear ℝ ({x, y, z} : Set R3) := by
          rw [collinear_iff_of_mem (by simp : x ∈ ({x, y, z} : Set R3))]
          refine ⟨z - x, ?_⟩
          rintro q (rfl | rfl | rfl)
          · exact ⟨0, by simp⟩
          · refine ⟨lam, ?_⟩
            rw [← hwy, vadd_eq_add]
            module
          · refine ⟨1, ?_⟩
            rw [vadd_eq_add]
            module
        exact hNonCol_band σ hσ (hColXYZ.subset hSubXYZ)
      rcases lt_or_gt_of_ne hr₁_ne with hr₁_neg | hr₁_pos <;>
        rcases lt_or_gt_of_ne hr₂_ne with hr₂_neg | hr₂_pos <;>
        rcases lt_or_gt_of_ne hr₁₂_ne with hr₁₂_lt | hr₂₁_lt
      · exact hOrderFalse σ.2.1 σ.2.2 σ.1 r₁ r₂ 0 ha₁_K ha₂_K ha₀_K
          (by intro w hw; simp at hw ⊢; tauto) hr₁ hr₂ hr₀ hr₁₂_lt hr₂_neg
      · exact hOrderFalse σ.2.2 σ.2.1 σ.1 r₂ r₁ 0 ha₂_K ha₁_K ha₀_K
          (by intro w hw; simp at hw ⊢; tauto) hr₂ hr₁ hr₀ hr₂₁_lt hr₁_neg
      · exact hOrderFalse σ.2.1 σ.1 σ.2.2 r₁ 0 r₂ ha₁_K ha₀_K ha₂_K
          (by intro w hw; simp at hw ⊢; tauto) hr₁ hr₀ hr₂ hr₁_neg hr₂_pos
      · linarith
      · linarith
      · exact hOrderFalse σ.2.2 σ.1 σ.2.1 r₂ 0 r₁ ha₂_K ha₀_K ha₁_K
          (by intro w hw; simp at hw ⊢; tauto) hr₂ hr₀ hr₁ hr₂_neg hr₁_pos
      · exact hOrderFalse σ.1 σ.2.1 σ.2.2 0 r₁ r₂ ha₀_K ha₁_K ha₂_K
          (by intro w hw; simp at hw ⊢; tauto) hr₀ hr₁ hr₂ hr₁_pos hr₁₂_lt
      · exact hOrderFalse σ.1 σ.2.2 σ.2.1 0 r₂ r₁ ha₀_K ha₂_K ha₁_K
          (by intro w hw; simp at hw ⊢; tauto) hr₀ hr₂ hr₁ hr₂_pos hr₂₁_lt
    have hNoPillow_F : ∀ T₁ ∈ F_band, ∀ T₂ ∈ F_band, T₁ ≠ T₂ →
        ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ≠ {T₂.1, T₂.2.1, T₂.2.2} := by
      intro T₁ hT₁ T₂ hT₂ hne hSetEq
      rcases List.mem_map.mp hT₁ with ⟨σ₁, hσ₁, rfl⟩
      rcases List.mem_map.mp hT₂ with ⟨σ₂, hσ₂, rfl⟩
      have hσ_ne : σ₁ ≠ σ₂ := fun h => hne (congrArg mapTri h)
      apply hNoPillow_band σ₁ hσ₁ σ₂ hσ₂ hσ_ne
      have hv₁ := hVerts_mem_rim σ₁ hσ₁
      have hv₂ := hVerts_mem_rim σ₂ hσ₂
      have hSub1 : ({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ⊆ E_Δ '' sreCubeRimSet := by
        rintro w (rfl | rfl | rfl); exact hv₁.1; exact hv₁.2.1; exact hv₁.2.2
      have hSub2 : ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3) ⊆ E_Δ '' sreCubeRimSet := by
        rintro w (rfl | rfl | rfl); exact hv₂.1; exact hv₂.2.1; exact hv₂.2.2
      refine (Set.InjOn.image_eq_image_iff hInj_Φ hSub1 hSub2).mp ?_
      simpa only [Set.image_insert_eq, Set.image_singleton, mapTri] using hSetEq
    have hConf_F : ∀ T₁ ∈ F_band, ∀ T₂ ∈ F_band,
        annTriSet T₁ ∩ annTriSet T₂ =
          convexHull ℝ (({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3)) := by
      intro T₁ hT₁ T₂ hT₂
      rcases List.mem_map.mp hT₁ with ⟨σ₁, hσ₁, rfl⟩
      rcases List.mem_map.mp hT₂ with ⟨σ₂, hσ₂, rfl⟩
      rw [← hTri_img σ₁ hσ₁, ← hTri_img σ₂ hσ₂]
      have hSub1_rim : annTriSet σ₁ ⊆ E_Δ '' sreCubeRimSet := by
        intro y hy; rw [← hCar_band]; exact ⟨σ₁, hσ₁, hy⟩
      have hSub2_rim : annTriSet σ₂ ⊆ E_Δ '' sreCubeRimSet := by
        intro y hy; rw [← hCar_band]; exact ⟨σ₂, hσ₂, hy⟩
      rw [← Set.InjOn.image_inter hInj_Φ hSub1_rim hSub2_rim, hConf_band σ₁ hσ₁ σ₂ hσ₂]
      obtain ⟨τ₁, hτ₁, hSubτ₁⟩ := hSub_band σ₁ hσ₁
      have hInterV_sub :
          (({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ∩ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3)) ⊆
            E_Δ '' annTriSet τ₁ :=
        Set.inter_subset_left.trans ((subset_convexHull ℝ _).trans hSubτ₁)
      rw [hCell_hull τ₁ hτ₁ _ hInterV_sub]
      have hV1_rim : ({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ⊆ E_Δ '' sreCubeRimSet :=
        (subset_convexHull ℝ _).trans hSub1_rim
      have hV2_rim : ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3) ⊆ E_Δ '' sreCubeRimSet :=
        (subset_convexHull ℝ _).trans hSub2_rim
      rw [Set.InjOn.image_inter hInj_Φ hV1_rim hV2_rim]
      simp only [Set.image_insert_eq, Set.image_singleton, mapTri]
    have hCar_F : annSurfCarrier F_band = planarFrame 0 1 2 := by
      have hEqImg : annSurfCarrier F_band = Φ_unf '' annSurfCarrier S_band := by
        ext y
        simp only [annSurfCarrier, F_band, List.mem_map, Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨σ, hσ, rfl⟩, hy⟩
          rw [← hTri_img σ hσ] at hy
          rcases hy with ⟨z, hz, rfl⟩
          exact ⟨z, ⟨σ, hσ, hz⟩, rfl⟩
        · rintro ⟨z, ⟨σ, hσ, hz⟩, rfl⟩
          refine ⟨mapTri σ, ⟨σ, hσ, rfl⟩, ?_⟩
          rw [← hTri_img σ hσ]
          exact Set.mem_image_of_mem _ hz
      rw [hEqImg, hCar_band, hBij_Φ.image_eq]
    have hExtrem_F : ∀ T ∈ F_band, ∀ p ∈ annTriSet T, ∀ q ∈ annTriSet T, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        (1 - lam) • p + lam • q ∈ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 →
        segment ℝ p q ⊆ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
      intro T hT p hp q hq lam ⟨hlam0, hlam1⟩ hy_bdry
      rcases List.mem_map.mp hT with ⟨σ, hσ, rfl⟩
      rw [← hTri_img σ hσ] at hp hq
      obtain ⟨τ, hτ, hSub⟩ := hSub_band σ hσ
      obtain ⟨B, hB⟩ := hAff_Λ τ hτ
      have hSub_rim : annTriSet τ ⊆ sreCubeRimSet := hRimTri_sub τ hτ
      rcases hp with ⟨za, hza_σ, rfl⟩
      rcases hq with ⟨zb, hzb_σ, rfl⟩
      rcases hSub hza_σ with ⟨xa, hxa, rfl⟩
      rcases hSub hzb_σ with ⟨xb, hxb, rfl⟩
      have h1lam : 0 < 1 - lam := by linarith
      let xy : R3 := (1 - lam) • xa + lam • xb
      have hxy_τ : xy ∈ annTriSet τ :=
        (convex_convexHull ℝ _) hxa hxb (le_of_lt h1lam) (le_of_lt hlam0) (by ring)
      have hΛ_xy : Λ_rim xy = (1 - lam) • Φ_unf (E_Δ xa) + lam • Φ_unf (E_Δ xb) := by
        rw [hΦ_apply xa (hSub_rim hxa), hΦ_apply xb (hSub_rim hxb),
          hB hxy_τ, hAff_comb B xa xb (1 - lam) lam (by ring), ← hB hxa, ← hB hxb]
      have hxy_abs : |xy 2| = 1 :=
        (hΛ_bdry_iff xy (hSub_rim hxy_τ)).mp (hΛ_xy.symm ▸ hy_bdry)
      have hxy_coord : xy 2 = (1 - lam) * xa 2 + lam * xb 2 := by
        simp [xy]
      have hxa_le : |xa 2| ≤ 1 := (hSub_rim hxa).1 2
      have hxb_le : |xb 2| ≤ 1 := (hSub_rim hxb).1 2
      rcases abs_le.mp hxa_le with ⟨hxa_lo, hxa_hi⟩
      rcases abs_le.mp hxb_le with ⟨hxb_lo, hxb_hi⟩
      have hSameZ : (xa 2 = 1 ∧ xb 2 = 1) ∨ (xa 2 = -1 ∧ xb 2 = -1) := by
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hxy_abs with hpos | hneg
        · left
          rw [hxy_coord] at hpos
          exact ⟨by nlinarith, by nlinarith⟩
        · right
          rw [hxy_coord] at hneg
          exact ⟨by nlinarith, by nlinarith⟩
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      let xz : R3 := a • xa + b • xb
      have hxz_τ : xz ∈ annTriSet τ := (convex_convexHull ℝ _) hxa hxb ha hb hab
      have hΛ_xz : Λ_rim xz = a • Φ_unf (E_Δ xa) + b • Φ_unf (E_Δ xb) := by
        rw [hΦ_apply xa (hSub_rim hxa), hΦ_apply xb (hSub_rim hxb),
          hB hxz_τ, hAff_comb B xa xb a b hab, ← hB hxa, ← hB hxb]
      rw [← hΛ_xz]
      refine (hΛ_bdry_iff xz (hSub_rim hxz_τ)).mpr ?_
      have hxz_coord : xz 2 = a * xa 2 + b * xb 2 := by simp [xz]
      rw [hxz_coord]
      rcases hSameZ with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · rw [ha1, hb1, show a * 1 + b * 1 = a + b by ring, hab, abs_one]
      · rw [ha1, hb1, show a * (-1) + b * (-1) = -(a + b) by ring, hab, abs_neg, abs_one]
    have hRawVerts_eq :
        (F_band.flatMap fun t => [t.1, t.2.1, t.2.2]) =
          (S_band.flatMap fun t => [t.1, t.2.1, t.2.2]).map Φ_unf := by
      dsimp only [F_band, mapTri]
      rw [List.flatMap_map, List.map_flatMap]
      congr 1
    have hVerts_S_rim : ∀ v ∈ annSurfVerts S_band, v ∈ E_Δ '' sreCubeRimSet := by
      intro v hv
      simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at hv
      rcases hv with ⟨σ, hσ, rfl | rfl | rfl⟩
      · exact (hVerts_mem_rim σ hσ).1
      · exact (hVerts_mem_rim σ hσ).2.1
      · exact (hVerts_mem_rim σ hσ).2.2
    have hVerts_S_to_F : ∀ v ∈ annSurfVerts S_band,
        v ∈ E_Δ '' sreCubeRimSet ∧ Φ_unf v ∈ annSurfVerts F_band := by
      intro v hv
      refine ⟨hVerts_S_rim v hv, ?_⟩
      simp only [annSurfVerts, List.mem_dedup] at hv ⊢
      rw [hRawVerts_eq]
      exact List.mem_map_of_mem hv
    have hPerm_verts : (annSurfVerts F_band).Perm ((annSurfVerts S_band).map Φ_unf) := by
      have hNodup1 : (annSurfVerts F_band).Nodup :=
        @List.nodup_dedup R3 (Classical.decEq R3) _
      have hNodup2 : ((annSurfVerts S_band).map Φ_unf).Nodup :=
        (@List.nodup_dedup R3 (Classical.decEq R3) _).map_on (fun x hx y hy hEq =>
          hInj_Φ (hVerts_S_rim x hx) (hVerts_S_rim y hy) hEq)
      rw [List.perm_ext_iff_of_nodup hNodup1 hNodup2]
      intro w
      simp only [annSurfVerts, @List.mem_dedup R3 (Classical.decEq R3), hRawVerts_eq, List.mem_map]
    have hFilter_congr : ∀ {α : Type} (p q : α → Bool) (L : List α),
        (∀ x ∈ L, p x = q x) → L.filter p = L.filter q := by
      intro α p q L h
      induction L with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filter_cons, h a (List.mem_cons_self ..),
          ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have hBdryEdges_eq : annBdryEdges F_band = (annBdryEdges S_band).map (Prod.map Φ_unf Φ_unf) := by
      dsimp only [annBdryEdges]
      rw [hDirEdges_eq, List.filter_map]
      congr 1
      apply hFilter_congr
      intro e he
      have hp := hDirEdge_mem_props e he
      simp only [Function.comp_apply, decide_eq_decide]
      constructor
      · intro hnot he_rev
        apply hnot
        exact List.mem_map.mpr ⟨(e.2, e.1), he_rev, rfl⟩
      · intro hnot hmem
        rcases List.mem_map.mp hmem with ⟨e', he', hEq⟩
        apply hnot
        have hp' := hDirEdge_mem_props e' he'
        rcases e' with ⟨a', b'⟩
        dsimp only at hp'
        dsimp only [Prod.map] at hEq
        injection hEq with h1 h2
        have ha : a' = e.2 := hInj_Φ hp'.1 hp.2.1 h1
        have hb : b' = e.1 := hInj_Φ hp'.2.1 hp.1 h2
        rwa [← ha, ← hb]
    have hBdryEdge_props : ∀ e ∈ annBdryEdges S_band,
        e.1 ∈ E_Δ '' sreCubeRimSet ∧ e.2 ∈ E_Δ '' sreCubeRimSet ∧
        segment ℝ e.1 e.2 ⊆ E_Δ '' sreCubeRimSet ∧
        Φ_unf '' segment ℝ e.1 e.2 = segment ℝ (Φ_unf e.1) (Φ_unf e.2) :=
      fun e he => hDirEdge_mem_props e (List.mem_of_mem_filter he)
    have hBdryCar_img : Φ_unf '' annBdryCarrier S_band = annBdryCarrier F_band := by
      ext y
      simp only [annBdryCarrier, hBdryEdges_eq, List.mem_map, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨z, ⟨e, he, hz⟩, rfl⟩
        refine ⟨(Φ_unf e.1, Φ_unf e.2), ⟨e, he, rfl⟩, ?_⟩
        rw [← (hBdryEdge_props e he).2.2.2]
        exact Set.mem_image_of_mem _ hz
      · rintro ⟨_, ⟨e, he, rfl⟩, hy⟩
        dsimp only [Prod.map] at hy
        rw [← (hBdryEdge_props e he).2.2.2] at hy
        rcases hy with ⟨z, hz, rfl⟩
        exact ⟨z, ⟨e, he, hz⟩, rfl⟩
    have hChi_eq : annNegTwoChi F_band = annNegTwoChi S_band := by
      dsimp only [annNegTwoChi, F_band]
      rw [List.length_map, hBdryEdges_eq, List.length_map, hPerm_verts.length_eq, List.length_map]
    have hFilterMap_congr : ∀ {α β : Type} (f g : α → Option β) (L : List α),
        (∀ x ∈ L, f x = g x) → L.filterMap f = L.filterMap g := by
      intro α β f g L h
      induction L with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filterMap_cons, h a (List.mem_cons_self ..),
          ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have hOri_imp : IsOrientedTriSurf2 S_band → IsOrientedTriSurf2 F_band := by
      intro hOri_S
      refine ⟨hNodup_F, hDirNodup_F, hNonCol_F, hConf_F, ?_⟩
      intro w hw
      have hw_map : w ∈ (annSurfVerts S_band).map Φ_unf := hPerm_verts.mem_iff.mp hw
      rcases List.mem_map.mp hw_map with ⟨v, hv, rfl⟩
      have hv_rim : v ∈ E_Δ '' sreCubeRimSet := hVerts_S_rim v hv
      have hLink_eq : annLinkArrows F_band (Φ_unf v) =
          (annLinkArrows S_band v).map (Prod.map Φ_unf Φ_unf) := by
        dsimp only [annLinkArrows, F_band]
        rw [List.filterMap_map, List.map_filterMap]
        apply hFilterMap_congr
        intro σ hσ
        have hvσ := hVerts_mem_rim σ hσ
        have h1 : (Φ_unf v = Φ_unf σ.1) ↔ (v = σ.1) := hInj_Φ.eq_iff hv_rim hvσ.1
        have h2 : (Φ_unf v = Φ_unf σ.2.1) ↔ (v = σ.2.1) := hInj_Φ.eq_iff hv_rim hvσ.2.1
        have h3 : (Φ_unf v = Φ_unf σ.2.2) ↔ (v = σ.2.2) := hInj_Φ.eq_iff hv_rim hvσ.2.2
        simp only [Function.comp_apply, mapTri, decide_eq_true_eq, h1, h2, h3]
        split_ifs <;> rfl
      have hArrow_rim : ∀ a ∈ annLinkArrows S_band v,
          a.1 ∈ E_Δ '' sreCubeRimSet ∧ a.2 ∈ E_Δ '' sreCubeRimSet := by
        intro a ha
        rcases List.mem_filterMap.mp ha with ⟨σ, hσ, hopt⟩
        have hvσ := hVerts_mem_rim σ hσ
        split_ifs at hopt with c1 c2 c3
        · injection hopt with hEq; rw [← hEq]; exact ⟨hvσ.2.1, hvσ.2.2⟩
        · injection hopt with hEq; rw [← hEq]; exact ⟨hvσ.2.2, hvσ.1⟩
        · injection hopt with hEq; rw [← hEq]; exact ⟨hvσ.1, hvσ.2.1⟩
      obtain ⟨us, hNodup_us, hv_notin, hFan⟩ := hOri_S.2.2.2.2 v hv
      have hus_rim : ∀ u ∈ us, u ∈ E_Δ '' sreCubeRimSet := by
        intro u hu
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu
        rcases hFan with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
        · let i : Fin us.length := ⟨idx, hidx⟩
          have hmem_cyc : (us[idx]'hidx,
              us[(idx + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈
              (List.finRange us.length).map fun j =>
                (us[j.val]'j.isLt, us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) :=
            List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
          exact (hArrow_rim _ (hPerm.mem_iff.mpr hmem_cyc)).1
        · by_cases hlt : idx < us.length - 1
          · let i : Fin (us.length - 1) := ⟨idx, hlt⟩
            have hmem_lin : (us[idx]'hidx, us[idx + 1]'(by omega)) ∈
                (List.finRange (us.length - 1)).map fun j =>
                  (us[j.val]'(by omega), us[j.val + 1]'(by omega)) :=
              List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
            exact (hArrow_rim _ (hPerm.mem_iff.mpr hmem_lin)).1
          · have heq : idx = us.length - 1 := by omega
            let i : Fin (us.length - 1) := ⟨us.length - 2, by omega⟩
            have hi1 : i.val + 1 = idx := by dsimp [i]; omega
            have hmem_lin : (us[i.val]'(by omega), us[idx]'hidx) ∈
                (List.finRange (us.length - 1)).map fun j =>
                  (us[j.val]'(by omega), us[j.val + 1]'(by omega)) := by
              refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
              simp only [Prod.mk.injEq, true_and]
              congr 1
            exact (hArrow_rim _ (hPerm.mem_iff.mpr hmem_lin)).2
      let us' : List R3 := us.map Φ_unf
      have hNodup_us' : us'.Nodup :=
        hNodup_us.map_on (fun x hx y hy hEq => hInj_Φ (hus_rim x hx) (hus_rim y hy) hEq)
      have hw_notin : Φ_unf v ∉ us' := by
        rintro hmem
        rcases List.mem_map.mp hmem with ⟨u, hu, hEq⟩
        exact hv_notin (hInj_Φ (hus_rim u hu) hv_rim hEq ▸ hu)
      refine ⟨us', hNodup_us', hw_notin, ?_⟩
      rw [hLink_eq]
      rcases hFan with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
      · left
        refine ⟨by simpa [us'] using h3, ?_⟩
        have hMapEq :
            ((List.finRange us.length).map fun i =>
              (us[i.val]'i.isLt,
               us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).map
                (Prod.map Φ_unf Φ_unf) =
            (List.finRange us'.length).map fun i =>
              (us'[i.val]'i.isLt,
               us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
          apply List.ext_getElem
          · simp [us']
          · intro k hk1 hk2
            simp [us', Prod.map]
        rw [← hMapEq]
        exact hPerm.map (Prod.map Φ_unf Φ_unf)
      · right
        refine ⟨by simpa [us'] using h2, ?_⟩
        have hMapEq :
            ((List.finRange (us.length - 1)).map fun i =>
              (us[i.val]'(by omega), us[i.val + 1]'(by omega))).map
                (Prod.map Φ_unf Φ_unf) =
            (List.finRange (us'.length - 1)).map fun i =>
              (us'[i.val]'(by omega), us'[i.val + 1]'(by omega)) := by
          apply List.ext_getElem
          · simp [us']
          · intro k hk1 hk2
            simp [us', Prod.map]
        rw [← hMapEq]
        exact hPerm.map (Prod.map Φ_unf Φ_unf)
    exact ⟨Φ_unf, F_band, hBij_Φ, hCapImg, hNodup_F, hDirNodup_F, hNonCol_F,
      hNoPillow_F, hConf_F, hCar_F, hExtrem_F, hVerts_S_to_F, hBdryEdges_eq,
      hBdryEdge_props, hBdryCar_img, hChi_eq, hOri_imp⟩
  
  
  
  have h_s2 : ∀ (F_band : List AnnTri3),
      F_band.Nodup →
      (annDirEdges F_band).Nodup →
      (∀ T ∈ F_band, ¬ Collinear ℝ ({T.1, T.2.1, T.2.2} : Set R3)) →
      (∀ T₁ ∈ F_band, ∀ T₂ ∈ F_band, T₁ ≠ T₂ →
        ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ≠ {T₂.1, T₂.2.1, T₂.2.2}) →
      (∀ T₁ ∈ F_band, ∀ T₂ ∈ F_band,
        annTriSet T₁ ∩ annTriSet T₂ =
          convexHull ℝ (({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3))) →
      annSurfCarrier F_band = planarFrame 0 1 2 →
      (∀ T ∈ F_band, ∀ p ∈ annTriSet T, ∀ q ∈ annTriSet T, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        (1 - lam) • p + lam • q ∈ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 →
        segment ℝ p q ⊆ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2) →
      (∀ e ∈ annBdryEdges F_band, segment ℝ e.1 e.2 ⊆ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2) ∧
      annBdryCarrier F_band = planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
    clear h_s1 hSub_band hCar_band hConf_band hNoPillow_band hNonCol_band hDirNodup_band hNodup_band
      hAff_Λ hBdry_Λ hBij_Λ hAff_E_rim hCar_rim hInj_E S_band T_rim Λ_rim E_Δ hFrameZero
    intro F_band hNodup_F hDirNodup_F hNonCol_F hNoPillow_F hConf_F hCar_F hExtrem_F
    have hHullPair : ∀ a b : R3, convexHull ℝ ({a, b} : Set R3) = segment ℝ a b := by
      intro a b
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ (convex_segment a b)
        intro w hw
        rcases hw with rfl | rfl
        · exact left_mem_segment ℝ w b
        · exact right_mem_segment ℝ a w
      · exact (convex_convexHull ℝ ({a, b} : Set R3)).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    have hHull3 : ∀ p₀ p₁ p₂ y : R3,
        y ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) ↔
          ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            y = w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
      intro p₀ p₁ p₂ y
      constructor
      · intro hy
        have hSub : convexHull ℝ ({p₀, p₁, p₂} : Set R3) ⊆
            {z : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
              z = w₀ • p₀ + w₁ • p₁ + w₂ • p₂} := by
          refine convexHull_min ?_ ?_
          · rintro z (rfl | rfl | rfl)
            · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
            · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
            · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
          · rintro z₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsumA, rfl⟩
                   z₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsumB, rfl⟩ c d hc hd hcd
            refine ⟨c * a₀ + d * b₀, c * a₁ + d * b₁, c * a₂ + d * b₂,
              by positivity, by positivity, by positivity, by nlinarith, ?_⟩
            module
        exact hSub hy
      · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
        have hp₀ : p₀ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hp₁ : p₁ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hp₂ : p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) := subset_convexHull ℝ _ (by simp)
        by_cases hw₀1 : 1 ≤ w₀
        · have heq0 : w₀ = 1 := by linarith
          have heq1 : w₁ = 0 := by linarith
          have heq2 : w₂ = 0 := by linarith
          rw [heq0, heq1, heq2]; simpa using hp₀
        · push_neg at hw₀1
          let s : ℝ := 1 - w₀
          have hs : 0 < s := by dsimp [s]; linarith
          have hq : (w₁ / s) • p₁ + (w₂ / s) • p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) := by
            refine (convex_convexHull ℝ _) hp₁ hp₂ (div_nonneg hw₁ (le_of_lt hs))
              (div_nonneg hw₂ (le_of_lt hs)) ?_
            rw [← add_div, div_eq_one_iff_eq (ne_of_gt hs)]
            dsimp [s]; linarith
          have hcomb : w₀ • p₀ + s • ((w₁ / s) • p₁ + (w₂ / s) • p₂) =
              w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
            have hm1 : s * (w₁ / s) = w₁ := mul_div_cancel₀ w₁ (ne_of_gt hs)
            have hm2 : s * (w₂ / s) = w₂ := mul_div_cancel₀ w₂ (ne_of_gt hs)
            calc w₀ • p₀ + s • ((w₁ / s) • p₁ + (w₂ / s) • p₂)
                = w₀ • p₀ + (s * (w₁ / s)) • p₁ + (s * (w₂ / s)) • p₂ := by module
              _ = w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by rw [hm1, hm2]
          rw [← hcomb]
          exact (convex_convexHull ℝ _) hp₀ hq hw₀ (le_of_lt hs) (by dsimp [s]; ring)
    have hTri_frame : ∀ T ∈ F_band, annTriSet T ⊆ planarFrame 0 1 2 := by
      intro T hT y hy
      rw [← hCar_F]
      exact ⟨T, hT, hy⟩
    have hVert_frame : ∀ T ∈ F_band, ∀ v ∈ ({T.1, T.2.1, T.2.2} : Set R3), v ∈ planarFrame 0 1 2 :=
      fun T hT v hv => hTri_frame T hT (subset_convexHull ℝ _ hv)
    let side02 : R3 → R3 → R3 → ℝ :=
      fun p q z => -(q 2 - p 2) * (z 0 - p 0) + (q 0 - p 0) * (z 2 - p 2)
    have hCramer : ∀ (p q r : R3),
        p 1 = 0 → q 1 = 0 → r 1 = 0 → ¬ Collinear ℝ ({p, q, r} : Set R3) →
        0 < (q 0 - p 0) ^ 2 + (q 2 - p 2) ^ 2 ∧
        side02 p q r ≠ 0 ∧
        ∀ w : R3, w 1 = 0 →
          let d₁ := side02 p q r
          let β := (w 0 * (r 2 - p 2) - w 2 * (r 0 - p 0)) / d₁
          let γ := ((q 0 - p 0) * w 2 - (q 2 - p 2) * w 0) / d₁
          w = β • (q - p) + γ • (r - p) := by
      intro p q r hp1 hq1 hr1 hNC
      have hpq : p ≠ q := by
        intro h; apply hNC; rw [h]; simpa using collinear_pair ℝ q r
      have hL2 : 0 < (q 0 - p 0) ^ 2 + (q 2 - p 2) ^ 2 := by
        by_contra hle
        push_neg at hle
        have h0 : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 2 - p 2)]
        have h2 : q 2 - p 2 = 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 2 - p 2)]
        apply hpq
        ext i; fin_cases i
        · change p 0 = q 0; linarith
        · change p 1 = q 1; rw [hp1, hq1]
        · change p 2 = q 2; linarith
      have hd₁ : side02 p q r ≠ 0 := by
        intro hd0
        let L2 : ℝ := (q 0 - p 0) ^ 2 + (q 2 - p 2) ^ 2
        let t : ℝ := ((r 0 - p 0) * (q 0 - p 0) + (r 2 - p 2) * (q 2 - p 2)) / L2
        have hr_eq : r = t • (q - p) + p := by
          have hL2_ne : L2 ≠ 0 := ne_of_gt hL2
          dsimp only [side02] at hd0
          ext i; fin_cases i
          · change r 0 = t * (q 0 - p 0) + p 0
            dsimp only [t, L2]
            field_simp [hL2_ne]
            linear_combination -(q 2 - p 2) * hd0
          · change r 1 = t * (q 1 - p 1) + p 1
            rw [hp1, hq1, hr1]; ring
          · change r 2 = t * (q 2 - p 2) + p 2
            dsimp only [t, L2]
            field_simp [hL2_ne]
            linear_combination (q 0 - p 0) * hd0
        apply hNC
        rw [collinear_iff_of_mem (by simp : p ∈ ({p, q, r} : Set R3))]
        refine ⟨q - p, ?_⟩
        rintro u (rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by rw [vadd_eq_add]; module⟩
        · exact ⟨t, by rw [vadd_eq_add]; exact hr_eq⟩
      refine ⟨hL2, hd₁, ?_⟩
      intro w hw1 d₁ β γ
      have hd_ne : d₁ ≠ 0 := hd₁
      have h_alg0 : w 0 * d₁ =
          (w 0 * (r 2 - p 2) - w 2 * (r 0 - p 0)) * (q 0 - p 0) +
          ((q 0 - p 0) * w 2 - (q 2 - p 2) * w 0) * (r 0 - p 0) := by
        dsimp only [d₁, side02]; ring
      have h_alg2 : w 2 * d₁ =
          (w 0 * (r 2 - p 2) - w 2 * (r 0 - p 0)) * (q 2 - p 2) +
          ((q 0 - p 0) * w 2 - (q 2 - p 2) * w 0) * (r 2 - p 2) := by
        dsimp only [d₁, side02]; ring
      ext i; fin_cases i
      · change w 0 = β * (q 0 - p 0) + γ * (r 0 - p 0)
        dsimp only [β, γ]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← h_alg0,
          mul_div_cancel_right₀ _ hd_ne]
      · change w 1 = β * (q 1 - p 1) + γ * (r 1 - p 1)
        rw [hw1, hp1, hq1, hr1]; ring
      · change w 2 = β * (q 2 - p 2) + γ * (r 2 - p 2)
        dsimp only [β, γ]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← h_alg2,
          mul_div_cancel_right₀ _ hd_ne]
    have hHalfPlaneUniq : ∀ (T₁ T₂ : AnnTri3) (p q r₁ r₂ : R3),
        T₁ ∈ F_band → T₂ ∈ F_band →
        ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) = {p, q, r₁} →
        ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) = {p, q, r₂} →
        0 < side02 p q r₁ * side02 p q r₂ →
        T₁ = T₂ := by
      intro T₁ T₂ p q r₁ r₂ hT₁ hT₂ hV₁ hV₂ hSameSign
      by_contra hne
      have hNC₁ : ¬ Collinear ℝ ({p, q, r₁} : Set R3) := hV₁ ▸ hNonCol_F T₁ hT₁
      have hp1 : p 1 = 0 := (hVert_frame T₁ hT₁ p (hV₁ ▸ by simp)).2.2
      have hq1 : q 1 = 0 := (hVert_frame T₁ hT₁ q (hV₁ ▸ by simp)).2.2
      have hr₁1 : r₁ 1 = 0 := (hVert_frame T₁ hT₁ r₁ (hV₁ ▸ by simp)).2.2
      have hr₂1 : r₂ 1 = 0 := (hVert_frame T₂ hT₂ r₂ (hV₂ ▸ by simp)).2.2
      obtain ⟨_, hd₁, hDecomp⟩ := hCramer p q r₁ hp1 hq1 hr₁1 hNC₁
      let d₁ : ℝ := side02 p q r₁
      let β : ℝ := ((r₂ - p) 0 * (r₁ 2 - p 2) - (r₂ - p) 2 * (r₁ 0 - p 0)) / d₁
      let γ : ℝ := ((q 0 - p 0) * (r₂ - p) 2 - (q 2 - p 2) * (r₂ - p) 0) / d₁
      have hr₂_sub : r₂ - p = β • (q - p) + γ • (r₁ - p) :=
        hDecomp (r₂ - p) (by change r₂ 1 - p 1 = 0; rw [hr₂1, hp1, sub_self])
      have hγ_eq : γ = side02 p q r₂ / d₁ := by
        dsimp only [γ, d₁, side02]
        change ((q 0 - p 0) * (r₂ 2 - p 2) - (q 2 - p 2) * (r₂ 0 - p 0)) /
          (-(q 2 - p 2) * (r₁ 0 - p 0) + (q 0 - p 0) * (r₁ 2 - p 2)) = _
        ring
      have hγ_pos : 0 < γ := by
        rw [hγ_eq, div_pos_iff]
        rcases mul_pos_iff.mp hSameSign with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨h2, h1⟩
        · right; exact ⟨h2, h1⟩
      have hd₂_ne : side02 p q r₂ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hSameSign; linarith
      let denom : ℝ := 4 * (|β| + γ + 1)
      have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
      let ε : ℝ := min (1 / 4 : ℝ) (1 / denom)
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos one_pos hdenom_pos)
      have hε_le : ε ≤ 1 / 4 := min_le_left _ _
      have hε_bound : ε * (|β| + γ + 1) ≤ 1 / 4 := by
        have h1 : ε ≤ 1 / denom := min_le_right _ _
        have h2 : 0 ≤ |β| + γ + 1 := by positivity
        calc ε * (|β| + γ + 1) ≤ (1 / denom) * (|β| + γ + 1) := mul_le_mul_of_nonneg_right h1 h2
          _ = 1 / 4 := by
            dsimp [denom]
            have hne_bg : |β| + γ + 1 ≠ 0 := by linarith [abs_nonneg β]
            field_simp [hne_bg]
      let y : R3 := ((1 - ε) / 2) • p + ((1 - ε) / 2) • q + ε • r₂
      have hy_T₂ : y ∈ annTriSet T₂ := by
        dsimp only [annTriSet]; rw [hV₂, hHull3]
        exact ⟨(1 - ε) / 2, (1 - ε) / 2, ε, by linarith, by linarith, le_of_lt hε_pos, by ring, rfl⟩
      have hy_T₁ : y ∈ annTriSet T₁ := by
        dsimp only [annTriSet]; rw [hV₁, hHull3]
        have hr₂_eq : r₂ = (1 - β - γ) • p + β • q + γ • r₁ := by
          calc r₂ = (r₂ - p) + p := by abel
            _ = (β • (q - p) + γ • (r₁ - p)) + p := by rw [hr₂_sub]
            _ = (1 - β - γ) • p + β • q + γ • r₁ := by module
        refine ⟨(1 - ε) / 2 + ε * (1 - β - γ), (1 - ε) / 2 + ε * β, ε * γ, ?_, ?_, ?_, by ring, ?_⟩
        · have hb : β ≤ |β| := le_abs_self β
          nlinarith [abs_nonneg β]
        · have hb : -|β| ≤ β := neg_abs_le β
          nlinarith [abs_nonneg β]
        · exact mul_pos hε_pos hγ_pos |> le_of_lt
        · dsimp only [y]; rw [hr₂_eq]; module
      have hy_side : side02 p q y = ε * side02 p q r₂ := by
        dsimp only [side02, y]
        change -(q 2 - p 2) * ((((1 - ε) / 2) * p 0 + ((1 - ε) / 2) * q 0 + ε * r₂ 0) - p 0) +
          (q 0 - p 0) * ((((1 - ε) / 2) * p 2 + ((1 - ε) / 2) * q 2 + ε * r₂ 2) - p 2) = _
        ring
      have hy_side_ne : side02 p q y ≠ 0 := by
        rw [hy_side]; exact mul_ne_zero (ne_of_gt hε_pos) hd₂_ne
      have hy_inter : y ∈ convexHull ℝ
          (({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3)) := by
        rw [← hConf_F T₁ hT₁ T₂ hT₂]
        exact ⟨hy_T₁, hy_T₂⟩
      have hInter_sub :
          (({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3)) ⊆ {p, q} := by
        rw [hV₁, hV₂]
        rintro u ⟨hu1, hu2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2 ⊢
        rcases hu1 with rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · rcases hu2 with rfl | rfl | hr12
          · left; rfl
          · right; rfl
          · exfalso
            apply hNoPillow_F T₁ hT₁ T₂ hT₂ hne
            rw [hV₁, hV₂, hr12]
      have hy_seg : y ∈ segment ℝ p q := by
        rw [← hHullPair p q]
        exact convexHull_mono hInter_sub hy_inter
      rcases hy_seg with ⟨a, b, _, _, hab, hy_ab⟩
      have hy_zero : side02 p q y = 0 := by
        rw [← hy_ab]
        dsimp only [side02]
        have ha : a = 1 - b := by linarith
        change -(q 2 - p 2) * ((a * p 0 + b * q 0) - p 0) +
          (q 0 - p 0) * ((a * p 2 + b * q 2) - p 2) = 0
        rw [ha]; ring
      exact hy_side_ne hy_zero
    have hDisjTriEdges : ∀ (L : List AnnTri3), L.Nodup → (annDirEdges L).Nodup →
        ∀ T₁ ∈ L, ∀ T₂ ∈ L, T₁ ≠ T₂ →
        ∀ e ∈ ([(T₁.1, T₁.2.1), (T₁.2.1, T₁.2.2), (T₁.2.2, T₁.1)] : List (R3 × R3)),
          e ∉ ([(T₂.1, T₂.2.1), (T₂.2.1, T₂.2.2), (T₂.2.2, T₂.1)] : List (R3 × R3)) := by
      intro L
      induction L with
      | nil => intro _ _ _ h; cases h
      | cons a as ih =>
        intro hnd hdir T₁ hT₁ T₂ hT₂ hne e he₁ he₂
        rw [List.nodup_cons] at hnd
        dsimp only [annDirEdges] at hdir
        rw [List.flatMap_cons, List.nodup_append] at hdir
        rcases List.mem_cons.mp hT₁ with rfl | hT₁_as <;>
          rcases List.mem_cons.mp hT₂ with rfl | hT₂_as
        · exact hne rfl
        · exact hdir.2.2 e he₁ e (List.mem_flatMap.mpr ⟨T₂, hT₂_as, he₂⟩) rfl
        · exact hdir.2.2 e he₂ e (List.mem_flatMap.mpr ⟨T₁, hT₁_as, he₁⟩) rfl
        · exact ih hnd.2 hdir.2.1 T₁ hT₁_as T₂ hT₂_as hne e he₁ he₂
    have hTwoTriCancel : ∀ (T₁ T₂ : AnnTri3) (p q : R3),
        T₁ ∈ F_band → T₂ ∈ F_band → T₁ ≠ T₂ →
        (p, q) ∈ ([(T₁.1, T₁.2.1), (T₁.2.1, T₁.2.2), (T₁.2.2, T₁.1)] : List (R3 × R3)) →
        p ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) →
        q ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) →
        (p, q) ∉ annBdryEdges F_band := by
      intro T₁ T₂ p q hT₁ hT₂ hne he₁ hp₂ hq₂ hBdry
      have hpq_ne : p ≠ q := by
        have hNC := hNonCol_F T₁ hT₁
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁
        rcases he₁ with h | h | h
        · injection h with hp_e hq_e; subst hp_e hq_e
          intro heq; apply hNC; rw [heq]; simpa using collinear_pair ℝ _ _
        · injection h with hp_e hq_e; subst hp_e hq_e
          intro heq; apply hNC; rw [heq]
          have hs : ({T₁.1, T₁.2.2, T₁.2.2} : Set R3) = {T₁.1, T₁.2.2} := by
            ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [hs]; exact collinear_pair ℝ _ _
        · injection h with hp_e hq_e; subst hp_e hq_e
          intro heq; apply hNC; rw [← heq]
          have hs : ({T₁.2.2, T₁.2.1, T₁.2.2} : Set R3) = {T₁.2.2, T₁.2.1} := by
            ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [hs]; exact collinear_pair ℝ _ _
      have hnot_emit2 : (p, q) ∉ ([(T₂.1, T₂.2.1), (T₂.2.1, T₂.2.2), (T₂.2.2, T₂.1)] : List (R3 × R3)) :=
        hDisjTriEdges F_band hNodup_F hDirNodup_F T₁ hT₁ T₂ hT₂ hne (p, q) he₁
      have hqp_emit2 : (q, p) ∈ ([(T₂.1, T₂.2.1), (T₂.2.1, T₂.2.2), (T₂.2.2, T₂.1)] : List (R3 × R3)) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp₂ hq₂
        rcases hp₂ with rfl | rfl | rfl <;> rcases hq₂ with h | h | h
        · exact absurd h.symm hpq_ne
        · subst h; exact absurd (by simp) hnot_emit2
        · subst h; simp
        · subst h; simp
        · exact absurd h.symm hpq_ne
        · subst h; exact absurd (by simp) hnot_emit2
        · subst h; exact absurd (by simp) hnot_emit2
        · subst h; simp
        · exact absurd h.symm hpq_ne
      have hqp_dir : (q, p) ∈ annDirEdges F_band :=
        List.mem_flatMap.mpr ⟨T₂, hT₂, hqp_emit2⟩
      have hnot_qp : (q, p) ∉ annDirEdges F_band := by
        simpa only [annBdryEdges, List.mem_filter, decide_eq_true_eq] using (List.of_mem_filter hBdry)
      exact hnot_qp hqp_dir
    have hCompactCarrier : ∀ (L : List AnnTri3), IsCompact (annSurfCarrier L) := by
      intro L
      induction L with
      | nil =>
        have hEmpty : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
        rw [hEmpty]; exact isCompact_empty
      | cons t ts ih =>
        have hEq : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
          ext y; simp [annSurfCarrier]
        rw [hEq]
        have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite :=
          (Set.finite_singleton t.2.2).insert t.2.1 |>.insert t.1
        exact (Set.Finite.isCompact_convexHull ℝ hFin).union ih
    have hEmitThird : ∀ (T : AnnTri3) (p q : R3),
        (p, q) ∈ ([(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)] : List (R3 × R3)) →
        ∃ r : R3, ({T.1, T.2.1, T.2.2} : Set R3) = {p, q, r} := by
      intro T p q he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h | h | h
      · injection h with hp_e hq_e; subst hp_e hq_e; exact ⟨T.2.2, rfl⟩
      · injection h with hp_e hq_e; subst hp_e hq_e
        exact ⟨T.1, by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> intro hu <;> tauto⟩
      · injection h with hp_e hq_e; subst hp_e hq_e
        exact ⟨T.2.1, by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> intro hu <;> tauto⟩
    have hConj1 : ∀ e ∈ annBdryEdges F_band,
        segment ℝ e.1 e.2 ⊆ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
      rintro ⟨p, q⟩ heBdry
      have heDir : (p, q) ∈ annDirEdges F_band := List.mem_of_mem_filter heBdry
      rcases List.mem_flatMap.mp heDir with ⟨T₁, hT₁, he_T₁⟩
      obtain ⟨r₁, hV₁⟩ := hEmitThird T₁ p q he_T₁
      have hp_T₁ : p ∈ annTriSet T₁ := subset_convexHull ℝ _ (hV₁ ▸ by simp)
      have hq_T₁ : q ∈ annTriSet T₁ := subset_convexHull ℝ _ (hV₁ ▸ by simp)
      let m : R3 := (1 - (1 / 2 : ℝ)) • p + (1 / 2 : ℝ) • q
      have hm_T₁ : m ∈ annTriSet T₁ :=
        (convex_convexHull ℝ _) hp_T₁ hq_T₁ (by norm_num) (by norm_num) (by ring)
      have hm_frame : m ∈ planarFrame 0 1 2 := hTri_frame T₁ hT₁ hm_T₁
      have hm_bdry : m ∈ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
        by_contra hm_not
        have hm_ne1 : max (|m 0 - 2|) (|m 2|) ≠ 1 :=
          fun h1 => hm_not (Or.inl ⟨h1, hm_frame.2.2⟩)
        have hm_ne2 : max (|m 0 - 2|) (|m 2|) ≠ 2 :=
          fun h2 => hm_not (Or.inr ⟨h2, hm_frame.2.2⟩)
        let Mm : ℝ := max (|m 0 - 2|) (|m 2|)
        have hMm_gt1 : 1 < Mm := lt_of_le_of_ne hm_frame.1 hm_ne1.symm
        have hMm_lt2 : Mm < 2 := lt_of_le_of_ne hm_frame.2.1 hm_ne2
        let F_other : List AnnTri3 := F_band.filter fun T =>
          !@decide (p ∈ ({T.1, T.2.1, T.2.2} : Set R3) ∧ q ∈ ({T.1, T.2.1, T.2.2} : Set R3))
            (Classical.propDecidable _)
        have hm_not_other : m ∉ annSurfCarrier F_other := by
          rintro ⟨T, hT_f, hm_T⟩
          have hT_mem : T ∈ F_band := List.mem_of_mem_filter hT_f
          have hnot_pq : ¬ (p ∈ ({T.1, T.2.1, T.2.2} : Set R3) ∧ q ∈ ({T.1, T.2.1, T.2.2} : Set R3)) := by
            have hb := List.of_mem_filter hT_f
            simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hb
          have hm_inter : m ∈ convexHull ℝ
              (({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ ({T.1, T.2.1, T.2.2} : Set R3)) := by
            rw [← hConf_F T₁ hT₁ T hT_mem]
            exact ⟨hm_T₁, hm_T⟩
          have hNC₁ : ¬ Collinear ℝ ({p, q, r₁} : Set R3) := hV₁ ▸ hNonCol_F T₁ hT₁
          by_cases hp_in_T : p ∈ ({T.1, T.2.1, T.2.2} : Set R3)
          · have hq_not_T : q ∉ ({T.1, T.2.1, T.2.2} : Set R3) := fun hq_in => hnot_pq ⟨hp_in_T, hq_in⟩
            have hSub_pr :
                (({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ ({T.1, T.2.1, T.2.2} : Set R3)) ⊆ {p, r₁} := by
              rw [hV₁]; rintro u ⟨hu1, hu2⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 ⊢
              rcases hu1 with rfl | rfl | rfl
              · left; rfl
              · exact absurd hu2 hq_not_T
              · right; rfl
            have hm_seg : m ∈ segment ℝ p r₁ := by
              rw [← hHullPair p r₁]; exact convexHull_mono hSub_pr hm_inter
            rcases hm_seg with ⟨a, b, _, _, hab, hm_ab⟩
            have hq_eq : q = (2 * b) • (r₁ - p) + p := by
              have ha : a = 1 - b := by linarith
              calc q = (2 : ℝ) • m - p := by dsimp [m]; module
                _ = (2 : ℝ) • (a • p + b • r₁) - p := by rw [hm_ab]
                _ = (2 : ℝ) • ((1 - b) • p + b • r₁) - p := by rw [ha]
                _ = (2 * b) • (r₁ - p) + p := by module
            apply hNC₁
            rw [collinear_iff_of_mem (by simp : p ∈ ({p, q, r₁} : Set R3))]
            refine ⟨r₁ - p, ?_⟩
            rintro u (rfl | rfl | rfl)
            · exact ⟨0, by simp⟩
            · exact ⟨2 * b, by rw [vadd_eq_add]; exact hq_eq⟩
            · exact ⟨1, by rw [vadd_eq_add]; module⟩
          · have hSub_qr :
                (({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ ({T.1, T.2.1, T.2.2} : Set R3)) ⊆ {q, r₁} := by
              rw [hV₁]; rintro u ⟨hu1, hu2⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 ⊢
              rcases hu1 with rfl | rfl | rfl
              · exact absurd hu2 hp_in_T
              · left; rfl
              · right; rfl
            have hm_seg : m ∈ segment ℝ q r₁ := by
              rw [← hHullPair q r₁]; exact convexHull_mono hSub_qr hm_inter
            rcases hm_seg with ⟨a, b, _, _, hab, hm_ab⟩
            have hp_eq : p = (2 * b) • (r₁ - q) + q := by
              have ha : a = 1 - b := by linarith
              calc p = (2 : ℝ) • m - q := by dsimp [m]; module
                _ = (2 : ℝ) • (a • q + b • r₁) - q := by rw [hm_ab]
                _ = (2 : ℝ) • ((1 - b) • q + b • r₁) - q := by rw [ha]
                _ = (2 * b) • (r₁ - q) + q := by module
            apply hNC₁
            rw [collinear_iff_of_mem (by simp : q ∈ ({p, q, r₁} : Set R3))]
            refine ⟨r₁ - q, ?_⟩
            rintro u (rfl | rfl | rfl)
            · exact ⟨2 * b, by rw [vadd_eq_add]; exact hp_eq⟩
            · exact ⟨0, by simp⟩
            · exact ⟨1, by rw [vadd_eq_add]; module⟩
        have hOpenCompl : IsOpen (annSurfCarrier F_other)ᶜ :=
          (hCompactCarrier F_other).isClosed.isOpen_compl
        obtain ⟨δ₁, hδ₁_pos, hBall⟩ := Metric.isOpen_iff.mp hOpenCompl m hm_not_other
        let δ₂ : ℝ := min (Mm - 1) (2 - Mm)
        have hδ₂_pos : 0 < δ₂ := lt_min (by linarith) (by linarith)
        let nu : R3 := BraidClosure.mkR3 (-(q 2 - p 2)) 0 (q 0 - p 0)
        have hNC₁ : ¬ Collinear ℝ ({p, q, r₁} : Set R3) := hV₁ ▸ hNonCol_F T₁ hT₁
        have hp1 : p 1 = 0 := (hTri_frame T₁ hT₁ hp_T₁).2.2
        have hq1 : q 1 = 0 := (hTri_frame T₁ hT₁ hq_T₁).2.2
        have hr₁1 : r₁ 1 = 0 := (hVert_frame T₁ hT₁ r₁ (hV₁ ▸ by simp)).2.2
        obtain ⟨hL2_pos, hd₁_ne, _⟩ := hCramer p q r₁ hp1 hq1 hr₁1 hNC₁
        let sopp : ℝ := if 0 < side02 p q r₁ then -1 else 1
        have hsopp_abs : |sopp| = 1 := by
          dsimp only [sopp]; split_ifs <;> norm_num
        let δ : ℝ := min δ₁ δ₂
        have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
        let t : ℝ := δ / (2 * (‖nu‖ + 1))
        have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
        let y : R3 := m + (t * sopp) • nu
        have hnorm_ym : ‖y - m‖ < δ := by
          have hdiff : y - m = (t * sopp) • nu := by dsimp [y]; abel
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, hsopp_abs, mul_one]
          dsimp only [t]
          have hpos_den : 0 < 2 * (‖nu‖ + 1) := by positivity
          calc δ / (2 * (‖nu‖ + 1)) * ‖nu‖
              < δ / (2 * (‖nu‖ + 1)) * (2 * (‖nu‖ + 1)) :=
                mul_lt_mul_of_pos_left (by linarith [norm_nonneg nu]) ht_pos
            _ = δ := div_mul_cancel₀ δ (ne_of_gt hpos_den)
        have hy_not_other : y ∉ annSurfCarrier F_other := by
          refine hBall ?_
          rw [Metric.mem_ball, dist_eq_norm]
          exact lt_of_lt_of_le hnorm_ym (min_le_left _ _)
        have hy_frame : y ∈ planarFrame 0 1 2 := by
          have hlt2 : ‖y - m‖ < δ₂ := lt_of_lt_of_le hnorm_ym (min_le_right _ _)
          have hc0 : |y 0 - m 0| < δ₂ := by
            have hle : |y 0 - m 0| ≤ ‖y - m‖ := by
              simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - m) 0
            exact lt_of_le_of_lt hle hlt2
          have hc2 : |y 2 - m 2| < δ₂ := by
            have hle : |y 2 - m 2| ≤ ‖y - m‖ := by
              simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - m) 2
            exact lt_of_le_of_lt hle hlt2
          have hδ₂_lo : δ₂ ≤ Mm - 1 := min_le_left _ _
          have hδ₂_hi : δ₂ ≤ 2 - Mm := min_le_right _ _
          have hm0_le : |m 0 - 2| ≤ Mm := le_max_left _ _
          have hm2_le : |m 2| ≤ Mm := le_max_right _ _
          have hy0_hi : |y 0 - 2| ≤ 2 := by
            have htri : |y 0 - 2| - |m 0 - 2| ≤ |(y 0 - 2) - (m 0 - 2)| :=
              abs_sub_abs_le_abs_sub _ _
            have heq : (y 0 - 2) - (m 0 - 2) = y 0 - m 0 := by ring
            rw [heq] at htri
            linarith
          have hy2_hi : |y 2| ≤ 2 := by
            have htri : |y 2| - |m 2| ≤ |y 2 - m 2| := abs_sub_abs_le_abs_sub _ _
            linarith
          have hy_lo : 1 ≤ max (|y 0 - 2|) (|y 2|) := by
            rcases max_choice (|m 0 - 2|) (|m 2|) with hm_c0 | hm_c2
            · have hMm_eq : Mm = |m 0 - 2| := hm_c0
              have htri : |m 0 - 2| - |y 0 - 2| ≤ |(m 0 - 2) - (y 0 - 2)| :=
                abs_sub_abs_le_abs_sub _ _
              have heq : |(m 0 - 2) - (y 0 - 2)| = |y 0 - m 0| := by
                rw [show (m 0 - 2) - (y 0 - 2) = -(y 0 - m 0) by ring, abs_neg]
              rw [heq] at htri
              exact le_trans (by linarith) (le_max_left _ _)
            · have hMm_eq : Mm = |m 2| := hm_c2
              have htri : |m 2| - |y 2| ≤ |m 2 - y 2| := abs_sub_abs_le_abs_sub _ _
              rw [abs_sub_comm] at htri
              exact le_trans (by linarith) (le_max_right _ _)
          refine ⟨hy_lo, max_le hy0_hi hy2_hi, ?_⟩
          change m 1 + (t * sopp) * nu 1 = 0
          have hm1 : m 1 = 0 := hm_frame.2.2
          have hnu1 : nu 1 = 0 := by simp [nu, BraidClosure.mkR3]
          rw [hm1, hnu1]; ring
        have hy_car : y ∈ annSurfCarrier F_band := by rwa [hCar_F]
        rcases hy_car with ⟨T₂, hT₂, hy_T₂⟩
        have hy_side : side02 p q y = t * sopp * ((q 0 - p 0) ^ 2 + (q 2 - p 2) ^ 2) := by
          have hnu0 : nu 0 = -(q 2 - p 2) := by simp [nu, BraidClosure.mkR3]
          have hnu2 : nu 2 = q 0 - p 0 := by simp [nu, BraidClosure.mkR3]
          have hy0 : y 0 = (1 - (1 / 2 : ℝ)) * p 0 + (1 / 2 : ℝ) * q 0 + (t * sopp) * nu 0 := by
            simp [y, m]
          have hy2 : y 2 = (1 - (1 / 2 : ℝ)) * p 2 + (1 / 2 : ℝ) * q 2 + (t * sopp) * nu 2 := by
            simp [y, m]
          dsimp only [side02]
          rw [hy0, hy2, hnu0, hnu2]
          ring
        have hy_not_T₁ : y ∉ annTriSet T₁ := by
          intro hy1
          dsimp only [annTriSet] at hy1
          rw [hV₁, hHull3] at hy1
          rcases hy1 with ⟨w₀, w₁, w₂, _, _, hw₂, hsum, hy_w⟩
          have hside_w : side02 p q y = w₂ * side02 p q r₁ := by
            have hw₀_eq : w₀ = 1 - w₁ - w₂ := by linarith
            have hy0 : y 0 = w₀ * p 0 + w₁ * q 0 + w₂ * r₁ 0 := by rw [hy_w]; simp
            have hy2 : y 2 = w₀ * p 2 + w₁ * q 2 + w₂ * r₁ 2 := by rw [hy_w]; simp
            dsimp only [side02]
            rw [hy0, hy2, hw₀_eq]; ring
          rw [hy_side] at hside_w
          by_cases hpos : 0 < side02 p q r₁
          · have hs : sopp = -1 := if_pos hpos
            rw [hs] at hside_w
            have hneg_lhs : t * (-1) * ((q 0 - p 0) ^ 2 + (q 2 - p 2) ^ 2) < 0 := by nlinarith
            have hnonneg_rhs : 0 ≤ w₂ * side02 p q r₁ := mul_nonneg hw₂ (le_of_lt hpos)
            linarith
          · have hneg : side02 p q r₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd₁_ne
            have hs : sopp = 1 := if_neg hpos
            rw [hs] at hside_w
            have hpos_lhs : 0 < t * 1 * ((q 0 - p 0) ^ 2 + (q 2 - p 2) ^ 2) := by nlinarith
            have hnonpos_rhs : w₂ * side02 p q r₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw₂ (le_of_lt hneg)
            linarith
        have hne_T : T₁ ≠ T₂ := fun hEq => hy_not_T₁ (hEq ▸ hy_T₂)
        have hpq_T₂ : p ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) ∧ q ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) := by
          by_contra hnot
          apply hy_not_other
          refine ⟨T₂, List.mem_filter.mpr ⟨hT₂, ?_⟩, hy_T₂⟩
          simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hnot
        exact hTwoTriCancel T₁ T₂ p q hT₁ hT₂ hne_T he_T₁ hpq_T₂.1 hpq_T₂.2 heBdry
      exact hExtrem_F T₁ hT₁ p hp_T₁ q hq_T₁ (1 / 2) ⟨by norm_num, by norm_num⟩ hm_bdry
    have hBdryExpose : ∀ (T₁ : AnnTri3) (p q : R3) (r : ℝ),
        T₁ ∈ F_band → (r = 1 ∨ r = 2) →
        (p, q) ∈ ([(T₁.1, T₁.2.1), (T₁.2.1, T₁.2.2), (T₁.2.2, T₁.1)] : List (R3 × R3)) →
        segment ℝ p q ⊆ planarFrameBdry 0 r →
        (p, q) ∈ annBdryEdges F_band := by
      intro T₁ p q r hT₁ hr_cases he_T₁ hSeg_r
      have hr_pos : 0 < r := by rcases hr_cases with rfl | rfl <;> norm_num
      obtain ⟨r₁, hV₁⟩ := hEmitThird T₁ p q he_T₁
      have hNC₁ : ¬ Collinear ℝ ({p, q, r₁} : Set R3) := hV₁ ▸ hNonCol_F T₁ hT₁
      have hpq_ne : p ≠ q := by
        intro h; apply hNC₁; rw [h]; simpa using collinear_pair ℝ q r₁
      have hp_r : p ∈ planarFrameBdry 0 r := hSeg_r (left_mem_segment ℝ p q)
      have hq_r : q ∈ planarFrameBdry 0 r := hSeg_r (right_mem_segment ℝ p q)
      let m : R3 := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
      have hm_r : m ∈ planarFrameBdry 0 r :=
        hSeg_r ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hp0_le : |p 0 - 2| ≤ r := by rw [← hp_r.1]; exact le_max_left _ _
      have hq0_le : |q 0 - 2| ≤ r := by rw [← hq_r.1]; exact le_max_left _ _
      have hp2_le : |p 2| ≤ r := by rw [← hp_r.1]; exact le_max_right _ _
      have hq2_le : |q 2| ≤ r := by rw [← hq_r.1]; exact le_max_right _ _
      have hm_not_both : ¬ (|m 0 - 2| = r ∧ |m 2| = r) := by
        rintro ⟨hm0_eq, hm2_eq⟩
        have hm0 : m 0 - 2 = ((p 0 - 2) + (q 0 - 2)) / 2 := by simp [m]; ring
        have hm2 : m 2 = (p 2 + q 2) / 2 := by simp [m]; ring
        rcases abs_le.mp hp0_le with ⟨_, _⟩
        rcases abs_le.mp hq0_le with ⟨_, _⟩
        rcases abs_le.mp hp2_le with ⟨_, _⟩
        rcases abs_le.mp hq2_le with ⟨_, _⟩
        have heq0 : p 0 = q 0 := by
          rcases (abs_eq (le_of_lt hr_pos)).mp hm0_eq with hpos | hneg <;> linarith
        have heq2 : p 2 = q 2 := by
          rcases (abs_eq (le_of_lt hr_pos)).mp hm2_eq with hpos | hneg <;> linarith
        apply hpq_ne
        ext i; fin_cases i
        · exact heq0
        · change p 1 = q 1; rw [hp_r.2, hq_r.2]
        · exact heq2
      have hUniqueT : ∀ T₂ ∈ F_band,
          p ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) →
          q ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) →
          T₂ = T₁ := by
        intro T₂ hT₂ hp₂ hq₂
        have hThird₂ : ∃ r₂ : R3, ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) = {p, q, r₂} := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp₂ hq₂
          rcases hp₂ with rfl | rfl | rfl <;> rcases hq₂ with h | h | h
          · exact absurd h.symm hpq_ne
          · subst h; exact ⟨T₂.2.2, rfl⟩
          · subst h; exact ⟨T₂.2.1, by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> intro hu <;> tauto⟩
          · subst h; exact ⟨T₂.2.2, by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> intro hu <;> tauto⟩
          · exact absurd h.symm hpq_ne
          · subst h; exact ⟨T₂.1, by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> intro hu <;> tauto⟩
          · subst h; exact ⟨T₂.2.1, by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> intro hu <;> tauto⟩
          · subst h; exact ⟨T₂.1, by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> intro hu <;> tauto⟩
          · exact absurd h.symm hpq_ne
        obtain ⟨r₂, hV₂⟩ := hThird₂
        apply hHalfPlaneUniq T₂ T₁ p q r₂ r₁ hT₂ hT₁ hV₂ hV₁
        rcases max_choice (|m 0 - 2|) (|m 2|) with hm_c0 | hm_c2
        · rw [hm_r.1] at hm_c0
          have hm2_lt : |m 2| < r := lt_of_le_of_ne (by rw [← hm_r.1]; exact le_max_right _ _)
            (fun h => hm_not_both ⟨hm_c0.symm, h⟩)
          have hm0 : m 0 - 2 = ((p 0 - 2) + (q 0 - 2)) / 2 := by simp [m]; ring
          rcases abs_le.mp hp0_le with ⟨_, _⟩
          rcases abs_le.mp hq0_le with ⟨_, _⟩
          obtain ⟨s₀, hs₀_cases, hp0_s, hq0_s⟩ :
              ∃ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) ∧ p 0 - 2 = s₀ * r ∧ q 0 - 2 = s₀ * r := by
            rcases (abs_eq (le_of_lt hr_pos)).mp hm_c0.symm with hpos | hneg
            · exact ⟨1, Or.inl rfl, by linarith, by linarith⟩
            · exact ⟨-1, Or.inr rfl, by linarith, by linarith⟩
          have hpq0 : q 0 - p 0 = 0 := by linarith
          have hq2p2_ne : q 2 - p 2 ≠ 0 := by
            intro h0; apply hpq_ne
            ext i; fin_cases i
            · change p 0 = q 0; linarith
            · change p 1 = q 1; rw [hp_r.2, hq_r.2]
            · change p 2 = q 2; linarith
          have hSignV : ∀ (T : AnnTri3) (rT : R3), T ∈ F_band →
              ({T.1, T.2.1, T.2.2} : Set R3) = {p, q, rT} →
              (if r = 2 then s₀ * (rT 0 - p 0) < 0 else 0 < s₀ * (rT 0 - p 0)) := by
            intro T rT hT hVT
            have hNC_T : ¬ Collinear ℝ ({p, q, rT} : Set R3) := hVT ▸ hNonCol_F T hT
            have hrT1 : rT 1 = 0 := (hVert_frame T hT rT (hVT ▸ by simp)).2.2
            obtain ⟨_, hd_ne, _⟩ := hCramer p q rT hp_r.2 hq_r.2 hrT1 hNC_T
            have hrT0_ne : rT 0 - p 0 ≠ 0 := by
              intro h0; apply hd_ne; dsimp [side02]; rw [hpq0, h0]; ring
            let gap : ℝ := r - |m 2|
            have hgap : 0 < gap := sub_pos.mpr hm2_lt
            let t : ℝ := min (1 / 2 : ℝ)
              (min (gap / (2 * (|rT 2 - m 2| + 1))) (1 / (2 * (|rT 0 - p 0| + 1))))
            have ht_pos : 0 < t := lt_min (by norm_num)
              (lt_min (div_pos hgap (by positivity)) (div_pos one_pos (by positivity)))
            have ht_le : t ≤ 1 / 2 := min_le_left _ _
            let zt : R3 := ((1 - t) / 2) • p + ((1 - t) / 2) • q + t • rT
            have hzt_T : zt ∈ annTriSet T := by
              dsimp only [annTriSet]; rw [hVT, hHull3]
              exact ⟨(1 - t) / 2, (1 - t) / 2, t, by linarith, by linarith, le_of_lt ht_pos, by ring, rfl⟩
            have hzt_frame : zt ∈ planarFrame 0 1 2 := hTri_frame T hT hzt_T
            have hzt2 : zt 2 = m 2 + t * (rT 2 - m 2) := by simp [zt, m]; ring
            have hzt0 : zt 0 - 2 = s₀ * r + t * (rT 0 - p 0) := by
              have h1 : zt 0 = ((1 - t) / 2) * p 0 + ((1 - t) / 2) * q 0 + t * rT 0 := by simp [zt]
              rw [h1, show p 0 = 2 + s₀ * r by linarith, show q 0 = 2 + s₀ * r by linarith]; ring
            have ht_step2 : t * |rT 2 - m 2| < gap := by
              have hle : t ≤ gap / (2 * (|rT 2 - m 2| + 1)) :=
                le_trans (min_le_right _ _) (min_le_left _ _)
              have hden : 0 < 2 * (|rT 2 - m 2| + 1) := by positivity
              calc t * |rT 2 - m 2|
                  ≤ (gap / (2 * (|rT 2 - m 2| + 1))) * |rT 2 - m 2| :=
                    mul_le_mul_of_nonneg_right hle (abs_nonneg _)
                _ < (gap / (2 * (|rT 2 - m 2| + 1))) * (2 * (|rT 2 - m 2| + 1)) :=
                    mul_lt_mul_of_pos_left (by linarith [abs_nonneg (rT 2 - m 2)]) (div_pos hgap hden)
                _ = gap := div_mul_cancel₀ gap (ne_of_gt hden)
            have hzt2_lt : |zt 2| < r := by
              rw [hzt2]
              have htri : |m 2 + t * (rT 2 - m 2)| ≤ |m 2| + |t * (rT 2 - m 2)| := abs_add_le _ _
              rw [abs_mul, abs_of_pos ht_pos] at htri
              dsimp [gap] at ht_step2
              linarith
            have ht_step0 : t * |rT 0 - p 0| < 1 / 2 := by
              have hle : t ≤ 1 / (2 * (|rT 0 - p 0| + 1)) :=
                le_trans (min_le_right _ _) (min_le_right _ _)
              have hden : 0 < 2 * (|rT 0 - p 0| + 1) := by positivity
              calc t * |rT 0 - p 0|
                  ≤ (1 / (2 * (|rT 0 - p 0| + 1))) * |rT 0 - p 0| :=
                    mul_le_mul_of_nonneg_right hle (abs_nonneg _)
                _ < (1 / (2 * (|rT 0 - p 0| + 1))) * (1 * (|rT 0 - p 0| + 1)) :=
                    mul_lt_mul_of_pos_left (by linarith) (div_pos one_pos hden)
                _ = 1 / 2 := by
                  have hne0 : |rT 0 - p 0| + 1 ≠ 0 := by positivity
                  field_simp [hne0]
            have ht_abs0 : |t * (rT 0 - p 0)| < 1 / 2 := by
              rw [abs_mul, abs_of_pos ht_pos]
              exact ht_step0
            rcases abs_lt.mp ht_abs0 with ⟨ht0_lo, ht0_hi⟩
            rcases hr_cases with rfl | rfl
            · simp only [show (1 : ℝ) ≠ 2 by norm_num, ↓reduceIte]
              have hmax_ge1 : 1 ≤ max (|zt 0 - 2|) (|zt 2|) := hzt_frame.1
              have hzt0_ge1 : 1 ≤ |zt 0 - 2| := by
                rcases le_max_iff.mp hmax_ge1 with h0 | h2
                · exact h0
                · linarith
              rw [hzt0] at hzt0_ge1
              rcases hs₀_cases with rfl | rfl
              · have hpos_arg : 0 ≤ 1 * 1 + t * (rT 0 - p 0) := by linarith
                rw [abs_of_nonneg hpos_arg] at hzt0_ge1
                have hge : 0 ≤ t * (rT 0 - p 0) := by linarith
                have hgt : 0 < rT 0 - p 0 := by
                  rcases lt_or_gt_of_ne hrT0_ne with hlt | hgt
                  · exfalso; nlinarith
                  · exact hgt
                linarith
              · have hneg_arg : (-1 : ℝ) * 1 + t * (rT 0 - p 0) ≤ 0 := by linarith
                rw [abs_of_nonpos hneg_arg] at hzt0_ge1
                have hle : t * (rT 0 - p 0) ≤ 0 := by linarith
                have hlt : rT 0 - p 0 < 0 := by
                  rcases lt_or_gt_of_ne hrT0_ne with hlt | hgt
                  · exact hlt
                  · exfalso; nlinarith
                linarith
            · simp only [↓reduceIte]
              have hzt0_le2 : |zt 0 - 2| ≤ 2 :=
                le_trans (le_max_left _ _) hzt_frame.2.1
              rw [hzt0] at hzt0_le2
              rcases abs_le.mp hzt0_le2 with ⟨hlo2, hhi2⟩
              rcases hs₀_cases with rfl | rfl
              · have hle : t * (rT 0 - p 0) ≤ 0 := by linarith
                have hlt : rT 0 - p 0 < 0 := by
                  rcases lt_or_gt_of_ne hrT0_ne with hlt | hgt
                  · exact hlt
                  · exfalso; nlinarith
                linarith
              · have hge : 0 ≤ t * (rT 0 - p 0) := by linarith
                have hgt : 0 < rT 0 - p 0 := by
                  rcases lt_or_gt_of_ne hrT0_ne with hlt | hgt
                  · exfalso; nlinarith
                  · exact hgt
                linarith
          have hS₂ := hSignV T₂ r₂ hT₂ hV₂
          have hS₁ := hSignV T₁ r₁ hT₁ hV₁
          have hprod0 : 0 < (r₂ 0 - p 0) * (r₁ 0 - p 0) := by
            have hs₀2 : s₀ * s₀ = 1 := by rcases hs₀_cases with rfl | rfl <;> norm_num
            have hmul : (s₀ * (r₂ 0 - p 0)) * (s₀ * (r₁ 0 - p 0)) =
                (r₂ 0 - p 0) * (r₁ 0 - p 0) := by linear_combination (r₂ 0 - p 0) * (r₁ 0 - p 0) * hs₀2
            rw [← hmul]
            rcases hr_cases with rfl | rfl
            · simp only [show (1 : ℝ) ≠ 2 by norm_num, ↓reduceIte] at hS₂ hS₁
              exact mul_pos hS₂ hS₁
            · simp only [↓reduceIte] at hS₂ hS₁
              exact mul_pos_of_neg_of_neg hS₂ hS₁
          have hsq_pos : 0 < (q 2 - p 2) ^ 2 := sq_pos_of_ne_zero hq2p2_ne
          have hprod_eq : side02 p q r₂ * side02 p q r₁ =
              (q 2 - p 2) ^ 2 * ((r₂ 0 - p 0) * (r₁ 0 - p 0)) := by
            dsimp only [side02]; rw [hpq0]; ring
          rw [hprod_eq]
          exact mul_pos hsq_pos hprod0
        · rw [hm_r.1] at hm_c2
          have hm0_lt : |m 0 - 2| < r := lt_of_le_of_ne (by rw [← hm_r.1]; exact le_max_left _ _)
            (fun h => hm_not_both ⟨h, hm_c2.symm⟩)
          have hm2 : m 2 = (p 2 + q 2) / 2 := by simp [m]; ring
          rcases abs_le.mp hp2_le with ⟨_, _⟩
          rcases abs_le.mp hq2_le with ⟨_, _⟩
          obtain ⟨s₂, hs₂_cases, hp2_s, hq2_s⟩ :
              ∃ s₂ : ℝ, (s₂ = 1 ∨ s₂ = -1) ∧ p 2 = s₂ * r ∧ q 2 = s₂ * r := by
            rcases (abs_eq (le_of_lt hr_pos)).mp hm_c2.symm with hpos | hneg
            · exact ⟨1, Or.inl rfl, by linarith, by linarith⟩
            · exact ⟨-1, Or.inr rfl, by linarith, by linarith⟩
          have hpq2 : q 2 - p 2 = 0 := by linarith
          have hq0p0_ne : q 0 - p 0 ≠ 0 := by
            intro h0; apply hpq_ne
            ext i; fin_cases i
            · change p 0 = q 0; linarith
            · change p 1 = q 1; rw [hp_r.2, hq_r.2]
            · change p 2 = q 2; linarith
          have hSignH : ∀ (T : AnnTri3) (rT : R3), T ∈ F_band →
              ({T.1, T.2.1, T.2.2} : Set R3) = {p, q, rT} →
              (if r = 2 then s₂ * (rT 2 - p 2) < 0 else 0 < s₂ * (rT 2 - p 2)) := by
            intro T rT hT hVT
            have hNC_T : ¬ Collinear ℝ ({p, q, rT} : Set R3) := hVT ▸ hNonCol_F T hT
            have hrT1 : rT 1 = 0 := (hVert_frame T hT rT (hVT ▸ by simp)).2.2
            obtain ⟨_, hd_ne, _⟩ := hCramer p q rT hp_r.2 hq_r.2 hrT1 hNC_T
            have hrT2_ne : rT 2 - p 2 ≠ 0 := by
              intro h0; apply hd_ne; dsimp [side02]; rw [hpq2, h0]; ring
            let gap : ℝ := r - |m 0 - 2|
            have hgap : 0 < gap := sub_pos.mpr hm0_lt
            let t : ℝ := min (1 / 2 : ℝ)
              (min (gap / (2 * (|rT 0 - m 0| + 1))) (1 / (2 * (|rT 2 - p 2| + 1))))
            have ht_pos : 0 < t := lt_min (by norm_num)
              (lt_min (div_pos hgap (by positivity)) (div_pos one_pos (by positivity)))
            have ht_le : t ≤ 1 / 2 := min_le_left _ _
            let zt : R3 := ((1 - t) / 2) • p + ((1 - t) / 2) • q + t • rT
            have hzt_T : zt ∈ annTriSet T := by
              dsimp only [annTriSet]; rw [hVT, hHull3]
              exact ⟨(1 - t) / 2, (1 - t) / 2, t, by linarith, by linarith, le_of_lt ht_pos, by ring, rfl⟩
            have hzt_frame : zt ∈ planarFrame 0 1 2 := hTri_frame T hT hzt_T
            have hzt0 : zt 0 - 2 = (m 0 - 2) + t * (rT 0 - m 0) := by simp [zt, m]; ring
            have hzt2 : zt 2 = s₂ * r + t * (rT 2 - p 2) := by
              have h1 : zt 2 = ((1 - t) / 2) * p 2 + ((1 - t) / 2) * q 2 + t * rT 2 := by simp [zt]
              rw [h1, show p 2 = s₂ * r by linarith, show q 2 = s₂ * r by linarith]; ring
            have ht_step0 : t * |rT 0 - m 0| < gap := by
              have hle : t ≤ gap / (2 * (|rT 0 - m 0| + 1)) :=
                le_trans (min_le_right _ _) (min_le_left _ _)
              have hden : 0 < 2 * (|rT 0 - m 0| + 1) := by positivity
              calc t * |rT 0 - m 0|
                  ≤ (gap / (2 * (|rT 0 - m 0| + 1))) * |rT 0 - m 0| :=
                    mul_le_mul_of_nonneg_right hle (abs_nonneg _)
                _ < (gap / (2 * (|rT 0 - m 0| + 1))) * (2 * (|rT 0 - m 0| + 1)) :=
                    mul_lt_mul_of_pos_left (by linarith [abs_nonneg (rT 0 - m 0)]) (div_pos hgap hden)
                _ = gap := div_mul_cancel₀ gap (ne_of_gt hden)
            have hzt0_lt : |zt 0 - 2| < r := by
              rw [hzt0]
              have htri : |(m 0 - 2) + t * (rT 0 - m 0)| ≤ |m 0 - 2| + |t * (rT 0 - m 0)| := abs_add_le _ _
              rw [abs_mul, abs_of_pos ht_pos] at htri
              dsimp [gap] at ht_step0
              linarith
            have ht_step2 : t * |rT 2 - p 2| < 1 / 2 := by
              have hle : t ≤ 1 / (2 * (|rT 2 - p 2| + 1)) :=
                le_trans (min_le_right _ _) (min_le_right _ _)
              have hden : 0 < 2 * (|rT 2 - p 2| + 1) := by positivity
              calc t * |rT 2 - p 2|
                  ≤ (1 / (2 * (|rT 2 - p 2| + 1))) * |rT 2 - p 2| :=
                    mul_le_mul_of_nonneg_right hle (abs_nonneg _)
                _ < (1 / (2 * (|rT 2 - p 2| + 1))) * (1 * (|rT 2 - p 2| + 1)) :=
                    mul_lt_mul_of_pos_left (by linarith) (div_pos one_pos hden)
                _ = 1 / 2 := by
                  have hne2 : |rT 2 - p 2| + 1 ≠ 0 := by positivity
                  field_simp [hne2]
            have ht_abs2 : |t * (rT 2 - p 2)| < 1 / 2 := by
              rw [abs_mul, abs_of_pos ht_pos]
              exact ht_step2
            rcases abs_lt.mp ht_abs2 with ⟨ht2_lo, ht2_hi⟩
            rcases hr_cases with rfl | rfl
            · simp only [show (1 : ℝ) ≠ 2 by norm_num, ↓reduceIte]
              have hmax_ge1 : 1 ≤ max (|zt 0 - 2|) (|zt 2|) := hzt_frame.1
              have hzt2_ge1 : 1 ≤ |zt 2| := by
                rcases le_max_iff.mp hmax_ge1 with h0 | h2
                · linarith
                · exact h2
              rw [hzt2] at hzt2_ge1
              rcases hs₂_cases with rfl | rfl
              · have hpos_arg : 0 ≤ 1 * 1 + t * (rT 2 - p 2) := by linarith
                rw [abs_of_nonneg hpos_arg] at hzt2_ge1
                have hge : 0 ≤ t * (rT 2 - p 2) := by linarith
                have hgt : 0 < rT 2 - p 2 := by
                  rcases lt_or_gt_of_ne hrT2_ne with hlt | hgt
                  · exfalso; nlinarith
                  · exact hgt
                linarith
              · have hneg_arg : (-1 : ℝ) * 1 + t * (rT 2 - p 2) ≤ 0 := by linarith
                rw [abs_of_nonpos hneg_arg] at hzt2_ge1
                have hle : t * (rT 2 - p 2) ≤ 0 := by linarith
                have hlt : rT 2 - p 2 < 0 := by
                  rcases lt_or_gt_of_ne hrT2_ne with hlt | hgt
                  · exact hlt
                  · exfalso; nlinarith
                linarith
            · simp only [↓reduceIte]
              have hzt2_le2 : |zt 2| ≤ 2 :=
                le_trans (le_max_right _ _) hzt_frame.2.1
              rw [hzt2] at hzt2_le2
              rcases abs_le.mp hzt2_le2 with ⟨hlo2, hhi2⟩
              rcases hs₂_cases with rfl | rfl
              · have hle : t * (rT 2 - p 2) ≤ 0 := by linarith
                have hlt : rT 2 - p 2 < 0 := by
                  rcases lt_or_gt_of_ne hrT2_ne with hlt | hgt
                  · exact hlt
                  · exfalso; nlinarith
                linarith
              · have hge : 0 ≤ t * (rT 2 - p 2) := by linarith
                have hgt : 0 < rT 2 - p 2 := by
                  rcases lt_or_gt_of_ne hrT2_ne with hlt | hgt
                  · exfalso; nlinarith
                  · exact hgt
                linarith
          have hS₂ := hSignH T₂ r₂ hT₂ hV₂
          have hS₁ := hSignH T₁ r₁ hT₁ hV₁
          have hprod2 : 0 < (r₂ 2 - p 2) * (r₁ 2 - p 2) := by
            have hs₂2 : s₂ * s₂ = 1 := by rcases hs₂_cases with rfl | rfl <;> norm_num
            have hmul : (s₂ * (r₂ 2 - p 2)) * (s₂ * (r₁ 2 - p 2)) =
                (r₂ 2 - p 2) * (r₁ 2 - p 2) := by linear_combination (r₂ 2 - p 2) * (r₁ 2 - p 2) * hs₂2
            rw [← hmul]
            rcases hr_cases with rfl | rfl
            · simp only [show (1 : ℝ) ≠ 2 by norm_num, ↓reduceIte] at hS₂ hS₁
              exact mul_pos hS₂ hS₁
            · simp only [↓reduceIte] at hS₂ hS₁
              exact mul_pos_of_neg_of_neg hS₂ hS₁
          have hsq_pos : 0 < (q 0 - p 0) ^ 2 := sq_pos_of_ne_zero hq0p0_ne
          have hprod_eq : side02 p q r₂ * side02 p q r₁ =
              (q 0 - p 0) ^ 2 * ((r₂ 2 - p 2) * (r₁ 2 - p 2)) := by
            dsimp only [side02]; rw [hpq2]; ring
          rw [hprod_eq]
          exact mul_pos hsq_pos hprod2
      have hpq_dir : (p, q) ∈ annDirEdges F_band := List.mem_flatMap.mpr ⟨T₁, hT₁, he_T₁⟩
      refine List.mem_filter.mpr ⟨hpq_dir, ?_⟩
      simp only [decide_eq_true_eq]
      rintro hqp_dir
      rcases List.mem_flatMap.mp hqp_dir with ⟨T₂, hT₂, he_T₂⟩
      have hpq_in_T₂ : p ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) ∧ q ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_T₂
        rcases he_T₂ with h | h | h
        · injection h with hq_e hp_e; subst hq_e hp_e; exact ⟨by simp, by simp⟩
        · injection h with hq_e hp_e; subst hq_e hp_e; exact ⟨by simp, by simp⟩
        · injection h with hq_e hp_e; subst hq_e hp_e; exact ⟨by simp, by simp⟩
      have hEqT : T₂ = T₁ := hUniqueT T₂ hT₂ hpq_in_T₂.1 hpq_in_T₂.2
      rw [hEqT] at he_T₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_T₁ he_T₂
      have hNC_T₁ := hNonCol_F T₁ hT₁
      rcases he_T₁ with h1 | h1 | h1 <;> rcases he_T₂ with h2 | h2 | h2
      · injection h1 with hp_e hq_e; injection h2 with hq_e' hp_e'
        exact hpq_ne (hp_e.trans hq_e'.symm)
      · injection h1 with hp_e hq_e; injection h2 with hq_e' hp_e'
        have heq : T₁.1 = T₁.2.2 := hp_e.symm.trans hp_e'
        apply hNC_T₁; rw [heq]
        have hs : ({T₁.2.2, T₁.2.1, T₁.2.2} : Set R3) = {T₁.2.2, T₁.2.1} := by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hs]; exact collinear_pair ℝ _ _
      · injection h1 with hp_e hq_e; injection h2 with hq_e' hp_e'
        have heq : T₁.2.1 = T₁.2.2 := hq_e.symm.trans hq_e'
        apply hNC_T₁; rw [heq]
        have hs : ({T₁.1, T₁.2.2, T₁.2.2} : Set R3) = {T₁.1, T₁.2.2} := by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hs]; exact collinear_pair ℝ _ _
      · injection h1 with hp_e hq_e; injection h2 with hq_e' hp_e'
        have heq : T₁.2.2 = T₁.1 := hq_e.symm.trans hq_e'
        apply hNC_T₁; rw [heq]; simpa using collinear_pair ℝ _ _
      · injection h1 with hp_e hq_e; injection h2 with hq_e' hp_e'
        exact hpq_ne (hp_e.trans hq_e'.symm)
      · injection h1 with hp_e hq_e; injection h2 with hq_e' hp_e'
        have heq : T₁.2.1 = T₁.1 := hp_e.symm.trans hp_e'
        apply hNC_T₁; rw [heq]; simpa using collinear_pair ℝ _ _
      · injection h1 with hp_e hq_e; injection h2 with hq_e' hp_e'
        have heq : T₁.2.2 = T₁.2.1 := hp_e.symm.trans hp_e'
        apply hNC_T₁; rw [heq]
        have hs : ({T₁.1, T₁.2.1, T₁.2.1} : Set R3) = {T₁.1, T₁.2.1} := by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hs]; exact collinear_pair ℝ _ _
      · injection h1 with hp_e hq_e; injection h2 with hq_e' hp_e'
        have heq : T₁.1 = T₁.2.1 := hq_e.symm.trans hq_e'
        apply hNC_T₁; rw [heq]; simpa using collinear_pair ℝ _ _
      · injection h1 with hp_e hq_e; injection h2 with hq_e' hp_e'
        exact hpq_ne (hp_e.trans hq_e'.symm)
    have hContM : Continuous (fun u : R3 => max (|u 0 - 2|) (|u 2|)) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).sub continuous_const).abs).max
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).abs)
    have hSameCompSeg : ∀ (p q y : R3) (r : ℝ), (r = 1 ∨ r = 2) →
        y ∈ segment ℝ p q → y ∈ planarFrameBdry 0 r →
        segment ℝ p q ⊆ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 →
        segment ℝ p q ⊆ planarFrameBdry 0 r := by
      intro p q y r hr hy_seg hy_r hSub
      let U₁ : Set R3 := {u : R3 | max (|u 0 - 2|) (|u 2|) < 3 / 2}
      let U₂ : Set R3 := {u : R3 | (3 / 2 : ℝ) < max (|u 0 - 2|) (|u 2|)}
      have hOpen1 : IsOpen U₁ := isOpen_lt hContM continuous_const
      have hOpen2 : IsOpen U₂ := isOpen_lt continuous_const hContM
      have hDisj : Disjoint U₁ U₂ := by
        rw [Set.disjoint_left]; intro u hu1 hu2
        change max (|u 0 - 2|) (|u 2|) < 3 / 2 at hu1
        change (3 / 2 : ℝ) < max (|u 0 - 2|) (|u 2|) at hu2
        linarith
      have hUnion : segment ℝ p q ⊆ U₁ ∪ U₂ := by
        intro u hu
        rcases hSub hu with hu1 | hu2
        · left; change max (|u 0 - 2|) (|u 2|) < 3 / 2; rw [hu1.1]; norm_num
        · right; change (3 / 2 : ℝ) < max (|u 0 - 2|) (|u 2|); rw [hu2.1]; norm_num
      rcases hr with rfl | rfl
      · have hInter : (segment ℝ p q ∩ U₁).Nonempty :=
          ⟨y, hy_seg, by change max (|y 0 - 2|) (|y 2|) < 3 / 2; rw [hy_r.1]; norm_num⟩
        have hSubU1 := (convex_segment p q).isPreconnected.subset_left_of_subset_union
          hOpen1 hOpen2 hDisj hUnion hInter
        intro u hu
        rcases hSub hu with hu1 | hu2
        · exact hu1
        · exfalso
          have huU1 : max (|u 0 - 2|) (|u 2|) < 3 / 2 := hSubU1 hu
          rw [hu2.1] at huU1; norm_num at huU1
      · have hUnion' : segment ℝ p q ⊆ U₂ ∪ U₁ := fun u hu => (hUnion hu).symm
        have hInter : (segment ℝ p q ∩ U₂).Nonempty :=
          ⟨y, hy_seg, by change (3 / 2 : ℝ) < max (|y 0 - 2|) (|y 2|); rw [hy_r.1]; norm_num⟩
        have hSubU2 := (convex_segment p q).isPreconnected.subset_left_of_subset_union
          hOpen2 hOpen1 hDisj.symm hUnion' hInter
        intro u hu
        rcases hSub hu with hu1 | hu2
        · exfalso
          have huU2 : (3 / 2 : ℝ) < max (|u 0 - 2|) (|u 2|) := hSubU2 hu
          rw [hu1.1] at huU2; norm_num at huU2
        · exact hu2
    have hOpenSideMem : ∀ (r : ℝ) (y : R3), (r = 1 ∨ r = 2) →
        y ∈ planarFrameBdry 0 r → y ∉ annSurfVerts F_band →
        ¬ (|y 0 - 2| = r ∧ |y 2| = r) →
        y ∈ annBdryCarrier F_band := by
      intro r y hr_cases hy_r hy_not_vert hy_not_corner
      have hr_pos : 0 < r := by rcases hr_cases with rfl | rfl <;> norm_num
      have hy_frame : y ∈ planarFrame 0 1 2 := by
        rcases hr_cases with rfl | rfl
        · exact ⟨by rw [hy_r.1], by rw [hy_r.1]; norm_num, hy_r.2⟩
        · exact ⟨by rw [hy_r.1]; norm_num, by rw [hy_r.1], hy_r.2⟩
      have hy_car : y ∈ annSurfCarrier F_band := by rwa [hCar_F]
      rcases hy_car with ⟨T, hT, hy_T⟩
      rcases T with ⟨p₀, p₁, p₂⟩
      have hy_w := (hHull3 p₀ p₁ p₂ y).mp hy_T
      rcases hy_w with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hy_eq⟩
      have hNotAllPos : ¬ (0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂) := by
        rintro ⟨hw₀_pos, hw₁_pos, hw₂_pos⟩
        have hp₀1 : p₀ 1 = 0 := (hVert_frame (p₀, p₁, p₂) hT p₀ (by simp)).2.2
        have hp₁1 : p₁ 1 = 0 := (hVert_frame (p₀, p₁, p₂) hT p₁ (by simp)).2.2
        have hp₂1 : p₂ 1 = 0 := (hVert_frame (p₀, p₁, p₂) hT p₂ (by simp)).2.2
        obtain ⟨_, _, hDecomp⟩ := hCramer p₀ p₁ p₂ hp₀1 hp₁1 hp₂1 (hNonCol_F (p₀, p₁, p₂) hT)
        have hEscape : ∃ η : R3, η 1 = 0 ∧ ∃ δ_esc : ℝ, 0 < δ_esc ∧
            ∀ s : ℝ, 0 < s → s < δ_esc → y + s • η ∉ planarFrame 0 1 2 := by
          rcases max_choice (|y 0 - 2|) (|y 2|) with hy_c0 | hy_c2
          · rw [hy_r.1] at hy_c0
            have hy2_lt : |y 2| < r := lt_of_le_of_ne (by rw [← hy_r.1]; exact le_max_right _ _)
              (fun h => hy_not_corner ⟨hy_c0.symm, h⟩)
            obtain ⟨s₀, hs₀, hy0_s⟩ : ∃ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) ∧ y 0 - 2 = s₀ * r := by
              rcases (abs_eq (le_of_lt hr_pos)).mp hy_c0.symm with hpos | hneg
              · exact ⟨1, Or.inl rfl, by linarith⟩
              · exact ⟨-1, Or.inr rfl, by linarith⟩
            let dir : ℝ := if r = 2 then s₀ else -s₀
            refine ⟨BraidClosure.mkR3 dir 0 0, by simp [BraidClosure.mkR3], min (1 / 2) (r - |y 2|),
              lt_min (by norm_num) (sub_pos.mpr hy2_lt), ?_⟩
            intro s hs_pos hs_lt hmem
            have hys2 : (y + s • BraidClosure.mkR3 dir 0 0) 2 = y 2 := by simp [BraidClosure.mkR3]
            rcases hr_cases with rfl | rfl
            · have habs0 : |(y + s • BraidClosure.mkR3 dir 0 0) 0 - 2| = 1 - s := by
                have hys0 : (y + s • BraidClosure.mkR3 dir 0 0) 0 - 2 = s₀ * 1 + s * -s₀ := by
                  dsimp [dir]; simp [BraidClosure.mkR3]; linarith
                rw [hys0]
                have hs_half : s < 1 / 2 := lt_of_lt_of_le hs_lt (min_le_left _ _)
                rcases hs₀ with rfl | rfl
                · rw [show (1 : ℝ) * 1 + s * -1 = 1 - s by ring, abs_of_nonneg (by linarith)]
                · rw [show (-1 : ℝ) * 1 + s * - -1 = -(1 - s) by ring, abs_neg, abs_of_nonneg (by linarith)]
              have hge1 := hmem.1
              rw [habs0, hys2] at hge1
              rcases le_max_iff.mp hge1 with h0 | h2 <;> linarith
            · have habs0 : |(y + s • BraidClosure.mkR3 dir 0 0) 0 - 2| = 2 + s := by
                have hys0 : (y + s • BraidClosure.mkR3 dir 0 0) 0 - 2 = s₀ * 2 + s * s₀ := by
                  dsimp [dir]; simp [BraidClosure.mkR3]; linarith
                rw [hys0]
                rcases hs₀ with rfl | rfl
                · rw [show (1 : ℝ) * 2 + s * 1 = 2 + s by ring, abs_of_nonneg (by linarith)]
                · rw [show (-1 : ℝ) * 2 + s * -1 = -(2 + s) by ring, abs_neg, abs_of_nonneg (by linarith)]
              have hle2 : |(y + s • BraidClosure.mkR3 dir 0 0) 0 - 2| ≤ 2 :=
                le_trans (le_max_left _ _) hmem.2.1
              linarith
          · rw [hy_r.1] at hy_c2
            have hy0_lt : |y 0 - 2| < r := lt_of_le_of_ne (by rw [← hy_r.1]; exact le_max_left _ _)
              (fun h => hy_not_corner ⟨h, hy_c2.symm⟩)
            obtain ⟨s₂, hs₂, hy2_s⟩ : ∃ s₂ : ℝ, (s₂ = 1 ∨ s₂ = -1) ∧ y 2 = s₂ * r := by
              rcases (abs_eq (le_of_lt hr_pos)).mp hy_c2.symm with hpos | hneg
              · exact ⟨1, Or.inl rfl, by linarith⟩
              · exact ⟨-1, Or.inr rfl, by linarith⟩
            let dir : ℝ := if r = 2 then s₂ else -s₂
            refine ⟨BraidClosure.mkR3 0 0 dir, by simp [BraidClosure.mkR3], min (1 / 2) (r - |y 0 - 2|),
              lt_min (by norm_num) (sub_pos.mpr hy0_lt), ?_⟩
            intro s hs_pos hs_lt hmem
            have hys0 : (y + s • BraidClosure.mkR3 0 0 dir) 0 - 2 = y 0 - 2 := by simp [BraidClosure.mkR3]
            rcases hr_cases with rfl | rfl
            · have habs2 : |(y + s • BraidClosure.mkR3 0 0 dir) 2| = 1 - s := by
                have hys2 : (y + s • BraidClosure.mkR3 0 0 dir) 2 = s₂ * 1 + s * -s₂ := by
                  dsimp [dir]; simp [BraidClosure.mkR3]; linarith
                rw [hys2]
                have hs_half : s < 1 / 2 := lt_of_lt_of_le hs_lt (min_le_left _ _)
                rcases hs₂ with rfl | rfl
                · rw [show (1 : ℝ) * 1 + s * -1 = 1 - s by ring, abs_of_nonneg (by linarith)]
                · rw [show (-1 : ℝ) * 1 + s * - -1 = -(1 - s) by ring, abs_neg, abs_of_nonneg (by linarith)]
              have hge1 := hmem.1
              rw [hys0, habs2] at hge1
              rcases le_max_iff.mp hge1 with h0 | h2 <;> linarith
            · have habs2 : |(y + s • BraidClosure.mkR3 0 0 dir) 2| = 2 + s := by
                have hys2 : (y + s • BraidClosure.mkR3 0 0 dir) 2 = s₂ * 2 + s * s₂ := by
                  dsimp [dir]; simp [BraidClosure.mkR3]; linarith
                rw [hys2]
                rcases hs₂ with rfl | rfl
                · rw [show (1 : ℝ) * 2 + s * 1 = 2 + s by ring, abs_of_nonneg (by linarith)]
                · rw [show (-1 : ℝ) * 2 + s * -1 = -(2 + s) by ring, abs_neg, abs_of_nonneg (by linarith)]
              have hle2 : |(y + s • BraidClosure.mkR3 0 0 dir) 2| ≤ 2 :=
                le_trans (le_max_right _ _) hmem.2.1
              linarith
        obtain ⟨η, hη1, δ_esc, hδ_esc, hOut⟩ := hEscape
        let d₁ : ℝ := side02 p₀ p₁ p₂
        let β : ℝ := (η 0 * (p₂ 2 - p₀ 2) - η 2 * (p₂ 0 - p₀ 0)) / d₁
        let γ : ℝ := ((p₁ 0 - p₀ 0) * η 2 - (p₁ 2 - p₀ 2) * η 0) / d₁
        have hη_eq : η = β • (p₁ - p₀) + γ • (p₂ - p₀) := hDecomp η hη1
        let wmin : ℝ := min w₀ (min w₁ w₂)
        have hwmin_pos : 0 < wmin := lt_min hw₀_pos (lt_min hw₁_pos hw₂_pos)
        let s_max : ℝ := min δ_esc (wmin / (|β| + |γ| + 1))
        have hs_max_pos : 0 < s_max := lt_min hδ_esc (div_pos hwmin_pos (by positivity))
        let s : ℝ := s_max / 2
        have hs_pos : 0 < s := half_pos hs_max_pos
        have hs_lt_esc : s < δ_esc := lt_of_lt_of_le (half_lt_self hs_max_pos) (min_le_left _ _)
        have hs_w : s * (|β| + |γ| + 1) ≤ wmin := by
          have hle : s ≤ wmin / (|β| + |γ| + 1) :=
            le_trans (le_of_lt (half_lt_self hs_max_pos)) (min_le_right _ _)
          have hden : 0 < |β| + |γ| + 1 := by positivity
          calc s * (|β| + |γ| + 1)
              ≤ (wmin / (|β| + |γ| + 1)) * (|β| + |γ| + 1) :=
                mul_le_mul_of_nonneg_right hle (le_of_lt hden)
            _ = wmin := div_mul_cancel₀ wmin (ne_of_gt hden)
        have hys_in_T : y + s • η ∈ annTriSet (p₀, p₁, p₂) := by
          dsimp only [annTriSet]; rw [hHull3]
          refine ⟨w₀ - s * (β + γ), w₁ + s * β, w₂ + s * γ, ?_, ?_, ?_, by linarith, ?_⟩
          · have hw₀_ge : wmin ≤ w₀ := min_le_left _ _
            nlinarith [le_abs_self β, le_abs_self γ, abs_nonneg β, abs_nonneg γ]
          · have hw₁_ge : wmin ≤ w₁ := le_trans (min_le_right _ _) (min_le_left _ _)
            nlinarith [neg_abs_le β, abs_nonneg β, abs_nonneg γ]
          · have hw₂_ge : wmin ≤ w₂ := le_trans (min_le_right _ _) (min_le_right _ _)
            nlinarith [neg_abs_le γ, abs_nonneg β, abs_nonneg γ]
          · rw [hy_eq, hη_eq]; module
        exact hOut s hs_pos hs_lt_esc (hTri_frame (p₀, p₁, p₂) hT hys_in_T)
      have hp₀_vert : p₀ ∈ annSurfVerts F_band := by
        simp only [annSurfVerts, @List.mem_dedup R3 (Classical.decEq R3)]
        exact List.mem_flatMap.mpr ⟨(p₀, p₁, p₂), hT, by simp⟩
      have hp₁_vert : p₁ ∈ annSurfVerts F_band := by
        simp only [annSurfVerts, @List.mem_dedup R3 (Classical.decEq R3)]
        exact List.mem_flatMap.mpr ⟨(p₀, p₁, p₂), hT, by simp⟩
      have hp₂_vert : p₂ ∈ annSurfVerts F_band := by
        simp only [annSurfVerts, @List.mem_dedup R3 (Classical.decEq R3)]
        exact List.mem_flatMap.mpr ⟨(p₀, p₁, p₂), hT, by simp⟩
      have hFinishEdge : ∀ (p q : R3) (lam : ℝ),
          (p, q) ∈ ([(p₀, p₁), (p₁, p₂), (p₂, p₀)] : List (R3 × R3)) →
          0 < lam → lam < 1 → y = (1 - lam) • p + lam • q →
          y ∈ annBdryCarrier F_band := by
        intro p q lam he_T hlam0 hlam1 hy_pq
        obtain ⟨_, hVT⟩ := hEmitThird (p₀, p₁, p₂) p q he_T
        have hp_T : p ∈ annTriSet (p₀, p₁, p₂) := subset_convexHull ℝ _ (hVT ▸ by simp)
        have hq_T : q ∈ annTriSet (p₀, p₁, p₂) := subset_convexHull ℝ _ (hVT ▸ by simp)
        have hSeg_12 : segment ℝ p q ⊆ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 :=
          hExtrem_F (p₀, p₁, p₂) hT p hp_T q hq_T lam ⟨hlam0, hlam1⟩ (hy_pq ▸ hy_r |> fun h => by
            rcases hr_cases with rfl | rfl <;> [exact Or.inl h; exact Or.inr h])
        have hy_seg : y ∈ segment ℝ p q :=
          ⟨1 - lam, lam, by linarith, le_of_lt hlam0, by ring, hy_pq.symm⟩
        have hSeg_r : segment ℝ p q ⊆ planarFrameBdry 0 r :=
          hSameCompSeg p q y r hr_cases hy_seg hy_r hSeg_12
        have hpq_bdry : (p, q) ∈ annBdryEdges F_band :=
          hBdryExpose (p₀, p₁, p₂) p q r hT hr_cases he_T hSeg_r
        exact ⟨(p, q), hpq_bdry, hy_seg⟩
      rcases eq_or_lt_of_le hw₀ with hw₀0 | hw₀_pos
      · subst hw₀0
        rcases eq_or_lt_of_le hw₁ with hw₁0 | hw₁_pos
        · subst hw₁0
          have hw₂1 : w₂ = 1 := by linarith
          rw [hw₂1] at hy_eq; simp at hy_eq
          exact absurd (hy_eq ▸ hp₂_vert) hy_not_vert
        · rcases eq_or_lt_of_le hw₂ with hw₂0 | hw₂_pos
          · subst hw₂0
            have hw₁1 : w₁ = 1 := by linarith
            rw [hw₁1] at hy_eq; simp at hy_eq
            exact absurd (hy_eq ▸ hp₁_vert) hy_not_vert
          · have hw₁_eq : w₁ = 1 - w₂ := by linarith
            refine hFinishEdge p₁ p₂ w₂ (by simp) hw₂_pos (by linarith) ?_
            rw [hy_eq, hw₁_eq]; simp
      · rcases eq_or_lt_of_le hw₁ with hw₁0 | hw₁_pos
        · subst hw₁0
          rcases eq_or_lt_of_le hw₂ with hw₂0 | hw₂_pos
          · subst hw₂0
            have hw₀1 : w₀ = 1 := by linarith
            rw [hw₀1] at hy_eq; simp at hy_eq
            exact absurd (hy_eq ▸ hp₀_vert) hy_not_vert
          · have hw₂_eq : w₂ = 1 - w₀ := by linarith
            refine hFinishEdge p₂ p₀ w₀ (by simp) hw₀_pos (by linarith) ?_
            rw [hy_eq, hw₂_eq]; module
        · rcases eq_or_lt_of_le hw₂ with hw₂0 | hw₂_pos
          · subst hw₂0
            have hw₀_eq : w₀ = 1 - w₁ := by linarith
            refine hFinishEdge p₀ p₁ w₁ (by simp) hw₁_pos (by linarith) ?_
            rw [hy_eq, hw₀_eq]; simp
          · exact absurd ⟨hw₀_pos, hw₁_pos, hw₂_pos⟩ hNotAllPos
    have hClosedBdryCar : IsClosed (annBdryCarrier F_band) := by
      have hComp : ∀ (L : List (R3 × R3)), IsCompact {y : R3 | ∃ e ∈ L, y ∈ segment ℝ e.1 e.2} := by
        intro L
        induction L with
        | nil =>
          have hEmpty : {y : R3 | ∃ e ∈ ([] : List (R3 × R3)), y ∈ segment ℝ e.1 e.2} = ∅ := by
            ext y; simp
          rw [hEmpty]; exact isCompact_empty
        | cons e es ih =>
          have hEq : {y : R3 | ∃ e' ∈ e :: es, y ∈ segment ℝ e'.1 e'.2} =
              segment ℝ e.1 e.2 ∪ {y : R3 | ∃ e' ∈ es, y ∈ segment ℝ e'.1 e'.2} := by
            ext y; simp
          rw [hEq, ← hHullPair e.1 e.2]
          have hFin : ({e.1, e.2} : Set R3).Finite := (Set.finite_singleton e.2).insert e.1
          exact (Set.Finite.isCompact_convexHull ℝ hFin).union ih
      exact (hComp (annBdryEdges F_band)).isClosed
    have hConj2 : annBdryCarrier F_band = planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
      apply Set.Subset.antisymm
      · rintro y ⟨e, he, hy⟩
        exact hConj1 e he hy
      · intro y₀ hy₀
        obtain ⟨r, hr_cases, hy₀_r⟩ : ∃ r : ℝ, (r = 1 ∨ r = 2) ∧ y₀ ∈ planarFrameBdry 0 r := by
          rcases hy₀ with h1 | h2
          · exact ⟨1, Or.inl rfl, h1⟩
          · exact ⟨2, Or.inr rfl, h2⟩
        have hr_pos : 0 < r := by rcases hr_cases with rfl | rfl <;> norm_num
        rw [← hClosedBdryCar.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        let N : ℕ := (annSurfVerts F_band).length
        let δ : ℝ := min (ε / 2) (r / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hr_pos)
        have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        have hδ_le_r2 : δ ≤ r / 2 := min_le_right _ _
        have hPigeonhole : ∀ γ : Fin (N + 1) → R3, Function.Injective γ →
            ∃ k : Fin (N + 1), γ k ∉ annSurfVerts F_band := by
          intro γ hInj
          by_contra hall
          push_neg at hall
          letI : DecidableEq R3 := Classical.decEq R3
          have hSub : Finset.univ.image γ ⊆ (annSurfVerts F_band).toFinset := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
            exact List.mem_toFinset.mpr (hall k)
          have hcard1 : (Finset.univ.image γ).card = N + 1 := by
            rw [Finset.card_image_of_injective _ hInj, Finset.card_fin]
          have hcard2 : (Finset.univ.image γ).card ≤ N :=
            le_trans (Finset.card_le_card hSub) (List.toFinset_card_le (annSurfVerts F_band))
          omega
        have hy₀_max : max (|y₀ 0 - 2|) (|y₀ 2|) = r := hy₀_r.1
        have hy₀1 : y₀ 1 = 0 := hy₀_r.2
        have hy₀0_le : |y₀ 0 - 2| ≤ r := by rw [← hy₀_max]; exact le_max_left _ _
        have hy₀2_le : |y₀ 2| ≤ r := by rw [← hy₀_max]; exact le_max_right _ _
        rcases max_choice (|y₀ 0 - 2|) (|y₀ 2|) with hc0 | hc2
        · rw [hy₀_max] at hc0
          let sdir : ℝ := if 0 ≤ y₀ 2 then -1 else 1
          have hsdir_ne : sdir ≠ 0 := by dsimp [sdir]; split_ifs <;> norm_num
          have hsdir_sq : sdir ^ 2 = 1 := by dsimp [sdir]; split_ifs <;> norm_num
          let θ : Fin (N + 1) → ℝ := fun k => (((k.val : ℝ) + 1) / ((N : ℝ) + 2)) * δ
          let γ : Fin (N + 1) → R3 := fun k => BraidClosure.mkR3 (y₀ 0) 0 (y₀ 2 + sdir * θ k)
          have hInj : Function.Injective γ := by
            intro k₁ k₂ hEq
            have h2 : (γ k₁) 2 = (γ k₂) 2 := congrArg (fun u : R3 => u 2) hEq
            simp only [γ, BraidClosure.mkR3, θ] at h2
            have hden_ne : (N : ℝ) + 2 ≠ 0 := by positivity
            have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
            have hk_eq : (k₁.val : ℝ) = (k₂.val : ℝ) := by
              have h3 : (((k₁.val : ℝ) + 1) / ((N : ℝ) + 2)) * δ =
                  (((k₂.val : ℝ) + 1) / ((N : ℝ) + 2)) * δ :=
                mul_left_cancel₀ hsdir_ne (add_left_cancel h2)
              have h4 : ((k₁.val : ℝ) + 1) / ((N : ℝ) + 2) =
                  ((k₂.val : ℝ) + 1) / ((N : ℝ) + 2) := mul_right_cancel₀ hδ_ne h3
              have h5 : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 1 :=
                (div_left_inj' hden_ne).mp h4
              linarith
            exact Fin.ext (Nat.cast_injective hk_eq)
          obtain ⟨k, hk_not_vert⟩ := hPigeonhole γ hInj
          have hθ_pos : 0 < θ k := by
            dsimp [θ]; exact mul_pos (div_pos (by positivity) (by positivity)) hδ_pos
          have hθ_lt_δ : θ k < δ := by
            dsimp [θ]
            have hlt1 : ((k.val : ℝ) + 1) / ((N : ℝ) + 2) < 1 := by
              rw [div_lt_one (by positivity)]
              have hk_lt : (k.val : ℝ) < (N : ℝ) + 1 := by exact_mod_cast k.isLt
              linarith
            nlinarith
          have hγ2_lt : |(γ k) 2| < r := by
            have hc : (γ k) 2 = y₀ 2 + sdir * θ k := by simp [γ, BraidClosure.mkR3]
            rw [hc]
            rcases abs_le.mp hy₀2_le with ⟨hlo, hhi⟩
            by_cases hy2_nn : 0 ≤ y₀ 2
            · have hs : sdir = -1 := if_pos hy2_nn
              rw [hs, abs_lt]; constructor <;> linarith
            · have hs : sdir = 1 := if_neg hy2_nn
              rw [hs, abs_lt]; constructor <;> linarith
          have hγ0_eq : |(γ k) 0 - 2| = r := by
            have hc : (γ k) 0 = y₀ 0 := by simp [γ, BraidClosure.mkR3]
            rw [hc]; exact hc0.symm
          have hγ_r : γ k ∈ planarFrameBdry 0 r := by
            refine ⟨?_, by simp [γ, BraidClosure.mkR3]⟩
            rw [hγ0_eq, max_eq_left (le_of_lt hγ2_lt)]
          have hγ_not_corner : ¬ (|(γ k) 0 - 2| = r ∧ |(γ k) 2| = r) :=
            fun ⟨_, h2⟩ => (ne_of_lt hγ2_lt) h2
          have hγ_mem : γ k ∈ annBdryCarrier F_band :=
            hOpenSideMem r (γ k) hr_cases hγ_r hk_not_vert hγ_not_corner
          refine ⟨γ k, hγ_mem, ?_⟩
          rw [dist_eq_norm]
          have hnorm_sq : ‖y₀ - γ k‖ ^ 2 = (θ k) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
            have d0 : (y₀ - γ k).ofLp 0 = 0 := by change y₀ 0 - (γ k) 0 = 0; simp [γ, BraidClosure.mkR3]
            have d1 : (y₀ - γ k).ofLp 1 = 0 := by change y₀ 1 - (γ k) 1 = 0; simp [γ, BraidClosure.mkR3, hy₀1]
            have d2 : (y₀ - γ k).ofLp 2 = -(sdir * θ k) := by
              change y₀ 2 - (γ k) 2 = -(sdir * θ k); simp [γ, BraidClosure.mkR3]
            rw [d0, d1, d2]
            simp only [Real.norm_eq_abs, sq_abs]
            linear_combination (θ k) ^ 2 * hsdir_sq
          have hnorm_eq : ‖y₀ - γ k‖ = θ k := by
            nlinarith [norm_nonneg (y₀ - γ k)]
          linarith
        · rw [hy₀_max] at hc2
          let sdir : ℝ := if 0 ≤ y₀ 0 - 2 then -1 else 1
          have hsdir_ne : sdir ≠ 0 := by dsimp [sdir]; split_ifs <;> norm_num
          have hsdir_sq : sdir ^ 2 = 1 := by dsimp [sdir]; split_ifs <;> norm_num
          let θ : Fin (N + 1) → ℝ := fun k => (((k.val : ℝ) + 1) / ((N : ℝ) + 2)) * δ
          let γ : Fin (N + 1) → R3 := fun k => BraidClosure.mkR3 (y₀ 0 + sdir * θ k) 0 (y₀ 2)
          have hInj : Function.Injective γ := by
            intro k₁ k₂ hEq
            have h0 : (γ k₁) 0 = (γ k₂) 0 := congrArg (fun u : R3 => u 0) hEq
            simp only [γ, BraidClosure.mkR3, θ] at h0
            have hden_ne : (N : ℝ) + 2 ≠ 0 := by positivity
            have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
            have hk_eq : (k₁.val : ℝ) = (k₂.val : ℝ) := by
              have h3 : (((k₁.val : ℝ) + 1) / ((N : ℝ) + 2)) * δ =
                  (((k₂.val : ℝ) + 1) / ((N : ℝ) + 2)) * δ :=
                mul_left_cancel₀ hsdir_ne (add_left_cancel h0)
              have h4 : ((k₁.val : ℝ) + 1) / ((N : ℝ) + 2) =
                  ((k₂.val : ℝ) + 1) / ((N : ℝ) + 2) := mul_right_cancel₀ hδ_ne h3
              have h5 : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 1 :=
                (div_left_inj' hden_ne).mp h4
              linarith
            exact Fin.ext (Nat.cast_injective hk_eq)
          obtain ⟨k, hk_not_vert⟩ := hPigeonhole γ hInj
          have hθ_pos : 0 < θ k := by
            dsimp [θ]; exact mul_pos (div_pos (by positivity) (by positivity)) hδ_pos
          have hθ_lt_δ : θ k < δ := by
            dsimp [θ]
            have hlt1 : ((k.val : ℝ) + 1) / ((N : ℝ) + 2) < 1 := by
              rw [div_lt_one (by positivity)]
              have hk_lt : (k.val : ℝ) < (N : ℝ) + 1 := by exact_mod_cast k.isLt
              linarith
            nlinarith
          have hγ0_lt : |(γ k) 0 - 2| < r := by
            have hc : (γ k) 0 - 2 = (y₀ 0 - 2) + sdir * θ k := by simp [γ, BraidClosure.mkR3]; ring
            rw [hc]
            rcases abs_le.mp hy₀0_le with ⟨hlo, hhi⟩
            by_cases hy0_nn : 0 ≤ y₀ 0 - 2
            · have hs : sdir = -1 := if_pos hy0_nn
              rw [hs, abs_lt]; constructor <;> linarith
            · have hs : sdir = 1 := if_neg hy0_nn
              rw [hs, abs_lt]; constructor <;> linarith
          have hγ2_eq : |(γ k) 2| = r := by
            have hc : (γ k) 2 = y₀ 2 := by simp [γ, BraidClosure.mkR3]
            rw [hc]; exact hc2.symm
          have hγ_r : γ k ∈ planarFrameBdry 0 r := by
            refine ⟨?_, by simp [γ, BraidClosure.mkR3]⟩
            rw [hγ2_eq, max_eq_right (le_of_lt hγ0_lt)]
          have hγ_not_corner : ¬ (|(γ k) 0 - 2| = r ∧ |(γ k) 2| = r) :=
            fun ⟨h0, _⟩ => (ne_of_lt hγ0_lt) h0
          have hγ_mem : γ k ∈ annBdryCarrier F_band :=
            hOpenSideMem r (γ k) hr_cases hγ_r hk_not_vert hγ_not_corner
          refine ⟨γ k, hγ_mem, ?_⟩
          rw [dist_eq_norm]
          have hnorm_sq : ‖y₀ - γ k‖ ^ 2 = (θ k) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
            have d0 : (y₀ - γ k).ofLp 0 = -(sdir * θ k) := by
              change y₀ 0 - (γ k) 0 = -(sdir * θ k); simp [γ, BraidClosure.mkR3]
            have d1 : (y₀ - γ k).ofLp 1 = 0 := by change y₀ 1 - (γ k) 1 = 0; simp [γ, BraidClosure.mkR3, hy₀1]
            have d2 : (y₀ - γ k).ofLp 2 = 0 := by change y₀ 2 - (γ k) 2 = 0; simp [γ, BraidClosure.mkR3]
            rw [d0, d1, d2]
            simp only [Real.norm_eq_abs, sq_abs]
            linear_combination (θ k) ^ 2 * hsdir_sq
          have hnorm_eq : ‖y₀ - γ k‖ = θ k := by
            nlinarith [norm_nonneg (y₀ - γ k)]
          linarith
    exact ⟨hConj1, hConj2⟩
  
  
  
  have h_s3 : ∀ (F_band : List AnnTri3),
      (∀ T ∈ F_band, ¬ Collinear ℝ ({T.1, T.2.1, T.2.2} : Set R3)) →
      (∀ T₁ ∈ F_band, ∀ T₂ ∈ F_band,
        annTriSet T₁ ∩ annTriSet T₂ =
          convexHull ℝ (({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3))) →
      (∀ e ∈ annBdryEdges F_band,
        segment ℝ e.1 e.2 ⊆ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2) →
      ∀ p ∈ annSurfVerts F_band, ∀ q₁ q₂ q₃ : R3,
        q₁ ≠ q₂ → q₂ ≠ q₃ → q₁ ≠ q₃ →
        ((p, q₁) ∈ annBdryEdges F_band ∨ (q₁, p) ∈ annBdryEdges F_band) →
        ((p, q₂) ∈ annBdryEdges F_band ∨ (q₂, p) ∈ annBdryEdges F_band) →
        ¬ ((p, q₃) ∈ annBdryEdges F_band ∨ (q₃, p) ∈ annBdryEdges F_band) := by
    clear h_s2 h_s1 hSub_band hCar_band hConf_band hNoPillow_band hNonCol_band hDirNodup_band
      hNodup_band hAff_Λ hBdry_Λ hBij_Λ hAff_E_rim hCar_rim hInj_E S_band T_rim Λ_rim E_Δ hFrameZero
    intro F_band hNonCol_F hConf_F hSegBdry
    classical
    have hWedge : ∀ (p x y z : R3), ¬ Collinear ℝ ({p, x, y} : Set R3) →
        z ∈ segment ℝ p x → z ∈ segment ℝ p y → z = p := by
      intro p x y z hNC hzx hzy
      rcases hzx with ⟨a₁, b₁, _, _, hab₁, rfl⟩
      rcases hzy with ⟨a₂, b₂, _, _, hab₂, hEq⟩
      by_cases hb₁ : b₁ = 0
      · have ha₁ : a₁ = 1 := by linarith
        rw [ha₁, hb₁]; simp
      · exfalso
        have hdiff : b₁ • (x - p) = b₂ • (y - p) := by
          have ha₁ : a₁ = 1 - b₁ := by linarith
          have ha₂ : a₂ = 1 - b₂ := by linarith
          calc b₁ • (x - p) = ((1 - b₁) • p + b₁ • x) - p := by module
            _ = (a₁ • p + b₁ • x) - p := by rw [ha₁]
            _ = (a₂ • p + b₂ • y) - p := by rw [← hEq]
            _ = ((1 - b₂) • p + b₂ • y) - p := by rw [ha₂]
            _ = b₂ • (y - p) := by module
        have hxp : x = (b₂ / b₁) • (y - p) + p := by
          have h1 : x - p = (b₁⁻¹ * b₂) • (y - p) := by
            calc x - p = b₁⁻¹ • (b₁ • (x - p)) := by rw [inv_smul_smul₀ hb₁]
              _ = b₁⁻¹ • (b₂ • (y - p)) := by rw [hdiff]
              _ = (b₁⁻¹ * b₂) • (y - p) := by rw [smul_smul]
          calc x = (x - p) + p := by abel
            _ = (b₁⁻¹ * b₂) • (y - p) + p := by rw [h1]
            _ = (b₂ / b₁) • (y - p) + p := by rw [div_eq_inv_mul]
        apply hNC
        rw [collinear_iff_of_mem (by simp : p ∈ ({p, x, y} : Set R3))]
        refine ⟨y - p, ?_⟩
        rintro w (rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨b₂ / b₁, by rw [vadd_eq_add]; exact hxp⟩
        · exact ⟨1, by rw [vadd_eq_add]; module⟩
    have hIncProps : ∀ (p q : R3),
        ((p, q) ∈ annBdryEdges F_band ∨ (q, p) ∈ annBdryEdges F_band) →
        p ≠ q ∧ segment ℝ p q ⊆ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 ∧
        ∃ T ∈ F_band, p ∈ ({T.1, T.2.1, T.2.2} : Set R3) ∧ q ∈ ({T.1, T.2.1, T.2.2} : Set R3) := by
      intro p q hInc
      have hDirAndSeg : ((p, q) ∈ annDirEdges F_band ∨ (q, p) ∈ annDirEdges F_band) ∧
          segment ℝ p q ⊆ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := by
        rcases hInc with hpq | hqp
        · exact ⟨Or.inl (List.mem_of_mem_filter hpq), hSegBdry (p, q) hpq⟩
        · refine ⟨Or.inr (List.mem_of_mem_filter hqp), ?_⟩
          rw [segment_symm ℝ p q]
          exact hSegBdry (q, p) hqp
      obtain ⟨hDir, hSeg⟩ := hDirAndSeg
      have hTri : ∃ T ∈ F_band, p ∈ ({T.1, T.2.1, T.2.2} : Set R3) ∧
          q ∈ ({T.1, T.2.1, T.2.2} : Set R3) ∧ p ≠ q := by
        rcases hDir with hpq | hqp
        · rcases List.mem_flatMap.mp hpq with ⟨T, hT, he⟩
          have hNC := hNonCol_F T hT
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h1 | h2 | h3
          · injection h1 with hp_eq hq_eq; subst hp_eq hq_eq
            refine ⟨T, hT, by simp, by simp, fun h => hNC ?_⟩
            rw [h]; simpa using collinear_pair ℝ T.2.1 T.2.2
          · injection h2 with hp_eq hq_eq; subst hp_eq hq_eq
            refine ⟨T, hT, by simp, by simp, fun h => hNC ?_⟩
            rw [h]
            have hs : ({T.1, T.2.2, T.2.2} : Set R3) = {T.1, T.2.2} := by
              ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rw [hs]; exact collinear_pair ℝ T.1 T.2.2
          · injection h3 with hp_eq hq_eq; subst hp_eq hq_eq
            refine ⟨T, hT, by simp, by simp, fun h => hNC ?_⟩
            rw [← h]
            have hs : ({T.2.2, T.2.1, T.2.2} : Set R3) = {T.2.2, T.2.1} := by
              ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rw [hs]; exact collinear_pair ℝ T.2.2 T.2.1
        · rcases List.mem_flatMap.mp hqp with ⟨T, hT, he⟩
          have hNC := hNonCol_F T hT
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h1 | h2 | h3
          · injection h1 with hq_eq hp_eq; subst hq_eq hp_eq
            refine ⟨T, hT, by simp, by simp, fun h => hNC ?_⟩
            rw [← h]; simpa using collinear_pair ℝ T.2.1 T.2.2
          · injection h2 with hq_eq hp_eq; subst hq_eq hp_eq
            refine ⟨T, hT, by simp, by simp, fun h => hNC ?_⟩
            rw [← h]
            have hs : ({T.1, T.2.2, T.2.2} : Set R3) = {T.1, T.2.2} := by
              ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rw [hs]; exact collinear_pair ℝ T.1 T.2.2
          · injection h3 with hq_eq hp_eq; subst hq_eq hp_eq
            refine ⟨T, hT, by simp, by simp, fun h => hNC ?_⟩
            rw [h]
            have hs : ({T.2.2, T.2.1, T.2.2} : Set R3) = {T.2.2, T.2.1} := by
              ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rw [hs]; exact collinear_pair ℝ T.2.2 T.2.1
      obtain ⟨T, hT, hpT, hqT, hpq_ne⟩ := hTri
      exact ⟨hpq_ne, hSeg, T, hT, hpT, hqT⟩
    have hHullPair : ∀ a b : R3, convexHull ℝ ({a, b} : Set R3) = segment ℝ a b := by
      intro a b
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ (convex_segment a b)
        intro w hw
        rcases hw with rfl | rfl
        · exact left_mem_segment ℝ w b
        · exact right_mem_segment ℝ a w
      · exact (convex_convexHull ℝ ({a, b} : Set R3)).segment_subset
          (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    have hSegInter : ∀ (p x y z : R3) (T₁ T₂ : AnnTri3),
        x ≠ y → p ≠ x → p ≠ y →
        T₁ ∈ F_band → p ∈ ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) → x ∈ ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) →
        T₂ ∈ F_band → p ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) → y ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) →
        z ∈ segment ℝ p x → z ∈ segment ℝ p y → z = p := by
      intro p x y z T₁ T₂ hxy hpx hpy hT₁ hp₁ hx₁ hT₂ hp₂ hy₂ hzx hzy
      by_cases hx₂ : x ∈ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3)
      · have hSup : ({T₂.1, T₂.2.1, T₂.2.2} : Set R3) ⊆ {p, x, y} := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp₂ hx₂ hy₂
          intro u hu
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
          rcases hp₂ with rfl | rfl | rfl <;>
            rcases hx₂ with h1 | h1 | h1 <;>
            rcases hy₂ with h2 | h2 | h2
          all_goals
            first
            | exact absurd h1.symm hpx
            | exact absurd h2.symm hpy
            | exact absurd (h1.trans h2.symm) hxy
            | (subst h1 h2; tauto)
        exact hWedge p x y z (fun hc => hNonCol_F T₂ hT₂ (hc.subset hSup)) hzx hzy
      · have hThird : ∃ w : R3, ({T₁.1, T₁.2.1, T₁.2.2} : Set R3) = {p, x, w} := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁ hx₁
          rcases hp₁ with rfl | rfl | rfl <;> rcases hx₁ with h | h | h
          · exact absurd h.symm hpx
          · subst h; exact ⟨T₁.2.2, rfl⟩
          · subst h; exact ⟨T₁.2.1, by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> intro hu <;> tauto⟩
          · subst h; exact ⟨T₁.2.2, by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> intro hu <;> tauto⟩
          · exact absurd h.symm hpx
          · subst h; exact ⟨T₁.1, by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> intro hu <;> tauto⟩
          · subst h; exact ⟨T₁.2.1, by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> intro hu <;> tauto⟩
          · subst h; exact ⟨T₁.1, by ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor <;> intro hu <;> tauto⟩
          · exact absurd h.symm hpx
        obtain ⟨w, hw_set⟩ := hThird
        have hz_T₁ : z ∈ annTriSet T₁ :=
          (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ hp₁) (subset_convexHull ℝ _ hx₁) hzx
        have hz_T₂ : z ∈ annTriSet T₂ :=
          (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ _ hp₂) (subset_convexHull ℝ _ hy₂) hzy
        have hz_inter : z ∈ convexHull ℝ
            (({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3)) := by
          rw [← hConf_F T₁ hT₁ T₂ hT₂]
          exact ⟨hz_T₁, hz_T₂⟩
        have hInter_sub :
            (({T₁.1, T₁.2.1, T₁.2.2} : Set R3) ∩ ({T₂.1, T₂.2.1, T₂.2.2} : Set R3)) ⊆ {p, w} := by
          rw [hw_set]
          rintro u ⟨hu1, hu2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 ⊢
          rcases hu1 with rfl | rfl | rfl
          · left; rfl
          · exact absurd hu2 hx₂
          · right; rfl
        have hzw : z ∈ segment ℝ p w := by
          rw [← hHullPair p w]
          exact convexHull_mono hInter_sub hz_inter
        have hNC_pxw : ¬ Collinear ℝ ({p, x, w} : Set R3) := by
          rw [← hw_set]; exact hNonCol_F T₁ hT₁
        exact hWedge p x w z hNC_pxw hzx hzw
    have hSameRay : ∀ (p qa qb d : R3) (ta tb : ℝ),
        d ≠ 0 → 0 < ta → 0 < tb → qa = p + ta • d → qb = p + tb • d →
        (∀ z, z ∈ segment ℝ p qa → z ∈ segment ℝ p qb → z = p) → False := by
      intro p qa qb d ta tb hd hta htb hqa hqb hOnlyP
      rcases le_or_gt ta tb with hle | hgt
      · let s : ℝ := ta / tb
        have hs0 : 0 ≤ s := div_nonneg (le_of_lt hta) (le_of_lt htb)
        have hs1 : 0 ≤ 1 - s := by
          have hlt : s ≤ 1 := (div_le_one htb).mpr hle
          linarith
        have hqa_in_qb : qa ∈ segment ℝ p qb := by
          refine ⟨1 - s, s, hs1, hs0, by ring, ?_⟩
          rw [hqb, hqa]
          have hmul : s * tb = ta := div_mul_cancel₀ ta (ne_of_gt htb)
          calc (1 - s) • p + s • (p + tb • d)
              = ((1 - s) + s) • p + (s * tb) • d := by module
            _ = p + ta • d := by rw [hmul]; norm_num
        have hEq : qa = p := hOnlyP qa (right_mem_segment ℝ p qa) hqa_in_qb
        have htd0 : ta • d = 0 := by
          calc ta • d = (p + ta • d) - p := by abel
            _ = qa - p := by rw [← hqa]
            _ = 0 := by rw [hEq, sub_self]
        rcases smul_eq_zero.mp htd0 with hta0 | hd0
        · linarith
        · exact hd hd0
      · let s : ℝ := tb / ta
        have hs0 : 0 ≤ s := div_nonneg (le_of_lt htb) (le_of_lt hta)
        have hs1 : 0 ≤ 1 - s := by
          have hlt : s ≤ 1 := (div_le_one hta).mpr (le_of_lt hgt)
          linarith
        have hqb_in_qa : qb ∈ segment ℝ p qa := by
          refine ⟨1 - s, s, hs1, hs0, by ring, ?_⟩
          rw [hqa, hqb]
          have hmul : s * ta = tb := div_mul_cancel₀ tb (ne_of_gt hta)
          calc (1 - s) • p + s • (p + ta • d)
              = ((1 - s) + s) • p + (s * ta) • d := by module
            _ = p + tb • d := by rw [hmul]; norm_num
        have hEq : qb = p := hOnlyP qb hqb_in_qa (right_mem_segment ℝ p qb)
        have htd0 : tb • d = 0 := by
          calc tb • d = (p + tb • d) - p := by abel
            _ = qb - p := by rw [← hqb]
            _ = 0 := by rw [hEq, sub_self]
        rcases smul_eq_zero.mp htd0 with htb0 | hd0
        · linarith
        · exact hd hd0
    have hContM : Continuous (fun u : R3 => max (|u 0 - 2|) (|u 2|)) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).sub continuous_const).abs).max
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).abs)
    have hSameComp : ∀ (p q : R3) (r : ℝ), (r = 1 ∨ r = 2) →
        p ∈ planarFrameBdry 0 r →
        segment ℝ p q ⊆ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 →
        segment ℝ p q ⊆ planarFrameBdry 0 r := by
      intro p q r hr hp hSub
      let U₁ : Set R3 := {u : R3 | max (|u 0 - 2|) (|u 2|) < 3 / 2}
      let U₂ : Set R3 := {u : R3 | (3 / 2 : ℝ) < max (|u 0 - 2|) (|u 2|)}
      have hOpen1 : IsOpen U₁ := isOpen_lt hContM continuous_const
      have hOpen2 : IsOpen U₂ := isOpen_lt continuous_const hContM
      have hDisj : Disjoint U₁ U₂ := by
        rw [Set.disjoint_left]
        intro u hu1 hu2
        change max (|u 0 - 2|) (|u 2|) < 3 / 2 at hu1
        change (3 / 2 : ℝ) < max (|u 0 - 2|) (|u 2|) at hu2
        linarith
      have hUnion : segment ℝ p q ⊆ U₁ ∪ U₂ := by
        intro u hu
        rcases hSub hu with hu1 | hu2
        · left; change max (|u 0 - 2|) (|u 2|) < 3 / 2; rw [hu1.1]; norm_num
        · right; change (3 / 2 : ℝ) < max (|u 0 - 2|) (|u 2|); rw [hu2.1]; norm_num
      rcases hr with rfl | rfl
      · have hInter : (segment ℝ p q ∩ U₁).Nonempty :=
          ⟨p, left_mem_segment ℝ p q, by change max (|p 0 - 2|) (|p 2|) < 3 / 2; rw [hp.1]; norm_num⟩
        have hSubU1 := (convex_segment p q).isPreconnected.subset_left_of_subset_union
          hOpen1 hOpen2 hDisj hUnion hInter
        intro u hu
        rcases hSub hu with hu1 | hu2
        · exact hu1
        · exfalso
          have huU1 : max (|u 0 - 2|) (|u 2|) < 3 / 2 := hSubU1 hu
          rw [hu2.1] at huU1; norm_num at huU1
      · have hUnion' : segment ℝ p q ⊆ U₂ ∪ U₁ := fun u hu => (hUnion hu).symm
        have hInter : (segment ℝ p q ∩ U₂).Nonempty :=
          ⟨p, left_mem_segment ℝ p q, by change (3 / 2 : ℝ) < max (|p 0 - 2|) (|p 2|); rw [hp.1]; norm_num⟩
        have hSubU2 := (convex_segment p q).isPreconnected.subset_left_of_subset_union
          hOpen2 hOpen1 hDisj.symm hUnion' hInter
        intro u hu
        rcases hSub hu with hu1 | hu2
        · exfalso
          have huU2 : (3 / 2 : ℝ) < max (|u 0 - 2|) (|u 2|) := hSubU2 hu
          rw [hu1.1] at huU2; norm_num at huU2
        · exact hu2
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    have he₀_ne : e₀ ≠ 0 := by
      intro h; have h0 : e₀ 0 = (0 : R3) 0 := congrArg (fun u : R3 => u 0) h
      simp [e₀, BraidClosure.mkR3] at h0
    have he₂_ne : e₂ ≠ 0 := by
      intro h; have h2 : e₂ 2 = (0 : R3) 2 := congrArg (fun u : R3 => u 2) h
      simp [e₂, BraidClosure.mkR3] at h2
    have hTwoRays : ∀ (p : R3) (r : ℝ), 0 < r → p ∈ planarFrameBdry 0 r →
        ∃ dA dB : R3, dA ≠ 0 ∧ dB ≠ 0 ∧
          ∀ q : R3, p ≠ q → segment ℝ p q ⊆ planarFrameBdry 0 r →
            (∃ t : ℝ, 0 < t ∧ q = p + t • dA) ∨ (∃ t : ℝ, 0 < t ∧ q = p + t • dB) := by
      intro p r hr hp
      have hp_max : max (|p 0 - 2|) (|p 2|) = r := hp.1
      have hp1 : p 1 = 0 := hp.2
      have hp0_le : |p 0 - 2| ≤ r := by rw [← hp_max]; exact le_max_left _ _
      have hp2_le : |p 2| ≤ r := by rw [← hp_max]; exact le_max_right _ _
      have hSegSide : ∀ q : R3, p ≠ q → segment ℝ p q ⊆ planarFrameBdry 0 r →
          (|p 0 - 2| = r ∧ q 0 = p 0 ∧ |q 2| ≤ r ∧ q 2 ≠ p 2 ∧ q 1 = 0) ∨
          (|p 2| = r ∧ q 2 = p 2 ∧ |q 0 - 2| ≤ r ∧ q 0 ≠ p 0 ∧ q 1 = 0) := by
        intro q hpq hSeg
        have hq : q ∈ planarFrameBdry 0 r := hSeg (right_mem_segment ℝ p q)
        have hq0_le : |q 0 - 2| ≤ r := by rw [← hq.1]; exact le_max_left _ _
        have hq2_le : |q 2| ≤ r := by rw [← hq.1]; exact le_max_right _ _
        let m : R3 := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
        have hm_seg : m ∈ segment ℝ p q :=
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
        have hm : m ∈ planarFrameBdry 0 r := hSeg hm_seg
        have hm0 : m 0 - 2 = ((p 0 - 2) + (q 0 - 2)) / 2 := by simp [m]; ring
        have hm2 : m 2 = (p 2 + q 2) / 2 := by simp [m]; ring
        rcases abs_le.mp hp0_le with ⟨hp0_lo, hp0_hi⟩
        rcases abs_le.mp hq0_le with ⟨hq0_lo, hq0_hi⟩
        rcases abs_le.mp hp2_le with ⟨hp2_lo, hp2_hi⟩
        rcases abs_le.mp hq2_le with ⟨hq2_lo, hq2_hi⟩
        rcases max_choice (|m 0 - 2|) (|m 2|) with hm_c0 | hm_c2
        · rw [hm.1] at hm_c0
          have hpq0 : p 0 = q 0 ∧ |p 0 - 2| = r := by
            rcases (abs_eq (le_of_lt hr)).mp hm_c0.symm with hpos | hneg
            · rw [hm0] at hpos
              have heq1 : p 0 - 2 = r := by linarith
              have heq2 : q 0 - 2 = r := by linarith
              exact ⟨by linarith, by rw [heq1, abs_of_pos hr]⟩
            · rw [hm0] at hneg
              have heq1 : p 0 - 2 = -r := by linarith
              have heq2 : q 0 - 2 = -r := by linarith
              exact ⟨by linarith, by rw [heq1, abs_neg, abs_of_pos hr]⟩
          left
          refine ⟨hpq0.2, hpq0.1.symm, hq2_le, ?_, hq.2⟩
          intro hq2_eq
          apply hpq
          ext i; fin_cases i
          · exact hpq0.1
          · change p 1 = q 1; rw [hp1, hq.2]
          · exact hq2_eq.symm
        · rw [hm.1] at hm_c2
          have hpq2 : p 2 = q 2 ∧ |p 2| = r := by
            rcases (abs_eq (le_of_lt hr)).mp hm_c2.symm with hpos | hneg
            · rw [hm2] at hpos
              have heq1 : p 2 = r := by linarith
              have heq2 : q 2 = r := by linarith
              exact ⟨by linarith, by rw [heq1, abs_of_pos hr]⟩
            · rw [hm2] at hneg
              have heq1 : p 2 = -r := by linarith
              have heq2 : q 2 = -r := by linarith
              exact ⟨by linarith, by rw [heq1, abs_neg, abs_of_pos hr]⟩
          right
          refine ⟨hpq2.2, hpq2.1.symm, hq0_le, ?_, hq.2⟩
          intro hq0_eq
          apply hpq
          ext i; fin_cases i
          · exact hq0_eq.symm
          · change p 1 = q 1; rw [hp1, hq.2]
          · exact hpq2.1
      by_cases hc2 : |p 2| < r
      · refine ⟨e₂, -e₂, he₂_ne, neg_ne_zero.mpr he₂_ne, ?_⟩
        intro q hpq hSeg
        rcases hSegSide q hpq hSeg with ⟨_, hq0, _, hq2_ne, hq1⟩ | ⟨hp2_eq, _, _, _, _⟩
        · rcases lt_or_gt_of_ne hq2_ne with hlt | hgt
          · right
            refine ⟨p 2 - q 2, by linarith, ?_⟩
            ext i; fin_cases i <;> simp [e₂, BraidClosure.mkR3, hq0, hp1, hq1]
          · left
            refine ⟨q 2 - p 2, by linarith, ?_⟩
            ext i; fin_cases i <;> simp [e₂, BraidClosure.mkR3, hq0, hp1, hq1]
        · linarith
      · by_cases hc0 : |p 0 - 2| < r
        · refine ⟨e₀, -e₀, he₀_ne, neg_ne_zero.mpr he₀_ne, ?_⟩
          intro q hpq hSeg
          rcases hSegSide q hpq hSeg with ⟨hp0_eq, _, _, _, _⟩ | ⟨_, hq2, _, hq0_ne, hq1⟩
          · linarith
          · rcases lt_or_gt_of_ne hq0_ne with hlt | hgt
            · right
              refine ⟨p 0 - q 0, by linarith, ?_⟩
              ext i; fin_cases i <;> simp [e₀, BraidClosure.mkR3, hq2, hp1, hq1]
            · left
              refine ⟨q 0 - p 0, by linarith, ?_⟩
              ext i; fin_cases i <;> simp [e₀, BraidClosure.mkR3, hq2, hp1, hq1]
        · have hp2_eq : |p 2| = r := le_antisymm hp2_le (not_lt.mp hc2)
          have hp0_eq : |p 0 - 2| = r := le_antisymm hp0_le (not_lt.mp hc0)
          let dA : R3 := if 0 < p 2 then -e₂ else e₂
          let dB : R3 := if 0 < p 0 - 2 then -e₀ else e₀
          have hdA_ne : dA ≠ 0 := by
            dsimp only [dA]; split_ifs <;> [exact neg_ne_zero.mpr he₂_ne; exact he₂_ne]
          have hdB_ne : dB ≠ 0 := by
            dsimp only [dB]; split_ifs <;> [exact neg_ne_zero.mpr he₀_ne; exact he₀_ne]
          refine ⟨dA, dB, hdA_ne, hdB_ne, ?_⟩
          intro q hpq hSeg
          rcases hSegSide q hpq hSeg with ⟨_, hq0, hq2_le, hq2_ne, hq1⟩ | ⟨_, hq2, hq0_le, hq0_ne, hq1⟩
          · left
            rcases abs_le.mp hq2_le with ⟨hq2_lo, hq2_hi⟩
            rcases (abs_eq (le_of_lt hr)).mp hp2_eq with hp2_pos | hp2_neg
            · have hpos : 0 < p 2 := by linarith
              have hlt : q 2 < p 2 := lt_of_le_of_ne (by linarith) hq2_ne
              refine ⟨p 2 - q 2, by linarith, ?_⟩
              dsimp only [dA]; rw [if_pos hpos]
              ext i; fin_cases i <;> simp [e₂, BraidClosure.mkR3, hq0, hp1, hq1]
            · have hnotpos : ¬ 0 < p 2 := by linarith
              have hgt : p 2 < q 2 := lt_of_le_of_ne (by linarith) hq2_ne.symm
              refine ⟨q 2 - p 2, by linarith, ?_⟩
              dsimp only [dA]; rw [if_neg hnotpos]
              ext i; fin_cases i <;> simp [e₂, BraidClosure.mkR3, hq0, hp1, hq1]
          · right
            rcases abs_le.mp hq0_le with ⟨hq0_lo, hq0_hi⟩
            rcases (abs_eq (le_of_lt hr)).mp hp0_eq with hp0_pos | hp0_neg
            · have hpos : 0 < p 0 - 2 := by linarith
              have hlt : q 0 < p 0 := lt_of_le_of_ne (by linarith) hq0_ne
              refine ⟨p 0 - q 0, by linarith, ?_⟩
              dsimp only [dB]; rw [if_pos hpos]
              ext i; fin_cases i <;> simp [e₀, BraidClosure.mkR3, hq2, hp1, hq1]
            · have hnotpos : ¬ 0 < p 0 - 2 := by linarith
              have hgt : p 0 < q 0 := lt_of_le_of_ne (by linarith) hq0_ne.symm
              refine ⟨q 0 - p 0, by linarith, ?_⟩
              dsimp only [dB]; rw [if_neg hnotpos]
              ext i; fin_cases i <;> simp [e₀, BraidClosure.mkR3, hq2, hp1, hq1]
    intro p _ q₁ q₂ q₃ h12 h23 h13 hInc1 hInc2 hInc3
    obtain ⟨hp1_ne, hSeg1, T₁, hT₁, hpT₁, hqT₁⟩ := hIncProps p q₁ hInc1
    obtain ⟨hp2_ne, hSeg2, T₂, hT₂, hpT₂, hqT₂⟩ := hIncProps p q₂ hInc2
    obtain ⟨hp3_ne, hSeg3, T₃, hT₃, hpT₃, hqT₃⟩ := hIncProps p q₃ hInc3
    have hInt12 : ∀ z, z ∈ segment ℝ p q₁ → z ∈ segment ℝ p q₂ → z = p :=
      fun z hz1 hz2 => hSegInter p q₁ q₂ z T₁ T₂ h12 hp1_ne hp2_ne hT₁ hpT₁ hqT₁ hT₂ hpT₂ hqT₂ hz1 hz2
    have hInt23 : ∀ z, z ∈ segment ℝ p q₂ → z ∈ segment ℝ p q₃ → z = p :=
      fun z hz2 hz3 => hSegInter p q₂ q₃ z T₂ T₃ h23 hp2_ne hp3_ne hT₂ hpT₂ hqT₂ hT₃ hpT₃ hqT₃ hz2 hz3
    have hInt13 : ∀ z, z ∈ segment ℝ p q₁ → z ∈ segment ℝ p q₃ → z = p :=
      fun z hz1 hz3 => hSegInter p q₁ q₃ z T₁ T₃ h13 hp1_ne hp3_ne hT₁ hpT₁ hqT₁ hT₃ hpT₃ hqT₃ hz1 hz3
    have hp_bdry : p ∈ planarFrameBdry 0 1 ∪ planarFrameBdry 0 2 := hSeg1 (left_mem_segment ℝ p q₁)
    obtain ⟨r, hr_cases, hp_r⟩ : ∃ r : ℝ, (r = 1 ∨ r = 2) ∧ p ∈ planarFrameBdry 0 r := by
      rcases hp_bdry with hp1 | hp2
      · exact ⟨1, Or.inl rfl, hp1⟩
      · exact ⟨2, Or.inr rfl, hp2⟩
    have hr_pos : 0 < r := by rcases hr_cases with rfl | rfl <;> norm_num
    have hSeg1_r : segment ℝ p q₁ ⊆ planarFrameBdry 0 r := hSameComp p q₁ r hr_cases hp_r hSeg1
    have hSeg2_r : segment ℝ p q₂ ⊆ planarFrameBdry 0 r := hSameComp p q₂ r hr_cases hp_r hSeg2
    have hSeg3_r : segment ℝ p q₃ ⊆ planarFrameBdry 0 r := hSameComp p q₃ r hr_cases hp_r hSeg3
    obtain ⟨dA, dB, hdA_ne, hdB_ne, hRays⟩ := hTwoRays p r hr_pos hp_r
    rcases hRays q₁ hp1_ne hSeg1_r with ⟨t₁, ht₁, hq₁_eq⟩ | ⟨t₁, ht₁, hq₁_eq⟩ <;>
      rcases hRays q₂ hp2_ne hSeg2_r with ⟨t₂, ht₂, hq₂_eq⟩ | ⟨t₂, ht₂, hq₂_eq⟩
    · exact hSameRay p q₁ q₂ dA t₁ t₂ hdA_ne ht₁ ht₂ hq₁_eq hq₂_eq hInt12
    · rcases hRays q₃ hp3_ne hSeg3_r with ⟨t₃, ht₃, hq₃_eq⟩ | ⟨t₃, ht₃, hq₃_eq⟩
      · exact hSameRay p q₁ q₃ dA t₁ t₃ hdA_ne ht₁ ht₃ hq₁_eq hq₃_eq hInt13
      · exact hSameRay p q₂ q₃ dB t₂ t₃ hdB_ne ht₂ ht₃ hq₂_eq hq₃_eq hInt23
    · rcases hRays q₃ hp3_ne hSeg3_r with ⟨t₃, ht₃, hq₃_eq⟩ | ⟨t₃, ht₃, hq₃_eq⟩
      · exact hSameRay p q₂ q₃ dA t₂ t₃ hdA_ne ht₂ ht₃ hq₂_eq hq₃_eq hInt23
      · exact hSameRay p q₁ q₃ dB t₁ t₃ hdB_ne ht₁ ht₃ hq₁_eq hq₃_eq hInt13
    · exact hSameRay p q₁ q₂ dB t₁ t₂ hdB_ne ht₁ ht₂ hq₁_eq hq₂_eq hInt12
  
  
  
  obtain ⟨Φ_unf, F_band, hBij_Φ, hCapImg, hNodup_F, hDirNodup_F, hNonCol_F,
      hNoPillow_F, hConf_F, hCar_F, hExtrem_F, hVerts_S_to_F, hBdryEdges_eq,
      hBdryEdge_props, hBdryCar_img, hChi_eq, hOri_imp⟩ := h_s1
  obtain ⟨hSeg_F, hBdryCar_F⟩ :=
    h_s2 F_band hNodup_F hDirNodup_F hNonCol_F hNoPillow_F hConf_F hCar_F hExtrem_F
  have hDeg2_F := h_s3 F_band hNonCol_F hConf_F hSeg_F
  have hInj_Φ : Set.InjOn Φ_unf (E_Δ '' sreCubeRimSet) := hBij_Φ.injOn
  have hCap_sub_rim : sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1) ⊆ sreCubeRimSet := by
    rintro x (hx | hx) <;> exact ⟨hx.1, hx.2.1⟩
  have hImgCap_sub : E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) ⊆ E_Δ '' sreCubeRimSet :=
    Set.image_mono hCap_sub_rim
  have hGoal1 : ∀ e ∈ annBdryEdges S_band,
      segment ℝ e.1 e.2 ⊆ E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) := by
    intro e he z hz
    have hp := hBdryEdge_props e he
    have hz_rim : z ∈ E_Δ '' sreCubeRimSet := hp.2.2.1 hz
    have he_F : (Φ_unf e.1, Φ_unf e.2) ∈ annBdryEdges F_band := by
      rw [hBdryEdges_eq]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    have hφz_seg : Φ_unf z ∈ segment ℝ (Φ_unf e.1) (Φ_unf e.2) := by
      rw [← hp.2.2.2]
      exact Set.mem_image_of_mem _ hz
    have hφz_bdry : Φ_unf z ∈ Φ_unf '' (E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1))) := by
      rw [hCapImg]
      exact hSeg_F (Φ_unf e.1, Φ_unf e.2) he_F hφz_seg
    rcases hφz_bdry with ⟨z', hz', hEq⟩
    have hzz' : z' = z := hInj_Φ (hImgCap_sub hz') hz_rim hEq
    rwa [← hzz']
  have hGoal2 : annBdryCarrier S_band = E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) := by
    have hSub1 : annBdryCarrier S_band ⊆ E_Δ '' sreCubeRimSet := by
      rintro z ⟨e, he, hz⟩
      exact hImgCap_sub (hGoal1 e he hz)
    refine (Set.InjOn.image_eq_image_iff hInj_Φ hSub1 hImgCap_sub).mp ?_
    rw [hBdryCar_img, hBdryCar_F, hCapImg]
  have hGoal3 : ∀ v ∈ annSurfVerts S_band, ∀ u₁ u₂ u₃ : R3,
      u₁ ≠ u₂ → u₂ ≠ u₃ → u₁ ≠ u₃ →
      ((v, u₁) ∈ annBdryEdges S_band ∨ (u₁, v) ∈ annBdryEdges S_band) →
      ((v, u₂) ∈ annBdryEdges S_band ∨ (u₂, v) ∈ annBdryEdges S_band) →
      ¬ ((v, u₃) ∈ annBdryEdges S_band ∨ (u₃, v) ∈ annBdryEdges S_band) := by
    intro v hv u₁ u₂ u₃ h12 h23 h13 hInc1 hInc2 hInc3
    have hv_F := (hVerts_S_to_F v hv).2
    have hMapInc : ∀ u : R3,
        ((v, u) ∈ annBdryEdges S_band ∨ (u, v) ∈ annBdryEdges S_band) →
        u ∈ E_Δ '' sreCubeRimSet ∧
        ((Φ_unf v, Φ_unf u) ∈ annBdryEdges F_band ∨ (Φ_unf u, Φ_unf v) ∈ annBdryEdges F_band) := by
      intro u hInc
      rcases hInc with hvu | huv
      · refine ⟨(hBdryEdge_props (v, u) hvu).2.1, Or.inl ?_⟩
        rw [hBdryEdges_eq]; exact List.mem_map.mpr ⟨(v, u), hvu, rfl⟩
      · refine ⟨(hBdryEdge_props (u, v) huv).1, Or.inr ?_⟩
        rw [hBdryEdges_eq]; exact List.mem_map.mpr ⟨(u, v), huv, rfl⟩
    obtain ⟨hu₁_rim, hInc1_F⟩ := hMapInc u₁ hInc1
    obtain ⟨hu₂_rim, hInc2_F⟩ := hMapInc u₂ hInc2
    obtain ⟨hu₃_rim, hInc3_F⟩ := hMapInc u₃ hInc3
    have hφ12 : Φ_unf u₁ ≠ Φ_unf u₂ := fun h => h12 (hInj_Φ hu₁_rim hu₂_rim h)
    have hφ23 : Φ_unf u₂ ≠ Φ_unf u₃ := fun h => h23 (hInj_Φ hu₂_rim hu₃_rim h)
    have hφ13 : Φ_unf u₁ ≠ Φ_unf u₃ := fun h => h13 (hInj_Φ hu₁_rim hu₃_rim h)
    exact hDeg2_F (Φ_unf v) hv_F (Φ_unf u₁) (Φ_unf u₂) (Φ_unf u₃)
      hφ12 hφ23 hφ13 hInc1_F hInc2_F hInc3_F
  have hGoal4 : IsOrientedTriSurf2 S_band → annNegTwoChi S_band = 0 := by
    intro hOri_S
    have hOri_F : IsOrientedTriSurf2 F_band := hOri_imp hOri_S
    have hZero_F : annNegTwoChi F_band = 0 :=
      hFrameZero 0 1 2 F_band (by norm_num) (by norm_num) hOri_F hCar_F hBdryCar_F
    rw [← hChi_eq, hZero_F]
  exact ⟨hGoal1, hGoal2, hGoal3, hGoal4⟩


theorem oriented_surf_band_excision_fan_split_and_chi (K₁ S_band K_rem₀ : List AnnTri3)
    (hOri_K₁ : IsOrientedTriSurf2 K₁)
    (hPerm : K₁.Perm (S_band ++ K_rem₀))
    (hDisj : Disjoint (annSurfCarrier S_band) (annBdryCarrier K₁))
    (hDeg2 : ∀ v ∈ annSurfVerts S_band, ∀ u₁ u₂ u₃ : R3,
      u₁ ≠ u₂ → u₂ ≠ u₃ → u₁ ≠ u₃ →
      ((v, u₁) ∈ annBdryEdges S_band ∨ (u₁, v) ∈ annBdryEdges S_band) →
      ((v, u₂) ∈ annBdryEdges S_band ∨ (u₂, v) ∈ annBdryEdges S_band) →
      ¬ ((v, u₃) ∈ annBdryEdges S_band ∨ (u₃, v) ∈ annBdryEdges S_band)) :
    IsOrientedTriSurf2 S_band ∧
    IsOrientedTriSurf2 K_rem₀ ∧
    (annBdryEdges K_rem₀).Perm (annBdryEdges K₁ ++ (annBdryEdges S_band).map Prod.swap) ∧
    annNegTwoChi K_rem₀ + annNegTwoChi S_band = annNegTwoChi K₁ ∧
    annSurfCarrier K_rem₀ ∩ annSurfCarrier S_band = annBdryCarrier S_band :=
by
  rcases hOri_K₁ with ⟨hNodup_K₁, hDirNodup_K₁, hNC_K₁, hInter_K₁, hFans_K₁⟩
  
  have hNodupVerts : ∀ (L : List AnnTri3), (annSurfVerts L).Nodup := by
    intro L
    unfold annSurfVerts
    exact @List.nodup_dedup R3 (Classical.decEq R3) _
  have hMemVerts : ∀ (L : List AnnTri3) (v : R3),
      v ∈ annSurfVerts L ↔ ∃ t ∈ L, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro L v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3)]
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  have hMemDir : ∀ (L : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges L ↔
        ∃ t ∈ L, e = (t.1, t.2.1) ∨ e = (t.2.1, t.2.2) ∨ e = (t.2.2, t.1) := by
    intro L e
    simp only [annDirEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  have hMemBdry : ∀ (L : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges L ↔ e ∈ annDirEdges L ∧ (e.2, e.1) ∉ annDirEdges L := by
    intro L e
    simp only [annBdryEdges, List.mem_filter, decide_eq_true_eq]
  have hMemLink : ∀ (L : List AnnTri3) (v : R3) (p : R3 × R3),
      p ∈ annLinkArrows L v ↔
        ∃ t ∈ L,
          (v = t.1 ∧ p = (t.2.1, t.2.2)) ∨
          (v ≠ t.1 ∧ v = t.2.1 ∧ p = (t.2.2, t.1)) ∨
          (v ≠ t.1 ∧ v ≠ t.2.1 ∧ v = t.2.2 ∧ p = (t.1, t.2.1)) := by
    intro L v p
    simp only [annLinkArrows, List.mem_filterMap, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht, hopt⟩
      refine ⟨t, ht, ?_⟩
      by_cases h1 : v = t.1
      · rw [if_pos h1] at hopt
        exact Or.inl ⟨h1, (Option.some.inj hopt).symm⟩
      · rw [if_neg h1] at hopt
        by_cases h2 : v = t.2.1
        · rw [if_pos h2] at hopt
          exact Or.inr (Or.inl ⟨h1, h2, (Option.some.inj hopt).symm⟩)
        · rw [if_neg h2] at hopt
          by_cases h3 : v = t.2.2
          · rw [if_pos h3] at hopt
            exact Or.inr (Or.inr ⟨h1, h2, h3, (Option.some.inj hopt).symm⟩)
          · rw [if_neg h3] at hopt
            cases hopt
    · rintro ⟨t, ht, hcases⟩
      refine ⟨t, ht, ?_⟩
      rcases hcases with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩
      · rw [if_pos h1]
      · rw [if_neg h1, if_pos h2]
      · rw [if_neg h1, if_neg h2, if_pos h3]

  
  
  
  have hNodup_BR : (S_band ++ K_rem₀).Nodup := hPerm.nodup_iff.mp hNodup_K₁
  have hNodup_B : S_band.Nodup := (List.nodup_append.mp hNodup_BR).1
  have hNodup_R : K_rem₀.Nodup := (List.nodup_append.mp hNodup_BR).2.1
  have hDisjTri : ∀ t ∈ S_band, ∀ t' ∈ K_rem₀, t ≠ t' :=
    (List.nodup_append.mp hNodup_BR).2.2
  have hSub_B : ∀ t ∈ S_band, t ∈ K₁ :=
    fun t ht => hPerm.symm.subset (List.mem_append_left _ ht)
  have hSub_R : ∀ t ∈ K_rem₀, t ∈ K₁ :=
    fun t ht => hPerm.symm.subset (List.mem_append_right _ ht)
  have hNC_B : ∀ t ∈ S_band, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) :=
    fun t ht => hNC_K₁ t (hSub_B t ht)
  have hNC_R : ∀ t ∈ K_rem₀, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) :=
    fun t ht => hNC_K₁ t (hSub_R t ht)
  have hInter_B : ∀ t₁ ∈ S_band, ∀ t₂ ∈ S_band,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) :=
    fun t₁ ht₁ t₂ ht₂ => hInter_K₁ t₁ (hSub_B t₁ ht₁) t₂ (hSub_B t₂ ht₂)
  have hInter_R : ∀ t₁ ∈ K_rem₀, ∀ t₂ ∈ K_rem₀,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) :=
    fun t₁ ht₁ t₂ ht₂ => hInter_K₁ t₁ (hSub_R t₁ ht₁) t₂ (hSub_R t₂ ht₂)

  have hPermDir : (annDirEdges K₁).Perm (annDirEdges S_band ++ annDirEdges K_rem₀) := by
    unfold annDirEdges
    rw [← List.flatMap_append]
    exact hPerm.flatMap_right _
  have hDirNodup_BR : (annDirEdges S_band ++ annDirEdges K_rem₀).Nodup :=
    hPermDir.nodup_iff.mp hDirNodup_K₁
  have hDirNodup_B : (annDirEdges S_band).Nodup := (List.nodup_append.mp hDirNodup_BR).1
  have hDirNodup_R : (annDirEdges K_rem₀).Nodup := (List.nodup_append.mp hDirNodup_BR).2.1
  have hDisjDir : ∀ e ∈ annDirEdges S_band, ∀ e' ∈ annDirEdges K_rem₀, e ≠ e' :=
    (List.nodup_append.mp hDirNodup_BR).2.2

  
  have hTriDist_K₁ : ∀ t ∈ K₁, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    have hnc := hNC_K₁ t ht
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      apply hnc
      have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by
        ext z; simp [hEq]
      rw [hSet]
      exact collinear_pair ℝ t.2.1 t.2.2
    · intro hEq
      apply hnc
      have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
        ext z; simp [hEq]
      rw [hSet]
      exact collinear_pair ℝ t.1 t.2.2
    · intro hEq
      apply hnc
      have hSet : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
        ext z; simp [hEq]; tauto
      rw [hSet]
      exact collinear_pair ℝ t.1 t.2.1

  
  have hNoOppFan : ∀ {arrows : List (R3 × R3)} {v x y : R3},
      IsValidVertexFan arrows v → (x, y) ∈ arrows → (y, x) ∈ arrows → False := by
    intro arrows v x y hFan hxy hyx
    rcases hFan with ⟨us, hus_nodup, _, hCases⟩
    rcases hCases with ⟨hk3, hPermCyc⟩ | ⟨hk2, hPermLin⟩
    · have hxy' := hPermCyc.mem_iff.mp hxy
      have hyx' := hPermCyc.mem_iff.mp hyx
      simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at hxy' hyx'
      rcases hxy' with ⟨i, hi_x, hi_y⟩
      rcases hyx' with ⟨j, hj_y, hj_x⟩
      have hij1 : i.val = (j.val + 1) % us.length :=
        (List.Nodup.getElem_inj_iff hus_nodup).mp (hi_x.trans hj_x.symm)
      have hji1 : j.val = (i.val + 1) % us.length :=
        (List.Nodup.getElem_inj_iff hus_nodup).mp (hj_y.trans hi_y.symm)
      have hi_lt : i.val < us.length := i.isLt
      have hj_lt : j.val < us.length := j.isLt
      by_cases hi_end : i.val + 1 < us.length
      · have hmod_i : (i.val + 1) % us.length = i.val + 1 := Nat.mod_eq_of_lt hi_end
        by_cases hj_end : j.val + 1 < us.length
        · have hmod_j : (j.val + 1) % us.length = j.val + 1 := Nat.mod_eq_of_lt hj_end
          omega
        · have hj_eq : j.val + 1 = us.length := by omega
          have hmod_j : (j.val + 1) % us.length = 0 := by rw [hj_eq, Nat.mod_self]
          omega
      · have hi_eq : i.val + 1 = us.length := by omega
        have hmod_i : (i.val + 1) % us.length = 0 := by rw [hi_eq, Nat.mod_self]
        by_cases hj_end : j.val + 1 < us.length
        · have hmod_j : (j.val + 1) % us.length = j.val + 1 := Nat.mod_eq_of_lt hj_end
          omega
        · have hj_eq : j.val + 1 = us.length := by omega
          have hmod_j : (j.val + 1) % us.length = 0 := by rw [hj_eq, Nat.mod_self]
          omega
    · have hxy' := hPermLin.mem_iff.mp hxy
      have hyx' := hPermLin.mem_iff.mp hyx
      simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at hxy' hyx'
      rcases hxy' with ⟨i, hi_x, hi_y⟩
      rcases hyx' with ⟨j, hj_y, hj_x⟩
      have hij1 : i.val = j.val + 1 :=
        (List.Nodup.getElem_inj_iff hus_nodup).mp (hi_x.trans hj_x.symm)
      have hji1 : j.val = i.val + 1 :=
        (List.Nodup.getElem_inj_iff hus_nodup).mp (hj_y.trans hi_y.symm)
      omega

  
  have hSameDirEdgeEq : ∀ {s₁ s₂ : AnnTri3}, s₁ ∈ K₁ → s₂ ∈ K₁ → ∀ e : R3 × R3,
      e ∈ [(s₁.1, s₁.2.1), (s₁.2.1, s₁.2.2), (s₁.2.2, s₁.1)] →
      e ∈ [(s₂.1, s₂.2.1), (s₂.2.1, s₂.2.2), (s₂.2.2, s₂.1)] → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ e he₁ he₂
    by_contra hne
    rcases List.mem_iff_getElem.mp hs₁ with ⟨i₁, hi₁, rfl⟩
    rcases List.mem_iff_getElem.mp hs₂ with ⟨i₂, hi₂, rfl⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
    have hPW := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hDirNodup_K₁).2
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact hPW i₁ i₂ hi₁ hi₂ hlt he₁ he₂
    · exact hPW i₂ i₁ hi₂ hi₁ hgt he₂ he₁

  have hNoPillow : ∀ t₁ ∈ K₁, ∀ t₂ ∈ K₁,
      ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} → t₁ = t₂ := by
    rintro ⟨a, b, c⟩ ht₁ ⟨d, e, f⟩ ht₂ hSetEq
    have hDist₁ := hTriDist_K₁ (a, b, c) ht₁
    have hDist₂ := hTriDist_K₁ (d, e, f) ht₂
    dsimp only at hDist₁ hDist₂
    rcases hDist₁ with ⟨hab, hbc, hca⟩
    rcases hDist₂ with ⟨hde, hef, hfd⟩
    have hd_mem : d = a ∨ d = b ∨ d = c := by
      have : d ∈ ({d, e, f} : Set R3) := by simp
      rw [← hSetEq] at this
      simpa using this
    have he_mem : e = a ∨ e = b ∨ e = c := by
      have : e ∈ ({d, e, f} : Set R3) := by simp
      rw [← hSetEq] at this
      simpa using this
    have hf_mem : f = a ∨ f = b ∨ f = c := by
      have : f ∈ ({d, e, f} : Set R3) := by simp
      rw [← hSetEq] at this
      simpa using this
    have ha_vert : a ∈ annSurfVerts K₁ :=
      (hMemVerts K₁ a).mpr ⟨(a, b, c), ht₁, Or.inl rfl⟩
    have hbc_link : (b, c) ∈ annLinkArrows K₁ a :=
      (hMemLink K₁ a (b, c)).mpr ⟨(a, b, c), ht₁, Or.inl ⟨rfl, rfl⟩⟩
    rcases hd_mem with hd | hd | hd <;>
      rcases he_mem with he | he | he <;>
      rcases hf_mem with hf | hf | hf <;>
      (rw [hd] at ht₂ hde hfd ⊢; rw [he] at ht₂ hde hef ⊢; rw [hf] at ht₂ hef hfd ⊢)
    all_goals try (exfalso; exact hde rfl)
    all_goals try (exfalso; exact hef rfl)
    all_goals try (exfalso; exact hfd rfl)
    all_goals try { apply @hSameDirEdgeEq (a, b, c) _ ht₁ ht₂ (a, b) <;> simp; done }
    all_goals
      exfalso
      refine hNoOppFan (hFans_K₁ a ha_vert) hbc_link ((hMemLink K₁ a (c, b)).mpr ⟨_, ht₂, ?_⟩)
      first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨hab, rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨hca.symm, hab, rfl, rfl⟩)

  
  have hDirSegSub : ∀ (L : List AnnTri3) (a b : R3),
      (a, b) ∈ annDirEdges L → segment ℝ a b ⊆ annSurfCarrier L := by
    intro L a b hab z hz
    rcases (hMemDir L (a, b)).mp hab with ⟨t, ht, hEq⟩
    refine ⟨t, ht, ?_⟩
    have ha_t : a ∈ annTriSet t := by
      apply subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
      rcases hEq with h | h | h <;> { rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp }
    have hb_t : b ∈ annTriSet t := by
      apply subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
      rcases hEq with h | h | h <;> { rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp }
    exact (convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)).segment_subset ha_t hb_t hz
  have hE1 : ∀ (a b : R3), (a, b) ∈ annDirEdges S_band → a ∈ annSurfCarrier S_band :=
    fun a b hab => hDirSegSub S_band a b hab (left_mem_segment ℝ a b)
  have hE2 : ∀ (x y : R3), (x, y) ∈ annBdryEdges K₁ → x ∈ annBdryCarrier K₁ :=
    fun x y hxy => ⟨(x, y), hxy, left_mem_segment ℝ x y⟩

  have hSeamEdge : ∀ a b : R3,
      (a, b) ∈ annBdryEdges S_band ↔ (a, b) ∈ annDirEdges S_band ∧ (b, a) ∈ annDirEdges K_rem₀ := by
    intro a b
    rw [hMemBdry]
    constructor
    · rintro ⟨hab_B, hba_notB⟩
      refine ⟨hab_B, ?_⟩
      have hab_K₁ : (a, b) ∈ annDirEdges K₁ :=
        hPermDir.symm.subset (List.mem_append_left _ hab_B)
      have hba_K₁ : (b, a) ∈ annDirEdges K₁ := by
        by_contra hba_notK₁
        have hab_bdryK₁ : (a, b) ∈ annBdryEdges K₁ :=
          (hMemBdry K₁ (a, b)).mpr ⟨hab_K₁, hba_notK₁⟩
        exact Set.disjoint_left.mp hDisj (hE1 a b hab_B) (hE2 a b hab_bdryK₁)
      rcases List.mem_append.mp (hPermDir.mem_iff.mp hba_K₁) with hba_B | hba_R
      · exact False.elim (hba_notB hba_B)
      · exact hba_R
    · rintro ⟨hab_B, hba_R⟩
      exact ⟨hab_B, fun hba_B => hDisjDir (b, a) hba_B (b, a) hba_R rfl⟩

  have hBdryPerm :
      (annBdryEdges K_rem₀).Perm (annBdryEdges K₁ ++ (annBdryEdges S_band).map Prod.swap) := by
    have hNodup_L : (annBdryEdges K_rem₀).Nodup := hDirNodup_R.filter _
    have hNodup_K1B : (annBdryEdges K₁).Nodup := hDirNodup_K₁.filter _
    have hNodup_SBswap : ((annBdryEdges S_band).map Prod.swap).Nodup :=
      (hDirNodup_B.filter _).map Prod.swap_injective
    have hNodup_R_rhs : (annBdryEdges K₁ ++ (annBdryEdges S_band).map Prod.swap).Nodup := by
      refine List.nodup_append.mpr ⟨hNodup_K1B, hNodup_SBswap, ?_⟩
      intro e he_K₁ e' he_swap hEq
      subst hEq
      rcases e with ⟨x, y⟩
      have hyx_notK₁ : (y, x) ∉ annDirEdges K₁ := ((hMemBdry K₁ (x, y)).mp he_K₁).2
      have hyx_bdryB : (y, x) ∈ annBdryEdges S_band := by
        rcases List.mem_map.mp he_swap with ⟨⟨p₁, p₂⟩, hp, hswap⟩
        simp only [Prod.swap, Prod.mk.injEq] at hswap
        rcases hswap with ⟨rfl, rfl⟩
        exact hp
      have hyx_B : (y, x) ∈ annDirEdges S_band := ((hMemBdry S_band (y, x)).mp hyx_bdryB).1
      exact hyx_notK₁ (hPermDir.symm.subset (List.mem_append_left _ hyx_B))
    rw [List.perm_ext_iff_of_nodup hNodup_L hNodup_R_rhs]
    rintro ⟨x, y⟩
    rw [List.mem_append]
    constructor
    · intro hxy_bdryR
      rcases (hMemBdry K_rem₀ (x, y)).mp hxy_bdryR with ⟨hxy_R, hyx_notR⟩
      have hxy_K₁ : (x, y) ∈ annDirEdges K₁ :=
        hPermDir.symm.subset (List.mem_append_right _ hxy_R)
      by_cases hyx_K₁ : (y, x) ∈ annDirEdges K₁
      · right
        rcases List.mem_append.mp (hPermDir.mem_iff.mp hyx_K₁) with hyx_B | hyx_R
        · have hyx_bdryB : (y, x) ∈ annBdryEdges S_band :=
            (hSeamEdge y x).mpr ⟨hyx_B, hxy_R⟩
          exact List.mem_map.mpr ⟨(y, x), hyx_bdryB, rfl⟩
        · exact False.elim (hyx_notR hyx_R)
      · left
        exact (hMemBdry K₁ (x, y)).mpr ⟨hxy_K₁, hyx_K₁⟩
    · rintro (hxy_bdryK₁ | hxy_swap)
      · rcases (hMemBdry K₁ (x, y)).mp hxy_bdryK₁ with ⟨hxy_K₁, hyx_notK₁⟩
        have hyx_notR : (y, x) ∉ annDirEdges K_rem₀ :=
          fun hyx_R => hyx_notK₁ (hPermDir.symm.subset (List.mem_append_right _ hyx_R))
        have hxy_notB : (x, y) ∉ annDirEdges S_band :=
          fun hxy_B => Set.disjoint_left.mp hDisj (hE1 x y hxy_B) (hE2 x y hxy_bdryK₁)
        rcases List.mem_append.mp (hPermDir.mem_iff.mp hxy_K₁) with hxy_B | hxy_R
        · exact False.elim (hxy_notB hxy_B)
        · exact (hMemBdry K_rem₀ (x, y)).mpr ⟨hxy_R, hyx_notR⟩
      · have hyx_bdryB : (y, x) ∈ annBdryEdges S_band := by
          rcases List.mem_map.mp hxy_swap with ⟨⟨p₁, p₂⟩, hp, hswap⟩
          simp only [Prod.swap, Prod.mk.injEq] at hswap
          rcases hswap with ⟨rfl, rfl⟩
          exact hp
        rcases (hSeamEdge y x).mp hyx_bdryB with ⟨hyx_B, hxy_R⟩
        exact (hMemBdry K_rem₀ (x, y)).mpr
          ⟨hxy_R, fun hyx_R => hDisjDir (y, x) hyx_B (y, x) hyx_R rfl⟩

  
  
  
  
  have hD1 : ∀ (L : List AnnTri3) (v : R3),
      v ∈ annSurfVerts L ↔ annLinkArrows L v ≠ [] := by
    intro L v
    rw [hMemVerts]
    constructor
    · rintro ⟨t, ht, hv⟩ hNil
      have hMem : ∀ p, p ∉ annLinkArrows L v := by rw [hNil]; simp
      by_cases h1 : v = t.1
      · exact hMem (t.2.1, t.2.2) ((hMemLink L v (t.2.1, t.2.2)).mpr ⟨t, ht, Or.inl ⟨h1, rfl⟩⟩)
      · by_cases h2 : v = t.2.1
        · exact hMem (t.2.2, t.1) ((hMemLink L v (t.2.2, t.1)).mpr ⟨t, ht, Or.inr (Or.inl ⟨h1, h2, rfl⟩)⟩)
        · rcases hv with h | h | h
          · exact False.elim (h1 h)
          · exact False.elim (h2 h)
          · exact hMem (t.1, t.2.1)
              ((hMemLink L v (t.1, t.2.1)).mpr ⟨t, ht, Or.inr (Or.inr ⟨h1, h2, h, rfl⟩)⟩)
    · intro hNe
      cases hEqL : annLinkArrows L v with
      | nil => exact False.elim (hNe hEqL)
      | cons p ps =>
        have hp : p ∈ annLinkArrows L v := by rw [hEqL]; simp
        rcases (hMemLink L v p).mp hp with ⟨t, ht, ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3, _⟩⟩
        · exact ⟨t, ht, Or.inl h1⟩
        · exact ⟨t, ht, Or.inr (Or.inl h2)⟩
        · exact ⟨t, ht, Or.inr (Or.inr h3)⟩

  have hD2 : ∀ (L : List AnnTri3),
      (∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      ∀ (v x : R3), (v, x) ∈ annDirEdges L ↔ x ∈ (annLinkArrows L v).map Prod.fst := by
    intro L hDist v x
    rw [hMemDir, List.mem_map]
    constructor
    · rintro ⟨t, ht, hEq⟩
      rcases hDist t ht with ⟨h12, h23, h31⟩
      rcases hEq with h | h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨(t.2.1, t.2.2), (hMemLink L t.1 _).mpr ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨(t.2.2, t.1), (hMemLink L t.2.1 _).mpr ⟨t, ht, Or.inr (Or.inl ⟨h12.symm, rfl, rfl⟩)⟩, rfl⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨(t.1, t.2.1),
          (hMemLink L t.2.2 _).mpr ⟨t, ht, Or.inr (Or.inr ⟨h31, h23.symm, rfl, rfl⟩)⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rcases (hMemLink L v p).mp hp with ⟨t, ht, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
      · exact ⟨t, ht, Or.inl rfl⟩
      · exact ⟨t, ht, Or.inr (Or.inl rfl)⟩
      · exact ⟨t, ht, Or.inr (Or.inr rfl)⟩

  have hD3 : ∀ (L : List AnnTri3),
      (∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      ∀ (y v : R3), (y, v) ∈ annDirEdges L ↔ y ∈ (annLinkArrows L v).map Prod.snd := by
    intro L hDist y v
    rw [hMemDir, List.mem_map]
    constructor
    · rintro ⟨t, ht, hEq⟩
      rcases hDist t ht with ⟨h12, h23, h31⟩
      rcases hEq with h | h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨(t.2.2, t.1), (hMemLink L t.2.1 _).mpr ⟨t, ht, Or.inr (Or.inl ⟨h12.symm, rfl, rfl⟩)⟩, rfl⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨(t.1, t.2.1),
          (hMemLink L t.2.2 _).mpr ⟨t, ht, Or.inr (Or.inr ⟨h31, h23.symm, rfl, rfl⟩)⟩, rfl⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨(t.2.1, t.2.2), (hMemLink L t.1 _).mpr ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rcases (hMemLink L v p).mp hp with ⟨t, ht, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩
      · exact ⟨t, ht, Or.inr (Or.inr rfl)⟩
      · exact ⟨t, ht, Or.inl rfl⟩
      · exact ⟨t, ht, Or.inr (Or.inl rfl)⟩

  have hD4 : ∀ (L : List AnnTri3),
      (∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      ∀ (v x : R3),
        (v, x) ∈ annBdryEdges L ↔
          x ∈ (annLinkArrows L v).map Prod.fst ∧ x ∉ (annLinkArrows L v).map Prod.snd := by
    intro L hDist v x
    rw [hMemBdry, hD2 L hDist, hD3 L hDist]

  have hD5 : ∀ (L : List AnnTri3),
      (∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
      ∀ (y v : R3),
        (y, v) ∈ annBdryEdges L ↔
          y ∈ (annLinkArrows L v).map Prod.snd ∧ y ∉ (annLinkArrows L v).map Prod.fst := by
    intro L hDist y v
    rw [hMemBdry, hD3 L hDist, hD2 L hDist]

  have hTriDist_B : ∀ t ∈ S_band, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
    fun t ht => hTriDist_K₁ t (hSub_B t ht)
  have hTriDist_R : ∀ t ∈ K_rem₀, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
    fun t ht => hTriDist_K₁ t (hSub_R t ht)

  have hPermLink : ∀ v : R3,
      (annLinkArrows K₁ v).Perm (annLinkArrows S_band v ++ annLinkArrows K_rem₀ v) := by
    intro v
    unfold annLinkArrows
    rw [← List.filterMap_append]
    exact hPerm.filterMap _

  have hFanPerm : ∀ {arrows₁ arrows₂ : List (R3 × R3)} {v : R3},
      arrows₁.Perm arrows₂ → IsValidVertexFan arrows₂ v → IsValidVertexFan arrows₁ v := by
    rintro arrows₁ arrows₂ v hp ⟨us, hus_nd, hv_notin, ⟨hk, hp'⟩ | ⟨hk, hp'⟩⟩
    · exact ⟨us, hus_nd, hv_notin, Or.inl ⟨hk, hp.trans hp'⟩⟩
    · exact ⟨us, hus_nd, hv_notin, Or.inr ⟨hk, hp.trans hp'⟩⟩

  
  let adjPairs : List R3 → List (R3 × R3) := fun L => L.zip L.tail
  let firstNext : List R3 → R3 → R3 := fun Z_tail last =>
    match Z_tail with
    | [] => last
    | z₁ :: _ => z₁

  have hGetIdx : ∀ (M : List R3) (a b : ℕ) (ha : a < M.length) (hb : b < M.length),
      a = b → M[a]'ha = M[b]'hb := by
    intro M a b ha hb h; subst h; rfl

  have hA1_lin : ∀ (L : List R3),
      ((List.finRange (L.length - 1)).map fun i =>
        (L[i.val]'(by omega), L[i.val + 1]'(by omega))) = adjPairs L := by
    intro L
    cases L with
    | nil => rfl
    | cons u₀ rest =>
      apply List.ext_getElem
      · simp [adjPairs]
      · intro i h₁ h₂
        simp only [List.getElem_map, List.getElem_finRange, adjPairs, List.getElem_zip]
        rfl

  have hA1_cyc : ∀ (u₀ : R3) (rest : List R3),
      ((List.finRange (u₀ :: rest).length).map fun i =>
        ((u₀ :: rest)[i.val]'i.isLt,
         (u₀ :: rest)[(i.val + 1) % (u₀ :: rest).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
        adjPairs ((u₀ :: rest) ++ [u₀]) := by
    intro u₀ rest
    apply List.ext_getElem
    · simp [adjPairs]
    · intro i h₁ h₂
      simp only [List.length_map, List.length_finRange, List.length_cons] at h₁
      simp only [List.getElem_map, List.getElem_finRange, adjPairs, List.getElem_zip]
      change ((u₀ :: rest)[i]'(by simp; omega),
              (u₀ :: rest)[(i + 1) % (rest.length + 1)]'(Nat.mod_lt _ (by omega))) =
             (((u₀ :: rest) ++ [u₀])[i]'(by simp; omega),
              (rest ++ [u₀])[i]'(by simp; omega))
      refine Prod.ext ?_ ?_
      · exact (List.getElem_append_left (by simp; omega)).symm
      · by_cases hi : i < rest.length
        · have hmod : (i + 1) % (rest.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hGetIdx (u₀ :: rest) _ (i + 1) _ (by simp; omega) hmod,
              List.getElem_append_left hi]
          rfl
        · have hi_eq : i = rest.length := by omega
          subst hi_eq
          have hmod : (rest.length + 1) % (rest.length + 1) = 0 := Nat.mod_self _
          rw [hGetIdx (u₀ :: rest) _ 0 _ (by simp) hmod,
              List.getElem_append_right (Nat.le_refl rest.length)]
          simp

  have hAdjFst : ∀ (x : R3) (rest : List R3),
      (adjPairs (x :: rest)).map Prod.fst = (x :: rest).dropLast := by
    intro x rest
    induction rest generalizing x with
    | nil => rfl
    | cons y rs ih =>
      change ((x, y) :: adjPairs (y :: rs)).map Prod.fst = x :: (y :: rs).dropLast
      simp only [List.map_cons, ih]

  have hAdjSnd : ∀ (x : R3) (rest : List R3),
      (adjPairs (x :: rest)).map Prod.snd = rest := by
    intro x rest
    induction rest generalizing x with
    | nil => rfl
    | cons y rs ih =>
      change ((x, y) :: adjPairs (y :: rs)).map Prod.snd = y :: rs
      simp only [List.map_cons, ih]

  have hAdjAppend : ∀ (P : List R3), P ≠ [] → ∀ (q₀ : R3) (Q_tail : List R3),
      adjPairs (P ++ (q₀ :: Q_tail)) = adjPairs (P ++ [q₀]) ++ adjPairs (q₀ :: Q_tail) := by
    intro P hP q₀ Q_tail
    induction P with
    | nil => exact False.elim (hP rfl)
    | cons p₀ ps ih =>
      cases ps with
      | nil => rfl
      | cons p₁ ps' =>
        have hStep := ih (List.cons_ne_nil _ _)
        change (p₀, p₁) :: adjPairs ((p₁ :: ps') ++ (q₀ :: Q_tail)) =
          (p₀, p₁) :: (adjPairs ((p₁ :: ps') ++ [q₀]) ++ adjPairs (q₀ :: Q_tail))
        rw [hStep]

  have hCycRotPerm : ∀ (p₀ : R3) (P_tail : List R3) (q₀ : R3) (Q_tail : List R3),
      (adjPairs (((q₀ :: Q_tail) ++ (p₀ :: P_tail)) ++ [q₀])).Perm
        (adjPairs (((p₀ :: P_tail) ++ (q₀ :: Q_tail)) ++ [p₀])) := by
    intro p₀ P_tail q₀ Q_tail
    have hL : ((q₀ :: Q_tail) ++ (p₀ :: P_tail)) ++ [q₀] =
        (q₀ :: Q_tail) ++ (p₀ :: (P_tail ++ [q₀])) := by simp [List.append_assoc]
    have hR : ((p₀ :: P_tail) ++ (q₀ :: Q_tail)) ++ [p₀] =
        (p₀ :: P_tail) ++ (q₀ :: (Q_tail ++ [p₀])) := by simp [List.append_assoc]
    rw [hL, hAdjAppend (q₀ :: Q_tail) (List.cons_ne_nil _ _) p₀ (P_tail ++ [q₀]),
        hR, hAdjAppend (p₀ :: P_tail) (List.cons_ne_nil _ _) q₀ (Q_tail ++ [p₀])]
    exact List.perm_append_comm

  have hHeadMem : ∀ (z₀ : R3) (Z_tail : List R3) (last : R3),
      (z₀, firstNext Z_tail last) ∈ adjPairs ((z₀ :: Z_tail) ++ [last]) := by
    intro z₀ Z_tail last
    cases Z_tail with
    | nil => exact List.mem_cons_self
    | cons z₁ rs => exact List.mem_cons_self

  have hLastMem : ∀ (P : List R3) (hP : P ≠ []) (u : R3),
      (P.getLast hP, u) ∈ adjPairs (P ++ [u]) := by
    intro P hP u
    induction P with
    | nil => exact False.elim (hP rfl)
    | cons p₀ ps ih =>
      cases ps with
      | nil => exact List.mem_cons_self
      | cons p₁ ps' =>
        exact List.mem_cons_of_mem _ (ih (List.cons_ne_nil _ _))

  have hFirstNextAppend : ∀ (Q_tail : List R3) (p₀ : R3) (P_tail : List R3) (last : R3),
      firstNext (Q_tail ++ (p₀ :: P_tail)) last = firstNext Q_tail p₀ := by
    intro Q_tail p₀ P_tail last
    cases Q_tail <;> rfl

  have hFirstTrans : ∀ (Pred : R3 × R3 → Prop) (Z_tail : List R3) (z₀ last : R3),
      ¬ Pred (z₀, firstNext Z_tail last) →
      (∃ e ∈ adjPairs ((z₀ :: Z_tail) ++ [last]), Pred e) →
      ∃ (P_tail : List R3) (u : R3) (Q_tail : List R3),
        Z_tail = P_tail ++ (u :: Q_tail) ∧
        (∀ e ∈ adjPairs ((z₀ :: P_tail) ++ [u]), ¬ Pred e) ∧
        Pred (u, firstNext Q_tail last) := by
    intro Pred Z_tail
    induction Z_tail with
    | nil =>
      intro z₀ last hNot0 ⟨e, he, hPe⟩
      change e ∈ [(z₀, last)] at he
      rw [List.mem_singleton] at he
      subst he
      exact False.elim (hNot0 hPe)
    | cons z₁ Z_rest ih =>
      intro z₀ last hNot0 ⟨e, he, hPe⟩
      change ¬ Pred (z₀, z₁) at hNot0
      change e ∈ (z₀, z₁) :: adjPairs ((z₁ :: Z_rest) ++ [last]) at he
      rcases List.mem_cons.mp he with rfl | he_tail
      · exact False.elim (hNot0 hPe)
      · by_cases h1 : Pred (z₁, firstNext Z_rest last)
        · refine ⟨[], z₁, Z_rest, rfl, ?_, h1⟩
          intro e' he'
          change e' ∈ [(z₀, z₁)] at he'
          rw [List.mem_singleton] at he'
          subst he'
          exact hNot0
        · obtain ⟨P_tail', u, Q_tail, hEq', hPref', hNext'⟩ :=
            ih z₁ last h1 ⟨e, he_tail, hPe⟩
          refine ⟨z₁ :: P_tail', u, Q_tail, by simp [hEq'], ?_, hNext'⟩
          intro e' he'
          change e' ∈ (z₀, z₁) :: adjPairs ((z₁ :: P_tail') ++ [u]) at he'
          rcases List.mem_cons.mp he' with rfl | he'_tail
          · exact hNot0
          · exact hPref' e' he'_tail

  have hNodupMapInjOn : ∀ {α β : Type} {M : List α} {f : α → β},
      (M.map f).Nodup → ∀ a ∈ M, ∀ b ∈ M, f a = f b → a = b := by
    intro α β M f hnd
    induction M with
    | nil => intro a ha; cases ha
    | cons m ms ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hm_not, hms_nd⟩
      intro a ha b hb hfab
      rcases List.mem_cons.mp ha with rfl | ha_ms <;>
        rcases List.mem_cons.mp hb with rfl | hb_ms
      · rfl
      · exfalso; exact hm_not (hfab ▸ List.mem_map_of_mem hb_ms)
      · exfalso; exact hm_not (hfab.symm ▸ List.mem_map_of_mem ha_ms)
      · exact ih hms_nd a ha_ms b hb_ms hfab

  have hPartSublist : ∀ {A_B A_R X Y : List (R3 × R3)},
      (X ++ Y).Nodup →
      (A_B ++ A_R).Perm (X ++ Y) →
      (∀ e ∈ X, e ∈ A_B) →
      (∀ e ∈ Y, e ∈ A_R) →
      A_B.Perm X ∧ A_R.Perm Y := by
    intro A_B A_R X Y hXY_nd hPermXY hX hY
    have hAB_nd_all : (A_B ++ A_R).Nodup := hPermXY.nodup_iff.mpr hXY_nd
    rcases List.nodup_append.mp hAB_nd_all with ⟨hAB_nd, hAR_nd, hDisjAB⟩
    rcases List.nodup_append.mp hXY_nd with ⟨hX_nd, hY_nd, _⟩
    refine ⟨(List.perm_ext_iff_of_nodup hAB_nd hX_nd).mpr ?_,
            (List.perm_ext_iff_of_nodup hAR_nd hY_nd).mpr ?_⟩
    · intro e
      refine ⟨fun he => ?_, hX e⟩
      have he_XY : e ∈ X ++ Y := hPermXY.mem_iff.mp (List.mem_append_left _ he)
      rcases List.mem_append.mp he_XY with heX | heY
      · exact heX
      · exact False.elim (hDisjAB e he e (hY e heY) rfl)
    · intro e
      refine ⟨fun he => ?_, hY e⟩
      have he_XY : e ∈ X ++ Y := hPermXY.mem_iff.mp (List.mem_append_right _ he)
      rcases List.mem_append.mp he_XY with heX | heY
      · exact False.elim (hDisjAB e (hX e heX) e he rfl)
      · exact heY

  
  
  
  have hBandVertClass : ∀ v ∈ annSurfVerts S_band,
      IsValidVertexFan (annLinkArrows S_band v) v ∧
      ((v ∉ annSurfVerts K_rem₀ ∧ ∀ u : R3, (v, u) ∉ annBdryEdges S_band) ∨
       (v ∈ annSurfVerts K_rem₀ ∧ IsValidVertexFan (annLinkArrows K_rem₀ v) v ∧
         ∃ w₀ : R3, ∀ u : R3, (v, u) ∈ annBdryEdges S_band ↔ u = w₀)) := by
    intro v hv_B
    rcases (hMemVerts S_band v).mp hv_B with ⟨t_v, ht_v, hv_tv⟩
    have hv_carB : v ∈ annSurfCarrier S_band := by
      refine ⟨t_v, ht_v, subset_convexHull ℝ ({t_v.1, t_v.2.1, t_v.2.2} : Set R3) ?_⟩
      rcases hv_tv with h | h | h <;> simp [h]
    have hv_K₁ : v ∈ annSurfVerts K₁ :=
      (hMemVerts K₁ v).mpr ⟨t_v, hSub_B t_v ht_v, hv_tv⟩
    obtain ⟨us, hus_nd, hv_notin_us, hFanCases⟩ := hFans_K₁ v hv_K₁
    
    rcases hFanCases with ⟨hk3, hPermCyc0⟩ | ⟨hk2, hPermLin0⟩
    swap
    · exfalso
      rw [hA1_lin] at hPermLin0
      rcases us with _ | ⟨u₀, _ | ⟨u₁, us_tail⟩⟩
      · simp at hk2
      · simp at hk2
      · have hu₀_fst : u₀ ∈ (annLinkArrows K₁ v).map Prod.fst := by
          apply (hPermLin0.map Prod.fst).symm.subset
          rw [hAdjFst]
          exact List.mem_cons_self
        have hu₀_not_snd : u₀ ∉ (annLinkArrows K₁ v).map Prod.snd := by
          intro hu₀_snd
          have hu₀_in : u₀ ∈ (adjPairs (u₀ :: u₁ :: us_tail)).map Prod.snd :=
            (hPermLin0.map Prod.snd).subset hu₀_snd
          rw [hAdjSnd] at hu₀_in
          exact (List.nodup_cons.mp hus_nd).1 hu₀_in
        have hvu₀_bdry : (v, u₀) ∈ annBdryEdges K₁ :=
          (hD4 K₁ hTriDist_K₁ v u₀).mpr ⟨hu₀_fst, hu₀_not_snd⟩
        exact Set.disjoint_left.mp hDisj hv_carB (hE2 v u₀ hvu₀_bdry)
    
    rcases us with _ | ⟨z₀, z_rest⟩
    · simp at hk3
    rw [hA1_cyc z₀ z_rest] at hPermCyc0
    let A_B := annLinkArrows S_band v
    let A_R := annLinkArrows K_rem₀ v
    let E₀ := adjPairs ((z₀ :: z_rest) ++ [z₀])
    have hAB_ne : A_B ≠ [] := (hD1 S_band v).mp hv_B
    have hPerm_E₀ : (A_B ++ A_R).Perm E₀ := (hPermLink v).symm.trans hPermCyc0

    
    have hLocBdry : ∀ (c₀ : R3) (c_rest : List R3),
        (c₀ :: c_rest).Nodup →
        (A_B ++ A_R).Perm (adjPairs ((c₀ :: c_rest) ++ [c₀])) →
        (∀ x u y : R3,
          (x, u) ∈ adjPairs ((c₀ :: c_rest) ++ [c₀]) →
          (u, y) ∈ adjPairs ((c₀ :: c_rest) ++ [c₀]) →
          (x, u) ∉ A_B → (u, y) ∈ A_B → (v, u) ∈ annBdryEdges S_band) ∧
        (∀ x u y : R3,
          (x, u) ∈ adjPairs ((c₀ :: c_rest) ++ [c₀]) →
          (u, y) ∈ adjPairs ((c₀ :: c_rest) ++ [c₀]) →
          (x, u) ∈ A_B → (u, y) ∉ A_B → (u, v) ∈ annBdryEdges S_band) := by
      intro c₀ c_rest hL_nd hPerm_EL
      have hFst_nd : ((adjPairs ((c₀ :: c_rest) ++ [c₀])).map Prod.fst).Nodup := by
        rw [List.cons_append, hAdjFst, ← List.cons_append, List.dropLast_concat]
        exact hL_nd
      have hSnd_nd : ((adjPairs ((c₀ :: c_rest) ++ [c₀])).map Prod.snd).Nodup := by
        rw [List.cons_append, hAdjSnd]
        exact (@List.perm_append_comm _ [c₀] c_rest).nodup_iff.mp hL_nd
      refine ⟨?_, ?_⟩
      · intro x u y hxu huy hxu_notB huy_B
        rw [hD4 S_band hTriDist_B]
        refine ⟨List.mem_map.mpr ⟨(u, y), huy_B, rfl⟩, ?_⟩
        intro hu_snd_mem
        rcases List.mem_map.mp hu_snd_mem with ⟨⟨x', u'⟩, hx'B, hEq_u⟩
        dsimp only at hEq_u
        rw [hEq_u] at hx'B
        have hx'EL : (x', u) ∈ adjPairs ((c₀ :: c_rest) ++ [c₀]) :=
          hPerm_EL.subset (List.mem_append_left _ hx'B)
        have hEqPair : (x, u) = (x', u) := hNodupMapInjOn hSnd_nd (x, u) hxu (x', u) hx'EL rfl
        exact hxu_notB (hEqPair ▸ hx'B)
      · intro x u y hxu huy hxu_B huy_notB
        rw [hD5 S_band hTriDist_B]
        refine ⟨List.mem_map.mpr ⟨(x, u), hxu_B, rfl⟩, ?_⟩
        intro hu_fst_mem
        rcases List.mem_map.mp hu_fst_mem with ⟨⟨u', y'⟩, hy'B, hEq_u⟩
        dsimp only at hEq_u
        rw [hEq_u] at hy'B
        have hy'EL : (u, y') ∈ adjPairs ((c₀ :: c_rest) ++ [c₀]) :=
          hPerm_EL.subset (List.mem_append_left _ hy'B)
        have hEqPair : (u, y) = (u, y') := hNodupMapInjOn hFst_nd (u, y) huy (u, y') hy'EL rfl
        exact huy_notB (hEqPair ▸ hy'B)

    by_cases hAllB : ∀ e ∈ E₀, e ∈ A_B
    · 
      have hE₀_nd : E₀.Nodup := by
        apply List.Nodup.of_map Prod.fst
        dsimp only [E₀]
        rw [List.cons_append, hAdjFst, ← List.cons_append, List.dropLast_concat]
        exact hus_nd
      have hPermSplit0 : A_B.Perm E₀ ∧ A_R.Perm [] := by
        simpa using hPartSublist (X := E₀) (Y := []) (by simpa using hE₀_nd)
          (by simpa using hPerm_E₀) hAllB (by intro e he; cases he)
      have hAR_nil : A_R = [] := by
        cases hEqR : A_R with
        | nil => rfl
        | cons r rs =>
          have hr : r ∈ ([] : List (R3 × R3)) := hPermSplit0.2.subset (by rw [hEqR]; simp)
          cases hr
      have hv_notR : v ∉ annSurfVerts K_rem₀ := by
        rw [hD1 K_rem₀ v]
        exact fun h => h hAR_nil
      have hFan_B : IsValidVertexFan A_B v := by
        refine ⟨z₀ :: z_rest, hus_nd, hv_notin_us, Or.inl ⟨hk3, ?_⟩⟩
        rw [hA1_cyc z₀ z_rest]
        exact hPermSplit0.1
      have hNoOut : ∀ u : R3, (v, u) ∉ annBdryEdges S_band := by
        intro u hvu
        rw [hD4 S_band hTriDist_B] at hvu
        rcases hvu with ⟨hu_fst, hu_not_snd⟩
        have hu_us : u ∈ z₀ :: z_rest := by
          have h1 : u ∈ E₀.map Prod.fst := (hPermSplit0.1.map Prod.fst).subset hu_fst
          dsimp only [E₀] at h1
          rwa [List.cons_append, hAdjFst, ← List.cons_append, List.dropLast_concat] at h1
        have hu_snd_E₀ : u ∈ E₀.map Prod.snd := by
          dsimp only [E₀]
          rw [List.cons_append, hAdjSnd]
          exact (@List.perm_append_comm _ [z₀] z_rest).subset hu_us
        exact hu_not_snd ((hPermSplit0.1.map Prod.snd).symm.subset hu_snd_E₀)
      exact ⟨hFan_B, Or.inl ⟨hv_notR, hNoOut⟩⟩
    · 
      push Not at hAllB
      rcases hAllB with ⟨e_neg, he_neg_E₀, he_neg_notB⟩
      have hExPosB : ∃ e_pos, e_pos ∈ A_B := by
        cases hEqB : A_B with
        | nil => exact False.elim (hAB_ne hEqB)
        | cons e_pos bs => exact ⟨e_pos, List.mem_cons_self⟩
      rcases hExPosB with ⟨e_pos, he_pos_B⟩
      have he_pos_E₀ : e_pos ∈ E₀ := hPerm_E₀.subset (List.mem_append_left _ he_pos_B)

      
      have hStep1 : ∃ (c₀ : R3) (c_rest : List R3),
          (c₀ :: c_rest).Perm (z₀ :: z_rest) ∧
          (A_B ++ A_R).Perm (adjPairs ((c₀ :: c_rest) ++ [c₀])) ∧
          (c₀, firstNext c_rest c₀) ∉ A_B := by
        by_cases he₀ : (z₀, firstNext z_rest z₀) ∈ A_B
        · obtain ⟨P₀_tail, c₀, Q₀, hEq₀, _, hc₀_notB⟩ :=
            hFirstTrans (fun e => e ∉ A_B) z_rest z₀ z₀ (not_not.mpr he₀)
              ⟨e_neg, he_neg_E₀, he_neg_notB⟩
          refine ⟨c₀, Q₀ ++ (z₀ :: P₀_tail), ?_, ?_, ?_⟩
          · rw [hEq₀]
            change ((c₀ :: Q₀) ++ (z₀ :: P₀_tail)).Perm ((z₀ :: P₀_tail) ++ (c₀ :: Q₀))
            exact List.perm_append_comm
          · have hRot := hCycRotPerm z₀ P₀_tail c₀ Q₀
            have hE₀_perm : E₀.Perm (adjPairs (((c₀ :: Q₀) ++ (z₀ :: P₀_tail)) ++ [c₀])) := by
              dsimp only [E₀]
              have hEqUs : (z₀ :: z_rest) ++ [z₀] =
                  ((z₀ :: P₀_tail) ++ (c₀ :: Q₀)) ++ [z₀] := by simp [hEq₀]
              rw [hEqUs]
              exact hRot.symm
            exact hPerm_E₀.trans hE₀_perm
          · rw [hFirstNextAppend Q₀ z₀ P₀_tail c₀]
            exact hc₀_notB
        · exact ⟨z₀, z_rest, List.Perm.refl _, hPerm_E₀, he₀⟩
      obtain ⟨c₀, c_rest, hPerm_c, hPerm_Ec, hc₀_head_notB⟩ := hStep1
      have hc_nd : (c₀ :: c_rest).Nodup := hPerm_c.nodup_iff.mpr hus_nd
      have hv_notin_c : v ∉ (c₀ :: c_rest) := fun h => hv_notin_us (hPerm_c.subset h)
      have he_pos_Ec : e_pos ∈ adjPairs ((c₀ :: c_rest) ++ [c₀]) :=
        hPerm_Ec.subset (List.mem_append_left _ he_pos_B)

      
      obtain ⟨P₁_tail, w₀, Q₁, hEq₁, hP₁_notB, hw₀_next_B⟩ :=
        hFirstTrans (fun e => e ∈ A_B) c_rest c₀ c₀ hc₀_head_notB ⟨e_pos, he_pos_Ec, he_pos_B⟩
      let rot_rest := Q₁ ++ (c₀ :: P₁_tail)
      let E_rot := adjPairs ((w₀ :: rot_rest) ++ [w₀])
      have hPerm_rot : (w₀ :: rot_rest).Perm (c₀ :: c_rest) := by
        rw [hEq₁]
        change ((w₀ :: Q₁) ++ (c₀ :: P₁_tail)).Perm ((c₀ :: P₁_tail) ++ (w₀ :: Q₁))
        exact List.perm_append_comm
      have hrot_nd : (w₀ :: rot_rest).Nodup := hPerm_rot.nodup_iff.mpr hc_nd
      have hv_notin_rot : v ∉ (w₀ :: rot_rest) := fun h => hv_notin_c (hPerm_rot.subset h)
      have hPerm_Erot : (A_B ++ A_R).Perm E_rot := by
        have hRot := hCycRotPerm c₀ P₁_tail w₀ Q₁
        have hEc_perm : (adjPairs ((c₀ :: c_rest) ++ [c₀])).Perm E_rot := by
          dsimp only [E_rot, rot_rest]
          have hEqC : (c₀ :: c_rest) ++ [c₀] =
              ((c₀ :: P₁_tail) ++ (w₀ :: Q₁)) ++ [c₀] := by simp [hEq₁]
          rw [hEqC]
          exact hRot.symm
        exact hPerm_Ec.trans hEc_perm
      have hw₀_head_B : (w₀, firstNext rot_rest w₀) ∈ A_B := by
        dsimp only [rot_rest]
        rw [hFirstNextAppend Q₁ c₀ P₁_tail w₀]
        exact hw₀_next_B
      let x_last := (c₀ :: P₁_tail).getLast (List.cons_ne_nil _ _)
      have hxlast_mem_sub : (x_last, w₀) ∈ adjPairs ((c₀ :: P₁_tail) ++ [w₀]) :=
        hLastMem (c₀ :: P₁_tail) (List.cons_ne_nil _ _) w₀
      have hxlast_notB : (x_last, w₀) ∉ A_B := hP₁_notB (x_last, w₀) hxlast_mem_sub
      have hxlast_Erot : (x_last, w₀) ∈ E_rot := by
        have hSplitErot : E_rot =
            adjPairs ((w₀ :: Q₁) ++ [c₀]) ++ adjPairs ((c₀ :: P₁_tail) ++ [w₀]) := by
          dsimp only [E_rot, rot_rest]
          have hAssoc : (w₀ :: (Q₁ ++ (c₀ :: P₁_tail))) ++ [w₀] =
              (w₀ :: Q₁) ++ (c₀ :: (P₁_tail ++ [w₀])) := by simp [List.append_assoc]
          rw [hAssoc, hAdjAppend (w₀ :: Q₁) (List.cons_ne_nil _ _) c₀ (P₁_tail ++ [w₀])]
          simp only [List.cons_append]
        rw [hSplitErot]
        exact List.mem_append_right _ hxlast_mem_sub

      have hLoc_rot := hLocBdry w₀ rot_rest hrot_nd hPerm_Erot
      have hvw₀_bdry : (v, w₀) ∈ annBdryEdges S_band :=
        hLoc_rot.1 x_last w₀ (firstNext rot_rest w₀)
          hxlast_Erot (hHeadMem w₀ rot_rest w₀) hxlast_notB hw₀_head_B

      
      obtain ⟨W_B_tail, w_m, W_R_tail, hEq_rot, hWB_not_notB, hWR_head_notB⟩ :=
        hFirstTrans (fun e => e ∉ A_B) rot_rest w₀ w₀ (not_not.mpr hw₀_head_B)
          ⟨(x_last, w₀), hxlast_Erot, hxlast_notB⟩
      have hWB_allB : ∀ e ∈ adjPairs ((w₀ :: W_B_tail) ++ [w_m]), e ∈ A_B :=
        fun e he => not_not.mp (hWB_not_notB e he)
      have hSplit_Erot : E_rot =
          adjPairs ((w₀ :: W_B_tail) ++ [w_m]) ++ adjPairs ((w_m :: W_R_tail) ++ [w₀]) := by
        dsimp only [E_rot]
        rw [hEq_rot]
        have hAssoc : (w₀ :: (W_B_tail ++ (w_m :: W_R_tail))) ++ [w₀] =
            (w₀ :: W_B_tail) ++ (w_m :: (W_R_tail ++ [w₀])) := by simp [List.append_assoc]
        rw [hAssoc]
        exact hAdjAppend (w₀ :: W_B_tail) (List.cons_ne_nil _ _) w_m (W_R_tail ++ [w₀])

      let x_m := (w₀ :: W_B_tail).getLast (List.cons_ne_nil _ _)
      have hxm_mem : (x_m, w_m) ∈ adjPairs ((w₀ :: W_B_tail) ++ [w_m]) :=
        hLastMem (w₀ :: W_B_tail) (List.cons_ne_nil _ _) w_m
      have hwm_bdry : (w_m, v) ∈ annBdryEdges S_band := by
        apply hLoc_rot.2 x_m w_m (firstNext W_R_tail w₀)
        · change (x_m, w_m) ∈ E_rot
          rw [hSplit_Erot]; exact List.mem_append_left _ hxm_mem
        · change (w_m, firstNext W_R_tail w₀) ∈ E_rot
          rw [hSplit_Erot]; exact List.mem_append_right _ (hHeadMem w_m W_R_tail w₀)
        · exact hWB_allB (x_m, w_m) hxm_mem
        · exact hWR_head_notB

      
      have hWR_noB : ∀ e ∈ adjPairs ((w_m :: W_R_tail) ++ [w₀]), e ∉ A_B := by
        intro e_bad he_bad_mem he_bad_B
        obtain ⟨P₂_tail, u₃, Q₂_tail, hEq_WR, hP₂_notB, hu₃_next_B⟩ :=
          hFirstTrans (fun e => e ∈ A_B) W_R_tail w_m w₀ hWR_head_notB ⟨e_bad, he_bad_mem, he_bad_B⟩
        let x₃ := (w_m :: P₂_tail).getLast (List.cons_ne_nil _ _)
        have hx₃_mem : (x₃, u₃) ∈ adjPairs ((w_m :: P₂_tail) ++ [u₃]) :=
          hLastMem (w_m :: P₂_tail) (List.cons_ne_nil _ _) u₃
        have hSplit_WR : adjPairs ((w_m :: W_R_tail) ++ [w₀]) =
            adjPairs ((w_m :: P₂_tail) ++ [u₃]) ++ adjPairs ((u₃ :: Q₂_tail) ++ [w₀]) := by
          rw [hEq_WR]
          have hAssoc : (w_m :: (P₂_tail ++ (u₃ :: Q₂_tail))) ++ [w₀] =
              (w_m :: P₂_tail) ++ (u₃ :: (Q₂_tail ++ [w₀])) := by simp [List.append_assoc]
          rw [hAssoc]
          exact hAdjAppend (w_m :: P₂_tail) (List.cons_ne_nil _ _) u₃ (Q₂_tail ++ [w₀])
        have hvu₃_bdry : (v, u₃) ∈ annBdryEdges S_band := by
          apply hLoc_rot.1 x₃ u₃ (firstNext Q₂_tail w₀)
          · change (x₃, u₃) ∈ E_rot
            rw [hSplit_Erot, hSplit_WR]
            exact List.mem_append_right _ (List.mem_append_left _ hx₃_mem)
          · change (u₃, firstNext Q₂_tail w₀) ∈ E_rot
            rw [hSplit_Erot, hSplit_WR]
            exact List.mem_append_right _ (List.mem_append_right _ (hHeadMem u₃ Q₂_tail w₀))
          · exact hP₂_notB (x₃, u₃) hx₃_mem
          · exact hu₃_next_B
        
        have hrot_nd' : (w₀ :: (W_B_tail ++ (w_m :: (P₂_tail ++ (u₃ :: Q₂_tail))))).Nodup := by
          rwa [hEq_rot, hEq_WR] at hrot_nd
        rcases List.nodup_cons.mp hrot_nd' with ⟨hw₀_notin, htail_nd⟩
        have hw₀_ne_wm : w₀ ≠ w_m :=
          fun h => hw₀_notin (h ▸ List.mem_append_right _ List.mem_cons_self)
        have hw₀_ne_u₃ : w₀ ≠ u₃ :=
          fun h => hw₀_notin (h ▸ List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
        have hwm_nd : (w_m :: (P₂_tail ++ (u₃ :: Q₂_tail))).Nodup :=
          (List.nodup_append.mp htail_nd).2.1
        have hwm_ne_u₃ : w_m ≠ u₃ :=
          fun h => (List.nodup_cons.mp hwm_nd).1
            (h ▸ List.mem_append_right _ List.mem_cons_self)
        exact hDeg2 v hv_B w₀ w_m u₃ hw₀_ne_wm hwm_ne_u₃ hw₀_ne_u₃
          (Or.inl hvw₀_bdry) (Or.inr hwm_bdry) (Or.inl hvu₃_bdry)

      
      have hWR_allR : ∀ e ∈ adjPairs ((w_m :: W_R_tail) ++ [w₀]), e ∈ A_R := by
        intro e he
        have he_Erot : e ∈ E_rot := by
          rw [hSplit_Erot]; exact List.mem_append_right _ he
        rcases List.mem_append.mp (hPerm_Erot.symm.mem_iff.mp he_Erot) with heB | heR
        · exact False.elim (hWR_noB e he heB)
        · exact heR

      have hErot_nd : E_rot.Nodup := by
        apply List.Nodup.of_map Prod.fst
        dsimp only [E_rot]
        rw [List.cons_append, hAdjFst, ← List.cons_append, List.dropLast_concat]
        exact hrot_nd

      have hPermSplit2 :
          A_B.Perm (adjPairs ((w₀ :: W_B_tail) ++ [w_m])) ∧
          A_R.Perm (adjPairs ((w_m :: W_R_tail) ++ [w₀])) :=
        hPartSublist (hSplit_Erot ▸ hErot_nd) (hSplit_Erot ▸ hPerm_Erot) hWB_allB hWR_allR

      let us_B := (w₀ :: W_B_tail) ++ [w_m]
      let us_R := (w_m :: W_R_tail) ++ [w₀]
      have hus_B_nd : us_B.Nodup := by
        have hEqU : w₀ :: rot_rest = us_B ++ W_R_tail := by
          simp [us_B, hEq_rot, List.append_assoc]
        exact (List.nodup_append.mp (hEqU ▸ hrot_nd)).1
      have hv_notin_usB : v ∉ us_B := by
        intro hvB'
        apply hv_notin_rot
        rw [hEq_rot]
        rcases List.mem_append.mp hvB' with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1')
        · rw [List.mem_singleton.mp h2]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      have hFan_B : IsValidVertexFan A_B v := by
        refine ⟨us_B, hus_B_nd, hv_notin_usB, Or.inr ⟨by simp [us_B], ?_⟩⟩
        rw [hA1_lin]
        exact hPermSplit2.1

      have hus_R_nd : us_R.Nodup := by
        have hrot_nd2 : ((w_m :: W_R_tail) ++ (w₀ :: W_B_tail)).Nodup := by
          have hEqU : w₀ :: rot_rest = (w₀ :: W_B_tail) ++ (w_m :: W_R_tail) := by
            simp [hEq_rot]
          exact (@List.perm_append_comm _ (w₀ :: W_B_tail) (w_m :: W_R_tail)).nodup_iff.mp
            (hEqU ▸ hrot_nd)
        have hAssocR : (w_m :: W_R_tail) ++ (w₀ :: W_B_tail) = us_R ++ W_B_tail := by
          simp [us_R, List.append_assoc]
        exact (List.nodup_append.mp (hAssocR ▸ hrot_nd2)).1
      have hv_notin_usR : v ∉ us_R := by
        intro hvR'
        apply hv_notin_rot
        rw [hEq_rot]
        rcases List.mem_append.mp hvR' with h1 | h2
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ h1)
        · rw [List.mem_singleton.mp h2]
          exact List.mem_cons_self
      have hFan_R : IsValidVertexFan A_R v := by
        refine ⟨us_R, hus_R_nd, hv_notin_usR, Or.inr ⟨by simp [us_R], ?_⟩⟩
        rw [hA1_lin]
        exact hPermSplit2.2

      have hv_R : v ∈ annSurfVerts K_rem₀ := by
        rw [hD1 K_rem₀ v]
        intro hAR_nil
        have hMemR : (w_m, firstNext W_R_tail w₀) ∈ annLinkArrows K_rem₀ v :=
          hPermSplit2.2.symm.subset (hHeadMem w_m W_R_tail w₀)
        rw [hAR_nil] at hMemR
        cases hMemR

      have hOutIff : ∀ u : R3, (v, u) ∈ annBdryEdges S_band ↔ u = w₀ := by
        intro u
        rw [hD4 S_band hTriDist_B]
        have hFstPerm : (A_B.map Prod.fst).Perm (w₀ :: W_B_tail) := by
          have h1 := hPermSplit2.1.map Prod.fst
          rwa [List.cons_append, hAdjFst, ← List.cons_append, List.dropLast_concat] at h1
        have hSndPerm : (A_B.map Prod.snd).Perm (W_B_tail ++ [w_m]) := by
          have h1 := hPermSplit2.1.map Prod.snd
          rwa [List.cons_append, hAdjSnd] at h1
        rw [hFstPerm.mem_iff, hSndPerm.mem_iff]
        constructor
        · rintro ⟨hu_in, hu_notin⟩
          rcases List.mem_cons.mp hu_in with rfl | hu_tail
          · rfl
          · exact False.elim (hu_notin (List.mem_append_left _ hu_tail))
        · intro hu_eq
          rw [hu_eq]
          refine ⟨List.mem_cons_self, ?_⟩
          have husB_cons_nd : (w₀ :: (W_B_tail ++ [w_m])).Nodup := by
            simpa [us_B, List.cons_append] using hus_B_nd
          exact (List.nodup_cons.mp husB_cons_nd).1

      exact ⟨hFan_B, Or.inr ⟨hv_R, hFan_R, w₀, hOutIff⟩⟩

  
  have hFans_B : ∀ v ∈ annSurfVerts S_band, IsValidVertexFan (annLinkArrows S_band v) v :=
    fun v hv => (hBandVertClass v hv).1
  have hFans_R : ∀ v ∈ annSurfVerts K_rem₀, IsValidVertexFan (annLinkArrows K_rem₀ v) v := by
    intro v hv_R
    by_cases hv_B : v ∈ annSurfVerts S_band
    · rcases (hBandVertClass v hv_B).2 with ⟨hv_notR, _⟩ | ⟨_, hFanR, _⟩
      · exact False.elim (hv_notR hv_R)
      · exact hFanR
    · have hAB_nil : annLinkArrows S_band v = [] := by
        by_contra hNe
        exact hv_B ((hD1 S_band v).mpr hNe)
      have hv_K₁ : v ∈ annSurfVerts K₁ := by
        rcases (hMemVerts K_rem₀ v).mp hv_R with ⟨t, ht, hvt⟩
        exact (hMemVerts K₁ v).mpr ⟨t, hSub_R t ht, hvt⟩
      have hPermR : (annLinkArrows K_rem₀ v).Perm (annLinkArrows K₁ v) := by
        have hp := (hPermLink v).symm
        rwa [hAB_nil, List.nil_append] at hp
      exact hFanPerm hPermR (hFans_K₁ v hv_K₁)

  have hBdryFstVert : ∀ v u : R3, (v, u) ∈ annBdryEdges S_band → v ∈ annSurfVerts S_band := by
    intro v u hvu
    have hvu_dir : (v, u) ∈ annDirEdges S_band := ((hMemBdry S_band (v, u)).mp hvu).1
    rcases (hMemDir S_band (v, u)).mp hvu_dir with ⟨t, ht, hEq⟩
    refine (hMemVerts S_band v).mpr ⟨t, ht, ?_⟩
    rcases hEq with h | h | h <;> { rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp }

  have hVertShare : ∀ v : R3,
      (v ∈ annSurfVerts S_band ∧ v ∈ annSurfVerts K_rem₀) ↔
        ∃ u : R3, (v, u) ∈ annBdryEdges S_band := by
    intro v
    constructor
    · rintro ⟨hv_B, hv_R⟩
      rcases (hBandVertClass v hv_B).2 with ⟨hv_notR, _⟩ | ⟨_, _, w₀, hIff⟩
      · exact False.elim (hv_notR hv_R)
      · exact ⟨w₀, (hIff w₀).mpr rfl⟩
    · rintro ⟨u, hvu⟩
      have hv_B : v ∈ annSurfVerts S_band := hBdryFstVert v u hvu
      rcases (hBandVertClass v hv_B).2 with ⟨_, hNoOut⟩ | ⟨hv_R, _, _⟩
      · exact False.elim (hNoOut u hvu)
      · exact ⟨hv_B, hv_R⟩

  have hOutUnique : ∀ v u₁ u₂ : R3,
      (v, u₁) ∈ annBdryEdges S_band → (v, u₂) ∈ annBdryEdges S_band → u₁ = u₂ := by
    intro v u₁ u₂ hu₁ hu₂
    have hv_B : v ∈ annSurfVerts S_band := hBdryFstVert v u₁ hu₁
    rcases (hBandVertClass v hv_B).2 with ⟨_, hNoOut⟩ | ⟨_, _, w₀, hIff⟩
    · exact False.elim (hNoOut u₁ hu₁)
    · exact ((hIff u₁).mp hu₁).trans ((hIff u₂).mp hu₂).symm

  
  
  
  have hChi : annNegTwoChi K_rem₀ + annNegTwoChi S_band = annNegTwoChi K₁ := by
    have hLenTri : K₁.length = S_band.length + K_rem₀.length := by
      rw [hPerm.length_eq, List.length_append]
    have hLenBdry : (annBdryEdges K_rem₀).length =
        (annBdryEdges K₁).length + (annBdryEdges S_band).length := by
      rw [hBdryPerm.length_eq, List.length_append, List.length_map]
    let L_fst := (annBdryEdges S_band).map Prod.fst
    have hNodup_Lfst : L_fst.Nodup := by
      refine List.Nodup.map_on ?_ (hDirNodup_B.filter _)
      rintro ⟨v₁, u₁⟩ he₁ ⟨v₂, u₂⟩ he₂ hvEq
      dsimp only at hvEq
      subst hvEq
      exact Prod.ext rfl (hOutUnique v₁ u₁ u₂ he₁ he₂)
    classical
    let V₁ := (annSurfVerts K₁).toFinset
    let V_B := (annSurfVerts S_band).toFinset
    let V_R := (annSurfVerts K_rem₀).toFinset
    let F_fst := L_fst.toFinset
    have hCard_V₁ : V₁.card = (annSurfVerts K₁).length :=
      List.toFinset_card_of_nodup (hNodupVerts K₁)
    have hCard_VB : V_B.card = (annSurfVerts S_band).length :=
      List.toFinset_card_of_nodup (hNodupVerts S_band)
    have hCard_VR : V_R.card = (annSurfVerts K_rem₀).length :=
      List.toFinset_card_of_nodup (hNodupVerts K_rem₀)
    have hCard_F : F_fst.card = (annBdryEdges S_band).length := by
      rw [List.toFinset_card_of_nodup hNodup_Lfst, List.length_map]
    have hUnionV : V_B ∪ V_R = V₁ := by
      ext v
      simp only [V_B, V_R, V₁, Finset.mem_union, List.mem_toFinset, hMemVerts]
      constructor
      · rintro (⟨t, ht, hv⟩ | ⟨t, ht, hv⟩)
        · exact ⟨t, hSub_B t ht, hv⟩
        · exact ⟨t, hSub_R t ht, hv⟩
      · rintro ⟨t, ht, hv⟩
        rcases List.mem_append.mp (hPerm.mem_iff.mp ht) with htB | htR
        · exact Or.inl ⟨t, htB, hv⟩
        · exact Or.inr ⟨t, htR, hv⟩
    have hInterV : V_B ∩ V_R = F_fst := by
      ext v
      simp only [V_B, V_R, F_fst, L_fst, Finset.mem_inter, List.mem_toFinset, List.mem_map,
        Prod.exists]
      rw [hVertShare v]
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨v, u, hu, rfl⟩
      · rintro ⟨a, u, hu, rfl⟩
        exact ⟨u, hu⟩
    have hIE := Finset.card_union_add_card_inter V_B V_R
    rw [hUnionV, hInterV, hCard_V₁, hCard_F, hCard_VB, hCard_VR] at hIE
    unfold annNegTwoChi
    omega

  have hInterCar : annSurfCarrier K_rem₀ ∩ annSurfCarrier S_band = annBdryCarrier S_band := by
    ext z
    constructor
    · rintro ⟨⟨⟨q₀, q₁, q₂⟩, hσ_R, hz_σ⟩, ⟨⟨p₀, p₁, p₂⟩, hσ'_B, hz_σ'⟩⟩
      let σ : AnnTri3 := (q₀, q₁, q₂)
      let σ' : AnnTri3 := (p₀, p₁, p₂)
      have hNe_σσ' : σ ≠ σ' := fun h => hDisjTri σ' hσ'_B σ hσ_R h.symm
      have hσ_K₁ : σ ∈ K₁ := hSub_R σ hσ_R
      have hσ'_K₁ : σ' ∈ K₁ := hSub_B σ' hσ'_B
      rcases hTriDist_K₁ σ' hσ'_K₁ with ⟨hp01, hp12, hp20⟩
      let V_σ : Set R3 := {q₀, q₁, q₂}
      let V_σ' : Set R3 := {p₀, p₁, p₂}
      have hz_hull : z ∈ convexHull ℝ (V_σ ∩ V_σ') := by
        have hEqH := hInter_K₁ σ hσ_K₁ σ' hσ'_K₁
        have hz_inter : z ∈ annTriSet σ ∩ annTriSet σ' := ⟨hz_σ, hz_σ'⟩
        rwa [hEqH] at hz_inter

      
      have hSingleCase : ∀ v : R3, V_σ ∩ V_σ' = {v} → z ∈ annBdryCarrier S_band := by
        intro v hEq1
        have hz_eq : z = v := by
          have hz1 := hz_hull
          rw [hEq1, convexHull_singleton] at hz1
          exact Set.mem_singleton_iff.mp hz1
        subst hz_eq
        have hv_both : z ∈ V_σ ∩ V_σ' := by rw [hEq1]; exact Set.mem_singleton z
        have hv_R : z ∈ annSurfVerts K_rem₀ := by
          refine (hMemVerts K_rem₀ z).mpr ⟨σ, hσ_R, ?_⟩
          simpa [V_σ, σ] using hv_both.1
        have hv_B : z ∈ annSurfVerts S_band := by
          refine (hMemVerts S_band z).mpr ⟨σ', hσ'_B, ?_⟩
          simpa [V_σ', σ'] using hv_both.2
        obtain ⟨u, hzu⟩ := (hVertShare z).mp ⟨hv_B, hv_R⟩
        exact ⟨(z, u), hzu, left_mem_segment ℝ z u⟩

      
      have hPairCase : ∀ a b : R3,
          a ≠ b → V_σ ∩ V_σ' = {a, b} → (a, b) ∈ annDirEdges S_band →
          z ∈ annBdryCarrier S_band := by
        intro a b hab hEq2 hab_B
        have hz_seg : z ∈ segment ℝ a b := by
          have hz2 := hz_hull
          rwa [hEq2, convexHull_pair] at hz2
        have ha_Vσ : a ∈ V_σ := by
          have : a ∈ V_σ ∩ V_σ' := by rw [hEq2]; simp
          exact this.1
        have hb_Vσ : b ∈ V_σ := by
          have : b ∈ V_σ ∩ V_σ' := by rw [hEq2]; simp
          exact this.1
        have ha_cases : a = q₀ ∨ a = q₁ ∨ a = q₂ := by simpa [V_σ] using ha_Vσ
        have hb_cases : b = q₀ ∨ b = q₁ ∨ b = q₂ := by simpa [V_σ] using hb_Vσ
        have hEdgeR_or : (a, b) ∈ annDirEdges K_rem₀ ∨ (b, a) ∈ annDirEdges K_rem₀ := by
          rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl
          · exact False.elim (hab rfl)
          · exact Or.inl ((hMemDir K_rem₀ _).mpr ⟨σ, hσ_R, Or.inl rfl⟩)
          · exact Or.inr ((hMemDir K_rem₀ _).mpr ⟨σ, hσ_R, Or.inr (Or.inr rfl)⟩)
          · exact Or.inr ((hMemDir K_rem₀ _).mpr ⟨σ, hσ_R, Or.inl rfl⟩)
          · exact False.elim (hab rfl)
          · exact Or.inl ((hMemDir K_rem₀ _).mpr ⟨σ, hσ_R, Or.inr (Or.inl rfl)⟩)
          · exact Or.inl ((hMemDir K_rem₀ _).mpr ⟨σ, hσ_R, Or.inr (Or.inr rfl)⟩)
          · exact Or.inr ((hMemDir K_rem₀ _).mpr ⟨σ, hσ_R, Or.inr (Or.inl rfl)⟩)
          · exact False.elim (hab rfl)
        rcases hEdgeR_or with hab_R | hba_R
        · exact False.elim (hDisjDir (a, b) hab_B (a, b) hab_R rfl)
        · exact ⟨(a, b), (hSeamEdge a b).mpr ⟨hab_B, hba_R⟩, hz_seg⟩

      
      by_cases hp0 : p₀ ∈ V_σ <;> by_cases hp1 : p₁ ∈ V_σ <;> by_cases hp2 : p₂ ∈ V_σ
      · 
        exfalso
        have hp0' : p₀ = q₀ ∨ p₀ = q₁ ∨ p₀ = q₂ := by simpa [V_σ] using hp0
        have hp1' : p₁ = q₀ ∨ p₁ = q₁ ∨ p₁ = q₂ := by simpa [V_σ] using hp1
        have hp2' : p₂ = q₀ ∨ p₂ = q₁ ∨ p₂ = q₂ := by simpa [V_σ] using hp2
        have hSetEq : V_σ = V_σ' := by
          rcases hp0' with rfl | rfl | rfl <;>
            rcases hp1' with h1 | h1 | h1 <;>
            rcases hp2' with h2 | h2 | h2
          all_goals try (exfalso; exact hp01 h1.symm)
          all_goals try (exfalso; exact hp12 (h1.trans h2.symm))
          all_goals try (exfalso; exact hp20 h2)
          all_goals (ext w; simp [V_σ, V_σ', h1, h2]; try tauto)
        exact hNe_σσ' (hNoPillow σ hσ_K₁ σ' hσ'_K₁ hSetEq)
      · 
        apply hPairCase p₀ p₁ hp01
        · ext w; simp only [V_σ', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hw, rfl | rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hp2 hw)
          · rintro (rfl | rfl)
            · exact ⟨hp0, Or.inl rfl⟩
            · exact ⟨hp1, Or.inr (Or.inl rfl)⟩
        · exact (hMemDir S_band _).mpr ⟨σ', hσ'_B, Or.inl rfl⟩
      · 
        apply hPairCase p₂ p₀ hp20
        · ext w; simp only [V_σ', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hw, rfl | rfl | rfl⟩
            · exact Or.inr rfl
            · exact False.elim (hp1 hw)
            · exact Or.inl rfl
          · rintro (rfl | rfl)
            · exact ⟨hp2, Or.inr (Or.inr rfl)⟩
            · exact ⟨hp0, Or.inl rfl⟩
        · exact (hMemDir S_band _).mpr ⟨σ', hσ'_B, Or.inr (Or.inr rfl)⟩
      · 
        apply hSingleCase p₀
        ext w; simp only [V_σ', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩
          · rfl
          · exact False.elim (hp1 hw)
          · exact False.elim (hp2 hw)
        · rintro rfl
          exact ⟨hp0, Or.inl rfl⟩
      · 
        apply hPairCase p₁ p₂ hp12
        · ext w; simp only [V_σ', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hw, rfl | rfl | rfl⟩
            · exact False.elim (hp0 hw)
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hp1, Or.inr (Or.inl rfl)⟩
            · exact ⟨hp2, Or.inr (Or.inr rfl)⟩
        · exact (hMemDir S_band _).mpr ⟨σ', hσ'_B, Or.inr (Or.inl rfl)⟩
      · 
        apply hSingleCase p₁
        ext w; simp only [V_σ', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩
          · exact False.elim (hp0 hw)
          · rfl
          · exact False.elim (hp2 hw)
        · rintro rfl
          exact ⟨hp1, Or.inr (Or.inl rfl)⟩
      · 
        apply hSingleCase p₂
        ext w; simp only [V_σ', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩
          · exact False.elim (hp0 hw)
          · exact False.elim (hp1 hw)
          · rfl
        · rintro rfl
          exact ⟨hp2, Or.inr (Or.inr rfl)⟩
      · 
        exfalso
        have hEmpty : V_σ ∩ V_σ' = ∅ := by
          ext w; simp only [V_σ', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hw, rfl | rfl | rfl⟩
          · exact hp0 hw
          · exact hp1 hw
          · exact hp2 hw
        rw [hEmpty, convexHull_empty] at hz_hull
        exact hz_hull
    · 
      rintro ⟨⟨a, b⟩, hab_bdryB, hz_seg⟩
      dsimp only at hz_seg
      rcases (hSeamEdge a b).mp hab_bdryB with ⟨hab_B, hba_R⟩
      refine ⟨hDirSegSub K_rem₀ b a hba_R ?_, hDirSegSub S_band a b hab_B hz_seg⟩
      rwa [segment_symm ℝ a b] at hz_seg

  exact ⟨⟨hNodup_B, hDirNodup_B, hNC_B, hInter_B, hFans_B⟩,
         ⟨hNodup_R, hDirNodup_R, hNC_R, hInter_R, hFans_R⟩,
         hBdryPerm, hChi, hInterCar⟩


theorem rim_band_bdry_split_to_cap_seam_edges (E_Δ : R3 → R3)
    (T_rim S_band : List AnnTri3)
    (V_pin : List R3)
    (hInj_E : Set.InjOn E_Δ (closedCube3 1))
    (hCar_rim : annSurfCarrier T_rim = sreCubeRimSet)
    (hAff_E_rim : ∀ τ ∈ T_rim, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ))
    (hOri_band : IsOrientedTriSurf2 S_band)
    (hSub_band : ∀ σ ∈ S_band, ∃ τ ∈ T_rim, annTriSet σ ⊆ E_Δ '' annTriSet τ)
    (hSeg_bdry : ∀ e ∈ annBdryEdges S_band,
      segment ℝ e.1 e.2 ⊆ E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)))
    (hBdryCar_band : annBdryCarrier S_band = E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)))
    (hPin_verts : ∀ u ∈ V_pin, u ∈ sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1) →
      E_Δ u ∈ annSurfVerts S_band) :
    ∃ (B_seam_pos B_seam_neg : List (R3 × R3)),
      ((annBdryEdges S_band).map Prod.swap).Perm (B_seam_pos ++ B_seam_neg) ∧
      sreIsCapSeamEdges E_Δ 1 V_pin B_seam_pos ∧
      sreIsCapSeamEdges E_Δ (-1) V_pin B_seam_neg :=
by
  rcases hOri_band with ⟨_hNodup_band, hDirNodup, hNonCol, hConf, hFans⟩
  have hTriDist : ∀ t ∈ S_band, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    have hnc := hNonCol t ht
    refine ⟨?_, ?_, ?_⟩
    · intro h12
      apply hnc
      refine (collinear_pair ℝ t.2.1 t.2.2).subset ?_
      rintro z (rfl | rfl | rfl)
      · rw [h12]; exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro h23
      apply hnc
      refine (collinear_pair ℝ t.1 t.2.2).subset ?_
      rintro z (rfl | rfl | rfl)
      · exact Or.inl rfl
      · rw [h23]; exact Or.inr rfl
      · exact Or.inr rfl
    · intro h31
      apply hnc
      refine (collinear_pair ℝ t.1 t.2.1).subset ?_
      rintro z (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [h31]; exact Or.inl rfl
  have hNodup_bdry : (annBdryEdges S_band).Nodup :=
    hDirNodup.filter _
  have hBdry_iff : ∀ e : R3 × R3,
      e ∈ annBdryEdges S_band ↔ e ∈ annDirEdges S_band ∧ (e.2, e.1) ∉ annDirEdges S_band := by
    intro e
    unfold annBdryEdges
    rw [List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]
  have hVert_iff : ∀ v : R3,
      v ∈ annSurfVerts S_band ↔ ∃ t ∈ S_band, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro v
    dsimp only [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hv⟩
      exact ⟨t, ht, by simpa using hv⟩
    · rintro ⟨t, ht, hv⟩
      exact ⟨t, ht, by simpa using hv⟩
  have hDir_supp : ∀ e ∈ annDirEdges S_band,
      e.1 ≠ e.2 ∧ e.1 ∈ annSurfVerts S_band ∧ e.2 ∈ annSurfVerts S_band ∧
      ∃ t ∈ S_band, ({e.1, e.2} : Set R3) ⊆ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro e he
    dsimp only [annDirEdges] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, he_t⟩
    have hdist := hTriDist t ht
    have he_cases : e = (t.1, t.2.1) ∨ e = (t.2.1, t.2.2) ∨ e = (t.2.2, t.1) := by
      simpa using he_t
    rcases he_cases with rfl | rfl | rfl
    · refine ⟨hdist.1, (hVert_iff _).mpr ⟨t, ht, Or.inl rfl⟩,
        (hVert_iff _).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩, t, ht, ?_⟩
      rintro z (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · refine ⟨hdist.2.1, (hVert_iff _).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩,
        (hVert_iff _).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩, t, ht, ?_⟩
      rintro z (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · refine ⟨hdist.2.2, (hVert_iff _).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩,
        (hVert_iff _).mpr ⟨t, ht, Or.inl rfl⟩, t, ht, ?_⟩
      rintro z (rfl | rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
  have hHullInter : ∀ t ∈ S_band, ∀ F₁ F₂ : Set R3,
      F₁ ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      F₂ ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      convexHull ℝ F₁ ∩ convexHull ℝ F₂ = convexHull ℝ (F₁ ∩ F₂) := by
    intro t ht F₁ F₂ h₁ h₂
    classical
    have hAI3 : AffineIndependent ℝ ![t.1, t.2.1, t.2.2] :=
      affineIndependent_iff_not_collinear_set.mpr (hNonCol t ht)
    let s : Finset R3 := {t.1, t.2.1, t.2.2}
    let ι : s → Fin 3 := fun u =>
      if u.1 = t.1 then 0 else if u.1 = t.2.1 then 1 else 2
    have h_eval : ∀ u : s, (![t.1, t.2.1, t.2.2] : Fin 3 → R3) (ι u) = u.1 := by
      rintro ⟨x, hx⟩
      have hx' : x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by simpa [s] using hx
      dsimp only [ι]
      split_ifs with hxa hxb
      · exact hxa.symm
      · exact hxb.symm
      · rcases hx' with rfl | rfl | rfl
        · exact False.elim (hxa rfl)
        · exact False.elim (hxb rfl)
        · rfl
    have hInj_ι : Function.Injective ι := by
      intro u v huv
      apply Subtype.ext
      calc u.1 = (![t.1, t.2.1, t.2.2] : Fin 3 → R3) (ι u) := (h_eval u).symm
        _ = (![t.1, t.2.1, t.2.2] : Fin 3 → R3) (ι v) := by rw [huv]
        _ = v.1 := h_eval v
    have hcomp : ((↑) : s → R3) = (![t.1, t.2.1, t.2.2] : Fin 3 → R3) ∘ ι := by
      funext u
      exact (h_eval u).symm
    have hAIs : AffineIndependent ℝ ((↑) : s → R3) := by
      rw [hcomp]
      exact hAI3.comp_embedding ⟨ι, hInj_ι⟩
    let f₁ : Finset R3 := s.filter (· ∈ F₁)
    let f₂ : Finset R3 := s.filter (· ∈ F₂)
    have hf₁ : (↑f₁ : Set R3) = F₁ := by
      ext x
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun hx => hx.2, fun hx => ⟨by simpa [s] using h₁ hx, hx⟩⟩
    have hf₂ : (↑f₂ : Set R3) = F₂ := by
      ext x
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun hx => hx.2, fun hx => ⟨by simpa [s] using h₂ hx, hx⟩⟩
    rw [← hf₁, ← hf₂]
    exact (hAIs.convexHull_inter (Finset.filter_subset _ s) (Finset.filter_subset _ s)).symm
  have hInter_bdry : ∀ e₁ ∈ annBdryEdges S_band, ∀ e₂ ∈ annBdryEdges S_band, e₁ ≠ e₂ →
      ({e₁.1, e₁.2} : Set R3) ≠ {e₂.1, e₂.2} ∧
      segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 ⊆
        ({e₁.1, e₁.2} : Set R3) ∩ ({e₂.1, e₂.2} : Set R3) := by
    intro e₁ he₁ e₂ he₂ hne
    rcases (hBdry_iff e₁).mp he₁ with ⟨he₁_dir, he₁_opp⟩
    rcases (hBdry_iff e₂).mp he₂ with ⟨he₂_dir, _he₂_opp⟩
    rcases hDir_supp e₁ he₁_dir with ⟨he₁_ne, _, _, t₁, ht₁, hSub₁⟩
    rcases hDir_supp e₂ he₂_dir with ⟨_he₂_ne, _, _, t₂, ht₂, hSub₂⟩
    let E₁ : Set R3 := {e₁.1, e₁.2}
    let E₂ : Set R3 := {e₂.1, e₂.2}
    have hNotBoth : ¬ (e₁.1 ∈ E₂ ∧ e₁.2 ∈ E₂) := by
      rintro ⟨h1, h2⟩
      rcases (show e₁.1 = e₂.1 ∨ e₁.1 = e₂.2 from h1) with h1a | h1b <;>
      rcases (show e₁.2 = e₂.1 ∨ e₁.2 = e₂.2 from h2) with h2a | h2b
      · exact he₁_ne (h1a.trans h2a.symm)
      · exact hne (Prod.ext h1a h2b)
      · apply he₁_opp
        have hswap : (e₁.2, e₁.1) = e₂ := Prod.ext h2a h1b
        rw [hswap]
        exact he₂_dir
      · exact he₁_ne (h1b.trans h2b.symm)
    have hSet_ne : E₁ ≠ E₂ := by
      intro hEq
      apply hNotBoth
      exact ⟨hEq ▸ Or.inl rfl, hEq ▸ Or.inr rfl⟩
    refine ⟨hSet_ne, ?_⟩
    rintro z ⟨hz₁, hz₂⟩
    rw [← convexHull_pair] at hz₁ hz₂
    have hz_t₁ : z ∈ annTriSet t₁ := convexHull_mono hSub₁ hz₁
    have hz_t₂ : z ∈ annTriSet t₂ := convexHull_mono hSub₂ hz₂
    have hz_conf : z ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      rw [← hConf t₁ ht₁ t₂ ht₂]
      exact ⟨hz_t₁, hz_t₂⟩
    have hz_step1 : z ∈ convexHull ℝ (E₁ ∩ ({t₁.1, t₁.2.1, t₁.2.2} ∩ {t₂.1, t₂.2.1, t₂.2.2})) := by
      rw [← hHullInter t₁ ht₁ E₁ _ hSub₁ Set.inter_subset_left]
      exact ⟨hz₁, hz_conf⟩
    have hEq_inter1 : E₁ ∩ ({t₁.1, t₁.2.1, t₁.2.2} ∩ {t₂.1, t₂.2.1, t₂.2.2}) =
        E₁ ∩ {t₂.1, t₂.2.1, t₂.2.2} := by
      ext w
      exact ⟨fun hw => ⟨hw.1, hw.2.2⟩, fun hw => ⟨hw.1, hSub₁ hw.1, hw.2⟩⟩
    rw [hEq_inter1] at hz_step1
    have hz_step2 : z ∈ convexHull ℝ ((E₁ ∩ {t₂.1, t₂.2.1, t₂.2.2}) ∩ E₂) := by
      rw [← hHullInter t₂ ht₂ (E₁ ∩ {t₂.1, t₂.2.1, t₂.2.2}) E₂ Set.inter_subset_right hSub₂]
      exact ⟨hz_step1, hz₂⟩
    have hEq_inter2 : (E₁ ∩ {t₂.1, t₂.2.1, t₂.2.2}) ∩ E₂ = E₁ ∩ E₂ := by
      ext w
      exact ⟨fun hw => ⟨hw.1.1, hw.2⟩, fun hw => ⟨⟨hw.1, hSub₂ hw.2⟩, hw.2⟩⟩
    rw [hEq_inter2] at hz_step2
    by_cases h1 : e₁.1 ∈ E₂ <;> by_cases h2 : e₁.2 ∈ E₂
    · exact False.elim (hNotBoth ⟨h1, h2⟩)
    · have hSub_sng : E₁ ∩ E₂ ⊆ {e₁.1} := by
        rintro w ⟨hw₁, hw₂⟩
        rcases (show w = e₁.1 ∨ w = e₁.2 from hw₁) with rfl | rfl
        · rfl
        · exact False.elim (h2 hw₂)
      have hz_eq : z ∈ ({e₁.1} : Set R3) := by
        simpa only [convexHull_singleton] using convexHull_mono hSub_sng hz_step2
      have hzw : z = e₁.1 := hz_eq
      rw [hzw]
      exact ⟨Or.inl rfl, h1⟩
    · have hSub_sng : E₁ ∩ E₂ ⊆ {e₁.2} := by
        rintro w ⟨hw₁, hw₂⟩
        rcases (show w = e₁.1 ∨ w = e₁.2 from hw₁) with rfl | rfl
        · exact False.elim (h1 hw₂)
        · rfl
      have hz_eq : z ∈ ({e₁.2} : Set R3) := by
        simpa only [convexHull_singleton] using convexHull_mono hSub_sng hz_step2
      have hzw : z = e₁.2 := hz_eq
      rw [hzw]
      exact ⟨Or.inr rfl, h2⟩
    · have hEmpty : E₁ ∩ E₂ = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hw₁ hw₂
        rcases (show w = e₁.1 ∨ w = e₁.2 from hw₁) with rfl | rfl
        · exact h1 hw₂
        · exact h2 hw₂
      rw [hEmpty, convexHull_empty] at hz_step2
      exact False.elim hz_step2
  have hVertRig_bdry : ∀ v ∈ annSurfVerts S_band, ∀ e ∈ annBdryEdges S_band,
      v ∈ segment ℝ e.1 e.2 → v = e.1 ∨ v = e.2 := by
    intro v hv e he hv_seg
    rcases (hVert_iff v).mp hv with ⟨t₀, ht₀, hv_t₀⟩
    rcases hDir_supp e ((hBdry_iff e).mp he).1 with ⟨_, _, _, t₁, ht₁, hSub₁⟩
    have hSub₀ : ({v} : Set R3) ⊆ {t₀.1, t₀.2.1, t₀.2.2} := by
      rintro z rfl
      exact hv_t₀
    have hv_hull₀ : v ∈ convexHull ℝ ({v} : Set R3) := by
      rw [convexHull_singleton]
      rfl
    rw [← convexHull_pair] at hv_seg
    have hv_conf : v ∈ convexHull ℝ (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ {t₁.1, t₁.2.1, t₁.2.2}) := by
      rw [← hConf t₀ ht₀ t₁ ht₁]
      exact ⟨convexHull_mono hSub₀ hv_hull₀, convexHull_mono hSub₁ hv_seg⟩
    have hv_step1 : v ∈ convexHull ℝ (({v} : Set R3) ∩
        ({t₀.1, t₀.2.1, t₀.2.2} ∩ {t₁.1, t₁.2.1, t₁.2.2})) := by
      rw [← hHullInter t₀ ht₀ {v} _ hSub₀ Set.inter_subset_left]
      exact ⟨hv_hull₀, hv_conf⟩
    have hv_in_t₁ : v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := by
      by_contra hnot
      have hEmpty : ({v} : Set R3) ∩ ({t₀.1, t₀.2.1, t₀.2.2} ∩ {t₁.1, t₁.2.1, t₁.2.2}) = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl _ hw₁
        exact hnot hw₁
      rw [hEmpty, convexHull_empty] at hv_step1
      exact hv_step1
    have hSub₀' : ({v} : Set R3) ⊆ {t₁.1, t₁.2.1, t₁.2.2} := by
      rintro z rfl
      exact hv_in_t₁
    have hv_step2 : v ∈ convexHull ℝ (({v} : Set R3) ∩ {e.1, e.2}) := by
      rw [← hHullInter t₁ ht₁ {v} {e.1, e.2} hSub₀' hSub₁]
      exact ⟨hv_hull₀, hv_seg⟩
    change v ∈ ({e.1, e.2} : Set R3)
    by_contra hnot_e
    have hEmpty2 : ({v} : Set R3) ∩ {e.1, e.2} = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl hwe
      exact hnot_e hwe
    rw [hEmpty2, convexHull_empty] at hv_step2
    exact hv_step2
  have hArrow_fst : ∀ v x : R3,
      (v, x) ∈ annDirEdges S_band ↔ x ∈ (annLinkArrows S_band v).map Prod.fst := by
    intro v x
    dsimp only [annDirEdges, annLinkArrows]
    rw [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨t, ht, he_t⟩
      have hdist := hTriDist t ht
      have he_cases : (v, x) = (t.1, t.2.1) ∨ (v, x) = (t.2.1, t.2.2) ∨ (v, x) = (t.2.2, t.1) := by
        simpa using he_t
      rcases he_cases with h1 | h2 | h3
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        refine ⟨(t.2.1, t.2.2), List.mem_filterMap.mpr ⟨t, ht, ?_⟩, rfl⟩
        simp
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        have hne1 : t.2.1 ≠ t.1 := hdist.1.symm
        refine ⟨(t.2.2, t.1), List.mem_filterMap.mpr ⟨t, ht, ?_⟩, rfl⟩
        simp [hne1]
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        have hne1 : t.2.2 ≠ t.1 := hdist.2.2
        have hne2 : t.2.2 ≠ t.2.1 := hdist.2.1.symm
        refine ⟨(t.1, t.2.1), List.mem_filterMap.mpr ⟨t, ht, ?_⟩, rfl⟩
        simp [hne1, hne2]
    · rintro ⟨p, hp_mem, rfl⟩
      rw [List.mem_filterMap] at hp_mem
      rcases hp_mem with ⟨t, ht, hopt⟩
      refine ⟨t, ht, ?_⟩
      by_cases h1 : v = t.1
      · subst h1
        simp at hopt
        rw [← hopt]; simp
      · by_cases h2 : v = t.2.1
        · subst h2
          simp [h1] at hopt
          rw [← hopt]; simp
        · by_cases h3 : v = t.2.2
          · subst h3
            simp [h1, h2] at hopt
            rw [← hopt]; simp
          · simp [h1, h2, h3] at hopt
  have hArrow_snd : ∀ v x : R3,
      (x, v) ∈ annDirEdges S_band ↔ x ∈ (annLinkArrows S_band v).map Prod.snd := by
    intro v x
    dsimp only [annDirEdges, annLinkArrows]
    rw [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨t, ht, he_t⟩
      have hdist := hTriDist t ht
      have he_cases : (x, v) = (t.1, t.2.1) ∨ (x, v) = (t.2.1, t.2.2) ∨ (x, v) = (t.2.2, t.1) := by
        simpa using he_t
      rcases he_cases with h1 | h2 | h3
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        have hne1 : t.2.1 ≠ t.1 := hdist.1.symm
        refine ⟨(t.2.2, t.1), List.mem_filterMap.mpr ⟨t, ht, ?_⟩, rfl⟩
        simp [hne1]
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        have hne1 : t.2.2 ≠ t.1 := hdist.2.2
        have hne2 : t.2.2 ≠ t.2.1 := hdist.2.1.symm
        refine ⟨(t.1, t.2.1), List.mem_filterMap.mpr ⟨t, ht, ?_⟩, rfl⟩
        simp [hne1, hne2]
      · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        refine ⟨(t.2.1, t.2.2), List.mem_filterMap.mpr ⟨t, ht, ?_⟩, rfl⟩
        simp
    · rintro ⟨p, hp_mem, rfl⟩
      rw [List.mem_filterMap] at hp_mem
      rcases hp_mem with ⟨t, ht, hopt⟩
      refine ⟨t, ht, ?_⟩
      by_cases h1 : v = t.1
      · subst h1
        simp at hopt
        rw [← hopt]; simp
      · by_cases h2 : v = t.2.1
        · subst h2
          simp [h1] at hopt
          rw [← hopt]; simp
        · by_cases h3 : v = t.2.2
          · subst h3
            simp [h1, h2] at hopt
            rw [← hopt]; simp
          · simp [h1, h2, h3] at hopt
  have hBdry_out_iff : ∀ v x : R3,
      (v, x) ∈ annBdryEdges S_band ↔
        x ∈ (annLinkArrows S_band v).map Prod.fst ∧
        x ∉ (annLinkArrows S_band v).map Prod.snd := by
    intro v x
    rw [hBdry_iff, hArrow_fst, hArrow_snd]
  have hBdry_in_iff : ∀ v x : R3,
      (x, v) ∈ annBdryEdges S_band ↔
        x ∈ (annLinkArrows S_band v).map Prod.snd ∧
        x ∉ (annLinkArrows S_band v).map Prod.fst := by
    intro v x
    rw [hBdry_iff, hArrow_snd, hArrow_fst]
  have hFanDich : ∀ v ∈ annSurfVerts S_band,
      (∀ x : R3, (v, x) ∉ annBdryEdges S_band ∧ (x, v) ∉ annBdryEdges S_band) ∨
      (∃ u_out u_in : R3,
        (∀ x : R3, (v, x) ∈ annBdryEdges S_band ↔ x = u_out) ∧
        (∀ x : R3, (x, v) ∈ annBdryEdges S_band ↔ x = u_in)) := by
    intro v hv
    rcases hFans v hv with ⟨us, hus_nodup, _hv_not_us, hCases⟩
    have hGetEq : ∀ (a b : ℕ) (ha : a < us.length) (hb : b < us.length),
        a = b → us[a]'ha = us[b]'hb := by
      rintro a _ ha _ rfl
      rfl
    rcases hCases with ⟨hk3, hPerm⟩ | ⟨hk2, hPerm⟩
    · left
      have hk_pos : 0 < us.length := by omega
      have hEqMem : ∀ x : R3,
          x ∈ (annLinkArrows S_band v).map Prod.fst ↔
          x ∈ (annLinkArrows S_band v).map Prod.snd := by
        intro x
        rw [(hPerm.map Prod.fst).mem_iff, (hPerm.map Prod.snd).mem_iff,
            List.mem_map, List.mem_map]
        constructor
        · rintro ⟨a, ha_mem, rfl⟩
          rw [List.mem_map] at ha_mem
          rcases ha_mem with ⟨i, _, rfl⟩
          let idx : ℕ := if i.val = 0 then us.length - 1 else i.val - 1
          have hidx_lt : idx < us.length := by
            have := i.isLt
            dsimp only [idx]
            split_ifs <;> omega
          have hmod : (idx + 1) % us.length = i.val := by
            dsimp only [idx]
            split_ifs with hi0
            · have hk1 : us.length - 1 + 1 = us.length := by omega
              rw [hk1, Nat.mod_self, hi0]
            · have hi1 : i.val - 1 + 1 = i.val := by omega
              rw [hi1, Nat.mod_eq_of_lt i.isLt]
          refine ⟨(us[idx]'hidx_lt, us[(idx + 1) % us.length]'(Nat.mod_lt _ hk_pos)),
            List.mem_map.mpr ⟨⟨idx, hidx_lt⟩, List.mem_finRange _, rfl⟩, ?_⟩
          exact hGetEq _ _ _ _ hmod
        · rintro ⟨a, ha_mem, rfl⟩
          rw [List.mem_map] at ha_mem
          rcases ha_mem with ⟨i, _, rfl⟩
          let j : Fin us.length := ⟨(i.val + 1) % us.length, Nat.mod_lt _ hk_pos⟩
          exact ⟨(us[j.val]'j.isLt, us[(j.val + 1) % us.length]'(Nat.mod_lt _ hk_pos)),
            List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩, rfl⟩
      intro x
      rw [hBdry_out_iff, hBdry_in_iff, hEqMem x]
      exact ⟨fun h => h.2 h.1, fun h => h.2 h.1⟩
    · right
      have hfst : ∀ x : R3,
          x ∈ (annLinkArrows S_band v).map Prod.fst ↔
          ∃ (m : ℕ) (hm : m < us.length - 1), us[m]'(by omega) = x := by
        intro x
        rw [(hPerm.map Prod.fst).mem_iff, List.mem_map]
        constructor
        · rintro ⟨a, ha_mem, rfl⟩
          rw [List.mem_map] at ha_mem
          rcases ha_mem with ⟨i, _, rfl⟩
          exact ⟨i.val, i.isLt, rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact ⟨(us[m]'(by omega), us[m + 1]'(by omega)),
            List.mem_map.mpr ⟨⟨m, hm⟩, List.mem_finRange _, rfl⟩, rfl⟩
      have hsnd : ∀ x : R3,
          x ∈ (annLinkArrows S_band v).map Prod.snd ↔
          ∃ (m : ℕ) (hm : m < us.length - 1), us[m + 1]'(by omega) = x := by
        intro x
        rw [(hPerm.map Prod.snd).mem_iff, List.mem_map]
        constructor
        · rintro ⟨a, ha_mem, rfl⟩
          rw [List.mem_map] at ha_mem
          rcases ha_mem with ⟨i, _, rfl⟩
          exact ⟨i.val, i.isLt, rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact ⟨(us[m]'(by omega), us[m + 1]'(by omega)),
            List.mem_map.mpr ⟨⟨m, hm⟩, List.mem_finRange _, rfl⟩, rfl⟩
      refine ⟨us[0]'(by omega), us[us.length - 1]'(by omega), ?_, ?_⟩
      · intro x
        rw [hBdry_out_iff, hfst, hsnd]
        constructor
        · rintro ⟨⟨m, hm, rfl⟩, hnot⟩
          rcases m with _ | m
          · rfl
          · exfalso
            exact hnot ⟨m, by omega, rfl⟩
        · rintro rfl
          refine ⟨⟨0, by omega, rfl⟩, ?_⟩
          rintro ⟨m, hm, hEq⟩
          have := (hus_nodup.getElem_inj_iff).mp hEq
          omega
      · intro x
        rw [hBdry_in_iff, hsnd, hfst]
        constructor
        · rintro ⟨⟨m, hm, rfl⟩, hnot⟩
          by_cases hmk : m + 1 = us.length - 1
          · exact hGetEq _ _ _ _ hmk
          · exfalso
            exact hnot ⟨m + 1, by omega, rfl⟩
        · rintro rfl
          refine ⟨⟨us.length - 2, by omega, hGetEq _ _ _ _ (by omega)⟩, ?_⟩
          rintro ⟨m, hm, hEq⟩
          have := (hus_nodup.getElem_inj_iff).mp hEq
          omega
  have hDeg1_bdry : ∀ e₁ ∈ annBdryEdges S_band, ∀ e₂ ∈ annBdryEdges S_band,
      (e₁.1 = e₂.1 → e₁ = e₂) ∧ (e₁.2 = e₂.2 → e₁ = e₂) := by
    intro e₁ he₁ e₂ he₂
    have hv₁ : e₁.1 ∈ annSurfVerts S_band := (hDir_supp e₁ ((hBdry_iff e₁).mp he₁).1).2.1
    have hw₁ : e₁.2 ∈ annSurfVerts S_band := (hDir_supp e₁ ((hBdry_iff e₁).mp he₁).1).2.2.1
    constructor
    · intro h1
      rcases hFanDich e₁.1 hv₁ with hCyc | ⟨u_out, _, hout, _⟩
      · exact False.elim ((hCyc e₁.2).1 he₁)
      · have he₁_2 : e₁.2 = u_out := (hout e₁.2).mp he₁
        have he₂_at : (e₁.1, e₂.2) ∈ annBdryEdges S_band := by rw [h1]; exact he₂
        have he₂_2 : e₂.2 = u_out := (hout e₂.2).mp he₂_at
        exact Prod.ext h1 (he₁_2.trans he₂_2.symm)
    · intro h2
      rcases hFanDich e₁.2 hw₁ with hCyc | ⟨_, u_in, _, hin⟩
      · exact False.elim ((hCyc e₁.1).2 he₁)
      · have he₁_1 : e₁.1 = u_in := (hin e₁.1).mp he₁
        have he₂_at : (e₂.1, e₁.2) ∈ annBdryEdges S_band := by rw [h2]; exact he₂
        have he₂_1 : e₂.1 = u_in := (hin e₂.1).mp he₂_at
        exact Prod.ext (he₁_1.trans he₂_1.symm) h2
  have hPred_bdry : ∀ e ∈ annBdryEdges S_band,
      ∃ e_prev ∈ annBdryEdges S_band, e_prev.2 = e.1 := by
    intro e he
    have hv : e.1 ∈ annSurfVerts S_band := (hDir_supp e ((hBdry_iff e).mp he).1).2.1
    rcases hFanDich e.1 hv with hCyc | ⟨_, u_in, _, hin⟩
    · exact False.elim ((hCyc e.2).1 he)
    · exact ⟨(u_in, e.1), (hin u_in).mpr rfl, rfl⟩
  have hDisj_caps : Disjoint (E_Δ '' sreCubeCapBdry 1) (E_Δ '' sreCubeCapBdry (-1)) := by
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : x = y := hInj_E hx.1 hy.1 hyx.symm
    have hx2 : x 2 = 1 := hx.2.2
    have hy2 : y 2 = -1 := hy.2.2
    rw [hxy] at hx2
    linarith
  have hDich_bdry : ∀ e₀ ∈ annBdryEdges S_band,
      let e := Prod.swap e₀
      (∃ u ∈ sreCubeCapBdry 1, ∃ v ∈ sreCubeCapBdry 1,
        u ≠ v ∧ segment ℝ u v ⊆ sreCubeCapBdry 1 ∧
        e = (E_Δ u, E_Δ v) ∧ E_Δ '' segment ℝ u v = segment ℝ e.1 e.2) ∨
      (∃ u ∈ sreCubeCapBdry (-1), ∃ v ∈ sreCubeCapBdry (-1),
        u ≠ v ∧ segment ℝ u v ⊆ sreCubeCapBdry (-1) ∧
        e = (E_Δ u, E_Δ v) ∧ E_Δ '' segment ℝ u v = segment ℝ e.1 e.2) := by
    intro e₀ he₀
    dsimp only
    rcases hDir_supp e₀ ((hBdry_iff e₀).mp he₀).1 with ⟨he₀_ne, _, _, σ, hσ, hSub_σ⟩
    have he₀1_σ : e₀.1 ∈ annTriSet σ :=
      subset_convexHull ℝ ({σ.1, σ.2.1, σ.2.2} : Set R3) (hSub_σ (Or.inl rfl))
    have he₀2_σ : e₀.2 ∈ annTriSet σ :=
      subset_convexHull ℝ ({σ.1, σ.2.1, σ.2.2} : Set R3) (hSub_σ (Or.inr rfl))
    rcases hSub_band σ hσ with ⟨τ, hτ, hSub_στ⟩
    rcases hSub_στ he₀2_σ with ⟨u, hu_τ, hu_eq⟩
    rcases hSub_στ he₀1_σ with ⟨v, hv_τ, hv_eq⟩
    have huv_ne : u ≠ v := by
      intro huv
      apply he₀_ne
      rw [← hv_eq, ← hu_eq, huv]
    have he_uv : Prod.swap e₀ = (E_Δ u, E_Δ v) :=
      Prod.ext hu_eq.symm hv_eq.symm
    have hSeg_τ : segment ℝ u v ⊆ annTriSet τ :=
      (convex_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)).segment_subset hu_τ hv_τ
    have hτ_rim : annTriSet τ ⊆ sreCubeRimSet := by
      intro x hx
      rw [← hCar_rim]
      exact ⟨τ, hτ, hx⟩
    rcases hAff_E_rim τ hτ with ⟨A, hEqA⟩
    have hImg_seg : E_Δ '' segment ℝ u v = segment ℝ (Prod.swap e₀).1 (Prod.swap e₀).2 := by
      calc E_Δ '' segment ℝ u v
          = A '' segment ℝ u v := (hEqA.mono hSeg_τ).image_eq
        _ = segment ℝ (A u) (A v) := by
            rw [← convexHull_pair, AffineMap.image_convexHull, Set.image_pair, convexHull_pair]
        _ = segment ℝ (Prod.swap e₀).1 (Prod.swap e₀).2 := by
            rw [← hEqA hu_τ, ← hEqA hv_τ, hu_eq, hv_eq]
            rfl
    have hSeg_dom : segment ℝ u v ⊆ sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1) := by
      intro x hx
      have hx_cube : x ∈ closedCube3 1 := (hτ_rim (hSeg_τ hx)).1
      have hEx_seg : E_Δ x ∈ segment ℝ e₀.1 e₀.2 := by
        have hmem : E_Δ x ∈ E_Δ '' segment ℝ u v := Set.mem_image_of_mem E_Δ hx
        rw [hImg_seg] at hmem
        simpa only [Prod.fst_swap, Prod.snd_swap, segment_symm] using hmem
      rcases hSeg_bdry e₀ he₀ hEx_seg with ⟨y, hy_cap, hy_eq⟩
      have hy_cube : y ∈ closedCube3 1 := by
        rcases hy_cap with hy1 | hym1
        · exact hy1.1
        · exact hym1.1
      have hxy : x = y := hInj_E hx_cube hy_cube hy_eq.symm
      rwa [hxy]
    have hu_z : |u 2| ≤ 1 := (hτ_rim hu_τ).1 2
    have hv_z : |v 2| ≤ 1 := (hτ_rim hv_τ).1 2
    rcases abs_le.mp hu_z with ⟨hu_lo, hu_hi⟩
    rcases abs_le.mp hv_z with ⟨hv_lo, hv_hi⟩
    let m : R3 := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
    have hm_seg : m ∈ segment ℝ u v :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_z : m 2 = (1 / 2 : ℝ) * u 2 + (1 / 2 : ℝ) * v 2 := by
      simp [m]
    rcases hSeg_dom hm_seg with hm_pos | hm_neg
    · left
      have hm2 : m 2 = 1 := hm_pos.2.2
      have hu2 : u 2 = 1 := by linarith
      have hv2 : v 2 = 1 := by linarith
      have hSeg_pos : segment ℝ u v ⊆ sreCubeCapBdry 1 := by
        intro x hx
        have hx_rim : x ∈ sreCubeRimSet := hτ_rim (hSeg_τ hx)
        rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
        have hx2 : (a • u + b • v) 2 = 1 := by
          have hlin : (a • u + b • v) 2 = a * u 2 + b * v 2 := by simp
          rw [hlin, hu2, hv2]
          linarith
        exact ⟨hx_rim.1, hx_rim.2, hx2⟩
      exact ⟨u, hSeg_pos (left_mem_segment ℝ u v),
        v, hSeg_pos (right_mem_segment ℝ u v),
        huv_ne, hSeg_pos, he_uv, hImg_seg⟩
    · right
      have hm2 : m 2 = -1 := hm_neg.2.2
      have hu2 : u 2 = -1 := by linarith
      have hv2 : v 2 = -1 := by linarith
      have hSeg_neg : segment ℝ u v ⊆ sreCubeCapBdry (-1) := by
        intro x hx
        have hx_rim : x ∈ sreCubeRimSet := hτ_rim (hSeg_τ hx)
        rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
        have hx2 : (a • u + b • v) 2 = -1 := by
          have hlin : (a • u + b • v) 2 = a * u 2 + b * v 2 := by simp
          rw [hlin, hu2, hv2]
          linarith
        exact ⟨hx_rim.1, hx_rim.2, hx2⟩
      exact ⟨u, hSeg_neg (left_mem_segment ℝ u v),
        v, hSeg_neg (right_mem_segment ℝ u v),
        huv_ne, hSeg_neg, he_uv, hImg_seg⟩
  let B_rev : List (R3 × R3) := (annBdryEdges S_band).map Prod.swap
  let p_pos : R3 × R3 → Bool := fun e =>
    @decide (e.1 ∈ E_Δ '' sreCubeCapBdry 1) (Classical.propDecidable _)
  let B_seam_pos : List (R3 × R3) := B_rev.filter p_pos
  let B_seam_neg : List (R3 × R3) := B_rev.filter (fun e => !p_pos e)
  have hPerm_seams : B_rev.Perm (B_seam_pos ++ B_seam_neg) :=
    (List.filter_append_perm p_pos B_rev).symm
  have hNodup_rev : B_rev.Nodup :=
    hNodup_bdry.map Prod.swap_injective
  have hNodup_pos : B_seam_pos.Nodup := hNodup_rev.filter _
  have hNodup_neg : B_seam_neg.Nodup := hNodup_rev.filter _
  have hMem_pos : ∀ e ∈ B_rev, e ∈ B_seam_pos ↔ e.1 ∈ E_Δ '' sreCubeCapBdry 1 := by
    intro e he_rev
    dsimp only [B_seam_pos, p_pos]
    rw [List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]
    exact ⟨fun h => h.2, fun h => ⟨he_rev, h⟩⟩
  have hMem_neg : ∀ e ∈ B_rev, e ∈ B_seam_neg ↔ e.1 ∈ E_Δ '' sreCubeCapBdry (-1) := by
    intro e he_rev
    dsimp only [B_seam_neg, p_pos]
    rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    rcases List.mem_map.mp he_rev with ⟨e₀, he₀, rfl⟩
    rcases hDich_bdry e₀ he₀ with
      ⟨u, hu, _, _, _, _, he_eq, _⟩ | ⟨u, hu, _, _, _, _, he_eq, _⟩
    · have he1_pos : (Prod.swap e₀).1 ∈ E_Δ '' sreCubeCapBdry 1 :=
        ⟨u, hu, (congrArg Prod.fst he_eq).symm⟩
      have he1_not_neg : (Prod.swap e₀).1 ∉ E_Δ '' sreCubeCapBdry (-1) :=
        Set.disjoint_left.mp hDisj_caps he1_pos
      exact ⟨fun h => False.elim (h.2 he1_pos), fun h => False.elim (he1_not_neg h)⟩
    · have he1_neg : (Prod.swap e₀).1 ∈ E_Δ '' sreCubeCapBdry (-1) :=
        ⟨u, hu, (congrArg Prod.fst he_eq).symm⟩
      have he1_not_pos : (Prod.swap e₀).1 ∉ E_Δ '' sreCubeCapBdry 1 :=
        fun hpos => Set.disjoint_left.mp hDisj_caps hpos he1_neg
      exact ⟨fun _ => he1_neg, fun _ => ⟨he_rev, he1_not_pos⟩⟩
  have hCapSeam : ∀ (c₂ : ℝ) (B_seam : List (R3 × R3)),
      (c₂ = 1 ∨ c₂ = -1) →
      B_seam.Nodup →
      (∀ e ∈ B_seam, e ∈ B_rev) →
      (∀ e ∈ B_rev, e ∈ B_seam ↔ e.1 ∈ E_Δ '' sreCubeCapBdry c₂) →
      sreIsCapSeamEdges E_Δ c₂ V_pin B_seam := by
    intro c₂ B_seam hc₂ hNodup_seam hSub_rev hMem_seam
    have hClause2 : ∀ e ∈ B_seam, ∃ u ∈ sreCubeCapBdry c₂, ∃ v ∈ sreCubeCapBdry c₂,
        u ≠ v ∧ segment ℝ u v ⊆ sreCubeCapBdry c₂ ∧
        e = (E_Δ u, E_Δ v) ∧ E_Δ '' segment ℝ u v = segment ℝ e.1 e.2 := by
      intro e he
      have he_rev : e ∈ B_rev := hSub_rev e he
      have he1_cap : e.1 ∈ E_Δ '' sreCubeCapBdry c₂ := (hMem_seam e he_rev).mp he
      rcases List.mem_map.mp he_rev with ⟨e₀, he₀, rfl⟩
      rcases hc₂ with rfl | rfl
      · rcases hDich_bdry e₀ he₀ with hpos | ⟨u, hu, _, _, _, _, he_eq, _⟩
        · exact hpos
        · exfalso
          exact Set.disjoint_left.mp hDisj_caps he1_cap
            ⟨u, hu, (congrArg Prod.fst he_eq).symm⟩
      · rcases hDich_bdry e₀ he₀ with ⟨u, hu, _, _, _, _, he_eq, _⟩ | hneg
        · exfalso
          exact Set.disjoint_left.mp hDisj_caps
            ⟨u, hu, (congrArg Prod.fst he_eq).symm⟩ he1_cap
        · exact hneg
    have hClause3 : {z : R3 | ∃ e ∈ B_seam, z ∈ segment ℝ e.1 e.2} =
        E_Δ '' sreCubeCapBdry c₂ := by
      ext z
      constructor
      · rintro ⟨e, he, hz⟩
        rcases hClause2 e he with ⟨u, _, v, _, _, hSeg_sub, _, hImg_eq⟩
        rw [← hImg_eq] at hz
        exact Set.image_mono hSeg_sub hz
      · intro hz
        have hz_union : z ∈ E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) := by
          rcases hc₂ with rfl | rfl
          · exact Set.image_mono Set.subset_union_left hz
          · exact Set.image_mono Set.subset_union_right hz
        rw [← hBdryCar_band] at hz_union
        rcases hz_union with ⟨e₀, he₀, hz₀⟩
        let e : R3 × R3 := Prod.swap e₀
        have he_rev : e ∈ B_rev := List.mem_map.mpr ⟨e₀, he₀, rfl⟩
        have hz_e : z ∈ segment ℝ e.1 e.2 := by
          simpa only [e, Prod.fst_swap, Prod.snd_swap, segment_symm] using hz₀
        have he1_cap : e.1 ∈ E_Δ '' sreCubeCapBdry c₂ := by
          rcases hc₂ with rfl | rfl
          · rcases hDich_bdry e₀ he₀ with
              ⟨u, hu, _, _, _, _, he_eq, _⟩ | ⟨u, _, v, _, _, hSeg_neg, _, hImg_neg⟩
            · exact ⟨u, hu, (congrArg Prod.fst he_eq).symm⟩
            · exfalso
              have hz_neg : z ∈ E_Δ '' sreCubeCapBdry (-1) := by
                refine Set.image_mono hSeg_neg ?_
                rwa [hImg_neg]
              exact Set.disjoint_left.mp hDisj_caps hz hz_neg
          · rcases hDich_bdry e₀ he₀ with
              ⟨u, _, v, _, _, hSeg_pos, _, hImg_pos⟩ | ⟨u, hu, _, _, _, _, he_eq, _⟩
            · exfalso
              have hz_pos : z ∈ E_Δ '' sreCubeCapBdry 1 := by
                refine Set.image_mono hSeg_pos ?_
                rwa [hImg_pos]
              exact Set.disjoint_left.mp hDisj_caps hz_pos hz
            · exact ⟨u, hu, (congrArg Prod.fst he_eq).symm⟩
        exact ⟨e, (hMem_seam e he_rev).mpr he1_cap, hz_e⟩
    have hClause4 : ∀ e₁ ∈ B_seam, ∀ e₂ ∈ B_seam, e₁ ≠ e₂ →
        ({e₁.1, e₁.2} : Set R3) ≠ {e₂.1, e₂.2} ∧
        segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 ⊆
          ({e₁.1, e₁.2} : Set R3) ∩ ({e₂.1, e₂.2} : Set R3) := by
      intro e₁ he₁ e₂ he₂ hne
      rcases List.mem_map.mp (hSub_rev e₁ he₁) with ⟨a₁, ha₁, rfl⟩
      rcases List.mem_map.mp (hSub_rev e₂ he₂) with ⟨a₂, ha₂, rfl⟩
      have ha_ne : a₁ ≠ a₂ := fun h => hne (congrArg Prod.swap h)
      rcases hInter_bdry a₁ ha₁ a₂ ha₂ ha_ne with ⟨hPair_ne, hSeg_sub⟩
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [Set.pair_comm a₁.2 a₁.1, Set.pair_comm a₂.2 a₂.1,
          segment_symm _ a₁.2 a₁.1, segment_symm _ a₂.2 a₂.1]
      exact ⟨hPair_ne, hSeg_sub⟩
    have hClause5 : ∀ e₁ ∈ B_seam, ∀ e₂ ∈ B_seam,
        (e₁.1 = e₂.1 → e₁ = e₂) ∧ (e₁.2 = e₂.2 → e₁ = e₂) := by
      intro e₁ he₁ e₂ he₂
      rcases List.mem_map.mp (hSub_rev e₁ he₁) with ⟨a₁, ha₁, rfl⟩
      rcases List.mem_map.mp (hSub_rev e₂ he₂) with ⟨a₂, ha₂, rfl⟩
      constructor
      · intro h1
        exact congrArg Prod.swap ((hDeg1_bdry a₁ ha₁ a₂ ha₂).2 h1)
      · intro h2
        exact congrArg Prod.swap ((hDeg1_bdry a₁ ha₁ a₂ ha₂).1 h2)
    have hClause6 : ∀ e ∈ B_seam, ∃ e' ∈ B_seam, e.2 = e'.1 := by
      intro e he
      rcases hClause2 e he with ⟨_, _, v, hv_cap, _, _, he_uv, _⟩
      have he2_cap : e.2 ∈ E_Δ '' sreCubeCapBdry c₂ :=
        ⟨v, hv_cap, (congrArg Prod.snd he_uv).symm⟩
      rcases List.mem_map.mp (hSub_rev e he) with ⟨e₀, he₀, rfl⟩
      rcases hPred_bdry e₀ he₀ with ⟨e_prev, he_prev, hprev_eq⟩
      let e' : R3 × R3 := Prod.swap e_prev
      have he'_rev : e' ∈ B_rev := List.mem_map.mpr ⟨e_prev, he_prev, rfl⟩
      have he'1_eq : e'.1 = (Prod.swap e₀).2 := hprev_eq
      have he'_seam : e' ∈ B_seam :=
        (hMem_seam e' he'_rev).mpr (he'1_eq ▸ he2_cap)
      exact ⟨e', he'_seam, he'1_eq.symm⟩
    have hClause7 : ∀ u ∈ V_pin, u ∈ sreCubeCapBdry c₂ → ∃ e ∈ B_seam, E_Δ u = e.1 := by
      intro u hu_pin hu_cap
      have hu_union : u ∈ sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1) := by
        rcases hc₂ with rfl | rfl
        · exact Or.inl hu_cap
        · exact Or.inr hu_cap
      have hVert : E_Δ u ∈ annSurfVerts S_band := hPin_verts u hu_pin hu_union
      have hEu_mem : E_Δ u ∈ {z : R3 | ∃ e ∈ B_seam, z ∈ segment ℝ e.1 e.2} := by
        rw [hClause3]
        exact ⟨u, hu_cap, rfl⟩
      rcases hEu_mem with ⟨e₁, he₁_seam, hEu_seg⟩
      rcases List.mem_map.mp (hSub_rev e₁ he₁_seam) with ⟨a₁, ha₁, rfl⟩
      have hEu_seg_a₁ : E_Δ u ∈ segment ℝ a₁.1 a₁.2 := by
        simpa only [Prod.fst_swap, Prod.snd_swap, segment_symm] using hEu_seg
      rcases hVertRig_bdry (E_Δ u) hVert a₁ ha₁ hEu_seg_a₁ with hEq1 | hEq2
      · rcases hClause6 (Prod.swap a₁) he₁_seam with ⟨e', he'_seam, he'_eq⟩
        exact ⟨e', he'_seam, hEq1.trans he'_eq⟩
      · exact ⟨Prod.swap a₁, he₁_seam, hEq2⟩
    exact ⟨hNodup_seam, hClause2, hClause3, hClause4, hClause5, hClause6, hClause7⟩
  exact ⟨B_seam_pos, B_seam_neg, hPerm_seams,
    hCapSeam 1 B_seam_pos (Or.inl rfl) hNodup_pos
      (fun _ he => (List.mem_filter.mp he).1) hMem_pos,
    hCapSeam (-1) B_seam_neg (Or.inr rfl) hNodup_neg
      (fun _ he => (List.mem_filter.mp he).1) hMem_neg⟩

