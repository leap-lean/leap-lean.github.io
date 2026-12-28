import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08
import Submission.ConwayDiagram.TorusShell.Part23

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem tst_retained_fans_conforming_and_euler : ∀ (T : Tet3) (inV0 : Fin 4 → Bool) (ℓ_C ℓ_A ℓ_B : R3 →ᵃ[ℝ] ℝ) (target_sgn : ℝ)
      (proj_lin : R3 →ₗ[ℝ] ℝ × ℝ) (κ_det : ℝ) (optC optA optB : Option (R3 × List R3)),
      0 < tetDet T →
      (target_sgn = 1 ∨ target_sgn = -1) →
      (∃ i : Fin 4, inV0 i = true) →
      (∃ j : Fin 4, inV0 j = false) →
      (let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
       let Δ_T := polyCellSet (tetCell T)
       let L_max : R3 → ℝ := fun y => max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
       let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
       let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
       let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
         ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
       let P_C := {y : R3 | y ∈ Δ_T ∧ ℓ_C y = 0 ∧ ℓ_A y ≤ 0}
       let P_A := {y : R3 | y ∈ Δ_T ∧ ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y}
       let P_B := {y : R3 | y ∈ Δ_T ∧ ℓ_B y = 0 ∧ 0 ≤ ℓ_A y}
       let S_T := {y : R3 | y ∈ Δ_T ∧ L_max y = 0}
       let fans : List (R3 × List R3) := optC.toList ++ optA.toList ++ optB.toList
       let tris_T : List AnnTri3 := fans.flatMap (fun f => pullbackStarTris f.1 f.2)
       (∀ i : Fin 4, ℓ_C (vtx i) = if inV0 i then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) →
       (∀ k : Fin 4, (3 / 2 : ℝ) * ℓ_C (vtx k) ≤ ℓ_B (vtx k) - ℓ_A (vtx k)) →
       0 < κ_det →
       (∀ u v : R3, target_sgn * det3Vec u ξ_T v = κ_det * det2D (proj_lin u) (proj_lin v)) →
       Set.InjOn proj_lin {y : R3 | L_max y = 0} →
       (∀ y₀ ∈ S_T ∩ interior Δ_T, ∃ ρ > 0,
         Metric.ball (proj_lin y₀) ρ ⊆ proj_lin '' (S_T ∩ interior Δ_T)) →
       IsPreconnected (S_T ∩ interior Δ_T) →
       fans ≠ [] →
       annSurfCarrier tris_T = S_T →
       (∀ f, optC = some f →
         tst_IsLiftedPolyFan Δ_T P_C ξ_T target_sgn f.1 f.2 ∧
         (optA.isSome ∨ optB.isSome → ℓ_A f.1 < 0)) →
       (∀ f, optA = some f →
         tst_IsLiftedPolyFan Δ_T P_A ξ_T target_sgn f.1 f.2 ∧
         ℓ_C f.1 < 0 ∧
         (optB.isSome → 0 < ℓ_B f.1)) →
       (∀ f, optB = some f →
         tst_IsLiftedPolyFan Δ_T P_B ξ_T target_sgn f.1 f.2 ∧
         0 < ℓ_A f.1) →
       (∀ m : Fin 4,
         let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
         (∀ fC fA, optC = some fC → optA = some fA →
           ¬ ∃ u w : R3, u ≠ w ∧ segment ℝ u w ⊆ P_C ∩ P_A ∩ F_m) ∧
         (∀ fA fB, optA = some fA → optB = some fB →
           ¬ ∃ u w : R3, u ≠ w ∧ segment ℝ u w ⊆ P_A ∩ P_B ∩ F_m) ∧
         (∀ fC fB, optC = some fC → optB = some fB →
           ¬ ∃ u w : R3, u ≠ w ∧ segment ℝ u w ⊆ P_C ∩ P_B ∩ F_m)) →
       tris_T.Nodup ∧
       (annDirEdges tris_T).Nodup ∧
       (∀ τ₁ ∈ tris_T, ∀ τ₂ ∈ tris_T,
         annTriSet τ₁ ∩ annTriSet τ₂ =
           convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3))) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges tris_T ↔
         ∃ f ∈ fans, ∃ i : Fin f.2.length,
           e = (f.2[i.val]'i.isLt,
             f.2[(i.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
           (1 / 2 : ℝ) • (e.1 + e.2) ∉ interior Δ_T) ∧
       (letI := Classical.decEq R3
        let V_int := (annSurfVerts tris_T).filter (fun v =>
          @decide (v ∈ interior Δ_T) (Classical.propDecidable _))
        let E_int := ((annDirEdges tris_T).toFinset.image (fun e => ({e.1, e.2} : Finset R3))).filter
          (fun s => @decide (∃ e ∈ annDirEdges tris_T, s = {e.1, e.2} ∧
            (1 / 2 : ℝ) • (e.1 + e.2) ∈ interior Δ_T) (Classical.propDecidable _))
        (V_int.length : ℤ) - (E_int.card : ℤ) + (tris_T.length : ℤ) = 1)) :=
by
  intro T inV0 ℓ_C ℓ_A ℓ_B target_sgn proj_lin κ_det optC optA optB
    hDet _hSgn _hexV0 _hexV1
  dsimp only
  intro _hℓC_vtx hDom hκ_pos hdet_eq hInj_proj hBall_proj hPreconn
    hFans_ne hCarr_eq_ST hSome_C hSome_A hSome_B hNoFaceSegs

  let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
  let Δ_T := polyCellSet (tetCell T)
  let L_max : R3 → ℝ := fun y => max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
  let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
  let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
  let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
    ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
  let P_C := {y : R3 | y ∈ Δ_T ∧ ℓ_C y = 0 ∧ ℓ_A y ≤ 0}
  let P_A := {y : R3 | y ∈ Δ_T ∧ ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y}
  let P_B := {y : R3 | y ∈ Δ_T ∧ ℓ_B y = 0 ∧ 0 ≤ ℓ_A y}
  let S_T := {y : R3 | y ∈ Δ_T ∧ L_max y = 0}
  let fans : List (R3 × List R3) := optC.toList ++ optA.toList ++ optB.toList
  let tris_T : List AnnTri3 := fans.flatMap (fun f => pullbackStarTris f.1 f.2)

  
  
  
  have hInnerR3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring

  have hCross0 : ∀ u v : R3, crossR3 u v 0 = u 1 * v 2 - u 2 * v 1 := by
    intro u v; simp [crossR3, BraidClosure.mkR3]
  have hCross1 : ∀ u v : R3, crossR3 u v 1 = u 2 * v 0 - u 0 * v 2 := by
    intro u v; simp [crossR3, BraidClosure.mkR3]
  have hCross2 : ∀ u v : R3, crossR3 u v 2 = u 0 * v 1 - u 1 * v 0 := by
    intro u v; simp [crossR3, BraidClosure.mkR3]

  let D := tetDet T
  have hD_pos : 0 < D := hDet
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos

  let mkAff : R3 → ℝ → (R3 →ᵃ[ℝ] ℝ) := fun n c =>
    ({ toFun := fun x => inner ℝ n x
       map_add' := fun x y => inner_add_right n x y
       map_smul' := fun r x => by
         simp only [inner_smul_right, RingHom.id_apply, smul_eq_mul] } : R3 →ₗ[ℝ] ℝ).toAffineMap +
    AffineMap.const ℝ R3 c

  have hmkAff_apply : ∀ (n : R3) (c : ℝ) (y : R3), mkAff n c y = inner ℝ n y + c := by
    intro n c y
    simp only [mkAff, AffineMap.coe_add, LinearMap.coe_toAffineMap, AffineMap.coe_const,
      Pi.add_apply, Function.const_apply]
    rfl

  let b₁ : R3 →ᵃ[ℝ] ℝ := mkAff (D⁻¹ • tetNormal1 T) (-(D⁻¹ * inner ℝ (tetNormal1 T) T.1))
  let b₂ : R3 →ᵃ[ℝ] ℝ := mkAff (D⁻¹ • tetNormal2 T) (-(D⁻¹ * inner ℝ (tetNormal2 T) T.1))
  let b₃ : R3 →ᵃ[ℝ] ℝ := mkAff (D⁻¹ • tetNormal3 T) (-(D⁻¹ * inner ℝ (tetNormal3 T) T.1))
  let b₀ : R3 →ᵃ[ℝ] ℝ := AffineMap.const ℝ R3 1 - b₁ - b₂ - b₃
  let b_aff : Fin 4 → (R3 →ᵃ[ℝ] ℝ) := ![b₀, b₁, b₂, b₃]

  have hb1_eq : ∀ y : R3, b₁ y = D⁻¹ * inner ℝ (tetNormal1 T) (y - T.1) := by
    intro y
    rw [hmkAff_apply, real_inner_smul_left, inner_sub_right]
    ring
  have hb2_eq : ∀ y : R3, b₂ y = D⁻¹ * inner ℝ (tetNormal2 T) (y - T.1) := by
    intro y
    rw [hmkAff_apply, real_inner_smul_left, inner_sub_right]
    ring
  have hb3_eq : ∀ y : R3, b₃ y = D⁻¹ * inner ℝ (tetNormal3 T) (y - T.1) := by
    intro y
    rw [hmkAff_apply, real_inner_smul_left, inner_sub_right]
    ring
  have hb0_eq : ∀ y : R3, b₀ y = 1 - b₁ y - b₂ y - b₃ y := by
    intro y
    simp only [b₀, AffineMap.coe_sub, AffineMap.coe_const, Pi.sub_apply, Function.const_apply]

  have hCramer : ∀ (w : R3) (j : Fin 3),
      inner ℝ (tetNormal1 T) w * (T.2.1 - T.1) j +
      inner ℝ (tetNormal2 T) w * (T.2.2.1 - T.1) j +
      inner ℝ (tetNormal3 T) w * (T.2.2.2 - T.1) j = D * w j := by
    intro w j
    dsimp only [D, tetDet, tetNormal1, tetNormal2, tetNormal3, det3Vec]
    rw [hInnerR3, hInnerR3, hInnerR3,
      hCross0, hCross1, hCross2, hCross0, hCross1, hCross2, hCross0, hCross1, hCross2]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.sub_apply] <;> ring

  have hb_sum : ∀ y : R3, (∑ k : Fin 4, b_aff k y) = 1 ∧ (∑ k : Fin 4, b_aff k y • vtx k) = y := by
    intro y
    refine ⟨?_, ?_⟩
    · rw [Fin.sum_univ_four]
      change b₀ y + b₁ y + b₂ y + b₃ y = 1
      rw [hb0_eq]
      ring
    · ext j
      rw [Fin.sum_univ_four]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change b₀ y * T.1 j + b₁ y * T.2.1 j + b₂ y * T.2.2.1 j + b₃ y * T.2.2.2 j = y j
      rw [hb0_eq, hb1_eq, hb2_eq, hb3_eq]
      have hCr := hCramer (y - T.1) j
      simp only [PiLp.sub_apply] at hCr
      field_simp [hD_ne]
      linarith

  have hb_vtx : ∀ k m : Fin 4, b_aff k (vtx m) = if k = m then 1 else 0 := by
    have hDot11 : inner ℝ (tetNormal1 T) (T.2.1 - T.1) = D := by
      dsimp only [D, tetDet, tetNormal1, det3Vec]
      rw [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hDot12 : inner ℝ (tetNormal1 T) (T.2.2.1 - T.1) = 0 := by
      dsimp only [tetNormal1]; rw [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hDot13 : inner ℝ (tetNormal1 T) (T.2.2.2 - T.1) = 0 := by
      dsimp only [tetNormal1]; rw [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hDot21 : inner ℝ (tetNormal2 T) (T.2.1 - T.1) = 0 := by
      dsimp only [tetNormal2]; rw [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hDot22 : inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = D := by
      dsimp only [D, tetDet, tetNormal2, det3Vec]
      rw [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hDot23 : inner ℝ (tetNormal2 T) (T.2.2.2 - T.1) = 0 := by
      dsimp only [tetNormal2]; rw [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hDot31 : inner ℝ (tetNormal3 T) (T.2.1 - T.1) = 0 := by
      dsimp only [tetNormal3]; rw [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hDot32 : inner ℝ (tetNormal3 T) (T.2.2.1 - T.1) = 0 := by
      dsimp only [tetNormal3]; rw [hInnerR3, hCross0, hCross1, hCross2]; ring
    have hDot33 : inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = D := by
      dsimp only [D, tetDet, tetNormal3, det3Vec]
      rw [hInnerR3, hCross0, hCross1, hCross2]; ring
    intro k m
    fin_cases k <;> fin_cases m <;>
      simp only [b_aff, vtx, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.cons_val_three,
        hb0_eq, hb1_eq, hb2_eq, hb3_eq, sub_self, inner_zero_right,
        hDot11, hDot12, hDot13, hDot21, hDot22, hDot23, hDot31, hDot32, hDot33,
        mul_zero, inv_mul_cancel₀ hD_ne] <;> norm_num

  have hΔ_eq : Δ_T = {y : R3 | ∀ k : Fin 4, 0 ≤ b_aff k y} := by
    ext y
    dsimp only [Δ_T, polyCellSet, tetCell, tetNormal0]
    simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, inner_neg_left]
    have hD_inv_pos : 0 < D⁻¹ := inv_pos.mpr hD_pos
    constructor
    · rintro ⟨h1, h2, h3, h0⟩ k
      have hi1 : 0 ≤ inner ℝ (tetNormal1 T) (y - T.1) := by rw [inner_sub_right]; linarith
      have hi2 : 0 ≤ inner ℝ (tetNormal2 T) (y - T.1) := by rw [inner_sub_right]; linarith
      have hi3 : 0 ≤ inner ℝ (tetNormal3 T) (y - T.1) := by rw [inner_sub_right]; linarith
      have hi0 : inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
          inner ℝ (tetNormal3 T) (y - T.1) ≤ D := by
        have hsum : inner ℝ (tetNormal1 T + tetNormal2 T + tetNormal3 T) y -
            inner ℝ (tetNormal1 T + tetNormal2 T + tetNormal3 T) T.1 ≤ D := by linarith
        simpa only [inner_add_left, inner_sub_right] using
          (by rw [inner_add_left, inner_add_left, inner_add_left, inner_add_left] at hsum;
              rw [inner_sub_right, inner_sub_right, inner_sub_right]; linarith :
            inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
              inner ℝ (tetNormal3 T) (y - T.1) ≤ D)
      fin_cases k
      · show 0 ≤ b₀ y
        rw [hb0_eq, hb1_eq, hb2_eq, hb3_eq]
        have hle1 : D⁻¹ * (inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
            inner ℝ (tetNormal3 T) (y - T.1)) ≤ D⁻¹ * D :=
          mul_le_mul_of_nonneg_left hi0 hD_inv_pos.le
        rw [inv_mul_cancel₀ hD_ne] at hle1
        linarith
      · show 0 ≤ b₁ y; rw [hb1_eq]; exact mul_nonneg hD_inv_pos.le hi1
      · show 0 ≤ b₂ y; rw [hb2_eq]; exact mul_nonneg hD_inv_pos.le hi2
      · show 0 ≤ b₃ y; rw [hb3_eq]; exact mul_nonneg hD_inv_pos.le hi3
    · intro hk
      have hk0 : 0 ≤ b₀ y := hk 0
      have hk1 : 0 ≤ b₁ y := hk 1
      have hk2 : 0 ≤ b₂ y := hk 2
      have hk3 : 0 ≤ b₃ y := hk 3
      rw [hb0_eq] at hk0
      rw [hb1_eq] at hk1 hk0
      rw [hb2_eq] at hk2 hk0
      rw [hb3_eq] at hk3 hk0
      have hi1 : 0 ≤ inner ℝ (tetNormal1 T) (y - T.1) := by
        have h := mul_nonneg hD_pos.le hk1
        rwa [← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul] at h
      have hi2 : 0 ≤ inner ℝ (tetNormal2 T) (y - T.1) := by
        have h := mul_nonneg hD_pos.le hk2
        rwa [← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul] at h
      have hi3 : 0 ≤ inner ℝ (tetNormal3 T) (y - T.1) := by
        have h := mul_nonneg hD_pos.le hk3
        rwa [← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul] at h
      have hi0 : inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
          inner ℝ (tetNormal3 T) (y - T.1) ≤ D := by
        have hle : D⁻¹ * (inner ℝ (tetNormal1 T) (y - T.1) + inner ℝ (tetNormal2 T) (y - T.1) +
            inner ℝ (tetNormal3 T) (y - T.1)) ≤ 1 := by linarith
        have h := mul_le_mul_of_nonneg_left hle hD_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul, mul_one] at h
      rw [inner_sub_right] at hi1 hi2 hi3 hi0
      rw [inner_sub_right] at hi0
      rw [inner_sub_right] at hi0
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rw [inner_add_left, inner_add_left, inner_add_left, inner_add_left]
      linarith

  have hAffShift : ∀ (f : R3 →ᵃ[ℝ] ℝ) (x v : R3) (c : ℝ),
      f (x + c • v) = f x + c * f.linear v := by
    intro f x v c
    have h : x + c • v = (c • v) +ᵥ x := by rw [vadd_eq_add, add_comm]
    rw [h, AffineMap.map_vadd, vadd_eq_add, map_smul, smul_eq_mul, add_comm]

  have hAffDiff : ∀ (f : R3 →ᵃ[ℝ] ℝ) (x y : R3),
      f.linear (y - x) = f y - f x := by
    intro f x y
    have h := hAffShift f x (y - x) 1
    have hyx : x + (1 : ℝ) • (y - x) = y := by rw [one_smul, add_sub_cancel]
    rw [hyx, one_mul] at h
    linarith

  have hInt_eq : interior Δ_T = {y : R3 | ∀ k : Fin 4, 0 < b_aff k y} := by
    apply Set.Subset.antisymm
    · intro y hy k
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
      rcases hy with ⟨ε, hε_pos, hBall⟩
      let m : Fin 4 := if k = 0 then 1 else 0
      have hmk : k ≠ m := by
        dsimp only [m]
        split_ifs with hk0
        · subst hk0; decide
        · exact hk0
      let d : R3 := vtx k - vtx m
      have hden_pos : 0 < 2 * (‖d‖ + 1) := by positivity
      let η : ℝ := ε / (2 * (‖d‖ + 1))
      have hη_pos : 0 < η := div_pos hε_pos hden_pos
      let z : R3 := y + (-η) • d
      have hz_ball : z ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z - y = (-η) • d := by dsimp only [z]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
        have h1 : η * ‖d‖ < η * (2 * (‖d‖ + 1)) := by
          have hlt : ‖d‖ < 2 * (‖d‖ + 1) := by linarith [norm_nonneg d]
          exact mul_lt_mul_of_pos_left hlt hη_pos
        have h2 : η * (2 * (‖d‖ + 1)) = ε := div_mul_cancel₀ ε (ne_of_gt hden_pos)
        linarith
      have hz_Δ : z ∈ Δ_T := hBall hz_ball
      rw [hΔ_eq] at hz_Δ
      have hz_k : 0 ≤ b_aff k z := hz_Δ k
      dsimp only [z, d] at hz_k
      rw [hAffShift, hAffDiff, hb_vtx k k, hb_vtx k m, if_pos rfl, if_neg hmk] at hz_k
      linarith
    · refine interior_maximal (fun y hy => ?_) ?_
      · rw [hΔ_eq]; exact fun k => le_of_lt (hy k)
      · have hOpenSet : {y : R3 | ∀ k : Fin 4, 0 < b_aff k y} =
            ⋂ k : Fin 4, {y : R3 | 0 < b_aff k y} := by
          ext y; simp
        rw [hOpenSet]
        exact isOpen_iInter_of_finite fun k =>
          isOpen_lt continuous_const (b_aff k).continuous_of_finiteDimensional

  have hMidSpoke : ∀ b ∈ interior Δ_T, ∀ q ∈ Δ_T, (1 / 2 : ℝ) • (b + q) ∈ interior Δ_T := by
    intro b hb q hq
    rw [hInt_eq] at hb ⊢
    rw [hΔ_eq] at hq
    intro k
    have hmid : (1 / 2 : ℝ) • (b + q) = (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • q := smul_add _ _ _
    change 0 < b_aff k ((1 / 2 : ℝ) • (b + q))
    rw [hmid, Convex.combo_affine_apply (by norm_num)]
    simp only [smul_eq_mul]
    linarith [hb k, hq k]

  have hFm_zero_sub : ∀ m : Fin 4,
      {y : R3 | y ∈ Δ_T ∧ b_aff m y = 0} ⊆
        convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3) := by
    intro m y ⟨hyΔ, hbm0⟩
    rw [hΔ_eq] at hyΔ
    obtain ⟨hsum1, hy_eq⟩ := hb_sum y
    have hsum_er : ∑ i ∈ Finset.univ.erase m, b_aff i y = 1 := by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) (fun i => b_aff i y)
        (Finset.mem_univ m)
      linarith
    have hy_er : ∑ i ∈ Finset.univ.erase m, b_aff i y • vtx i = y := by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) (fun i => b_aff i y • vtx i)
        (Finset.mem_univ m)
      change b_aff m y • vtx m + ∑ i ∈ Finset.univ.erase m, b_aff i y • vtx i =
        ∑ i : Fin 4, b_aff i y • vtx i at h
      rw [hbm0, zero_smul, zero_add] at h
      exact h.trans hy_eq
    rw [← hy_er]
    refine (convex_convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)).sum_mem
      (fun i _ => hyΔ i) hsum_er ?_
    intro i hi
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem vtx hi))

  have hNotIntSegFm : ∀ u ∈ Δ_T, ∀ w ∈ Δ_T,
      (1 / 2 : ℝ) • (u + w) ∉ interior Δ_T →
      ∃ m : Fin 4, segment ℝ u w ⊆ convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3) := by
    intro u hu w hw hNotInt
    rw [hInt_eq] at hNotInt
    simp only [Set.mem_setOf_eq, not_forall, not_lt] at hNotInt
    rcases hNotInt with ⟨m, hm_le⟩
    have hmu : 0 ≤ b_aff m u := by rw [hΔ_eq] at hu; exact hu m
    have hmw : 0 ≤ b_aff m w := by rw [hΔ_eq] at hw; exact hw m
    have hmid : b_aff m ((1 / 2 : ℝ) • (u + w)) =
        (1 / 2 : ℝ) * b_aff m u + (1 / 2 : ℝ) * b_aff m w := by
      rw [smul_add, Convex.combo_affine_apply (by norm_num)]
      simp only [smul_eq_mul]
    rw [hmid] at hm_le
    have hu_Fm : u ∈ convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3) :=
      hFm_zero_sub m ⟨hu, by linarith⟩
    have hw_Fm : w ∈ convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3) :=
      hFm_zero_sub m ⟨hw, by linarith⟩
    refine ⟨m, ?_⟩
    rw [← convexHull_pair]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x (rfl | hx)
    · exact hu_Fm
    · exact hx.symm ▸ hw_Fm

  have hAffBary : ∀ (f : R3 →ᵃ[ℝ] ℝ) (y : R3),
      f y = ∑ k : Fin 4, b_aff k y * f (vtx k) := by
    intro f y
    obtain ⟨h1, hy_eq⟩ := hb_sum y
    have hdiff : y - vtx 0 = ∑ k : Fin 4, b_aff k y • (vtx k - vtx 0) := by
      calc y - vtx 0
          = (∑ k : Fin 4, b_aff k y • vtx k) - (∑ k : Fin 4, b_aff k y) • vtx 0 := by
              rw [hy_eq, h1, one_smul]
        _ = (∑ k : Fin 4, b_aff k y • vtx k) - ∑ k : Fin 4, b_aff k y • vtx 0 := by
              rw [Finset.sum_smul]
        _ = ∑ k : Fin 4, b_aff k y • (vtx k - vtx 0) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [smul_sub]
    have hvadd_f : f y = f.linear (y - vtx 0) + f (vtx 0) := by
      conv_lhs => rw [show y = (y - vtx 0) +ᵥ vtx 0 by simp [vadd_eq_add]]
      rw [AffineMap.map_vadd, vadd_eq_add]
    calc f y = f.linear (y - vtx 0) + f (vtx 0) := hvadd_f
      _ = f.linear (∑ k : Fin 4, b_aff k y • (vtx k - vtx 0)) +
            (∑ k : Fin 4, b_aff k y) * f (vtx 0) := by
            rw [hdiff, h1, one_mul]
      _ = (∑ k : Fin 4, b_aff k y * (f (vtx k) - f (vtx 0))) +
            ∑ k : Fin 4, b_aff k y * f (vtx 0) := by
            rw [map_sum, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_smul, smul_eq_mul, hAffDiff]
      _ = ∑ k : Fin 4, b_aff k y * f (vtx k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring

  clear hInnerR3 hCross0 hCross1 hCross2 hmkAff_apply
    hb0_eq hb1_eq hb2_eq hb3_eq hCramer hb_vtx hFm_zero_sub hD_ne hD_pos

  
  
  
  let d_fn : R3 → ℝ := fun y => ℓ_B y - ℓ_A y - (3 / 2 : ℝ) * ℓ_C y

  have hd_bary : ∀ y : R3, d_fn y = ∑ k : Fin 4, b_aff k y * d_fn (vtx k) := by
    intro y
    dsimp only [d_fn]
    rw [hAffBary ℓ_B y, hAffBary ℓ_A y, hAffBary ℓ_C y, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

  have hd_vtx_nonneg : ∀ k : Fin 4, 0 ≤ d_fn (vtx k) := by
    intro k; dsimp only [d_fn]; linarith [hDom k]

  have hDom_all : ∀ y ∈ Δ_T, (3 / 2 : ℝ) * ℓ_C y ≤ ℓ_B y - ℓ_A y := by
    intro y hy
    rw [hΔ_eq] at hy
    have h0 : 0 ≤ d_fn y := by
      rw [hd_bary]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hy k) (hd_vtx_nonneg k)
    dsimp only [d_fn] at h0
    linarith

  have hPC_sub : P_C ⊆ S_T := by
    rintro y ⟨hyΔ, hC0, hAle⟩
    refine ⟨hyΔ, ?_⟩
    show max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) = 0
    rw [hC0]
    exact max_eq_right (le_trans (min_le_left _ _) hAle)

  have hPA_sub : P_A ⊆ S_T := by
    rintro y ⟨hyΔ, hA0, hCle, hBge⟩
    refine ⟨hyΔ, ?_⟩
    show max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) = 0
    have hmin : min (ℓ_A y) (ℓ_B y) = 0 := by rw [hA0]; exact min_eq_left hBge
    rw [hmin]
    exact max_eq_left hCle

  have hPB_sub : P_B ⊆ S_T := by
    rintro y ⟨hyΔ, hB0, hAge⟩
    refine ⟨hyΔ, ?_⟩
    show max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) = 0
    have hCle : ℓ_C y ≤ 0 := by linarith [hDom_all y hyΔ]
    have hmin : min (ℓ_A y) (ℓ_B y) = 0 := by rw [hB0]; exact min_eq_right hAge
    rw [hmin]
    exact max_eq_left hCle

  have hClosed_Δ : IsClosed Δ_T := by
    rw [hΔ_eq]
    have hEq : {y : R3 | ∀ k : Fin 4, 0 ≤ b_aff k y} = ⋂ k : Fin 4, {y : R3 | 0 ≤ b_aff k y} := by
      ext y; simp
    rw [hEq]
    exact isClosed_iInter fun k =>
      isClosed_le continuous_const (b_aff k).continuous_of_finiteDimensional

  have hConv_Δ : Convex ℝ Δ_T := by
    rw [hΔ_eq]
    intro x hx y hy α β hα hβ hαβ k
    have h := Convex.combo_affine_apply (f := b_aff k) (x := x) (y := y) hαβ
    simp only [smul_eq_mul] at h
    change 0 ≤ b_aff k (α • x + β • y)
    rw [h]
    exact add_nonneg (mul_nonneg hα (hx k)) (mul_nonneg hβ (hy k))

  have hClosed_PC : IsClosed P_C :=
    hClosed_Δ.inter ((isClosed_eq ℓ_C.continuous_of_finiteDimensional continuous_const).inter
      (isClosed_le ℓ_A.continuous_of_finiteDimensional continuous_const))

  have hClosed_PA : IsClosed P_A :=
    hClosed_Δ.inter ((isClosed_eq ℓ_A.continuous_of_finiteDimensional continuous_const).inter
      ((isClosed_le ℓ_C.continuous_of_finiteDimensional continuous_const).inter
        (isClosed_le continuous_const ℓ_B.continuous_of_finiteDimensional)))

  have hClosed_PB : IsClosed P_B :=
    hClosed_Δ.inter ((isClosed_eq ℓ_B.continuous_of_finiteDimensional continuous_const).inter
      (isClosed_le continuous_const ℓ_A.continuous_of_finiteDimensional))

  have hConv_PC : Convex ℝ P_C := by
    intro x hx y hy α β hα hβ hαβ
    have hC := Convex.combo_affine_apply (f := ℓ_C) (x := x) (y := y) hαβ
    have hA := Convex.combo_affine_apply (f := ℓ_A) (x := x) (y := y) hαβ
    simp only [smul_eq_mul] at hC hA
    refine ⟨hConv_Δ hx.1 hy.1 hα hβ hαβ, ?_, ?_⟩
    · change ℓ_C (α • x + β • y) = 0; rw [hC, hx.2.1, hy.2.1]; ring
    · change ℓ_A (α • x + β • y) ≤ 0
      rw [hA]; nlinarith [hx.2.2, hy.2.2]

  have hConv_PA : Convex ℝ P_A := by
    intro x hx y hy α β hα hβ hαβ
    have hA := Convex.combo_affine_apply (f := ℓ_A) (x := x) (y := y) hαβ
    have hC := Convex.combo_affine_apply (f := ℓ_C) (x := x) (y := y) hαβ
    have hB := Convex.combo_affine_apply (f := ℓ_B) (x := x) (y := y) hαβ
    simp only [smul_eq_mul] at hA hC hB
    refine ⟨hConv_Δ hx.1 hy.1 hα hβ hαβ, ?_, ?_, ?_⟩
    · change ℓ_A (α • x + β • y) = 0; rw [hA, hx.2.1, hy.2.1]; ring
    · change ℓ_C (α • x + β • y) ≤ 0; rw [hC]; nlinarith [hx.2.2.1, hy.2.2.1]
    · change 0 ≤ ℓ_B (α • x + β • y); rw [hB]; nlinarith [hx.2.2.2, hy.2.2.2]

  have hConv_PB : Convex ℝ P_B := by
    intro x hx y hy α β hα hβ hαβ
    have hB := Convex.combo_affine_apply (f := ℓ_B) (x := x) (y := y) hαβ
    have hA := Convex.combo_affine_apply (f := ℓ_A) (x := x) (y := y) hαβ
    simp only [smul_eq_mul] at hB hA
    refine ⟨hConv_Δ hx.1 hy.1 hα hβ hαβ, ?_, ?_⟩
    · change ℓ_B (α • x + β • y) = 0; rw [hB, hx.2.1, hy.2.1]; ring
    · change 0 ≤ ℓ_A (α • x + β • y); rw [hA]; nlinarith [hx.2.2, hy.2.2]

  
  have hRimNe : ∀ (Q : List R3), 3 ≤ Q.length → Q.Nodup →
      ∀ k : Fin Q.length,
        Q[k.val]'k.isLt ≠
          Q[(k.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
    intro Q h3 hNod k hEq
    have hInj := List.nodup_iff_injective_get.mp hNod
    have hIdx : k = ⟨(k.val + 1) % Q.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ := hInj hEq
    have hmod : k.val = (k.val + 1) % Q.length := Fin.mk.inj hIdx
    have hkLt := k.isLt
    by_cases hk_eq : k.val + 1 = Q.length
    · rw [hk_eq, Nat.mod_self] at hmod; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega

  have hSegEndpointsEq : ∀ (a b c d : R3), a ≠ b →
      segment ℝ a b = segment ℝ c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d hab hSegEq
    let v := b - a
    have hv_pos : 0 < ‖v‖ ^ 2 := by
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hab.symm
      positivity [norm_pos_iff.mpr hv_ne]
    have hInner_ab : ∀ x ∈ segment ℝ a b,
        0 ≤ inner ℝ v (x - a) ∧ inner ℝ v (x - a) ≤ ‖v‖ ^ 2 ∧
        (inner ℝ v (x - a) = 0 → x = a) ∧
        (inner ℝ v (x - a) = ‖v‖ ^ 2 → x = b) := by
      intro x hx
      rw [segment_eq_image] at hx
      rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hdiff : ((1 - t) • a + t • b) - a = t • v := by dsimp only [v]; module
      have hval : inner ℝ v (((1 - t) • a + t • b) - a) = t * ‖v‖ ^ 2 := by
        rw [hdiff, inner_smul_right, real_inner_self_eq_norm_sq]
      refine ⟨by rw [hval]; nlinarith, by rw [hval]; nlinarith, ?_, ?_⟩
      · intro h0; rw [hval] at h0; have ht0' : t = 0 := by nlinarith
        subst ht0'; simp
      · intro h1; rw [hval] at h1; have ht1' : t = 1 := by nlinarith
        subst ht1'; simp
    have hc_ab : c ∈ segment ℝ a b := hSegEq.symm ▸ left_mem_segment ℝ c d
    have hd_ab : d ∈ segment ℝ a b := hSegEq.symm ▸ right_mem_segment ℝ c d
    obtain ⟨hc0, hc1, hc_eq_a, hc_eq_b⟩ := hInner_ab c hc_ab
    obtain ⟨hd0, hd1, hd_eq_a, hd_eq_b⟩ := hInner_ab d hd_ab
    have ha_cd : a ∈ segment ℝ c d := hSegEq ▸ left_mem_segment ℝ a b
    have hb_cd : b ∈ segment ℝ c d := hSegEq ▸ right_mem_segment ℝ a b
    rw [segment_eq_image] at ha_cd hb_cd
    rcases ha_cd with ⟨s₁, ⟨hs₁0, hs₁1⟩, hsa⟩
    rcases hb_cd with ⟨s₂, ⟨hs₂0, hs₂1⟩, hsb⟩
    change (1 - s₁) • c + s₁ • d = a at hsa
    change (1 - s₂) • c + s₂ • d = b at hsb
    have hia : (1 - s₁) * inner ℝ v (c - a) + s₁ * inner ℝ v (d - a) = 0 := by
      have h0 : inner ℝ v (((1 - s₁) • c + s₁ • d) - a) = 0 := by
        rw [hsa, sub_self, inner_zero_right]
      have hlin : ((1 - s₁) • c + s₁ • d) - a = (1 - s₁) • (c - a) + s₁ • (d - a) := by module
      rw [hlin, inner_add_right, inner_smul_right, inner_smul_right] at h0
      exact h0
    have hib : (1 - s₂) * inner ℝ v (c - a) + s₂ * inner ℝ v (d - a) = ‖v‖ ^ 2 := by
      have h1 : inner ℝ v (((1 - s₂) • c + s₂ • d) - a) = ‖v‖ ^ 2 := by
        rw [hsb]; exact real_inner_self_eq_norm_sq v
      have hlin : ((1 - s₂) • c + s₂ • d) - a = (1 - s₂) • (c - a) + s₂ • (d - a) := by module
      rw [hlin, inner_add_right, inner_smul_right, inner_smul_right] at h1
      exact h1
    have ha_or : a = c ∨ a = d := by
      rcases eq_or_lt_of_le hs₁0 with rfl | hs₁_pos
      · left; simpa using hsa.symm
      · rcases eq_or_lt_of_le hs₁1 with rfl | hs₁_lt1
        · right; simpa using hsa.symm
        · left; exact (hc_eq_a (by nlinarith)).symm
    rcases ha_or with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      rw [sub_self, inner_zero_right, mul_zero, zero_add] at hib
      exact (hd_eq_b (by nlinarith)).symm
    · right; refine ⟨rfl, ?_⟩
      rw [sub_self, inner_zero_right, mul_zero, add_zero] at hib
      exact (hc_eq_b (by nlinarith)).symm

  
  let TrichotomyOn : (R3 × List R3) → Set R3 → (R3 × List R3) → Set R3 → Prop :=
    fun f₁ P₁ f₂ P₂ =>
      P₁ ∩ P₂ = ∅ ∨
      (∃ q : R3, q ∈ f₁.2 ∧ q ∈ f₂.2 ∧ P₁ ∩ P₂ = {q}) ∨
      (∃ (k₁ : Fin f₁.2.length) (k₂ : Fin f₂.2.length),
        let u₁ := f₁.2[k₁.val]'k₁.isLt
        let w₁ := f₁.2[(k₁.val + 1) % f₁.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))
        let u₂ := f₂.2[k₂.val]'k₂.isLt
        let w₂ := f₂.2[(k₂.val + 1) % f₂.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))
        u₁ ≠ w₁ ∧
        (1 / 2 : ℝ) • (u₁ + w₁) ∈ interior Δ_T ∧
        P₁ ∩ P₂ = segment ℝ u₁ w₁ ∧
        ({u₁, w₁} : Set R3) = {u₂, w₂})

  have hTrich_symm : ∀ (f₁ : R3 × List R3) (P₁ : Set R3) (f₂ : R3 × List R3) (P₂ : Set R3),
      3 ≤ f₂.2.length → f₂.2.Nodup →
      TrichotomyOn f₁ P₁ f₂ P₂ → TrichotomyOn f₂ P₂ f₁ P₁ := by
    intro f₁ P₁ f₂ P₂ h3_2 hNod_2 hTr
    rcases hTr with hEmpty | ⟨q, hq1, hq2, hSing⟩ | ⟨k₁, k₂, hu1_ne, hMid, hSeg, hPair⟩
    · left; rw [Set.inter_comm]; exact hEmpty
    · right; left; refine ⟨q, hq2, hq1, ?_⟩; rw [Set.inter_comm]; exact hSing
    · right; right
      let u₁ := f₁.2[k₁.val]'k₁.isLt
      let w₁ := f₁.2[(k₁.val + 1) % f₁.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))
      let u₂ := f₂.2[k₂.val]'k₂.isLt
      let w₂ := f₂.2[(k₂.val + 1) % f₂.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))
      have hu2_ne : u₂ ≠ w₂ := hRimNe f₂.2 h3_2 hNod_2 k₂
      have hSumEq : u₂ + w₂ = u₁ + w₁ := by
        have hmem_u2 : u₂ ∈ ({u₁, w₁} : Set R3) := hPair.symm ▸ Or.inl rfl
        have hmem_w2 : w₂ ∈ ({u₁, w₁} : Set R3) := hPair.symm ▸ Or.inr rfl
        rcases hmem_u2 with h_uu | h_uw <;> rcases hmem_w2 with h_wu | h_ww
        · have h1 : u₂ = u₁ := h_uu; have h2 : w₂ = u₁ := h_wu
          exact False.elim (hu2_ne (h1.trans h2.symm))
        · have h1 : u₂ = u₁ := h_uu; have h2 : w₂ = w₁ := h_ww
          rw [h1, h2]
        · have h1 : u₂ = w₁ := h_uw; have h2 : w₂ = u₁ := h_wu
          rw [h1, h2, add_comm]
        · have h1 : u₂ = w₁ := h_uw; have h2 : w₂ = w₁ := h_ww
          exact False.elim (hu2_ne (h1.trans h2.symm))
      refine ⟨k₂, k₁, hu2_ne, ?_, ?_, hPair.symm⟩
      · change (1 / 2 : ℝ) • (u₂ + w₂) ∈ interior Δ_T
        rwa [hSumEq]
      · rw [Set.inter_comm, hSeg]
        change segment ℝ u₁ w₁ = segment ℝ u₂ w₂
        rw [← convexHull_pair, ← convexHull_pair, hPair]

  
  have hPairSupp : ∀ (f₁ : R3 × List R3) (P₁ : Set R3) (f₂ : R3 × List R3) (P₂ : Set R3)
      (L₁ L₂ : R3 →ᵃ[ℝ] ℝ),
      P₁ ⊆ Δ_T → P₂ ⊆ Δ_T →
      tst_IsLiftedPolyFan Δ_T P₁ ξ_T target_sgn f₁.1 f₁.2 →
      tst_IsLiftedPolyFan Δ_T P₂ ξ_T target_sgn f₂.1 f₂.2 →
      (∀ m : Fin 4,
        ¬ ∃ u w : R3, u ≠ w ∧
          segment ℝ u w ⊆ P₁ ∩ P₂ ∩ convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)) →
      (∀ y ∈ P₁, 0 ≤ L₁ y) → 0 < L₁ f₁.1 → P₁ ∩ P₂ = {y ∈ P₁ | L₁ y = 0} →
      (∀ y ∈ P₂, 0 ≤ L₂ y) → 0 < L₂ f₂.1 → P₁ ∩ P₂ = {y ∈ P₂ | L₂ y = 0} →
      TrichotomyOn f₁ P₁ f₂ P₂ := by
    intro f₁ P₁ f₂ P₂ L₁ L₂ hP1_Δ _hP2_Δ hFan1 hFan2 hNoSeg
      hL1_nn hL1_pos hZ1 hL2_nn hL2_pos hZ2
    obtain ⟨h3_1, hNod1, _, _, _, _, _, _, _, _, hSupp1⟩ := hFan1
    obtain ⟨h3_2, hNod2, _, _, _, _, _, _, _, _, hSupp2⟩ := hFan2
    rcases hSupp1 L₁ hL1_nn hL1_pos with hE1 | ⟨q₁, hq₁, hS1⟩ | ⟨k₁, hSeg1⟩
    · left; rw [hZ1]; exact hE1
    · rcases hSupp2 L₂ hL2_nn hL2_pos with hE2 | ⟨q₂, hq₂, hS2⟩ | ⟨k₂, hSeg2⟩
      · left; rw [hZ2]; exact hE2
      · right; left
        have hEqSet : ({q₁} : Set R3) = {q₂} := by rw [← hS1, ← hZ1, hZ2, hS2]
        have hq_eq : q₁ = q₂ := Set.singleton_eq_singleton_iff.mp hEqSet
        refine ⟨q₁, hq₁, hq_eq ▸ hq₂, ?_⟩
        rw [hZ1, hS1]
      · exfalso
        let u₂ := f₂.2[k₂.val]'k₂.isLt
        let w₂ := f₂.2[(k₂.val + 1) % f₂.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))
        have hu2_ne : u₂ ≠ w₂ := hRimNe f₂.2 h3_2 hNod2 k₂
        have hEqSet : ({q₁} : Set R3) = segment ℝ u₂ w₂ := by rw [← hS1, ← hZ1, hZ2, hSeg2]
        have hu2_q : u₂ = q₁ := Set.mem_singleton_iff.mp (hEqSet.symm ▸ left_mem_segment ℝ u₂ w₂)
        have hw2_q : w₂ = q₁ := Set.mem_singleton_iff.mp (hEqSet.symm ▸ right_mem_segment ℝ u₂ w₂)
        exact hu2_ne (hu2_q.trans hw2_q.symm)
    · let u₁ := f₁.2[k₁.val]'k₁.isLt
      let w₁ := f₁.2[(k₁.val + 1) % f₁.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))
      have hu1_ne : u₁ ≠ w₁ := hRimNe f₁.2 h3_1 hNod1 k₁
      have hP12_seg1 : P₁ ∩ P₂ = segment ℝ u₁ w₁ := hZ1.trans hSeg1
      rcases hSupp2 L₂ hL2_nn hL2_pos with hE2 | ⟨q₂, _, hS2⟩ | ⟨k₂, hSeg2⟩
      · exfalso
        have hEmpty : segment ℝ u₁ w₁ = ∅ := hP12_seg1.symm.trans (hZ2.trans hE2)
        have hmem : u₁ ∈ (∅ : Set R3) := hEmpty ▸ left_mem_segment ℝ u₁ w₁
        exact hmem
      · exfalso
        have hEqSet : segment ℝ u₁ w₁ = {q₂} := hP12_seg1.symm.trans (hZ2.trans hS2)
        have hu1_q : u₁ = q₂ := Set.mem_singleton_iff.mp (hEqSet ▸ left_mem_segment ℝ u₁ w₁)
        have hw1_q : w₁ = q₂ := Set.mem_singleton_iff.mp (hEqSet ▸ right_mem_segment ℝ u₁ w₁)
        exact hu1_ne (hu1_q.trans hw1_q.symm)
      · right; right
        let u₂ := f₂.2[k₂.val]'k₂.isLt
        let w₂ := f₂.2[(k₂.val + 1) % f₂.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))
        have hSegEq : segment ℝ u₁ w₁ = segment ℝ u₂ w₂ := hP12_seg1.symm.trans (hZ2.trans hSeg2)
        have hPairEq : ({u₁, w₁} : Set R3) = {u₂, w₂} := by
          rcases hSegEndpointsEq u₁ w₁ u₂ w₂ hu1_ne hSegEq with ⟨he1, he2⟩ | ⟨he1, he2⟩
          · rw [he1, he2]
          · rw [he1, he2, Set.pair_comm]
        have hMidInt : (1 / 2 : ℝ) • (u₁ + w₁) ∈ interior Δ_T := by
          by_contra hNotInt
          have hu1_Δ : u₁ ∈ Δ_T := hP1_Δ (hP12_seg1.symm ▸ left_mem_segment ℝ u₁ w₁).1
          have hw1_Δ : w₁ ∈ Δ_T := hP1_Δ (hP12_seg1.symm ▸ right_mem_segment ℝ u₁ w₁).1
          rcases hNotIntSegFm u₁ hu1_Δ w₁ hw1_Δ hNotInt with ⟨m, hSegFm⟩
          exact hNoSeg m ⟨u₁, w₁, hu1_ne, fun x hx => ⟨hP12_seg1.symm ▸ hx, hSegFm hx⟩⟩
        exact ⟨k₁, k₂, hu1_ne, hMidInt, hP12_seg1, hPairEq⟩

  
  have hTri_CA : ∀ fC fA, optC = some fC → optA = some fA → TrichotomyOn fC P_C fA P_A := by
    intro fC fA hC hA
    obtain ⟨hFanC, hSepC⟩ := hSome_C fC hC
    obtain ⟨hFanA, hSepAC, _⟩ := hSome_A fA hA
    have hC_Aneg : ℓ_A fC.1 < 0 := hSepC (Or.inl (by simp [hA]))
    refine hPairSupp fC P_C fA P_A (-ℓ_A) (-ℓ_C) (fun y hy => hy.1) (fun y hy => hy.1)
      hFanC hFanA (fun m => (hNoFaceSegs m).1 fC fA hC hA)
      (fun y hy => show 0 ≤ -ℓ_A y by linarith [hy.2.2])
      (show 0 < -ℓ_A fC.1 by linarith) ?_
      (fun y hy => show 0 ≤ -ℓ_C y by linarith [hy.2.2.1])
      (show 0 < -ℓ_C fA.1 by linarith) ?_
    · ext y
      simp only [P_C, P_A, Set.mem_inter_iff, Set.mem_setOf_eq, AffineMap.coe_neg, Pi.neg_apply,
        neg_eq_zero]
      constructor
      · rintro ⟨⟨hyΔ, hCy, hAy_le⟩, ⟨_, hAy0, _⟩⟩; exact ⟨⟨hyΔ, hCy, hAy_le⟩, hAy0⟩
      · rintro ⟨⟨hyΔ, hCy, hAy_le⟩, hAy0⟩
        have hdom := hDom_all y hyΔ
        exact ⟨⟨hyΔ, hCy, hAy_le⟩, ⟨hyΔ, hAy0, by linarith, by linarith⟩⟩
    · ext y
      simp only [P_C, P_A, Set.mem_inter_iff, Set.mem_setOf_eq, AffineMap.coe_neg, Pi.neg_apply,
        neg_eq_zero]
      constructor
      · rintro ⟨⟨_, hCy, _⟩, hyPA⟩; exact ⟨hyPA, hCy⟩
      · rintro ⟨⟨hyΔ, hAy0, hCy_le, hBy_ge⟩, hCy0⟩
        exact ⟨⟨hyΔ, hCy0, by linarith⟩, ⟨hyΔ, hAy0, hCy_le, hBy_ge⟩⟩

  
  have hTri_AB : ∀ fA fB, optA = some fA → optB = some fB → TrichotomyOn fA P_A fB P_B := by
    intro fA fB hA hB
    obtain ⟨hFanA, _, hSepAB⟩ := hSome_A fA hA
    obtain ⟨hFanB, hSepBA⟩ := hSome_B fB hB
    have hA_Bpos : 0 < ℓ_B fA.1 := hSepAB (by simp [hB])
    refine hPairSupp fA P_A fB P_B ℓ_B ℓ_A (fun y hy => hy.1) (fun y hy => hy.1)
      hFanA hFanB (fun m => (hNoFaceSegs m).2.1 fA fB hA hB)
      (fun y hy => hy.2.2.2) hA_Bpos ?_
      (fun y hy => hy.2.2) hSepBA ?_
    · ext y
      simp only [P_A, P_B, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hyPA, ⟨_, hBy0, _⟩⟩; exact ⟨hyPA, hBy0⟩
      · rintro ⟨⟨hyΔ, hAy0, hCy_le, hBy_ge⟩, hBy0⟩
        exact ⟨⟨hyΔ, hAy0, hCy_le, hBy_ge⟩, ⟨hyΔ, hBy0, by linarith⟩⟩
    · ext y
      simp only [P_A, P_B, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨_, hAy0, _⟩, hyPB⟩; exact ⟨hyPB, hAy0⟩
      · rintro ⟨⟨hyΔ, hBy0, hAy_ge⟩, hAy0⟩
        have hdom := hDom_all y hyΔ
        exact ⟨⟨hyΔ, hAy0, by linarith, by linarith⟩, ⟨hyΔ, hBy0, hAy_ge⟩⟩

  
  have hTri_CB : ∀ fC fB, optC = some fC → optB = some fB → TrichotomyOn fC P_C fB P_B := by
    intro fC fB hC hB
    obtain ⟨hFanC, hSepC⟩ := hSome_C fC hC
    obtain ⟨hFanB, hSepBA⟩ := hSome_B fB hB
    have hC_Aneg : ℓ_A fC.1 < 0 := hSepC (Or.inr (by simp [hB]))
    by_cases hAllD0 : ∀ k : Fin 4, d_fn (vtx k) = 0
    · have hd_zero : ∀ y : R3, ℓ_B y = ℓ_A y + (3 / 2 : ℝ) * ℓ_C y := by
        intro y
        have h0 : d_fn y = 0 := by
          rw [hd_bary]
          exact Finset.sum_eq_zero fun k _ => by rw [hAllD0 k, mul_zero]
        dsimp only [d_fn] at h0
        linarith
      refine hPairSupp fC P_C fB P_B (-ℓ_A) ℓ_A (fun y hy => hy.1) (fun y hy => hy.1)
        hFanC hFanB (fun m => (hNoFaceSegs m).2.2 fC fB hC hB)
        (fun y hy => show 0 ≤ -ℓ_A y by linarith [hy.2.2])
        (show 0 < -ℓ_A fC.1 by linarith) ?_
        (fun y hy => hy.2.2) hSepBA ?_
      · ext y
        simp only [P_C, P_B, Set.mem_inter_iff, Set.mem_setOf_eq, AffineMap.coe_neg, Pi.neg_apply,
          neg_eq_zero]
        constructor
        · rintro ⟨hyPC, ⟨_, _, hAy_ge⟩⟩; exact ⟨hyPC, le_antisymm hyPC.2.2 hAy_ge⟩
        · rintro ⟨⟨hyΔ, hCy0, hAy_le⟩, hAy0⟩
          exact ⟨⟨hyΔ, hCy0, hAy_le⟩, ⟨hyΔ, by rw [hd_zero y, hAy0, hCy0]; ring, by linarith⟩⟩
      · ext y
        simp only [P_C, P_B, Set.mem_inter_iff, Set.mem_setOf_eq]
        constructor
        · rintro ⟨⟨_, _, hAy_le⟩, hyPB⟩; exact ⟨hyPB, le_antisymm hAy_le hyPB.2.2⟩
        · rintro ⟨⟨hyΔ, hBy0, hAy_ge⟩, hAy0⟩
          have hCy0 : ℓ_C y = 0 := by have h := hd_zero y; linarith
          exact ⟨⟨hyΔ, hCy0, by linarith⟩, ⟨hyΔ, hBy0, hAy_ge⟩⟩
    · push_neg at hAllD0
      rcases hAllD0 with ⟨k₀, hk₀_ne⟩
      have hk₀_pos : 0 < d_fn (vtx k₀) :=
        lt_of_le_of_ne (hd_vtx_nonneg k₀) (Ne.symm hk₀_ne)
      have hCB_disj_int : P_C ∩ P_B ∩ interior Δ_T = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hyC, hyB⟩, hyInt⟩
        rw [hInt_eq] at hyInt
        have hyΔ : y ∈ Δ_T := hyC.1
        rw [hΔ_eq] at hyΔ
        have hAy0 : ℓ_A y = 0 := le_antisymm hyC.2.2 hyB.2.2
        have hdy0 : d_fn y = 0 := by
          dsimp only [d_fn]; rw [hyB.2.1, hAy0, hyC.2.1]; ring
        have hterm_pos : 0 < b_aff k₀ y * d_fn (vtx k₀) := mul_pos (hyInt k₀) hk₀_pos
        have hle_sum : b_aff k₀ y * d_fn (vtx k₀) ≤ ∑ k : Fin 4, b_aff k y * d_fn (vtx k) :=
          Finset.single_le_sum (fun k _ => mul_nonneg (hyΔ k) (hd_vtx_nonneg k))
            (Finset.mem_univ k₀)
        rw [← hd_bary] at hle_sum
        linarith
      have hSubSing : ∀ u ∈ P_C ∩ P_B, ∀ w ∈ P_C ∩ P_B, u = w := by
        intro u hu w hw
        by_contra hne
        have hmid_CB : (1 / 2 : ℝ) • (u + w) ∈ P_C ∩ P_B := by
          rw [smul_add]
          exact ⟨hConv_PC hu.1 hw.1 (by norm_num) (by norm_num) (by norm_num),
            hConv_PB hu.2 hw.2 (by norm_num) (by norm_num) (by norm_num)⟩
        have hmid_not_int : (1 / 2 : ℝ) • (u + w) ∉ interior Δ_T := by
          intro hint
          have hmem : (1 / 2 : ℝ) • (u + w) ∈ (∅ : Set R3) := hCB_disj_int ▸ ⟨hmid_CB, hint⟩
          exact hmem
        rcases hNotIntSegFm u hu.1.1 w hw.1.1 hmid_not_int with ⟨m, hSegFm⟩
        have hSegCB : segment ℝ u w ⊆ P_C ∩ P_B := by
          rw [← convexHull_pair]
          refine convexHull_min ?_ (hConv_PC.inter hConv_PB)
          rintro x (rfl | hx)
          · exact hu
          · exact hx.symm ▸ hw
        exact (hNoFaceSegs m).2.2 fC fB hC hB ⟨u, w, hne, fun x hx => ⟨hSegCB hx, hSegFm hx⟩⟩
      by_cases hNonempty : (P_C ∩ P_B).Nonempty
      · right; left
        rcases hNonempty with ⟨q, hq⟩
        have hSing : P_C ∩ P_B = {q} := by
          ext x; simp only [Set.mem_singleton_iff]
          exact ⟨fun hx => hSubSing x hx q hq, fun hx => hx.symm ▸ hq⟩
        have hAq0 : ℓ_A q = 0 := le_antisymm hq.1.2.2 hq.2.2.2
        
        have hq_in_C : q ∈ fC.2 := by
          obtain ⟨h3_C, hNodC, _, _, hQ_C, _, _, _, _, _, hSuppC⟩ := hFanC
          have hq_ZC : q ∈ {y ∈ P_C | (-ℓ_A) y = 0} :=
            ⟨hq.1, show -ℓ_A q = 0 by linarith⟩
          rcases hSuppC (-ℓ_A) (fun y hy => show 0 ≤ -ℓ_A y by linarith [hy.2.2])
              (show 0 < -ℓ_A fC.1 by linarith) with hE | ⟨q₀, hq₀, hS⟩ | ⟨k₁, hSeg⟩
          · rw [hE] at hq_ZC; exact False.elim hq_ZC
          · rw [hS] at hq_ZC; exact (Set.mem_singleton_iff.mp hq_ZC) ▸ hq₀
          · rw [hSeg, segment_eq_image] at hq_ZC
            let u₁ := fC.2[k₁.val]'k₁.isLt
            let w₁ := fC.2[(k₁.val + 1) % fC.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))
            have hu1_ZC : u₁ ∈ {y ∈ P_C | (-ℓ_A) y = 0} := by
              rw [hSeg]; exact left_mem_segment ℝ u₁ w₁
            have hw1_ZC : w₁ ∈ {y ∈ P_C | (-ℓ_A) y = 0} := by
              rw [hSeg]; exact right_mem_segment ℝ u₁ w₁
            have hu1_A0 : ℓ_A u₁ = 0 := by have h : -ℓ_A u₁ = 0 := hu1_ZC.2; linarith
            have hw1_A0 : ℓ_A w₁ = 0 := by have h : -ℓ_A w₁ = 0 := hw1_ZC.2; linarith
            have hu1_Bge : 0 ≤ ℓ_B u₁ := by
              have hd := hDom_all u₁ hu1_ZC.1.1; linarith [hu1_ZC.1.2.1]
            have hw1_Bge : 0 ≤ ℓ_B w₁ := by
              have hd := hDom_all w₁ hw1_ZC.1.1; linarith [hw1_ZC.1.2.1]
            rcases hq_ZC with ⟨θ, ⟨hθ0, hθ1⟩, hq_eq⟩
            change (1 - θ) • u₁ + θ • w₁ = q at hq_eq
            rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
            · rw [← hq_eq]; simp only [sub_zero, one_smul, zero_smul, add_zero]
              exact List.getElem_mem _
            · rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
              · rw [← hq_eq]; simp only [sub_self, zero_smul, one_smul, zero_add]
                exact List.getElem_mem _
              · exfalso
                have hBq : (1 - θ) * ℓ_B u₁ + θ * ℓ_B w₁ = 0 := by
                  have h := Convex.combo_affine_apply (f := ℓ_B) (x := u₁) (y := w₁)
                    (a := 1 - θ) (b := θ) (by ring)
                  simp only [smul_eq_mul] at h
                  have h0 : ℓ_B q = 0 := hq.2.2.1
                  rw [← hq_eq] at h0
                  exact h.symm.trans h0
                have hBu1 : ℓ_B u₁ = 0 := by nlinarith
                have hBw1 : ℓ_B w₁ = 0 := by nlinarith
                have hu1_CB : u₁ ∈ P_C ∩ P_B :=
                  ⟨hu1_ZC.1, ⟨hu1_ZC.1.1, hBu1, by linarith⟩⟩
                have hw1_CB : w₁ ∈ P_C ∩ P_B :=
                  ⟨hw1_ZC.1, ⟨hw1_ZC.1.1, hBw1, by linarith⟩⟩
                exact hRimNe fC.2 h3_C hNodC k₁ (hSubSing u₁ hu1_CB w₁ hw1_CB)
        
        have hq_in_B : q ∈ fB.2 := by
          obtain ⟨h3_B, hNodB, _, _, _, _, _, _, _, _, hSuppB⟩ := hFanB
          have hq_ZB : q ∈ {y ∈ P_B | ℓ_A y = 0} := ⟨hq.2, hAq0⟩
          rcases hSuppB ℓ_A (fun y hy => hy.2.2) hSepBA with hE | ⟨q₀, hq₀, hS⟩ | ⟨k₂, hSeg⟩
          · rw [hE] at hq_ZB; exact False.elim hq_ZB
          · rw [hS] at hq_ZB; exact (Set.mem_singleton_iff.mp hq_ZB) ▸ hq₀
          · rw [hSeg, segment_eq_image] at hq_ZB
            let u₂ := fB.2[k₂.val]'k₂.isLt
            let w₂ := fB.2[(k₂.val + 1) % fB.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))
            have hu2_ZB : u₂ ∈ {y ∈ P_B | ℓ_A y = 0} := by
              rw [hSeg]; exact left_mem_segment ℝ u₂ w₂
            have hw2_ZB : w₂ ∈ {y ∈ P_B | ℓ_A y = 0} := by
              rw [hSeg]; exact right_mem_segment ℝ u₂ w₂
            have hu2_Cle : ℓ_C u₂ ≤ 0 := by
              have hd := hDom_all u₂ hu2_ZB.1.1; linarith [hu2_ZB.1.2.1, hu2_ZB.2]
            have hw2_Cle : ℓ_C w₂ ≤ 0 := by
              have hd := hDom_all w₂ hw2_ZB.1.1; linarith [hw2_ZB.1.2.1, hw2_ZB.2]
            rcases hq_ZB with ⟨θ, ⟨hθ0, hθ1⟩, hq_eq⟩
            change (1 - θ) • u₂ + θ • w₂ = q at hq_eq
            rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
            · rw [← hq_eq]; simp only [sub_zero, one_smul, zero_smul, add_zero]
              exact List.getElem_mem _
            · rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
              · rw [← hq_eq]; simp only [sub_self, zero_smul, one_smul, zero_add]
                exact List.getElem_mem _
              · exfalso
                have hCq : (1 - θ) * ℓ_C u₂ + θ * ℓ_C w₂ = 0 := by
                  have h := Convex.combo_affine_apply (f := ℓ_C) (x := u₂) (y := w₂)
                    (a := 1 - θ) (b := θ) (by ring)
                  simp only [smul_eq_mul] at h
                  have h0 : ℓ_C q = 0 := hq.1.2.1
                  rw [← hq_eq] at h0
                  exact h.symm.trans h0
                have hCu2 : ℓ_C u₂ = 0 := by nlinarith
                have hCw2 : ℓ_C w₂ = 0 := by nlinarith
                have hu2_CB : u₂ ∈ P_C ∩ P_B :=
                  ⟨⟨hu2_ZB.1.1, hCu2, by linarith [hu2_ZB.2]⟩, hu2_ZB.1⟩
                have hw2_CB : w₂ ∈ P_C ∩ P_B :=
                  ⟨⟨hw2_ZB.1.1, hCw2, by linarith [hw2_ZB.2]⟩, hw2_ZB.1⟩
                exact hRimNe fB.2 h3_B hNodB k₂ (hSubSing u₂ hu2_CB w₂ hw2_CB)
        exact ⟨q, hq_in_C, hq_in_B, hSing⟩
      · left; exact Set.not_nonempty_iff_eq_empty.mp hNonempty

  
  have hFansCases :
      (∃ f, fans = [f]) ∨
      (∃ fC fA, optC = some fC ∧ optA = some fA ∧ fans = [fC, fA]) ∨
      (∃ fA fB, optA = some fA ∧ optB = some fB ∧ fans = [fA, fB]) ∨
      (∃ fC fB, optC = some fC ∧ optB = some fB ∧ fans = [fC, fB]) ∨
      (∃ fC fA fB, optC = some fC ∧ optA = some fA ∧ optB = some fB ∧ fans = [fC, fA, fB]) := by
    rcases hC : optC with _ | fC <;> rcases hA : optA with _ | fA <;> rcases hB : optB with _ | fB
    · exact False.elim (hFans_ne (by simp [fans, hC, hA, hB]))
    · exact Or.inl ⟨fB, by simp [fans, hC, hA, hB]⟩
    · exact Or.inl ⟨fA, by simp [fans, hC, hA, hB]⟩
    · exact Or.inr (Or.inr (Or.inl ⟨fA, fB, rfl, rfl, by simp [fans, hC, hA, hB]⟩))
    · exact Or.inl ⟨fC, by simp [fans, hC, hA, hB]⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fC, fB, rfl, rfl, by simp [fans, hC, hA, hB]⟩)))
    · exact Or.inr (Or.inl ⟨fC, fA, rfl, rfl, by simp [fans, hC, hA, hB]⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fC, fA, fB, rfl, rfl, rfl, by simp [fans, hC, hA, hB]⟩)))

  have hFans_le3 : fans.length ≤ 3 := by
    rcases hFansCases with ⟨_, hf⟩ | ⟨_, _, _, _, hf⟩ | ⟨_, _, _, _, hf⟩ |
      ⟨_, _, _, _, hf⟩ | ⟨_, _, _, _, _, _, hf⟩ <;> simp [hf]

  
  let P_of : Fin fans.length → Set R3 := fun idx =>
    annSurfCarrier (pullbackStarTris (fans[idx.val]'idx.isLt).1 (fans[idx.val]'idx.isLt).2)

  have hFanPkg : ∀ idx : Fin fans.length,
      let f := fans[idx.val]'idx.isLt
      tst_IsLiftedPolyFan Δ_T (P_of idx) ξ_T target_sgn f.1 f.2 ∧
      P_of idx ⊆ S_T ∧ IsClosed (P_of idx) ∧ Convex ℝ (P_of idx) := by
    intro idx
    let f := fans[idx.val]'idx.isLt
    change tst_IsLiftedPolyFan Δ_T (P_of idx) ξ_T target_sgn f.1 f.2 ∧
      P_of idx ⊆ S_T ∧ IsClosed (P_of idx) ∧ Convex ℝ (P_of idx)
    have hMem : f ∈ fans := List.getElem_mem _
    dsimp only [fans] at hMem
    rcases List.mem_append.mp hMem with hCA | hB
    · rcases List.mem_append.mp hCA with hC | hA
      · rcases hopt : optC with _ | f₀
        · simp [hopt] at hC
        · simp only [hopt, Option.toList_some, List.mem_singleton] at hC
          obtain ⟨hFan, _⟩ := hSome_C f₀ hopt
          have hEqP : P_of idx = P_C := by
            change annSurfCarrier (pullbackStarTris f.1 f.2) = P_C
            rw [hC, ← hFan.2.2.2.2.2.1]
          rw [hEqP, hC]
          exact ⟨hFan, hPC_sub, hClosed_PC, hConv_PC⟩
      · rcases hopt : optA with _ | f₀
        · simp [hopt] at hA
        · simp only [hopt, Option.toList_some, List.mem_singleton] at hA
          obtain ⟨hFan, _⟩ := hSome_A f₀ hopt
          have hEqP : P_of idx = P_A := by
            change annSurfCarrier (pullbackStarTris f.1 f.2) = P_A
            rw [hA, ← hFan.2.2.2.2.2.1]
          rw [hEqP, hA]
          exact ⟨hFan, hPA_sub, hClosed_PA, hConv_PA⟩
    · rcases hopt : optB with _ | f₀
      · simp [hopt] at hB
      · simp only [hopt, Option.toList_some, List.mem_singleton] at hB
        obtain ⟨hFan, _⟩ := hSome_B f₀ hopt
        have hEqP : P_of idx = P_B := by
          change annSurfCarrier (pullbackStarTris f.1 f.2) = P_B
          rw [hB, ← hFan.2.2.2.2.2.1]
        rw [hEqP, hB]
        exact ⟨hFan, hPB_sub, hClosed_PB, hConv_PB⟩

  have hApexSep : ∀ i j : Fin fans.length, i ≠ j →
      (fans[i.val]'i.isLt).1 ∉ P_of j := by
    have hCA_1 : ∀ fC fA, optC = some fC → optA = some fA → fC.1 ∉ P_A := by
      intro fC fA hC hA hmem
      have hlt : ℓ_A fC.1 < 0 := (hSome_C fC hC).2 (Or.inl (by simp [hA]))
      linarith [hmem.2.1]
    have hAC_1 : ∀ fC fA, optC = some fC → optA = some fA → fA.1 ∉ P_C := by
      intro _ fA _ hA hmem
      have hlt : ℓ_C fA.1 < 0 := (hSome_A fA hA).2.1
      linarith [hmem.2.1]
    have hAB_1 : ∀ fA fB, optA = some fA → optB = some fB → fA.1 ∉ P_B := by
      intro fA fB hA hB hmem
      have hgt : 0 < ℓ_B fA.1 := (hSome_A fA hA).2.2 (by simp [hB])
      linarith [hmem.2.1]
    have hBA_1 : ∀ fA fB, optA = some fA → optB = some fB → fB.1 ∉ P_A := by
      intro _ fB _ hB hmem
      have hgt : 0 < ℓ_A fB.1 := (hSome_B fB hB).2
      linarith [hmem.2.1]
    have hCB_1 : ∀ fC fB, optC = some fC → optB = some fB → fC.1 ∉ P_B := by
      intro fC fB hC hB hmem
      have hlt : ℓ_A fC.1 < 0 := (hSome_C fC hC).2 (Or.inr (by simp [hB]))
      linarith [hmem.2.2]
    have hBC_1 : ∀ fC fB, optC = some fC → optB = some fB → fB.1 ∉ P_C := by
      intro _ fB _ hB hmem
      have hgt : 0 < ℓ_A fB.1 := (hSome_B fB hB).2
      linarith [hmem.2.2]
    intro i j hij
    dsimp only [P_of]
    have hne_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
    rcases hFansCases with ⟨f₀, hf⟩ | ⟨fC, fA, hC, hA, hf⟩ | ⟨fA, fB, hA, hB, hf⟩ |
      ⟨fC, fB, hC, hB, hf⟩ | ⟨fC, fA, fB, hC, hA, hB, hf⟩
    · have hi := i.isLt; have hj := j.isLt; simp [hf] at hi hj; omega
    · have hi := i.isLt; have hj := j.isLt; simp [hf] at hi hj
      rcases (show (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) by omega) with
        ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
      · have hfi : fans[i.val]'i.isLt = fC := by simp [hf, hi0]
        have hfj : fans[j.val]'j.isLt = fA := by simp [hf, hj1]
        rw [hfi, hfj, ← (hSome_A fA hA).1.2.2.2.2.2.1]; exact hCA_1 fC fA hC hA
      · have hfi : fans[i.val]'i.isLt = fA := by simp [hf, hi1]
        have hfj : fans[j.val]'j.isLt = fC := by simp [hf, hj0]
        rw [hfi, hfj, ← (hSome_C fC hC).1.2.2.2.2.2.1]; exact hAC_1 fC fA hC hA
    · have hi := i.isLt; have hj := j.isLt; simp [hf] at hi hj
      rcases (show (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) by omega) with
        ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
      · have hfi : fans[i.val]'i.isLt = fA := by simp [hf, hi0]
        have hfj : fans[j.val]'j.isLt = fB := by simp [hf, hj1]
        rw [hfi, hfj, ← (hSome_B fB hB).1.2.2.2.2.2.1]; exact hAB_1 fA fB hA hB
      · have hfi : fans[i.val]'i.isLt = fB := by simp [hf, hi1]
        have hfj : fans[j.val]'j.isLt = fA := by simp [hf, hj0]
        rw [hfi, hfj, ← (hSome_A fA hA).1.2.2.2.2.2.1]; exact hBA_1 fA fB hA hB
    · have hi := i.isLt; have hj := j.isLt; simp [hf] at hi hj
      rcases (show (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) by omega) with
        ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
      · have hfi : fans[i.val]'i.isLt = fC := by simp [hf, hi0]
        have hfj : fans[j.val]'j.isLt = fB := by simp [hf, hj1]
        rw [hfi, hfj, ← (hSome_B fB hB).1.2.2.2.2.2.1]; exact hCB_1 fC fB hC hB
      · have hfi : fans[i.val]'i.isLt = fB := by simp [hf, hi1]
        have hfj : fans[j.val]'j.isLt = fC := by simp [hf, hj0]
        rw [hfi, hfj, ← (hSome_C fC hC).1.2.2.2.2.2.1]; exact hBC_1 fC fB hC hB
    · have hi := i.isLt; have hj := j.isLt; simp [hf] at hi hj
      rcases (show (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨
          (i.val = 1 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 2) ∨
          (i.val = 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) by omega) with
        ⟨hi0, hj1⟩ | ⟨hi0, hj2⟩ | ⟨hi1, hj0⟩ | ⟨hi1, hj2⟩ | ⟨hi2, hj0⟩ | ⟨hi2, hj1⟩
      · have hfi : fans[i.val]'i.isLt = fC := by simp [hf, hi0]
        have hfj : fans[j.val]'j.isLt = fA := by simp [hf, hj1]
        rw [hfi, hfj, ← (hSome_A fA hA).1.2.2.2.2.2.1]; exact hCA_1 fC fA hC hA
      · have hfi : fans[i.val]'i.isLt = fC := by simp [hf, hi0]
        have hfj : fans[j.val]'j.isLt = fB := by simp [hf, hj2]
        rw [hfi, hfj, ← (hSome_B fB hB).1.2.2.2.2.2.1]; exact hCB_1 fC fB hC hB
      · have hfi : fans[i.val]'i.isLt = fA := by simp [hf, hi1]
        have hfj : fans[j.val]'j.isLt = fC := by simp [hf, hj0]
        rw [hfi, hfj, ← (hSome_C fC hC).1.2.2.2.2.2.1]; exact hAC_1 fC fA hC hA
      · have hfi : fans[i.val]'i.isLt = fA := by simp [hf, hi1]
        have hfj : fans[j.val]'j.isLt = fB := by simp [hf, hj2]
        rw [hfi, hfj, ← (hSome_B fB hB).1.2.2.2.2.2.1]; exact hAB_1 fA fB hA hB
      · have hfi : fans[i.val]'i.isLt = fB := by simp [hf, hi2]
        have hfj : fans[j.val]'j.isLt = fC := by simp [hf, hj0]
        rw [hfi, hfj, ← (hSome_C fC hC).1.2.2.2.2.2.1]; exact hBC_1 fC fB hC hB
      · have hfi : fans[i.val]'i.isLt = fB := by simp [hf, hi2]
        have hfj : fans[j.val]'j.isLt = fA := by simp [hf, hj1]
        rw [hfi, hfj, ← (hSome_A fA hA).1.2.2.2.2.2.1]; exact hBA_1 fA fB hA hB

  have hDisj02 : fans.length = 3 → ∀ (i₀ i₂ : Fin fans.length),
      i₀.val = 0 → i₂.val = 2 → P_of i₀ ∩ P_of i₂ ∩ interior Δ_T = ∅ := by
    intro h3 i₀ i₂ hi0 hi2
    rcases hFansCases with ⟨_, hf⟩ | ⟨_, _, _, _, hf⟩ | ⟨_, _, _, _, hf⟩ |
      ⟨_, _, _, _, hf⟩ | ⟨fC, fA, fB, hC, hA, hB, hf⟩
    · exfalso; simp [hf] at h3
    · exfalso; simp [hf] at h3
    · exfalso; simp [hf] at h3
    · exfalso; simp [hf] at h3
    · have hf0 : fans[i₀.val]'i₀.isLt = fC := by simp [hf, hi0]
      have hf2 : fans[i₂.val]'i₂.isLt = fB := by simp [hf, hi2]
      have hP0 : P_of i₀ = P_C := by
        dsimp only [P_of]; rw [hf0, ← (hSome_C fC hC).1.2.2.2.2.2.1]
      have hP2 : P_of i₂ = P_B := by
        dsimp only [P_of]; rw [hf2, ← (hSome_B fB hB).1.2.2.2.2.2.1]
      rw [hP0, hP2]
      obtain ⟨hFanA, hClt, _⟩ := hSome_A fA hA
      have hfA_PA : fA.1 ∈ P_A := hFanA.2.2.1
      have hdfA_pos : 0 < d_fn fA.1 := by
        dsimp only [d_fn]; linarith [hfA_PA.2.1, hfA_PA.2.2.2]
      have hex_k0 : ∃ k₀ : Fin 4, 0 < d_fn (vtx k₀) := by
        by_contra hAllLe
        push_neg at hAllLe
        have hAll0 : ∀ k : Fin 4, d_fn (vtx k) = 0 :=
          fun k => le_antisymm (hAllLe k) (hd_vtx_nonneg k)
        have h0 : d_fn fA.1 = 0 := by
          rw [hd_bary]
          exact Finset.sum_eq_zero fun k _ => by rw [hAll0 k, mul_zero]
        linarith
      rcases hex_k0 with ⟨k₀, hk₀_pos⟩
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hyC, hyB⟩, hyInt⟩
      rw [hInt_eq] at hyInt
      have hyΔ := hyC.1; rw [hΔ_eq] at hyΔ
      have hAy0 : ℓ_A y = 0 := le_antisymm hyC.2.2 hyB.2.2
      have hdy0 : d_fn y = 0 := by
        dsimp only [d_fn]; rw [hyB.2.1, hAy0, hyC.2.1]; ring
      have hpos : 0 < b_aff k₀ y * d_fn (vtx k₀) := mul_pos (hyInt k₀) hk₀_pos
      have hle : b_aff k₀ y * d_fn (vtx k₀) ≤ d_fn y := by
        conv_rhs => rw [hd_bary]
        exact Finset.single_le_sum (fun k _ => mul_nonneg (hyΔ k) (hd_vtx_nonneg k))
          (Finset.mem_univ k₀)
      linarith

  have hTrichotomy : ∀ i j : Fin fans.length, i ≠ j →
      TrichotomyOn (fans[i.val]'i.isLt) (P_of i) (fans[j.val]'j.isLt) (P_of j) := by
    intro i j hij
    dsimp only [P_of]
    have hne_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
    rcases hFansCases with ⟨_, hf⟩ | ⟨fC, fA, hC, hA, hf⟩ | ⟨fA, fB, hA, hB, hf⟩ |
      ⟨fC, fB, hC, hB, hf⟩ | ⟨fC, fA, fB, hC, hA, hB, hf⟩
    · have hi := i.isLt; have hj := j.isLt; simp [hf] at hi hj; omega
    · have hi := i.isLt; have hj := j.isLt; simp [hf] at hi hj
      rcases (show (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) by omega) with
        ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
      · have hfi : fans[i.val]'i.isLt = fC := by simp [hf, hi0]
        have hfj : fans[j.val]'j.isLt = fA := by simp [hf, hj1]
        rw [hfi, hfj, ← (hSome_C fC hC).1.2.2.2.2.2.1, ← (hSome_A fA hA).1.2.2.2.2.2.1]
        exact hTri_CA fC fA hC hA
      · have hfi : fans[i.val]'i.isLt = fA := by simp [hf, hi1]
        have hfj : fans[j.val]'j.isLt = fC := by simp [hf, hj0]
        rw [hfi, hfj, ← (hSome_A fA hA).1.2.2.2.2.2.1, ← (hSome_C fC hC).1.2.2.2.2.2.1]
        exact hTrich_symm fC P_C fA P_A (hSome_A fA hA).1.1 (hSome_A fA hA).1.2.1
          (hTri_CA fC fA hC hA)
    · have hi := i.isLt; have hj := j.isLt; simp [hf] at hi hj
      rcases (show (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) by omega) with
        ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
      · have hfi : fans[i.val]'i.isLt = fA := by simp [hf, hi0]
        have hfj : fans[j.val]'j.isLt = fB := by simp [hf, hj1]
        rw [hfi, hfj, ← (hSome_A fA hA).1.2.2.2.2.2.1, ← (hSome_B fB hB).1.2.2.2.2.2.1]
        exact hTri_AB fA fB hA hB
      · have hfi : fans[i.val]'i.isLt = fB := by simp [hf, hi1]
        have hfj : fans[j.val]'j.isLt = fA := by simp [hf, hj0]
        rw [hfi, hfj, ← (hSome_B fB hB).1.2.2.2.2.2.1, ← (hSome_A fA hA).1.2.2.2.2.2.1]
        exact hTrich_symm fA P_A fB P_B (hSome_B fB hB).1.1 (hSome_B fB hB).1.2.1
          (hTri_AB fA fB hA hB)
    · have hi := i.isLt; have hj := j.isLt; simp [hf] at hi hj
      rcases (show (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) by omega) with
        ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
      · have hfi : fans[i.val]'i.isLt = fC := by simp [hf, hi0]
        have hfj : fans[j.val]'j.isLt = fB := by simp [hf, hj1]
        rw [hfi, hfj, ← (hSome_C fC hC).1.2.2.2.2.2.1, ← (hSome_B fB hB).1.2.2.2.2.2.1]
        exact hTri_CB fC fB hC hB
      · have hfi : fans[i.val]'i.isLt = fB := by simp [hf, hi1]
        have hfj : fans[j.val]'j.isLt = fC := by simp [hf, hj0]
        rw [hfi, hfj, ← (hSome_B fB hB).1.2.2.2.2.2.1, ← (hSome_C fC hC).1.2.2.2.2.2.1]
        exact hTrich_symm fC P_C fB P_B (hSome_B fB hB).1.1 (hSome_B fB hB).1.2.1
          (hTri_CB fC fB hC hB)
    · have hi := i.isLt; have hj := j.isLt; simp [hf] at hi hj
      rcases (show (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨
          (i.val = 1 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 2) ∨
          (i.val = 2 ∧ j.val = 0) ∨ (i.val = 2 ∧ j.val = 1) by omega) with
        ⟨hi0, hj1⟩ | ⟨hi0, hj2⟩ | ⟨hi1, hj0⟩ | ⟨hi1, hj2⟩ | ⟨hi2, hj0⟩ | ⟨hi2, hj1⟩
      · have hfi : fans[i.val]'i.isLt = fC := by simp [hf, hi0]
        have hfj : fans[j.val]'j.isLt = fA := by simp [hf, hj1]
        rw [hfi, hfj, ← (hSome_C fC hC).1.2.2.2.2.2.1, ← (hSome_A fA hA).1.2.2.2.2.2.1]
        exact hTri_CA fC fA hC hA
      · have hfi : fans[i.val]'i.isLt = fC := by simp [hf, hi0]
        have hfj : fans[j.val]'j.isLt = fB := by simp [hf, hj2]
        rw [hfi, hfj, ← (hSome_C fC hC).1.2.2.2.2.2.1, ← (hSome_B fB hB).1.2.2.2.2.2.1]
        exact hTri_CB fC fB hC hB
      · have hfi : fans[i.val]'i.isLt = fA := by simp [hf, hi1]
        have hfj : fans[j.val]'j.isLt = fC := by simp [hf, hj0]
        rw [hfi, hfj, ← (hSome_A fA hA).1.2.2.2.2.2.1, ← (hSome_C fC hC).1.2.2.2.2.2.1]
        exact hTrich_symm fC P_C fA P_A (hSome_A fA hA).1.1 (hSome_A fA hA).1.2.1
          (hTri_CA fC fA hC hA)
      · have hfi : fans[i.val]'i.isLt = fA := by simp [hf, hi1]
        have hfj : fans[j.val]'j.isLt = fB := by simp [hf, hj2]
        rw [hfi, hfj, ← (hSome_A fA hA).1.2.2.2.2.2.1, ← (hSome_B fB hB).1.2.2.2.2.2.1]
        exact hTri_AB fA fB hA hB
      · have hfi : fans[i.val]'i.isLt = fB := by simp [hf, hi2]
        have hfj : fans[j.val]'j.isLt = fC := by simp [hf, hj0]
        rw [hfi, hfj, ← (hSome_B fB hB).1.2.2.2.2.2.1, ← (hSome_C fC hC).1.2.2.2.2.2.1]
        exact hTrich_symm fC P_C fB P_B (hSome_B fB hB).1.1 (hSome_B fB hB).1.2.1
          (hTri_CB fC fB hC hB)
      · have hfi : fans[i.val]'i.isLt = fB := by simp [hf, hi2]
        have hfj : fans[j.val]'j.isLt = fA := by simp [hf, hj1]
        rw [hfi, hfj, ← (hSome_B fB hB).1.2.2.2.2.2.1, ← (hSome_A fA hA).1.2.2.2.2.2.1]
        exact hTrich_symm fA P_A fB P_B (hSome_B fB hB).1.1 (hSome_B fB hB).1.2.1
          (hTri_AB fA fB hA hB)

  clear hFansCases hb_sum hΔ_eq hAffShift hAffDiff hInt_eq hNotIntSegFm hAffBary
    hd_bary hd_vtx_nonneg hDom_all hPC_sub hPA_sub hPB_sub
    hClosed_Δ hConv_Δ hClosed_PC hClosed_PA hClosed_PB hConv_PC hConv_PA hConv_PB
    hTri_CA hTri_AB hTri_CB hTrich_symm hPairSupp

  
  
  
  have hInj_ST : Set.InjOn proj_lin S_T :=
    hInj_proj.mono (fun _ hy => hy.2)

  have hApexInj : Function.Injective (fun idx : Fin fans.length => (fans[idx.val]'idx.isLt).1) := by
    intro i j hEq
    dsimp only at hEq
    by_contra hij
    have hi_mem : (fans[i.val]'i.isLt).1 ∈ P_of i := (hFanPkg i).1.2.2.1
    rw [hEq] at hi_mem
    exact hApexSep j i (Ne.symm hij) hi_mem

  have hFansFst_nodup : (fans.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hEq
    have hiLt : i.val < fans.length := by simpa using i.isLt
    have hjLt : j.val < fans.length := by simpa using j.isLt
    have hEq' : (fans[i.val]'hiLt).1 = (fans[j.val]'hjLt).1 := by
      simpa only [List.get_eq_getElem, List.getElem_map] using hEq
    exact Fin.ext (Fin.mk.inj (@hApexInj ⟨i.val, hiLt⟩ ⟨j.val, hjLt⟩ hEq'))

  have hFans_nodup : fans.Nodup := List.Nodup.of_map Prod.fst hFansFst_nodup

  have hColOnSeg : ∀ (a b c : R3), b ∈ segment ℝ a c → Collinear ℝ ({a, b, c} : Set R3) := by
    intro a b c hseg
    rw [segment_eq_image] at hseg
    rcases hseg with ⟨θ, _, hθ_eq⟩
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, c - a, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | hx'
    · exact ⟨0, by simp [vadd_eq_add]⟩
    · refine ⟨θ, ?_⟩; rw [← hθ_eq, vadd_eq_add]; module
    · have hxc : x = c := hx'; subst hxc; exact ⟨1, by simp [vadd_eq_add]⟩

  
  have hApexElim : ∀ (b u w : R3) (S : Set R3),
      ¬ Collinear ℝ ({b, u, w} : Set R3) →
      S ⊆ ({b, u, w} : Set R3) →
      ∀ y ∈ segment ℝ u w ∩ convexHull ℝ S, y ∈ convexHull ℝ (S \ {b}) := by
    intro b u w S hNotCol hS_sub y ⟨hy_seg, hy_ch⟩
    by_cases hbS : b ∈ S
    · have hS_eq : S = insert b (S \ {b}) := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
        by_cases hxb : x = b
        · subst hxb; simp [hbS]
        · simp [hxb]
      by_cases hDiffNe : (S \ {b}).Nonempty
      · rw [hS_eq, convexHull_insert hDiffNe, mem_convexJoin] at hy_ch
        rcases hy_ch with ⟨a_pt, ha_pt, z, hz_ch, hy_az⟩
        have ha_eq : a_pt = b := Set.mem_singleton_iff.mp ha_pt
        subst a_pt
        have hSub_uw : S \ {b} ⊆ ({u, w} : Set R3) := by
          intro x ⟨hxS, hxb⟩
          rcases hS_sub hxS with h1 | h2 | h3
          · exact False.elim (hxb h1)
          · exact Or.inl h2
          · exact Or.inr h3
        have hz_seg : z ∈ segment ℝ u w := by
          rw [← convexHull_pair]
          exact convexHull_mono hSub_uw hz_ch
        rw [segment_eq_image] at hy_az hy_seg hz_seg
        rcases hy_az with ⟨t, ⟨_, ht1⟩, hy_t⟩
        rcases hy_seg with ⟨θ_y, _, hy_θ⟩
        rcases hz_seg with ⟨θ_z, _, hz_θ⟩
        dsimp only at hy_t hy_θ hz_θ
        rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
        · rw [← hy_t]; simpa using hz_ch
        · exfalso
          have h1t_ne : 1 - t ≠ 0 := by linarith
          have hb_eq : b = ((θ_y - t * θ_z) / (1 - t)) • (w - u) +ᵥ u := by
            have hlin : (1 - t) • b = (1 - t) • u + (θ_y - t * θ_z) • (w - u) := by
              calc (1 - t) • b = ((1 - t) • b + t • z) - t • z := by module
                _ = y - t • z := by rw [hy_t]
                _ = ((1 - θ_y) • u + θ_y • w) - t • ((1 - θ_z) • u + θ_z • w) := by
                    rw [← hy_θ, ← hz_θ]
                _ = (1 - t) • u + (θ_y - t * θ_z) • (w - u) := by module
            have hsmul : (1 - t)⁻¹ • ((1 - t) • b) =
                (1 - t)⁻¹ • ((1 - t) • u + (θ_y - t * θ_z) • (w - u)) :=
              congr_arg ((1 - t)⁻¹ • ·) hlin
            rw [inv_smul_smul₀ h1t_ne, smul_add, inv_smul_smul₀ h1t_ne, smul_smul] at hsmul
            rw [hsmul, vadd_eq_add]
            have hsc : (1 - t)⁻¹ * (θ_y - t * θ_z) = (θ_y - t * θ_z) / (1 - t) := by ring
            rw [hsc, add_comm]
          apply hNotCol
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨u, w - u, ?_⟩
          intro x hx
          rcases hx with rfl | rfl | hxw
          · exact ⟨(θ_y - t * θ_z) / (1 - t), hb_eq⟩
          · exact ⟨0, by simp [vadd_eq_add]⟩
          · have h_eq : x = w := hxw; subst x; exact ⟨1, by simp [vadd_eq_add]⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hDiffNe
        have hSingS : S = {b} := by
          rw [hS_eq, hDiffNe]
          ext x; simp
        rw [hSingS, convexHull_singleton] at hy_ch
        have hyb : y = b := Set.mem_singleton_iff.mp hy_ch
        subst y
        exfalso
        apply hNotCol
        have hSetEq : ({b, u, w} : Set R3) = {u, b, w} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hSetEq]
        exact hColOnSeg u b w hy_seg
    · have hEq : S \ {b} = S := by
        ext x; simp only [Set.mem_diff, Set.mem_singleton_iff]
        exact ⟨fun h => h.1, fun hx => ⟨hx, fun hxb => hbS (hxb ▸ hx)⟩⟩
      rwa [hEq]

  
  have hVertIso : ∀ idx : Fin fans.length,
      let f := fans[idx.val]'idx.isLt
      ∀ q ∈ f.2, ∀ τ ∈ pullbackStarTris f.1 f.2,
        q ∈ annTriSet τ → q ∈ ({τ.2.1, τ.2.2} : Set R3) := by
    intro idx f q hq τ hτ hq_τ
    obtain ⟨hFan, _, _, _⟩ := hFanPkg idx
    obtain ⟨_, _, _, hb_int, hQ_mem, _, _, _, hTri_f, hInter_f, _⟩ := hFan
    obtain ⟨m, hm_eq⟩ := List.mem_iff_get.mp hq
    change f.2[m.val]'m.isLt = q at hm_eq
    let q' := f.2[(m.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))
    have hτm_mem : (f.1, q, q') ∈ pullbackStarTris f.1 f.2 := by
      dsimp only [pullbackStarTris, q']
      refine List.mem_map.mpr ⟨m, List.mem_finRange m, ?_⟩
      rw [hm_eq]
    by_contra hnot
    have hq_τm : q ∈ annTriSet (f.1, q, q') :=
      subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
    have hq_inter : q ∈ annTriSet τ ∩ annTriSet (f.1, q, q') := ⟨hq_τ, hq_τm⟩
    rw [hInter_f τ hτ (f.1, q, q') hτm_mem] at hq_inter
    have hτ1 : τ.1 = f.1 := (hTri_f τ hτ).2.1
    have hInterSub : (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ {f.1, q, q'}) ⊆ {f.1, q'} := by
      intro x ⟨hx1, hx2⟩
      rcases hx2 with rfl | rfl | hx_q'
      · exact Or.inl rfl
      · exfalso
        rcases hx1 with hx_b | hx_21 | hx_22
        · rw [hτ1] at hx_b
          exact (hQ_mem x hq).2 (hx_b ▸ hb_int)
        · exact hnot (Or.inl hx_21)
        · exact hnot (Or.inr hx_22)
      · exact Or.inr hx_q'
    have hq_seg : q ∈ segment ℝ f.1 q' := by
      rw [← convexHull_pair]
      exact convexHull_mono hInterSub hq_inter
    exact (hTri_f (f.1, q, q') hτm_mem).1 (hColOnSeg f.1 q q' hq_seg)

  
  have hPairSubInter : ∀ (u w : R3) (A₁ A₂ : Set R3), u ≠ w →
      A₁ ⊆ ({u, w} : Set R3) → A₂ ⊆ ({u, w} : Set R3) →
      convexHull ℝ A₁ ∩ convexHull ℝ A₂ ⊆ convexHull ℝ (A₁ ∩ A₂) := by
    intro u w A₁ A₂ huw hA1 hA2 y ⟨hy1, hy2⟩
    by_cases hu1 : u ∈ A₁ <;> by_cases hw1 : w ∈ A₁
    · have hEq1 : A₁ = {u, w} := by
        apply Set.Subset.antisymm hA1
        rintro x (rfl | hxw); exact hu1; exact hxw.symm ▸ hw1
      have hEqInter : A₁ ∩ A₂ = A₂ := by
        rw [hEq1, Set.inter_eq_right]; exact hA2
      rwa [hEqInter]
    · have hEq1 : A₁ = {u} := by
        ext x; simp only [Set.mem_singleton_iff]
        refine ⟨fun hx => ?_, fun hx => hx.symm ▸ hu1⟩
        rcases hA1 hx with rfl | hxw
        · rfl
        · exact False.elim (hw1 (hxw ▸ hx))
      rw [hEq1, convexHull_singleton] at hy1
      have hyu : y = u := Set.mem_singleton_iff.mp hy1
      subst y
      by_cases hu2 : u ∈ A₂
      · exact subset_convexHull ℝ _ ⟨hu1, hu2⟩
      · exfalso
        have hSub2 : A₂ ⊆ {w} := by
          intro x hx
          rcases hA2 hx with rfl | hxw
          · exact False.elim (hu2 hx)
          · exact hxw
        have hyw : u ∈ ({w} : Set R3) := by
          rw [← convexHull_singleton (𝕜 := ℝ)]
          exact convexHull_mono hSub2 hy2
        exact huw (Set.mem_singleton_iff.mp hyw)
    · have hEq1 : A₁ = {w} := by
        ext x; simp only [Set.mem_singleton_iff]
        refine ⟨fun hx => ?_, fun hx => hx.symm ▸ hw1⟩
        rcases hA1 hx with rfl | hxw
        · exact False.elim (hu1 hx)
        · exact hxw
      rw [hEq1, convexHull_singleton] at hy1
      have hyw : y = w := Set.mem_singleton_iff.mp hy1
      subst y
      by_cases hw2 : w ∈ A₂
      · exact subset_convexHull ℝ _ ⟨hw1, hw2⟩
      · exfalso
        have hSub2 : A₂ ⊆ {u} := by
          intro x hx
          rcases hA2 hx with rfl | hxw
          · exact Set.mem_singleton_iff.mpr rfl
          · exact False.elim (hw2 (hxw ▸ hx))
        have hyu : w ∈ ({u} : Set R3) := by
          rw [← convexHull_singleton (𝕜 := ℝ)]
          exact convexHull_mono hSub2 hy2
        exact huw (Set.mem_singleton_iff.mp hyu).symm
    · have hEq1 : A₁ = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        rcases hA1 hx with rfl | hxw
        · exact hu1 hx
        · exact hw1 (hxw ▸ hx)
      rw [hEq1, convexHull_empty] at hy1
      exact False.elim hy1

  
  have hNoSameRimDir : ∀ (i j : Fin fans.length) (u w : R3),
      i ≠ j → u ≠ w →
      P_of i ∩ P_of j = segment ℝ u w →
      ((fans[i.val]'i.isLt).1, u, w) ∈
        pullbackStarTris (fans[i.val]'i.isLt).1 (fans[i.val]'i.isLt).2 →
      ((fans[j.val]'j.isLt).1, u, w) ∈
        pullbackStarTris (fans[j.val]'j.isLt).1 (fans[j.val]'j.isLt).2 →
      False := by
    intro i j u w hij _huw hSegIJ hτi hτj
    let b₁ := (fans[i.val]'i.isLt).1
    let b₂ := (fans[j.val]'j.isLt).1
    let A := proj_lin u
    let B := proj_lin w
    let C₁ := proj_lin b₁
    let C₂ := proj_lin b₂
    have hdet1_3d : 0 < target_sgn * det3Vec (u - b₁) ξ_T (w - b₁) :=
      ((hFanPkg i).1.2.2.2.2.2.2.2.2.1 (b₁, u, w) hτi).2.2.2.2.2
    have hdet2_3d : 0 < target_sgn * det3Vec (u - b₂) ξ_T (w - b₂) :=
      ((hFanPkg j).1.2.2.2.2.2.2.2.2.1 (b₂, u, w) hτj).2.2.2.2.2
    let D₁ := det2D (B - A) (C₁ - A)
    let D₂ := det2D (B - A) (C₂ - A)
    have hD1_pos : 0 < D₁ := by
      rw [hdet_eq, map_sub, map_sub] at hdet1_3d
      have hpos : 0 < det2D (A - C₁) (B - C₁) :=
        pos_of_mul_pos_right hdet1_3d hκ_pos.le
      have hEq : det2D (A - C₁) (B - C₁) = D₁ := by
        dsimp only [D₁, det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rwa [← hEq]
    have hD2_pos : 0 < D₂ := by
      rw [hdet_eq, map_sub, map_sub] at hdet2_3d
      have hpos : 0 < det2D (A - C₂) (B - C₂) :=
        pos_of_mul_pos_right hdet2_3d hκ_pos.le
      have hEq : det2D (A - C₂) (B - C₂) = D₂ := by
        dsimp only [D₂, det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rwa [← hEq]
    let N : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
    let S_N : ℝ := (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2
    have hSN_pos : 0 < S_N := by
      by_contra hle
      have h1 : B.1 - A.1 = 0 := by nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)]
      have h2 : B.2 - A.2 = 0 := by nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)]
      have hD1_0 : D₁ = 0 := by
        dsimp only [D₁, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, h1, h2, zero_mul, sub_self]
      linarith
    have hden1_pos : 0 < 8 * (S_N + |det2D N (C₁ - A)| + 1) := by
      positivity [abs_nonneg (det2D N (C₁ - A))]
    have hden2_pos : 0 < 8 * (S_N + |det2D N (C₂ - A)| + 1) := by
      positivity [abs_nonneg (det2D N (C₂ - A))]
    let η : ℝ := min (D₁ / (8 * (S_N + |det2D N (C₁ - A)| + 1)))
      (D₂ / (8 * (S_N + |det2D N (C₂ - A)| + 1)))
    have hη_pos : 0 < η := lt_min (div_pos hD1_pos hden1_pos) (div_pos hD2_pos hden2_pos)
    let p_η : ℝ × ℝ := (1 / 2 : ℝ) • (A + B) + η • N
    have hInHull2D : ∀ (C : ℝ × ℝ),
        let D_c := det2D (B - A) (C - A)
        0 < D_c →
        η ≤ D_c / (8 * (S_N + |det2D N (C - A)| + 1)) →
        p_η ∈ triHull2D (C, A, B) := by
      intro C D_c hDc_pos hη_le
      have hDc_ne : D_c ≠ 0 := ne_of_gt hDc_pos
      have hden_pos : 0 < 8 * (S_N + |det2D N (C - A)| + 1) := by
        positivity [abs_nonneg (det2D N (C - A))]
      have hη_bound : η * (8 * (S_N + |det2D N (C - A)| + 1)) ≤ D_c :=
        (le_div_iff₀ hden_pos).mp hη_le
      let w_C : ℝ := η * S_N / D_c
      let w_B : ℝ := 1 / 2 + η * det2D N (C - A) / D_c
      let w_A : ℝ := 1 - w_C - w_B
      have hwC_nn : 0 ≤ w_C := div_nonneg (mul_nonneg hη_pos.le hSN_pos.le) hDc_pos.le
      have hwC_le : w_C ≤ 1 / 8 := by
        dsimp only [w_C]
        rw [div_le_iff₀ hDc_pos]
        have h1 : η * S_N ≤ η * (S_N + |det2D N (C - A)| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (det2D N (C - A))]) hη_pos.le
        linarith
      have hAbs_le : |η * det2D N (C - A) / D_c| ≤ 1 / 8 := by
        rw [abs_div, abs_mul, abs_of_pos hη_pos, abs_of_pos hDc_pos, div_le_iff₀ hDc_pos]
        have h1 : η * |det2D N (C - A)| ≤ η * (S_N + |det2D N (C - A)| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
        linarith
      rcases abs_le.mp hAbs_le with ⟨hB_lo, hB_hi⟩
      have hwB_nn : 0 ≤ w_B := by dsimp only [w_B]; linarith
      have hwA_nn : 0 ≤ w_A := by dsimp only [w_A, w_B]; linarith
      have hCombEq : w_C • C + w_A • A + w_B • B = p_η := by
        dsimp only [w_A, w_B, w_C, p_η]
        ext <;>
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          field_simp [hDc_ne] <;>
          dsimp only [D_c, S_N, N, det2D] <;>
          simp only [Prod.fst_sub, Prod.snd_sub] <;>
          ring
      let wts : Fin 3 → ℝ := ![w_C, w_A, w_B]
      let pts : Fin 3 → ℝ × ℝ := ![C, A, B]
      have hSum1 : ∑ r : Fin 3, wts r = 1 := by
        rw [Fin.sum_univ_three]
        change w_C + w_A + w_B = 1
        dsimp only [w_A]; ring
      have hSumPts : ∑ r : Fin 3, wts r • pts r = p_η := by
        rw [Fin.sum_univ_three]
        exact hCombEq
      rw [← hSumPts]
      refine (convex_convexHull ℝ ({C, A, B} : Set (ℝ × ℝ))).sum_mem
        (fun r _ => by fin_cases r <;> assumption) hSum1 ?_
      intro r _
      fin_cases r
      · exact subset_convexHull ℝ _ (Or.inl rfl)
      · exact subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      · exact subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
    have hp1 : p_η ∈ proj_lin '' annTriSet (b₁, u, w) := by
      have hImg : proj_lin '' annTriSet (b₁, u, w) = triHull2D (C₁, A, B) := by
        dsimp only [annTriSet, triHull2D, C₁, A, B]
        rw [LinearMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq,
          Set.image_singleton]
      rw [hImg]
      exact hInHull2D C₁ hD1_pos (min_le_left _ _)
    have hp2 : p_η ∈ proj_lin '' annTriSet (b₂, u, w) := by
      have hImg : proj_lin '' annTriSet (b₂, u, w) = triHull2D (C₂, A, B) := by
        dsimp only [annTriSet, triHull2D, C₂, A, B]
        rw [LinearMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq,
          Set.image_singleton]
      rw [hImg]
      exact hInHull2D C₂ hD2_pos (min_le_right _ _)
    rcases hp1 with ⟨y₁, hy₁_τ, hy₁_proj⟩
    rcases hp2 with ⟨y₂, hy₂_τ, hy₂_proj⟩
    have hy₁_P : y₁ ∈ P_of i := ⟨(b₁, u, w), hτi, hy₁_τ⟩
    have hy₂_P : y₂ ∈ P_of j := ⟨(b₂, u, w), hτj, hy₂_τ⟩
    have hy_eq : y₁ = y₂ :=
      hInj_ST ((hFanPkg i).2.1 hy₁_P) ((hFanPkg j).2.1 hy₂_P) (hy₁_proj.trans hy₂_proj.symm)
    have hy₁_seg : y₁ ∈ segment ℝ u w := hSegIJ ▸ ⟨hy₁_P, hy_eq ▸ hy₂_P⟩
    rw [segment_eq_image] at hy₁_seg
    rcases hy₁_seg with ⟨θ, _, rfl⟩
    have hp_seg : p_η = (1 - θ) • A + θ • B := by
      rw [← hy₁_proj, map_add, map_smul, map_smul]
    have hDet0 : det2D (B - A) (p_η - A) = 0 := by
      rw [hp_seg]
      dsimp only [det2D]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hDetPos : det2D (B - A) (p_η - A) = η * S_N := by
      dsimp only [p_η, N, S_N, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    nlinarith

  
  have hTris_nodup : tris_T.Nodup := by
    dsimp only [tris_T]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hf
      change fans[idx.val]'idx.isLt = f at hidx_eq
      rw [← hidx_eq]
      exact (hFanPkg idx).1.2.2.2.2.2.2.1
    · refine hFans_nodup.pairwise_of_forall_ne fun f₁ hf₁ f₂ hf₂ hne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro τ hτ1 hτ2
      obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp hf₁
      obtain ⟨j, hj_eq⟩ := List.mem_iff_get.mp hf₂
      change fans[i.val]'i.isLt = f₁ at hi_eq
      change fans[j.val]'j.isLt = f₂ at hj_eq
      have hτ1_b : τ.1 = f₁.1 := by
        rw [← hi_eq] at hτ1 ⊢; exact ((hFanPkg i).1.2.2.2.2.2.2.2.2.1 τ hτ1).2.1
      have hτ2_b : τ.1 = f₂.1 := by
        rw [← hj_eq] at hτ2 ⊢; exact ((hFanPkg j).1.2.2.2.2.2.2.2.2.1 τ hτ2).2.1
      have hf_eq : f₁ = f₂ :=
        List.inj_on_of_nodup_map hFansFst_nodup hf₁ hf₂ (hτ1_b.symm.trans hτ2_b)
      exact hne hf_eq

  
  have hFanDirEdgeCases : ∀ (idx : Fin fans.length) (e : R3 × R3),
      let f := fans[idx.val]'idx.isLt
      e ∈ annDirEdges (pullbackStarTris f.1 f.2) →
      (∃ q ∈ f.2, e = (f.1, q) ∨ e = (q, f.1)) ∨
      (∃ k : Fin f.2.length,
        e = (f.2[k.val]'k.isLt,
          f.2[(k.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) := by
    intro idx e f he
    dsimp only [annDirEdges, pullbackStarTris] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨τ, hτ, he_τ⟩
    rw [List.mem_map] at hτ
    rcases hτ with ⟨k, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_τ
    rcases he_τ with rfl | rfl | rfl
    · exact Or.inl ⟨_, List.getElem_mem _, Or.inl rfl⟩
    · exact Or.inr ⟨k, rfl⟩
    · exact Or.inl ⟨_, List.getElem_mem _, Or.inr rfl⟩

  have hEqEdgesGlobal : annDirEdges tris_T =
      fans.flatMap (fun f => annDirEdges (pullbackStarTris f.1 f.2)) := by
    have hAux : ∀ L : List (R3 × List R3),
        annDirEdges (L.flatMap (fun f => pullbackStarTris f.1 f.2)) =
          L.flatMap (fun f => annDirEdges (pullbackStarTris f.1 f.2)) := by
      intro L
      induction L with
      | nil => rfl
      | cons hd tl ih =>
          dsimp only [annDirEdges] at ih ⊢
          rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, ih]
    exact hAux fans

  
  have hDirEdges_nodup : (annDirEdges tris_T).Nodup := by
    rw [hEqEdgesGlobal, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hf
      change fans[idx.val]'idx.isLt = f at hidx_eq
      rw [← hidx_eq]
      exact (hFanPkg idx).1.2.2.2.2.2.2.2.1
    · refine hFans_nodup.pairwise_of_forall_ne fun f₁ hf₁ f₂ hf₂ hne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro e he1 he2
      obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp hf₁
      obtain ⟨j, hj_eq⟩ := List.mem_iff_get.mp hf₂
      change fans[i.val]'i.isLt = f₁ at hi_eq
      change fans[j.val]'j.isLt = f₂ at hj_eq
      have hij : i ≠ j := fun h => hne (hi_eq.symm.trans (h ▸ hj_eq))
      subst hi_eq hj_eq
      let fi := fans[i.val]'i.isLt
      let fj := fans[j.val]'j.isLt
      have hbi_int : fi.1 ∈ interior Δ_T := (hFanPkg i).1.2.2.2.1
      have hbj_int : fj.1 ∈ interior Δ_T := (hFanPkg j).1.2.2.2.1
      have hQi_not : ∀ q ∈ fi.2, q ∉ interior Δ_T := fun q hq => ((hFanPkg i).1.2.2.2.2.1 q hq).2
      have hQj_not : ∀ q ∈ fj.2, q ∉ interior Δ_T := fun q hq => ((hFanPkg j).1.2.2.2.2.1 q hq).2
      rcases hFanDirEdgeCases i e he1 with ⟨q₁, hq₁, hSp1⟩ | ⟨k_i, hRim1⟩
      · rcases hFanDirEdgeCases j e he2 with ⟨q₂, hq₂, hSp2⟩ | ⟨k_j, hRim2⟩
        · rcases hSp1 with rfl | rfl <;> rcases hSp2 with hEq | hEq
          · exact hij (hApexInj (Prod.mk.inj hEq).1)
          · exact hQj_not q₂ hq₂ ((Prod.mk.inj hEq).1 ▸ hbi_int)
          · exact hQi_not q₁ hq₁ ((Prod.mk.inj hEq).1 ▸ hbj_int)
          · exact hij (hApexInj (Prod.mk.inj hEq).2)
        · rcases hSp1 with rfl | rfl
          · exact hQj_not _ (List.getElem_mem _) ((Prod.mk.inj hRim2).1 ▸ hbi_int)
          · exact hQj_not _ (List.getElem_mem _) ((Prod.mk.inj hRim2).2 ▸ hbi_int)
      · rcases hFanDirEdgeCases j e he2 with ⟨q₂, hq₂, hSp2⟩ | ⟨k_j, hRim2⟩
        · rcases hSp2 with hEq | hEq
          · rw [hRim1] at hEq
            exact hQi_not _ (List.getElem_mem _) ((Prod.mk.inj hEq).1.symm ▸ hbj_int)
          · rw [hRim1] at hEq
            exact hQi_not _ (List.getElem_mem _) ((Prod.mk.inj hEq).2.symm ▸ hbj_int)
        · let u := fi.2[k_i.val]'k_i.isLt
          let w := fi.2[(k_i.val + 1) % fi.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_i.isLt))
          have huw_ne : u ≠ w := hRimNe fi.2 (hFanPkg i).1.1 (hFanPkg i).1.2.1 k_i
          have he_uw : e = (u, w) := hRim1
          have hRim2' : (u, w) = (fj.2[k_j.val]'k_j.isLt,
              fj.2[(k_j.val + 1) % fj.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_j.isLt))) :=
            he_uw.symm.trans hRim2
          have hu_ij : u ∈ P_of i ∩ P_of j :=
            ⟨((hFanPkg i).1.2.2.2.2.1 u (List.getElem_mem _)).1,
             (Prod.mk.inj hRim2').1 ▸ ((hFanPkg j).1.2.2.2.2.1 _ (List.getElem_mem _)).1⟩
          have hw_ij : w ∈ P_of i ∩ P_of j :=
            ⟨((hFanPkg i).1.2.2.2.2.1 w (List.getElem_mem _)).1,
             (Prod.mk.inj hRim2').2 ▸ ((hFanPkg j).1.2.2.2.2.1 _ (List.getElem_mem _)).1⟩
          rcases hTrichotomy i j hij with hE | ⟨q, _, _, hSing⟩ | ⟨k₁, k₂, hu1_ne, _, hSeg, _⟩
          · rw [hE] at hu_ij; exact hu_ij
          · rw [hSing] at hu_ij hw_ij
            exact huw_ne ((Set.mem_singleton_iff.mp hu_ij).trans
              (Set.mem_singleton_iff.mp hw_ij).symm)
          · let u₁ := fi.2[k₁.val]'k₁.isLt
            let w₁ := fi.2[(k₁.val + 1) % fi.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))
            have hτ1_mem : (fi.1, u₁, w₁) ∈ pullbackStarTris fi.1 fi.2 :=
              List.mem_map.mpr ⟨k₁, List.mem_finRange k₁, rfl⟩
            have hSubτ1 : segment ℝ u₁ w₁ ⊆ annTriSet (fi.1, u₁, w₁) := by
              dsimp only [annTriSet]
              rw [← convexHull_pair]
              exact convexHull_mono (fun x hx => Or.inr hx)
            have hu_v : u ∈ ({u₁, w₁} : Set R3) :=
              hVertIso i u (List.getElem_mem _) (fi.1, u₁, w₁) hτ1_mem (hSubτ1 (hSeg ▸ hu_ij))
            have hw_v : w ∈ ({u₁, w₁} : Set R3) :=
              hVertIso i w (List.getElem_mem _) (fi.1, u₁, w₁) hτ1_mem (hSubτ1 (hSeg ▸ hw_ij))
            have hPairEq : ({u₁, w₁} : Set R3) = {u, w} := by
              rcases hu_v with h1 | h1 <;> rcases hw_v with h2 | h2
              · exact False.elim (huw_ne (h1.trans h2.symm))
              · have e1 : u = u₁ := h1; have e2 : w = w₁ := h2; rw [e1, e2]
              · have e1 : u = w₁ := h1; have e2 : w = u₁ := h2; rw [e1, e2, Set.pair_comm]
              · exact False.elim (huw_ne (h1.trans h2.symm))
            have hSeg_uw : P_of i ∩ P_of j = segment ℝ u w := by
              rw [hSeg]
              change segment ℝ u₁ w₁ = segment ℝ u w
              rw [← convexHull_pair, ← convexHull_pair, hPairEq]
            have hτi_uw : (fi.1, u, w) ∈ pullbackStarTris fi.1 fi.2 :=
              List.mem_map.mpr ⟨k_i, List.mem_finRange k_i, rfl⟩
            have hτj_uw : (fj.1, u, w) ∈ pullbackStarTris fj.1 fj.2 := by
              refine List.mem_map.mpr ⟨k_j, List.mem_finRange k_j, ?_⟩
              rw [← (Prod.mk.inj hRim2').1, ← (Prod.mk.inj hRim2').2]
            exact hNoSameRimDir i j u w hij huw_ne hSeg_uw hτi_uw hτj_uw

  
  have hConforming : ∀ τ₁ ∈ tris_T, ∀ τ₂ ∈ tris_T,
      annTriSet τ₁ ∩ annTriSet τ₂ =
        convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) := by
    intro τ₁ hτ₁ τ₂ hτ₂
    dsimp only [tris_T] at hτ₁ hτ₂
    rcases List.mem_flatMap.mp hτ₁ with ⟨f₁, hf₁, hτ₁_f⟩
    rcases List.mem_flatMap.mp hτ₂ with ⟨f₂, hf₂, hτ₂_f⟩
    obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp hf₁
    obtain ⟨j, hj_eq⟩ := List.mem_iff_get.mp hf₂
    change fans[i.val]'i.isLt = f₁ at hi_eq
    change fans[j.val]'j.isLt = f₂ at hj_eq
    subst hi_eq hj_eq
    by_cases hij : i = j
    · subst hij
      exact (hFanPkg i).1.2.2.2.2.2.2.2.2.2.1 τ₁ hτ₁_f τ₂ hτ₂_f
    · apply Set.Subset.antisymm
      · intro y ⟨hy1, hy2⟩
        let fi := fans[i.val]'i.isLt
        let fj := fans[j.val]'j.isLt
        have hy_ij : y ∈ P_of i ∩ P_of j := ⟨⟨τ₁, hτ₁_f, hy1⟩, ⟨τ₂, hτ₂_f, hy2⟩⟩
        rcases hTrichotomy i j hij with hE | ⟨q, hq_i, hq_j, hSing⟩ |
          ⟨k₁, k₂, hu1_ne, _, hSeg, hPair⟩
        · rw [hE] at hy_ij; exact False.elim hy_ij
        · rw [hSing] at hy_ij
          have hyq : y = q := Set.mem_singleton_iff.mp hy_ij
          subst hyq
          have h1 : y ∈ ({τ₁.2.1, τ₁.2.2} : Set R3) := hVertIso i y hq_i τ₁ hτ₁_f hy1
          have h2 : y ∈ ({τ₂.2.1, τ₂.2.2} : Set R3) := hVertIso j y hq_j τ₂ hτ₂_f hy2
          exact subset_convexHull ℝ _ ⟨Or.inr h1, Or.inr h2⟩
        · let u₁ := fi.2[k₁.val]'k₁.isLt
          let w₁ := fi.2[(k₁.val + 1) % fi.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))
          let u₂ := fj.2[k₂.val]'k₂.isLt
          let w₂ := fj.2[(k₂.val + 1) % fj.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))
          have hτi_star : (fi.1, u₁, w₁) ∈ pullbackStarTris fi.1 fi.2 :=
            List.mem_map.mpr ⟨k₁, List.mem_finRange k₁, rfl⟩
          have hτj_star : (fj.1, u₂, w₂) ∈ pullbackStarTris fj.1 fj.2 :=
            List.mem_map.mpr ⟨k₂, List.mem_finRange k₂, rfl⟩
          have hy_seg1 : y ∈ segment ℝ u₁ w₁ := hSeg ▸ hy_ij
          have hy_seg2 : y ∈ segment ℝ u₂ w₂ := by
            rw [← convexHull_pair, ← hPair, convexHull_pair]
            exact hy_seg1
          have hSub_i : segment ℝ u₁ w₁ ⊆ annTriSet (fi.1, u₁, w₁) := by
            dsimp only [annTriSet]; rw [← convexHull_pair]
            exact convexHull_mono (fun x hx => Or.inr hx)
          have hSub_j : segment ℝ u₂ w₂ ⊆ annTriSet (fj.1, u₂, w₂) := by
            dsimp only [annTriSet]; rw [← convexHull_pair]
            exact convexHull_mono (fun x hx => Or.inr hx)
          
          have hy_inter_i : y ∈ convexHull ℝ
              (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {fi.1, u₁, w₁}) := by
            rw [← (hFanPkg i).1.2.2.2.2.2.2.2.2.2.1 τ₁ hτ₁_f (fi.1, u₁, w₁) hτi_star]
            exact ⟨hy1, hSub_i hy_seg1⟩
          have hNotCol_i : ¬ Collinear ℝ ({fi.1, u₁, w₁} : Set R3) :=
            ((hFanPkg i).1.2.2.2.2.2.2.2.2.1 (fi.1, u₁, w₁) hτi_star).1
          let A₁ : Set R3 := ({τ₁.2.1, τ₁.2.2} : Set R3) ∩ {u₁, w₁}
          have hy_A1 : y ∈ convexHull ℝ A₁ := by
            have hy_diff := hApexElim fi.1 u₁ w₁
              (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {fi.1, u₁, w₁})
              hNotCol_i (fun _ hx => hx.2) y ⟨hy_seg1, hy_inter_i⟩
            refine convexHull_mono ?_ hy_diff
            intro x ⟨⟨hx_t1, hx_s1⟩, hxb⟩
            refine ⟨?_, ?_⟩
            · rcases hx_t1 with h1 | h2
              · rw [((hFanPkg i).1.2.2.2.2.2.2.2.2.1 τ₁ hτ₁_f).2.1] at h1
                exact False.elim (hxb h1)
              · exact h2
            · rcases hx_s1 with h1 | h2
              · exact False.elim (hxb h1)
              · exact h2
          
          have hy_inter_j : y ∈ convexHull ℝ
              (({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ {fj.1, u₂, w₂}) := by
            rw [← (hFanPkg j).1.2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂_f (fj.1, u₂, w₂) hτj_star]
            exact ⟨hy2, hSub_j hy_seg2⟩
          have hNotCol_j : ¬ Collinear ℝ ({fj.1, u₂, w₂} : Set R3) :=
            ((hFanPkg j).1.2.2.2.2.2.2.2.2.1 (fj.1, u₂, w₂) hτj_star).1
          let A₂ : Set R3 := ({τ₂.2.1, τ₂.2.2} : Set R3) ∩ {u₁, w₁}
          have hy_A2 : y ∈ convexHull ℝ A₂ := by
            have hy_diff := hApexElim fj.1 u₂ w₂
              (({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ {fj.1, u₂, w₂})
              hNotCol_j (fun _ hx => hx.2) y ⟨hy_seg2, hy_inter_j⟩
            refine convexHull_mono ?_ hy_diff
            intro x ⟨⟨hx_t2, hx_s2⟩, hxb⟩
            refine ⟨?_, ?_⟩
            · rcases hx_t2 with h1 | h2
              · rw [((hFanPkg j).1.2.2.2.2.2.2.2.2.1 τ₂ hτ₂_f).2.1] at h1
                exact False.elim (hxb h1)
              · exact h2
            · rcases hx_s2 with h1 | h2
              · exact False.elim (hxb h1)
              · rwa [hPair]
          have hy_A12 : y ∈ convexHull ℝ (A₁ ∩ A₂) :=
            hPairSubInter u₁ w₁ A₁ A₂ hu1_ne (fun _ hx => hx.2) (fun _ hx => hx.2)
              ⟨hy_A1, hy_A2⟩
          exact convexHull_mono (by intro _ ⟨hx1, hx2⟩; exact ⟨Or.inr hx1.1, Or.inr hx2.1⟩) hy_A12
      · refine Set.subset_inter ?_ ?_
        · exact convexHull_mono Set.inter_subset_left
        · exact convexHull_mono Set.inter_subset_right

  
  have hSpokeCancels : ∀ (idx : Fin fans.length) (q : R3),
      let f := fans[idx.val]'idx.isLt
      q ∈ f.2 →
      (f.1, q) ∈ annDirEdges tris_T ∧ (q, f.1) ∈ annDirEdges tris_T := by
    intro idx q f hq
    have h3 : 3 ≤ f.2.length := (hFanPkg idx).1.1
    obtain ⟨m, hm_eq⟩ := List.mem_iff_get.mp hq
    change f.2[m.val]'m.isLt = q at hm_eq
    have hf_mem : f ∈ fans := List.getElem_mem _
    refine ⟨?_, ?_⟩
    · dsimp only [annDirEdges, tris_T]
      rw [List.mem_flatMap]
      refine ⟨(f.1, f.2[m.val]'m.isLt,
        f.2[(m.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))), ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨f, hf_mem, List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩⟩
      · rw [hm_eq]; exact List.mem_cons_self
    · let mp_val := (m.val + f.2.length - 1) % f.2.length
      have hmp_lt : mp_val < f.2.length := Nat.mod_lt _ (by omega)
      have hsucc_mod : (mp_val + 1) % f.2.length = m.val := by
        have hmLt := m.isLt
        by_cases hm0 : m.val = 0
        · have hmp : mp_val = f.2.length - 1 := by
            dsimp only [mp_val]; rw [hm0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [hmp, hm0, Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have hmp : mp_val = m.val - 1 := by
            dsimp only [mp_val]
            have h1 : m.val + f.2.length - 1 = (m.val - 1) + f.2.length := by omega
            rw [h1, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmp, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hmLt]
      dsimp only [annDirEdges, tris_T]
      rw [List.mem_flatMap]
      refine ⟨(f.1, f.2[mp_val]'hmp_lt,
        f.2[(mp_val + 1) % f.2.length]'(Nat.mod_lt _ (by omega))), ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨f, hf_mem,
          List.mem_map.mpr ⟨⟨mp_val, hmp_lt⟩, List.mem_finRange _, rfl⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; right
        have hGet : f.2[(mp_val + 1) % f.2.length]'(Nat.mod_lt _ (by omega)) =
            f.2[m.val]'m.isLt :=
          congr_arg f.2.get (Fin.ext hsucc_mod)
        rw [hGet, hm_eq]

  
  have hCompTri2D : ∀ τ : AnnTri3, IsCompact (proj_lin '' annTriSet τ) := by
    intro τ
    let Δ₂ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
    have hClosed_Δ₂ : IsClosed Δ₂ :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    have hComp_Δ₂ : IsCompact Δ₂ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset hClosed_Δ₂
        (fun p hp => ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩,
          ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩)
    let φ : ℝ × ℝ → R3 := fun p =>
      p.1 • τ.1 + p.2 • τ.2.1 + (1 - p.1 - p.2) • τ.2.2
    have hCont_φ : Continuous φ :=
      ((continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const)).add
        (((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const)
    have hConv_img : Convex ℝ (φ '' Δ₂) := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ α β hα hβ hαβ
      refine ⟨α • p + β • q, ⟨by dsimp; nlinarith [hp.1, hq.1],
        by dsimp; nlinarith [hp.2.1, hq.2.1], ?_⟩, ?_⟩
      · show (α • p + β • q).1 + (α • p + β • q).2 ≤ 1
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        nlinarith [hp.2.2, hq.2.2]
      · dsimp only [φ]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have h1 : 1 - (α * p.1 + β * q.1) - (α * p.2 + β * q.2) =
            α * (1 - p.1 - p.2) + β * (1 - q.1 - q.2) := by linear_combination -hαβ
        rw [h1]
        module
    have hEq_τ : annTriSet τ = φ '' Δ₂ := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ hConv_img
        rintro x (rfl | rfl | hx3)
        · refine ⟨(1, 0), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
          dsimp only [φ]; module
        · refine ⟨(0, 1), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
          dsimp only [φ]; module
        · have hx_eq : x = τ.2.2 := hx3; subst x
          refine ⟨(0, 0), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
          dsimp only [φ]; module
      · rintro _ ⟨p, hp, rfl⟩
        let wts : Fin 3 → ℝ := ![p.1, p.2, 1 - p.1 - p.2]
        let pts : Fin 3 → R3 := ![τ.1, τ.2.1, τ.2.2]
        have hw3 : 0 ≤ 1 - p.1 - p.2 := by linarith [hp.2.2]
        have hSum1 : ∑ r : Fin 3, wts r = 1 := by
          rw [Fin.sum_univ_three]; change p.1 + p.2 + (1 - p.1 - p.2) = 1; ring
        have hSumPts : ∑ r : Fin 3, wts r • pts r = φ p := by
          rw [Fin.sum_univ_three]
          change p.1 • τ.1 + p.2 • τ.2.1 + (1 - p.1 - p.2) • τ.2.2 = φ p
          rfl
        rw [← hSumPts]
        refine (convex_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)).sum_mem
          (fun r _ => by fin_cases r; exact hp.1; exact hp.2.1; exact hw3) hSum1 ?_
        intro r _
        fin_cases r
        · exact subset_convexHull ℝ _ (Or.inl rfl)
        · exact subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
        · exact subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
    rw [hEq_τ]
    exact (hComp_Δ₂.image hCont_φ).image proj_lin.continuous_of_finiteDimensional

  have hCompP2D : ∀ idx : Fin fans.length, IsCompact (proj_lin '' P_of idx) := by
    intro idx
    let f := fans[idx.val]'idx.isLt
    have hEq : proj_lin '' P_of idx =
        ⋃ τ ∈ pullbackStarTris f.1 f.2, proj_lin '' annTriSet τ := by
      ext p
      simp only [P_of, annSurfCarrier, Set.mem_image, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨y, ⟨τ, hτ, hyτ⟩, rfl⟩; exact ⟨τ, hτ, y, hyτ, rfl⟩
      · rintro ⟨τ, hτ, y, hyτ, rfl⟩; exact ⟨y, ⟨τ, hτ, hyτ⟩, rfl⟩
    rw [hEq]
    exact (pullbackStarTris f.1 f.2).finite_toSet.isCompact_biUnion fun τ _ => hCompTri2D τ

  
  have hIntRimCore : ∀ (idx : Fin fans.length)
      (k : Fin (fans[idx.val]'idx.isLt).2.length),
      let f := fans[idx.val]'idx.isLt
      let q₁ := f.2[k.val]'k.isLt
      let q₂ := f.2[(k.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      (1 / 2 : ℝ) • (q₁ + q₂) ∈ interior Δ_T →
      (∃ idx' : Fin fans.length, idx' ≠ idx ∧ q₁ ∈ P_of idx' ∧ q₂ ∈ P_of idx') ∧
      (q₂, q₁) ∈ annDirEdges tris_T := by
    intro idx k f q₁ q₂ hMidInt
    have h3 : 3 ≤ f.2.length := (hFanPkg idx).1.1
    have hNod : f.2.Nodup := (hFanPkg idx).1.2.1
    have hq_ne : q₁ ≠ q₂ := hRimNe f.2 h3 hNod k
    let mid : R3 := (1 / 2 : ℝ) • (q₁ + q₂)
    have hq₁_P : q₁ ∈ P_of idx := ((hFanPkg idx).1.2.2.2.2.1 q₁ (List.getElem_mem _)).1
    have hq₂_P : q₂ ∈ P_of idx := ((hFanPkg idx).1.2.2.2.2.1 q₂ (List.getElem_mem _)).1
    have hmid_P : mid ∈ P_of idx := by
      dsimp only [mid]; rw [smul_add]
      exact (hFanPkg idx).2.2.2 hq₁_P hq₂_P (by norm_num) (by norm_num) (by norm_num)
    have hmid_ST_int : mid ∈ S_T ∩ interior Δ_T := ⟨(hFanPkg idx).2.1 hmid_P, hMidInt⟩
    
    let τ_of : Fin f.2.length → AnnTri3 := fun j =>
      (f.1, f.2[j.val]'j.isLt,
        f.2[(j.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
    have hτ_mem_f : ∀ j : Fin f.2.length, τ_of j ∈ pullbackStarTris f.1 f.2 :=
      fun j => List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have hmid_not_other : ∀ k' : Fin f.2.length, k' ≠ k → mid ∉ annTriSet (τ_of k') := by
      intro k' hk' hmid_k'
      let q'₁ := f.2[k'.val]'k'.isLt
      let q'₂ := f.2[(k'.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k'.isLt))
      have hmid_seg : mid ∈ segment ℝ q₁ q₂ := by
        rw [segment_eq_image]
        refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp only [mid]; module
      have hSub_k : segment ℝ q₁ q₂ ⊆ annTriSet (τ_of k) := by
        dsimp only [annTriSet, τ_of]; rw [← convexHull_pair]
        exact convexHull_mono (fun x hx => Or.inr hx)
      have hmid_inter : mid ∈ convexHull ℝ
          (({(τ_of k').1, (τ_of k').2.1, (τ_of k').2.2} : Set R3) ∩ {f.1, q₁, q₂}) := by
        rw [← (hFanPkg idx).1.2.2.2.2.2.2.2.2.2.1 (τ_of k') (hτ_mem_f k') (τ_of k) (hτ_mem_f k)]
        exact ⟨hmid_k', hSub_k hmid_seg⟩
      have hNotCol_k : ¬ Collinear ℝ ({f.1, q₁, q₂} : Set R3) :=
        ((hFanPkg idx).1.2.2.2.2.2.2.2.2.1 (τ_of k) (hτ_mem_f k)).1
      let S_cap : Set R3 := ({q'₁, q'₂} : Set R3) ∩ {q₁, q₂}
      have hmid_Scap : mid ∈ convexHull ℝ S_cap := by
        have hdiff := hApexElim f.1 q₁ q₂
          (({(τ_of k').1, (τ_of k').2.1, (τ_of k').2.2} : Set R3) ∩ {f.1, q₁, q₂})
          hNotCol_k (fun _ hx => hx.2) mid ⟨hmid_seg, hmid_inter⟩
        refine convexHull_mono ?_ hdiff
        intro x ⟨⟨hx1, hx2⟩, hxb⟩
        refine ⟨?_, ?_⟩
        · rcases hx1 with h1 | h2
          · exact False.elim (hxb h1)
          · exact h2
        · rcases hx2 with h1 | h2
          · exact False.elim (hxb h1)
          · exact h2
      have hNotBoth : ¬ (q₁ ∈ S_cap ∧ q₂ ∈ S_cap) := by
        rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
        have hInjGet := List.nodup_iff_injective_get.mp hNod
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exact hq_ne (h1a.trans h2a.symm)
        · exact hk' (hInjGet h1a).symm
        · have hk_eq : k = ⟨(k'.val + 1) % f.2.length,
              Nat.mod_lt _ (Nat.zero_lt_of_lt k'.isLt)⟩ := hInjGet h1b
          have hk'_eq : k' = ⟨(k.val + 1) % f.2.length,
              Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ := hInjGet h2a.symm
          have hm1 : k.val = (k'.val + 1) % f.2.length := Fin.mk.inj hk_eq
          have hm2 : k'.val = (k.val + 1) % f.2.length := Fin.mk.inj hk'_eq
          have hkLt := k.isLt; have hk'Lt := k'.isLt
          by_cases c1 : k'.val + 1 = f.2.length <;> by_cases c2 : k.val + 1 = f.2.length
          · omega
          · rw [c1, Nat.mod_self] at hm1
            rw [Nat.mod_eq_of_lt (by omega)] at hm2
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hm1
            rw [c2, Nat.mod_self] at hm2
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hm1
            rw [Nat.mod_eq_of_lt (by omega)] at hm2
            omega
        · exact hq_ne (h1b.trans h2b.symm)
      by_cases h1 : q₁ ∈ S_cap
      · have h2 : q₂ ∉ S_cap := fun h2 => hNotBoth ⟨h1, h2⟩
        have hSub : S_cap ⊆ {q₁} := by
          intro x hx
          rcases hx.2 with rfl | hxq2
          · exact Set.mem_singleton_iff.mpr rfl
          · exact False.elim (h2 (hxq2 ▸ hx))
        have hmid_q1 : mid ∈ ({q₁} : Set R3) := by
          rw [← convexHull_singleton (𝕜 := ℝ)]
          exact convexHull_mono hSub hmid_Scap
        have hEq : (1 / 2 : ℝ) • (q₂ - q₁) = 0 := by
          have hm : (1 / 2 : ℝ) • (q₁ + q₂) = q₁ := Set.mem_singleton_iff.mp hmid_q1
          calc (1 / 2 : ℝ) • (q₂ - q₁) = (1 / 2 : ℝ) • (q₁ + q₂) - q₁ := by module
            _ = 0 := sub_eq_zero.mpr hm
        rcases smul_eq_zero.mp hEq with hnum | hvec
        · norm_num at hnum
        · exact hq_ne (sub_eq_zero.mp hvec).symm
      · have hSub : S_cap ⊆ {q₂} := by
          intro x hx
          rcases hx.2 with rfl | hxq2
          · exact False.elim (h1 hx)
          · exact hxq2
        have hmid_q2 : mid ∈ ({q₂} : Set R3) := by
          rw [← convexHull_singleton (𝕜 := ℝ)]
          exact convexHull_mono hSub hmid_Scap
        have hEq : (1 / 2 : ℝ) • (q₁ - q₂) = 0 := by
          have hm : (1 / 2 : ℝ) • (q₁ + q₂) = q₂ := Set.mem_singleton_iff.mp hmid_q2
          calc (1 / 2 : ℝ) • (q₁ - q₂) = (1 / 2 : ℝ) • (q₁ + q₂) - q₂ := by module
            _ = 0 := sub_eq_zero.mpr hm
        rcases smul_eq_zero.mp hEq with hnum | hvec
        · norm_num at hnum
        · exact hq_ne (sub_eq_zero.mp hvec)
    
    let M : ℝ × ℝ := proj_lin mid
    let A : ℝ × ℝ := proj_lin q₁
    let B : ℝ × ℝ := proj_lin q₂
    let C : ℝ × ℝ := proj_lin f.1
    let K_other : Set (ℝ × ℝ) :=
      ⋃ k' ∈ (Finset.univ : Finset (Fin f.2.length)).erase k, proj_lin '' annTriSet (τ_of k')
    have hComp_other : IsCompact K_other :=
      ((Finset.univ : Finset (Fin f.2.length)).erase k).isCompact_biUnion
        fun k' _ => hCompTri2D (τ_of k')
    have hM_not_other : M ∉ K_other := by
      simp only [K_other, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      rintro ⟨k', hk', y, hy_k', hy_proj⟩
      have hy_P : y ∈ P_of idx := ⟨τ_of k', hτ_mem_f k', hy_k'⟩
      have hy_eq : y = mid :=
        hInj_ST ((hFanPkg idx).2.1 hy_P) hmid_ST_int.1 hy_proj
      exact hmid_not_other k' hk' (hy_eq ▸ hy_k')
    obtain ⟨δ₁, hδ₁_pos, hBall_other⟩ :=
      Metric.isOpen_iff.mp hComp_other.isClosed.isOpen_compl M hM_not_other
    
    have hdet_pos : 0 < det2D (B - A) (C - A) := by
      have hdet3 : 0 < target_sgn * det3Vec (q₁ - f.1) ξ_T (q₂ - f.1) :=
        ((hFanPkg idx).1.2.2.2.2.2.2.2.2.1 (τ_of k) (hτ_mem_f k)).2.2.2.2.2
      rw [hdet_eq, map_sub, map_sub] at hdet3
      have hpos : 0 < det2D (A - C) (B - C) := pos_of_mul_pos_right hdet3 hκ_pos.le
      have hEq : det2D (A - C) (B - C) = det2D (B - A) (C - A) := by
        dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rwa [← hEq]
    have hHullHalf : triHull2D (C, A, B) ⊆ {p : ℝ × ℝ | 0 ≤ det2D (B - A) (p - A)} := by
      refine convexHull_min ?_ ?_
      · rintro p (rfl | rfl | hpB)
        · exact hdet_pos.le
        · simp [det2D]
        · have hB : p = B := hpB; subst p
          show 0 ≤ det2D (B - A) (B - A)
          have h0 : det2D (B - A) (B - A) = 0 := by dsimp only [det2D]; ring
          rw [h0]
      · intro x hx y hy α β hα hβ hαβ
        change 0 ≤ det2D (B - A) ((α • x + β • y) - A)
        have hLin : det2D (B - A) ((α • x + β • y) - A) =
            α * det2D (B - A) (x - A) + β * det2D (B - A) (y - A) := by
          calc det2D (B - A) ((α • x + β • y) - A)
              = det2D (B - A) ((α • x + β • y) - (α + β) • A) := by rw [hαβ, one_smul]
            _ = α * det2D (B - A) (x - A) + β * det2D (B - A) (y - A) := by
                dsimp only [det2D]
                simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
                  Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                ring
        rw [hLin]
        exact add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
    have hPidx_ball_half : ∀ p ∈ (proj_lin '' P_of idx) ∩ Metric.ball M δ₁,
        0 ≤ det2D (B - A) (p - A) := by
      rintro p ⟨⟨y, ⟨τ, hτ, hyτ⟩, rfl⟩, hp_ball⟩
      dsimp only [pullbackStarTris] at hτ
      rw [List.mem_map] at hτ
      rcases hτ with ⟨j, _, rfl⟩
      by_cases hjk : j = k
      · subst j
        apply hHullHalf
        have hImg : triHull2D (C, A, B) = proj_lin '' annTriSet (τ_of k) := by
          dsimp only [triHull2D, annTriSet, τ_of, C, A, B, q₁, q₂]
          rw [LinearMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq,
            Set.image_singleton]
        rw [hImg]
        exact ⟨y, hyτ, rfl⟩
      · exfalso
        have hp_not : proj_lin y ∉ K_other := hBall_other hp_ball
        apply hp_not
        simp only [K_other, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨j, hjk, y, hyτ, rfl⟩
    
    obtain ⟨ρ, hρ_pos, hBall_ST⟩ := hBall_proj mid hmid_ST_int
    let N : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
    let S_N : ℝ := (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2
    have hSN_pos : 0 < S_N := by
      by_contra hle
      have h1 : B.1 - A.1 = 0 := by nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)]
      have h2 : B.2 - A.2 = 0 := by nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)]
      have h0 : det2D (B - A) (C - A) = 0 := by
        dsimp only [det2D]; simp only [Prod.fst_sub, Prod.snd_sub, h1, h2, zero_mul, sub_self]
      linarith
    let K_rest : Set (ℝ × ℝ) :=
      ⋃ idx' ∈ (Finset.univ : Finset (Fin fans.length)).erase idx, proj_lin '' P_of idx'
    have hComp_rest : IsCompact K_rest :=
      ((Finset.univ : Finset (Fin fans.length)).erase idx).isCompact_biUnion
        fun idx' _ => hCompP2D idx'
    have hM_in_rest : M ∈ K_rest := by
      rw [← hComp_rest.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      let r_min := min ρ (min δ₁ ε)
      have hr_pos : 0 < r_min := lt_min hρ_pos (lt_min hδ₁_pos hε)
      have hden_pos : 0 < 2 * (‖N‖ + 1) := by positivity
      let η := r_min / (2 * (‖N‖ + 1))
      have hη_pos : 0 < η := div_pos hr_pos hden_pos
      let p_η : ℝ × ℝ := M - η • N
      have hdist_lt : dist M p_η < r_min := by
        rw [dist_eq_norm]
        have hsub : M - p_η = η • N := by dsimp only [p_η]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hη_pos.le]
        have h1 : η * ‖N‖ < η * (2 * (‖N‖ + 1)) :=
          mul_lt_mul_of_pos_left (by linarith [norm_nonneg N]) hη_pos
        have h2 : η * (2 * (‖N‖ + 1)) = r_min := div_mul_cancel₀ r_min (ne_of_gt hden_pos)
        linarith
      have hp_ball_ρ : p_η ∈ Metric.ball M ρ := by
        rw [Metric.mem_ball, dist_comm]
        exact lt_of_lt_of_le hdist_lt (min_le_left _ _)
      have hp_ball_δ₁ : p_η ∈ Metric.ball M δ₁ := by
        rw [Metric.mem_ball, dist_comm]
        exact lt_of_lt_of_le hdist_lt (le_trans (min_le_right _ _) (min_le_left _ _))
      have hp_det_neg : det2D (B - A) (p_η - A) < 0 := by
        have hM_eq : M = (1 / 2 : ℝ) • (A + B) := by
          dsimp only [M, mid, A, B]; rw [map_smul, map_add]
        have hval : det2D (B - A) (p_η - A) = -(η * S_N) := by
          dsimp only [p_η]; rw [hM_eq]
          dsimp only [N, S_N, det2D]
          simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hval]
        nlinarith
      have hp_not_Pidx : p_η ∉ proj_lin '' P_of idx := by
        intro hp_in
        have hge := hPidx_ball_half p_η ⟨hp_in, hp_ball_δ₁⟩
        linarith
      rcases hBall_ST hp_ball_ρ with ⟨y_η, hy_η_ST, hy_η_proj⟩
      have hy_carr : y_η ∈ annSurfCarrier tris_T := by
        rw [hCarr_eq_ST]; exact hy_η_ST.1
      rcases hy_carr with ⟨τ_η, hτ_η, hy_τ_η⟩
      dsimp only [tris_T] at hτ_η
      rcases List.mem_flatMap.mp hτ_η with ⟨f', hf', hτ_f'⟩
      obtain ⟨idx', hidx'_eq⟩ := List.mem_iff_get.mp hf'
      change fans[idx'.val]'idx'.isLt = f' at hidx'_eq
      subst hidx'_eq
      have hp_in_idx' : p_η ∈ proj_lin '' P_of idx' :=
        ⟨y_η, ⟨τ_η, hτ_f', hy_τ_η⟩, hy_η_proj⟩
      have hidx'_ne : idx' ≠ idx := fun hEq => hp_not_Pidx (hEq ▸ hp_in_idx')
      refine ⟨p_η, ?_, lt_of_lt_of_le hdist_lt (le_trans (min_le_right _ _) (min_le_right _ _))⟩
      simp only [K_rest, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨idx', hidx'_ne, hp_in_idx'⟩
    
    simp only [K_rest, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true] at hM_in_rest
    rcases hM_in_rest with ⟨idx', hidx'_ne, z, hz_P', hz_proj⟩
    have hz_eq : z = mid :=
      hInj_ST ((hFanPkg idx').2.1 hz_P') hmid_ST_int.1 hz_proj
    have hmid_P' : mid ∈ P_of idx' := hz_eq ▸ hz_P'
    have hmid_inter : mid ∈ P_of idx ∩ P_of idx' := ⟨hmid_P, hmid_P'⟩
    rcases hTrichotomy idx idx' hidx'_ne.symm with hE | ⟨q, hq_i, _, hSing⟩ |
      ⟨k₁, k₂, _, _, hSeg, hPair⟩
    · rw [hE] at hmid_inter; exact False.elim hmid_inter
    · rw [hSing] at hmid_inter
      have hm_eq_q : mid = q := Set.mem_singleton_iff.mp hmid_inter
      exact False.elim (((hFanPkg idx).1.2.2.2.2.1 q hq_i).2 (hm_eq_q ▸ hMidInt))
    · let u₁ := f.2[k₁.val]'k₁.isLt
      let w₁ := f.2[(k₁.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))
      let f' := fans[idx'.val]'idx'.isLt
      let u₂ := f'.2[k₂.val]'k₂.isLt
      let w₂ := f'.2[(k₂.val + 1) % f'.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))
      have hmid_seg1 : mid ∈ segment ℝ u₁ w₁ := hSeg ▸ hmid_inter
      have hSub_k1 : segment ℝ u₁ w₁ ⊆ annTriSet (τ_of k₁) := by
        dsimp only [annTriSet, τ_of]; rw [← convexHull_pair]
        exact convexHull_mono (fun x hx => Or.inr hx)
      have hk1_eq : k₁ = k := by
        by_contra hne_k
        exact hmid_not_other k₁ hne_k (hSub_k1 hmid_seg1)
      subst hk1_eq
      change P_of idx ∩ P_of idx' = segment ℝ q₁ q₂ at hSeg
      change ({q₁, q₂} : Set R3) = {u₂, w₂} at hPair
      have hq₁_P' : q₁ ∈ P_of idx' := (hSeg.symm ▸ left_mem_segment ℝ q₁ q₂).2
      have hq₂_P' : q₂ ∈ P_of idx' := (hSeg.symm ▸ right_mem_segment ℝ q₁ q₂).2
      have hu2_ne : u₂ ≠ w₂ := hRimNe f'.2 (hFanPkg idx').1.1 (hFanPkg idx').1.2.1 k₂
      have hu2_mem : u₂ ∈ ({q₁, q₂} : Set R3) := hPair.symm ▸ Or.inl rfl
      have hw2_mem : w₂ ∈ ({q₁, q₂} : Set R3) := hPair.symm ▸ Or.inr rfl
      have hu2w2_eq : u₂ = q₂ ∧ w₂ = q₁ := by
        rcases hu2_mem with h1 | h1 <;> rcases hw2_mem with h2 | h2
        · exact False.elim (hu2_ne (h1.trans h2.symm))
        · exfalso
          have hτ1 : (f.1, q₁, q₂) ∈ pullbackStarTris f.1 f.2 :=
            List.mem_map.mpr ⟨k₁, List.mem_finRange k₁, rfl⟩
          have hτ2 : (f'.1, q₁, q₂) ∈ pullbackStarTris f'.1 f'.2 := by
            have e1 : u₂ = q₁ := h1; have e2 : w₂ = q₂ := h2
            rw [← e1, ← e2]
            exact List.mem_map.mpr ⟨k₂, List.mem_finRange k₂, rfl⟩
          exact hNoSameRimDir idx idx' q₁ q₂ hidx'_ne.symm hq_ne hSeg hτ1 hτ2
        · exact ⟨h1, h2⟩
        · exact False.elim (hu2_ne (h1.trans h2.symm))
      refine ⟨⟨idx', hidx'_ne, hq₁_P', hq₂_P'⟩, ?_⟩
      rw [← hu2w2_eq.1, ← hu2w2_eq.2]
      dsimp only [annDirEdges, tris_T]
      rw [List.mem_flatMap]
      refine ⟨(f'.1, u₂, w₂), ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨f', List.getElem_mem _,
          List.mem_map.mpr ⟨k₂, List.mem_finRange k₂, rfl⟩⟩
      · exact List.mem_cons_of_mem _ List.mem_cons_self

  
  have hBdryChar : ∀ e : R3 × R3, e ∈ annBdryEdges tris_T ↔
      ∃ f ∈ fans, ∃ i : Fin f.2.length,
        e = (f.2[i.val]'i.isLt,
          f.2[(i.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∧
        (1 / 2 : ℝ) • (e.1 + e.2) ∉ interior Δ_T := by
    intro e
    dsimp only [annBdryEdges]
    rw [List.mem_filter]
    have hDec : (@decide ((e.2, e.1) ∉ annDirEdges tris_T) (Classical.propDecidable _) = true) ↔
        (e.2, e.1) ∉ annDirEdges tris_T :=
      @decide_eq_true_iff _ (Classical.propDecidable _)
    rw [hDec]
    constructor
    · rintro ⟨he_dir, he_not_rev⟩
      rw [hEqEdgesGlobal, List.mem_flatMap] at he_dir
      rcases he_dir with ⟨f, hf, he_f⟩
      obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hf
      change fans[idx.val]'idx.isLt = f at hidx_eq
      subst hidx_eq
      rcases hFanDirEdgeCases idx e he_f with ⟨q, hq, hSp⟩ | ⟨k, rfl⟩
      · exfalso
        rcases hSp with rfl | rfl
        · exact he_not_rev (hSpokeCancels idx q hq).2
        · exact he_not_rev (hSpokeCancels idx q hq).1
      · refine ⟨fans[idx.val]'idx.isLt, List.getElem_mem _, k, rfl, ?_⟩
        intro hMidInt
        exact he_not_rev (hIntRimCore idx k hMidInt).2
    · rintro ⟨f, hf, k, rfl, hMidNotInt⟩
      obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hf
      change fans[idx.val]'idx.isLt = f at hidx_eq
      subst hidx_eq
      let fi := fans[idx.val]'idx.isLt
      let q₁ := fi.2[k.val]'k.isLt
      let q₂ := fi.2[(k.val + 1) % fi.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      refine ⟨?_, ?_⟩
      · dsimp only [annDirEdges, tris_T]
        rw [List.mem_flatMap]
        refine ⟨(fi.1, q₁, q₂), ?_, ?_⟩
        · exact List.mem_flatMap.mpr ⟨fi, List.getElem_mem _,
            List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩
        · exact List.mem_cons_of_mem _ List.mem_cons_self
      · intro hRevDir
        rw [hEqEdgesGlobal, List.mem_flatMap] at hRevDir
        rcases hRevDir with ⟨g, hg, hRev_g⟩
        obtain ⟨idx', hidx'_eq⟩ := List.mem_iff_get.mp hg
        change fans[idx'.val]'idx'.isLt = g at hidx'_eq
        subst hidx'_eq
        let fj := fans[idx'.val]'idx'.isLt
        have hq₁_not : q₁ ∉ interior Δ_T := ((hFanPkg idx).1.2.2.2.2.1 q₁ (List.getElem_mem _)).2
        have hq₂_not : q₂ ∉ interior Δ_T := ((hFanPkg idx).1.2.2.2.2.1 q₂ (List.getElem_mem _)).2
        rcases hFanDirEdgeCases idx' (q₂, q₁) hRev_g with ⟨q', _, hSp⟩ | ⟨k', hRim'⟩
        · rcases hSp with hEq | hEq
          · exact hq₂_not ((Prod.mk.inj hEq).1 ▸ (hFanPkg idx').1.2.2.2.1)
          · exact hq₁_not ((Prod.mk.inj hEq).2 ▸ (hFanPkg idx').1.2.2.2.1)
        · by_cases hSameIdx : idx' = idx
          · subst idx'
            have hModCycle3 : ∀ (n a b : ℕ),
                3 ≤ n → a < n → b < n → (a + 1) % n = b → a = (b + 1) % n → False := by
              intro n a b hn ha hb hab hba
              by_cases c1 : a + 1 = n <;> by_cases c2 : b + 1 = n
              · rw [c1, Nat.mod_self] at hab; omega
              · rw [c1, Nat.mod_self] at hab; rw [Nat.mod_eq_of_lt (by omega)] at hba; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hab; rw [c2, Nat.mod_self] at hba; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hab; rw [Nat.mod_eq_of_lt (by omega)] at hba; omega
            have hInjGet := List.nodup_iff_injective_get.mp (hFanPkg idx).1.2.1
            have h1 : (⟨(k.val + 1) % fi.2.length,
                Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ : Fin fi.2.length) = k' :=
              hInjGet (Prod.mk.inj hRim').1
            have h2 : k = ⟨(k'.val + 1) % fi.2.length,
                Nat.mod_lt _ (Nat.zero_lt_of_lt k'.isLt)⟩ :=
              hInjGet (Prod.mk.inj hRim').2
            exact hModCycle3 fi.2.length k.val k'.val (hFanPkg idx).1.1 k.isLt k'.isLt
              (Fin.mk.inj h1) (Fin.mk.inj h2)
          · have hq_ne : q₁ ≠ q₂ := hRimNe fi.2 (hFanPkg idx).1.1 (hFanPkg idx).1.2.1 k
            have hq₁_ij : q₁ ∈ P_of idx ∩ P_of idx' :=
              ⟨((hFanPkg idx).1.2.2.2.2.1 q₁ (List.getElem_mem _)).1,
               (Prod.mk.inj hRim').2 ▸ ((hFanPkg idx').1.2.2.2.2.1 _ (List.getElem_mem _)).1⟩
            have hq₂_ij : q₂ ∈ P_of idx ∩ P_of idx' :=
              ⟨((hFanPkg idx).1.2.2.2.2.1 q₂ (List.getElem_mem _)).1,
               (Prod.mk.inj hRim').1 ▸ ((hFanPkg idx').1.2.2.2.2.1 _ (List.getElem_mem _)).1⟩
            rcases hTrichotomy idx idx' (Ne.symm hSameIdx) with hE | ⟨q, _, _, hSing⟩ |
              ⟨k₁, _, _, hMid1_int, hSeg, _⟩
            · rw [hE] at hq₁_ij; exact hq₁_ij
            · rw [hSing] at hq₁_ij hq₂_ij
              exact hq_ne ((Set.mem_singleton_iff.mp hq₁_ij).trans
                (Set.mem_singleton_iff.mp hq₂_ij).symm)
            · let u₁ := fi.2[k₁.val]'k₁.isLt
              let w₁ := fi.2[(k₁.val + 1) % fi.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))
              have hτ1 : (fi.1, u₁, w₁) ∈ pullbackStarTris fi.1 fi.2 :=
                List.mem_map.mpr ⟨k₁, List.mem_finRange k₁, rfl⟩
              have hSub1 : segment ℝ u₁ w₁ ⊆ annTriSet (fi.1, u₁, w₁) := by
                dsimp only [annTriSet]; rw [← convexHull_pair]
                exact convexHull_mono (fun x hx => Or.inr hx)
              have hq₁_v : q₁ ∈ ({u₁, w₁} : Set R3) :=
                hVertIso idx q₁ (List.getElem_mem _) (fi.1, u₁, w₁) hτ1 (hSub1 (hSeg ▸ hq₁_ij))
              have hq₂_v : q₂ ∈ ({u₁, w₁} : Set R3) :=
                hVertIso idx q₂ (List.getElem_mem _) (fi.1, u₁, w₁) hτ1 (hSub1 (hSeg ▸ hq₂_ij))
              have hSumEq : q₁ + q₂ = u₁ + w₁ := by
                rcases hq₁_v with e1 | e1 <;> rcases hq₂_v with e2 | e2
                · exact False.elim (hq_ne (e1.trans e2.symm))
                · have s1 : q₁ = u₁ := e1; have s2 : q₂ = w₁ := e2; rw [s1, s2]
                · have s1 : q₁ = w₁ := e1; have s2 : q₂ = u₁ := e2; rw [s1, s2, add_comm]
                · exact False.elim (hq_ne (e1.trans e2.symm))
              exact hMidNotInt (by change (1 / 2 : ℝ) • (q₁ + q₂) ∈ interior Δ_T; rwa [hSumEq])

  
  
  
  refine ⟨hTris_nodup, hDirEdges_nodup, hConforming, hBdryChar, ?_⟩
  letI := Classical.decEq R3
  let V_int := (annSurfVerts tris_T).filter (fun v =>
    @decide (v ∈ interior Δ_T) (Classical.propDecidable _))
  let E_int := ((annDirEdges tris_T).toFinset.image (fun e => ({e.1, e.2} : Finset R3))).filter
    (fun s => @decide (∃ e ∈ annDirEdges tris_T, s = {e.1, e.2} ∧
      (1 / 2 : ℝ) • (e.1 + e.2) ∈ interior Δ_T) (Classical.propDecidable _))
  show (V_int.length : ℤ) - (E_int.card : ℤ) + (tris_T.length : ℤ) = 1

  
  have hVint_len : V_int.length = fans.length := by
    have hNod_V : V_int.Nodup :=
      (@List.nodup_dedup R3 (Classical.decEq R3) _).filter _
    have hPerm : V_int.Perm (fans.map Prod.fst) := by
      refine (List.perm_ext_iff_of_nodup hNod_V hFansFst_nodup).mpr fun v => ?_
      dsimp only [V_int, annSurfVerts]
      rw [List.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _),
        @List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨⟨τ, hτ, hv_τ⟩, hv_int⟩
        dsimp only [tris_T] at hτ
        rcases List.mem_flatMap.mp hτ with ⟨f, hf, hτ_f⟩
        obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hf
        change fans[idx.val]'idx.isLt = f at hidx_eq
        subst hidx_eq
        let fi := fans[idx.val]'idx.isLt
        obtain ⟨_, h1, h21, h22, _⟩ := (hFanPkg idx).1.2.2.2.2.2.2.2.2.1 τ hτ_f
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_τ
        rcases hv_τ with rfl | rfl | rfl
        · exact ⟨fi, List.getElem_mem _, h1.symm⟩
        · exact False.elim (((hFanPkg idx).1.2.2.2.2.1 _ h21).2 hv_int)
        · exact False.elim (((hFanPkg idx).1.2.2.2.2.1 _ h22).2 hv_int)
      · rintro ⟨f, hf, rfl⟩
        obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hf
        change fans[idx.val]'idx.isLt = f at hidx_eq
        subst hidx_eq
        let fi := fans[idx.val]'idx.isLt
        have h3 : 3 ≤ fi.2.length := (hFanPkg idx).1.1
        have h0_lt : 0 < fi.2.length := by omega
        refine ⟨⟨(fi.1, fi.2[0]'h0_lt, fi.2[(0 + 1) % fi.2.length]'(Nat.mod_lt _ h0_lt)),
          ?_, List.mem_cons_self⟩, (hFanPkg idx).1.2.2.2.1⟩
        exact List.mem_flatMap.mpr ⟨fi, List.getElem_mem _,
          List.mem_map.mpr ⟨⟨0, h0_lt⟩, List.mem_finRange _, rfl⟩⟩
    exact hPerm.length_eq.trans (List.length_map Prod.fst)

  
  let S_pairs : List (R3 × R3) := fans.flatMap (fun f => f.2.map (fun q => (f.1, q)))
  have hSpairs_len : S_pairs.length = tris_T.length := by
    dsimp only [S_pairs, tris_T]
    rw [List.length_flatMap, List.length_flatMap]
    congr 1
    refine List.map_congr_left fun f _ => ?_
    dsimp only [pullbackStarTris]
    rw [List.length_map, List.length_map, List.length_finRange]

  have hSpairs_nodup : S_pairs.Nodup := by
    dsimp only [S_pairs]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hf
      change fans[idx.val]'idx.isLt = f at hidx_eq
      subst hidx_eq
      exact ((hFanPkg idx).1.2.1).map (fun _ _ h => (Prod.mk.inj h).2)
    · refine hFans_nodup.pairwise_of_forall_ne fun f₁ hf₁ f₂ hf₂ hne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨_, _, hEq⟩
      exact hne (List.inj_on_of_nodup_map hFansFst_nodup hf₁ hf₂ (Prod.mk.inj hEq).1.symm)

  let E_spokes : Finset (Finset R3) :=
    S_pairs.toFinset.image (fun p => ({p.1, p.2} : Finset R3))

  have hSpokes_card : E_spokes.card = tris_T.length := by
    dsimp only [E_spokes]
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hSpairs_nodup, hSpairs_len]
    intro p₁ hp₁ p₂ hp₂ hSetEq
    rw [Finset.mem_coe, List.mem_toFinset] at hp₁ hp₂
    dsimp only [S_pairs] at hp₁ hp₂
    rcases List.mem_flatMap.mp hp₁ with ⟨f₁, hf₁, hp₁_f⟩
    rcases List.mem_flatMap.mp hp₂ with ⟨f₂, hf₂, hp₂_f⟩
    rcases List.mem_map.mp hp₁_f with ⟨q₁, hq₁, rfl⟩
    rcases List.mem_map.mp hp₂_f with ⟨q₂, hq₂, rfl⟩
    obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp hf₁
    obtain ⟨j, hj_eq⟩ := List.mem_iff_get.mp hf₂
    change fans[i.val]'i.isLt = f₁ at hi_eq
    change fans[j.val]'j.isLt = f₂ at hj_eq
    subst hi_eq hj_eq
    let fi := fans[i.val]'i.isLt
    let fj := fans[j.val]'j.isLt
    have hb₁_int : fi.1 ∈ interior Δ_T := (hFanPkg i).1.2.2.2.1
    have hb₂_int : fj.1 ∈ interior Δ_T := (hFanPkg j).1.2.2.2.1
    have hq₁_not : q₁ ∉ interior Δ_T := ((hFanPkg i).1.2.2.2.2.1 q₁ hq₁).2
    have hq₂_not : q₂ ∉ interior Δ_T := ((hFanPkg j).1.2.2.2.2.1 q₂ hq₂).2
    change ({fi.1, q₁} : Finset R3) = {fj.1, q₂} at hSetEq
    have hb1_mem : fi.1 ∈ ({fj.1, q₂} : Finset R3) := by
      rw [← hSetEq]; exact Finset.mem_insert_self fi.1 {q₁}
    have hq1_mem : q₁ ∈ ({fj.1, q₂} : Finset R3) := by
      rw [← hSetEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q₁)
    rw [Finset.mem_insert, Finset.mem_singleton] at hb1_mem hq1_mem
    have hb_eq : fi.1 = fj.1 := by
      rcases hb1_mem with h | h
      · exact h
      · exact False.elim (hq₂_not (h ▸ hb₁_int))
    have hq_eq : q₁ = q₂ := by
      rcases hq1_mem with h | h
      · exact False.elim (hq₁_not (h ▸ hb₂_int))
      · exact h
    exact Prod.ext hb_eq hq_eq

  have hSpokes_sub : E_spokes ⊆ E_int := by
    intro s hs
    dsimp only [E_spokes] at hs
    rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
    rw [List.mem_toFinset] at hp
    rcases List.mem_flatMap.mp hp with ⟨f, hf, hp_f⟩
    rcases List.mem_map.mp hp_f with ⟨q, hq, rfl⟩
    obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hf
    change fans[idx.val]'idx.isLt = f at hidx_eq
    subst hidx_eq
    let fi := fans[idx.val]'idx.isLt
    have he_dir : (fi.1, q) ∈ annDirEdges tris_T := (hSpokeCancels idx q hq).1
    have hmid_int : (1 / 2 : ℝ) • (fi.1 + q) ∈ interior Δ_T := by
      have hb_int : fi.1 ∈ interior Δ_T := (hFanPkg idx).1.2.2.2.1
      have hq_Δ : q ∈ Δ_T := ((hFanPkg idx).2.1 (((hFanPkg idx).1.2.2.2.2.1 q hq).1)).1
      exact hMidSpoke fi.1 hb_int q hq_Δ
    dsimp only [E_int]
    rw [Finset.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]
    exact ⟨Finset.mem_image.mpr ⟨(fi.1, q), List.mem_toFinset.mpr he_dir, rfl⟩,
      ⟨(fi.1, q), he_dir, rfl, hmid_int⟩⟩

  let E_chords : Finset (Finset R3) := E_int \ E_spokes
  have hEint_card : E_int.card = E_chords.card + tris_T.length := by
    rw [← hSpokes_card]
    exact (Finset.card_sdiff_add_card_eq_card hSpokes_sub).symm

  
  have hChords_iff : ∀ s : Finset R3, s ∈ E_chords ↔
      ∃ (idx : Fin fans.length) (k : Fin (fans[idx.val]'idx.isLt).2.length),
        let f := fans[idx.val]'idx.isLt
        let q₁ := f.2[k.val]'k.isLt
        let q₂ := f.2[(k.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
        s = {q₁, q₂} ∧ (1 / 2 : ℝ) • (q₁ + q₂) ∈ interior Δ_T := by
    intro s
    dsimp only [E_chords, E_int]
    rw [Finset.mem_sdiff, Finset.mem_filter, @decide_eq_true_iff _ (Classical.propDecidable _)]
    constructor
    · rintro ⟨⟨_, ⟨e, he_dir, rfl, hmid_int⟩⟩, hs_not_sp⟩
      rw [hEqEdgesGlobal, List.mem_flatMap] at he_dir
      rcases he_dir with ⟨f, hf, he_f⟩
      obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hf
      change fans[idx.val]'idx.isLt = f at hidx_eq
      subst hidx_eq
      let fi := fans[idx.val]'idx.isLt
      rcases hFanDirEdgeCases idx e he_f with ⟨q, hq, hSp⟩ | ⟨k, rfl⟩
      · exfalso
        apply hs_not_sp
        dsimp only [E_spokes, S_pairs]
        rcases hSp with rfl | rfl
        · exact Finset.mem_image.mpr ⟨(fi.1, q),
            List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨fi, List.getElem_mem _,
              List.mem_map_of_mem hq⟩), rfl⟩
        · rw [Finset.pair_comm]
          exact Finset.mem_image.mpr ⟨(fi.1, q),
            List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨fi, List.getElem_mem _,
              List.mem_map_of_mem hq⟩), rfl⟩
      · exact ⟨idx, k, rfl, hmid_int⟩
    · rintro ⟨idx, k, rfl, hmid_int⟩
      let fi := fans[idx.val]'idx.isLt
      let q₁ := fi.2[k.val]'k.isLt
      let q₂ := fi.2[(k.val + 1) % fi.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      have he_dir : (q₁, q₂) ∈ annDirEdges tris_T := by
        dsimp only [annDirEdges, tris_T]
        rw [List.mem_flatMap]
        refine ⟨(fi.1, q₁, q₂), ?_, ?_⟩
        · exact List.mem_flatMap.mpr ⟨fi, List.getElem_mem _,
            List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩
        · exact List.mem_cons_of_mem _ List.mem_cons_self
      refine ⟨⟨Finset.mem_image.mpr ⟨(q₁, q₂), List.mem_toFinset.mpr he_dir, rfl⟩,
        ⟨(q₁, q₂), he_dir, rfl, hmid_int⟩⟩, ?_⟩
      intro hs_sp
      dsimp only [E_spokes, S_pairs] at hs_sp
      rcases Finset.mem_image.mp hs_sp with ⟨p, hp, hp_eq⟩
      rw [List.mem_toFinset, List.mem_flatMap] at hp
      rcases hp with ⟨g, hg, hp_g⟩
      rcases List.mem_map.mp hp_g with ⟨q', _, rfl⟩
      obtain ⟨j, hj_eq⟩ := List.mem_iff_get.mp hg
      change fans[j.val]'j.isLt = g at hj_eq
      subst hj_eq
      have hbj_int : (fans[j.val]'j.isLt).1 ∈ interior Δ_T := (hFanPkg j).1.2.2.2.1
      have hbj_mem : (fans[j.val]'j.isLt).1 ∈ ({q₁, q₂} : Finset R3) :=
        hp_eq ▸ Finset.mem_insert_self _ _
      rw [Finset.mem_insert, Finset.mem_singleton] at hbj_mem
      rcases hbj_mem with h1 | h2
      · exact ((hFanPkg idx).1.2.2.2.2.1 q₁ (List.getElem_mem _)).2 (h1 ▸ hbj_int)
      · exact ((hFanPkg idx).1.2.2.2.2.1 q₂ (List.getElem_mem _)).2 (h2 ▸ hbj_int)

  
  have hPairChord : ∀ i j : Fin fans.length, i ≠ j →
      (P_of i ∩ P_of j ∩ interior Δ_T).Nonempty →
      ∃ (u w : R3),
        u ≠ w ∧
        ({u, w} : Finset R3) ∈ E_chords ∧
        (1 / 2 : ℝ) • (u + w) ∈ P_of i ∩ P_of j ∩ interior Δ_T ∧
        (∀ k : Fin (fans[i.val]'i.isLt).2.length,
          let f₁ := fans[i.val]'i.isLt
          let q₁ := f₁.2[k.val]'k.isLt
          let q₂ := f₁.2[(k.val + 1) % f₁.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          q₁ ∈ P_of j → q₂ ∈ P_of j → ({q₁, q₂} : Finset R3) = {u, w}) ∧
        (∀ k : Fin (fans[j.val]'j.isLt).2.length,
          let f₂ := fans[j.val]'j.isLt
          let q₁ := f₂.2[k.val]'k.isLt
          let q₂ := f₂.2[(k.val + 1) % f₂.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          q₁ ∈ P_of i → q₂ ∈ P_of i → ({q₁, q₂} : Finset R3) = {u, w}) := by
    intro i j hij ⟨z, ⟨hz_ij, hz_int⟩⟩
    rcases hTrichotomy i j hij with hE | ⟨q, hq_i, _, hSing⟩ |
      ⟨k₁, k₂, hu1_ne, hMid1_int, hSeg, hPair⟩
    · rw [hE] at hz_ij; exact False.elim hz_ij
    · rw [hSing] at hz_ij
      have hzq : z = q := Set.mem_singleton_iff.mp hz_ij
      exact False.elim (((hFanPkg i).1.2.2.2.2.1 q hq_i).2 (hzq ▸ hz_int))
    · let f₁ := fans[i.val]'i.isLt
      let f₂ := fans[j.val]'j.isLt
      let u₁ := f₁.2[k₁.val]'k₁.isLt
      let w₁ := f₁.2[(k₁.val + 1) % f₁.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))
      let u₂ := f₂.2[k₂.val]'k₂.isLt
      let w₂ := f₂.2[(k₂.val + 1) % f₂.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))
      have hmid_seg : (1 / 2 : ℝ) • (u₁ + w₁) ∈ segment ℝ u₁ w₁ := by
        rw [segment_eq_image]
        exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by module⟩
      have hmid_ij : (1 / 2 : ℝ) • (u₁ + w₁) ∈ P_of i ∩ P_of j := hSeg.symm ▸ hmid_seg
      have hs_ch : ({u₁, w₁} : Finset R3) ∈ E_chords :=
        (hChords_iff _).mpr ⟨i, k₁, rfl, hMid1_int⟩
      refine ⟨u₁, w₁, hu1_ne, hs_ch, ⟨hmid_ij, hMid1_int⟩, ?_, ?_⟩
      · intro k f₁' q₁ q₂ hq₁_j hq₂_j
        have hq_ne : q₁ ≠ q₂ := hRimNe f₁.2 (hFanPkg i).1.1 (hFanPkg i).1.2.1 k
        have hτ1 : (f₁.1, u₁, w₁) ∈ pullbackStarTris f₁.1 f₁.2 :=
          List.mem_map.mpr ⟨k₁, List.mem_finRange k₁, rfl⟩
        have hSub1 : segment ℝ u₁ w₁ ⊆ annTriSet (f₁.1, u₁, w₁) := by
          dsimp only [annTriSet]; rw [← convexHull_pair]
          exact convexHull_mono (fun x hx => Or.inr hx)
        have hq₁_i : q₁ ∈ P_of i := ((hFanPkg i).1.2.2.2.2.1 q₁ (List.getElem_mem _)).1
        have hq₂_i : q₂ ∈ P_of i := ((hFanPkg i).1.2.2.2.2.1 q₂ (List.getElem_mem _)).1
        have hq₁_v : q₁ ∈ ({u₁, w₁} : Set R3) :=
          hVertIso i q₁ (List.getElem_mem _) (f₁.1, u₁, w₁) hτ1 (hSub1 (hSeg ▸ ⟨hq₁_i, hq₁_j⟩))
        have hq₂_v : q₂ ∈ ({u₁, w₁} : Set R3) :=
          hVertIso i q₂ (List.getElem_mem _) (f₁.1, u₁, w₁) hτ1 (hSub1 (hSeg ▸ ⟨hq₂_i, hq₂_j⟩))
        rcases hq₁_v with e1 | e1 <;> rcases hq₂_v with e2 | e2
        · exact False.elim (hq_ne (e1.trans e2.symm))
        · have s1 : q₁ = u₁ := e1; have s2 : q₂ = w₁ := e2; rw [s1, s2]
        · have s1 : q₁ = w₁ := e1; have s2 : q₂ = u₁ := e2; rw [s1, s2, Finset.pair_comm]
        · exact False.elim (hq_ne (e1.trans e2.symm))
      · intro k f₂' q₁ q₂ hq₁_i hq₂_i
        have hq_ne : q₁ ≠ q₂ := hRimNe f₂.2 (hFanPkg j).1.1 (hFanPkg j).1.2.1 k
        have hτ2 : (f₂.1, u₂, w₂) ∈ pullbackStarTris f₂.1 f₂.2 :=
          List.mem_map.mpr ⟨k₂, List.mem_finRange k₂, rfl⟩
        have hSub2 : segment ℝ u₂ w₂ ⊆ annTriSet (f₂.1, u₂, w₂) := by
          dsimp only [annTriSet]; rw [← convexHull_pair]
          exact convexHull_mono (fun x hx => Or.inr hx)
        have hSeg2 : P_of i ∩ P_of j = segment ℝ u₂ w₂ := by
          rw [hSeg]; change segment ℝ u₁ w₁ = segment ℝ u₂ w₂
          rw [← convexHull_pair, ← convexHull_pair, hPair]
        have hq₁_j : q₁ ∈ P_of j := ((hFanPkg j).1.2.2.2.2.1 q₁ (List.getElem_mem _)).1
        have hq₂_j : q₂ ∈ P_of j := ((hFanPkg j).1.2.2.2.2.1 q₂ (List.getElem_mem _)).1
        have hq₁_v : q₁ ∈ ({u₁, w₁} : Set R3) := by
          rw [hPair]
          exact hVertIso j q₁ (List.getElem_mem _) (f₂.1, u₂, w₂) hτ2
            (hSub2 (hSeg2 ▸ ⟨hq₁_i, hq₁_j⟩))
        have hq₂_v : q₂ ∈ ({u₁, w₁} : Set R3) := by
          rw [hPair]
          exact hVertIso j q₂ (List.getElem_mem _) (f₂.1, u₂, w₂) hτ2
            (hSub2 (hSeg2 ▸ ⟨hq₂_i, hq₂_j⟩))
        rcases hq₁_v with e1 | e1 <;> rcases hq₂_v with e2 | e2
        · exact False.elim (hq_ne (e1.trans e2.symm))
        · have s1 : q₁ = u₁ := e1; have s2 : q₂ = w₁ := e2; rw [s1, s2]
        · have s1 : q₁ = w₁ := e1; have s2 : q₂ = u₁ := e2; rw [s1, s2, Finset.pair_comm]
        · exact False.elim (hq_ne (e1.trans e2.symm))

  
  have hST_cover : ∀ y ∈ S_T, ∃ idx : Fin fans.length, y ∈ P_of idx := by
    intro y hy
    have hy' : y ∈ annSurfCarrier tris_T := hCarr_eq_ST.symm ▸ hy
    rcases hy' with ⟨τ, hτ, hyτ⟩
    dsimp only [tris_T] at hτ
    rcases List.mem_flatMap.mp hτ with ⟨f, hf, hτ_f⟩
    obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hf
    change fans[idx.val]'idx.isLt = f at hidx_eq
    subst hidx_eq
    exact ⟨idx, ⟨τ, hτ_f, hyτ⟩⟩

  have hApexInSlice : ∀ idx : Fin fans.length,
      (fans[idx.val]'idx.isLt).1 ∈ (S_T ∩ interior Δ_T) ∩ P_of idx := by
    intro idx
    have hb_P : (fans[idx.val]'idx.isLt).1 ∈ P_of idx := (hFanPkg idx).1.2.2.1
    have hb_int : (fans[idx.val]'idx.isLt).1 ∈ interior Δ_T := (hFanPkg idx).1.2.2.2.1
    exact ⟨⟨(hFanPkg idx).2.1 hb_P, hb_int⟩, hb_P⟩

  
  have hFans_ge1 : 1 ≤ fans.length := List.length_pos_of_ne_nil hFans_ne

  have hChords_count : E_chords.card + 1 = fans.length := by
    rcases (show fans.length = 1 ∨ fans.length = 2 ∨ fans.length = 3 by omega) with
      hLen1 | hLen2 | hLen3
    · 
      have hEmpty : E_chords = ∅ := by
        ext s
        simp only [Finset.notMem_empty, iff_false]
        intro hs
        rcases (hChords_iff s).mp hs with ⟨idx, k, _, hmid_int⟩
        rcases (hIntRimCore idx k hmid_int).1 with ⟨idx', hidx'_ne, _⟩
        have h1 := idx.isLt; have h2 := idx'.isLt
        exact hidx'_ne (Fin.ext (by omega))
      rw [hEmpty, Finset.card_empty, hLen1]
    · 
      let i₀ : Fin fans.length := ⟨0, by omega⟩
      let i₁ : Fin fans.length := ⟨1, by omega⟩
      have hi01_ne : i₀ ≠ i₁ := by intro h; have := Fin.mk.inj h; omega
      have hSub01 : S_T ∩ interior Δ_T ⊆ P_of i₀ ∪ P_of i₁ := by
        intro y hy
        rcases hST_cover y hy.1 with ⟨idx, hy_idx⟩
        have hLt := idx.isLt
        rcases (show idx = i₀ ∨ idx = i₁ by
          rcases (show idx.val = 0 ∨ idx.val = 1 by omega) with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)) with rfl | rfl
        · exact Or.inl hy_idx
        · exact Or.inr hy_idx
      have hNe01 : ((S_T ∩ interior Δ_T) ∩ (P_of i₀ ∩ P_of i₁)).Nonempty :=
        isPreconnected_closed_iff.mp hPreconn (P_of i₀) (P_of i₁)
          (hFanPkg i₀).2.2.1 (hFanPkg i₁).2.2.1 hSub01
          ⟨_, hApexInSlice i₀⟩ ⟨_, hApexInSlice i₁⟩
      have hNe01' : (P_of i₀ ∩ P_of i₁ ∩ interior Δ_T).Nonempty := by
        rcases hNe01 with ⟨z, ⟨_, hz_int⟩, hz_01⟩
        exact ⟨z, hz_01, hz_int⟩
      obtain ⟨u, w, _, hs01_mem, _, hUniq0, hUniq1⟩ := hPairChord i₀ i₁ hi01_ne hNe01'
      have hSing : E_chords = {({u, w} : Finset R3)} := by
        ext s
        rw [Finset.mem_singleton]
        constructor
        · intro hs
          rcases (hChords_iff s).mp hs with ⟨idx, k, rfl, hmid_int⟩
          rcases (hIntRimCore idx k hmid_int).1 with ⟨idx', hidx'_ne, hq1_p', hq2_p'⟩
          have hLt1 := idx.isLt; have hLt2 := idx'.isLt
          have hne_v : idx.val ≠ idx'.val := Fin.val_ne_of_ne hidx'_ne.symm
          rcases (show (idx = i₀ ∧ idx' = i₁) ∨ (idx = i₁ ∧ idx' = i₀) by
            rcases (show (idx.val = 0 ∧ idx'.val = 1) ∨ (idx.val = 1 ∧ idx'.val = 0) by omega)
              with ⟨h0, h1⟩ | ⟨h1, h0⟩
            · exact Or.inl ⟨Fin.ext h0, Fin.ext h1⟩
            · exact Or.inr ⟨Fin.ext h1, Fin.ext h0⟩) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hUniq0 k hq1_p' hq2_p'
          · exact hUniq1 k hq1_p' hq2_p'
        · rintro rfl; exact hs01_mem
      rw [hSing, Finset.card_singleton, hLen2]
    · 
      let i₀ : Fin fans.length := ⟨0, by omega⟩
      let i₁ : Fin fans.length := ⟨1, by omega⟩
      let i₂ : Fin fans.length := ⟨2, by omega⟩
      have hi01_ne : i₀ ≠ i₁ := by intro h; have := Fin.mk.inj h; omega
      have hi12_ne : i₁ ≠ i₂ := by intro h; have := Fin.mk.inj h; omega
      have hDisj : P_of i₀ ∩ P_of i₂ ∩ interior Δ_T = ∅ := hDisj02 hLen3 i₀ i₂ rfl rfl
      have hSub3 : ∀ y ∈ S_T, y ∈ P_of i₀ ∨ y ∈ P_of i₁ ∨ y ∈ P_of i₂ := by
        intro y hy
        rcases hST_cover y hy with ⟨idx, hy_idx⟩
        have hLt := idx.isLt
        rcases (show idx = i₀ ∨ idx = i₁ ∨ idx = i₂ by
          rcases (show idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 by omega) with h0 | h1 | h2
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Or.inl (Fin.ext h1))
          · exact Or.inr (Or.inr (Fin.ext h2))) with rfl | rfl | rfl
        · exact Or.inl hy_idx
        · exact Or.inr (Or.inl hy_idx)
        · exact Or.inr (Or.inr hy_idx)
      
      have hNe0_12 : ((S_T ∩ interior Δ_T) ∩ (P_of i₀ ∩ (P_of i₁ ∪ P_of i₂))).Nonempty :=
        isPreconnected_closed_iff.mp hPreconn (P_of i₀) (P_of i₁ ∪ P_of i₂)
          (hFanPkg i₀).2.2.1 ((hFanPkg i₁).2.2.1.union (hFanPkg i₂).2.2.1)
          (fun y hy => hSub3 y hy.1)
          ⟨_, hApexInSlice i₀⟩
          ⟨_, (hApexInSlice i₁).1, Or.inl (hApexInSlice i₁).2⟩
      have hNe01 : (P_of i₀ ∩ P_of i₁ ∩ interior Δ_T).Nonempty := by
        rcases hNe0_12 with ⟨z, ⟨_, hz_int⟩, ⟨hz0, hz1 | hz2⟩⟩
        · exact ⟨z, ⟨hz0, hz1⟩, hz_int⟩
        · exfalso
          have hmem : z ∈ (∅ : Set R3) := hDisj ▸ ⟨⟨hz0, hz2⟩, hz_int⟩
          exact hmem
      
      have hNe01_2 : ((S_T ∩ interior Δ_T) ∩ ((P_of i₀ ∪ P_of i₁) ∩ P_of i₂)).Nonempty :=
        isPreconnected_closed_iff.mp hPreconn (P_of i₀ ∪ P_of i₁) (P_of i₂)
          ((hFanPkg i₀).2.2.1.union (hFanPkg i₁).2.2.1) (hFanPkg i₂).2.2.1
          (fun y hy => by
            rcases hSub3 y hy.1 with h0 | h1 | h2
            · exact Or.inl (Or.inl h0)
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2)
          ⟨_, (hApexInSlice i₁).1, Or.inr (hApexInSlice i₁).2⟩
          ⟨_, hApexInSlice i₂⟩
      have hNe12 : (P_of i₁ ∩ P_of i₂ ∩ interior Δ_T).Nonempty := by
        rcases hNe01_2 with ⟨z, ⟨_, hz_int⟩, ⟨hz0 | hz1, hz2⟩⟩
        · exfalso
          have hmem : z ∈ (∅ : Set R3) := hDisj ▸ ⟨⟨hz0, hz2⟩, hz_int⟩
          exact hmem
        · exact ⟨z, ⟨hz1, hz2⟩, hz_int⟩
      obtain ⟨u₀₁, w₀₁, hu01_ne, hs01_mem, hmid01, hUniq01_0, hUniq01_1⟩ :=
        hPairChord i₀ i₁ hi01_ne hNe01
      obtain ⟨u₁₂, w₁₂, hu12_ne, hs12_mem, hmid12, hUniq12_1, hUniq12_2⟩ :=
        hPairChord i₁ i₂ hi12_ne hNe12
      let s₀₁ : Finset R3 := {u₀₁, w₀₁}
      let s₁₂ : Finset R3 := {u₁₂, w₁₂}
      have hs_ne : s₀₁ ≠ s₁₂ := by
        intro hEq
        change ({u₀₁, w₀₁} : Finset R3) = {u₁₂, w₁₂} at hEq
        have hu_mem : u₀₁ ∈ ({u₁₂, w₁₂} : Finset R3) := by
          rw [← hEq]; exact Finset.mem_insert_self u₀₁ {w₀₁}
        have hw_mem : w₀₁ ∈ ({u₁₂, w₁₂} : Finset R3) := by
          rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w₀₁)
        rw [Finset.mem_insert, Finset.mem_singleton] at hu_mem hw_mem
        have hSumEq : u₀₁ + w₀₁ = u₁₂ + w₁₂ := by
          rcases hu_mem with e1 | e1 <;> rcases hw_mem with e2 | e2
          · exact False.elim (hu01_ne (e1.trans e2.symm))
          · rw [e1, e2]
          · rw [e1, e2, add_comm]
          · exact False.elim (hu01_ne (e1.trans e2.symm))
        have hmid_in_2 : (1 / 2 : ℝ) • (u₀₁ + w₀₁) ∈ P_of i₂ := by
          rw [hSumEq]; exact hmid12.1.2
        have hmem : (1 / 2 : ℝ) • (u₀₁ + w₀₁) ∈ (∅ : Set R3) :=
          hDisj ▸ ⟨⟨hmid01.1.1, hmid_in_2⟩, hmid01.2⟩
        exact hmem
      have hPairSet : E_chords = {s₀₁, s₁₂} := by
        ext s
        rw [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hs
          rcases (hChords_iff s).mp hs with ⟨idx, k, rfl, hmid_int⟩
          rcases (hIntRimCore idx k hmid_int).1 with ⟨idx', hidx'_ne, hq1_p', hq2_p'⟩
          let fi := fans[idx.val]'idx.isLt
          let q₁ := fi.2[k.val]'k.isLt
          let q₂ := fi.2[(k.val + 1) % fi.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
          have hq1_p : q₁ ∈ P_of idx := ((hFanPkg idx).1.2.2.2.2.1 q₁ (List.getElem_mem _)).1
          have hq2_p : q₂ ∈ P_of idx := ((hFanPkg idx).1.2.2.2.2.1 q₂ (List.getElem_mem _)).1
          have hmid_p : (1 / 2 : ℝ) • (q₁ + q₂) ∈ P_of idx := by
            rw [smul_add]
            exact (hFanPkg idx).2.2.2 hq1_p hq2_p (by norm_num) (by norm_num) (by norm_num)
          have hmid_p' : (1 / 2 : ℝ) • (q₁ + q₂) ∈ P_of idx' := by
            rw [smul_add]
            exact (hFanPkg idx').2.2.2 hq1_p' hq2_p' (by norm_num) (by norm_num) (by norm_num)
          have hLt1 := idx.isLt; have hLt2 := idx'.isLt
          have hne_v : idx.val ≠ idx'.val := Fin.val_ne_of_ne hidx'_ne.symm
          rcases (show (idx = i₀ ∧ idx' = i₁) ∨ (idx = i₀ ∧ idx' = i₂) ∨
              (idx = i₁ ∧ idx' = i₀) ∨ (idx = i₁ ∧ idx' = i₂) ∨
              (idx = i₂ ∧ idx' = i₀) ∨ (idx = i₂ ∧ idx' = i₁) by
            rcases (show (idx.val = 0 ∧ idx'.val = 1) ∨ (idx.val = 0 ∧ idx'.val = 2) ∨
                (idx.val = 1 ∧ idx'.val = 0) ∨ (idx.val = 1 ∧ idx'.val = 2) ∨
                (idx.val = 2 ∧ idx'.val = 0) ∨ (idx.val = 2 ∧ idx'.val = 1) by omega) with
              ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inl ⟨Fin.ext a, Fin.ext b⟩
            · exact Or.inr (Or.inl ⟨Fin.ext a, Fin.ext b⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext a, Fin.ext b⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext a, Fin.ext b⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext a, Fin.ext b⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext a, Fin.ext b⟩))))) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (hUniq01_0 k hq1_p' hq2_p')
          · exfalso
            have hmem : (1 / 2 : ℝ) • (q₁ + q₂) ∈ (∅ : Set R3) :=
              hDisj ▸ ⟨⟨hmid_p, hmid_p'⟩, hmid_int⟩
            exact hmem
          · exact Or.inl (hUniq01_1 k hq1_p' hq2_p')
          · exact Or.inr (hUniq12_1 k hq1_p' hq2_p')
          · exfalso
            have hmem : (1 / 2 : ℝ) • (q₁ + q₂) ∈ (∅ : Set R3) :=
              hDisj ▸ ⟨⟨hmid_p', hmid_p⟩, hmid_int⟩
            exact hmem
          · exact Or.inr (hUniq12_2 k hq1_p' hq2_p')
        · rintro (rfl | rfl)
          · exact hs01_mem
          · exact hs12_mem
      rw [hPairSet, Finset.card_pair hs_ne, hLen3]

  rw [hVint_len, hEint_card]
  omega


theorem csus_single_tet_three_branch_slice_and_euler : ∀ (T : Tet3) (inV0 : Fin 4 → Bool) (ℓ_C ℓ_A ℓ_B : R3 →ᵃ[ℝ] ℝ) (target_sgn : ℝ),
      0 < tetDet T →
      (target_sgn = 1 ∨ target_sgn = -1) →
      (∃ i : Fin 4, inV0 i = true) →
      (∃ j : Fin 4, inV0 j = false) →
      (let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
       (∀ i : Fin 4, ℓ_C (vtx i) = if inV0 i then -(1 / 2 : ℝ) else (1 / 2 : ℝ)) →
       (∀ i : Fin 4, inV0 i = true → ℓ_B (vtx i) < 0) →
       (∀ i j : Fin 4, inV0 i = true → inV0 j = false →
         3 / 10 ≤ ℓ_C (vtx j) - ℓ_C (vtx i) ∧
         3 / 10 ≤ ℓ_A (vtx j) - ℓ_A (vtx i) ∧
         3 / 10 ≤ ℓ_B (vtx j) - ℓ_B (vtx i)) →
       (∀ k : Fin 4, (3 / 2 : ℝ) * ℓ_C (vtx k) ≤ ℓ_B (vtx k) - ℓ_A (vtx k)) →
       ∃ tris_T : List AnnTri3,
         let Δ_T := polyCellSet (tetCell T)
         let L_max : R3 → ℝ := fun y => max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
         let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
         let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
         let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
           ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
         tris_T ≠ [] ∧
         tris_T.Nodup ∧
         (annDirEdges tris_T).Nodup ∧
         (∀ τ ∈ tris_T, ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)) ∧
         (∀ τ₁ ∈ tris_T, ∀ τ₂ ∈ tris_T,
           annTriSet τ₁ ∩ annTriSet τ₂ =
             convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3))) ∧
         annSurfCarrier tris_T = {y : R3 | y ∈ Δ_T ∧ L_max y = 0} ∧
         (∀ τ ∈ tris_T,
           τ.1 ∈ interior Δ_T ∧ τ.2.1 ∈ Δ_T ∧ τ.2.2 ∈ Δ_T ∧
           (annTriSet τ ∩ (Δ_T \ interior Δ_T) =
             segment ℝ τ.2.1 τ.2.2 ∩ (Δ_T \ interior Δ_T)) ∧
           0 < target_sgn * det3Vec (τ.2.1 - τ.1) ξ_T (τ.2.2 - τ.1)) ∧
         (∀ v ∈ annSurfVerts tris_T, v ∉ interior Δ_T →
           (∃ i j : Fin 4, inV0 i = true ∧ inV0 j = false ∧
             v ∈ openSegment ℝ (vtx i) (vtx j) ∧ L_max v = 0) ∨
           (∃ m : Fin 4,
             let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
             v ∈ F_m ∧
             (∀ i : Fin 4, i ≠ m → ∀ j : Fin 4, j ≠ m → i ≠ j → v ∉ segment ℝ (vtx i) (vtx j)) ∧
             L_max v = 0)) ∧
         (∀ e : R3 × R3, e ∈ annBdryEdges tris_T ↔
           ∃ m : Fin 4,
             (∃ i ∈ Finset.univ.erase m, inV0 i = true) ∧
             (∃ j ∈ Finset.univ.erase m, inV0 j = false) ∧
             (let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
              let V0_m := (Finset.univ.erase m).filter (fun i => inV0 i = true)
              let V1_m := (Finset.univ.erase m).filter (fun j => inV0 j = false)
              let ξ_Fm : R3 := ((V1_m.card : ℝ)⁻¹ • ∑ j ∈ V1_m, vtx j) -
                ((V0_m.card : ℝ)⁻¹ • ∑ i ∈ V0_m, vtx i)
              e.1 ≠ e.2 ∧
              segment ℝ e.1 e.2 ⊆ F_m ∧
              target_sgn * det3Vec (vtx m - e.1) ξ_Fm (e.2 - e.1) < 0 ∧
              ((segment ℝ e.1 e.2 = {y ∈ F_m | ℓ_C y = 0 ∧ ℓ_A y ≤ 0}) ∨
               ((∃ y ∈ F_m, ℓ_A y = 0 ∧ ℓ_C y < 0 ∧ 0 ≤ ℓ_B y) ∧
                segment ℝ e.1 e.2 = {y ∈ F_m | ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y}) ∨
               ((∃ y ∈ F_m, ℓ_B y = 0 ∧ 0 < ℓ_A y) ∧
                segment ℝ e.1 e.2 = {y ∈ F_m | ℓ_B y = 0 ∧ 0 ≤ ℓ_A y})))) ∧
         (letI := Classical.decEq R3
          let V_int := (annSurfVerts tris_T).filter (fun v =>
            @decide (v ∈ interior Δ_T) (Classical.propDecidable _))
          let E_int := ((annDirEdges tris_T).toFinset.image (fun e => ({e.1, e.2} : Finset R3))).filter
            (fun s => @decide (∃ e ∈ annDirEdges tris_T, s = {e.1, e.2} ∧
              (1 / 2 : ℝ) • (e.1 + e.2) ∈ interior Δ_T) (Classical.propDecidable _))
          (V_int.length : ℤ) - (E_int.card : ℤ) + (tris_T.length : ℤ) = 1)) :=
by
  classical
  intro T inV0 ℓ_C ℓ_A ℓ_B target_sgn hDet hSgn hexV0 hexV1
  dsimp only
  intro hℓC_vtx hℓB_V0 hSlope hDom
  let vtx : Fin 4 → R3 := ![T.1, T.2.1, T.2.2.1, T.2.2.2]
  let Δ_T := polyCellSet (tetCell T)
  let L_max : R3 → ℝ := fun y => max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y)
  let V0_fin := (Finset.univ : Finset (Fin 4)).filter (fun i => inV0 i = true)
  let V1_fin := (Finset.univ : Finset (Fin 4)).filter (fun j => inV0 j = false)
  let ξ_T : R3 := ((V1_fin.card : ℝ)⁻¹ • ∑ j ∈ V1_fin, vtx j) -
    ((V0_fin.card : ℝ)⁻¹ • ∑ i ∈ V0_fin, vtx i)
  let P_C := {y : R3 | y ∈ Δ_T ∧ ℓ_C y = 0 ∧ ℓ_A y ≤ 0}
  let P_A := {y : R3 | y ∈ Δ_T ∧ ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y}
  let P_B := {y : R3 | y ∈ Δ_T ∧ ℓ_B y = 0 ∧ 0 ≤ ℓ_A y}
  let S_T := {y : R3 | y ∈ Δ_T ∧ L_max y = 0}

  obtain ⟨⟨b_aff, hb_sum, hb_vtx, hΔ_eq₀, hInt_eq₀, hComp_Δ, hFm_eq₀⟩,
      hDom_all, hS_union₀, hInt_ne, hPreconn, hClos, hVertStrat,
      hSlope_C, hSlope_A, hSlope_B,
      ⟨proj_lin, κ_det, hκ_pos, hproj_ξ, hdet_eq, hInj_proj, hSec, hBall_proj⟩⟩ :=
    tst_tet_bary_frame_and_ray_reduction T inV0 ℓ_C ℓ_A ℓ_B target_sgn
      hDet hSgn hexV0 hexV1 hℓC_vtx hℓB_V0 hSlope hDom

  have hΔ_eq : Δ_T = {y : R3 | ∀ k : Fin 4, 0 ≤ b_aff k y} := hΔ_eq₀
  have hInt_eq : interior Δ_T = {y : R3 | ∀ k : Fin 4, 0 < b_aff k y} := hInt_eq₀
  have hFm_eq : ∀ m : Fin 4,
      convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3) =
        {y : R3 | y ∈ Δ_T ∧ b_aff m y = 0} := hFm_eq₀
  have hS_union : S_T = P_C ∪ {y : R3 | y ∈ P_A ∧ ∃ z ∈ P_A, ℓ_C z < 0} ∪
      {y : R3 | y ∈ P_B ∧ ∃ z ∈ P_B, 0 < ℓ_A z} := hS_union₀
  clear hΔ_eq₀ hInt_eq₀ hFm_eq₀ hS_union₀ hproj_ξ

  have hFace :=
    tst_mixed_face_canonical_segments_and_sign T inV0 ℓ_C ℓ_A ℓ_B target_sgn
      hDet hSgn hexV0 hexV1 hℓC_vtx hℓB_V0 hSlope hDom

  obtain ⟨sec_C, hSec_C1, hSec_C2⟩ := hSec ℓ_C (by linarith)
  obtain ⟨sec_A, hSec_A1, hSec_A2⟩ := hSec ℓ_A (by linarith)
  obtain ⟨sec_B, hSec_B1, hSec_B2⟩ := hSec ℓ_B (by linarith)

  
  have hPC_sub : P_C ⊆ S_T := by
    rintro y ⟨hyΔ, hC0, hAle⟩
    refine ⟨hyΔ, ?_⟩
    show max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) = 0
    have hmin : min (ℓ_A y) (ℓ_B y) ≤ 0 := le_trans (min_le_left _ _) hAle
    rw [hC0]
    exact max_eq_right hmin

  have hPA_sub : P_A ⊆ S_T := by
    rintro y ⟨hyΔ, hA0, hCle, hBge⟩
    refine ⟨hyΔ, ?_⟩
    show max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) = 0
    have hmin : min (ℓ_A y) (ℓ_B y) = 0 := by rw [hA0]; exact min_eq_left hBge
    rw [hmin]
    exact max_eq_left hCle

  have hPB_sub : P_B ⊆ S_T := by
    rintro y ⟨hyΔ, hB0, hAge⟩
    refine ⟨hyΔ, ?_⟩
    show max (min (ℓ_A y) (ℓ_B y)) (ℓ_C y) = 0
    have hdom_y := hDom_all y hyΔ
    have hCle : ℓ_C y ≤ 0 := by linarith
    have hmin : min (ℓ_A y) (ℓ_B y) = 0 := by rw [hB0]; exact min_eq_right hAge
    rw [hmin]
    exact max_eq_left hCle

  
  have hAffShift : ∀ (f : R3 →ᵃ[ℝ] ℝ) (x v : R3) (c : ℝ),
      f (x + c • v) = f x + c * f.linear v := by
    intro f x v c
    have h : x + c • v = (c • v) +ᵥ x := by rw [vadd_eq_add, add_comm]
    rw [h, AffineMap.map_vadd, vadd_eq_add, map_smul, smul_eq_mul, add_comm]

  have hAffDiff : ∀ (f : R3 →ᵃ[ℝ] ℝ) (x y : R3),
      f.linear (y - x) = f y - f x := by
    intro f x y
    have h := AffineMap.linear_apply_vsub f y x
    simpa only [vsub_eq_sub] using h

  have hAffBary : ∀ (f : R3 →ᵃ[ℝ] ℝ) (y : R3),
      f y = ∑ k : Fin 4, b_aff k y * f (vtx k) := by
    intro f y
    obtain ⟨h1, hy_eq⟩ := hb_sum y
    have hdiff : y - vtx 0 = ∑ k : Fin 4, b_aff k y • (vtx k - vtx 0) := by
      calc y - vtx 0
          = (∑ k : Fin 4, b_aff k y • vtx k) - (∑ k : Fin 4, b_aff k y) • vtx 0 := by
              rw [hy_eq, h1, one_smul]
        _ = (∑ k : Fin 4, b_aff k y • vtx k) - ∑ k : Fin 4, b_aff k y • vtx 0 := by
              rw [Finset.sum_smul]
        _ = ∑ k : Fin 4, b_aff k y • (vtx k - vtx 0) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [smul_sub]
    have hvadd_f : f y = f.linear (y - vtx 0) + f (vtx 0) := by
      conv_lhs => rw [show y = (y - vtx 0) +ᵥ vtx 0 by simp [vadd_eq_add]]
      rw [AffineMap.map_vadd, vadd_eq_add]
    calc f y = f.linear (y - vtx 0) + f (vtx 0) := hvadd_f
      _ = f.linear (∑ k : Fin 4, b_aff k y • (vtx k - vtx 0)) + (∑ k : Fin 4, b_aff k y) * f (vtx 0) := by
            rw [hdiff, h1, one_mul]
      _ = (∑ k : Fin 4, b_aff k y * (f (vtx k) - f (vtx 0))) + ∑ k : Fin 4, b_aff k y * f (vtx 0) := by
            rw [map_sum, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_smul, smul_eq_mul, hAffDiff]
      _ = ∑ k : Fin 4, b_aff k y * f (vtx k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring

  let toIneq2D : ((ℝ × ℝ) →ᵃ[ℝ] ℝ) → ((ℝ × ℝ) × ℝ) :=
    fun g => ((g.linear (1, 0), g.linear (0, 1)), g (0, 0))

  have hEval2D : ∀ (g : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (p : ℝ × ℝ),
      (toIneq2D g).1.1 * p.1 + (toIneq2D g).1.2 * p.2 + (toIneq2D g).2 = g p := by
    intro g p
    have hp : p = (p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ))) +ᵥ ((0 : ℝ), (0 : ℝ)) := by
      ext <;> simp [vadd_eq_add]
    conv_rhs => rw [hp]
    rw [AffineMap.map_vadd, map_add, map_smul, map_smul]
    dsimp only [toIneq2D]
    simp [smul_eq_mul]
    ring

  have hBdd_Δ2D : Bornology.IsBounded (proj_lin '' Δ_T) :=
    (hComp_Δ.image proj_lin.continuous_of_finiteDimensional).isBounded

  
  have hLiftBranch :
      ∀ (P_r : Set R3) (ℓ_r : R3 →ᵃ[ℝ] ℝ) (sec_r : (ℝ × ℝ) →ᵃ[ℝ] R3)
        (extra_r : List (R3 →ᵃ[ℝ] ℝ)),
        P_r ⊆ S_T →
        (∀ y : R3, y ∈ P_r ↔
          ℓ_r y = 0 ∧ (∀ k : Fin 4, 0 ≤ b_aff k y) ∧ (∀ g ∈ extra_r, 0 ≤ g y)) →
        (∀ i j : Fin 4, inV0 i = true → inV0 j = false → 3 / 10 ≤ ℓ_r (vtx j) - ℓ_r (vtx i)) →
        (∀ p : ℝ × ℝ, ℓ_r (sec_r p) = 0 ∧ proj_lin (sec_r p) = p) →
        (∀ y : R3, ℓ_r y = 0 → sec_r (proj_lin y) = y) →
        (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
          ∀ y ∈ P_r, a * (proj_lin y).1 + b * (proj_lin y).2 + c = 0) ∨
        (∃ (c_Q : ℝ × ℝ) (Q : List (ℝ × ℝ)),
          ((∀ q ∈ P_r, ∀ g₁ ∈ extra_r, ∀ g₂ ∈ extra_r, g₁ ≠ g₂ →
              g₁ q = 0 → g₂ q = 0 → q ∉ interior Δ_T) →
            tst_IsLiftedPolyFan Δ_T P_r ξ_T target_sgn (sec_r c_Q) (Q.map sec_r)) ∧
          (∀ L : R3 →ᵃ[ℝ] ℝ, (∀ y ∈ P_r, 0 ≤ L y) →
            (∃ z : R3, ℓ_r z = 0 ∧ L z ≠ 0) → 0 < L (sec_r c_Q))) := by
    intro P_r ℓ_r sec_r extra_r hPr_sub hPr_char hSlope_r hSec_r1 hSec_r2
    let baryList : List (R3 →ᵃ[ℝ] ℝ) := [b_aff 0, b_aff 1, b_aff 2, b_aff 3]
    let fs_r : List (R3 →ᵃ[ℝ] ℝ) := baryList ++ extra_r
    let ineqs_r : List ((ℝ × ℝ) × ℝ) := fs_r.map (fun f => toIneq2D (f.comp sec_r))
    let Ω_r : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∀ h ∈ ineqs_r, 0 ≤ h.1.1 * p.1 + h.1.2 * p.2 + h.2}
    have hInj_sec : Function.Injective sec_r :=
      Function.LeftInverse.injective (fun p => (hSec_r1 p).2)
    have hMem_bary : ∀ (f : R3 →ᵃ[ℝ] ℝ), f ∈ baryList ↔ ∃ k : Fin 4, f = b_aff k := by
      intro f
      simp only [baryList, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨k, rfl⟩
        fin_cases k <;> simp
    have hMem_Ω : ∀ p : ℝ × ℝ, p ∈ Ω_r ↔ sec_r p ∈ P_r := by
      intro p
      rw [hPr_char]
      constructor
      · intro hp
        refine ⟨(hSec_r1 p).1, ?_, ?_⟩
        · intro k
          have hf : b_aff k ∈ fs_r := List.mem_append_left _ ((hMem_bary _).mpr ⟨k, rfl⟩)
          have hh : toIneq2D ((b_aff k).comp sec_r) ∈ ineqs_r := List.mem_map_of_mem hf
          have h0 := hp _ hh
          rwa [hEval2D] at h0
        · intro g hg
          have hf : g ∈ fs_r := List.mem_append_right _ hg
          have hh : toIneq2D (g.comp sec_r) ∈ ineqs_r := List.mem_map_of_mem hf
          have h0 := hp _ hh
          rwa [hEval2D] at h0
      · rintro ⟨_, hb0, hg0⟩ h hh
        rcases List.mem_map.mp hh with ⟨f, hf, rfl⟩
        rw [hEval2D]
        rcases List.mem_append.mp hf with hfb | hfe
        · rcases (hMem_bary f).mp hfb with ⟨k, rfl⟩
          exact hb0 k
        · exact hg0 f hfe
    have hΩ_sub : Ω_r ⊆ proj_lin '' Δ_T := by
      intro p hp
      have hyS : sec_r p ∈ S_T := hPr_sub ((hMem_Ω p).mp hp)
      exact ⟨sec_r p, hyS.1, (hSec_r1 p).2⟩
    have hBdd_Ω : Bornology.IsBounded Ω_r := hBdd_Δ2D.subset hΩ_sub
    rcases tst_bounded_poly2d_cyclic_fan_and_supporting_faces ineqs_r hBdd_Ω with
      ⟨a, b, c, hab, hLine⟩ |
      ⟨c_Q, Q, hQ_len, hQ_nodup, hcQ_int₀, hQ_mem, hQ_det, hΩ_cov₀, hΩ_inter, hStrict_cQ, hSupp2D⟩
    · left
      refine ⟨a, b, c, hab, fun y hy => ?_⟩
      have hly : ℓ_r y = 0 := (hPr_char y).mp hy |>.1
      have hpΩ : proj_lin y ∈ Ω_r := by
        rw [hMem_Ω, hSec_r2 y hly]
        exact hy
      exact hLine (proj_lin y) hpΩ
    · right
      have hcQ_int : c_Q ∈ interior Ω_r := hcQ_int₀
      have hΩ_cov : Ω_r = (⋃ i : Fin Q.length,
          triHull2D (c_Q, Q[i.val]'i.isLt,
            Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := hΩ_cov₀
      have hcQ_Ω : c_Q ∈ Ω_r := interior_subset hcQ_int
      have hb_Pr : sec_r c_Q ∈ P_r := (hMem_Ω c_Q).mp hcQ_Ω
      have hStrictL : ∀ L : R3 →ᵃ[ℝ] ℝ, (∀ y ∈ P_r, 0 ≤ L y) →
          (∃ z : R3, ℓ_r z = 0 ∧ L z ≠ 0) → 0 < L (sec_r c_Q) := by
        intro L hL_nonneg ⟨z, hlz, hLz⟩
        let g := L.comp sec_r
        let a := (toIneq2D g).1.1
        let b := (toIneq2D g).1.2
        let c := (toIneq2D g).2
        have hOnΩ : ∀ p ∈ Ω_r, 0 ≤ a * p.1 + b * p.2 + c := by
          intro p hp
          dsimp only [a, b, c]
          rw [hEval2D]
          exact hL_nonneg (sec_r p) ((hMem_Ω p).mp hp)
        by_cases hab : a ≠ 0 ∨ b ≠ 0
        · have hpos := hStrict_cQ a b c hab hOnΩ
          dsimp only [a, b, c] at hpos
          rwa [hEval2D] at hpos
        · have ha0 : a = 0 := by by_contra h; exact hab (Or.inl h)
          have hb0 : b = 0 := by by_contra h; exact hab (Or.inr h)
          have hc0 : 0 ≤ c := by
            have h0 := hOnΩ c_Q hcQ_Ω
            rw [ha0, hb0] at h0
            linarith
          have hcz : c = L z := by
            have h1 := hEval2D g (proj_lin z)
            change a * (proj_lin z).1 + b * (proj_lin z).2 + c = L (sec_r (proj_lin z)) at h1
            rw [ha0, hb0, zero_mul, zero_mul, add_zero, zero_add, hSec_r2 z hlz] at h1
            exact h1
          have hc_ne : c ≠ 0 := by rw [hcz]; exact hLz
          have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_ne)
          have hccQ := hEval2D g c_Q
          change a * c_Q.1 + b * c_Q.2 + c = L (sec_r c_Q) at hccQ
          rw [ha0, hb0, zero_mul, zero_mul, add_zero, zero_add] at hccQ
          rwa [← hccQ]
      refine ⟨c_Q, Q, ?_, hStrictL⟩
      intro hExtra_bdry
      let b_r := sec_r c_Q
      let Q_r := Q.map sec_r
      have hQr_len : Q_r.length = Q.length := List.length_map _
      have h3_Qr : 3 ≤ Q_r.length := by rw [hQr_len]; exact hQ_len
      have hQr_nodup : Q_r.Nodup := hQ_nodup.map hInj_sec
      
      have hb_int : b_r ∈ interior Δ_T := by
        rw [hInt_eq]
        intro k
        have hk_nonneg : ∀ y ∈ P_r, 0 ≤ b_aff k y := fun y hy => ((hPr_char y).mp hy).2.1 k
        by_cases hMixed : (∃ i ∈ Finset.univ.erase k, inV0 i = true) ∧
            (∃ j ∈ Finset.univ.erase k, inV0 j = false)
        · rcases hMixed with ⟨⟨i, hi_er, hi0⟩, ⟨j, hj_er, hj1⟩⟩
          have hik : i ≠ k := (Finset.mem_erase.mp hi_er).1
          have hjk : j ≠ k := (Finset.mem_erase.mp hj_er).1
          have hsl : 3 / 10 ≤ ℓ_r (vtx j) - ℓ_r (vtx i) := hSlope_r i j hi0 hj1
          have hdiff_ne : ℓ_r (vtx j) - ℓ_r (vtx i) ≠ 0 := by linarith
          let t := -ℓ_r (vtx k) / (ℓ_r (vtx j) - ℓ_r (vtx i))
          let z := vtx k + t • (vtx j - vtx i)
          have hlz : ℓ_r z = 0 := by
            dsimp only [z, t]
            rw [hAffShift, hAffDiff]
            field_simp [hdiff_ne]
            ring
          have hbz : b_aff k z = 1 := by
            dsimp only [z]
            rw [hAffShift, hAffDiff, hb_vtx k k, hb_vtx k j, hb_vtx k i]
            simp [hik.symm, hjk.symm]
          exact hStrictL (b_aff k) hk_nonneg ⟨z, hlz, by rw [hbz]; norm_num⟩
        · have hUnmixed : (∀ i ∈ Finset.univ.erase k, inV0 i = true) ∨
              (∀ j ∈ Finset.univ.erase k, inV0 j = false) := by
            by_cases h1 : ∃ i ∈ Finset.univ.erase k, inV0 i = true
            · left
              intro j hj
              cases hbj : inV0 j
              · exact False.elim (hMixed ⟨h1, ⟨j, hj, hbj⟩⟩)
              · rfl
            · right
              intro j hj
              cases hbj : inV0 j
              · rfl
              · exact False.elim (h1 ⟨j, hj, hbj⟩)
          have hge : 0 ≤ b_aff k b_r := hk_nonneg b_r hb_Pr
          rcases lt_or_eq_of_le hge with hpos | heq0
          · exact hpos
          · exfalso
            have hb_ST : b_r ∈ S_T := hPr_sub hb_Pr
            have hb_Fm : b_r ∈ convexHull ℝ ((Finset.univ.erase k).image vtx : Set R3) := by
              rw [hFm_eq k]
              exact ⟨hb_ST.1, heq0.symm⟩
            exact (hFace k).1 hUnmixed b_r hb_Fm hb_ST.2
      
      have hQr_mem : ∀ q ∈ Q_r, q ∈ P_r ∧ q ∉ interior Δ_T := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨q₂, hq₂Q, rfl⟩
        obtain ⟨hq₂Ω, h₁, hh₁, h₂, hh₂, hdet_ne, hz₁, hz₂⟩ := hQ_mem q₂ hq₂Q
        have hq_Pr : sec_r q₂ ∈ P_r := (hMem_Ω q₂).mp hq₂Ω
        refine ⟨hq_Pr, ?_⟩
        have hh_ne : h₁ ≠ h₂ := by
          intro hEq
          rw [hEq] at hdet_ne
          ring_nf at hdet_ne
          exact hdet_ne rfl
        rcases List.mem_map.mp hh₁ with ⟨f₁, hf₁, rfl⟩
        rcases List.mem_map.mp hh₂ with ⟨f₂, hf₂, rfl⟩
        rw [hEval2D] at hz₁
        rw [hEval2D] at hz₂
        change f₁ (sec_r q₂) = 0 at hz₁
        change f₂ (sec_r q₂) = 0 at hz₂
        rcases List.mem_append.mp hf₁ with hfb₁ | hfe₁
        · rcases (hMem_bary f₁).mp hfb₁ with ⟨k, rfl⟩
          intro hint
          rw [hInt_eq] at hint
          linarith [hint k]
        · rcases List.mem_append.mp hf₂ with hfb₂ | hfe₂
          · rcases (hMem_bary f₂).mp hfb₂ with ⟨k, rfl⟩
            intro hint
            rw [hInt_eq] at hint
            linarith [hint k]
          · have hf_ne : f₁ ≠ f₂ := fun hEq => hh_ne (by rw [hEq])
            exact hExtra_bdry (sec_r q₂) hq_Pr f₁ hfe₁ f₂ hfe₂ hf_ne hz₁ hz₂
      have hb_not_Qr : b_r ∉ Q_r := fun hmem => (hQr_mem b_r hmem).2 hb_int
      let tris := pullbackStarTris b_r Q_r
      have hTriAt : ∀ i : Fin Q.length,
          annTriSet (b_r, sec_r (Q[i.val]'i.isLt),
            sec_r (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
          sec_r '' triHull2D (c_Q, Q[i.val]'i.isLt,
            Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        intro i
        dsimp only [annTriSet, triHull2D, b_r]
        rw [AffineMap.image_convexHull]
        congr 1
        ext x
        simp
      have hMem_tris : ∀ τ : AnnTri3, τ ∈ tris ↔ ∃ i : Fin Q.length,
          τ = (b_r, sec_r (Q[i.val]'i.isLt),
            sec_r (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
        intro τ
        dsimp only [tris, pullbackStarTris]
        rw [List.mem_map]
        constructor
        · rintro ⟨j, _, rfl⟩
          refine ⟨⟨j.val, by rw [← hQr_len]; exact j.isLt⟩, ?_⟩
          simp [Q_r, hQr_len]
        · rintro ⟨i, rfl⟩
          refine ⟨⟨i.val, by rw [hQr_len]; exact i.isLt⟩, List.mem_finRange _, ?_⟩
          simp [Q_r, hQr_len]
      have hPr_carr : P_r = annSurfCarrier tris := by
        ext y
        rw [annSurfCarrier, Set.mem_ofPred_eq]
        constructor
        · intro hy
          have hly : ℓ_r y = 0 := ((hPr_char y).mp hy).1
          have hp : proj_lin y ∈ Ω_r := by rw [hMem_Ω, hSec_r2 y hly]; exact hy
          rw [hΩ_cov, Set.mem_iUnion] at hp
          rcases hp with ⟨i, hi⟩
          refine ⟨_, (hMem_tris _).mpr ⟨i, rfl⟩, ?_⟩
          rw [hTriAt i]
          exact ⟨proj_lin y, hi, hSec_r2 y hly⟩
        · rintro ⟨τ, hτ, hyτ⟩
          rcases (hMem_tris τ).mp hτ with ⟨i, rfl⟩
          rw [hTriAt i] at hyτ
          rcases hyτ with ⟨p, hp, rfl⟩
          have hpΩ : p ∈ Ω_r := by rw [hΩ_cov]; exact Set.mem_iUnion.mpr ⟨i, hp⟩
          exact (hMem_Ω p).mp hpΩ
      have hInjGetQr : Function.Injective (fun k : Fin Q_r.length => Q_r[k.val]'k.isLt) :=
        List.nodup_iff_injective_get.mp hQr_nodup
      
      have hTris_nodup : tris.Nodup := by
        dsimp only [tris, pullbackStarTris]
        refine (List.nodup_finRange Q_r.length).map ?_
        intro i j hij
        have hEq1 : Q_r[i.val]'i.isLt = Q_r[j.val]'j.isLt :=
          (Prod.mk.inj (Prod.mk.inj hij).2).1
        exact hInjGetQr hEq1
      
      have hEdges_nodup : (annDirEdges tris).Nodup := by
        dsimp only [annDirEdges, tris, pullbackStarTris]
        rw [List.flatMap_map, List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro i _
          have hbi : b_r ≠ Q_r[i.val]'i.isLt := fun h => hb_not_Qr (h ▸ List.getElem_mem _)
          have hbi1 : b_r ≠ Q_r[(i.val + 1) % Q_r.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
            fun h => hb_not_Qr (h ▸ List.getElem_mem _)
          rw [List.nodup_cons, List.nodup_cons]
          refine ⟨?_, ?_, List.nodup_singleton _⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or]
            exact ⟨fun h => hbi h.1, fun h => hbi1 h.1⟩
          · simp only [List.mem_singleton, Prod.mk.injEq]
            exact fun h => hbi1 h.2.symm
        · refine (List.nodup_finRange Q_r.length).pairwise_of_forall_ne fun i _ j _ hij => ?_
          change List.Disjoint _ _
          rw [List.disjoint_left]
          intro e hei hej
          have hbi : ∀ k : Fin Q_r.length, Q_r[k.val]'k.isLt ≠ b_r :=
            fun k h => hb_not_Qr (h ▸ List.getElem_mem _)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hei hej
          rcases hei with rfl | rfl | rfl <;> rcases hej with hEq | hEq | hEq
          · exact hij (hInjGetQr (Prod.mk.inj hEq).2)
          · exact hbi j (Prod.mk.inj hEq).1.symm
          · exact hbi ⟨(j.val + 1) % Q_r.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
              (Prod.mk.inj hEq).1.symm
          · exact hbi i (Prod.mk.inj hEq).1
          · exact hij (hInjGetQr (Prod.mk.inj hEq).1)
          · exact hbi ⟨(i.val + 1) % Q_r.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
              (Prod.mk.inj hEq).2
          · exact hbi j (Prod.mk.inj hEq).2.symm
          · exact hbi ⟨(j.val + 1) % Q_r.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
              (Prod.mk.inj hEq).2.symm
          · have hIdxEq : (⟨(i.val + 1) % Q_r.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
                Fin Q_r.length) =
              ⟨(j.val + 1) % Q_r.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ :=
              hInjGetQr (Prod.mk.inj hEq).1
            have hmod : (i.val + 1) % Q_r.length = (j.val + 1) % Q_r.length :=
              Fin.mk.inj hIdxEq
            have hiLt := i.isLt
            have hjLt := j.isLt
            by_cases hi_eq : i.val + 1 = Q_r.length <;> by_cases hj_eq : j.val + 1 = Q_r.length
            · exact hij (Fin.ext (by omega))
            · have hj_lt : j.val + 1 < Q_r.length := by omega
              rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj_lt] at hmod
              omega
            · have hi_lt : i.val + 1 < Q_r.length := by omega
              rw [hj_eq, Nat.mod_self, Nat.mod_eq_of_lt hi_lt] at hmod
              omega
            · have hi_lt : i.val + 1 < Q_r.length := by omega
              have hj_lt : j.val + 1 < Q_r.length := by omega
              rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod
              exact hij (Fin.ext (by omega))
      
      have hTris_props : ∀ τ ∈ tris,
          ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) ∧
          τ.1 = b_r ∧ τ.2.1 ∈ Q_r ∧ τ.2.2 ∈ Q_r ∧
          (annTriSet τ ∩ (Δ_T \ interior Δ_T) =
            segment ℝ τ.2.1 τ.2.2 ∩ (Δ_T \ interior Δ_T)) ∧
          0 < target_sgn * det3Vec (τ.2.1 - τ.1) ξ_T (τ.2.2 - τ.1) := by
        intro τ hτ
        rcases (hMem_tris τ).mp hτ with ⟨i, rfl⟩
        let q₁ := Q[i.val]'i.isLt
        let q₂ := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        obtain ⟨hdet2, hNotCol2⟩ := hQ_det i
        have hq₁_Qr : sec_r q₁ ∈ Q_r := List.mem_map_of_mem (List.getElem_mem _)
        have hq₂_Qr : sec_r q₂ ∈ Q_r := List.mem_map_of_mem (List.getElem_mem _)
        refine ⟨?_, rfl, hq₁_Qr, hq₂_Qr, ?_, ?_⟩
        · intro hCol3
          apply hNotCol2
          rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol3 ⊢
          rcases hCol3 with ⟨p₀, v, hpv⟩
          refine ⟨proj_lin p₀, proj_lin v, ?_⟩
          intro p hp
          have hp_img : ∃ x ∈ ({b_r, sec_r q₁, sec_r q₂} : Set R3), proj_lin x = p := by
            rcases hp with hp1 | hp2 | hp3
            · exact ⟨b_r, Or.inl rfl, (hSec_r1 c_Q).2.trans hp1.symm⟩
            · exact ⟨sec_r q₁, Or.inr (Or.inl rfl), (hSec_r1 q₁).2.trans hp2.symm⟩
            · have hp3' : p = q₂ := hp3
              exact ⟨sec_r q₂, Or.inr (Or.inr rfl), (hSec_r1 q₂).2.trans hp3'.symm⟩
          rcases hp_img with ⟨x, hx, rfl⟩
          rcases hpv x hx with ⟨r, rfl⟩
          refine ⟨r, ?_⟩
          simp [vadd_eq_add, map_add, map_smul]
        · ext y
          constructor
          · rintro ⟨hyτ, hyΔ, hyNotInt⟩
            refine ⟨?_, hyΔ, hyNotInt⟩
            rw [hInt_eq] at hyNotInt
            simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hyNotInt
            rcases hyNotInt with ⟨m, hm_le⟩
            rw [hΔ_eq] at hyΔ
            have hm_zero : b_aff m y = 0 := le_antisymm hm_le (hyΔ m)
            have hJoin : annTriSet (b_r, sec_r q₁, sec_r q₂) =
                convexJoin ℝ {b_r} (segment ℝ (sec_r q₁) (sec_r q₂)) := by
              dsimp only [annTriSet]
              rw [convexHull_insert ⟨sec_r q₁, Or.inl rfl⟩, convexHull_pair]
            rw [hJoin, mem_convexJoin] at hyτ
            rcases hyτ with ⟨a_pt, ha_pt, z, hz_seg, hy_az⟩
            have ha_eq : a_pt = b_r := ha_pt
            subst ha_eq
            rw [segment_eq_image] at hy_az
            rcases hy_az with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
            change b_aff m ((1 - θ) • b_r + θ • z) = 0 at hm_zero
            rw [Convex.combo_affine_apply (by ring)] at hm_zero
            simp only [smul_eq_mul] at hm_zero
            have hm_br : 0 < b_aff m b_r := by
              rw [hInt_eq] at hb_int
              exact hb_int m
            have hz_Δ : z ∈ Δ_T := by
              have hsub : segment ℝ (sec_r q₁) (sec_r q₂) ⊆ Δ_T := by
                rw [← convexHull_pair]
                refine convexHull_min ?_ (by
                  rw [hΔ_eq]
                  intro u hu v hv α β hα hβ hαβ k
                  have h := Convex.combo_affine_apply (f := b_aff k) (x := u) (y := v) hαβ
                  simp only [smul_eq_mul] at h
                  rw [h]
                  exact add_nonneg (mul_nonneg hα (hu k)) (mul_nonneg hβ (hv k)))
                rintro u (rfl | hu')
                · exact (hPr_sub (hQr_mem _ hq₁_Qr).1).1
                · have hu'' : u = sec_r q₂ := hu'
                  subst hu''
                  exact (hPr_sub (hQr_mem _ hq₂_Qr).1).1
              exact hsub hz_seg
            have hm_z : 0 ≤ b_aff m z := by rw [hΔ_eq] at hz_Δ; exact hz_Δ m
            have hθ_eq1 : θ = 1 := by nlinarith
            subst hθ_eq1
            simpa using hz_seg
          · rintro ⟨hy_seg, hy_bdry⟩
            refine ⟨?_, hy_bdry⟩
            dsimp only [annTriSet]
            rw [← convexHull_pair] at hy_seg
            exact convexHull_mono (by intro x hx; exact Or.inr hx) hy_seg
        · rw [hdet_eq]
          have hp1 : proj_lin (sec_r q₁ - b_r) = q₁ - c_Q := by
            dsimp only [b_r]
            rw [map_sub, (hSec_r1 q₁).2, (hSec_r1 c_Q).2]
          have hp2 : proj_lin (sec_r q₂ - b_r) = q₂ - c_Q := by
            dsimp only [b_r]
            rw [map_sub, (hSec_r1 q₂).2, (hSec_r1 c_Q).2]
          rw [hp1, hp2]
          exact mul_pos hκ_pos hdet2
      
      have hTris_inter : ∀ τ₁ ∈ tris, ∀ τ₂ ∈ tris,
          annTriSet τ₁ ∩ annTriSet τ₂ =
            convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) := by
        intro τ₁ hτ₁ τ₂ hτ₂
        rcases (hMem_tris τ₁).mp hτ₁ with ⟨i, rfl⟩
        rcases (hMem_tris τ₂).mp hτ₂ with ⟨j, rfl⟩
        rw [hTriAt i, hTriAt j, ← Set.image_inter hInj_sec, hΩ_inter i j,
          AffineMap.image_convexHull, Set.image_inter hInj_sec]
        congr 1
        have hSet : ∀ (a b c : ℝ × ℝ),
            sec_r '' ({a, b, c} : Set (ℝ × ℝ)) = {sec_r a, sec_r b, sec_r c} := by
          intro a b c
          ext x
          simp
        rw [hSet, hSet]
      
      have hTris_supp : ∀ L : R3 →ᵃ[ℝ] ℝ, (∀ y ∈ P_r, 0 ≤ L y) → 0 < L b_r →
          ({y ∈ P_r | L y = 0} = ∅ ∨
           (∃ q ∈ Q_r, {y ∈ P_r | L y = 0} = {q}) ∨
           (∃ i : Fin Q_r.length,
             {y ∈ P_r | L y = 0} =
               segment ℝ (Q_r[i.val]'i.isLt)
                 (Q_r[(i.val + 1) % Q_r.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) := by
        intro L hL_nonneg hL_pos
        let g := L.comp sec_r
        let a := (toIneq2D g).1.1
        let b := (toIneq2D g).1.2
        let c := (toIneq2D g).2
        have hOnΩ : ∀ p ∈ Ω_r, 0 ≤ a * p.1 + b * p.2 + c := by
          intro p hp
          dsimp only [a, b, c]
          rw [hEval2D]
          exact hL_nonneg (sec_r p) ((hMem_Ω p).mp hp)
        have hcQ_pos : 0 < a * c_Q.1 + b * c_Q.2 + c := by
          dsimp only [a, b, c]
          rw [hEval2D]
          exact hL_pos
        have hZ_eq : {y ∈ P_r | L y = 0} =
            sec_r '' {p ∈ Ω_r | a * p.1 + b * p.2 + c = 0} := by
          ext y
          constructor
          · rintro ⟨hyP, hLy⟩
            have hly : ℓ_r y = 0 := ((hPr_char y).mp hyP).1
            refine ⟨proj_lin y, ⟨?_, ?_⟩, hSec_r2 y hly⟩
            · rw [hMem_Ω, hSec_r2 y hly]; exact hyP
            · dsimp only [a, b, c]
              rw [hEval2D]
              change L (sec_r (proj_lin y)) = 0
              rw [hSec_r2 y hly]
              exact hLy
          · rintro ⟨p, ⟨hpΩ, hp0⟩, rfl⟩
            refine ⟨(hMem_Ω p).mp hpΩ, ?_⟩
            dsimp only [a, b, c] at hp0
            rwa [hEval2D] at hp0
        rcases hSupp2D a b c hOnΩ hcQ_pos with hEmpty | ⟨q₂, hq₂Q, hSing⟩ | ⟨i, hSeg⟩
        · left
          change {p ∈ Ω_r | a * p.1 + b * p.2 + c = 0} = ∅ at hEmpty
          rw [hZ_eq, hEmpty, Set.image_empty]
        · right; left
          change {p ∈ Ω_r | a * p.1 + b * p.2 + c = 0} = {q₂} at hSing
          refine ⟨sec_r q₂, List.mem_map_of_mem hq₂Q, ?_⟩
          rw [hZ_eq, hSing, Set.image_singleton]
        · right; right
          change {p ∈ Ω_r | a * p.1 + b * p.2 + c = 0} = segment ℝ _ _ at hSeg
          refine ⟨⟨i.val, by rw [hQr_len]; exact i.isLt⟩, ?_⟩
          rw [hZ_eq, hSeg, ← convexHull_pair, AffineMap.image_convexHull]
          have hPair : sec_r '' ({Q[i.val]'i.isLt,
              Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} : Set (ℝ × ℝ)) =
              {Q_r[i.val]'(by rw [hQr_len]; exact i.isLt),
               Q_r[(i.val + 1) % Q_r.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (by rw [hQr_len]; exact i.isLt)))} := by
            ext x
            simp [Q_r, hQr_len]
          rw [hPair, convexHull_pair]
      exact ⟨h3_Qr, hQr_nodup, hb_Pr, hb_int, hQr_mem, hPr_carr,
        hTris_nodup, hEdges_nodup, hTris_props, hTris_inter, hTris_supp⟩

  
  have hPC_char : ∀ y : R3, y ∈ P_C ↔
      ℓ_C y = 0 ∧ (∀ k : Fin 4, 0 ≤ b_aff k y) ∧ (∀ g ∈ ([-ℓ_A] : List (R3 →ᵃ[ℝ] ℝ)), 0 ≤ g y) := by
    intro y
    dsimp only [P_C]
    rw [hΔ_eq]
    simp only [Set.mem_ofPred_eq, List.mem_singleton, forall_eq]
    change (∀ k : Fin 4, 0 ≤ b_aff k y) ∧ ℓ_C y = 0 ∧ ℓ_A y ≤ 0 ↔
      ℓ_C y = 0 ∧ (∀ k : Fin 4, 0 ≤ b_aff k y) ∧ 0 ≤ -ℓ_A y
    constructor
    · rintro ⟨hb, hC, hA⟩; exact ⟨hC, hb, by linarith⟩
    · rintro ⟨hC, hb, hA⟩; exact ⟨hb, hC, by linarith⟩

  have hPA_char : ∀ y : R3, y ∈ P_A ↔
      ℓ_A y = 0 ∧ (∀ k : Fin 4, 0 ≤ b_aff k y) ∧
      (∀ g ∈ ([-ℓ_C, ℓ_B] : List (R3 →ᵃ[ℝ] ℝ)), 0 ≤ g y) := by
    intro y
    dsimp only [P_A]
    rw [hΔ_eq]
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    change (∀ k : Fin 4, 0 ≤ b_aff k y) ∧ ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y ↔
      ℓ_A y = 0 ∧ (∀ k : Fin 4, 0 ≤ b_aff k y) ∧ 0 ≤ -ℓ_C y ∧ 0 ≤ ℓ_B y
    constructor
    · rintro ⟨hb, hA, hC, hB⟩; exact ⟨hA, hb, by linarith, hB⟩
    · rintro ⟨hA, hb, hC, hB⟩; exact ⟨hb, hA, by linarith, hB⟩

  have hPB_char : ∀ y : R3, y ∈ P_B ↔
      ℓ_B y = 0 ∧ (∀ k : Fin 4, 0 ≤ b_aff k y) ∧ (∀ g ∈ ([ℓ_A] : List (R3 →ᵃ[ℝ] ℝ)), 0 ≤ g y) := by
    intro y
    dsimp only [P_B]
    rw [hΔ_eq]
    simp only [Set.mem_ofPred_eq, List.mem_singleton, forall_eq]
    constructor
    · rintro ⟨hb, hB, hA⟩; exact ⟨hB, hb, hA⟩
    · rintro ⟨hB, hb, hA⟩; exact ⟨hb, hB, hA⟩

  have hBuildC : ∃ optC : Option (R3 × List R3),
      (optC = none → ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
        ∀ y ∈ P_C, a * (proj_lin y).1 + b * (proj_lin y).2 + c = 0) ∧
      (∀ f, optC = some f →
        tst_IsLiftedPolyFan Δ_T P_C ξ_T target_sgn f.1 f.2 ∧
        (((∃ y ∈ P_A, ℓ_C y < 0) ∨ (∃ y ∈ P_B, 0 < ℓ_A y)) → ℓ_A f.1 < 0)) := by
    rcases hLiftBranch P_C ℓ_C sec_C [-ℓ_A] hPC_sub hPC_char
        (fun i j hi hj => (hSlope i j hi hj).1) hSec_C1 hSec_C2 with
      hLine | ⟨c_Q, Q, hFanFn, hStrictFn⟩
    · exact ⟨none, fun _ => hLine, fun _ h => by cases h⟩
    · refine ⟨some (sec_C c_Q, Q.map sec_C), (fun h => by cases h), ?_⟩
      intro f hf
      injection hf with hf_eq
      subst hf_eq
      refine ⟨hFanFn ?_, ?_⟩
      · intro q _ g₁ hg₁ g₂ hg₂ hne
        simp only [List.mem_singleton] at hg₁ hg₂
        exact False.elim (hne (hg₁.trans hg₂.symm))
      · intro hGuardAB
        have hpos : 0 < (-ℓ_A) (sec_C c_Q) := by
          refine hStrictFn (-ℓ_A) (fun y hy => show 0 ≤ -ℓ_A y by linarith [hy.2.2]) ?_
          by_contra hAll0
          have hProp_AC : ∀ y : R3, ℓ_A y = (ℓ_A.linear ξ_T / ℓ_C.linear ξ_T) * ℓ_C y := by
            intro y
            have hC_ne : ℓ_C.linear ξ_T ≠ 0 := by linarith
            let t := -ℓ_C y / ℓ_C.linear ξ_T
            have hlC0 : ℓ_C (y + t • ξ_T) = 0 := by
              dsimp only [t]
              rw [hAffShift]
              field_simp [hC_ne]
              ring
            have hlA0 : -ℓ_A (y + t • ξ_T) = 0 := by
              by_contra hne
              exact hAll0 ⟨y + t • ξ_T, hlC0, hne⟩
            have hlA0' : ℓ_A (y + t • ξ_T) = 0 := by linarith
            rw [hAffShift] at hlA0'
            dsimp only [t] at hlA0'
            have hEq : ℓ_A y * ℓ_C.linear ξ_T = ℓ_A.linear ξ_T * ℓ_C y := by
              field_simp [hC_ne] at hlA0'
              linarith
            field_simp [hC_ne]
            linarith
          have hlam_pos : 0 < ℓ_A.linear ξ_T / ℓ_C.linear ξ_T :=
            div_pos (by linarith) (by linarith)
          rcases hGuardAB with ⟨y, hyPA, hyClt⟩ | ⟨y, hyPB, hyAgt⟩
          · have hAy := hProp_AC y
            rw [hyPA.2.1] at hAy
            nlinarith
          · have hAy := hProp_AC y
            have hCgt : 0 < ℓ_C y := by nlinarith
            have hdom_y := hDom_all y hyPB.1
            linarith [hyPB.2.1]
        change 0 < -ℓ_A (sec_C c_Q) at hpos
        linarith

  have hBuildA : ∃ optA : Option (R3 × List R3),
      (optA = none → (¬ ∃ y ∈ P_A, ℓ_C y < 0) ∨
        (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
          ∀ y ∈ P_A, a * (proj_lin y).1 + b * (proj_lin y).2 + c = 0)) ∧
      (optA.isSome → ∃ y ∈ P_A, ℓ_C y < 0) ∧
      (∀ f, optA = some f →
        tst_IsLiftedPolyFan Δ_T P_A ξ_T target_sgn f.1 f.2 ∧
        ℓ_C f.1 < 0 ∧
        ((∃ y ∈ P_B, 0 < ℓ_A y) → 0 < ℓ_B f.1)) := by
    by_cases hGuardA : ∃ y ∈ P_A, ℓ_C y < 0
    · rcases hLiftBranch P_A ℓ_A sec_A [-ℓ_C, ℓ_B] hPA_sub hPA_char
          (fun i j hi hj => (hSlope i j hi hj).2.1) hSec_A1 hSec_A2 with
        hLine | ⟨c_Q, Q, hFanFn, hStrictFn⟩
      · exact ⟨none, fun _ => Or.inr hLine, fun h => by simp at h, fun _ h => by cases h⟩
      · refine ⟨some (sec_A c_Q, Q.map sec_A), (fun h => by cases h),
          (fun _ => hGuardA), ?_⟩
        intro f hf
        injection hf with hf_eq
        subst hf_eq
        rcases hGuardA with ⟨y_g, hy_g_PA, hy_g_Clt⟩
        refine ⟨hFanFn ?_, ?_, ?_⟩
        · intro q hq_PA g₁ hg₁ g₂ hg₂ hne hg₁0 hg₂0 hq_int
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
          have hCB0 : ℓ_C q = 0 ∧ ℓ_B q = 0 := by
            rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
            · exact False.elim (hne rfl)
            · change -ℓ_C q = 0 at hg₁0; exact ⟨by linarith, hg₂0⟩
            · change -ℓ_C q = 0 at hg₂0; exact ⟨by linarith, hg₁0⟩
            · exact False.elim (hne rfl)
          let δ : R3 →ᵃ[ℝ] ℝ := ℓ_B - ℓ_A - (3 / 2 : ℝ) • ℓ_C
          have hδ_vtx : ∀ k : Fin 4, 0 ≤ δ (vtx k) := by
            intro k
            change 0 ≤ ℓ_B (vtx k) - ℓ_A (vtx k) - (3 / 2 : ℝ) * ℓ_C (vtx k)
            linarith [hDom k]
          have hδ_q : δ q = 0 := by
            change ℓ_B q - ℓ_A q - (3 / 2 : ℝ) * ℓ_C q = 0
            rw [hCB0.2, hq_PA.2.1, hCB0.1]
            ring
          rw [hAffBary δ q] at hδ_q
          rw [hInt_eq] at hq_int
          have hTerm0 : ∀ k ∈ (Finset.univ : Finset (Fin 4)), b_aff k q * δ (vtx k) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
              mul_nonneg (le_of_lt (hq_int k)) (hδ_vtx k)).mp hδ_q
          have hd_all0 : ∀ k : Fin 4, δ (vtx k) = 0 := by
            intro k
            rcases mul_eq_zero.mp (hTerm0 k (Finset.mem_univ k)) with hbk | hdk
            · linarith [hq_int k]
            · exact hdk
          have hδ_yg : δ y_g = 0 := by
            rw [hAffBary δ y_g]
            exact Finset.sum_eq_zero fun k _ => by rw [hd_all0 k, mul_zero]
          change ℓ_B y_g - ℓ_A y_g - (3 / 2 : ℝ) * ℓ_C y_g = 0 at hδ_yg
          linarith [hy_g_PA.2.1, hy_g_PA.2.2.2]
        · have hpos : 0 < (-ℓ_C) (sec_A c_Q) :=
            hStrictFn (-ℓ_C) (fun y hy => show 0 ≤ -ℓ_C y by linarith [hy.2.2.1])
              ⟨y_g, hy_g_PA.2.1, show -ℓ_C y_g ≠ 0 by linarith⟩
          change 0 < -ℓ_C (sec_A c_Q) at hpos
          linarith
        · intro ⟨y_b, hy_b_PB, hy_b_Agt⟩
          refine hStrictFn ℓ_B (fun y hy => hy.2.2.2) ?_
          by_contra hAll0
          have hA_ne : ℓ_A.linear ξ_T ≠ 0 := by linarith
          let t := -ℓ_A y_b / ℓ_A.linear ξ_T
          have hlA0 : ℓ_A (y_b + t • ξ_T) = 0 := by
            dsimp only [t]; rw [hAffShift]; field_simp [hA_ne]; ring
          have hlB0 : ℓ_B (y_b + t • ξ_T) = 0 := by
            by_contra hne
            exact hAll0 ⟨y_b + t • ξ_T, hlA0, hne⟩
          rw [hAffShift, hy_b_PB.2.1] at hlB0
          dsimp only [t] at hlB0
          have hB_pos : 0 < ℓ_B.linear ξ_T := by linarith
          have ht_neg : t < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
          nlinarith
    · exact ⟨none, fun _ => Or.inl hGuardA, fun h => by simp at h, fun _ h => by cases h⟩

  have hBuildB : ∃ optB : Option (R3 × List R3),
      (optB = none → (¬ ∃ y ∈ P_B, 0 < ℓ_A y) ∨
        (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
          ∀ y ∈ P_B, a * (proj_lin y).1 + b * (proj_lin y).2 + c = 0)) ∧
      (optB.isSome → ∃ y ∈ P_B, 0 < ℓ_A y) ∧
      (∀ f, optB = some f →
        tst_IsLiftedPolyFan Δ_T P_B ξ_T target_sgn f.1 f.2 ∧
        0 < ℓ_A f.1) := by
    by_cases hGuardB : ∃ y ∈ P_B, 0 < ℓ_A y
    · rcases hLiftBranch P_B ℓ_B sec_B [ℓ_A] hPB_sub hPB_char
          (fun i j hi hj => (hSlope i j hi hj).2.2) hSec_B1 hSec_B2 with
        hLine | ⟨c_Q, Q, hFanFn, hStrictFn⟩
      · exact ⟨none, fun _ => Or.inr hLine, fun h => by simp at h, fun _ h => by cases h⟩
      · refine ⟨some (sec_B c_Q, Q.map sec_B), (fun h => by cases h),
          (fun _ => hGuardB), ?_⟩
        intro f hf
        injection hf with hf_eq
        subst hf_eq
        rcases hGuardB with ⟨y_g, hy_g_PB, hy_g_Agt⟩
        refine ⟨hFanFn ?_, ?_⟩
        · intro q _ g₁ hg₁ g₂ hg₂ hne
          simp only [List.mem_singleton] at hg₁ hg₂
          exact False.elim (hne (hg₁.trans hg₂.symm))
        · exact hStrictFn ℓ_A (fun y hy => hy.2.2) ⟨y_g, hy_g_PB.2.1, by linarith⟩
    · exact ⟨none, fun _ => Or.inl hGuardB, fun h => by simp at h, fun _ h => by cases h⟩

  obtain ⟨optC, hNone_C, hSome_C⟩ := hBuildC
  obtain ⟨optA, hNone_A, hIsSome_A, hSome_A⟩ := hBuildA
  obtain ⟨optB, hNone_B, hIsSome_B, hSome_B⟩ := hBuildB
  clear hLiftBranch hPC_char hPA_char hPB_char
    hSec hSec_C1 hSec_C2 sec_C hSec_A1 hSec_A2 sec_A hSec_B1 hSec_B2 sec_B
    hEval2D toIneq2D hBdd_Δ2D hAffShift hAffDiff hAffBary

  let fans : List (R3 × List R3) := optC.toList ++ optA.toList ++ optB.toList
  let tris_T : List AnnTri3 := fans.flatMap (fun f => pullbackStarTris f.1 f.2)

  
  have hFanMem : ∀ f ∈ fans,
      (optC = some f ∧ tst_IsLiftedPolyFan Δ_T P_C ξ_T target_sgn f.1 f.2) ∨
      (optA = some f ∧ tst_IsLiftedPolyFan Δ_T P_A ξ_T target_sgn f.1 f.2) ∨
      (optB = some f ∧ tst_IsLiftedPolyFan Δ_T P_B ξ_T target_sgn f.1 f.2) := by
    intro f hf
    dsimp only [fans] at hf
    rcases List.mem_append.mp hf with hCA | hB
    · rcases List.mem_append.mp hCA with hC | hA
      · rcases hopt : optC with _ | f₀
        · simp [hopt] at hC
        · simp only [hopt, Option.toList_some, List.mem_singleton] at hC
          subst hC
          exact Or.inl ⟨rfl, (hSome_C f hopt).1⟩
      · rcases hopt : optA with _ | f₀
        · simp [hopt] at hA
        · simp only [hopt, Option.toList_some, List.mem_singleton] at hA
          subst hA
          exact Or.inr (Or.inl ⟨rfl, (hSome_A f hopt).1⟩)
    · rcases hopt : optB with _ | f₀
      · simp [hopt] at hB
      · simp only [hopt, Option.toList_some, List.mem_singleton] at hB
        subst hB
        exact Or.inr (Or.inr ⟨rfl, (hSome_B f hopt).1⟩)

  have hCarr_sub_ST : annSurfCarrier tris_T ⊆ S_T := by
    rintro y ⟨τ, hτ, hyτ⟩
    dsimp only [tris_T] at hτ
    rcases List.mem_flatMap.mp hτ with ⟨f, hf, hτf⟩
    rcases hFanMem f hf with ⟨_, hFan⟩ | ⟨_, hFan⟩ | ⟨_, hFan⟩
    · exact hPC_sub (hFan.2.2.2.2.2.1.symm ▸ ⟨τ, hτf, hyτ⟩)
    · exact hPA_sub (hFan.2.2.2.2.2.1.symm ▸ ⟨τ, hτf, hyτ⟩)
    · exact hPB_sub (hFan.2.2.2.2.2.1.symm ▸ ⟨τ, hτf, hyτ⟩)

  have hComp_carr : IsCompact (annSurfCarrier tris_T) := by
    have hEq : annSurfCarrier tris_T = ⋃ τ ∈ tris_T, annTriSet τ := by
      ext y; simp [annSurfCarrier]
    rw [hEq]
    refine tris_T.finite_toSet.isCompact_biUnion fun τ _ => ?_
    change IsCompact (convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3))
    have hFin : ({τ.1, τ.2.1, τ.2.2} : Set R3).Finite :=
      ((Set.finite_singleton τ.2.2).insert τ.2.1).insert τ.1
    exact Set.Finite.isCompact_convexHull ℝ hFin

  
  have hDiscardedLines :
      ∃ (L₁ L₂ L₃ : (ℝ × ℝ) × ℝ),
        (L₁.1.1 ≠ 0 ∨ L₁.1.2 ≠ 0) ∧
        (L₂.1.1 ≠ 0 ∨ L₂.1.2 ≠ 0) ∧
        (L₃.1.1 ≠ 0 ∨ L₃.1.2 ≠ 0) ∧
        ∀ y ∈ S_T, y ∈ annSurfCarrier tris_T ∨
          L₁.1.1 * (proj_lin y).1 + L₁.1.2 * (proj_lin y).2 + L₁.2 = 0 ∨
          L₂.1.1 * (proj_lin y).1 + L₂.1.2 * (proj_lin y).2 + L₂.2 = 0 ∨
          L₃.1.1 * (proj_lin y).1 + L₃.1.2 * (proj_lin y).2 + L₃.2 = 0 := by
    have hExC : ∃ L₁ : (ℝ × ℝ) × ℝ, (L₁.1.1 ≠ 0 ∨ L₁.1.2 ≠ 0) ∧
        ∀ y ∈ P_C, y ∈ annSurfCarrier tris_T ∨
          L₁.1.1 * (proj_lin y).1 + L₁.1.2 * (proj_lin y).2 + L₁.2 = 0 := by
      rcases hopt : optC with _ | f
      · obtain ⟨a, b, c, hab, hL⟩ := hNone_C hopt
        exact ⟨((a, b), c), hab, fun y hy => Or.inr (hL y hy)⟩
      · refine ⟨((1, 0), 0), Or.inl one_ne_zero, fun y hy => Or.inl ?_⟩
        obtain ⟨hFan, _⟩ := hSome_C f hopt
        rw [hFan.2.2.2.2.2.1] at hy
        rcases hy with ⟨τ, hτ, hyτ⟩
        refine ⟨τ, List.mem_flatMap.mpr ⟨f, ?_, hτ⟩, hyτ⟩
        simp [fans, hopt]
    have hExA : ∃ L₂ : (ℝ × ℝ) × ℝ, (L₂.1.1 ≠ 0 ∨ L₂.1.2 ≠ 0) ∧
        ∀ y ∈ {y : R3 | y ∈ P_A ∧ ∃ z ∈ P_A, ℓ_C z < 0}, y ∈ annSurfCarrier tris_T ∨
          L₂.1.1 * (proj_lin y).1 + L₂.1.2 * (proj_lin y).2 + L₂.2 = 0 := by
      rcases hopt : optA with _ | f
      · rcases hNone_A hopt with hNoG | ⟨a, b, c, hab, hL⟩
        · refine ⟨((1, 0), 0), Or.inl one_ne_zero, fun y hy => ?_⟩
          exact False.elim (hNoG hy.2)
        · exact ⟨((a, b), c), hab, fun y hy => Or.inr (hL y hy.1)⟩
      · refine ⟨((1, 0), 0), Or.inl one_ne_zero, fun y hy => Or.inl ?_⟩
        obtain ⟨hFan, _⟩ := hSome_A f hopt
        have hyP := hy.1
        rw [hFan.2.2.2.2.2.1] at hyP
        rcases hyP with ⟨τ, hτ, hyτ⟩
        refine ⟨τ, List.mem_flatMap.mpr ⟨f, ?_, hτ⟩, hyτ⟩
        simp [fans, hopt]
    have hExB : ∃ L₃ : (ℝ × ℝ) × ℝ, (L₃.1.1 ≠ 0 ∨ L₃.1.2 ≠ 0) ∧
        ∀ y ∈ {y : R3 | y ∈ P_B ∧ ∃ z ∈ P_B, 0 < ℓ_A z}, y ∈ annSurfCarrier tris_T ∨
          L₃.1.1 * (proj_lin y).1 + L₃.1.2 * (proj_lin y).2 + L₃.2 = 0 := by
      rcases hopt : optB with _ | f
      · rcases hNone_B hopt with hNoG | ⟨a, b, c, hab, hL⟩
        · refine ⟨((1, 0), 0), Or.inl one_ne_zero, fun y hy => ?_⟩
          exact False.elim (hNoG hy.2)
        · exact ⟨((a, b), c), hab, fun y hy => Or.inr (hL y hy.1)⟩
      · refine ⟨((1, 0), 0), Or.inl one_ne_zero, fun y hy => Or.inl ?_⟩
        obtain ⟨hFan, _⟩ := hSome_B f hopt
        have hyP := hy.1
        rw [hFan.2.2.2.2.2.1] at hyP
        rcases hyP with ⟨τ, hτ, hyτ⟩
        refine ⟨τ, List.mem_flatMap.mpr ⟨f, ?_, hτ⟩, hyτ⟩
        simp [fans, hopt]
    obtain ⟨L₁, hL₁_nz, hL₁⟩ := hExC
    obtain ⟨L₂, hL₂_nz, hL₂⟩ := hExA
    obtain ⟨L₃, hL₃_nz, hL₃⟩ := hExB
    refine ⟨L₁, L₂, L₃, hL₁_nz, hL₂_nz, hL₃_nz, fun y hy => ?_⟩
    rw [hS_union] at hy
    rcases hy with (hyC | hyA) | hyB
    · rcases hL₁ y hyC with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hL₂ y hyA with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases hL₃ y hyB with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))

  obtain ⟨L₁, L₂, L₃, hL₁_nz, hL₂_nz, hL₃_nz, hCoverLines⟩ := hDiscardedLines
  clear hNone_C hNone_A hNone_B hS_union

  
  have hGoodDir : ∃ d : ℝ × ℝ, ‖d‖ ≤ 3 ∧
      L₁.1.1 * d.1 + L₁.1.2 * d.2 ≠ 0 ∧
      L₂.1.1 * d.1 + L₂.1.2 * d.2 ≠ 0 ∧
      L₃.1.1 * d.1 + L₃.1.2 * d.2 ≠ 0 := by
    have hCardLe1 : ∀ L : (ℝ × ℝ) × ℝ, (L.1.1 ≠ 0 ∨ L.1.2 ≠ 0) →
        ((Finset.univ : Finset (Fin 4)).filter
          (fun s : Fin 4 => L.1.1 * 1 + L.1.2 * (s.val : ℝ) = 0)).card ≤ 1 := by
      intro L hnz
      refine Finset.card_le_one.mpr ?_
      intro s₁ hs₁ s₂ hs₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      by_contra hne
      have hval_ne : (s₁.val : ℝ) ≠ (s₂.val : ℝ) := by
        exact_mod_cast Fin.val_ne_of_ne hne
      have hb0 : L.1.2 = 0 := by
        have hsub : L.1.2 * ((s₁.val : ℝ) - (s₂.val : ℝ)) = 0 := by linarith
        rcases mul_eq_zero.mp hsub with h0 | h0
        · exact h0
        · exact False.elim (hval_ne (sub_eq_zero.mp h0))
      have ha0 : L.1.1 = 0 := by rw [hb0] at hs₁; linarith
      rcases hnz with ha | hb
      · exact ha ha0
      · exact hb hb0
    let Z₁ := (Finset.univ : Finset (Fin 4)).filter
      (fun s : Fin 4 => L₁.1.1 * 1 + L₁.1.2 * (s.val : ℝ) = 0)
    let Z₂ := (Finset.univ : Finset (Fin 4)).filter
      (fun s : Fin 4 => L₂.1.1 * 1 + L₂.1.2 * (s.val : ℝ) = 0)
    let Z₃ := (Finset.univ : Finset (Fin 4)).filter
      (fun s : Fin 4 => L₃.1.1 * 1 + L₃.1.2 * (s.val : ℝ) = 0)
    have hUnionCard : (Z₁ ∪ Z₂ ∪ Z₃).card ≤ 3 := by
      calc (Z₁ ∪ Z₂ ∪ Z₃).card
          ≤ (Z₁ ∪ Z₂).card + Z₃.card := Finset.card_union_le _ _
        _ ≤ Z₁.card + Z₂.card + Z₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 1 + 1 + 1 := Nat.add_le_add (Nat.add_le_add (hCardLe1 L₁ hL₁_nz) (hCardLe1 L₂ hL₂_nz))
            (hCardLe1 L₃ hL₃_nz)
        _ = 3 := rfl
    have hDiffNe : ((Finset.univ : Finset (Fin 4)) \ (Z₁ ∪ Z₂ ∪ Z₃)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hEmpty
      have hSub : (Finset.univ : Finset (Fin 4)) ⊆ Z₁ ∪ Z₂ ∪ Z₃ :=
        Finset.sdiff_eq_empty_iff_subset.mp hEmpty
      have h4 : 4 ≤ (Z₁ ∪ Z₂ ∪ Z₃).card := by
        simpa using Finset.card_le_card hSub
      omega
    rcases hDiffNe with ⟨s, hs⟩
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hs
    refine ⟨(1, (s.val : ℝ)), ?_, ?_, ?_, ?_⟩
    · rw [Prod.norm_def]
      have hs_le : (s.val : ℝ) ≤ 3 := by
        have hlt : s.val < 4 := s.isLt
        have hle : s.val ≤ 3 := by omega
        exact_mod_cast hle
      have hs_nonneg : (0 : ℝ) ≤ (s.val : ℝ) := Nat.cast_nonneg _
      simp [hs_le]
    · intro h0; exact hs.2 (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)))
    · intro h0; exact hs.2 (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)))
    · intro h0; exact hs.2 (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))

  obtain ⟨d_star, hd_norm, hd_L₁, hd_L₂, hd_L₃⟩ := hGoodDir

  
  have hIntSubCarr : S_T ∩ interior Δ_T ⊆ annSurfCarrier tris_T := by
    intro y₀ hy₀
    obtain ⟨ρ, hρ_pos, hBall⟩ := hBall_proj y₀ hy₀
    have hClosed_projK : IsClosed (proj_lin '' annSurfCarrier tris_T) :=
      (hComp_carr.image proj_lin.continuous_of_finiteDimensional).isClosed
    have hProjMem : proj_lin y₀ ∈ proj_lin '' annSurfCarrier tris_T := by
      rw [← hClosed_projK.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 4) (ρ / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      let t_fn : Fin 4 → ℝ := fun k => δ / ((k.val : ℝ) + 2)
      have ht_inj : Function.Injective t_fn := by
        intro k₁ k₂ hk
        dsimp only [t_fn] at hk
        have hpos1 : (0 : ℝ) < (k₁.val : ℝ) + 2 := by positivity
        have hpos2 : (0 : ℝ) < (k₂.val : ℝ) + 2 := by positivity
        have hEq : (k₁.val : ℝ) + 2 = (k₂.val : ℝ) + 2 := by
          field_simp [hpos1.ne', hpos2.ne'] at hk
          nlinarith
        have hEq' : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
        exact Fin.ext (Nat.cast_injective hEq')
      have hLineCardLe1 : ∀ (L : (ℝ × ℝ) × ℝ), L.1.1 * d_star.1 + L.1.2 * d_star.2 ≠ 0 →
          ((Finset.univ : Finset (Fin 4)).filter (fun k : Fin 4 =>
            let p := proj_lin y₀ + t_fn k • d_star
            L.1.1 * p.1 + L.1.2 * p.2 + L.2 = 0)).card ≤ 1 := by
        intro L hSlopeD
        refine Finset.card_le_one.mpr ?_
        intro k₁ hk₁ k₂ hk₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        have hdiff : (t_fn k₁ - t_fn k₂) * (L.1.1 * d_star.1 + L.1.2 * d_star.2) = 0 := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hk₁ hk₂
          linarith
        rcases mul_eq_zero.mp hdiff with ht0 | h0
        · exact ht_inj (sub_eq_zero.mp ht0)
        · exact False.elim (hSlopeD h0)
      let B₁ := (Finset.univ : Finset (Fin 4)).filter (fun k : Fin 4 =>
        let p := proj_lin y₀ + t_fn k • d_star
        L₁.1.1 * p.1 + L₁.1.2 * p.2 + L₁.2 = 0)
      let B₂ := (Finset.univ : Finset (Fin 4)).filter (fun k : Fin 4 =>
        let p := proj_lin y₀ + t_fn k • d_star
        L₂.1.1 * p.1 + L₂.1.2 * p.2 + L₂.2 = 0)
      let B₃ := (Finset.univ : Finset (Fin 4)).filter (fun k : Fin 4 =>
        let p := proj_lin y₀ + t_fn k • d_star
        L₃.1.1 * p.1 + L₃.1.2 * p.2 + L₃.2 = 0)
      have hBCard : (B₁ ∪ B₂ ∪ B₃).card ≤ 3 := by
        calc (B₁ ∪ B₂ ∪ B₃).card
            ≤ (B₁ ∪ B₂).card + B₃.card := Finset.card_union_le _ _
          _ ≤ B₁.card + B₂.card + B₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ 1 + 1 + 1 := Nat.add_le_add
              (Nat.add_le_add (hLineCardLe1 L₁ hd_L₁) (hLineCardLe1 L₂ hd_L₂))
              (hLineCardLe1 L₃ hd_L₃)
          _ = 3 := rfl
      have hGoodT : ((Finset.univ : Finset (Fin 4)) \ (B₁ ∪ B₂ ∪ B₃)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hEmpty
        have hSub := Finset.sdiff_eq_empty_iff_subset.mp hEmpty
        have h4 : 4 ≤ (B₁ ∪ B₂ ∪ B₃).card := by simpa using Finset.card_le_card hSub
        omega
      rcases hGoodT with ⟨k, hk⟩
      rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hk
      let p_k := proj_lin y₀ + t_fn k • d_star
      have ht_pos : 0 < t_fn k := by
        dsimp only [t_fn]; positivity
      have ht_lt_δ : t_fn k < δ := by
        dsimp only [t_fn]
        have h2 : (1 : ℝ) < (k.val : ℝ) + 2 := by
          have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
          linarith
        exact div_lt_self hδ_pos h2
      have hdist_le : dist p_k (proj_lin y₀) ≤ 3 * t_fn k := by
        dsimp only [p_k]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        linarith [mul_le_mul_of_nonneg_left hd_norm ht_pos.le]
      have hδ_ρ : δ ≤ ρ / 4 := min_le_right _ _
      have hδ_ε : δ ≤ ε / 4 := min_le_left _ _
      have hp_ball : p_k ∈ Metric.ball (proj_lin y₀) ρ := by
        rw [Metric.mem_ball]
        linarith
      rcases hBall hp_ball with ⟨y_k, hy_k, hproj_yk⟩
      have hy_k_carr : y_k ∈ annSurfCarrier tris_T := by
        rcases hCoverLines y_k hy_k.1 with hIn | h1 | h2 | h3
        · exact hIn
        · rw [hproj_yk] at h1
          exact False.elim (hk.2 (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))))
        · rw [hproj_yk] at h2
          exact False.elim (hk.2 (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))))
        · rw [hproj_yk] at h3
          exact False.elim (hk.2 (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)))
      refine ⟨p_k, ⟨y_k, hy_k_carr, hproj_yk⟩, ?_⟩
      rw [dist_comm]
      linarith
    rcases hProjMem with ⟨w₀, hw₀_carr, hw₀_proj⟩
    have hw₀_ST : w₀ ∈ S_T := hCarr_sub_ST hw₀_carr
    have heq : w₀ = y₀ := hInj_proj hw₀_ST.2 hy₀.1.2 hw₀_proj
    rwa [← heq]

  
  have hCarr_eq_ST : annSurfCarrier tris_T = S_T := by
    refine Set.Subset.antisymm hCarr_sub_ST ?_
    exact Set.Subset.trans hClos (closure_minimal hIntSubCarr hComp_carr.isClosed)

  have hTris_ne : tris_T ≠ [] := by
    intro hEmpty
    rcases hInt_ne with ⟨y₀, hy₀⟩
    have hy₀_carr : y₀ ∈ annSurfCarrier tris_T := hIntSubCarr hy₀
    rw [hEmpty] at hy₀_carr
    rcases hy₀_carr with ⟨τ, hτ, _⟩
    exact List.not_mem_nil hτ

  have hFans_ne : fans ≠ [] := by
    intro hEmpty
    apply hTris_ne
    dsimp only [tris_T]
    rw [hEmpty]
    rfl
  clear hd_norm hd_L₁ hd_L₂ hd_L₃ d_star hCoverLines hL₁_nz hL₂_nz hL₃_nz L₁ L₂ L₃
    hIntSubCarr hComp_carr hClos hInt_ne

  
  have hNoFaceSegs : ∀ m : Fin 4,
      let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
      (∀ fC fA, optC = some fC → optA = some fA →
        ¬ ∃ u w : R3, u ≠ w ∧ segment ℝ u w ⊆ P_C ∩ P_A ∩ F_m) ∧
      (∀ fA fB, optA = some fA → optB = some fB →
        ¬ ∃ u w : R3, u ≠ w ∧ segment ℝ u w ⊆ P_A ∩ P_B ∩ F_m) ∧
      (∀ fC fB, optC = some fC → optB = some fB →
        ¬ ∃ u w : R3, u ≠ w ∧ segment ℝ u w ⊆ P_C ∩ P_B ∩ F_m) := by
    intro m
    dsimp only
    let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
    by_cases hMixed : (∃ i ∈ Finset.univ.erase m, inV0 i = true) ∧
        (∃ j ∈ Finset.univ.erase m, inV0 j = false)
    · obtain ⟨_, _, hNoCA, hNoAB, hNoCB, _⟩ := (hFace m).2 hMixed
      refine ⟨?_, ?_, ?_⟩
      · intro fC fA hC hA
        have hGA : ∃ y ∈ P_A, ℓ_C y < 0 := hIsSome_A (by simp [hA])
        have hFC := hSome_C fC hC
        have hC_Aneg : ℓ_A fC.1 < 0 := hFC.2 (Or.inl hGA)
        exact hNoCA ⟨fC.1, hFC.1.2.2.1, hC_Aneg⟩ hGA
      · intro fA fB hA hB
        have hGB : ∃ y ∈ P_B, 0 < ℓ_A y := hIsSome_B (by simp [hB])
        have hFA := hSome_A fA hA
        have hA_Bpos : 0 < ℓ_B fA.1 := hFA.2.2 hGB
        exact hNoAB ⟨fA.1, hFA.1.2.2.1, hA_Bpos⟩ hGB
      · intro fC fB hC hB
        have hGB : ∃ y ∈ P_B, 0 < ℓ_A y := hIsSome_B (by simp [hB])
        have hFC := hSome_C fC hC
        have hC_Aneg : ℓ_A fC.1 < 0 := hFC.2 (Or.inr hGB)
        exact hNoCB ⟨fC.1, hFC.1.2.2.1, hC_Aneg⟩ hGB
    · have hUnmixed : (∀ i ∈ Finset.univ.erase m, inV0 i = true) ∨
          (∀ j ∈ Finset.univ.erase m, inV0 j = false) := by
        by_cases h1 : ∃ i ∈ Finset.univ.erase m, inV0 i = true
        · left
          intro j hj
          cases hbj : inV0 j
          · exact False.elim (hMixed ⟨h1, ⟨j, hj, hbj⟩⟩)
          · rfl
        · right
          intro j hj
          cases hbj : inV0 j
          · rfl
          · exact False.elim (h1 ⟨j, hj, hbj⟩)
      have hEmptyFm := (hFace m).1 hUnmixed
      refine ⟨?_, ?_, ?_⟩
      · rintro _ _ _ _ ⟨u, w, _, hsub⟩
        have hu := hsub (left_mem_segment ℝ u w)
        exact hEmptyFm u hu.2 (hPC_sub hu.1.1).2
      · rintro _ _ _ _ ⟨u, w, _, hsub⟩
        have hu := hsub (left_mem_segment ℝ u w)
        exact hEmptyFm u hu.2 (hPA_sub hu.1.1).2
      · rintro _ _ _ _ ⟨u, w, _, hsub⟩
        have hu := hsub (left_mem_segment ℝ u w)
        exact hEmptyFm u hu.2 (hPB_sub hu.1.2).2

  
  obtain ⟨hTris_nodup, hDirEdges_nodup, hConforming, hBdryChar, hEuler⟩ :=
    tst_retained_fans_conforming_and_euler T inV0 ℓ_C ℓ_A ℓ_B target_sgn
      proj_lin κ_det optC optA optB
      hDet hSgn hexV0 hexV1 hℓC_vtx hDom hκ_pos hdet_eq hInj_proj hBall_proj hPreconn
      hFans_ne hCarr_eq_ST
      (fun f hf => ⟨(hSome_C f hf).1, fun hOR =>
        (hSome_C f hf).2 (hOR.imp hIsSome_A hIsSome_B)⟩)
      (fun f hf => ⟨(hSome_A f hf).1, (hSome_A f hf).2.1, fun hB =>
        (hSome_A f hf).2.2 (hIsSome_B hB)⟩)
      (fun f hf => hSome_B f hf)
      hNoFaceSegs
  clear hNoFaceSegs hSome_C hSome_A hSome_B hIsSome_A hIsSome_B hPreconn hBall_proj hInj_proj hdet_eq

  
  have hRimOnFace : ∀ (f : R3 × List R3), f ∈ fans →
      ∀ (i : Fin f.2.length) (m : Fin 4),
        let q₁ := f.2[i.val]'i.isLt
        let q₂ := f.2[(i.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
        let V0_m := (Finset.univ.erase m).filter (fun idx => inV0 idx = true)
        let V1_m := (Finset.univ.erase m).filter (fun idx => inV0 idx = false)
        let ξ_Fm : R3 := ((V1_m.card : ℝ)⁻¹ • ∑ idx ∈ V1_m, vtx idx) -
          ((V0_m.card : ℝ)⁻¹ • ∑ idx ∈ V0_m, vtx idx)
        b_aff m q₁ = 0 → b_aff m q₂ = 0 →
        (∃ idx ∈ Finset.univ.erase m, inV0 idx = true) ∧
        (∃ idx ∈ Finset.univ.erase m, inV0 idx = false) ∧
        q₁ ≠ q₂ ∧
        segment ℝ q₁ q₂ ⊆ F_m ∧
        target_sgn * det3Vec (vtx m - q₁) ξ_Fm (q₂ - q₁) < 0 ∧
        ((segment ℝ q₁ q₂ = {y ∈ F_m | ℓ_C y = 0 ∧ ℓ_A y ≤ 0}) ∨
         ((∃ y ∈ F_m, ℓ_A y = 0 ∧ ℓ_C y < 0 ∧ 0 ≤ ℓ_B y) ∧
          segment ℝ q₁ q₂ = {y ∈ F_m | ℓ_A y = 0 ∧ ℓ_C y ≤ 0 ∧ 0 ≤ ℓ_B y}) ∨
         ((∃ y ∈ F_m, ℓ_B y = 0 ∧ 0 < ℓ_A y) ∧
          segment ℝ q₁ q₂ = {y ∈ F_m | ℓ_B y = 0 ∧ 0 ≤ ℓ_A y})) := by
    intro f hf i m
    dsimp only
    intro hbm1 hbm2
    let q₁ := f.2[i.val]'i.isLt
    let q₂ := f.2[(i.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
    have hBranch : ∃ (P_r : Set R3) (ℓ_r : R3 →ᵃ[ℝ] ℝ),
        P_r ⊆ S_T ∧
        (ℓ_r = ℓ_C ∨ ℓ_r = ℓ_A ∨ ℓ_r = ℓ_B) ∧
        (∀ y ∈ P_r, ℓ_r y = 0) ∧
        (P_r = P_C ∨ P_r = P_A ∨ P_r = P_B) ∧
        tst_IsLiftedPolyFan Δ_T P_r ξ_T target_sgn f.1 f.2 := by
      rcases hFanMem f hf with ⟨_, hFan⟩ | ⟨_, hFan⟩ | ⟨_, hFan⟩
      · exact ⟨P_C, ℓ_C, hPC_sub, Or.inl rfl, fun _ hy => hy.2.1, Or.inl rfl, hFan⟩
      · exact ⟨P_A, ℓ_A, hPA_sub, Or.inr (Or.inl rfl), fun _ hy => hy.2.1, Or.inr (Or.inl rfl), hFan⟩
      · exact ⟨P_B, ℓ_B, hPB_sub, Or.inr (Or.inr rfl), fun _ hy => hy.2.1, Or.inr (Or.inr rfl), hFan⟩
    obtain ⟨P_r, ℓ_r, hPr_sub, hℓ_choice, hℓ_zero, hPr_choice, hFan⟩ := hBranch
    obtain ⟨h3_len, hNodup_f, hb_Pr, hb_int, hQ_mem_f, _, _, _, hTri_f, hInter_f, hSupp_f⟩ := hFan
    have hq₁_Pr : q₁ ∈ P_r := (hQ_mem_f q₁ (List.getElem_mem _)).1
    have hq₂_Pr : q₂ ∈ P_r := (hQ_mem_f q₂ (List.getElem_mem _)).1
    have hq₁_Fm : q₁ ∈ F_m := by dsimp only [F_m]; rw [hFm_eq m]; exact ⟨(hPr_sub hq₁_Pr).1, hbm1⟩
    have hq₂_Fm : q₂ ∈ F_m := by dsimp only [F_m]; rw [hFm_eq m]; exact ⟨(hPr_sub hq₂_Pr).1, hbm2⟩
    have hq_ne : q₁ ≠ q₂ := by
      intro hEq
      have hInjGetF := List.nodup_iff_injective_get.mp hNodup_f
      have hIdx : i = ⟨(i.val + 1) % f.2.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :=
        hInjGetF hEq
      have hmod : i.val = (i.val + 1) % f.2.length := Fin.mk.inj hIdx
      have hiLt := i.isLt
      by_cases hi_eq : i.val + 1 = f.2.length
      · rw [hi_eq, Nat.mod_self] at hmod
        omega
      · have hi_lt : i.val + 1 < f.2.length := by omega
        rw [Nat.mod_eq_of_lt hi_lt] at hmod
        omega
    have hSeg_Fm : segment ℝ q₁ q₂ ⊆ F_m := by
      rw [← convexHull_pair]
      exact convexHull_min (by rintro x (rfl | hx); exact hq₁_Fm; exact hx.symm ▸ hq₂_Fm)
        (convex_convexHull ℝ _)
    have hMixed : (∃ idx ∈ Finset.univ.erase m, inV0 idx = true) ∧
        (∃ idx ∈ Finset.univ.erase m, inV0 idx = false) := by
      by_contra hNotMixed
      have hUnmixed : (∀ idx ∈ Finset.univ.erase m, inV0 idx = true) ∨
          (∀ idx ∈ Finset.univ.erase m, inV0 idx = false) := by
        by_cases h1 : ∃ idx ∈ Finset.univ.erase m, inV0 idx = true
        · left
          intro idx hidx
          cases hb : inV0 idx
          · exact False.elim (hNotMixed ⟨h1, ⟨idx, hidx, hb⟩⟩)
          · rfl
        · right
          intro idx hidx
          cases hb : inV0 idx
          · rfl
          · exact False.elim (h1 ⟨idx, hidx, hb⟩)
      exact (hFace m).1 hUnmixed q₁ hq₁_Fm (hPr_sub hq₁_Pr).2
    obtain ⟨hSignTrans, hCanonSeg, _⟩ := (hFace m).2 hMixed
    have hτ_mem : (f.1, q₁, q₂) ∈ pullbackStarTris f.1 f.2 := by
      dsimp only [pullbackStarTris, q₁, q₂]
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hτ_det : 0 < target_sgn * det3Vec (q₁ - f.1) ξ_T (q₂ - f.1) :=
      (hTri_f (f.1, q₁, q₂) hτ_mem).2.2.2.2.2
    have hSign_neg := (hSignTrans ℓ_r hℓ_choice f.1 hb_int (hℓ_zero f.1 hb_Pr)
      q₁ hq₁_Fm q₂ hq₂_Fm (hℓ_zero q₁ hq₁_Pr) (hℓ_zero q₂ hq₂_Pr)).mp hτ_det
    
    have hbm_nonneg : ∀ y ∈ P_r, 0 ≤ b_aff m y := by
      intro y hy
      have hyΔ : y ∈ Δ_T := (hPr_sub hy).1
      rw [hΔ_eq] at hyΔ
      exact hyΔ m
    have hbm_pos : 0 < b_aff m f.1 := by rw [hInt_eq] at hb_int; exact hb_int m
    have hZm_eq : {y ∈ P_r | b_aff m y = 0} = P_r ∩ F_m := by
      ext y
      dsimp only [F_m]
      rw [Set.mem_ofPred_eq, Set.mem_inter_iff, hFm_eq m, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hyP, h0⟩; exact ⟨hyP, (hPr_sub hyP).1, h0⟩
      · rintro ⟨hyP, _, h0⟩; exact ⟨hyP, h0⟩
    have hColOnSeg : ∀ (a b c : R3), b ∈ segment ℝ a c → Collinear ℝ ({a, b, c} : Set R3) := by
      intro a b c hseg
      rw [segment_eq_image] at hseg
      rcases hseg with ⟨θ, _, hθ_eq⟩
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨a, c - a, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | hx'
      · exact ⟨0, by simp [vadd_eq_add]⟩
      · refine ⟨θ, ?_⟩
        rw [← hθ_eq, vadd_eq_add]
        module
      · have hx_eq : x = c := hx'
        subst hx_eq
        refine ⟨1, ?_⟩
        simp [vadd_eq_add]
    have hSeg_eq_PrFm : segment ℝ q₁ q₂ = P_r ∩ F_m := by
      rcases hSupp_f (b_aff m) hbm_nonneg hbm_pos with hEmpty | ⟨q₀, _, hSing⟩ | ⟨j, hSegJ⟩
      · rw [hZm_eq] at hEmpty
        have hmem : q₁ ∈ (∅ : Set R3) := hEmpty ▸ ⟨hq₁_Pr, hq₁_Fm⟩
        exact False.elim hmem
      · rw [hZm_eq] at hSing
        have h1 : q₁ = q₀ := Set.mem_singleton_iff.mp (hSing ▸ ⟨hq₁_Pr, hq₁_Fm⟩)
        have h2 : q₂ = q₀ := Set.mem_singleton_iff.mp (hSing ▸ ⟨hq₂_Pr, hq₂_Fm⟩)
        exact False.elim (hq_ne (h1.trans h2.symm))
      · rw [hZm_eq] at hSegJ
        let u' := f.2[j.val]'j.isLt
        let w' := f.2[(j.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        change P_r ∩ F_m = segment ℝ u' w' at hSegJ
        have hτj_mem : (f.1, u', w') ∈ pullbackStarTris f.1 f.2 :=
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
        have hq₁_uw : q₁ ∈ segment ℝ u' w' := hSegJ ▸ ⟨hq₁_Pr, hq₁_Fm⟩
        have hq₂_uw : q₂ ∈ segment ℝ u' w' := hSegJ ▸ ⟨hq₂_Pr, hq₂_Fm⟩
        have hSub_τj : segment ℝ u' w' ⊆ annTriSet (f.1, u', w') := by
          dsimp only [annTriSet]
          rw [← convexHull_pair]
          exact convexHull_mono (fun x hx => Or.inr hx)
        have hSub_τi : segment ℝ q₁ q₂ ⊆ annTriSet (f.1, q₁, q₂) := by
          dsimp only [annTriSet]
          rw [← convexHull_pair]
          exact convexHull_mono (fun x hx => Or.inr hx)
        have hNotCol_i : ¬ Collinear ℝ ({f.1, q₁, q₂} : Set R3) :=
          (hTri_f (f.1, q₁, q₂) hτ_mem).1
        have hq₁_in_verts : q₁ ∈ ({u', w'} : Set R3) := by
          by_contra hnot
          have hq₁_inter : q₁ ∈ annTriSet (f.1, q₁, q₂) ∩ annTriSet (f.1, u', w') :=
            ⟨hSub_τi (left_mem_segment ℝ q₁ q₂), hSub_τj hq₁_uw⟩
          rw [hInter_f _ hτ_mem _ hτj_mem] at hq₁_inter
          have hInterSub : (({f.1, q₁, q₂} : Set R3) ∩ {f.1, u', w'}) ⊆ {f.1, q₂} := by
            intro x ⟨hx1, hx2⟩
            rcases hx1 with hx_f | hx_q1 | hx_q2
            · exact Or.inl hx_f
            · subst hx_q1
              rcases hx2 with hbf | hbuw
              · exfalso
                exact (hQ_mem_f q₁ (List.getElem_mem _)).2 (hbf ▸ hb_int)
              · exact False.elim (hnot hbuw)
            · exact Or.inr hx_q2
          have hq₁_seg : q₁ ∈ segment ℝ f.1 q₂ := by
            rw [← convexHull_pair]
            exact convexHull_mono hInterSub hq₁_inter
          exact hNotCol_i (hColOnSeg f.1 q₁ q₂ hq₁_seg)
        have hq₂_in_verts : q₂ ∈ ({u', w'} : Set R3) := by
          by_contra hnot
          have hq₂_inter : q₂ ∈ annTriSet (f.1, q₁, q₂) ∩ annTriSet (f.1, u', w') :=
            ⟨hSub_τi (right_mem_segment ℝ q₁ q₂), hSub_τj hq₂_uw⟩
          rw [hInter_f _ hτ_mem _ hτj_mem] at hq₂_inter
          have hInterSub : (({f.1, q₁, q₂} : Set R3) ∩ {f.1, u', w'}) ⊆ {f.1, q₁} := by
            intro x ⟨hx1, hx2⟩
            rcases hx1 with hx_f | hx_q1 | hx_q2
            · exact Or.inl hx_f
            · exact Or.inr hx_q1
            · have hx_eq : x = q₂ := hx_q2
              subst hx_eq
              rcases hx2 with hbf | hbuw
              · exfalso
                exact (hQ_mem_f q₂ (List.getElem_mem _)).2 (hbf ▸ hb_int)
              · exact False.elim (hnot hbuw)
          have hq₂_seg : q₂ ∈ segment ℝ f.1 q₁ := by
            rw [← convexHull_pair]
            exact convexHull_mono hInterSub hq₂_inter
          have hSetSwap : ({f.1, q₁, q₂} : Set R3) = {f.1, q₂, q₁} := by
            ext x
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro (h | h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
              · exact Or.inr (Or.inl h)
            · rintro (h | h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
              · exact Or.inr (Or.inl h)
          rw [hSetSwap] at hNotCol_i
          exact hNotCol_i (hColOnSeg f.1 q₂ q₁ hq₂_seg)
        have hPairEq : ({q₁, q₂} : Set R3) = {u', w'} := by
          rcases hq₁_in_verts with h1u | h1w <;> rcases hq₂_in_verts with h2u | h2w
          · exfalso; exact hq_ne (h1u.trans h2u.symm)
          · have h1 : q₁ = u' := h1u; have h2 : q₂ = w' := h2w; rw [h1, h2]
          · have h1 : q₁ = w' := h1w; have h2 : q₂ = u' := h2u
            rw [h1, h2, Set.pair_comm]
          · exfalso; exact hq_ne (h1w.trans h2w.symm)
        rw [hSegJ, ← convexHull_pair, ← convexHull_pair, hPairEq]
    have hCanon := hCanonSeg q₁ q₂ hq_ne (by
      rcases hPr_choice with rfl | rfl | rfl
      · exact Or.inl hSeg_eq_PrFm
      · exact Or.inr (Or.inl hSeg_eq_PrFm)
      · exact Or.inr (Or.inr hSeg_eq_PrFm))
    exact ⟨hMixed.1, hMixed.2, hq_ne, hSeg_Fm, hSign_neg, hCanon⟩

  
  have hSegEndpointsEq : ∀ (a b c d : R3), a ≠ b →
      segment ℝ a b = segment ℝ c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d hab hSegEq
    let v := b - a
    have hv_pos : 0 < ‖v‖ ^ 2 := by
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hab.symm
      positivity [norm_pos_iff.mpr hv_ne]
    have hInner_ab : ∀ x ∈ segment ℝ a b,
        0 ≤ inner ℝ v (x - a) ∧ inner ℝ v (x - a) ≤ ‖v‖ ^ 2 ∧
        (inner ℝ v (x - a) = 0 → x = a) ∧
        (inner ℝ v (x - a) = ‖v‖ ^ 2 → x = b) := by
      intro x hx
      rw [segment_eq_image] at hx
      rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hdiff : ((1 - t) • a + t • b) - a = t • v := by
        dsimp only [v]; module
      have hval : inner ℝ v (((1 - t) • a + t • b) - a) = t * ‖v‖ ^ 2 := by
        rw [hdiff, inner_smul_right, real_inner_self_eq_norm_sq]
      refine ⟨by rw [hval]; nlinarith, by rw [hval]; nlinarith, ?_, ?_⟩
      · intro h0
        rw [hval] at h0
        have ht_eq0 : t = 0 := by nlinarith
        subst ht_eq0
        simp
      · intro h1
        rw [hval] at h1
        have ht_eq1 : t = 1 := by nlinarith
        subst ht_eq1
        simp
    have hc_ab : c ∈ segment ℝ a b := hSegEq.symm ▸ left_mem_segment ℝ c d
    have hd_ab : d ∈ segment ℝ a b := hSegEq.symm ▸ right_mem_segment ℝ c d
    obtain ⟨hc0, hc1, hc_eq_a, hc_eq_b⟩ := hInner_ab c hc_ab
    obtain ⟨hd0, hd1, hd_eq_a, hd_eq_b⟩ := hInner_ab d hd_ab
    have ha_cd : a ∈ segment ℝ c d := hSegEq ▸ left_mem_segment ℝ a b
    have hb_cd : b ∈ segment ℝ c d := hSegEq ▸ right_mem_segment ℝ a b
    rw [segment_eq_image] at ha_cd hb_cd
    rcases ha_cd with ⟨s₁, ⟨hs₁0, hs₁1⟩, hsa⟩
    rcases hb_cd with ⟨s₂, ⟨hs₂0, hs₂1⟩, hsb⟩
    change (1 - s₁) • c + s₁ • d = a at hsa
    change (1 - s₂) • c + s₂ • d = b at hsb
    have hia : (1 - s₁) * inner ℝ v (c - a) + s₁ * inner ℝ v (d - a) = 0 := by
      have h0 : inner ℝ v (((1 - s₁) • c + s₁ • d) - a) = 0 := by
        rw [hsa, sub_self, inner_zero_right]
      have hlin : ((1 - s₁) • c + s₁ • d) - a = (1 - s₁) • (c - a) + s₁ • (d - a) := by module
      rw [hlin, inner_add_right, inner_smul_right, inner_smul_right] at h0
      exact h0
    have hib : (1 - s₂) * inner ℝ v (c - a) + s₂ * inner ℝ v (d - a) = ‖v‖ ^ 2 := by
      have h1 : inner ℝ v (((1 - s₂) • c + s₂ • d) - a) = ‖v‖ ^ 2 := by
        rw [hsb]
        change inner ℝ v v = ‖v‖ ^ 2
        exact real_inner_self_eq_norm_sq v
      have hlin : ((1 - s₂) • c + s₂ • d) - a = (1 - s₂) • (c - a) + s₂ • (d - a) := by module
      rw [hlin, inner_add_right, inner_smul_right, inner_smul_right] at h1
      exact h1
    have ha_or : a = c ∨ a = d := by
      rcases eq_or_lt_of_le hs₁0 with rfl | hs₁_pos
      · left; simpa using hsa.symm
      · rcases eq_or_lt_of_le hs₁1 with rfl | hs₁_lt1
        · right; simpa using hsa.symm
        · left; exact (hc_eq_a (by nlinarith)).symm
    rcases ha_or with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      rw [sub_self, inner_zero_right, mul_zero, zero_add] at hib
      exact (hd_eq_b (by nlinarith)).symm
    · right
      refine ⟨rfl, ?_⟩
      rw [sub_self, inner_zero_right, mul_zero, add_zero] at hib
      exact (hc_eq_b (by nlinarith)).symm

  
  refine ⟨tris_T, hTris_ne, hTris_nodup, hDirEdges_nodup, ?_, hConforming, hCarr_eq_ST,
    ?_, ?_, ?_, hEuler⟩
  · 
    intro τ hτ
    rcases List.mem_flatMap.mp hτ with ⟨f, hf, hτf⟩
    rcases hFanMem f hf with ⟨_, hFan⟩ | ⟨_, hFan⟩ | ⟨_, hFan⟩
    · exact (hFan.2.2.2.2.2.2.2.2.1 τ hτf).1
    · exact (hFan.2.2.2.2.2.2.2.2.1 τ hτf).1
    · exact (hFan.2.2.2.2.2.2.2.2.1 τ hτf).1
  · 
    intro τ hτ
    rcases List.mem_flatMap.mp hτ with ⟨f, hf, hτf⟩
    have hFromFan : ∀ (P_r : Set R3), P_r ⊆ S_T →
        tst_IsLiftedPolyFan Δ_T P_r ξ_T target_sgn f.1 f.2 →
        τ.1 ∈ interior Δ_T ∧ τ.2.1 ∈ Δ_T ∧ τ.2.2 ∈ Δ_T ∧
        (annTriSet τ ∩ (Δ_T \ interior Δ_T) =
          segment ℝ τ.2.1 τ.2.2 ∩ (Δ_T \ interior Δ_T)) ∧
        0 < target_sgn * det3Vec (τ.2.1 - τ.1) ξ_T (τ.2.2 - τ.1) := by
      intro P_r hPr_sub hFan
      obtain ⟨_, _, _, hb_int, hQ_mem, _, _, _, hTri, _, _⟩ := hFan
      obtain ⟨_, h1, h21, h22, hbdry, hdet⟩ := hTri τ hτf
      refine ⟨h1 ▸ hb_int, (hPr_sub (hQ_mem _ h21).1).1, (hPr_sub (hQ_mem _ h22).1).1,
        hbdry, hdet⟩
    rcases hFanMem f hf with ⟨_, hFan⟩ | ⟨_, hFan⟩ | ⟨_, hFan⟩
    · exact hFromFan P_C hPC_sub hFan
    · exact hFromFan P_A hPA_sub hFan
    · exact hFromFan P_B hPB_sub hFan
  · 
    intro v hv hv_not_int
    have hv_carr : v ∈ annSurfCarrier tris_T := by
      dsimp only [annSurfVerts] at hv
      have hv' : v ∈ tris_T.flatMap fun t => [t.1, t.2.1, t.2.2] :=
        (@List.mem_dedup R3 (Classical.decEq R3) _ _).mp hv
      rw [List.mem_flatMap] at hv'
      rcases hv' with ⟨τ, hτ, hvτ⟩
      refine ⟨τ, hτ, ?_⟩
      dsimp only [annTriSet]
      refine subset_convexHull ℝ _ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvτ
      rcases hvτ with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rw [hCarr_eq_ST] at hv_carr
    exact hVertStrat v hv_carr hv_not_int
  · 
    intro e
    constructor
    · intro he
      obtain ⟨f, hf, i, rfl, hMidNotInt₀⟩ := (hBdryChar e).mp he
      have hMidNotInt : (1 / 2 : ℝ) •
          (f.2[i.val]'i.isLt +
            f.2[(i.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∉
          interior Δ_T := hMidNotInt₀
      let q₁ := f.2[i.val]'i.isLt
      let q₂ := f.2[(i.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      have hq_Δ : q₁ ∈ Δ_T ∧ q₂ ∈ Δ_T := by
        rcases hFanMem f hf with ⟨_, hFan⟩ | ⟨_, hFan⟩ | ⟨_, hFan⟩
        · exact ⟨(hPC_sub (hFan.2.2.2.2.1 _ (List.getElem_mem _)).1).1,
            (hPC_sub (hFan.2.2.2.2.1 _ (List.getElem_mem _)).1).1⟩
        · exact ⟨(hPA_sub (hFan.2.2.2.2.1 _ (List.getElem_mem _)).1).1,
            (hPA_sub (hFan.2.2.2.2.1 _ (List.getElem_mem _)).1).1⟩
        · exact ⟨(hPB_sub (hFan.2.2.2.2.1 _ (List.getElem_mem _)).1).1,
            (hPB_sub (hFan.2.2.2.2.1 _ (List.getElem_mem _)).1).1⟩
      rw [hInt_eq] at hMidNotInt
      simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hMidNotInt
      rcases hMidNotInt with ⟨m, hm_mid_le⟩
      have hm_q1 : 0 ≤ b_aff m q₁ := by have h := hq_Δ.1; rw [hΔ_eq] at h; exact h m
      have hm_q2 : 0 ≤ b_aff m q₂ := by have h := hq_Δ.2; rw [hΔ_eq] at h; exact h m
      have hm_mid_eq : b_aff m ((1 / 2 : ℝ) • (q₁ + q₂)) =
          (1 / 2 : ℝ) * b_aff m q₁ + (1 / 2 : ℝ) * b_aff m q₂ := by
        have h : (1 / 2 : ℝ) • (q₁ + q₂) = (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ := smul_add _ _ _
        rw [h, Convex.combo_affine_apply (by norm_num)]
        simp [smul_eq_mul]
      change b_aff m ((1 / 2 : ℝ) • (q₁ + q₂)) ≤ 0 at hm_mid_le
      rw [hm_mid_eq] at hm_mid_le
      have hbm1 : b_aff m q₁ = 0 := by linarith
      have hbm2 : b_aff m q₂ = 0 := by linarith
      obtain ⟨hMix0, hMix1, hne, hSeg, hSign, hCanon⟩ := hRimOnFace f hf i m hbm1 hbm2
      exact ⟨m, hMix0, hMix1, hne, hSeg, hSign, hCanon⟩
    · rintro ⟨m, hMix0, hMix1, he_ne, he_seg_Fm, he_sign, he_canon⟩
      let F_m := convexHull ℝ ((Finset.univ.erase m).image vtx : Set R3)
      have hFm_sub_Δ : F_m ⊆ Δ_T := by
        intro y hy
        dsimp only [F_m] at hy
        rw [hFm_eq m] at hy
        exact hy.1
      have hSeg_sub_ST : segment ℝ e.1 e.2 ⊆ S_T := by
        rcases he_canon with hC | ⟨_, hA⟩ | ⟨_, hB⟩
        · rw [hC]
          rintro y ⟨hyFm, hCy, hAy⟩
          exact hPC_sub ⟨hFm_sub_Δ hyFm, hCy, hAy⟩
        · rw [hA]
          rintro y ⟨hyFm, hAy, hCy, hBy⟩
          exact hPA_sub ⟨hFm_sub_Δ hyFm, hAy, hCy, hBy⟩
        · rw [hB]
          rintro y ⟨hyFm, hBy, hAy⟩
          exact hPB_sub ⟨hFm_sub_Δ hyFm, hBy, hAy⟩
      
      let N := tris_T.length
      let z_pt : Fin (N + 1) → R3 := fun k =>
        (1 - (k.val : ℝ) / ((N + 1 : ℕ) : ℝ)) • e.1 +
          ((k.val : ℝ) / ((N + 1 : ℕ) : ℝ)) • e.2
      have hz_mem_seg : ∀ k : Fin (N + 1), z_pt k ∈ segment ℝ e.1 e.2 := by
        intro k
        rw [segment_eq_image]
        refine ⟨(k.val : ℝ) / ((N + 1 : ℕ) : ℝ), ⟨by positivity, ?_⟩, rfl⟩
        refine div_le_one_of_le₀ ?_ (by positivity)
        exact_mod_cast le_of_lt k.isLt
      have hz_inj : Function.Injective z_pt := by
        intro k₁ k₂ hk
        dsimp only [z_pt] at hk
        have hdiff : (((k₁.val : ℝ) - (k₂.val : ℝ)) / ((N + 1 : ℕ) : ℝ)) • (e.2 - e.1) = 0 := by
          calc (((k₁.val : ℝ) - (k₂.val : ℝ)) / ((N + 1 : ℕ) : ℝ)) • (e.2 - e.1)
              = ((1 - (k₁.val : ℝ) / ((N + 1 : ℕ) : ℝ)) • e.1 +
                  ((k₁.val : ℝ) / ((N + 1 : ℕ) : ℝ)) • e.2) -
                ((1 - (k₂.val : ℝ) / ((N + 1 : ℕ) : ℝ)) • e.1 +
                  ((k₂.val : ℝ) / ((N + 1 : ℕ) : ℝ)) • e.2) := by module
            _ = 0 := sub_eq_zero.mpr hk
        rcases smul_eq_zero.mp hdiff with hscal | hvec
        · have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hk_eq : (k₁.val : ℝ) = (k₂.val : ℝ) := by
            field_simp [hpos] at hscal
            linarith
          exact Fin.ext (Nat.cast_injective hk_eq)
        · exact False.elim (he_ne (sub_eq_zero.mp hvec).symm)
      have hz_in_tri : ∀ k : Fin (N + 1), ∃ j : Fin N,
          z_pt k ∈ annTriSet (tris_T[j.val]'j.isLt) := by
        intro k
        have hzk_carr : z_pt k ∈ annSurfCarrier tris_T := by
          rw [hCarr_eq_ST]
          exact hSeg_sub_ST (hz_mem_seg k)
        rcases hzk_carr with ⟨τ, hτ, hzτ⟩
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hτ
        exact ⟨j, hzτ⟩
      choose idx_of hidx_of using hz_in_tri
      obtain ⟨k₁, k₂, hk_ne, hidx_eq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt idx_of (by simp)
      let j₀ := idx_of k₁
      let τ₀ := tris_T[j₀.val]'j₀.isLt
      have hτ₀_mem : τ₀ ∈ tris_T := List.getElem_mem _
      have hz₁_ne_z₂ : z_pt k₁ ≠ z_pt k₂ := fun h => hk_ne (hz_inj h)
      have hz₁_τ₀ : z_pt k₁ ∈ annTriSet τ₀ := hidx_of k₁
      have hz₂_τ₀ : z_pt k₂ ∈ annTriSet τ₀ := by
        have h2 := hidx_of k₂
        simpa only [τ₀, j₀, hidx_eq] using h2
      have hz_bdry : ∀ k : Fin (N + 1), z_pt k ∈ Δ_T \ interior Δ_T := by
        intro k
        have hk_Fm : z_pt k ∈ F_m := he_seg_Fm (hz_mem_seg k)
        dsimp only [F_m] at hk_Fm
        rw [hFm_eq m] at hk_Fm
        refine ⟨hk_Fm.1, ?_⟩
        rw [hInt_eq]
        intro hint
        linarith [hint m, hk_Fm.2]
      rcases List.mem_flatMap.mp hτ₀_mem with ⟨f, hf, hτ₀_f⟩
      have hGetRimIdx : ∃ i : Fin f.2.length,
          τ₀ = (f.1, f.2[i.val]'i.isLt,
            f.2[(i.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        dsimp only [pullbackStarTris] at hτ₀_f
        rcases List.mem_map.mp hτ₀_f with ⟨i, _, hEq⟩
        exact ⟨i, hEq.symm⟩
      obtain ⟨i, hτ₀_eq⟩ := hGetRimIdx
      let q₁ := f.2[i.val]'i.isLt
      let q₂ := f.2[(i.val + 1) % f.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      have hBdryConf : annTriSet τ₀ ∩ (Δ_T \ interior Δ_T) =
          segment ℝ q₁ q₂ ∩ (Δ_T \ interior Δ_T) := by
        have h12 : τ₀.2.1 = q₁ ∧ τ₀.2.2 = q₂ := by rw [hτ₀_eq]; exact ⟨rfl, rfl⟩
        rw [← h12.1, ← h12.2]
        rcases hFanMem f hf with ⟨_, hFan⟩ | ⟨_, hFan⟩ | ⟨_, hFan⟩
        · exact (hFan.2.2.2.2.2.2.2.2.1 τ₀ hτ₀_f).2.2.2.2.1
        · exact (hFan.2.2.2.2.2.2.2.2.1 τ₀ hτ₀_f).2.2.2.2.1
        · exact (hFan.2.2.2.2.2.2.2.2.1 τ₀ hτ₀_f).2.2.2.2.1
      have hz₁_q12 : z_pt k₁ ∈ segment ℝ q₁ q₂ :=
        (Set.ext_iff.mp hBdryConf (z_pt k₁) |>.mp ⟨hz₁_τ₀, hz_bdry k₁⟩).1
      have hz₂_q12 : z_pt k₂ ∈ segment ℝ q₁ q₂ :=
        (Set.ext_iff.mp hBdryConf (z_pt k₂) |>.mp ⟨hz₂_τ₀, hz_bdry k₂⟩).1
      
      have hq_Δ : q₁ ∈ Δ_T ∧ q₂ ∈ Δ_T := by
        rcases hFanMem f hf with ⟨_, hFan⟩ | ⟨_, hFan⟩ | ⟨_, hFan⟩
        · exact ⟨(hPC_sub (hFan.2.2.2.2.1 _ (List.getElem_mem _)).1).1,
            (hPC_sub (hFan.2.2.2.2.1 _ (List.getElem_mem _)).1).1⟩
        · exact ⟨(hPA_sub (hFan.2.2.2.2.1 _ (List.getElem_mem _)).1).1,
            (hPA_sub (hFan.2.2.2.2.1 _ (List.getElem_mem _)).1).1⟩
        · exact ⟨(hPB_sub (hFan.2.2.2.2.1 _ (List.getElem_mem _)).1).1,
            (hPB_sub (hFan.2.2.2.2.1 _ (List.getElem_mem _)).1).1⟩
      have hm_q1_ge : 0 ≤ b_aff m q₁ := by have h := hq_Δ.1; rw [hΔ_eq] at h; exact h m
      have hm_q2_ge : 0 ≤ b_aff m q₂ := by have h := hq_Δ.2; rw [hΔ_eq] at h; exact h m
      have hm_zk : ∀ k : Fin (N + 1), b_aff m (z_pt k) = 0 := by
        intro k
        have hk_Fm : z_pt k ∈ F_m := he_seg_Fm (hz_mem_seg k)
        dsimp only [F_m] at hk_Fm
        rw [hFm_eq m] at hk_Fm
        exact hk_Fm.2
      rw [segment_eq_image] at hz₁_q12 hz₂_q12
      rcases hz₁_q12 with ⟨t₁, ⟨ht₁0, ht₁1⟩, ht₁_eq⟩
      rcases hz₂_q12 with ⟨t₂, ⟨ht₂0, ht₂1⟩, ht₂_eq⟩
      have ht_ne : t₁ ≠ t₂ := by
        intro hEq
        apply hz₁_ne_z₂
        rw [← ht₁_eq, ← ht₂_eq, hEq]
      have hbm_t1 : (1 - t₁) * b_aff m q₁ + t₁ * b_aff m q₂ = 0 := by
        have h := hm_zk k₁
        rw [← ht₁_eq] at h
        change b_aff m ((1 - t₁) • q₁ + t₁ • q₂) = 0 at h
        rw [Convex.combo_affine_apply (by ring)] at h
        simpa only [smul_eq_mul] using h
      have hbm_t2 : (1 - t₂) * b_aff m q₁ + t₂ * b_aff m q₂ = 0 := by
        have h := hm_zk k₂
        rw [← ht₂_eq] at h
        change b_aff m ((1 - t₂) • q₁ + t₂ • q₂) = 0 at h
        rw [Convex.combo_affine_apply (by ring)] at h
        simpa only [smul_eq_mul] using h
      have hbm1 : b_aff m q₁ = 0 := by
        have hsum_pos : 0 < (1 - t₁) + (1 - t₂) := by
          by_contra hle
          have ht1_1 : t₁ = 1 := by linarith
          have ht2_1 : t₂ = 1 := by linarith
          exact ht_ne (ht1_1.trans ht2_1.symm)
        nlinarith
      have hbm2 : b_aff m q₂ = 0 := by
        have hsum_pos : 0 < t₁ + t₂ := by
          by_contra hle
          have ht1_0 : t₁ = 0 := by linarith
          have ht2_0 : t₂ = 0 := by linarith
          exact ht_ne (ht1_0.trans ht2_0.symm)
        nlinarith
      have hMidNotInt : (1 / 2 : ℝ) • (q₁ + q₂) ∉ interior Δ_T := by
        rw [hInt_eq]
        intro hint
        have hpos := hint m
        have hm_mid : b_aff m ((1 / 2 : ℝ) • (q₁ + q₂)) =
            (1 / 2 : ℝ) * b_aff m q₁ + (1 / 2 : ℝ) * b_aff m q₂ := by
          have h : (1 / 2 : ℝ) • (q₁ + q₂) = (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ := smul_add _ _ _
          rw [h, Convex.combo_affine_apply (by norm_num)]
          simp [smul_eq_mul]
        linarith
      have he'_bdry : (q₁, q₂) ∈ annBdryEdges tris_T :=
        (hBdryChar (q₁, q₂)).mpr ⟨f, hf, i, rfl, hMidNotInt⟩
      obtain ⟨_, _, hq_ne, _, hq_sign, hq_canon⟩ := hRimOnFace f hf i m hbm1 hbm2
      obtain ⟨_, _, _, _, _, hCanonUniq⟩ := (hFace m).2 ⟨hMix0, hMix1⟩
      have hz₁_q12' : z_pt k₁ ∈ segment ℝ q₁ q₂ := by
        rw [← ht₁_eq, segment_eq_image]; exact ⟨t₁, ⟨ht₁0, ht₁1⟩, rfl⟩
      have hz₂_q12' : z_pt k₂ ∈ segment ℝ q₁ q₂ := by
        rw [← ht₂_eq, segment_eq_image]; exact ⟨t₂, ⟨ht₂0, ht₂1⟩, rfl⟩
      have hSegEq : segment ℝ q₁ q₂ = segment ℝ e.1 e.2 :=
        hCanonUniq (segment ℝ q₁ q₂) (segment ℝ e.1 e.2) hq_canon he_canon
          ⟨z_pt k₁, ⟨hz₁_q12', hz_mem_seg k₁⟩, z_pt k₂, ⟨hz₂_q12', hz_mem_seg k₂⟩, hz₁_ne_z₂⟩
      rcases hSegEndpointsEq q₁ q₂ e.1 e.2 hq_ne hSegEq with ⟨hq1e1, hq2e2⟩ | ⟨hq1e2, hq2e1⟩
      · have he_eq : e = (q₁, q₂) := Prod.ext hq1e1.symm hq2e2.symm
        rwa [he_eq]
      · exfalso
        rw [← hq2e1, ← hq1e2] at he_sign
        let V0_m := (Finset.univ.erase m).filter (fun idx => inV0 idx = true)
        let V1_m := (Finset.univ.erase m).filter (fun idx => inV0 idx = false)
        let ξ_Fm : R3 := ((V1_m.card : ℝ)⁻¹ • ∑ idx ∈ V1_m, vtx idx) -
          ((V0_m.card : ℝ)⁻¹ • ∑ idx ∈ V0_m, vtx idx)
        change target_sgn * det3Vec (vtx m - q₂) ξ_Fm (q₁ - q₂) < 0 at he_sign
        have hFlip : det3Vec (vtx m - q₂) ξ_Fm (q₁ - q₂) =
            -det3Vec (vtx m - q₁) ξ_Fm (q₂ - q₁) := by
          unfold det3Vec
          simp only [PiLp.sub_apply]
          ring
        rw [hFlip, mul_neg] at he_sign
        linarith

