import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part30

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem conformed_disk_2d_conformity_and_vertex_fans : ∀ (O_B : Set R3) (K K₁ : CombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
      IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      (∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris, dTriFinset τ₁ = dTriFinset τ₂ → τ₁ = τ₂) ∧
      ∃ dStarVerts : Fin K₁.n → List (Fin K₁.n),
        ValidDiskStarFans K₁ DVerts qPos dTris dStarVerts ∧
        ∀ u ∈ DVerts,
          let zs := dStarVerts u
          (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
            ∀ τ ∈ dTris, u ∈ dTriFinset τ →
              ∃ k : Fin zs.length,
                dTriFinset τ =
                  {u, zs[k.val]'k.isLt,
                   zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) ∧
          (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
            ∀ τ ∈ dTris, u ∈ dTriFinset τ →
              ∃ k : ℕ, ∃ hk : k + 1 < zs.length,
                dTriFinset τ = {u, zs[k]'(by omega), zs[k + 1]'hk}) :=
by
  classical
  intro O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _,
    hSqTri, hInjQ, hDVerts, hDiskTris, _, _, _, _, _, hEdgeProp, _, _⟩ := hConf

  
  
  
  
  have hTriHull3_iff : ∀ (A B C p : ℝ × ℝ),
      p ∈ triHull2D (A, B, C) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          p = α • A + β • B + γ • C := by
    intro A B C p
    let S_bary : Set (ℝ × ℝ) :=
      {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ q = α • A + β • B + γ • C}
    have hSub : triHull2D (A, B, C) ⊆ S_bary := by
      refine convexHull_min ?_ ?_
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · intro x hx y hy a b ha hb hab
        rcases hx with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
        rcases hy with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext <;> simp <;> ring
    constructor
    · intro hp
      exact hSub hp
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hA_in : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB_in : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC_in : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hConv : Convex ℝ (triHull2D (A, B, C)) := convex_convexHull ℝ _
      by_cases hβγ : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        simpa [hα1, hβ0, hγ0] using hA_in
      · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hβγ)
        let q : ℝ × ℝ := (β / (β + γ)) • B + (γ / (β + γ)) • C
        have hq_in : q ∈ triHull2D (A, B, C) := by
          refine hConv hB_in hC_in (div_nonneg hβ (le_of_lt hβγ_pos))
            (div_nonneg hγ (le_of_lt hβγ_pos)) ?_
          field_simp [ne_of_gt hβγ_pos]
        have hEq : α • A + β • B + γ • C = α • A + (β + γ) • q := by
          dsimp only [q]
          have hne : β + γ ≠ 0 := ne_of_gt hβγ_pos
          ext <;> simp [smul_eq_mul] <;> field_simp [hne] <;> ring
        rw [hEq]
        exact hConv hA_in hq_in hα (le_of_lt hβγ_pos) (by linarith)

  have hTriClosed : ∀ (A B C : ℝ × ℝ), IsClosed (triHull2D (A, B, C)) := by
    intro A B C
    let Δ₂ : Set (ℝ × ℝ) :=
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ {w : ℝ × ℝ | w.1 + w.2 ≤ 1}
    have hComp_Δ₂ : IsCompact Δ₂ :=
      (isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
    let φ : ℝ × ℝ → ℝ × ℝ := fun w =>
      ((1 - w.1 - w.2) * A.1 + w.1 * B.1 + w.2 * C.1,
       (1 - w.1 - w.2) * A.2 + w.1 * B.2 + w.2 * C.2)
    have hCont_φ : Continuous φ :=
      ((((continuous_const.sub continuous_fst).sub continuous_snd).mul continuous_const).add
        (continuous_fst.mul continuous_const) |>.add
        (continuous_snd.mul continuous_const)).prodMk
      ((((continuous_const.sub continuous_fst).sub continuous_snd).mul continuous_const).add
        (continuous_fst.mul continuous_const) |>.add
        (continuous_snd.mul continuous_const))
    have hImgEq : triHull2D (A, B, C) = φ '' Δ₂ := by
      ext p
      rw [hTriHull3_iff]
      constructor
      · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
        refine ⟨(β, γ), ⟨⟨⟨hβ, by linarith⟩, ⟨hγ, by linarith⟩⟩,
          show β + γ ≤ 1 by linarith⟩, ?_⟩
        have hα' : α = 1 - β - γ := by linarith
        subst hα'
        ext <;> simp [φ, smul_eq_mul]
      · rintro ⟨⟨β, γ⟩, ⟨⟨⟨hβ, _⟩, ⟨hγ, _⟩⟩, hβγ⟩, rfl⟩
        change 0 ≤ β at hβ
        change 0 ≤ γ at hγ
        change β + γ ≤ 1 at hβγ
        refine ⟨1 - β - γ, β, γ, by linarith, hβ, hγ, by ring, ?_⟩
        ext <;> simp [φ, smul_eq_mul]
    rw [hImgEq]
    exact (hComp_Δ₂.image hCont_φ).isClosed

  have hTriIntOfPos : ∀ (A B C : ℝ × ℝ),
      det2D (B - A) (C - A) ≠ 0 →
      ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
        α • A + β • B + γ • C ∈ interior (triHull2D (A, B, C)) := by
    intro A B C hD_ne α β γ hα hβ hγ hsum
    set D := det2D (B - A) (C - A)
    let β_T : ℝ × ℝ → ℝ := fun p => det2D (p - A) (C - A) / D
    let γ_T : ℝ × ℝ → ℝ := fun p => det2D (B - A) (p - A) / D
    let α_T : ℝ × ℝ → ℝ := fun p => 1 - β_T p - γ_T p
    have hCont_β : Continuous β_T := by
      change Continuous (fun p : ℝ × ℝ =>
        ((p.1 - A.1) * (C.2 - A.2) - (p.2 - A.2) * (C.1 - A.1)) / D)
      exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D
    have hCont_γ : Continuous γ_T := by
      change Continuous (fun p : ℝ × ℝ =>
        ((B.1 - A.1) * (p.2 - A.2) - (B.2 - A.2) * (p.1 - A.1)) / D)
      exact (((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const)))).div_const D
    have hCont_α : Continuous α_T := (continuous_const.sub hCont_β).sub hCont_γ
    let U_T : Set (ℝ × ℝ) := {p | 0 < α_T p ∧ 0 < β_T p ∧ 0 < γ_T p}
    have hOpen_U : IsOpen U_T :=
      (isOpen_lt continuous_const hCont_α).inter
        ((isOpen_lt continuous_const hCont_β).inter (isOpen_lt continuous_const hCont_γ))
    have hSub_U : U_T ⊆ triHull2D (A, B, C) := by
      intro p ⟨hαp, hβp, hγp⟩
      rw [hTriHull3_iff]
      refine ⟨α_T p, β_T p, γ_T p, le_of_lt hαp, le_of_lt hβp, le_of_lt hγp, by ring, ?_⟩
      dsimp only [α_T, β_T, γ_T]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hD_ne]
        dsimp only [D, det2D]; simp; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [hD_ne]
        dsimp only [D, det2D]; simp; ring
    refine interior_maximal hSub_U hOpen_U ?_
    set p₀ := α • A + β • B + γ • C
    have hpA : α • A + β • B + γ • C - A = β • (B - A) + γ • (C - A) := by
      have hα_sub : α = 1 - β - γ := by linarith
      rw [hα_sub]
      ext <;> simp [smul_eq_mul] <;> ring
    have hβ_eq : β_T p₀ = β := by
      dsimp only [β_T, p₀]
      rw [hpA]
      have hdet : det2D (β • (B - A) + γ • (C - A)) (C - A) = β * D := by
        dsimp only [D, det2D]; simp [smul_eq_mul]; ring
      rw [hdet, mul_div_cancel_right₀ _ hD_ne]
    have hγ_eq : γ_T p₀ = γ := by
      dsimp only [γ_T, p₀]
      rw [hpA]
      have hdet : det2D (B - A) (β • (B - A) + γ • (C - A)) = γ * D := by
        dsimp only [D, det2D]; simp [smul_eq_mul]; ring
      rw [hdet, mul_div_cancel_right₀ _ hD_ne]
    have hα_eq : α_T p₀ = α := by
      dsimp only [α_T]
      rw [hβ_eq, hγ_eq]
      linarith
    exact ⟨by linarith, by linarith, by linarith⟩

  have hHullOfFinsetEq : ∀ (τ : Fin K₁.n × Fin K₁.n × Fin K₁.n) (u w z : Fin K₁.n),
      dTriFinset τ = {u, w, z} →
      triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) = triHull2D (qPos u, qPos w, qPos z) := by
    intro τ u w z hEq
    have hSetEq : ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ)) =
        {qPos u, qPos w, qPos z} := by
      have h1 : ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ)) =
          qPos '' (dTriFinset τ : Set (Fin K₁.n)) := by
        ext y
        simp [dTriFinset]
      have h2 : ({qPos u, qPos w, qPos z} : Set (ℝ × ℝ)) =
          qPos '' (({u, w, z} : Finset (Fin K₁.n)) : Set (Fin K₁.n)) := by
        ext y
        simp
      rw [h1, h2, hEq]
    dsimp only [triHull2D]
    rw [hSetEq]

  have hIntUniq : ∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris,
      (interior (triHull2D (qPos τ₁.1, qPos τ₁.2.1, qPos τ₁.2.2)) ∩
       interior (triHull2D (qPos τ₂.1, qPos τ₂.2.1, qPos τ₂.2.2))).Nonempty →
      τ₁ = τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ hNon
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hτ₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hτ₂
    by_cases hij : i₁ = i₂
    · subst hij; rfl
    · exfalso
      let mTris := dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))
      have hlen : mTris.length = dTris.length := List.length_map _
      let fi₁ : Fin mTris.length := ⟨i₁, hlen ▸ hi₁⟩
      let fi₂ : Fin mTris.length := ⟨i₂, hlen ▸ hi₂⟩
      have hfi_ne : fi₁ ≠ fi₂ := fun h => hij (Fin.ext_iff.mp h)
      have hDisj : Disjoint (interior (triHull2D (mTris[fi₁.val]'fi₁.isLt)))
          (interior (triHull2D (mTris[fi₂.val]'fi₂.isLt))) := hSqTri.2.1 fi₁ fi₂ hfi_ne
      simp only [mTris, fi₁, fi₂, List.getElem_map] at hDisj
      exact Set.disjoint_left.mp hDisj hNon.some_mem.1 hNon.some_mem.2

  have hTriBasic : ∀ τ ∈ dTris,
      0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) ∧
      τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
      dTriFinset τ ⊆ DVerts := by
    intro τ hτ
    have hdet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
      hSqTri.1 (qPos τ.1, qPos τ.2.1, qPos τ.2.2) (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    have h12 : τ.1 ≠ τ.2.1 := by
      intro h; rw [h] at hdet; simp [det2D] at hdet
    have h13 : τ.1 ≠ τ.2.2 := by
      intro h; rw [h] at hdet; simp [det2D] at hdet
    have h23 : τ.2.1 ≠ τ.2.2 := by
      intro h; rw [h] at hdet
      have hz : det2D (qPos τ.2.2 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) = 0 := by
        unfold det2D; ring
      linarith
    refine ⟨hdet, h12, h13, h23, ?_⟩
    intro x hx
    exact (hDVerts x).mpr ⟨τ, hτ, hx⟩

  have hTriUniq : ∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris, dTriFinset τ₁ = dTriFinset τ₂ → τ₁ = τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ hFinEq
    have hCentSum : ∀ τ ∈ dTris,
        (∑ x ∈ dTriFinset τ, (1 / 3 : ℝ) • qPos x) = dTriCentroid2D qPos τ := by
      intro τ hτ
      obtain ⟨_, h12, h13, h23, _⟩ := hTriBasic τ hτ
      have ha : τ.1 ∉ ({τ.2.1, τ.2.2} : Finset (Fin K₁.n)) := by simp [h12, h13]
      have hb : τ.2.1 ∉ ({τ.2.2} : Finset (Fin K₁.n)) := by simp [h23]
      dsimp only [dTriFinset, dTriCentroid2D]
      rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton, add_assoc]
    have hCentInt : ∀ τ ∈ dTris,
        dTriCentroid2D qPos τ ∈ interior (triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)) := by
      intro τ hτ
      have hdet := (hTriBasic τ hτ).1
      exact hTriIntOfPos _ _ _ (ne_of_gt hdet) (1 / 3) (1 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hEqCent : dTriCentroid2D qPos τ₁ = dTriCentroid2D qPos τ₂ := by
      rw [← hCentSum τ₁ hτ₁, ← hCentSum τ₂ hτ₂, hFinEq]
    refine hIntUniq τ₁ hτ₁ τ₂ hτ₂ ⟨dTriCentroid2D qPos τ₁, hCentInt τ₁ hτ₁, ?_⟩
    rw [hEqCent]
    exact hCentInt τ₂ hτ₂

  have hThirdVert : ∀ τ ∈ dTris, ∀ u ∈ dTriFinset τ, ∀ w ∈ dTriFinset τ, u ≠ w →
      ∃ z ∈ DVerts, z ≠ u ∧ z ≠ w ∧ dTriFinset τ = {u, w, z} := by
    intro τ hτ u hu w hw huw
    obtain ⟨_, h12, h13, h23, hSubD⟩ := hTriBasic τ hτ
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact absurd rfl huw
    · refine ⟨τ.2.2, hSubD (by simp [dTriFinset]), Ne.symm h13, Ne.symm h23, ?_⟩
      ext x; simp [dTriFinset]
    · refine ⟨τ.2.1, hSubD (by simp [dTriFinset]), Ne.symm h12, h23, ?_⟩
      ext x; simp [dTriFinset]; tauto
    · refine ⟨τ.2.2, hSubD (by simp [dTriFinset]), Ne.symm h23, Ne.symm h13, ?_⟩
      ext x; simp [dTriFinset]; tauto
    · exact absurd rfl huw
    · refine ⟨τ.1, hSubD (by simp [dTriFinset]), h12, h13, ?_⟩
      ext x; simp [dTriFinset]; tauto
    · refine ⟨τ.2.1, hSubD (by simp [dTriFinset]), h23, Ne.symm h12, ?_⟩
      ext x; simp [dTriFinset]; tauto
    · refine ⟨τ.1, hSubD (by simp [dTriFinset]), h13, h12, ?_⟩
      ext x; simp [dTriFinset]; tauto
    · exact absurd rfl huw

  have hMidPerturb : ∀ τ ∈ dTris, ∀ u w z : Fin K₁.n,
      dTriFinset τ = {u, w, z} →
      0 < det2D (qPos w - qPos u) (qPos z - qPos u) →
      let v := qPos w - qPos u
      let n_L : ℝ × ℝ := (-v.2, v.1)
      let v_z := qPos z - qPos u
      let n_Lz : ℝ × ℝ := (-v_z.2, v_z.1)
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w + δ • n_L ∈
          interior (triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) ∧
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos z - δ • n_Lz ∈
          interior (triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) := by
    intro τ _ u w z hFinEq hD
    rw [hHullOfFinsetEq τ u w z hFinEq]
    set D := det2D (qPos w - qPos u) (qPos z - qPos u)
    have hD_ne : D ≠ 0 := ne_of_gt hD
    dsimp only
    constructor
    · set v := qPos w - qPos u
      let n_L : ℝ × ℝ := (-v.2, v.1)
      have hv_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
        by_contra hle
        have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
        have hD0 : D = 0 := by
          dsimp only [D, det2D]
          change v.1 * (qPos z - qPos u).2 - v.2 * (qPos z - qPos u).1 = 0
          rw [hv1, hv2]; ring
        linarith
      let c₁ : ℝ := det2D n_L (qPos z - qPos u) / D
      let c₂ : ℝ := det2D v n_L / D
      have hc₂_pos : 0 < c₂ := by
        have hnum : det2D v n_L = v.1 ^ 2 + v.2 ^ 2 := by
          dsimp only [n_L, det2D]; ring
        dsimp only [c₂]
        rw [hnum]
        exact div_pos hv_pos hD
      have hnL_decomp : n_L = c₁ • (qPos w - qPos u) + c₂ • (qPos z - qPos u) := by
        dsimp only [c₁, c₂]
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]
          field_simp [hD_ne]
          dsimp only [D, v, n_L, det2D]; simp; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
          field_simp [hD_ne]
          dsimp only [D, v, n_L, det2D]; simp; ring
      let M : ℝ := 1 + |c₁| + c₂
      have hM_pos : 0 < M := by dsimp only [M]; linarith [abs_nonneg c₁]
      refine ⟨1 / (4 * M), div_pos one_pos (by linarith), ?_⟩
      intro δ ⟨hδ_pos, hδ_lt⟩
      have hδM : δ * M < 1 / 4 := by
        have h := (lt_div_iff₀ (by linarith : 0 < 4 * M)).mp hδ_lt
        linarith
      have hc1_lo : -(1 / 4) < δ * c₁ := by
        have hle : -|c₁| ≤ c₁ := neg_abs_le c₁
        have h1 : δ * |c₁| ≤ δ * M := by dsimp only [M]; nlinarith [abs_nonneg c₁]
        nlinarith
      have hc1_hi : δ * |c₁| < 1 / 4 := by
        have h1 : δ * |c₁| ≤ δ * M := by dsimp only [M]; nlinarith [abs_nonneg c₁]
        linarith
      have hc12_hi : δ * (c₁ + c₂) < 1 / 4 := by
        have hle : c₁ + c₂ ≤ M := by dsimp only [M]; linarith [le_abs_self c₁]
        nlinarith
      have hEqPt : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w + δ • n_L =
          (1 / 2 - δ * (c₁ + c₂)) • qPos u + (1 / 2 + δ * c₁) • qPos w +
            (δ * c₂) • qPos z := by
        rw [hnL_decomp]
        ext <;> simp [smul_eq_mul] <;> ring
      rw [hEqPt]
      exact hTriIntOfPos (qPos u) (qPos w) (qPos z) hD_ne
        (1 / 2 - δ * (c₁ + c₂)) (1 / 2 + δ * c₁) (δ * c₂)
        (by linarith) (by linarith) (mul_pos hδ_pos hc₂_pos) (by ring)
    · set v_z := qPos z - qPos u
      let n_Lz : ℝ × ℝ := (-v_z.2, v_z.1)
      have hvz_pos : 0 < v_z.1 ^ 2 + v_z.2 ^ 2 := by
        by_contra hle
        have hv1 : v_z.1 = 0 := by nlinarith [sq_nonneg v_z.1, sq_nonneg v_z.2]
        have hv2 : v_z.2 = 0 := by nlinarith [sq_nonneg v_z.1, sq_nonneg v_z.2]
        have hD0 : D = 0 := by
          dsimp only [D, det2D]
          change (qPos w - qPos u).1 * v_z.2 - (qPos w - qPos u).2 * v_z.1 = 0
          rw [hv1, hv2]; ring
        linarith
      let c₁' : ℝ := det2D (-n_Lz) v_z / D
      let c₂' : ℝ := det2D (qPos w - qPos u) (-n_Lz) / D
      have hc₁'_pos : 0 < c₁' := by
        have hnum : det2D (-n_Lz) v_z = v_z.1 ^ 2 + v_z.2 ^ 2 := by
          dsimp only [n_Lz, det2D]; simp; ring
        dsimp only [c₁']
        rw [hnum]
        exact div_pos hvz_pos hD
      have hnLz_decomp : -n_Lz = c₁' • (qPos w - qPos u) + c₂' • (qPos z - qPos u) := by
        dsimp only [c₁', c₂']
        ext
        · simp only [Prod.fst_neg, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub]
          field_simp [hD_ne]
          dsimp only [D, v_z, n_Lz, det2D]; simp; ring
        · simp only [Prod.snd_neg, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
          field_simp [hD_ne]
          dsimp only [D, v_z, n_Lz, det2D]; simp; ring
      let M' : ℝ := 1 + c₁' + |c₂'|
      have hM'_pos : 0 < M' := by dsimp only [M']; linarith [abs_nonneg c₂']
      refine ⟨1 / (4 * M'), div_pos one_pos (by linarith), ?_⟩
      intro δ ⟨hδ_pos, hδ_lt⟩
      have hδM : δ * M' < 1 / 4 := by
        have h := (lt_div_iff₀ (by linarith : 0 < 4 * M')).mp hδ_lt
        linarith
      have hc2_lo : -(1 / 4) < δ * c₂' := by
        have hle : -|c₂'| ≤ c₂' := neg_abs_le c₂'
        have h1 : δ * |c₂'| ≤ δ * M' := by dsimp only [M']; nlinarith [abs_nonneg c₂']
        nlinarith
      have hc12_hi : δ * (c₁' + c₂') < 1 / 4 := by
        have hle : c₁' + c₂' ≤ M' := by dsimp only [M']; linarith [le_abs_self c₂']
        nlinarith
      have hEqPt : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos z - δ • n_Lz =
          (1 / 2 - δ * (c₁' + c₂')) • qPos u + (δ * c₁') • qPos w +
            (1 / 2 + δ * c₂') • qPos z := by
        have hsub : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos z - δ • n_Lz =
            (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos z + δ • (-n_Lz) := by
          ext <;> simp [smul_eq_mul] <;> ring
        rw [hsub, hnLz_decomp]
        ext <;> simp [smul_eq_mul] <;> ring
      rw [hEqPt]
      exact hTriIntOfPos (qPos u) (qPos w) (qPos z) hD_ne
        (1 / 2 - δ * (c₁' + c₂')) (δ * c₁') (1 / 2 + δ * c₂')
        (by linarith) (mul_pos hδ_pos hc₁'_pos) (by linarith) (by ring)

  have hSimpSingle : ∀ (x i : Fin K₁.n),
      simpBarycenter K₁.n {x} i = if i = x then 1 else 0 := by
    intro x i
    simp [simpBarycenter]

  have hG₁_eval : ∀ τ ∈ dTris, ∀ α β γ : ℝ,
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      let p := α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2
      g₁ p τ.1 = α ∧ g₁ p τ.2.1 = β ∧ g₁ p τ.2.2 = γ ∧
      (∀ i : Fin K₁.n, 0 < g₁ p i → i ∈ dTriFinset τ) := by
    intro τ hτ α β γ hα hβ hγ hsum
    obtain ⟨_, h12, h13, h23, _⟩ := hTriBasic τ hτ
    have hEq := (hDiskTris τ hτ).2.2 α β γ hα hβ hγ hsum
    have hAt : ∀ i : Fin K₁.n,
        g₁ (α • qPos τ.1 + β • qPos τ.2.1 + γ • qPos τ.2.2) i =
          α * (if i = τ.1 then 1 else 0) + β * (if i = τ.2.1 then 1 else 0) +
            γ * (if i = τ.2.2 then 1 else 0) := by
      intro i
      have hi := congrFun hEq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSimpSingle] at hi
      exact hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hAt τ.1]; simp [h12, h13]
    · rw [hAt τ.2.1]; simp [Ne.symm h12, h23]
    · rw [hAt τ.2.2]; simp [Ne.symm h13, Ne.symm h23]
    · intro i hpos
      by_contra hnot
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hAt i] at hpos
      simp [hnot.1, hnot.2.1, hnot.2.2] at hpos

  have hVertConf : ∀ u ∈ DVerts,
      qPos u ∈ closedSquare2 1 ∧
      ∀ τ ∈ dTris, (qPos u ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ↔ u ∈ dTriFinset τ) := by
    intro u hu
    obtain ⟨τ₀, hτ₀, hu₀⟩ := (hDVerts u).mp hu
    have hqu_in₀ : qPos u ∈ triHull2D (qPos τ₀.1, qPos τ₀.2.1, qPos τ₀.2.2) := by
      refine subset_convexHull ℝ _ ?_
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu₀
      rcases hu₀ with rfl | rfl | rfl <;> simp
    have hqu_sq : qPos u ∈ closedSquare2 1 := by
      rw [hSqTri.2.2]
      exact ⟨(qPos τ₀.1, qPos τ₀.2.1, qPos τ₀.2.2), List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩, hqu_in₀⟩
    have hg₁_u : g₁ (qPos u) u = 1 := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu₀
      rcases hu₀ with rfl | rfl | rfl
      · have h := (hG₁_eval τ₀ hτ₀ 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
        simpa using h
      · have h := (hG₁_eval τ₀ hτ₀ 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
        simpa using h
      · have h := (hG₁_eval τ₀ hτ₀ 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1
        simpa using h
    refine ⟨hqu_sq, ?_⟩
    intro τ hτ
    constructor
    · intro hmem
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩ := (hTriHull3_iff _ _ _ _).mp hmem
      refine (hG₁_eval τ hτ α β γ hα hβ hγ hsum).2.2.2 u ?_
      rw [← hp, hg₁_u]
      exact one_pos
    · intro huτ
      refine subset_convexHull ℝ _ ?_
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at huτ
      rcases huτ with rfl | rfl | rfl <;> simp

  have hEdgeConf : ∀ τ₀ ∈ dTris, ∀ u ∈ dTriFinset τ₀, ∀ w ∈ dTriFinset τ₀, u ≠ w →
      ∀ τ ∈ dTris,
        ((1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w ∈
          triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ↔
            ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ) := by
    intro τ₀ hτ₀ u hu₀ w hw₀ huw τ hτ
    let m := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w
    have hg₁_uw : 0 < g₁ m u ∧ 0 < g₁ m w := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu₀ hw₀
      rcases hu₀ with rfl | rfl | rfl <;> rcases hw₀ with rfl | rfl | rfl
      · exact absurd rfl huw
      · have h := hG₁_eval τ₀ hτ₀ (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hm : m = (1 / 2 : ℝ) • qPos τ₀.1 + (1 / 2 : ℝ) • qPos τ₀.2.1 + (0 : ℝ) • qPos τ₀.2.2 := by simp [m]
        rw [hm]; exact ⟨by linarith [h.1], by linarith [h.2.1]⟩
      · have h := hG₁_eval τ₀ hτ₀ (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hm : m = (1 / 2 : ℝ) • qPos τ₀.1 + (0 : ℝ) • qPos τ₀.2.1 + (1 / 2 : ℝ) • qPos τ₀.2.2 := by simp [m]
        rw [hm]; exact ⟨by linarith [h.1], by linarith [h.2.2.1]⟩
      · have h := hG₁_eval τ₀ hτ₀ (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hm : m = (1 / 2 : ℝ) • qPos τ₀.1 + (1 / 2 : ℝ) • qPos τ₀.2.1 + (0 : ℝ) • qPos τ₀.2.2 := by
          dsimp only [m]; rw [add_comm]; simp
        rw [hm]; exact ⟨by linarith [h.2.1], by linarith [h.1]⟩
      · exact absurd rfl huw
      · have h := hG₁_eval τ₀ hτ₀ 0 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hm : m = (0 : ℝ) • qPos τ₀.1 + (1 / 2 : ℝ) • qPos τ₀.2.1 + (1 / 2 : ℝ) • qPos τ₀.2.2 := by simp [m]
        rw [hm]; exact ⟨by linarith [h.2.1], by linarith [h.2.2.1]⟩
      · have h := hG₁_eval τ₀ hτ₀ (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hm : m = (1 / 2 : ℝ) • qPos τ₀.1 + (0 : ℝ) • qPos τ₀.2.1 + (1 / 2 : ℝ) • qPos τ₀.2.2 := by
          dsimp only [m]; rw [add_comm]; simp
        rw [hm]; exact ⟨by linarith [h.2.2.1], by linarith [h.1]⟩
      · have h := hG₁_eval τ₀ hτ₀ 0 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hm : m = (0 : ℝ) • qPos τ₀.1 + (1 / 2 : ℝ) • qPos τ₀.2.1 + (1 / 2 : ℝ) • qPos τ₀.2.2 := by
          dsimp only [m]; rw [add_comm]; simp
        rw [hm]; exact ⟨by linarith [h.2.2.1], by linarith [h.2.1]⟩
      · exact absurd rfl huw
    constructor
    · intro hmem x hx
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩ := (hTriHull3_iff _ _ _ _).mp hmem
      have hpos_imp := (hG₁_eval τ hτ α β γ hα hβ hγ hsum).2.2.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hpos_imp x (by rw [← hp]; exact hg₁_uw.1)
      · exact hpos_imp x (by rw [← hp]; exact hg₁_uw.2)
    · intro hSub
      have hu_D : u ∈ DVerts := (hTriBasic τ₀ hτ₀).2.2.2.2 hu₀
      have hw_D : w ∈ DVerts := (hTriBasic τ₀ hτ₀).2.2.2.2 hw₀
      have hu_hull := ((hVertConf u hu_D).2 τ hτ).mpr (hSub (by simp))
      have hw_hull := ((hVertConf w hw_D).2 τ hτ).mpr (hSub (by simp))
      exact convex_convexHull ℝ _ hu_hull hw_hull (by norm_num) (by norm_num) (by norm_num)

  have hInterConf : ∀ u ∈ DVerts, ∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris,
      u ∈ dTriFinset τ₁ → u ∈ dTriFinset τ₂ →
      ∀ p ∈ triHull2D (qPos τ₁.1, qPos τ₁.2.1, qPos τ₁.2.2) ∩
            triHull2D (qPos τ₂.1, qPos τ₂.2.1, qPos τ₂.2.2),
        p ≠ qPos u →
        ∃ w ∈ DVerts, w ≠ u ∧
          ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₁ ∧
          ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₂ := by
    intro u _ τ₁ hτ₁ τ₂ hτ₂ hu₁ hu₂ p ⟨hp₁, hp₂⟩ hp_ne
    obtain ⟨_, h12, h13, h23, hSubD₁⟩ := hTriBasic τ₁ hτ₁
    obtain ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩ := (hTriHull3_iff _ _ _ _).mp hp₁
    obtain ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hp₂_eq⟩ := (hTriHull3_iff _ _ _ _).mp hp₂
    have hEval₁ := hG₁_eval τ₁ hτ₁ α₁ β₁ γ₁ hα₁ hβ₁ hγ₁ hsum₁
    have hPos₂ := (hG₁_eval τ₂ hτ₂ α₂ β₂ γ₂ hα₂ hβ₂ hγ₂ hsum₂).2.2.2
    have hSubPair : ∀ {x : Fin K₁.n}, x ∈ dTriFinset τ₁ → x ∈ dTriFinset τ₂ →
        ({u, x} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₁ ∧
        ({u, x} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₂ := by
      intro x hx₁ hx₂
      constructor
      · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
    have hu₁' := hu₁
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu₁'
    rcases hu₁' with rfl | rfl | rfl
    · by_cases hβ_pos : 0 < β₁
      · have hw₂ : τ₁.2.1 ∈ dTriFinset τ₂ := by
          refine hPos₂ τ₁.2.1 ?_
          rw [← hp₂_eq, hEval₁.2.1]; exact hβ_pos
        have hw₁ : τ₁.2.1 ∈ dTriFinset τ₁ := by simp [dTriFinset]
        exact ⟨τ₁.2.1, hSubD₁ hw₁, Ne.symm h12, (hSubPair hw₁ hw₂).1, (hSubPair hw₁ hw₂).2⟩
      · have hβ0 : β₁ = 0 := le_antisymm (not_lt.mp hβ_pos) hβ₁
        have hγ_pos : 0 < γ₁ := by
          rcases eq_or_lt_of_le hγ₁ with hγ0 | hpos
          · exfalso; apply hp_ne
            have hα1 : α₁ = 1 := by linarith
            simp [hα1, hβ0, ← hγ0]
          · exact hpos
        have hw₂ : τ₁.2.2 ∈ dTriFinset τ₂ := by
          refine hPos₂ τ₁.2.2 ?_
          rw [← hp₂_eq, hEval₁.2.2.1]; exact hγ_pos
        have hw₁ : τ₁.2.2 ∈ dTriFinset τ₁ := by simp [dTriFinset]
        exact ⟨τ₁.2.2, hSubD₁ hw₁, Ne.symm h13, (hSubPair hw₁ hw₂).1, (hSubPair hw₁ hw₂).2⟩
    · by_cases hα_pos : 0 < α₁
      · have hw₂ : τ₁.1 ∈ dTriFinset τ₂ := by
          refine hPos₂ τ₁.1 ?_
          rw [← hp₂_eq, hEval₁.1]; exact hα_pos
        have hw₁ : τ₁.1 ∈ dTriFinset τ₁ := by simp [dTriFinset]
        exact ⟨τ₁.1, hSubD₁ hw₁, h12, (hSubPair hw₁ hw₂).1, (hSubPair hw₁ hw₂).2⟩
      · have hα0 : α₁ = 0 := le_antisymm (not_lt.mp hα_pos) hα₁
        have hγ_pos : 0 < γ₁ := by
          rcases eq_or_lt_of_le hγ₁ with hγ0 | hpos
          · exfalso; apply hp_ne
            have hβ1 : β₁ = 1 := by linarith
            simp [hα0, hβ1, ← hγ0]
          · exact hpos
        have hw₂ : τ₁.2.2 ∈ dTriFinset τ₂ := by
          refine hPos₂ τ₁.2.2 ?_
          rw [← hp₂_eq, hEval₁.2.2.1]; exact hγ_pos
        have hw₁ : τ₁.2.2 ∈ dTriFinset τ₁ := by simp [dTriFinset]
        exact ⟨τ₁.2.2, hSubD₁ hw₁, Ne.symm h23, (hSubPair hw₁ hw₂).1, (hSubPair hw₁ hw₂).2⟩
    · by_cases hα_pos : 0 < α₁
      · have hw₂ : τ₁.1 ∈ dTriFinset τ₂ := by
          refine hPos₂ τ₁.1 ?_
          rw [← hp₂_eq, hEval₁.1]; exact hα_pos
        have hw₁ : τ₁.1 ∈ dTriFinset τ₁ := by simp [dTriFinset]
        exact ⟨τ₁.1, hSubD₁ hw₁, h13, (hSubPair hw₁ hw₂).1, (hSubPair hw₁ hw₂).2⟩
      · have hα0 : α₁ = 0 := le_antisymm (not_lt.mp hα_pos) hα₁
        have hβ_pos : 0 < β₁ := by
          rcases eq_or_lt_of_le hβ₁ with hβ0 | hpos
          · exfalso; apply hp_ne
            have hγ1 : γ₁ = 1 := by linarith
            simp [hα0, ← hβ0, hγ1]
          · exact hpos
        have hw₂ : τ₁.2.1 ∈ dTriFinset τ₂ := by
          refine hPos₂ τ₁.2.1 ?_
          rw [← hp₂_eq, hEval₁.2.1]; exact hβ_pos
        have hw₁ : τ₁.2.1 ∈ dTriFinset τ₁ := by simp [dTriFinset]
        exact ⟨τ₁.2.1, hSubD₁ hw₁, h23, (hSubPair hw₁ hw₂).1, (hSubPair hw₁ hw₂).2⟩

  
  
  
  
  let sqBdry : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1}

  have hSqConv : Convex ℝ (closedSquare2 1) := by
    intro p hp q hq a b ha hb hab
    constructor
    · calc
        |(a • p + b • q).1| = |a * p.1 + b * q.1| := rfl
        _ ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
        _ = a * |p.1| + b * |q.1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp.1 ha)
            (mul_le_mul_of_nonneg_left hq.1 hb)
        _ = 1 := by linarith
    · calc
        |(a • p + b • q).2| = |a * p.2 + b * q.2| := rfl
        _ ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
        _ = a * |p.2| + b * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
            (mul_le_mul_of_nonneg_left hq.2 hb)
        _ = 1 := by linarith

  have hSegBdry : ∀ (q_u q_w : ℝ × ℝ),
      q_u ∈ closedSquare2 1 → q_w ∈ closedSquare2 1 → q_u ≠ q_w →
      let m : ℝ × ℝ := (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q_w
      let v : ℝ × ℝ := q_w - q_u
      let n_L : ℝ × ℝ := (-v.2, v.1)
      (segment ℝ q_u q_w ⊆ sqBdry ↔ max (|m.1|) (|m.2|) = 1) ∧
      (¬ (segment ℝ q_u q_w ⊆ sqBdry) →
        ∀ K_avoid : Set (ℝ × ℝ), IsClosed K_avoid → m ∉ K_avoid →
          ∃ δ : ℝ, 0 < δ ∧ m + δ • n_L ∈ closedSquare2 1 \ K_avoid ∧
            m - δ • n_L ∈ closedSquare2 1 \ K_avoid) ∧
      (segment ℝ q_u q_w ⊆ sqBdry →
        max (|q_u.1|) (|q_u.2|) = 1 ∧
        ∀ δ : ℝ, 0 < δ → ¬ (m + δ • n_L ∈ closedSquare2 1 ∧ m - δ • n_L ∈ closedSquare2 1)) := by
    intro q_u q_w hqu hqw hne
    set m : ℝ × ℝ := (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q_w
    set v : ℝ × ℝ := q_w - q_u
    let n_L : ℝ × ℝ := (-v.2, v.1)
    have hm_seg : m ∈ segment ℝ q_u q_w :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_sq : m ∈ closedSquare2 1 := hSqConv hqu hqw (by norm_num) (by norm_num) (by norm_num)
    rcases abs_le.mp hqu.1 with ⟨hqu1_lo, hqu1_hi⟩
    rcases abs_le.mp hqu.2 with ⟨hqu2_lo, hqu2_hi⟩
    rcases abs_le.mp hqw.1 with ⟨hqw1_lo, hqw1_hi⟩
    rcases abs_le.mp hqw.2 with ⟨hqw2_lo, hqw2_hi⟩
    have hWallLock : max (|m.1|) (|m.2|) = 1 →
        (q_u.1 = 1 ∧ q_w.1 = 1) ∨ (q_u.1 = -1 ∧ q_w.1 = -1) ∨
        (q_u.2 = 1 ∧ q_w.2 = 1) ∨ (q_u.2 = -1 ∧ q_w.2 = -1) := by
      intro hmax
      have hm1_eq : m.1 = (1 / 2) * q_u.1 + (1 / 2) * q_w.1 := rfl
      have hm2_eq : m.2 = (1 / 2) * q_u.2 + (1 / 2) * q_w.2 := rfl
      have hor : |m.1| = 1 ∨ |m.2| = 1 := by
        rcases max_choice (|m.1|) (|m.2|) with h | h <;> [left; right] <;> linarith
      rcases hor with h1 | h2
      · rcases eq_or_eq_neg_of_abs_eq h1 with hpos | hneg
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · rcases eq_or_eq_neg_of_abs_eq h2 with hpos | hneg
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    have hIff : segment ℝ q_u q_w ⊆ sqBdry ↔ max (|m.1|) (|m.2|) = 1 := by
      constructor
      · intro hSub
        exact (hSub hm_seg).2
      · intro hmax p hp
        rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
        have hp_sq : a • q_u + b • q_w ∈ closedSquare2 1 := hSqConv hqu hqw ha hb hab
        refine ⟨hp_sq, le_antisymm (max_le hp_sq.1 hp_sq.2) ?_⟩
        rcases hWallLock hmax with ⟨hu1, hw1⟩ | ⟨hu1, hw1⟩ | ⟨hu2, hw2⟩ | ⟨hu2, hw2⟩
        · refine le_trans ?_ (le_max_left _ _)
          have h : (a • q_u + b • q_w).1 = 1 := by simp [hu1, hw1, hab]
          rw [h]; norm_num
        · refine le_trans ?_ (le_max_left _ _)
          have h : (a • q_u + b • q_w).1 = -1 := by
            change a * q_u.1 + b * q_w.1 = -1; rw [hu1, hw1]; linarith
          rw [h]; norm_num
        · refine le_trans ?_ (le_max_right _ _)
          have h : (a • q_u + b • q_w).2 = 1 := by simp [hu2, hw2, hab]
          rw [h]; norm_num
        · refine le_trans ?_ (le_max_right _ _)
          have h : (a • q_u + b • q_w).2 = -1 := by
            change a * q_u.2 + b * q_w.2 = -1; rw [hu2, hw2]; linarith
          rw [h]; norm_num
    refine ⟨hIff, ?_, ?_⟩
    · intro hNotSub K_avoid hK_closed hm_notK
      have hm_lt1 : max (|m.1|) (|m.2|) < 1 :=
        lt_of_le_of_ne (max_le hm_sq.1 hm_sq.2) (mt hIff.mpr hNotSub)
      have hm1_lt : |m.1| < 1 := lt_of_le_of_lt (le_max_left _ _) hm_lt1
      have hm2_lt : |m.2| < 1 := lt_of_le_of_lt (le_max_right _ _) hm_lt1
      obtain ⟨ε, hε_pos, hBall⟩ :=
        Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hK_closed) m hm_notK
      let r_sq : ℝ := min (1 - |m.1|) (1 - |m.2|)
      have hrsq_pos : 0 < r_sq := lt_min (by linarith) (by linarith)
      let M_n : ℝ := 1 + |n_L.1| + |n_L.2|
      have hMn_pos : 0 < M_n := by dsimp only [M_n]; linarith [abs_nonneg n_L.1, abs_nonneg n_L.2]
      let r₀ : ℝ := min ε r_sq
      have hr₀_pos : 0 < r₀ := lt_min hε_pos hrsq_pos
      let δ : ℝ := r₀ / (2 * M_n)
      have hδ_pos : 0 < δ := div_pos hr₀_pos (by linarith)
      have hStepBound : δ * |n_L.1| < r₀ ∧ δ * |n_L.2| < r₀ := by
        have hδMn : δ * M_n = r₀ / 2 := by
          dsimp only [δ]; field_simp [ne_of_gt hMn_pos]
        constructor
        · calc
            δ * |n_L.1| ≤ δ * M_n := by
              dsimp only [M_n]
              nlinarith [abs_nonneg n_L.1, abs_nonneg n_L.2]
            _ = r₀ / 2 := hδMn
            _ < r₀ := by linarith
        · calc
            δ * |n_L.2| ≤ δ * M_n := by
              dsimp only [M_n]
              nlinarith [abs_nonneg n_L.1, abs_nonneg n_L.2]
            _ = r₀ / 2 := hδMn
            _ < r₀ := by linarith
      have hr₀_le_ε : r₀ ≤ ε := min_le_left _ _
      have hr₀_le_1 : r₀ ≤ 1 - |m.1| := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr₀_le_2 : r₀ ≤ 1 - |m.2| := le_trans (min_le_right _ _) (min_le_right _ _)
      have hSignOk : ∀ sgn : ℝ, |sgn| = 1 →
          m + (sgn * δ) • n_L ∈ closedSquare2 1 \ K_avoid := by
        intro sgn hsgn
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · calc
            |(m + (sgn * δ) • n_L).1| = |m.1 + sgn * δ * n_L.1| := rfl
            _ ≤ |m.1| + |sgn * δ * n_L.1| := abs_add_le _ _
            _ = |m.1| + δ * |n_L.1| := by
              rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδ_pos]
            _ ≤ 1 := by linarith [hStepBound.1]
        · calc
            |(m + (sgn * δ) • n_L).2| = |m.2 + sgn * δ * n_L.2| := rfl
            _ ≤ |m.2| + |sgn * δ * n_L.2| := abs_add_le _ _
            _ = |m.2| + δ * |n_L.2| := by
              rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδ_pos]
            _ ≤ 1 := by linarith [hStepBound.2]
        · refine hBall (Metric.mem_ball.mpr ?_)
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          have hd1 : |(m + (sgn * δ) • n_L).1 - m.1| = δ * |n_L.1| := by
            change |m.1 + sgn * δ * n_L.1 - m.1| = δ * |n_L.1|
            rw [add_sub_cancel_left, abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδ_pos]
          have hd2 : |(m + (sgn * δ) • n_L).2 - m.2| = δ * |n_L.2| := by
            change |m.2 + sgn * δ * n_L.2 - m.2| = δ * |n_L.2|
            rw [add_sub_cancel_left, abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hδ_pos]
          rw [hd1, hd2]
          exact max_lt (lt_of_lt_of_le hStepBound.1 hr₀_le_ε)
            (lt_of_lt_of_le hStepBound.2 hr₀_le_ε)
      refine ⟨δ, hδ_pos, ?_, ?_⟩
      · have hplus : m + δ • n_L = m + ((1 : ℝ) * δ) • n_L := by rw [one_mul]
        rw [hplus]
        exact hSignOk 1 (by norm_num)
      · have hminus : m - δ • n_L = m + ((-1 : ℝ) * δ) • n_L := by
          ext <;> simp [smul_eq_mul] <;> ring
        rw [hminus]
        exact hSignOk (-1) (by norm_num)
    · intro hSub
      refine ⟨(hSub (left_mem_segment ℝ q_u q_w)).2, ?_⟩
      intro δ hδ_pos ⟨hPlus, hMinus⟩
      rcases abs_le.mp hPlus.1 with ⟨hp1_lo, hp1_hi⟩
      rcases abs_le.mp hPlus.2 with ⟨hp2_lo, hp2_hi⟩
      rcases abs_le.mp hMinus.1 with ⟨hm1_lo, hm1_hi⟩
      rcases abs_le.mp hMinus.2 with ⟨hm2_lo, hm2_hi⟩
      change -1 ≤ m.1 + δ * (-v.2) at hp1_lo
      change m.1 + δ * (-v.2) ≤ 1 at hp1_hi
      change -1 ≤ m.2 + δ * v.1 at hp2_lo
      change m.2 + δ * v.1 ≤ 1 at hp2_hi
      change -1 ≤ m.1 - δ * (-v.2) at hm1_lo
      change m.1 - δ * (-v.2) ≤ 1 at hm1_hi
      change -1 ≤ m.2 - δ * v.1 at hm2_lo
      change m.2 - δ * v.1 ≤ 1 at hm2_hi
      rcases hWallLock (hIff.mp hSub) with ⟨hu1, hw1⟩ | ⟨hu1, hw1⟩ | ⟨hu2, hw2⟩ | ⟨hu2, hw2⟩
      · have hm1_val : m.1 = 1 := by dsimp only [m]; simp [hu1, hw1]; norm_num
        have hv2_zero : v.2 = 0 := by
          have hprod : δ * v.2 = 0 := by linarith
          exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hδ_pos)
        apply hne; ext
        · linarith
        · dsimp only [v] at hv2_zero; change q_w.2 - q_u.2 = 0 at hv2_zero; linarith
      · have hm1_val : m.1 = -1 := by
          dsimp only [m]; change (1 / 2) * q_u.1 + (1 / 2) * q_w.1 = -1; linarith
        have hv2_zero : v.2 = 0 := by
          have hprod : δ * v.2 = 0 := by linarith
          exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hδ_pos)
        apply hne; ext
        · linarith
        · dsimp only [v] at hv2_zero; change q_w.2 - q_u.2 = 0 at hv2_zero; linarith
      · have hm2_val : m.2 = 1 := by dsimp only [m]; simp [hu2, hw2]; norm_num
        have hv1_zero : v.1 = 0 := by
          have hprod : δ * v.1 = 0 := by linarith
          exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hδ_pos)
        apply hne; ext
        · dsimp only [v] at hv1_zero; change q_w.1 - q_u.1 = 0 at hv1_zero; linarith
        · linarith
      · have hm2_val : m.2 = -1 := by
          dsimp only [m]; change (1 / 2) * q_u.2 + (1 / 2) * q_w.2 = -1; linarith
        have hv1_zero : v.1 = 0 := by
          have hprod : δ * v.1 = 0 := by linarith
          exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hδ_pos)
        apply hne; ext
        · dsimp only [v] at hv1_zero; change q_w.1 - q_u.1 = 0 at hv1_zero; linarith
        · linarith

  have hOutRay : ∀ (q_u : ℝ × ℝ),
      q_u ∈ closedSquare2 1 → max (|q_u.1|) (|q_u.2|) = 1 →
      ∀ K_avoid : Set (ℝ × ℝ), IsClosed K_avoid → q_u ∉ K_avoid →
        ∃ p_star : ℝ × ℝ,
          p_star ∈ closedSquare2 1 \ K_avoid ∧ p_star ≠ q_u ∧
          ∀ q₁ q₂ : ℝ × ℝ, q₁ ∈ closedSquare2 1 → q₂ ∈ closedSquare2 1 →
            0 < det2D (q₁ - q_u) (q₂ - q_u) →
            ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
              p_star = α • q_u + β • q₁ + γ • q₂ →
              γ = 0 ∧ 0 < β ∧ segment ℝ q_u q₁ ⊆ sqBdry := by
    intro q_u hqu hmax K_avoid hK_closed hqu_notK
    rcases abs_le.mp hqu.1 with ⟨hqu1_lo, hqu1_hi⟩
    rcases abs_le.mp hqu.2 with ⟨hqu2_lo, hqu2_hi⟩
    have hBdry4 : q_u.1 = 1 ∨ q_u.1 = -1 ∨ q_u.2 = 1 ∨ q_u.2 = -1 := by
      have hor : |q_u.1| = 1 ∨ |q_u.2| = 1 := by
        rcases max_choice (|q_u.1|) (|q_u.2|) with h | h <;> [left; right] <;> linarith
      rcases hor with h1 | h2
      · rcases eq_or_eq_neg_of_abs_eq h1 with hp | hn
        · exact Or.inl hp
        · exact Or.inr (Or.inl hn)
      · rcases eq_or_eq_neg_of_abs_eq h2 with hp | hn
        · exact Or.inr (Or.inr (Or.inl hp))
        · exact Or.inr (Or.inr (Or.inr hn))
    have hDirChoice : ∃ (d_out : ℝ × ℝ) (t_max : ℝ),
        0 < t_max ∧
        d_out.1 ^ 2 + d_out.2 ^ 2 = 1 ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) t_max, q_u + t • d_out ∈ closedSquare2 1) ∧
        (∀ q ∈ closedSquare2 1, 0 ≤ det2D d_out (q - q_u)) ∧
        (∀ q ∈ closedSquare2 1, det2D d_out (q - q_u) = 0 →
          max (|((1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q).1|)
              (|((1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q).2|) = 1) := by
      by_cases hb1 : q_u.1 = 1 ∧ q_u.2 < 1
      · refine ⟨(0, 1), 1 - q_u.2, by linarith [hb1.2], by norm_num, ?_, ?_, ?_⟩
        · intro t ⟨ht0, ht1⟩
          refine ⟨by simp [hb1.1], abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
        · intro q hq
          rcases abs_le.mp hq.1 with ⟨_, hq1_hi⟩
          dsimp only [det2D]; simp [hb1.1]; linarith
        · intro q hq hdet0
          have hm_sq : (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q ∈ closedSquare2 1 :=
            hSqConv hqu hq (by norm_num) (by norm_num) (by norm_num)
          dsimp only [det2D] at hdet0; simp [hb1.1] at hdet0
          have hq1 : q.1 = 1 := by linarith
          refine le_antisymm (max_le hm_sq.1 hm_sq.2) (le_trans ?_ (le_max_left _ _))
          have hm1 : ((1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q).1 = 1 := by
            simp [hb1.1, hq1]; norm_num
          rw [hm1]; norm_num
      · by_cases hb2 : q_u.2 = 1 ∧ -1 < q_u.1
        · refine ⟨(-1, 0), q_u.1 + 1, by linarith [hb2.2], by norm_num, ?_, ?_, ?_⟩
          · intro t ⟨ht0, ht1⟩
            refine ⟨abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩, by simp [hb2.1]⟩
          · intro q hq
            rcases abs_le.mp hq.2 with ⟨_, hq2_hi⟩
            dsimp only [det2D]; simp [hb2.1]; linarith
          · intro q hq hdet0
            have hm_sq : (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q ∈ closedSquare2 1 :=
              hSqConv hqu hq (by norm_num) (by norm_num) (by norm_num)
            dsimp only [det2D] at hdet0; simp [hb2.1] at hdet0
            have hq2 : q.2 = 1 := by linarith
            refine le_antisymm (max_le hm_sq.1 hm_sq.2) (le_trans ?_ (le_max_right _ _))
            have hm2 : ((1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q).2 = 1 := by
              simp [hb2.1, hq2]; norm_num
            rw [hm2]; norm_num
        · by_cases hb3 : q_u.1 = -1 ∧ -1 < q_u.2
          · refine ⟨(0, -1), q_u.2 + 1, by linarith [hb3.2], by norm_num, ?_, ?_, ?_⟩
            · intro t ⟨ht0, ht1⟩
              refine ⟨by simp [hb3.1], abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩⟩
            · intro q hq
              rcases abs_le.mp hq.1 with ⟨hq1_lo, _⟩
              dsimp only [det2D]; simp [hb3.1]; linarith
            · intro q hq hdet0
              have hm_sq : (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q ∈ closedSquare2 1 :=
                hSqConv hqu hq (by norm_num) (by norm_num) (by norm_num)
              dsimp only [det2D] at hdet0; simp [hb3.1] at hdet0
              have hq1 : q.1 = -1 := by linarith
              refine le_antisymm (max_le hm_sq.1 hm_sq.2) (le_trans ?_ (le_max_left _ _))
              have hm1 : ((1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q).1 = -1 := by
                change (1 / 2) * q_u.1 + (1 / 2) * q.1 = -1; linarith [hb3.1]
              rw [hm1]; norm_num
          · have hb4 : q_u.2 = -1 ∧ q_u.1 < 1 := by
              rcases hBdry4 with h1 | h1 | h2 | h2
              · exfalso
                have hq2_eq1 : q_u.2 = 1 := by
                  by_contra hne2
                  exact hb1 ⟨h1, lt_of_le_of_ne hqu2_hi hne2⟩
                exact hb2 ⟨hq2_eq1, by linarith⟩
              · have hq2_eq : q_u.2 = -1 := by
                  by_contra hne2
                  exact hb3 ⟨h1, lt_of_le_of_ne hqu2_lo (Ne.symm hne2)⟩
                exact ⟨hq2_eq, by linarith⟩
              · exfalso
                have hq1_eq : q_u.1 = -1 := by
                  by_contra hne1
                  exact hb2 ⟨h2, lt_of_le_of_ne hqu1_lo (Ne.symm hne1)⟩
                exact hb3 ⟨hq1_eq, by linarith⟩
              · refine ⟨h2, ?_⟩
                by_contra hge1
                have h1 : q_u.1 = 1 := by linarith
                exact hb1 ⟨h1, by linarith⟩
            refine ⟨(1, 0), 1 - q_u.1, by linarith [hb4.2], by norm_num, ?_, ?_, ?_⟩
            · intro t ⟨ht0, ht1⟩
              refine ⟨abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩, by simp [hb4.1]⟩
            · intro q hq
              rcases abs_le.mp hq.2 with ⟨hq2_lo, _⟩
              dsimp only [det2D]; simp [hb4.1]; linarith
            · intro q hq hdet0
              have hm_sq : (1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q ∈ closedSquare2 1 :=
                hSqConv hqu hq (by norm_num) (by norm_num) (by norm_num)
              dsimp only [det2D] at hdet0; simp [hb4.1] at hdet0
              have hq2 : q.2 = -1 := by linarith
              refine le_antisymm (max_le hm_sq.1 hm_sq.2) (le_trans ?_ (le_max_right _ _))
              have hm2 : ((1 / 2 : ℝ) • q_u + (1 / 2 : ℝ) • q).2 = -1 := by
                change (1 / 2) * q_u.2 + (1 / 2) * q.2 = -1; linarith [hb4.1]
              rw [hm2]; norm_num
    obtain ⟨d_out, t_max, ht_max, hd_norm, hd_inSq, hd_nonneg, hd_zero_lock⟩ := hDirChoice
    obtain ⟨ε, hε_pos, hBall⟩ :=
      Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hK_closed) q_u hqu_notK
    let t : ℝ := min ε t_max / 2
    have ht_pos : 0 < t := div_pos (lt_min hε_pos ht_max) two_pos
    have ht_lt_max : t < t_max := by
      have h : min ε t_max ≤ t_max := min_le_right _ _
      dsimp only [t]; linarith
    have ht_lt_ε : t < ε := by
      have h : min ε t_max ≤ ε := min_le_left _ _
      dsimp only [t]; linarith
    let p_star : ℝ × ℝ := q_u + t • d_out
    have hd_abs1 : |d_out.1| ≤ 1 := by
      have hsq : d_out.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg d_out.2]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hd_abs2 : |d_out.2| ≤ 1 := by
      have hsq : d_out.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg d_out.1]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hp_notK : p_star ∉ K_avoid := by
      refine hBall (Metric.mem_ball.mpr ?_)
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hd1 : |p_star.1 - q_u.1| ≤ t := by
        change |q_u.1 + t * d_out.1 - q_u.1| ≤ t
        rw [add_sub_cancel_left, abs_mul, abs_of_pos ht_pos]
        nlinarith
      have hd2 : |p_star.2 - q_u.2| ≤ t := by
        change |q_u.2 + t * d_out.2 - q_u.2| ≤ t
        rw [add_sub_cancel_left, abs_mul, abs_of_pos ht_pos]
        nlinarith
      exact max_lt (lt_of_le_of_lt hd1 ht_lt_ε) (lt_of_le_of_lt hd2 ht_lt_ε)
    have hp_ne : p_star ≠ q_u := by
      intro hEq
      have hd1 : d_out.1 = 0 := by
        have h := congrArg Prod.fst hEq; dsimp only [p_star] at h; simp at h
        exact h.resolve_left (ne_of_gt ht_pos)
      have hd2 : d_out.2 = 0 := by
        have h := congrArg Prod.snd hEq; dsimp only [p_star] at h; simp at h
        exact h.resolve_left (ne_of_gt ht_pos)
      nlinarith
    refine ⟨p_star, ⟨hd_inSq t ⟨ht_pos, ht_lt_max⟩, hp_notK⟩, hp_ne, ?_⟩
    intro q₁ q₂ hq₁ hq₂ hdet12 α β γ _ hβ hγ hsum hp_bary
    set w₁ := q₁ - q_u
    set w₂ := q₂ - q_u
    have hVecEq : t • d_out = β • w₁ + γ • w₂ := by
      have hα_sub : α = 1 - β - γ := by linarith
      rw [hα_sub] at hp_bary
      ext
      · have h := congrArg Prod.fst hp_bary
        dsimp only [p_star, w₁, w₂] at h ⊢
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sub] at h ⊢
        calc
          t * d_out.1 = (q_u.1 + t * d_out.1) - q_u.1 := by ring
          _ = ((1 - β - γ) * q_u.1 + β * q₁.1 + γ * q₂.1) - q_u.1 := by rw [h]
          _ = β * (q₁.1 - q_u.1) + γ * (q₂.1 - q_u.1) := by ring
      · have h := congrArg Prod.snd hp_bary
        dsimp only [p_star, w₁, w₂] at h ⊢
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sub] at h ⊢
        calc
          t * d_out.2 = (q_u.2 + t * d_out.2) - q_u.2 := by ring
          _ = ((1 - β - γ) * q_u.2 + β * q₁.2 + γ * q₂.2) - q_u.2 := by rw [h]
          _ = β * (q₁.2 - q_u.2) + γ * (q₂.2 - q_u.2) := by ring
    have hEllEq : β * det2D d_out w₁ + γ * det2D d_out w₂ = 0 := by
      have h1 : det2D d_out (t • d_out) = 0 := by
        dsimp only [det2D]; simp [smul_eq_mul]; ring
      have h2 : det2D d_out (β • w₁ + γ • w₂) = β * det2D d_out w₁ + γ * det2D d_out w₂ := by
        dsimp only [det2D]; simp [smul_eq_mul]; ring
      rw [hVecEq] at h1
      linarith
    have hℓ1 : 0 ≤ det2D d_out w₁ := hd_nonneg q₁ hq₁
    have hℓ2 : 0 ≤ det2D d_out w₂ := hd_nonneg q₂ hq₂
    have hγ0 : γ = 0 := by
      rcases eq_or_lt_of_le hγ with hγ_zero | hγ_pos
      · exact hγ_zero.symm
      · exfalso
        have hℓ2_zero : det2D d_out w₂ = 0 := by nlinarith
        rcases eq_or_lt_of_le hβ with hβ_zero | hβ_pos
        · have hw2_eq : w₂ = (t / γ) • d_out := by
            have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
            ext
            · have h := congrArg Prod.fst hVecEq
              simp [← hβ_zero, smul_eq_mul] at h ⊢
              field_simp [hγ_ne]; linarith
            · have h := congrArg Prod.snd hVecEq
              simp [← hβ_zero, smul_eq_mul] at h ⊢
              field_simp [hγ_ne]; linarith
          have hdet_le : det2D w₁ w₂ ≤ 0 := by
            rw [hw2_eq]
            have hident : det2D w₁ ((t / γ) • d_out) = -(t / γ) * det2D d_out w₁ := by
              dsimp only [det2D]; simp [smul_eq_mul]; ring
            rw [hident]
            have htg_pos : 0 < t / γ := div_pos ht_pos hγ_pos
            nlinarith
          linarith
        · have hℓ1_zero : det2D d_out w₁ = 0 := by nlinarith
          have hPoly : (d_out.1 ^ 2 + d_out.2 ^ 2) * det2D w₁ w₂ =
              (d_out.1 * w₁.1 + d_out.2 * w₁.2) * det2D d_out w₂ -
              (d_out.1 * w₂.1 + d_out.2 * w₂.2) * det2D d_out w₁ := by
            dsimp only [det2D]; ring
          rw [hd_norm, one_mul, hℓ1_zero, hℓ2_zero] at hPoly
          linarith
    have hβ_pos : 0 < β := by
      rcases eq_or_lt_of_le hβ with hβ0 | hpos
      · exfalso
        have h0 : t • d_out = 0 := by simpa [← hβ0, hγ0] using hVecEq
        have hd1 : d_out.1 = 0 :=
          (mul_eq_zero.mp (by simpa [smul_eq_mul] using congrArg Prod.fst h0)).resolve_left
            (ne_of_gt ht_pos)
        have hd2 : d_out.2 = 0 :=
          (mul_eq_zero.mp (by simpa [smul_eq_mul] using congrArg Prod.snd h0)).resolve_left
            (ne_of_gt ht_pos)
        nlinarith
      · exact hpos
    have hq₁_ne : q_u ≠ q₁ := by
      intro hEq
      have hw1_0 : w₁ = 0 := by dsimp only [w₁]; rw [hEq, sub_self]
      have h0 : t • d_out = 0 := by simpa [hw1_0, hγ0] using hVecEq
      have hd1 : d_out.1 = 0 :=
        (mul_eq_zero.mp (by simpa [smul_eq_mul] using congrArg Prod.fst h0)).resolve_left
          (ne_of_gt ht_pos)
      have hd2 : d_out.2 = 0 :=
        (mul_eq_zero.mp (by simpa [smul_eq_mul] using congrArg Prod.snd h0)).resolve_left
          (ne_of_gt ht_pos)
      nlinarith
    have hℓ1_zero : det2D d_out w₁ = 0 := by nlinarith
    have hSegSub : segment ℝ q_u q₁ ⊆ sqBdry :=
      (hSegBdry q_u q₁ hqu hq₁ hq₁_ne).1.mpr (hd_zero_lock q₁ hq₁ hℓ1_zero)
    exact ⟨hγ0, hβ_pos, hSegSub⟩

  have hPuncNhd : ∀ (q_u : ℝ × ℝ),
      q_u ∈ closedSquare2 1 →
      ∀ K_avoid : Set (ℝ × ℝ), IsClosed K_avoid → q_u ∉ K_avoid →
        ∃ S_u : Set (ℝ × ℝ),
          S_u ⊆ closedSquare2 1 \ (K_avoid ∪ {q_u}) ∧
          IsPreconnected S_u ∧
          ∀ q_w : ℝ × ℝ, q_w ∈ closedSquare2 1 → q_w ≠ q_u →
            (segment ℝ q_u q_w ∩ S_u).Nonempty := by
    intro q_u hqu K_avoid hK_closed hqu_notK
    rcases abs_le.mp hqu.1 with ⟨hqu1_lo, hqu1_hi⟩
    rcases abs_le.mp hqu.2 with ⟨hqu2_lo, hqu2_hi⟩
    obtain ⟨r₀, hr₀_pos, hBall⟩ :=
      Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hK_closed) q_u hqu_notK
    let δ_u : ℝ := r₀ / 2
    have hδu_pos : 0 < δ_u := div_pos hr₀_pos two_pos
    let a₁ : ℝ := max (-1) (q_u.1 - δ_u)
    let b₁ : ℝ := min 1 (q_u.1 + δ_u)
    let a₂ : ℝ := max (-1) (q_u.2 - δ_u)
    let b₂ : ℝ := min 1 (q_u.2 + δ_u)
    have ha₁_lo : -1 ≤ a₁ := le_max_left _ _
    have hb₁_hi : b₁ ≤ 1 := min_le_left _ _
    have ha₂_lo : -1 ≤ a₂ := le_max_left _ _
    have hb₂_hi : b₂ ≤ 1 := min_le_left _ _
    have ha₁_qu : a₁ ≤ q_u.1 := max_le hqu1_lo (by linarith)
    have hqu_b₁ : q_u.1 ≤ b₁ := le_min hqu1_hi (by linarith)
    have ha₂_qu : a₂ ≤ q_u.2 := max_le hqu2_lo (by linarith)
    have hqu_b₂ : q_u.2 ≤ b₂ := le_min hqu2_hi (by linarith)
    have hab₁ : a₁ < b₁ := lt_min (max_lt (by norm_num) (by linarith))
      (max_lt (by linarith) (by linarith))
    have hab₂ : a₂ < b₂ := lt_min (max_lt (by norm_num) (by linarith))
      (max_lt (by linarith) (by linarith))
    let R_u : Set (ℝ × ℝ) := {p | a₁ ≤ p.1 ∧ p.1 ≤ b₁ ∧ a₂ ≤ p.2 ∧ p.2 ≤ b₂}
    let S_u : Set (ℝ × ℝ) := R_u \ {q_u}
    have hRu_conv : Convex ℝ R_u := by
      intro x ⟨hx1a, hx1b, hx2a, hx2b⟩ y ⟨hy1a, hy1b, hy2a, hy2b⟩ α β hα hβ hαβ
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc
          a₁ = (α + β) * a₁ := by rw [hαβ, one_mul]
          _ ≤ α * x.1 + β * y.1 := by nlinarith
      · calc
          α * x.1 + β * y.1 ≤ (α + β) * b₁ := by nlinarith
          _ = b₁ := by rw [hαβ, one_mul]
      · calc
          a₂ = (α + β) * a₂ := by rw [hαβ, one_mul]
          _ ≤ α * x.2 + β * y.2 := by nlinarith
      · calc
          α * x.2 + β * y.2 ≤ (α + β) * b₂ := by nlinarith
          _ = b₂ := by rw [hαβ, one_mul]
    let H_E : Set (ℝ × ℝ) := {p ∈ R_u | q_u.1 < p.1}
    let H_W : Set (ℝ × ℝ) := {p ∈ R_u | p.1 < q_u.1}
    let H_N : Set (ℝ × ℝ) := {p ∈ R_u | q_u.2 < p.2}
    let H_S : Set (ℝ × ℝ) := {p ∈ R_u | p.2 < q_u.2}
    have hHE_pre : IsPreconnected H_E := by
      refine Convex.isPreconnected (fun x ⟨hxR, hxlt⟩ y ⟨hyR, hylt⟩ α β hα hβ hαβ =>
        ⟨hRu_conv hxR hyR hα hβ hαβ, ?_⟩)
      change q_u.1 < α * x.1 + β * y.1
      have h1 : (α + β) * q_u.1 < α * x.1 + β * y.1 := by
        rcases eq_or_lt_of_le hα with rfl | hαp
        · simp at hαβ; subst hαβ; simp [hylt]
        · nlinarith
      rwa [hαβ, one_mul] at h1
    have hHW_pre : IsPreconnected H_W := by
      refine Convex.isPreconnected (fun x ⟨hxR, hxlt⟩ y ⟨hyR, hylt⟩ α β hα hβ hαβ =>
        ⟨hRu_conv hxR hyR hα hβ hαβ, ?_⟩)
      change α * x.1 + β * y.1 < q_u.1
      have h1 : α * x.1 + β * y.1 < (α + β) * q_u.1 := by
        rcases eq_or_lt_of_le hα with rfl | hαp
        · simp at hαβ; subst hαβ; simp [hylt]
        · nlinarith
      rwa [hαβ, one_mul] at h1
    have hHN_pre : IsPreconnected H_N := by
      refine Convex.isPreconnected (fun x ⟨hxR, hxlt⟩ y ⟨hyR, hylt⟩ α β hα hβ hαβ =>
        ⟨hRu_conv hxR hyR hα hβ hαβ, ?_⟩)
      change q_u.2 < α * x.2 + β * y.2
      have h1 : (α + β) * q_u.2 < α * x.2 + β * y.2 := by
        rcases eq_or_lt_of_le hα with rfl | hαp
        · simp at hαβ; subst hαβ; simp [hylt]
        · nlinarith
      rwa [hαβ, one_mul] at h1
    have hHS_pre : IsPreconnected H_S := by
      refine Convex.isPreconnected (fun x ⟨hxR, hxlt⟩ y ⟨hyR, hylt⟩ α β hα hβ hαβ =>
        ⟨hRu_conv hxR hyR hα hβ hαβ, ?_⟩)
      change α * x.2 + β * y.2 < q_u.2
      have h1 : α * x.2 + β * y.2 < (α + β) * q_u.2 := by
        rcases eq_or_lt_of_le hα with rfl | hαp
        · simp at hαβ; subst hαβ; simp [hylt]
        · nlinarith
      rwa [hαβ, one_mul] at h1
    have hVertChoice : ∃ (A B : Set (ℝ × ℝ)) (x_A : ℝ),
        IsPreconnected A ∧ IsPreconnected B ∧ A ∪ B = H_E ∪ H_W ∧
        a₁ ≤ x_A ∧ x_A ≤ b₁ ∧
        (∀ y : ℝ, a₂ ≤ y → y ≤ b₂ → (x_A, y) ∈ A) ∧
        (B = ∅ ∨ ∃ x_B : ℝ, a₁ ≤ x_B ∧ x_B ≤ b₁ ∧
          ∀ y : ℝ, a₂ ≤ y → y ≤ b₂ → (x_B, y) ∈ B) := by
      rcases lt_or_eq_of_le hqu_b₁ with hlt_b1 | heq_b1
      · refine ⟨H_E, H_W, b₁, hHE_pre, hHW_pre, rfl, le_of_lt hab₁, le_rfl,
          fun y hy1 hy2 => ⟨⟨le_of_lt hab₁, le_rfl, hy1, hy2⟩, hlt_b1⟩, ?_⟩
        rcases lt_or_eq_of_le ha₁_qu with hlt_a1 | heq_a1
        · exact Or.inr ⟨a₁, le_rfl, le_of_lt hab₁,
            fun y hy1 hy2 => ⟨⟨le_rfl, le_of_lt hab₁, hy1, hy2⟩, hlt_a1⟩⟩
        · left
          ext p; simp only [H_W, R_u, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hR hp_lt; linarith [hR.1]
      · have hlt_a1 : a₁ < q_u.1 := by linarith
        refine ⟨H_W, H_E, a₁, hHW_pre, hHE_pre, Set.union_comm _ _, le_rfl, le_of_lt hab₁,
          fun y hy1 hy2 => ⟨⟨le_rfl, le_of_lt hab₁, hy1, hy2⟩, hlt_a1⟩, Or.inl ?_⟩
        ext p; simp only [H_E, R_u, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hR hp_gt; linarith [hR.2.1]
    have hHorizChoice : ∃ (C D : Set (ℝ × ℝ)) (y_C : ℝ),
        IsPreconnected C ∧ IsPreconnected D ∧ C ∪ D = H_N ∪ H_S ∧
        a₂ ≤ y_C ∧ y_C ≤ b₂ ∧
        (∀ x : ℝ, a₁ ≤ x → x ≤ b₁ → (x, y_C) ∈ C) ∧
        (D = ∅ ∨ ∃ y_D : ℝ, a₂ ≤ y_D ∧ y_D ≤ b₂ ∧
          ∀ x : ℝ, a₁ ≤ x → x ≤ b₁ → (x, y_D) ∈ D) := by
      rcases lt_or_eq_of_le hqu_b₂ with hlt_b2 | heq_b2
      · refine ⟨H_N, H_S, b₂, hHN_pre, hHS_pre, rfl, le_of_lt hab₂, le_rfl,
          fun x hx1 hx2 => ⟨⟨hx1, hx2, le_of_lt hab₂, le_rfl⟩, hlt_b2⟩, ?_⟩
        rcases lt_or_eq_of_le ha₂_qu with hlt_a2 | heq_a2
        · exact Or.inr ⟨a₂, le_rfl, le_of_lt hab₂,
            fun x hx1 hx2 => ⟨⟨hx1, hx2, le_rfl, le_of_lt hab₂⟩, hlt_a2⟩⟩
        · left
          ext p; simp only [H_S, R_u, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hR hp_lt; linarith [hR.2.2.1]
      · have hlt_a2 : a₂ < q_u.2 := by linarith
        refine ⟨H_S, H_N, a₂, hHS_pre, hHN_pre, Set.union_comm _ _, le_rfl, le_of_lt hab₂,
          fun x hx1 hx2 => ⟨⟨hx1, hx2, le_rfl, le_of_lt hab₂⟩, hlt_a2⟩, Or.inl ?_⟩
        ext p; simp only [H_N, R_u, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hR hp_gt; linarith [hR.2.2.2]
    obtain ⟨A, B, x_A, hA_pre, hB_pre, hAB_eq, hxA_a, hxA_b, hxA_mem, hB_cases⟩ := hVertChoice
    obtain ⟨C, D, y_C, hC_pre, hD_pre, hCD_eq, hyC_a, hyC_b, hyC_mem, hD_cases⟩ := hHorizChoice
    have hAC_pre : IsPreconnected (A ∪ C) :=
      IsPreconnected.union (x_A, y_C) (hxA_mem y_C hyC_a hyC_b)
        (hyC_mem x_A hxA_a hxA_b) hA_pre hC_pre
    have hACB_pre : IsPreconnected ((A ∪ C) ∪ B) := by
      rcases hB_cases with rfl | ⟨x_B, hxB_a, hxB_b, hxB_mem⟩
      · simpa using hAC_pre
      · exact IsPreconnected.union (x_B, y_C) (Or.inr (hyC_mem x_B hxB_a hxB_b))
          (hxB_mem y_C hyC_a hyC_b) hAC_pre hB_pre
    have hACBD_pre : IsPreconnected (((A ∪ C) ∪ B) ∪ D) := by
      rcases hD_cases with rfl | ⟨y_D, hyD_a, hyD_b, hyD_mem⟩
      · simpa using hACB_pre
      · exact IsPreconnected.union (x_A, y_D) (Or.inl (Or.inl (hxA_mem y_D hyD_a hyD_b)))
          (hyD_mem x_A hxA_a hxA_b) hACB_pre hD_pre
    have hSu_eq : S_u = (((A ∪ C) ∪ B) ∪ D) := by
      have hRearr : (((A ∪ C) ∪ B) ∪ D) = (A ∪ B) ∪ (C ∪ D) := by
        ext p; simp only [Set.mem_union]; tauto
      rw [hRearr, hAB_eq, hCD_eq]
      ext p
      simp only [S_u, H_E, H_W, H_N, H_S, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_union, Set.mem_sep_iff]
      constructor
      · rintro ⟨hpR, hp_ne⟩
        by_cases h1 : p.1 = q_u.1
        · have h2 : p.2 ≠ q_u.2 := fun h2 => hp_ne (Prod.ext h1 h2)
          rcases lt_or_gt_of_ne h2 with hlt | hgt
          · exact Or.inr (Or.inr ⟨hpR, hlt⟩)
          · exact Or.inr (Or.inl ⟨hpR, hgt⟩)
        · rcases lt_or_gt_of_ne h1 with hlt | hgt
          · exact Or.inl (Or.inr ⟨hpR, hlt⟩)
          · exact Or.inl (Or.inl ⟨hpR, hgt⟩)
      · rintro ((⟨hpR, hgt1⟩ | ⟨hpR, hlt1⟩) | (⟨hpR, hgt2⟩ | ⟨hpR, hlt2⟩))
        · exact ⟨hpR, fun h => by rw [h] at hgt1; exact lt_irrefl _ hgt1⟩
        · exact ⟨hpR, fun h => by rw [h] at hlt1; exact lt_irrefl _ hlt1⟩
        · exact ⟨hpR, fun h => by rw [h] at hgt2; exact lt_irrefl _ hgt2⟩
        · exact ⟨hpR, fun h => by rw [h] at hlt2; exact lt_irrefl _ hlt2⟩
    refine ⟨S_u, ?_, hSu_eq ▸ hACBD_pre, ?_⟩
    · intro p ⟨⟨hp1a, hp1b, hp2a, hp2b⟩, hp_ne⟩
      refine ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩⟩, ?_⟩
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or]
      refine ⟨?_, hp_ne⟩
      refine hBall (Metric.mem_ball.mpr ?_)
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hd1 : |p.1 - q_u.1| ≤ δ_u := abs_le.mpr
        ⟨by linarith [le_max_right (-1) (q_u.1 - δ_u)],
         by linarith [min_le_right 1 (q_u.1 + δ_u)]⟩
      have hd2 : |p.2 - q_u.2| ≤ δ_u := abs_le.mpr
        ⟨by linarith [le_max_right (-1) (q_u.2 - δ_u)],
         by linarith [min_le_right 1 (q_u.2 + δ_u)]⟩
      exact max_lt (by dsimp only [δ_u] at hd1; linarith) (by dsimp only [δ_u] at hd2; linarith)
    · intro q_w hqw hqw_ne
      let M_w : ℝ := 1 + |q_w.1 - q_u.1| + |q_w.2 - q_u.2|
      have hMw_pos : 0 < M_w := by
        dsimp only [M_w]; linarith [abs_nonneg (q_w.1 - q_u.1), abs_nonneg (q_w.2 - q_u.2)]
      let t_w : ℝ := min 1 (δ_u / M_w)
      have htw_pos : 0 < t_w := lt_min one_pos (div_pos hδu_pos hMw_pos)
      have htw_le1 : t_w ≤ 1 := min_le_left _ _
      have htw_le_div : t_w ≤ δ_u / M_w := min_le_right _ _
      let p_w : ℝ × ℝ := (1 - t_w) • q_u + t_w • q_w
      have hpw_seg : p_w ∈ segment ℝ q_u q_w :=
        ⟨1 - t_w, t_w, by linarith, le_of_lt htw_pos, by ring, rfl⟩
      have hpw_sq : p_w ∈ closedSquare2 1 :=
        hSqConv hqu hqw (by linarith) (le_of_lt htw_pos) (by ring)
      rcases abs_le.mp hpw_sq.1 with ⟨hpw1_lo, hpw1_hi⟩
      rcases abs_le.mp hpw_sq.2 with ⟨hpw2_lo, hpw2_hi⟩
      have htw_Mw : t_w * M_w ≤ δ_u :=
        (le_div_iff₀ hMw_pos).mp htw_le_div
      have hdiff1 : |p_w.1 - q_u.1| ≤ δ_u := by
        have heq : p_w.1 - q_u.1 = t_w * (q_w.1 - q_u.1) := by
          dsimp only [p_w]; simp [smul_eq_mul]; ring
        rw [heq, abs_mul, abs_of_pos htw_pos]
        dsimp only [M_w] at htw_Mw
        nlinarith [abs_nonneg (q_w.1 - q_u.1), abs_nonneg (q_w.2 - q_u.2)]
      have hdiff2 : |p_w.2 - q_u.2| ≤ δ_u := by
        have heq : p_w.2 - q_u.2 = t_w * (q_w.2 - q_u.2) := by
          dsimp only [p_w]; simp [smul_eq_mul]; ring
        rw [heq, abs_mul, abs_of_pos htw_pos]
        dsimp only [M_w] at htw_Mw
        nlinarith [abs_nonneg (q_w.1 - q_u.1), abs_nonneg (q_w.2 - q_u.2)]
      rcases abs_le.mp hdiff1 with ⟨hd1_lo, hd1_hi⟩
      rcases abs_le.mp hdiff2 with ⟨hd2_lo, hd2_hi⟩
      have hpw_Ru : p_w ∈ R_u :=
        ⟨max_le hpw1_lo (by linarith), le_min hpw1_hi (by linarith),
         max_le hpw2_lo (by linarith), le_min hpw2_hi (by linarith)⟩
      have hpw_ne : p_w ≠ q_u := by
        intro hEq
        apply hqw_ne
        ext
        · have h := congrArg Prod.fst hEq
          dsimp only [p_w] at h; simp [smul_eq_mul] at h
          have hprod : t_w * (q_w.1 - q_u.1) = 0 := by linarith
          linarith [(mul_eq_zero.mp hprod).resolve_left (ne_of_gt htw_pos)]
        · have h := congrArg Prod.snd hEq
          dsimp only [p_w] at h; simp [smul_eq_mul] at h
          have hprod : t_w * (q_w.2 - q_u.2) = 0 := by linarith
          linarith [(mul_eq_zero.mp hprod).resolve_left (ne_of_gt htw_pos)]
      exact ⟨p_w, hpw_seg, hpw_Ru, hpw_ne⟩

  
  
  
  have hDigraphDecomp : ∀ (W : Finset (Fin K₁.n)) (R : Fin K₁.n → Fin K₁.n → Prop),
      W.Nonempty →
      (∀ x y, R x y → x ∈ W ∧ y ∈ W) →
      (∀ x, ¬ R x x) →
      (∀ x y, R x y → ¬ R y x) →
      (∀ x y₁ y₂, R x y₁ → R x y₂ → y₁ = y₂) →
      (∀ x₁ x₂ y, R x₁ y → R x₂ y → x₁ = x₂) →
      (∀ a ∈ W, ∀ b ∈ W, Relation.ReflTransGen (fun x y => R x y ∨ R y x) a b) →
      ((∀ w ∈ W, (∃ y, R w y) ∧ (∃ x, R x w)) →
        ∃ zs : List (Fin K₁.n),
          zs.Nodup ∧ 3 ≤ zs.length ∧ (∀ w, w ∈ zs ↔ w ∈ W) ∧
          (∀ k : Fin zs.length,
            R (zs[k.val]'k.isLt)
              (zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ∧
          (∀ x y, R x y → ∃ k : Fin zs.length,
            x = zs[k.val]'k.isLt ∧
            y = zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))) ∧
      ((∃ w₀ ∈ W, (∃ y, R w₀ y) ∧ ¬ (∃ x, R x w₀)) →
        ∃ zs : List (Fin K₁.n),
          zs.Nodup ∧ 2 ≤ zs.length ∧ (∀ w, w ∈ zs ↔ w ∈ W) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < zs.length, R (zs[k]'(by omega)) (zs[k + 1]'hk)) ∧
          (∀ x y, R x y → ∃ k : ℕ, ∃ hk : k + 1 < zs.length,
            x = zs[k]'(by omega) ∧ y = zs[k + 1]'hk) ∧
          (∀ k : Fin zs.length,
            ((∃ y, R (zs[k.val]'k.isLt) y) ∧ (∃ x, R x (zs[k.val]'k.isLt))) ↔
              (k.val ≠ 0 ∧ k.val + 1 ≠ zs.length))) := by
    intro W R hW_ne hDom hIrrefl hAsymm hOutUniq hInUniq hConn
    let stepFn : Fin K₁.n → Fin K₁.n := fun x =>
      if h : ∃ y, R x y then Classical.choose h else x
    have hStep_spec : ∀ {x}, (∃ y, R x y) → R x (stepFn x) := by
      intro x hx
      dsimp only [stepFn]
      simp only [hx, ↓reduceDIte]
      exact Classical.choose_spec hx
    have hStep_mem : ∀ {x}, x ∈ W → stepFn x ∈ W := by
      intro x hx
      by_cases h : ∃ y, R x y
      · exact (hDom x (stepFn x) (hStep_spec h)).2
      · dsimp only [stepFn]; simp only [h, ↓reduceDIte]; exact hx
    have hIter_mem : ∀ {x}, x ∈ W → ∀ k : ℕ, (stepFn^[k]) x ∈ W := by
      intro x hx k
      induction k with
      | zero => exact hx
      | succ k ih => rw [Function.iterate_succ_apply']; exact hStep_mem ih
    constructor
    · intro hAllDeg
      obtain ⟨w₀, hw₀⟩ := hW_ne
      have hInjStep : ∀ {x₁ x₂}, x₁ ∈ W → x₂ ∈ W → stepFn x₁ = stepFn x₂ → x₁ = x₂ := by
        intro x₁ x₂ hx₁ hx₂ hEq
        have h1 : R x₁ (stepFn x₁) := hStep_spec (hAllDeg x₁ hx₁).1
        have h2 : R x₂ (stepFn x₁) := hEq ▸ hStep_spec (hAllDeg x₂ hx₂).1
        exact hInUniq x₁ x₂ (stepFn x₁) h1 h2
      have hCancelIter : ∀ (i j : ℕ), i ≤ j →
          (stepFn^[i]) w₀ = (stepFn^[j]) w₀ → (stepFn^[j - i]) w₀ = w₀ := by
        intro i
        induction i with
        | zero =>
          intro j _ hEq
          simpa using hEq.symm
        | succ i ih =>
          intro j hij hEq
          have hj_pos : 1 ≤ j := by omega
          have hj_eq : j = (j - 1) + 1 := by omega
          rw [Function.iterate_succ_apply'] at hEq
          conv_rhs at hEq => rw [hj_eq, Function.iterate_succ_apply']
          have hEq' : (stepFn^[i]) w₀ = (stepFn^[j - 1]) w₀ :=
            hInjStep (hIter_mem hw₀ i) (hIter_mem hw₀ (j - 1)) hEq
          have hsub : (j - 1) - i = j - (i + 1) := by omega
          exact hsub ▸ ih (j - 1) (by omega) hEq'
      have hPer : ∃ m : ℕ, 0 < m ∧ (stepFn^[m]) w₀ = w₀ := by
        let g_p : Fin (W.card + 1) → ↥W := fun k => ⟨(stepFn^[k.val]) w₀, hIter_mem hw₀ k.val⟩
        have hNotInj : ¬ Function.Injective g_p := by
          intro hInj
          have hle := Fintype.card_le_of_injective g_p hInj
          rw [Fintype.card_fin, Fintype.card_coe] at hle
          omega
        rw [Function.not_injective_iff] at hNotInj
        obtain ⟨i, j, hEq, hij⟩ := hNotInj
        have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hIterEq : (stepFn^[i.val]) w₀ = (stepFn^[j.val]) w₀ := Subtype.ext_iff.mp hEq
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact ⟨j.val - i.val, by omega, hCancelIter i.val j.val (le_of_lt hlt) hIterEq⟩
        · exact ⟨i.val - j.val, by omega, hCancelIter j.val i.val (le_of_lt hgt) hIterEq.symm⟩
      set L : ℕ := Nat.find hPer
      have hL_pos : 0 < L := (Nat.find_spec hPer).1
      have hL_per : (stepFn^[L]) w₀ = w₀ := (Nat.find_spec hPer).2
      have hL_min : ∀ m < L, ¬ (0 < m ∧ (stepFn^[m]) w₀ = w₀) := fun m hm => Nat.find_min hPer hm
      have hL_ge3 : 3 ≤ L := by
        by_contra hlt3
        have hcases : L = 1 ∨ L = 2 := by omega
        rcases hcases with h1 | h2
        · rw [h1] at hL_per
          have hR0 : R w₀ (stepFn w₀) := hStep_spec (hAllDeg w₀ hw₀).1
          rw [show stepFn w₀ = (stepFn^[1]) w₀ from rfl, hL_per] at hR0
          exact hIrrefl w₀ hR0
        · rw [h2] at hL_per
          let w₁ := stepFn w₀
          have hw₁ : w₁ ∈ W := hStep_mem hw₀
          have hR01 : R w₀ w₁ := hStep_spec (hAllDeg w₀ hw₀).1
          have hR10 : R w₁ w₀ := by
            have h := hStep_spec (hAllDeg w₁ hw₁).1
            have hsw1 : stepFn w₁ = w₀ := by
              simpa [w₁, Function.iterate_succ_apply'] using hL_per
            rwa [hsw1] at h
          exact hAsymm w₀ w₁ hR01 hR10
      let zs : List (Fin K₁.n) := (List.range L).map (fun k => (stepFn^[k]) w₀)
      have hzs_len : zs.length = L := by simp [zs]
      have hzs_get : ∀ (k : ℕ) (hk : k < zs.length), zs[k]'hk = (stepFn^[k]) w₀ := by
        intro k hk
        simp only [zs, List.getElem_map, List.getElem_range]
      have hzs_nodup : zs.Nodup := by
        refine List.nodup_range.map_on ?_
        intro i hi j hj hEq
        rw [List.mem_range] at hi hj
        by_contra hij
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hL_min (j - i) (by omega) ⟨by omega, hCancelIter i j (le_of_lt hlt) hEq⟩
        · exact hL_min (i - j) (by omega) ⟨by omega, hCancelIter j i (le_of_lt hgt) hEq.symm⟩
      have hCycStep : ∀ k : Fin zs.length,
          R (zs[k.val]'k.isLt)
            (zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
        intro k
        rw [hzs_get k.val k.isLt, hzs_get ((k.val + 1) % zs.length)]
        have hk_lt : k.val < L := hzs_len ▸ k.isLt
        have hRk : R ((stepFn^[k.val]) w₀) (stepFn ((stepFn^[k.val]) w₀)) :=
          hStep_spec (hAllDeg _ (hIter_mem hw₀ k.val)).1
        rw [← Function.iterate_succ_apply' stepFn k.val w₀] at hRk
        by_cases hk1 : k.val + 1 < L
        · have hk1' : k.val + 1 < zs.length := by omega
          have hmod : (k.val + 1) % zs.length = k.val + 1 := Nat.mod_eq_of_lt hk1'
          rwa [hmod]
        · have hk_eq : k.val + 1 = L := by omega
          have hk_eq' : k.val + 1 = zs.length := by omega
          have hmod : (k.val + 1) % zs.length = 0 := by
            rw [hk_eq', Nat.mod_self]
          rw [hmod]
          change R ((stepFn^[k.val]) w₀) w₀
          rwa [show k.val.succ = L from hk_eq, hL_per] at hRk
      have hMemIff : ∀ w, w ∈ zs ↔ w ∈ W := by
        intro w
        constructor
        · intro hw_zs
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw_zs
          rw [hzs_get k hk]
          exact hIter_mem hw₀ k
        · intro hw
          have hw0_zs : w₀ ∈ zs := by
            have h0 : 0 < zs.length := by omega
            have hget0 : zs[0]'h0 = w₀ := by rw [hzs_get 0 h0]; rfl
            rw [← hget0]; exact List.getElem_mem h0
          refine Relation.ReflTransGen.head_induction_on (hConn w hw w₀ hw₀) hw0_zs ?_
          intro x y hxy _ hy_zs
          obtain ⟨k_val, hk_lt, hy_eq⟩ := List.mem_iff_getElem.mp hy_zs
          let k : Fin zs.length := ⟨k_val, hk_lt⟩
          rcases hxy with hRxy | hRyx
          · let kp : ℕ := if k.val = 0 then L - 1 else k.val - 1
            have hkp_lt : kp < zs.length := by
              rw [hzs_len]; dsimp only [kp]; split_ifs <;> omega
            have hkp_mod : (kp + 1) % zs.length = k.val := by
              dsimp only [kp]
              split_ifs with hk0
              · have hkp1 : L - 1 + 1 = zs.length := by omega
                rw [hk0, hkp1, Nat.mod_self]
              · have hkp1 : k.val - 1 + 1 = k.val := by omega
                rw [hkp1]
                exact Nat.mod_eq_of_lt k.isLt
            have hRkp := hCycStep ⟨kp, hkp_lt⟩
            dsimp only at hRkp
            have hget_mod : zs[(kp + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkp_lt)) = y := by
              have hidx : zs[(kp + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkp_lt)) =
                  zs[k.val]'k.isLt := by congr 1
              rw [hidx]; exact hy_eq
            rw [hget_mod] at hRkp
            have hx_eq : x = zs[kp]'hkp_lt := hInUniq x (zs[kp]'hkp_lt) y hRxy hRkp
            rw [hx_eq]; exact List.getElem_mem hkp_lt
          · have hRk := hCycStep k
            dsimp only [k] at hRk
            rw [hy_eq] at hRk
            have hx_eq := hOutUniq y x _ hRyx hRk
            rw [hx_eq]; exact List.getElem_mem _
      refine ⟨zs, hzs_nodup, hzs_len ▸ hL_ge3, hMemIff, hCycStep, ?_⟩
      intro x y hRxy
      have hx_zs : x ∈ zs := (hMemIff x).mpr (hDom x y hRxy).1
      obtain ⟨k_val, hk_lt, hx_eq⟩ := List.mem_iff_getElem.mp hx_zs
      let k : Fin zs.length := ⟨k_val, hk_lt⟩
      have hRk := hCycStep k
      have hy_eq : y = zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
        dsimp only [k] at hRk
        rw [hx_eq] at hRk
        exact hOutUniq x y _ hRxy hRk
      exact ⟨k, hx_eq.symm, hy_eq⟩
    · rintro ⟨w₀, hw₀, hw₀_out, hw₀_noIn⟩
      have hNoRep : ∀ (i j : ℕ), i < j →
          (∀ m < j, ∃ y, R ((stepFn^[m]) w₀) y) →
          (stepFn^[i]) w₀ ≠ (stepFn^[j]) w₀ := by
        intro i
        induction i with
        | zero =>
          intro j hj hOut hEq
          have hj1 : j - 1 < j := by omega
          have hRj : R ((stepFn^[j - 1]) w₀) (stepFn ((stepFn^[j - 1]) w₀)) :=
            hStep_spec (hOut (j - 1) hj1)
          have hiter_j : stepFn ((stepFn^[j - 1]) w₀) = (stepFn^[j]) w₀ := by
            conv_rhs => rw [show j = (j - 1) + 1 from by omega, Function.iterate_succ_apply']
          rw [hiter_j, ← hEq] at hRj
          exact hw₀_noIn ⟨(stepFn^[j - 1]) w₀, hRj⟩
        | succ i ih =>
          intro j hj hOut hEq
          have hj_eq : j = (j - 1) + 1 := by omega
          have hRi : R ((stepFn^[i]) w₀) ((stepFn^[i + 1]) w₀) := by
            rw [Function.iterate_succ_apply']
            exact hStep_spec (hOut i (by omega))
          have hRj : R ((stepFn^[j - 1]) w₀) ((stepFn^[j]) w₀) := by
            conv_rhs => rw [hj_eq, Function.iterate_succ_apply']
            exact hStep_spec (hOut (j - 1) (by omega))
          rw [← hEq] at hRj
          have hPrevEq := hInUniq _ _ _ hRi hRj
          exact ih (j - 1) (by omega) (fun m hm => hOut m (by omega)) hPrevEq
      have hStop : ∃ m : ℕ, ¬ (∃ y, R ((stepFn^[m]) w₀) y) := by
        by_contra hAll
        have hAll' : ∀ m : ℕ, ∃ y, R ((stepFn^[m]) w₀) y :=
          fun m => Classical.not_not.mp (not_exists.mp hAll m)
        let g_p : Fin (W.card + 1) → ↥W := fun k => ⟨(stepFn^[k.val]) w₀, hIter_mem hw₀ k.val⟩
        have hInj : Function.Injective g_p := by
          intro i j hEq
          by_contra hij
          have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hIterEq : (stepFn^[i.val]) w₀ = (stepFn^[j.val]) w₀ := Subtype.ext_iff.mp hEq
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · exact hNoRep i.val j.val hlt (fun m _ => hAll' m) hIterEq
          · exact hNoRep j.val i.val hgt (fun m _ => hAll' m) hIterEq.symm
        have hle := Fintype.card_le_of_injective g_p hInj
        rw [Fintype.card_fin, Fintype.card_coe] at hle
        omega
      set M : ℕ := Nat.find hStop
      have hM_noOut : ¬ (∃ y, R ((stepFn^[M]) w₀) y) := Nat.find_spec hStop
      have hM_before : ∀ m < M, ∃ y, R ((stepFn^[m]) w₀) y :=
        fun m hm => Classical.not_not.mp (Nat.find_min hStop hm)
      have hM_pos : 1 ≤ M := by
        by_contra h0
        have hM0 : M = 0 := by omega
        rw [hM0] at hM_noOut
        exact hM_noOut hw₀_out
      let zs : List (Fin K₁.n) := (List.range (M + 1)).map (fun k => (stepFn^[k]) w₀)
      have hzs_len : zs.length = M + 1 := by simp [zs]
      have hzs_get : ∀ (k : ℕ) (hk : k < zs.length), zs[k]'hk = (stepFn^[k]) w₀ := by
        intro k hk
        simp only [zs, List.getElem_map, List.getElem_range]
      have hzs_nodup : zs.Nodup := by
        refine List.nodup_range.map_on ?_
        intro i hi j hj hEq
        rw [List.mem_range] at hi hj
        by_contra hij
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hNoRep i j hlt (fun m hm => hM_before m (by omega)) hEq
        · exact hNoRep j i hgt (fun m hm => hM_before m (by omega)) hEq.symm
      have hConsec : ∀ (k : ℕ) (hk : k + 1 < zs.length), R (zs[k]'(by omega)) (zs[k + 1]'hk) := by
        intro k hk
        rw [hzs_get k (by omega), hzs_get (k + 1) hk, Function.iterate_succ_apply']
        exact hStep_spec (hM_before k (by omega))
      have hMemIff : ∀ w, w ∈ zs ↔ w ∈ W := by
        intro w
        constructor
        · intro hw_zs
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw_zs
          rw [hzs_get k hk]
          exact hIter_mem hw₀ k
        · intro hw
          have hw0_zs : w₀ ∈ zs := by
            have h0 : 0 < zs.length := by omega
            have hget0 : zs[0]'h0 = w₀ := by rw [hzs_get 0 h0]; rfl
            rw [← hget0]; exact List.getElem_mem h0
          refine Relation.ReflTransGen.head_induction_on (hConn w hw w₀ hw₀) hw0_zs ?_
          intro x y hxy _ hy_zs
          obtain ⟨k, hk, hy_eq⟩ := List.mem_iff_getElem.mp hy_zs
          rcases hxy with hRxy | hRyx
          · have hk_pos : 0 < k := by
              by_contra hk0
              have hk_eq0 : k = 0 := by omega
              subst hk_eq0
              have hy_w0 : w₀ = y := by simpa [hzs_get 0 hk] using hy_eq
              rw [← hy_w0] at hRxy
              exact hw₀_noIn ⟨x, hRxy⟩
            have hk_sub_lt : (k - 1) + 1 < zs.length := by omega
            have hRk := hConsec (k - 1) hk_sub_lt
            have hidx : zs[(k - 1) + 1]'hk_sub_lt = y := by
              have h1 : zs[(k - 1) + 1]'hk_sub_lt = zs[k]'hk := by
                congr 1; omega
              rw [h1]; exact hy_eq
            rw [hidx] at hRk
            have hx_eq : x = zs[k - 1]'(by omega) := hInUniq x _ y hRxy hRk
            rw [hx_eq]; exact List.getElem_mem (by omega)
          · have hk_lt_M : k < M := by
              by_contra hge
              have hk_eq : k = M := by omega
              subst hk_eq
              rw [hzs_get M hk] at hy_eq
              rw [← hy_eq] at hRyx
              exact hM_noOut ⟨x, hRyx⟩
            have hk1_lt : k + 1 < zs.length := by omega
            have hRk := hConsec k hk1_lt
            rw [show zs[k]'(by omega) = y from hy_eq] at hRk
            have hx_eq : x = zs[k + 1]'hk1_lt := hOutUniq y x _ hRyx hRk
            rw [hx_eq]; exact List.getElem_mem hk1_lt
      refine ⟨zs, hzs_nodup, by omega, hMemIff, hConsec, ?_, ?_⟩
      · intro x y hRxy
        have hx_zs : x ∈ zs := (hMemIff x).mpr (hDom x y hRxy).1
        obtain ⟨k, hk, hx_eq⟩ := List.mem_iff_getElem.mp hx_zs
        have hk_lt_M : k < M := by
          by_contra hge
          have hk_eq : k = M := by omega
          subst hk_eq
          rw [hzs_get M hk] at hx_eq
          rw [← hx_eq] at hRxy
          exact hM_noOut ⟨y, hRxy⟩
        have hk1_lt : k + 1 < zs.length := by omega
        have hRk := hConsec k hk1_lt
        rw [hx_eq] at hRk
        have hy_eq : y = zs[k + 1]'hk1_lt := hOutUniq x y _ hRxy hRk
        exact ⟨k, hk1_lt, hx_eq.symm, hy_eq⟩
      · intro k
        constructor
        · rintro ⟨⟨y, hOut⟩, ⟨x, hIn⟩⟩
          refine ⟨?_, ?_⟩
          · intro hk0
            have hget0 : zs[k.val]'k.isLt = w₀ := by
              rw [hzs_get k.val k.isLt, hk0]; rfl
            exact hw₀_noIn ⟨x, hget0 ▸ hIn⟩
          · intro hkM
            have hk_eq : k.val = M := by omega
            have hgetM : zs[k.val]'k.isLt = (stepFn^[M]) w₀ := by
              rw [hzs_get k.val k.isLt, hk_eq]
            exact hM_noOut ⟨y, hgetM ▸ hOut⟩
        · rintro ⟨hk0, hkM⟩
          have hk1_lt : k.val + 1 < zs.length := by omega
          have hkm1_lt : (k.val - 1) + 1 < zs.length := by omega
          refine ⟨⟨zs[k.val + 1]'hk1_lt, hConsec k.val hk1_lt⟩, ?_⟩
          refine ⟨zs[k.val - 1]'(by omega), ?_⟩
          have hRprev := hConsec (k.val - 1) hkm1_lt
          have hidx : zs[(k.val - 1) + 1]'hkm1_lt = zs[k.val]'k.isLt := by
            congr 1; omega
          rwa [hidx] at hRprev

  
  
  
  
  have hClosedList : ∀ L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n),
      IsClosed (⋃ τ ∈ L, triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)) := by
    intro L
    induction L with
    | nil => simp
    | cons hd tl ih =>
      have hEq : (⋃ τ ∈ hd :: tl, triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)) =
          triHull2D (qPos hd.1, qPos hd.2.1, qPos hd.2.2) ∪
            (⋃ τ ∈ tl, triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)) := by
        ext p; simp
      rw [hEq]
      exact (hTriClosed _ _ _).union ih

  have hExFanAll : ∀ u : Fin K₁.n, ∃ zs : List (Fin K₁.n),
      u ∈ DVerts →
        zs.Nodup ∧ u ∉ zs ∧ (∀ w ∈ zs, w ∈ DVerts) ∧
        (max (|(qPos u).1|) (|(qPos u).2|) < 1 →
          3 ≤ zs.length ∧
          (∀ w ∈ DVerts, w ≠ u →
            (w ∈ zs ↔ ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)) ∧
          (∀ k : Fin zs.length,
            let w₁ := zs[k.val]'k.isLt
            let w₂ := zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
            0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
            ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂}) ∧
          (∀ τ ∈ dTris, u ∈ dTriFinset τ →
            ∃ k : Fin zs.length,
              dTriFinset τ =
                {u, zs[k.val]'k.isLt,
                 zs[(k.val + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))})) ∧
        (max (|(qPos u).1|) (|(qPos u).2|) = 1 →
          2 ≤ zs.length ∧
          (∀ w ∈ DVerts, w ≠ u →
            (w ∈ zs ↔ ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < zs.length,
            let w₁ := zs[k]'(by omega)
            let w₂ := zs[k + 1]'hk
            0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
            ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂}) ∧
          (∀ k : Fin zs.length,
            (∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧
              ({u, zs[k.val]'k.isLt} : Finset (Fin K₁.n)) ⊆ f) ↔
              (k.val = 0 ∨ k.val + 1 = zs.length)) ∧
          (∀ τ ∈ dTris, u ∈ dTriFinset τ →
            ∃ k : ℕ, ∃ hk : k + 1 < zs.length,
              dTriFinset τ = {u, zs[k]'(by omega), zs[k + 1]'hk})) := by
    intro u
    by_cases hu : u ∈ DVerts
    · let W_u : Finset (Fin K₁.n) :=
        (DVerts.erase u).filter (fun w => ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)
      let SpokeStep : Fin K₁.n → Fin K₁.n → Prop := fun w₁ w₂ =>
        w₁ ∈ W_u ∧ w₂ ∈ W_u ∧ 0 < det2D (qPos w₁ - qPos u) (qPos w₂ - qPos u) ∧
          ∃ τ ∈ dTris, dTriFinset τ = {u, w₁, w₂}
      have hMemWu_iff : ∀ {w : Fin K₁.n}, w ∈ W_u ↔
          w ∈ DVerts ∧ w ≠ u ∧ ∃ τ ∈ dTris, ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
        intro w
        simp only [W_u, Finset.mem_filter, Finset.mem_erase]
        tauto
      have hTriToStep : ∀ τ ∈ dTris, u ∈ dTriFinset τ →
          ∃ w₁ w₂ : Fin K₁.n, SpokeStep w₁ w₂ ∧ dTriFinset τ = {u, w₁, w₂} := by
        intro τ hτ huτ
        obtain ⟨hdet, h12, h13, h23, hSubD⟩ := hTriBasic τ hτ
        have hPairSub : ∀ {a b : Fin K₁.n}, a ∈ dTriFinset τ → b ∈ dTriFinset τ →
            ({a, b} : Finset (Fin K₁.n)) ⊆ dTriFinset τ := by
          intro a b ha hb x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at huτ
        rcases huτ with rfl | rfl | rfl
        · have hfin : dTriFinset τ = {τ.1, τ.2.1, τ.2.2} := rfl
          have hw1 : τ.2.1 ∈ W_u := hMemWu_iff.mpr ⟨hSubD (by simp [dTriFinset]), Ne.symm h12,
            τ, hτ, hPairSub (by simp [dTriFinset]) (by simp [dTriFinset])⟩
          have hw2 : τ.2.2 ∈ W_u := hMemWu_iff.mpr ⟨hSubD (by simp [dTriFinset]), Ne.symm h13,
            τ, hτ, hPairSub (by simp [dTriFinset]) (by simp [dTriFinset])⟩
          exact ⟨τ.2.1, τ.2.2, ⟨hw1, hw2, hdet, τ, hτ, hfin⟩, hfin⟩
        · have hfin : dTriFinset τ = {τ.2.1, τ.2.2, τ.1} := by
            ext x; simp [dTriFinset]; tauto
          have hdet' : 0 < det2D (qPos τ.2.2 - qPos τ.2.1) (qPos τ.1 - qPos τ.2.1) := by
            have hEq : det2D (qPos τ.2.2 - qPos τ.2.1) (qPos τ.1 - qPos τ.2.1) =
                det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
              unfold det2D; simp; ring
            linarith
          have hw1 : τ.2.2 ∈ W_u := hMemWu_iff.mpr ⟨hSubD (by simp [dTriFinset]), Ne.symm h23,
            τ, hτ, hPairSub (by simp [dTriFinset]) (by simp [dTriFinset])⟩
          have hw2 : τ.1 ∈ W_u := hMemWu_iff.mpr ⟨hSubD (by simp [dTriFinset]), h12,
            τ, hτ, hPairSub (by simp [dTriFinset]) (by simp [dTriFinset])⟩
          exact ⟨τ.2.2, τ.1, ⟨hw1, hw2, hdet', τ, hτ, hfin⟩, hfin⟩
        · have hfin : dTriFinset τ = {τ.2.2, τ.1, τ.2.1} := by
            ext x; simp [dTriFinset]; tauto
          have hdet' : 0 < det2D (qPos τ.1 - qPos τ.2.2) (qPos τ.2.1 - qPos τ.2.2) := by
            have hEq : det2D (qPos τ.1 - qPos τ.2.2) (qPos τ.2.1 - qPos τ.2.2) =
                det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) := by
              unfold det2D; simp; ring
            linarith
          have hw1 : τ.1 ∈ W_u := hMemWu_iff.mpr ⟨hSubD (by simp [dTriFinset]), h13,
            τ, hτ, hPairSub (by simp [dTriFinset]) (by simp [dTriFinset])⟩
          have hw2 : τ.2.1 ∈ W_u := hMemWu_iff.mpr ⟨hSubD (by simp [dTriFinset]), h23,
            τ, hτ, hPairSub (by simp [dTriFinset]) (by simp [dTriFinset])⟩
          exact ⟨τ.1, τ.2.1, ⟨hw1, hw2, hdet', τ, hτ, hfin⟩, hfin⟩
      have hWu_ne : W_u.Nonempty := by
        obtain ⟨τ₀, hτ₀, huτ₀⟩ := (hDVerts u).mp hu
        obtain ⟨w₁, _, hs, _⟩ := hTriToStep τ₀ hτ₀ huτ₀
        exact ⟨w₁, hs.1⟩
      have hStepIrrefl : ∀ x, ¬ SpokeStep x x := by
        rintro x ⟨_, _, hdet, _⟩
        have hz : det2D (qPos x - qPos u) (qPos x - qPos u) = 0 := by unfold det2D; ring
        linarith
      have hStepAsymm : ∀ x y, SpokeStep x y → ¬ SpokeStep y x := by
        rintro x y ⟨_, _, hdet1, _⟩ ⟨_, _, hdet2, _⟩
        have hanti : det2D (qPos y - qPos u) (qPos x - qPos u) =
            -det2D (qPos x - qPos u) (qPos y - qPos u) := by unfold det2D; ring
        linarith
      have hStepOutUniq : ∀ w z₁ z₂, SpokeStep w z₁ → SpokeStep w z₂ → z₁ = z₂ := by
        rintro w z₁ z₂ ⟨_, hz₁W, hdet₁, τ₁, hτ₁, hfin₁⟩ ⟨_, hz₂W, hdet₂, τ₂, hτ₂, hfin₂⟩
        obtain ⟨δ₁, hδ₁, hInt₁⟩ := (hMidPerturb τ₁ hτ₁ u w z₁ hfin₁ hdet₁).1
        obtain ⟨δ₂, hδ₂, hInt₂⟩ := (hMidPerturb τ₂ hτ₂ u w z₂ hfin₂ hdet₂).1
        let δ : ℝ := min δ₁ δ₂ / 2
        have hδ_pos : 0 < δ := div_pos (lt_min hδ₁ hδ₂) two_pos
        have hδ_lt₁ : δ < δ₁ := by
          have h : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _; dsimp only [δ]; linarith
        have hδ_lt₂ : δ < δ₂ := by
          have h : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _; dsimp only [δ]; linarith
        have hτ_eq : τ₁ = τ₂ := hIntUniq τ₁ hτ₁ τ₂ hτ₂
          ⟨_, hInt₁ δ ⟨hδ_pos, hδ_lt₁⟩, hInt₂ δ ⟨hδ_pos, hδ_lt₂⟩⟩
        have hSetEq : ({u, w, z₁} : Finset (Fin K₁.n)) = {u, w, z₂} :=
          hfin₁.symm.trans (hτ_eq ▸ hfin₂)
        have hz₁_mem : z₁ ∈ ({u, w, z₂} : Finset (Fin K₁.n)) := by rw [← hSetEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁_mem
        rcases hz₁_mem with rfl | rfl | rfl
        · exact absurd rfl (hMemWu_iff.mp hz₁W).2.1
        · exfalso
          have hz0 : det2D (qPos z₁ - qPos u) (qPos z₁ - qPos u) = 0 := by unfold det2D; ring
          linarith
        · rfl
      have hStepInUniq : ∀ w₁ w₂ z, SpokeStep w₁ z → SpokeStep w₂ z → w₁ = w₂ := by
        rintro w₁ w₂ z ⟨hw₁W, _, hdet₁, τ₁, hτ₁, hfin₁⟩ ⟨_, _, hdet₂, τ₂, hτ₂, hfin₂⟩
        obtain ⟨δ₁, hδ₁, hInt₁⟩ := (hMidPerturb τ₁ hτ₁ u w₁ z hfin₁ hdet₁).2
        obtain ⟨δ₂, hδ₂, hInt₂⟩ := (hMidPerturb τ₂ hτ₂ u w₂ z hfin₂ hdet₂).2
        let δ : ℝ := min δ₁ δ₂ / 2
        have hδ_pos : 0 < δ := div_pos (lt_min hδ₁ hδ₂) two_pos
        have hδ_lt₁ : δ < δ₁ := by
          have h : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _; dsimp only [δ]; linarith
        have hδ_lt₂ : δ < δ₂ := by
          have h : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _; dsimp only [δ]; linarith
        have hτ_eq : τ₁ = τ₂ := hIntUniq τ₁ hτ₁ τ₂ hτ₂
          ⟨_, hInt₁ δ ⟨hδ_pos, hδ_lt₁⟩, hInt₂ δ ⟨hδ_pos, hδ_lt₂⟩⟩
        have hSetEq : ({u, w₁, z} : Finset (Fin K₁.n)) = {u, w₂, z} :=
          hfin₁.symm.trans (hτ_eq ▸ hfin₂)
        have hw₁_mem : w₁ ∈ ({u, w₂, z} : Finset (Fin K₁.n)) := by rw [← hSetEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_mem
        rcases hw₁_mem with rfl | rfl | rfl
        · exact absurd rfl (hMemWu_iff.mp hw₁W).2.1
        · rfl
        · exfalso
          have hz0 : det2D (qPos w₁ - qPos u) (qPos w₁ - qPos u) = 0 := by unfold det2D; ring
          linarith

      let K_away : Set (ℝ × ℝ) :=
        ⋃ τ ∈ dTris.filter (fun τ => !decide (u ∈ dTriFinset τ)),
          triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
      have hClosed_away : IsClosed K_away := hClosedList _
      have hqu_not_away : qPos u ∉ K_away := by
        intro hmem
        simp only [K_away, Set.mem_iUnion, exists_prop, List.mem_filter,
          Bool.not_eq_true', decide_eq_false_iff_not] at hmem
        obtain ⟨τ, ⟨hτ, hnot_u⟩, hqu_hull⟩ := hmem
        exact hnot_u (((hVertConf u hu).2 τ hτ).mp hqu_hull)

      have hConnWu : ∀ a ∈ W_u, ∀ b ∈ W_u,
          Relation.ReflTransGen (fun x y => SpokeStep x y ∨ SpokeStep y x) a b := by
        intro a ha b hb
        by_contra hNotConn
        let SymStep : Fin K₁.n → Fin K₁.n → Prop := fun x y => SpokeStep x y ∨ SpokeStep y x
        obtain ⟨S_u, hSu_sub, hSu_pre, hSu_seg⟩ :=
          hPuncNhd (qPos u) (hVertConf u hu).1 K_away hClosed_away hqu_not_away
        let trisInc := dTris.filter (fun τ => decide (u ∈ dTriFinset τ))
        let ReachA : Fin K₁.n → Prop := fun x => Relation.ReflTransGen SymStep a x
        let hasReachA : (Fin K₁.n × Fin K₁.n × Fin K₁.n) → Prop :=
          fun τ => ∃ x ∈ dTriFinset τ, x ≠ u ∧ ReachA x
        let trisA := trisInc.filter (fun τ => decide (hasReachA τ))
        let trisB := trisInc.filter (fun τ => !decide (hasReachA τ))
        have hTriReachBoth : ∀ τ ∈ dTris, u ∈ dTriFinset τ → hasReachA τ →
            ∀ y ∈ dTriFinset τ, y ≠ u → ReachA y := by
          intro τ hτ huτ ⟨x, hxτ, hxu, hRx⟩ y hyτ hyu
          obtain ⟨w₁, w₂, hStep12, hfin⟩ := hTriToStep τ hτ huτ
          rw [hfin] at hxτ hyτ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxτ hyτ
          have hx12 : x = w₁ ∨ x = w₂ := by
            rcases hxτ with rfl | rfl | rfl
            · exact absurd rfl hxu
            · exact Or.inl rfl
            · exact Or.inr rfl
          have hy12 : y = w₁ ∨ y = w₂ := by
            rcases hyτ with rfl | rfl | rfl
            · exact absurd rfl hyu
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hx12 with rfl | rfl <;> rcases hy12 with rfl | rfl
          · exact hRx
          · exact hRx.tail (Or.inl hStep12)
          · exact hRx.tail (Or.inr hStep12)
          · exact hRx
        let C_A : Set (ℝ × ℝ) :=
          ⋃ τ ∈ trisA, triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
        let C_B : Set (ℝ × ℝ) :=
          ⋃ τ ∈ trisB, triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
        have hSu_cov : S_u ⊆ C_A ∪ C_B := by
          intro p hp
          obtain ⟨hp_sq, hp_not⟩ := hSu_sub hp
          simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hp_not
          have hp_sq' := hp_sq
          rw [hSqTri.2.2] at hp_sq'
          obtain ⟨_, hmem_map, hp_hull⟩ := hp_sq'
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hmem_map
          have huτ : u ∈ dTriFinset τ := by
            by_contra hnu
            apply hp_not.1
            simp only [K_away, Set.mem_iUnion, exists_prop, List.mem_filter,
              Bool.not_eq_true', decide_eq_false_iff_not]
            exact ⟨τ, ⟨hτ, hnu⟩, hp_hull⟩
          by_cases hRA : hasReachA τ
          · left
            simp only [C_A, trisA, trisInc, Set.mem_iUnion, exists_prop, List.mem_filter,
              decide_eq_true_eq]
            exact ⟨τ, ⟨⟨hτ, huτ⟩, hRA⟩, hp_hull⟩
          · right
            simp only [C_B, trisB, trisInc, Set.mem_iUnion, exists_prop, List.mem_filter,
              Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
            exact ⟨τ, ⟨⟨hτ, huτ⟩, hRA⟩, hp_hull⟩
        have hNonA : (S_u ∩ C_A).Nonempty := by
          obtain ⟨ha_D, hau, τ_a, hτ_a, hsub_a⟩ := hMemWu_iff.mp ha
          have hqa_ne : qPos a ≠ qPos u := fun h => hau (hInjQ ha_D hu h)
          obtain ⟨p_a, hp_seg, hp_Su⟩ := hSu_seg (qPos a) (hVertConf a ha_D).1 hqa_ne
          have hp_hull : p_a ∈ triHull2D (qPos τ_a.1, qPos τ_a.2.1, qPos τ_a.2.2) := by
            refine (convex_convexHull ℝ _).segment_subset
              (((hVertConf u hu).2 τ_a hτ_a).mpr (hsub_a (by simp)))
              (((hVertConf a ha_D).2 τ_a hτ_a).mpr (hsub_a (by simp))) hp_seg
          refine ⟨p_a, hp_Su, ?_⟩
          simp only [C_A, trisA, trisInc, Set.mem_iUnion, exists_prop, List.mem_filter,
            decide_eq_true_eq]
          exact ⟨τ_a, ⟨⟨hτ_a, hsub_a (by simp)⟩, ⟨a, hsub_a (by simp), hau,
            Relation.ReflTransGen.refl⟩⟩, hp_hull⟩
        have hNonB : (S_u ∩ C_B).Nonempty := by
          obtain ⟨hb_D, hbu, τ_b, hτ_b, hsub_b⟩ := hMemWu_iff.mp hb
          have hqb_ne : qPos b ≠ qPos u := fun h => hbu (hInjQ hb_D hu h)
          obtain ⟨p_b, hp_seg, hp_Su⟩ := hSu_seg (qPos b) (hVertConf b hb_D).1 hqb_ne
          have hp_hull : p_b ∈ triHull2D (qPos τ_b.1, qPos τ_b.2.1, qPos τ_b.2.2) := by
            refine (convex_convexHull ℝ _).segment_subset
              (((hVertConf u hu).2 τ_b hτ_b).mpr (hsub_b (by simp)))
              (((hVertConf b hb_D).2 τ_b hτ_b).mpr (hsub_b (by simp))) hp_seg
          have hNotRA_b : ¬ hasReachA τ_b := by
            intro hRA
            exact hNotConn (hTriReachBoth τ_b hτ_b (hsub_b (by simp)) hRA
              b (hsub_b (by simp)) hbu)
          refine ⟨p_b, hp_Su, ?_⟩
          simp only [C_B, trisB, trisInc, Set.mem_iUnion, exists_prop, List.mem_filter,
            Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
          exact ⟨τ_b, ⟨⟨hτ_b, hsub_b (by simp)⟩, hNotRA_b⟩, hp_hull⟩
        obtain ⟨p, hp_Su, hp_CA, hp_CB⟩ :=
          isPreconnected_closed_iff.mp hSu_pre C_A C_B (hClosedList trisA) (hClosedList trisB)
            hSu_cov hNonA hNonB
        have hp_ne : p ≠ qPos u := by
          have h := (hSu_sub hp_Su).2
          simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at h
          exact h.2
        simp only [C_A, trisA, trisInc, Set.mem_iUnion, exists_prop, List.mem_filter,
          decide_eq_true_eq] at hp_CA
        simp only [C_B, trisB, trisInc, Set.mem_iUnion, exists_prop, List.mem_filter,
          Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hp_CB
        obtain ⟨τ₁, ⟨⟨hτ₁, hu₁⟩, hRA₁⟩, hp_h₁⟩ := hp_CA
        obtain ⟨τ₂, ⟨⟨hτ₂, hu₂⟩, hNotRA₂⟩, hp_h₂⟩ := hp_CB
        obtain ⟨w, _, hwu, hsub₁, hsub₂⟩ :=
          hInterConf u hu τ₁ hτ₁ τ₂ hτ₂ hu₁ hu₂ p ⟨hp_h₁, hp_h₂⟩ hp_ne
        have hRw : ReachA w := hTriReachBoth τ₁ hτ₁ hu₁ hRA₁ w (hsub₁ (by simp)) hwu
        exact hNotRA₂ ⟨w, hsub₂ (by simp), hwu, hRw⟩

      have hSpokeDichot : ∀ w ∈ W_u,
          ((∃ y, SpokeStep w y) ∧ (∃ x, SpokeStep x w)) ↔
            ¬ (segment ℝ (qPos u) (qPos w) ⊆ sqBdry) := by
        intro w hw
        obtain ⟨hw_D, hwu, τ₀, hτ₀, hsub₀⟩ := hMemWu_iff.mp hw
        have hqu_sq := (hVertConf u hu).1
        have hqw_sq := (hVertConf w hw_D).1
        have hquw_ne : qPos u ≠ qPos w := fun h => hwu (hInjQ hw_D hu h.symm)
        have hHullSubSq : ∀ τ ∈ dTris,
            triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) ⊆ closedSquare2 1 := by
          intro τ hτ p hp
          rw [hSqTri.2.2]
          exact ⟨_, List.mem_map.mpr ⟨τ, hτ, rfl⟩, hp⟩
        constructor
        · rintro ⟨⟨z₁, _, _, hdet₁, τ₁, hτ₁, hfin₁⟩, ⟨z₂, _, _, hdet₂, τ₂, hτ₂, hfin₂⟩⟩ hSub
          obtain ⟨δ₁, hδ₁, hInt₁⟩ := (hMidPerturb τ₁ hτ₁ u w z₁ hfin₁ hdet₁).1
          obtain ⟨δ₂, hδ₂, hInt₂⟩ := (hMidPerturb τ₂ hτ₂ u z₂ w hfin₂ hdet₂).2
          let δ : ℝ := min δ₁ δ₂ / 2
          have hδ_pos : 0 < δ := div_pos (lt_min hδ₁ hδ₂) two_pos
          have hδ_lt₁ : δ < δ₁ := by
            have h : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _; dsimp only [δ]; linarith
          have hδ_lt₂ : δ < δ₂ := by
            have h : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _; dsimp only [δ]; linarith
          have hPlus_sq : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w +
              δ • (-(qPos w - qPos u).2, (qPos w - qPos u).1) ∈ closedSquare2 1 :=
            hHullSubSq τ₁ hτ₁ (interior_subset (hInt₁ δ ⟨hδ_pos, hδ_lt₁⟩))
          have hMinus_sq : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w -
              δ • (-(qPos w - qPos u).2, (qPos w - qPos u).1) ∈ closedSquare2 1 :=
            hHullSubSq τ₂ hτ₂ (interior_subset (hInt₂ δ ⟨hδ_pos, hδ_lt₂⟩))
          exact ((hSegBdry (qPos u) (qPos w) hqu_sq hqw_sq hquw_ne).2.2 hSub).2 δ hδ_pos
            ⟨hPlus_sq, hMinus_sq⟩
        · intro hNotSub
          let K_not : Set (ℝ × ℝ) :=
            ⋃ τ ∈ dTris.filter (fun τ => !decide (({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ)),
              triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2)
          have hm_notK : (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos w ∉ K_not := by
            intro hmem
            simp only [K_not, Set.mem_iUnion, exists_prop, List.mem_filter,
              Bool.not_eq_true', decide_eq_false_iff_not] at hmem
            obtain ⟨τ, ⟨hτ, hnsub⟩, hm_hull⟩ := hmem
            exact hnsub ((hEdgeConf τ₀ hτ₀ u (hsub₀ (by simp)) w (hsub₀ (by simp))
              hwu.symm τ hτ).mp hm_hull)
          obtain ⟨δ, hδ_pos, ⟨hp_sq, hp_not⟩, ⟨hm_sq, hm_not⟩⟩ :=
            (hSegBdry (qPos u) (qPos w) hqu_sq hqw_sq hquw_ne).2.1 hNotSub
              K_not (hClosedList _) hm_notK
          set v := qPos w - qPos u
          have hv_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
            by_contra hle
            have hv1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
            have hv2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
            apply hquw_ne
            ext
            · dsimp only [v] at hv1; change (qPos w).1 - (qPos u).1 = 0 at hv1; linarith
            · dsimp only [v] at hv2; change (qPos w).2 - (qPos u).2 = 0 at hv2; linarith
          constructor
          · rw [hSqTri.2.2] at hp_sq
            obtain ⟨_, hmem_map, hp_hull⟩ := hp_sq
            obtain ⟨τ_p, hτ_p, rfl⟩ := List.mem_map.mp hmem_map
            have hsub_p : ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_p := by
              by_contra hns
              apply hp_not
              simp only [K_not, Set.mem_iUnion, exists_prop, List.mem_filter,
                Bool.not_eq_true', decide_eq_false_iff_not]
              exact ⟨τ_p, ⟨hτ_p, hns⟩, hp_hull⟩
            obtain ⟨z_p, hz_D, hzu, _, hfin_p⟩ :=
              hThirdVert τ_p hτ_p u (hsub_p (by simp)) w (hsub_p (by simp)) hwu.symm
            rw [hHullOfFinsetEq τ_p u w z_p hfin_p, hTriHull3_iff] at hp_hull
            obtain ⟨α, β, γ, _, _, hγ, hsum, hp_eq⟩ := hp_hull
            have hDetId : γ * det2D v (qPos z_p - qPos u) = δ * (v.1 ^ 2 + v.2 ^ 2) := by
              have hα_sub : α = 1 - β - γ := by linarith
              rw [hα_sub] at hp_eq
              have h1 := congrArg Prod.fst hp_eq
              have h2 := congrArg Prod.snd hp_eq
              simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul,
                Prod.snd_add, Prod.smul_snd] at h1 h2
              dsimp only [det2D, v]
              simp only [Prod.fst_sub, Prod.snd_sub]
              have he1 : γ * ((qPos z_p).1 - (qPos u).1) =
                  (1 / 2 - β) * ((qPos w).1 - (qPos u).1) -
                    δ * ((qPos w).2 - (qPos u).2) := by
                calc
                  γ * ((qPos z_p).1 - (qPos u).1) =
                    ((1 - β - γ) * (qPos u).1 + β * (qPos w).1 + γ * (qPos z_p).1) -
                      ((qPos u).1 + β * ((qPos w).1 - (qPos u).1)) := by ring
                  _ = ((1 / 2) * (qPos u).1 + (1 / 2) * (qPos w).1 +
                        δ * (-((qPos w).2 - (qPos u).2))) -
                      ((qPos u).1 + β * ((qPos w).1 - (qPos u).1)) := by
                        rw [← h1]; dsimp only [v]; simp
                  _ = (1 / 2 - β) * ((qPos w).1 - (qPos u).1) -
                        δ * ((qPos w).2 - (qPos u).2) := by ring
              have he2 : γ * ((qPos z_p).2 - (qPos u).2) =
                  (1 / 2 - β) * ((qPos w).2 - (qPos u).2) +
                    δ * ((qPos w).1 - (qPos u).1) := by
                calc
                  γ * ((qPos z_p).2 - (qPos u).2) =
                    ((1 - β - γ) * (qPos u).2 + β * (qPos w).2 + γ * (qPos z_p).2) -
                      ((qPos u).2 + β * ((qPos w).2 - (qPos u).2)) := by ring
                  _ = ((1 / 2) * (qPos u).2 + (1 / 2) * (qPos w).2 +
                        δ * ((qPos w).1 - (qPos u).1)) -
                      ((qPos u).2 + β * ((qPos w).2 - (qPos u).2)) := by
                        rw [← h2]; dsimp only [v]; simp
                  _ = (1 / 2 - β) * ((qPos w).2 - (qPos u).2) +
                        δ * ((qPos w).1 - (qPos u).1) := by ring
              calc
                γ * (((qPos w).1 - (qPos u).1) * ((qPos z_p).2 - (qPos u).2) -
                    ((qPos w).2 - (qPos u).2) * ((qPos z_p).1 - (qPos u).1))
                  = ((qPos w).1 - (qPos u).1) * (γ * ((qPos z_p).2 - (qPos u).2)) -
                    ((qPos w).2 - (qPos u).2) * (γ * ((qPos z_p).1 - (qPos u).1)) := by ring
                _ = ((qPos w).1 - (qPos u).1) *
                      ((1 / 2 - β) * ((qPos w).2 - (qPos u).2) + δ * ((qPos w).1 - (qPos u).1)) -
                    ((qPos w).2 - (qPos u).2) *
                      ((1 / 2 - β) * ((qPos w).1 - (qPos u).1) - δ * ((qPos w).2 - (qPos u).2)) := by
                      rw [he1, he2]
                _ = δ * (((qPos w).1 - (qPos u).1) ^ 2 + ((qPos w).2 - (qPos u).2) ^ 2) := by ring
            have hdet_pos : 0 < det2D v (qPos z_p - qPos u) := by
              have hprod_pos : 0 < γ * det2D v (qPos z_p - qPos u) := by
                rw [hDetId]; exact mul_pos hδ_pos hv_pos
              rcases eq_or_lt_of_le hγ with rfl | hγ_pos
              · simp at hprod_pos
              · exact (mul_pos_iff_of_pos_left hγ_pos).mp hprod_pos
            have hz_sub_p : ({u, z_p} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_p := by
              rw [hfin_p]
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              rcases hx with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
            have hz_W : z_p ∈ W_u := hMemWu_iff.mpr ⟨hz_D, hzu, τ_p, hτ_p, hz_sub_p⟩
            exact ⟨z_p, hw, hz_W, hdet_pos, τ_p, hτ_p, hfin_p⟩
          · rw [hSqTri.2.2] at hm_sq
            obtain ⟨_, hmem_map, hm_hull⟩ := hm_sq
            obtain ⟨τ_m, hτ_m, rfl⟩ := List.mem_map.mp hmem_map
            have hsub_m : ({u, w} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_m := by
              by_contra hns
              apply hm_not
              simp only [K_not, Set.mem_iUnion, exists_prop, List.mem_filter,
                Bool.not_eq_true', decide_eq_false_iff_not]
              exact ⟨τ_m, ⟨hτ_m, hns⟩, hm_hull⟩
            obtain ⟨z_m, hz_D, hzu, _, hfin_m⟩ :=
              hThirdVert τ_m hτ_m u (hsub_m (by simp)) w (hsub_m (by simp)) hwu.symm
            rw [hHullOfFinsetEq τ_m u w z_m hfin_m, hTriHull3_iff] at hm_hull
            obtain ⟨α, β, γ, _, _, hγ, hsum, hm_eq⟩ := hm_hull
            have hDetId : γ * det2D (qPos z_m - qPos u) v = δ * (v.1 ^ 2 + v.2 ^ 2) := by
              have hα_sub : α = 1 - β - γ := by linarith
              rw [hα_sub] at hm_eq
              have h1 := congrArg Prod.fst hm_eq
              have h2 := congrArg Prod.snd hm_eq
              simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
                Prod.snd_sub, Prod.snd_add, Prod.smul_snd] at h1 h2
              dsimp only [det2D, v]
              simp only [Prod.fst_sub, Prod.snd_sub]
              have he1 : γ * ((qPos z_m).1 - (qPos u).1) =
                  (1 / 2 - β) * ((qPos w).1 - (qPos u).1) +
                    δ * ((qPos w).2 - (qPos u).2) := by
                calc
                  γ * ((qPos z_m).1 - (qPos u).1) =
                    ((1 - β - γ) * (qPos u).1 + β * (qPos w).1 + γ * (qPos z_m).1) -
                      ((qPos u).1 + β * ((qPos w).1 - (qPos u).1)) := by ring
                  _ = ((1 / 2) * (qPos u).1 + (1 / 2) * (qPos w).1 -
                        δ * (-((qPos w).2 - (qPos u).2))) -
                      ((qPos u).1 + β * ((qPos w).1 - (qPos u).1)) := by
                        rw [← h1]; dsimp only [v]; simp
                  _ = (1 / 2 - β) * ((qPos w).1 - (qPos u).1) +
                        δ * ((qPos w).2 - (qPos u).2) := by ring
              have he2 : γ * ((qPos z_m).2 - (qPos u).2) =
                  (1 / 2 - β) * ((qPos w).2 - (qPos u).2) -
                    δ * ((qPos w).1 - (qPos u).1) := by
                calc
                  γ * ((qPos z_m).2 - (qPos u).2) =
                    ((1 - β - γ) * (qPos u).2 + β * (qPos w).2 + γ * (qPos z_m).2) -
                      ((qPos u).2 + β * ((qPos w).2 - (qPos u).2)) := by ring
                  _ = ((1 / 2) * (qPos u).2 + (1 / 2) * (qPos w).2 -
                        δ * ((qPos w).1 - (qPos u).1)) -
                      ((qPos u).2 + β * ((qPos w).2 - (qPos u).2)) := by
                        rw [← h2]; dsimp only [v]; simp
                  _ = (1 / 2 - β) * ((qPos w).2 - (qPos u).2) -
                        δ * ((qPos w).1 - (qPos u).1) := by ring
              calc
                γ * (((qPos z_m).1 - (qPos u).1) * ((qPos w).2 - (qPos u).2) -
                    ((qPos z_m).2 - (qPos u).2) * ((qPos w).1 - (qPos u).1))
                  = (γ * ((qPos z_m).1 - (qPos u).1)) * ((qPos w).2 - (qPos u).2) -
                    (γ * ((qPos z_m).2 - (qPos u).2)) * ((qPos w).1 - (qPos u).1) := by ring
                _ = ((1 / 2 - β) * ((qPos w).1 - (qPos u).1) + δ * ((qPos w).2 - (qPos u).2)) *
                      ((qPos w).2 - (qPos u).2) -
                    ((1 / 2 - β) * ((qPos w).2 - (qPos u).2) - δ * ((qPos w).1 - (qPos u).1)) *
                      ((qPos w).1 - (qPos u).1) := by rw [he1, he2]
                _ = δ * (((qPos w).1 - (qPos u).1) ^ 2 + ((qPos w).2 - (qPos u).2) ^ 2) := by ring
            have hdet_pos : 0 < det2D (qPos z_m - qPos u) v := by
              have hprod_pos : 0 < γ * det2D (qPos z_m - qPos u) v := by
                rw [hDetId]; exact mul_pos hδ_pos hv_pos
              rcases eq_or_lt_of_le hγ with rfl | hγ_pos
              · simp at hprod_pos
              · exact (mul_pos_iff_of_pos_left hγ_pos).mp hprod_pos
            have hz_sub_m : ({u, z_m} : Finset (Fin K₁.n)) ⊆ dTriFinset τ_m := by
              rw [hfin_m]
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              rcases hx with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr rfl)
            have hz_W : z_m ∈ W_u := hMemWu_iff.mpr ⟨hz_D, hzu, τ_m, hτ_m, hz_sub_m⟩
            have hfin_m' : dTriFinset τ_m = {u, z_m, w} := by
              rw [hfin_m]; ext x; simp; tauto
            exact ⟨z_m, hz_W, hw, hdet_pos, τ_m, hτ_m, hfin_m'⟩

      have hDigraph := hDigraphDecomp W_u SpokeStep hWu_ne
        (fun _ _ h => ⟨h.1, h.2.1⟩) hStepIrrefl hStepAsymm hStepOutUniq hStepInUniq hConnWu
      have hqu_sq := (hVertConf u hu).1
      have hMaxLe1 : max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := max_le hqu_sq.1 hqu_sq.2
      rcases lt_or_eq_of_le hMaxLe1 with hMaxLt | hMaxEq
      · have hAllInt : ∀ w ∈ W_u, (∃ y, SpokeStep w y) ∧ (∃ x, SpokeStep x w) := by
          intro w hw
          refine (hSpokeDichot w hw).mpr ?_
          intro hSub
          obtain ⟨hw_D, hwu, _⟩ := hMemWu_iff.mp hw
          have hquw_ne : qPos u ≠ qPos w := fun h => hwu (hInjQ hw_D hu h.symm)
          have hEq1 := ((hSegBdry (qPos u) (qPos w) hqu_sq (hVertConf w hw_D).1 hquw_ne).2.2 hSub).1
          linarith
        obtain ⟨zs, hzs_nodup, hzs_len3, hzs_mem, hzs_cyc, hzs_exh⟩ := hDigraph.1 hAllInt
        refine ⟨zs, fun _ => ⟨hzs_nodup, ?_, ?_, ?_, fun hEq => absurd hEq (ne_of_lt hMaxLt)⟩⟩
        · intro hu_zs
          exact (hMemWu_iff.mp ((hzs_mem u).mp hu_zs)).2.1 rfl
        · intro w hw_zs
          exact (hMemWu_iff.mp ((hzs_mem w).mp hw_zs)).1
        · refine fun _ => ⟨hzs_len3, ?_, ?_, ?_⟩
          · intro w hw_D hwu
            rw [hzs_mem, hMemWu_iff]
            exact ⟨fun h => h.2.2, fun hex => ⟨hw_D, hwu, hex⟩⟩
          · intro k
            have hs := hzs_cyc k
            exact ⟨hs.2.2.1, hs.2.2.2⟩
          · intro τ hτ huτ
            obtain ⟨w₁, w₂, hs, hfin⟩ := hTriToStep τ hτ huτ
            obtain ⟨k, rfl, rfl⟩ := hzs_exh w₁ w₂ hs
            exact ⟨k, hfin⟩
      · obtain ⟨p_star, ⟨hp_sq, hp_not_away⟩, hp_ne, hRay⟩ :=
          hOutRay (qPos u) hqu_sq hMaxEq K_away hClosed_away hqu_not_away
        rw [hSqTri.2.2] at hp_sq
        obtain ⟨_, hmem_map, hp_hull⟩ := hp_sq
        obtain ⟨τ_s, hτ_s, rfl⟩ := List.mem_map.mp hmem_map
        have hu_τs : u ∈ dTriFinset τ_s := by
          by_contra hnu
          apply hp_not_away
          simp only [K_away, Set.mem_iUnion, exists_prop, List.mem_filter,
            Bool.not_eq_true', decide_eq_false_iff_not]
          exact ⟨τ_s, ⟨hτ_s, hnu⟩, hp_hull⟩
        obtain ⟨w₁, w₂, hs_12, hfin_s⟩ := hTriToStep τ_s hτ_s hu_τs
        rw [hHullOfFinsetEq τ_s u w₁ w₂ hfin_s, hTriHull3_iff] at hp_hull
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hp_bary⟩ := hp_hull
        have hw₁_D := (hMemWu_iff.mp hs_12.1).1
        have hw₂_D := (hMemWu_iff.mp hs_12.2.1).1
        have hSeg_w₁ : segment ℝ (qPos u) (qPos w₁) ⊆ sqBdry :=
          (hRay (qPos w₁) (qPos w₂) (hVertConf w₁ hw₁_D).1 (hVertConf w₂ hw₂_D).1
            hs_12.2.2.1 α β γ hα hβ hγ hsum hp_bary).2.2
        have hw₁_noIn : ¬ (∃ x, SpokeStep x w₁) := by
          intro hIn
          exact (hSpokeDichot w₁ hs_12.1).mp ⟨⟨w₂, hs_12⟩, hIn⟩ hSeg_w₁
        obtain ⟨zs, hzs_nodup, hzs_len2, hzs_mem, hzs_consec, hzs_exh, hzs_end⟩ :=
          hDigraph.2 ⟨w₁, hs_12.1, ⟨w₂, hs_12⟩, hw₁_noIn⟩
        refine ⟨zs, fun _ => ⟨hzs_nodup, ?_, ?_, fun hLt => absurd hMaxEq (ne_of_lt hLt), ?_⟩⟩
        · intro hu_zs
          exact (hMemWu_iff.mp ((hzs_mem u).mp hu_zs)).2.1 rfl
        · intro w hw_zs
          exact (hMemWu_iff.mp ((hzs_mem w).mp hw_zs)).1
        · refine fun _ => ⟨hzs_len2, ?_, ?_, ?_, ?_⟩
          · intro w hw_D hwu
            rw [hzs_mem, hMemWu_iff]
            exact ⟨fun h => h.2.2, fun hex => ⟨hw_D, hwu, hex⟩⟩
          · intro k hk
            have hs := hzs_consec k hk
            exact ⟨hs.2.2.1, hs.2.2.2⟩
          · intro k
            let w_k := zs[k.val]'k.isLt
            have hwk_W : w_k ∈ W_u := (hzs_mem w_k).mp (List.getElem_mem k.isLt)
            obtain ⟨hwk_D, hwku, hwk_ex⟩ := hMemWu_iff.mp hwk_W
            have h1 := hEdgeProp u hu w_k hwk_D hwku.symm hwk_ex
            have h2 := hSpokeDichot w_k hwk_W
            have h3 := hzs_end k
            change (∃ f, K₁.isBdryFace f ∧ ({u, w_k} : Finset (Fin K₁.n)) ⊆ f) ↔
              (k.val = 0 ∨ k.val + 1 = zs.length)
            rw [h1]
            constructor
            · intro hSub
              have hNotBoth : ¬ ((∃ y, SpokeStep w_k y) ∧ (∃ x, SpokeStep x w_k)) :=
                fun hB => h2.mp hB hSub
              have hNotAnd : ¬ (k.val ≠ 0 ∧ k.val + 1 ≠ zs.length) :=
                mt h3.mpr hNotBoth
              omega
            · intro hOr
              by_contra hNotSub
              have hAnd : k.val ≠ 0 ∧ k.val + 1 ≠ zs.length :=
                h3.mp (h2.mpr hNotSub)
              omega
          · intro τ hτ huτ
            obtain ⟨w_a, w_b, hs, hfin⟩ := hTriToStep τ hτ huτ
            obtain ⟨k, hk, rfl, rfl⟩ := hzs_exh w_a w_b hs
            exact ⟨k, hk, hfin⟩
    · exact ⟨[], fun h => absurd h hu⟩

  choose dStarVerts hdStar using hExFanAll
  refine ⟨hTriUniq, dStarVerts, ?_, ?_⟩
  · intro u hu
    obtain ⟨h1, h2, h3, hLt, hEq⟩ := hdStar u hu
    exact ⟨h1, h2, h3,
      fun h => ⟨(hLt h).1, (hLt h).2.1, (hLt h).2.2.1⟩,
      fun h => ⟨(hEq h).1, (hEq h).2.1, (hEq h).2.2.1, (hEq h).2.2.2.1⟩⟩
  · intro u hu
    obtain ⟨_, _, _, hLt, hEq⟩ := hdStar u hu
    exact ⟨fun h => (hLt h).2.2.2, fun h => (hEq h).2.2.2.2⟩


theorem disk_seed_tets_and_edge_sector_coherence : ∀ (O_B : Set R3) (K K₁ : CombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
      IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      (∀ τ ∈ dTris, ∀ b : Bool, ∃! t₁, IsDiskSeedTet K₁ DVerts τ b t₁) ∧
      (∀ τ ∈ dTris, ∀ t₁ ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t₁ →
        IsDiskSeedTet K₁ DVerts τ true t₁ ∨ IsDiskSeedTet K₁ DVerts τ false t₁) ∧
      (∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris, ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
        ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₁ →
        ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₂ →
        ∀ b : Bool, ∀ t₁ t₂,
          IsDiskSeedTet K₁ DVerts τ₁ b t₁ →
          IsDiskSeedTet K₁ DVerts τ₂ b t₂ →
          Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t₁ t₂) ∧
      (∀ t ∈ K₁.tets, ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
        u ∈ tetFinset t → v ∈ tetFinset t →
        ∃ τ ∈ dTris, ∃ b : Bool, ∃ t_seed,
          ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ ∧
          IsDiskSeedTet K₁ DVerts τ b t_seed ∧
          Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_seed t ∧
          Relation.ReflTransGen (NonDiskDualStep K₁ DVerts v) t_seed t) ∧
      (∀ u ∈ DVerts, ∀ t ∈ K₁.tets, u ∈ tetFinset t →
        ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ b : Bool, ∃ t_seed,
          IsDiskSeedTet K₁ DVerts τ b t_seed ∧
          Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_seed t) :=
by
  have hS1 : ∀ (n : ℕ) (t : Fin n × Fin n × Fin n × Fin n),
      (tetFinset t).card = 4 →
      (∀ a b c : Fin n, zhTetHasOrientedFace t a b c = zhTetHasOrientedFace t b c a) ∧
      (∀ a b c : Fin n, zhTetHasOrientedFace t a b c = true →
        a ∈ tetFinset t ∧ b ∈ tetFinset t ∧ c ∈ tetFinset t ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      (∀ a ∈ tetFinset t, ∀ b ∈ tetFinset t, ∀ c ∈ tetFinset t, ∀ w ∈ tetFinset t,
        a ≠ b → a ≠ c → a ≠ w → b ≠ c → b ≠ w → c ≠ w →
        (zhTetHasOrientedFace t a c b = true ∧ zhTetHasOrientedFace t a b c = false ∧
          ∀ P : Fin n → R3,
            det3Vec (P b - P a) (P c - P a) (P w - P a) =
              det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1)) ∨
        (zhTetHasOrientedFace t a c b = false ∧ zhTetHasOrientedFace t a b c = true ∧
          ∀ P : Fin n → R3,
            det3Vec (P b - P a) (P c - P a) (P w - P a) =
              - det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1))) ∧
      (∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t, ∀ x ∈ tetFinset t, ∀ y ∈ tetFinset t,
        u ≠ v → u ≠ x → u ≠ y → v ≠ x → v ≠ y → x ≠ y →
        zhTetHasOrientedFace t u x v = zhTetHasOrientedFace t u v y) := by
    have hEvenCyc : ∀ {α : Type} [DecidableEq α] (x y z a b c : α),
        zhEvenCycle3 x y z a b c = zhEvenCycle3 x y z b c a := by
      intro α _ x y z a b c
      unfold zhEvenCycle3
      exact decide_eq_decide.mpr (by tauto)
    let t4 : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (0, 1, 2, 3)
    let inv4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ := fun i j k l =>
      (if j < i then 1 else 0) + (if k < i then 1 else 0) + (if l < i then 1 else 0) +
      (if k < j then 1 else 0) + (if l < j then 1 else 0) + (if l < k then 1 else 0)
    have ht4_021 : zhTetHasOrientedFace t4 0 2 1 = true := by decide
    have ht4_props : ∀ i j k l : Fin 4,
        i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        zhTetHasOrientedFace t4 i j k = !zhTetHasOrientedFace t4 i k j ∧
        zhTetHasOrientedFace t4 i k j = zhTetHasOrientedFace t4 i j l ∧
        zhTetHasOrientedFace t4 j k i = !zhTetHasOrientedFace t4 i k j ∧
        zhTetHasOrientedFace t4 i l j = !zhTetHasOrientedFace t4 i k j := by decide
    have hInvStep : ∀ i j k l : Fin 4,
        i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3) ∨
        (j < i ∧ inv4 j i k l < inv4 i j k l) ∨
        (k < j ∧ inv4 i k j l < inv4 i j k l) ∨
        (l < k ∧ inv4 i j l k < inv4 i j k l) := by decide
    let F3 : R3 → R3 → R3 → R3 → ℝ := fun A B C D => det3Vec (B - A) (C - A) (D - A)
    have hSwap12 : ∀ A B C D : R3, F3 B A C D = - F3 A B C D := by
      intro A B C D; dsimp [F3, det3Vec]; simp; ring
    have hSwap23 : ∀ A B C D : R3, F3 A C B D = - F3 A B C D := by
      intro A B C D; dsimp [F3, det3Vec]; ring
    have hSwap34 : ∀ A B C D : R3, F3 A B D C = - F3 A B C D := by
      intro A B C D; dsimp [F3, det3Vec]; ring
    have hDetSign4 : ∀ (m : ℕ) (i j k l : Fin 4),
        inv4 i j k l = m →
        i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        ∀ Q : Fin 4 → R3,
          F3 (Q i) (Q j) (Q k) (Q l) =
            (if zhTetHasOrientedFace t4 i k j then (1 : ℝ) else -1) *
              F3 (Q 0) (Q 1) (Q 2) (Q 3) := by
      intro m
      refine Nat.strongRecOn m ?_
      intro m ih i j k l hm hij hik hil hjk hjl hkl Q
      rcases hInvStep i j k l hij hik hil hjk hjl hkl with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨_, hlt⟩ | ⟨_, hlt⟩ | ⟨_, hlt⟩
      · simp [ht4_021]
      · rw [hm] at hlt
        have hrec := ih _ hlt j i k l rfl hij.symm hjk hjl hik hil hkl Q
        have hfl := (ht4_props i j k l hij hik hil hjk hjl hkl).2.2.1
        rw [hSwap12, hfl] at hrec
        cases hb : zhTetHasOrientedFace t4 i k j <;> simp [hb] at hrec ⊢ <;> linarith
      · rw [hm] at hlt
        have hrec := ih _ hlt i k j l rfl hik hij hil hjk.symm hkl hjl Q
        have hfl := (ht4_props i j k l hij hik hil hjk hjl hkl).1
        rw [hSwap23, hfl] at hrec
        cases hb : zhTetHasOrientedFace t4 i k j <;> simp [hb] at hrec ⊢ <;> linarith
      · rw [hm] at hlt
        have hrec := ih _ hlt i j l k rfl hij hil hik hjl hjk hkl.symm Q
        have hfl := (ht4_props i j k l hij hik hil hjk hjl hkl).2.2.2
        rw [hSwap34, hfl] at hrec
        cases hb : zhTetHasOrientedFace t4 i k j <;> simp [hb] at hrec ⊢ <;> linarith
    intro n t hcard
    have ht0_not : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
      intro hmem
      have heq : tetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        simpa [tetFinset] using Finset.insert_eq_of_mem hmem
      rw [heq] at hcard
      have hc0 := Finset.card_insert_le t.2.1 ({t.2.2.1, t.2.2.2} : Finset (Fin n))
      have hc1 := Finset.card_insert_le t.2.2.1 ({t.2.2.2} : Finset (Fin n))
      have hc2 : ({t.2.2.2} : Finset (Fin n)).card = 1 := Finset.card_singleton _
      omega
    have hcard3 : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)).card = 3 := by
      have hc : (tetFinset t).card = ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)).card + 1 :=
        Finset.card_insert_of_notMem ht0_not
      omega
    have ht1_not : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
      intro hmem
      have heq : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)) = {t.2.2.1, t.2.2.2} :=
        Finset.insert_eq_of_mem hmem
      rw [heq] at hcard3
      have hc1 := Finset.card_insert_le t.2.2.1 ({t.2.2.2} : Finset (Fin n))
      have hc2 : ({t.2.2.2} : Finset (Fin n)).card = 1 := Finset.card_singleton _
      omega
    have hcard2 : ({t.2.2.1, t.2.2.2} : Finset (Fin n)).card = 2 := by
      have hc : ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)).card =
          ({t.2.2.1, t.2.2.2} : Finset (Fin n)).card + 1 :=
        Finset.card_insert_of_notMem ht1_not
      omega
    have h01 : t.1 ≠ t.2.1 := fun h => ht0_not (by simp [h])
    have h02 : t.1 ≠ t.2.2.1 := fun h => ht0_not (by simp [h])
    have h03 : t.1 ≠ t.2.2.2 := fun h => ht0_not (by simp [h])
    have h12 : t.2.1 ≠ t.2.2.1 := fun h => ht1_not (by simp [h])
    have h13 : t.2.1 ≠ t.2.2.2 := fun h => ht1_not (by simp [h])
    have h23 : t.2.2.1 ≠ t.2.2.2 := by
      intro h; simp [h] at hcard2
    let vt : Fin 4 → Fin n := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
    have hvt_inj : Function.Injective vt := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;>
        simp [vt, h01, h01.symm, h02, h02.symm, h03, h03.symm,
              h12, h12.symm, h13, h13.symm, h23, h23.symm] at hpq ⊢
    have hvt_surj : ∀ z ∈ tetFinset t, ∃ r : Fin 4, vt r = z := by
      intro z hz
      simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    have hEvenPull : ∀ i j k x y z : Fin 4,
        zhEvenCycle3 (vt x) (vt y) (vt z) (vt i) (vt j) (vt k) =
          zhEvenCycle3 x y z i j k := by
      intro i j k x y z
      unfold zhEvenCycle3
      exact decide_eq_decide.mpr (by simp [hvt_inj.eq_iff])
    have hFacePull : ∀ i j k : Fin 4,
        zhTetHasOrientedFace t (vt i) (vt j) (vt k) =
          zhTetHasOrientedFace t4 i j k := by
      intro i j k
      change (zhEvenCycle3 (vt 1) (vt 2) (vt 3) (vt i) (vt j) (vt k) ||
              zhEvenCycle3 (vt 0) (vt 3) (vt 2) (vt i) (vt j) (vt k) ||
              zhEvenCycle3 (vt 0) (vt 1) (vt 3) (vt i) (vt j) (vt k) ||
              zhEvenCycle3 (vt 0) (vt 2) (vt 1) (vt i) (vt j) (vt k)) =
             zhTetHasOrientedFace t4 i j k
      rw [hEvenPull, hEvenPull, hEvenPull, hEvenPull]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b c
      unfold zhTetHasOrientedFace
      rw [hEvenCyc t.2.1, hEvenCyc t.1 t.2.2.2, hEvenCyc t.1 t.2.1, hEvenCyc t.1 t.2.2.1]
    · intro a b c hface
      have hSubEven : ∀ x y z : Fin n,
          x ∈ tetFinset t → y ∈ tetFinset t → z ∈ tetFinset t →
          x ≠ y → x ≠ z → y ≠ z →
          zhEvenCycle3 x y z a b c = true →
          a ∈ tetFinset t ∧ b ∈ tetFinset t ∧ c ∈ tetFinset t ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        intro x y z hx hy hz hxy hxz hyz hev
        unfold zhEvenCycle3 at hev
        rw [decide_eq_true_eq] at hev
        rcases hev with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨hx, hy, hz, hxy, hxz, hyz⟩
        · exact ⟨hy, hz, hx, hyz, hxy.symm, hxz.symm⟩
        · exact ⟨hz, hx, hy, hxz.symm, hyz.symm, hxy⟩
      unfold zhTetHasOrientedFace at hface
      simp only [Bool.or_eq_true] at hface
      rcases hface with ((h1 | h2) | h3) | h4
      · exact hSubEven t.2.1 t.2.2.1 t.2.2.2 (by simp [tetFinset]) (by simp [tetFinset])
          (by simp [tetFinset]) h12 h13 h23 h1
      · exact hSubEven t.1 t.2.2.2 t.2.2.1 (by simp [tetFinset]) (by simp [tetFinset])
          (by simp [tetFinset]) h03 h02 h23.symm h2
      · exact hSubEven t.1 t.2.1 t.2.2.2 (by simp [tetFinset]) (by simp [tetFinset])
          (by simp [tetFinset]) h01 h03 h13 h3
      · exact hSubEven t.1 t.2.2.1 t.2.1 (by simp [tetFinset]) (by simp [tetFinset])
          (by simp [tetFinset]) h02 h01 h12.symm h4
    · intro a ha b hb c hc w hw hab hac haw hbc hbw hcw
      obtain ⟨i, rfl⟩ := hvt_surj a ha
      obtain ⟨j, rfl⟩ := hvt_surj b hb
      obtain ⟨k, rfl⟩ := hvt_surj c hc
      obtain ⟨l, rfl⟩ := hvt_surj w hw
      have hij : i ≠ j := fun h => hab (congrArg vt h)
      have hik : i ≠ k := fun h => hac (congrArg vt h)
      have hil : i ≠ l := fun h => haw (congrArg vt h)
      have hjk : j ≠ k := fun h => hbc (congrArg vt h)
      have hjl : j ≠ l := fun h => hbw (congrArg vt h)
      have hkl : k ≠ l := fun h => hcw (congrArg vt h)
      rw [hFacePull i k j, hFacePull i j k]
      have hnot := (ht4_props i j k l hij hik hil hjk hjl hkl).1
      cases hval : zhTetHasOrientedFace t4 i k j
      · right
        rw [hval] at hnot
        refine ⟨rfl, hnot, fun P => ?_⟩
        have hd := hDetSign4 _ i j k l rfl hij hik hil hjk hjl hkl (fun r => P (vt r))
        rw [hval] at hd
        simpa [F3, vt] using hd
      · left
        rw [hval] at hnot
        refine ⟨rfl, hnot, fun P => ?_⟩
        have hd := hDetSign4 _ i j k l rfl hij hik hil hjk hjl hkl (fun r => P (vt r))
        rw [hval] at hd
        simpa [F3, vt] using hd
    · intro u hu v hv x hx y hy huv hux huy hvx hvy hxy
      obtain ⟨i, rfl⟩ := hvt_surj u hu
      obtain ⟨j, rfl⟩ := hvt_surj v hv
      obtain ⟨k, rfl⟩ := hvt_surj x hx
      obtain ⟨l, rfl⟩ := hvt_surj y hy
      have hij : i ≠ j := fun h => huv (congrArg vt h)
      have hik : i ≠ k := fun h => hux (congrArg vt h)
      have hil : i ≠ l := fun h => huy (congrArg vt h)
      have hjk : j ≠ k := fun h => hvx (congrArg vt h)
      have hjl : j ≠ l := fun h => hvy (congrArg vt h)
      have hkl : k ≠ l := fun h => hxy (congrArg vt h)
      rw [hFacePull i k j, hFacePull i j l]
      exact (ht4_props i j k l hij hik hil hjk hjl hkl).2.1

  have hS2 : ∀ (K₁ : CombMan3),
      (∀ t ∈ K₁.tets,
        0 < det3Vec (K₁.pos t.2.1 - K₁.pos t.1)
          (K₁.pos t.2.2.1 - K₁.pos t.1) (K₁.pos t.2.2.2 - K₁.pos t.1)) →
      (∀ u : Fin K₁.n, Set.InjOn K₁.geomMap (K₁.closedStar u)) →
      (∀ t ∈ K₁.tets, (tetFinset t).card = 4) ∧
      (∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, ∀ a b c w₁ w₂ : Fin K₁.n,
        a ≠ b → a ≠ c → b ≠ c →
        a ≠ w₁ → b ≠ w₁ → c ≠ w₁ →
        a ≠ w₂ → b ≠ w₂ → c ≠ w₂ →
        w₁ ≠ w₂ →
        ({a, b, c, w₁} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ →
        ({a, b, c, w₂} : Finset (Fin K₁.n)) ⊆ tetFinset t₂ →
        det3Vec (K₁.pos b - K₁.pos a) (K₁.pos c - K₁.pos a) (K₁.pos w₁ - K₁.pos a) ≠ 0 →
        det3Vec (K₁.pos b - K₁.pos a) (K₁.pos c - K₁.pos a) (K₁.pos w₂ - K₁.pos a) ≠ 0 →
        det3Vec (K₁.pos b - K₁.pos a) (K₁.pos c - K₁.pos a) (K₁.pos w₁ - K₁.pos a) *
          det3Vec (K₁.pos b - K₁.pos a) (K₁.pos c - K₁.pos a) (K₁.pos w₂ - K₁.pos a) < 0) := by
    intro K₁ hDetPos hStarInj
    refine ⟨?_, ?_⟩
    · intro t ht
      have hdet := hDetPos t ht
      have h12 : t.1 ≠ t.2.1 := by
        intro h; rw [h] at hdet; simp [det3Vec] at hdet
      have h13 : t.1 ≠ t.2.2.1 := by
        intro h; rw [h] at hdet; simp [det3Vec] at hdet
      have h14 : t.1 ≠ t.2.2.2 := by
        intro h; rw [h] at hdet; simp [det3Vec] at hdet
      have h23 : t.2.1 ≠ t.2.2.1 := by
        intro h; rw [h] at hdet
        have hz : det3Vec (K₁.pos t.2.2.1 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
            (K₁.pos t.2.2.2 - K₁.pos t.1) = 0 := by unfold det3Vec; ring
        linarith
      have h24 : t.2.1 ≠ t.2.2.2 := by
        intro h; rw [h] at hdet
        have hz : det3Vec (K₁.pos t.2.2.2 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
            (K₁.pos t.2.2.2 - K₁.pos t.1) = 0 := by unfold det3Vec; ring
        linarith
      have h34 : t.2.2.1 ≠ t.2.2.2 := by
        intro h; rw [h] at hdet
        have hz : det3Vec (K₁.pos t.2.1 - K₁.pos t.1) (K₁.pos t.2.2.2 - K₁.pos t.1)
            (K₁.pos t.2.2.2 - K₁.pos t.1) = 0 := by unfold det3Vec; ring
        linarith
      simp [tetFinset, h12, h13, h14, h23, h24, h34]
    · intro t₁ ht₁ t₂ ht₂ a b c w₁ w₂ hab hac hbc haw₁ hbw₁ hcw₁ haw₂ hbw₂ hcw₂ hw₁₂
        hsub₁ hsub₂ hD₁ hD₂
      let U : R3 := K₁.pos b - K₁.pos a
      let V : R3 := K₁.pos c - K₁.pos a
      let W₁ : R3 := K₁.pos w₁ - K₁.pos a
      let W₂ : R3 := K₁.pos w₂ - K₁.pos a
      let D₁ : ℝ := det3Vec U V W₁
      let D₂ : ℝ := det3Vec U V W₂
      change D₁ * D₂ < 0
      by_contra hNotLt
      have hProdPos : 0 < D₁ * D₂ :=
        lt_of_le_of_ne (not_lt.mp hNotLt) (mul_ne_zero hD₁ hD₂).symm
      let α : ℝ := det3Vec W₂ V W₁ / D₁
      let β : ℝ := det3Vec U W₂ W₁ / D₁
      let γ : ℝ := D₂ / D₁
      have hγ_pos : 0 < γ := by
        have hEq : γ = (D₁ * D₂) / (D₁ ^ 2) := by
          dsimp [γ]
          apply mul_right_cancel₀ (pow_ne_zero 2 hD₁)
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hD₁)]
          have : (D₂ / D₁) * D₁ ^ 2 = (D₂ / D₁ * D₁) * D₁ := by ring
          rw [this, div_mul_cancel₀ _ hD₁]; ring
        rw [hEq]
        exact div_pos hProdPos (sq_pos_of_ne_zero hD₁)
      have hCramer : α • U + β • V + γ • W₁ = W₂ := by
        ext i
        apply mul_right_cancel₀ hD₁
        have hcalc : (α * U i + β * V i + γ * W₁ i) * D₁ =
            (α * D₁) * U i + (β * D₁) * V i + (γ * D₁) * W₁ i := by ring
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hcalc]
        dsimp only [α, β, γ]
        rw [div_mul_cancel₀ _ hD₁, div_mul_cancel₀ _ hD₁, div_mul_cancel₀ _ hD₁]
        fin_cases i <;> (dsimp [D₁, D₂, U, V, W₁, W₂, det3Vec]; ring)
      let M : ℝ := 1 + |α| + |β| + γ
      have hM_pos : 0 < M := by
        dsimp [M]; linarith [abs_nonneg α, abs_nonneg β]
      let ε : ℝ := 1 / (12 * M)
      have hε_pos : 0 < ε := div_pos one_pos (by linarith)
      have hεM : ε * M = 1 / 12 := by
        dsimp [ε]; field_simp [ne_of_gt hM_pos]
      have hε_le : ε ≤ 1 / 12 := by
        have : ε * 1 ≤ ε * M := mul_le_mul_of_nonneg_left
          (by dsimp [M]; linarith [abs_nonneg α, abs_nonneg β]) (le_of_lt hε_pos)
        linarith
      have hεα : |ε * α| ≤ 1 / 12 := by
        rw [abs_mul, abs_of_pos hε_pos]
        have : ε * |α| ≤ ε * M := mul_le_mul_of_nonneg_left
          (by dsimp [M]; linarith [abs_nonneg β]) (le_of_lt hε_pos)
        linarith
      have hεβ : |ε * β| ≤ 1 / 12 := by
        rw [abs_mul, abs_of_pos hε_pos]
        have : ε * |β| ≤ ε * M := mul_le_mul_of_nonneg_left
          (by dsimp [M]; linarith [abs_nonneg α]) (le_of_lt hε_pos)
        linarith
      have hεγ_pos : 0 < ε * γ := mul_pos hε_pos hγ_pos
      have hεγ_le : ε * γ ≤ 1 / 12 := by
        have : ε * γ ≤ ε * M := mul_le_mul_of_nonneg_left
          (by dsimp [M]; linarith [abs_nonneg α, abs_nonneg β]) (le_of_lt hε_pos)
        linarith
      let cb : ℝ := 1 / 3 + ε * α
      let cc : ℝ := 1 / 3 + ε * β
      let cw₁ : ℝ := ε * γ
      let ca : ℝ := 1 - cb - cc - cw₁
      have hcb_nn : 0 ≤ cb := by dsimp [cb]; linarith [(abs_le.mp hεα).1]
      have hcc_nn : 0 ≤ cc := by dsimp [cc]; linarith [(abs_le.mp hεβ).1]
      have hcw₁_nn : 0 ≤ cw₁ := le_of_lt hεγ_pos
      have hca_nn : 0 ≤ ca := by
        dsimp [ca, cb, cc, cw₁]
        linarith [(abs_le.mp hεα).2, (abs_le.mp hεβ).2]
      let z₁ : Fin K₁.n → ℝ :=
        ca • Pi.single a 1 + cb • Pi.single b 1 + cc • Pi.single c 1 + cw₁ • Pi.single w₁ 1
      let z₂ : Fin K₁.n → ℝ :=
        (1 / 3 - ε) • Pi.single a 1 + (1 / 3 : ℝ) • Pi.single b 1 +
          (1 / 3 : ℝ) • Pi.single c 1 + ε • Pi.single w₂ 1
      have hSingle_nn : ∀ (x i : Fin K₁.n), (0 : ℝ) ≤ (Pi.single x (1 : ℝ) : Fin K₁.n → ℝ) i := by
        intro x i; by_cases h : i = x <;> simp [h]
      have hSingle_sum : ∀ x : Fin K₁.n, ∑ i : Fin K₁.n, (Pi.single x (1 : ℝ) : Fin K₁.n → ℝ) i = 1 :=
        fun x => Fintype.sum_pi_single' x (1 : ℝ)
      have hSingle_geom : ∀ x : Fin K₁.n, K₁.geomMap (Pi.single x 1) = K₁.pos x := by
        intro x
        unfold CombMan3.geomMap
        rw [Fintype.sum_eq_single x]
        · simp
        · intro i hix; simp [hix]
      have hGeomLin : ∀ (r₁ r₂ r₃ r₄ : ℝ) (x₁ x₂ x₃ x₄ : Fin K₁.n),
          K₁.geomMap (r₁ • Pi.single x₁ 1 + r₂ • Pi.single x₂ 1 +
            r₃ • Pi.single x₃ 1 + r₄ • Pi.single x₄ 1) =
          r₁ • K₁.pos x₁ + r₂ • K₁.pos x₂ + r₃ • K₁.pos x₃ + r₄ • K₁.pos x₄ := by
        intro r₁ r₂ r₃ r₄ x₁ x₂ x₃ x₄
        unfold CombMan3.geomMap
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
          Finset.sum_add_distrib, ← Finset.smul_sum]
        change r₁ • K₁.geomMap (Pi.single x₁ 1) + r₂ • K₁.geomMap (Pi.single x₂ 1) +
          r₃ • K₁.geomMap (Pi.single x₃ 1) + r₄ • K₁.geomMap (Pi.single x₄ 1) = _
        rw [hSingle_geom, hSingle_geom, hSingle_geom, hSingle_geom]
      have hInStar : ∀ (t₀ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)
          (r₁ r₂ r₃ r₄ : ℝ) (w₀ : Fin K₁.n),
          t₀ ∈ K₁.tets →
          0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ r₃ → 0 ≤ r₄ → r₁ + r₂ + r₃ + r₄ = 1 →
          ({a, b, c, w₀} : Finset (Fin K₁.n)) ⊆ tetFinset t₀ →
          (r₁ • Pi.single a 1 + r₂ • Pi.single b 1 +
            r₃ • Pi.single c 1 + r₄ • Pi.single w₀ 1) ∈ K₁.closedStar a := by
        intro t₀ r₁ r₂ r₃ r₄ w₀ ht₀ hr₁ hr₂ hr₃ hr₄ hrsum hsub₀
        refine ⟨t₀, ht₀, hsub₀ (by simp), ?_, ?_, ?_⟩
        · intro i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (add_nonneg (add_nonneg
            (mul_nonneg hr₁ (hSingle_nn a i)) (mul_nonneg hr₂ (hSingle_nn b i)))
            (mul_nonneg hr₃ (hSingle_nn c i))) (mul_nonneg hr₄ (hSingle_nn w₀ i))
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSingle_sum, mul_one]
          exact hrsum
        · intro i hi
          have hia : i ≠ a := fun h => hi (hsub₀ (by simp [h]))
          have hib : i ≠ b := fun h => hi (hsub₀ (by simp [h]))
          have hic : i ≠ c := fun h => hi (hsub₀ (by simp [h]))
          have hiw : i ≠ w₀ := fun h => hi (hsub₀ (by simp [h]))
          simp [hia, hib, hic, hiw]
      have hz₁_star : z₁ ∈ K₁.closedStar a :=
        hInStar t₁ ca cb cc cw₁ w₁ ht₁ hca_nn hcb_nn hcc_nn hcw₁_nn (by dsimp [ca]; ring) hsub₁
      have hz₂_star : z₂ ∈ K₁.closedStar a :=
        hInStar t₂ (1 / 3 - ε) (1 / 3) (1 / 3) ε w₂ ht₂ (by linarith) (by norm_num)
          (by norm_num) (le_of_lt hε_pos) (by ring) hsub₂
      have hGeomEq : K₁.geomMap z₁ = K₁.geomMap z₂ := by
        dsimp only [z₁, z₂]
        rw [hGeomLin, hGeomLin]
        have hLHS : ca • K₁.pos a + cb • K₁.pos b + cc • K₁.pos c + cw₁ • K₁.pos w₁ =
            K₁.pos a + (1 / 3 : ℝ) • U + (1 / 3 : ℝ) • V + ε • (α • U + β • V + γ • W₁) := by
          dsimp [ca, cb, cc, cw₁, U, V, W₁]; module
        have hRHS : (1 / 3 - ε) • K₁.pos a + (1 / 3 : ℝ) • K₁.pos b +
            (1 / 3 : ℝ) • K₁.pos c + ε • K₁.pos w₂ =
            K₁.pos a + (1 / 3 : ℝ) • U + (1 / 3 : ℝ) • V + ε • W₂ := by
          dsimp [U, V, W₂]; module
        rw [hLHS, hCramer, hRHS]
      have hzEq : z₁ = z₂ := hStarInj a hz₁_star hz₂_star hGeomEq
      have hw₁_eval := congrFun hzEq w₁
      dsimp only [z₁, z₂] at hw₁_eval
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hw₁₂, Pi.single_eq_of_ne haw₁.symm,
        Pi.single_eq_of_ne hbw₁.symm, Pi.single_eq_of_ne hcw₁.symm] at hw₁_eval
      dsimp [cw₁] at hw₁_eval
      linarith

  have hS3 : ∀ (n : ℕ) (DVerts : Finset (Fin n)) (qPos : Fin n → ℝ × ℝ)
      (dTris : List (Fin n × Fin n × Fin n)),
      IsSquareTri2 (dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))) →
      Set.InjOn qPos DVerts →
      (∀ u : Fin n, u ∈ DVerts ↔ ∃ τ ∈ dTris, u ∈ dTriFinset τ) →
      (∀ τ ∈ dTris, τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
        (dTriFinset τ).card = 3 ∧ dTriFinset τ ⊆ DVerts) ∧
      (∀ τ ∈ dTris, ∀ a ∈ dTriFinset τ, ∀ b ∈ dTriFinset τ, ∀ c ∈ dTriFinset τ,
        a ≠ b → a ≠ c → b ≠ c →
        ((0 < det2D (qPos b - qPos a) (qPos c - qPos a) ↔
          ((a, b, c) = τ ∨ (a, b, c) = (τ.2.1, τ.2.2, τ.1) ∨ (a, b, c) = (τ.2.2, τ.1, τ.2.1))) ∧
         (det2D (qPos b - qPos a) (qPos c - qPos a) < 0 ↔
          ((a, b, c) = (τ.1, τ.2.2, τ.2.1) ∨ (a, b, c) = (τ.2.2, τ.2.1, τ.1) ∨
           (a, b, c) = (τ.2.1, τ.1, τ.2.2))))) ∧
      (∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris, ∀ u ∈ DVerts, ∀ v ∈ DVerts, ∀ c₁ : Fin n, ∀ c₂ : Fin n,
        u ≠ v → c₁ ≠ c₂ →
        dTriFinset τ₁ = {u, v, c₁} → dTriFinset τ₂ = {u, v, c₂} →
        det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
          det2D (qPos v - qPos u) (qPos c₂ - qPos u) < 0 ∧
        ¬ (segment ℝ (qPos u) (qPos v) ⊆
          {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1}) ∧
        (∀ τ₃ ∈ dTris, ({u, v} : Finset (Fin n)) ⊆ dTriFinset τ₃ →
          dTriFinset τ₃ = dTriFinset τ₁ ∨ dTriFinset τ₃ = dTriFinset τ₂)) := by
    intro n DVerts qPos dTris hSq hInjQ hDVerts
    have hMemIdx : ∀ {α : Type} (l : List α) (x : α), x ∈ l →
        ∃ i : Fin l.length, l[i.val]'i.isLt = x := by
      intro α l x hx
      induction l with
      | nil => cases hx
      | cons hd tl ih =>
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨⟨0, by simp⟩, rfl⟩
        · obtain ⟨i, hi⟩ := ih htl
          exact ⟨⟨i.val + 1, by simp [i.isLt]⟩, hi⟩
    have hBasic : ∀ τ ∈ dTris, τ.1 ≠ τ.2.1 ∧ τ.1 ≠ τ.2.2 ∧ τ.2.1 ≠ τ.2.2 ∧
        (dTriFinset τ).card = 3 ∧ dTriFinset τ ⊆ DVerts := by
      intro τ hτ
      have hdet : 0 < det2D (qPos τ.2.1 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) :=
        hSq.1 _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
      have h12 : τ.1 ≠ τ.2.1 := by intro h; rw [h] at hdet; simp [det2D] at hdet
      have h13 : τ.1 ≠ τ.2.2 := by intro h; rw [h] at hdet; simp [det2D] at hdet
      have h23 : τ.2.1 ≠ τ.2.2 := by
        intro h; rw [h] at hdet
        have hz : det2D (qPos τ.2.2 - qPos τ.1) (qPos τ.2.2 - qPos τ.1) = 0 := by
          dsimp [det2D]; ring
        linarith
      refine ⟨h12, h13, h23, by simp [dTriFinset, h12, h13, h23], ?_⟩
      intro w hw
      exact (hDVerts w).mpr ⟨τ, hτ, hw⟩
    have hSign : ∀ τ ∈ dTris, ∀ a ∈ dTriFinset τ, ∀ b ∈ dTriFinset τ, ∀ c ∈ dTriFinset τ,
        a ≠ b → a ≠ c → b ≠ c →
        ((0 < det2D (qPos b - qPos a) (qPos c - qPos a) ↔
          ((a, b, c) = τ ∨ (a, b, c) = (τ.2.1, τ.2.2, τ.1) ∨ (a, b, c) = (τ.2.2, τ.1, τ.2.1))) ∧
         (det2D (qPos b - qPos a) (qPos c - qPos a) < 0 ↔
          ((a, b, c) = (τ.1, τ.2.2, τ.2.1) ∨ (a, b, c) = (τ.2.2, τ.2.1, τ.1) ∨
           (a, b, c) = (τ.2.1, τ.1, τ.2.2)))) := by
      rintro ⟨x, y, z⟩ hτ a ha b hb c hc hab hac hbc
      obtain ⟨h12, h13, h23, _, _⟩ := hBasic (x, y, z) hτ
      have hdet : 0 < det2D (qPos y - qPos x) (qPos z - qPos x) :=
        hSq.1 _ (List.mem_map.mpr ⟨(x, y, z), hτ, rfl⟩)
      dsimp only at h12 h13 h23 ⊢
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with ha | ha | ha <;> subst a <;>
        rcases hb with hb | hb | hb <;> subst b <;>
        rcases hc with hc | hc | hc <;> subst c
      · exact absurd rfl hab
      · exact absurd rfl hab
      · exact absurd rfl hab
      · exact absurd rfl hac
      · exact absurd rfl hbc
      · refine ⟨⟨fun _ => Or.inl rfl, fun _ => hdet⟩, ⟨fun h => by linarith, ?_⟩⟩
        rintro (h | h | h) <;> simp [Prod.ext_iff, h12, h12.symm, h13, h13.symm, h23, h23.symm] at h
      · exact absurd rfl hac
      · have heq : det2D (qPos z - qPos x) (qPos y - qPos x) =
            - det2D (qPos y - qPos x) (qPos z - qPos x) := by dsimp [det2D]; ring
        refine ⟨⟨fun h => by linarith, ?_⟩, ⟨fun _ => Or.inl rfl, fun _ => by linarith⟩⟩
        rintro (h | h | h) <;> simp [Prod.ext_iff, h12, h12.symm, h13, h13.symm, h23, h23.symm] at h
      · exact absurd rfl hbc
      · exact absurd rfl hbc
      · exact absurd rfl hac
      · have heq : det2D (qPos x - qPos y) (qPos z - qPos y) =
            - det2D (qPos y - qPos x) (qPos z - qPos x) := by dsimp [det2D]; ring
        refine ⟨⟨fun h => by linarith, ?_⟩, ⟨fun _ => Or.inr (Or.inr rfl), fun _ => by linarith⟩⟩
        rintro (h | h | h) <;> simp [Prod.ext_iff, h12, h12.symm, h13, h13.symm, h23, h23.symm] at h
      · exact absurd rfl hab
      · exact absurd rfl hab
      · exact absurd rfl hab
      · have heq : det2D (qPos z - qPos y) (qPos x - qPos y) =
            det2D (qPos y - qPos x) (qPos z - qPos x) := by dsimp [det2D]; ring
        refine ⟨⟨fun _ => Or.inr (Or.inl rfl), fun _ => by linarith⟩, ⟨fun h => by linarith, ?_⟩⟩
        rintro (h | h | h) <;> simp [Prod.ext_iff, h12, h12.symm, h13, h13.symm, h23, h23.symm] at h
      · exact absurd rfl hac
      · exact absurd rfl hbc
      · exact absurd rfl hbc
      · have heq : det2D (qPos x - qPos z) (qPos y - qPos z) =
            det2D (qPos y - qPos x) (qPos z - qPos x) := by dsimp [det2D]; ring
        refine ⟨⟨fun _ => Or.inr (Or.inr rfl), fun _ => by linarith⟩, ⟨fun h => by linarith, ?_⟩⟩
        rintro (h | h | h) <;> simp [Prod.ext_iff, h12, h12.symm, h13, h13.symm, h23, h23.symm] at h
      · exact absurd rfl hac
      · have heq : det2D (qPos y - qPos z) (qPos x - qPos z) =
            - det2D (qPos y - qPos x) (qPos z - qPos x) := by dsimp [det2D]; ring
        refine ⟨⟨fun h => by linarith, ?_⟩, ⟨fun _ => Or.inr (Or.inl rfl), fun _ => by linarith⟩⟩
        rintro (h | h | h) <;> simp [Prod.ext_iff, h12, h12.symm, h13, h13.symm, h23, h23.symm] at h
      · exact absurd rfl hbc
      · exact absurd rfl hac
      · exact absurd rfl hab
      · exact absurd rfl hab
      · exact absurd rfl hab
    have hOpenTri : ∀ (A B C : ℝ × ℝ) (D : ℝ),
        D = det2D (B - A) (C - A) →
        D ≠ 0 →
        ∀ p : ℝ × ℝ,
          0 < 1 - det2D (p - A) (C - A) / D - det2D (B - A) (p - A) / D →
          0 < det2D (p - A) (C - A) / D →
          0 < det2D (B - A) (p - A) / D →
          p ∈ interior (convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) := by
      intro A B C D hD_eq hD p hα hβ hγ
      let βfn : ℝ × ℝ → ℝ := fun q => det2D (q - A) (C - A) / D
      let γfn : ℝ × ℝ → ℝ := fun q => det2D (B - A) (q - A) / D
      let αfn : ℝ × ℝ → ℝ := fun q => 1 - βfn q - γfn q
      have hContβ : Continuous βfn := by
        dsimp [βfn, det2D]
        exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
          ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D
      have hContγ : Continuous γfn := by
        dsimp [γfn, det2D]
        exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
          (continuous_const.mul (continuous_fst.sub continuous_const))).div_const D
      have hContα : Continuous αfn := (continuous_const.sub hContβ).sub hContγ
      let U : Set (ℝ × ℝ) := {q | 0 < αfn q ∧ 0 < βfn q ∧ 0 < γfn q}
      have hOpenU : IsOpen U :=
        (isOpen_lt continuous_const hContα).inter
          ((isOpen_lt continuous_const hContβ).inter (isOpen_lt continuous_const hContγ))
      have hSubU : U ⊆ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := by
        intro q ⟨hα_pos, hβ_pos, hγ_pos⟩
        have hEqQ : αfn q • A + βfn q • B + γfn q • C = q := by
          ext
          · apply mul_right_cancel₀ hD
            have hc : (αfn q * A.1 + βfn q * B.1 + γfn q * C.1) * D =
                A.1 * D + (βfn q * D) * (B.1 - A.1) + (γfn q * D) * (C.1 - A.1) := by
              dsimp [αfn]; ring
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            rw [hc]
            dsimp only [βfn, γfn]
            rw [div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD, hD_eq]
            dsimp [det2D]; ring
          · apply mul_right_cancel₀ hD
            have hc : (αfn q * A.2 + βfn q * B.2 + γfn q * C.2) * D =
                A.2 * D + (βfn q * D) * (B.2 - A.2) + (γfn q * D) * (C.2 - A.2) := by
              dsimp [αfn]; ring
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            rw [hc]
            dsimp only [βfn, γfn]
            rw [div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD, hD_eq]
            dsimp [det2D]; ring
        have hA : A ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
        have hB : B ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
        have hC : C ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := subset_convexHull ℝ _ (by simp)
        have hbc_pos : 0 < βfn q + γfn q := add_pos hβ_pos hγ_pos
        have hbc_ne : βfn q + γfn q ≠ 0 := ne_of_gt hbc_pos
        let w : ℝ × ℝ := (βfn q / (βfn q + γfn q)) • B + (γfn q / (βfn q + γfn q)) • C
        have hw : w ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
          (convex_convexHull ℝ _) hB hC
            (div_nonneg (le_of_lt hβ_pos) (le_of_lt hbc_pos))
            (div_nonneg (le_of_lt hγ_pos) (le_of_lt hbc_pos))
            (by rw [← add_div, div_self hbc_ne])
        have hcomb : αfn q • A + (βfn q + γfn q) • w ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
          (convex_convexHull ℝ _) hA hw (le_of_lt hα_pos) (le_of_lt hbc_pos) (by dsimp [αfn]; ring)
        have hcomb_eq : αfn q • A + (βfn q + γfn q) • w = αfn q • A + βfn q • B + γfn q • C := by
          dsimp only [w]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc_ne,
              mul_div_cancel₀ _ hbc_ne, ← add_assoc]
        rwa [hcomb_eq, hEqQ] at hcomb
      exact interior_maximal hSubU hOpenU ⟨hα, hβ, hγ⟩
    have hOppPair : ∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris, ∀ u ∈ DVerts, ∀ v ∈ DVerts,
        ∀ c₁ : Fin n, ∀ c₂ : Fin n,
        u ≠ v → c₁ ≠ c₂ →
        dTriFinset τ₁ = {u, v, c₁} → dTriFinset τ₂ = {u, v, c₂} →
        det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
          det2D (qPos v - qPos u) (qPos c₂ - qPos u) < 0 := by
      intro τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc₁₂ hf₁ hf₂
      have hc₁_card : ({u, v, c₁} : Finset (Fin n)).card = 3 := by
        rw [← hf₁]; exact (hBasic τ₁ hτ₁).2.2.2.1
      have hc₂_card : ({u, v, c₂} : Finset (Fin n)).card = 3 := by
        rw [← hf₂]; exact (hBasic τ₂ hτ₂).2.2.2.1
      have huc₁ : u ≠ c₁ := by
        intro h; subst h
        have : ({u, v, u} : Finset (Fin n)).card ≤ 2 := by
          have heq : ({u, v, u} : Finset (Fin n)) = {u, v} := by ext z; simp; tauto
          rw [heq]; exact le_trans (Finset.card_insert_le _ _) (by simp)
        omega
      have hvc₁ : v ≠ c₁ := by
        intro h; subst h; simp [huv] at hc₁_card
      have huc₂ : u ≠ c₂ := by
        intro h; subst h
        have : ({u, v, u} : Finset (Fin n)).card ≤ 2 := by
          have heq : ({u, v, u} : Finset (Fin n)) = {u, v} := by ext z; simp; tauto
          rw [heq]; exact le_trans (Finset.card_insert_le _ _) (by simp)
        omega
      have hvc₂ : v ≠ c₂ := by
        intro h; subst h; simp [huv] at hc₂_card
      have hτ₁₂_ne : τ₁ ≠ τ₂ := by
        intro h; subst h
        have hmem : c₁ ∈ ({u, v, c₂} : Finset (Fin n)) := by
          rw [← hf₂, hf₁]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact huc₁ rfl
        · exact hvc₁ rfl
        · exact hc₁₂ rfl
      let D₁ := det2D (qPos v - qPos u) (qPos c₁ - qPos u)
      let D₂ := det2D (qPos v - qPos u) (qPos c₂ - qPos u)
      have hD₁_ne : D₁ ≠ 0 := by
        have hs := hSign τ₁ hτ₁ u (by rw [hf₁]; simp) v (by rw [hf₁]; simp) c₁ (by rw [hf₁]; simp)
          huv huc₁ hvc₁
        have h6 : ((u, v, c₁) = τ₁ ∨ (u, v, c₁) = (τ₁.2.1, τ₁.2.2, τ₁.1) ∨
            (u, v, c₁) = (τ₁.2.2, τ₁.1, τ₁.2.1)) ∨
            ((u, v, c₁) = (τ₁.1, τ₁.2.2, τ₁.2.1) ∨ (u, v, c₁) = (τ₁.2.2, τ₁.2.1, τ₁.1) ∨
            (u, v, c₁) = (τ₁.2.1, τ₁.1, τ₁.2.2)) := by
          have hu' : u ∈ dTriFinset τ₁ := by rw [hf₁]; simp
          have hv' : v ∈ dTriFinset τ₁ := by rw [hf₁]; simp
          have hc' : c₁ ∈ dTriFinset τ₁ := by rw [hf₁]; simp
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu' hv' hc'
          rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
            rcases hc' with rfl | rfl | rfl <;> tauto
        rcases h6 with hp | hn
        · exact ne_of_gt (hs.1.mpr hp)
        · exact ne_of_lt (hs.2.mpr hn)
      have hD₂_ne : D₂ ≠ 0 := by
        have hs := hSign τ₂ hτ₂ u (by rw [hf₂]; simp) v (by rw [hf₂]; simp) c₂ (by rw [hf₂]; simp)
          huv huc₂ hvc₂
        have h6 : ((u, v, c₂) = τ₂ ∨ (u, v, c₂) = (τ₂.2.1, τ₂.2.2, τ₂.1) ∨
            (u, v, c₂) = (τ₂.2.2, τ₂.1, τ₂.2.1)) ∨
            ((u, v, c₂) = (τ₂.1, τ₂.2.2, τ₂.2.1) ∨ (u, v, c₂) = (τ₂.2.2, τ₂.2.1, τ₂.1) ∨
            (u, v, c₂) = (τ₂.2.1, τ₂.1, τ₂.2.2)) := by
          have hu' : u ∈ dTriFinset τ₂ := by rw [hf₂]; simp
          have hv' : v ∈ dTriFinset τ₂ := by rw [hf₂]; simp
          have hc' : c₂ ∈ dTriFinset τ₂ := by rw [hf₂]; simp
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu' hv' hc'
          rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
            rcases hc' with rfl | rfl | rfl <;> tauto
        rcases h6 with hp | hn
        · exact ne_of_gt (hs.1.mpr hp)
        · exact ne_of_lt (hs.2.mpr hn)
      change D₁ * D₂ < 0
      by_contra hNotLt
      have hProdPos : 0 < D₁ * D₂ :=
        lt_of_le_of_ne (not_lt.mp hNotLt) (mul_ne_zero hD₁_ne hD₂_ne).symm
      let σ : ℝ := if 0 < D₁ then 1 else -1
      have hσD₁ : 0 < σ * D₁ := by
        dsimp [σ]
        split_ifs with h1
        · linarith
        · have hlt : D₁ < 0 := lt_of_le_of_ne (not_lt.mp h1) hD₁_ne
          linarith
      have hσD₂ : 0 < σ * D₂ := by
        dsimp [σ]
        split_ifs with h1
        · nlinarith
        · have hlt : D₁ < 0 := lt_of_le_of_ne (not_lt.mp h1) hD₁_ne
          nlinarith
      let V : ℝ × ℝ := qPos v - qPos u
      have hV_pos : 0 < V.1 ^ 2 + V.2 ^ 2 := by
        by_contra hle
        have h0 : V.1 ^ 2 + V.2 ^ 2 = 0 :=
          le_antisymm (not_lt.mp hle) (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have hv1 : V.1 = 0 := by nlinarith [sq_nonneg V.1, sq_nonneg V.2]
        have hv2 : V.2 = 0 := by nlinarith [sq_nonneg V.1, sq_nonneg V.2]
        have hqEq : qPos u = qPos v := by
          ext
          · dsimp [V] at hv1; linarith
          · dsimp [V] at hv2; linarith
        exact huv (hInjQ hu hv hqEq)
      let nL : ℝ × ℝ := (-V.2, V.1)
      let b₁ : ℝ := |σ * det2D nL (qPos c₁ - qPos u) / D₁|
      let b₂ : ℝ := |σ * det2D nL (qPos c₂ - qPos u) / D₂|
      let g₁ : ℝ := (σ * (V.1 ^ 2 + V.2 ^ 2)) / D₁
      let g₂ : ℝ := (σ * (V.1 ^ 2 + V.2 ^ 2)) / D₂
      have hg_pos : ∀ {D : ℝ} (hD : D ≠ 0) (hσD : 0 < σ * D),
          0 < (σ * (V.1 ^ 2 + V.2 ^ 2)) / D := by
        intro D hD hσD
        have hEq : (σ * (V.1 ^ 2 + V.2 ^ 2)) / D =
            ((V.1 ^ 2 + V.2 ^ 2) * (σ * D)) / (D ^ 2) := by
          apply mul_right_cancel₀ (pow_ne_zero 2 hD)
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hD)]
          have : (σ * (V.1 ^ 2 + V.2 ^ 2)) / D * D ^ 2 =
              ((σ * (V.1 ^ 2 + V.2 ^ 2)) / D * D) * D := by ring
          rw [this, div_mul_cancel₀ _ hD]; ring
        rw [hEq]
        exact div_pos (mul_pos hV_pos hσD) (sq_pos_of_ne_zero hD)
      have hg₁_pos : 0 < g₁ := hg_pos hD₁_ne hσD₁
      have hg₂_pos : 0 < g₂ := hg_pos hD₂_ne hσD₂
      have hb₁_nn : 0 ≤ b₁ := abs_nonneg _
      have hb₂_nn : 0 ≤ b₂ := abs_nonneg _
      let M : ℝ := 1 + b₁ + b₂ + g₁ + g₂
      have hM_pos : 0 < M := by dsimp [M]; linarith
      let δ : ℝ := 1 / (8 * M)
      have hδ_pos : 0 < δ := div_pos one_pos (by linarith)
      have hδM : δ * M = 1 / 8 := by dsimp [δ]; field_simp [ne_of_gt hM_pos]
      let pStar : ℝ × ℝ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v + (δ * σ) • nL
      have hpInInt : ∀ (c : Fin n) (D : ℝ),
          D = det2D (qPos v - qPos u) (qPos c - qPos u) →
          D ≠ 0 →
          |σ * det2D nL (qPos c - qPos u) / D| ≤ M →
          0 < (σ * (V.1 ^ 2 + V.2 ^ 2)) / D →
          (σ * (V.1 ^ 2 + V.2 ^ 2)) / D ≤ M →
          pStar ∈ interior (convexHull ℝ ({qPos u, qPos v, qPos c} : Set (ℝ × ℝ))) := by
        intro c D hD_def hD hb_le hg_p hg_le
        let r : ℝ := σ * det2D nL (qPos c - qPos u) / D
        let g : ℝ := (σ * (V.1 ^ 2 + V.2 ^ 2)) / D
        have hβ_eq : det2D (pStar - qPos u) (qPos c - qPos u) / D = 1 / 2 + δ * r := by
          dsimp only [r]
          apply mul_right_cancel₀ hD
          rw [div_mul_cancel₀ _ hD]
          have hc : (1 / 2 + δ * (σ * det2D nL (qPos c - qPos u) / D)) * D =
              (1 / 2) * D + δ * σ * det2D nL (qPos c - qPos u) := by
            have : δ * (σ * det2D nL (qPos c - qPos u) / D) * D =
                δ * ((σ * det2D nL (qPos c - qPos u) / D) * D) := by ring
            rw [add_mul, this, div_mul_cancel₀ _ hD]; ring
          rw [hc, hD_def]
          dsimp [pStar, nL, V, det2D]; ring
        have hγ_eq : det2D (qPos v - qPos u) (pStar - qPos u) / D = δ * g := by
          dsimp only [g]
          apply mul_right_cancel₀ hD
          rw [div_mul_cancel₀ _ hD]
          have hc : (δ * ((σ * (V.1 ^ 2 + V.2 ^ 2)) / D)) * D =
              δ * (((σ * (V.1 ^ 2 + V.2 ^ 2)) / D) * D) := by ring
          rw [hc, div_mul_cancel₀ _ hD]
          dsimp [pStar, nL, V, det2D]; ring
        have hδr_abs : |δ * r| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_pos hδ_pos]
          have : δ * |r| ≤ δ * M := mul_le_mul_of_nonneg_left hb_le (le_of_lt hδ_pos)
          linarith
        have hδg_pos : 0 < δ * g := mul_pos hδ_pos hg_p
        have hδg_le : δ * g ≤ 1 / 8 := by
          have : δ * g ≤ δ * M := mul_le_mul_of_nonneg_left hg_le (le_of_lt hδ_pos)
          linarith
        have hβ_lo : 0 < det2D (pStar - qPos u) (qPos c - qPos u) / D := by
          rw [hβ_eq]; linarith [(abs_le.mp hδr_abs).1]
        have hγ_lo : 0 < det2D (qPos v - qPos u) (pStar - qPos u) / D := by
          rw [hγ_eq]; exact hδg_pos
        have hα_lo : 0 < 1 - det2D (pStar - qPos u) (qPos c - qPos u) / D -
            det2D (qPos v - qPos u) (pStar - qPos u) / D := by
          rw [hβ_eq, hγ_eq]; linarith [(abs_le.mp hδr_abs).2]
        exact hOpenTri (qPos u) (qPos v) (qPos c) D hD_def hD pStar hα_lo hβ_lo hγ_lo
      have hp₁ := hpInInt c₁ D₁ rfl hD₁_ne (by change b₁ ≤ M; dsimp [M]; linarith)
        hg₁_pos (by change g₁ ≤ M; dsimp [M]; linarith)
      have hp₂ := hpInInt c₂ D₂ rfl hD₂_ne (by change b₂ ≤ M; dsimp [M]; linarith)
        hg₂_pos (by change g₂ ≤ M; dsimp [M]; linarith)
      have hSetEq : ∀ (τ : Fin n × Fin n × Fin n) (c : Fin n),
          dTriFinset τ = {u, v, c} →
          triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) =
            convexHull ℝ ({qPos u, qPos v, qPos c} : Set (ℝ × ℝ)) := by
        intro τ c hfc
        unfold triHull2D
        congr 1
        ext q
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | rfl | rfl)
          · have hm : τ.1 ∈ ({u, v, c} : Finset (Fin n)) := by rw [← hfc]; simp [dTriFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> tauto
          · have hm : τ.2.1 ∈ ({u, v, c} : Finset (Fin n)) := by rw [← hfc]; simp [dTriFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> tauto
          · have hm : τ.2.2 ∈ ({u, v, c} : Finset (Fin n)) := by rw [← hfc]; simp [dTriFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> tauto
        · rintro (rfl | rfl | rfl)
          · have hm : u ∈ dTriFinset τ := by rw [hfc]; simp
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> tauto
          · have hm : v ∈ dTriFinset τ := by rw [hfc]; simp
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> tauto
          · have hm : c ∈ dTriFinset τ := by rw [hfc]; simp
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> tauto
      rw [← hSetEq τ₁ c₁ hf₁] at hp₁
      rw [← hSetEq τ₂ c₂ hf₂] at hp₂
      obtain ⟨i₁, hi₁⟩ := hMemIdx dTris τ₁ hτ₁
      obtain ⟨i₂, hi₂⟩ := hMemIdx dTris τ₂ hτ₂
      have hi_ne : i₁ ≠ i₂ := fun h =>
        hτ₁₂_ne (hi₁ ▸ hi₂ ▸ congrArg (fun j : Fin dTris.length => dTris[j.val]'j.isLt) h)
      let L2 := dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2))
      let j₁ : Fin L2.length := ⟨i₁.val, by simp [L2, i₁.isLt]⟩
      let j₂ : Fin L2.length := ⟨i₂.val, by simp [L2, i₂.isLt]⟩
      have hj_ne : j₁ ≠ j₂ := fun h => hi_ne (Fin.ext (Fin.mk.inj h))
      have hDisj := hSq.2.1 j₁ j₂ hj_ne
      have hj₁_eq : L2[j₁] = (qPos τ₁.1, qPos τ₁.2.1, qPos τ₁.2.2) := by
        simp [L2, j₁, hi₁]
      have hj₂_eq : L2[j₂] = (qPos τ₂.1, qPos τ₂.2.1, qPos τ₂.2.2) := by
        simp [L2, j₂, hi₂]
      rw [hj₁_eq, hj₂_eq] at hDisj
      exact Set.disjoint_left.mp hDisj hp₁ hp₂
    refine ⟨hBasic, hSign, ?_⟩
    intro τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc₁₂ hf₁ hf₂
    have hProdNeg := hOppPair τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc₁₂ hf₁ hf₂
    refine ⟨hProdNeg, ?_, ?_⟩
    · intro hSeg
      have hInSq : ∀ w ∈ DVerts, |(qPos w).1| ≤ 1 ∧ |(qPos w).2| ≤ 1 := by
        intro w hw
        obtain ⟨τ, hτ, hwτ⟩ := (hDVerts w).mp hw
        have hqw_v : qPos w ∈ ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ)) := by
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hwτ
          rcases hwτ with rfl | rfl | rfl <;> simp
        have hqw_sq : qPos w ∈ closedSquare2 1 := by
          rw [hSq.2.2]
          exact ⟨(qPos τ.1, qPos τ.2.1, qPos τ.2.2), List.mem_map.mpr ⟨τ, hτ, rfl⟩,
            subset_convexHull ℝ _ hqw_v⟩
        exact hqw_sq
      have hc₁_D : c₁ ∈ DVerts := (hBasic τ₁ hτ₁).2.2.2.2 (by rw [hf₁]; simp)
      have hc₂_D : c₂ ∈ DVerts := (hBasic τ₂ hτ₂).2.2.2.2 (by rw [hf₂]; simp)
      rcases abs_le.mp (hInSq u hu).1 with ⟨hu1a, hu1b⟩
      rcases abs_le.mp (hInSq u hu).2 with ⟨hu2a, hu2b⟩
      rcases abs_le.mp (hInSq v hv).1 with ⟨hv1a, hv1b⟩
      rcases abs_le.mp (hInSq v hv).2 with ⟨hv2a, hv2b⟩
      rcases abs_le.mp (hInSq c₁ hc₁_D).1 with ⟨hc1_1a, hc1_1b⟩
      rcases abs_le.mp (hInSq c₁ hc₁_D).2 with ⟨hc1_2a, hc1_2b⟩
      rcases abs_le.mp (hInSq c₂ hc₂_D).1 with ⟨hc2_1a, hc2_1b⟩
      rcases abs_le.mp (hInSq c₂ hc₂_D).2 with ⟨hc2_2a, hc2_2b⟩
      let pm : ℝ × ℝ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
      have hpm_seg : pm ∈ segment ℝ (qPos u) (qPos v) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hpm_max : max (|pm.1|) (|pm.2|) = 1 := (hSeg hpm_seg).2
      have hmax_or : |pm.1| = 1 ∨ |pm.2| = 1 := by
        rcases max_choice (|pm.1|) (|pm.2|) with h1 | h2
        · left; linarith
        · right; linarith
      have hpm1 : pm.1 = (1 / 2) * (qPos u).1 + (1 / 2) * (qPos v).1 := rfl
      have hpm2 : pm.2 = (1 / 2) * (qPos u).2 + (1 / 2) * (qPos v).2 := rfl
      rcases hmax_or with ha1 | ha2
      · rcases eq_or_eq_neg_of_abs_eq ha1 with hp1 | hn1
        · have hux : (qPos u).1 = 1 := by linarith
          have hvx : (qPos v).1 = 1 := by linarith
          have hfac : det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) =
              ((qPos v).2 - (qPos u).2) ^ 2 * ((1 - (qPos c₁).1) * (1 - (qPos c₂).1)) := by
            dsimp [det2D]; rw [hux, hvx]; ring
          have hnn : 0 ≤ ((qPos v).2 - (qPos u).2) ^ 2 *
              ((1 - (qPos c₁).1) * (1 - (qPos c₂).1)) :=
            mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
          linarith
        · have hux : (qPos u).1 = -1 := by linarith
          have hvx : (qPos v).1 = -1 := by linarith
          have hfac : det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) =
              ((qPos v).2 - (qPos u).2) ^ 2 * (((qPos c₁).1 + 1) * ((qPos c₂).1 + 1)) := by
            dsimp [det2D]; rw [hux, hvx]; ring
          have hnn : 0 ≤ ((qPos v).2 - (qPos u).2) ^ 2 *
              (((qPos c₁).1 + 1) * ((qPos c₂).1 + 1)) :=
            mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
          linarith
      · rcases eq_or_eq_neg_of_abs_eq ha2 with hp2 | hn2
        · have huy : (qPos u).2 = 1 := by linarith
          have hvy : (qPos v).2 = 1 := by linarith
          have hfac : det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) =
              ((qPos v).1 - (qPos u).1) ^ 2 * ((1 - (qPos c₁).2) * (1 - (qPos c₂).2)) := by
            dsimp [det2D]; rw [huy, hvy]; ring
          have hnn : 0 ≤ ((qPos v).1 - (qPos u).1) ^ 2 *
              ((1 - (qPos c₁).2) * (1 - (qPos c₂).2)) :=
            mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
          linarith
        · have huy : (qPos u).2 = -1 := by linarith
          have hvy : (qPos v).2 = -1 := by linarith
          have hfac : det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u) =
              ((qPos v).1 - (qPos u).1) ^ 2 * (((qPos c₁).2 + 1) * ((qPos c₂).2 + 1)) := by
            dsimp [det2D]; rw [huy, hvy]; ring
          have hnn : 0 ≤ ((qPos v).1 - (qPos u).1) ^ 2 *
              (((qPos c₁).2 + 1) * ((qPos c₂).2 + 1)) :=
            mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
          linarith
    · intro τ₃ hτ₃ hsub₃
      have hc₃_sdiff : (dTriFinset τ₃ \ ({u, v} : Finset (Fin n))).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card hsub₃
        rw [(hBasic τ₃ hτ₃).2.2.2.1, Finset.card_pair huv] at hadd
        omega
      obtain ⟨c₃, hc₃_eq⟩ := Finset.card_eq_one.mp hc₃_sdiff
      have hf₃ : dTriFinset τ₃ = {u, v, c₃} := by
        have hu_eq := Finset.sdiff_union_of_subset hsub₃
        rw [hc₃_eq] at hu_eq
        ext z; rw [← hu_eq]; simp; tauto
      by_cases hc31 : c₃ = c₁
      · left; rw [hf₃, hf₁, hc31]
      · by_cases hc32 : c₃ = c₂
        · right; rw [hf₃, hf₂, hc32]
        · exfalso
          have h13 := hOppPair τ₁ hτ₁ τ₃ hτ₃ u hu v hv c₁ c₃ huv (Ne.symm hc31) hf₁ hf₃
          have h23 := hOppPair τ₂ hτ₂ τ₃ hτ₃ u hu v hv c₂ c₃ huv (Ne.symm hc32) hf₂ hf₃
          have hpos3 := mul_pos_of_neg_of_neg hProdNeg h13
          have hnp3 := mul_nonpos_of_nonneg_of_nonpos
            (sq_nonneg (det2D (qPos v - qPos u) (qPos c₁ - qPos u))) (le_of_lt h23)
          have hEq3 : (det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₂ - qPos u)) *
              (det2D (qPos v - qPos u) (qPos c₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₃ - qPos u)) =
              det2D (qPos v - qPos u) (qPos c₁ - qPos u) ^ 2 *
              (det2D (qPos v - qPos u) (qPos c₂ - qPos u) *
              det2D (qPos v - qPos u) (qPos c₃ - qPos u)) := by ring
          linarith

  have hS4 : ∀ (n : ℕ) (verts : Finset (Fin n)) (edges : List (Finset (Fin n))),
      edges.Nodup →
      (∀ s ∈ edges, s.card = 2 ∧ s ⊆ verts) →
      IsSimpleGraphConn verts edges →
      (∀ z ∈ verts, (edges.filter (fun s => decide (z ∈ s))).length = 2) →
      ∀ c₁ ∈ verts, ∀ w₁ ∈ verts, ∀ c₂ ∈ verts,
        ({c₁, w₁} : Finset (Fin n)) ∈ edges → c₁ ≠ c₂ → w₁ ≠ c₂ →
        ∃ (m : ℕ) (arcFn : ℕ → Fin n),
          (∀ j₁ < m + 3, ∀ j₂ < m + 3, arcFn j₁ = arcFn j₂ → j₁ = j₂) ∧
          arcFn 0 = c₁ ∧
          arcFn 1 = w₁ ∧
          arcFn (m + 2) = c₂ ∧
          (∀ r < m + 2, ({arcFn r, arcFn (r + 1)} : Finset (Fin n)) ∈ edges) := by
    classical
    intro n verts edges hNodup hCardSub hConn hDeg2 c₁ hc₁ w₁ hw₁ c₂ hc₂ he₀ hc₁₂ hw₁₂
    have hNext : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) ∈ edges →
        ∃ z : Fin n, ({y, z} : Finset (Fin n)) ∈ edges ∧ z ≠ x ∧
          (∀ w : Fin n, ({w, y} : Finset (Fin n)) ∈ edges → w = x ∨ w = z) := by
      intro x y hxy
      have hy_verts : y ∈ verts := (hCardSub _ hxy).2 (by simp)
      let Ly := edges.filter (fun s => decide (y ∈ s))
      have hLy_len : Ly.length = 2 := hDeg2 y hy_verts
      have hLy_nodup : Ly.Nodup := hNodup.filter _
      obtain ⟨ea, eb, hLy_eq⟩ := List.length_eq_two.mp hLy_len
      rw [hLy_eq] at hLy_nodup
      have heab_ne : ea ≠ eb := (List.nodup_cons.mp hLy_nodup).1 ∘ List.mem_singleton.mpr
      have hMemLy : ∀ s : Finset (Fin n), (s ∈ edges ∧ y ∈ s) ↔ (s = ea ∨ s = eb) := by
        intro s
        have : s ∈ Ly ↔ s = ea ∨ s = eb := by rw [hLy_eq]; simp
        rw [← this]
        simp [Ly]
      have hxy_ab : ({x, y} : Finset (Fin n)) = ea ∨ ({x, y} : Finset (Fin n)) = eb :=
        (hMemLy {x, y}).mp ⟨hxy, by simp⟩
      let s₁ : Finset (Fin n) := if ({x, y} : Finset (Fin n)) = ea then eb else ea
      have hs₁_ab : s₁ = ea ∨ s₁ = eb := by dsimp [s₁]; split_ifs <;> tauto
      have hs₁_mem : s₁ ∈ edges ∧ y ∈ s₁ := (hMemLy s₁).mpr hs₁_ab
      have hs₁_ne : s₁ ≠ ({x, y} : Finset (Fin n)) := by
        dsimp [s₁]
        split_ifs with h
        · rw [h]; exact heab_ne.symm
        · rcases hxy_ab with h1 | h2
          · exact absurd h1 h
          · rw [h2]; exact heab_ne
      have hs₁_exh : ∀ s ∈ edges, y ∈ s → s = ({x, y} : Finset (Fin n)) ∨ s = s₁ := by
        intro s hs hys
        rcases (hMemLy s).mp ⟨hs, hys⟩ with rfl | rfl <;>
          rcases hxy_ab with h1 | h1 <;> dsimp [s₁] <;> split_ifs <;> tauto
      have hs₁_sdiff : (s₁ \ {y}).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hs₁_mem.2)
        rw [(hCardSub s₁ hs₁_mem.1).1, Finset.card_singleton] at hadd
        omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hs₁_sdiff
      have hs₁_yz : s₁ = {y, z} := by
        have hu := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hs₁_mem.2)
        rw [hz_eq] at hu
        ext q; rw [← hu]; simp; tauto
      have hzx : z ≠ x := by
        intro h; subst h
        apply hs₁_ne
        rw [hs₁_yz, Finset.pair_comm]
      refine ⟨z, hs₁_yz ▸ hs₁_mem.1, hzx, ?_⟩
      intro w hwy
      have hwy_card : ({w, y} : Finset (Fin n)).card = 2 := (hCardSub _ hwy).1
      have hwy_ne : w ≠ y := by intro h; subst h; simp at hwy_card
      rcases hs₁_exh {w, y} hwy (by simp) with h1 | h2
      · left
        have hw_in : w ∈ ({x, y} : Finset (Fin n)) := by rw [← h1]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl
        · rfl
        · exact absurd rfl hwy_ne
      · right
        rw [hs₁_yz] at h2
        have hw_in : w ∈ ({y, z} : Finset (Fin n)) := by rw [← h2]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl
        · exact absurd rfl hwy_ne
        · rfl
    have hExSeq : ∃ a : ℕ → Fin n,
        a 0 = c₁ ∧ a 1 = w₁ ∧
        (∀ k : ℕ, ({a k, a (k + 1)} : Finset (Fin n)) ∈ edges) ∧
        (∀ k : ℕ, a (k + 2) ≠ a k ∧
          ∀ w : Fin n, ({w, a (k + 1)} : Finset (Fin n)) ∈ edges → w = a k ∨ w = a (k + 2)) := by
      let step : Fin n × Fin n → Fin n × Fin n := fun p =>
        if h : ({p.1, p.2} : Finset (Fin n)) ∈ edges then
          (p.2, Classical.choose (hNext p.1 p.2 h))
        else p
      let st : ℕ → Fin n × Fin n := fun k => (step^[k]) (c₁, w₁)
      have hst_edge : ∀ k : ℕ, ({(st k).1, (st k).2} : Finset (Fin n)) ∈ edges := by
        intro k
        induction k with
        | zero => exact he₀
        | succ k ih =>
          have hstep_eq : st (k + 1) = step (st k) := Function.iterate_succ_apply' step k (c₁, w₁)
          rw [hstep_eq]
          dsimp only [step]
          rw [dif_pos ih]
          exact (Classical.choose_spec (hNext (st k).1 (st k).2 ih)).1
      let a : ℕ → Fin n := fun k => (st k).1
      have ha_succ : ∀ k : ℕ, a (k + 1) = (st k).2 := by
        intro k
        dsimp only [a, st]
        rw [Function.iterate_succ_apply' step k (c₁, w₁)]
        dsimp only [step]
        rw [dif_pos (hst_edge k)]
      refine ⟨a, rfl, ha_succ 0, fun k => ha_succ k ▸ hst_edge k, ?_⟩
      intro k
      have hek := hst_edge k
      have hspec := Classical.choose_spec (hNext (st k).1 (st k).2 hek)
      have ha2_eq : a (k + 2) = Classical.choose (hNext (st k).1 (st k).2 hek) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, ha_succ (k + 1)]
        change ((step^[k + 1]) (c₁, w₁)).2 = _
        rw [Function.iterate_succ_apply' step k (c₁, w₁)]
        dsimp only [step]
        rw [dif_pos hek]
      refine ⟨by rw [ha2_eq]; exact hspec.2.1, ?_⟩
      intro w hw; rw [ha_succ k] at hw; rw [ha2_eq]; exact hspec.2.2 w hw
    obtain ⟨a, ha0, ha1, ha_edge, ha_step2⟩ := hExSeq
    clear hNext
    have ha_ne1 : ∀ k : ℕ, a k ≠ a (k + 1) := by
      intro k h
      have hc := (hCardSub _ (ha_edge k)).1
      rw [h] at hc; simp at hc
    have ha_verts : ∀ k : ℕ, a k ∈ verts :=
      fun k => (hCardSub _ (ha_edge k)).2 (by simp)
    have hExMinL : ∃ (L i₀ : ℕ), 0 < L ∧ i₀ < L ∧ a i₀ = a L ∧
        (∀ j₁ < L, ∀ j₂ < L, a j₁ = a j₂ → j₁ = j₂) := by
      have hExRep : ∃ L : ℕ, 0 < L ∧ ∃ i < L, a i = a L := by
        obtain ⟨r₁, r₂, hr_ne, ha_eq⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (n + 1) => a r.val) (by simp)
        have hval_ne : r₁.val ≠ r₂.val := fun h => hr_ne (Fin.ext h)
        rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
        · exact ⟨r₂.val, by omega, r₁.val, hlt, ha_eq⟩
        · exact absurd heq hval_ne
        · exact ⟨r₁.val, by omega, r₂.val, hgt, ha_eq.symm⟩
      let L : ℕ := Nat.find hExRep
      obtain ⟨hL_pos_raw, i₀, hi₀_lt_raw, hai₀_raw⟩ := Nat.find_spec hExRep
      refine ⟨L, i₀, hL_pos_raw, hi₀_lt_raw, hai₀_raw, ?_⟩
      intro j₁ hj₁ j₂ hj₂ heq
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exfalso; exact Nat.find_min hExRep hj₂ ⟨by omega, j₁, hlt, heq⟩
      · rfl
      · exfalso; exact Nat.find_min hExRep hj₁ ⟨by omega, j₂, hgt, heq.symm⟩
    obtain ⟨L, i₀, hL_pos, hi₀_lt, hai₀, hInjL⟩ := hExMinL
    have hL_ge3 : 3 ≤ L := by
      by_contra hlt3
      have h1_or_2 : L = 1 ∨ L = 2 := by omega
      rcases h1_or_2 with h1 | h2
      · have hi0 : i₀ = 0 := by omega
        have heq01 : a 0 = a 1 := by simpa [hi0, h1] using hai₀
        exact ha_ne1 0 heq01
      · have hi01 : i₀ = 0 ∨ i₀ = 1 := by omega
        rcases hi01 with hi0 | hi1
        · have heq02 : a 0 = a 2 := by simpa [hi0, h2] using hai₀
          exact (ha_step2 0).1 heq02.symm
        · have heq12 : a 1 = a 2 := by simpa [hi1, h2] using hai₀
          exact ha_ne1 1 heq12
    have hi₀_zero : i₀ = 0 := by
      by_contra hi₀_ne
      let q : ℕ := i₀ - 1
      let p : ℕ := L - 1
      have hq1 : q + 1 = i₀ := by omega
      have hp1 : p + 1 = L := by omega
      have hqp : q < p := by omega
      have hp_lt : p < L := by omega
      have hq_lt : q < L := by omega
      have hedge_pq : ({a p, a (q + 1)} : Finset (Fin n)) ∈ edges := by
        rw [hq1, hai₀, ← hp1]
        exact ha_edge p
      rcases (ha_step2 q).2 (a p) hedge_pq with hpq | hpq2
      · exact absurd (hInjL p hp_lt q hq_lt hpq) (by omega)
      · rcases lt_or_eq_of_le (by omega : q + 2 ≤ L) with hq2_lt | hq2_eq
        · have hp_eq : p = q + 2 := hInjL p hp_lt (q + 2) hq2_lt hpq2
          have hL_eq : L = i₀ + 2 := by omega
          have heq_i2 : a i₀ = a (i₀ + 2) := by simpa [hL_eq] using hai₀
          exact (ha_step2 i₀).1 heq_i2.symm
        · rw [hq2_eq, ← hp1] at hpq2
          exact ha_ne1 p hpq2
    have haL : a L = c₁ := by rw [← hai₀, hi₀_zero, ha0]
    let InCyc : Fin n → Prop := fun v => ∃ r < L, a r = v
    have hStepCyc : ∀ x y : Fin n, InCyc x → (∃ s ∈ edges, x ∈ s ∧ y ∈ s) → InCyc y := by
      rintro x y ⟨r, hr_lt, rfl⟩ ⟨s, hs_mem, hxr, hy_s⟩
      by_cases hyx : y = a r
      · exact ⟨r, hr_lt, hyx.symm⟩
      · have hs_eq : ({y, a r} : Finset (Fin n)) = s := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · rw [(hCardSub s hs_mem).1, Finset.card_pair hyx]
        have hy_edge : ({y, a r} : Finset (Fin n)) ∈ edges := hs_eq.symm ▸ hs_mem
        by_cases hr0 : r = 0
        · subst hr0
          let e₁ : Finset (Fin n) := {a 0, a 1}
          let e₂ : Finset (Fin n) := {a (L - 1), a 0}
          have he₁_mem : e₁ ∈ edges := ha_edge 0
          have he₂_mem : e₂ ∈ edges := by
            have : a ((L - 1) + 1) = a 0 := by rw [show (L - 1) + 1 = L by omega, haL, ha0]
            simpa [e₂, this] using ha_edge (L - 1)
          have he₁₂_ne : e₁ ≠ e₂ := by
            intro heq
            have hm : a (L - 1) ∈ e₁ := by rw [heq]; simp [e₂]
            simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h0 | h1
            · have := hInjL (L - 1) (by omega) 0 (by omega) h0; omega
            · have := hInjL (L - 1) (by omega) 1 (by omega) h1; omega
          let L0 := edges.filter (fun s' => decide (a 0 ∈ s'))
          have hL0_len : L0.length = 2 := hDeg2 (a 0) (ha_verts 0)
          obtain ⟨f₁, f₂, hL0_eq⟩ := List.length_eq_two.mp hL0_len
          have hMemL0 : ∀ s' : Finset (Fin n), (s' ∈ edges ∧ a 0 ∈ s') ↔ (s' = f₁ ∨ s' = f₂) := by
            intro s'
            have : s' ∈ L0 ↔ s' = f₁ ∨ s' = f₂ := by rw [hL0_eq]; simp
            rw [← this]; simp [L0]
          have he₁_f := (hMemL0 e₁).mp ⟨he₁_mem, by simp [e₁]⟩
          have he₂_f := (hMemL0 e₂).mp ⟨he₂_mem, by simp [e₂]⟩
          have hy_f := (hMemL0 {y, a 0}).mp ⟨hy_edge, by simp⟩
          have hy_e12 : ({y, a 0} : Finset (Fin n)) = e₁ ∨ ({y, a 0} : Finset (Fin n)) = e₂ := by
            rcases he₁_f with h1 | h1 <;> rcases he₂_f with h2 | h2 <;>
              rcases hy_f with hy1 | hy2
            · exact absurd (h1.trans h2.symm) he₁₂_ne
            · exact absurd (h1.trans h2.symm) he₁₂_ne
            · left; exact hy1.trans h1.symm
            · right; exact hy2.trans h2.symm
            · right; exact hy1.trans h2.symm
            · left; exact hy2.trans h1.symm
            · exact absurd (h1.trans h2.symm) he₁₂_ne
            · exact absurd (h1.trans h2.symm) he₁₂_ne
          rcases hy_e12 with h1 | h2
          · have hy_in : y ∈ e₁ := by rw [← h1]; simp
            simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hy_in
            rcases hy_in with rfl | rfl
            · exact absurd rfl hyx
            · exact ⟨1, by omega, rfl⟩
          · have hy_in : y ∈ e₂ := by rw [← h2]; simp
            simp only [e₂, Finset.mem_insert, Finset.mem_singleton] at hy_in
            rcases hy_in with rfl | rfl
            · exact ⟨L - 1, by omega, rfl⟩
            · exact absurd rfl hyx
        · let q : ℕ := r - 1
          have hq1 : q + 1 = r := by omega
          rw [← hq1] at hy_edge
          rcases (ha_step2 q).2 y hy_edge with rfl | rfl
          · exact ⟨q, by omega, rfl⟩
          · have hq2_eq : q + 2 = r + 1 := by omega
            rw [hq2_eq]
            rcases lt_or_eq_of_le (by omega : r + 1 ≤ L) with hlt | heq
            · exact ⟨r + 1, hlt, rfl⟩
            · rw [heq, haL, ← ha0]
              exact ⟨0, by omega, rfl⟩
    have hWalkCyc : ∀ {x y : Fin n},
        Relation.ReflTransGen (fun p q => ∃ s ∈ edges, p ∈ s ∧ q ∈ s) x y →
        InCyc x → InCyc y := by
      intro x y hxy hx
      induction hxy with
      | refl => exact hx
      | tail _ hstep ih => exact hStepCyc _ _ ih hstep
    have hc₂_cyc : InCyc c₂ := hWalkCyc (hConn.2 c₁ hc₁ c₂ hc₂) ⟨0, hL_pos, ha0⟩
    obtain ⟨k, hk_lt, hak⟩ := hc₂_cyc
    have hk_ne0 : k ≠ 0 := by intro h; subst h; rw [ha0] at hak; exact hc₁₂ hak
    have hk_ne1 : k ≠ 1 := by intro h; subst h; rw [ha1] at hak; exact hw₁₂ hak
    let m : ℕ := k - 2
    have hm2 : m + 2 = k := by omega
    refine ⟨m, a, ?_, ha0, ha1, by rw [hm2, hak], fun r _ => ha_edge r⟩
    intro j₁ hj₁ j₂ hj₂ hj_eq
    exact hInjL j₁ (by omega) j₂ (by omega) hj_eq

  intro O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨_, _, _, _, _, _, hNodupMap, hDetPos, hStarInj, hFaceDeg, hEdgeLink,
    hSqTri, hInjQ, hDVertsIff, hDiskTris, _, hFull1D, hFull2D, hFull3D, _, hEdgeProp,
    _, hVertLink⟩ := hConf
  obtain ⟨hTetCard4, hOppDet3⟩ := hS2 K₁ hDetPos hStarInj
  obtain ⟨hTriBasic, hTriDetSign, hShared2D⟩ := hS3 K₁.n DVerts qPos dTris hSqTri hInjQ hDVertsIff
  clear hS2 hS3 hStarInj hSqTri hInjQ
  have hTetEq : ∀ {ta tb}, ta ∈ K₁.tets → tb ∈ K₁.tets → tetFinset ta = tetFinset tb → ta = tb :=
    fun hta htb heq => List.inj_on_of_nodup_map hNodupMap hta htb heq
  have hTetsNodup : K₁.tets.Nodup := List.Nodup.of_map tetFinset hNodupMap

  have hStepSymm : ∀ {u : Fin K₁.n} {x y},
      NonDiskDualStep K₁ DVerts u x y → NonDiskDualStep K₁ DVerts u y x := by
    rintro u x y ⟨hx, hy, hux, huy, hcard, hnotD⟩
    rw [Finset.inter_comm] at hcard hnotD
    exact ⟨hy, hx, huy, hux, hcard, hnotD⟩

  have hPathSymm : ∀ {u : Fin K₁.n} {x y},
      Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) x y →
      Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) y x := by
    intro u x y hxy
    refine Relation.ReflTransGen.head_induction_on hxy Relation.ReflTransGen.refl ?_
    intro a c hac _ ih
    exact ih.tail (hStepSymm hac)

  have hFaceCancel : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, t₁ ≠ t₂ →
      ∀ a b c : Fin K₁.n,
      ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    rintro t₁ ht₁ t₂ ht₂ ht_ne a b c ⟨hf₁, hf₂⟩
    have hs1_1 := hS1 K₁.n t₁ (hTetCard4 t₁ ht₁)
    have hs1_2 := hS1 K₁.n t₂ (hTetCard4 t₂ ht₂)
    obtain ⟨ha₁, hb₁, hc₁, hab, hac, hbc⟩ := hs1_1.2.1 a b c hf₁
    obtain ⟨ha₂, hb₂, hc₂, _, _, _⟩ := hs1_2.2.1 a b c hf₂
    let f₀ : Finset (Fin K₁.n) := {a, b, c}
    have hf₀_card : f₀.card = 3 := by simp [f₀, hab, hac, hbc]
    have hf₀_sub₁ : f₀ ⊆ tetFinset t₁ := by
      intro z hz; simp only [f₀, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hf₀_sub₂ : f₀ ⊆ tetFinset t₂ := by
      intro z hz; simp only [f₀, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hsdiff₁ : (tetFinset t₁ \ f₀).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hf₀_sub₁
      rw [hTetCard4 t₁ ht₁, hf₀_card] at h; omega
    have hsdiff₂ : (tetFinset t₂ \ f₀).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hf₀_sub₂
      rw [hTetCard4 t₂ ht₂, hf₀_card] at h; omega
    obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hsdiff₁
    obtain ⟨w₂, hw₂_eq⟩ := Finset.card_eq_one.mp hsdiff₂
    have hw₁_mem : w₁ ∈ tetFinset t₁ \ f₀ := by rw [hw₁_eq]; simp
    have hw₂_mem : w₂ ∈ tetFinset t₂ \ f₀ := by rw [hw₂_eq]; simp
    obtain ⟨hw₁_in, hw₁_not⟩ := Finset.mem_sdiff.mp hw₁_mem
    obtain ⟨hw₂_in, hw₂_not⟩ := Finset.mem_sdiff.mp hw₂_mem
    have hw₁₂_ne : w₁ ≠ w₂ := by
      intro heq
      apply ht_ne
      apply hTetEq ht₁ ht₂
      have hu₁ := Finset.sdiff_union_of_subset hf₀_sub₁
      have hu₂ := Finset.sdiff_union_of_subset hf₀_sub₂
      rw [hw₁_eq, heq, ← hw₂_eq, hu₂] at hu₁
      exact hu₁.symm
    have haw₁ : a ≠ w₁ := fun h => hw₁_not (by simp [f₀, h])
    have hbw₁ : b ≠ w₁ := fun h => hw₁_not (by simp [f₀, h])
    have hcw₁ : c ≠ w₁ := fun h => hw₁_not (by simp [f₀, h])
    have haw₂ : a ≠ w₂ := fun h => hw₂_not (by simp [f₀, h])
    have hbw₂ : b ≠ w₂ := fun h => hw₂_not (by simp [f₀, h])
    have hcw₂ : c ≠ w₂ := fun h => hw₂_not (by simp [f₀, h])
    have hsub4₁ : ({a, b, c, w₁} : Finset (Fin K₁.n)) ⊆ tetFinset t₁ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hsub4₂ : ({a, b, c, w₂} : Finset (Fin K₁.n)) ⊆ tetFinset t₂ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hD₁_neg : det3Vec (K₁.pos b - K₁.pos a) (K₁.pos c - K₁.pos a) (K₁.pos w₁ - K₁.pos a) < 0 := by
      rcases hs1_1.2.2.1 a ha₁ b hb₁ c hc₁ w₁ hw₁_in hab hac haw₁ hbc hbw₁ hcw₁ with
        ⟨_, hfalse, _⟩ | ⟨_, _, hdet_eq⟩
      · rw [hf₁] at hfalse; exact Bool.noConfusion hfalse
      · rw [hdet_eq K₁.pos]; linarith [hDetPos t₁ ht₁]
    have hD₂_neg : det3Vec (K₁.pos b - K₁.pos a) (K₁.pos c - K₁.pos a) (K₁.pos w₂ - K₁.pos a) < 0 := by
      rcases hs1_2.2.2.1 a ha₂ b hb₂ c hc₂ w₂ hw₂_in hab hac haw₂ hbc hbw₂ hcw₂ with
        ⟨_, hfalse, _⟩ | ⟨_, _, hdet_eq⟩
      · rw [hf₂] at hfalse; exact Bool.noConfusion hfalse
      · rw [hdet_eq K₁.pos]; linarith [hDetPos t₂ ht₂]
    have hOpp := hOppDet3 t₁ ht₁ t₂ ht₂ a b c w₁ w₂ hab hac hbc haw₁ hbw₁ hcw₁ haw₂ hbw₂ hcw₂
      hw₁₂_ne hsub4₁ hsub4₂ (ne_of_lt hD₁_neg) (ne_of_lt hD₂_neg)
    have hPos : 0 < det3Vec (K₁.pos b - K₁.pos a) (K₁.pos c - K₁.pos a) (K₁.pos w₁ - K₁.pos a) *
        det3Vec (K₁.pos b - K₁.pos a) (K₁.pos c - K₁.pos a) (K₁.pos w₂ - K₁.pos a) :=
      mul_pos_of_neg_of_neg hD₁_neg hD₂_neg
    linarith

  have hSeedSub : ∀ τ ∈ dTris, ∀ t₁ ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t₁ →
      (IsDiskSeedTet K₁ DVerts τ true t₁ ∧ zhTetHasOrientedFace t₁ τ.1 τ.2.2 τ.2.1 = true ∧
        zhTetHasOrientedFace t₁ τ.1 τ.2.1 τ.2.2 = false) ∨
      (IsDiskSeedTet K₁ DVerts τ false t₁ ∧ zhTetHasOrientedFace t₁ τ.1 τ.2.2 τ.2.1 = false ∧
        zhTetHasOrientedFace t₁ τ.1 τ.2.1 τ.2.2 = true) := by
    intro τ hτ t₁ ht₁ hsub
    obtain ⟨h12, h13, h23, hcard3, hsubD⟩ := hTriBasic τ hτ
    have hsdiff : (tetFinset t₁ \ dTriFinset τ).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [hTetCard4 t₁ ht₁, hcard3] at h; omega
    obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hsdiff
    have hw₀_mem : w₀ ∈ tetFinset t₁ \ dTriFinset τ := by rw [hw₀_eq]; simp
    obtain ⟨hw₀_in, hw₀_not⟩ := Finset.mem_sdiff.mp hw₀_mem
    have hw₀_notD : w₀ ∉ DVerts := by
      intro hwD
      apply hFull3D t₁ ht₁
      have hu := Finset.sdiff_union_of_subset hsub
      rw [hw₀_eq] at hu
      rw [← hu]
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rw [Finset.mem_singleton.mp hz1]; exact hwD
      · exact hsubD hz2
    have h1w : τ.1 ≠ w₀ := fun h => hw₀_not (by simp [dTriFinset, h])
    have h2w : τ.2.1 ≠ w₀ := fun h => hw₀_not (by simp [dTriFinset, h])
    have h3w : τ.2.2 ≠ w₀ := fun h => hw₀_not (by simp [dTriFinset, h])
    have hs1 := hS1 K₁.n t₁ (hTetCard4 t₁ ht₁)
    rcases hs1.2.2.1 τ.1 (hsub (by simp [dTriFinset])) τ.2.1 (hsub (by simp [dTriFinset]))
      τ.2.2 (hsub (by simp [dTriFinset])) w₀ hw₀_in h12 h13 h1w h23 h2w h3w with
      ⟨hf_t, hf_f, hdet_pos⟩ | ⟨hf_t, hf_f, hdet_neg⟩
    · left
      refine ⟨⟨ht₁, hsub, ?_⟩, hf_t, hf_f⟩
      intro w hw
      have hweq : w = w₀ := Finset.mem_singleton.mp (hw₀_eq ▸ hw)
      subst hweq
      refine ⟨hw₀_notD, ?_⟩
      simp only [↓reduceIte, diskTriSeedDet, hdet_pos K₁.pos]
      exact hDetPos t₁ ht₁
    · right
      refine ⟨⟨ht₁, hsub, ?_⟩, hf_t, hf_f⟩
      intro w hw
      have hweq : w = w₀ := Finset.mem_singleton.mp (hw₀_eq ▸ hw)
      subst hweq
      refine ⟨hw₀_notD, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, diskTriSeedDet, hdet_neg K₁.pos]
      linarith [hDetPos t₁ ht₁]

  have hSeedDichot : ∀ τ ∈ dTris, ∀ t₁ ∈ K₁.tets, dTriFinset τ ⊆ tetFinset t₁ →
      IsDiskSeedTet K₁ DVerts τ true t₁ ∨ IsDiskSeedTet K₁ DVerts τ false t₁ := by
    intro τ hτ t₁ ht₁ hsub
    rcases hSeedSub τ hτ t₁ ht₁ hsub with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inl h
    · exact Or.inr h

  have hSeedFaceIff : ∀ τ ∈ dTris, ∀ b : Bool, ∀ t₁ ∈ K₁.tets,
      IsDiskSeedTet K₁ DVerts τ b t₁ ↔
        (if b then zhTetHasOrientedFace t₁ τ.1 τ.2.2 τ.2.1 = true
         else zhTetHasOrientedFace t₁ τ.1 τ.2.1 τ.2.2 = true) := by
    intro τ hτ b t₁ ht₁
    constructor
    · intro hSeed
      rcases hSeedSub τ hτ t₁ ht₁ hSeed.2.1 with ⟨h_t, hf_t, _⟩ | ⟨h_f, _, hf_f⟩
      · cases b
        · exfalso
          have hsdiff : (tetFinset t₁ \ dTriFinset τ).Nonempty := by
            apply Finset.card_pos.mp
            have h := Finset.card_sdiff_add_card_eq_card hSeed.2.1
            rw [hTetCard4 t₁ ht₁, (hTriBasic τ hτ).2.2.2.1] at h; omega
          obtain ⟨w₀, hw₀⟩ := hsdiff
          have h1 := (h_t.2.2 w₀ hw₀).2
          have h2 := (hSeed.2.2 w₀ hw₀).2
          simp at h1 h2; linarith
        · simpa using hf_t
      · cases b
        · simpa using hf_f
        · exfalso
          have hsdiff : (tetFinset t₁ \ dTriFinset τ).Nonempty := by
            apply Finset.card_pos.mp
            have h := Finset.card_sdiff_add_card_eq_card hSeed.2.1
            rw [hTetCard4 t₁ ht₁, (hTriBasic τ hτ).2.2.2.1] at h; omega
          obtain ⟨w₀, hw₀⟩ := hsdiff
          have h1 := (h_f.2.2 w₀ hw₀).2
          have h2 := (hSeed.2.2 w₀ hw₀).2
          simp at h1 h2; linarith
    · intro hFace
      have hs1 := hS1 K₁.n t₁ (hTetCard4 t₁ ht₁)
      have hsub : dTriFinset τ ⊆ tetFinset t₁ := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hFace
          obtain ⟨h1, h2, h3, _, _, _⟩ := hs1.2.1 τ.1 τ.2.1 τ.2.2 hFace
          intro z hz; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · simp only [↓reduceIte] at hFace
          obtain ⟨h1, h3, h2, _, _, _⟩ := hs1.2.1 τ.1 τ.2.2 τ.2.1 hFace
          intro z hz; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
      rcases hSeedSub τ hτ t₁ ht₁ hsub with ⟨h_t, hf_t, hf_f⟩ | ⟨h_f, hf_t, hf_f⟩
      · cases b
        · simp [hf_f] at hFace
        · exact h_t
      · cases b
        · exact h_f
        · simp [hf_t] at hFace

  have hUniqSeed : ∀ τ ∈ dTris, ∀ b : Bool, ∀ ta tb,
      IsDiskSeedTet K₁ DVerts τ b ta → IsDiskSeedTet K₁ DVerts τ b tb → ta = tb := by
    intro τ hτ b ta tb hta htb
    by_contra hne
    have hfa := (hSeedFaceIff τ hτ b ta hta.1).mp hta
    have hfb := (hSeedFaceIff τ hτ b tb htb.1).mp htb
    cases b
    · simp at hfa hfb
      exact hFaceCancel ta hta.1 tb htb.1 hne τ.1 τ.2.1 τ.2.2 ⟨hfa, hfb⟩
    · simp at hfa hfb
      exact hFaceCancel ta hta.1 tb htb.1 hne τ.1 τ.2.2 τ.2.1 ⟨hfa, hfb⟩

  have hSeedExUniq : ∀ τ ∈ dTris, ∀ b : Bool, ∃! t₁, IsDiskSeedTet K₁ DVerts τ b t₁ := by
    intro τ hτ b
    have hcard3 := (hTriBasic τ hτ).2.2.2.1
    obtain ⟨hSimp, hNotBdry, _⟩ := hDiskTris τ hτ
    let Lτ := K₁.tets.filter (fun t => decide (dTriFinset τ ⊆ tetFinset t))
    have hLen12 : Lτ.length = 1 ∨ Lτ.length = 2 := hFaceDeg (dTriFinset τ) hcard3 hSimp
    have hLenNe1 : Lτ.length ≠ 1 := fun h1 => hNotBdry ⟨hcard3, h1⟩
    have hLen2 : Lτ.length = 2 := by omega
    have hLτ_nodup : Lτ.Nodup := hTetsNodup.filter _
    obtain ⟨tA, tB, hLτ_eq⟩ := List.length_eq_two.mp hLen2
    rw [hLτ_eq] at hLτ_nodup
    have htAB_ne : tA ≠ tB := (List.nodup_cons.mp hLτ_nodup).1 ∘ List.mem_singleton.mpr
    have htA_mem : tA ∈ Lτ := by rw [hLτ_eq]; simp
    have htB_mem : tB ∈ Lτ := by rw [hLτ_eq]; simp
    simp only [Lτ, List.mem_filter, decide_eq_true_eq] at htA_mem htB_mem
    have hEx : ∃ t₁, IsDiskSeedTet K₁ DVerts τ b t₁ := by
      rcases hSeedDichot τ hτ tA htA_mem.1 htA_mem.2 with hAt | hAf <;>
        rcases hSeedDichot τ hτ tB htB_mem.1 htB_mem.2 with hBt | hBf
      · exact absurd (hUniqSeed τ hτ true tA tB hAt hBt) htAB_ne
      · cases b
        · exact ⟨tB, hBf⟩
        · exact ⟨tA, hAt⟩
      · cases b
        · exact ⟨tA, hAf⟩
        · exact ⟨tB, hBt⟩
      · exact absurd (hUniqSeed τ hτ false tA tB hAf hBf) htAB_ne
    obtain ⟨t₁, ht₁⟩ := hEx
    exact ⟨t₁, ht₁, fun t' ht' => hUniqSeed τ hτ b t' t₁ ht' ht₁⟩

  have hSeedByUVC : ∀ τ ∈ dTris, ∀ u v c : Fin K₁.n,
      u ≠ v → u ≠ c → v ≠ c → dTriFinset τ = {u, v, c} →
      ∀ b : Bool, ∀ t ∈ K₁.tets,
      (0 < det2D (qPos v - qPos u) (qPos c - qPos u) →
        (IsDiskSeedTet K₁ DVerts τ b t ↔
          (if b then zhTetHasOrientedFace t u c v = true
           else zhTetHasOrientedFace t u v c = true))) ∧
      (det2D (qPos v - qPos u) (qPos c - qPos u) < 0 →
        (IsDiskSeedTet K₁ DVerts τ b t ↔
          (if b then zhTetHasOrientedFace t u v c = true
           else zhTetHasOrientedFace t u c v = true))) := by
    intro τ hτ u v c huv huc hvc hfin b t ht
    have hcyc := (hS1 K₁.n t (hTetCard4 t ht)).1
    have hs := hTriDetSign τ hτ u (by rw [hfin]; simp) v (by rw [hfin]; simp) c (by rw [hfin]; simp)
      huv huc hvc
    rw [hSeedFaceIff τ hτ b t ht]
    constructor
    · intro hpos
      rcases hs.1.mp hpos with h1 | h2 | h3
      · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
        rfl
      · rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
        rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
        have hc1 : zhTetHasOrientedFace t τ.2.1 τ.1 τ.2.2 = zhTetHasOrientedFace t τ.1 τ.2.2 τ.2.1 :=
          hcyc _ _ _
        have hc2 : zhTetHasOrientedFace t τ.2.1 τ.2.2 τ.1 = zhTetHasOrientedFace t τ.1 τ.2.1 τ.2.2 := by
          rw [hcyc, hcyc]
        cases b <;> simp [hc1, hc2]
      · rcases Prod.mk.inj h3 with ⟨rfl, h3'⟩
        rcases Prod.mk.inj h3' with ⟨rfl, rfl⟩
        have hc1 : zhTetHasOrientedFace t τ.2.2 τ.2.1 τ.1 = zhTetHasOrientedFace t τ.1 τ.2.2 τ.2.1 := by
          rw [hcyc, hcyc]
        have hc2 : zhTetHasOrientedFace t τ.2.2 τ.1 τ.2.1 = zhTetHasOrientedFace t τ.1 τ.2.1 τ.2.2 :=
          hcyc _ _ _
        cases b <;> simp [hc1, hc2]
    · intro hneg
      rcases hs.2.mp hneg with h1 | h2 | h3
      · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
        rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
        rfl
      · rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
        rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
        have hc1 : zhTetHasOrientedFace t τ.2.2 τ.2.1 τ.1 = zhTetHasOrientedFace t τ.1 τ.2.2 τ.2.1 := by
          rw [hcyc, hcyc]
        have hc2 : zhTetHasOrientedFace t τ.2.2 τ.1 τ.2.1 = zhTetHasOrientedFace t τ.1 τ.2.1 τ.2.2 :=
          hcyc _ _ _
        cases b <;> simp [hc1, hc2]
      · rcases Prod.mk.inj h3 with ⟨rfl, h3'⟩
        rcases Prod.mk.inj h3' with ⟨rfl, rfl⟩
        have hc1 : zhTetHasOrientedFace t τ.2.1 τ.1 τ.2.2 = zhTetHasOrientedFace t τ.1 τ.2.2 τ.2.1 :=
          hcyc _ _ _
        have hc2 : zhTetHasOrientedFace t τ.2.1 τ.2.2 τ.1 = zhTetHasOrientedFace t τ.1 τ.2.1 τ.2.2 := by
          rw [hcyc, hcyc]
        cases b <;> simp [hc1, hc2]

  have hSpokeCoh : ∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris, ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
      ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₁ →
      ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ₂ →
      ∀ b : Bool, ∀ t₁ t₂,
        IsDiskSeedTet K₁ DVerts τ₁ b t₁ →
        IsDiskSeedTet K₁ DVerts τ₂ b t₂ →
        Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t₁ t₂ := by
    classical
    intro τ₁ hτ₁ τ₂ hτ₂ u hu v hv huv hsub_uv₁ hsub_uv₂ b t₁ t₂ ht₁ ht₂
    let e : Finset (Fin K₁.n) := {u, v}
    have he_card : e.card = 2 := Finset.card_pair huv
    have hc₁_sdiff : (dTriFinset τ₁ \ e).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card (show e ⊆ dTriFinset τ₁ from hsub_uv₁)
      rw [(hTriBasic τ₁ hτ₁).2.2.2.1, he_card] at h; omega
    have hc₂_sdiff : (dTriFinset τ₂ \ e).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card (show e ⊆ dTriFinset τ₂ from hsub_uv₂)
      rw [(hTriBasic τ₂ hτ₂).2.2.2.1, he_card] at h; omega
    obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp hc₁_sdiff
    obtain ⟨c₂, hc₂_eq⟩ := Finset.card_eq_one.mp hc₂_sdiff
    have hc₁_mem : c₁ ∈ dTriFinset τ₁ \ e := by rw [hc₁_eq]; simp
    have hc₂_mem : c₂ ∈ dTriFinset τ₂ \ e := by rw [hc₂_eq]; simp
    have huc₁ : u ≠ c₁ := fun h => (Finset.mem_sdiff.mp hc₁_mem).2 (by simp [e, h])
    have hvc₁ : v ≠ c₁ := fun h => (Finset.mem_sdiff.mp hc₁_mem).2 (by simp [e, h])
    have huc₂ : u ≠ c₂ := fun h => (Finset.mem_sdiff.mp hc₂_mem).2 (by simp [e, h])
    have hvc₂ : v ≠ c₂ := fun h => (Finset.mem_sdiff.mp hc₂_mem).2 (by simp [e, h])
    have hf₁ : dTriFinset τ₁ = {u, v, c₁} := by
      have hu_eq := Finset.sdiff_union_of_subset hsub_uv₁
      rw [hc₁_eq] at hu_eq; ext z; rw [← hu_eq]; simp; tauto
    have hf₂ : dTriFinset τ₂ = {u, v, c₂} := by
      have hu_eq := Finset.sdiff_union_of_subset hsub_uv₂
      rw [hc₂_eq] at hu_eq; ext z; rw [← hu_eq]; simp; tauto
    by_cases hc₁₂ : c₁ = c₂
    · subst hc₁₂
      have hEqT : t₁ = t₂ := by
        by_contra hne
        have hs1 := hTriDetSign τ₁ hτ₁ u (by rw [hf₁]; simp) v (by rw [hf₁]; simp)
          c₁ (by rw [hf₁]; simp) huv huc₁ hvc₁
        have h6 : ((u, v, c₁) = τ₁ ∨ (u, v, c₁) = (τ₁.2.1, τ₁.2.2, τ₁.1) ∨
            (u, v, c₁) = (τ₁.2.2, τ₁.1, τ₁.2.1)) ∨
            ((u, v, c₁) = (τ₁.1, τ₁.2.2, τ₁.2.1) ∨ (u, v, c₁) = (τ₁.2.2, τ₁.2.1, τ₁.1) ∨
            (u, v, c₁) = (τ₁.2.1, τ₁.1, τ₁.2.2)) := by
          have hu' : u ∈ dTriFinset τ₁ := by rw [hf₁]; simp
          have hv' : v ∈ dTriFinset τ₁ := by rw [hf₁]; simp
          have hc' : c₁ ∈ dTriFinset τ₁ := by rw [hf₁]; simp
          simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu' hv' hc'
          rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
            rcases hc' with rfl | rfl | rfl <;> tauto
        rcases h6 with hp | hn
        · have hDpos := hs1.1.mpr hp
          have h1 := ((hSeedByUVC τ₁ hτ₁ u v c₁ huv huc₁ hvc₁ hf₁ b t₁ ht₁.1).1 hDpos).mp ht₁
          have h2 := ((hSeedByUVC τ₂ hτ₂ u v c₁ huv huc₁ hvc₁ hf₂ b t₂ ht₂.1).1 hDpos).mp ht₂
          cases b <;> simp at h1 h2
          · exact hFaceCancel t₁ ht₁.1 t₂ ht₂.1 hne u v c₁ ⟨h1, h2⟩
          · exact hFaceCancel t₁ ht₁.1 t₂ ht₂.1 hne u c₁ v ⟨h1, h2⟩
        · have hDneg := hs1.2.mpr hn
          have h1 := ((hSeedByUVC τ₁ hτ₁ u v c₁ huv huc₁ hvc₁ hf₁ b t₁ ht₁.1).2 hDneg).mp ht₁
          have h2 := ((hSeedByUVC τ₂ hτ₂ u v c₁ huv huc₁ hvc₁ hf₂ b t₂ ht₂.1).2 hDneg).mp ht₂
          cases b <;> simp at h1 h2
          · exact hFaceCancel t₁ ht₁.1 t₂ ht₂.1 hne u c₁ v ⟨h1, h2⟩
          · exact hFaceCancel t₁ ht₁.1 t₂ ht₂.1 hne u v c₁ ⟨h1, h2⟩
      rw [hEqT]
    · have hPosNeg : ∀ (σ₁ σ₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n) (x₁ x₂ : Fin K₁.n)
          (s₁ s₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
          σ₁ ∈ dTris → σ₂ ∈ dTris →
          u ≠ x₁ → v ≠ x₁ → u ≠ x₂ → v ≠ x₂ → x₁ ≠ x₂ →
          dTriFinset σ₁ = {u, v, x₁} → dTriFinset σ₂ = {u, v, x₂} →
          0 < det2D (qPos v - qPos u) (qPos x₁ - qPos u) →
          det2D (qPos v - qPos u) (qPos x₂ - qPos u) < 0 →
          IsDiskSeedTet K₁ DVerts σ₁ b s₁ →
          IsDiskSeedTet K₁ DVerts σ₂ b s₂ →
          Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) s₁ s₂ := by
        intro σ₁ σ₂ x₁ x₂ s₁ s₂ hσ₁ hσ₂ hux₁ hvx₁ hux₂ hvx₂ hx₁₂ hfin₁ hfin₂ hD₁_pos hD₂_neg hs₁ hs₂
        obtain ⟨_, hNotBdrySeg, hAtMost2⟩ :=
          hShared2D σ₁ hσ₁ σ₂ hσ₂ u hu v hv x₁ x₂ huv hx₁₂ hfin₁ hfin₂
        have he_sub_σ₁ : e ⊆ dTriFinset σ₁ := by
          rw [hfin₁]; intro z hz; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> tauto
        have he_sub_s₁ : e ⊆ tetFinset s₁ := le_trans he_sub_σ₁ hs₁.2.1
        have he_sub_σ₂ : e ⊆ dTriFinset σ₂ := by
          rw [hfin₂]; intro z hz; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> tauto
        have he_sub_s₂ : e ⊆ tetFinset s₂ := le_trans he_sub_σ₂ hs₂.2.1
        have he_simp : K₁.isSimplexOf e := ⟨⟨u, by simp [e]⟩, s₁, hs₁.1, he_sub_s₁⟩
        have hNotBdryE : ¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f := by
          intro hB
          exact hNotBdrySeg ((hEdgeProp u hu v hv huv ⟨σ₁, hσ₁, he_sub_σ₁⟩).mp hB)
        let lkEdges := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
        let lkVerts := Finset.univ.filter (fun z => ∃ s ∈ lkEdges, z ∈ s)
        have hLkProps := hEdgeLink e he_card he_simp
        have hLkConn : IsSimpleGraphConn lkVerts lkEdges := hLkProps.1
        have hLkDeg2 : ∀ z ∈ lkVerts, (lkEdges.filter (fun s => decide (z ∈ s))).length = 2 :=
          hLkProps.2.2 hNotBdryE
        have hLkNodup : lkEdges.Nodup := by
          refine List.Nodup.map_on ?_ (hTetsNodup.filter _)
          intro ta hta tb htb heq_sdiff
          simp only [List.mem_filter, decide_eq_true_eq] at hta htb
          apply hTetEq hta.1 htb.1
          have hua := Finset.sdiff_union_of_subset hta.2
          have hub := Finset.sdiff_union_of_subset htb.2
          rw [← hua, heq_sdiff, hub]
        have hLkCardSub : ∀ s ∈ lkEdges, s.card = 2 ∧ s ⊆ lkVerts := by
          intro s hs
          have hs_orig := hs
          simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hs_orig
          obtain ⟨t, ⟨ht_mem, he_sub_t⟩, rfl⟩ := hs_orig
          refine ⟨?_, ?_⟩
          · have h := Finset.card_sdiff_add_card_eq_card he_sub_t
            rw [hTetCard4 t ht_mem, he_card] at h; omega
          · intro z hz
            simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨tetFinset t \ e, hs, hz⟩
        have hw₁_sdiff : (tetFinset s₁ \ dTriFinset σ₁).card = 1 := by
          have h := Finset.card_sdiff_add_card_eq_card hs₁.2.1
          rw [hTetCard4 s₁ hs₁.1, (hTriBasic σ₁ hσ₁).2.2.2.1] at h; omega
        obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hw₁_sdiff
        have hw₁_mem : w₁ ∈ tetFinset s₁ \ dTriFinset σ₁ := by rw [hw₁_eq]; simp
        have hw₁_notD : w₁ ∉ DVerts := (hs₁.2.2 w₁ hw₁_mem).1
        have hs₁_fin : tetFinset s₁ = {u, v, x₁, w₁} := by
          have hu_eq := Finset.sdiff_union_of_subset hs₁.2.1
          rw [hw₁_eq, hfin₁] at hu_eq
          ext z; rw [← hu_eq]; simp; tauto
        have huw₁ : u ≠ w₁ := fun h => hw₁_notD (h ▸ hu)
        have hvw₁ : v ≠ w₁ := fun h => hw₁_notD (h ▸ hv)
        have hx₁w₁ : x₁ ≠ w₁ := by
          intro h
          have hx₁_D : x₁ ∈ DVerts := (hTriBasic σ₁ hσ₁).2.2.2.2 (by rw [hfin₁]; simp)
          exact hw₁_notD (h ▸ hx₁_D)
        have hx₂_D : x₂ ∈ DVerts := (hTriBasic σ₂ hσ₂).2.2.2.2 (by rw [hfin₂]; simp)
        have hw₁x₂ : w₁ ≠ x₂ := fun h => hw₁_notD (h ▸ hx₂_D)
        have hs₁_sdiff_e : tetFinset s₁ \ e = {x₁, w₁} := by
          rw [hs₁_fin]
          ext z
          simp only [e, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hne⟩
            · exact absurd (Or.inl rfl) hne
            · exact absurd (Or.inr rfl) hne
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨by tauto, by simp [hux₁.symm, hvx₁.symm]⟩
            · exact ⟨by tauto, by simp [huw₁.symm, hvw₁.symm]⟩
        have he₀_lk : ({x₁, w₁} : Finset (Fin K₁.n)) ∈ lkEdges := by
          rw [← hs₁_sdiff_e]
          simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨s₁, ⟨hs₁.1, he_sub_s₁⟩, rfl⟩
        have hx₁_lk : x₁ ∈ lkVerts := (hLkCardSub _ he₀_lk).2 (by simp)
        have hw₁_lk : w₁ ∈ lkVerts := (hLkCardSub _ he₀_lk).2 (by simp)
        have hx₂_lk : x₂ ∈ lkVerts := by
          have hs₂_lk : tetFinset s₂ \ e ∈ lkEdges := by
            simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨s₂, ⟨hs₂.1, he_sub_s₂⟩, rfl⟩
          refine (hLkCardSub _ hs₂_lk).2 ?_
          rw [Finset.mem_sdiff]
          exact ⟨hs₂.2.1 (by rw [hfin₂]; simp), by simp [e, hux₂.symm, hvx₂.symm]⟩
        obtain ⟨m, arcFn, hArcInj, hArc0, hArc1, hArcEnd, hArcEdge⟩ :=
          hS4 K₁.n lkVerts lkEdges hLkNodup hLkCardSub hLkConn hLkDeg2
            x₁ hx₁_lk w₁ hw₁_lk x₂ hx₂_lk he₀_lk hx₁₂ hw₁x₂
        clear hS4 hLkNodup hLkCardSub hLkConn hLkDeg2 hx₁_lk hw₁_lk hx₂_lk he₀_lk
        have hExTetAt : ∃ tetAt : ℕ → Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n,
            ∀ r < m + 2,
              tetAt r ∈ K₁.tets ∧ e ⊆ tetFinset (tetAt r) ∧
                tetFinset (tetAt r) \ e = {arcFn r, arcFn (r + 1)} := by
          have hPerR : ∀ r < m + 2,
              ∃ t ∈ K₁.tets, e ⊆ tetFinset t ∧ tetFinset t \ e = {arcFn r, arcFn (r + 1)} := by
            intro r hr
            have hm_edge := hArcEdge r hr
            simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hm_edge
            obtain ⟨t, ⟨ht_mem, he_sub_t⟩, hs_eq⟩ := hm_edge
            exact ⟨t, ht_mem, he_sub_t, hs_eq⟩
          refine ⟨fun r => if hr : r < m + 2 then Classical.choose (hPerR r hr) else s₁, ?_⟩
          intro r hr
          dsimp only
          rw [dif_pos hr]
          exact Classical.choose_spec (hPerR r hr)
        obtain ⟨tetAt, hTetAtSpec⟩ := hExTetAt
        clear lkVerts lkEdges hArcEdge
        have hTetAtFin : ∀ r < m + 2,
            tetFinset (tetAt r) = {u, v, arcFn r, arcFn (r + 1)} := by
          intro r hr
          obtain ⟨_, he_sub_i, hsdiff_i⟩ := hTetAtSpec r hr
          have hu_eq := Finset.sdiff_union_of_subset he_sub_i
          rw [hsdiff_i] at hu_eq
          ext z; rw [← hu_eq]; simp [e]; tauto
        have hArcNotE : ∀ k < m + 3, arcFn k ∉ e := by
          intro k hk
          by_cases hk2 : k < m + 2
          · have hm_in : arcFn k ∈ tetFinset (tetAt k) \ e := by
              rw [(hTetAtSpec k hk2).2.2]; simp
            exact (Finset.mem_sdiff.mp hm_in).2
          · have hk_eq : k = m + 2 := by omega
            subst hk_eq
            rw [hArcEnd]
            simp [e, hux₂.symm, hvx₂.symm]
        have hTetAt0 : tetAt 0 = s₁ := by
          have h0 : 0 < m + 2 := Nat.zero_lt_succ _
          apply hTetEq (hTetAtSpec 0 h0).1 hs₁.1
          rw [hTetAtFin 0 h0, hs₁_fin, hArc0, hArc1]
        have hMidNotD : ∀ r : ℕ, r + 1 < m + 2 → arcFn (r + 1) ∉ DVerts := by
          intro r hr hInD
          have hr_lt : r < m + 2 := Nat.lt_of_succ_lt hr
          have hr1_lt3 : r + 1 < m + 3 := Nat.lt_succ_of_lt hr
          have hy_not_e : arcFn (r + 1) ∉ e := hArcNotE (r + 1) hr1_lt3
          have huy : u ≠ arcFn (r + 1) := fun h => hy_not_e (by simp [e, h])
          have hvy : v ≠ arcFn (r + 1) := fun h => hy_not_e (by simp [e, h])
          have hfy_card : ({u, v, arcFn (r + 1)} : Finset (Fin K₁.n)).card = 3 := by
            simp [huv, huy, hvy]
          have hfy_subD : ({u, v, arcFn (r + 1)} : Finset (Fin K₁.n)) ⊆ DVerts := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have hfy_sub_tet : ({u, v, arcFn (r + 1)} : Finset (Fin K₁.n)) ⊆ tetFinset (tetAt r) := by
            rw [hTetAtFin r hr_lt]
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl <;> tauto
          have hfy_simp : K₁.isSimplexOf {u, v, arcFn (r + 1)} :=
            ⟨⟨u, by simp⟩, tetAt r, (hTetAtSpec r hr_lt).1, hfy_sub_tet⟩
          obtain ⟨τ₃, hτ₃, hfy_eq⟩ := hFull2D {u, v, arcFn (r + 1)} hfy_card hfy_subD hfy_simp
          have he_sub_τ₃ : e ⊆ dTriFinset τ₃ := by
            rw [← hfy_eq]
            intro z hz; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl <;> tauto
          rcases hAtMost2 τ₃ hτ₃ he_sub_τ₃ with h31 | h32
          · rw [← hfy_eq, hfin₁] at h31
            have hy_mem : arcFn (r + 1) ∈ ({u, v, x₁} : Finset (Fin K₁.n)) := by
              rw [← h31]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with h | h | hy_x₁
            · exact huy h.symm
            · exact hvy h.symm
            · have heq_idx := hArcInj (r + 1) hr1_lt3 0 (Nat.zero_lt_succ _)
                (by rw [hy_x₁, hArc0])
              exact Nat.succ_ne_zero r heq_idx
          · rw [← hfy_eq, hfin₂] at h32
            have hy_mem : arcFn (r + 1) ∈ ({u, v, x₂} : Finset (Fin K₁.n)) := by
              rw [← h32]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
            rcases hy_mem with h | h | hy_x₂
            · exact huy h.symm
            · exact hvy h.symm
            · have heq_idx := hArcInj (r + 1) hr1_lt3 (m + 2) (Nat.lt_succ_self _)
                (by rw [hy_x₂, hArcEnd])
              omega
        have hAdjNe : ∀ r : ℕ, r + 1 < m + 2 → tetAt r ≠ tetAt (r + 1) := by
          intro r hr heq
          have hr_lt : r < m + 2 := Nat.lt_of_succ_lt hr
          have hs_eq : tetFinset (tetAt (r + 1)) \ e = tetFinset (tetAt r) \ e := by rw [heq]
          rw [(hTetAtSpec (r + 1) hr).2.2, (hTetAtSpec r hr_lt).2.2] at hs_eq
          have hm_in : arcFn (r + 2) ∈ ({arcFn r, arcFn (r + 1)} : Finset (Fin K₁.n)) := by
            rw [← hs_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
          rcases hm_in with h1 | h2
          · have := hArcInj (r + 2) (Nat.succ_lt_succ hr) r (Nat.lt_succ_of_lt hr_lt) h1; omega
          · have := hArcInj (r + 2) (Nat.succ_lt_succ hr) (r + 1) (Nat.lt_succ_of_lt hr) h2; omega
        have hAdjStep : ∀ r : ℕ, r + 1 < m + 2 →
            NonDiskDualStep K₁ DVerts u (tetAt r) (tetAt (r + 1)) := by
          intro r hr
          have hr_lt : r < m + 2 := Nat.lt_of_succ_lt hr
          have hy_not_e : arcFn (r + 1) ∉ e := hArcNotE (r + 1) (Nat.lt_succ_of_lt hr)
          have huy : u ≠ arcFn (r + 1) := fun h => hy_not_e (by simp [e, h])
          have hvy : v ≠ arcFn (r + 1) := fun h => hy_not_e (by simp [e, h])
          have h3_sub : ({u, v, arcFn (r + 1)} : Finset (Fin K₁.n)) ⊆
              tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1)) := by
            rw [hTetAtFin r hr_lt, hTetAtFin (r + 1) hr]
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [Finset.mem_inter]
            rcases hz with rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
          have h3_card : ({u, v, arcFn (r + 1)} : Finset (Fin K₁.n)).card = 3 := by
            simp [huv, huy, hvy]
          have hle_lo : 3 ≤ (tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1))).card := by
            rw [← h3_card]; exact Finset.card_le_card h3_sub
          have hle_hi : (tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1))).card ≤ 4 := by
            rw [← hTetCard4 (tetAt r) (hTetAtSpec r hr_lt).1]
            exact Finset.card_le_card Finset.inter_subset_left
          have hcard_ne4 : (tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1))).card ≠ 4 := by
            intro hc4
            have heq0 : tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1)) = tetFinset (tetAt r) :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left
                (by rw [hc4, hTetCard4 (tetAt r) (hTetAtSpec r hr_lt).1])
            have heq1 : tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1)) = tetFinset (tetAt (r + 1)) :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                (by rw [hc4, hTetCard4 (tetAt (r + 1)) (hTetAtSpec (r + 1) hr).1])
            exact hAdjNe r hr (hTetEq (hTetAtSpec r hr_lt).1 (hTetAtSpec (r + 1) hr).1
              (heq0.symm.trans heq1))
          have hcard_eq3 : (tetFinset (tetAt r) ∩ tetFinset (tetAt (r + 1))).card = 3 := by
            clear * - hle_lo hle_hi hcard_ne4; omega
          refine ⟨(hTetAtSpec r hr_lt).1, (hTetAtSpec (r + 1) hr).1,
            (hTetAtSpec r hr_lt).2.1 (by simp [e]), (hTetAtSpec (r + 1) hr).2.1 (by simp [e]),
            hcard_eq3, ?_⟩
          intro hSubD
          exact hMidNotD r hr (hSubD (h3_sub (by simp)))
        have hOriProp : ∀ r < m + 2,
            (if b then zhTetHasOrientedFace (tetAt r) u v (arcFn (r + 1)) = true
             else zhTetHasOrientedFace (tetAt r) u (arcFn (r + 1)) v = true) := by
          intro r
          induction r with
          | zero =>
            intro _
            rw [hTetAt0, hArc1]
            have hSeed0 :=
              ((hSeedByUVC σ₁ hσ₁ u v x₁ huv hux₁ hvx₁ hfin₁ b s₁ hs₁.1).1 hD₁_pos).mp hs₁
            have hflip0 := (hS1 K₁.n s₁ (hTetCard4 s₁ hs₁.1)).2.2.2
            have hu_in : u ∈ tetFinset s₁ := by rw [hs₁_fin]; simp
            have hv_in : v ∈ tetFinset s₁ := by rw [hs₁_fin]; simp
            have hx₁_in : x₁ ∈ tetFinset s₁ := by rw [hs₁_fin]; simp
            have hw₁_in : w₁ ∈ tetFinset s₁ := by rw [hs₁_fin]; simp
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hSeed0 ⊢
              rw [hflip0 u hu_in v hv_in w₁ hw₁_in x₁ hx₁_in huv huw₁ hux₁ hvw₁ hvx₁ hx₁w₁.symm]
              exact hSeed0
            · simp only [↓reduceIte] at hSeed0 ⊢
              rw [← hflip0 u hu_in v hv_in x₁ hx₁_in w₁ hw₁_in huv hux₁ huw₁ hvx₁ hvw₁ hx₁w₁]
              exact hSeed0
          | succ r ih =>
            intro hr
            have hr_lt : r < m + 2 := Nat.lt_of_succ_lt hr
            have hprev := ih hr_lt
            have ht_ne : tetAt r ≠ tetAt (r + 1) := hAdjNe r hr
            have hy_not_e : arcFn (r + 1) ∉ e := hArcNotE (r + 1) (Nat.lt_succ_of_lt hr)
            have hz_not_e : arcFn (r + 2) ∉ e := hArcNotE (r + 2) (Nat.succ_lt_succ hr)
            have huy : u ≠ arcFn (r + 1) := fun h => hy_not_e (by simp [e, h])
            have hvy : v ≠ arcFn (r + 1) := fun h => hy_not_e (by simp [e, h])
            have huz : u ≠ arcFn (r + 2) := fun h => hz_not_e (by simp [e, h])
            have hvz : v ≠ arcFn (r + 2) := fun h => hz_not_e (by simp [e, h])
            have hyz : arcFn (r + 1) ≠ arcFn (r + 2) := fun h => by
              have heq := hArcInj (r + 1) (Nat.lt_succ_of_lt hr) (r + 2) (Nat.succ_lt_succ hr) h
              exact Nat.ne_of_lt (Nat.lt_succ_self (r + 1)) heq
            have hu_in : u ∈ tetFinset (tetAt (r + 1)) := by rw [hTetAtFin (r + 1) hr]; simp
            have hv_in : v ∈ tetFinset (tetAt (r + 1)) := by rw [hTetAtFin (r + 1) hr]; simp
            have hy_in : arcFn (r + 1) ∈ tetFinset (tetAt (r + 1)) := by
              rw [hTetAtFin (r + 1) hr]; simp
            have hz_in : arcFn (r + 2) ∈ tetFinset (tetAt (r + 1)) := by
              rw [hTetAtFin (r + 1) hr]; simp
            have hs1_i₁ := hS1 K₁.n (tetAt (r + 1)) (hTetCard4 (tetAt (r + 1)) (hTetAtSpec (r + 1) hr).1)
            have hdich := hs1_i₁.2.2.1 u hu_in v hv_in (arcFn (r + 1)) hy_in (arcFn (r + 2)) hz_in
              huv huy huz hvy hvz hyz
            have hflip := hs1_i₁.2.2.2
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at hprev ⊢
              have hnot : zhTetHasOrientedFace (tetAt (r + 1)) u (arcFn (r + 1)) v ≠ true :=
                fun hbad => hFaceCancel (tetAt r) (hTetAtSpec r hr_lt).1
                  (tetAt (r + 1)) (hTetAtSpec (r + 1) hr).1 ht_ne u (arcFn (r + 1)) v ⟨hprev, hbad⟩
              have h_uvy : zhTetHasOrientedFace (tetAt (r + 1)) u v (arcFn (r + 1)) = true := by
                rcases hdich with ⟨hbad, _, _⟩ | ⟨_, hok, _⟩
                · exact absurd hbad hnot
                · exact hok
              rw [hflip u hu_in v hv_in (arcFn (r + 2)) hz_in (arcFn (r + 1)) hy_in
                huv huz huy hvz hvy hyz.symm]
              exact h_uvy
            · simp only [↓reduceIte] at hprev ⊢
              have hnot : zhTetHasOrientedFace (tetAt (r + 1)) u v (arcFn (r + 1)) ≠ true :=
                fun hbad => hFaceCancel (tetAt r) (hTetAtSpec r hr_lt).1
                  (tetAt (r + 1)) (hTetAtSpec (r + 1) hr).1 ht_ne u v (arcFn (r + 1)) ⟨hprev, hbad⟩
              have h_uyv : zhTetHasOrientedFace (tetAt (r + 1)) u (arcFn (r + 1)) v = true := by
                rcases hdich with ⟨hok, _, _⟩ | ⟨_, hbad, _⟩
                · exact hok
                · exact absurd hbad hnot
              rw [← hflip u hu_in v hv_in (arcFn (r + 1)) hy_in (arcFn (r + 2)) hz_in
                huv huy huz hvy hvz hyz]
              exact h_uyv
        have hTetAtLast : tetAt (m + 1) = s₂ := by
          have hm1_lt : m + 1 < m + 2 := Nat.lt_succ_self (m + 1)
          have hori_last := hOriProp (m + 1) hm1_lt
          rw [show (m + 1) + 1 = m + 2 from rfl, hArcEnd] at hori_last
          have hs₂_cand : IsDiskSeedTet K₁ DVerts σ₂ b (tetAt (m + 1)) :=
            ((hSeedByUVC σ₂ hσ₂ u v x₂ huv hux₂ hvx₂ hfin₂ b (tetAt (m + 1))
              (hTetAtSpec (m + 1) hm1_lt).1).2 hD₂_neg).mpr hori_last
          exact hUniqSeed σ₂ hσ₂ b (tetAt (m + 1)) s₂ hs₂_cand hs₂
        have hWalkIdx : ∀ r < m + 2,
            Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) (tetAt 0) (tetAt r) := by
          intro r
          induction r with
          | zero => intro _; exact Relation.ReflTransGen.refl
          | succ r ih =>
            intro hr
            exact (ih (Nat.lt_of_succ_lt hr)).tail (hAdjStep r hr)
        have hFullWalk := hWalkIdx (m + 1) (Nat.lt_succ_self (m + 1))
        rwa [hTetAt0, hTetAtLast] at hFullWalk
      obtain ⟨hProdNeg, _, _⟩ := hShared2D τ₁ hτ₁ τ₂ hτ₂ u hu v hv c₁ c₂ huv hc₁₂ hf₁ hf₂
      rcases lt_trichotomy (det2D (qPos v - qPos u) (qPos c₁ - qPos u)) 0 with
        hD₁_neg | hD₁_zero | hD₁_pos
      · have hD₂_pos : 0 < det2D (qPos v - qPos u) (qPos c₂ - qPos u) := by nlinarith
        exact hPathSymm (hPosNeg τ₂ τ₁ c₂ c₁ t₂ t₁ hτ₂ hτ₁ huc₂ hvc₂ huc₁ hvc₁
          (Ne.symm hc₁₂) hf₂ hf₁ hD₂_pos hD₁_neg ht₂ ht₁)
      · rw [hD₁_zero, zero_mul] at hProdNeg; exact absurd hProdNeg (lt_irrefl 0)
      · have hD₂_neg : det2D (qPos v - qPos u) (qPos c₂ - qPos u) < 0 := by nlinarith
        exact hPosNeg τ₁ τ₂ c₁ c₂ t₁ t₂ hτ₁ hτ₂ huc₁ hvc₁ huc₂ hvc₂ hc₁₂
          hf₁ hf₂ hD₁_pos hD₂_neg ht₁ ht₂

  have hSharedEdgeSync : ∀ t ∈ K₁.tets, ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
      u ∈ tetFinset t → v ∈ tetFinset t →
      ∃ τ ∈ dTris, ∃ b : Bool, ∃ t_seed,
        ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ ∧
        IsDiskSeedTet K₁ DVerts τ b t_seed ∧
        Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_seed t ∧
        Relation.ReflTransGen (NonDiskDualStep K₁ DVerts v) t_seed t := by
    intro t ht u hu v hv huv hut hvt
    let e : Finset (Fin K₁.n) := {u, v}
    have he_card : e.card = 2 := Finset.card_pair huv
    have he_sub_t : e ⊆ tetFinset t := by
      intro z hz; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have he_simp : K₁.isSimplexOf e := ⟨⟨u, by simp [e]⟩, t, ht, he_sub_t⟩
    obtain ⟨τ₀, hτ₀, he_sub_τ₀⟩ := hFull1D u hu v hv huv he_simp
    have hc₀_sdiff : (dTriFinset τ₀ \ e).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card (show e ⊆ dTriFinset τ₀ from he_sub_τ₀)
      rw [(hTriBasic τ₀ hτ₀).2.2.2.1, he_card] at h; omega
    obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hc₀_sdiff
    have hc₀_mem : c₀ ∈ dTriFinset τ₀ \ e := by rw [hc₀_eq]; simp
    have hτ₀_fin : dTriFinset τ₀ = insert c₀ e := by
      have hu_eq := Finset.sdiff_union_of_subset (show e ⊆ dTriFinset τ₀ from he_sub_τ₀)
      rw [hc₀_eq] at hu_eq
      ext z; rw [← hu_eq]; simp [e]; tauto
    obtain ⟨_, t₀, ht₀, hτ₀_sub_t₀⟩ := (hDiskTris τ₀ hτ₀).1
    have he_sub_t₀ : e ⊆ tetFinset t₀ := le_trans he_sub_τ₀ hτ₀_sub_t₀
    have hc₀_t₀ : c₀ ∈ tetFinset t₀ \ e := by
      rw [Finset.mem_sdiff]
      exact ⟨hτ₀_sub_t₀ (by rw [hτ₀_fin]; simp), (Finset.mem_sdiff.mp hc₀_mem).2⟩
    let lkEdges := (K₁.tets.filter (fun t' => decide (e ⊆ tetFinset t'))).map (fun t' => tetFinset t' \ e)
    let lkVerts := Finset.univ.filter (fun z => ∃ s ∈ lkEdges, z ∈ s)
    have hLkConn : IsSimpleGraphConn lkVerts lkEdges := (hEdgeLink e he_card he_simp).1
    have hc₀_lk : c₀ ∈ lkVerts := by
      simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨tetFinset t₀ \ e, ⟨t₀, ⟨ht₀, he_sub_t₀⟩, rfl⟩, hc₀_t₀⟩
    have ht_sdiff_pos : 0 < (tetFinset t \ e).card := by
      have h := Finset.card_sdiff_add_card_eq_card he_sub_t
      rw [hTetCard4 t ht, he_card] at h; omega
    obtain ⟨z_end, hz_end⟩ := Finset.card_pos.mp ht_sdiff_pos
    have hz_end_lk : z_end ∈ lkVerts := by
      simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨tetFinset t \ e, ⟨t, ⟨ht, he_sub_t⟩, rfl⟩, hz_end⟩
    let GoodE : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Prop := fun t_cur =>
      ∃ τ ∈ dTris, ∃ t_seed ∈ K₁.tets,
        e ⊆ dTriFinset τ ∧ dTriFinset τ ⊆ tetFinset t_seed ∧
        Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_seed t_cur ∧
        Relation.ReflTransGen (NonDiskDualStep K₁ DVerts v) t_seed t_cur
    have hSameE : ∀ (z : Fin K₁.n) (ta tb : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        ta ∈ K₁.tets → tb ∈ K₁.tets →
        e ⊆ tetFinset ta → e ⊆ tetFinset tb →
        z ∈ tetFinset ta \ e → z ∈ tetFinset tb \ e →
        GoodE ta → GoodE tb := by
      intro z ta tb hta htb he_a he_b hz_a hz_b hGoodA
      obtain ⟨hz_in_a, hz_not_e⟩ := Finset.mem_sdiff.mp hz_a
      obtain ⟨hz_in_b, _⟩ := Finset.mem_sdiff.mp hz_b
      let fz : Finset (Fin K₁.n) := insert z e
      have hfz_card : fz.card = 3 := by
        rw [Finset.card_insert_of_notMem hz_not_e, he_card]
      have hfz_sub_b : fz ⊆ tetFinset tb := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxe
        · exact hz_in_b
        · exact he_b hxe
      by_cases hzD : z ∈ DVerts
      · have hfz_subD : fz ⊆ DVerts := by
          intro x hx; simp only [fz, e, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hfz_simp : K₁.isSimplexOf fz := ⟨⟨z, by simp [fz]⟩, tb, htb, hfz_sub_b⟩
        obtain ⟨τ_new, hτ_new, hfz_eq⟩ := hFull2D fz hfz_card hfz_subD hfz_simp
        refine ⟨τ_new, hτ_new, tb, htb, ?_, hfz_eq ▸ hfz_sub_b,
          Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
        rw [← hfz_eq]; intro x hx; exact Finset.mem_insert_of_mem hx
      · have hfz_sub_inter : fz ⊆ tetFinset ta ∩ tetFinset tb := by
          intro x hx; rw [Finset.mem_inter]
          rcases Finset.mem_insert.mp hx with rfl | hxe
          · exact ⟨hz_in_a, hz_in_b⟩
          · exact ⟨he_a hxe, he_b hxe⟩
        have hle_lo : 3 ≤ (tetFinset ta ∩ tetFinset tb).card := by
          rw [← hfz_card]; exact Finset.card_le_card hfz_sub_inter
        have hle_hi : (tetFinset ta ∩ tetFinset tb).card ≤ 4 := by
          rw [← hTetCard4 ta hta]; exact Finset.card_le_card Finset.inter_subset_left
        have h3_or_4 : (tetFinset ta ∩ tetFinset tb).card = 3 ∨
            (tetFinset ta ∩ tetFinset tb).card = 4 := by
          clear * - hle_lo hle_hi; omega
        rcases h3_or_4 with hc3 | hc4
        · have hnotD : ¬ (tetFinset ta ∩ tetFinset tb ⊆ DVerts) := fun hSubD =>
            hzD (hSubD (Finset.mem_inter.mpr ⟨hz_in_a, hz_in_b⟩))
          have hStepU : NonDiskDualStep K₁ DVerts u ta tb :=
            ⟨hta, htb, he_a (by simp [e]), he_b (by simp [e]), hc3, hnotD⟩
          have hStepV : NonDiskDualStep K₁ DVerts v ta tb :=
            ⟨hta, htb, he_a (by simp [e]), he_b (by simp [e]), hc3, hnotD⟩
          obtain ⟨τ, hτ, t_seed, ht_seed, he_τ, hτ_seed, hpu, hpv⟩ := hGoodA
          exact ⟨τ, hτ, t_seed, ht_seed, he_τ, hτ_seed, hpu.tail hStepU, hpv.tail hStepV⟩
        · have heq_a : tetFinset ta ∩ tetFinset tb = tetFinset ta :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc4, hTetCard4 ta hta])
          have heq_b : tetFinset ta ∩ tetFinset tb = tetFinset tb :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc4, hTetCard4 tb htb])
          rw [← hTetEq hta htb (heq_a.symm.trans heq_b)]
          exact hGoodA
    have hWalkE : ∀ {x y : Fin K₁.n},
        Relation.ReflTransGen (fun a c => ∃ s ∈ lkEdges, a ∈ s ∧ c ∈ s) x y →
        (∀ tx ∈ K₁.tets, e ⊆ tetFinset tx → x ∈ tetFinset tx \ e → GoodE tx) →
        ∀ ty ∈ K₁.tets, e ⊆ tetFinset ty → y ∈ tetFinset ty \ e → GoodE ty := by
      intro x y hxy hBase
      induction hxy with
      | refl => exact hBase
      | tail _ hstep ih =>
        rintro ty hty he_ty hy_ty
        obtain ⟨s, hs_mem, hp_s, hq_s⟩ := hstep
        simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hs_mem
        obtain ⟨t_mid, ⟨ht_mid, he_mid⟩, rfl⟩ := hs_mem
        exact hSameE _ t_mid ty ht_mid hty he_mid he_ty hq_s hy_ty (ih t_mid ht_mid he_mid hp_s)
    have hBaseE : ∀ tx ∈ K₁.tets, e ⊆ tetFinset tx → c₀ ∈ tetFinset tx \ e → GoodE tx := by
      intro tx htx he_tx hc₀_tx
      refine ⟨τ₀, hτ₀, tx, htx, he_sub_τ₀, ?_, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      rw [hτ₀_fin]
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hze
      · exact (Finset.mem_sdiff.mp hc₀_tx).1
      · exact he_tx hze
    obtain ⟨τ, hτ, t_seed, ht_seed, he_τ, hτ_seed, hpu, hpv⟩ :=
      hWalkE (hLkConn.2 c₀ hc₀_lk z_end hz_end_lk) hBaseE t ht he_sub_t hz_end
    rcases hSeedDichot τ hτ t_seed ht_seed hτ_seed with hs_t | hs_f
    · exact ⟨τ, hτ, true, t_seed, he_τ, hs_t, hpu, hpv⟩
    · exact ⟨τ, hτ, false, t_seed, he_τ, hs_f, hpu, hpv⟩

  have hAllReachSeed : ∀ u ∈ DVerts, ∀ t ∈ K₁.tets, u ∈ tetFinset t →
      ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ b : Bool, ∃ t_seed,
        IsDiskSeedTet K₁ DVerts τ b t_seed ∧
        Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_seed t := by
    intro u hu t ht hut
    let GoodU : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Prop := fun t_cur =>
      ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ t_seed ∈ K₁.tets,
        dTriFinset τ ⊆ tetFinset t_seed ∧
        Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_seed t_cur
    have hStep3U : ∀ (ta tb : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        ta ∈ K₁.tets → tb ∈ K₁.tets →
        u ∈ tetFinset ta → u ∈ tetFinset tb →
        3 ≤ (tetFinset ta ∩ tetFinset tb).card →
        GoodU ta → GoodU tb := by
      intro ta tb hta htb hu_a hu_b hle3 hGoodA
      have hle4 : (tetFinset ta ∩ tetFinset tb).card ≤ 4 := by
        rw [← hTetCard4 ta hta]; exact Finset.card_le_card Finset.inter_subset_left
      have h3_or_4 : (tetFinset ta ∩ tetFinset tb).card = 3 ∨
          (tetFinset ta ∩ tetFinset tb).card = 4 := by
        clear * - hle3 hle4; omega
      rcases h3_or_4 with hc3 | hc4
      · let f := tetFinset ta ∩ tetFinset tb
        by_cases hfD : f ⊆ DVerts
        · have hu_f : u ∈ f := Finset.mem_inter.mpr ⟨hu_a, hu_b⟩
          have hf_simp : K₁.isSimplexOf f := ⟨⟨u, hu_f⟩, tb, htb, Finset.inter_subset_right⟩
          obtain ⟨τ_new, hτ_new, hf_eq⟩ := hFull2D f hc3 hfD hf_simp
          exact ⟨τ_new, hτ_new, hf_eq ▸ hu_f, tb, htb,
            hf_eq ▸ Finset.inter_subset_right, Relation.ReflTransGen.refl⟩
        · have hStep : NonDiskDualStep K₁ DVerts u ta tb := ⟨hta, htb, hu_a, hu_b, hc3, hfD⟩
          obtain ⟨τ, hτ, huτ, t_seed, ht_seed, hτ_seed, hp⟩ := hGoodA
          exact ⟨τ, hτ, huτ, t_seed, ht_seed, hτ_seed, hp.tail hStep⟩
      · have heq_a : tetFinset ta ∩ tetFinset tb = tetFinset ta :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc4, hTetCard4 ta hta])
        have heq_b : tetFinset ta ∩ tetFinset tb = tetFinset tb :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc4, hTetCard4 tb htb])
        rw [← hTetEq hta htb (heq_a.symm.trans heq_b)]
        exact hGoodA
    have hShareVertU : ∀ (z : Fin K₁.n) (ta tb : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        ta ∈ K₁.tets → tb ∈ K₁.tets →
        u ∈ tetFinset ta → u ∈ tetFinset tb →
        z ∈ tetFinset ta \ {u} → z ∈ tetFinset tb \ {u} →
        GoodU ta → GoodU tb := by
      intro z ta tb hta htb hu_a hu_b hz_a hz_b hGoodA
      obtain ⟨hz_in_a, hz_ne_u_set⟩ := Finset.mem_sdiff.mp hz_a
      obtain ⟨hz_in_b, _⟩ := Finset.mem_sdiff.mp hz_b
      have huz : u ≠ z := fun h => hz_ne_u_set (Finset.mem_singleton.mpr h.symm)
      let e : Finset (Fin K₁.n) := {u, z}
      have he_card : e.card = 2 := Finset.card_pair huz
      have he_sub_a : e ⊆ tetFinset ta := by
        intro x hx; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have he_sub_b : e ⊆ tetFinset tb := by
        intro x hx; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have he_simp : K₁.isSimplexOf e := ⟨⟨u, by simp [e]⟩, ta, hta, he_sub_a⟩
      let lkEdges := (K₁.tets.filter (fun t' => decide (e ⊆ tetFinset t'))).map (fun t' => tetFinset t' \ e)
      let lkVerts := Finset.univ.filter (fun q => ∃ s ∈ lkEdges, q ∈ s)
      have hConnE : IsSimpleGraphConn lkVerts lkEdges := (hEdgeLink e he_card he_simp).1
      have ha_pos : 0 < (tetFinset ta \ e).card := by
        have h := Finset.card_sdiff_add_card_eq_card he_sub_a
        rw [hTetCard4 ta hta, he_card] at h; omega
      have hb_pos : 0 < (tetFinset tb \ e).card := by
        have h := Finset.card_sdiff_add_card_eq_card he_sub_b
        rw [hTetCard4 tb htb, he_card] at h; omega
      obtain ⟨qa, hqa⟩ := Finset.card_pos.mp ha_pos
      obtain ⟨qb, hqb⟩ := Finset.card_pos.mp hb_pos
      have hqa_lk : qa ∈ lkVerts := by
        simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨tetFinset ta \ e, ⟨ta, ⟨hta, he_sub_a⟩, rfl⟩, hqa⟩
      have hqb_lk : qb ∈ lkVerts := by
        simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨tetFinset tb \ e, ⟨tb, ⟨htb, he_sub_b⟩, rfl⟩, hqb⟩
      have hSameQ : ∀ (q : Fin K₁.n) (t₁ t₂ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
          t₁ ∈ K₁.tets → t₂ ∈ K₁.tets →
          e ⊆ tetFinset t₁ → e ⊆ tetFinset t₂ →
          q ∈ tetFinset t₁ \ e → q ∈ tetFinset t₂ \ e →
          GoodU t₁ → GoodU t₂ := by
        intro q t₁ t₂ ht₁ ht₂ he₁ he₂ hq₁ hq₂ hG₁
        obtain ⟨hq_in₁, hq_not_e⟩ := Finset.mem_sdiff.mp hq₁
        obtain ⟨hq_in₂, _⟩ := Finset.mem_sdiff.mp hq₂
        have hsub3 : insert q e ⊆ tetFinset t₁ ∩ tetFinset t₂ := by
          intro x hx; rw [Finset.mem_inter]
          rcases Finset.mem_insert.mp hx with rfl | hxe
          · exact ⟨hq_in₁, hq_in₂⟩
          · exact ⟨he₁ hxe, he₂ hxe⟩
        have hcard3 : (insert q e).card = 3 := by
          rw [Finset.card_insert_of_notMem hq_not_e, he_card]
        refine hStep3U t₁ t₂ ht₁ ht₂ (he₁ (by simp [e])) (he₂ (by simp [e])) ?_ hG₁
        rw [← hcard3]; exact Finset.card_le_card hsub3
      have hWalkQ : ∀ {x y : Fin K₁.n},
          Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) x y →
          (∀ tx ∈ K₁.tets, e ⊆ tetFinset tx → x ∈ tetFinset tx \ e → GoodU tx) →
          ∀ ty ∈ K₁.tets, e ⊆ tetFinset ty → y ∈ tetFinset ty \ e → GoodU ty := by
        intro x y hxy hBase
        induction hxy with
        | refl => exact hBase
        | tail _ hstep ih =>
          rintro ty hty he_ty hy_ty
          obtain ⟨s, hs_mem, hp_s, hq_s⟩ := hstep
          simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hs_mem
          obtain ⟨t_mid, ⟨ht_mid, he_mid⟩, rfl⟩ := hs_mem
          exact hSameQ _ t_mid ty ht_mid hty he_mid he_ty hq_s hy_ty (ih t_mid ht_mid he_mid hp_s)
      refine hWalkQ (hConnE.2 qa hqa_lk qb hqb_lk) ?_ tb htb he_sub_b hqb
      intro tx htx he_tx hqa_tx
      exact hSameQ qa ta tx hta htx he_sub_a he_tx hqa hqa_tx hGoodA
    obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := (hDVertsIff u).mp hu
    obtain ⟨_, t₀, ht₀, hτ₀_sub_t₀⟩ := (hDiskTris τ₀ hτ₀).1
    have hu_t₀ : u ∈ tetFinset t₀ := hτ₀_sub_t₀ hu_τ₀
    have hGood0 : GoodU t₀ := ⟨τ₀, hτ₀, hu_τ₀, t₀, ht₀, hτ₀_sub_t₀, Relation.ReflTransGen.refl⟩
    let lkTris := (K₁.tets.filter (fun t' => decide (u ∈ tetFinset t'))).map (fun t' => tetFinset t' \ {u})
    let lkVerts := Finset.univ.filter (fun w => ∃ f ∈ lkTris, w ∈ f)
    have hConnU : IsSimpleGraphConn lkVerts lkTris := (hVertLink u hu).1
    have ht₀_pos : 0 < (tetFinset t₀ \ {u}).card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hu_t₀)
      rw [hTetCard4 t₀ ht₀, Finset.card_singleton] at h; omega
    have ht_pos : 0 < (tetFinset t \ {u}).card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hut)
      rw [hTetCard4 t ht, Finset.card_singleton] at h; omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp ht₀_pos
    obtain ⟨w_end, hw_end⟩ := Finset.card_pos.mp ht_pos
    have hw₀_lk : w₀ ∈ lkVerts := by
      simp only [lkVerts, lkTris, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨tetFinset t₀ \ {u}, ⟨t₀, ⟨ht₀, hu_t₀⟩, rfl⟩, hw₀⟩
    have hw_end_lk : w_end ∈ lkVerts := by
      simp only [lkVerts, lkTris, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨tetFinset t \ {u}, ⟨t, ⟨ht, hut⟩, rfl⟩, hw_end⟩
    have hWalkU : ∀ {x y : Fin K₁.n},
        Relation.ReflTransGen (fun a c => ∃ f ∈ lkTris, a ∈ f ∧ c ∈ f) x y →
        (∀ tx ∈ K₁.tets, u ∈ tetFinset tx → x ∈ tetFinset tx \ {u} → GoodU tx) →
        ∀ ty ∈ K₁.tets, u ∈ tetFinset ty → y ∈ tetFinset ty \ {u} → GoodU ty := by
      intro x y hxy hBase
      induction hxy with
      | refl => exact hBase
      | tail _ hstep ih =>
        rintro ty hty hu_ty hy_ty
        obtain ⟨f, hf_mem, hp_f, hq_f⟩ := hstep
        simp only [lkTris, List.mem_map, List.mem_filter, decide_eq_true_eq] at hf_mem
        obtain ⟨t_mid, ⟨ht_mid, hu_mid⟩, rfl⟩ := hf_mem
        exact hShareVertU _ t_mid ty ht_mid hty hu_mid hu_ty hq_f hy_ty
          (ih t_mid ht_mid hu_mid hp_f)
    have hGoodT : GoodU t := by
      refine hWalkU (hConnU.2 w₀ hw₀_lk w_end hw_end_lk) ?_ t ht hut hw_end
      intro tx htx hu_tx hw₀_tx
      exact hShareVertU w₀ t₀ tx ht₀ htx hu_t₀ hu_tx hw₀ hw₀_tx hGood0
    obtain ⟨τ, hτ, huτ, t_seed, ht_seed, hτ_seed, hp⟩ := hGoodT
    rcases hSeedDichot τ hτ t_seed ht_seed hτ_seed with hs_t | hs_f
    · exact ⟨τ, hτ, huτ, true, t_seed, hs_t, hp⟩
    · exact ⟨τ, hτ, huτ, false, t_seed, hs_f, hp⟩

  exact ⟨hSeedExUniq, hSeedDichot, hSpokeCoh, hSharedEdgeSync, hAllReachSeed⟩


theorem vertex_link_hemisphere_separation_and_punctures : WindingEngineSpec →
    PuncturedCubeChartSpec →
    ∀ (O_B : Set R3) (K K₁ : CombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (dStarVerts : Fin K₁.n → List (Fin K₁.n)),
      IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ValidDiskStarFans K₁ DVerts qPos dTris dStarVerts →
      (∀ τ ∈ dTris, ∀ b : Bool, ∃! t₁, IsDiskSeedTet K₁ DVerts τ b t₁) →
      ∃ puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ,
        ∀ u ∈ DVerts,
          ∃ τ₀ ∈ dTris, u ∈ dTriFinset τ₀ ∧
            (∀ t_pos t_neg,
              IsDiskSeedTet K₁ DVerts τ₀ true t_pos →
              IsDiskSeedTet K₁ DVerts τ₀ false t_neg →
              ¬ Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_pos t_neg) ∧
            ∀ b : Bool,
              let q_c := (puncData u b).1
              let i₀ := (puncData u b).2.1
              let σ₀ := (puncData u b).2.2.1
              let ρ := (puncData u b).2.2.2.1
              let η := (puncData u b).2.2.2.2
              0 < ρ ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ q_c ∈ plCubeBdry ρ ∧ q_c i₀ = σ₀ * ρ ∧ 0 < η ∧
              (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
              (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
                Disjoint {y : R3 | y - K₁.pos u ∈ closedCube3 ρ}
                  (K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
              (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
                ¬ IsDiskSeedTet K₁ DVerts τ₀ (!b) t₁ →
                ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}),
                  let v := K₁.geomMap w - K₁.pos u
                  0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∉ cubeFacePatchOpen ρ i₀ σ₀ q_c η) :=
by
  classical
  intro hWind hChart O_B K K₁ ι₁ g DVerts qPos dTris g₁ _dStarVerts hConf _hFans hSeedExUniq
  rcases hConf with ⟨hMaps_ι, hInj_ι, hGeom_ι, hSimp_ι, hBdry_ι,
    hTetsNe, hNodupMap, hDetPos, hInjStar, hFace3Card, hEdgeLk,
    hSqTri, hInjQPos, hDVertsIff, hDiskTris, hLiftG, hDiskEdge, hDiskTriFull,
    hNoAllDiskTet, hBdryVertIff, hBdryEdgeIff, hRimSafe_ι, hVertLinkCube⟩

  have hGeomAdd : ∀ x y : Fin K₁.n → ℝ,
      K₁.geomMap (x + y) = K₁.geomMap x + K₁.geomMap y := by
    intro x y
    simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hGeomSmul : ∀ (r : ℝ) (x : Fin K₁.n → ℝ),
      K₁.geomMap (r • x) = r • K₁.geomMap x := by
    intro r x
    simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hGeomSingle : ∀ x : Fin K₁.n,
      K₁.geomMap (simpBarycenter K₁.n {x}) = K₁.pos x := by
    intro x
    simp [CombMan3.geomMap, simpBarycenter]
  have hSingleSum : ∀ x : Fin K₁.n,
      ∑ i : Fin K₁.n, simpBarycenter K₁.n {x} i = 1 := by
    intro x
    simp [simpBarycenter]

  have hTetCard4 : ∀ t ∈ K₁.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet := hDetPos t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
    have h13 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
    have h14 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet; unfold det3Vec at hdet; simp at hdet
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K₁.pos t.2.2.1 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
          (K₁.pos t.2.2.2 - K₁.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K₁.pos t.2.2.2 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
          (K₁.pos t.2.2.2 - K₁.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K₁.pos t.2.1 - K₁.pos t.1) (K₁.pos t.2.2.2 - K₁.pos t.1)
          (K₁.pos t.2.2.2 - K₁.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    simp [tetFinset, h12, h13, h14, h23, h24, h34]

  have hTetSetInj : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
      tetFinset t₁ = tetFinset t₂ → t₁ = t₂ :=
    fun t₁ ht₁ t₂ ht₂ heq => List.inj_on_of_nodup_map hNodupMap ht₁ ht₂ heq

  
  
  
  
  let combToZH : CombMan3 → ZHLoopMan3 3 := fun M =>
    { n := M.n
      starPos := fun _ w => M.pos w
      baseVert := fun w => (M.pos w).ofLp
      tets := M.tets
      oldBdry := M.oldBdry }
  let O_B_zh : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | WithLp.toLp 2 x ∈ O_B}

  have hBaseMap : ∀ (M : CombMan3) (w : Fin M.n → ℝ),
      (combToZH M).baseMap w = (M.geomMap w).ofLp := by
    intro M w
    dsimp only [ZHLoopMan3.baseMap, CombMan3.geomMap, combToZH]
    rw [WithLp.ofLp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [WithLp.ofLp_smul]

  have hCard4Distinct : ∀ (w a b c : Fin K₁.n),
      (insert w ({a, b, c} : Finset (Fin K₁.n))).card = 4 →
      w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro w a b c hc4
    have h1 : (insert w ({a, b, c} : Finset (Fin K₁.n))).card ≤
        ({a, b, c} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le _ _
    have h2 : ({a, b, c} : Finset (Fin K₁.n)).card ≤
        ({b, c} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le _ _
    have h3 : ({b, c} : Finset (Fin K₁.n)).card ≤
        ({c} : Finset (Fin K₁.n)).card + 1 := Finset.card_insert_le _ _
    have h4 : ({c} : Finset (Fin K₁.n)).card = 1 := Finset.card_singleton c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
        Finset.insert_eq_of_mem] at hc4 h1 h2 h3 <;> omega

  have hEvenCyc : ∀ (x y z a b c w : Fin K₁.n),
      zhEvenCycle3 x y z a b c = true →
      ({a, b, c} : Finset (Fin K₁.n)) = {x, y, z} ∧
      det3Vec (K₁.pos b - K₁.pos a) (K₁.pos c - K₁.pos a) (K₁.pos w - K₁.pos a) =
        det3Vec (K₁.pos y - K₁.pos x) (K₁.pos z - K₁.pos x) (K₁.pos w - K₁.pos x) := by
    intro x y z a b c w hcyc
    unfold zhEvenCycle3 at hcyc
    rw [decide_eq_true_eq] at hcyc
    rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · refine ⟨by ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, ?_⟩
      unfold det3Vec; simp only [PiLp.sub_apply]; ring
    · refine ⟨by ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, ?_⟩
      unfold det3Vec; simp only [PiLp.sub_apply]; ring

  have hOriFaceDetNeg : ∀ t ∈ K₁.tets, ∀ a b c : Fin K₁.n,
      zhTetHasOrientedFace t a b c = true →
      ∃ w : Fin K₁.n,
        tetFinset t = insert w ({a, b, c} : Finset (Fin K₁.n)) ∧
        det3Vec (K₁.pos b - K₁.pos a) (K₁.pos c - K₁.pos a) (K₁.pos w - K₁.pos a) < 0 := by
    intro t ht a b c hface
    have hdt := hDetPos t ht
    simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hface
    rcases hface with ((h1 | h2) | h3) | h4
    · obtain ⟨hset, hdet_eq⟩ := hEvenCyc t.2.1 t.2.2.1 t.2.2.2 a b c t.1 h1
      refine ⟨t.1, ?_, ?_⟩
      · rw [hset]; rfl
      · rw [hdet_eq]
        have hneg : det3Vec (K₁.pos t.2.2.1 - K₁.pos t.2.1) (K₁.pos t.2.2.2 - K₁.pos t.2.1)
            (K₁.pos t.1 - K₁.pos t.2.1) =
          - det3Vec (K₁.pos t.2.1 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
              (K₁.pos t.2.2.2 - K₁.pos t.1) := by
          unfold det3Vec; simp only [PiLp.sub_apply]; ring
        linarith
    · obtain ⟨hset, hdet_eq⟩ := hEvenCyc t.1 t.2.2.2 t.2.2.1 a b c t.2.1 h2
      refine ⟨t.2.1, ?_, ?_⟩
      · rw [hset]; ext q; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [hdet_eq]
        have hneg : det3Vec (K₁.pos t.2.2.2 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
            (K₁.pos t.2.1 - K₁.pos t.1) =
          - det3Vec (K₁.pos t.2.1 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
              (K₁.pos t.2.2.2 - K₁.pos t.1) := by
          unfold det3Vec; simp only [PiLp.sub_apply]; ring
        linarith
    · obtain ⟨hset, hdet_eq⟩ := hEvenCyc t.1 t.2.1 t.2.2.2 a b c t.2.2.1 h3
      refine ⟨t.2.2.1, ?_, ?_⟩
      · rw [hset]; ext q; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [hdet_eq]
        have hneg : det3Vec (K₁.pos t.2.1 - K₁.pos t.1) (K₁.pos t.2.2.2 - K₁.pos t.1)
            (K₁.pos t.2.2.1 - K₁.pos t.1) =
          - det3Vec (K₁.pos t.2.1 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
              (K₁.pos t.2.2.2 - K₁.pos t.1) := by
          unfold det3Vec; simp only [PiLp.sub_apply]; ring
        linarith
    · obtain ⟨hset, hdet_eq⟩ := hEvenCyc t.1 t.2.2.1 t.2.1 a b c t.2.2.2 h4
      refine ⟨t.2.2.2, ?_, ?_⟩
      · rw [hset]; ext q; simp only [tetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
      · rw [hdet_eq]
        have hneg : det3Vec (K₁.pos t.2.2.1 - K₁.pos t.1) (K₁.pos t.2.1 - K₁.pos t.1)
            (K₁.pos t.2.2.2 - K₁.pos t.1) =
          - det3Vec (K₁.pos t.2.1 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
              (K₁.pos t.2.2.2 - K₁.pos t.1) := by
          unfold det3Vec; simp only [PiLp.sub_apply]; ring
        linarith

  have hNoDupOriFace : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, t₁ ≠ t₂ →
      ∀ a b c : Fin K₁.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    rintro t₁ ht₁ t₂ ht₂ hne a b c ⟨hf₁, hf₂⟩
    obtain ⟨w₁, hset₁, hD₁⟩ := hOriFaceDetNeg t₁ ht₁ a b c hf₁
    obtain ⟨w₂, hset₂, hD₂⟩ := hOriFaceDetNeg t₂ ht₂ a b c hf₂
    have hw12_ne : w₁ ≠ w₂ := by
      intro hw_eq
      apply hne
      apply hTetSetInj t₁ ht₁ t₂ ht₂
      rw [hset₁, hset₂, hw_eq]
    have hc4_1 : (insert w₁ ({a, b, c} : Finset (Fin K₁.n))).card = 4 := by
      rw [← hset₁, hTetCard4 t₁ ht₁]
    obtain ⟨hw₁_a, hw₁_b, hw₁_c, _, _, _⟩ := hCard4Distinct w₁ a b c hc4_1
    let U : R3 := K₁.pos b - K₁.pos a
    let V : R3 := K₁.pos c - K₁.pos a
    let W₁ : R3 := K₁.pos w₁ - K₁.pos a
    let W₂ : R3 := K₁.pos w₂ - K₁.pos a
    let D₁ : ℝ := det3Vec U V W₁
    let D₂ : ℝ := det3Vec U V W₂
    have hD₁_neg : D₁ < 0 := hD₁
    have hD₂_neg : D₂ < 0 := hD₂
    have hD₁_ne : D₁ ≠ 0 := ne_of_lt hD₁_neg
    let α : ℝ := det3Vec W₂ V W₁ / D₁
    let β : ℝ := det3Vec U W₂ W₁ / D₁
    let γ : ℝ := D₂ / D₁
    have hγ_pos : 0 < γ := div_pos_of_neg_of_neg hD₂_neg hD₁_neg
    have hCramer : W₂ = α • U + β • V + γ • W₁ := by
      ext k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> decide
      have hPoly : D₁ * W₂ k =
          det3Vec W₂ V W₁ * U k + det3Vec U W₂ W₁ * V k + D₂ * W₁ k := by
        dsimp only [D₁, D₂, det3Vec]
        rcases hk with rfl | rfl | rfl <;> ring
      dsimp only [α, β, γ]
      field_simp [hD₁_ne]
      linarith [hPoly]
    let B : ℝ := 1 + |α| + |β| + γ
    have hα_abs : 0 ≤ |α| := abs_nonneg α
    have hβ_abs : 0 ≤ |β| := abs_nonneg β
    have hB_pos : 0 < B := by dsimp only [B]; linarith
    have h12B_pos : 0 < 12 * B := by linarith
    let ε : ℝ := min (1 / 6) (1 / (12 * B))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos one_pos h12B_pos)
    have hε_le6 : ε ≤ 1 / 6 := min_le_left _ _
    have hε_leB : ε ≤ 1 / (12 * B) := min_le_right _ _
    have hεB : ε * B ≤ 1 / 12 := by
      calc ε * B ≤ (1 / (12 * B)) * B := mul_le_mul_of_nonneg_right hε_leB (le_of_lt hB_pos)
        _ = 1 / 12 := by field_simp [ne_of_gt hB_pos]
    have hε_sum_lt : ε * (|α| + |β| + γ) < 1 / 12 := by
      have hlt : |α| + |β| + γ < B := by dsimp only [B]; linarith
      have h1 : ε * (|α| + |β| + γ) < ε * B := mul_lt_mul_of_pos_left hlt hε_pos
      linarith
    have hεα_lo : -(1 / 12 : ℝ) < ε * α := by
      have h1 : -|α| ≤ α := neg_abs_le α
      have h2 : -(ε * |α|) ≤ ε * α := by nlinarith
      have h3 : ε * |α| ≤ ε * (|α| + |β| + γ) := by nlinarith
      linarith
    have hεβ_lo : -(1 / 12 : ℝ) < ε * β := by
      have h1 : -|β| ≤ β := neg_abs_le β
      have h2 : -(ε * |β|) ≤ ε * β := by nlinarith
      have h3 : ε * |β| ≤ ε * (|α| + |β| + γ) := by nlinarith
      linarith
    have hε_tot_hi : ε * (α + β + γ) < 1 / 12 := by
      have h1 : α ≤ |α| := le_abs_self α
      have h2 : β ≤ |β| := le_abs_self β
      have h3 : ε * (α + β + γ) ≤ ε * (|α| + |β| + γ) := by nlinarith
      linarith
    let c_b : ℝ := 1 / 3 + ε * α
    let c_c : ℝ := 1 / 3 + ε * β
    let c_w1 : ℝ := ε * γ
    let c_a : ℝ := 1 - c_b - c_c - c_w1
    have hcb_pos : 0 < c_b := by dsimp only [c_b]; linarith
    have hcc_pos : 0 < c_c := by dsimp only [c_c]; linarith
    have hcw1_pos : 0 < c_w1 := mul_pos hε_pos hγ_pos
    have hca_pos : 0 < c_a := by
      have heq : c_a = 1 / 3 - ε * (α + β + γ) := by dsimp only [c_a, c_b, c_c, c_w1]; ring
      linarith
    let mkComb4 : Fin K₁.n → Fin K₁.n → Fin K₁.n → Fin K₁.n → ℝ → ℝ → ℝ → ℝ → (Fin K₁.n → ℝ) :=
      fun x₀ x₁ x₂ x₃ r₀ r₁ r₂ r₃ =>
        r₀ • simpBarycenter K₁.n {x₀} + r₁ • simpBarycenter K₁.n {x₁} +
        r₂ • simpBarycenter K₁.n {x₂} + r₃ • simpBarycenter K₁.n {x₃}
    have hCombInStar : ∀ (t : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) (w : Fin K₁.n)
        (r₀ r₁ r₂ r₃ : ℝ),
        t ∈ K₁.tets →
        tetFinset t = insert w ({a, b, c} : Finset (Fin K₁.n)) →
        0 ≤ r₀ → 0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ r₃ → r₀ + r₁ + r₂ + r₃ = 1 →
        mkComb4 a b c w r₀ r₁ r₂ r₃ ∈ K₁.closedStar a := by
      intro t w r₀ r₁ r₂ r₃ ht hset hr₀ hr₁ hr₂ hr₃ hsum
      refine ⟨t, ht, ?_, ?_, ?_, ?_⟩
      · rw [hset]; simp
      · intro i
        dsimp only [mkComb4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hb0 : 0 ≤ simpBarycenter K₁.n {a} i := by simp [simpBarycenter]; split_ifs <;> norm_num
        have hb1 : 0 ≤ simpBarycenter K₁.n {b} i := by simp [simpBarycenter]; split_ifs <;> norm_num
        have hb2 : 0 ≤ simpBarycenter K₁.n {c} i := by simp [simpBarycenter]; split_ifs <;> norm_num
        have hb3 : 0 ≤ simpBarycenter K₁.n {w} i := by simp [simpBarycenter]; split_ifs <;> norm_num
        nlinarith
      · dsimp only [mkComb4]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingleSum, mul_one]
        exact hsum
      · intro i hi
        rw [hset] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        rcases hi with ⟨hiw, hia, hib, hic⟩
        dsimp only [mkComb4]
        simp [simpBarycenter, hia, hib, hic, hiw]
    let z₁ := mkComb4 a b c w₁ c_a c_b c_c c_w1
    let z₂ := mkComb4 a b c w₂ (1 / 3 - ε) (1 / 3) (1 / 3) ε
    have hz₁_star : z₁ ∈ K₁.closedStar a :=
      hCombInStar t₁ w₁ c_a c_b c_c c_w1 ht₁ hset₁
        (le_of_lt hca_pos) (le_of_lt hcb_pos) (le_of_lt hcc_pos) (le_of_lt hcw1_pos)
        (by dsimp only [c_a]; ring)
    have hz₂_star : z₂ ∈ K₁.closedStar a :=
      hCombInStar t₂ w₂ (1 / 3 - ε) (1 / 3) (1 / 3) ε ht₂ hset₂
        (by linarith) (by norm_num) (by norm_num) (le_of_lt hε_pos) (by ring)
    have hGeom_z₁ : K₁.geomMap z₁ =
        c_a • K₁.pos a + c_b • K₁.pos b + c_c • K₁.pos c + c_w1 • K₁.pos w₁ := by
      dsimp only [z₁, mkComb4]
      rw [hGeomAdd, hGeomAdd, hGeomAdd, hGeomSmul, hGeomSmul, hGeomSmul, hGeomSmul,
          hGeomSingle, hGeomSingle, hGeomSingle, hGeomSingle]
    have hGeom_z₂ : K₁.geomMap z₂ =
        (1 / 3 - ε) • K₁.pos a + (1 / 3 : ℝ) • K₁.pos b + (1 / 3 : ℝ) • K₁.pos c +
          ε • K₁.pos w₂ := by
      dsimp only [z₂, mkComb4]
      rw [hGeomAdd, hGeomAdd, hGeomAdd, hGeomSmul, hGeomSmul, hGeomSmul, hGeomSmul,
          hGeomSingle, hGeomSingle, hGeomSingle, hGeomSingle]
    have hGeom_eq : K₁.geomMap z₁ = K₁.geomMap z₂ := by
      rw [hGeom_z₁, hGeom_z₂]
      have hRewrite : c_a • K₁.pos a + c_b • K₁.pos b + c_c • K₁.pos c + c_w1 • K₁.pos w₁ =
          K₁.pos a + (1 / 3 : ℝ) • U + (1 / 3 : ℝ) • V + ε • (α • U + β • V + γ • W₁) := by
        dsimp only [c_a, c_b, c_c, c_w1, U, V, W₁]
        module
      rw [hRewrite, ← hCramer]
      dsimp only [U, V, W₂]
      module
    have hz_eq : z₁ = z₂ := hInjStar a hz₁_star hz₂_star hGeom_eq
    have heval := congrFun hz_eq w₁
    have hz₁_w₁ : z₁ w₁ = c_w1 := by
      dsimp only [z₁, mkComb4]
      simp [simpBarycenter, hw₁_a, hw₁_b, hw₁_c]
    have hz₂_w₁ : z₂ w₁ = 0 := by
      dsimp only [z₂, mkComb4]
      simp [simpBarycenter, hw₁_a, hw₁_b, hw₁_c, hw12_ne]
    rw [hz₁_w₁, hz₂_w₁] at heval
    linarith [hcw1_pos]

  have hZHConf : IsZHConformedFullDisk O_B_zh (combToZH K) (combToZH K₁)
      ι₁ g DVerts qPos dTris g₁ := by
    refine ⟨hMaps_ι, hInj_ι, ?_, hSimp_ι, hBdry_ι, hTetsNe, hNodupMap, hTetCard4,
      hNoDupOriFace, ?_, hFace3Card, hEdgeLk, hSqTri, hInjQPos, hDVertsIff,
      hDiskTris, hLiftG, hDiskEdge, hDiskTriFull, hNoAllDiskTet, hBdryVertIff,
      hBdryEdgeIff, ?_, hVertLinkCube⟩
    · intro w
      rw [hBaseMap K (ι₁ w), hBaseMap K₁ w, hGeom_ι w]
    · intro v
      exact ⟨fun t₁ ht₁ _ => hDetPos t₁ ht₁, hInjStar v⟩
    · intro u hu hmax w hw
      have h1 := hRimSafe_ι u hu hmax w hw
      refine ⟨h1.1, ?_⟩
      change WithLp.toLp 2 ((combToZH K).baseMap (ι₁ w)) ∈ O_B
      rw [hBaseMap K (ι₁ w), WithLp.toLp_ofLp]
      exact h1.2

  
  
  
  obtain ⟨sideOfTet, _, _, hZHData⟩ :=
    zh_conformed_disk_two_sided_link_hemispheres hWind hChart 3 O_B_zh
      (combToZH K) (combToZH K₁) ι₁ g DVerts qPos dTris g₁ hZHConf

  
  
  
  have hContCoord : ∀ k : Fin 3, Continuous (fun x : R3 => x k) :=
    fun k => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k
  have hContCubeNorm : Continuous cubeNorm3 := by
    unfold cubeNorm3
    exact (((hContCoord 0).abs.max (hContCoord 1).abs).max (hContCoord 2).abs)
  have hCoordLeCubeNorm : ∀ (z : R3) (k : Fin 3), |z k| ≤ cubeNorm3 z := by
    intro z k
    unfold cubeNorm3
    fin_cases k
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  have hExistsMaxCoord : ∀ z : R3, ∃ k : Fin 3, |z k| = cubeNorm3 z := by
    intro z
    unfold cubeNorm3
    rcases max_choice (max (|z 0|) (|z 1|)) (|z 2|) with h01 | h2
    · rcases max_choice (|z 0|) (|z 1|) with h0 | h1
      · exact ⟨0, by rw [h01, h0]⟩
      · exact ⟨1, by rw [h01, h1]⟩
    · exact ⟨2, h2.symm⟩
  have hContGeom : Continuous K₁.geomMap := by
    unfold CombMan3.geomMap
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

  have hCompSimp : ∀ s : Finset (Fin K₁.n), IsCompact (simplexCarrier K₁.n s) := by
    intro s
    let box : Set (Fin K₁.n → ℝ) := Set.univ.pi (fun _ : Fin K₁.n => Set.Icc (0 : ℝ) 1)
    have hCompBox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl1 : IsClosed {w : Fin K₁.n → ℝ | ∀ i : Fin K₁.n, 0 ≤ w i} := by
      have hEq : {w : Fin K₁.n → ℝ | ∀ i : Fin K₁.n, 0 ≤ w i} =
          ⋂ i : Fin K₁.n, {w : Fin K₁.n → ℝ | 0 ≤ w i} := by
        ext w; simp
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hCl2 : IsClosed {w : Fin K₁.n → ℝ | ∑ i : Fin K₁.n, w i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have hCl3 : IsClosed {w : Fin K₁.n → ℝ | ∀ i : Fin K₁.n, i ∉ s → w i = 0} := by
      have hEq : {w : Fin K₁.n → ℝ | ∀ i : Fin K₁.n, i ∉ s → w i = 0} =
          ⋂ i : Fin K₁.n, if i ∈ s then Set.univ else {w : Fin K₁.n → ℝ | w i = 0} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro hw i
          by_cases hi : i ∈ s
          · simp [hi]
          · simp [hi, hw i hi]
        · intro hw i hi
          have hwi := hw i
          simp [hi] at hwi
          exact hwi
      rw [hEq]
      refine isClosed_iInter fun i => ?_
      by_cases hi : i ∈ s
      · simp [hi, isClosed_univ]
      · simp [hi, isClosed_eq (continuous_apply i) continuous_const]
    have hClSimp : IsClosed (simplexCarrier K₁.n s) := by
      have hEq : simplexCarrier K₁.n s =
          {w | ∀ i, 0 ≤ w i} ∩ ({w | ∑ i, w i = 1} ∩ {w | ∀ i, i ∉ s → w i = 0}) := rfl
      rw [hEq]
      exact hCl1.inter (hCl2.inter hCl3)
    refine IsCompact.of_isClosed_subset hCompBox hClSimp ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

  have hMaxLe1 : ∀ u ∈ DVerts, max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := by
    intro u hu
    obtain ⟨τ, hτ, huτ⟩ := (hDVertsIff u).mp hu
    have hqu_verts : qPos u ∈ ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ)) := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at huτ
      rcases huτ with rfl | rfl | rfl <;> simp
    have hqu_hull : qPos u ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) :=
      subset_convexHull ℝ _ hqu_verts
    have hqu_sq : qPos u ∈ closedSquare2 1 := by
      rw [hSqTri.2.2]
      exact ⟨(qPos τ.1, qPos τ.2.1, qPos τ.2.2), List.mem_map.mpr ⟨τ, hτ, rfl⟩, hqu_hull⟩
    exact max_le hqu_sq.1 hqu_sq.2

  suffices hPerVert : ∀ u : Fin K₁.n, u ∈ DVerts →
      ∃ pd_fn : Bool → R3 × Fin 3 × ℝ × ℝ × ℝ,
        ∃ τ₀ ∈ dTris, u ∈ dTriFinset τ₀ ∧
          (∀ t_pos t_neg,
            IsDiskSeedTet K₁ DVerts τ₀ true t_pos →
            IsDiskSeedTet K₁ DVerts τ₀ false t_neg →
            ¬ Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_pos t_neg) ∧
          ∀ b : Bool,
            let q_c := (pd_fn b).1
            let i₀ := (pd_fn b).2.1
            let σ₀ := (pd_fn b).2.2.1
            let ρ := (pd_fn b).2.2.2.1
            let η := (pd_fn b).2.2.2.2
            0 < ρ ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ q_c ∈ plCubeBdry ρ ∧ q_c i₀ = σ₀ * ρ ∧ 0 < η ∧
            (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ) ∧
            (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
              Disjoint {y : R3 | y - K₁.pos u ∈ closedCube3 ρ}
                (K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
            (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
              ¬ IsDiskSeedTet K₁ DVerts τ₀ (!b) t₁ →
              ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}),
                let v := K₁.geomMap w - K₁.pos u
                0 < cubeNorm3 v ∧ cubeSphereProj ρ v ∉ cubeFacePatchOpen ρ i₀ σ₀ q_c η) by
    refine ⟨fun u b =>
      if hu : u ∈ DVerts then Classical.choose (hPerVert u hu) b else (0, 0, 1, 1, 1), ?_⟩
    intro u hu
    have hSpec := Classical.choose_spec (hPerVert u hu)
    simpa only [hu, ↓reduceDIte] using hSpec

  intro u hu
  obtain ⟨τ₀, hτ₀, hu_τ₀⟩ := (hDVertsIff u).mp hu

  have hSep_u : ∀ t_pos t_neg,
      IsDiskSeedTet K₁ DVerts τ₀ true t_pos →
      IsDiskSeedTet K₁ DVerts τ₀ false t_neg →
      ¬ Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_pos t_neg := by
    intro t_pos t_neg ht_pos ht_neg hPath
    have hSeedSide : ∀ (b_s : Bool) (t_s : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
        IsDiskSeedTet K₁ DVerts τ₀ b_s t_s → sideOfTet t_s = b_s := by
      intro b_s t_s ht_s
      obtain ⟨t_zh, ⟨ht_zh_mem, ht_zh_sub, ht_zh_side, ht_zh_w⟩, _⟩ := hZHData.1 τ₀ hτ₀ b_s
      have ht_zh_seed : IsDiskSeedTet K₁ DVerts τ₀ b_s t_zh := by
        refine ⟨ht_zh_mem, ht_zh_sub, fun w hw => ?_⟩
        obtain ⟨hwNotD, _, hwDet⟩ := ht_zh_w w hw
        exact ⟨hwNotD, hwDet u (ht_zh_sub hu_τ₀)⟩
      have heq_t : t_s = t_zh := (hSeedExUniq τ₀ hτ₀ b_s).unique ht_s ht_zh_seed
      rw [heq_t, ht_zh_side]
    have hSidePos : sideOfTet t_pos = true := hSeedSide true t_pos ht_pos
    have hSideNeg : sideOfTet t_neg = false := hSeedSide false t_neg ht_neg
    have hStepConst : ∀ {x y}, NonDiskDualStep K₁ DVerts u x y → sideOfTet x = sideOfTet y := by
      rintro x y ⟨hx, hy, hux, huy, hcard, hnotD⟩
      exact (hZHData.2.2 u hu true).2.1 x hx y hy hux huy hcard hnotD
    have hPathConst : ∀ {x y},
        Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) x y → sideOfTet x = sideOfTet y := by
      intro x y hxy
      refine Relation.ReflTransGen.head_induction_on hxy rfl ?_
      intro a c hac _ ih
      exact (hStepConst hac).trans ih
    have hEqBool : sideOfTet t_pos = sideOfTet t_neg := hPathConst hPath
    rw [hSidePos, hSideNeg] at hEqBool
    exact Bool.noConfusion hEqBool

  obtain ⟨_, ρ, hρ_pos, hCubeDisj, _, hBdryRay⟩ := hVertLinkCube u hu
  let linkCarrier : Set (Fin K₁.n → ℝ) :=
    {w : Fin K₁.n → ℝ | ∃ t₁ ∈ K₁.tets,
      u ∈ tetFinset t₁ ∧ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u})}
  let theta : (Fin K₁.n → ℝ) → R3 := fun w => cubeSphereProj ρ (K₁.geomMap w - K₁.pos u)

  have hLinkNormBdry : ∀ w ∈ linkCarrier,
      ρ < cubeNorm3 (K₁.geomMap w - K₁.pos u) ∧ theta w ∈ plCubeBdry ρ := by
    rintro w ⟨t₁, ht₁, hu_t₁, hw⟩
    have hNotInCube : K₁.geomMap w ∉ {y : R3 | y - K₁.pos u ∈ closedCube3 ρ} :=
      Set.disjoint_right.mp (hCubeDisj t₁ ht₁ hu_t₁) (Set.mem_image_of_mem _ hw)
    have hExGt : ∃ i : Fin 3, ρ < |(K₁.geomMap w - K₁.pos u) i| := by
      by_contra hNoGt
      exact hNotInCube (fun i => not_lt.mp (fun hlt => hNoGt ⟨i, hlt⟩))
    obtain ⟨i_gt, hi_gt⟩ := hExGt
    let v : R3 := K₁.geomMap w - K₁.pos u
    have hv_gt : ρ < cubeNorm3 v := lt_of_lt_of_le hi_gt (hCoordLeCubeNorm v i_gt)
    have hv_pos : 0 < cubeNorm3 v := lt_trans hρ_pos hv_gt
    have hv_ne : cubeNorm3 v ≠ 0 := ne_of_gt hv_pos
    have hc_nonneg : 0 ≤ ρ / cubeNorm3 v := div_nonneg (le_of_lt hρ_pos) (le_of_lt hv_pos)
    refine ⟨hv_gt, ?_, ?_⟩
    · intro j
      dsimp only [theta, cubeSphereProj, v]
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc_nonneg]
      calc (ρ / cubeNorm3 v) * |v j|
          ≤ (ρ / cubeNorm3 v) * cubeNorm3 v :=
            mul_le_mul_of_nonneg_left (hCoordLeCubeNorm v j) hc_nonneg
        _ = ρ := div_mul_cancel₀ ρ hv_ne
    · intro hOpen
      obtain ⟨k_max, hk_max⟩ := hExistsMaxCoord v
      have hlt_k : |(theta w) k_max| < ρ := hOpen k_max
      dsimp only [theta, cubeSphereProj, v] at hlt_k
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc_nonneg, hk_max,
          div_mul_cancel₀ ρ hv_ne] at hlt_k
      exact lt_irrefl ρ hlt_k

  have hRadialInStar : ∀ w ∈ linkCarrier,
      let s := ρ / cubeNorm3 (K₁.geomMap w - K₁.pos u)
      let z := (1 - s) • simpBarycenter K₁.n {u} + s • w
      0 < s ∧ w u = 0 ∧ z u = 1 - s ∧ (∀ i : Fin K₁.n, i ≠ u → z i = s * w i) ∧
      z ∈ K₁.closedStar u ∧ K₁.geomMap z = K₁.pos u + theta w := by
    rintro w ⟨t₁, ht₁, hu_t₁, hw⟩
    have hw_link : w ∈ linkCarrier := ⟨t₁, ht₁, hu_t₁, hw⟩
    have hv_gt : ρ < cubeNorm3 (K₁.geomMap w - K₁.pos u) := (hLinkNormBdry w hw_link).1
    have hv_pos : 0 < cubeNorm3 (K₁.geomMap w - K₁.pos u) := lt_trans hρ_pos hv_gt
    let s : ℝ := ρ / cubeNorm3 (K₁.geomMap w - K₁.pos u)
    have hs_pos : 0 < s := div_pos hρ_pos hv_pos
    have hs_lt1 : s < 1 := (div_lt_one hv_pos).mpr hv_gt
    have h1s_nonneg : 0 ≤ 1 - s := by linarith
    have hw_u : w u = 0 := hw.2.2 u (by simp)
    let z : Fin K₁.n → ℝ := (1 - s) • simpBarycenter K₁.n {u} + s • w
    have hzu : z u = 1 - s := by
      dsimp only [z]
      simp [simpBarycenter, hw_u]
    have hzi : ∀ i : Fin K₁.n, i ≠ u → z i = s * w i := by
      intro i hiu
      dsimp only [z]
      simp [simpBarycenter, hiu]
    have hz_star : z ∈ K₁.closedStar u := by
      refine ⟨t₁, ht₁, hu_t₁, ?_, ?_, ?_⟩
      · intro i
        by_cases hiu : i = u
        · subst hiu; rw [hzu]; exact h1s_nonneg
        · rw [hzi i hiu]; exact mul_nonneg (le_of_lt hs_pos) (hw.1 i)
      · dsimp only [z]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingleSum, hw.2.1, mul_one]
        ring
      · intro i hi
        have hiu : i ≠ u := fun heq => hi (heq ▸ hu_t₁)
        have hi_sdiff : i ∉ tetFinset t₁ \ {u} := fun hs => hi (Finset.mem_sdiff.mp hs).1
        rw [hzi i hiu, hw.2.2 i hi_sdiff, mul_zero]
    have hGeom_z : K₁.geomMap z = K₁.pos u + theta w := by
      dsimp only [z, theta, cubeSphereProj]
      rw [hGeomAdd, hGeomSmul, hGeomSmul, hGeomSingle]
      dsimp only [s]
      module
    exact ⟨hs_pos, hw_u, hzu, hzi, hz_star, hGeom_z⟩

  have hInjTheta : Set.InjOn theta linkCarrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    obtain ⟨hs₁, hw₁_u, hz₁_u, hz₁_i, hz₁_star, hGz₁⟩ := hRadialInStar w₁ hw₁
    obtain ⟨_, hw₂_u, hz₂_u, hz₂_i, hz₂_star, hGz₂⟩ := hRadialInStar w₂ hw₂
    have hG_eq : K₁.geomMap ((1 - ρ / cubeNorm3 (K₁.geomMap w₁ - K₁.pos u)) •
          simpBarycenter K₁.n {u} + (ρ / cubeNorm3 (K₁.geomMap w₁ - K₁.pos u)) • w₁) =
        K₁.geomMap ((1 - ρ / cubeNorm3 (K₁.geomMap w₂ - K₁.pos u)) •
          simpBarycenter K₁.n {u} + (ρ / cubeNorm3 (K₁.geomMap w₂ - K₁.pos u)) • w₂) := by
      rw [hGz₁, hGz₂, hEq]
    have hz_eq := hInjStar u hz₁_star hz₂_star hG_eq
    have hs_eq : ρ / cubeNorm3 (K₁.geomMap w₁ - K₁.pos u) =
        ρ / cubeNorm3 (K₁.geomMap w₂ - K₁.pos u) := by
      have h_u := congrFun hz_eq u
      rw [hz₁_u, hz₂_u] at h_u
      linarith
    ext i
    by_cases hiu : i = u
    · subst hiu; rw [hw₁_u, hw₂_u]
    · have h_i := congrFun hz_eq i
      rw [hz₁_i i hiu, hz₂_i i hiu, ← hs_eq] at h_i
      exact mul_left_cancel₀ (ne_of_gt hs₁) h_i

  rcases lt_or_eq_of_le (hMaxLe1 u hu) with hMaxLt | hMaxEq
  · have hdet2 : 0 < det2D (qPos τ₀.2.1 - qPos τ₀.1) (qPos τ₀.2.2 - qPos τ₀.1) :=
      hSqTri.1 _ (List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩)
    have hτ12 : τ₀.1 ≠ τ₀.2.1 := by
      intro h; rw [h] at hdet2; unfold det2D at hdet2; simp at hdet2
    have hτ13 : τ₀.1 ≠ τ₀.2.2 := by
      intro h; rw [h] at hdet2; unfold det2D at hdet2; simp at hdet2
    have hτ23 : τ₀.2.1 ≠ τ₀.2.2 := by
      intro h; rw [h] at hdet2; unfold det2D at hdet2; dsimp at hdet2; linarith
    have hCycTri : ∃ z₀ z₁ : Fin K₁.n,
        u ≠ z₀ ∧ u ≠ z₁ ∧ z₀ ≠ z₁ ∧
        dTriFinset τ₀ = {u, z₀, z₁} ∧
        ∀ w : Fin K₁.n,
          det3Vec (K₁.pos z₀ - K₁.pos u) (K₁.pos z₁ - K₁.pos u) (K₁.pos w - K₁.pos u) =
            diskTriSeedDet K₁ τ₀ w := by
      have hu_cases : u = τ₀.1 ∨ u = τ₀.2.1 ∨ u = τ₀.2.2 := by
        simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hu_τ₀
      rcases hu_cases with rfl | rfl | rfl
      · refine ⟨τ₀.2.1, τ₀.2.2, hτ12, hτ13, hτ23, rfl, fun w => rfl⟩
      · refine ⟨τ₀.2.2, τ₀.1, hτ23, hτ12.symm, hτ13.symm, ?_, fun w => ?_⟩
        · ext q; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        · dsimp only [diskTriSeedDet, det3Vec, PiLp.sub_apply]; ring
      · refine ⟨τ₀.1, τ₀.2.1, hτ13.symm, hτ23.symm, hτ12, ?_, fun w => ?_⟩
        · ext q; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        · dsimp only [diskTriSeedDet, det3Vec, PiLp.sub_apply]; ring
    obtain ⟨z₀, z₁, huz₀, huz₁, hz₀z₁, hdTri_eq, hSeedDetCyc⟩ := hCycTri
    have hdTriCard3 : (dTriFinset τ₀).card = 3 := by
      rw [hdTri_eq]
      simp [huz₀, huz₁, hz₀z₁]

    have hBuildSide : ∀ b : Bool,
        ∃ pd_b : R3 × Fin 3 × ℝ × ℝ × ℝ,
          let q_c := pd_b.1
          let i₀ := pd_b.2.1
          let σ₀ := pd_b.2.2.1
          let ρ' := pd_b.2.2.2.1
          let η := pd_b.2.2.2.2
          0 < ρ' ∧ (σ₀ = 1 ∨ σ₀ = -1) ∧ q_c ∈ plCubeBdry ρ' ∧ q_c i₀ = σ₀ * ρ' ∧ 0 < η ∧
          (∀ j : Fin 3, j ≠ i₀ → |q_c j| + η < ρ') ∧
          (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
            Disjoint {y : R3 | y - K₁.pos u ∈ closedCube3 ρ'}
              (K₁.geomMap '' simplexCarrier K₁.n (tetFinset t₁ \ {u}))) ∧
          (∀ t₁ ∈ K₁.tets, u ∈ tetFinset t₁ →
            ¬ IsDiskSeedTet K₁ DVerts τ₀ (!b) t₁ →
            ∀ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u}),
              let v := K₁.geomMap w - K₁.pos u
              0 < cubeNorm3 v ∧ cubeSphereProj ρ' v ∉ cubeFacePatchOpen ρ' i₀ σ₀ q_c η) := by
      intro b
      obtain ⟨t_opp, ht_opp, _⟩ := hSeedExUniq τ₀ hτ₀ (!b)
      have hcard_sdiff : (tetFinset t_opp \ dTriFinset τ₀).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card ht_opp.2.1
        rw [hdTriCard3, hTetCard4 t_opp ht_opp.1] at hadd
        omega
      obtain ⟨b_opp, hb_opp_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hb_opp_mem : b_opp ∈ tetFinset t_opp \ dTriFinset τ₀ := by
        rw [hb_opp_eq]; exact Finset.mem_singleton_self b_opp
      have hb_opp_not_tri : b_opp ∉ dTriFinset τ₀ := (Finset.mem_sdiff.mp hb_opp_mem).2
      rw [hdTri_eq] at hb_opp_not_tri
      have hb_ne_u : b_opp ≠ u := fun h => hb_opp_not_tri (by simp [h])
      have hb_ne_z₀ : b_opp ≠ z₀ := fun h => hb_opp_not_tri (by simp [h])
      have hb_ne_z₁ : b_opp ≠ z₁ := fun h => hb_opp_not_tri (by simp [h])
      have htet_opp_eq : tetFinset t_opp = {b_opp, u, z₀, z₁} := by
        have hunion := Finset.sdiff_union_of_subset ht_opp.2.1
        rw [hb_opp_eq, hdTri_eq] at hunion
        simpa only [Finset.singleton_union] using hunion.symm
      have htet_opp_sdiff : tetFinset t_opp \ {u} = {b_opp, z₀, z₁} := by
        ext q
        rw [htet_opp_eq]
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hqu⟩
          · exact Or.inl rfl
          · exact absurd rfl hqu
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, hb_ne_u⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), huz₀.symm⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), huz₁.symm⟩
      have hSeedSign := (ht_opp.2.2 b_opp hb_opp_mem).2
      have hDetNe : det3Vec (K₁.pos z₀ - K₁.pos u) (K₁.pos z₁ - K₁.pos u)
          (K₁.pos b_opp - K₁.pos u) ≠ 0 := by
        rw [hSeedDetCyc b_opp]
        cases b <;> simp at hSeedSign <;> linarith
      let V₀ : R3 := K₁.pos z₀ - K₁.pos u
      let V₁ : R3 := K₁.pos z₁ - K₁.pos u
      let V₂ : R3 := K₁.pos b_opp - K₁.pos u
      let mkFace3 : ℝ → ℝ → ℝ → (Fin K₁.n → ℝ) := fun α₀ α₁ α₂ =>
        α₀ • simpBarycenter K₁.n {z₀} + α₁ • simpBarycenter K₁.n {z₁} +
        α₂ • simpBarycenter K₁.n {b_opp}
      have hFace3Props : ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          mkFace3 α₀ α₁ α₂ ∈ simplexCarrier K₁.n (tetFinset t_opp \ {u}) ∧
          K₁.geomMap (mkFace3 α₀ α₁ α₂) - K₁.pos u = α₀ • V₀ + α₁ • V₁ + α₂ • V₂ := by
        intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro i
          dsimp only [mkFace3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hb0 : 0 ≤ simpBarycenter K₁.n {z₀} i := by simp [simpBarycenter]; split_ifs <;> norm_num
          have hb1 : 0 ≤ simpBarycenter K₁.n {z₁} i := by simp [simpBarycenter]; split_ifs <;> norm_num
          have hb2 : 0 ≤ simpBarycenter K₁.n {b_opp} i := by simp [simpBarycenter]; split_ifs <;> norm_num
          nlinarith
        · dsimp only [mkFace3]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSingleSum, mul_one]
          exact hsum
        · intro i hi
          rw [htet_opp_sdiff] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rcases hi with ⟨hib, hiz₀, hiz₁⟩
          dsimp only [mkFace3]
          simp [simpBarycenter, hiz₀, hiz₁, hib]
        · dsimp only [mkFace3, V₀, V₁, V₂]
          rw [hGeomAdd, hGeomAdd, hGeomSmul, hGeomSmul, hGeomSmul,
              hGeomSingle, hGeomSingle, hGeomSingle]
          have h1 : K₁.pos u = (α₀ + α₁ + α₂) • K₁.pos u := by rw [hsum, one_smul]
          nth_rw 1 [h1]
          module
      have hSimpNorm : ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          ρ < cubeNorm3 (α₀ • V₀ + α₁ • V₁ + α₂ • V₂) := by
        intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
        obtain ⟨hw_mem, hw_vec⟩ := hFace3Props α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
        have hw_link : mkFace3 α₀ α₁ α₂ ∈ linkCarrier :=
          ⟨t_opp, ht_opp.1, ht_opp.2.1 hu_τ₀, hw_mem⟩
        rw [← hw_vec]
        exact (hLinkNormBdry _ hw_link).1
      obtain ⟨q_c, i₀, σ₀, η, hσ₀, hqc_bdry, hqc_i₀, hη_pos, hqc_eta, hPullback, _⟩ :=
        zh_tie_broken_seed_puncture_and_collar_3d ρ V₀ V₁ V₂ hρ_pos hDetNe hSimpNorm
      refine ⟨(q_c, i₀, σ₀, ρ, η), hρ_pos, hσ₀, hqc_bdry, hqc_i₀, hη_pos, hqc_eta, hCubeDisj, ?_⟩
      intro t₁ ht₁ hu_t₁ hNotOpp w hw
      have hw_link : w ∈ linkCarrier := ⟨t₁, ht₁, hu_t₁, hw⟩
      have hv_pos : 0 < cubeNorm3 (K₁.geomMap w - K₁.pos u) :=
        lt_trans hρ_pos (hLinkNormBdry w hw_link).1
      refine ⟨hv_pos, fun hInPatch => ?_⟩
      obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμ_sum, hProjEq⟩ :=
        hPullback (theta w) hInPatch
      obtain ⟨hwμ_mem, hwμ_vec⟩ :=
        hFace3Props μ₀ μ₁ μ₂ (by linarith) (by linarith) (by linarith) hμ_sum
      have hwμ_link : mkFace3 μ₀ μ₁ μ₂ ∈ linkCarrier :=
        ⟨t_opp, ht_opp.1, ht_opp.2.1 hu_τ₀, hwμ_mem⟩
      have hThetaEq : theta (mkFace3 μ₀ μ₁ μ₂) = theta w := by
        dsimp only [theta]
        rw [hwμ_vec]
        exact hProjEq
      have hw_eq : mkFace3 μ₀ μ₁ μ₂ = w := hInjTheta hwμ_link hw_link hThetaEq
      have hw_z₀ : 0 < w z₀ := by
        rw [← hw_eq]
        dsimp only [mkFace3]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
          ↓reduceIte, hz₀z₁, hb_ne_z₀.symm]
        linarith
      have hw_z₁ : 0 < w z₁ := by
        rw [← hw_eq]
        dsimp only [mkFace3]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
          ↓reduceIte, hz₀z₁.symm, hb_ne_z₁.symm]
        linarith
      have hw_b : 0 < w b_opp := by
        rw [← hw_eq]
        dsimp only [mkFace3]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
          ↓reduceIte, hb_ne_z₀, hb_ne_z₁]
        linarith
      have hPosInTet : ∀ x : Fin K₁.n, 0 < w x → x ∈ tetFinset t₁ := by
        intro x hx_pos
        by_contra hx_not
        have hx_not_sdiff : x ∉ tetFinset t₁ \ {u} :=
          fun hs => hx_not (Finset.mem_sdiff.mp hs).1
        rw [hw.2.2 x hx_not_sdiff] at hx_pos
        exact lt_irrefl 0 hx_pos
      have hSub4 : tetFinset t_opp ⊆ tetFinset t₁ := by
        intro x hx
        rw [htet_opp_eq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxb | hxu | hxz₀ | hxz₁
        · rw [hxb]; exact hPosInTet b_opp hw_b
        · rw [hxu]; exact hu_t₁
        · rw [hxz₀]; exact hPosInTet z₀ hw_z₀
        · rw [hxz₁]; exact hPosInTet z₁ hw_z₁
      have hEqFin : tetFinset t_opp = tetFinset t₁ :=
        Finset.eq_of_subset_of_card_le hSub4
          (by rw [hTetCard4 t₁ ht₁, hTetCard4 t_opp ht_opp.1])
      have hEqTet : t_opp = t₁ := hTetSetInj t_opp ht_opp.1 t₁ ht₁ hEqFin
      exact hNotOpp (hEqTet ▸ ht_opp)

    refine ⟨fun b => Classical.choose (hBuildSide b), τ₀, hτ₀, hu_τ₀, hSep_u, fun b => ?_⟩
    exact Classical.choose_spec (hBuildSide b)

  · obtain ⟨_, _, _, q_out, i₀, hq_bdry, hq_i₀_abs, hq_other, hq_not_star⟩ := hBdryRay hMaxEq
    let q_c : R3 := q_out - K₁.pos u
    let σ₀ : ℝ := if 0 ≤ q_c i₀ then 1 else -1
    have hσ₀ : σ₀ = 1 ∨ σ₀ = -1 := by
      dsimp only [σ₀]
      split_ifs <;> simp
    have hqc_i₀ : q_c i₀ = σ₀ * ρ := by
      have habs : |q_c i₀| = ρ := hq_i₀_abs
      dsimp only [σ₀]
      split_ifs with h0
      · rw [one_mul, ← habs, abs_of_nonneg h0]
      · have h0_lt : q_c i₀ < 0 := not_le.mp h0
        have hneg : -q_c i₀ = ρ := by rwa [abs_of_neg h0_lt] at habs
        linarith
    let i₁ : Fin 3 := ⟨(i₀.val + 1) % 3, by omega⟩
    let i₂ : Fin 3 := ⟨(i₀.val + 2) % 3, by omega⟩
    have hi₁_ne : i₁ ≠ i₀ := by intro h; have hv := congrArg Fin.val h; dsimp [i₁] at hv; omega
    have hi₂_ne : i₂ ≠ i₀ := by intro h; have hv := congrArg Fin.val h; dsimp [i₂] at hv; omega
    have hFin3Other : ∀ (a j : Fin 3), j ≠ a →
        j = ⟨(a.val + 1) % 3, by omega⟩ ∨ j = ⟨(a.val + 2) % 3, by omega⟩ := by
      decide
    have hOtherCases : ∀ j : Fin 3, j ≠ i₀ → j = i₁ ∨ j = i₂ :=
      fun j hj => hFin3Other i₀ j hj
    let δ_face : ℝ := min (ρ - |q_c i₁|) (ρ - |q_c i₂|)
    have hδ_face_pos : 0 < δ_face :=
      lt_min (sub_pos.mpr (hq_other i₁ hi₁_ne)) (sub_pos.mpr (hq_other i₂ hi₂_ne))
    have hδ_face_le : ∀ j : Fin 3, j ≠ i₀ → δ_face ≤ ρ - |q_c j| := by
      intro j hj
      rcases hOtherCases j hj with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _

    rcases linkCarrier.eq_empty_or_nonempty with hLinkEmpty | hLinkNe
    · let η : ℝ := δ_face / 2
      have hη_pos : 0 < η := half_pos hδ_face_pos
      refine ⟨fun _ => (q_c, i₀, σ₀, ρ, η), τ₀, hτ₀, hu_τ₀, hSep_u, fun _ => ?_⟩
      refine ⟨hρ_pos, hσ₀, hq_bdry, hqc_i₀, hη_pos, ?_, hCubeDisj, ?_⟩
      · intro j hj
        have hle := hδ_face_le j hj
        dsimp only [η]
        linarith
      · intro t₁ ht₁ hu_t₁ _ w hw
        have hw_link : w ∈ linkCarrier := ⟨t₁, ht₁, hu_t₁, hw⟩
        rw [hLinkEmpty] at hw_link
        exact False.elim hw_link
    · have hCompList : ∀ L : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
          IsCompact {w : Fin K₁.n → ℝ | ∃ t₁ ∈ L,
            u ∈ tetFinset t₁ ∧ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u})} := by
        intro L
        induction L with
        | nil =>
          have hEq : {w : Fin K₁.n → ℝ | ∃ t₁ ∈ ([] : List _),
              u ∈ tetFinset t₁ ∧ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u})} = ∅ := by
            ext w; simp
          rw [hEq]; exact isCompact_empty
        | cons hd tl ih =>
          by_cases hu_hd : u ∈ tetFinset hd
          · have hEq : {w : Fin K₁.n → ℝ | ∃ t₁ ∈ hd :: tl,
                u ∈ tetFinset t₁ ∧ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u})} =
              simplexCarrier K₁.n (tetFinset hd \ {u}) ∪
              {w : Fin K₁.n → ℝ | ∃ t₁ ∈ tl,
                u ∈ tetFinset t₁ ∧ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u})} := by
              ext w; simp [hu_hd]
            rw [hEq]
            exact (hCompSimp _).union ih
          · have hEq : {w : Fin K₁.n → ℝ | ∃ t₁ ∈ hd :: tl,
                u ∈ tetFinset t₁ ∧ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u})} =
              {w : Fin K₁.n → ℝ | ∃ t₁ ∈ tl,
                u ∈ tetFinset t₁ ∧ w ∈ simplexCarrier K₁.n (tetFinset t₁ \ {u})} := by
              ext w; simp [hu_hd]
            rw [hEq]
            exact ih
      have hCompLink : IsCompact linkCarrier := hCompList K₁.tets
      have hContV : Continuous (fun w : Fin K₁.n → ℝ => K₁.geomMap w - K₁.pos u) :=
        hContGeom.sub continuous_const
      have hContTheta : ContinuousOn theta linkCarrier := by
        refine (continuousOn_const.div (hContCubeNorm.comp hContV).continuousOn ?_).smul
          hContV.continuousOn
        intro w hw
        exact ne_of_gt (lt_trans hρ_pos (hLinkNormBdry w hw).1)
      let K_img : Set R3 := theta '' linkCarrier
      have hCompImg : IsCompact K_img := hCompLink.image_of_continuousOn hContTheta
      have hNeImg : K_img.Nonempty := hLinkNe.image theta
      have hContDistQc : Continuous (fun q : R3 => cubeNorm3 (q - q_c)) :=
        hContCubeNorm.comp (continuous_id.sub continuous_const)
      obtain ⟨q_min, hq_min_mem, hMinOn⟩ :=
        hCompImg.exists_isMinOn hNeImg hContDistQc.continuousOn
      have hMinLe : ∀ q ∈ K_img, cubeNorm3 (q_min - q_c) ≤ cubeNorm3 (q - q_c) :=
        isMinOn_iff.mp hMinOn
      have hd_min_pos : 0 < cubeNorm3 (q_min - q_c) := by
        have hnonneg : 0 ≤ cubeNorm3 (q_min - q_c) :=
          le_trans (abs_nonneg _) (hCoordLeCubeNorm (q_min - q_c) 0)
        rcases lt_or_eq_of_le hnonneg with hpos | hzero
        · exact hpos
        · exfalso
          have hq_eq : q_min = q_c := by
            ext k
            have hk : |(q_min - q_c) k| ≤ 0 :=
              hzero ▸ hCoordLeCubeNorm (q_min - q_c) k
            have hk0 : (q_min - q_c) k = 0 :=
              abs_eq_zero.mp (le_antisymm hk (abs_nonneg _))
            rw [PiLp.sub_apply] at hk0
            linarith
          rcases hq_min_mem with ⟨w₀, hw₀, hw₀_eq⟩
          obtain ⟨_, _, _, _, hz₀_star, hGz₀⟩ := hRadialInStar w₀ hw₀
          have hGz₀_qout : K₁.geomMap
              ((1 - ρ / cubeNorm3 (K₁.geomMap w₀ - K₁.pos u)) • simpBarycenter K₁.n {u} +
                (ρ / cubeNorm3 (K₁.geomMap w₀ - K₁.pos u)) • w₀) = q_out := by
            rw [hGz₀, hw₀_eq, hq_eq]
            dsimp only [q_c]
            abel
          exact hq_not_star ⟨_, hz₀_star, hGz₀_qout⟩
      let η : ℝ := min (δ_face / 2) (cubeNorm3 (q_min - q_c) / 2)
      have hη_pos : 0 < η := lt_min (half_pos hδ_face_pos) (half_pos hd_min_pos)
      have hη_le_face : η ≤ δ_face / 2 := min_le_left _ _
      have hη_le_min : η ≤ cubeNorm3 (q_min - q_c) / 2 := min_le_right _ _
      refine ⟨fun _ => (q_c, i₀, σ₀, ρ, η), τ₀, hτ₀, hu_τ₀, hSep_u, fun _ => ?_⟩
      refine ⟨hρ_pos, hσ₀, hq_bdry, hqc_i₀, hη_pos, ?_, hCubeDisj, ?_⟩
      · intro j hj
        have hle := hδ_face_le j hj
        linarith
      · intro t₁ ht₁ hu_t₁ _ w hw
        have hw_link : w ∈ linkCarrier := ⟨t₁, ht₁, hu_t₁, hw⟩
        have hv_pos : 0 < cubeNorm3 (K₁.geomMap w - K₁.pos u) :=
          lt_trans hρ_pos (hLinkNormBdry w hw_link).1
        refine ⟨hv_pos, fun hInPatch => ?_⟩
        have hAllLtEta : ∀ k : Fin 3, |(theta w - q_c) k| < η := by
          intro k
          rw [PiLp.sub_apply]
          by_cases hki : k = i₀
          · subst hki
            rw [hInPatch.2.1, hqc_i₀, sub_self, abs_zero]
            exact hη_pos
          · exact hInPatch.2.2 k hki
        have hNormLtEta : cubeNorm3 (theta w - q_c) < η :=
          max_lt (max_lt (hAllLtEta 0) (hAllLtEta 1)) (hAllLtEta 2)
        have hNormGeMin : cubeNorm3 (q_min - q_c) ≤ cubeNorm3 (theta w - q_c) :=
          hMinLe (theta w) (Set.mem_image_of_mem _ hw_link)
        linarith


theorem conformed_disk_two_sided_link_hemispheres : WindingEngineSpec →
    PuncturedCubeChartSpec →
    ∀ (O_B : Set R3) (K K₁ : CombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ)),
      IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      ∃ (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
        (dStarVerts : Fin K₁.n → List (Fin K₁.n))
        (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ),
        CoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData :=
by
  classical
  intro hWind hChart O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨hTriUniq, dStarVerts, hFans, hExhaust⟩ :=
    conformed_disk_2d_conformity_and_vertex_fans O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨hSeedExUniq, _, hSpokeCoh, hSharedEdgeSync, hAllReachSeed⟩ :=
    disk_seed_tets_and_edge_sector_coherence O_B K K₁ ι₁ g DVerts qPos dTris g₁ hConf
  obtain ⟨puncData, hSepPunc⟩ :=
    vertex_link_hemisphere_separation_and_punctures hWind hChart
      O_B K K₁ ι₁ g DVerts qPos dTris g₁ dStarVerts hConf hFans hSeedExUniq
  obtain ⟨_, _, _, _, _, _, hNodupMap, hDetPos, _, _, hEdgeLk,
    hSqTri, _, hDVerts_iff, _, _, _, _, _, _, _, _, _⟩ := hConf

  have hStepSymm : ∀ {u : Fin K₁.n} {x y : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      NonDiskDualStep K₁ DVerts u x y → NonDiskDualStep K₁ DVerts u y x := by
    rintro u x y ⟨hx, hy, hux, huy, hcard, hnotD⟩
    rw [Finset.inter_comm] at hcard hnotD
    exact ⟨hy, hx, huy, hux, hcard, hnotD⟩

  have hPathSymm : ∀ {u : Fin K₁.n} {x y : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) x y →
      Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) y x := by
    intro u x y hxy
    refine Relation.ReflTransGen.head_induction_on hxy Relation.ReflTransGen.refl ?_
    intro a c hac _ ih
    exact ih.tail (hStepSymm hac)

  have hTetCard4 : ∀ t ∈ K₁.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hdet := hDetPos t ht
    have h12 : t.1 ≠ t.2.1 := by
      intro h; rw [h] at hdet; simp [det3Vec] at hdet
    have h13 : t.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hdet; simp [det3Vec] at hdet
    have h14 : t.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet; simp [det3Vec] at hdet
    have h23 : t.2.1 ≠ t.2.2.1 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K₁.pos t.2.2.1 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
          (K₁.pos t.2.2.2 - K₁.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    have h24 : t.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K₁.pos t.2.2.2 - K₁.pos t.1) (K₁.pos t.2.2.1 - K₁.pos t.1)
          (K₁.pos t.2.2.2 - K₁.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    have h34 : t.2.2.1 ≠ t.2.2.2 := by
      intro h; rw [h] at hdet
      have hz : det3Vec (K₁.pos t.2.1 - K₁.pos t.1) (K₁.pos t.2.2.2 - K₁.pos t.1)
          (K₁.pos t.2.2.2 - K₁.pos t.1) = 0 := by unfold det3Vec; ring
      linarith
    simp [tetFinset, h12, h13, h14, h23, h24, h34]

  have hMaxLe1 : ∀ u ∈ DVerts, max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 := by
    intro u hu
    obtain ⟨τ, hτ, huτ⟩ := (hDVerts_iff u).mp hu
    have hqu_verts : qPos u ∈ ({qPos τ.1, qPos τ.2.1, qPos τ.2.2} : Set (ℝ × ℝ)) := by
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at huτ
      rcases huτ with rfl | rfl | rfl <;> simp
    have hqu_hull : qPos u ∈ triHull2D (qPos τ.1, qPos τ.2.1, qPos τ.2.2) :=
      subset_convexHull ℝ _ hqu_verts
    have hqu_sq : qPos u ∈ closedSquare2 1 := by
      rw [hSqTri.2.2]
      exact ⟨(qPos τ.1, qPos τ.2.1, qPos τ.2.2), List.mem_map.mpr ⟨τ, hτ, rfl⟩, hqu_hull⟩
    exact max_le hqu_sq.1 hqu_sq.2

  have hAllSeedsConn : ∀ u ∈ DVerts, ∀ b : Bool,
      ∀ τ_a ∈ dTris, u ∈ dTriFinset τ_a →
      ∀ τ_b ∈ dTris, u ∈ dTriFinset τ_b →
      ∀ t_a t_b,
        IsDiskSeedTet K₁ DVerts τ_a b t_a →
        IsDiskSeedTet K₁ DVerts τ_b b t_b →
        Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_a t_b := by
    intro u hu b τ_a hτ_a hu_a τ_b hτ_b hu_b t_a t_b ht_a ht_b
    obtain ⟨_, hu_not_zs, hzs_sub, hFan_lt, hFan_eq⟩ := hFans u hu
    obtain ⟨hExh_lt, hExh_eq⟩ := hExhaust u hu
    have hmem_ne : ∀ {x : Fin K₁.n}, x ∈ dStarVerts u → u ≠ x := by
      intro x hx h
      subst h
      exact hu_not_zs hx
    rcases lt_or_eq_of_le (hMaxLe1 u hu) with hlt | heq
    · obtain ⟨_, _, hConsec_lt⟩ := hFan_lt hlt
      let τ_c : Fin (dStarVerts u).length → Fin K₁.n × Fin K₁.n × Fin K₁.n :=
        fun i => Classical.choose (hConsec_lt i).2
      have hτ_c_mem : ∀ i : Fin (dStarVerts u).length, τ_c i ∈ dTris :=
        fun i => (Classical.choose_spec (hConsec_lt i).2).1
      have hτ_c_fin : ∀ i : Fin (dStarVerts u).length,
          dTriFinset (τ_c i) =
            {u, (dStarVerts u)[i.val]'i.isLt,
             (dStarVerts u)[(i.val + 1) % (dStarVerts u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} :=
        fun i => (Classical.choose_spec (hConsec_lt i).2).2
      let t_c : Fin (dStarVerts u).length → Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n :=
        fun i => Classical.choose (hSeedExUniq (τ_c i) (hτ_c_mem i) b)
      have ht_c : ∀ i : Fin (dStarVerts u).length, IsDiskSeedTet K₁ DVerts (τ_c i) b (t_c i) :=
        fun i => (Classical.choose_spec (hSeedExUniq (τ_c i) (hτ_c_mem i) b)).1
      have hAdj : ∀ (k : ℕ) (hk : k + 1 < (dStarVerts u).length),
          Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u)
            (t_c ⟨k, by omega⟩) (t_c ⟨k + 1, hk⟩) := by
        intro k hk
        let i₀ : Fin (dStarVerts u).length := ⟨k, by omega⟩
        let i₁ : Fin (dStarVerts u).length := ⟨k + 1, hk⟩
        let v : Fin K₁.n := (dStarVerts u)[k + 1]'hk
        have hv_zs : v ∈ dStarVerts u := List.getElem_mem _
        have hv_D : v ∈ DVerts := hzs_sub v hv_zs
        have huv : u ≠ v := hmem_ne hv_zs
        have hsub₀ : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset (τ_c i₀) := by
          rw [hτ_c_fin i₀]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · refine Or.inr (Or.inr ?_)
            dsimp only [v, i₀]
            congr 1
            exact (Nat.mod_eq_of_lt hk).symm
        have hsub₁ : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset (τ_c i₁) := by
          rw [hτ_c_fin i₁]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        exact hSpokeCoh (τ_c i₀) (hτ_c_mem i₀) (τ_c i₁) (hτ_c_mem i₁)
          u hu v hv_D huv hsub₀ hsub₁ b (t_c i₀) (t_c i₁) (ht_c i₀) (ht_c i₁)
      have hChain : ∀ (d k : ℕ) (hk : k + d < (dStarVerts u).length),
          Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u)
            (t_c ⟨k, by omega⟩) (t_c ⟨k + d, hk⟩) := by
        intro d
        induction d with
        | zero =>
          intro k hk
          simpa [Nat.add_zero] using Relation.ReflTransGen.refl
        | succ d ih =>
          intro k hk
          have hk1 : k + d < (dStarVerts u).length := by omega
          have hk2 : (k + d) + 1 < (dStarVerts u).length := by omega
          refine Relation.ReflTransGen.trans (ih k hk1) ?_
          simpa [Nat.add_assoc] using hAdj (k + d) hk2
      have hAnyIdx : ∀ i₁ i₂ : Fin (dStarVerts u).length,
          Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) (t_c i₁) (t_c i₂) := by
        intro i₁ i₂
        rcases le_total i₁.val i₂.val with hle | hle
        · have hd : i₁.val + (i₂.val - i₁.val) = i₂.val := Nat.add_sub_of_le hle
          have hpath := hChain (i₂.val - i₁.val) i₁.val (by omega)
          have heq₂ : (⟨i₁.val + (i₂.val - i₁.val), by omega⟩ : Fin (dStarVerts u).length) = i₂ :=
            Fin.ext hd
          rwa [heq₂] at hpath
        · have hd : i₂.val + (i₁.val - i₂.val) = i₁.val := Nat.add_sub_of_le hle
          have hpath := hChain (i₁.val - i₂.val) i₂.val (by omega)
          have heq₁ : (⟨i₂.val + (i₁.val - i₂.val), by omega⟩ : Fin (dStarVerts u).length) = i₁ :=
            Fin.ext hd
          rw [heq₁] at hpath
          exact hPathSymm hpath
      obtain ⟨i_a, hfin_a⟩ := hExh_lt hlt τ_a hτ_a hu_a
      obtain ⟨i_b, hfin_b⟩ := hExh_lt hlt τ_b hτ_b hu_b
      have hτ_eq_a : τ_a = τ_c i_a :=
        hTriUniq τ_a hτ_a (τ_c i_a) (hτ_c_mem i_a) (hfin_a.trans (hτ_c_fin i_a).symm)
      have hτ_eq_b : τ_b = τ_c i_b :=
        hTriUniq τ_b hτ_b (τ_c i_b) (hτ_c_mem i_b) (hfin_b.trans (hτ_c_fin i_b).symm)
      subst hτ_eq_a; subst hτ_eq_b
      have ht_eq_a : t_a = t_c i_a :=
        (hSeedExUniq (τ_c i_a) (hτ_c_mem i_a) b).unique ht_a (ht_c i_a)
      have ht_eq_b : t_b = t_c i_b :=
        (hSeedExUniq (τ_c i_b) (hτ_c_mem i_b) b).unique ht_b (ht_c i_b)
      rw [ht_eq_a, ht_eq_b]
      exact hAnyIdx i_a i_b
    · obtain ⟨_, _, hConsec_eq, _⟩ := hFan_eq heq
      let M : ℕ := (dStarVerts u).length - 1
      have hlt_len : ∀ i : Fin M, i.val + 1 < (dStarVerts u).length := by
        intro i; dsimp only [M] at i; omega
      let τ_l : Fin M → Fin K₁.n × Fin K₁.n × Fin K₁.n :=
        fun i => Classical.choose (hConsec_eq i.val (hlt_len i)).2
      have hτ_l_mem : ∀ i : Fin M, τ_l i ∈ dTris :=
        fun i => (Classical.choose_spec (hConsec_eq i.val (hlt_len i)).2).1
      have hτ_l_fin : ∀ i : Fin M,
          dTriFinset (τ_l i) =
            {u, (dStarVerts u)[i.val]'(Nat.lt_of_succ_lt (hlt_len i)),
             (dStarVerts u)[i.val + 1]'(hlt_len i)} :=
        fun i => (Classical.choose_spec (hConsec_eq i.val (hlt_len i)).2).2
      let t_l : Fin M → Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n :=
        fun i => Classical.choose (hSeedExUniq (τ_l i) (hτ_l_mem i) b)
      have ht_l : ∀ i : Fin M, IsDiskSeedTet K₁ DVerts (τ_l i) b (t_l i) :=
        fun i => (Classical.choose_spec (hSeedExUniq (τ_l i) (hτ_l_mem i) b)).1
      have hAdj : ∀ (k : ℕ) (hk : k + 1 < M),
          Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u)
            (t_l ⟨k, by omega⟩) (t_l ⟨k + 1, hk⟩) := by
        intro k hk
        let i₀ : Fin M := ⟨k, by omega⟩
        let i₁ : Fin M := ⟨k + 1, hk⟩
        let v : Fin K₁.n := (dStarVerts u)[k + 1]'(hlt_len i₀)
        have hv_zs : v ∈ dStarVerts u := List.getElem_mem _
        have hv_D : v ∈ DVerts := hzs_sub v hv_zs
        have huv : u ≠ v := hmem_ne hv_zs
        have hsub₀ : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset (τ_l i₀) := by
          rw [hτ_l_fin i₀]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        have hsub₁ : ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset (τ_l i₁) := by
          rw [hτ_l_fin i₁]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        exact hSpokeCoh (τ_l i₀) (hτ_l_mem i₀) (τ_l i₁) (hτ_l_mem i₁)
          u hu v hv_D huv hsub₀ hsub₁ b (t_l i₀) (t_l i₁) (ht_l i₀) (ht_l i₁)
      have hChain : ∀ (d k : ℕ) (hk : k + d < M),
          Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u)
            (t_l ⟨k, by omega⟩) (t_l ⟨k + d, hk⟩) := by
        intro d
        induction d with
        | zero =>
          intro k hk
          simpa [Nat.add_zero] using Relation.ReflTransGen.refl
        | succ d ih =>
          intro k hk
          have hk1 : k + d < M := by omega
          have hk2 : (k + d) + 1 < M := by omega
          refine Relation.ReflTransGen.trans (ih k hk1) ?_
          simpa [Nat.add_assoc] using hAdj (k + d) hk2
      have hAnyIdx : ∀ i₁ i₂ : Fin M,
          Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) (t_l i₁) (t_l i₂) := by
        intro i₁ i₂
        rcases le_total i₁.val i₂.val with hle | hle
        · have hd : i₁.val + (i₂.val - i₁.val) = i₂.val := Nat.add_sub_of_le hle
          have hpath := hChain (i₂.val - i₁.val) i₁.val (by omega)
          have heq₂ : (⟨i₁.val + (i₂.val - i₁.val), by omega⟩ : Fin M) = i₂ := Fin.ext hd
          rwa [heq₂] at hpath
        · have hd : i₂.val + (i₁.val - i₂.val) = i₁.val := Nat.add_sub_of_le hle
          have hpath := hChain (i₁.val - i₂.val) i₂.val (by omega)
          have heq₁ : (⟨i₂.val + (i₁.val - i₂.val), by omega⟩ : Fin M) = i₁ := Fin.ext hd
          rw [heq₁] at hpath
          exact hPathSymm hpath
      obtain ⟨k_a, hk_a, hfin_a⟩ := hExh_eq heq τ_a hτ_a hu_a
      obtain ⟨k_b, hk_b, hfin_b⟩ := hExh_eq heq τ_b hτ_b hu_b
      let i_a : Fin M := ⟨k_a, by dsimp only [M]; omega⟩
      let i_b : Fin M := ⟨k_b, by dsimp only [M]; omega⟩
      have hτ_eq_a : τ_a = τ_l i_a :=
        hTriUniq τ_a hτ_a (τ_l i_a) (hτ_l_mem i_a) (hfin_a.trans (hτ_l_fin i_a).symm)
      have hτ_eq_b : τ_b = τ_l i_b :=
        hTriUniq τ_b hτ_b (τ_l i_b) (hτ_l_mem i_b) (hfin_b.trans (hτ_l_fin i_b).symm)
      subst hτ_eq_a; subst hτ_eq_b
      have ht_eq_a : t_a = t_l i_a :=
        (hSeedExUniq (τ_l i_a) (hτ_l_mem i_a) b).unique ht_a (ht_l i_a)
      have ht_eq_b : t_b = t_l i_b :=
        (hSeedExUniq (τ_l i_b) (hτ_l_mem i_b) b).unique ht_b (ht_l i_b)
      rw [ht_eq_a, ht_eq_b]
      exact hAnyIdx i_a i_b

  have hNoPlusMinus : ∀ u ∈ DVerts,
      ∀ τ_a ∈ dTris, u ∈ dTriFinset τ_a →
      ∀ τ_b ∈ dTris, u ∈ dTriFinset τ_b →
      ∀ t_pos t_neg,
        IsDiskSeedTet K₁ DVerts τ_a true t_pos →
        IsDiskSeedTet K₁ DVerts τ_b false t_neg →
        ¬ Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_pos t_neg := by
    intro u hu τ_a hτ_a hu_a τ_b hτ_b hu_b t_pos t_neg ht_pos ht_neg hConn
    obtain ⟨τ₀, hτ₀, huτ₀, hSep₀, _⟩ := hSepPunc u hu
    obtain ⟨t_pos0, ht_pos0, _⟩ := hSeedExUniq τ₀ hτ₀ true
    obtain ⟨t_neg0, ht_neg0, _⟩ := hSeedExUniq τ₀ hτ₀ false
    have h1 := hAllSeedsConn u hu true τ₀ hτ₀ huτ₀ τ_a hτ_a hu_a t_pos0 t_pos ht_pos0 ht_pos
    have h2 := hAllSeedsConn u hu false τ_b hτ_b hu_b τ₀ hτ₀ huτ₀ t_neg t_neg0 ht_neg ht_neg0
    exact hSep₀ t_pos0 t_neg0 ht_pos0 ht_neg0 (h1.trans (hConn.trans h2))

  let ReachSeed : Bool → Fin K₁.n → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Prop :=
    fun b u t => ∃ τ ∈ dTris, u ∈ dTriFinset τ ∧ ∃ t_seed,
      IsDiskSeedTet K₁ DVerts τ b t_seed ∧
      Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_seed t
  let sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool :=
    fun t => decide (∃ v ∈ DVerts, v ∈ tetFinset t ∧ ReachSeed true v t)

  have hReachExcl : ∀ u ∈ DVerts, ∀ t, ReachSeed true u t → ReachSeed false u t → False := by
    rintro u hu t ⟨τ_a, hτ_a, hu_a, t_pos, ht_pos, hp_pos⟩
      ⟨τ_b, hτ_b, hu_b, t_neg, ht_neg, hp_neg⟩
    exact hNoPlusMinus u hu τ_a hτ_a hu_a τ_b hτ_b hu_b t_pos t_neg ht_pos ht_neg
      (hp_pos.trans (hPathSymm hp_neg))

  have hReachEither : ∀ u ∈ DVerts, ∀ t ∈ K₁.tets, u ∈ tetFinset t →
      ReachSeed true u t ∨ ReachSeed false u t := by
    intro u hu t ht hut
    obtain ⟨τ, hτ, huτ, b, t_seed, ht_seed, hpath⟩ := hAllReachSeed u hu t ht hut
    cases b
    · exact Or.inr ⟨τ, hτ, huτ, t_seed, ht_seed, hpath⟩
    · exact Or.inl ⟨τ, hτ, huτ, t_seed, ht_seed, hpath⟩

  have hReachCrossVert : ∀ t ∈ K₁.tets, ∀ u ∈ DVerts, ∀ v ∈ DVerts,
      u ∈ tetFinset t → v ∈ tetFinset t → ∀ b : Bool,
      ReachSeed b v t → ReachSeed b u t := by
    intro t ht u hu v hv hut hvt b hrv
    by_cases huv : u = v
    · rwa [huv]
    · obtain ⟨τ, hτ, b₀, t_seed, hsub_uv, ht_seed, hp_u, hp_v⟩ :=
        hSharedEdgeSync t ht u hu v hv huv hut hvt
      have huτ : u ∈ dTriFinset τ := hsub_uv (by simp)
      have hvτ : v ∈ dTriFinset τ := hsub_uv (by simp)
      have hru₀ : ReachSeed b₀ u t := ⟨τ, hτ, huτ, t_seed, ht_seed, hp_u⟩
      have hrv₀ : ReachSeed b₀ v t := ⟨τ, hτ, hvτ, t_seed, ht_seed, hp_v⟩
      cases b₀ <;> cases b
      · exact hru₀
      · exfalso; exact hReachExcl v hv t hrv hrv₀
      · exfalso; exact hReachExcl v hv t hrv₀ hrv
      · exact hru₀

  have hSideIff : ∀ u ∈ DVerts, ∀ t ∈ K₁.tets, u ∈ tetFinset t → ∀ b : Bool,
      sideOfTet t = b ↔ ReachSeed b u t := by
    intro u hu t ht hut b
    have hTrueIff : sideOfTet t = true ↔ ReachSeed true u t := by
      dsimp only [sideOfTet]
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨v, hv, hvt, hrv⟩
        exact hReachCrossVert t ht u hu v hv hut hvt true hrv
      · intro hru
        exact ⟨u, hu, hut, hru⟩
    cases b
    · constructor
      · intro hfalse
        have hnot : ¬ ReachSeed true u t := by
          intro hrt
          have htrue : sideOfTet t = true := hTrueIff.mpr hrt
          rw [hfalse] at htrue
          exact Bool.noConfusion htrue
        rcases hReachEither u hu t ht hut with hrt | hrf
        · exact absurd hrt hnot
        · exact hrf
      · intro hrf
        cases hval : sideOfTet t
        · rfl
        · exfalso
          exact hReachExcl u hu t (hTrueIff.mp hval) hrf
    · exact hTrueIff

  refine ⟨sideOfTet, dStarVerts, puncData, ?_, hFans, ?_⟩
  · intro τ hτ b
    have hτ1_in : τ.1 ∈ dTriFinset τ := by simp [dTriFinset]
    have hτ1_D : τ.1 ∈ DVerts := (hDVerts_iff τ.1).mpr ⟨τ, hτ, hτ1_in⟩
    obtain ⟨t_b, ht_b, hUniq_b⟩ := hSeedExUniq τ hτ b
    have hτ1_tet : τ.1 ∈ tetFinset t_b := ht_b.2.1 hτ1_in
    have hSide_tb : sideOfTet t_b = b :=
      (hSideIff τ.1 hτ1_D t_b ht_b.1 hτ1_tet b).mpr
        ⟨τ, hτ, hτ1_in, t_b, ht_b, Relation.ReflTransGen.refl⟩
    refine ⟨t_b, ⟨ht_b.1, ht_b.2.1, hSide_tb, ht_b.2.2⟩, ?_⟩
    rintro t' ⟨ht'_mem, ht'_sub, _, ht'_w⟩
    exact hUniq_b t' ⟨ht'_mem, ht'_sub, ht'_w⟩
  · intro u hu b
    let lkB := K₁.tets.filter (fun t => decide (u ∈ tetFinset t) && (sideOfTet t == b))
    obtain ⟨τ₀, hτ₀, huτ₀, _, hPunc_all⟩ := hSepPunc u hu
    obtain ⟨hρ_pos, hσ₀, hqc_bdry, hqc_i₀, hη_pos, hqc_eta, hDisjCube, hAvoidPatch⟩ :=
      hPunc_all b
    obtain ⟨t_b0, ht_b0, _⟩ := hSeedExUniq τ₀ hτ₀ b
    have hu_tb0 : u ∈ tetFinset t_b0 := ht_b0.2.1 huτ₀
    have hSide_tb0 : sideOfTet t_b0 = b :=
      (hSideIff u hu t_b0 ht_b0.1 hu_tb0 b).mpr
        ⟨τ₀, hτ₀, huτ₀, t_b0, ht_b0, Relation.ReflTransGen.refl⟩
    have htb0_lkB : t_b0 ∈ lkB := by
      dsimp only [lkB]
      rw [List.mem_filter]
      refine ⟨ht_b0.1, ?_⟩
      simp [hu_tb0, hSide_tb0]
    have hStepInv : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
        u ∈ tetFinset t₁ → u ∈ tetFinset t₂ →
        (tetFinset t₁ ∩ tetFinset t₂).card = 3 →
        ¬ (tetFinset t₁ ∩ tetFinset t₂ ⊆ DVerts) →
        sideOfTet t₁ = sideOfTet t₂ := by
      intro t₁ ht₁ t₂ ht₂ hu₁ hu₂ hcard hnotD
      have hStep : NonDiskDualStep K₁ DVerts u t₁ t₂ := ⟨ht₁, ht₂, hu₁, hu₂, hcard, hnotD⟩
      obtain ⟨τ, hτ, huτ, t_seed, ht_seed, hpath⟩ :=
        (hSideIff u hu t₁ ht₁ hu₁ (sideOfTet t₁)).mp rfl
      have hSide₂ : sideOfTet t₂ = sideOfTet t₁ :=
        (hSideIff u hu t₂ ht₂ hu₂ (sideOfTet t₁)).mpr
          ⟨τ, hτ, huτ, t_seed, ht_seed, hpath.tail hStep⟩
      exact hSide₂.symm
    refine ⟨List.ne_nil_of_mem htb0_lkB, hStepInv, ?_, ?_,
      hρ_pos, hσ₀, hqc_bdry, hqc_i₀, hη_pos, hqc_eta, hDisjCube, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ hu₁ hu₂ w hwNotD hw₁ hw₂
      have huw : u ≠ w := fun heq => hwNotD (heq ▸ hu)
      let e : Finset (Fin K₁.n) := {u, w}
      have he_card : e.card = 2 := Finset.card_pair huw
      have he_sub₁ : e ⊆ tetFinset t₁ := by
        intro x hx
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have he_sub₂ : e ⊆ tetFinset t₂ := by
        intro x hx
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have he_simp : K₁.isSimplexOf e := ⟨⟨u, by simp [e]⟩, t₁, ht₁, he_sub₁⟩
      let lkEdges :=
        (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      let lkVerts := Finset.univ.filter (fun z => ∃ s ∈ lkEdges, z ∈ s)
      have hConnE : IsSimpleGraphConn lkVerts lkEdges := (hEdgeLk e he_card he_simp).1
      have hSameAtVert : ∀ (z : Fin K₁.n)
          (ta tb : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
          ta ∈ K₁.tets → tb ∈ K₁.tets →
          e ⊆ tetFinset ta → e ⊆ tetFinset tb →
          z ∈ tetFinset ta \ e → z ∈ tetFinset tb \ e →
          sideOfTet ta = sideOfTet tb := by
        intro z ta tb hta htb hsub_a hsub_b hz_a hz_b
        obtain ⟨hz_in_a, hz_not_e⟩ := Finset.mem_sdiff.mp hz_a
        obtain ⟨hz_in_b, _⟩ := Finset.mem_sdiff.mp hz_b
        have hzu : z ≠ u := fun h => hz_not_e (by simp [e, h])
        have hzw : z ≠ w := fun h => hz_not_e (by simp [e, h])
        have h3_sub : ({u, w, z} : Finset (Fin K₁.n)) ⊆ tetFinset ta ∩ tetFinset tb := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_inter]
          rcases hx with rfl | rfl | rfl
          · exact ⟨hsub_a (by simp [e]), hsub_b (by simp [e])⟩
          · exact ⟨hsub_a (by simp [e]), hsub_b (by simp [e])⟩
          · exact ⟨hz_in_a, hz_in_b⟩
        have h3_card : ({u, w, z} : Finset (Fin K₁.n)).card = 3 := by
          simp [huw, hzu.symm, hzw.symm]
        have hle_inter : 3 ≤ (tetFinset ta ∩ tetFinset tb).card := by
          rw [← h3_card]
          exact Finset.card_le_card h3_sub
        have hhi_inter : (tetFinset ta ∩ tetFinset tb).card ≤ 4 := by
          rw [← hTetCard4 ta hta]
          exact Finset.card_le_card Finset.inter_subset_left
        have h3_or_4 : (tetFinset ta ∩ tetFinset tb).card = 3 ∨
            (tetFinset ta ∩ tetFinset tb).card = 4 := by omega
        rcases h3_or_4 with hc3 | hc4
        · refine hStepInv ta hta tb htb (hsub_a (by simp [e])) (hsub_b (by simp [e])) hc3 ?_
          intro hSubD
          exact hwNotD (hSubD (Finset.mem_inter.mpr ⟨hsub_a (by simp [e]), hsub_b (by simp [e])⟩))
        · have heq_a : tetFinset ta ∩ tetFinset tb = tetFinset ta :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc4, hTetCard4 ta hta])
          have heq_b : tetFinset ta ∩ tetFinset tb = tetFinset tb :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc4, hTetCard4 tb htb])
          have htet_eq : tetFinset ta = tetFinset tb := heq_a.symm.trans heq_b
          rw [List.inj_on_of_nodup_map hNodupMap hta htb htet_eq]
      have hs₁_card : (tetFinset t₁ \ e).card = 2 := by
        rw [Finset.card_sdiff_of_subset he_sub₁, hTetCard4 t₁ ht₁, he_card]
      have hs₂_card : (tetFinset t₂ \ e).card = 2 := by
        rw [Finset.card_sdiff_of_subset he_sub₂, hTetCard4 t₂ ht₂, he_card]
      obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t₁ \ e).card)
      obtain ⟨z₂, hz₂⟩ := Finset.card_pos.mp (by omega : 0 < (tetFinset t₂ \ e).card)
      have hz₁_verts : z₁ ∈ lkVerts := by
        simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨tetFinset t₁ \ e, ⟨t₁, ⟨ht₁, he_sub₁⟩, rfl⟩, hz₁⟩
      have hz₂_verts : z₂ ∈ lkVerts := by
        simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨tetFinset t₂ \ e, ⟨t₂, ⟨ht₂, he_sub₂⟩, rfl⟩, hz₂⟩
      have hWalkEq : ∀ {a c : Fin K₁.n},
          Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) a c →
          ∀ ta ∈ K₁.tets, e ⊆ tetFinset ta → a ∈ tetFinset ta \ e →
          ∀ tc ∈ K₁.tets, e ⊆ tetFinset tc → c ∈ tetFinset tc \ e →
          sideOfTet ta = sideOfTet tc := by
        intro a c hac
        refine Relation.ReflTransGen.head_induction_on hac ?_ ?_
        · intro ta hta hsub_a ha_a tc htc hsub_c ha_c
          exact hSameAtVert c ta tc hta htc hsub_a hsub_c ha_a ha_c
        · rintro x y ⟨s, hs_mem, hx_s, hy_s⟩ _ ih tx htx hsub_x hx_x tc htc hsub_c hc_c
          simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq] at hs_mem
          obtain ⟨t_mid, ⟨ht_mid, hsub_mid⟩, rfl⟩ := hs_mem
          exact (hSameAtVert x tx t_mid htx ht_mid hsub_x hsub_mid hx_x hx_s).trans
            (ih t_mid ht_mid hsub_mid hy_s tc htc hsub_c hc_c)
      exact hWalkEq (hConnE.2 z₁ hz₁_verts z₂ hz₂_verts)
        t₁ ht₁ he_sub₁ hz₁ t₂ ht₂ he_sub₂ hz₂
    · intro t_a ht_a t_b ht_b
      have hMemLkB : ∀ {t}, t ∈ lkB ↔ t ∈ K₁.tets ∧ u ∈ tetFinset t ∧ sideOfTet t = b := by
        intro t
        simp only [lkB, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      obtain ⟨hta_mem, hua_in, hsa_eq⟩ := hMemLkB.mp ht_a
      obtain ⟨htb_mem, hub_in, hsb_eq⟩ := hMemLkB.mp ht_b
      obtain ⟨τ_a, hτ_a, hu_τa, t_sa, ht_sa, hp_sa⟩ := (hSideIff u hu t_a hta_mem hua_in b).mp hsa_eq
      obtain ⟨τ_b, hτ_b, hu_τb, t_sb, ht_sb, hp_sb⟩ := (hSideIff u hu t_b htb_mem hub_in b).mp hsb_eq
      have hp_seeds := hAllSeedsConn u hu b τ_a hτ_a hu_τa τ_b hτ_b hu_τb t_sa t_sb ht_sa ht_sb
      have hp_ab : Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) t_a t_b :=
        (hPathSymm hp_sa).trans (hp_seeds.trans hp_sb)
      have hLiftLkB : ∀ {x y},
          Relation.ReflTransGen (NonDiskDualStep K₁ DVerts u) x y →
          x ∈ lkB →
          Relation.ReflTransGen (fun p q => p ∈ lkB ∧ q ∈ lkB ∧
            ((tetFinset p ∩ tetFinset q).card = 3 ∧ ¬ (tetFinset p ∩ tetFinset q ⊆ DVerts))) x y := by
        intro x y hxy
        refine Relation.ReflTransGen.head_induction_on hxy ?_ ?_
        · intro _; exact Relation.ReflTransGen.refl
        · intro p q hpq _ ih hp_lkB
          obtain ⟨hp_mem, hup_in, hsp_eq⟩ := hMemLkB.mp hp_lkB
          have hsq_eq : sideOfTet q = b :=
            (hStepInv p hp_mem q hpq.2.1 hup_in hpq.2.2.2.1 hpq.2.2.2.2.1 hpq.2.2.2.2.2).symm.trans
              hsp_eq
          have hq_lkB : q ∈ lkB := hMemLkB.mpr ⟨hpq.2.1, hpq.2.2.2.1, hsq_eq⟩
          exact Relation.ReflTransGen.head
            ⟨hp_lkB, hq_lkB, hpq.2.2.2.2.1, hpq.2.2.2.2.2⟩
            (ih hq_lkB)
      exact hLiftLkB hp_ab ht_a
    · intro t₁ ht₁ w hw
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht₁
      obtain ⟨ht₁_mem, hu_t₁, hs_t₁⟩ := ht₁
      have hNotOpp : ¬ IsDiskSeedTet K₁ DVerts τ₀ (!b) t₁ := by
        intro hOpp
        have hs_opp : sideOfTet t₁ = !b :=
          (hSideIff u hu t₁ ht₁_mem hu_t₁ (!b)).mpr
            ⟨τ₀, hτ₀, huτ₀, t₁, hOpp, Relation.ReflTransGen.refl⟩
        rw [hs_t₁] at hs_opp
        cases b <;> exact Bool.noConfusion hs_opp
      exact hAvoidPatch t₁ ht₁_mem hu_t₁ hNotOpp w hw

