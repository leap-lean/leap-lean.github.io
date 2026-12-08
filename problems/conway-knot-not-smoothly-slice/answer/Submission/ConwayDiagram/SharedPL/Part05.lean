import ChallengeDeps
import Mathlib
import Submission.Shared.Part04
import Submission.ConwayDiagram.SharedPL.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem square_boundary_poly_and_perim_reparam : WindingEngineSpec →
    (∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
       (Q : List (ℝ × ℝ)) (h3 : cyc.length = 3),
      tris = [({cyc[0]'(by omega), cyc[1]'(by omega), cyc[2]'(by omega)} : Finset (Fin N))] →
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      IsWeakConvexCCW Q →
      Q.length = 3 →
      ∃ (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → (Fin N → ℝ)),
        ConvexDiskParamData N tris cyc Q pTris Φ) ∧
    (∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N)),
      4 ≤ cyc.length →
      IsWeakConvexCCW (squareBdryPoly cyc.length) ∧
      (squareBdryPoly cyc.length).length = cyc.length ∧
      ∀ (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → (Fin N → ℝ)),
        ConvexDiskParamData N tris cyc (squareBdryPoly cyc.length) sqTris Φ →
        ∃ θ : ℝ → ℝ,
          IsSquareTri2 sqTris ∧
          ContinuousOn Φ (closedSquare2 1) ∧
          Set.InjOn Φ (closedSquare2 1) ∧
          Φ '' (closedSquare2 1) = surf2Carrier N tris ∧
          (∀ T ∈ sqTris,
            (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
            (∃ f ∈ tris, Φ '' (triHull2D T) ⊆ simplexCarrier N f)) ∧
          (∀ p ∈ closedSquare2 1, Φ p ∈ surf2BdryCarrier N tris ↔ max (|p.1|) (|p.2|) = 1) ∧
          ContinuousOn θ (Set.Icc (0 : ℝ) 1) ∧
          θ 0 = 0 ∧
          θ 1 = 1 ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, θ t ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, Φ (sqPerimParam 1 (8 * t)) = polyCycleLoop cyc (θ t))) ∧
    (∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N)),
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      cyc.length = 3 →
      ∃ (tris₄ : List (Finset (Fin (N + 1)))) (cyc₄ : List (Fin (N + 1))),
        cyc₄.length = 4 ∧
        IsCombDisk2 (N + 1) tris₄ ∧
        IsBdryCycleWalk2 (N + 1) tris₄ cyc₄ ∧
        ∀ (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
          (Φ₄ : ℝ × ℝ → (Fin (N + 1) → ℝ)) (θ₄ : ℝ → ℝ),
          IsSquareTri2 sqTris →
          ContinuousOn Φ₄ (closedSquare2 1) →
          Set.InjOn Φ₄ (closedSquare2 1) →
          Φ₄ '' (closedSquare2 1) = surf2Carrier (N + 1) tris₄ →
          (∀ T ∈ sqTris,
            (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ), Set.EqOn Φ₄ A (triHull2D T)) ∧
            (∃ f ∈ tris₄, Φ₄ '' (triHull2D T) ⊆ simplexCarrier (N + 1) f)) →
          (∀ p ∈ closedSquare2 1,
            Φ₄ p ∈ surf2BdryCarrier (N + 1) tris₄ ↔ max (|p.1|) (|p.2|) = 1) →
          ContinuousOn θ₄ (Set.Icc (0 : ℝ) 1) →
          θ₄ 0 = 0 →
          θ₄ 1 = 1 →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, θ₄ t ∈ Set.Icc (0 : ℝ) 1) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, Φ₄ (sqPerimParam 1 (8 * t)) = polyCycleLoop cyc₄ (θ₄ t)) →
          ∃ (Φ : ℝ × ℝ → (Fin N → ℝ)) (θ : ℝ → ℝ),
            ContinuousOn Φ (closedSquare2 1) ∧
            Set.InjOn Φ (closedSquare2 1) ∧
            Φ '' (closedSquare2 1) = surf2Carrier N tris ∧
            (∀ T ∈ sqTris,
              (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
              (∃ f ∈ tris, Φ '' (triHull2D T) ⊆ simplexCarrier N f)) ∧
            (∀ p ∈ closedSquare2 1, Φ p ∈ surf2BdryCarrier N tris ↔ max (|p.1|) (|p.2|) = 1) ∧
            ContinuousOn θ (Set.Icc (0 : ℝ) 1) ∧
            θ 0 = 0 ∧
            θ 1 = 1 ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, θ t ∈ Set.Icc (0 : ℝ) 1) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, Φ (sqPerimParam 1 (8 * t)) = polyCycleLoop cyc (θ t))) :=
by
  intro _hWind
  refine ⟨?_, ?_, ?_⟩
  · intro N tris cyc Q h3 hTris _hDisk hWalk hWeak hQ3
    rcases Q with _ | ⟨q₀, _ | ⟨q₁, _ | ⟨q₂, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hQ3)
    let b₀ : Fin N := cyc[0]'(by omega)
    let b₁ : Fin N := cyc[1]'(by omega)
    let b₂ : Fin N := cyc[2]'(by omega)
    let f₀ : Finset (Fin N) := {b₀, b₁, b₂}
    have hTris' : tris = [f₀] := hTris
    have hb01 : b₀ ≠ b₁ := fun h => by
      have := (hWalk.2.1.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h
      omega
    have hb12 : b₁ ≠ b₂ := fun h => by
      have := (hWalk.2.1.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h
      omega
    have hb02 : b₀ ≠ b₂ := fun h => by
      have := (hWalk.2.1.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h
      omega
    have hIdxCyc : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < cyc.length) (h₂ : k₂ < cyc.length),
        k₁ = k₂ → cyc[k₁]'h₁ = cyc[k₂]'h₂ := by
      rintro _ _ _ _ rfl; rfl
    have hIdxQ3 : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < ([q₀, q₁, q₂] : List (ℝ × ℝ)).length)
        (h₂ : k₂ < ([q₀, q₁, q₂] : List (ℝ × ℝ)).length),
        k₁ = k₂ → ([q₀, q₁, q₂][k₁]'h₁) = ([q₀, q₁, q₂][k₂]'h₂) := by
      rintro _ _ _ _ rfl; rfl
    have hModCyc : ∀ k : ℕ, (k + 1) % cyc.length = (k + 1) % 3 := fun k => by rw [h3]
    let T₀ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q₀, q₁, q₂)
    let Δ : ℝ := det2D (q₁ - q₀) (q₂ - q₀)
    have hDetSum : ∀ p : ℝ × ℝ,
        det2D (q₂ - q₁) (p - q₁) + det2D (q₀ - q₂) (p - q₂) + det2D (q₁ - q₀) (p - q₀) = Δ := by
      intro p
      simp only [det2D, Δ, Prod.fst_sub, Prod.snd_sub]
      ring
    have hΔ_pos : 0 < Δ := by
      obtain ⟨p_int, hp_pos, _⟩ := hWeak.2.2.2
      have h0 : 0 < det2D (q₁ - q₀) (p_int - q₀) := by simpa using hp_pos ⟨0, by simp⟩
      have h1 : 0 < det2D (q₂ - q₁) (p_int - q₁) := by simpa using hp_pos ⟨1, by simp⟩
      have h2 : 0 < det2D (q₀ - q₂) (p_int - q₂) := by simpa using hp_pos ⟨2, by simp⟩
      linarith [hDetSum p_int]
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
    let lam0 : ℝ × ℝ → ℝ := fun p => det2D (q₂ - q₁) (p - q₁) / Δ
    let lam1 : ℝ × ℝ → ℝ := fun p => det2D (q₀ - q₂) (p - q₂) / Δ
    let lam2 : ℝ × ℝ → ℝ := fun p => det2D (q₁ - q₀) (p - q₀) / Δ
    have hLamSum : ∀ p : ℝ × ℝ, lam0 p + lam1 p + lam2 p = 1 := by
      intro p
      dsimp only [lam0, lam1, lam2]
      rw [← add_div, ← add_div, hDetSum p, div_self hΔ_ne]
    have hLamRecons : ∀ p : ℝ × ℝ, lam0 p • q₀ + lam1 p • q₁ + lam2 p • q₂ = p := by
      intro p
      ext
      · dsimp only [lam0, lam1, lam2, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hΔ_ne]
        simp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      · dsimp only [lam0, lam1, lam2, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [hΔ_ne]
        simp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
    have hLamBary : ∀ α β γ : ℝ, α + β + γ = 1 →
        let p := α • q₀ + β • q₁ + γ • q₂
        lam0 p = α ∧ lam1 p = β ∧ lam2 p = γ := by
      intro α β γ hsum
      have hα : α = 1 - β - γ := by linarith
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [lam0]
        rw [div_eq_iff hΔ_ne, hα]
        simp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      · dsimp only [lam1]
        rw [div_eq_iff hΔ_ne, hα]
        simp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      · dsimp only [lam2]
        rw [div_eq_iff hΔ_ne, hα]
        simp only [Δ, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    have hSetQ : {q : ℝ × ℝ | q ∈ ([q₀, q₁, q₂] : List (ℝ × ℝ))} = {q₀, q₁, q₂} := by
      ext x
      simp
    have hC_eq_hull : convexHull ℝ {q : ℝ × ℝ | q ∈ ([q₀, q₁, q₂] : List (ℝ × ℝ))} = triHull2D T₀ := by
      rw [hSetQ]
      rfl
    have hMemC : ∀ p : ℝ × ℝ,
        p ∈ convexHull ℝ {q : ℝ × ℝ | q ∈ ([q₀, q₁, q₂] : List (ℝ × ℝ))} ↔
          (0 ≤ lam0 p ∧ 0 ≤ lam1 p ∧ 0 ≤ lam2 p) := by
      intro p
      rw [hWeak.2.2.1]
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hp
        have h0 : 0 ≤ det2D (q₁ - q₀) (p - q₀) := by simpa using hp ⟨0, by simp⟩
        have h1 : 0 ≤ det2D (q₂ - q₁) (p - q₁) := by simpa using hp ⟨1, by simp⟩
        have h2 : 0 ≤ det2D (q₀ - q₂) (p - q₂) := by simpa using hp ⟨2, by simp⟩
        exact ⟨div_nonneg h1 (le_of_lt hΔ_pos),
               div_nonneg h2 (le_of_lt hΔ_pos),
               div_nonneg h0 (le_of_lt hΔ_pos)⟩
      · rintro ⟨hl0, hl1, hl2⟩ i
        have hd1 : 0 ≤ det2D (q₂ - q₁) (p - q₁) := by
          have := mul_nonneg hl0 (le_of_lt hΔ_pos)
          rwa [div_mul_cancel₀ _ hΔ_ne] at this
        have hd2 : 0 ≤ det2D (q₀ - q₂) (p - q₂) := by
          have := mul_nonneg hl1 (le_of_lt hΔ_pos)
          rwa [div_mul_cancel₀ _ hΔ_ne] at this
        have hd0 : 0 ≤ det2D (q₁ - q₀) (p - q₀) := by
          have := mul_nonneg hl2 (le_of_lt hΔ_pos)
          rwa [div_mul_cancel₀ _ hΔ_ne] at this
        have hi_lt : i.val < 3 := by change i.val < [q₀, q₁, q₂].length; exact i.isLt
        have hi3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases hi3 with h | h | h
        · have hi_eq : i = ⟨0, by simp⟩ := Fin.ext h
          rw [hi_eq]; simpa using hd0
        · have hi_eq : i = ⟨1, by simp⟩ := Fin.ext h
          rw [hi_eq]; simpa using hd1
        · have hi_eq : i = ⟨2, by simp⟩ := Fin.ext h
          rw [hi_eq]; simpa using hd2
    let L₀ : (ℝ × ℝ) →ₗ[ℝ] (Fin N → ℝ) := {
      toFun := fun u =>
        (det2D u (q₂ - q₀) / Δ) • (stdSimplexVert N b₁ - stdSimplexVert N b₀) +
        (det2D (q₁ - q₀) u / Δ) • (stdSimplexVert N b₂ - stdSimplexVert N b₀)
      map_add' := fun u v => by
        ext j
        simp only [det2D, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul]
        ring
      map_smul' := fun r u => by
        ext j
        simp only [det2D, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.smul_apply,
          Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        ring
    }
    let A₀ : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ) := {
      toFun := fun p => stdSimplexVert N b₀ + L₀ (p - q₀)
      linear := L₀
      map_vadd' := fun p v => by
        ext j
        simp only [vadd_eq_add, add_sub_assoc, map_add, Pi.add_apply]
        ring
    }
    let Φ : ℝ × ℝ → (Fin N → ℝ) := fun p => A₀ p
    have hΦ_formula : ∀ p : ℝ × ℝ,
        Φ p = lam0 p • stdSimplexVert N b₀ + lam1 p • stdSimplexVert N b₁ +
          lam2 p • stdSimplexVert N b₂ := by
      intro p
      ext j
      have hsum := hLamSum p
      have hl0 : lam0 p = 1 - lam1 p - lam2 p := by linarith
      change stdSimplexVert N b₀ j +
        ((det2D (p - q₀) (q₂ - q₀) / Δ) * (stdSimplexVert N b₁ j - stdSimplexVert N b₀ j) +
         (det2D (q₁ - q₀) (p - q₀) / Δ) * (stdSimplexVert N b₂ j - stdSimplexVert N b₀ j)) =
        lam0 p * stdSimplexVert N b₀ j + lam1 p * stdSimplexVert N b₁ j +
        lam2 p * stdSimplexVert N b₂ j
      have hdet1 : det2D (p - q₀) (q₂ - q₀) / Δ = lam1 p := by
        dsimp only [lam1]
        congr 1
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      have hdet2 : det2D (q₁ - q₀) (p - q₀) / Δ = lam2 p := rfl
      rw [hdet1, hdet2, hl0]
      ring
    have hΦ_eval0 : ∀ p : ℝ × ℝ, Φ p b₀ = lam0 p := by
      intro p
      rw [hΦ_formula p]
      simp [stdSimplexVert, hb01, hb02]
    have hΦ_eval1 : ∀ p : ℝ × ℝ, Φ p b₁ = lam1 p := by
      intro p
      rw [hΦ_formula p]
      simp [stdSimplexVert, hb01.symm, hb12]
    have hΦ_eval2 : ∀ p : ℝ × ℝ, Φ p b₂ = lam2 p := by
      intro p
      rw [hΦ_formula p]
      simp [stdSimplexVert, hb02.symm, hb12.symm]
    have hSegAff : ∀ i : Fin cyc.length, ∀ hiQ : i.val < ([q₀, q₁, q₂] : List (ℝ × ℝ)).length,
        ∀ hjQ : (i.val + 1) % cyc.length < ([q₀, q₁, q₂] : List (ℝ × ℝ)).length,
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          Φ ((1 - α) • ([q₀, q₁, q₂][i.val]'hiQ) + α • ([q₀, q₁, q₂][(i.val + 1) % cyc.length]'hjQ)) =
            (1 - α) • stdSimplexVert N (cyc[i.val]'i.isLt) +
            α • stdSimplexVert N (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
      intro i hiQ hjQ α _hα
      have hi3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi3 with hi0 | hi1 | hi2
      · have hm : (i.val + 1) % cyc.length = 1 := by
          rw [hModCyc i.val, hi0]
        have hc0 : cyc[i.val]'i.isLt = b₀ := hIdxCyc _ _ _ _ hi0
        have hc1 : cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = b₁ :=
          hIdxCyc _ _ _ _ hm
        have hq0 : ([q₀, q₁, q₂][i.val]'hiQ) = q₀ := hIdxQ3 _ 0 _ (by simp) hi0
        have hq1 : ([q₀, q₁, q₂][(i.val + 1) % cyc.length]'hjQ) = q₁ := hIdxQ3 _ 1 _ (by simp) hm
        have hq_eq : (1 - α) • ([q₀, q₁, q₂][i.val]'hiQ) +
            α • ([q₀, q₁, q₂][(i.val + 1) % cyc.length]'hjQ) =
            (1 - α) • q₀ + α • q₁ + (0 : ℝ) • q₂ := by
          rw [hq0, hq1, zero_smul, add_zero]
        obtain ⟨hl0, hl1, hl2⟩ := hLamBary (1 - α) α 0 (by ring)
        rw [hq_eq, hΦ_formula, hl0, hl1, hl2, hc0, hc1, zero_smul, add_zero]
      · have hm : (i.val + 1) % cyc.length = 2 := by
          rw [hModCyc i.val, hi1]
        have hc1 : cyc[i.val]'i.isLt = b₁ := hIdxCyc _ _ _ _ hi1
        have hc2 : cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = b₂ :=
          hIdxCyc _ _ _ _ hm
        have hq1 : ([q₀, q₁, q₂][i.val]'hiQ) = q₁ := hIdxQ3 _ 1 _ (by simp) hi1
        have hq2 : ([q₀, q₁, q₂][(i.val + 1) % cyc.length]'hjQ) = q₂ := hIdxQ3 _ 2 _ (by simp) hm
        have hq_eq : (1 - α) • ([q₀, q₁, q₂][i.val]'hiQ) +
            α • ([q₀, q₁, q₂][(i.val + 1) % cyc.length]'hjQ) =
            (0 : ℝ) • q₀ + (1 - α) • q₁ + α • q₂ := by
          rw [hq1, hq2, zero_smul, zero_add]
        obtain ⟨hl0, hl1, hl2⟩ := hLamBary 0 (1 - α) α (by ring)
        rw [hq_eq, hΦ_formula, hl0, hl1, hl2, hc1, hc2, zero_smul, zero_add]
      · have hm : (i.val + 1) % cyc.length = 0 := by
          rw [hModCyc i.val, hi2]
        have hc2 : cyc[i.val]'i.isLt = b₂ := hIdxCyc _ _ _ _ hi2
        have hc0 : cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = b₀ :=
          hIdxCyc _ _ _ _ hm
        have hq2 : ([q₀, q₁, q₂][i.val]'hiQ) = q₂ := hIdxQ3 _ 2 _ (by simp) hi2
        have hq0 : ([q₀, q₁, q₂][(i.val + 1) % cyc.length]'hjQ) = q₀ := hIdxQ3 _ 0 _ (by simp) hm
        have hq_eq : (1 - α) • ([q₀, q₁, q₂][i.val]'hiQ) +
            α • ([q₀, q₁, q₂][(i.val + 1) % cyc.length]'hjQ) =
            α • q₀ + (0 : ℝ) • q₁ + (1 - α) • q₂ := by
          rw [hq2, hq0, zero_smul, add_zero, add_comm]
        obtain ⟨hl0, hl1, hl2⟩ := hLamBary α 0 (1 - α) (by ring)
        rw [hq_eq, hΦ_formula, hl0, hl1, hl2, hc2, hc0, zero_smul, add_zero, add_comm]
    refine ⟨[T₀], Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSegAff⟩
    · exact h3.symm
    · intro T hT
      simp only [List.mem_singleton] at hT
      rw [hT]
      exact hΔ_pos
    · intro r s hrs
      have hr := r.isLt; have hs := s.isLt
      simp only [List.length_singleton] at hr hs
      exact absurd (Fin.ext (by omega)) hrs
    · intro T₁ hT₁ T₂ hT₂
      simp only [List.mem_singleton] at hT₁ hT₂
      rw [hT₁, hT₂, Set.inter_self, Set.inter_self]
      rfl
    · intro r s hrs
      have hr := r.isLt; have hs := s.isLt
      simp only [List.length_singleton] at hr hs
      exact absurd (Fin.ext (by omega)) hrs
    · rw [hC_eq_hull]
      ext p
      simp
    · intro i hiQ hjQ
      refine ⟨T₀, List.mem_singleton.mpr rfl, ?_, ?_⟩
      · have hi3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases hi3 with h | h | h <;> simp [T₀, tri2Verts, h]
      · have hm : (i.val + 1) % cyc.length < 3 := by
          change (i.val + 1) % cyc.length < [q₀, q₁, q₂].length; exact hjQ
        have hm3 : (i.val + 1) % cyc.length = 0 ∨ (i.val + 1) % cyc.length = 1 ∨
            (i.val + 1) % cyc.length = 2 := by omega
        rcases hm3 with h | h | h
        · rw [hIdxQ3 _ 0 _ (by simp) h]; simp [T₀, tri2Verts]
        · rw [hIdxQ3 _ 1 _ (by simp) h]; simp [T₀, tri2Verts]
        · rw [hIdxQ3 _ 2 _ (by simp) h]; simp [T₀, tri2Verts]
    · refine ⟨[], ?_⟩
      have hDirEq : triDirEdges [T₀] =
          polyDirEdges [q₀, q₁, q₂] ++ [] ++ ([] : List ((ℝ × ℝ) × (ℝ × ℝ))).map Prod.swap := by
        simp [triDirEdges, polyDirEdges, List.finRange_succ, T₀]
      rw [hDirEq]
    · exact A₀.continuous_of_finiteDimensional.continuousOn
    · intro p₁ _hp₁ p₂ _hp₂ hEq
      have h0 : lam0 p₁ = lam0 p₂ := by rw [← hΦ_eval0 p₁, hEq, hΦ_eval0 p₂]
      have h1 : lam1 p₁ = lam1 p₂ := by rw [← hΦ_eval1 p₁, hEq, hΦ_eval1 p₂]
      have h2 : lam2 p₁ = lam2 p₂ := by rw [← hΦ_eval2 p₁, hEq, hΦ_eval2 p₂]
      rw [← hLamRecons p₁, ← hLamRecons p₂, h0, h1, h2]
    · have hΦ_in_f₀ : ∀ p ∈ convexHull ℝ {q : ℝ × ℝ | q ∈ ([q₀, q₁, q₂] : List (ℝ × ℝ))},
          Φ p ∈ simplexCarrier N f₀ := by
        intro p hp
        obtain ⟨hl0, hl1, hl2⟩ := (hMemC p).mp hp
        refine ⟨?_, ?_, ?_⟩
        · intro j
          rw [hΦ_formula p]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert]
          refine add_nonneg (add_nonneg ?_ ?_) ?_
          · split_ifs <;> linarith
          · split_ifs <;> linarith
          · split_ifs <;> linarith
        · rw [hΦ_formula p]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert, mul_ite, mul_one,
            mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact hLamSum p
        · intro j hj
          have hj0 : j ≠ b₀ := fun h => hj (by simp [f₀, h])
          have hj1 : j ≠ b₁ := fun h => hj (by simp [f₀, h])
          have hj2 : j ≠ b₂ := fun h => hj (by simp [f₀, h])
          rw [hΦ_formula p]
          simp [stdSimplexVert, hj0, hj1, hj2]
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [hTris']
        exact ⟨f₀, List.mem_singleton.mpr rfl, hΦ_in_f₀ p hp⟩
      · intro hy
        rw [hTris'] at hy
        rcases hy with ⟨f, hf, hy_f⟩
        simp only [List.mem_singleton] at hf
        rw [hf] at hy_f
        have hf_sum : ∑ j ∈ f₀, y j = 1 := by
          rw [← hy_f.2.1]
          exact Finset.sum_subset (Finset.subset_univ f₀) (fun j _ hj => hy_f.2.2 j hj)
        have hb0_not : b₀ ∉ ({b₁, b₂} : Finset (Fin N)) := by
          simp [hb01, hb02]
        have hb1_not : b₁ ∉ ({b₂} : Finset (Fin N)) := by
          simp [hb12]
        have hy_sum3 : y b₀ + y b₁ + y b₂ = 1 := by
          dsimp only [f₀] at hf_sum
          rw [Finset.sum_insert hb0_not, Finset.sum_insert hb1_not, Finset.sum_singleton] at hf_sum
          linarith
        let p : ℝ × ℝ := y b₀ • q₀ + y b₁ • q₁ + y b₂ • q₂
        obtain ⟨hl0, hl1, hl2⟩ := hLamBary (y b₀) (y b₁) (y b₂) hy_sum3
        have hp_mem : p ∈ convexHull ℝ {q : ℝ × ℝ | q ∈ ([q₀, q₁, q₂] : List (ℝ × ℝ))} := by
          rw [hMemC]
          rw [hl0, hl1, hl2]
          exact ⟨hy_f.1 b₀, hy_f.1 b₁, hy_f.1 b₂⟩
        refine ⟨p, hp_mem, ?_⟩
        ext j
        rw [hΦ_formula p, hl0, hl1, hl2]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert, mul_ite, mul_one,
          mul_zero]
        by_cases h0 : j = b₀
        · subst h0; simp [hb01, hb02]
        · by_cases h1 : j = b₁
          · subst h1; simp [h0, hb12]
          · by_cases h2 : j = b₂
            · subst h2; simp [h0, h1]
            · have hj_not : j ∉ f₀ := by simp [f₀, h0, h1, h2]
              simp [h0, h1, h2, hy_f.2.2 j hj_not]
    · intro T hT
      simp only [List.mem_singleton] at hT
      rw [hT, hTris']
      refine ⟨⟨A₀, Set.eqOn_refl _ _⟩, ⟨f₀, List.mem_singleton.mpr rfl, ?_⟩⟩
      rintro y ⟨p, hp, rfl⟩
      rw [← hC_eq_hull] at hp
      obtain ⟨hl0, hl1, hl2⟩ := (hMemC p).mp hp
      refine ⟨?_, ?_, ?_⟩
      · intro j
        rw [hΦ_formula p]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert]
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · split_ifs <;> linarith
        · split_ifs <;> linarith
        · split_ifs <;> linarith
      · rw [hΦ_formula p]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert, mul_ite, mul_one,
          mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hLamSum p
      · intro j hj
        have hj0 : j ≠ b₀ := fun h => hj (by simp [f₀, h])
        have hj1 : j ≠ b₁ := fun h => hj (by simp [f₀, h])
        have hj2 : j ≠ b₂ := fun h => hj (by simp [f₀, h])
        rw [hΦ_formula p]
        simp [stdSimplexVert, hj0, hj1, hj2]
    · intro p hpC
      obtain ⟨hl0, hl1, hl2⟩ := (hMemC p).mp hpC
      have hl_sum := hLamSum p
      constructor
      · rintro ⟨e, he_bdry, hΦ_e⟩
        have he_card : e.card = 2 := ((Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2).1
        have hf₀_card : f₀.card = 3 := by
          have hb0_not : b₀ ∉ ({b₁, b₂} : Finset (Fin N)) := by simp [hb01, hb02]
          have hb1_not : b₁ ∉ ({b₂} : Finset (Fin N)) := by simp [hb12]
          dsimp only [f₀]
          rw [Finset.card_insert_of_notMem hb0_not, Finset.card_insert_of_notMem hb1_not,
            Finset.card_singleton]
        have hnot_sub : ¬ (f₀ ⊆ e) := fun hsub => by
          have hle := Finset.card_le_card hsub
          omega
        have hex_out : b₀ ∉ e ∨ b₁ ∉ e ∨ b₂ ∉ e := by
          by_contra hall
          have hall' : b₀ ∈ e ∧ b₁ ∈ e ∧ b₂ ∈ e :=
            ⟨not_not.mp fun h => hall (Or.inl h),
             not_not.mp fun h => hall (Or.inr (Or.inl h)),
             not_not.mp fun h => hall (Or.inr (Or.inr h))⟩
          apply hnot_sub
          intro x hx
          simp only [f₀, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hall'.1
          · exact hall'.2.1
          · exact hall'.2.2
        rw [polyEdgeSet2D]
        simp only [Set.mem_iUnion]
        rcases hex_out with h0_out | h1_out | h2_out
        · have hz0 : lam0 p = 0 := by rw [← hΦ_eval0 p]; exact hΦ_e.2.2 b₀ h0_out
          refine ⟨⟨1, by simp⟩, ?_⟩
          have hseg : p ∈ segment ℝ q₁ q₂ := by
            refine ⟨lam1 p, lam2 p, hl1, hl2, by linarith, ?_⟩
            have hrec := hLamRecons p
            rw [hz0, zero_smul, zero_add] at hrec
            exact hrec
          simpa using hseg
        · have hz1 : lam1 p = 0 := by rw [← hΦ_eval1 p]; exact hΦ_e.2.2 b₁ h1_out
          refine ⟨⟨2, by simp⟩, ?_⟩
          have hseg : p ∈ segment ℝ q₂ q₀ := by
            refine ⟨lam2 p, lam0 p, hl2, hl0, by linarith, ?_⟩
            have hrec := hLamRecons p
            rw [hz1, zero_smul, add_zero, add_comm] at hrec
            exact hrec
          simpa using hseg
        · have hz2 : lam2 p = 0 := by rw [← hΦ_eval2 p]; exact hΦ_e.2.2 b₂ h2_out
          refine ⟨⟨0, by simp⟩, ?_⟩
          have hseg : p ∈ segment ℝ q₀ q₁ := by
            refine ⟨lam0 p, lam1 p, hl0, hl1, by linarith, ?_⟩
            have hrec := hLamRecons p
            rw [hz2, zero_smul, add_zero] at hrec
            exact hrec
          simpa using hseg
      · intro hpEdge
        rw [polyEdgeSet2D] at hpEdge
        simp only [Set.mem_iUnion] at hpEdge
        rcases hpEdge with ⟨i, hpSeg⟩
        rcases hpSeg with ⟨u, v, hu, hv, huv, rfl⟩
        have hu_eq : u = 1 - v := by linarith
        have hv_Icc : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv, by linarith⟩
        have hi_lt3 : i.val < 3 := by change i.val < [q₀, q₁, q₂].length; exact i.isLt
        let i_cyc : Fin cyc.length := ⟨i.val, by omega⟩
        have hm_eq : (i_cyc.val + 1) % cyc.length = (i.val + 1) % ([q₀, q₁, q₂] : List (ℝ × ℝ)).length := by
          change (i.val + 1) % cyc.length = (i.val + 1) % 3
          exact hModCyc i.val
        have hSegPt : u • ([q₀, q₁, q₂][i.val]'i.isLt) +
            v • ([q₀, q₁, q₂][(i.val + 1) % ([q₀, q₁, q₂] : List (ℝ × ℝ)).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            (1 - v) • ([q₀, q₁, q₂][i_cyc.val]'i.isLt) +
            v • ([q₀, q₁, q₂][(i_cyc.val + 1) % cyc.length]'(by
              rw [hm_eq]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
          rw [hu_eq]
          congr 2
          exact hIdxQ3 _ _ _ _ hm_eq.symm
        rw [hSegPt, hSegAff i_cyc _ _ v hv_Icc]
        let v₀ := cyc[i_cyc.val]'i_cyc.isLt
        let v₁ := cyc[(i_cyc.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_cyc.isLt))
        refine ⟨{v₀, v₁}, hWalk.2.2.2 i_cyc, ?_, ?_, ?_⟩
        · intro j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert]
          refine add_nonneg ?_ ?_
          · split_ifs <;> linarith
          · split_ifs <;> linarith
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert, mul_ite, mul_one,
            mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        · intro j hj
          have hj0 : j ≠ cyc[i_cyc.val]'i_cyc.isLt := fun h => hj (by simp [v₀, h])
          have hj1 : j ≠ cyc[(i_cyc.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_cyc.isLt)) :=
            fun h => hj (by simp [v₁, h])
          simp [stdSimplexVert, hj0, hj1]
  · intro N tris cyc hM4
    have hK1 : 1 ≤ cyc.length - 3 := by omega
    have hK_pos : (0 : ℝ) < ((cyc.length - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK_ne : ((cyc.length - 3 : ℕ) : ℝ) ≠ 0 := ne_of_gt hK_pos
    have hM_pos_nat : 0 < cyc.length := by omega
    have hM_ne_nat : cyc.length ≠ 0 := by omega
    have hM_pos : (0 : ℝ) < (cyc.length : ℝ) := Nat.cast_pos.mpr hM_pos_nat
    have hM_ne : (cyc.length : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hK_cast : ((cyc.length - 3 : ℕ) : ℝ) = (cyc.length : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hQLen : (squareBdryPoly cyc.length).length = cyc.length := by
      unfold squareBdryPoly
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range]
      omega
    have hModEq : ∀ k : ℕ, k % (squareBdryPoly cyc.length).length = k % cyc.length :=
      fun k => by rw [hQLen]
    have hMod2 : ∀ k L : ℕ, ((k + 1) % L + 1) % L = (k + 2) % L :=
      fun k L => by rw [Nat.mod_add_mod]
    let xS : ℕ → ℝ := fun j => -1 + 2 * ((j : ℝ) / ((cyc.length - 3 : ℕ) : ℝ))
    have hxS_0 : xS 0 = -1 := by dsimp only [xS]; norm_num
    have hxS_K : xS (cyc.length - 3) = 1 := by dsimp only [xS]; rw [div_self hK_ne]; norm_num
    have hxS_mono : ∀ {a b : ℕ}, a ≤ b → xS a ≤ xS b := by
      intro a b hab
      dsimp only [xS]
      have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      have hdiv := div_le_div_of_nonneg_right hab_r (le_of_lt hK_pos)
      linarith
    have hxS_strict : ∀ {a b : ℕ}, a < b → xS a < xS b := by
      intro a b hab
      dsimp only [xS]
      have hab_r : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      have hdiv := div_lt_div_of_pos_right hab_r hK_pos
      linarith
    have hIdxQ : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < (squareBdryPoly cyc.length).length)
        (h₂ : k₂ < (squareBdryPoly cyc.length).length),
        k₁ = k₂ → (squareBdryPoly cyc.length)[k₁]'h₁ = (squareBdryPoly cyc.length)[k₂]'h₂ := by
      rintro _ _ _ _ rfl; rfl
    have hQ0 : ∀ (h : 0 < (squareBdryPoly cyc.length).length),
        (squareBdryPoly cyc.length)[0]'h = (1, -1) := fun _ => rfl
    have hQ1 : ∀ (h : 1 < (squareBdryPoly cyc.length).length),
        (squareBdryPoly cyc.length)[1]'h = (1, 1) := fun _ => rfl
    have hQ2 : ∀ (h : 2 < (squareBdryPoly cyc.length).length),
        (squareBdryPoly cyc.length)[2]'h = (-1, 1) := fun _ => rfl
    have hQ3 : ∀ (h : 3 < (squareBdryPoly cyc.length).length),
        (squareBdryPoly cyc.length)[3]'h = (-1, -1) := fun _ => rfl
    have hQ_ge3 : ∀ (i : ℕ) (hi : i < (squareBdryPoly cyc.length).length), 3 ≤ i →
        (squareBdryPoly cyc.length)[i]'hi = (xS (i - 3), -1) := by
      intro i hi hi3
      by_cases h3eq : i = 3
      · subst h3eq
        rw [hQ3 hi, Nat.sub_self, hxS_0]
      · have hi4 : 4 ≤ i := by omega
        unfold squareBdryPoly at hi ⊢
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil, Nat.zero_add, List.getElem_map,
          List.getElem_range]
        have hsub : i - 4 + 1 = i - 3 := by omega
        rw [hsub]
    have hQ_next_ge3 : ∀ (i : ℕ) (hi : i < (squareBdryPoly cyc.length).length), 3 ≤ i →
        (squareBdryPoly cyc.length)[(i + 1) % (squareBdryPoly cyc.length).length]'(Nat.mod_lt _ (by omega)) =
          (xS (i - 3 + 1), -1) := by
      intro i hi hi3
      by_cases hi1 : i + 1 < cyc.length
      · have hm : (i + 1) % (squareBdryPoly cyc.length).length = i + 1 := by
          rw [hModEq, Nat.mod_eq_of_lt hi1]
        rw [hIdxQ _ (i + 1) _ (by omega) hm, hQ_ge3 (i + 1) (by omega) (by omega)]
        have hsub : i + 1 - 3 = i - 3 + 1 := by omega
        rw [hsub]
      · have hiM : i + 1 = cyc.length := by omega
        have hm : (i + 1) % (squareBdryPoly cyc.length).length = 0 := by
          rw [hModEq, hiM, Nat.mod_self]
        have hk : i - 3 + 1 = cyc.length - 3 := by omega
        rw [hIdxQ _ 0 _ (by omega) hm, hQ0 (by omega), hk, hxS_K]
    have hSegBounds : ∀ {a b p : ℝ × ℝ}, p ∈ segment ℝ a b →
        (min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1) ∧
        (min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2) := by
      rintro a b p ⟨u, v, hu, hv, huv, rfl⟩
      have hLo : ∀ {c d : ℝ}, min c d ≤ u * c + v * d := by
        intro c d
        calc min c d = (u + v) * min c d := by rw [huv, one_mul]
          _ = u * min c d + v * min c d := by ring
          _ ≤ u * c + v * d :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_left c d) hu)
                       (mul_le_mul_of_nonneg_left (min_le_right c d) hv)
      have hHi : ∀ {c d : ℝ}, u * c + v * d ≤ max c d := by
        intro c d
        calc u * c + v * d
            ≤ u * max c d + v * max c d :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left c d) hu)
                         (mul_le_mul_of_nonneg_left (le_max_right c d) hv)
          _ = (u + v) * max c d := by ring
          _ = max c d := by rw [huv, one_mul]
      exact ⟨⟨hLo, hHi⟩, ⟨hLo, hHi⟩⟩
    have hSeg0 : ∀ {p : ℝ × ℝ}, p ∈ segment ℝ ((1 : ℝ), -1) (1, 1) →
        p.1 = 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 := by
      intro p hp
      obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hSegBounds hp
      norm_num at h1a h1b h2a h2b
      exact ⟨le_antisymm h1b h1a, h2a, h2b⟩
    have hSeg1 : ∀ {p : ℝ × ℝ}, p ∈ segment ℝ ((1 : ℝ), 1) (-1, 1) →
        -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 1 := by
      intro p hp
      obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hSegBounds hp
      norm_num at h1a h1b h2a h2b
      exact ⟨h1a, h1b, le_antisymm h2b h2a⟩
    have hSeg2 : ∀ {p : ℝ × ℝ}, p ∈ segment ℝ ((-1 : ℝ), 1) (-1, -1) →
        p.1 = -1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 := by
      intro p hp
      obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hSegBounds hp
      norm_num at h1a h1b h2a h2b
      exact ⟨le_antisymm h1b h1a, h2a, h2b⟩
    have hSegSouth : ∀ {a b : ℝ} {p : ℝ × ℝ}, a ≤ b →
        p ∈ segment ℝ (a, (-1 : ℝ)) (b, (-1 : ℝ)) → a ≤ p.1 ∧ p.1 ≤ b ∧ p.2 = -1 := by
      intro a b p hab hp
      obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hSegBounds hp
      dsimp only at h1a h1b h2a h2b
      rw [min_eq_left hab] at h1a
      rw [max_eq_right hab] at h1b
      norm_num at h2a h2b
      exact ⟨h1a, h1b, le_antisymm h2b h2a⟩
    have hEdgeSeg : ∀ (k : ℕ) (hk : k < (squareBdryPoly cyc.length).length),
        let S_k := segment ℝ ((squareBdryPoly cyc.length)[k]'hk)
          ((squareBdryPoly cyc.length)[(k + 1) % (squareBdryPoly cyc.length).length]'(Nat.mod_lt _ (by omega)))
        (k = 0 → S_k = segment ℝ (1, -1) (1, 1)) ∧
        (k = 1 → S_k = segment ℝ (1, 1) (-1, 1)) ∧
        (k = 2 → S_k = segment ℝ (-1, 1) (-1, -1)) ∧
        (3 ≤ k → S_k = segment ℝ (xS (k - 3), -1) (xS (k - 3 + 1), -1)) := by
      intro k hk
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hk0
        have hm : (k + 1) % (squareBdryPoly cyc.length).length = 1 := by
          rw [hModEq, hk0, Nat.mod_eq_of_lt (by omega)]
        rw [hIdxQ _ 0 _ (by omega) hk0, hIdxQ _ 1 _ (by omega) hm, hQ0, hQ1]
      · intro hk1
        have hm : (k + 1) % (squareBdryPoly cyc.length).length = 2 := by
          rw [hModEq, hk1, Nat.mod_eq_of_lt (by omega)]
        rw [hIdxQ _ 1 _ (by omega) hk1, hIdxQ _ 2 _ (by omega) hm, hQ1, hQ2]
      · intro hk2
        have hm : (k + 1) % (squareBdryPoly cyc.length).length = 3 := by
          rw [hModEq, hk2, Nat.mod_eq_of_lt (by omega)]
        rw [hIdxQ _ 2 _ (by omega) hk2, hIdxQ _ 3 _ (by omega) hm, hQ2, hQ3]
      · intro hk3
        rw [hQ_ge3 k hk hk3, hQ_next_ge3 k hk hk3]
    have hSimple : IsSimplePoly2D (squareBdryPoly cyc.length) := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i
        by_cases hi0 : i.val = 0
        · have hm : (i.val + 1) % (squareBdryPoly cyc.length).length = 1 := by
            rw [hModEq, hi0, Nat.mod_eq_of_lt (by omega)]
          rw [hIdxQ _ 0 _ (by omega) hi0, hIdxQ _ 1 _ (by omega) hm, hQ0, hQ1]
          intro h; injection h with _ h2; norm_num at h2
        · by_cases hi1 : i.val = 1
          · have hm : (i.val + 1) % (squareBdryPoly cyc.length).length = 2 := by
              rw [hModEq, hi1, Nat.mod_eq_of_lt (by omega)]
            rw [hIdxQ _ 1 _ (by omega) hi1, hIdxQ _ 2 _ (by omega) hm, hQ1, hQ2]
            intro h; injection h with h1 _; norm_num at h1
          · by_cases hi2 : i.val = 2
            · have hm : (i.val + 1) % (squareBdryPoly cyc.length).length = 3 := by
                rw [hModEq, hi2, Nat.mod_eq_of_lt (by omega)]
              rw [hIdxQ _ 2 _ (by omega) hi2, hIdxQ _ 3 _ (by omega) hm, hQ2, hQ3]
              intro h; injection h with _ h2; norm_num at h2
            · have hi3 : 3 ≤ i.val := by omega
              rw [hQ_ge3 i.val i.isLt hi3, hQ_next_ge3 i.val i.isLt hi3]
              intro h
              injection h with h1 _
              linarith [hxS_strict (Nat.lt_succ_self (i.val - 3))]
      · intro i p ⟨hpA, hpB⟩
        simp only [Set.mem_singleton_iff]
        have hhpB_idx : (squareBdryPoly cyc.length)[(i.val + 2) % (squareBdryPoly cyc.length).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            (squareBdryPoly cyc.length)[((i.val + 1) % (squareBdryPoly cyc.length).length + 1) %
              (squareBdryPoly cyc.length).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
          hIdxQ _ _ _ _ (hMod2 i.val _).symm
        rw [hhpB_idx] at hpB
        by_cases hi0 : i.val = 0
        · have hm1 : (i.val + 1) % (squareBdryPoly cyc.length).length = 1 := by
            rw [hModEq, hi0, Nat.mod_eq_of_lt (by omega)]
          rw [(hEdgeSeg i.val i.isLt).1 hi0] at hpA
          rw [(hEdgeSeg ((i.val + 1) % (squareBdryPoly cyc.length).length) _).2.1 hm1] at hpB
          rw [hIdxQ _ 1 _ (by omega) hm1, hQ1]
          ext
          · exact (hSeg0 hpA).1
          · exact (hSeg1 hpB).2.2
        · by_cases hi1 : i.val = 1
          · have hm2 : (i.val + 1) % (squareBdryPoly cyc.length).length = 2 := by
              rw [hModEq, hi1, Nat.mod_eq_of_lt (by omega)]
            rw [(hEdgeSeg i.val i.isLt).2.1 hi1] at hpA
            rw [(hEdgeSeg ((i.val + 1) % (squareBdryPoly cyc.length).length) _).2.2.1 hm2] at hpB
            rw [hIdxQ _ 2 _ (by omega) hm2, hQ2]
            ext
            · exact (hSeg2 hpB).1
            · exact (hSeg1 hpA).2.2
          · by_cases hi2 : i.val = 2
            · have hm3 : (i.val + 1) % (squareBdryPoly cyc.length).length = 3 := by
                rw [hModEq, hi2, Nat.mod_eq_of_lt (by omega)]
              rw [(hEdgeSeg i.val i.isLt).2.2.1 hi2] at hpA
              rw [(hEdgeSeg ((i.val + 1) % (squareBdryPoly cyc.length).length) _).2.2.2 (by omega)] at hpB
              rw [hIdxQ _ 3 _ (by omega) hm3, hQ3]
              ext
              · exact (hSeg2 hpA).1
              · exact (hSegSouth (hxS_mono (Nat.le_succ _)) hpB).2.2
            · have hi3 : 3 ≤ i.val := by omega
              rw [(hEdgeSeg i.val i.isLt).2.2.2 hi3] at hpA
              have hpA' := hSegSouth (hxS_mono (Nat.le_succ _)) hpA
              by_cases hi_last : i.val + 1 < cyc.length
              · have hm : (i.val + 1) % (squareBdryPoly cyc.length).length = i.val + 1 := by
                  rw [hModEq, Nat.mod_eq_of_lt hi_last]
                rw [(hEdgeSeg ((i.val + 1) % (squareBdryPoly cyc.length).length) _).2.2.2 (by omega)] at hpB
                have hpB' := hSegSouth (hxS_mono (Nat.le_succ _)) hpB
                rw [hIdxQ _ (i.val + 1) _ (by omega) hm,
                    hQ_ge3 (i.val + 1) (by omega) (by omega)]
                have hsub : (i.val + 1) % (squareBdryPoly cyc.length).length - 3 = i.val - 3 + 1 := by omega
                have hsub2 : i.val + 1 - 3 = i.val - 3 + 1 := by omega
                rw [hsub] at hpB'
                rw [hsub2]
                ext
                · linarith [hpA'.2.1, hpB'.1]
                · exact hpA'.2.2
              · have hiM : i.val + 1 = cyc.length := by omega
                have hm0 : (i.val + 1) % (squareBdryPoly cyc.length).length = 0 := by
                  rw [hModEq, hiM, Nat.mod_self]
                rw [(hEdgeSeg ((i.val + 1) % (squareBdryPoly cyc.length).length) _).1 hm0] at hpB
                rw [hIdxQ _ 0 _ (by omega) hm0, hQ0]
                ext
                · exact (hSeg0 hpB).1
                · exact hpA'.2.2
      · have hDisjLt : ∀ (a b : ℕ) (ha : a < (squareBdryPoly cyc.length).length)
            (hb : b < (squareBdryPoly cyc.length).length),
            a < b → (a + 1) % (squareBdryPoly cyc.length).length ≠ b →
            (b + 1) % (squareBdryPoly cyc.length).length ≠ a →
            Disjoint
              (segment ℝ ((squareBdryPoly cyc.length)[a]'ha)
                ((squareBdryPoly cyc.length)[(a + 1) % (squareBdryPoly cyc.length).length]'(Nat.mod_lt _ (by omega))))
              (segment ℝ ((squareBdryPoly cyc.length)[b]'hb)
                ((squareBdryPoly cyc.length)[(b + 1) % (squareBdryPoly cyc.length).length]'(Nat.mod_lt _ (by omega)))) := by
          intro a b ha hb hab hna hnb
          have hab1 : a + 1 ≠ b := by
            intro heq
            apply hna
            rw [hModEq, heq, Nat.mod_eq_of_lt (by omega)]
          have hab2 : a + 2 ≤ b := by omega
          rw [Set.disjoint_left]
          intro p hpA hpB
          by_cases ha0 : a = 0
          · rw [(hEdgeSeg a ha).1 ha0] at hpA
            have hp1 : p.1 = 1 := (hSeg0 hpA).1
            have hb_not_last : b + 1 < cyc.length := by
              by_contra hge
              have hbM : b + 1 = cyc.length := by omega
              apply hnb
              rw [hModEq, hbM, Nat.mod_self, ha0]
            by_cases hb2 : b = 2
            · rw [(hEdgeSeg b hb).2.2.1 hb2] at hpB
              linarith [(hSeg2 hpB).1]
            · have hb3 : 3 ≤ b := by omega
              rw [(hEdgeSeg b hb).2.2.2 hb3] at hpB
              have hpB' := hSegSouth (hxS_mono (Nat.le_succ _)) hpB
              have hlt : b - 3 + 1 < cyc.length - 3 := by omega
              have hx_lt : xS (b - 3 + 1) < 1 := by rw [← hxS_K]; exact hxS_strict hlt
              linarith [hpB'.2.1]
          · by_cases ha1 : a = 1
            · have hb3 : 3 ≤ b := by omega
              rw [(hEdgeSeg a ha).2.1 ha1] at hpA
              rw [(hEdgeSeg b hb).2.2.2 hb3] at hpB
              linarith [(hSeg1 hpA).2.2, (hSegSouth (hxS_mono (Nat.le_succ _)) hpB).2.2]
            · by_cases ha2 : a = 2
              · have hb4 : 4 ≤ b := by omega
                rw [(hEdgeSeg a ha).2.2.1 ha2] at hpA
                rw [(hEdgeSeg b hb).2.2.2 (by omega)] at hpB
                have hpB' := hSegSouth (hxS_mono (Nat.le_succ _)) hpB
                have hx_gt : -1 < xS (b - 3) := by
                  rw [← hxS_0]; exact hxS_strict (by omega)
                linarith [(hSeg2 hpA).1, hpB'.1]
              · have ha3 : 3 ≤ a := by omega
                have hb3 : 3 ≤ b := by omega
                rw [(hEdgeSeg a ha).2.2.2 ha3] at hpA
                rw [(hEdgeSeg b hb).2.2.2 hb3] at hpB
                have hpA' := hSegSouth (hxS_mono (Nat.le_succ _)) hpA
                have hpB' := hSegSouth (hxS_mono (Nat.le_succ _)) hpB
                have hx_lt : xS (a - 3 + 1) < xS (b - 3) := hxS_strict (by omega)
                linarith [hpA'.2.1, hpB'.1]
        intro i j hij hni hnj
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact hDisjLt i.val j.val i.isLt j.isLt hlt hni hnj
        · exact absurd heq hij
        · exact (hDisjLt j.val i.val j.isLt i.isLt hgt hnj hni).symm
    have hConvSq : Convex ℝ (closedSquare2 1) := by
      intro p hp q hq u v hu hv huv
      refine ⟨abs_le.mpr ?_, abs_le.mpr ?_⟩
      · rcases abs_le.mp hp.1 with ⟨hpa, hpb⟩
        rcases abs_le.mp hq.1 with ⟨hqa, hqb⟩
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        refine ⟨?_, ?_⟩
        · calc -1 = (u + v) * (-1) := by rw [huv]; ring
            _ = u * (-1) + v * (-1) := by ring
            _ ≤ u * p.1 + v * q.1 :=
              add_le_add (mul_le_mul_of_nonneg_left hpa hu) (mul_le_mul_of_nonneg_left hqa hv)
        · calc u * p.1 + v * q.1
              ≤ u * 1 + v * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hpb hu) (mul_le_mul_of_nonneg_left hqb hv)
            _ = u + v := by ring
            _ = 1 := huv
      · rcases abs_le.mp hp.2 with ⟨hpa, hpb⟩
        rcases abs_le.mp hq.2 with ⟨hqa, hqb⟩
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        refine ⟨?_, ?_⟩
        · calc -1 = (u + v) * (-1) := by rw [huv]; ring
            _ = u * (-1) + v * (-1) := by ring
            _ ≤ u * p.2 + v * q.2 :=
              add_le_add (mul_le_mul_of_nonneg_left hpa hu) (mul_le_mul_of_nonneg_left hqa hv)
        · calc u * p.2 + v * q.2
              ≤ u * 1 + v * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hpb hu) (mul_le_mul_of_nonneg_left hqb hv)
            _ = u + v := by ring
            _ = 1 := huv
    have hHullEq : convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly cyc.length} = closedSquare2 1 := by
      refine Set.Subset.antisymm ?_ ?_
      · refine convexHull_min ?_ hConvSq
        intro q hq
        unfold squareBdryPoly at hq
        rcases List.mem_append.mp hq with h4 | hrest
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
          rcases h4 with rfl | rfl | rfl | rfl <;> simp [closedSquare2]
        · rcases List.mem_map.mp hrest with ⟨r, hr, rfl⟩
          have hr_lt : r < cyc.length - 4 := List.mem_range.mp hr
          have hr1_le : r + 1 ≤ cyc.length - 3 := by omega
          have hlo : -1 ≤ xS (r + 1) := by rw [← hxS_0]; exact hxS_mono (Nat.zero_le _)
          have hhi : xS (r + 1) ≤ 1 := by rw [← hxS_K]; exact hxS_mono hr1_le
          exact ⟨abs_le.mpr ⟨hlo, hhi⟩, by simp⟩
      · intro p hp
        rcases abs_le.mp hp.1 with ⟨hx_lo, hx_hi⟩
        rcases abs_le.mp hp.2 with ⟨hy_lo, hy_hi⟩
        have hc0 : ((1 : ℝ), (-1 : ℝ)) ∈ convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly cyc.length} :=
          subset_convexHull ℝ _ (by unfold squareBdryPoly; simp)
        have hc1 : ((1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly cyc.length} :=
          subset_convexHull ℝ _ (by unfold squareBdryPoly; simp)
        have hc2 : ((-1 : ℝ), (1 : ℝ)) ∈ convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly cyc.length} :=
          subset_convexHull ℝ _ (by unfold squareBdryPoly; simp)
        have hc3 : ((-1 : ℝ), (-1 : ℝ)) ∈ convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly cyc.length} :=
          subset_convexHull ℝ _ (by unfold squareBdryPoly; simp)
        let α : ℝ := (1 + p.1) / 2
        let β : ℝ := (1 + p.2) / 2
        have hα0 : 0 ≤ α := by dsimp [α]; linarith
        have h1α0 : 0 ≤ 1 - α := by dsimp [α]; linarith
        have hβ0 : 0 ≤ β := by dsimp [β]; linarith
        have h1β0 : 0 ≤ 1 - β := by dsimp [β]; linarith
        have hbot : (p.1, (-1 : ℝ)) ∈ convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly cyc.length} := by
          have hmem := (convex_convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly cyc.length})
            hc3 hc0 h1α0 hα0 (by ring)
          have heq : (1 - α) • ((-1 : ℝ), (-1 : ℝ)) + α • ((1 : ℝ), (-1 : ℝ)) = (p.1, (-1 : ℝ)) := by
            ext <;> simp [α] <;> ring
          rwa [heq] at hmem
        have htop : (p.1, (1 : ℝ)) ∈ convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly cyc.length} := by
          have hmem := (convex_convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly cyc.length})
            hc2 hc1 h1α0 hα0 (by ring)
          have heq : (1 - α) • ((-1 : ℝ), (1 : ℝ)) + α • ((1 : ℝ), (1 : ℝ)) = (p.1, (1 : ℝ)) := by
            ext <;> simp [α] <;> ring
          rwa [heq] at hmem
        have hmid := (convex_convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly cyc.length})
          hbot htop h1β0 hβ0 (by ring)
        have heq : (1 - β) • (p.1, (-1 : ℝ)) + β • (p.1, (1 : ℝ)) = p := by
          ext <;> simp [β] <;> ring
        rwa [heq] at hmid
    have hDetFormula : ∀ (i : Fin (squareBdryPoly cyc.length).length) (p : ℝ × ℝ),
        let d := det2D
          ((squareBdryPoly cyc.length)[(i.val + 1) % (squareBdryPoly cyc.length).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) -
            (squareBdryPoly cyc.length)[i.val]'i.isLt)
          (p - (squareBdryPoly cyc.length)[i.val]'i.isLt)
        (i.val = 0 → d = 2 * (1 - p.1)) ∧
        (i.val = 1 → d = 2 * (1 - p.2)) ∧
        (i.val = 2 → d = 2 * (p.1 + 1)) ∧
        (3 ≤ i.val → d = (2 / ((cyc.length - 3 : ℕ) : ℝ)) * (p.2 + 1)) := by
      intro i p
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hi0
        have hm : (i.val + 1) % (squareBdryPoly cyc.length).length = 1 := by
          rw [hModEq, hi0, Nat.mod_eq_of_lt (by omega)]
        rw [hIdxQ _ 0 _ (by omega) hi0, hIdxQ _ 1 _ (by omega) hm, hQ0, hQ1]
        simp [det2D]; ring
      · intro hi1
        have hm : (i.val + 1) % (squareBdryPoly cyc.length).length = 2 := by
          rw [hModEq, hi1, Nat.mod_eq_of_lt (by omega)]
        rw [hIdxQ _ 1 _ (by omega) hi1, hIdxQ _ 2 _ (by omega) hm, hQ1, hQ2]
        simp [det2D]; ring
      · intro hi2
        have hm : (i.val + 1) % (squareBdryPoly cyc.length).length = 3 := by
          rw [hModEq, hi2, Nat.mod_eq_of_lt (by omega)]
        rw [hIdxQ _ 2 _ (by omega) hi2, hIdxQ _ 3 _ (by omega) hm, hQ2, hQ3]
        simp [det2D]; ring
      · intro hi3
        rw [hQ_ge3 i.val i.isLt hi3, hQ_next_ge3 i.val i.isLt hi3]
        simp only [det2D, xS, Prod.fst_sub, Prod.snd_sub]
        push_cast
        ring
    have hWeakQ : IsWeakConvexCCW (squareBdryPoly cyc.length) := by
      have hHalf : ∀ p : ℝ × ℝ,
          p ∈ closedSquare2 1 ↔
            ∀ i : Fin (squareBdryPoly cyc.length).length,
              0 ≤ det2D
                ((squareBdryPoly cyc.length)[(i.val + 1) % (squareBdryPoly cyc.length).length]'(
                  Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) -
                  (squareBdryPoly cyc.length)[i.val]'i.isLt)
                (p - (squareBdryPoly cyc.length)[i.val]'i.isLt) := by
        intro p
        constructor
        · intro hp i
          rcases abs_le.mp hp.1 with ⟨hx_lo, hx_hi⟩
          rcases abs_le.mp hp.2 with ⟨hy_lo, hy_hi⟩
          obtain ⟨hf0, hf1, hf2, hf3⟩ := hDetFormula i p
          by_cases hi0 : i.val = 0
          · rw [hf0 hi0]; linarith
          · by_cases hi1 : i.val = 1
            · rw [hf1 hi1]; linarith
            · by_cases hi2 : i.val = 2
              · rw [hf2 hi2]; linarith
              · rw [hf3 (by omega)]
                exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hK_pos)) (by linarith)
        · intro hall
          have h0 := hall ⟨0, by omega⟩
          have h1 := hall ⟨1, by omega⟩
          have h2 := hall ⟨2, by omega⟩
          have h3 := hall ⟨3, by omega⟩
          rw [(hDetFormula ⟨0, by omega⟩ p).1 rfl] at h0
          rw [(hDetFormula ⟨1, by omega⟩ p).2.1 rfl] at h1
          rw [(hDetFormula ⟨2, by omega⟩ p).2.2.1 rfl] at h2
          rw [(hDetFormula ⟨3, by omega⟩ p).2.2.2 le_rfl] at h3
          have hy_lo : -1 ≤ p.2 := by
            have h2K : (0 : ℝ) < 2 / ((cyc.length - 3 : ℕ) : ℝ) := div_pos (by norm_num) hK_pos
            have := nonneg_of_mul_nonneg_right h3 h2K
            linarith
          exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨hy_lo, by linarith⟩⟩
      refine ⟨hSimple, ?_, ?_, ?_⟩
      · intro i p hpC
        rw [hHullEq] at hpC
        exact (hHalf p).mp hpC i
      · rw [hHullEq]
        ext p
        exact hHalf p
      · refine ⟨(0, 0), ?_, ?_⟩
        · intro i
          obtain ⟨hf0, hf1, hf2, hf3⟩ := hDetFormula i (0, 0)
          by_cases hi0 : i.val = 0
          · rw [hf0 hi0]; norm_num
          · by_cases hi1 : i.val = 1
            · rw [hf1 hi1]; norm_num
            · by_cases hi2 : i.val = 2
              · rw [hf2 hi2]; norm_num
              · rw [hf3 (by omega)]
                exact mul_pos (div_pos (by norm_num) hK_pos) (by norm_num)
        · dsimp only [wRay]
          rw [← Fin.sum_univ_def]
          let i₀ : Fin (squareBdryPoly cyc.length).length := ⟨0, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have ht0 : edgeCrossInt ((squareBdryPoly cyc.length)[i₀.val]'i₀.isLt)
              ((squareBdryPoly cyc.length)[(i₀.val + 1) % (squareBdryPoly cyc.length).length]'(
                Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))) (0, 0) = 1 := by
            have hm : (i₀.val + 1) % (squareBdryPoly cyc.length).length = 1 := by
              dsimp [i₀]; rw [hModEq, Nat.mod_eq_of_lt (by omega)]
            rw [hIdxQ _ 0 _ (by omega) rfl, hIdxQ _ 1 _ (by omega) hm, hQ0, hQ1]
            norm_num [edgeCrossInt]
          have hrest : ∑ i ∈ Finset.univ.erase i₀,
              edgeCrossInt ((squareBdryPoly cyc.length)[i.val]'i.isLt)
                ((squareBdryPoly cyc.length)[(i.val + 1) % (squareBdryPoly cyc.length).length]'(
                  Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (0, 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne0 : i.val ≠ 0 := fun h =>
              (Finset.mem_erase.mp hi).1 (Fin.ext h)
            by_cases hi1 : i.val = 1
            · have hm : (i.val + 1) % (squareBdryPoly cyc.length).length = 2 := by
                rw [hModEq, hi1, Nat.mod_eq_of_lt (by omega)]
              rw [hIdxQ _ 1 _ (by omega) hi1, hIdxQ _ 2 _ (by omega) hm, hQ1, hQ2]
              norm_num [edgeCrossInt]
            · by_cases hi2 : i.val = 2
              · have hm : (i.val + 1) % (squareBdryPoly cyc.length).length = 3 := by
                  rw [hModEq, hi2, Nat.mod_eq_of_lt (by omega)]
                rw [hIdxQ _ 2 _ (by omega) hi2, hIdxQ _ 3 _ (by omega) hm, hQ2, hQ3]
                norm_num [edgeCrossInt]
              · have hi3 : 3 ≤ i.val := by omega
                rw [hQ_ge3 i.val i.isLt hi3, hQ_next_ge3 i.val i.isLt hi3]
                norm_num [edgeCrossInt]
          rw [ht0, hrest, add_zero]
    refine ⟨hWeakQ, hQLen, ?_⟩
    intro sqTris Φ hData
    have hSqTri : IsSquareTri2 sqTris := by
      refine ⟨hData.2.1, hData.2.2.2.2.1, ?_⟩
      have hcov := hData.2.2.2.2.2.1
      rwa [hHullEq] at hcov
    have hContΦ : ContinuousOn Φ (closedSquare2 1) := by
      have hc := hData.2.2.2.2.2.2.2.2.1
      rwa [hHullEq] at hc
    have hInjΦ : Set.InjOn Φ (closedSquare2 1) := by
      have hi := hData.2.2.2.2.2.2.2.2.2.1
      rwa [hHullEq] at hi
    have hImgΦ : Φ '' (closedSquare2 1) = surf2Carrier N tris := by
      have him := hData.2.2.2.2.2.2.2.2.2.2.1
      rwa [hHullEq] at him
    have hAffΦ := hData.2.2.2.2.2.2.2.2.2.2.2.1
    have hBdryData := hData.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hSegData := hData.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hEdgeIffMax : ∀ p ∈ closedSquare2 1,
        p ∈ polyEdgeSet2D (squareBdryPoly cyc.length) ↔ max (|p.1|) (|p.2|) = 1 := by
      intro p hpSq
      rcases abs_le.mp hpSq.1 with ⟨hx_lo, hx_hi⟩
      rcases abs_le.mp hpSq.2 with ⟨hy_lo, hy_hi⟩
      have hmax_le : max (|p.1|) (|p.2|) ≤ 1 := max_le hpSq.1 hpSq.2
      constructor
      · intro hpEdge
        rw [polyEdgeSet2D, Set.mem_iUnion] at hpEdge
        rcases hpEdge with ⟨i, hpSeg⟩
        by_cases hi0 : i.val = 0
        · rw [(hEdgeSeg i.val i.isLt).1 hi0] at hpSeg
          have hp1 := (hSeg0 hpSeg).1
          have h1 : (1 : ℝ) ≤ max (|p.1|) (|p.2|) := by
            calc (1 : ℝ) = |p.1| := by rw [hp1]; norm_num
              _ ≤ max (|p.1|) (|p.2|) := le_max_left _ _
          linarith
        · by_cases hi1 : i.val = 1
          · rw [(hEdgeSeg i.val i.isLt).2.1 hi1] at hpSeg
            have hp2 := (hSeg1 hpSeg).2.2
            have h1 : (1 : ℝ) ≤ max (|p.1|) (|p.2|) := by
              calc (1 : ℝ) = |p.2| := by rw [hp2]; norm_num
                _ ≤ max (|p.1|) (|p.2|) := le_max_right _ _
            linarith
          · by_cases hi2 : i.val = 2
            · rw [(hEdgeSeg i.val i.isLt).2.2.1 hi2] at hpSeg
              have hp1 := (hSeg2 hpSeg).1
              have h1 : (1 : ℝ) ≤ max (|p.1|) (|p.2|) := by
                calc (1 : ℝ) = |p.1| := by rw [hp1]; norm_num
                  _ ≤ max (|p.1|) (|p.2|) := le_max_left _ _
              linarith
            · rw [(hEdgeSeg i.val i.isLt).2.2.2 (by omega)] at hpSeg
              have hp2 := (hSegSouth (hxS_mono (Nat.le_succ _)) hpSeg).2.2
              have h1 : (1 : ℝ) ≤ max (|p.1|) (|p.2|) := by
                calc (1 : ℝ) = |p.2| := by rw [hp2]; norm_num
                  _ ≤ max (|p.1|) (|p.2|) := le_max_right _ _
              linarith
      · intro hmax
        rw [polyEdgeSet2D, Set.mem_iUnion]
        have hcases : p.1 = 1 ∨ p.2 = 1 ∨ p.1 = -1 ∨ (p.2 = -1 ∧ p.1 < 1) := by
          by_cases hx1 : p.1 = 1
          · exact Or.inl hx1
          · have hx_lt1 : p.1 < 1 := lt_of_le_of_ne hx_hi hx1
            rcases max_eq_iff.mp hmax with ⟨habs1, _⟩ | ⟨habs2, _⟩
            · rcases eq_or_eq_neg_of_abs_eq habs1 with hpos | hneg
              · exact Or.inl hpos
              · exact Or.inr (Or.inr (Or.inl hneg))
            · rcases eq_or_eq_neg_of_abs_eq habs2 with hpos | hneg
              · exact Or.inr (Or.inl hpos)
              · exact Or.inr (Or.inr (Or.inr ⟨hneg, hx_lt1⟩))
        rcases hcases with hx1 | hy1 | hxm1 | ⟨hym1, hx_lt1⟩
        · refine ⟨⟨0, by omega⟩, ?_⟩
          rw [(hEdgeSeg 0 (by omega)).1 rfl]
          refine ⟨(1 - p.2) / 2, (1 + p.2) / 2, by linarith, by linarith, by ring, ?_⟩
          ext <;> simp [hx1] <;> ring
        · refine ⟨⟨1, by omega⟩, ?_⟩
          rw [(hEdgeSeg 1 (by omega)).2.1 rfl]
          refine ⟨(1 + p.1) / 2, (1 - p.1) / 2, by linarith, by linarith, by ring, ?_⟩
          ext <;> simp [hy1] <;> ring
        · refine ⟨⟨2, by omega⟩, ?_⟩
          rw [(hEdgeSeg 2 (by omega)).2.2.1 rfl]
          refine ⟨(1 + p.2) / 2, (1 - p.2) / 2, by linarith, by linarith, by ring, ?_⟩
          ext <;> simp [hxm1] <;> ring
        · let u : ℝ := ((p.1 + 1) / 2) * ((cyc.length - 3 : ℕ) : ℝ)
          have hu0 : 0 ≤ u := mul_nonneg (by linarith) (le_of_lt hK_pos)
          have huK : u < ((cyc.length - 3 : ℕ) : ℝ) := by
            calc u = ((p.1 + 1) / 2) * ((cyc.length - 3 : ℕ) : ℝ) := rfl
              _ < 1 * ((cyc.length - 3 : ℕ) : ℝ) := mul_lt_mul_of_pos_right (by linarith) hK_pos
              _ = ((cyc.length - 3 : ℕ) : ℝ) := one_mul _
          have hfl0 : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
          have hflK : Int.floor u < ((cyc.length - 3 : ℕ) : ℤ) :=
            Int.floor_lt.mpr (by exact_mod_cast huK)
          let j : ℕ := (Int.floor u).toNat
          have hj_lt : j < cyc.length - 3 := by omega
          have hj_r : (j : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hfl0
          let α : ℝ := u - (j : ℝ)
          have hα0 : 0 ≤ α := by dsimp [α]; rw [hj_r]; linarith [Int.floor_le u]
          have hα1 : α ≤ 1 := by dsimp [α]; rw [hj_r]; linarith [Int.lt_floor_add_one u]
          have hi_lt : 3 + j < (squareBdryPoly cyc.length).length := by omega
          refine ⟨⟨3 + j, hi_lt⟩, ?_⟩
          rw [(hEdgeSeg (3 + j) hi_lt).2.2.2 (by omega)]
          have hsub : 3 + j - 3 = j := by omega
          rw [hsub]
          refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
          ext
          · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, xS, α, u]
            push_cast
            field_simp [hK_ne]
            ring
          · simp [hym1]
            ring
    have hBdryΦ : ∀ p ∈ closedSquare2 1,
        Φ p ∈ surf2BdryCarrier N tris ↔ max (|p.1|) (|p.2|) = 1 := by
      intro p hp
      have hpC : p ∈ convexHull ℝ {q : ℝ × ℝ | q ∈ squareBdryPoly cyc.length} := by rwa [hHullEq]
      exact (hBdryData p hpC).trans (hEdgeIffMax p hp)
    let θ : ℝ → ℝ := fun t =>
      max (4 * t / (cyc.length : ℝ))
          ((3 + 4 * ((cyc.length - 3 : ℕ) : ℝ) * (t - 3 / 4)) / (cyc.length : ℝ))
    have hContθ : ContinuousOn θ (Set.Icc (0 : ℝ) 1) := by
      refine (Continuous.max ?_ ?_).continuousOn
      · exact (continuous_const.mul continuous_id).div_const _
      · exact (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).div_const _
    have hM4_sub : 0 ≤ (cyc.length : ℝ) - 4 := by
      have : (4 : ℝ) ≤ (cyc.length : ℝ) := by exact_mod_cast hM4
      linarith
    have hθ_le34 : ∀ t : ℝ, t ≤ 3 / 4 → θ t = 4 * t / (cyc.length : ℝ) := by
      intro t ht
      dsimp only [θ]
      refine max_eq_left ?_
      have hdiff : (3 + 4 * ((cyc.length - 3 : ℕ) : ℝ) * (t - 3 / 4)) / (cyc.length : ℝ) -
          4 * t / (cyc.length : ℝ) = ((cyc.length : ℝ) - 4) * (4 * t - 3) / (cyc.length : ℝ) := by
        rw [hK_cast]
        field_simp [hM_ne]
        ring
      have hle0 : ((cyc.length : ℝ) - 4) * (4 * t - 3) / (cyc.length : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hM4_sub (by linarith))
          (le_of_lt hM_pos)
      linarith
    have hθ_ge34 : ∀ t : ℝ, 3 / 4 ≤ t →
        θ t = (3 + 4 * ((cyc.length - 3 : ℕ) : ℝ) * (t - 3 / 4)) / (cyc.length : ℝ) := by
      intro t ht
      dsimp only [θ]
      refine max_eq_right ?_
      have hdiff : (3 + 4 * ((cyc.length - 3 : ℕ) : ℝ) * (t - 3 / 4)) / (cyc.length : ℝ) -
          4 * t / (cyc.length : ℝ) = ((cyc.length : ℝ) - 4) * (4 * t - 3) / (cyc.length : ℝ) := by
        rw [hK_cast]
        field_simp [hM_ne]
        ring
      have hge0 : 0 ≤ ((cyc.length : ℝ) - 4) * (4 * t - 3) / (cyc.length : ℝ) :=
        div_nonneg (mul_nonneg hM4_sub (by linarith)) (le_of_lt hM_pos)
      linarith
    have hθ0 : θ 0 = 0 := by
      rw [hθ_le34 0 (by norm_num)]
      ring
    have hθ1 : θ 1 = 1 := by
      rw [hθ_ge34 1 (by norm_num), hK_cast]
      field_simp [hM_ne]
      ring
    have hMapsθ : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ t ∈ Set.Icc (0 : ℝ) 1 := by
      intro t ⟨ht0, ht1⟩
      rcases le_total t (3 / 4) with hle | hge
      · rw [hθ_le34 t hle]
        refine ⟨div_nonneg (by linarith) (le_of_lt hM_pos), ?_⟩
        rw [div_le_one hM_pos]
        have : (4 : ℝ) ≤ (cyc.length : ℝ) := by exact_mod_cast hM4
        linarith
      · rw [hθ_ge34 t hge]
        refine ⟨div_nonneg (by nlinarith) (le_of_lt hM_pos), ?_⟩
        rw [div_le_one hM_pos, hK_cast]
        nlinarith
    have hIdxCyc : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < cyc.length) (h₂ : k₂ < cyc.length),
        k₁ = k₂ → cyc[k₁]'h₁ = cyc[k₂]'h₂ := by
      rintro _ _ _ _ rfl; rfl
    have hLoopPiece : ∀ (u : ℝ) (k : ℕ) (hk : k < cyc.length),
        0 ≤ u → u < 1 → (k : ℝ) ≤ (cyc.length : ℝ) * u → (cyc.length : ℝ) * u < (k : ℝ) + 1 →
        let α : ℝ := (cyc.length : ℝ) * u - (k : ℝ)
        polyCycleLoop cyc u =
          (1 - α) • stdSimplexVert N (cyc[k]'hk) +
          α • stdSimplexVert N (cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ hM_pos_nat)) := by
      intro u k hk hu0 hu1 hlo hhi
      have hfl_u : Int.floor u = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; exact hu0, by norm_num; exact hu1⟩
      let s : ℝ := (cyc.length : ℝ) * (u - (Int.floor u : ℝ))
      have hs_eq : s = (cyc.length : ℝ) * u := by
        dsimp only [s]; rw [hfl_u]; ring
      have hfl_s : Int.floor s = (k : ℤ) := by
        rw [hs_eq, Int.floor_eq_iff]
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      let k_s : ℕ := min (cyc.length - 1) (Int.floor s).toNat
      have hk_eq : k_s = k := by
        dsimp only [k_s]; rw [hfl_s, Int.toNat_natCast]; omega
      have hUnf : polyCycleLoop cyc u = fun j : Fin N =>
          (if j = cyc[k_s]'(by omega) then 1 - (s - (k_s : ℝ)) else 0) +
          (if j = cyc[(k_s + 1) % cyc.length]'(Nat.mod_lt _ hM_pos_nat) then s - (k_s : ℝ) else 0) := by
        simp only [polyCycleLoop, hM_ne_nat, ↓reduceDIte]
        rfl
      ext j
      rw [hUnf]
      dsimp only
      have hc0 : cyc[k_s]'(by omega) = cyc[k]'hk := hIdxCyc _ _ _ _ hk_eq
      have hc1 : cyc[(k_s + 1) % cyc.length]'(Nat.mod_lt _ hM_pos_nat) =
          cyc[(k + 1) % cyc.length]'(Nat.mod_lt _ hM_pos_nat) :=
        hIdxCyc _ _ _ _ (by rw [hk_eq])
      rw [hc0, hc1, hs_eq, hk_eq]
      simp [stdSimplexVert]
    have hPerimEq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Φ (sqPerimParam 1 (8 * t)) = polyCycleLoop cyc (θ t) := by
      intro t ⟨ht0, ht1⟩
      rcases lt_or_eq_of_le ht1 with ht_lt1 | rfl
      · have hfl_t : Int.floor ((8 * t) / (8 * (1 : ℝ))) = 0 := by
          rw [show (8 * t) / (8 * (1 : ℝ)) = t by ring]
          exact Int.floor_eq_iff.mpr ⟨by norm_num; exact ht0, by norm_num; exact ht_lt1⟩
        have hSqUnf : sqPerimParam 1 (8 * t) =
            if 8 * t < 2 then (1, -1 + 8 * t)
            else if 8 * t < 4 then (3 - 8 * t, 1)
            else if 8 * t < 6 then (-1, 5 - 8 * t)
            else (-7 + 8 * t, -1) := by
          simp only [sqPerimParam, show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hfl_t]
          norm_num
        have hM_ge4_r : (4 : ℝ) ≤ (cyc.length : ℝ) := by exact_mod_cast hM4
        by_cases h14 : t < 1 / 4
        · have hθ_eq : θ t = 4 * t / (cyc.length : ℝ) := hθ_le34 t (by linarith)
          have hMθ : (cyc.length : ℝ) * θ t = 4 * t := by rw [hθ_eq]; exact mul_div_cancel₀ _ hM_ne
          have hθ_lo : 0 ≤ θ t := by rw [hθ_eq]; exact div_nonneg (by linarith) (le_of_lt hM_pos)
          have hθ_hi : θ t < 1 := by rw [hθ_eq, div_lt_one hM_pos]; linarith
          have hSq : sqPerimParam 1 (8 * t) =
              (1 - 4 * t) • ((squareBdryPoly cyc.length)[0]'(by omega)) +
              (4 * t) • ((squareBdryPoly cyc.length)[1]'(by omega)) := by
            have hc1 : 8 * t < 2 := by linarith
            simp only [hSqUnf, hc1, ↓reduceIte, hQ0, hQ1]
            ext <;> simp <;> ring
          have hm01 : (0 + 1) % cyc.length = 1 := Nat.mod_eq_of_lt (by omega)
          have hΦ_seg := hSegData ⟨0, by omega⟩ (by omega)
            (by rw [hQLen]; exact Nat.mod_lt _ hM_pos_nat) (4 * t) ⟨by linarith, by linarith⟩
          dsimp only at hΦ_seg
          have hPtCongr : (1 - 4 * t) • ((squareBdryPoly cyc.length)[0]'(by omega)) +
              (4 * t) • ((squareBdryPoly cyc.length)[(0 + 1) % cyc.length]'(by
                rw [hQLen]; exact Nat.mod_lt _ hM_pos_nat)) =
              sqPerimParam 1 (8 * t) := by
            rw [hSq]; congr 2; exact hIdxQ _ _ _ _ hm01
          rw [← hPtCongr, hΦ_seg, hLoopPiece (θ t) 0 (by omega) hθ_lo hθ_hi
              (by rw [hMθ]; norm_num; linarith) (by rw [hMθ]; norm_num; linarith)]
          simp [hMθ]
        · by_cases h12 : t < 1 / 2
          · have ht_ge14 : 1 / 4 ≤ t := not_lt.mp h14
            have hθ_eq : θ t = 4 * t / (cyc.length : ℝ) := hθ_le34 t (by linarith)
            have hMθ : (cyc.length : ℝ) * θ t = 4 * t := by rw [hθ_eq]; exact mul_div_cancel₀ _ hM_ne
            have hθ_lo : 0 ≤ θ t := by rw [hθ_eq]; exact div_nonneg (by linarith) (le_of_lt hM_pos)
            have hθ_hi : θ t < 1 := by rw [hθ_eq, div_lt_one hM_pos]; linarith
            let α : ℝ := 4 * t - 1
            have hSq : sqPerimParam 1 (8 * t) =
                (1 - α) • ((squareBdryPoly cyc.length)[1]'(by omega)) +
                α • ((squareBdryPoly cyc.length)[2]'(by omega)) := by
              have hc1 : ¬ (8 * t < 2) := by linarith
              have hc2 : 8 * t < 4 := by linarith
              simp only [hSqUnf, hc1, hc2, ↓reduceIte, hQ1, hQ2]
              ext <;> simp [α] <;> ring
            have hm12 : (1 + 1) % cyc.length = 2 := Nat.mod_eq_of_lt (by omega)
            have hΦ_seg := hSegData ⟨1, by omega⟩ (by omega)
              (by rw [hQLen]; exact Nat.mod_lt _ hM_pos_nat) α
              ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
            dsimp only at hΦ_seg
            have hPtCongr : (1 - α) • ((squareBdryPoly cyc.length)[1]'(by omega)) +
                α • ((squareBdryPoly cyc.length)[(1 + 1) % cyc.length]'(by
                  rw [hQLen]; exact Nat.mod_lt _ hM_pos_nat)) =
                sqPerimParam 1 (8 * t) := by
              rw [hSq]; congr 2; exact hIdxQ _ _ _ _ hm12
            rw [← hPtCongr, hΦ_seg, hLoopPiece (θ t) 1 (by omega) hθ_lo hθ_hi
                (by rw [hMθ]; norm_num; linarith) (by rw [hMθ]; norm_num; linarith)]
            simp [hMθ, α]
          · by_cases h34 : t < 3 / 4
            · have ht_ge12 : 1 / 2 ≤ t := not_lt.mp h12
              have hθ_eq : θ t = 4 * t / (cyc.length : ℝ) := hθ_le34 t (by linarith)
              have hMθ : (cyc.length : ℝ) * θ t = 4 * t := by rw [hθ_eq]; exact mul_div_cancel₀ _ hM_ne
              have hθ_lo : 0 ≤ θ t := by rw [hθ_eq]; exact div_nonneg (by linarith) (le_of_lt hM_pos)
              have hθ_hi : θ t < 1 := by rw [hθ_eq, div_lt_one hM_pos]; linarith
              let α : ℝ := 4 * t - 2
              have hSq : sqPerimParam 1 (8 * t) =
                  (1 - α) • ((squareBdryPoly cyc.length)[2]'(by omega)) +
                  α • ((squareBdryPoly cyc.length)[3]'(by omega)) := by
                have hc1 : ¬ (8 * t < 2) := by linarith
                have hc2 : ¬ (8 * t < 4) := by linarith
                have hc3 : 8 * t < 6 := by linarith
                simp only [hSqUnf, hc1, hc2, hc3, ↓reduceIte, hQ2, hQ3]
                ext <;> simp [α] <;> ring
              have hm23 : (2 + 1) % cyc.length = 3 := Nat.mod_eq_of_lt (by omega)
              have hΦ_seg := hSegData ⟨2, by omega⟩ (by omega)
                (by rw [hQLen]; exact Nat.mod_lt _ hM_pos_nat) α
                ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
              dsimp only at hΦ_seg
              have hPtCongr : (1 - α) • ((squareBdryPoly cyc.length)[2]'(by omega)) +
                  α • ((squareBdryPoly cyc.length)[(2 + 1) % cyc.length]'(by
                    rw [hQLen]; exact Nat.mod_lt _ hM_pos_nat)) =
                  sqPerimParam 1 (8 * t) := by
                rw [hSq]; congr 2; exact hIdxQ _ _ _ _ hm23
              rw [← hPtCongr, hΦ_seg, hLoopPiece (θ t) 2 (by omega) hθ_lo hθ_hi
                  (by rw [hMθ]; norm_num; linarith) (by rw [hMθ]; norm_num; linarith)]
              simp [hMθ, α]
            · have ht_ge34 : 3 / 4 ≤ t := not_lt.mp h34
              have hθ_eq : θ t =
                  (3 + 4 * ((cyc.length - 3 : ℕ) : ℝ) * (t - 3 / 4)) / (cyc.length : ℝ) :=
                hθ_ge34 t ht_ge34
              let s : ℝ := 3 + 4 * ((cyc.length - 3 : ℕ) : ℝ) * (t - 3 / 4)
              have hMθ : (cyc.length : ℝ) * θ t = s := by
                rw [hθ_eq]; exact mul_div_cancel₀ _ hM_ne
              have hs_lo : 3 ≤ s := by dsimp [s]; nlinarith
              have hs_hi : s < (cyc.length : ℝ) := by
                dsimp [s]
                calc 3 + 4 * ((cyc.length - 3 : ℕ) : ℝ) * (t - 3 / 4)
                    < 3 + 4 * ((cyc.length - 3 : ℕ) : ℝ) * (1 - 3 / 4) := by
                      linarith [mul_lt_mul_of_pos_left (show t - 3 / 4 < 1 - 3 / 4 by linarith)
                        (show (0 : ℝ) < 4 * ((cyc.length - 3 : ℕ) : ℝ) by linarith)]
                  _ = (cyc.length : ℝ) := by rw [hK_cast]; ring
              have hθ_lo : 0 ≤ θ t := by
                have hs0 : 0 ≤ s := by linarith
                rw [hθ_eq]; exact div_nonneg hs0 (le_of_lt hM_pos)
              have hθ_hi : θ t < 1 := by
                rw [hθ_eq, div_lt_one hM_pos]; exact hs_hi
              have hfl_ge3 : (3 : ℤ) ≤ Int.floor s := Int.le_floor.mpr (by norm_num; exact hs_lo)
              have hfl_ltM : Int.floor s < (cyc.length : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hs_hi)
              let k : ℕ := (Int.floor s).toNat
              have hk3 : 3 ≤ k := by omega
              have hkM : k < cyc.length := by omega
              have hk_r : (k : ℝ) = (Int.floor s : ℝ) := by
                exact_mod_cast Int.toNat_of_nonneg (by omega)
              let α : ℝ := s - (k : ℝ)
              have hα0 : 0 ≤ α := by dsimp [α]; rw [hk_r]; linarith [Int.floor_le s]
              have hα1 : α < 1 := by dsimp [α]; rw [hk_r]; linarith [Int.lt_floor_add_one s]
              have hSq : sqPerimParam 1 (8 * t) = (-7 + 8 * t, -1) := by
                have hc1 : ¬ (8 * t < 2) := by linarith
                have hc2 : ¬ (8 * t < 4) := by linarith
                have hc3 : ¬ (8 * t < 6) := by linarith
                simp only [hSqUnf, hc1, hc2, hc3, ↓reduceIte]
              have hkQ : k < (squareBdryPoly cyc.length).length := by omega
              have hk1Q : (k + 1) % cyc.length < (squareBdryPoly cyc.length).length := by
                rw [hQLen]; exact Nat.mod_lt _ hM_pos_nat
              have hQ_k : (squareBdryPoly cyc.length)[k]'hkQ = (xS (k - 3), -1) :=
                hQ_ge3 k hkQ hk3
              have hQ_k1 : (squareBdryPoly cyc.length)[(k + 1) % cyc.length]'hk1Q =
                  (xS (k - 3 + 1), -1) := by
                rw [hIdxQ _ ((k + 1) % (squareBdryPoly cyc.length).length) hk1Q
                      (Nat.mod_lt _ (by omega)) (hModEq (k + 1)).symm,
                    hQ_next_ge3 k hkQ hk3]
              have hSubCast : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
                rw [Nat.cast_sub hk3]; norm_num
              have hPtEq : (1 - α) • ((squareBdryPoly cyc.length)[k]'hkQ) +
                  α • ((squareBdryPoly cyc.length)[(k + 1) % cyc.length]'hk1Q) =
                  sqPerimParam 1 (8 * t) := by
                rw [hQ_k, hQ_k1, hSq]
                ext
                · dsimp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, xS, α, s]
                  push_cast
                  rw [hSubCast]
                  field_simp [hK_ne]
                  ring
                · simp; ring
              have hΦ_seg := hSegData ⟨k, hkM⟩ hkQ hk1Q α ⟨hα0, le_of_lt hα1⟩
              dsimp only at hΦ_seg
              rw [← hPtEq, hΦ_seg, hLoopPiece (θ t) k hkM hθ_lo hθ_hi
                  (by rw [hMθ, hk_r]; exact Int.floor_le s)
                  (by rw [hMθ, hk_r]; exact_mod_cast Int.lt_floor_add_one s)]
              simp only [hMθ]
              rfl
      · have hSq1 : sqPerimParam 1 (8 * 1) = (squareBdryPoly cyc.length)[0]'(by omega) := by
          rw [hQ0]
          simp [sqPerimParam]
        have hΦ0 := hSegData ⟨0, by omega⟩ (by omega)
          (by rw [hQLen]; exact Nat.mod_lt _ hM_pos_nat) 0 ⟨le_rfl, zero_le_one⟩
        dsimp only at hΦ0
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hΦ0
        rw [hSq1, hΦ0, hθ1]
        have hf1 : (1 : ℝ) - (Int.floor (1 : ℝ) : ℝ) = 0 := by norm_num
        ext j
        simp [polyCycleLoop, hM_ne_nat, hf1, stdSimplexVert]
    exact ⟨θ, hSqTri, hContΦ, hInjΦ, hImgΦ, hAffΦ, hBdryΦ, hContθ, hθ0, hθ1, hMapsθ, hPerimEq⟩
  · intro N tris cyc hDisk hWalk h3
    let b₀ : Fin N := cyc[0]'(by omega)
    let b₁ : Fin N := cyc[1]'(by omega)
    let b₂ : Fin N := cyc[2]'(by omega)
    have hb01 : b₀ ≠ b₁ := fun h => by
      have := (hWalk.2.1.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h; omega
    have hb12 : b₁ ≠ b₂ := fun h => by
      have := (hWalk.2.1.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h; omega
    have hb02 : b₀ ≠ b₂ := fun h => by
      have := (hWalk.2.1.getElem_inj_iff (hi := by omega) (hj := by omega)).mp h; omega
    have hIdxCyc : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < cyc.length) (h₂ : k₂ < cyc.length),
        k₁ = k₂ → cyc[k₁]'h₁ = cyc[k₂]'h₂ := by
      rintro _ _ _ _ rfl; rfl
    have hModCyc : ∀ k : ℕ, k % cyc.length = k % 3 := fun k => by rw [h3]
    have hMemCyc : ∀ x : Fin N, x ∈ cyc ↔ x = b₀ ∨ x = b₁ ∨ x = b₂ := by
      intro x
      rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨k, hk, hxk⟩
        have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk3 with h | h | h
        · exact Or.inl (hxk.symm.trans (hIdxCyc _ 0 _ _ h))
        · exact Or.inr (Or.inl (hxk.symm.trans (hIdxCyc _ 1 _ _ h)))
        · exact Or.inr (Or.inr (hxk.symm.trans (hIdxCyc _ 2 _ _ h)))
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
    let e₀₁ : Finset (Fin N) := {b₀, b₁}
    let e₁₂ : Finset (Fin N) := {b₁, b₂}
    let e₂₀ : Finset (Fin N) := {b₂, b₀}
    have he01_bdry : e₀₁ ∈ surf2BdryEdges N tris := by
      have hk := hWalk.2.2.2 ⟨0, by omega⟩
      have hm : (0 + 1) % cyc.length = 1 := by rw [hModCyc]
      simpa only [e₀₁, b₀, b₁, hIdxCyc _ 1 _ (by omega) hm] using hk
    have he12_bdry : e₁₂ ∈ surf2BdryEdges N tris := by
      have hk := hWalk.2.2.2 ⟨1, by omega⟩
      have hm : (1 + 1) % cyc.length = 2 := by rw [hModCyc]
      simpa only [e₁₂, b₁, b₂, hIdxCyc _ 2 _ (by omega) hm] using hk
    have he20_bdry : e₂₀ ∈ surf2BdryEdges N tris := by
      have hk := hWalk.2.2.2 ⟨2, by omega⟩
      have hm : (2 + 1) % cyc.length = 0 := by rw [hModCyc]
      simpa only [e₂₀, b₂, b₀, hIdxCyc _ 0 _ (by omega) hm] using hk
    have hBdryOrig : surf2BdryEdges N tris = {e₀₁, e₁₂, e₂₀} := by
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he
        have he_card : e.card = 2 := ((Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2).1
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he_card
        have hx_cyc : x = b₀ ∨ x = b₁ ∨ x = b₂ :=
          (hMemCyc x).mp ((hWalk.2.2.1 x).mpr ⟨{x, y}, he, by simp⟩)
        have hy_cyc : y = b₀ ∨ y = b₁ ∨ y = b₂ :=
          (hMemCyc y).mp ((hWalk.2.2.1 y).mpr ⟨{x, y}, he, by simp⟩)
        rcases hx_cyc with hx | hx | hx <;> rcases hy_cyc with hy | hy | hy <;>
          rw [hx, hy] at hxy ⊢
        · exact absurd rfl hxy
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Finset.pair_comm b₀ b₂))
        · exact Or.inl (Finset.pair_comm b₁ b₀)
        · exact absurd rfl hxy
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (Finset.pair_comm b₂ b₁))
        · exact absurd rfl hxy
      · rintro (rfl | rfl | rfl)
        · exact he01_bdry
        · exact he12_bdry
        · exact he20_bdry
    have he01_len1 : (tris.filter (fun f => decide (e₀₁ ⊆ f))).length = 1 :=
      (Finset.mem_filter.mp he01_bdry).2
    obtain ⟨τ₀, hτ₀_filt⟩ := List.length_eq_one_iff.mp he01_len1
    have hτ₀_in_filt : τ₀ ∈ tris.filter (fun f => decide (e₀₁ ⊆ f)) := by
      rw [hτ₀_filt]; exact List.mem_singleton.mpr rfl
    have hτ₀_mem : τ₀ ∈ tris := (List.mem_filter.mp hτ₀_in_filt).1
    have he01_sub : e₀₁ ⊆ τ₀ := of_decide_eq_true (List.mem_filter.mp hτ₀_in_filt).2
    have hEraseNo01 : ∀ f ∈ tris.erase τ₀, ¬ (e₀₁ ⊆ f) := by
      intro f hf hsub
      have hf_mem : f ∈ tris := List.mem_of_mem_erase hf
      have hf_filt : f ∈ tris.filter (fun g => decide (e₀₁ ⊆ g)) :=
        List.mem_filter.mpr ⟨hf_mem, decide_eq_true hsub⟩
      rw [hτ₀_filt, List.mem_singleton] at hf_filt
      rw [hf_filt] at hf
      exact (List.Nodup.not_mem_erase hDisk.2.1) hf
    have hτ₀_card : τ₀.card = 3 := hDisk.2.2.1 τ₀ hτ₀_mem
    have he01_card : e₀₁.card = 2 := Finset.card_pair hb01
    have hsdiff_card : (τ₀ \ e₀₁).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr he01_sub, hτ₀_card, he01_card]
    obtain ⟨w, hw_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
    have hw_in_sdiff : w ∈ τ₀ \ e₀₁ := by rw [hw_sdiff]; exact Finset.mem_singleton_self w
    have hw_in_τ₀ : w ∈ τ₀ := (Finset.mem_sdiff.mp hw_in_sdiff).1
    have hw_not_e01 : w ∉ e₀₁ := (Finset.mem_sdiff.mp hw_in_sdiff).2
    have hw_ne0 : w ≠ b₀ := fun h => hw_not_e01 (by simp [e₀₁, h])
    have hw_ne1 : w ≠ b₁ := fun h => hw_not_e01 (by simp [e₀₁, h])
    have hτ₀_eq : τ₀ = {b₀, b₁, w} := by
      have hu := Finset.sdiff_union_of_subset he01_sub
      rw [hw_sdiff] at hu
      ext x
      rw [← hu]
      simp only [e₀₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (hxw | hx0 | hx1)
        · exact Or.inr (Or.inr hxw)
        · exact Or.inl hx0
        · exact Or.inr (Or.inl hx1)
      · rintro (hx0 | hx1 | hxw)
        · exact Or.inr (Or.inl hx0)
        · exact Or.inr (Or.inr hx1)
        · exact Or.inl hxw

    let ι : Fin N → Fin (N + 1) := Fin.castSucc
    let v_new : Fin (N + 1) := Fin.last N
    have hι_inj : Function.Injective ι := Fin.castSucc_injective N
    have hι_ne_new : ∀ x : Fin N, ι x ≠ v_new := Fin.castSucc_ne_last
    have hFinCases : ∀ u : Fin (N + 1), u = v_new ∨ ∃ x : Fin N, u = ι x :=
      fun u => Fin.lastCases (Or.inl rfl) (fun x => Or.inr ⟨x, rfl⟩) u
    have hNewNotImg : ∀ s : Finset (Fin N), v_new ∉ s.image ι := by
      intro s hm
      rcases Finset.mem_image.mp hm with ⟨x, _, hx⟩
      exact hι_ne_new x hx
    have hMemImgIff : ∀ (s : Finset (Fin N)) (x : Fin N), ι x ∈ s.image ι ↔ x ∈ s := by
      intro s x
      constructor
      · intro hm
        rcases Finset.mem_image.mp hm with ⟨y, hy, heq⟩
        exact hι_inj heq ▸ hy
      · exact Finset.mem_image_of_mem ι

    let b₀' : Fin (N + 1) := ι b₀
    let b₁' : Fin (N + 1) := ι b₁
    let b₂' : Fin (N + 1) := ι b₂
    let w' : Fin (N + 1) := ι w
    have hb01' : b₀' ≠ b₁' := fun h => hb01 (hι_inj h)
    have hb12' : b₁' ≠ b₂' := fun h => hb12 (hι_inj h)
    have hb02' : b₀' ≠ b₂' := fun h => hb02 (hι_inj h)
    have hbw0' : w' ≠ b₀' := fun h => hw_ne0 (hι_inj h)
    have hbw1' : w' ≠ b₁' := fun h => hw_ne1 (hι_inj h)
    have hb0_new : b₀' ≠ v_new := hι_ne_new b₀
    have hb1_new : b₁' ≠ v_new := hι_ne_new b₁
    have hb2_new : b₂' ≠ v_new := hι_ne_new b₂
    have hw_new : w' ≠ v_new := hι_ne_new w

    let τ_L : Finset (Fin (N + 1)) := {b₀', v_new, w'}
    let τ_R : Finset (Fin (N + 1)) := {v_new, b₁', w'}
    let tris₄ : List (Finset (Fin (N + 1))) :=
      τ_L :: τ_R :: (tris.erase τ₀).map (fun f => f.image ι)
    let cyc₄ : List (Fin (N + 1)) := [b₀', v_new, b₁', b₂']

    have hτL_card : τ_L.card = 3 := by
      have h1 : b₀' ∉ ({v_new, w'} : Finset (Fin (N + 1))) := by simp [hb0_new, hbw0'.symm]
      have h2 : v_new ∉ ({w'} : Finset (Fin (N + 1))) := by simp [hw_new.symm]
      dsimp only [τ_L]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hτR_card : τ_R.card = 3 := by
      have h1 : v_new ∉ ({b₁', w'} : Finset (Fin (N + 1))) := by simp [hb1_new.symm, hw_new.symm]
      have h2 : b₁' ∉ ({w'} : Finset (Fin (N + 1))) := by simp [hbw1'.symm]
      dsimp only [τ_R]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hτLR_ne : τ_L ≠ τ_R := by
      intro h
      have hb0_in : b₀' ∈ τ_L := by simp [τ_L]
      rw [h] at hb0_in
      simp only [τ_R, Finset.mem_insert, Finset.mem_singleton] at hb0_in
      rcases hb0_in with h1 | h2 | h3
      · exact hb0_new h1
      · exact hb01' h2
      · exact hbw0' h3.symm
    have hTris4_ne : tris₄ ≠ [] := List.cons_ne_nil _ _
    have hTris4_nodup : tris₄.Nodup := by
      have hMapNodup : ((tris.erase τ₀).map (fun f => f.image ι)).Nodup :=
        List.Nodup.map (Finset.image_injective hι_inj) (hDisk.2.1.erase τ₀)
      have hR_not : τ_R ∉ (tris.erase τ₀).map (fun f => f.image ι) := by
        rintro hm
        rcases List.mem_map.mp hm with ⟨f, _, hf_eq⟩
        have hv_in : v_new ∈ τ_R := by simp [τ_R]
        rw [← hf_eq] at hv_in
        exact hNewNotImg f hv_in
      have hL_not : τ_L ∉ τ_R :: (tris.erase τ₀).map (fun f => f.image ι) := by
        simp only [List.mem_cons, not_or]
        refine ⟨hτLR_ne, ?_⟩
        rintro hm
        rcases List.mem_map.mp hm with ⟨f, _, hf_eq⟩
        have hv_in : v_new ∈ τ_L := by simp [τ_L]
        rw [← hf_eq] at hv_in
        exact hNewNotImg f hv_in
      exact List.nodup_cons.mpr ⟨hL_not, List.nodup_cons.mpr ⟨hR_not, hMapNodup⟩⟩
    have hTris4_card3 : ∀ F ∈ tris₄, F.card = 3 := by
      intro F hF
      simp only [tris₄, List.mem_cons, List.mem_map] at hF
      rcases hF with rfl | rfl | ⟨f, hf_er, rfl⟩
      · exact hτL_card
      · exact hτR_card
      · rw [Finset.card_image_of_injective f hι_inj]
        exact hDisk.2.2.1 f (List.mem_of_mem_erase hf_er)
    have hTris4_len : tris₄.length = tris.length + 1 := by
      dsimp only [tris₄]
      simp only [List.length_cons, List.length_map]
      have her := List.length_erase_add_one hτ₀_mem
      omega

    have hVerts4_eq : surf2Verts (N + 1) tris₄ = insert v_new ((surf2Verts N tris).image ι) := by
      ext u
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · rintro ⟨F, hF, huF⟩
        rcases hFinCases u with rfl | ⟨x, rfl⟩
        · exact Or.inl rfl
        · right
          refine ⟨x, ?_, rfl⟩
          simp only [tris₄, List.mem_cons, List.mem_map] at hF
          rcases hF with rfl | rfl | ⟨f, hf_er, rfl⟩
          · simp only [τ_L, Finset.mem_insert, Finset.mem_singleton] at huF
            rcases huF with h0 | hnew | hw_eq
            · exact ⟨τ₀, hτ₀_mem, by rw [hτ₀_eq, hι_inj h0]; simp⟩
            · exact absurd hnew (hι_ne_new x)
            · exact ⟨τ₀, hτ₀_mem, by rw [hτ₀_eq, hι_inj hw_eq]; simp⟩
          · simp only [τ_R, Finset.mem_insert, Finset.mem_singleton] at huF
            rcases huF with hnew | h1 | hw_eq
            · exact absurd hnew (hι_ne_new x)
            · exact ⟨τ₀, hτ₀_mem, by rw [hτ₀_eq, hι_inj h1]; simp⟩
            · exact ⟨τ₀, hτ₀_mem, by rw [hτ₀_eq, hι_inj hw_eq]; simp⟩
          · exact ⟨f, List.mem_of_mem_erase hf_er, (hMemImgIff f x).mp huF⟩
      · rintro (hu_new | ⟨x, ⟨f, hf, hxf⟩, rfl⟩)
        · rw [hu_new]
          exact ⟨τ_L, by simp [tris₄], by simp [τ_L]⟩
        · by_cases hf0 : f = τ₀
          · rw [hf0, hτ₀_eq] at hxf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxf
            rcases hxf with hx0 | hx1 | hxw
            · rw [hx0]; exact ⟨τ_L, by simp [tris₄], by simp [τ_L, b₀']⟩
            · rw [hx1]; exact ⟨τ_R, by simp [tris₄], by simp [τ_R, b₁']⟩
            · rw [hxw]; exact ⟨τ_L, by simp [tris₄], by simp [τ_L, w']⟩
          · exact ⟨f.image ι, by
              simp only [tris₄, List.mem_cons, List.mem_map]
              exact Or.inr (Or.inr ⟨f, (List.mem_erase_of_ne hf0).mpr hf, rfl⟩),
              Finset.mem_image_of_mem ι hxf⟩
    have hVerts4_card : (surf2Verts (N + 1) tris₄).card = (surf2Verts N tris).card + 1 := by
      rw [hVerts4_eq, Finset.card_insert_of_notMem (hNewNotImg _),
          Finset.card_image_of_injective _ hι_inj]

    have hFilt4 : ∀ P : Finset (Fin (N + 1)) → Bool,
        (tris₄.filter P).length =
          (if P τ_L then 1 else 0) + (if P τ_R then 1 else 0) +
          ((tris.erase τ₀).filter (fun f => P (f.image ι))).length := by
      intro P
      dsimp only [tris₄]
      rw [List.filter_cons, List.filter_cons, List.filter_map, Function.comp_def]
      by_cases hL : P τ_L <;> by_cases hR : P τ_R <;> simp [hL, hR] <;> omega
    have hFilt0 : ∀ Q : Finset (Fin N) → Bool,
        (tris.filter Q).length =
          (if Q τ₀ then 1 else 0) + ((tris.erase τ₀).filter Q).length := by
      intro Q
      rw [((List.perm_cons_erase hτ₀_mem).filter Q).length_eq, List.filter_cons]
      by_cases h0 : Q τ₀ <;> (simp [h0]; try omega)

    have hCountNew : ∀ x : Fin N,
        (tris₄.filter (fun F => decide (({ι x, v_new} : Finset (Fin (N + 1))) ⊆ F))).length =
          if x = w then 2 else if x = b₀ ∨ x = b₁ then 1 else 0 := by
      intro x
      rw [hFilt4]
      have hRest0 : ((tris.erase τ₀).filter (fun f =>
          decide (({ι x, v_new} : Finset (Fin (N + 1))) ⊆ f.image ι))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro f _
        simp only [decide_eq_true_eq]
        intro hsub
        exact hNewNotImg f (hsub (by simp))
      have hSubL : (({ι x, v_new} : Finset (Fin (N + 1))) ⊆ τ_L) ↔ (x = b₀ ∨ x = w) := by
        constructor
        · intro hsub
          have hxL : ι x ∈ τ_L := hsub (by simp)
          simp only [τ_L, Finset.mem_insert, Finset.mem_singleton] at hxL
          rcases hxL with h0 | hnew | hw_eq
          · exact Or.inl (hι_inj h0)
          · exact absurd hnew (hι_ne_new x)
          · exact Or.inr (hι_inj hw_eq)
        · rintro (hx0 | hxw)
          · rw [hx0]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> simp [τ_L, b₀']
          · rw [hxw]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> simp [τ_L, w']
      have hSubR : (({ι x, v_new} : Finset (Fin (N + 1))) ⊆ τ_R) ↔ (x = b₁ ∨ x = w) := by
        constructor
        · intro hsub
          have hxR : ι x ∈ τ_R := hsub (by simp)
          simp only [τ_R, Finset.mem_insert, Finset.mem_singleton] at hxR
          rcases hxR with hnew | h1 | hw_eq
          · exact absurd hnew (hι_ne_new x)
          · exact Or.inl (hι_inj h1)
          · exact Or.inr (hι_inj hw_eq)
        · rintro (hx1 | hxw)
          · rw [hx1]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> simp [τ_R, b₁']
          · rw [hxw]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> simp [τ_R, w']
      rw [hRest0, add_zero]
      simp only [decide_eq_true_eq, hSubL, hSubR]
      by_cases hxw : x = w
      · simp [hxw, hw_ne0, hw_ne1]
      · by_cases hx0 : x = b₀
        · simp [hx0, hb01, hw_ne0.symm]
        · by_cases hx1 : x = b₁
          · simp [hx1, hb01.symm, hw_ne1.symm]
          · simp [hxw, hx0, hx1]

    have hSubImgL : ∀ e : Finset (Fin N), e.image ι ⊆ τ_L ↔ e ⊆ {b₀, w} := by
      intro e
      constructor
      · intro hsub z hz
        have hzL : ι z ∈ τ_L := hsub (Finset.mem_image_of_mem ι hz)
        simp only [τ_L, Finset.mem_insert, Finset.mem_singleton] at hzL
        rcases hzL with h0 | hnew | hw_eq
        · simp [hι_inj h0]
        · exact absurd hnew (hι_ne_new z)
        · simp [hι_inj hw_eq]
      · intro hsub u hu
        rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
        have hbw := hsub hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbw
        rcases hbw with hz0 | hzw
        · rw [hz0]; simp [τ_L, b₀']
        · rw [hzw]; simp [τ_L, w']

    have hSubImgR : ∀ e : Finset (Fin N), e.image ι ⊆ τ_R ↔ e ⊆ {b₁, w} := by
      intro e
      constructor
      · intro hsub z hz
        have hzR : ι z ∈ τ_R := hsub (Finset.mem_image_of_mem ι hz)
        simp only [τ_R, Finset.mem_insert, Finset.mem_singleton] at hzR
        rcases hzR with hnew | h1 | hw_eq
        · exact absurd hnew (hι_ne_new z)
        · simp [hι_inj h1]
        · simp [hι_inj hw_eq]
      · intro hsub u hu
        rcases Finset.mem_image.mp hu with ⟨z, hz, rfl⟩
        have hbw := hsub hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbw
        rcases hbw with hz1 | hzw
        · rw [hz1]; simp [τ_R, b₁']
        · rw [hzw]; simp [τ_R, w']

    have hCountImg01 :
        (tris₄.filter (fun F => decide ((e₀₁.image ι) ⊆ F))).length = 0 := by
      rw [hFilt4]
      have hL : ¬ (e₀₁.image ι ⊆ τ_L) := by
        rw [hSubImgL]
        intro hsub
        have hb1_in : b₁ ∈ ({b₀, w} : Finset (Fin N)) := hsub (by simp [e₀₁])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb1_in
        rcases hb1_in with h10 | h1w
        · exact hb01 h10.symm
        · exact hw_ne1 h1w.symm
      have hR : ¬ (e₀₁.image ι ⊆ τ_R) := by
        rw [hSubImgR]
        intro hsub
        have hb0_in : b₀ ∈ ({b₁, w} : Finset (Fin N)) := hsub (by simp [e₀₁])
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb0_in
        rcases hb0_in with h01 | h0w
        · exact hb01 h01
        · exact hw_ne0 h0w.symm
      have hRest0 : ((tris.erase τ₀).filter (fun f =>
          decide ((e₀₁.image ι) ⊆ f.image ι))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro f hf
        simp only [decide_eq_true_eq, Finset.image_subset_image_iff hι_inj]
        exact hEraseNo01 f hf
      simp [hL, hR, hRest0]

    have hCountImgOther : ∀ e : Finset (Fin N), e.card = 2 → e ≠ e₀₁ →
        (tris₄.filter (fun F => decide ((e.image ι) ⊆ F))).length =
          (tris.filter (fun f => decide (e ⊆ f))).length := by
      intro e he2 hne01
      rw [hFilt4, hFilt0]
      have hFiltCongr : ((tris.erase τ₀).filter (fun f => decide (e.image ι ⊆ f.image ι))) =
          ((tris.erase τ₀).filter (fun f => decide (e ⊆ f))) := by
        refine List.filter_congr fun f _ => ?_
        simp [Finset.image_subset_image_iff hι_inj]
      rw [hFiltCongr]
      have hNotBoth : ¬ (e ⊆ {b₀, w} ∧ e ⊆ {b₁, w}) := by
        rintro ⟨h1, h2⟩
        have hsub_w : e ⊆ ({w} : Finset (Fin N)) := by
          intro z hz
          have hz1 := h1 hz
          have hz2 := h2 hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with hz1 | hz1
          · rcases hz2 with hz2 | hz2
            · exact absurd (hz1.symm.trans hz2) hb01
            · simp [hz2]
          · simp [hz1]
        have hle := Finset.card_le_card hsub_w
        rw [Finset.card_singleton] at hle
        omega
      have hSub0_iff : e ⊆ τ₀ ↔ (e ⊆ {b₀, w} ∨ e ⊆ {b₁, w}) := by
        rw [hτ₀_eq]
        constructor
        · intro hsub
          by_cases hw_in : w ∈ e
          · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
            rcases hw_in with hwx | hwy
            · rw [← hwx] at hxy hsub ⊢
              have hy : y ∈ ({b₀, b₁, w} : Finset (Fin N)) := @hsub y (by simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with hy0 | hy1 | hyw
              · left; rw [hy0, Finset.pair_comm]
              · right; rw [hy1, Finset.pair_comm]
              · exact absurd hyw.symm hxy
            · rw [← hwy] at hxy hsub ⊢
              have hx : x ∈ ({b₀, b₁, w} : Finset (Fin N)) := @hsub x (by simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx0 | hx1 | hxw
              · left; rw [hx0]
              · right; rw [hx1]
              · exact absurd hxw hxy
          · exfalso
            have hsub01 : e ⊆ e₀₁ := by
              intro z hz
              have hz0 := hsub hz
              have hzw : z ≠ w := fun h => hw_in (h ▸ hz)
              simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hz0 ⊢
              rcases hz0 with hz0 | hz1 | hzw'
              · exact Or.inl hz0
              · exact Or.inr hz1
              · exact absurd hzw' hzw
            exact hne01 (Finset.eq_of_subset_of_card_le hsub01 (by rw [he01_card, he2]))
        · rintro (h1 | h2) z hz
          · have hz1 := h1 hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
            rcases hz1 with hz0 | hzw
            · exact Or.inl hz0
            · exact Or.inr (Or.inr hzw)
          · have hz2 := h2 hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz2 ⊢
            rcases hz2 with hz1 | hzw
            · exact Or.inr (Or.inl hz1)
            · exact Or.inr (Or.inr hzw)
      simp only [decide_eq_true_eq, hSubImgL, hSubImgR, hSub0_iff]
      by_cases h1 : e ⊆ {b₀, w} <;> by_cases h2 : e ⊆ {b₁, w}
      · exact absurd ⟨h1, h2⟩ hNotBoth
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]

    have hEdgeMemIff : ∀ (M_v : ℕ) (T_list : List (Finset (Fin M_v))) (E : Finset (Fin M_v)),
        E ∈ surf2Edges M_v T_list ↔
          (E.card = 2 ∧ 0 < (T_list.filter (fun F => decide (E ⊆ F))).length) := by
      intro M_v T_list E
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun _ => ?_
      rw [List.length_pos_iff_exists_mem]
      constructor
      · rintro ⟨F, hF, hsub⟩
        exact ⟨F, List.mem_filter.mpr ⟨hF, decide_eq_true hsub⟩⟩
      · rintro ⟨F, hF⟩
        exact ⟨F, (List.mem_filter.mp hF).1, of_decide_eq_true (List.mem_filter.mp hF).2⟩

    let E_L0 : Finset (Fin (N + 1)) := {b₀', v_new}
    let E_R1 : Finset (Fin (N + 1)) := {b₁', v_new}
    let E_mid : Finset (Fin (N + 1)) := {w', v_new}
    have hEdges4_eq : surf2Edges (N + 1) tris₄ =
        insert E_L0 (insert E_R1 (insert E_mid
          (((surf2Edges N tris).erase e₀₁).image (fun e => e.image ι)))) := by
      ext E
      rw [hEdgeMemIff]
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨hE2, hPos⟩
        by_cases hv : v_new ∈ E
        · have hsdiff1 : (E \ {v_new}).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv),
              hE2, Finset.card_singleton]
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsdiff1
          have hu_mem : u ∈ E \ {v_new} := by rw [hu_eq]; simp
          have hu_ne : u ≠ v_new := by simpa using (Finset.mem_sdiff.mp hu_mem).2
          rcases hFinCases u with rfl | ⟨x, rfl⟩
          · exact absurd rfl hu_ne
          · have hE_eq : E = {ι x, v_new} := by
              have hu := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hv)
              rw [hu_eq] at hu
              exact hu.symm
            rw [hE_eq, hCountNew x] at hPos
            by_cases hxw : x = w
            · rw [hxw] at hE_eq; exact Or.inr (Or.inr (Or.inl hE_eq))
            · by_cases hx0 : x = b₀
              · rw [hx0] at hE_eq; exact Or.inl hE_eq
              · by_cases hx1 : x = b₁
                · rw [hx1] at hE_eq; exact Or.inr (Or.inl hE_eq)
                · simp [hxw, hx0, hx1] at hPos
        · let e : Finset (Fin N) := Finset.univ.filter (fun x => ι x ∈ E)
          have he_img : e.image ι = E := by
            ext u
            simp only [e, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, hx, rfl⟩; exact hx
            · intro hu
              rcases hFinCases u with rfl | ⟨x, rfl⟩
              · exact absurd hu hv
              · exact ⟨x, hu, rfl⟩
          have he2 : e.card = 2 := by
            rw [← Finset.card_image_of_injective e hι_inj, he_img, hE2]
          rw [← he_img] at hPos
          have he_ne01 : e ≠ e₀₁ := by
            intro h01
            rw [h01, hCountImg01] at hPos
            omega
          rw [hCountImgOther e he2 he_ne01] at hPos
          have he_orig : e ∈ surf2Edges N tris := (hEdgeMemIff N tris e).mpr ⟨he2, hPos⟩
          exact Or.inr (Or.inr (Or.inr ⟨e, ⟨he_ne01, he_orig⟩, he_img⟩))
      · rintro (rfl | rfl | rfl | ⟨e, ⟨he_ne01, he_orig⟩, rfl⟩)
        · refine ⟨Finset.card_pair hb0_new, ?_⟩
          rw [hCountNew b₀]; simp [hw_ne0.symm]
        · refine ⟨Finset.card_pair hb1_new, ?_⟩
          rw [hCountNew b₁]; simp [hw_ne1.symm]
        · refine ⟨Finset.card_pair hw_new, ?_⟩
          rw [hCountNew w]; simp
        · obtain ⟨he2, hPos0⟩ := (hEdgeMemIff N tris e).mp he_orig
          refine ⟨by rw [Finset.card_image_of_injective e hι_inj]; exact he2, ?_⟩
          rwa [hCountImgOther e he2 he_ne01]

    have hEdges4_card : (surf2Edges (N + 1) tris₄).card = (surf2Edges N tris).card + 2 := by
      have he01_in_edges : e₀₁ ∈ surf2Edges N tris := (Finset.mem_filter.mp he01_bdry).1
      have hNotInRest : ∀ E : Finset (Fin (N + 1)), v_new ∈ E →
          E ∉ (((surf2Edges N tris).erase e₀₁).image (fun e => e.image ι)) := by
        intro E hv hm
        rcases Finset.mem_image.mp hm with ⟨e, _, rfl⟩
        exact hNewNotImg e hv
      have hL0_ne_R1 : E_L0 ≠ E_R1 := by
        intro h
        have : b₀' ∈ E_R1 := h ▸ (by simp [E_L0])
        simp only [E_R1, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h1 | h2
        · exact hb01' h1
        · exact hb0_new h2
      have hL0_ne_mid : E_L0 ≠ E_mid := by
        intro h
        have : b₀' ∈ E_mid := h ▸ (by simp [E_L0])
        simp only [E_mid, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h1 | h2
        · exact hbw0' h1.symm
        · exact hb0_new h2
      have hR1_ne_mid : E_R1 ≠ E_mid := by
        intro h
        have : b₁' ∈ E_mid := h ▸ (by simp [E_R1])
        simp only [E_mid, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h1 | h2
        · exact hbw1' h1.symm
        · exact hb1_new h2
      have hn1 : E_mid ∉ (((surf2Edges N tris).erase e₀₁).image (fun e => e.image ι)) :=
        hNotInRest E_mid (by simp [E_mid])
      have hn2 : E_R1 ∉ insert E_mid (((surf2Edges N tris).erase e₀₁).image (fun e => e.image ι)) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hR1_ne_mid, hNotInRest E_R1 (by simp [E_R1])⟩
      have hn3 : E_L0 ∉ insert E_R1 (insert E_mid
          (((surf2Edges N tris).erase e₀₁).image (fun e => e.image ι))) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hL0_ne_R1, hL0_ne_mid, hNotInRest E_L0 (by simp [E_L0])⟩
      rw [hEdges4_eq, Finset.card_insert_of_notMem hn3, Finset.card_insert_of_notMem hn2,
          Finset.card_insert_of_notMem hn1,
          Finset.card_image_of_injective _ (Finset.image_injective hι_inj),
          Finset.card_erase_of_mem he01_in_edges]
      have hpos_e : 1 ≤ (surf2Edges N tris).card := Finset.one_le_card.mpr ⟨e₀₁, he01_in_edges⟩
      omega

    have hEdge12_4 : ∀ E ∈ surf2Edges (N + 1) tris₄,
        (tris₄.filter (fun F => decide (E ⊆ F))).length = 1 ∨
        (tris₄.filter (fun F => decide (E ⊆ F))).length = 2 := by
      intro E hE
      rw [hEdges4_eq] at hE
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hE
      rcases hE with rfl | rfl | rfl | ⟨e, ⟨he_ne01, he_orig⟩, rfl⟩
      · left; rw [hCountNew b₀]; simp [hw_ne0.symm]
      · left; rw [hCountNew b₁]; simp [hw_ne1.symm]
      · right; rw [hCountNew w]; simp
      · have he2 : e.card = 2 := ((Finset.mem_filter.mp he_orig).2).1
        rw [hCountImgOther e he2 he_ne01]
        exact hDisk.2.2.2.1 e he_orig

    have he12_ne01 : e₁₂ ≠ e₀₁ := by
      intro h
      have hb2_in : b₂ ∈ e₀₁ := h ▸ (by simp [e₁₂])
      simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hb2_in
      rcases hb2_in with h20 | h21
      · exact hb02 h20.symm
      · exact hb12 h21.symm
    have he20_ne01 : e₂₀ ≠ e₀₁ := by
      intro h
      have hb2_in : b₂ ∈ e₀₁ := h ▸ (by simp [e₂₀])
      simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hb2_in
      rcases hb2_in with h20 | h21
      · exact hb02 h20.symm
      · exact hb12 h21.symm
    have hBdry4_eq : surf2BdryEdges (N + 1) tris₄ =
        {({b₀', v_new} : Finset (Fin (N + 1))),
         ({v_new, b₁'} : Finset (Fin (N + 1))),
         ({b₁', b₂'} : Finset (Fin (N + 1))),
         ({b₂', b₀'} : Finset (Fin (N + 1)))} := by
      ext E
      simp only [surf2BdryEdges, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hE_edge, hLen1⟩
        rw [hEdges4_eq] at hE_edge
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hE_edge
        rcases hE_edge with rfl | rfl | rfl | ⟨e, ⟨he_ne01, he_orig⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.pair_comm b₁' v_new))
        · exfalso
          rw [hCountNew w] at hLen1
          simp at hLen1
        · have he2 : e.card = 2 := ((Finset.mem_filter.mp he_orig).2).1
          rw [hCountImgOther e he2 he_ne01] at hLen1
          have he_bdry : e ∈ surf2BdryEdges N tris := Finset.mem_filter.mpr ⟨he_orig, hLen1⟩
          rw [hBdryOrig] at he_bdry
          simp only [Finset.mem_insert, Finset.mem_singleton] at he_bdry
          rcases he_bdry with he_eq | he_eq | he_eq
          · exact absurd he_eq he_ne01
          · right; right; left
            rw [he_eq]; ext u; simp [e₁₂, b₁', b₂']
          · right; right; right
            rw [he_eq]; ext u; simp [e₂₀, b₂', b₀']
      · rintro (rfl | rfl | rfl | rfl)
        · refine ⟨?_, ?_⟩
          · rw [hEdges4_eq]; simp [E_L0]
          · rw [hCountNew b₀]; simp [hw_ne0.symm]
        · rw [Finset.pair_comm v_new b₁']
          refine ⟨?_, ?_⟩
          · rw [hEdges4_eq]; simp [E_R1]
          · rw [hCountNew b₁]; simp [hw_ne1.symm]
        · have hImg12 : e₁₂.image ι = {b₁', b₂'} := by ext u; simp [e₁₂, b₁', b₂']
          rw [← hImg12]
          have he12_orig : e₁₂ ∈ surf2Edges N tris := (Finset.mem_filter.mp he12_bdry).1
          refine ⟨?_, ?_⟩
          · rw [hEdges4_eq]
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
            exact Or.inr (Or.inr (Or.inr ⟨e₁₂, ⟨he12_ne01, he12_orig⟩, rfl⟩))
          · rw [hCountImgOther e₁₂ (Finset.card_pair hb12) he12_ne01]
            exact (Finset.mem_filter.mp he12_bdry).2
        · have hImg20 : e₂₀.image ι = {b₂', b₀'} := by ext u; simp [e₂₀, b₂', b₀']
          rw [← hImg20]
          have he20_orig : e₂₀ ∈ surf2Edges N tris := (Finset.mem_filter.mp he20_bdry).1
          refine ⟨?_, ?_⟩
          · rw [hEdges4_eq]
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
            exact Or.inr (Or.inr (Or.inr ⟨e₂₀, ⟨he20_ne01, he20_orig⟩, rfl⟩))
          · rw [hCountImgOther e₂₀ (Finset.card_pair hb02.symm) he20_ne01]
            exact (Finset.mem_filter.mp he20_bdry).2

    have hBdryVert4 : ∀ u : Fin (N + 1),
        (∃ E ∈ surf2BdryEdges (N + 1) tris₄, u ∈ E) ↔
          (u = b₀' ∨ u = v_new ∨ u = b₁' ∨ u = b₂') := by
      intro u
      rw [hBdry4_eq]
      constructor
      · rintro ⟨E, hE, huE⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hE
        rcases hE with rfl | rfl | rfl | rfl <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at huE
        · rcases huE with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases huE with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · rcases huE with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · rcases huE with h | h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
      · rintro (hu | hu | hu | hu) <;> rw [hu]
        · exact ⟨{b₀', v_new}, by simp, by simp⟩
        · exact ⟨{b₀', v_new}, by simp, by simp⟩
        · exact ⟨{v_new, b₁'}, by simp, by simp⟩
        · exact ⟨{b₁', b₂'}, by simp, by simp⟩

    have hWalk4 : IsBdryCycleWalk2 (N + 1) tris₄ cyc₄ := by
      refine ⟨by simp [cyc₄], ?_, ?_, ?_⟩
      · simp [cyc₄, hb0_new, hb01', hb02', hb1_new.symm, hb2_new.symm, hb12']
      · intro u
        rw [hBdryVert4 u]
        simp [cyc₄]
      · intro k
        rw [hBdry4_eq]
        have hk4 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by
          have hk_lt : k.val < 4 := k.isLt
          omega
        rcases hk4 with h | h | h | h
        · have hk_eq : k = ⟨0, by simp [cyc₄]⟩ := Fin.ext h; rw [hk_eq]; simp [cyc₄]
        · have hk_eq : k = ⟨1, by simp [cyc₄]⟩ := Fin.ext h; rw [hk_eq]; simp [cyc₄]
        · have hk_eq : k = ⟨2, by simp [cyc₄]⟩ := Fin.ext h; rw [hk_eq]; simp [cyc₄]
        · have hk_eq : k = ⟨3, by simp [cyc₄]⟩ := Fin.ext h; rw [hk_eq]; simp [cyc₄]

    have hSkelConn4 : IsSimpleGraphConn (surf2Verts (N + 1) tris₄) tris₄ := by
      let Adj₄ := fun a b : Fin (N + 1) => ∃ F ∈ tris₄, a ∈ F ∧ b ∈ F
      have hSymm : ∀ {a b : Fin (N + 1)}, Relation.ReflTransGen Adj₄ a b →
          Relation.ReflTransGen Adj₄ b a := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases hstep with ⟨F, hF, h1, h2⟩
          exact Relation.ReflTransGen.head ⟨F, hF, h2, h1⟩ ih
      have hIn0 : ∀ z ∈ τ₀, Relation.ReflTransGen Adj₄ (ι z) v_new := by
        intro z hz
        rw [hτ₀_eq] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz0 | hz1 | hzw
        · rw [hz0]; exact .single ⟨τ_L, by simp [tris₄], by simp [τ_L, b₀'], by simp [τ_L]⟩
        · rw [hz1]; exact .single ⟨τ_R, by simp [tris₄], by simp [τ_R, b₁'], by simp [τ_R]⟩
        · rw [hzw]; exact .single ⟨τ_L, by simp [tris₄], by simp [τ_L, w'], by simp [τ_L]⟩
      have hToNew : ∀ u ∈ surf2Verts (N + 1) tris₄, Relation.ReflTransGen Adj₄ u v_new := by
        intro u hu
        rw [hVerts4_eq] at hu
        simp only [Finset.mem_insert, Finset.mem_image] at hu
        rcases hu with hu_new | ⟨x, hx, rfl⟩
        · rw [hu_new]
        · have hb0_v : b₀ ∈ surf2Verts N tris := by
            simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨τ₀, hτ₀_mem, by rw [hτ₀_eq]; simp⟩
          have hPath0 := hDisk.2.2.2.2.2.1.2 x hx b₀ hb0_v
          have hLift : ∀ {a b : Fin N},
              Relation.ReflTransGen (fun p q => ∃ f ∈ tris, p ∈ f ∧ q ∈ f) a b →
              Relation.ReflTransGen Adj₄ (ι a) (ι b) := by
            intro a b hp
            induction hp with
            | refl => exact .refl
            | tail _ hstep ih =>
              rcases hstep with ⟨f, hf, h1, h2⟩
              by_cases hf0 : f = τ₀
              · rw [hf0] at h1 h2
                exact ih.trans ((hIn0 _ h1).trans (hSymm (hIn0 _ h2)))
              · have hf_in : f.image ι ∈ tris₄ := by
                  simp only [tris₄, List.mem_cons, List.mem_map]
                  exact Or.inr (Or.inr ⟨f, (List.mem_erase_of_ne hf0).mpr hf, rfl⟩)
                exact ih.tail ⟨f.image ι, hf_in,
                  Finset.mem_image_of_mem ι h1, Finset.mem_image_of_mem ι h2⟩
          exact (hLift hPath0).trans (hIn0 b₀ (by rw [hτ₀_eq]; simp))
      refine ⟨⟨v_new, by rw [hVerts4_eq]; simp⟩, ?_⟩
      intro u₁ hu₁ u₂ hu₂
      exact (hToNew u₁ hu₁).trans (hSymm (hToNew u₂ hu₂))

    have hBdryNonempty4 : (surf2BdryEdges (N + 1) tris₄).Nonempty := by
      rw [hBdry4_eq]; exact ⟨{b₀', v_new}, by simp⟩

    have hBdryConn4 : ∀ u : Fin (N + 1), (∃ E ∈ surf2BdryEdges (N + 1) tris₄, u ∈ E) →
        ∀ v : Fin (N + 1), (∃ E ∈ surf2BdryEdges (N + 1) tris₄, v ∈ E) →
          Relation.ReflTransGen (fun a b => ∃ E ∈ surf2BdryEdges (N + 1) tris₄, a ∈ E ∧ b ∈ E) u v := by
      let BAdj := fun a b : Fin (N + 1) => ∃ E ∈ surf2BdryEdges (N + 1) tris₄, a ∈ E ∧ b ∈ E
      have hSymm : ∀ {a b : Fin (N + 1)}, Relation.ReflTransGen BAdj a b →
          Relation.ReflTransGen BAdj b a := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases hstep with ⟨E, hE, h1, h2⟩
          exact Relation.ReflTransGen.head ⟨E, hE, h2, h1⟩ ih
      have h0_new : Relation.ReflTransGen BAdj b₀' v_new :=
        .single ⟨{b₀', v_new}, by rw [hBdry4_eq]; simp, by simp, by simp⟩
      have hnew_1 : Relation.ReflTransGen BAdj v_new b₁' :=
        .single ⟨{v_new, b₁'}, by rw [hBdry4_eq]; simp, by simp, by simp⟩
      have h2_0 : Relation.ReflTransGen BAdj b₂' b₀' :=
        .single ⟨{b₂', b₀'}, by rw [hBdry4_eq]; simp, by simp, by simp⟩
      have hTo0 : ∀ u : Fin (N + 1), (∃ E ∈ surf2BdryEdges (N + 1) tris₄, u ∈ E) →
          Relation.ReflTransGen BAdj u b₀' := by
        intro u hu
        rcases (hBdryVert4 u).mp hu with hu0 | hun | hu1 | hu2
        · rw [hu0]
        · rw [hun]; exact hSymm h0_new
        · rw [hu1]; exact hSymm (h0_new.trans hnew_1)
        · rw [hu2]; exact h2_0
      intro u hu v hv
      exact (hTo0 u hu).trans (hSymm (hTo0 v hv))

    have hEuler4 : ((surf2Verts (N + 1) tris₄).card : ℤ) -
        ((surf2Edges (N + 1) tris₄).card : ℤ) + (tris₄.length : ℤ) = 1 := by
      rw [hVerts4_card, hEdges4_card, hTris4_len]
      push_cast
      linarith [hDisk.2.2.2.2.2.2.2.2]

    have hFourCycleProp : ∀ (a b c d u : Fin (N + 1)),
        a ≠ b → a ≠ c → a ≠ d →
        ((u ≠ a ∧ (({a, u} : Finset (Fin (N + 1))) = {a, b} ∨
                   ({a, u} : Finset (Fin (N + 1))) = {b, c} ∨
                   ({a, u} : Finset (Fin (N + 1))) = {c, d} ∨
                   ({a, u} : Finset (Fin (N + 1))) = {d, a})) ↔
          (u = b ∨ u = d)) := by
      intro a b c d u hab hac had
      constructor
      · rintro ⟨hua, h1 | h2 | h3 | h4⟩
        · have hu_in : u ∈ ({a, b} : Finset (Fin (N + 1))) := h1 ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
          rcases hu_in with hu_a | hu_b
          · exact absurd hu_a hua
          · exact Or.inl hu_b
        · exfalso
          have ha_in : a ∈ ({b, c} : Finset (Fin (N + 1))) := h2 ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
          rcases ha_in with ha_b | ha_c
          · exact hab ha_b
          · exact hac ha_c
        · exfalso
          have ha_in : a ∈ ({c, d} : Finset (Fin (N + 1))) := h3 ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
          rcases ha_in with ha_c | ha_d
          · exact hac ha_c
          · exact had ha_d
        · have hu_in : u ∈ ({d, a} : Finset (Fin (N + 1))) := h4 ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
          rcases hu_in with hu_d | hu_a
          · exact Or.inr hu_d
          · exact absurd hu_a hua
      · rintro (hub | hud)
        · rw [hub]; exact ⟨hab.symm, Or.inl rfl⟩
        · rw [hud]; exact ⟨had.symm, Or.inr (Or.inr (Or.inr (Finset.pair_comm a d)))⟩

    have hLinks4 : ∀ v ∈ surf2Verts (N + 1) tris₄,
        let lkEdges := (tris₄.filter (fun F => decide (v ∈ F))).map (fun F => F \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ E ∈ surf2BdryEdges (N + 1) tris₄, v ∈ E) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ E ∈ surf2BdryEdges (N + 1) tris₄, v ∈ E) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro v hv
      dsimp only
      let lkEdges := (tris₄.filter (fun F => decide (v ∈ F))).map (fun F => F \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      have hMemLkVerts : ∀ u : Fin (N + 1),
          u ∈ lkVerts ↔ (u ≠ v ∧ ∃ F ∈ tris₄, v ∈ F ∧ u ∈ F) := by
        intro u
        simp only [lkVerts, lkEdges, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
          List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨s, ⟨F, ⟨hF, hvF⟩, rfl⟩, hus⟩
          obtain ⟨huF, huv⟩ := Finset.mem_sdiff.mp hus
          exact ⟨Finset.notMem_singleton.mp huv, F, hF, hvF, huF⟩
        · rintro ⟨huv, F, hF, hvF, huF⟩
          exact ⟨F \ {v}, ⟨F, ⟨hF, hvF⟩, rfl⟩,
            Finset.mem_sdiff.mpr ⟨huF, Finset.notMem_singleton.mpr huv⟩⟩
      have hMemLkStep : ∀ a b : Fin (N + 1),
          (∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) ↔
            (a ≠ v ∧ b ≠ v ∧ ∃ F ∈ tris₄, v ∈ F ∧ a ∈ F ∧ b ∈ F) := by
        intro a b
        simp only [lkEdges, List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨s, ⟨F, ⟨hF, hvF⟩, rfl⟩, has, hbs⟩
          obtain ⟨haF, hav⟩ := Finset.mem_sdiff.mp has
          obtain ⟨hbF, hbv⟩ := Finset.mem_sdiff.mp hbs
          exact ⟨Finset.notMem_singleton.mp hav, Finset.notMem_singleton.mp hbv,
            F, hF, hvF, haF, hbF⟩
        · rintro ⟨hav, hbv, F, hF, hvF, haF, hbF⟩
          exact ⟨F \ {v}, ⟨F, ⟨hF, hvF⟩, rfl⟩,
            Finset.mem_sdiff.mpr ⟨haF, Finset.notMem_singleton.mpr hav⟩,
            Finset.mem_sdiff.mpr ⟨hbF, Finset.notMem_singleton.mpr hbv⟩⟩
      have hLkEdgeInSurf : ∀ u ∈ lkVerts, ({v, u} : Finset (Fin (N + 1))) ∈ surf2Edges (N + 1) tris₄ := by
        intro u hu
        obtain ⟨huv, F, hF, hvF, huF⟩ := (hMemLkVerts u).mp hu
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.card_pair huv.symm, F, hF, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hLkDegEq : ∀ u : Fin (N + 1), u ≠ v →
          (lkEdges.filter (fun s => decide (u ∈ s))).length =
            (tris₄.filter (fun F => decide (({v, u} : Finset (Fin (N + 1))) ⊆ F))).length := by
        intro u huv
        dsimp only [lkEdges]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr fun F _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨huF, _⟩, hvF⟩ z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · intro hsub
          exact ⟨⟨hsub (by simp), huv⟩, hsub (by simp)⟩
      have hDeg12 : ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu
        have huv := ((hMemLkVerts u).mp hu).1
        rw [hLkDegEq u huv]
        exact hEdge12_4 {v, u} (hLkEdgeInSurf u hu)
      have hDegBdry : (∃ E ∈ surf2BdryEdges (N + 1) tris₄, v ∈ E) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro hvBdry
        refine ⟨?_, hDeg12⟩
        have hMemFilt1 : ∀ u : Fin (N + 1),
            u ∈ lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) ↔
              (u ≠ v ∧ ({v, u} : Finset (Fin (N + 1))) ∈ surf2BdryEdges (N + 1) tris₄) := by
          intro u
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hu_lk, hlen1⟩
            have huv := ((hMemLkVerts u).mp hu_lk).1
            rw [hLkDegEq u huv] at hlen1
            exact ⟨huv, Finset.mem_filter.mpr ⟨hLkEdgeInSurf u hu_lk, hlen1⟩⟩
          · rintro ⟨huv, hvu_bdry⟩
            have hvu_edge : ({v, u} : Finset (Fin (N + 1))) ∈ surf2Edges (N + 1) tris₄ :=
              (Finset.mem_filter.mp hvu_bdry).1
            obtain ⟨_, F, hF, hsub⟩ := (Finset.mem_filter.mp hvu_edge).2
            have hu_lk : u ∈ lkVerts :=
              (hMemLkVerts u).mpr ⟨huv, F, hF, hsub (by simp), hsub (by simp)⟩
            refine ⟨hu_lk, ?_⟩
            rw [hLkDegEq u huv]
            exact (Finset.mem_filter.mp hvu_bdry).2
        rcases (hBdryVert4 v).mp hvBdry with hv0 | hvn | hv1 | hv2
        · have hEqPair : lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
              {v_new, b₂'} := by
            ext u
            rw [hMemFilt1 u, hv0, hBdry4_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hFourCycleProp b₀' v_new b₁' b₂' u hb0_new hb01' hb02'
          rw [hEqPair]
          exact Finset.card_pair hb2_new.symm
        · have hEqPair : lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
              {b₁', b₀'} := by
            ext u
            rw [hMemFilt1 u, hvn, hBdry4_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine Iff.trans ?_ (hFourCycleProp v_new b₁' b₂' b₀' u hb1_new.symm hb2_new.symm hb0_new.symm)
            constructor
            · rintro ⟨h1, h | h | h | h⟩
              · exact ⟨h1, Or.inr (Or.inr (Or.inr h))⟩
              · exact ⟨h1, Or.inl h⟩
              · exact ⟨h1, Or.inr (Or.inl h)⟩
              · exact ⟨h1, Or.inr (Or.inr (Or.inl h))⟩
            · rintro ⟨h1, h | h | h | h⟩
              · exact ⟨h1, Or.inr (Or.inl h)⟩
              · exact ⟨h1, Or.inr (Or.inr (Or.inl h))⟩
              · exact ⟨h1, Or.inr (Or.inr (Or.inr h))⟩
              · exact ⟨h1, Or.inl h⟩
          rw [hEqPair]
          exact Finset.card_pair hb01'.symm
        · have hEqPair : lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
              {b₂', v_new} := by
            ext u
            rw [hMemFilt1 u, hv1, hBdry4_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine Iff.trans ?_ (hFourCycleProp b₁' b₂' b₀' v_new u hb12' hb01'.symm hb1_new)
            constructor
            · rintro ⟨h1, h | h | h | h⟩
              · exact ⟨h1, Or.inr (Or.inr (Or.inl h))⟩
              · exact ⟨h1, Or.inr (Or.inr (Or.inr h))⟩
              · exact ⟨h1, Or.inl h⟩
              · exact ⟨h1, Or.inr (Or.inl h)⟩
            · rintro ⟨h1, h | h | h | h⟩
              · exact ⟨h1, Or.inr (Or.inr (Or.inl h))⟩
              · exact ⟨h1, Or.inr (Or.inr (Or.inr h))⟩
              · exact ⟨h1, Or.inl h⟩
              · exact ⟨h1, Or.inr (Or.inl h)⟩
          rw [hEqPair]
          exact Finset.card_pair hb2_new
        · have hEqPair : lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
              {b₀', b₁'} := by
            ext u
            rw [hMemFilt1 u, hv2, hBdry4_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine Iff.trans ?_ (hFourCycleProp b₂' b₀' v_new b₁' u hb02'.symm hb2_new hb12'.symm)
            constructor
            · rintro ⟨h1, h | h | h | h⟩
              · exact ⟨h1, Or.inr (Or.inl h)⟩
              · exact ⟨h1, Or.inr (Or.inr (Or.inl h))⟩
              · exact ⟨h1, Or.inr (Or.inr (Or.inr h))⟩
              · exact ⟨h1, Or.inl h⟩
            · rintro ⟨h1, h | h | h | h⟩
              · exact ⟨h1, Or.inr (Or.inr (Or.inr h))⟩
              · exact ⟨h1, Or.inl h⟩
              · exact ⟨h1, Or.inr (Or.inl h)⟩
              · exact ⟨h1, Or.inr (Or.inr (Or.inl h))⟩
          rw [hEqPair]
          exact Finset.card_pair hb01'
      have hDegInt : (¬ ∃ E ∈ surf2BdryEdges (N + 1) tris₄, v ∈ E) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro hvNotBdry u hu
        rcases hDeg12 u hu with h1 | h2
        · exfalso
          have huv := ((hMemLkVerts u).mp hu).1
          rw [hLkDegEq u huv] at h1
          exact hvNotBdry ⟨{v, u}, Finset.mem_filter.mpr ⟨hLkEdgeInSurf u hu, h1⟩, by simp⟩
        · exact h2
      refine ⟨?_, hDegBdry, hDegInt⟩
      let LkRel := fun a b : Fin (N + 1) => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
      have hSymmLk : ∀ {a b : Fin (N + 1)}, Relation.ReflTransGen LkRel a b →
          Relation.ReflTransGen LkRel b a := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs, h1, h2⟩
          exact Relation.ReflTransGen.head ⟨s, hs, h2, h1⟩ ih
      rw [hVerts4_eq] at hv
      simp only [Finset.mem_insert, Finset.mem_image] at hv
      rcases hv with rfl | ⟨x, hx_verts, rfl⟩
      · have hw_in_lk : w' ∈ lkVerts :=
          (hMemLkVerts w').mpr ⟨hw_new, τ_L, by simp [tris₄], by simp [τ_L], by simp [τ_L]⟩
        have hToW : ∀ u ∈ lkVerts, Relation.ReflTransGen LkRel u w' := by
          intro u hu
          by_cases huw : u = w'
          · rw [huw]
          · obtain ⟨huv, F, hF, hvF, huF⟩ := (hMemLkVerts u).mp hu
            simp only [tris₄, List.mem_cons, List.mem_map] at hF
            rcases hF with rfl | rfl | ⟨f, _, rfl⟩
            · exact .single ((hMemLkStep u w').mpr ⟨huv, hw_new, τ_L, by simp [tris₄],
                hvF, huF, by simp [τ_L]⟩)
            · exact .single ((hMemLkStep u w').mpr ⟨huv, hw_new, τ_R, by simp [tris₄],
                hvF, huF, by simp [τ_R]⟩)
            · exact absurd hvF (hNewNotImg f)
        exact ⟨⟨w', hw_in_lk⟩, fun u₁ hu₁ u₂ hu₂ => (hToW u₁ hu₁).trans (hSymmLk (hToW u₂ hu₂))⟩
      · let lkEdges₀ := (tris.filter (fun f => decide (x ∈ f))).map (fun f => f \ {x})
        let lkVerts₀ := Finset.univ.filter (fun y => ∃ s ∈ lkEdges₀, y ∈ s)
        have hLk0_conn := (hDisk.2.2.2.2.1 x hx_verts).1
        have hMemLkVerts0 : ∀ y : Fin N,
            y ∈ lkVerts₀ ↔ (y ≠ x ∧ ∃ f ∈ tris, x ∈ f ∧ y ∈ f) := by
          intro y
          simp only [lkVerts₀, lkEdges₀, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map,
            List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨s, ⟨f, ⟨hf, hxf⟩, rfl⟩, hys⟩
            obtain ⟨hyf, hyx⟩ := Finset.mem_sdiff.mp hys
            exact ⟨Finset.notMem_singleton.mp hyx, f, hf, hxf, hyf⟩
          · rintro ⟨hyx, f, hf, hxf, hyf⟩
            exact ⟨f \ {x}, ⟨f, ⟨hf, hxf⟩, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hyf, Finset.notMem_singleton.mpr hyx⟩⟩
        have hMemLkStep0 : ∀ a b : Fin N,
            (∃ s ∈ lkEdges₀, a ∈ s ∧ b ∈ s) ↔
              (a ≠ x ∧ b ≠ x ∧ ∃ f ∈ tris, x ∈ f ∧ a ∈ f ∧ b ∈ f) := by
          intro a b
          simp only [lkEdges₀, List.mem_map, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨s, ⟨f, ⟨hf, hxf⟩, rfl⟩, has, hbs⟩
            obtain ⟨haf, hax⟩ := Finset.mem_sdiff.mp has
            obtain ⟨hbf, hbx⟩ := Finset.mem_sdiff.mp hbs
            exact ⟨Finset.notMem_singleton.mp hax, Finset.notMem_singleton.mp hbx,
              f, hf, hxf, haf, hbf⟩
          · rintro ⟨hax, hbx, f, hf, hxf, haf, hbf⟩
            exact ⟨f \ {x}, ⟨f, ⟨hf, hxf⟩, rfl⟩,
              Finset.mem_sdiff.mpr ⟨haf, Finset.notMem_singleton.mpr hax⟩,
              Finset.mem_sdiff.mpr ⟨hbf, Finset.notMem_singleton.mpr hbx⟩⟩
        by_cases hx_in0 : x ∈ τ₀
        · have hx_cases : x = b₀ ∨ x = b₁ ∨ x = w := by
            rw [hτ₀_eq] at hx_in0
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hx_in0
          rcases hx_cases with rfl | rfl | hxw_eq
          · let φ₀ : Fin N → Fin (N + 1) := fun y => if y = b₁ then v_new else ι y
            have hNew_lk : v_new ∈ lkVerts :=
              (hMemLkVerts v_new).mpr ⟨hb0_new.symm, τ_L, by simp [tris₄],
                by simp [τ_L, b₀'], by simp [τ_L]⟩
            have hPre0 : ∀ u ∈ lkVerts, ∃ y ∈ lkVerts₀, u = φ₀ y := by
              intro u hu
              obtain ⟨huv, F, hF, hvF, huF⟩ := (hMemLkVerts u).mp hu
              simp only [tris₄, List.mem_cons, List.mem_map] at hF
              rcases hF with rfl | rfl | ⟨f, hf_er, rfl⟩
              · simp only [τ_L, Finset.mem_insert, Finset.mem_singleton] at huF
                rcases huF with hu0 | hun | huw
                · exact absurd hu0 huv
                · rw [hun]
                  exact ⟨b₁, (hMemLkVerts0 b₁).mpr ⟨hb01.symm, τ₀, hτ₀_mem,
                    by rw [hτ₀_eq]; simp, by rw [hτ₀_eq]; simp⟩, by simp [φ₀]⟩
                · rw [huw]
                  exact ⟨w, (hMemLkVerts0 w).mpr ⟨hw_ne0, τ₀, hτ₀_mem,
                    by rw [hτ₀_eq]; simp, by rw [hτ₀_eq]; simp⟩, by simp [φ₀, hw_ne1, w']⟩
              · exfalso
                simp only [τ_R, Finset.mem_insert, Finset.mem_singleton] at hvF
                rcases hvF with h1 | h2 | h3
                · exact hb0_new h1
                · exact hb01' h2
                · exact hbw0' h3.symm
              · have hb0_f : b₀ ∈ f := (hMemImgIff f b₀).mp hvF
                rcases Finset.mem_image.mp huF with ⟨y, hy_f, rfl⟩
                have hy_ne0 : y ≠ b₀ := fun h => huv (congrArg ι h)
                have hy_ne1 : y ≠ b₁ := fun h => by
                  rw [h] at hy_f
                  exact hEraseNo01 f hf_er (by
                    intro z hz
                    simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> assumption)
                exact ⟨y, (hMemLkVerts0 y).mpr ⟨hy_ne0, f, List.mem_of_mem_erase hf_er,
                  hb0_f, hy_f⟩, by simp [φ₀, hy_ne1]⟩
            have hLift0 : ∀ {y₁ y₂ : Fin N},
                Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges₀, p ∈ s ∧ q ∈ s) y₁ y₂ →
                Relation.ReflTransGen LkRel (φ₀ y₁) (φ₀ y₂) := by
              intro y₁ y₂ hp
              induction hp with
              | refl => exact .refl
              | @tail b_mid c_end _ hstep ih =>
                obtain ⟨ha0, hb0_ne, f, hf, hxf, haf, hbf⟩ := (hMemLkStep0 b_mid c_end).mp hstep
                have hφa_ne : φ₀ b_mid ≠ ι b₀ := by
                  dsimp only [φ₀]; split_ifs with h
                  · exact hb0_new.symm
                  · exact fun heq => ha0 (hι_inj heq)
                have hφb_ne : φ₀ c_end ≠ ι b₀ := by
                  dsimp only [φ₀]; split_ifs with h
                  · exact hb0_new.symm
                  · exact fun heq => hb0_ne (hι_inj heq)
                by_cases hf0 : f = τ₀
                · rw [hf0] at haf hbf
                  have hInL : ∀ z ∈ τ₀, z ≠ b₀ → φ₀ z ∈ τ_L := by
                    intro z hz hz0
                    rw [hτ₀_eq] at hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with hz_0 | hz_1 | hz_w
                    · exact absurd hz_0 hz0
                    · rw [hz_1]; simp [φ₀, τ_L]
                    · rw [hz_w]; simp [φ₀, hw_ne1, τ_L, w']
                  exact ih.tail ((hMemLkStep _ _).mpr ⟨hφa_ne, hφb_ne, τ_L, by simp [tris₄],
                    by simp [τ_L, b₀'], hInL _ haf ha0, hInL _ hbf hb0_ne⟩)
                · have hf_er : f ∈ tris.erase τ₀ := (List.mem_erase_of_ne hf0).mpr hf
                  have hb1_not_f : b₁ ∉ f := fun hb1f =>
                    hEraseNo01 f hf_er (by
                      intro z hz
                      simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hz
                      rcases hz with rfl | rfl <;> assumption)
                  have ha1 : b_mid ≠ b₁ := fun h => hb1_not_f (h ▸ haf)
                  have hb1 : c_end ≠ b₁ := fun h => hb1_not_f (h ▸ hbf)
                  have hf_in4 : f.image ι ∈ tris₄ := by
                    simp only [tris₄, List.mem_cons, List.mem_map]
                    exact Or.inr (Or.inr ⟨f, hf_er, rfl⟩)
                  refine ih.tail ((hMemLkStep _ _).mpr ⟨hφa_ne, hφb_ne, f.image ι, hf_in4,
                    Finset.mem_image_of_mem ι hxf, ?_, ?_⟩)
                  · simp only [φ₀, ha1, ↓reduceIte]
                    exact Finset.mem_image_of_mem ι haf
                  · simp only [φ₀, hb1, ↓reduceIte]
                    exact Finset.mem_image_of_mem ι hbf
            refine ⟨⟨v_new, hNew_lk⟩, fun u₁ hu₁ u₂ hu₂ => ?_⟩
            obtain ⟨y₁, hy₁, rfl⟩ := hPre0 u₁ hu₁
            obtain ⟨y₂, hy₂, rfl⟩ := hPre0 u₂ hu₂
            exact hLift0 (hLk0_conn.2 y₁ hy₁ y₂ hy₂)
          · let φ₁ : Fin N → Fin (N + 1) := fun y => if y = b₀ then v_new else ι y
            have hNew_lk : v_new ∈ lkVerts :=
              (hMemLkVerts v_new).mpr ⟨hb1_new.symm, τ_R, by simp [tris₄],
                by simp [τ_R, b₁'], by simp [τ_R]⟩
            have hPre1 : ∀ u ∈ lkVerts, ∃ y ∈ lkVerts₀, u = φ₁ y := by
              intro u hu
              obtain ⟨huv, F, hF, hvF, huF⟩ := (hMemLkVerts u).mp hu
              simp only [tris₄, List.mem_cons, List.mem_map] at hF
              rcases hF with rfl | rfl | ⟨f, hf_er, rfl⟩
              · exfalso
                simp only [τ_L, Finset.mem_insert, Finset.mem_singleton] at hvF
                rcases hvF with h0 | h1 | h2
                · exact hb01' h0.symm
                · exact hb1_new h1
                · exact hbw1' h2.symm
              · simp only [τ_R, Finset.mem_insert, Finset.mem_singleton] at huF
                rcases huF with hun | hu1 | huw
                · rw [hun]
                  exact ⟨b₀, (hMemLkVerts0 b₀).mpr ⟨hb01, τ₀, hτ₀_mem,
                    by rw [hτ₀_eq]; simp, by rw [hτ₀_eq]; simp⟩, by simp [φ₁]⟩
                · exact absurd hu1 huv
                · rw [huw]
                  exact ⟨w, (hMemLkVerts0 w).mpr ⟨hw_ne1, τ₀, hτ₀_mem,
                    by rw [hτ₀_eq]; simp, by rw [hτ₀_eq]; simp⟩, by simp [φ₁, hw_ne0, w']⟩
              · have hb1_f : b₁ ∈ f := (hMemImgIff f b₁).mp hvF
                rcases Finset.mem_image.mp huF with ⟨y, hy_f, rfl⟩
                have hy_ne1 : y ≠ b₁ := fun h => huv (congrArg ι h)
                have hy_ne0 : y ≠ b₀ := fun h => by
                  rw [h] at hy_f
                  exact hEraseNo01 f hf_er (by
                    intro z hz
                    simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> assumption)
                exact ⟨y, (hMemLkVerts0 y).mpr ⟨hy_ne1, f, List.mem_of_mem_erase hf_er,
                  hb1_f, hy_f⟩, by simp [φ₁, hy_ne0]⟩
            have hLift1 : ∀ {y₁ y₂ : Fin N},
                Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges₀, p ∈ s ∧ q ∈ s) y₁ y₂ →
                Relation.ReflTransGen LkRel (φ₁ y₁) (φ₁ y₂) := by
              intro y₁ y₂ hp
              induction hp with
              | refl => exact .refl
              | @tail b_mid c_end _ hstep ih =>
                obtain ⟨ha1, hb1_ne, f, hf, hxf, haf, hbf⟩ := (hMemLkStep0 b_mid c_end).mp hstep
                have hφa_ne : φ₁ b_mid ≠ ι b₁ := by
                  dsimp only [φ₁]; split_ifs with h
                  · exact hb1_new.symm
                  · exact fun heq => ha1 (hι_inj heq)
                have hφb_ne : φ₁ c_end ≠ ι b₁ := by
                  dsimp only [φ₁]; split_ifs with h
                  · exact hb1_new.symm
                  · exact fun heq => hb1_ne (hι_inj heq)
                by_cases hf0 : f = τ₀
                · rw [hf0] at haf hbf
                  have hInR : ∀ z ∈ τ₀, z ≠ b₁ → φ₁ z ∈ τ_R := by
                    intro z hz hz1
                    rw [hτ₀_eq] at hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with hz_0 | hz_1 | hz_w
                    · rw [hz_0]; simp [φ₁, τ_R]
                    · exact absurd hz_1 hz1
                    · rw [hz_w]; simp [φ₁, hw_ne0, τ_R, w']
                  exact ih.tail ((hMemLkStep _ _).mpr ⟨hφa_ne, hφb_ne, τ_R, by simp [tris₄],
                    by simp [τ_R, b₁'], hInR _ haf ha1, hInR _ hbf hb1_ne⟩)
                · have hf_er : f ∈ tris.erase τ₀ := (List.mem_erase_of_ne hf0).mpr hf
                  have hb0_not_f : b₀ ∉ f := fun hb0f =>
                    hEraseNo01 f hf_er (by
                      intro z hz
                      simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hz
                      rcases hz with rfl | rfl <;> assumption)
                  have ha0 : b_mid ≠ b₀ := fun h => hb0_not_f (h ▸ haf)
                  have hb0 : c_end ≠ b₀ := fun h => hb0_not_f (h ▸ hbf)
                  have hf_in4 : f.image ι ∈ tris₄ := by
                    simp only [tris₄, List.mem_cons, List.mem_map]
                    exact Or.inr (Or.inr ⟨f, hf_er, rfl⟩)
                  refine ih.tail ((hMemLkStep _ _).mpr ⟨hφa_ne, hφb_ne, f.image ι, hf_in4,
                    Finset.mem_image_of_mem ι hxf, ?_, ?_⟩)
                  · simp only [φ₁, ha0, ↓reduceIte]
                    exact Finset.mem_image_of_mem ι haf
                  · simp only [φ₁, hb0, ↓reduceIte]
                    exact Finset.mem_image_of_mem ι hbf
            refine ⟨⟨v_new, hNew_lk⟩, fun u₁ hu₁ u₂ hu₂ => ?_⟩
            obtain ⟨y₁, hy₁, rfl⟩ := hPre1 u₁ hu₁
            obtain ⟨y₂, hy₂, rfl⟩ := hPre1 u₂ hu₂
            exact hLift1 (hLk0_conn.2 y₁ hy₁ y₂ hy₂)
          · have hNew_lk : v_new ∈ lkVerts :=
              (hMemLkVerts v_new).mpr ⟨by rw [hxw_eq]; exact hw_new.symm, τ_L, by simp [tris₄],
                by rw [hxw_eq]; simp [τ_L, w'], by simp [τ_L]⟩
            have hb0_lk0 : b₀ ∈ lkVerts₀ :=
              (hMemLkVerts0 b₀).mpr ⟨by rw [hxw_eq]; exact hw_ne0.symm, τ₀, hτ₀_mem,
                by rw [hxw_eq, hτ₀_eq]; simp, by rw [hτ₀_eq]; simp⟩
            have hNew_to_b0 : Relation.ReflTransGen LkRel v_new b₀' :=
              .single ((hMemLkStep v_new b₀').mpr ⟨by rw [hxw_eq]; exact hw_new.symm,
                by rw [hxw_eq]; exact hbw0'.symm, τ_L, by simp [tris₄],
                by rw [hxw_eq]; simp [τ_L, w'], by simp [τ_L], by simp [τ_L, b₀']⟩)
            have hNew_to_b1 : Relation.ReflTransGen LkRel v_new b₁' :=
              .single ((hMemLkStep v_new b₁').mpr ⟨by rw [hxw_eq]; exact hw_new.symm,
                by rw [hxw_eq]; exact hbw1'.symm, τ_R, by simp [tris₄],
                by rw [hxw_eq]; simp [τ_R, w'], by simp [τ_R], by simp [τ_R, b₁']⟩)
            have hConnImg : ∀ u ∈ lkVerts, ∃ y ∈ lkVerts₀, Relation.ReflTransGen LkRel u (ι y) := by
              intro u hu
              obtain ⟨huv, F, hF, hvF, huF⟩ := (hMemLkVerts u).mp hu
              rcases hFinCases u with rfl | ⟨y, rfl⟩
              · exact ⟨b₀, hb0_lk0, hNew_to_b0⟩
              · have hyx : y ≠ x := fun h => huv (congrArg ι h)
                refine ⟨y, (hMemLkVerts0 y).mpr ⟨hyx, ?_⟩, .refl⟩
                simp only [tris₄, List.mem_cons, List.mem_map] at hF
                rcases hF with rfl | rfl | ⟨f, hf_er, rfl⟩
                · simp only [τ_L, Finset.mem_insert, Finset.mem_singleton] at huF
                  rcases huF with h0 | hnew | hw_eq
                  · exact ⟨τ₀, hτ₀_mem, by rw [hxw_eq, hτ₀_eq]; simp,
                      by rw [hτ₀_eq, hι_inj h0]; simp⟩
                  · exact absurd hnew (hι_ne_new y)
                  · exact absurd ((hι_inj hw_eq).trans hxw_eq.symm) hyx
                · simp only [τ_R, Finset.mem_insert, Finset.mem_singleton] at huF
                  rcases huF with hnew | h1 | hw_eq
                  · exact absurd hnew (hι_ne_new y)
                  · exact ⟨τ₀, hτ₀_mem, by rw [hxw_eq, hτ₀_eq]; simp,
                      by rw [hτ₀_eq, hι_inj h1]; simp⟩
                  · exact absurd ((hι_inj hw_eq).trans hxw_eq.symm) hyx
                · exact ⟨f, List.mem_of_mem_erase hf_er,
                    (hMemImgIff f x).mp hvF, (hMemImgIff f y).mp huF⟩
            have hLiftW : ∀ {y₁ y₂ : Fin N},
                Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges₀, p ∈ s ∧ q ∈ s) y₁ y₂ →
                Relation.ReflTransGen LkRel (ι y₁) (ι y₂) := by
              intro y₁ y₂ hp
              induction hp with
              | refl => exact .refl
              | @tail b_mid c_end _ hstep ih =>
                obtain ⟨haw, hbw, f, hf, hxf, haf, hbf⟩ := (hMemLkStep0 b_mid c_end).mp hstep
                by_cases hf0 : f = τ₀
                · rw [hf0] at haf hbf
                  have hToNewW : ∀ z ∈ τ₀, z ≠ x → Relation.ReflTransGen LkRel (ι z) v_new := by
                    intro z hz hzx
                    rw [hτ₀_eq] at hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with hz0 | hz1 | hzw
                    · rw [hz0]; exact hSymmLk hNew_to_b0
                    · rw [hz1]; exact hSymmLk hNew_to_b1
                    · exact absurd (hzw.trans hxw_eq.symm) hzx
                  exact ih.trans ((hToNewW _ haf haw).trans (hSymmLk (hToNewW _ hbf hbw)))
                · have hf_er : f ∈ tris.erase τ₀ := (List.mem_erase_of_ne hf0).mpr hf
                  have hf_in4 : f.image ι ∈ tris₄ := by
                    simp only [tris₄, List.mem_cons, List.mem_map]
                    exact Or.inr (Or.inr ⟨f, hf_er, rfl⟩)
                  exact ih.tail ((hMemLkStep _ _).mpr ⟨fun h => haw (hι_inj h),
                    fun h => hbw (hι_inj h), f.image ι, hf_in4,
                    Finset.mem_image_of_mem ι hxf,
                    Finset.mem_image_of_mem ι haf,
                    Finset.mem_image_of_mem ι hbf⟩)
            refine ⟨⟨v_new, hNew_lk⟩, fun u₁ hu₁ u₂ hu₂ => ?_⟩
            obtain ⟨y₁, hy₁, hp₁⟩ := hConnImg u₁ hu₁
            obtain ⟨y₂, hy₂, hp₂⟩ := hConnImg u₂ hu₂
            exact hp₁.trans ((hLiftW (hLk0_conn.2 y₁ hy₁ y₂ hy₂)).trans (hSymmLk hp₂))
        · have hx_ne0 : x ≠ b₀ := fun h => hx_in0 (by rw [hτ₀_eq, h]; simp)
          have hx_ne1 : x ≠ b₁ := fun h => hx_in0 (by rw [hτ₀_eq, h]; simp)
          have hx_new : x ≠ w := fun h => hx_in0 (by rw [hτ₀_eq, h]; simp)
          obtain ⟨y₀, hy₀_lk0⟩ := hLk0_conn.1
          obtain ⟨hy₀_ne, f_y₀, hf_y₀, hxf_y₀, hy₀f_y₀⟩ := (hMemLkVerts0 y₀).mp hy₀_lk0
          have hf_y₀_ne : f_y₀ ≠ τ₀ := fun h => hx_in0 (h ▸ hxf_y₀)
          have hy₀_in4 : ι y₀ ∈ lkVerts := by
            refine (hMemLkVerts (ι y₀)).mpr ⟨fun h => hy₀_ne (hι_inj h), f_y₀.image ι, ?_,
              Finset.mem_image_of_mem ι hxf_y₀, Finset.mem_image_of_mem ι hy₀f_y₀⟩
            simp only [tris₄, List.mem_cons, List.mem_map]
            exact Or.inr (Or.inr ⟨f_y₀, (List.mem_erase_of_ne hf_y₀_ne).mpr hf_y₀, rfl⟩)
          have hPreOut : ∀ u ∈ lkVerts, ∃ y ∈ lkVerts₀, u = ι y := by
            intro u hu
            obtain ⟨huv, F, hF, hvF, huF⟩ := (hMemLkVerts u).mp hu
            simp only [tris₄, List.mem_cons, List.mem_map] at hF
            rcases hF with rfl | rfl | ⟨f, hf_er, rfl⟩
            · exfalso
              simp only [τ_L, Finset.mem_insert, Finset.mem_singleton] at hvF
              rcases hvF with h0 | hnew | hw_eq
              · exact hx_ne0 (hι_inj h0)
              · exact hι_ne_new x hnew
              · exact hx_new (hι_inj hw_eq)
            · exfalso
              simp only [τ_R, Finset.mem_insert, Finset.mem_singleton] at hvF
              rcases hvF with hnew | h1 | hw_eq
              · exact hι_ne_new x hnew
              · exact hx_ne1 (hι_inj h1)
              · exact hx_new (hι_inj hw_eq)
            · rcases Finset.mem_image.mp huF with ⟨y, hy_f, rfl⟩
              exact ⟨y, (hMemLkVerts0 y).mpr ⟨fun h => huv (congrArg ι h), f,
                List.mem_of_mem_erase hf_er, (hMemImgIff f x).mp hvF, hy_f⟩, rfl⟩
          have hLiftOut : ∀ {y₁ y₂ : Fin N},
              Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges₀, p ∈ s ∧ q ∈ s) y₁ y₂ →
              Relation.ReflTransGen LkRel (ι y₁) (ι y₂) := by
            intro y₁ y₂ hp
            induction hp with
            | refl => exact .refl
            | @tail b_mid c_end _ hstep ih =>
              obtain ⟨hax, hbx, f, hf, hxf, haf, hbf⟩ := (hMemLkStep0 b_mid c_end).mp hstep
              have hf_ne0 : f ≠ τ₀ := fun h => hx_in0 (h ▸ hxf)
              have hf_in4 : f.image ι ∈ tris₄ := by
                simp only [tris₄, List.mem_cons, List.mem_map]
                exact Or.inr (Or.inr ⟨f, (List.mem_erase_of_ne hf_ne0).mpr hf, rfl⟩)
              exact ih.tail ((hMemLkStep _ _).mpr ⟨fun h => hax (hι_inj h),
                fun h => hbx (hι_inj h), f.image ι, hf_in4,
                Finset.mem_image_of_mem ι hxf,
                Finset.mem_image_of_mem ι haf,
                Finset.mem_image_of_mem ι hbf⟩)
          refine ⟨⟨ι y₀, hy₀_in4⟩, fun u₁ hu₁ u₂ hu₂ => ?_⟩
          obtain ⟨y₁, hy₁, rfl⟩ := hPreOut u₁ hu₁
          obtain ⟨y₂, hy₂, rfl⟩ := hPreOut u₂ hu₂
          exact hLiftOut (hLk0_conn.2 y₁ hy₁ y₂ hy₂)

    have hDisk4 : IsCombDisk2 (N + 1) tris₄ :=
      ⟨hTris4_ne, hTris4_nodup, hTris4_card3, hEdge12_4, hLinks4,
       hSkelConn4, hBdryNonempty4, hBdryConn4, hEuler4⟩

    refine ⟨tris₄, cyc₄, rfl, hDisk4, hWalk4, ?_⟩
    intro sqTris Φ₄ θ₄ _hSq hCont₄ hInj₄ hImg₄ hAff₄ hProp₄ hContθ₄ hθ₄0 hθ₄1 hMapsθ₄ hLoop₄

    let π : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ) := {
      toFun := fun z j =>
        z j.castSucc + z v_new * ((if j = b₀ then (1 / 2 : ℝ) else 0) +
                                  (if j = b₁ then (1 / 2 : ℝ) else 0))
      map_add' := fun z₁ z₂ => by
        ext j
        simp only [Pi.add_apply]
        ring
      map_smul' := fun r z => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
    }
    have hπ_sum : ∀ z : Fin (N + 1) → ℝ, ∑ j : Fin N, π z j = ∑ u : Fin (N + 1), z u := by
      intro z
      have hmul_sum : ∑ j : Fin N,
          z v_new * ((if j = b₀ then (1 / 2 : ℝ) else 0) + (if j = b₁ then (1 / 2 : ℝ) else 0)) =
          z v_new := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      change ∑ j : Fin N, (z j.castSucc +
        z v_new * ((if j = b₀ then (1 / 2 : ℝ) else 0) + (if j = b₁ then (1 / 2 : ℝ) else 0))) = _
      rw [Finset.sum_add_distrib, hmul_sum]
      exact (Fin.sum_univ_castSucc z).symm
    have hπ_nonneg : ∀ {z : Fin (N + 1) → ℝ}, (∀ u : Fin (N + 1), 0 ≤ z u) →
        ∀ j : Fin N, 0 ≤ π z j := by
      intro z hz j
      change 0 ≤ z j.castSucc + z v_new * ((if j = b₀ then (1 / 2 : ℝ) else 0) +
        (if j = b₁ then (1 / 2 : ℝ) else 0))
      refine add_nonneg (hz j.castSucc) (mul_nonneg (hz v_new) (add_nonneg ?_ ?_))
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num

    have hπ_tri_maps : ∀ F ∈ tris₄, ∃ f ∈ tris,
        π '' (simplexCarrier (N + 1) F) ⊆ simplexCarrier N f := by
      intro F hF
      simp only [tris₄, List.mem_cons, List.mem_map] at hF
      rcases hF with rfl | rfl | ⟨f, hf_er, rfl⟩
      · refine ⟨τ₀, hτ₀_mem, ?_⟩
        rintro y ⟨z, hz, rfl⟩
        refine ⟨hπ_nonneg hz.1, by rw [hπ_sum, hz.2.1], ?_⟩
        intro j hj
        rw [hτ₀_eq] at hj
        have hj0 : j ≠ b₀ := fun h => hj (by simp [h])
        have hj1 : j ≠ b₁ := fun h => hj (by simp [h])
        have hjw : j ≠ w := fun h => hj (by simp [h])
        have hj_notL : ι j ∉ τ_L := by
          simp [τ_L, b₀', w', hι_ne_new j,
            show ι j ≠ ι b₀ from fun h => hj0 (hι_inj h),
            show ι j ≠ ι w from fun h => hjw (hι_inj h)]
        change z (ι j) + z v_new * ((if j = b₀ then (1 / 2 : ℝ) else 0) +
          (if j = b₁ then (1 / 2 : ℝ) else 0)) = 0
        simp [hz.2.2 (ι j) hj_notL, hj0, hj1]
      · refine ⟨τ₀, hτ₀_mem, ?_⟩
        rintro y ⟨z, hz, rfl⟩
        refine ⟨hπ_nonneg hz.1, by rw [hπ_sum, hz.2.1], ?_⟩
        intro j hj
        rw [hτ₀_eq] at hj
        have hj0 : j ≠ b₀ := fun h => hj (by simp [h])
        have hj1 : j ≠ b₁ := fun h => hj (by simp [h])
        have hjw : j ≠ w := fun h => hj (by simp [h])
        have hj_notR : ι j ∉ τ_R := by
          simp [τ_R, b₁', w', hι_ne_new j,
            show ι j ≠ ι b₁ from fun h => hj1 (hι_inj h),
            show ι j ≠ ι w from fun h => hjw (hι_inj h)]
        change z (ι j) + z v_new * ((if j = b₀ then (1 / 2 : ℝ) else 0) +
          (if j = b₁ then (1 / 2 : ℝ) else 0)) = 0
        simp [hz.2.2 (ι j) hj_notR, hj0, hj1]
      · refine ⟨f, List.mem_of_mem_erase hf_er, ?_⟩
        rintro y ⟨z, hz, rfl⟩
        refine ⟨hπ_nonneg hz.1, by rw [hπ_sum, hz.2.1], ?_⟩
        intro j hj
        have hz_new : z v_new = 0 := hz.2.2 v_new (hNewNotImg f)
        have hj_not : ι j ∉ f.image ι := fun hm => hj ((hMemImgIff f j).mp hm)
        change z (ι j) + z v_new * ((if j = b₀ then (1 / 2 : ℝ) else 0) +
          (if j = b₁ then (1 / 2 : ℝ) else 0)) = 0
        rw [hz_new, zero_mul, add_zero]
        exact hz.2.2 (ι j) hj_not

    have hπ_surj : surf2Carrier N tris ⊆ π '' (surf2Carrier (N + 1) tris₄) := by
      rintro y ⟨f, hf, hy_f⟩
      by_cases hf0 : f = τ₀
      · rw [hf0] at hy_f
        have hf_sum : ∑ j ∈ τ₀, y j = 1 := by
          rw [← hy_f.2.1]
          exact Finset.sum_subset (Finset.subset_univ τ₀) (fun j _ hj => hy_f.2.2 j hj)
        have hb0_not : b₀ ∉ ({b₁, w} : Finset (Fin N)) := by simp [hb01, hw_ne0.symm]
        have hb1_not : b₁ ∉ ({w} : Finset (Fin N)) := by simp [hw_ne1.symm]
        have hy_sum3 : y b₀ + y b₁ + y w = 1 := by
          rw [hτ₀_eq, Finset.sum_insert hb0_not, Finset.sum_insert hb1_not,
              Finset.sum_singleton] at hf_sum
          linarith
        rcases le_total (y b₁) (y b₀) with hle | hge
        · let z : Fin (N + 1) → ℝ :=
            (y b₀ - y b₁) • stdSimplexVert (N + 1) b₀' +
            (2 * y b₁) • stdSimplexVert (N + 1) v_new +
            (y w) • stdSimplexVert (N + 1) w'
          have hz_L : z ∈ simplexCarrier (N + 1) τ_L := by
            refine ⟨?_, ?_, ?_⟩
            · intro u
              simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert]
              refine add_nonneg (add_nonneg ?_ ?_) ?_
              · split_ifs <;> linarith [hy_f.1 b₁]
              · split_ifs <;> linarith [hy_f.1 b₁]
              · split_ifs <;> linarith [hy_f.1 w]
            · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert, mul_ite,
                mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte]
              linarith
            · intro u hu
              have hu0 : u ≠ b₀' := fun h => hu (by simp [τ_L, h])
              have hun : u ≠ v_new := fun h => hu (by simp [τ_L, h])
              have huw : u ≠ w' := fun h => hu (by simp [τ_L, h])
              simp [z, stdSimplexVert, hu0, hun, huw]
          refine ⟨z, ⟨τ_L, by simp [tris₄], hz_L⟩, ?_⟩
          ext j
          change z (ι j) + z v_new * ((if j = b₀ then (1 / 2 : ℝ) else 0) +
            (if j = b₁ then (1 / 2 : ℝ) else 0)) = y j
          have hzv : z v_new = 2 * y b₁ := by
            simp [z, stdSimplexVert, hb0_new.symm, hw_new.symm]
          rw [hzv]
          by_cases hj0 : j = b₀
          · rw [hj0]
            have hzj : z b₀' = y b₀ - y b₁ := by
              simp [z, stdSimplexVert, hb0_new, hbw0'.symm]
            simp [b₀', hzj, hb01]
            ring
          · by_cases hj1 : j = b₁
            · rw [hj1]
              have hzj : z b₁' = 0 := by
                simp [z, stdSimplexVert, hb01'.symm, hb1_new, hbw1'.symm]
              simp [b₁', hzj, hb01.symm]
              ring
            · by_cases hjw : j = w
              · rw [hjw]
                have hzj : z w' = y w := by
                  simp [z, stdSimplexVert, hbw0', hw_new]
                simp [w', hzj, hw_ne0, hw_ne1]
              · have hj_not0 : j ∉ τ₀ := by
                  rw [hτ₀_eq]; simp [hj0, hj1, hjw]
                have hzj : z (ι j) = 0 := by
                  simp [z, stdSimplexVert, hι_ne_new j,
                    show ι j ≠ b₀' from fun h => hj0 (hι_inj h),
                    show ι j ≠ w' from fun h => hjw (hι_inj h)]
                simp [hzj, hj0, hj1, hy_f.2.2 j hj_not0]
        · let z : Fin (N + 1) → ℝ :=
            (2 * y b₀) • stdSimplexVert (N + 1) v_new +
            (y b₁ - y b₀) • stdSimplexVert (N + 1) b₁' +
            (y w) • stdSimplexVert (N + 1) w'
          have hz_R : z ∈ simplexCarrier (N + 1) τ_R := by
            refine ⟨?_, ?_, ?_⟩
            · intro u
              simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert]
              refine add_nonneg (add_nonneg ?_ ?_) ?_
              · split_ifs <;> linarith [hy_f.1 b₀]
              · split_ifs <;> linarith [hy_f.1 b₀]
              · split_ifs <;> linarith [hy_f.1 w]
            · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert, mul_ite,
                mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                ↓reduceIte]
              linarith
            · intro u hu
              have hun : u ≠ v_new := fun h => hu (by simp [τ_R, h])
              have hu1 : u ≠ b₁' := fun h => hu (by simp [τ_R, h])
              have huw : u ≠ w' := fun h => hu (by simp [τ_R, h])
              simp [z, stdSimplexVert, hun, hu1, huw]
          refine ⟨z, ⟨τ_R, by simp [tris₄], hz_R⟩, ?_⟩
          ext j
          change z (ι j) + z v_new * ((if j = b₀ then (1 / 2 : ℝ) else 0) +
            (if j = b₁ then (1 / 2 : ℝ) else 0)) = y j
          have hzv : z v_new = 2 * y b₀ := by
            simp [z, stdSimplexVert, hb1_new.symm, hw_new.symm]
          rw [hzv]
          by_cases hj0 : j = b₀
          · rw [hj0]
            have hzj : z b₀' = 0 := by
              simp [z, stdSimplexVert, hb0_new, hb01', hbw0'.symm]
            simp [b₀', hzj, hb01]
            ring
          · by_cases hj1 : j = b₁
            · rw [hj1]
              have hzj : z b₁' = y b₁ - y b₀ := by
                simp [z, stdSimplexVert, hb1_new, hbw1'.symm]
              simp [b₁', hzj, hb01.symm]
              ring
            · by_cases hjw : j = w
              · rw [hjw]
                have hzj : z w' = y w := by
                  simp [z, stdSimplexVert, hw_new, hbw1']
                simp [w', hzj, hw_ne0, hw_ne1]
              · have hj_not0 : j ∉ τ₀ := by
                  rw [hτ₀_eq]; simp [hj0, hj1, hjw]
                have hzj : z (ι j) = 0 := by
                  simp [z, stdSimplexVert, hι_ne_new j,
                    show ι j ≠ b₁' from fun h => hj1 (hι_inj h),
                    show ι j ≠ w' from fun h => hjw (hι_inj h)]
                simp [hzj, hj0, hj1, hy_f.2.2 j hj_not0]
      · let z : Fin (N + 1) → ℝ := Fin.lastCases 0 y
        have hz_f : z ∈ simplexCarrier (N + 1) (f.image ι) := by
          refine ⟨?_, ?_, ?_⟩
          · intro u
            refine Fin.lastCases (by simp [z]) (fun j => ?_) u
            simpa [z] using hy_f.1 j
          · rw [Fin.sum_univ_castSucc]
            simp [z, hy_f.2.1]
          · intro u
            refine Fin.lastCases (fun _ => by simp [z]) (fun j hu => ?_) u
            have hj_not : j ∉ f := fun hj => hu (Finset.mem_image_of_mem ι hj)
            simpa [z] using hy_f.2.2 j hj_not
        have hf_in4 : f.image ι ∈ tris₄ := by
          simp only [tris₄, List.mem_cons, List.mem_map]
          exact Or.inr (Or.inr ⟨f, (List.mem_erase_of_ne hf0).mpr hf, rfl⟩)
        refine ⟨z, ⟨f.image ι, hf_in4, hz_f⟩, ?_⟩
        ext j
        change z j.castSucc + z v_new * ((if j = b₀ then (1 / 2 : ℝ) else 0) +
          (if j = b₁ then (1 / 2 : ℝ) else 0)) = y j
        simp [z, v_new]

    have hπ_img : π '' (surf2Carrier (N + 1) tris₄) = surf2Carrier N tris := by
      refine Set.Subset.antisymm ?_ hπ_surj
      rintro y ⟨z, ⟨F, hF, hzF⟩, rfl⟩
      obtain ⟨f, hf, hsub⟩ := hπ_tri_maps F hF
      exact ⟨f, hf, hsub (Set.mem_image_of_mem π hzF)⟩

    have hπ_inj : Set.InjOn π (surf2Carrier (N + 1) tris₄) := by
      have hInLR_of_pos : ∀ {z : Fin (N + 1) → ℝ}, z ∈ surf2Carrier (N + 1) tris₄ →
          0 < π z b₀ → 0 < π z b₁ →
          (z ∈ simplexCarrier (N + 1) τ_L ∨ z ∈ simplexCarrier (N + 1) τ_R) := by
        rintro z ⟨F, hF, hzF⟩ hy0 hy1
        simp only [tris₄, List.mem_cons, List.mem_map] at hF
        rcases hF with rfl | rfl | ⟨f, hf_er, rfl⟩
        · exact Or.inl hzF
        · exact Or.inr hzF
        · exfalso
          have hz_new : z v_new = 0 := hzF.2.2 v_new (hNewNotImg f)
          have hzb0 : 0 < z b₀' := by
            have : π z b₀ = z b₀' := by
              change z b₀.castSucc + z v_new * _ = z b₀'
              rw [hz_new, zero_mul, add_zero]
            linarith
          have hzb1 : 0 < z b₁' := by
            have : π z b₁ = z b₁' := by
              change z b₁.castSucc + z v_new * _ = z b₁'
              rw [hz_new, zero_mul, add_zero]
            linarith
          have hb0_f : b₀ ∈ f := by
            by_contra hnot
            have h0 : z b₀' = 0 := hzF.2.2 b₀' (fun hm => hnot ((hMemImgIff f b₀).mp hm))
            linarith
          have hb1_f : b₁ ∈ f := by
            by_contra hnot
            have h0 : z b₁' = 0 := hzF.2.2 b₁' (fun hm => hnot ((hMemImgIff f b₁).mp hm))
            linarith
          exact hEraseNo01 f hf_er (by
            intro x hx
            simp only [e₀₁, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
      have hUniqueLR : ∀ {z : Fin (N + 1) → ℝ},
          (z ∈ simplexCarrier (N + 1) τ_L ∨ z ∈ simplexCarrier (N + 1) τ_R) →
          z b₀' = max 0 (π z b₀ - π z b₁) ∧
          z b₁' = max 0 (π z b₁ - π z b₀) ∧
          z v_new = 2 * min (π z b₀) (π z b₁) ∧
          z w' = π z w ∧
          (∀ u : Fin (N + 1), u ≠ b₀' → u ≠ b₁' → u ≠ v_new → u ≠ w' → z u = 0) := by
        intro z hzLR
        have hy0_eq : π z b₀ = z b₀' + (1 / 2 : ℝ) * z v_new := by
          change z b₀.castSucc + z v_new * ((if b₀ = b₀ then (1 / 2 : ℝ) else 0) +
            (if b₀ = b₁ then (1 / 2 : ℝ) else 0)) = _
          simp [b₀', hb01]; ring
        have hy1_eq : π z b₁ = z b₁' + (1 / 2 : ℝ) * z v_new := by
          change z b₁.castSucc + z v_new * ((if b₁ = b₀ then (1 / 2 : ℝ) else 0) +
            (if b₁ = b₁ then (1 / 2 : ℝ) else 0)) = _
          simp [b₁', hb01.symm]; ring
        have hyw_eq : π z w = z w' := by
          change z w.castSucc + z v_new * ((if w = b₀ then (1 / 2 : ℝ) else 0) +
            (if w = b₁ then (1 / 2 : ℝ) else 0)) = _
          simp [w', hw_ne0, hw_ne1]
          rfl
        rcases hzLR with hzL | hzR
        · have hzb1 : z b₁' = 0 := hzL.2.2 b₁' (by simp [τ_L, hb01'.symm, hb1_new, hbw1'.symm])
          have hzb0_ge : 0 ≤ z b₀' := hzL.1 b₀'
          have hdiff : π z b₀ - π z b₁ = z b₀' := by linarith
          have hle : π z b₁ ≤ π z b₀ := by linarith
          refine ⟨?_, ?_, ?_, hyw_eq.symm, ?_⟩
          · rw [hdiff, max_eq_right hzb0_ge]
          · rw [hzb1, max_eq_left (by linarith)]
          · rw [min_eq_right hle]; linarith
          · intro u hu0 _ hun huw
            exact hzL.2.2 u (by simp [τ_L, hu0, hun, huw])
        · have hzb0 : z b₀' = 0 := hzR.2.2 b₀' (by simp [τ_R, hb0_new, hb01', hbw0'.symm])
          have hzb1_ge : 0 ≤ z b₁' := hzR.1 b₁'
          have hdiff : π z b₁ - π z b₀ = z b₁' := by linarith
          have hle : π z b₀ ≤ π z b₁ := by linarith
          refine ⟨?_, ?_, ?_, hyw_eq.symm, ?_⟩
          · rw [hzb0, max_eq_left (by linarith)]
          · rw [hdiff, max_eq_right hzb1_ge]
          · rw [min_eq_left hle]; linarith
          · intro u _ hu1 hun huw
            exact hzR.2.2 u (by simp [τ_R, hun, hu1, huw])
      intro z₁ hz₁ z₂ hz₂ hEq
      rcases hz₁ with ⟨F₁, hF₁, hzF₁⟩
      rcases hz₂ with ⟨F₂, hF₂, hzF₂⟩
      have hz₁_car : z₁ ∈ surf2Carrier (N + 1) tris₄ := ⟨F₁, hF₁, hzF₁⟩
      have hz₂_car : z₂ ∈ surf2Carrier (N + 1) tris₄ := ⟨F₂, hF₂, hzF₂⟩
      by_cases hv0 : z₁ v_new = 0 ∧ z₂ v_new = 0
      · ext u
        refine Fin.lastCases ?_ (fun j => ?_) u
        · exact hv0.1.trans hv0.2.symm
        · have hj_eq := congrFun hEq j
          change z₁ j.castSucc + z₁ v_new * _ = z₂ j.castSucc + z₂ v_new * _ at hj_eq
          simp only [hv0.1, hv0.2, zero_mul, add_zero] at hj_eq
          exact hj_eq
      · have hpos_new : 0 < z₁ v_new ∨ 0 < z₂ v_new := by
          have hge1 := hzF₁.1 v_new
          have hge2 := hzF₂.1 v_new
          by_cases h1 : z₁ v_new = 0
          · right
            have h2 : z₂ v_new ≠ 0 := fun h2 => hv0 ⟨h1, h2⟩
            exact lt_of_le_of_ne hge2 (Ne.symm h2)
          · left
            exact lt_of_le_of_ne hge1 (Ne.symm h1)
        have hpos01 : 0 < π z₁ b₀ ∧ 0 < π z₁ b₁ := by
          rcases hpos_new with hp1 | hp2
          · have h0 : π z₁ b₀ = z₁ b₀' + (1 / 2 : ℝ) * z₁ v_new := by
              change z₁ b₀.castSucc + z₁ v_new * ((if b₀ = b₀ then (1 / 2 : ℝ) else 0) +
                (if b₀ = b₁ then (1 / 2 : ℝ) else 0)) = _
              simp [b₀', hb01]; ring
            have h1 : π z₁ b₁ = z₁ b₁' + (1 / 2 : ℝ) * z₁ v_new := by
              change z₁ b₁.castSucc + z₁ v_new * ((if b₁ = b₀ then (1 / 2 : ℝ) else 0) +
                (if b₁ = b₁ then (1 / 2 : ℝ) else 0)) = _
              simp [b₁', hb01.symm]; ring
            exact ⟨by linarith [hzF₁.1 b₀'], by linarith [hzF₁.1 b₁']⟩
          · rw [hEq]
            have h0 : π z₂ b₀ = z₂ b₀' + (1 / 2 : ℝ) * z₂ v_new := by
              change z₂ b₀.castSucc + z₂ v_new * ((if b₀ = b₀ then (1 / 2 : ℝ) else 0) +
                (if b₀ = b₁ then (1 / 2 : ℝ) else 0)) = _
              simp [b₀', hb01]; ring
            have h1 : π z₂ b₁ = z₂ b₁' + (1 / 2 : ℝ) * z₂ v_new := by
              change z₂ b₁.castSucc + z₂ v_new * ((if b₁ = b₀ then (1 / 2 : ℝ) else 0) +
                (if b₁ = b₁ then (1 / 2 : ℝ) else 0)) = _
              simp [b₁', hb01.symm]; ring
            exact ⟨by linarith [hzF₂.1 b₀'], by linarith [hzF₂.1 b₁']⟩
        have hLR1 := hInLR_of_pos hz₁_car hpos01.1 hpos01.2
        have hLR2 := hInLR_of_pos hz₂_car (hEq ▸ hpos01.1) (hEq ▸ hpos01.2)
        obtain ⟨h1_0, h1_1, h1_n, h1_w, h1_o⟩ := hUniqueLR hLR1
        obtain ⟨h2_0, h2_1, h2_n, h2_w, h2_o⟩ := hUniqueLR hLR2
        ext u
        by_cases hu0 : u = b₀'
        · rw [hu0, h1_0, h2_0, hEq]
        · by_cases hu1 : u = b₁'
          · rw [hu1, h1_1, h2_1, hEq]
          · by_cases hun : u = v_new
            · rw [hun, h1_n, h2_n, hEq]
            · by_cases huw : u = w'
              · rw [huw, h1_w, h2_w, hEq]
              · rw [h1_o u hu0 hu1 hun huw, h2_o u hu0 hu1 hun huw]

    have hBdrySubCar4 : surf2BdryCarrier (N + 1) tris₄ ⊆ surf2Carrier (N + 1) tris₄ := by
      rintro z ⟨E, hE_bdry, hzE⟩
      have hE_edge : E ∈ surf2Edges (N + 1) tris₄ := (Finset.mem_filter.mp hE_bdry).1
      obtain ⟨_, F, hF, hsub⟩ := (Finset.mem_filter.mp hE_edge).2
      exact ⟨F, hF, hzE.1, hzE.2.1, fun u huF => hzE.2.2 u (fun huE => huF (hsub huE))⟩

    have hπ_bdry_iff : ∀ z ∈ surf2Carrier (N + 1) tris₄,
        π z ∈ surf2BdryCarrier N tris ↔ z ∈ surf2BdryCarrier (N + 1) tris₄ := by
      intro z hz_car
      constructor
      · intro hy_bdry
        rcases hy_bdry with ⟨e, he_bdry, hy_e⟩
        rw [hBdryOrig] at he_bdry
        simp only [Finset.mem_insert, Finset.mem_singleton] at he_bdry
        have hPreBdry : ∃ z_b ∈ surf2BdryCarrier (N + 1) tris₄, π z_b = π z := by
          rcases he_bdry with he_eq | he_eq | he_eq
          · rw [he_eq] at hy_e
            have he_sum : ∑ j ∈ e₀₁, π z j = 1 := by
              rw [← hy_e.2.1]
              exact Finset.sum_subset (Finset.subset_univ e₀₁) (fun j _ hj => hy_e.2.2 j hj)
            have hy01_sum : π z b₀ + π z b₁ = 1 := by
              dsimp only [e₀₁] at he_sum
              rw [Finset.sum_pair hb01] at he_sum
              exact he_sum
            rcases le_total (π z b₁) (π z b₀) with hle | hge
            · let z_b : Fin (N + 1) → ℝ :=
                (π z b₀ - π z b₁) • stdSimplexVert (N + 1) b₀' +
                (2 * π z b₁) • stdSimplexVert (N + 1) v_new
              have hzb_bdry : z_b ∈ surf2BdryCarrier (N + 1) tris₄ := by
                refine ⟨{b₀', v_new}, by rw [hBdry4_eq]; simp, ?_, ?_, ?_⟩
                · intro u
                  simp only [z_b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert]
                  refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith [hy_e.1 b₁]
                · simp only [z_b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert, mul_ite,
                    mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                    ↓reduceIte]
                  linarith
                · intro u hu
                  have hu0 : u ≠ b₀' := fun h => hu (by simp [h])
                  have hun : u ≠ v_new := fun h => hu (by simp [h])
                  simp [z_b, stdSimplexVert, hu0, hun]
              refine ⟨z_b, hzb_bdry, ?_⟩
              ext j
              change z_b (ι j) + z_b v_new * ((if j = b₀ then (1 / 2 : ℝ) else 0) +
                (if j = b₁ then (1 / 2 : ℝ) else 0)) = π z j
              have hzb_v : z_b v_new = 2 * π z b₁ := by simp [z_b, stdSimplexVert, hb0_new.symm]
              rw [hzb_v]
              by_cases hj0 : j = b₀
              · rw [hj0]
                have hzb_0 : z_b b₀' = π z b₀ - π z b₁ := by simp [z_b, stdSimplexVert, hb0_new]
                simp [b₀', hzb_0, hb01]; ring
              · by_cases hj1 : j = b₁
                · rw [hj1]
                  have hzb_1 : z_b b₁' = 0 := by simp [z_b, stdSimplexVert, hb01'.symm, hb1_new]
                  simp [b₁', hzb_1, hb01.symm]; ring
                · have hj_not : j ∉ e₀₁ := by simp [e₀₁, hj0, hj1]
                  have hzb_j : z_b (ι j) = 0 := by
                    simp [z_b, stdSimplexVert, hι_ne_new j,
                      show ι j ≠ b₀' from fun h => hj0 (hι_inj h)]
                  simp [hzb_j, hj0, hj1, hy_e.2.2 j hj_not]
            · let z_b : Fin (N + 1) → ℝ :=
                (2 * π z b₀) • stdSimplexVert (N + 1) v_new +
                (π z b₁ - π z b₀) • stdSimplexVert (N + 1) b₁'
              have hzb_bdry : z_b ∈ surf2BdryCarrier (N + 1) tris₄ := by
                refine ⟨{v_new, b₁'}, by rw [hBdry4_eq]; simp, ?_, ?_, ?_⟩
                · intro u
                  simp only [z_b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert]
                  refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith [hy_e.1 b₀]
                · simp only [z_b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert, mul_ite,
                    mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                    ↓reduceIte]
                  linarith
                · intro u hu
                  have hun : u ≠ v_new := fun h => hu (by simp [h])
                  have hu1 : u ≠ b₁' := fun h => hu (by simp [h])
                  simp [z_b, stdSimplexVert, hun, hu1]
              refine ⟨z_b, hzb_bdry, ?_⟩
              ext j
              change z_b (ι j) + z_b v_new * ((if j = b₀ then (1 / 2 : ℝ) else 0) +
                (if j = b₁ then (1 / 2 : ℝ) else 0)) = π z j
              have hzb_v : z_b v_new = 2 * π z b₀ := by simp [z_b, stdSimplexVert, hb1_new.symm]
              rw [hzb_v]
              by_cases hj0 : j = b₀
              · rw [hj0]
                have hzb_0 : z_b b₀' = 0 := by simp [z_b, stdSimplexVert, hb0_new, hb01']
                simp [b₀', hzb_0, hb01]; ring
              · by_cases hj1 : j = b₁
                · rw [hj1]
                  have hzb_1 : z_b b₁' = π z b₁ - π z b₀ := by simp [z_b, stdSimplexVert, hb1_new]
                  simp [b₁', hzb_1, hb01.symm]; ring
                · have hj_not : j ∉ e₀₁ := by simp [e₀₁, hj0, hj1]
                  have hzb_j : z_b (ι j) = 0 := by
                    simp [z_b, stdSimplexVert, hι_ne_new j,
                      show ι j ≠ b₁' from fun h => hj1 (hι_inj h)]
                  simp [hzb_j, hj0, hj1, hy_e.2.2 j hj_not]
          · rw [he_eq] at hy_e
            let z_b : Fin (N + 1) → ℝ := Fin.lastCases 0 (π z)
            refine ⟨z_b, ⟨{b₁', b₂'}, by rw [hBdry4_eq]; simp, ?_, ?_, ?_⟩, ?_⟩
            · intro u; refine Fin.lastCases (by simp [z_b]) (fun j => ?_) u; simpa [z_b] using hy_e.1 j
            · rw [Fin.sum_univ_castSucc]; simp [z_b, hy_e.2.1]
            · intro u
              refine Fin.lastCases (fun _ => by simp [z_b]) (fun j hu => ?_) u
              have hj_not : j ∉ e₁₂ := by
                intro hj
                apply hu
                simp only [e₁₂, Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with hj1 | hj2
                · rw [hj1]; simp [b₁', ι]
                · rw [hj2]; simp [b₂', ι]
              simpa [z_b] using hy_e.2.2 j hj_not
            · ext j
              change z_b j.castSucc + z_b v_new * _ = π z j
              simp [z_b, v_new]
          · rw [he_eq] at hy_e
            let z_b : Fin (N + 1) → ℝ := Fin.lastCases 0 (π z)
            refine ⟨z_b, ⟨{b₂', b₀'}, by rw [hBdry4_eq]; simp, ?_, ?_, ?_⟩, ?_⟩
            · intro u; refine Fin.lastCases (by simp [z_b]) (fun j => ?_) u; simpa [z_b] using hy_e.1 j
            · rw [Fin.sum_univ_castSucc]; simp [z_b, hy_e.2.1]
            · intro u
              refine Fin.lastCases (fun _ => by simp [z_b]) (fun j hu => ?_) u
              have hj_not : j ∉ e₂₀ := by
                intro hj
                apply hu
                simp only [e₂₀, Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with hj2 | hj0
                · rw [hj2]; simp [b₂', ι]
                · rw [hj0]; simp [b₀', ι]
              simpa [z_b] using hy_e.2.2 j hj_not
            · ext j
              change z_b j.castSucc + z_b v_new * _ = π z j
              simp [z_b, v_new]
        obtain ⟨z_b, hzb_bdry, hzb_eq⟩ := hPreBdry
        have hzeq : z_b = z := hπ_inj (hBdrySubCar4 hzb_bdry) hz_car hzb_eq
        rwa [← hzeq]
      · rintro ⟨E, hE_bdry, hzE⟩
        rw [hBdry4_eq] at hE_bdry
        simp only [Finset.mem_insert, Finset.mem_singleton] at hE_bdry
        rcases hE_bdry with rfl | rfl | rfl | rfl
        · refine ⟨e₀₁, he01_bdry, hπ_nonneg hzE.1, by rw [hπ_sum, hzE.2.1], ?_⟩
          intro j hj
          have hj0 : j ≠ b₀ := fun h => hj (by simp [e₀₁, h])
          have hj1 : j ≠ b₁ := fun h => hj (by simp [e₀₁, h])
          have hj_not : ι j ∉ ({b₀', v_new} : Finset (Fin (N + 1))) := by
            simp [hι_ne_new j, show ι j ≠ b₀' from fun h => hj0 (hι_inj h)]
          change z (ι j) + z v_new * _ = 0
          simp [hzE.2.2 (ι j) hj_not, hj0, hj1]
        · refine ⟨e₀₁, he01_bdry, hπ_nonneg hzE.1, by rw [hπ_sum, hzE.2.1], ?_⟩
          intro j hj
          have hj0 : j ≠ b₀ := fun h => hj (by simp [e₀₁, h])
          have hj1 : j ≠ b₁ := fun h => hj (by simp [e₀₁, h])
          have hj_not : ι j ∉ ({v_new, b₁'} : Finset (Fin (N + 1))) := by
            simp [hι_ne_new j, show ι j ≠ b₁' from fun h => hj1 (hι_inj h)]
          change z (ι j) + z v_new * _ = 0
          simp [hzE.2.2 (ι j) hj_not, hj0, hj1]
        · refine ⟨e₁₂, he12_bdry, hπ_nonneg hzE.1, by rw [hπ_sum, hzE.2.1], ?_⟩
          intro j hj
          have hj1 : j ≠ b₁ := fun h => hj (by simp [e₁₂, h])
          have hj2 : j ≠ b₂ := fun h => hj (by simp [e₁₂, h])
          have hz_new : z v_new = 0 := hzE.2.2 v_new (by simp [hb1_new.symm, hb2_new.symm])
          have hj_not : ι j ∉ ({b₁', b₂'} : Finset (Fin (N + 1))) := by
            simp [show ι j ≠ b₁' from fun h => hj1 (hι_inj h),
                  show ι j ≠ b₂' from fun h => hj2 (hι_inj h)]
          change z (ι j) + z v_new * _ = 0
          rw [hz_new, zero_mul, add_zero]
          exact hzE.2.2 (ι j) hj_not
        · refine ⟨e₂₀, he20_bdry, hπ_nonneg hzE.1, by rw [hπ_sum, hzE.2.1], ?_⟩
          intro j hj
          have hj2 : j ≠ b₂ := fun h => hj (by simp [e₂₀, h])
          have hj0 : j ≠ b₀ := fun h => hj (by simp [e₂₀, h])
          have hz_new : z v_new = 0 := hzE.2.2 v_new (by simp [hb2_new.symm, hb0_new.symm])
          have hj_not : ι j ∉ ({b₂', b₀'} : Finset (Fin (N + 1))) := by
            simp [show ι j ≠ b₂' from fun h => hj2 (hι_inj h),
                  show ι j ≠ b₀' from fun h => hj0 (hι_inj h)]
          change z (ι j) + z v_new * _ = 0
          rw [hz_new, zero_mul, add_zero]
          exact hzE.2.2 (ι j) hj_not

    let ψ₃₄ : ℝ → ℝ := fun u => max ((2 / 3 : ℝ) * u) ((4 / 3 : ℝ) * u - 1 / 3)
    have hContψ : Continuous ψ₃₄ :=
      Continuous.max (continuous_const.mul continuous_id)
        ((continuous_const.mul continuous_id).sub continuous_const)
    have hψ_le12 : ∀ u : ℝ, u ≤ 1 / 2 → ψ₃₄ u = (2 / 3 : ℝ) * u := by
      intro u hu
      exact max_eq_left (by linarith)
    have hψ_ge12 : ∀ u : ℝ, 1 / 2 ≤ u → ψ₃₄ u = (4 / 3 : ℝ) * u - 1 / 3 := by
      intro u hu
      exact max_eq_right (by linarith)
    have hψ0 : ψ₃₄ 0 = 0 := by rw [hψ_le12 0 (by norm_num)]; ring
    have hψ1 : ψ₃₄ 1 = 1 := by rw [hψ_ge12 1 (by norm_num)]; ring
    have hMapsψ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ψ₃₄ u ∈ Set.Icc (0 : ℝ) 1 := by
      intro u ⟨hu0, hu1⟩
      rcases le_total u (1 / 2) with hle | hge
      · rw [hψ_le12 u hle]; exact ⟨by linarith, by linarith⟩
      · rw [hψ_ge12 u hge]; exact ⟨by linarith, by linarith⟩

    have hπ_std : ∀ x : Fin N, π (stdSimplexVert (N + 1) (ι x)) = stdSimplexVert N x := by
      intro x
      ext j
      change stdSimplexVert (N + 1) (ι x) (ι j) + stdSimplexVert (N + 1) (ι x) v_new * _ = _
      have hnew : stdSimplexVert (N + 1) (ι x) v_new = 0 := by
        simp [stdSimplexVert, (hι_ne_new x).symm]
      rw [hnew, zero_mul, add_zero]
      simp only [stdSimplexVert]
      by_cases h : j = x
      · rw [h]; simp
      · have hi : ι j ≠ ι x := fun heq => h (hι_inj heq)
        simp [h, hi]
    have hπ_new : π (stdSimplexVert (N + 1) v_new) =
        (1 / 2 : ℝ) • stdSimplexVert N b₀ + (1 / 2 : ℝ) • stdSimplexVert N b₁ := by
      ext j
      change stdSimplexVert (N + 1) v_new (ι j) + stdSimplexVert (N + 1) v_new v_new * _ = _
      simp [stdSimplexVert, hι_ne_new j]

    have hGenLoopPiece : ∀ {M_v : ℕ} (L : List (Fin M_v)) (hL_ne : L.length ≠ 0)
        (u : ℝ) (k : ℕ) (hk : k < L.length),
          0 ≤ u → u < 1 →
          (k : ℝ) ≤ (L.length : ℝ) * u → (L.length : ℝ) * u < (k : ℝ) + 1 →
          let α : ℝ := (L.length : ℝ) * u - (k : ℝ)
          polyCycleLoop L u =
            (1 - α) • stdSimplexVert M_v (L[k]'hk) +
            α • stdSimplexVert M_v (L[(k + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hL_ne))) := by
      intro M_v L hL_ne u k hk hu0 hu1 hlo hhi
      have hL_pos : 0 < L.length := Nat.pos_of_ne_zero hL_ne
      have hIdxL : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < L.length) (h₂ : k₂ < L.length),
          k₁ = k₂ → L[k₁]'h₁ = L[k₂]'h₂ := by rintro _ _ _ _ rfl; rfl
      have hfl_u : Int.floor u = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; exact hu0, by norm_num; exact hu1⟩
      let s : ℝ := (L.length : ℝ) * (u - (Int.floor u : ℝ))
      have hs_eq : s = (L.length : ℝ) * u := by dsimp only [s]; rw [hfl_u]; ring
      have hfl_s : Int.floor s = (k : ℤ) := by
        rw [hs_eq, Int.floor_eq_iff]
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      let k_s : ℕ := min (L.length - 1) (Int.floor s).toNat
      have hk_eq : k_s = k := by
        dsimp only [k_s]; rw [hfl_s, Int.toNat_natCast]; omega
      have hUnf : polyCycleLoop L u = fun j : Fin M_v =>
          (if j = L[k_s]'(by omega) then 1 - (s - (k_s : ℝ)) else 0) +
          (if j = L[(k_s + 1) % L.length]'(Nat.mod_lt _ hL_pos) then s - (k_s : ℝ) else 0) := by
        simp only [polyCycleLoop, hL_ne, ↓reduceDIte]
        rfl
      ext j
      rw [hUnf]
      dsimp only
      have hc0 : L[k_s]'(by omega) = L[k]'hk := hIdxL k_s k _ hk hk_eq
      have hc1 : L[(k_s + 1) % L.length]'(Nat.mod_lt _ hL_pos) =
          L[(k + 1) % L.length]'(Nat.mod_lt _ hL_pos) :=
        hIdxL ((k_s + 1) % L.length) ((k + 1) % L.length) _ _ (by rw [hk_eq])
      rw [hc0, hc1, hs_eq, hk_eq]
      simp [stdSimplexVert]

    have hCyc4_len : cyc₄.length = 4 := rfl
    have hCyc4_ne : cyc₄.length ≠ 0 := by simp [cyc₄]
    have hCyc3_ne : cyc.length ≠ 0 := by omega
    have hCyc4_cast : (cyc₄.length : ℝ) = 4 := by norm_num [hCyc4_len]
    have hCyc3_cast : (cyc.length : ℝ) = 3 := by exact_mod_cast h3
    have hc4_0 : ∀ h, cyc₄[0]'h = ι b₀ := fun _ => rfl
    have hc4_1 : ∀ h, cyc₄[1]'h = v_new := fun _ => rfl
    have hc4_2 : ∀ h, cyc₄[2]'h = ι b₁ := fun _ => rfl
    have hc4_3 : ∀ h, cyc₄[3]'h = ι b₂ := fun _ => rfl
    have hc4_n0 : ∀ h, cyc₄[(0 + 1) % cyc₄.length]'h = v_new := fun _ => rfl
    have hc4_n1 : ∀ h, cyc₄[(1 + 1) % cyc₄.length]'h = ι b₁ := fun _ => rfl
    have hc4_n2 : ∀ h, cyc₄[(2 + 1) % cyc₄.length]'h = ι b₂ := fun _ => rfl
    have hc4_n3 : ∀ h, cyc₄[(3 + 1) % cyc₄.length]'h = ι b₀ := fun _ => by simp [cyc₄, b₀']

    have hLoopSync : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        π (polyCycleLoop cyc₄ u) = polyCycleLoop cyc (ψ₃₄ u) := by
      intro u ⟨hu0, hu1⟩
      rcases lt_or_eq_of_le hu1 with hu_lt1 | rfl
      · by_cases h14 : u < 1 / 4
        · rw [hGenLoopPiece cyc₄ hCyc4_ne u 0 (by simp [cyc₄]) hu0 hu_lt1
                (by rw [hCyc4_cast]; norm_num; linarith) (by rw [hCyc4_cast]; norm_num; linarith)]
          rw [hc4_0, hc4_n0, hCyc4_cast, map_add, map_smul, map_smul, hπ_std b₀, hπ_new]
          rw [hψ_le12 u (by linarith)]
          rw [hGenLoopPiece cyc hCyc3_ne ((2 / 3 : ℝ) * u) 0 (by omega) (by linarith) (by linarith)
                (by rw [hCyc3_cast]; norm_num; linarith) (by rw [hCyc3_cast]; norm_num; linarith)]
          have hm01 : (0 + 1) % cyc.length = 1 := by rw [hModCyc]
          rw [hIdxCyc _ 1 _ (by omega) hm01, hCyc3_cast]
          ext j
          simp only [b₀, b₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring
        · by_cases h12 : u < 1 / 2
          · have hu_ge14 : 1 / 4 ≤ u := not_lt.mp h14
            rw [hGenLoopPiece cyc₄ hCyc4_ne u 1 (by simp [cyc₄]) hu0 hu_lt1
                  (by rw [hCyc4_cast]; norm_num; linarith) (by rw [hCyc4_cast]; norm_num; linarith)]
            rw [hc4_1, hc4_n1, hCyc4_cast, map_add, map_smul, map_smul, hπ_new, hπ_std b₁]
            rw [hψ_le12 u (by linarith)]
            rw [hGenLoopPiece cyc hCyc3_ne ((2 / 3 : ℝ) * u) 0 (by omega) (by linarith) (by linarith)
                  (by rw [hCyc3_cast]; norm_num; linarith) (by rw [hCyc3_cast]; norm_num; linarith)]
            have hm01 : (0 + 1) % cyc.length = 1 := by rw [hModCyc]
            rw [hIdxCyc _ 1 _ (by omega) hm01, hCyc3_cast]
            ext j
            simp only [b₀, b₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            push_cast
            ring
          · by_cases h34 : u < 3 / 4
            · have hu_ge12 : 1 / 2 ≤ u := not_lt.mp h12
              rw [hGenLoopPiece cyc₄ hCyc4_ne u 2 (by simp [cyc₄]) hu0 hu_lt1
                    (by rw [hCyc4_cast]; norm_num; linarith) (by rw [hCyc4_cast]; norm_num; linarith)]
              rw [hc4_2, hc4_n2, hCyc4_cast, map_add, map_smul, map_smul, hπ_std b₁, hπ_std b₂]
              rw [hψ_ge12 u hu_ge12]
              rw [hGenLoopPiece cyc hCyc3_ne ((4 / 3 : ℝ) * u - 1 / 3) 1 (by omega)
                    (by linarith) (by linarith)
                    (by rw [hCyc3_cast]; norm_num; linarith) (by rw [hCyc3_cast]; norm_num; linarith)]
              have hm12 : (1 + 1) % cyc.length = 2 := by rw [hModCyc]
              rw [hIdxCyc _ 2 _ (by omega) hm12, hCyc3_cast]
              ext j
              simp only [b₁, b₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              push_cast
              ring
            · have hu_ge34 : 3 / 4 ≤ u := not_lt.mp h34
              rw [hGenLoopPiece cyc₄ hCyc4_ne u 3 (by simp [cyc₄]) hu0 hu_lt1
                    (by rw [hCyc4_cast]; norm_num; linarith) (by rw [hCyc4_cast]; norm_num; linarith)]
              rw [hc4_3, hc4_n3, hCyc4_cast, map_add, map_smul, map_smul, hπ_std b₂, hπ_std b₀]
              rw [hψ_ge12 u (by linarith)]
              rw [hGenLoopPiece cyc hCyc3_ne ((4 / 3 : ℝ) * u - 1 / 3) 2 (by omega)
                    (by linarith) (by linarith)
                    (by rw [hCyc3_cast]; norm_num; linarith) (by rw [hCyc3_cast]; norm_num; linarith)]
              have hm20 : (2 + 1) % cyc.length = 0 := by rw [hModCyc]
              rw [hIdxCyc _ 0 _ (by omega) hm20, hCyc3_cast]
              ext j
              simp only [b₂, b₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              push_cast
              ring
      · rw [hψ1]
        have hL4_1 : polyCycleLoop cyc₄ 1 = stdSimplexVert (N + 1) b₀' := by
          ext u
          simp [polyCycleLoop, cyc₄, stdSimplexVert]
        have hL3_1 : polyCycleLoop cyc 1 = stdSimplexVert N b₀ := by
          ext j
          simp [polyCycleLoop, hCyc3_ne, b₀, stdSimplexVert]
        rw [hL4_1, hL3_1, hπ_std b₀]

    let Φ : ℝ × ℝ → (Fin N → ℝ) := fun p => π (Φ₄ p)
    let θ : ℝ → ℝ := fun t => ψ₃₄ (θ₄ t)
    have hΦ4_mem : ∀ p ∈ closedSquare2 1, Φ₄ p ∈ surf2Carrier (N + 1) tris₄ := by
      intro p hp; rw [← hImg₄]; exact Set.mem_image_of_mem Φ₄ hp
    refine ⟨Φ, θ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact π.continuous_of_finiteDimensional.comp_continuousOn hCont₄
    · intro p₁ hp₁ p₂ hp₂ hEq
      exact hInj₄ hp₁ hp₂ (hπ_inj (hΦ4_mem p₁ hp₁) (hΦ4_mem p₂ hp₂) hEq)
    · dsimp only [Φ]
      rw [← Set.image_image, hImg₄, hπ_img]
    · intro T hT
      obtain ⟨⟨A₄, hEq₄⟩, ⟨F, hF, hSubF⟩⟩ := hAff₄ T hT
      obtain ⟨f, hf, hSubf⟩ := hπ_tri_maps F hF
      refine ⟨⟨π.toAffineMap.comp A₄, ?_⟩, ⟨f, hf, ?_⟩⟩
      · intro p hp
        change π (Φ₄ p) = π (A₄ p)
        rw [hEq₄ hp]
      · rintro y ⟨p, hp, rfl⟩
        exact hSubf (Set.mem_image_of_mem π (hSubF (Set.mem_image_of_mem Φ₄ hp)))
    · intro p hp
      exact (hπ_bdry_iff (Φ₄ p) (hΦ4_mem p hp)).trans (hProp₄ p hp)
    · exact hContψ.comp_continuousOn hContθ₄
    · dsimp only [θ]; rw [hθ₄0, hψ0]
    · dsimp only [θ]; rw [hθ₄1, hψ1]
    · intro t ht; exact hMapsψ (θ₄ t) (hMapsθ₄ t ht)
    · intro t ht
      dsimp only [Φ, θ]
      rw [hLoop₄ t ht]
      exact hLoopSync (θ₄ t) (hMapsθ₄ t ht)


theorem comb_disk2_square_pl_param : CombDisk2SquareParamProp :=
by
  have hWind : WindingEngineSpec := w_ray_engine_and_triangle
  obtain ⟨hBase3, hSqGe4, hLift3To4⟩ := square_boundary_poly_and_perim_reparam hWind
  have hInd : ∀ k : ℕ, ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
      (Q : List (ℝ × ℝ)),
      tris.length = k →
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      IsWeakConvexCCW Q →
      Q.length = cyc.length →
      ∃ (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → (Fin N → ℝ)),
        ConvexDiskParamData N tris cyc Q pTris Φ := by
    intro k
    refine Nat.strongRecOn k ?_
    intro k ih N tris cyc Q hk hDisk hWalk hWeak hQLen
    have hTrisNe : tris ≠ [] := hDisk.1
    have hk_pos : 0 < k := by
      rw [← hk]
      exact List.length_pos_of_ne_nil hTrisNe
    obtain ⟨hDich1, hDich2⟩ := comb_disk2_shelling_dichotomy_and_peel N tris cyc hDisk hWalk
    by_cases hk1 : k = 1
    · have hTrisLen1 : tris.length = 1 := hk.trans hk1
      obtain ⟨h3, hTrisEq⟩ := hDich1 hTrisLen1
      exact hBase3 N tris cyc Q h3 hTrisEq hDisk hWalk hWeak (hQLen.trans h3)
    · have hk2 : 2 ≤ tris.length := by omega
      rcases hDich2 hk2 with ⟨i, f₀, w, hPeel⟩ | ⟨i₁, i₂, f₁, f₂, hne, hEar₁, hEar₂⟩
      · have hM_pos : 0 < cyc.length := Nat.zero_lt_of_lt i.isLt
        have hiQ : i.val < Q.length := by omega
        have hjQ : (i.val + 1) % cyc.length < Q.length := by
          rw [hQLen]
          exact Nat.mod_lt _ hM_pos
        obtain ⟨hWeak', hStep⟩ :=
          convex_poly_interior_apex_perturb_step hWind N tris cyc Q i f₀ w
            hDisk hWalk hWeak hQLen hPeel hiQ hjQ
        rcases hPeel with ⟨_, _, _, hEraseLen, hDisk', hWalk', _, _, _⟩
        have hLt : (tris.erase f₀).length < k := by omega
        let m_i : ℝ × ℝ :=
          ((1 / 2 : ℝ) • (Q[i.val]'hiQ) + (1 / 2 : ℝ) • (Q[(i.val + 1) % cyc.length]'hjQ))
        let Q' : List (ℝ × ℝ) := Q.take (i.val + 1) ++ [m_i] ++ Q.drop (i.val + 1)
        let cyc' : List (Fin N) := cyc.take (i.val + 1) ++ [w] ++ cyc.drop (i.val + 1)
        have hQLen' : Q'.length = cyc'.length := by
          simp only [Q', cyc', List.length_append, List.length_take, List.length_drop,
            List.length_singleton, hQLen]
        obtain ⟨pTris', Φ', hData'⟩ :=
          ih (tris.erase f₀).length hLt N (tris.erase f₀) cyc' Q' rfl hDisk' hWalk' hWeak' hQLen'
        exact hStep pTris' Φ' hData'
      · obtain ⟨i, f₀, hChoice, hWeak_sub, hStep⟩ :=
          convex_poly_ear_chop_and_median_step hWind N tris cyc Q i₁ i₂ f₁ f₂
            hDisk hWalk hWeak hQLen hne hEar₁ hEar₂
        have hEar : IsEarPeel N tris cyc i f₀ := by
          rcases hChoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hEar₁
          · exact hEar₂
        rcases hEar with ⟨_, _, _, _, _, hEraseLen, hDisk', hWalk', _, _, _⟩
        have hLt : (tris.erase f₀).length < k := by omega
        let Q_sub : List (ℝ × ℝ) := Q.take i.val ++ Q.drop (i.val + 1)
        let cyc_sub : List (Fin N) := cyc.take i.val ++ cyc.drop (i.val + 1)
        have hQLen_sub : Q_sub.length = cyc_sub.length := by
          simp only [Q_sub, cyc_sub, List.length_append, List.length_take, List.length_drop, hQLen]
        obtain ⟨pTris', Φ', hData'⟩ :=
          ih (tris.erase f₀).length hLt N (tris.erase f₀) cyc_sub Q_sub rfl
            hDisk' hWalk' hWeak_sub hQLen_sub
        exact hStep pTris' Φ' hData'
  have hSolveGe4 : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N)),
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      4 ≤ cyc.length →
      ∃ (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Φ : ℝ × ℝ → (Fin N → ℝ))
        (θ : ℝ → ℝ),
        IsSquareTri2 sqTris ∧
        ContinuousOn Φ (closedSquare2 1) ∧
        Set.InjOn Φ (closedSquare2 1) ∧
        Φ '' (closedSquare2 1) = surf2Carrier N tris ∧
        (∀ T ∈ sqTris,
          (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
          (∃ f ∈ tris, Φ '' (triHull2D T) ⊆ simplexCarrier N f)) ∧
        (∀ p ∈ closedSquare2 1, Φ p ∈ surf2BdryCarrier N tris ↔ max (|p.1|) (|p.2|) = 1) ∧
        ContinuousOn θ (Set.Icc (0 : ℝ) 1) ∧
        θ 0 = 0 ∧
        θ 1 = 1 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, θ t ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Φ (sqPerimParam 1 (8 * t)) = polyCycleLoop cyc (θ t)) := by
    intro N tris cyc hDisk hWalk hM4
    obtain ⟨hWeakSq, hLenSq, hFinishSq⟩ := hSqGe4 N tris cyc hM4
    obtain ⟨sqTris, Φ, hData⟩ :=
      hInd tris.length N tris cyc (squareBdryPoly cyc.length) rfl hDisk hWalk hWeakSq hLenSq
    obtain ⟨θ, hOut⟩ := hFinishSq sqTris Φ hData
    exact ⟨sqTris, Φ, θ, hOut⟩
  intro N tris cyc hDisk hWalk
  have hM3_le : 3 ≤ cyc.length := hWalk.1
  by_cases hM4 : 4 ≤ cyc.length
  · exact hSolveGe4 N tris cyc hDisk hWalk hM4
  · have hM3 : cyc.length = 3 := by omega
    obtain ⟨tris₄, cyc₄, hLen4, hDisk4, hWalk4, hLift⟩ :=
      hLift3To4 N tris cyc hDisk hWalk hM3
    obtain ⟨sqTris, Φ₄, θ₄, hSq, hCont₄, hInj₄, hImg₄, hAff₄, hProp₄,
        hContθ₄, hθ₄0, hθ₄1, hMapsθ₄, hLoop₄⟩ :=
      hSolveGe4 (N + 1) tris₄ cyc₄ hDisk4 hWalk4 (by omega)
    obtain ⟨Φ, θ, hCont, hInj, hImg, hAff, hProp, hContθ, hθ0, hθ1, hMapsθ, hLoop⟩ :=
      hLift sqTris Φ₄ θ₄ hSq hCont₄ hInj₄ hImg₄ hAff₄ hProp₄ hContθ₄ hθ₄0 hθ₄1 hMapsθ₄ hLoop₄
    exact ⟨sqTris, Φ, θ, hSq, hCont, hInj, hImg, hAff, hProp, hContθ, hθ0, hθ1, hMapsθ, hLoop⟩


theorem rim_subdiv_surf2_closed_and_f2_h1 : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (σ : Finset (Fin N)),
      IsClosedCombSurf2 N tris →
      HasTrivialSurf2ZMod2H1 N tris →
      (σ.card = 2 ∨ σ.card = 3) →
      (∃ f₀ ∈ tris, σ ⊆ f₀) →
      IsClosedCombSurf2 (N + 1) (rimSubdivTris N tris σ) ∧
      HasTrivialSurf2ZMod2H1 (N + 1) (rimSubdivTris N tris σ) :=
by
  intro N tris σ hSurf hTriv hCard hEx
  let emit : Finset (Fin N) → List (Finset (Fin (N + 1))) := fun f =>
    if σ ⊆ f then
      (σ.sort (· ≤ ·)).map (fun c => f.image (rimSubst N c))
    else
      [f.image Fin.castSucc]
  let tris' : List (Finset (Fin (N + 1))) := rimSubdivTris N tris σ
  have hTris'_eq : tris' = tris.flatMap emit := rfl

  
  
  
  have hFinCases : ∀ y : Fin (N + 1), y = Fin.last N ∨ ∃ u : Fin N, y = Fin.castSucc u :=
    fun y => Fin.lastCases (Or.inl rfl) (fun u => Or.inr ⟨u, rfl⟩) y
  have hSubstInj : ∀ c : Fin N, Function.Injective (rimSubst N c) := by
    intro c u₁ u₂ hEq
    by_cases h₁ : u₁ = c <;> by_cases h₂ : u₂ = c
    · exact h₁.trans h₂.symm
    · simp only [rimSubst, h₁, h₂, ↓reduceIte] at hEq
      exact absurd hEq.symm (Fin.castSucc_ne_last u₂)
    · simp only [rimSubst, h₁, h₂, ↓reduceIte] at hEq
      exact absurd hEq (Fin.castSucc_ne_last u₁)
    · simp only [rimSubst, h₁, h₂, ↓reduceIte] at hEq
      exact Fin.castSucc_injective N hEq
  have hLast_notMem_cast : ∀ f : Finset (Fin N), Fin.last N ∉ f.image Fin.castSucc := by
    intro f h
    rcases Finset.mem_image.mp h with ⟨u, _, hu⟩
    exact Fin.castSucc_ne_last u hu
  have hCast_mem_cast : ∀ {f : Finset (Fin N)} {u : Fin N},
      Fin.castSucc u ∈ f.image Fin.castSucc ↔ u ∈ f := by
    intro f u
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨w, hw, hwu⟩
      exact (Fin.castSucc_injective N hwu) ▸ hw
    · exact fun h => Finset.mem_image_of_mem _ h
  have hLast_mem_subst : ∀ {f : Finset (Fin N)} {c : Fin N},
      Fin.last N ∈ f.image (rimSubst N c) ↔ c ∈ f := by
    intro f c
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨u, hu, hEq⟩
      by_cases huc : u = c
      · exact huc ▸ hu
      · simp only [rimSubst, huc, ↓reduceIte] at hEq
        exact absurd hEq (Fin.castSucc_ne_last u)
    · intro hc
      exact Finset.mem_image.mpr ⟨c, hc, by simp [rimSubst]⟩
  have hCast_mem_subst : ∀ {f : Finset (Fin N)} {c u : Fin N},
      Fin.castSucc u ∈ f.image (rimSubst N c) ↔ (u ∈ f ∧ u ≠ c) := by
    intro f c u
    constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨w, hw, hEq⟩
      by_cases hwc : w = c
      · simp only [rimSubst, hwc, ↓reduceIte] at hEq
        exact absurd hEq.symm (Fin.castSucc_ne_last u)
      · simp only [rimSubst, hwc, ↓reduceIte] at hEq
        have hwu : w = u := Fin.castSucc_injective N hEq
        exact ⟨hwu ▸ hw, hwu ▸ hwc⟩
    · rintro ⟨hu, hne⟩
      exact Finset.mem_image.mpr ⟨u, hu, by simp [rimSubst, hne]⟩
  have hImageEraseLast : ∀ (f : Finset (Fin N)) (c : Fin N),
      (f.image (rimSubst N c)).erase (Fin.last N) = (f \ {c}).image Fin.castSucc := by
    intro f c
    ext y
    rcases hFinCases y with rfl | ⟨u, rfl⟩
    · simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_iff]
      exact hLast_notMem_cast _
    · simp only [Finset.mem_erase, ne_eq, Fin.castSucc_ne_last, not_false_eq_true, true_and,
        hCast_mem_subst, hCast_mem_cast, Finset.mem_sdiff, Finset.mem_singleton]
  have hRecoverFace : ∀ {f : Finset (Fin N)} {c : Fin N},
      σ ⊆ f → c ∈ σ → (f \ {c}) ∪ σ = f := by
    intro f c hσf hc
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    by_cases hxc : x = c
    · subst hxc
      exact ⟨fun _ => hσf hc, fun _ => Or.inr hc⟩
    · exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => hσf h2), fun hx => Or.inl ⟨hx, hxc⟩⟩
  have hImageSdiffInj : ∀ {φ : Fin N → Fin (N + 1)}, Function.Injective φ →
      ∀ (s : Finset (Fin N)) (v : Fin N), (s.image φ) \ {φ v} = (s \ {v}).image φ := by
    intro φ hφ s v
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hne⟩
      exact ⟨u, ⟨hu, fun huv => hne (congrArg φ huv)⟩, rfl⟩
    · rintro ⟨u, ⟨hu, huv⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, fun hEq => huv (hφ hEq)⟩
  have hMemEmit : ∀ {f : Finset (Fin N)} {f' : Finset (Fin (N + 1))},
      f' ∈ emit f ↔
        (¬ (σ ⊆ f) ∧ f' = f.image Fin.castSucc) ∨
        (σ ⊆ f ∧ ∃ c ∈ σ, f' = f.image (rimSubst N c)) := by
    intro f f'
    dsimp only [emit]
    by_cases hsub : σ ⊆ f
    · simp only [hsub, ↓reduceIte, not_true_eq_false, false_and, true_and, false_or,
        List.mem_map, Finset.mem_sort]
      exact ⟨fun ⟨c, hc, hEq⟩ => ⟨c, hc, hEq.symm⟩, fun ⟨c, hc, hEq⟩ => ⟨c, hc, hEq.symm⟩⟩
    · simp only [hsub, ↓reduceIte, not_false_eq_true, true_and, false_and,
        or_false, List.mem_singleton]
  have hMemTris' : ∀ {f' : Finset (Fin (N + 1))},
      f' ∈ tris' ↔ ∃ f ∈ tris,
        (¬ (σ ⊆ f) ∧ f' = f.image Fin.castSucc) ∨
        (σ ⊆ f ∧ ∃ c ∈ σ, f' = f.image (rimSubst N c)) := by
    intro f'
    rw [hTris'_eq, List.mem_flatMap]
    exact exists_congr fun f => and_congr_right fun _ => hMemEmit

  
  
  
  have hLkDegIncidence : ∀ (M : ℕ) (L : List (Finset (Fin M))),
      (∀ e ∈ surf2Edges M L, (L.filter (fun f => decide (e ⊆ f))).length = 2) →
      ∀ v ∈ surf2Verts M L,
        let lkEdges := (L.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
    intro M L hEdge2 v _hv lkEdges lkVerts u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨s₀, hs₀, hu_s₀⟩
    rcases List.mem_map.mp hs₀ with ⟨f₀, hf₀_filt, rfl⟩
    rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_mem, hv_dec⟩
    have hv_f₀ : v ∈ f₀ := of_decide_eq_true hv_dec
    rcases Finset.mem_sdiff.mp hu_s₀ with ⟨hu_f₀, hu_not_v⟩
    have hu_ne_v : u ≠ v := Finset.notMem_singleton.mp hu_not_v
    have hv_ne_u : v ≠ u := hu_ne_v.symm
    have he_mem : ({v, u} : Finset (Fin M)) ∈ surf2Edges M L := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hv_ne_u, f₀, hf₀_mem, ?_⟩
      exact Finset.insert_subset_iff.mpr ⟨hv_f₀, Finset.singleton_subset_iff.mpr hu_f₀⟩
    have hLenEq : ∀ K : List (Finset (Fin M)),
        (((K.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
          (fun s => decide (u ∈ s))).length =
        (K.filter (fun f => decide (({v, u} : Finset (Fin M)) ⊆ f))).length := by
      intro K
      induction K with
      | nil => rfl
      | cons g gs ih =>
        have hSubIff : ({v, u} : Finset (Fin M)) ⊆ g ↔ (v ∈ g ∧ u ∈ g) := by
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        by_cases hvg : v ∈ g <;> by_cases hug : u ∈ g
        · have hus : u ∈ g \ {v} := Finset.mem_sdiff.mpr ⟨hug, Finset.notMem_singleton.mpr hu_ne_v⟩
          have hsub : ({v, u} : Finset (Fin M)) ⊆ g := hSubIff.mpr ⟨hvg, hug⟩
          simp [hvg, hus, hsub, ih]
        · have hnus : u ∉ g \ {v} := fun h => hug (Finset.mem_sdiff.mp h).1
          have hnsub : ¬ (({v, u} : Finset (Fin M)) ⊆ g) := fun h => hug (hSubIff.mp h).2
          simp [hvg, hnus, hnsub, ih]
        · have hnsub : ¬ (({v, u} : Finset (Fin M)) ⊆ g) := fun h => hvg (hSubIff.mp h).1
          simp [hvg, hnsub, ih]
        · have hnsub : ¬ (({v, u} : Finset (Fin M)) ⊆ g) := fun h => hvg (hSubIff.mp h).1
          simp [hvg, hnsub, ih]
    dsimp only [lkEdges]
    rw [hLenEq L]
    exact hEdge2 {v, u} he_mem

  
  
  
  have hNe' : tris' ≠ [] := by
    have hσ_pos : 0 < σ.card := by omega
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hσ_pos
    obtain ⟨f₀, hf₀_mem, hσ_f₀⟩ := hEx
    have hmem : f₀.image (rimSubst N c₀) ∈ tris' :=
      hMemTris'.mpr ⟨f₀, hf₀_mem, Or.inr ⟨hσ_f₀, c₀, hc₀, rfl⟩⟩
    intro hNil
    rw [hNil] at hmem
    nomatch hmem

  have hCard3' : ∀ f' ∈ tris', f'.card = 3 := by
    intro f' hf'
    rcases hMemTris'.mp hf' with ⟨f, hf, ⟨_, rfl⟩ | ⟨_, c, _, rfl⟩⟩
    · rw [Finset.card_image_of_injective f (Fin.castSucc_injective N)]
      exact hSurf.2.2.1 f hf
    · rw [Finset.card_image_of_injective f (hSubstInj c)]
      exact hSurf.2.2.1 f hf

  have hNodup' : tris'.Nodup := by
    rw [hTris'_eq, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro f _hf
      dsimp only [emit]
      by_cases hsub : σ ⊆ f
      · simp only [hsub, ↓reduceIte]
        refine List.Nodup.map_on ?_ (σ.sort_nodup (· ≤ ·))
        intro c₁ hc₁_sort c₂ _hc₂_sort hEq
        have hc₁ : c₁ ∈ σ := (Finset.mem_sort (· ≤ ·)).mp hc₁_sort
        have hErase := congrArg (fun s => s.erase (Fin.last N)) hEq
        rw [hImageEraseLast f c₁, hImageEraseLast f c₂] at hErase
        have hSdiff : f \ {c₁} = f \ {c₂} :=
          Finset.image_injective (Fin.castSucc_injective N) hErase
        by_contra hne
        have hc₁_mem : c₁ ∈ f \ {c₂} :=
          Finset.mem_sdiff.mpr ⟨hsub hc₁, Finset.notMem_singleton.mpr hne⟩
        rw [← hSdiff] at hc₁_mem
        exact (Finset.mem_sdiff.mp hc₁_mem).2 (Finset.mem_singleton_self c₁)
      · simp only [hsub, ↓reduceIte]
        exact List.nodup_singleton _
    · refine List.Pairwise.imp ?_ hSurf.2.1
      intro f₁ f₂ hne g' hg₁ hg₂
      rcases hMemEmit.mp hg₁ with ⟨hn₁, rfl⟩ | ⟨hs₁, c₁, hc₁, rfl⟩ <;>
        rcases hMemEmit.mp hg₂ with ⟨hn₂, hEq⟩ | ⟨hs₂, c₂, hc₂, hEq⟩
      · exact hne (Finset.image_injective (Fin.castSucc_injective N) hEq)
      · have hL : Fin.last N ∈ f₂.image (rimSubst N c₂) := hLast_mem_subst.mpr (hs₂ hc₂)
        rw [← hEq] at hL
        exact hLast_notMem_cast f₁ hL
      · have hL : Fin.last N ∈ f₁.image (rimSubst N c₁) := hLast_mem_subst.mpr (hs₁ hc₁)
        rw [hEq] at hL
        exact hLast_notMem_cast f₂ hL
      · have hErase := congrArg (fun s => s.erase (Fin.last N)) hEq
        rw [hImageEraseLast f₁ c₁, hImageEraseLast f₂ c₂] at hErase
        have hSdiff : f₁ \ {c₁} = f₂ \ {c₂} :=
          Finset.image_injective (Fin.castSucc_injective N) hErase
        have hf_eq : f₁ = f₂ := by
          rw [← hRecoverFace hs₁ hc₁, ← hRecoverFace hs₂ hc₂, hSdiff]
        exact hne hf_eq

  have hEdge2' : ∀ e' ∈ surf2Edges (N + 1) tris',
      (tris'.filter (fun f' => decide (e' ⊆ f'))).length = 2 := by
    have hLenFlatMap : ∀ (L : List (Finset (Fin N))) (q : Finset (Fin (N + 1)) → Bool),
        ((L.flatMap emit).filter q).length =
          (L.map (fun f => ((emit f).filter q).length)).sum := by
      intro L q
      induction L with
      | nil => rfl
      | cons f fs ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append,
          List.map_cons, List.sum_cons, ih]
    have hSumConstMul : ∀ (L : List (Finset (Fin N))) (p : Finset (Fin N) → Bool) (k : ℕ),
        (L.map (fun f => if p f then k else 0)).sum = k * (L.filter p).length := by
      intro L p k
      induction L with
      | nil => simp
      | cons f fs ih =>
        cases hp : p f
        · simp [hp, ih]
        · simp [hp, ih]; ring
    have hSortMapFilterCard : ∀ (f : Finset (Fin N)) (q : Finset (Fin (N + 1)) → Bool),
        (((σ.sort (· ≤ ·)).map (fun c => f.image (rimSubst N c))).filter q).length =
          (σ.filter (fun c => q (f.image (rimSubst N c)) = true)).card := by
      intro f q
      rw [List.filter_map, List.length_map]
      let L_filt := (σ.sort (· ≤ ·)).filter (q ∘ fun c => f.image (rimSubst N c))
      have hNodupFilt : L_filt.Nodup := (σ.sort_nodup (· ≤ ·)).filter _
      have hToFinset : L_filt.toFinset = σ.filter (fun c => q (f.image (rimSubst N c)) = true) := by
        ext c
        simp only [L_filt, List.mem_toFinset, List.mem_filter, Finset.mem_sort,
          Function.comp_apply, Finset.mem_filter]
      calc L_filt.length = L_filt.toFinset.card := (List.toFinset_card_of_nodup hNodupFilt).symm
        _ = (σ.filter (fun c => q (f.image (rimSubst N c)) = true)).card := by rw [hToFinset]
    have hCard3SubLenLe1 : ∀ (g : Finset (Fin N)), g.card = 3 →
        (tris.filter (fun f => decide (g ⊆ f))).length ≤ 1 := by
      intro g hg
      have hAux : ∀ L : List (Finset (Fin N)), L.Nodup → (∀ f ∈ L, f.card = 3) →
          (L.filter (fun f => decide (g ⊆ f))).length ≤ 1 := by
        intro L
        induction L with
        | nil => intros; simp
        | cons f fs ih =>
          intro hnd hcards
          rcases List.nodup_cons.mp hnd with ⟨hf_notMem, hfs_nd⟩
          by_cases hgf : g ⊆ f
          · have hf_card : f.card = 3 := hcards f List.mem_cons_self
            have hgf_eq : g = f := Finset.eq_of_subset_of_card_le hgf (by omega)
            have hTailNil : fs.filter (fun f₂ => decide (g ⊆ f₂)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro f₂ hf₂ hdec
              have hgf₂ : g ⊆ f₂ := of_decide_eq_true hdec
              have hf₂_card : f₂.card = 3 := hcards f₂ (List.mem_cons_of_mem _ hf₂)
              have hgf₂_eq : g = f₂ := Finset.eq_of_subset_of_card_le hgf₂ (by omega)
              exact hf_notMem (hgf_eq.symm.trans hgf₂_eq ▸ hf₂)
            simp [hgf, hTailNil]
          · simp only [List.filter_cons, decide_eq_false hgf, Bool.false_eq_true, ↓reduceIte]
            exact ih hfs_nd (fun f₂ hf₂ => hcards f₂ (List.mem_cons_of_mem _ hf₂))
      exact hAux tris hSurf.2.1 hSurf.2.2.1

    intro e' he'
    rcases (Finset.mem_filter.mp he').2 with ⟨he'_card, f₀', hf₀'_mem, he'_f₀'⟩
    have hf₀'_filt : f₀' ∈ tris'.filter (fun f' => decide (e' ⊆ f')) :=
      List.mem_filter.mpr ⟨hf₀'_mem, decide_eq_true he'_f₀'⟩
    have hPos : 1 ≤ (tris'.filter (fun f' => decide (e' ⊆ f'))).length :=
      List.length_pos_of_mem hf₀'_filt
    by_cases hHasLast : Fin.last N ∈ e'
    · 
      have hCardErase : (e'.erase (Fin.last N)).card = 1 := by
        rw [Finset.card_erase_of_mem hHasLast, he'_card]
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hCardErase
      have hy_mem : y ∈ e'.erase (Fin.last N) := by rw [hy_eq]; exact Finset.mem_singleton_self y
      have hy_ne_last : y ≠ Fin.last N := (Finset.mem_erase.mp hy_mem).1
      obtain ⟨u, rfl⟩ : ∃ u : Fin N, y = Fin.castSucc u :=
        (hFinCases y).resolve_left hy_ne_last
      have he'_eq : e' = {Fin.castSucc u, Fin.last N} := by
        calc e' = insert (Fin.last N) (e'.erase (Fin.last N)) := (Finset.insert_erase hHasLast).symm
          _ = {Fin.last N, Fin.castSucc u} := by rw [hy_eq]
          _ = {Fin.castSucc u, Fin.last N} := Finset.pair_comm _ _
      have hEmitCnt2 : ∀ f ∈ tris,
          ((emit f).filter (fun f' => decide (e' ⊆ f'))).length =
            if decide (insert u σ ⊆ f) then (σ \ {u}).card else 0 := by
        intro f _hf
        dsimp only [emit]
        by_cases hσf : σ ⊆ f
        · simp only [hσf, ↓reduceIte]
          rw [hSortMapFilterCard]
          by_cases huf : u ∈ f
          · have hIns : insert u σ ⊆ f := Finset.insert_subset_iff.mpr ⟨huf, hσf⟩
            simp only [decide_eq_true hIns, ↓reduceIte]
            refine congrArg Finset.card ?_
            ext c
            simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_singleton]
            refine and_congr_right fun hc_σ => ?_
            rw [he'_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff,
              hCast_mem_subst, hLast_mem_subst]
            exact ⟨fun h => fun hcu => h.1.2 hcu.symm,
              fun hc_ne => ⟨⟨huf, fun huc => hc_ne huc.symm⟩, hσf hc_σ⟩⟩
          · have hnIns : ¬ (insert u σ ⊆ f) :=
              fun h => huf (h (Finset.mem_insert_self u σ))
            simp only [decide_eq_false hnIns, Bool.false_eq_true, ↓reduceIte]
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro c _hc hdec
            have hsub' : e' ⊆ f.image (rimSubst N c) := of_decide_eq_true hdec
            rw [he'_eq, Finset.insert_subset_iff] at hsub'
            exact huf (hCast_mem_subst.mp hsub'.1).1
        · have hnIns : ¬ (insert u σ ⊆ f) :=
            fun h => hσf (Finset.Subset.trans (Finset.subset_insert u σ) h)
          have hnCast : ¬ (e' ⊆ f.image Fin.castSucc) :=
            fun h => hLast_notMem_cast f (h hHasLast)
          simp [hσf, hnIns, hnCast]
      have hMapEq2 : tris.map (fun f => ((emit f).filter (fun f' => decide (e' ⊆ f'))).length) =
          tris.map (fun f => if decide (insert u σ ⊆ f) then (σ \ {u}).card else 0) :=
        List.map_congr_left hEmitCnt2
      have hTot2 : (tris'.filter (fun f' => decide (e' ⊆ f'))).length =
          (σ \ {u}).card * (tris.filter (fun f => decide (insert u σ ⊆ f))).length := by
        rw [hTris'_eq, hLenFlatMap, hMapEq2, hSumConstMul]
      rw [hTot2] at hPos ⊢
      let M_len := (tris.filter (fun f => decide (insert u σ ⊆ f))).length
      change (σ \ {u}).card * M_len = 2
      change 1 ≤ (σ \ {u}).card * M_len at hPos
      by_cases hu_σ : u ∈ σ
      · have hInsEq : insert u σ = σ := Finset.insert_eq_of_mem hu_σ
        have hSdiffCard : (σ \ {u}).card = σ.card - 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu_σ),
            Finset.card_singleton]
        rcases hCard with hCard2 | hCard3
        · have hσ_edge : σ ∈ surf2Edges N tris :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCard2, hEx⟩
          have hM2 : M_len = 2 := by
            dsimp only [M_len]
            rw [hInsEq]
            exact hSurf.2.2.2.1 σ hσ_edge
          rw [hSdiffCard, hCard2, hM2]
        · have hM_le1 : M_len ≤ 1 := by
            dsimp only [M_len]
            rw [hInsEq]
            exact hCard3SubLenLe1 σ hCard3
          rw [hSdiffCard, hCard3] at hPos ⊢
          omega
      · have hSdiffEq : σ \ {u} = σ := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hu_σ]
        have hInsCard : (insert u σ).card = σ.card + 1 := Finset.card_insert_of_notMem hu_σ
        rcases hCard with hCard2 | hCard3
        · have hM_le1 : M_len ≤ 1 := hCard3SubLenLe1 (insert u σ) (by omega)
          rw [hSdiffEq, hCard2] at hPos ⊢
          omega
        · have hM0 : M_len = 0 := by
            dsimp only [M_len]
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro f hf hdec
            have hsub : insert u σ ⊆ f := of_decide_eq_true hdec
            have hle := Finset.card_le_card hsub
            have hf3 := hSurf.2.2.1 f hf
            omega
          rw [hM0, Nat.mul_zero] at hPos
          omega
    · 
      let e : Finset (Fin N) := Finset.univ.filter (fun u => Fin.castSucc u ∈ e')
      have he'_eq : e' = e.image Fin.castSucc := by
        ext y
        rcases hFinCases y with rfl | ⟨u, rfl⟩
        · exact ⟨fun h => absurd h hHasLast, fun h => absurd h (hLast_notMem_cast e)⟩
        · simp only [hCast_mem_cast, e, Finset.mem_filter, Finset.mem_univ, true_and]
      have he_card : e.card = 2 := by
        rw [← Finset.card_image_of_injective e (Fin.castSucc_injective N), ← he'_eq, he'_card]
      have hSubCastIff : ∀ f : Finset (Fin N), e' ⊆ f.image Fin.castSucc ↔ e ⊆ f := by
        intro f
        rw [he'_eq]
        constructor
        · intro h u hu
          exact hCast_mem_cast.mp (h (Finset.mem_image_of_mem _ hu))
        · exact Finset.image_subset_image
      have hSubSubstIff : ∀ (f : Finset (Fin N)) (c : Fin N),
          e' ⊆ f.image (rimSubst N c) ↔ (e ⊆ f ∧ c ∉ e) := by
        intro f c
        rw [he'_eq]
        constructor
        · intro h
          refine ⟨fun u hu => (hCast_mem_subst.mp (h (Finset.mem_image_of_mem _ hu))).1,
            fun hc_e => (hCast_mem_subst.mp (h (Finset.mem_image_of_mem _ hc_e))).2 rfl⟩
        · rintro ⟨hef, hc_not_e⟩ y hy
          rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
          exact hCast_mem_subst.mpr ⟨hef hu, fun huc => hc_not_e (huc ▸ hu)⟩
      have hNotSub_σ_e : ¬ (σ ⊆ e) := by
        intro hσe
        rcases hMemTris'.mp hf₀'_mem with ⟨f, _hf, ⟨hnσf, rfl⟩ | ⟨_hσf, c, hc_σ, rfl⟩⟩
        · exact hnσf (Finset.Subset.trans hσe ((hSubCastIff f).mp he'_f₀'))
        · exact ((hSubSubstIff f c).mp he'_f₀').2 (hσe hc_σ)
      have hEmitCnt1 : ∀ f ∈ tris,
          ((emit f).filter (fun f' => decide (e' ⊆ f'))).length =
            if decide (e ⊆ f) then 1 else 0 := by
        intro f hf
        have hf_card : f.card = 3 := hSurf.2.2.1 f hf
        dsimp only [emit]
        by_cases hef : e ⊆ f
        · simp only [decide_eq_true hef, ↓reduceIte]
          by_cases hσf : σ ⊆ f
          · simp only [hσf, ↓reduceIte]
            rw [hSortMapFilterCard]
            have hFiltEq : σ.filter (fun c => decide (e' ⊆ f.image (rimSubst N c)) = true) =
                σ \ e := by
              ext c
              simp only [Finset.mem_filter, decide_eq_true_eq, hSubSubstIff, hef, true_and,
                Finset.mem_sdiff]
            rw [hFiltEq]
            have hSubSdiff : σ \ e ⊆ f \ e := Finset.sdiff_subset_sdiff hσf Finset.Subset.rfl
            have hLe1 : (σ \ e).card ≤ 1 := by
              have hfe_card : (f \ e).card = 1 := by
                rw [Finset.card_sdiff_of_subset hef, hf_card, he_card]
              exact hfe_card ▸ Finset.card_le_card hSubSdiff
            obtain ⟨d, hd_σ, hd_not_e⟩ := Finset.not_subset.mp hNotSub_σ_e
            have hGe1 : 1 ≤ (σ \ e).card :=
              Finset.card_pos.mpr ⟨d, Finset.mem_sdiff.mpr ⟨hd_σ, hd_not_e⟩⟩
            omega
          · have he'_cast : e' ⊆ f.image Fin.castSucc := (hSubCastIff f).mpr hef
            simp [hσf, he'_cast]
        · simp only [decide_eq_false hef, Bool.false_eq_true, ↓reduceIte]
          by_cases hσf : σ ⊆ f
          · simp only [hσf, ↓reduceIte]
            rw [hSortMapFilterCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro c _hc hdec
            exact hef ((hSubSubstIff f c).mp (of_decide_eq_true hdec)).1
          · have hnCast : ¬ (e' ⊆ f.image Fin.castSucc) := fun h => hef ((hSubCastIff f).mp h)
            simp [hσf, hnCast]
      have hMapEq1 : tris.map (fun f => ((emit f).filter (fun f' => decide (e' ⊆ f'))).length) =
          tris.map (fun f => if decide (e ⊆ f) then 1 else 0) :=
        List.map_congr_left hEmitCnt1
      have hTot1 : (tris'.filter (fun f' => decide (e' ⊆ f'))).length =
          (tris.filter (fun f => decide (e ⊆ f))).length := by
        rw [hTris'_eq, hLenFlatMap, hMapEq1, hSumConstMul, Nat.one_mul]
      rw [hTot1] at hPos ⊢
      cases hL_e : tris.filter (fun f => decide (e ⊆ f)) with
      | nil =>
        rw [hL_e] at hPos
        simp at hPos
      | cons f₁ _ =>
        have hf₁_in : f₁ ∈ tris.filter (fun f => decide (e ⊆ f)) := by
          rw [hL_e]; exact List.mem_cons_self
        rcases List.mem_filter.mp hf₁_in with ⟨hf₁_mem, hef₁_dec⟩
        have he_surf : e ∈ surf2Edges N tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card, f₁, hf₁_mem, of_decide_eq_true hef₁_dec⟩
        rw [← hL_e]
        exact hSurf.2.2.2.1 e he_surf

  
  
  
  have hLkConn' : ∀ v' ∈ surf2Verts (N + 1) tris',
      let lkEdges := (tris'.filter (fun f' => decide (v' ∈ f'))).map (fun f' => f' \ {v'})
      let lkVerts := Finset.univ.filter (fun u' => ∃ s' ∈ lkEdges, u' ∈ s')
      IsSimpleGraphConn lkVerts lkEdges := by
    let lkAdj : ∀ {M : ℕ}, List (Finset (Fin M)) → Fin M → Fin M → Prop :=
      fun E a b => ∃ s ∈ E, a ∈ s ∧ b ∈ s
    have hAdjSymm : ∀ {M : ℕ} {E : List (Finset (Fin M))} {a b : Fin M},
        Relation.ReflTransGen (lkAdj E) a b → Relation.ReflTransGen (lkAdj E) b a := by
      intro M E a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨s, hs, hx, hy⟩
        exact (Relation.ReflTransGen.single ⟨s, hs, hy, hx⟩).trans ih
    have hConnOfHub : ∀ {M : ℕ} {V : Finset (Fin M)} {E : List (Finset (Fin M))} (u₀ : Fin M),
        u₀ ∈ V → (∀ x ∈ V, Relation.ReflTransGen (lkAdj E) x u₀) →
        IsSimpleGraphConn V E := by
      intro M V E u₀ hu₀ hReach
      exact ⟨⟨u₀, hu₀⟩, fun x hx y hy => (hReach x hx).trans (hAdjSymm (hReach y hy))⟩
    have hConnOfInjImage : ∀ {φ : Fin N → Fin (N + 1)}, Function.Injective φ →
        ∀ {E₀ : List (Finset (Fin N))} {E' : List (Finset (Fin (N + 1)))},
        let V₀ := Finset.univ.filter (fun u => ∃ s ∈ E₀, u ∈ s)
        let V' := Finset.univ.filter (fun u' => ∃ s' ∈ E', u' ∈ s')
        IsSimpleGraphConn V₀ E₀ →
        (∀ s', s' ∈ E' ↔ ∃ s ∈ E₀, s' = s.image φ) →
        IsSimpleGraphConn V' E' := by
      intro φ _hφ E₀ E' V₀ V' hConn₀ hMemE'
      obtain ⟨u₀, hu₀⟩ := hConn₀.1
      have hu₀_V' : φ u₀ ∈ V' := by
        rcases (Finset.mem_filter.mp hu₀).2 with ⟨s₀, hs₀, hu₀_s₀⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀.image φ,
          (hMemE' _).mpr ⟨s₀, hs₀, rfl⟩, Finset.mem_image_of_mem φ hu₀_s₀⟩
      have hLift : ∀ {a b : Fin N}, Relation.ReflTransGen (lkAdj E₀) a b →
          Relation.ReflTransGen (lkAdj E') (φ a) (φ b) := by
        intro a b h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨s, hs, hx, hy⟩
          exact ih.tail ⟨s.image φ, (hMemE' _).mpr ⟨s, hs, rfl⟩,
            Finset.mem_image_of_mem φ hx, Finset.mem_image_of_mem φ hy⟩
      refine hConnOfHub (φ u₀) hu₀_V' (fun x' hx' => ?_)
      rcases (Finset.mem_filter.mp hx').2 with ⟨s', hs', hx'_s'⟩
      rcases (hMemE' s').mp hs' with ⟨s, hs, rfl⟩
      rcases Finset.mem_image.mp hx'_s' with ⟨x, hx_s, rfl⟩
      have hx_V₀ : x ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hx_s⟩
      exact hLift (hConn₀.2 x hx_V₀ u₀ hu₀)
    have hConnOfEdgeBisect : ∀ {E₀ : List (Finset (Fin N))} {E' : List (Finset (Fin (N + 1)))}
        (p q : Fin N),
        let V₀ := Finset.univ.filter (fun u => ∃ s ∈ E₀, u ∈ s)
        let V' := Finset.univ.filter (fun u' => ∃ s' ∈ E', u' ∈ s')
        IsSimpleGraphConn V₀ E₀ →
        ({p, q} : Finset (Fin N)) ∈ E₀ →
        (∀ s', s' ∈ E' ↔
          (∃ s ∈ E₀, s ≠ {p, q} ∧ s' = s.image Fin.castSucc) ∨
          s' = {Fin.castSucc p, Fin.last N} ∨
          s' = {Fin.last N, Fin.castSucc q}) →
        IsSimpleGraphConn V' E' := by
      intro E₀ E' p q V₀ V' hConn₀ hpq_E₀ hMemE'
      have hp_V₀ : p ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, {p, q}, hpq_E₀, by simp⟩
      have hq_V₀ : q ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, {p, q}, hpq_E₀, by simp⟩
      have he₁_E' : ({Fin.castSucc p, Fin.last N} : Finset (Fin (N + 1))) ∈ E' :=
        (hMemE' _).mpr (Or.inr (Or.inl rfl))
      have he₂_E' : ({Fin.last N, Fin.castSucc q} : Finset (Fin (N + 1))) ∈ E' :=
        (hMemE' _).mpr (Or.inr (Or.inr rfl))
      have hp_V' : Fin.castSucc p ∈ V' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, {Fin.castSucc p, Fin.last N}, he₁_E', by simp⟩
      have hlast_p : Relation.ReflTransGen (lkAdj E') (Fin.last N) (Fin.castSucc p) :=
        Relation.ReflTransGen.single ⟨{Fin.castSucc p, Fin.last N}, he₁_E', by simp, by simp⟩
      have hp_last : Relation.ReflTransGen (lkAdj E') (Fin.castSucc p) (Fin.last N) :=
        hAdjSymm hlast_p
      have hlast_q : Relation.ReflTransGen (lkAdj E') (Fin.last N) (Fin.castSucc q) :=
        Relation.ReflTransGen.single ⟨{Fin.last N, Fin.castSucc q}, he₂_E', by simp, by simp⟩
      have hq_last : Relation.ReflTransGen (lkAdj E') (Fin.castSucc q) (Fin.last N) :=
        hAdjSymm hlast_q
      have hLift : ∀ {a b : Fin N}, Relation.ReflTransGen (lkAdj E₀) a b →
          Relation.ReflTransGen (lkAdj E') (Fin.castSucc a) (Fin.castSucc b) := by
        intro a b h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail y z _ hstep ih =>
          rcases hstep with ⟨s, hs, hx, hy⟩
          refine ih.trans ?_
          by_cases hspq : s = {p, q}
          · subst hspq
            have hx_last : Relation.ReflTransGen (lkAdj E') (Fin.castSucc y) (Fin.last N) := by
              rcases Finset.mem_insert.mp hx with hy_p | hy_q
              · rw [hy_p]; exact hp_last
              · rw [Finset.mem_singleton.mp hy_q]; exact hq_last
            have hlast_y : Relation.ReflTransGen (lkAdj E') (Fin.last N) (Fin.castSucc z) := by
              rcases Finset.mem_insert.mp hy with hz_p | hz_q
              · rw [hz_p]; exact hlast_p
              · rw [Finset.mem_singleton.mp hz_q]; exact hlast_q
            exact hx_last.trans hlast_y
          · exact Relation.ReflTransGen.single ⟨s.image Fin.castSucc,
              (hMemE' _).mpr (Or.inl ⟨s, hs, hspq, rfl⟩),
              Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy⟩
      refine hConnOfHub (Fin.castSucc p) hp_V' (fun u' hu' => ?_)
      rcases (Finset.mem_filter.mp hu').2 with ⟨s', hs', hu'_s'⟩
      rcases (hMemE' s').mp hs' with ⟨s, hs, _, rfl⟩ | rfl | rfl
      · rcases Finset.mem_image.mp hu'_s' with ⟨u, hu_s, rfl⟩
        have hu_V₀ : u ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hu_s⟩
        exact hLift (hConn₀.2 u hu_V₀ p hp_V₀)
      · rcases Finset.mem_insert.mp hu'_s' with rfl | hu'_last
        · exact Relation.ReflTransGen.refl
        · rw [Finset.mem_singleton.mp hu'_last]; exact hlast_p
      · rcases Finset.mem_insert.mp hu'_s' with rfl | hu'_q
        · exact hlast_p
        · rw [Finset.mem_singleton.mp hu'_q]; exact hLift (hConn₀.2 q hq_V₀ p hp_V₀)

    intro v' hv' lkEdges lkVerts
    rcases hFinCases v' with rfl | ⟨v, rfl⟩
    · 
      have hMemLk_last : ∀ s' : Finset (Fin (N + 1)),
          s' ∈ lkEdges ↔ ∃ f ∈ tris, σ ⊆ f ∧ ∃ c ∈ σ, s' = (f \ {c}).image Fin.castSucc := by
        intro s'
        dsimp only [lkEdges]
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨f', ⟨hf'_mem, hlast_f'⟩, rfl⟩
          rcases hMemTris'.mp hf'_mem with ⟨f, hf, ⟨_, rfl⟩ | ⟨hσf, c, hc, rfl⟩⟩
          · exact absurd hlast_f' (hLast_notMem_cast f)
          · refine ⟨f, hf, hσf, c, hc, ?_⟩
            rw [Finset.sdiff_singleton_eq_erase, hImageEraseLast f c]
        · rintro ⟨f, hf, hσf, c, hc, rfl⟩
          refine ⟨f.image (rimSubst N c), ⟨hMemTris'.mpr ⟨f, hf, Or.inr ⟨hσf, c, hc, rfl⟩⟩,
            hLast_mem_subst.mpr (hσf hc)⟩, ?_⟩
          rw [Finset.sdiff_singleton_eq_erase, hImageEraseLast f c]
      rcases hCard with hCard2 | hCard3
      · 
        obtain ⟨a, b, hab, hσ_eq⟩ := Finset.card_eq_two.mp hCard2
        have hσ_edge : σ ∈ surf2Edges N tris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCard2, hEx⟩
        have hLen2 : (tris.filter (fun f => decide (σ ⊆ f))).length = 2 :=
          hSurf.2.2.2.1 σ hσ_edge
        obtain ⟨f₁, f₂, hFiltEq⟩ := List.length_eq_two.mp hLen2
        have hf₁_in : f₁ ∈ tris.filter (fun f => decide (σ ⊆ f)) := by
          rw [hFiltEq]; exact List.mem_cons_self
        have hf₂_in : f₂ ∈ tris.filter (fun f => decide (σ ⊆ f)) := by
          rw [hFiltEq]; exact List.mem_cons_of_mem _ List.mem_cons_self
        rcases List.mem_filter.mp hf₁_in with ⟨hf₁_mem, hσ_f₁_dec⟩
        rcases List.mem_filter.mp hf₂_in with ⟨hf₂_mem, hσ_f₂_dec⟩
        have hσ_f₁ : σ ⊆ f₁ := of_decide_eq_true hσ_f₁_dec
        have hσ_f₂ : σ ⊆ f₂ := of_decide_eq_true hσ_f₂_dec
        have hf₁_sdiff_card : (f₁ \ σ).card = 1 := by
          rw [Finset.card_sdiff_of_subset hσ_f₁, hSurf.2.2.1 f₁ hf₁_mem, hCard2]
        have hf₂_sdiff_card : (f₂ \ σ).card = 1 := by
          rw [Finset.card_sdiff_of_subset hσ_f₂, hSurf.2.2.1 f₂ hf₂_mem, hCard2]
        obtain ⟨x₁, hx₁_eq⟩ := Finset.card_eq_one.mp hf₁_sdiff_card
        obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hf₂_sdiff_card
        have hx₁_mem : x₁ ∈ f₁ \ σ := by rw [hx₁_eq]; exact Finset.mem_singleton_self x₁
        have hx₂_mem : x₂ ∈ f₂ \ σ := by rw [hx₂_eq]; exact Finset.mem_singleton_self x₂
        have hx₁_not_σ : x₁ ∉ σ := (Finset.mem_sdiff.mp hx₁_mem).2
        have hx₂_not_σ : x₂ ∉ σ := (Finset.mem_sdiff.mp hx₂_mem).2
        have hx₁_ne_a : x₁ ≠ a := fun h => hx₁_not_σ (by rw [h, hσ_eq]; simp)
        have hx₁_ne_b : x₁ ≠ b := fun h => hx₁_not_σ (by rw [h, hσ_eq]; simp)
        have hx₂_ne_a : x₂ ≠ a := fun h => hx₂_not_σ (by rw [h, hσ_eq]; simp)
        have hf₁_decomp : f₁ = {x₁, a, b} := by
          calc f₁ = (f₁ \ σ) ∪ σ := (Finset.sdiff_union_of_subset hσ_f₁).symm
            _ = {x₁} ∪ {a, b} := by rw [hx₁_eq, hσ_eq]
            _ = {x₁, a, b} := by ext z; simp [or_left_comm]
        have hf₂_decomp : f₂ = {x₂, a, b} := by
          calc f₂ = (f₂ \ σ) ∪ σ := (Finset.sdiff_union_of_subset hσ_f₂).symm
            _ = {x₂} ∪ {a, b} := by rw [hx₂_eq, hσ_eq]
            _ = {x₂, a, b} := by ext z; simp [or_left_comm]
        have hs₁_mem : ({Fin.castSucc x₁, Fin.castSucc a} : Finset (Fin (N + 1))) ∈ lkEdges := by
          refine (hMemLk_last _).mpr ⟨f₁, hf₁_mem, hσ_f₁, b, by rw [hσ_eq]; simp, ?_⟩
          have hsd : f₁ \ {b} = {x₁, a} := by
            rw [hf₁_decomp]
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hzb⟩ => h.elim Or.inl (fun h' => h'.elim Or.inr (fun hEq => absurd hEq hzb)),
              fun h => h.elim (fun hzx => ⟨Or.inl hzx, hzx ▸ hx₁_ne_b⟩)
                (fun hza => ⟨Or.inr (Or.inl hza), hza ▸ hab⟩)⟩
          rw [hsd]; simp
        have hs₂_mem : ({Fin.castSucc x₁, Fin.castSucc b} : Finset (Fin (N + 1))) ∈ lkEdges := by
          refine (hMemLk_last _).mpr ⟨f₁, hf₁_mem, hσ_f₁, a, by rw [hσ_eq]; simp, ?_⟩
          have hsd : f₁ \ {a} = {x₁, b} := by
            rw [hf₁_decomp]
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hza⟩ => h.elim Or.inl (fun h' => h'.elim (fun hEq => absurd hEq hza) Or.inr),
              fun h => h.elim (fun hzx => ⟨Or.inl hzx, hzx ▸ hx₁_ne_a⟩)
                (fun hzb => ⟨Or.inr (Or.inr hzb), hzb ▸ hab.symm⟩)⟩
          rw [hsd]; simp
        have hs₃_mem : ({Fin.castSucc x₂, Fin.castSucc b} : Finset (Fin (N + 1))) ∈ lkEdges := by
          refine (hMemLk_last _).mpr ⟨f₂, hf₂_mem, hσ_f₂, a, by rw [hσ_eq]; simp, ?_⟩
          have hsd : f₂ \ {a} = {x₂, b} := by
            rw [hf₂_decomp]
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hza⟩ => h.elim Or.inl (fun h' => h'.elim (fun hEq => absurd hEq hza) Or.inr),
              fun h => h.elim (fun hzx => ⟨Or.inl hzx, hzx ▸ hx₂_ne_a⟩)
                (fun hzb => ⟨Or.inr (Or.inr hzb), hzb ▸ hab.symm⟩)⟩
          rw [hsd]; simp
        have hx₁_V : Fin.castSucc x₁ ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, {Fin.castSucc x₁, Fin.castSucc a}, hs₁_mem, by simp⟩
        refine hConnOfHub (Fin.castSucc x₁) hx₁_V (fun u' hu' => ?_)
        rcases (Finset.mem_filter.mp hu').2 with ⟨s', hs', hu'_s'⟩
        rcases (hMemLk_last s').mp hs' with ⟨f, hf, hσf, c, _hc, rfl⟩
        rcases Finset.mem_image.mp hu'_s' with ⟨u, hu_fc, rfl⟩
        have hf_in_filt : f ∈ tris.filter (fun g => decide (σ ⊆ g)) :=
          List.mem_filter.mpr ⟨hf, decide_eq_true hσf⟩
        rw [hFiltEq, List.mem_cons, List.mem_singleton] at hf_in_filt
        have hu_f : u ∈ f := (Finset.mem_sdiff.mp hu_fc).1
        have hu_cases : u = x₁ ∨ u = x₂ ∨ u = a ∨ u = b := by
          rcases hf_in_filt with rfl | rfl
          · rw [hf₁_decomp] at hu_f
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_f
            exact hu_f.elim Or.inl (fun h => Or.inr (Or.inr h))
          · rw [hf₂_decomp] at hu_f
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_f
            exact hu_f.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))
        rcases hu_cases with hu_eq | hu_eq | hu_eq | hu_eq
        · rw [hu_eq]
        · rw [hu_eq]
          have hstep1 : Relation.ReflTransGen (lkAdj lkEdges) (Fin.castSucc x₂) (Fin.castSucc b) :=
            Relation.ReflTransGen.single ⟨{Fin.castSucc x₂, Fin.castSucc b}, hs₃_mem, by simp, by simp⟩
          have hstep2 : Relation.ReflTransGen (lkAdj lkEdges) (Fin.castSucc b) (Fin.castSucc x₁) :=
            Relation.ReflTransGen.single ⟨{Fin.castSucc x₁, Fin.castSucc b}, hs₂_mem, by simp, by simp⟩
          exact hstep1.trans hstep2
        · rw [hu_eq]
          exact Relation.ReflTransGen.single
            ⟨{Fin.castSucc x₁, Fin.castSucc a}, hs₁_mem, by simp, by simp⟩
        · rw [hu_eq]
          exact Relation.ReflTransGen.single
            ⟨{Fin.castSucc x₁, Fin.castSucc b}, hs₂_mem, by simp, by simp⟩
      · 
        obtain ⟨a, b, d, hab, had, hbd, hσ_eq⟩ := Finset.card_eq_three.mp hCard3
        obtain ⟨f₀, hf₀_mem, hσ_f₀⟩ := hEx
        have hf₀_card : f₀.card = 3 := hSurf.2.2.1 f₀ hf₀_mem
        have hσ_eq_f₀ : σ = f₀ := Finset.eq_of_subset_of_card_le hσ_f₀ (by omega)
        have hσ_mem : σ ∈ tris := hσ_eq_f₀ ▸ hf₀_mem
        have hs₁_mem : ({Fin.castSucc a, Fin.castSucc b} : Finset (Fin (N + 1))) ∈ lkEdges := by
          refine (hMemLk_last _).mpr ⟨σ, hσ_mem, Finset.Subset.rfl, d, by rw [hσ_eq]; simp, ?_⟩
          have hsd : σ \ {d} = {a, b} := by
            rw [hσ_eq]
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hzd⟩ => h.elim Or.inl (fun h' => h'.elim Or.inr (fun hEq => absurd hEq hzd)),
              fun h => h.elim (fun hza => ⟨Or.inl hza, hza ▸ had⟩)
                (fun hzb => ⟨Or.inr (Or.inl hzb), hzb ▸ hbd⟩)⟩
          rw [hsd]; simp
        have hs₂_mem : ({Fin.castSucc b, Fin.castSucc d} : Finset (Fin (N + 1))) ∈ lkEdges := by
          refine (hMemLk_last _).mpr ⟨σ, hσ_mem, Finset.Subset.rfl, a, by rw [hσ_eq]; simp, ?_⟩
          have hsd : σ \ {a} = {b, d} := by
            rw [hσ_eq]
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hza⟩ => h.elim (fun hEq => absurd hEq hza) id,
              fun h => h.elim (fun hzb => ⟨Or.inr (Or.inl hzb), hzb ▸ hab.symm⟩)
                (fun hzd => ⟨Or.inr (Or.inr hzd), hzd ▸ had.symm⟩)⟩
          rw [hsd]; simp
        have hb_V : Fin.castSucc b ∈ lkVerts :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, {Fin.castSucc a, Fin.castSucc b}, hs₁_mem, by simp⟩
        refine hConnOfHub (Fin.castSucc b) hb_V (fun u' hu' => ?_)
        rcases (Finset.mem_filter.mp hu').2 with ⟨s', hs', hu'_s'⟩
        rcases (hMemLk_last s').mp hs' with ⟨f, hf, hσf, c, _hc, rfl⟩
        have hf_card : f.card = 3 := hSurf.2.2.1 f hf
        have hσ_eq_f : σ = f := Finset.eq_of_subset_of_card_le hσf (by omega)
        rcases Finset.mem_image.mp hu'_s' with ⟨u, hu_fc, rfl⟩
        have hu_σ : u ∈ σ := hσ_eq_f ▸ (Finset.mem_sdiff.mp hu_fc).1
        rw [hσ_eq] at hu_σ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_σ
        rcases hu_σ with hu_eq | hu_eq | hu_eq
        · rw [hu_eq]
          exact Relation.ReflTransGen.single
            ⟨{Fin.castSucc a, Fin.castSucc b}, hs₁_mem, by simp, by simp⟩
        · rw [hu_eq]
        · rw [hu_eq]
          exact Relation.ReflTransGen.single
            ⟨{Fin.castSucc b, Fin.castSucc d}, hs₂_mem, by simp, by simp⟩
    · 
      have hv_verts : v ∈ surf2Verts N tris := by
        rcases (Finset.mem_filter.mp hv').2 with ⟨f', hf'_mem, hv'_f'⟩
        rcases hMemTris'.mp hf'_mem with ⟨f, hf, ⟨_, rfl⟩ | ⟨_, c, _, rfl⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hCast_mem_cast.mp hv'_f'⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, (hCast_mem_subst.mp hv'_f').1⟩
      let lkEdges₀ := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts₀ := Finset.univ.filter (fun u => ∃ s ∈ lkEdges₀, u ∈ s)
      have hConn₀ : IsSimpleGraphConn lkVerts₀ lkEdges₀ := (hSurf.2.2.2.2 v hv_verts).1
      have hCardLk₀ : ∀ s ∈ lkEdges₀, s.card = 2 := by
        intro s hs
        rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
        rcases List.mem_filter.mp hf_filt with ⟨hf, hv_dec⟩
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (of_decide_eq_true hv_dec)),
          hSurf.2.2.1 f hf, Finset.card_singleton]
      let τ : Finset (Fin N) := σ \ {v}
      have hSubTauIff : ∀ {f : Finset (Fin N)}, v ∈ f → (σ ⊆ f ↔ τ ⊆ f \ {v}) := by
        intro f hvf
        constructor
        · exact fun hσf => Finset.sdiff_subset_sdiff hσf Finset.Subset.rfl
        · intro hτf x hx
          by_cases hxv : x = v
          · exact hxv ▸ hvf
          · exact (Finset.mem_sdiff.mp (hτf (Finset.mem_sdiff.mpr ⟨hx,
              Finset.notMem_singleton.mpr hxv⟩))).1
      have hMemLk_cast : ∀ s' : Finset (Fin (N + 1)),
          s' ∈ lkEdges ↔ ∃ s ∈ lkEdges₀,
            (¬ (τ ⊆ s) ∧ s' = s.image Fin.castSucc) ∨
            (τ ⊆ s ∧ ∃ c ∈ τ, s' = s.image (rimSubst N c)) := by
        intro s'
        dsimp only [lkEdges, lkEdges₀]
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨f', ⟨hf'_mem, hv'_f'⟩, rfl⟩
          rcases hMemTris'.mp hf'_mem with ⟨f, hf, ⟨hnσf, rfl⟩ | ⟨hσf, c, hc_σ, rfl⟩⟩
          · have hvf : v ∈ f := hCast_mem_cast.mp hv'_f'
            have hnτ : ¬ (τ ⊆ f \ {v}) := fun h => hnσf ((hSubTauIff hvf).mpr h)
            refine ⟨f \ {v}, ⟨f, ⟨hf, hvf⟩, rfl⟩, Or.inl ⟨hnτ, ?_⟩⟩
            exact hImageSdiffInj (Fin.castSucc_injective N) f v
          · obtain ⟨hvf, hv_ne_c⟩ := hCast_mem_subst.mp hv'_f'
            have hc_τ : c ∈ τ :=
              Finset.mem_sdiff.mpr ⟨hc_σ, Finset.notMem_singleton.mpr hv_ne_c.symm⟩
            have hτs : τ ⊆ f \ {v} := (hSubTauIff hvf).mp hσf
            have hSubst_v : rimSubst N c v = Fin.castSucc v := by simp [rimSubst, hv_ne_c]
            refine ⟨f \ {v}, ⟨f, ⟨hf, hvf⟩, rfl⟩, Or.inr ⟨hτs, c, hc_τ, ?_⟩⟩
            rw [← hSubst_v]
            exact hImageSdiffInj (hSubstInj c) f v
        · rintro ⟨_, ⟨f, ⟨hf, hvf⟩, rfl⟩, ⟨hnτ, rfl⟩ | ⟨hτs, c, hc_τ, rfl⟩⟩
          · have hnσf : ¬ (σ ⊆ f) := fun h => hnτ ((hSubTauIff hvf).mp h)
            refine ⟨f.image Fin.castSucc, ⟨hMemTris'.mpr ⟨f, hf, Or.inl ⟨hnσf, rfl⟩⟩,
              hCast_mem_cast.mpr hvf⟩, ?_⟩
            exact hImageSdiffInj (Fin.castSucc_injective N) f v
          · rcases Finset.mem_sdiff.mp hc_τ with ⟨hc_σ, hc_not_v⟩
            have hv_ne_c : v ≠ c := (Finset.notMem_singleton.mp hc_not_v).symm
            have hσf : σ ⊆ f := (hSubTauIff hvf).mpr hτs
            have hSubst_v : rimSubst N c v = Fin.castSucc v := by simp [rimSubst, hv_ne_c]
            refine ⟨f.image (rimSubst N c),
              ⟨hMemTris'.mpr ⟨f, hf, Or.inr ⟨hσf, c, hc_σ, rfl⟩⟩,
               hCast_mem_subst.mpr ⟨hvf, hv_ne_c⟩⟩, ?_⟩
            rw [← hSubst_v]
            exact hImageSdiffInj (hSubstInj c) f v
      by_cases hτ_mem : τ ∈ lkEdges₀
      · 
        have hτ2 : τ.card = 2 := hCardLk₀ τ hτ_mem
        obtain ⟨p, q, hpq, hτ_eq⟩ := Finset.card_eq_two.mp hτ2
        have hpq_mem : ({p, q} : Finset (Fin N)) ∈ lkEdges₀ := hτ_eq ▸ hτ_mem
        have hImg_q : ({p, q} : Finset (Fin N)).image (rimSubst N q) =
            {Fin.castSucc p, Fin.last N} := by
          ext y
          simp [rimSubst, hpq]
        have hImg_p : ({p, q} : Finset (Fin N)).image (rimSubst N p) =
            {Fin.last N, Fin.castSucc q} := by
          ext y
          simp [rimSubst, hpq.symm]
        refine hConnOfEdgeBisect p q hConn₀ hpq_mem (fun s' => ?_)
        rw [hMemLk_cast]
        constructor
        · rintro ⟨s, hs, ⟨hnτ, rfl⟩ | ⟨hτs, c, hc_τ, rfl⟩⟩
          · exact Or.inl ⟨s, hs, fun hEq => hnτ (by rw [hτ_eq, hEq]), rfl⟩
          · have hs_card : s.card = 2 := hCardLk₀ s hs
            have hs_eq : ({p, q} : Finset (Fin N)) = s :=
              Finset.eq_of_subset_of_card_le (hτ_eq ▸ hτs) (by rw [hs_card, ← hτ_eq, hτ2])
            rw [← hs_eq]
            rw [hτ_eq] at hc_τ
            rcases Finset.mem_insert.mp hc_τ with rfl | hc_q
            · exact Or.inr (Or.inr hImg_p)
            · rw [Finset.mem_singleton.mp hc_q]
              exact Or.inr (Or.inl hImg_q)
        · rintro (⟨s, hs, hs_ne, rfl⟩ | rfl | rfl)
          · refine ⟨s, hs, Or.inl ⟨fun hτs => hs_ne ?_, rfl⟩⟩
            have hs_card : s.card = 2 := hCardLk₀ s hs
            exact (Finset.eq_of_subset_of_card_le (hτ_eq ▸ hτs)
              (by rw [hs_card, ← hτ_eq, hτ2])).symm
          · exact ⟨{p, q}, hpq_mem, Or.inr ⟨by rw [hτ_eq], q, by rw [hτ_eq]; simp, hImg_q.symm⟩⟩
          · exact ⟨{p, q}, hpq_mem, Or.inr ⟨by rw [hτ_eq], p, by rw [hτ_eq]; simp, hImg_p.symm⟩⟩
      · by_cases hτ1 : τ.card = 1
        · 
          obtain ⟨b, hτ_eq⟩ := Finset.card_eq_one.mp hτ1
          refine hConnOfInjImage (hSubstInj b) hConn₀ (fun s' => ?_)
          rw [hMemLk_cast]
          constructor
          · rintro ⟨s, hs, ⟨hnτ, rfl⟩ | ⟨_hτs, c, hc_τ, rfl⟩⟩
            · refine ⟨s, hs, Finset.image_congr fun x hx => ?_⟩
              have hxb : x ≠ b := fun hEq => hnτ (by rw [hτ_eq, Finset.singleton_subset_iff, ← hEq]; exact hx)
              simp [rimSubst, hxb]
            · rw [hτ_eq, Finset.mem_singleton] at hc_τ
              exact ⟨s, hs, hc_τ ▸ rfl⟩
          · rintro ⟨s, hs, rfl⟩
            by_cases hbs : b ∈ s
            · exact ⟨s, hs, Or.inr ⟨by rw [hτ_eq, Finset.singleton_subset_iff]; exact hbs,
                b, by rw [hτ_eq]; simp, rfl⟩⟩
            · refine ⟨s, hs, Or.inl ⟨by rw [hτ_eq, Finset.singleton_subset_iff]; exact hbs, ?_⟩⟩
              exact Finset.image_congr fun x hx => by
                have hxb : x ≠ b := fun hEq => hbs (hEq ▸ hx)
                simp [rimSubst, hxb]
        · 
          have hσ_sub_ins : σ ⊆ insert v τ := by
            intro x hx
            by_cases hxv : x = v
            · exact Finset.mem_insert.mpr (Or.inl hxv)
            · exact Finset.mem_insert.mpr (Or.inr
                (Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxv⟩))
          have hτ_ge2 : 2 ≤ τ.card := by
            have h1 := Finset.card_le_card hσ_sub_ins
            have h2 := Finset.card_insert_le v τ
            omega
          have hNotSubAll : ∀ s ∈ lkEdges₀, ¬ (τ ⊆ s) := by
            intro s hs hτs
            have hs_card : s.card = 2 := hCardLk₀ s hs
            have hEq : τ = s := Finset.eq_of_subset_of_card_le hτs (by omega)
            exact hτ_mem (hEq ▸ hs)
          refine hConnOfInjImage (Fin.castSucc_injective N) hConn₀ (fun s' => ?_)
          rw [hMemLk_cast]
          constructor
          · rintro ⟨s, hs, ⟨_, rfl⟩ | ⟨hτs, _⟩⟩
            · exact ⟨s, hs, rfl⟩
            · exact absurd hτs (hNotSubAll s hs)
          · rintro ⟨s, hs, rfl⟩
            exact ⟨s, hs, Or.inl ⟨hNotSubAll s hs, rfl⟩⟩

  
  
  
  have hTriv' : HasTrivialSurf2ZMod2H1 (N + 1) tris' := by
    have h2z : (2 : ZMod 2) = 0 := by decide
    have hCocTriple : ∀ {M : ℕ} (δ : Fin M → Fin M → ZMod 2) (x y z : Fin M),
        (∀ u, δ u u = 0) →
        (∀ u v, δ u v = δ v u) →
        δ x y + δ y z + δ x z = 0 →
        ∀ u ∈ ({x, y, z} : Finset (Fin M)),
        ∀ v ∈ ({x, y, z} : Finset (Fin M)),
        ∀ w ∈ ({x, y, z} : Finset (Fin M)),
          δ u v + δ v w + δ u w = 0 := by
      intro M δ x y z hD hS hxyz u hu v hv w hw
      by_cases huv : u = v
      · subst huv
        rw [hD u]
        calc 0 + δ u w + δ u w = 2 * δ u w := by ring
          _ = 0 := by rw [h2z, zero_mul]
      · by_cases hvw : v = w
        · subst hvw
          rw [hD v]
          calc δ u v + 0 + δ u v = 2 * δ u v := by ring
            _ = 0 := by rw [h2z, zero_mul]
        · by_cases huw : u = w
          · subst huw
            rw [hD u, hS v u]
            calc δ u v + δ u v + 0 = 2 * δ u v := by ring
              _ = 0 := by rw [h2z, zero_mul]
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
            rcases hu with hu_eq | hu_eq | hu_eq <;>
              rcases hv with hv_eq | hv_eq | hv_eq <;>
              rcases hw with hw_eq | hw_eq | hw_eq
            all_goals try exact absurd (hu_eq.trans hv_eq.symm) huv
            all_goals try exact absurd (hv_eq.trans hw_eq.symm) hvw
            all_goals try exact absurd (hu_eq.trans hw_eq.symm) huw
            all_goals
              rw [hu_eq, hv_eq, hw_eq]
              try simp only [hS y x, hS z x, hS z y]
              exact (by ring : _ = δ x y + δ y z + δ x z).trans hxyz
    have hCobTwoEdges : ∀ {M : ℕ} (δ : Fin M → Fin M → ZMod 2) (ψ : Fin M → ZMod 2)
        (p q r : Fin M),
        (∀ u, δ u u = 0) →
        (∀ u v, δ u v = δ v u) →
        δ p q + δ q r + δ p r = 0 →
        δ p q = ψ q - ψ p →
        δ p r = ψ r - ψ p →
        ∀ u ∈ ({p, q, r} : Finset (Fin M)),
        ∀ v ∈ ({p, q, r} : Finset (Fin M)),
          δ u v = ψ v - ψ u := by
      intro M δ ψ p q r hD hS hCoc hpq hpr u hu v hv
      have hqr : δ q r = ψ r - ψ q := by
        calc δ q r = (δ p q + δ q r + δ p r) - δ p q - δ p r := by ring
          _ = 0 - (ψ q - ψ p) - (ψ r - ψ p) := by rw [hCoc, hpq, hpr]
          _ = (ψ r - ψ q) + 2 * (ψ p - ψ r) := by ring
          _ = ψ r - ψ q := by rw [h2z]; ring
      have hFlip : ∀ {x y : Fin M}, δ x y = ψ y - ψ x → δ y x = ψ x - ψ y := by
        intro x y hxy
        rw [hS y x, hxy]
        calc ψ y - ψ x = (ψ x - ψ y) + 2 * (ψ y - ψ x) := by ring
          _ = ψ x - ψ y := by rw [h2z]; ring
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · rw [hD, sub_self]
      · exact hpq
      · exact hpr
      · exact hFlip hpq
      · rw [hD, sub_self]
      · exact hqr
      · exact hFlip hpr
      · exact hFlip hqr
      · rw [hD, sub_self]

    intro ε' hDiag' hSymm' hCoc'
    rcases hCard with hCard2 | hCard3
    · 
      obtain ⟨a, b, hab, hσ_eq⟩ := Finset.card_eq_two.mp hCard2
      let ε : Fin N → Fin N → ZMod 2 := fun u v =>
        if ({u, v} : Finset (Fin N)) = {a, b} then
          ε' (Fin.castSucc a) (Fin.last N) + ε' (Fin.last N) (Fin.castSucc b)
        else
          ε' (Fin.castSucc u) (Fin.castSucc v)
      have hDiag : ∀ u : Fin N, ε u u = 0 := by
        intro u
        have huu : ({u, u} : Finset (Fin N)) = {u} := by ext z; simp
        have hne : ({u, u} : Finset (Fin N)) ≠ {a, b} := by
          intro hEq
          have hc := congrArg Finset.card hEq
          rw [huu, Finset.card_singleton, Finset.card_pair hab] at hc
          omega
        dsimp only [ε]
        simp only [hne, ↓reduceIte, hDiag']
      have hSymm : ∀ u v : Fin N, ε u v = ε v u := by
        intro u v
        dsimp only [ε]
        rw [Finset.pair_comm u v, hSymm' (Fin.castSucc u) (Fin.castSucc v)]
      have hDecompFace2 : ∀ {f : Finset (Fin N)}, f ∈ tris → σ ⊆ f →
          ∃ x : Fin N, x ≠ a ∧ x ≠ b ∧ f = {a, b, x} := by
        intro f hf hσf
        have hsdiff1 : (f \ σ).card = 1 := by
          rw [Finset.card_sdiff_of_subset hσf, hSurf.2.2.1 f hf, hCard2]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff1
        have hx_mem : x ∈ f \ σ := by rw [hx_eq]; exact Finset.mem_singleton_self x
        have hx_not_σ : x ∉ σ := (Finset.mem_sdiff.mp hx_mem).2
        have hxa : x ≠ a := fun h => hx_not_σ (by rw [h, hσ_eq]; simp)
        have hxb : x ≠ b := fun h => hx_not_σ (by rw [h, hσ_eq]; simp)
        refine ⟨x, hxa, hxb, ?_⟩
        calc f = (f \ σ) ∪ σ := (Finset.sdiff_union_of_subset hσf).symm
          _ = {x} ∪ {a, b} := by rw [hx_eq, hσ_eq]
          _ = {a, b, x} := by ext z; simp [or_comm]
      have hCoc : ∀ f ∈ tris, ∀ u ∈ f, ∀ v ∈ f, ∀ w ∈ f, ε u v + ε v w + ε u w = 0 := by
        intro f hf u hu v hv w hw
        by_cases hσf : σ ⊆ f
        · obtain ⟨x, hxa, hxb, hf_eq⟩ := hDecompFace2 hf hσf
          have h_bx_ne : ({b, x} : Finset (Fin N)) ≠ {a, b} := by
            intro hEq
            have ha_in : a ∈ ({b, x} : Finset (Fin N)) := by rw [hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
            exact ha_in.elim hab hxa.symm
          have h_ax_ne : ({a, x} : Finset (Fin N)) ≠ {a, b} := by
            intro hEq
            have hb_in : b ∈ ({a, x} : Finset (Fin N)) := by rw [hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
            exact hb_in.elim hab.symm hxb.symm
          have h_ab : ε a b = ε' (Fin.castSucc a) (Fin.last N) + ε' (Fin.last N) (Fin.castSucc b) := by
            dsimp only [ε]; simp
          have h_bx : ε b x = ε' (Fin.castSucc b) (Fin.castSucc x) := by
            dsimp only [ε]; simp only [h_bx_ne, ↓reduceIte]
          have h_ax : ε a x = ε' (Fin.castSucc a) (Fin.castSucc x) := by
            dsimp only [ε]; simp only [h_ax_ne, ↓reduceIte]
          have hfb'_mem : f.image (rimSubst N b) ∈ tris' :=
            hMemTris'.mpr ⟨f, hf, Or.inr ⟨hσf, b, by rw [hσ_eq]; simp, rfl⟩⟩
          have hfa'_mem : f.image (rimSubst N a) ∈ tris' :=
            hMemTris'.mpr ⟨f, hf, Or.inr ⟨hσf, a, by rw [hσ_eq]; simp, rfl⟩⟩
          have hb_coc : ε' (Fin.castSucc a) (Fin.last N) +
              ε' (Fin.last N) (Fin.castSucc x) +
              ε' (Fin.castSucc a) (Fin.castSucc x) = 0 :=
            hCoc' (f.image (rimSubst N b)) hfb'_mem
              (Fin.castSucc a) (hCast_mem_subst.mpr ⟨by rw [hf_eq]; simp, hab⟩)
              (Fin.last N) (hLast_mem_subst.mpr (by rw [hf_eq]; simp))
              (Fin.castSucc x) (hCast_mem_subst.mpr ⟨by rw [hf_eq]; simp, hxb⟩)
          have ha_coc : ε' (Fin.last N) (Fin.castSucc b) +
              ε' (Fin.castSucc b) (Fin.castSucc x) +
              ε' (Fin.last N) (Fin.castSucc x) = 0 :=
            hCoc' (f.image (rimSubst N a)) hfa'_mem
              (Fin.last N) (hLast_mem_subst.mpr (by rw [hf_eq]; simp))
              (Fin.castSucc b) (hCast_mem_subst.mpr ⟨by rw [hf_eq]; simp, hab.symm⟩)
              (Fin.castSucc x) (hCast_mem_subst.mpr ⟨by rw [hf_eq]; simp, hxa⟩)
          have habx : ε a b + ε b x + ε a x = 0 := by
            rw [h_ab, h_bx, h_ax]
            calc (ε' (Fin.castSucc a) (Fin.last N) + ε' (Fin.last N) (Fin.castSucc b)) +
                  ε' (Fin.castSucc b) (Fin.castSucc x) + ε' (Fin.castSucc a) (Fin.castSucc x)
                = (ε' (Fin.castSucc a) (Fin.last N) + ε' (Fin.last N) (Fin.castSucc x) +
                    ε' (Fin.castSucc a) (Fin.castSucc x)) +
                  (ε' (Fin.last N) (Fin.castSucc b) + ε' (Fin.castSucc b) (Fin.castSucc x) +
                    ε' (Fin.last N) (Fin.castSucc x)) -
                  2 * ε' (Fin.last N) (Fin.castSucc x) := by ring
              _ = 0 := by rw [hb_coc, ha_coc, h2z]; ring
          rw [hf_eq] at hu hv hw
          exact hCocTriple ε a b x hDiag hSymm habx u hu v hv w hw
        · have hPairNe : ∀ {p q : Fin N}, p ∈ f → q ∈ f → ({p, q} : Finset (Fin N)) ≠ {a, b} := by
            intro p q hp hq hEq
            apply hσf
            rw [hσ_eq, ← hEq]
            exact Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩
          have hf'_mem : f.image Fin.castSucc ∈ tris' :=
            hMemTris'.mpr ⟨f, hf, Or.inl ⟨hσf, rfl⟩⟩
          dsimp only [ε]
          simp only [hPairNe hu hv, hPairNe hv hw, hPairNe hu hw, ↓reduceIte]
          exact hCoc' (f.image Fin.castSucc) hf'_mem
            (Fin.castSucc u) (hCast_mem_cast.mpr hu)
            (Fin.castSucc v) (hCast_mem_cast.mpr hv)
            (Fin.castSucc w) (hCast_mem_cast.mpr hw)
      obtain ⟨φ, hφ⟩ := hTriv ε hDiag hSymm hCoc
      let φ' : Fin (N + 1) → ZMod 2 :=
        Fin.lastCases (φ a + ε' (Fin.castSucc a) (Fin.last N)) φ
      obtain ⟨f₀, hf₀_mem, hσ_f₀⟩ := hEx
      have ha_f₀ : a ∈ f₀ := hσ_f₀ (by rw [hσ_eq]; simp)
      have hb_f₀ : b ∈ f₀ := hσ_f₀ (by rw [hσ_eq]; simp)
      have hSum_ab : ε' (Fin.castSucc a) (Fin.last N) + ε' (Fin.last N) (Fin.castSucc b) =
          φ b - φ a := by
        have h := hφ f₀ hf₀_mem a ha_f₀ b hb_f₀
        dsimp only [ε] at h
        simpa using h
      have hSpoke_a : ε' (Fin.castSucc a) (Fin.last N) =
          φ' (Fin.last N) - φ' (Fin.castSucc a) := by
        dsimp only [φ']
        rw [Fin.lastCases_last, Fin.lastCases_castSucc]
        ring
      have hSpoke_b : ε' (Fin.castSucc b) (Fin.last N) =
          φ' (Fin.last N) - φ' (Fin.castSucc b) := by
        dsimp only [φ']
        rw [Fin.lastCases_last, Fin.lastCases_castSucc]
        calc ε' (Fin.castSucc b) (Fin.last N)
            = ε' (Fin.last N) (Fin.castSucc b) := hSymm' _ _
          _ = (ε' (Fin.castSucc a) (Fin.last N) + ε' (Fin.last N) (Fin.castSucc b)) -
                ε' (Fin.castSucc a) (Fin.last N) := by ring
          _ = (φ b - φ a) - ε' (Fin.castSucc a) (Fin.last N) := by rw [hSum_ab]
          _ = ((φ a + ε' (Fin.castSucc a) (Fin.last N)) - φ b) +
                2 * (φ b - φ a - ε' (Fin.castSucc a) (Fin.last N)) := by ring
          _ = (φ a + ε' (Fin.castSucc a) (Fin.last N)) - φ b := by rw [h2z]; ring
      refine ⟨φ', fun f' hf' u' hu' v' hv' => ?_⟩
      rcases hMemTris'.mp hf' with ⟨f, hf, ⟨hnσf, rfl⟩ | ⟨hσf, c, hc_σ, rfl⟩⟩
      · rcases Finset.mem_image.mp hu' with ⟨u, hu_f, rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv_f, rfl⟩
        have hPairNe : ({u, v} : Finset (Fin N)) ≠ {a, b} := by
          intro hEq
          apply hnσf
          rw [hσ_eq, ← hEq]
          exact Finset.insert_subset_iff.mpr ⟨hu_f, Finset.singleton_subset_iff.mpr hv_f⟩
        have hCob := hφ f hf u hu_f v hv_f
        dsimp only [ε] at hCob
        simp only [hPairNe, ↓reduceIte] at hCob
        dsimp only [φ']
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, hCob]
      · obtain ⟨x, hxa, hxb, hf_eq⟩ := hDecompFace2 hf hσf
        rw [hσ_eq] at hc_σ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_σ
        rcases hc_σ with hc_eq | hc_eq
        · 
          rw [hc_eq] at hf' hu' hv'
          have hf'_eq : f.image (rimSubst N a) =
              {Fin.castSucc b, Fin.last N, Fin.castSucc x} := by
            rw [hf_eq]
            ext y
            simp [rimSubst, hab.symm, hxa, or_left_comm]
          have h_bx_ne : ({b, x} : Finset (Fin N)) ≠ {a, b} := by
            intro hEq
            have ha_in : a ∈ ({b, x} : Finset (Fin N)) := by rw [hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
            exact ha_in.elim hab hxa.symm
          have hEdge_bx : ε' (Fin.castSucc b) (Fin.castSucc x) =
              φ' (Fin.castSucc x) - φ' (Fin.castSucc b) := by
            have hCob := hφ f hf b (by rw [hf_eq]; simp) x (by rw [hf_eq]; simp)
            dsimp only [ε] at hCob
            simp only [h_bx_ne, ↓reduceIte] at hCob
            dsimp only [φ']
            rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, hCob]
          have hTriCoc : ε' (Fin.castSucc b) (Fin.last N) +
              ε' (Fin.last N) (Fin.castSucc x) +
              ε' (Fin.castSucc b) (Fin.castSucc x) = 0 :=
            hCoc' (f.image (rimSubst N a)) hf'
              (Fin.castSucc b) (by rw [hf'_eq]; simp)
              (Fin.last N) (by rw [hf'_eq]; simp)
              (Fin.castSucc x) (by rw [hf'_eq]; simp)
          rw [hf'_eq] at hu' hv'
          exact hCobTwoEdges ε' φ' (Fin.castSucc b) (Fin.last N) (Fin.castSucc x)
            hDiag' hSymm' hTriCoc hSpoke_b hEdge_bx u' hu' v' hv'
        · 
          rw [hc_eq] at hf' hu' hv'
          have hf'_eq : f.image (rimSubst N b) =
              {Fin.castSucc a, Fin.last N, Fin.castSucc x} := by
            rw [hf_eq]
            ext y
            simp [rimSubst, hab, hxb]
          have h_ax_ne : ({a, x} : Finset (Fin N)) ≠ {a, b} := by
            intro hEq
            have hb_in : b ∈ ({a, x} : Finset (Fin N)) := by rw [hEq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
            exact hb_in.elim hab.symm hxb.symm
          have hEdge_ax : ε' (Fin.castSucc a) (Fin.castSucc x) =
              φ' (Fin.castSucc x) - φ' (Fin.castSucc a) := by
            have hCob := hφ f hf a (by rw [hf_eq]; simp) x (by rw [hf_eq]; simp)
            dsimp only [ε] at hCob
            simp only [h_ax_ne, ↓reduceIte] at hCob
            dsimp only [φ']
            rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, hCob]
          have hTriCoc : ε' (Fin.castSucc a) (Fin.last N) +
              ε' (Fin.last N) (Fin.castSucc x) +
              ε' (Fin.castSucc a) (Fin.castSucc x) = 0 :=
            hCoc' (f.image (rimSubst N b)) hf'
              (Fin.castSucc a) (by rw [hf'_eq]; simp)
              (Fin.last N) (by rw [hf'_eq]; simp)
              (Fin.castSucc x) (by rw [hf'_eq]; simp)
          rw [hf'_eq] at hu' hv'
          exact hCobTwoEdges ε' φ' (Fin.castSucc a) (Fin.last N) (Fin.castSucc x)
            hDiag' hSymm' hTriCoc hSpoke_a hEdge_ax u' hu' v' hv'
    · 
      obtain ⟨a, b, d, hab, had, hbd, hσ_eq⟩ := Finset.card_eq_three.mp hCard3
      obtain ⟨f₀, hf₀_mem, hσ_f₀⟩ := hEx
      have hf₀_card : f₀.card = 3 := hSurf.2.2.1 f₀ hf₀_mem
      have hσ_eq_f₀ : σ = f₀ := Finset.eq_of_subset_of_card_le hσ_f₀ (by omega)
      have hσ_mem : σ ∈ tris := hσ_eq_f₀ ▸ hf₀_mem
      let ε : Fin N → Fin N → ZMod 2 := fun u v =>
        ε' (Fin.castSucc u) (Fin.castSucc v)
      have hDiag : ∀ u : Fin N, ε u u = 0 := fun u => hDiag' (Fin.castSucc u)
      have hSymm : ∀ u v : Fin N, ε u v = ε v u :=
        fun u v => hSymm' (Fin.castSucc u) (Fin.castSucc v)
      have hTd_mem : σ.image (rimSubst N d) ∈ tris' :=
        hMemTris'.mpr ⟨σ, hσ_mem, Or.inr ⟨Finset.Subset.rfl, d, by rw [hσ_eq]; simp, rfl⟩⟩
      have hTa_mem : σ.image (rimSubst N a) ∈ tris' :=
        hMemTris'.mpr ⟨σ, hσ_mem, Or.inr ⟨Finset.Subset.rfl, a, by rw [hσ_eq]; simp, rfl⟩⟩
      have hTb_mem : σ.image (rimSubst N b) ∈ tris' :=
        hMemTris'.mpr ⟨σ, hσ_mem, Or.inr ⟨Finset.Subset.rfl, b, by rw [hσ_eq]; simp, rfl⟩⟩
      have h1 : ε' (Fin.castSucc a) (Fin.castSucc b) +
          ε' (Fin.castSucc b) (Fin.last N) +
          ε' (Fin.castSucc a) (Fin.last N) = 0 :=
        hCoc' (σ.image (rimSubst N d)) hTd_mem
          (Fin.castSucc a) (hCast_mem_subst.mpr ⟨by rw [hσ_eq]; simp, had⟩)
          (Fin.castSucc b) (hCast_mem_subst.mpr ⟨by rw [hσ_eq]; simp, hbd⟩)
          (Fin.last N) (hLast_mem_subst.mpr (by rw [hσ_eq]; simp))
      have h2 : ε' (Fin.castSucc b) (Fin.castSucc d) +
          ε' (Fin.castSucc d) (Fin.last N) +
          ε' (Fin.castSucc b) (Fin.last N) = 0 :=
        hCoc' (σ.image (rimSubst N a)) hTa_mem
          (Fin.castSucc b) (hCast_mem_subst.mpr ⟨by rw [hσ_eq]; simp, hab.symm⟩)
          (Fin.castSucc d) (hCast_mem_subst.mpr ⟨by rw [hσ_eq]; simp, had.symm⟩)
          (Fin.last N) (hLast_mem_subst.mpr (by rw [hσ_eq]; simp))
      have h3 : ε' (Fin.castSucc a) (Fin.castSucc d) +
          ε' (Fin.castSucc d) (Fin.last N) +
          ε' (Fin.castSucc a) (Fin.last N) = 0 :=
        hCoc' (σ.image (rimSubst N b)) hTb_mem
          (Fin.castSucc a) (hCast_mem_subst.mpr ⟨by rw [hσ_eq]; simp, hab⟩)
          (Fin.castSucc d) (hCast_mem_subst.mpr ⟨by rw [hσ_eq]; simp, hbd.symm⟩)
          (Fin.last N) (hLast_mem_subst.mpr (by rw [hσ_eq]; simp))
      have hCoc : ∀ f ∈ tris, ∀ u ∈ f, ∀ v ∈ f, ∀ w ∈ f, ε u v + ε v w + ε u w = 0 := by
        intro f hf u hu v hv w hw
        by_cases hσf : σ ⊆ f
        · have hf_card : f.card = 3 := hSurf.2.2.1 f hf
          have hσ_eq_f : σ = f := Finset.eq_of_subset_of_card_le hσf (by omega)
          have habd : ε a b + ε b d + ε a d = 0 := by
            dsimp only [ε]
            calc ε' (Fin.castSucc a) (Fin.castSucc b) +
                  ε' (Fin.castSucc b) (Fin.castSucc d) +
                  ε' (Fin.castSucc a) (Fin.castSucc d)
                = (ε' (Fin.castSucc a) (Fin.castSucc b) +
                    ε' (Fin.castSucc b) (Fin.last N) +
                    ε' (Fin.castSucc a) (Fin.last N)) +
                  (ε' (Fin.castSucc b) (Fin.castSucc d) +
                    ε' (Fin.castSucc d) (Fin.last N) +
                    ε' (Fin.castSucc b) (Fin.last N)) +
                  (ε' (Fin.castSucc a) (Fin.castSucc d) +
                    ε' (Fin.castSucc d) (Fin.last N) +
                    ε' (Fin.castSucc a) (Fin.last N)) -
                  2 * (ε' (Fin.castSucc a) (Fin.last N) +
                    ε' (Fin.castSucc b) (Fin.last N) +
                    ε' (Fin.castSucc d) (Fin.last N)) := by ring
              _ = 0 := by rw [h1, h2, h3, h2z]; ring
          rw [← hσ_eq_f, hσ_eq] at hu hv hw
          exact hCocTriple ε a b d hDiag hSymm habd u hu v hv w hw
        · have hf'_mem : f.image Fin.castSucc ∈ tris' :=
            hMemTris'.mpr ⟨f, hf, Or.inl ⟨hσf, rfl⟩⟩
          exact hCoc' (f.image Fin.castSucc) hf'_mem
            (Fin.castSucc u) (hCast_mem_cast.mpr hu)
            (Fin.castSucc v) (hCast_mem_cast.mpr hv)
            (Fin.castSucc w) (hCast_mem_cast.mpr hw)
      obtain ⟨φ, hφ⟩ := hTriv ε hDiag hSymm hCoc
      let φ' : Fin (N + 1) → ZMod 2 :=
        Fin.lastCases (φ a + ε' (Fin.castSucc a) (Fin.last N)) φ
      have hSpoke_a : ε' (Fin.last N) (Fin.castSucc a) =
          φ' (Fin.castSucc a) - φ' (Fin.last N) := by
        dsimp only [φ']
        rw [Fin.lastCases_castSucc, Fin.lastCases_last, hSymm' (Fin.last N) (Fin.castSucc a)]
        calc ε' (Fin.castSucc a) (Fin.last N)
            = (φ a - (φ a + ε' (Fin.castSucc a) (Fin.last N))) +
                2 * ε' (Fin.castSucc a) (Fin.last N) := by ring
          _ = φ a - (φ a + ε' (Fin.castSucc a) (Fin.last N)) := by rw [h2z]; ring
      have hSpoke_b : ε' (Fin.last N) (Fin.castSucc b) =
          φ' (Fin.castSucc b) - φ' (Fin.last N) := by
        have hab_cob : ε' (Fin.castSucc a) (Fin.castSucc b) = φ b - φ a :=
          hφ σ hσ_mem a (by rw [hσ_eq]; simp) b (by rw [hσ_eq]; simp)
        dsimp only [φ']
        rw [Fin.lastCases_castSucc, Fin.lastCases_last, hSymm' (Fin.last N) (Fin.castSucc b)]
        calc ε' (Fin.castSucc b) (Fin.last N)
            = (ε' (Fin.castSucc a) (Fin.castSucc b) +
                ε' (Fin.castSucc b) (Fin.last N) +
                ε' (Fin.castSucc a) (Fin.last N)) -
              ε' (Fin.castSucc a) (Fin.castSucc b) -
              ε' (Fin.castSucc a) (Fin.last N) := by ring
          _ = 0 - (φ b - φ a) - ε' (Fin.castSucc a) (Fin.last N) := by rw [h1, hab_cob]
          _ = (φ b - (φ a + ε' (Fin.castSucc a) (Fin.last N))) + 2 * (φ a - φ b) := by ring
          _ = φ b - (φ a + ε' (Fin.castSucc a) (Fin.last N)) := by rw [h2z]; ring
      have hSpoke_d : ε' (Fin.last N) (Fin.castSucc d) =
          φ' (Fin.castSucc d) - φ' (Fin.last N) := by
        have had_cob : ε' (Fin.castSucc a) (Fin.castSucc d) = φ d - φ a :=
          hφ σ hσ_mem a (by rw [hσ_eq]; simp) d (by rw [hσ_eq]; simp)
        dsimp only [φ']
        rw [Fin.lastCases_castSucc, Fin.lastCases_last, hSymm' (Fin.last N) (Fin.castSucc d)]
        calc ε' (Fin.castSucc d) (Fin.last N)
            = (ε' (Fin.castSucc a) (Fin.castSucc d) +
                ε' (Fin.castSucc d) (Fin.last N) +
                ε' (Fin.castSucc a) (Fin.last N)) -
              ε' (Fin.castSucc a) (Fin.castSucc d) -
              ε' (Fin.castSucc a) (Fin.last N) := by ring
          _ = 0 - (φ d - φ a) - ε' (Fin.castSucc a) (Fin.last N) := by rw [h3, had_cob]
          _ = (φ d - (φ a + ε' (Fin.castSucc a) (Fin.last N))) + 2 * (φ a - φ d) := by ring
          _ = φ d - (φ a + ε' (Fin.castSucc a) (Fin.last N)) := by rw [h2z]; ring
      refine ⟨φ', fun f' hf' u' hu' v' hv' => ?_⟩
      rcases hMemTris'.mp hf' with ⟨f, hf, ⟨_hnσf, rfl⟩ | ⟨hσf, c, hc_σ, rfl⟩⟩
      · rcases Finset.mem_image.mp hu' with ⟨u, hu_f, rfl⟩
        rcases Finset.mem_image.mp hv' with ⟨v, hv_f, rfl⟩
        dsimp only [φ']
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact hφ f hf u hu_f v hv_f
      · have hf_card : f.card = 3 := hSurf.2.2.1 f hf
        have hσ_eq_f : σ = f := Finset.eq_of_subset_of_card_le hσf (by omega)
        subst hσ_eq_f
        rw [hσ_eq] at hc_σ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_σ
        rcases hc_σ with hc_eq | hc_eq | hc_eq
        · 
          rw [hc_eq] at hf' hu' hv'
          have hf'_eq : σ.image (rimSubst N a) =
              {Fin.last N, Fin.castSucc b, Fin.castSucc d} := by
            rw [hσ_eq]; ext y; simp [rimSubst, hab.symm, had.symm]
          have hTriCoc : ε' (Fin.last N) (Fin.castSucc b) +
              ε' (Fin.castSucc b) (Fin.castSucc d) +
              ε' (Fin.last N) (Fin.castSucc d) = 0 :=
            hCoc' (σ.image (rimSubst N a)) hf'
              (Fin.last N) (by rw [hf'_eq]; simp)
              (Fin.castSucc b) (by rw [hf'_eq]; simp)
              (Fin.castSucc d) (by rw [hf'_eq]; simp)
          rw [hf'_eq] at hu' hv'
          exact hCobTwoEdges ε' φ' (Fin.last N) (Fin.castSucc b) (Fin.castSucc d)
            hDiag' hSymm' hTriCoc hSpoke_b hSpoke_d u' hu' v' hv'
        · 
          rw [hc_eq] at hf' hu' hv'
          have hf'_eq : σ.image (rimSubst N b) =
              {Fin.last N, Fin.castSucc a, Fin.castSucc d} := by
            rw [hσ_eq]; ext y; simp [rimSubst, hab, hbd.symm, or_left_comm]
          have hTriCoc : ε' (Fin.last N) (Fin.castSucc a) +
              ε' (Fin.castSucc a) (Fin.castSucc d) +
              ε' (Fin.last N) (Fin.castSucc d) = 0 :=
            hCoc' (σ.image (rimSubst N b)) hf'
              (Fin.last N) (by rw [hf'_eq]; simp)
              (Fin.castSucc a) (by rw [hf'_eq]; simp)
              (Fin.castSucc d) (by rw [hf'_eq]; simp)
          rw [hf'_eq] at hu' hv'
          exact hCobTwoEdges ε' φ' (Fin.last N) (Fin.castSucc a) (Fin.castSucc d)
            hDiag' hSymm' hTriCoc hSpoke_a hSpoke_d u' hu' v' hv'
        · 
          rw [hc_eq] at hf' hu' hv'
          have hf'_eq : σ.image (rimSubst N d) =
              {Fin.last N, Fin.castSucc a, Fin.castSucc b} := by
            rw [hσ_eq]
            ext y
            simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, rimSubst]
            constructor
            · rintro ⟨x, hx, rfl⟩
              rcases hx with hx_eq | hx_eq | hx_eq <;> rw [hx_eq]
              · simp [had]
              · simp [hbd]
              · simp
            · rintro (hy_eq | hy_eq | hy_eq) <;> rw [hy_eq]
              · exact ⟨d, Or.inr (Or.inr rfl), by simp⟩
              · exact ⟨a, Or.inl rfl, by simp [had]⟩
              · exact ⟨b, Or.inr (Or.inl rfl), by simp [hbd]⟩
          have hTriCoc : ε' (Fin.last N) (Fin.castSucc a) +
              ε' (Fin.castSucc a) (Fin.castSucc b) +
              ε' (Fin.last N) (Fin.castSucc b) = 0 :=
            hCoc' (σ.image (rimSubst N d)) hf'
              (Fin.last N) (by rw [hf'_eq]; simp)
              (Fin.castSucc a) (by rw [hf'_eq]; simp)
              (Fin.castSucc b) (by rw [hf'_eq]; simp)
          rw [hf'_eq] at hu' hv'
          exact hCobTwoEdges ε' φ' (Fin.last N) (Fin.castSucc a) (Fin.castSucc b)
            hDiag' hSymm' hTriCoc hSpoke_a hSpoke_b u' hu' v' hv'

  
  
  
  have hLkDeg2' := hLkDegIncidence (N + 1) tris' hEdge2'
  have hSurf' : IsClosedCombSurf2 (N + 1) tris' :=
    ⟨hNe', hNodup', hCard3', hEdge2', fun v' hv' => ⟨hLkConn' v' hv', hLkDeg2' v' hv'⟩⟩
  exact ⟨hSurf', hTriv'⟩


theorem rim_subdiv_midvert_arc_invariant : (∀ (N : ℕ) (tris : List (Finset (Fin N))) (Z : Finset (Fin N)),
      HasRimMidArcDecomp N tris Z ∅) ∧
    (∀ (N : ℕ) (tris : List (Finset (Fin N))) (Z M_mid e₀ : Finset (Fin N)),
      IsClosedCombSurf2 N tris →
      Disjoint Z M_mid →
      HasRimMidArcDecomp N tris Z M_mid →
      e₀ ∈ surf2Edges N tris →
      (∃ a₀ ∈ e₀, ∃ b₀ ∈ e₀, a₀ ∈ Z ∧ b₀ ∉ Z ∧ b₀ ∉ M_mid) →
      HasRimMidArcDecomp (N + 1) (rimSubdivTris N tris e₀)
        (Z.image Fin.castSucc) (insert (Fin.last N) (M_mid.image Fin.castSucc))) ∧
    (∀ (N : ℕ) (tris : List (Finset (Fin N))) (Z M_mid : Finset (Fin N)),
      IsClosedCombSurf2 N tris →
      Disjoint Z M_mid →
      HasRimMidArcDecomp N tris Z M_mid →
      (∀ f ∈ tris, ∀ a ∈ f, ∀ u ∈ f, a ∈ Z → u ∉ Z → u ∈ M_mid) →
      ∀ m ∈ M_mid,
        (∃ a ∈ Z, ∃ f ∈ tris, a ∈ f ∧ m ∈ f) ∧
        (let tris_Dcomp := tris.filter (fun f => decide (Disjoint f Z))
         m ∈ surf2Verts N tris_Dcomp ∧
         let lkEdges := (tris_Dcomp.filter (fun f => decide (m ∈ f))).map (fun f => f \ {m})
         let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
         IsSimpleGraphConn lkVerts lkEdges ∧
         (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
         ∀ u ∈ lkVerts,
           (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
           (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) :=
by
  let linEdges : ∀ {M : ℕ}, List (Fin M) → List (Finset (Fin M)) :=
    fun C => List.zipWith (fun x y => ({x, y} : Finset _)) C C.tail
  have hLinNil : ∀ {M : ℕ}, linEdges ([] : List (Fin M)) = [] := fun {_} => rfl
  have hLinSing : ∀ {M : ℕ} (x : Fin M), linEdges [x] = [] := fun _ => rfl
  have hLinCons2 : ∀ {M : ℕ} (x y : Fin M) (xs : List (Fin M)),
      linEdges (x :: y :: xs) = ({x, y} : Finset (Fin M)) :: linEdges (y :: xs) :=
    fun _ _ _ => rfl
  have hLinLen : ∀ {M : ℕ} (C : List (Fin M)), (linEdges C).length = C.length - 1 := by
    intro M C
    dsimp only [linEdges]
    rw [List.length_zipWith, List.length_tail]
    omega
  have hLinGet : ∀ {M : ℕ} (C : List (Fin M)) (i : ℕ) (hi : i < (linEdges C).length),
      (linEdges C)[i]'hi =
        ({C[i]'(by have := hLinLen C; omega),
          C[i + 1]'(by have := hLinLen C; omega)} : Finset (Fin M)) := by
    intro M C
    induction C with
    | nil =>
      intro i hi
      rw [hLinNil] at hi
      nomatch hi
    | cons x xs ih =>
      cases xs with
      | nil =>
        intro i hi
        rw [hLinSing] at hi
        nomatch hi
      | cons y ys =>
        intro i hi
        cases i with
        | zero => rfl
        | succ j =>
          have hj : j < (linEdges (y :: ys)).length := by
            rw [hLinCons2, List.length_cons] at hi
            omega
          exact ih j hj
  have hGetCongr : ∀ {M : ℕ} (C : List (Fin M)) {a b : ℕ} (ha : a < C.length) (hb : b < C.length),
      a = b → C[a]'ha = C[b]'hb := by
    rintro M C a _ ha _ rfl
    rfl
  have hCycEq : ∀ {M : ℕ} (C : List (Fin M)) (hC : C ≠ []),
      rimCyclicPairEdges C = linEdges C ++ [({C.getLast hC, C.head hC} : Finset (Fin M))] := by
    intro M C hC
    have hpos : 0 < C.length := List.length_pos_of_ne_nil hC
    refine List.ext_getElem ?_ ?_
    · simp only [rimCyclicPairEdges, List.length_map, List.length_finRange,
        List.length_append, hLinLen, List.length_singleton]
      omega
    · intro i h₁ h₂
      have hi_lt : i < C.length := by
        simpa only [rimCyclicPairEdges, List.length_map, List.length_finRange] using h₁
      have hLHS : (rimCyclicPairEdges C)[i]'h₁ =
          ({C[i]'hi_lt, C[(i + 1) % C.length]'(Nat.mod_lt _ hpos)} : Finset (Fin M)) := by
        simp only [rimCyclicPairEdges, List.getElem_map, List.getElem_finRange]
        rfl
      rw [hLHS]
      by_cases hi : i < C.length - 1
      · have hi' : i < (linEdges C).length := by rw [hLinLen]; exact hi
        rw [List.getElem_append_left hi', hLinGet C i hi']
        have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hGetCongr C _ (by omega) hmod]
      · have hi_eq : i = C.length - 1 := by omega
        have hge : (linEdges C).length ≤ i := by rw [hLinLen]; omega
        rw [List.getElem_append_right hge]
        have hidx0 : i - (linEdges C).length = 0 := by rw [hLinLen]; omega
        simp only [hidx0, List.getElem_cons_zero]
        have hmod0 : (i + 1) % C.length = 0 := by
          rw [show i + 1 = C.length by omega, Nat.mod_self]
        have hlast : C[i]'hi_lt = C.getLast hC := by
          rw [List.getLast_eq_getElem]
          exact hGetCongr C hi_lt _ hi_eq
        have hhead : C[(i + 1) % C.length]'(Nat.mod_lt _ hpos) = C.head hC := by
          rw [List.head_eq_getElem]
          exact hGetCongr C _ hpos hmod0
        rw [hlast, hhead]
  have hLinAppend : ∀ {M : ℕ} (A B : List (Fin M)) (hA : A ≠ []) (hB : B ≠ []),
      linEdges (A ++ B) =
        linEdges A ++ [({A.getLast hA, B.head hB} : Finset (Fin M))] ++ linEdges B := by
    intro M A B hA hB
    induction A with
    | nil => exact absurd rfl hA
    | cons a₁ as ih =>
      cases as with
      | nil =>
        cases B with
        | nil => exact absurd rfl hB
        | cons b bs => rfl
      | cons a₂ as' =>
        have has_ne : a₂ :: as' ≠ [] := List.cons_ne_nil _ _
        change linEdges (a₁ :: a₂ :: (as' ++ B)) =
          (({a₁, a₂} : Finset (Fin M)) :: linEdges (a₂ :: as')) ++
            [({(a₂ :: as').getLast has_ne, B.head hB} : Finset (Fin M))] ++ linEdges B
        rw [hLinCons2 a₁ a₂ (as' ++ B)]
        change ({a₁, a₂} : Finset (Fin M)) :: linEdges ((a₂ :: as') ++ B) = _
        rw [ih has_ne]
        simp only [List.cons_append]
  have hFourPart : ∀ {M : ℕ} (A B : List (Fin M)) (hA : A ≠ []) (hB : B ≠ []),
      rimCyclicPairEdges (A ++ B) =
        linEdges A ++ [({A.getLast hA, B.head hB} : Finset (Fin M))] ++
        linEdges B ++ [({B.getLast hB, A.head hA} : Finset (Fin M))] := by
    intro M A B hA hB
    have hAB : A ++ B ≠ [] := List.append_ne_nil_of_left_ne_nil hA B
    rw [hCycEq (A ++ B) hAB, hLinAppend A B hA hB,
      List.getLast_append_of_ne_nil hAB hB, List.head_append_of_ne_nil hA]
  have hMemLin : ∀ {M : ℕ} (L : List (Fin M)) (s : Finset (Fin M)),
      s ∈ linEdges L → ∃ x ∈ L, ∃ y ∈ L, s = {x, y} := by
    intro M L
    induction L with
    | nil => intro s hs; rw [hLinNil] at hs; nomatch hs
    | cons x xs ih =>
      cases xs with
      | nil => intro s hs; rw [hLinSing] at hs; nomatch hs
      | cons y ys =>
        intro s hs
        rw [hLinCons2, List.mem_cons] at hs
        rcases hs with rfl | hs'
        · exact ⟨x, List.mem_cons_self, y, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        · obtain ⟨u, hu, v, hv, rfl⟩ := ih s hs'
          exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, rfl⟩
  have hLinMap : ∀ {M₁ M₂ : ℕ} (φ : Fin M₁ → Fin M₂) (L : List (Fin M₁)),
      (linEdges L).map (Finset.image φ) = linEdges (L.map φ) := by
    intro M₁ M₂ φ L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        simp only [List.map_cons, hLinCons2, Finset.image_insert, Finset.image_singleton, ih]
  refine ⟨?_, ?_, ?_⟩
  · 
    intro N tris Z m hm
    exact absurd hm (Finset.notMem_empty m)
  · 
    intro N tris Z M_mid e₀ hSurf hDisj hArc he₀ he₀_mix
    rcases he₀_mix with ⟨a₀, ha₀_e, b₀, hb₀_e, ha₀_Z, hb₀_nZ, hb₀_nM⟩
    have hab_ne : a₀ ≠ b₀ := fun h => hb₀_nZ (h ▸ ha₀_Z)
    have he₀_card : e₀.card = 2 := (Finset.mem_filter.mp he₀).2.1
    have he₀_eq : e₀ = ({a₀, b₀} : Finset (Fin N)) := by
      refine (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨ha₀_e, Finset.singleton_subset_iff.mpr hb₀_e⟩) ?_).symm
      rw [he₀_card, Finset.card_pair hab_ne]
    have hSortPerm : (e₀.sort (· ≤ ·)).Perm [b₀, a₀] := by
      have hlen : (e₀.sort (· ≤ ·)).length = 2 := by
        rw [Finset.length_sort, he₀_card]
      have hnod : (e₀.sort (· ≤ ·)).Nodup := e₀.sort_nodup (· ≤ ·)
      cases hS : e₀.sort (· ≤ ·) with
      | nil => rw [hS] at hlen; simp at hlen
      | cons u rest =>
        cases rest with
        | nil => rw [hS] at hlen; simp at hlen
        | cons v rest' =>
          cases rest' with
          | cons _ _ => rw [hS] at hlen; simp at hlen
          | nil =>
            rw [hS] at hnod
            have huv_ne : u ≠ v := (List.nodup_cons.mp hnod).1 ∘ (fun h => h ▸ List.mem_cons_self)
            have hu_mem : u ∈ e₀ := (Finset.mem_sort (· ≤ ·)).mp (by rw [hS]; exact List.mem_cons_self)
            have hv_mem : v ∈ e₀ := (Finset.mem_sort (· ≤ ·)).mp
              (by rw [hS]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            rw [he₀_eq, Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
            rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
            · exact absurd rfl huv_ne
            · exact List.Perm.swap v u []
            · exact List.Perm.refl _
            · exact absurd rfl huv_ne
    let a₀' : Fin (N + 1) := Fin.castSucc a₀
    let b₀' : Fin (N + 1) := Fin.castSucc b₀
    let Z' : Finset (Fin (N + 1)) := Z.image Fin.castSucc
    let M_mid' : Finset (Fin (N + 1)) := insert (Fin.last N) (M_mid.image Fin.castSucc)
    have ha₀'_Z : a₀' ∈ Z' := Finset.mem_image_of_mem _ ha₀_Z
    have hb₀'_nZ : b₀' ∉ Z' := by
      intro h
      rcases Finset.mem_image.mp h with ⟨x, hx, hEq⟩
      exact hb₀_nZ ((Fin.castSucc_injective N hEq) ▸ hx)
    have hb₀'_nM : b₀' ∉ M_mid' := by
      intro h
      rcases Finset.mem_insert.mp h with hlast | himg
      · exact Fin.castSucc_ne_last b₀ hlast
      · rcases Finset.mem_image.mp himg with ⟨x, hx, hEq⟩
        exact hb₀_nM ((Fin.castSucc_injective N hEq) ▸ hx)
    intro m' hm'
    rcases Finset.mem_insert.mp hm' with rfl | hm'_img
    · 
      have hNodupTris : tris.Nodup := hSurf.2.1
      have hCard3 : ∀ f ∈ tris, f.card = 3 := hSurf.2.2.1
      have hMult2 : (tris.filter (fun f => decide (e₀ ⊆ f))).length = 2 := hSurf.2.2.2.1 e₀ he₀
      have hFiltNodup : (tris.filter (fun f => decide (e₀ ⊆ f))).Nodup := hNodupTris.filter _
      cases hF : tris.filter (fun f => decide (e₀ ⊆ f)) with
      | nil => rw [hF] at hMult2; simp at hMult2
      | cons f₁ rest₁ =>
        cases rest₁ with
        | nil => rw [hF] at hMult2; simp at hMult2
        | cons f₂ rest₂ =>
          cases rest₂ with
          | cons _ _ => rw [hF] at hMult2; simp at hMult2
          | nil =>
            rw [hF] at hFiltNodup
            have hf₁₂_ne : f₁ ≠ f₂ :=
              (List.nodup_cons.mp hFiltNodup).1 ∘ (fun h => h ▸ List.mem_cons_self)
            have hf₁_in : f₁ ∈ tris.filter (fun f => decide (e₀ ⊆ f)) := by
              rw [hF]; exact List.mem_cons_self
            have hf₂_in : f₂ ∈ tris.filter (fun f => decide (e₀ ⊆ f)) := by
              rw [hF]; exact List.mem_cons_of_mem _ List.mem_cons_self
            rcases List.mem_filter.mp hf₁_in with ⟨hf₁_mem, hf₁_sub_dec⟩
            rcases List.mem_filter.mp hf₂_in with ⟨hf₂_mem, hf₂_sub_dec⟩
            have hf₁_sub : e₀ ⊆ f₁ := of_decide_eq_true hf₁_sub_dec
            have hf₂_sub : e₀ ⊆ f₂ := of_decide_eq_true hf₂_sub_dec
            have hExtractApex : ∀ f ∈ tris, e₀ ⊆ f →
                ∃ c : Fin N, c ∉ e₀ ∧ f = ({c, a₀, b₀} : Finset (Fin N)) := by
              intro f hf_mem hf_sub
              have hcard_sdiff : (f \ e₀).card = 1 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hf_sub, hCard3 f hf_mem, he₀_card]
              obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
              have hc_mem_sdiff : c ∈ f \ e₀ := by rw [hc_eq]; exact Finset.mem_singleton_self c
              have hc_not_e : c ∉ e₀ := (Finset.mem_sdiff.mp hc_mem_sdiff).2
              have hf_union : f = (f \ e₀) ∪ e₀ := (Finset.sdiff_union_of_subset hf_sub).symm
              rw [hc_eq, he₀_eq] at hf_union
              refine ⟨c, hc_not_e, ?_⟩
              rw [hf_union]
              ext x
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            obtain ⟨c₁, hc₁_not_e, hf₁_eq⟩ := hExtractApex f₁ hf₁_mem hf₁_sub
            obtain ⟨c₂, hc₂_not_e, hf₂_eq⟩ := hExtractApex f₂ hf₂_mem hf₂_sub
            have hc₁₂_ne : c₁ ≠ c₂ := by
              intro hEq
              apply hf₁₂_ne
              rw [hf₁_eq, hf₂_eq, hEq]
            have hc₁_na : c₁ ≠ a₀ := fun h => hc₁_not_e (h ▸ ha₀_e)
            have hc₁_nb : c₁ ≠ b₀ := fun h => hc₁_not_e (h ▸ hb₀_e)
            have hc₂_na : c₂ ≠ a₀ := fun h => hc₂_not_e (h ▸ ha₀_e)
            have hc₂_nb : c₂ ≠ b₀ := fun h => hc₂_not_e (h ▸ hb₀_e)
            let c₁' : Fin (N + 1) := Fin.castSucc c₁
            let c₂' : Fin (N + 1) := Fin.castSucc c₂
            have hne_a_b : a₀' ≠ b₀' := fun h => hab_ne (Fin.castSucc_injective N h)
            have hne_c1_a : c₁' ≠ a₀' := fun h => hc₁_na (Fin.castSucc_injective N h)
            have hne_c1_b : c₁' ≠ b₀' := fun h => hc₁_nb (Fin.castSucc_injective N h)
            have hne_c2_a : c₂' ≠ a₀' := fun h => hc₂_na (Fin.castSucc_injective N h)
            have hne_c2_b : c₂' ≠ b₀' := fun h => hc₂_nb (Fin.castSucc_injective N h)
            have hne_c1_c2 : c₁' ≠ c₂' := fun h => hc₁₂_ne (Fin.castSucc_injective N h)
            have hLastFilt : ∀ L : List (Finset (Fin N)),
                (((rimSubdivTris N L e₀).filter (fun f' => decide (Fin.last N ∈ f'))).map
                  (fun f' => f' \ {Fin.last N})) =
                (L.filter (fun f => decide (e₀ ⊆ f))).flatMap (fun f =>
                  (e₀.sort (· ≤ ·)).map (fun c => (f \ {c}).image Fin.castSucc)) := by
              intro L
              induction L with
              | nil => rfl
              | cons f fs ihL =>
                simp only [rimSubdivTris, List.flatMap_cons, List.filter_append, List.map_append]
                by_cases hsub : e₀ ⊆ f
                · simp only [hsub, ↓reduceIte, List.filter_cons, decide_eq_true_eq, List.flatMap_cons]
                  have hKeep : (((e₀.sort (· ≤ ·)).map (fun c => f.image (rimSubst N c))).filter
                      (fun f' => decide (Fin.last N ∈ f'))) =
                      (e₀.sort (· ≤ ·)).map (fun c => f.image (rimSubst N c)) := by
                    rw [List.filter_eq_self]
                    intro f' hf'
                    rcases List.mem_map.mp hf' with ⟨c, hc_sort, rfl⟩
                    have hc_f : c ∈ f := hsub ((Finset.mem_sort (· ≤ ·)).mp hc_sort)
                    refine decide_eq_true (Finset.mem_image.mpr ⟨c, hc_f, ?_⟩)
                    simp [rimSubst]
                  rw [hKeep, List.map_map]
                  have hMapEq : (e₀.sort (· ≤ ·)).map
                      ((fun f' => f' \ {Fin.last N}) ∘ fun c => f.image (rimSubst N c)) =
                      (e₀.sort (· ≤ ·)).map (fun c => (f \ {c}).image Fin.castSucc) := by
                    refine List.map_congr_left fun c _ => ?_
                    ext x
                    simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_singleton,
                      Finset.mem_image]
                    constructor
                    · rintro ⟨⟨u, hu_f, rfl⟩, hne_last⟩
                      by_cases huc : u = c
                      · simp [rimSubst, huc] at hne_last
                      · exact ⟨u, ⟨hu_f, huc⟩, by simp [rimSubst, huc]⟩
                    · rintro ⟨u, ⟨hu_f, huc⟩, rfl⟩
                      exact ⟨⟨u, hu_f, by simp [rimSubst, huc]⟩, Fin.castSucc_ne_last u⟩
                  rw [hMapEq]
                  exact congrArg _ ihL
                · have hDrop : decide (Fin.last N ∈ f.image Fin.castSucc) = false := by
                    refine decide_eq_false fun hmem => ?_
                    rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
                    exact Fin.castSucc_ne_last u hu
                  simp only [hsub, ↓reduceIte, List.filter_cons, hDrop, Bool.false_eq_true]
                  exact ihL
            have hSdiffB : ∀ (c : Fin N), c ≠ a₀ → c ≠ b₀ →
                (({c, a₀, b₀} : Finset (Fin N)) \ {b₀}).image Fin.castSucc =
                  ({Fin.castSucc a₀, Fin.castSucc c} : Finset (Fin (N + 1))) := by
              intro c hca hcb
              ext x
              simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨u, ⟨rfl | rfl | rfl, hub⟩, rfl⟩
                · exact Or.inr rfl
                · exact Or.inl rfl
                · exact absurd rfl hub
              · rintro (rfl | rfl)
                · exact ⟨a₀, ⟨Or.inr (Or.inl rfl), hab_ne⟩, rfl⟩
                · exact ⟨c, ⟨Or.inl rfl, hcb⟩, rfl⟩
            have hSdiffA : ∀ (c : Fin N), c ≠ a₀ → c ≠ b₀ →
                (({c, a₀, b₀} : Finset (Fin N)) \ {a₀}).image Fin.castSucc =
                  ({Fin.castSucc c, Fin.castSucc b₀} : Finset (Fin (N + 1))) := by
              intro c hca hcb
              ext x
              simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨u, ⟨rfl | rfl | rfl, hua⟩, rfl⟩
                · exact Or.inl rfl
                · exact absurd rfl hua
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨c, ⟨Or.inl rfl, hca⟩, rfl⟩
                · exact ⟨b₀, ⟨Or.inr (Or.inr rfl), hab_ne.symm⟩, rfl⟩
            have hLkPerm0 : List.Perm
                (((rimSubdivTris N tris e₀).filter (fun f' => decide (Fin.last N ∈ f'))).map
                  (fun f' => f' \ {Fin.last N}))
                ([f₁, f₂].flatMap (fun f =>
                  [b₀, a₀].map (fun c => (f \ {c}).image Fin.castSucc))) := by
              rw [hLastFilt tris, hF]
              exact List.Perm.flatMap (List.Perm.refl _) (fun f _ => hSortPerm.map _)
            have hFlatEval : ([f₁, f₂].flatMap (fun f =>
                [b₀, a₀].map (fun c => (f \ {c}).image Fin.castSucc))) =
                [{a₀', c₁'}, {c₁', b₀'}, {c₂', a₀'}, {b₀', c₂'}] := by
              simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                List.append_nil]
              rw [hf₁_eq, hf₂_eq, hSdiffB c₁ hc₁_na hc₁_nb, hSdiffA c₁ hc₁_na hc₁_nb,
                hSdiffB c₂ hc₂_na hc₂_nb, hSdiffA c₂ hc₂_na hc₂_nb,
                Finset.pair_comm a₀' c₂', Finset.pair_comm c₂' b₀']
              rfl
            have hLkPerm1 : List.Perm
                (((rimSubdivTris N tris e₀).filter (fun f' => decide (Fin.last N ∈ f'))).map
                  (fun f' => f' \ {Fin.last N}))
                [{a₀', c₁'}, {c₁', b₀'}, {b₀', c₂'}, {c₂', a₀'}] := by
              rw [hFlatEval] at hLkPerm0
              exact hLkPerm0.trans
                (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ [])))
            have hCyc4 : ∀ w₀ w₁ w₂ w₃ : Fin (N + 1),
                rimCyclicPairEdges [w₀, w₁, w₂, w₃] =
                  [{w₀, w₁}, {w₁, w₂}, {w₂, w₃}, {w₃, w₀}] := by
              intro w₀ w₁ w₂ w₃
              rw [hCycEq [w₀, w₁, w₂, w₃] (List.cons_ne_nil _ _)]
              rfl
            have hLkPerm2 : List.Perm
                (((rimSubdivTris N tris e₀).filter (fun f' => decide (Fin.last N ∈ f'))).map
                  (fun f' => f' \ {Fin.last N}))
                (rimCyclicPairEdges [c₂', a₀', c₁', b₀']) := by
              rw [hCyc4]
              exact hLkPerm1.trans (by
                simpa using List.perm_append_singleton ({c₂', a₀'} : Finset (Fin (N + 1)))
                  [{a₀', c₁'}, {c₁', b₀'}, {b₀', c₂'}])
            have hNodup4_1 : ([a₀', c₁', b₀', c₂'] : List (Fin (N + 1))).Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
                List.nodup_nil, not_or, not_false_eq_true, and_true]
              exact ⟨⟨hne_c1_a.symm, hne_a_b, hne_c2_a.symm⟩,
                ⟨hne_c1_b, hne_c1_c2⟩, hne_c2_b.symm⟩
            have hNodup4_2 : ([c₂', a₀', c₁', b₀'] : List (Fin (N + 1))).Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
                List.nodup_nil, not_or, not_false_eq_true, and_true]
              exact ⟨⟨hne_c2_a, hne_c1_c2.symm, hne_c2_b⟩,
                ⟨hne_c1_a.symm, hne_a_b⟩, hne_c1_b⟩
            have hc'_iff : ∀ c : Fin N, Fin.castSucc c ∈ Z' ↔ c ∈ Z := by
              intro c
              constructor
              · intro hc'
                rcases Finset.mem_image.mp hc' with ⟨u, hu, hEq⟩
                exact (Fin.castSucc_injective N hEq) ▸ hu
              · exact Finset.mem_image_of_mem _
            by_cases hc₁ : c₁ ∈ Z <;> by_cases hc₂ : c₂ ∈ Z
            · refine ⟨[c₂', a₀', c₁'], [b₀'], List.cons_ne_nil _ _, List.cons_ne_nil _ _,
                by simp, hNodup4_2, ?_, ?_, ⟨b₀', List.mem_cons_self, hb₀'_nZ, hb₀'_nM⟩, hLkPerm2⟩
              · intro a ha
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
                rcases ha with rfl | rfl | rfl
                · exact (hc'_iff c₂).mpr hc₂
                · exact ha₀'_Z
                · exact (hc'_iff c₁).mpr hc₁
              · intro b hb
                simp only [List.mem_singleton] at hb
                subst hb
                exact hb₀'_nZ
            · refine ⟨[a₀', c₁'], [b₀', c₂'], List.cons_ne_nil _ _, List.cons_ne_nil _ _,
                by simp, hNodup4_1, ?_, ?_, ⟨b₀', List.mem_cons_self, hb₀'_nZ, hb₀'_nM⟩, ?_⟩
              · intro a ha
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
                rcases ha with rfl | rfl
                · exact ha₀'_Z
                · exact (hc'_iff c₁).mpr hc₁
              · intro b hb
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
                rcases hb with rfl | rfl
                · exact hb₀'_nZ
                · exact fun h => hc₂ ((hc'_iff c₂).mp h)
              · change List.Perm _ (rimCyclicPairEdges [a₀', c₁', b₀', c₂'])
                rw [hCyc4]
                exact hLkPerm1
            · refine ⟨[c₂', a₀'], [c₁', b₀'], List.cons_ne_nil _ _, List.cons_ne_nil _ _,
                by simp, hNodup4_2, ?_, ?_,
                ⟨b₀', List.mem_cons_of_mem _ List.mem_cons_self, hb₀'_nZ, hb₀'_nM⟩, hLkPerm2⟩
              · intro a ha
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
                rcases ha with rfl | rfl
                · exact (hc'_iff c₂).mpr hc₂
                · exact ha₀'_Z
              · intro b hb
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
                rcases hb with rfl | rfl
                · exact fun h => hc₁ ((hc'_iff c₁).mp h)
                · exact hb₀'_nZ
            · refine ⟨[a₀'], [c₁', b₀', c₂'], List.cons_ne_nil _ _, List.cons_ne_nil _ _,
                by simp, hNodup4_1, ?_, ?_,
                ⟨b₀', List.mem_cons_of_mem _ List.mem_cons_self, hb₀'_nZ, hb₀'_nM⟩, ?_⟩
              · intro a ha
                simp only [List.mem_singleton] at ha
                subst ha
                exact ha₀'_Z
              · intro b hb
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
                rcases hb with rfl | rfl | rfl
                · exact fun h => hc₁ ((hc'_iff c₁).mp h)
                · exact hb₀'_nZ
                · exact fun h => hc₂ ((hc'_iff c₂).mp h)
              · change List.Perm _ (rimCyclicPairEdges [a₀', c₁', b₀', c₂'])
                rw [hCyc4]
                exact hLkPerm1
    · 
      rcases Finset.mem_image.mp hm'_img with ⟨m, hm_M, rfl⟩
      have hm_nZ : m ∉ Z := Finset.disjoint_right.mp hDisj hm_M
      have hm_not_e₀ : m ∉ e₀ := by
        rw [he₀_eq, Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hm_nZ ha₀_Z
        · exact hb₀_nM hm_M
      let stepRaw : Finset (Fin N) → List (Finset (Fin (N + 1))) := fun s =>
        if e₀ ⊆ s then (e₀.sort (· ≤ ·)).map (fun c => s.image (rimSubst N c))
        else [s.image Fin.castSucc]
      have hStepComm : ∀ L : List (Finset (Fin N)),
          (((rimSubdivTris N L e₀).filter (fun f' => decide (Fin.castSucc m ∈ f'))).map
            (fun f' => f' \ {Fin.castSucc m})) =
          (((L.filter (fun f => decide (m ∈ f))).map (fun f => f \ {m})).flatMap stepRaw) := by
        intro L
        induction L with
        | nil => rfl
        | cons f fs ihL =>
          simp only [rimSubdivTris, List.flatMap_cons, List.filter_append, List.map_append,
            List.filter_cons]
          by_cases hm_f : m ∈ f
          · simp only [decide_eq_true hm_f, ↓reduceIte, List.map_cons, List.flatMap_cons]
            have hSubIff : (e₀ ⊆ f) ↔ (e₀ ⊆ f \ {m}) := by
              constructor
              · intro hsub x hx
                exact Finset.mem_sdiff.mpr
                  ⟨hsub hx, Finset.mem_singleton.not.mpr (fun hxm => hm_not_e₀ (hxm ▸ hx))⟩
              · exact fun hsub => hsub.trans Finset.sdiff_subset
            by_cases hsub : e₀ ⊆ f
            · have hsub' : e₀ ⊆ f \ {m} := hSubIff.mp hsub
              simp only [hsub, ↓reduceIte, stepRaw, hsub']
              have hKeep : (((e₀.sort (· ≤ ·)).map (fun c => f.image (rimSubst N c))).filter
                  (fun f' => decide (Fin.castSucc m ∈ f'))) =
                  (e₀.sort (· ≤ ·)).map (fun c => f.image (rimSubst N c)) := by
                rw [List.filter_eq_self]
                intro f' hf'
                rcases List.mem_map.mp hf' with ⟨c, hc_sort, rfl⟩
                have hmc : m ≠ c := fun hEq =>
                  hm_not_e₀ (hEq ▸ (Finset.mem_sort (· ≤ ·)).mp hc_sort)
                exact decide_eq_true (Finset.mem_image.mpr ⟨m, hm_f, by simp [rimSubst, hmc]⟩)
              rw [hKeep, List.map_map]
              have hMapEq : (e₀.sort (· ≤ ·)).map
                  ((fun f' => f' \ {Fin.castSucc m}) ∘ fun c => f.image (rimSubst N c)) =
                  (e₀.sort (· ≤ ·)).map (fun c => (f \ {m}).image (rimSubst N c)) := by
                refine List.map_congr_left fun c hc_sort => ?_
                have hmc : m ≠ c := fun hEq =>
                  hm_not_e₀ (hEq ▸ (Finset.mem_sort (· ≤ ·)).mp hc_sort)
                ext x
                simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_singleton,
                  Finset.mem_image]
                constructor
                · rintro ⟨⟨u, hu_f, rfl⟩, hne_m'⟩
                  refine ⟨u, ⟨hu_f, ?_⟩, rfl⟩
                  intro hum
                  subst hum
                  exact hne_m' (by simp [rimSubst, hmc])
                · rintro ⟨u, ⟨hu_f, hum⟩, rfl⟩
                  refine ⟨⟨u, hu_f, rfl⟩, ?_⟩
                  by_cases huc : u = c
                  · simp [rimSubst, huc, (Fin.castSucc_ne_last m).symm]
                  · simp only [rimSubst, huc, ↓reduceIte]
                    exact fun hEq => hum (Fin.castSucc_injective N hEq)
              rw [hMapEq]
              exact congrArg _ ihL
            · have hsub' : ¬ (e₀ ⊆ f \ {m}) := fun h => hsub (hSubIff.mpr h)
              have hm'_in : decide (Fin.castSucc m ∈ f.image Fin.castSucc) = true :=
                decide_eq_true (Finset.mem_image_of_mem _ hm_f)
              have hSdiffCast : (f.image Fin.castSucc) \ {Fin.castSucc m} =
                  (f \ {m}).image Fin.castSucc := by
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image]
                constructor
                · rintro ⟨⟨u, hu_f, rfl⟩, hne⟩
                  exact ⟨u, ⟨hu_f, fun h => hne (congrArg Fin.castSucc h)⟩, rfl⟩
                · rintro ⟨u, ⟨hu_f, hum⟩, rfl⟩
                  exact ⟨⟨u, hu_f, rfl⟩, fun h => hum (Fin.castSucc_injective N h)⟩
              simp only [hsub, ↓reduceIte, List.filter_cons, hm'_in, List.filter_nil,
                List.map_cons, List.map_nil, stepRaw, hsub', List.singleton_append, hSdiffCast]
              exact congrArg _ ihL
          · simp only [decide_eq_false hm_f, Bool.false_eq_true, ↓reduceIte]
            have hEmptyHead : (((if e₀ ⊆ f then
                (e₀.sort (· ≤ ·)).map (fun c => f.image (rimSubst N c))
                else [f.image Fin.castSucc]).filter
                (fun f' => decide (Fin.castSucc m ∈ f')))).map (fun f' => f' \ {Fin.castSucc m}) = [] := by
              suffices hNil : ((if e₀ ⊆ f then
                  (e₀.sort (· ≤ ·)).map (fun c => f.image (rimSubst N c))
                  else [f.image Fin.castSucc]).filter
                  (fun f' => decide (Fin.castSucc m ∈ f'))) = [] by
                rw [hNil]; rfl
              rw [List.filter_eq_nil_iff]
              intro f' hf' hm'_dec
              have hm'_f' : Fin.castSucc m ∈ f' := of_decide_eq_true hm'_dec
              by_cases hsub : e₀ ⊆ f
              · simp only [hsub, ↓reduceIte, List.mem_map] at hf'
                rcases hf' with ⟨c, _, rfl⟩
                rcases Finset.mem_image.mp hm'_f' with ⟨u, hu_f, hu_eq⟩
                by_cases huc : u = c
                · simp only [rimSubst, huc, ↓reduceIte] at hu_eq
                  exact Fin.castSucc_ne_last m hu_eq.symm
                · simp only [rimSubst, huc, ↓reduceIte] at hu_eq
                  exact hm_f ((Fin.castSucc_injective N hu_eq) ▸ hu_f)
              · simp only [hsub, ↓reduceIte, List.mem_singleton] at hf'
                subst hf'
                rcases Finset.mem_image.mp hm'_f' with ⟨u, hu_f, hu_eq⟩
                exact hm_f ((Fin.castSucc_injective N hu_eq) ▸ hu_f)
            rw [hEmptyHead, List.nil_append]
            exact ihL
      obtain ⟨A_Z, B_nonZ, hAZ_ne, hB_ne, hLen4, hNodup, hAZ_Z, hB_nZ,
        ⟨b_wit, hb_wit_B, _hb_wit_nZ, hb_wit_nM⟩, hPerm_old⟩ := hArc m hm_M
      let stepClean : Finset (Fin N) → List (Finset (Fin (N + 1))) := fun s =>
        if s = e₀ then [{a₀', Fin.last N}, {Fin.last N, b₀'}]
        else [s.image Fin.castSucc]
      have hStepPerm : ∀ s ∈ rimCyclicPairEdges (A_Z ++ B_nonZ),
          (stepRaw s).Perm (stepClean s) := by
        intro s hs
        simp only [rimCyclicPairEdges, List.mem_map] at hs
        rcases hs with ⟨idx, _, rfl⟩
        have hCardLe2 : ({(A_Z ++ B_nonZ)[idx.val]'idx.isLt,
            (A_Z ++ B_nonZ)[(idx.val + 1) % (A_Z ++ B_nonZ).length]'(Nat.mod_lt _
              (Nat.zero_lt_of_lt idx.isLt))} : Finset (Fin N)).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        set s₀ := ({(A_Z ++ B_nonZ)[idx.val]'idx.isLt,
          (A_Z ++ B_nonZ)[(idx.val + 1) % (A_Z ++ B_nonZ).length]'(Nat.mod_lt _
            (Nat.zero_lt_of_lt idx.isLt))} : Finset (Fin N))
        by_cases hs_eq : s₀ = e₀
        · subst hs_eq
          have hSubSelf : s₀ ⊆ s₀ := Finset.Subset.rfl
          simp only [stepRaw, stepClean, hSubSelf, ↓reduceIte]
          refine (hSortPerm.map (fun c => s₀.image (rimSubst N c))).trans ?_
          simp only [List.map_cons, List.map_nil]
          have hImg1 : s₀.image (rimSubst N b₀) = {a₀', Fin.last N} := by
            rw [he₀_eq, Finset.image_insert, Finset.image_singleton]
            simp [rimSubst, hab_ne, a₀']
          have hImg2 : s₀.image (rimSubst N a₀) = {Fin.last N, b₀'} := by
            rw [he₀_eq, Finset.image_insert, Finset.image_singleton]
            simp [rimSubst, hab_ne.symm, b₀']
          rw [hImg1, hImg2]
        · have hNotSub : ¬ (e₀ ⊆ s₀) := fun hsub =>
            hs_eq (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          simp only [stepRaw, stepClean, hNotSub, hs_eq, ↓reduceIte]
          exact List.Perm.refl _
      have hPermClean : List.Perm
          (((rimSubdivTris N tris e₀).filter (fun f' => decide (Fin.castSucc m ∈ f'))).map
            (fun f' => f' \ {Fin.castSucc m}))
          ((rimCyclicPairEdges (A_Z ++ B_nonZ)).flatMap stepClean) := by
        rw [hStepComm tris]
        exact List.Perm.flatMap hPerm_old (fun s hs => hStepPerm s (hPerm_old.mem_iff.mp hs))
      have hFlatNotMem : ∀ K : List (Finset (Fin N)),
          e₀ ∉ K → K.flatMap stepClean = K.map (Finset.image Fin.castSucc) := by
        intro K
        induction K with
        | nil => intro _; rfl
        | cons s ss ihK =>
          intro hnot
          have hs_ne : s ≠ e₀ := fun h => hnot (h ▸ List.mem_cons_self)
          have hss_not : e₀ ∉ ss := fun h => hnot (List.mem_cons_of_mem _ h)
          simp only [List.flatMap_cons, stepClean, hs_ne, ↓reduceIte, List.singleton_append,
            List.map_cons, ihK hss_not]
      let a_head : Fin N := A_Z.head hAZ_ne
      let a_last : Fin N := A_Z.getLast hAZ_ne
      let b_head : Fin N := B_nonZ.head hB_ne
      let b_last : Fin N := B_nonZ.getLast hB_ne
      let e_AB : Finset (Fin N) := {a_last, b_head}
      let e_BA : Finset (Fin N) := {b_last, a_head}
      let A_Z' : List (Fin (N + 1)) := A_Z.map Fin.castSucc
      let B_map : List (Fin (N + 1)) := B_nonZ.map Fin.castSucc
      have hAZ'_ne : A_Z' ≠ [] := by simp [A_Z', hAZ_ne]
      have hBmap_ne : B_map ≠ [] := by simp [B_map, hB_ne]
      have hNotInLinA : e₀ ∉ linEdges A_Z := by
        intro hIn
        obtain ⟨x, hx, y, hy, hEq⟩ := hMemLin A_Z e₀ hIn
        have hb_in : b₀ ∈ ({x, y} : Finset (Fin N)) := hEq ▸ hb₀_e
        rcases Finset.mem_insert.mp hb_in with rfl | hb_y
        · exact hb₀_nZ (hAZ_Z _ hx)
        · exact hb₀_nZ (hAZ_Z _ (Finset.mem_singleton.mp hb_y ▸ hy))
      have hNotInLinB : e₀ ∉ linEdges B_nonZ := by
        intro hIn
        obtain ⟨x, hx, y, hy, hEq⟩ := hMemLin B_nonZ e₀ hIn
        have ha_in : a₀ ∈ ({x, y} : Finset (Fin N)) := hEq ▸ ha₀_e
        rcases Finset.mem_insert.mp ha_in with rfl | ha_y
        · exact hB_nZ _ hx ha₀_Z
        · exact hB_nZ _ (Finset.mem_singleton.mp ha_y ▸ hy) ha₀_Z
      have hFlatA : (linEdges A_Z).flatMap stepClean = linEdges A_Z' := by
        rw [hFlatNotMem _ hNotInLinA, hLinMap]
      have hFlatB : (linEdges B_nonZ).flatMap stepClean = linEdges B_map := by
        rw [hFlatNotMem _ hNotInLinB, hLinMap]
      have hFlatFour : (rimCyclicPairEdges (A_Z ++ B_nonZ)).flatMap stepClean =
          linEdges A_Z' ++ stepClean e_AB ++ linEdges B_map ++ stepClean e_BA := by
        rw [hFourPart A_Z B_nonZ hAZ_ne hB_ne]
        simp only [List.flatMap_append, List.flatMap_singleton, hFlatA, hFlatB, List.append_assoc]
        rfl
      have hPairMatch : ∀ {a b : Fin N}, a ∈ Z → b ∉ Z → ({a, b} : Finset (Fin N)) = e₀ →
          a = a₀ ∧ b = b₀ := by
        intro a b ha_Z hb_nZ hEq
        have ha0_in : a₀ ∈ ({a, b} : Finset (Fin N)) := hEq.symm ▸ ha₀_e
        have hb0_in : b₀ ∈ ({a, b} : Finset (Fin N)) := hEq.symm ▸ hb₀_e
        rw [Finset.mem_insert, Finset.mem_singleton] at ha0_in hb0_in
        refine ⟨?_, ?_⟩
        · rcases ha0_in with rfl | rfl
          · rfl
          · exact absurd ha₀_Z hb_nZ
        · rcases hb0_in with rfl | rfl
          · exact absurd ha_Z hb₀_nZ
          · rfl
      have hNotBoth : ¬ (e_AB = e₀ ∧ e_BA = e₀) := by
        rintro ⟨hAB_eq, hBA_eq⟩
        have hBA_eq' : ({a_head, b_last} : Finset (Fin N)) = e₀ := by
          rw [Finset.pair_comm]; exact hBA_eq
        obtain ⟨ha_last_eq, hb_head_eq⟩ :=
          hPairMatch (hAZ_Z _ (List.getLast_mem hAZ_ne)) (hB_nZ _ (List.head_mem hB_ne)) hAB_eq
        obtain ⟨ha_head_eq, hb_last_eq⟩ :=
          hPairMatch (hAZ_Z _ (List.head_mem hAZ_ne)) (hB_nZ _ (List.getLast_mem hB_ne)) hBA_eq'
        have hLenOne : ∀ (L : List (Fin N)) (hL : L ≠ []),
            L.Nodup → L.head hL = L.getLast hL → L.length = 1 := by
          intro L hL hNod hEqHL
          cases L with
          | nil => exact absurd rfl hL
          | cons x xs =>
            cases xs with
            | nil => rfl
            | cons y ys =>
              have hx_not : x ∉ y :: ys := (List.nodup_cons.mp hNod).1
              have hlast_in : (y :: ys).getLast (List.cons_ne_nil _ _) ∈ y :: ys :=
                List.getLast_mem _
              have hx_eq : x = (y :: ys).getLast (List.cons_ne_nil _ _) := hEqHL
              exact absurd (hx_eq ▸ hlast_in) hx_not
        rcases List.nodup_append.mp hNodup with ⟨hNodA, hNodB, _⟩
        have hLenA : A_Z.length = 1 :=
          hLenOne A_Z hAZ_ne hNodA (ha_head_eq.trans ha_last_eq.symm)
        have hLenB : B_nonZ.length = 1 :=
          hLenOne B_nonZ hB_ne hNodB (hb_head_eq.trans hb_last_eq.symm)
        rw [List.length_append, hLenA, hLenB] at hLen4
        omega
      have hAZ'_Z' : ∀ a ∈ A_Z', a ∈ Z' := by
        intro a ha
        rcases List.mem_map.mp ha with ⟨u, hu, rfl⟩
        exact Finset.mem_image_of_mem _ (hAZ_Z u hu)
      have hBmap_nZ' : ∀ b ∈ B_map, b ∉ Z' := by
        intro b hb hZ'
        rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hZ' with ⟨v, hv, hEq⟩
        exact hB_nZ u hu ((Fin.castSucc_injective N hEq) ▸ hv)
      have hLast_nZ' : Fin.last N ∉ Z' := by
        intro hZ'
        rcases Finset.mem_image.mp hZ' with ⟨v, _, hEq⟩
        exact Fin.castSucc_ne_last v hEq
      let b_wit' : Fin (N + 1) := Fin.castSucc b_wit
      have hb_wit'_map : b_wit' ∈ B_map := List.mem_map_of_mem hb_wit_B
      have hb_wit'_nZ' : b_wit' ∉ Z' := hBmap_nZ' b_wit' hb_wit'_map
      have hb_wit'_nM' : b_wit' ∉ M_mid' := by
        intro h
        rcases Finset.mem_insert.mp h with hlast | himg
        · exact Fin.castSucc_ne_last _ hlast
        · rcases Finset.mem_image.mp himg with ⟨v, hv, hEq⟩
          exact hb_wit_nM ((Fin.castSucc_injective N hEq) ▸ hv)
      have hNodupMap : (A_Z' ++ B_map).Nodup := by
        rw [← List.map_append]
        exact hNodup.map (Fin.castSucc_injective N)
      have hLastNotMap : Fin.last N ∉ A_Z' ++ B_map := by
        rw [← List.map_append]
        intro h
        rcases List.mem_map.mp h with ⟨u, _, hu⟩
        exact Fin.castSucc_ne_last u hu
      have hAZ'_head : A_Z'.head hAZ'_ne = Fin.castSucc a_head := List.head_map hAZ'_ne
      have hAZ'_last : A_Z'.getLast hAZ'_ne = Fin.castSucc a_last := List.getLast_map hAZ'_ne
      have hBmap_head : B_map.head hBmap_ne = Fin.castSucc b_head := List.head_map hBmap_ne
      have hBmap_last : B_map.getLast hBmap_ne = Fin.castSucc b_last := List.getLast_map hBmap_ne
      by_cases hAB : e_AB = e₀
      · 
        have hBA_ne : e_BA ≠ e₀ := fun hBA => hNotBoth ⟨hAB, hBA⟩
        obtain ⟨ha_last_eq, hb_head_eq⟩ :=
          hPairMatch (hAZ_Z a_last (List.getLast_mem hAZ_ne))
            (hB_nZ b_head (List.head_mem hB_ne)) hAB
        let B' : List (Fin (N + 1)) := Fin.last N :: B_map
        have hB'_ne : B' ≠ [] := List.cons_ne_nil _ _
        have hLen' : 4 ≤ (A_Z' ++ B').length := by
          simp only [A_Z', B', B_map, List.length_append, List.length_cons, List.length_map]
          rw [List.length_append] at hLen4
          omega
        have hNod' : (A_Z' ++ B').Nodup :=
          List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨hLastNotMap, hNodupMap⟩)
        refine ⟨A_Z', B', hAZ'_ne, hB'_ne, hLen', hNod', hAZ'_Z', ?_,
          ⟨b_wit', List.mem_cons_of_mem _ hb_wit'_map, hb_wit'_nZ', hb_wit'_nM'⟩, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hLast_nZ'
          · exact hBmap_nZ' b hb'
        · have hB'_head : B'.head hB'_ne = Fin.last N := rfl
          have hB'_last : B'.getLast hB'_ne = Fin.castSucc b_last := by
            have h1 := List.getLast_append_of_ne_nil
              (show [Fin.last N] ++ B_map ≠ [] from hB'_ne) hBmap_ne
            exact h1.trans hBmap_last
          have hLinB' : linEdges B' = [{Fin.last N, b₀'}] ++ linEdges B_map := by
            change linEdges ([Fin.last N] ++ B_map) = _
            rw [hLinAppend [Fin.last N] B_map (List.cons_ne_nil _ _) hBmap_ne,
              hLinSing, List.nil_append, hBmap_head, hb_head_eq]
            rfl
          have hRHS : rimCyclicPairEdges (A_Z' ++ B') =
              (rimCyclicPairEdges (A_Z ++ B_nonZ)).flatMap stepClean := by
            rw [hFourPart A_Z' B' hAZ'_ne hB'_ne, hAZ'_last, hAZ'_head, hB'_head, hB'_last,
              ha_last_eq, hLinB', hFlatFour]
            simp only [stepClean, hAB, hBA_ne, ↓reduceIte, e_BA,
              Finset.image_insert, Finset.image_singleton, List.append_assoc,
              List.cons_append, List.nil_append, a₀']
          rw [hRHS]
          exact hPermClean
      · by_cases hBA : e_BA = e₀
        · 
          have hBA' : ({a_head, b_last} : Finset (Fin N)) = e₀ := by
            rw [Finset.pair_comm]; exact hBA
          obtain ⟨ha_head_eq, hb_last_eq⟩ :=
            hPairMatch (hAZ_Z a_head (List.head_mem hAZ_ne))
              (hB_nZ b_last (List.getLast_mem hB_ne)) hBA'
          let B' : List (Fin (N + 1)) := B_map ++ [Fin.last N]
          have hB'_ne : B' ≠ [] := List.append_ne_nil_of_left_ne_nil hBmap_ne _
          have hLen' : 4 ≤ (A_Z' ++ B').length := by
            simp only [A_Z', B', B_map, List.length_append, List.length_singleton, List.length_map]
            rw [List.length_append] at hLen4
            omega
          have hNod' : (A_Z' ++ B').Nodup := by
            have hAssoc : A_Z' ++ B' = (A_Z' ++ B_map) ++ [Fin.last N] :=
              (List.append_assoc _ _ _).symm
            rw [hAssoc]
            exact (List.perm_append_singleton (Fin.last N) (A_Z' ++ B_map)).nodup_iff.mpr
              (List.nodup_cons.mpr ⟨hLastNotMap, hNodupMap⟩)
          refine ⟨A_Z', B', hAZ'_ne, hB'_ne, hLen', hNod', hAZ'_Z', ?_,
            ⟨b_wit', List.mem_append_left _ hb_wit'_map, hb_wit'_nZ', hb_wit'_nM'⟩, ?_⟩
          · intro b hb
            rcases List.mem_append.mp hb with hb' | hb_last
            · exact hBmap_nZ' b hb'
            · simp only [List.mem_singleton] at hb_last
              subst hb_last
              exact hLast_nZ'
          · have hB'_head : B'.head hB'_ne = Fin.castSucc b_head :=
              (List.head_append_of_ne_nil hBmap_ne).trans hBmap_head
            have hB'_last : B'.getLast hB'_ne = Fin.last N :=
              List.getLast_append_of_ne_nil hB'_ne (List.cons_ne_nil _ _)
            have hLinB' : linEdges B' = linEdges B_map ++ [{b₀', Fin.last N}] := by
              rw [hLinAppend B_map [Fin.last N] hBmap_ne (List.cons_ne_nil _ _),
                hLinSing, List.append_nil, hBmap_last, hb_last_eq]
              rfl
            refine hPermClean.trans ?_
            rw [hFlatFour, hFourPart A_Z' B' hAZ'_ne hB'_ne, hAZ'_last, hAZ'_head,
              hB'_head, hB'_last, ha_head_eq, hLinB']
            simp only [stepClean, hAB, hBA, ↓reduceIte, e_AB,
              Finset.image_insert, Finset.image_singleton, List.append_assoc,
              List.cons_append, List.nil_append, a₀']
            refine List.Perm.append_left _ (List.Perm.cons _ (List.Perm.append_left _ ?_))
            rw [Finset.pair_comm a₀.castSucc (Fin.last N), Finset.pair_comm (Fin.last N) b₀']
            exact List.Perm.swap _ _ []
        · 
          have hLen' : 4 ≤ (A_Z' ++ B_map).length := by
            simp only [A_Z', B_map, List.length_append, List.length_map]
            rw [List.length_append] at hLen4
            omega
          refine ⟨A_Z', B_map, hAZ'_ne, hBmap_ne, hLen', hNodupMap, hAZ'_Z', hBmap_nZ',
            ⟨b_wit', hb_wit'_map, hb_wit'_nZ', hb_wit'_nM'⟩, ?_⟩
          have hRHS : rimCyclicPairEdges (A_Z' ++ B_map) =
              (rimCyclicPairEdges (A_Z ++ B_nonZ)).flatMap stepClean := by
            rw [hFourPart A_Z' B_map hAZ'_ne hBmap_ne, hAZ'_last, hAZ'_head,
              hBmap_head, hBmap_last, hFlatFour]
            simp only [stepClean, hAB, hBA, ↓reduceIte, e_AB, e_BA,
              Finset.image_insert, Finset.image_singleton, List.append_assoc]
          rw [hRHS]
          exact hPermClean
  · 
    intro N tris Z M_mid _hSurf hDisj hArc hSep m hm_M
    have hm_nZ : m ∉ Z := Finset.disjoint_right.mp hDisj hm_M
    obtain ⟨A_Z, B_nonZ, hAZ_ne, hB_ne, _hLen4, hNodup, hAZ_Z, hB_nZ,
      ⟨b_wit, hb_wit_B, _hb_wit_nZ, hb_wit_nM⟩, hPerm_m⟩ := hArc m hm_M
    let a_head : Fin N := A_Z.head hAZ_ne
    let a_last : Fin N := A_Z.getLast hAZ_ne
    let b_head : Fin N := B_nonZ.head hB_ne
    let b_last : Fin N := B_nonZ.getLast hB_ne
    have hAB_in_cyc : ({a_last, b_head} : Finset (Fin N)) ∈ rimCyclicPairEdges (A_Z ++ B_nonZ) := by
      dsimp only [a_last, b_head]
      rw [hFourPart A_Z B_nonZ hAZ_ne hB_ne]
      simp
    have hAB_in_lk := hPerm_m.mem_iff.mpr hAB_in_cyc
    rcases List.mem_map.mp hAB_in_lk with ⟨f₁, hf₁_filt, hf₁_sdiff⟩
    rcases List.mem_filter.mp hf₁_filt with ⟨hf₁_mem, hm_f₁_dec⟩
    have hm_f₁ : m ∈ f₁ := of_decide_eq_true hm_f₁_dec
    have ha_last_f₁ : a_last ∈ f₁ :=
      Finset.sdiff_subset (hf₁_sdiff ▸ Finset.mem_insert_self a_last {b_head})
    have hb_head_f₁ : b_head ∈ f₁ :=
      Finset.sdiff_subset (hf₁_sdiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b_head))
    have hb_head_M : b_head ∈ M_mid :=
      hSep f₁ hf₁_mem a_last ha_last_f₁ b_head hb_head_f₁
        (hAZ_Z _ (List.getLast_mem hAZ_ne)) (hB_nZ _ (List.head_mem hB_ne))
    have hB_len2 : 2 ≤ B_nonZ.length := by
      cases hB1 : B_nonZ with
      | nil => exact absurd hB1 hB_ne
      | cons x xs =>
        cases hB2 : xs with
        | nil =>
          have hhead_x : b_head = x := by dsimp [b_head]; simp [hB1]
          rw [hB1, hB2, List.mem_singleton] at hb_wit_B
          exact absurd (hb_wit_B ▸ hhead_x ▸ hb_head_M) hb_wit_nM
        | cons y ys =>
          simp
    refine ⟨⟨a_last, hAZ_Z _ (List.getLast_mem hAZ_ne), f₁, hf₁_mem, ha_last_f₁, hm_f₁⟩, ?_⟩
    dsimp only
    set tris_Dcomp := tris.filter (fun f => decide (Disjoint f Z))
    set lkEdges := (tris_Dcomp.filter (fun f => decide (m ∈ f))).map (fun f => f \ {m})
    set lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    have hLkFiltEq : ∀ L : List (Finset (Fin N)),
        (((L.filter (fun f => decide (Disjoint f Z))).filter (fun f => decide (m ∈ f))).map
          (fun f => f \ {m})) =
        (((L.filter (fun f => decide (m ∈ f))).map (fun f => f \ {m})).filter
          (fun s => decide (Disjoint s Z))) := by
      intro L
      induction L with
      | nil => rfl
      | cons f fs ihL =>
        by_cases hm_f : m ∈ f
        · have hDisjIff : Disjoint f Z ↔ Disjoint (f \ {m}) Z := by
            constructor
            · exact fun hd => hd.mono_left Finset.sdiff_subset
            · intro hd
              rw [Finset.disjoint_left] at hd ⊢
              intro x hx_f hx_Z
              have hxm : x ≠ m := fun h => hm_nZ (h ▸ hx_Z)
              exact hd (Finset.mem_sdiff.mpr ⟨hx_f, Finset.mem_singleton.not.mpr hxm⟩) hx_Z
          by_cases hd : Disjoint f Z
          · have hd' : Disjoint (f \ {m}) Z := hDisjIff.mp hd
            simp only [List.filter_cons, decide_eq_true hd, decide_eq_true hm_f, ↓reduceIte,
              List.map_cons, decide_eq_true hd', ihL]
          · have hd' : ¬ Disjoint (f \ {m}) Z := fun h => hd (hDisjIff.mpr h)
            simp only [List.filter_cons, decide_eq_false hd, decide_eq_true hm_f,
              Bool.false_eq_true, ↓reduceIte, List.map_cons, decide_eq_false hd', ihL]
        · by_cases hd : Disjoint f Z <;>
            simp only [List.filter_cons, decide_eq_false hm_f, decide_eq_true_eq,
              hd, Bool.false_eq_true, ↓reduceIte, ihL]
    have hPermLk : lkEdges.Perm (linEdges B_nonZ) := by
      have h1 : lkEdges.Perm
          ((rimCyclicPairEdges (A_Z ++ B_nonZ)).filter (fun s => decide (Disjoint s Z))) := by
        dsimp only [lkEdges, tris_Dcomp]
        rw [hLkFiltEq tris]
        exact hPerm_m.filter _
      have hFiltA : (linEdges A_Z).filter (fun s => decide (Disjoint s Z)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro s hs hd_dec
        obtain ⟨x, hx, y, _, rfl⟩ := hMemLin A_Z s hs
        exact Finset.disjoint_left.mp (of_decide_eq_true hd_dec)
          (Finset.mem_insert_self x {y}) (hAZ_Z x hx)
      have hFiltAB : ¬ Disjoint ({A_Z.getLast hAZ_ne, B_nonZ.head hB_ne} : Finset (Fin N)) Z :=
        fun hd => Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
          (hAZ_Z _ (List.getLast_mem hAZ_ne))
      have hFiltBA : ¬ Disjoint ({B_nonZ.getLast hB_ne, A_Z.head hAZ_ne} : Finset (Fin N)) Z :=
        fun hd => Finset.disjoint_left.mp hd
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (hAZ_Z _ (List.head_mem hAZ_ne))
      have hFiltB : (linEdges B_nonZ).filter (fun s => decide (Disjoint s Z)) =
          linEdges B_nonZ := by
        rw [List.filter_eq_self]
        intro s hs
        obtain ⟨x, hx, y, hy, rfl⟩ := hMemLin B_nonZ s hs
        refine decide_eq_true (Finset.disjoint_left.mpr fun u hu hu_Z => ?_)
        rcases Finset.mem_insert.mp hu with rfl | hu_y
        · exact hB_nZ u hx hu_Z
        · rcases Finset.mem_singleton.mp hu_y with rfl
          exact hB_nZ u hy hu_Z
      have hEvalFilt : (rimCyclicPairEdges (A_Z ++ B_nonZ)).filter
          (fun s => decide (Disjoint s Z)) = linEdges B_nonZ := by
        rw [hFourPart A_Z B_nonZ hAZ_ne hB_ne]
        simp only [List.filter_append, List.filter_cons, List.filter_nil,
          hFiltA, hFiltB, decide_eq_false hFiltAB, decide_eq_false hFiltBA,
          Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
      rwa [hEvalFilt] at h1
    rcases List.nodup_append.mp hNodup with ⟨_, hNodB, _⟩
    have hMemVertsLin : ∀ (L : List (Fin N)), 2 ≤ L.length → ∀ u : Fin N,
        (∃ s ∈ linEdges L, u ∈ s) ↔ u ∈ L := by
      intro L
      induction L with
      | nil => intro h; simp at h
      | cons x xs ihL =>
        cases xs with
        | nil => intro h; simp at h
        | cons y ys =>
          intro _ u
          rw [hLinCons2]
          cases ys with
          | nil =>
            rw [hLinSing]
            simp
          | cons z zs =>
            have h2' : 2 ≤ (y :: z :: zs).length := by simp
            simp only [List.mem_cons, exists_eq_or_imp, Finset.mem_insert,
              Finset.mem_singleton, ihL h2' u]
            tauto
    have hLkVertsIff : ∀ u : Fin N, u ∈ lkVerts ↔ u ∈ B_nonZ := by
      intro u
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff : (∃ s ∈ lkEdges, u ∈ s) ↔ (∃ s ∈ linEdges B_nonZ, u ∈ s) :=
        ⟨fun ⟨s, hs, hu⟩ => ⟨s, hPermLk.mem_iff.mp hs, hu⟩,
         fun ⟨s, hs, hu⟩ => ⟨s, hPermLk.mem_iff.mpr hs, hu⟩⟩
      exact hiff.trans (hMemVertsLin B_nonZ hB_len2 u)
    have hm_in_Dcomp : m ∈ surf2Verts N tris_Dcomp := by
      cases hB_form : B_nonZ with
      | nil => rw [hB_form] at hB_len2; simp at hB_len2
      | cons b₁ bs₁ =>
        cases hbs₁ : bs₁ with
        | nil => rw [hB_form, hbs₁] at hB_len2; simp at hB_len2
        | cons b₂ bs₂ =>
          have he_lin : ({b₁, b₂} : Finset (Fin N)) ∈ linEdges B_nonZ := by
            rw [hB_form, hbs₁, hLinCons2]
            exact List.mem_cons_self
          have he_lk : ({b₁, b₂} : Finset (Fin N)) ∈ lkEdges := hPermLk.mem_iff.mpr he_lin
          rcases List.mem_map.mp he_lk with ⟨f₀, hf₀_filt, _⟩
          rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_Dcomp, hm_f₀_dec⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀_Dcomp, of_decide_eq_true hm_f₀_dec⟩
    have hReachHead : ∀ (x : Fin N) (xs : List (Fin N)) (u : Fin N),
        u ∈ x :: xs →
        Relation.ReflTransGen (fun a b => ∃ s ∈ linEdges (x :: xs), a ∈ s ∧ b ∈ s) x u := by
      intro x xs
      induction xs generalizing x with
      | nil =>
        intro u hu
        simp only [List.mem_singleton] at hu
        subst hu
        exact Relation.ReflTransGen.refl
      | cons y ys ih =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu_tail
        · exact Relation.ReflTransGen.refl
        · have hxy : ∃ s ∈ linEdges (x :: y :: ys), x ∈ s ∧ y ∈ s := by
            rw [hLinCons2]
            exact ⟨{x, y}, List.mem_cons_self, Finset.mem_insert_self x {y},
              Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
          have hSubRel : ∀ {a b : Fin N},
              Relation.ReflTransGen (fun p q => ∃ s ∈ linEdges (y :: ys), p ∈ s ∧ q ∈ s) a b →
              Relation.ReflTransGen (fun p q => ∃ s ∈ linEdges (x :: y :: ys), p ∈ s ∧ q ∈ s) a b := by
            intro a b hrel
            induction hrel with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hstep ih_rel =>
              rcases hstep with ⟨s, hs, hp, hq⟩
              refine Relation.ReflTransGen.tail ih_rel ⟨s, ?_, hp, hq⟩
              rw [hLinCons2]
              exact List.mem_cons_of_mem _ hs
          exact Relation.ReflTransGen.head hxy (hSubRel (ih y u hu_tail))
    have hConnLk : IsSimpleGraphConn lkVerts lkEdges := by
      refine ⟨⟨b_head, (hLkVertsIff b_head).mpr (List.head_mem hB_ne)⟩, ?_⟩
      intro u hu v hv
      have hu_B : u ∈ B_nonZ := (hLkVertsIff u).mp hu
      have hv_B : v ∈ B_nonZ := (hLkVertsIff v).mp hv
      have hRelTransf : ∀ {a b : Fin N},
          Relation.ReflTransGen (fun p q => ∃ s ∈ linEdges B_nonZ, p ∈ s ∧ q ∈ s) a b →
          Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) a b := by
        intro a b hrel
        induction hrel with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih_rel =>
          rcases hstep with ⟨s, hs, hp, hq⟩
          exact Relation.ReflTransGen.tail ih_rel ⟨s, hPermLk.mem_iff.mpr hs, hp, hq⟩
      have hRelSymm : ∀ {a b : Fin N},
          Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) a b →
          Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) b a := by
        intro a b hrel
        induction hrel with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih_rel =>
          rcases hstep with ⟨s, hs, hp, hq⟩
          exact Relation.ReflTransGen.head ⟨s, hs, hq, hp⟩ ih_rel
      have hFromHead : ∀ w ∈ B_nonZ,
          Relation.ReflTransGen (fun p q => ∃ s ∈ lkEdges, p ∈ s ∧ q ∈ s) b_head w := by
        intro w hw
        cases hBf : B_nonZ with
        | nil => exact absurd hBf hB_ne
        | cons x xs =>
          have hx : b_head = x := by dsimp [b_head]; simp [hBf]
          rw [hx]
          refine hRelTransf ?_
          rw [hBf] at hw ⊢
          exact hReachHead x xs w hw
      exact Relation.ReflTransGen.trans (hRelSymm (hFromHead u hu_B)) (hFromHead v hv_B)
    have hDegNotMem : ∀ (L : List (Fin N)) (u : Fin N), u ∉ L →
        ((linEdges L).filter (fun s => decide (u ∈ s))).length = 0 := by
      intro L u hu_not
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro s hs hu_dec
      obtain ⟨x, hx, y, hy, rfl⟩ := hMemLin L s hs
      have hu_s : u ∈ ({x, y} : Finset (Fin N)) := of_decide_eq_true hu_dec
      rcases Finset.mem_insert.mp hu_s with rfl | hu_y
      · exact hu_not hx
      · exact hu_not (Finset.mem_singleton.mp hu_y ▸ hy)
    have hDegMem : ∀ (L : List (Fin N)) (hL_ne : L ≠ []), L.Nodup → 2 ≤ L.length →
        ∀ u ∈ L, ((linEdges L).filter (fun s => decide (u ∈ s))).length =
          if u = L.head hL_ne ∨ u = L.getLast hL_ne then 1 else 2 := by
      intro L
      induction L with
      | nil => intro h; exact absurd rfl h
      | cons x xs ihL =>
        cases xs with
        | nil => intro _ _ hlen; simp at hlen
        | cons y ys =>
          intro hL_ne hNodL hlenL u hu_L
          cases ys with
          | nil =>
            rw [hLinCons2, hLinSing]
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu_L
            have hu_in_pair : decide (u ∈ ({x, y} : Finset (Fin N))) = true := by
              rcases hu_L with rfl | rfl <;> simp
            have hu_end : u = ([x, y] : List (Fin N)).head hL_ne ∨
                u = ([x, y] : List (Fin N)).getLast hL_ne := by
              rcases hu_L with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
            simp only [List.filter_cons, hu_in_pair, ↓reduceIte, List.filter_nil,
              List.length_singleton, hu_end]
          | cons z zs =>
            set B' : List (Fin N) := y :: z :: zs
            have hB'_ne : B' ≠ [] := List.cons_ne_nil _ _
            have hB'_len2 : 2 ≤ B'.length := by simp [B']
            rcases List.nodup_cons.mp hNodL with ⟨hx_not_B', hNodB'⟩
            rcases List.nodup_cons.mp hNodB' with ⟨hy_not_zzs, _⟩
            have hy_ne_last : y ≠ B'.getLast hB'_ne := by
              intro hEq
              have hlast_in : B'.getLast hB'_ne ∈ z :: zs := List.getLast_mem (List.cons_ne_nil z zs)
              exact hy_not_zzs (hEq ▸ hlast_in)
            have hLastEq : (x :: B').getLast hL_ne = B'.getLast hB'_ne := rfl
            have hHeadEq : (x :: B').head hL_ne = x := rfl
            change ((linEdges (x :: y :: z :: zs)).filter (fun s => decide (u ∈ s))).length =
              if u = (x :: B').head hL_ne ∨ u = (x :: B').getLast hL_ne then 1 else 2
            rw [hLinCons2, List.filter_cons, hHeadEq, hLastEq]
            change (if decide (u ∈ ({x, y} : Finset (Fin N))) then
                ({x, y} :: (linEdges B').filter (fun s => decide (u ∈ s)))
              else (linEdges B').filter (fun s => decide (u ∈ s))).length = _
            by_cases hux : u = x
            · rw [hux]
              have hx_in : decide (x ∈ ({x, y} : Finset (Fin N))) = true :=
                decide_eq_true (Finset.mem_insert_self x {y})
              rw [hx_in]
              simp only [↓reduceIte, List.length_cons, hDegNotMem B' x hx_not_B', true_or]
            · have hu_B' : u ∈ B' := by
                rcases List.mem_cons.mp hu_L with rfl | htail
                · exact absurd rfl hux
                · exact htail
              have hIH := ihL hB'_ne hNodB' hB'_len2 u hu_B'
              have hHeadB' : B'.head hB'_ne = y := rfl
              rw [hHeadB'] at hIH
              by_cases huy : u = y
              · rw [huy] at hux hIH ⊢
                have hy_in : decide (y ∈ ({x, y} : Finset (Fin N))) = true :=
                  decide_eq_true (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
                rw [hy_in]
                simp only [↓reduceIte, List.length_cons, hIH, true_or, hux, hy_ne_last, or_self]
              · have huy_not : decide (u ∈ ({x, y} : Finset (Fin N))) = false := by
                  refine decide_eq_false fun hmem => ?_
                  rcases Finset.mem_insert.mp hmem with rfl | hmem'
                  · exact hux rfl
                  · exact huy (Finset.mem_singleton.mp hmem')
                rw [huy_not]
                simp only [Bool.false_eq_true, ↓reduceIte, hIH, hux, huy, false_or]
    have hDegEq : ∀ u : Fin N,
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
        ((linEdges B_nonZ).filter (fun s => decide (u ∈ s))).length :=
      fun u => (hPermLk.filter _).length_eq
    have hFilterDeg1 : lkVerts.filter (fun u =>
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
        ({b_head, b_last} : Finset (Fin N)) := by
      ext u
      simp only [Finset.mem_filter, hLkVertsIff, hDegEq, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hu_B, hdeg1⟩
        rw [hDegMem B_nonZ hB_ne hNodB hB_len2 u hu_B] at hdeg1
        split_ifs at hdeg1 with hend
        · exact hend
        · omega
      · rintro (rfl | rfl)
        · have hm_h : b_head ∈ B_nonZ := List.head_mem hB_ne
          refine ⟨hm_h, ?_⟩
          rw [hDegMem B_nonZ hB_ne hNodB hB_len2 b_head hm_h]
          simp [b_head]
        · have hm_l : b_last ∈ B_nonZ := List.getLast_mem hB_ne
          refine ⟨hm_l, ?_⟩
          rw [hDegMem B_nonZ hB_ne hNodB hB_len2 b_last hm_l]
          simp [b_last]
    have hEndsNe : b_head ≠ b_last := by
      cases hB1 : B_nonZ with
      | nil => exact absurd hB1 hB_ne
      | cons x xs =>
        cases hB2 : xs with
        | nil => rw [hB1, hB2] at hB_len2; simp at hB_len2
        | cons y ys =>
          have hNod' : (x :: y :: ys).Nodup := by rwa [hB1, hB2] at hNodB
          have hx_not : x ∉ y :: ys := (List.nodup_cons.mp hNod').1
          have hh : b_head = x := by dsimp [b_head]; simp [hB1]
          have hl : b_last = (y :: ys).getLast (List.cons_ne_nil y ys) := by
            dsimp [b_last]; simp [hB1, hB2]
          rw [hh, hl]
          intro hEq
          exact hx_not (hEq ▸ List.getLast_mem (List.cons_ne_nil y ys))
    refine ⟨hm_in_Dcomp, hConnLk, ?_, ?_⟩
    · rw [hFilterDeg1]
      exact Finset.card_pair hEndsNe
    · intro u hu_lk
      have hu_B : u ∈ B_nonZ := (hLkVertsIff u).mp hu_lk
      rw [hDegEq u, hDegMem B_nonZ hB_ne hNodB hB_len2 u hu_B]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl

