import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part19
import Submission.ConwayDiagram.SharedPL.Part20

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem nobs_unit_slab_kuhn_prism_cap : ∀ (hWind : WindingEngineSpec) (hMeisters : MeistersParabolaProp)
      (P_dom₀ P_tgt₀ vDom vTgt : List (ℝ × ℝ))
      (σ₂ : ℤ) (centStart : ℕ) (intDom intTgt : List (ℝ × ℝ))
      (idxTris : List (ℕ × ℕ × ℕ)) (φ φ_inv : ℝ × ℝ → ℝ × ℝ)
      (ε_slab : ℝ),
      IsSimplePoly2D P_dom₀ →
      IsSimplePoly2D P_tgt₀ →
      P_dom₀.length = P_tgt₀.length →
      IsPairedPolyWitness P_dom₀ P_tgt₀ σ₂ centStart intDom intTgt idxTris φ φ_inv →
      0 < ε_slab →
      vDom.length = P_dom₀.length →
      vTgt.length = P_tgt₀.length →
      (∀ k : Fin P_dom₀.length,
        let k1 := (k.val + 1) % P_dom₀.length
        (∃ ν_d : ℝ,
          vDom.getD k1 (0, 0) - vDom.getD k.val (0, 0) =
            ν_d • (P_dom₀.getD k1 (0, 0) - P_dom₀.getD k.val (0, 0))) ∧
        (∃ ν_t : ℝ,
          vTgt.getD k1 (0, 0) - vTgt.getD k.val (0, 0) =
            ν_t • (P_tgt₀.getD k1 (0, 0) - P_tgt₀.getD k.val (0, 0)))) →
      (∀ s ∈ Set.Icc (0 : ℝ) ε_slab,
        let Pd := List.zipWith (fun p v => p + s • v) P_dom₀ vDom
        let Pt := List.zipWith (fun p v => p + s • v) P_tgt₀ vTgt
        IsSimplePoly2D Pd ∧
        (∀ x : ℝ × ℝ, x ∉ polyEdgeSet2D Pd → wRay Pd x = 0 ∨ wRay Pd x = 1) ∧
        IsSimplePoly2D Pt) →
      ∃ ε_half ∈ Set.Ioc (0 : ℝ) ε_slab,
        ∀ s ∈ Set.Ioc (0 : ℝ) ε_half, ∀ (z₀ slope_z : ℝ), slope_z ≠ 0 →
          (let Pd_t : ℝ → List (ℝ × ℝ) := fun t => List.zipWith (fun p v => p + (s * t) • v) P_dom₀ vDom
           let Pt_t : ℝ → List (ℝ × ℝ) := fun t => List.zipWith (fun p v => p + (s * t) • v) P_tgt₀ vTgt
           let D_half : Set R3 := {x : R3 | x 2 ∈ Set.Icc (0 : ℝ) 1 ∧ (x 0, x 1) ∈ jordanDisk2D (Pd_t (x 2))}
           ∃ (cells_half : List PolyCell3) (Ψ_half : R3 → R3),
             IsPolyCellPartition D_half cells_half ∧
             IsPiecewiseAffineMapOn D_half Ψ_half ∧
             Set.InjOn Ψ_half D_half ∧
             (∀ x ∈ D_half,
               ((Ψ_half x) 0, (Ψ_half x) 1) ∈ jordanDisk2D (Pt_t (x 2)) ∧
               (Ψ_half x) 2 = z₀ + slope_z * (x 2)) ∧
             (∀ p ∈ jordanDisk2D P_dom₀, Ψ_half (mkCubePt p 0) = mkCubePt (φ p) z₀) ∧
             (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin P_dom₀.length,
               let k1 := (k.val + 1) % P_dom₀.length
               ∀ w ∈ segment ℝ ((Pt_t t).getD k.val (0, 0)) ((Pt_t t).getD k1 (0, 0)),
                 ∃ p ∈ segment ℝ ((Pd_t t).getD k.val (0, 0)) ((Pd_t t).getD k1 (0, 0)),
                   Ψ_half (mkCubePt p t) = mkCubePt w (z₀ + slope_z * t)) ∧
             (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin P_dom₀.length,
               let k1 := (k.val + 1) % P_dom₀.length
               ∀ p ∈ segment ℝ ((Pd_t t).getD k.val (0, 0)) ((Pd_t t).getD k1 (0, 0)),
                 ∃ w ∈ segment ℝ ((Pt_t t).getD k.val (0, 0)) ((Pt_t t).getD k1 (0, 0)),
                   Ψ_half (mkCubePt p t) = mkCubePt w (z₀ + slope_z * t)) ∧
             (∀ k : Fin P_dom₀.length,
               let k1 := (k.val + 1) % P_dom₀.length
               ∀ A : R3 →ᵃ[ℝ] R3,
                 A (mkCubePt (P_dom₀.getD k.val (0, 0)) 0) = mkCubePt (P_tgt₀.getD k.val (0, 0)) z₀ →
                 A (mkCubePt (P_dom₀.getD k1 (0, 0)) 0) = mkCubePt (P_tgt₀.getD k1 (0, 0)) z₀ →
                 A (mkCubePt ((Pd_t 1).getD k.val (0, 0)) 1) = mkCubePt ((Pt_t 1).getD k.val (0, 0)) (z₀ + slope_z) →
                 A (mkCubePt ((Pd_t 1).getD k1 (0, 0)) 1) = mkCubePt ((Pt_t 1).getD k1 (0, 0)) (z₀ + slope_z) →
                 ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1,
                   let x_seg := mkCubePt ((1 - α) • (Pd_t t).getD k.val (0, 0) + α • (Pd_t t).getD k1 (0, 0)) t
                   Ψ_half x_seg = A x_seg)) :=
by
  classical
  intro _hWind _hMeisters P_dom₀ P_tgt₀ vDom vTgt σ₂ centStart intDom intTgt
    idxTris φ φ_inv ε_slab
    hSimp_dom0 hSimp_tgt0 hLen_dom_tgt hWit hε_slab hvDom_len hvTgt_len
    hEdgePar hSlices

  
  
  
  let ν_dom : Fin P_dom₀.length → ℝ := fun k => Classical.choose (hEdgePar k).1
  let ν_tgt : Fin P_dom₀.length → ℝ := fun k => Classical.choose (hEdgePar k).2
  have hν_dom_spec : ∀ k : Fin P_dom₀.length,
      let k1 := (k.val + 1) % P_dom₀.length
      vDom.getD k1 (0, 0) - vDom.getD k.val (0, 0) =
        (ν_dom k) • (P_dom₀.getD k1 (0, 0) - P_dom₀.getD k.val (0, 0)) :=
    fun k => Classical.choose_spec (hEdgePar k).1
  have hν_tgt_spec : ∀ k : Fin P_dom₀.length,
      let k1 := (k.val + 1) % P_dom₀.length
      vTgt.getD k1 (0, 0) - vTgt.getD k.val (0, 0) =
        (ν_tgt k) • (P_tgt₀.getD k1 (0, 0) - P_tgt₀.getD k.val (0, 0)) :=
    fun k => Classical.choose_spec (hEdgePar k).2

  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun _ _ => rfl
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun _ _ => rfl
  have hMk_2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl
  have hMk_self : ∀ x : R3, mkCubePt (x 0, x 1) (x 2) = x := by
    intro x; ext i; fin_cases i <;> rfl
  have hMk_lin3 : ∀ (c₀ c₁ c₂ : ℝ) (p₀ p₁ p₂ : ℝ × ℝ) (z₀ z₁ z₂ : ℝ),
      c₀ • mkCubePt p₀ z₀ + c₁ • mkCubePt p₁ z₁ + c₂ • mkCubePt p₂ z₂ =
        mkCubePt (c₀ • p₀ + c₁ • p₁ + c₂ • p₂) (c₀ * z₀ + c₁ * z₁ + c₂ * z₂) := by
    intro c₀ c₁ c₂ p₀ p₁ p₂ z₀ z₁ z₂
    ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3, smul_eq_mul]

  have hCont_mk_z : ∀ t : ℝ, Continuous (fun p : ℝ × ℝ => mkCubePt p t) := by
    intro t
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p tl ih =>
      have hEq : polyCellSet (p :: tl) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet tl := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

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

  have hSegAvoid : ∀ (p₀ : ℝ × ℝ) (ρ : ℝ), 0 < ρ →
      ∀ (segs : List ((ℝ × ℝ) × (ℝ × ℝ))),
        ∃ p : ℝ × ℝ, dist p p₀ < ρ ∧ ∀ e ∈ segs, p ∉ segment ℝ e.1 e.2 := by
    intro p₀ ρ hρ segs
    let lineOf : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun e =>
      if e.1 = e.2 then ((0, 1), e.1.2)
      else ((-(e.2.2 - e.1.2), e.2.1 - e.1.1), -(e.2.2 - e.1.2) * e.1.1 + (e.2.1 - e.1.1) * e.1.2)
    have hSegOnLine : ∀ e : (ℝ × ℝ) × (ℝ × ℝ),
        ((lineOf e).1.1 ≠ 0 ∨ (lineOf e).1.2 ≠ 0) ∧
        ∀ q ∈ segment ℝ e.1 e.2,
          (lineOf e).1.1 * q.1 + (lineOf e).1.2 * q.2 = (lineOf e).2 := by
      intro e
      by_cases hEq : e.1 = e.2
      · simp only [lineOf, hEq, ↓reduceIte]
        refine ⟨Or.inr one_ne_zero, ?_⟩
        rintro q ⟨u, v, _, _, huv, rfl⟩
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        calc 0 * (u * e.2.1 + v * e.2.1) + 1 * (u * e.2.2 + v * e.2.2)
            = (u + v) * e.2.2 := by ring
          _ = e.2.2 := by rw [huv, one_mul]
      · simp only [lineOf, hEq, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · by_contra hBoth
          apply hEq
          ext <;> linarith [not_or.mp hBoth |>.1 |> not_ne_iff.mp,
                            not_or.mp hBoth |>.2 |> not_ne_iff.mp]
        · rintro q ⟨u, v, _, _, huv, rfl⟩
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
          have hu : u = 1 - v := by linarith
          rw [hu]; ring
    let lines := segs.map lineOf
    let badTheta : Finset ℝ := (lines.toFinset).image (fun l => -l.1.1 / l.1.2)
    let candTheta : Finset ℝ := (Finset.range (lines.length + 1)).image (fun k : ℕ => (k : ℝ))
    have hCardTheta : badTheta.card < candTheta.card := by
      have h1 : badTheta.card ≤ lines.length :=
        le_trans Finset.card_image_le (List.toFinset_card_le lines)
      have h2 : candTheta.card = lines.length + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega
    obtain ⟨θ, _, hθ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hCardTheta
    have hSlopeNe : ∀ l ∈ lines, l.1.1 + l.1.2 * θ ≠ 0 := by
      intro l hl hZero
      by_cases hl2 : l.1.2 = 0
      · rw [hl2, zero_mul, add_zero] at hZero
        rcases List.mem_map.mp hl with ⟨e, _, rfl⟩
        rcases (hSegOnLine e).1 with h1 | h2
        · exact h1 hZero
        · exact h2 hl2
      · apply hθ_not
        refine Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, ?_⟩
        rw [div_eq_iff hl2]; linarith
    let r_max : ℝ := ρ / (2 * (1 + |θ|))
    have hrmax_pos : 0 < r_max := div_pos hρ (by positivity)
    let badS : Finset ℝ := (lines.toFinset).image
      (fun l => (l.2 - (l.1.1 * p₀.1 + l.1.2 * p₀.2)) / (l.1.1 + l.1.2 * θ))
    let candS : Finset ℝ := (Finset.range (lines.length + 1)).image
      (fun k : ℕ => ((k : ℝ) + 1) / ((lines.length : ℝ) + 2) * r_max)
    have hInjS : Function.Injective
        (fun k : ℕ => ((k : ℝ) + 1) / ((lines.length : ℝ) + 2) * r_max) := by
      intro a b hab
      have hden : ((lines.length : ℝ) + 2) ≠ 0 := by positivity
      have h1 : ((a : ℝ) + 1) / ((lines.length : ℝ) + 2) =
          ((b : ℝ) + 1) / ((lines.length : ℝ) + 2) := mul_right_cancel₀ (ne_of_gt hrmax_pos) hab
      have h2 : (a : ℝ) + 1 = (b : ℝ) + 1 := (div_left_inj' hden).mp h1
      have h3 : (a : ℝ) = (b : ℝ) := by linarith
      exact Nat.cast_injective h3
    have hCardS : badS.card < candS.card := by
      have h1 : badS.card ≤ lines.length :=
        le_trans Finset.card_image_le (List.toFinset_card_le lines)
      have h2 : candS.card = lines.length + 1 := by
        rw [Finset.card_image_of_injective _ hInjS, Finset.card_range]
      omega
    obtain ⟨s, hs_mem, hs_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hCardS
    rcases Finset.mem_image.mp hs_mem with ⟨k, hk_mem, rfl⟩
    have hk_lt : k < lines.length + 1 := Finset.mem_range.mp hk_mem
    have hfrac_pos : 0 < ((k : ℝ) + 1) / ((lines.length : ℝ) + 2) := by positivity
    have hfrac_le1 : ((k : ℝ) + 1) / ((lines.length : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hk_le : (k : ℝ) ≤ (lines.length : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hk_lt
      linarith
    let s₀ : ℝ := ((k : ℝ) + 1) / ((lines.length : ℝ) + 2) * r_max
    have hs₀_pos : 0 < s₀ := mul_pos hfrac_pos hrmax_pos
    have hs₀_le : s₀ ≤ r_max := by nlinarith
    refine ⟨p₀ + s₀ • ((1 : ℝ), θ), ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, Prod.norm_def]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, Real.norm_eq_abs]
      have habs_s : |s₀| = s₀ := abs_of_pos hs₀_pos
      have h1 : |s₀| ≤ s₀ * (1 + |θ|) := by rw [habs_s]; nlinarith [abs_nonneg θ]
      have h2 : |s₀ * θ| ≤ s₀ * (1 + |θ|) := by rw [abs_mul, habs_s]; nlinarith [abs_nonneg θ]
      have hmax : max (|s₀|) (|s₀ * θ|) ≤ r_max * (1 + |θ|) :=
        le_trans (max_le h1 h2) (mul_le_mul_of_nonneg_right hs₀_le (by positivity))
      have hr_eq : r_max * (1 + |θ|) = ρ / 2 := by dsimp only [r_max]; field_simp
      linarith
    · intro e he hp_seg
      have hl_mem : lineOf e ∈ lines := List.mem_map_of_mem he
      have hOn := (hSegOnLine e).2 _ hp_seg
      apply hs_not
      refine Finset.mem_image.mpr ⟨lineOf e, List.mem_toFinset.mpr hl_mem, ?_⟩
      have hNe := hSlopeNe (lineOf e) hl_mem
      rw [div_eq_iff hNe]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_one] at hOn
      dsimp only [s₀] at hOn; linarith

  have hBaryTransfer : ∀ {K : ℕ} (V₁ V₂ : Fin K → ℝ × ℝ)
      (tris : List (Fin K × Fin K × Fin K)),
      (∀ τ ∈ tris, det2D (V₁ τ.2.1 - V₁ τ.1) (V₁ τ.2.2 - V₁ τ.1) ≠ 0) →
      (∀ τ₁ ∈ tris, ∀ τ₂ ∈ tris,
        triHull2D (V₁ τ₁.1, V₁ τ₁.2.1, V₁ τ₁.2.2) ∩
          triHull2D (V₁ τ₂.1, V₁ τ₂.2.1, V₁ τ₂.2.2) =
        convexHull ℝ (V₁ '' (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}))) →
      ∀ {τ₁ τ₂ : Fin K × Fin K × Fin K}, τ₁ ∈ tris → τ₂ ∈ tris →
      ∀ {α₀ α₁ α₂ β₀ β₁ β₂ : ℝ},
        0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        0 ≤ β₀ → 0 ≤ β₁ → 0 ≤ β₂ → β₀ + β₁ + β₂ = 1 →
        α₀ • V₁ τ₁.1 + α₁ • V₁ τ₁.2.1 + α₂ • V₁ τ₁.2.2 =
          β₀ • V₁ τ₂.1 + β₁ • V₁ τ₂.2.1 + β₂ • V₁ τ₂.2.2 →
        α₀ • V₂ τ₁.1 + α₁ • V₂ τ₁.2.1 + α₂ • V₂ τ₁.2.2 =
          β₀ • V₂ τ₂.1 + β₁ • V₂ τ₂.2.1 + β₂ • V₂ τ₂.2.2 := by
    intro K V₁ V₂ tris hDet hInter τ₁ τ₂ hτ₁ hτ₂
      α₀ α₁ α₂ β₀ β₁ β₂ hα₀ hα₁ hα₂ hα hβ₀ hβ₁ hβ₂ hβ hEq
    let gOf : (Fin K × Fin K × Fin K) → ℝ × ℝ → ℝ × ℝ := fun τ q =>
      let A := V₁ τ.1; let B := V₁ τ.2.1; let C := V₁ τ.2.2
      let D := det2D (B - A) (C - A)
      let b₁ := det2D (q - A) (C - A) / D
      let b₂ := det2D (B - A) (q - A) / D
      let b₀ := 1 - b₁ - b₂
      b₀ • V₂ τ.1 + b₁ • V₂ τ.2.1 + b₂ • V₂ τ.2.2
    have hgEval : ∀ {τ : Fin K × Fin K × Fin K}, τ ∈ tris →
        ∀ (c₀ c₁ c₂ : ℝ), c₀ + c₁ + c₂ = 1 →
        gOf τ (c₀ • V₁ τ.1 + c₁ • V₁ τ.2.1 + c₂ • V₁ τ.2.2) =
          c₀ • V₂ τ.1 + c₁ • V₂ τ.2.1 + c₂ • V₂ τ.2.2 := by
      intro τ hτ c₀ c₁ c₂ hsum
      let A := V₁ τ.1; let B := V₁ τ.2.1; let C := V₁ τ.2.2
      let D := det2D (B - A) (C - A)
      have hD : D ≠ 0 := hDet τ hτ
      have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith
      let q := c₀ • A + c₁ • B + c₂ • C
      have hn1 : det2D (q - A) (C - A) = c₁ * D := by
        dsimp only [q, A, B, C, D, det2D]; rw [hc₀]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
      have hn2 : det2D (B - A) (q - A) = c₂ * D := by
        dsimp only [q, A, B, C, D, det2D]; rw [hc₀]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
      change (1 - det2D (q - A) (C - A) / D - det2D (B - A) (q - A) / D) • V₂ τ.1 +
          (det2D (q - A) (C - A) / D) • V₂ τ.2.1 +
          (det2D (B - A) (q - A) / D) • V₂ τ.2.2 =
        c₀ • V₂ τ.1 + c₁ • V₂ τ.2.1 + c₂ • V₂ τ.2.2
      rw [hn1, hn2, mul_div_cancel_right₀ c₁ hD, mul_div_cancel_right₀ c₂ hD, ← hc₀]
    have hgAff : ∀ (τ : Fin K × Fin K × Fin K) (x y : ℝ × ℝ) (u v : ℝ),
        u + v = 1 → gOf τ (u • x + v • y) = u • gOf τ x + v • gOf τ y := by
      intro τ x y u v huv
      have hu : u = 1 - v := by linarith
      dsimp only [gOf, det2D, div_eq_mul_inv]; rw [hu]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    let E : Set (ℝ × ℝ) := {q : ℝ × ℝ | gOf τ₁ q = gOf τ₂ q}
    have hConvE : Convex ℝ E := by
      intro x hx y hy u v _ _ huv
      change gOf τ₁ (u • x + v • y) = gOf τ₂ (u • x + v • y)
      rw [hgAff τ₁ x y u v huv, hgAff τ₂ x y u v huv, hx, hy]
    have hSubE : V₁ '' (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}) ⊆ E := by
      rintro _ ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
      have h1 : gOf τ₁ (V₁ w) = V₂ w := by
        rcases hw₁ with rfl | rfl | rfl
        · simpa using hgEval hτ₁ 1 0 0 (by norm_num)
        · simpa using hgEval hτ₁ 0 1 0 (by norm_num)
        · simpa using hgEval hτ₁ 0 0 1 (by norm_num)
      have h2 : gOf τ₂ (V₁ w) = V₂ w := by
        rcases hw₂ with rfl | rfl | rfl
        · simpa using hgEval hτ₂ 1 0 0 (by norm_num)
        · simpa using hgEval hτ₂ 0 1 0 (by norm_num)
        · simpa using hgEval hτ₂ 0 0 1 (by norm_num)
      exact h1.trans h2.symm
    let p := α₀ • V₁ τ₁.1 + α₁ • V₁ τ₁.2.1 + α₂ • V₁ τ₁.2.2
    have hp₁ : p ∈ triHull2D (V₁ τ₁.1, V₁ τ₁.2.1, V₁ τ₁.2.2) :=
      (hTriHull_iff _ _ _ p).mpr ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
    have hp₂ : p ∈ triHull2D (V₁ τ₂.1, V₁ τ₂.2.1, V₁ τ₂.2.2) :=
      (hTriHull_iff _ _ _ p).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hEq⟩
    have hp_inter : p ∈ convexHull ℝ
        (V₁ '' (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2})) := by
      rw [← hInter τ₁ hτ₁ τ₂ hτ₂]; exact ⟨hp₁, hp₂⟩
    have hpE : gOf τ₁ p = gOf τ₂ p := convexHull_min hSubE hConvE hp_inter
    calc α₀ • V₂ τ₁.1 + α₁ • V₂ τ₁.2.1 + α₂ • V₂ τ₁.2.2
        = gOf τ₁ p := (hgEval hτ₁ α₀ α₁ α₂ hα).symm
      _ = gOf τ₂ (β₀ • V₁ τ₂.1 + β₁ • V₁ τ₂.2.1 + β₂ • V₁ τ₂.2.2) := by
            dsimp only [p] at hpE; rw [hpE, hEq]
      _ = β₀ • V₂ τ₂.1 + β₁ • V₂ τ₂.2.1 + β₂ • V₂ τ₂.2.2 :=
            hgEval hτ₂ β₀ β₁ β₂ hβ

  have hFlatMapDisj : ∀ {α β : Type} (L : List α) (f : α → List β),
      (L.flatMap f).Nodup →
      ∀ {i j : Fin L.length}, i ≠ j →
      ∀ {e : β}, e ∈ f (L[i.val]'i.isLt) → e ∈ f (L[j.val]'j.isLt) → False := by
    intro α β L f hNodup i j hij e hei hej
    have hAux : ∀ (M : List α), (M.flatMap f).Nodup →
        ∀ (a b : ℕ) (ha : a < M.length) (hb : b < M.length), a ≠ b →
        ∀ x : β, x ∈ f (M[a]'ha) → x ∉ f (M[b]'hb) := by
      intro M
      induction M with
      | nil => intro _ _ _ ha; exact absurd ha (Nat.not_lt_zero _)
      | cons hd tl ih =>
        intro hN a b ha hb hab x hxa hxb
        rw [List.flatMap_cons, List.nodup_append] at hN
        rcases hN with ⟨_, hN_tl, hDisj⟩
        cases a with
        | zero =>
          cases b with
          | zero => exact hab rfl
          | succ b' =>
            have hb' : b' < tl.length := Nat.lt_of_succ_lt_succ hb
            exact hDisj x hxa x (List.mem_flatMap.mpr ⟨tl[b']'hb', List.getElem_mem _, hxb⟩) rfl
        | succ a' =>
          cases b with
          | zero =>
            have ha' : a' < tl.length := Nat.lt_of_succ_lt_succ ha
            exact hDisj x hxb x (List.mem_flatMap.mpr ⟨tl[a']'ha', List.getElem_mem _, hxa⟩) rfl
          | succ b' =>
            exact ih hN_tl a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
              (fun h => hab (congrArg Nat.succ h)) x hxa hxb
    exact hAux L hNodup i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h)) e hei hej

  have hSubdivLenEq2 : ∀ (Q₁ Q₂ : List (ℝ × ℝ)) (sub₁ sub₂ : ℕ → List ℝ),
      Q₁.length = Q₂.length →
      (∀ m < Q₁.length, (sub₁ m).length = (sub₂ m).length) →
      (subdivPoly2D Q₁ sub₁).length = (subdivPoly2D Q₂ sub₂).length := by
    intro Q₁ Q₂ sub₁ sub₂ hLenEq hSubEq
    unfold subdivPoly2D
    rw [List.length_flatMap, List.length_flatMap]
    congr 1
    apply List.ext_getElem
    · simp [hLenEq]
    · intro i hi1 hi2
      simp only [List.length_map, List.length_finRange] at hi1
      simp [hSubEq i hi1]

  
  
  
  have hWitCopy := hWit
  rcases hWit with ⟨hσ₂_cases, hCentLt, hIntTgtLen, hIdxNe, hIdxNodup, hIdxBounds,
    hConfDom, hDetTgtMap, _hPWTgt, _hInterBoth, _hInjDom, _hInjTgt, hCov_dom0, _hCov_tgt0,
    hBdryTwin, _hIntTwin, _hFanInt, _hFanBdry, _hContφ, _hContφInv, hMaps_φ0, _hMapsφInv,
    hLeft_φ0, _hRight_φ0, hBary_φ0, _hEdge_φ0⟩

  let R := intDom.length
  let M := P_dom₀.length
  have hM3 : 3 ≤ M := hSimp_dom0.1
  have hM_pos : 0 < M := by omega

  let velDom : ℕ → ℝ × ℝ := fun w =>
    if w < R then (0, 0) else vDom.getD (w - R) (0, 0)
  let velTgt : ℕ → ℝ × ℝ := fun w =>
    if w < R then (0, 0) else vTgt.getD (w - R) (0, 0)

  have hEvalFlowDom : ∀ (w : ℕ), w < R + M → ∀ (r : ℝ),
      evalIdxVert2D intDom (List.zipWith (fun p v => p + r • v) P_dom₀ vDom) w =
        evalIdxVert2D intDom P_dom₀ w + r • velDom w := by
    intro w hw r
    unfold evalIdxVert2D
    dsimp only [velDom, R, M] at hw ⊢
    by_cases hwR : w < intDom.length
    · simp [hwR]
    · have hk : w - intDom.length < P_dom₀.length := by omega
      have hk_v : w - intDom.length < vDom.length := hvDom_len ▸ hk
      have hk_z : w - intDom.length <
          (List.zipWith (fun p v => p + r • v) P_dom₀ vDom).length := by
        simp [hvDom_len, hk]
      simp only [hwR, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk_v,
        List.getElem?_eq_getElem hk_z, Option.getD_some, List.getElem_zipWith]

  have hEvalFlowTgt : ∀ (w : ℕ), w < R + M → ∀ (r : ℝ),
      evalIdxVert2D intTgt (List.zipWith (fun p v => p + r • v) P_tgt₀ vTgt) w =
        evalIdxVert2D intTgt P_tgt₀ w + r • velTgt w := by
    intro w hw r
    unfold evalIdxVert2D
    dsimp only [velTgt, R, M] at hw ⊢
    rw [hIntTgtLen]
    by_cases hwR : w < intDom.length
    · simp [hwR]
    · have hk : w - intDom.length < P_tgt₀.length := by rw [← hLen_dom_tgt]; omega
      have hk_v : w - intDom.length < vTgt.length := hvTgt_len ▸ hk
      have hk_z : w - intDom.length <
          (List.zipWith (fun p v => p + r • v) P_tgt₀ vTgt).length := by
        simp [hvTgt_len, hk]
      simp only [hwR, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk_v,
        List.getElem?_eq_getElem hk_z, Option.getD_some, List.getElem_zipWith]

  have hIdxVertLt : ∀ τ ∈ idxTris,
      τ.1 < R + M ∧ τ.2.1 < R + M ∧ τ.2.2 < R + M ∧
      (if τ.2.1 < τ.2.2 then τ.2.1 else τ.2.2) < R + M := by
    intro τ hτ
    obtain ⟨_, hc2, hu, hv, _⟩ := hIdxBounds τ hτ
    have hc_lt : τ.1 < R + M := by dsimp [R, M]; omega
    have hu_lt : τ.2.1 < R + M := by dsimp [R, M] at hCentLt hu ⊢; omega
    have hv_lt : τ.2.2 < R + M := by dsimp [R, M] at hCentLt hv ⊢; omega
    exact ⟨hc_lt, hu_lt, hv_lt, by split_ifs <;> assumption⟩

  have hEvScale : ∀ᶠ r in nhds (0 : ℝ),
      ∀ k : Fin P_dom₀.length,
        (1 / 2 : ℝ) < 1 + r * ν_dom k ∧ (1 / 2 : ℝ) < 1 + r * ν_tgt k := by
    rw [Filter.eventually_all]
    intro k
    have hc1 : Continuous (fun r : ℝ => 1 + r * ν_dom k) := by fun_prop
    have hc2 : Continuous (fun r : ℝ => 1 + r * ν_tgt k) := by fun_prop
    have hev1 : ∀ᶠ r in nhds (0 : ℝ), (1 / 2 : ℝ) < 1 + r * ν_dom k :=
      (isOpen_lt continuous_const hc1).mem_nhds (by show (1 / 2 : ℝ) < 1 + 0 * ν_dom k; norm_num)
    have hev2 : ∀ᶠ r in nhds (0 : ℝ), (1 / 2 : ℝ) < 1 + r * ν_tgt k :=
      (isOpen_lt continuous_const hc2).mem_nhds (by show (1 / 2 : ℝ) < 1 + 0 * ν_tgt k; norm_num)
    exact hev1.and hev2

  have hEvDets : ∀ᶠ r in nhds (0 : ℝ),
      ∀ i : Fin idxTris.length,
        let τ := idxTris[i.val]'i.isLt
        let Pd_r := List.zipWith (fun p v => p + r • v) P_dom₀ vDom
        let Pt_r := List.zipWith (fun p v => p + r • v) P_tgt₀ vTgt
        let c := τ.1; let u := τ.2.1; let v := τ.2.2
        let m_uv := if u < v then u else v
        let cd₀ := evalIdxVert2D intDom P_dom₀ c
        let ud₀ := evalIdxVert2D intDom P_dom₀ u
        let vd₀ := evalIdxVert2D intDom P_dom₀ v
        let md₀ := evalIdxVert2D intDom P_dom₀ m_uv
        let cd₁ := evalIdxVert2D intDom Pd_r c
        let ud₁ := evalIdxVert2D intDom Pd_r u
        let vd₁ := evalIdxVert2D intDom Pd_r v
        let ct₀ := evalIdxVert2D intTgt P_tgt₀ c
        let ut₀ := evalIdxVert2D intTgt P_tgt₀ u
        let vt₀ := evalIdxVert2D intTgt P_tgt₀ v
        let mt₀ := evalIdxVert2D intTgt P_tgt₀ m_uv
        let ct₁ := evalIdxVert2D intTgt Pt_r c
        let ut₁ := evalIdxVert2D intTgt Pt_r u
        let vt₁ := evalIdxVert2D intTgt Pt_r v
        0 < det2D (ud₀ - cd₀) (vd₀ - cd₀) ∧
        0 < det2D (md₀ - cd₀) (vd₁ - ud₁) ∧
        0 < det2D (ud₁ - cd₁) (vd₁ - cd₁) ∧
        0 < (σ₂ : ℝ) * det2D (ut₀ - ct₀) (vt₀ - ct₀) ∧
        0 < (σ₂ : ℝ) * det2D (mt₀ - ct₀) (vt₁ - ut₁) ∧
        0 < (σ₂ : ℝ) * det2D (ut₁ - ct₁) (vt₁ - ct₁) := by
    rw [Filter.eventually_all]
    intro i
    let τ := idxTris[i.val]'i.isLt
    have hτ : τ ∈ idxTris := List.getElem_mem _
    obtain ⟨hc_lt, hu_lt, hv_lt, _⟩ := hIdxVertLt τ hτ
    let c := τ.1; let u := τ.2.1; let v := τ.2.2
    let m_uv := if u < v then u else v
    let cd₀ := evalIdxVert2D intDom P_dom₀ c
    let ud₀ := evalIdxVert2D intDom P_dom₀ u
    let vd₀ := evalIdxVert2D intDom P_dom₀ v
    let md₀ := evalIdxVert2D intDom P_dom₀ m_uv
    let ct₀ := evalIdxVert2D intTgt P_tgt₀ c
    let ut₀ := evalIdxVert2D intTgt P_tgt₀ u
    let vt₀ := evalIdxVert2D intTgt P_tgt₀ v
    let mt₀ := evalIdxVert2D intTgt P_tgt₀ m_uv
    have hBaseDom : 0 < det2D (ud₀ - cd₀) (vd₀ - cd₀) :=
      hConfDom.2.1 (evalIdxTri2D intDom P_dom₀ τ) (List.mem_map_of_mem hτ)
    have hBaseTgt : 0 < (σ₂ : ℝ) * det2D (ut₀ - ct₀) (vt₀ - ct₀) :=
      hDetTgtMap (evalIdxTri2D intTgt P_tgt₀ τ) (List.mem_map_of_mem hτ)
    have hII0_dom : det2D (md₀ - cd₀) ((vd₀ + (0 : ℝ) • velDom v) - (ud₀ + (0 : ℝ) • velDom u)) =
        det2D (ud₀ - cd₀) (vd₀ - cd₀) := by
      dsimp only [md₀, m_uv, cd₀, ud₀, vd₀]
      split_ifs <;>
        simp only [zero_smul, add_zero, det2D, Prod.fst_sub, Prod.snd_sub] <;> ring
    have hII0_tgt : (σ₂ : ℝ) *
        det2D (mt₀ - ct₀) ((vt₀ + (0 : ℝ) • velTgt v) - (ut₀ + (0 : ℝ) • velTgt u)) =
        (σ₂ : ℝ) * det2D (ut₀ - ct₀) (vt₀ - ct₀) := by
      dsimp only [mt₀, m_uv, ct₀, ut₀, vt₀]
      split_ifs <;>
        simp only [zero_smul, add_zero, det2D, Prod.fst_sub, Prod.snd_sub] <;> ring
    have hc_II_d : Continuous (fun r : ℝ =>
        det2D (md₀ - cd₀) ((vd₀ + r • velDom v) - (ud₀ + r • velDom u))) := by
      unfold det2D; fun_prop
    have hc_III_d : Continuous (fun r : ℝ =>
        det2D ((ud₀ + r • velDom u) - (cd₀ + r • velDom c))
              ((vd₀ + r • velDom v) - (cd₀ + r • velDom c))) := by
      unfold det2D; fun_prop
    have hc_II_t : Continuous (fun r : ℝ =>
        (σ₂ : ℝ) * det2D (mt₀ - ct₀) ((vt₀ + r • velTgt v) - (ut₀ + r • velTgt u))) := by
      unfold det2D; fun_prop
    have hc_III_t : Continuous (fun r : ℝ =>
        (σ₂ : ℝ) * det2D ((ut₀ + r • velTgt u) - (ct₀ + r • velTgt c))
                         ((vt₀ + r • velTgt v) - (ct₀ + r • velTgt c))) := by
      unfold det2D; fun_prop
    have ev1 : ∀ᶠ r in nhds (0 : ℝ),
        0 < det2D (md₀ - cd₀) ((vd₀ + r • velDom v) - (ud₀ + r • velDom u)) :=
      (isOpen_lt continuous_const hc_II_d).mem_nhds (by
        show 0 < det2D (md₀ - cd₀) ((vd₀ + (0 : ℝ) • velDom v) - (ud₀ + (0 : ℝ) • velDom u))
        rw [hII0_dom]; exact hBaseDom)
    have ev2 : ∀ᶠ r in nhds (0 : ℝ),
        0 < det2D ((ud₀ + r • velDom u) - (cd₀ + r • velDom c))
                  ((vd₀ + r • velDom v) - (cd₀ + r • velDom c)) :=
      (isOpen_lt continuous_const hc_III_d).mem_nhds (by
        show 0 < det2D ((ud₀ + (0 : ℝ) • velDom u) - (cd₀ + (0 : ℝ) • velDom c))
                       ((vd₀ + (0 : ℝ) • velDom v) - (cd₀ + (0 : ℝ) • velDom c))
        simpa only [zero_smul, add_zero] using hBaseDom)
    have ev3 : ∀ᶠ r in nhds (0 : ℝ),
        0 < (σ₂ : ℝ) * det2D (mt₀ - ct₀) ((vt₀ + r • velTgt v) - (ut₀ + r • velTgt u)) :=
      (isOpen_lt continuous_const hc_II_t).mem_nhds (by
        show 0 < (σ₂ : ℝ) * det2D (mt₀ - ct₀) ((vt₀ + (0 : ℝ) • velTgt v) - (ut₀ + (0 : ℝ) • velTgt u))
        rw [hII0_tgt]; exact hBaseTgt)
    have ev4 : ∀ᶠ r in nhds (0 : ℝ),
        0 < (σ₂ : ℝ) * det2D ((ut₀ + r • velTgt u) - (ct₀ + r • velTgt c))
                             ((vt₀ + r • velTgt v) - (ct₀ + r • velTgt c)) :=
      (isOpen_lt continuous_const hc_III_t).mem_nhds (by
        show 0 < (σ₂ : ℝ) * det2D ((ut₀ + (0 : ℝ) • velTgt u) - (ct₀ + (0 : ℝ) • velTgt c))
                                  ((vt₀ + (0 : ℝ) • velTgt v) - (ct₀ + (0 : ℝ) • velTgt c))
        simpa only [zero_smul, add_zero] using hBaseTgt)
    filter_upwards [ev1, ev2, ev3, ev4] with r hr1 hr2 hr3 hr4
    dsimp only
    rw [hEvalFlowDom c hc_lt r, hEvalFlowDom u hu_lt r, hEvalFlowDom v hv_lt r,
        hEvalFlowTgt c hc_lt r, hEvalFlowTgt u hu_lt r, hEvalFlowTgt v hv_lt r]
    exact ⟨hBaseDom, hr1, hr2, hBaseTgt, hr3, hr4⟩

  obtain ⟨δ_clr, hδ_clr_pos, hδ_clr⟩ := Metric.eventually_nhds_iff.mp (hEvScale.and hEvDets)
  let ε_half : ℝ := min ε_slab (δ_clr / 2)
  refine ⟨ε_half, ⟨lt_min hε_slab (half_pos hδ_clr_pos), min_le_left _ _⟩, ?_⟩
  intro s hs_half z₀ slope_z hSlope_ne
  intro Pd_t Pt_t D_half

  have hs_pos : 0 < s := hs_half.1
  have hs_le_slab : s ≤ ε_slab := le_trans hs_half.2 (min_le_left _ _)
  have hs_dist : dist s 0 < δ_clr := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    have hle : s ≤ δ_clr / 2 := le_trans hs_half.2 (min_le_right _ _)
    linarith
  obtain ⟨hScale_s, hDets_idx_s⟩ := hδ_clr hs_dist
  let Pd_1 : List (ℝ × ℝ) := List.zipWith (fun p v => p + s • v) P_dom₀ vDom
  let Pt_1 : List (ℝ × ℝ) := List.zipWith (fun p v => p + s • v) P_tgt₀ vTgt
  have hDets_s : ∀ τ ∈ idxTris,
      let c := τ.1; let u := τ.2.1; let v := τ.2.2
      let m_uv := if u < v then u else v
      let cd₀ := evalIdxVert2D intDom P_dom₀ c
      let ud₀ := evalIdxVert2D intDom P_dom₀ u
      let vd₀ := evalIdxVert2D intDom P_dom₀ v
      let md₀ := evalIdxVert2D intDom P_dom₀ m_uv
      let cd₁ := evalIdxVert2D intDom Pd_1 c
      let ud₁ := evalIdxVert2D intDom Pd_1 u
      let vd₁ := evalIdxVert2D intDom Pd_1 v
      let ct₀ := evalIdxVert2D intTgt P_tgt₀ c
      let ut₀ := evalIdxVert2D intTgt P_tgt₀ u
      let vt₀ := evalIdxVert2D intTgt P_tgt₀ v
      let mt₀ := evalIdxVert2D intTgt P_tgt₀ m_uv
      let ct₁ := evalIdxVert2D intTgt Pt_1 c
      let ut₁ := evalIdxVert2D intTgt Pt_1 u
      let vt₁ := evalIdxVert2D intTgt Pt_1 v
      0 < det2D (ud₀ - cd₀) (vd₀ - cd₀) ∧
      0 < det2D (md₀ - cd₀) (vd₁ - ud₁) ∧
      0 < det2D (ud₁ - cd₁) (vd₁ - cd₁) ∧
      0 < (σ₂ : ℝ) * det2D (ut₀ - ct₀) (vt₀ - ct₀) ∧
      0 < (σ₂ : ℝ) * det2D (mt₀ - ct₀) (vt₁ - ut₁) ∧
      0 < (σ₂ : ℝ) * det2D (ut₁ - ct₁) (vt₁ - ct₁) := by
    intro τ hτ
    rcases List.mem_iff_getElem.mp hτ with ⟨i, hi, rfl⟩
    exact hDets_idx_s ⟨i, hi⟩

  
  
  
  have hParamWallFwd :
      ∀ (A₀ B₀ A₁ B₁ A₀' B₀' A₁' B₁' : ℝ × ℝ) (μ_d μ_t z_a m_a z_b m_b : ℝ) (fwdDiag : Bool),
        0 < μ_d → 0 < μ_t →
        B₁ - A₁ = μ_d • (B₀ - A₀) →
        B₁' - A₁' = μ_t • (B₀' - A₀') →
        let panels : List ((R3 × R3 × R3) × (R3 × R3 × R3)) :=
          if fwdDiag then
            [((mkCubePt A₀ z_a, mkCubePt B₀ z_a, mkCubePt B₁ (z_a + m_a)),
              (mkCubePt A₀' z_b, mkCubePt B₀' z_b, mkCubePt B₁' (z_b + m_b))),
             ((mkCubePt A₀ z_a, mkCubePt B₁ (z_a + m_a), mkCubePt A₁ (z_a + m_a)),
              (mkCubePt A₀' z_b, mkCubePt B₁' (z_b + m_b), mkCubePt A₁' (z_b + m_b)))]
          else
            [((mkCubePt A₀ z_a, mkCubePt B₀ z_a, mkCubePt A₁ (z_a + m_a)),
              (mkCubePt A₀' z_b, mkCubePt B₀' z_b, mkCubePt A₁' (z_b + m_b))),
             ((mkCubePt B₀ z_a, mkCubePt B₁ (z_a + m_a), mkCubePt A₁ (z_a + m_a)),
              (mkCubePt B₀' z_b, mkCubePt B₁' (z_b + m_b), mkCubePt A₁' (z_b + m_b)))]
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let A_t := (1 - t) • A₀ + t • A₁
          let B_t := (1 - t) • B₀ + t • B₁
          let A_t' := (1 - t) • A₀' + t • A₁'
          let B_t' := (1 - t) • B₀' + t • B₁'
          ∃ β ∈ Set.Icc (0 : ℝ) 1, ∃ pan ∈ panels, ∃ c₀ c₁ c₂ : ℝ,
            0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
            mkCubePt ((1 - α) • A_t + α • B_t) (z_a + m_a * t) =
              c₀ • pan.1.1 + c₁ • pan.1.2.1 + c₂ • pan.1.2.2 ∧
            mkCubePt ((1 - β) • A_t' + β • B_t') (z_b + m_b * t) =
              c₀ • pan.2.1 + c₁ • pan.2.2.1 + c₂ • pan.2.2.2 := by
    intro A₀ B₀ A₁ B₁ A₀' B₀' A₁' B₁' μ_d μ_t z_a m_a z_b m_b fwdDiag
      hμ_d hμ_t hPar_d hPar_t panels t ⟨ht0, ht1⟩ α ⟨hα0, hα1⟩ A_t B_t A_t' B_t'
    have h1mt : 0 ≤ 1 - t := by linarith
    have hB1 : B₁ = A₁ + μ_d • (B₀ - A₀) := by rw [← hPar_d]; abel
    have hB1' : B₁' = A₁' + μ_t • (B₀' - A₀') := by rw [← hPar_t]; abel
    let L_d : ℝ := (1 - t) + t * μ_d
    let L_t : ℝ := (1 - t) + t * μ_t
    have hLd_pos : 0 < L_d := by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · dsimp [L_d]; norm_num
      · dsimp [L_d]; nlinarith
    have hLt_pos : 0 < L_t := by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · dsimp [L_t]; norm_num
      · dsimp [L_t]; nlinarith
    have hμd_ne : μ_d ≠ 0 := ne_of_gt hμ_d
    have hLt_ne : L_t ≠ 0 := ne_of_gt hLt_pos
    let s_d : ℝ := α * L_d
    have hsd_nn : 0 ≤ s_d := mul_nonneg hα0 (le_of_lt hLd_pos)
    have hsd_le : s_d ≤ L_d := mul_le_of_le_one_left (le_of_lt hLd_pos) hα1
    have hDomPt : (1 - α) • A_t + α • B_t = (1 - t) • A₀ + t • A₁ + s_d • (B₀ - A₀) := by
      dsimp only [A_t, B_t, s_d, L_d]; rw [hB1]
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    have hTgtPt : ∀ (β : ℝ),
        (1 - β) • A_t' + β • B_t' = (1 - t) • A₀' + t • A₁' + (β * L_t) • (B₀' - A₀') := by
      intro β; dsimp only [A_t', B_t', L_t]; rw [hB1']
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    cases fwdDiag
    · dsimp only [panels]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hsd : s_d ≤ 1 - t
      · let β : ℝ := s_d / L_t
        have hβ0 : 0 ≤ β := div_nonneg hsd_nn (le_of_lt hLt_pos)
        have hβ1 : β ≤ 1 := (div_le_one hLt_pos).mpr (by dsimp [L_t]; nlinarith)
        refine ⟨β, ⟨hβ0, hβ1⟩, _, List.mem_cons_self,
          (1 - t) - s_d, s_d, t, by linarith, hsd_nn, ht0, by ring, ?_, ?_⟩
        · rw [hMk_lin3, hDomPt]; congr 1
          · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
          · ring
        · rw [hMk_lin3, hTgtPt β, div_mul_cancel₀ s_d hLt_ne]; congr 1
          · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
          · ring
      · have hgt : 1 - t < s_d := not_le.mp hsd
        let c₁ : ℝ := (s_d - (1 - t)) / μ_d
        have hc₁_nn : 0 ≤ c₁ := div_nonneg (by linarith) (le_of_lt hμ_d)
        have hc₁_mul : c₁ * μ_d = s_d - (1 - t) := div_mul_cancel₀ _ hμd_ne
        have hc₁_le_t : c₁ ≤ t := by
          dsimp only [c₁]; rw [div_le_iff₀ hμ_d]; dsimp only [L_d] at hsd_le; linarith
        let β : ℝ := ((1 - t) + c₁ * μ_t) / L_t
        have hβ0 : 0 ≤ β := div_nonneg (by positivity) (le_of_lt hLt_pos)
        have hβ1 : β ≤ 1 := (div_le_one hLt_pos).mpr (by dsimp [L_t]; nlinarith)
        refine ⟨β, ⟨hβ0, hβ1⟩, _, List.mem_cons_of_mem _ List.mem_cons_self,
          1 - t, c₁, t - c₁, h1mt, hc₁_nn, by linarith, by ring, ?_, ?_⟩
        · rw [hMk_lin3, hDomPt, hB1]; congr 1
          · ext
            · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul]
              linear_combination -(B₀.1 - A₀.1) * hc₁_mul
            · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul]
              linear_combination -(B₀.2 - A₀.2) * hc₁_mul
          · ring
        · rw [hMk_lin3, hTgtPt β, div_mul_cancel₀ _ hLt_ne, hB1']; congr 1
          · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
          · ring
    · dsimp only [panels]
      simp only [↓reduceIte]
      by_cases hsd : s_d ≤ t * μ_d
      · let c₁ : ℝ := s_d / μ_d
        have hc₁_nn : 0 ≤ c₁ := div_nonneg hsd_nn (le_of_lt hμ_d)
        have hc₁_mul : c₁ * μ_d = s_d := div_mul_cancel₀ _ hμd_ne
        have hc₁_le_t : c₁ ≤ t := (div_le_iff₀ hμ_d).mpr hsd
        let β : ℝ := (c₁ * μ_t) / L_t
        have hβ0 : 0 ≤ β := div_nonneg (by positivity) (le_of_lt hLt_pos)
        have hβ1 : β ≤ 1 := (div_le_one hLt_pos).mpr (by dsimp [L_t]; nlinarith)
        refine ⟨β, ⟨hβ0, hβ1⟩, _, List.mem_cons_of_mem _ List.mem_cons_self,
          1 - t, c₁, t - c₁, h1mt, hc₁_nn, by linarith, by ring, ?_, ?_⟩
        · rw [hMk_lin3, hDomPt, hB1]; congr 1
          · ext
            · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, smul_eq_mul]
              linear_combination -(B₀.1 - A₀.1) * hc₁_mul
            · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, smul_eq_mul]
              linear_combination -(B₀.2 - A₀.2) * hc₁_mul
          · ring
        · rw [hMk_lin3, hTgtPt β, div_mul_cancel₀ _ hLt_ne, hB1']; congr 1
          · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
          · ring
      · have hgt : t * μ_d < s_d := not_le.mp hsd
        let c₁ : ℝ := s_d - t * μ_d
        have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; linarith
        have hc₁_le : c₁ ≤ 1 - t := by dsimp [c₁, L_d] at hsd_le ⊢; linarith
        let β : ℝ := (c₁ + t * μ_t) / L_t
        have hβ0 : 0 ≤ β := div_nonneg (by positivity) (le_of_lt hLt_pos)
        have hβ1 : β ≤ 1 := (div_le_one hLt_pos).mpr (by dsimp [L_t]; linarith)
        refine ⟨β, ⟨hβ0, hβ1⟩, _, List.mem_cons_self,
          (1 - t) - c₁, c₁, t, by linarith, hc₁_nn, ht0, by ring, ?_, ?_⟩
        · rw [hMk_lin3, hDomPt, hB1]; congr 1
          · dsimp only [c₁]
            ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
          · ring
        · rw [hMk_lin3, hTgtPt β, div_mul_cancel₀ _ hLt_ne, hB1']; congr 1
          · ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
          · ring

  have hAffComb3 : ∀ (A : R3 →ᵃ[ℝ] R3) (P₀ P₁ P₂ : R3) (c₀ c₁ c₂ : ℝ),
      c₀ + c₁ + c₂ = 1 →
      A (c₀ • P₀ + c₁ • P₁ + c₂ • P₂) = c₀ • A P₀ + c₁ • A P₁ + c₂ • A P₂ := by
    intro A P₀ P₁ P₂ c₀ c₁ c₂ hsum
    have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith
    have hRewrite : ∀ Q₀ Q₁ Q₂ : R3,
        c₀ • Q₀ + c₁ • Q₁ + c₂ • Q₂ = (c₁ • (Q₁ -ᵥ Q₀) + c₂ • (Q₂ -ᵥ Q₀)) +ᵥ Q₀ := by
      intro Q₀ Q₁ Q₂
      rw [hc₀, vadd_eq_add, vsub_eq_sub, vsub_eq_sub]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hRewrite P₀ P₁ P₂, AffineMap.map_vadd, LinearMap.map_add,
      LinearMap.map_smul, LinearMap.map_smul,
      AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub,
      ← hRewrite (A P₀) (A P₁) (A P₂)]

  
  
  
  obtain ⟨hActV_props, hUniqV, hUniqU, hPred, hSucc, hNoRev, hUniqC,
    hDir0Nodup, hBdry0Nodup, hDir0Ne, hBdry0InDir, hInt0Swap⟩ :=
    paired_witness_spoke_chord_and_edge_twins P_dom₀ P_tgt₀ σ₂ centStart intDom intTgt
      idxTris φ φ_inv hM3 hLen_dom_tgt hWitCopy
  obtain ⟨hPermEngine1, hPermEngineSl⟩ := typed_tet_top_and_slice_perm_engine

  let activeV : List ℕ := (idxTris.flatMap (fun t => [t.1, t.2.1, t.2.2])).dedup
  let dirEdges₀ : List (ℕ × ℕ) :=
    idxTris.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])
  let bdryEdges₀ : List (ℕ × ℕ) := (List.range M).map (fun r => (R + r, R + (r + 1) % M))
  let rI : List (ℕ × ℕ × ℕ × ℕ) :=
    idxTris.map (fun t => (t.1, t.2.1, t.2.2, if t.2.1 < t.2.2 then t.2.2 else t.2.1))
  let rII : List (ℕ × ℕ × ℕ × ℕ) :=
    idxTris.map (fun t => (t.1, if t.2.1 < t.2.2 then t.2.1 else t.2.2, t.2.2, t.2.1))
  let rIII : List (ℕ × ℕ × ℕ × ℕ) :=
    idxTris.map (fun t => (t.1, t.1, t.2.1, t.2.2))
  let bdryPairs : List (ℕ × ℕ) := (List.finRange M).flatMap (fun k =>
    let u := R + k.val
    let v := R + (k.val + 1) % M
    [(u, u), if u < v then (u, v) else (v, u)])
  let f001_raw : List (ℕ × ℕ × ℕ) := hsFaces001 rI rII
  let f011_raw : List (ℕ × ℕ × ℕ) := hsFaces011 rII rIII
  let rawBdryPairEdges : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (List.finRange bdryPairs.length).map (fun r =>
      (bdryPairs[r.val]'r.isLt,
       bdryPairs[(r.val + 1) % bdryPairs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))))

  let isCent : ℕ → Bool := fun w => decide (centStart ≤ w ∧ w < R)
  have hCent_t : ∀ t ∈ idxTris,
      isCent t.1 = true ∧ isCent t.2.1 = false ∧ isCent t.2.2 = false ∧ t.2.1 ≠ t.2.2 := by
    intro t ht
    obtain ⟨hc1, hc2, hu, hv, hne⟩ := hIdxBounds t ht
    refine ⟨decide_eq_true ⟨hc1, hc2⟩, ?_, ?_, hne⟩
    · simp only [isCent, decide_eq_false_iff_not, R, M] at hu ⊢; omega
    · simp only [isCent, decide_eq_false_iff_not, R, M] at hv ⊢; omega

  have hCent_min : ∀ t ∈ idxTris, isCent (if t.2.1 < t.2.2 then t.2.1 else t.2.2) = false := by
    intro t ht; obtain ⟨_, hu, hv, _⟩ := hCent_t t ht; split_ifs <;> assumption

  have hDirNonCent : ∀ u v : ℕ, isCent u = false → isCent v = false →
      ((u, v) ∈ dirEdges₀ ↔ ∃ c, (c, u, v) ∈ idxTris) := by
    intro u v hu hv
    constructor
    · intro he
      rcases List.mem_flatMap.mp he with ⟨t, ht, hmem⟩
      obtain ⟨hct, _, _, _⟩ := hCent_t t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h1 | h2 | h3
      · obtain ⟨rfl, _⟩ := Prod.mk.inj h1; rw [hct] at hu; cases hu
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact ⟨t.1, ht⟩
      · obtain ⟨_, rfl⟩ := Prod.mk.inj h3; rw [hct] at hv; cases hv
    · rintro ⟨c, hc⟩
      exact List.mem_flatMap.mpr ⟨(c, u, v), hc, by simp⟩

  have hFlatAppendPerm : ∀ {α β : Type} (L : List α) (f g : α → List β),
      (L.flatMap f ++ L.flatMap g).Perm (L.flatMap (fun x => f x ++ g x)) := by
    intro α β L f g
    induction L with
    | nil => exact List.Perm.refl _
    | cons a tl ih =>
      simp only [List.flatMap_cons]
      have h1 : (f a ++ tl.flatMap f) ++ (g a ++ tl.flatMap g) =
          f a ++ (tl.flatMap f ++ (g a ++ tl.flatMap g)) := by simp [List.append_assoc]
      have h2 : (f a ++ (tl.flatMap f ++ (g a ++ tl.flatMap g))).Perm
          (f a ++ ((g a ++ tl.flatMap g) ++ tl.flatMap f)) :=
        List.Perm.append_left (f a) List.perm_append_comm
      have h3 : f a ++ ((g a ++ tl.flatMap g) ++ tl.flatMap f) =
          f a ++ (g a ++ (tl.flatMap g ++ tl.flatMap f)) := by simp [List.append_assoc]
      have h4 : (f a ++ (g a ++ (tl.flatMap g ++ tl.flatMap f))).Perm
          (f a ++ (g a ++ (tl.flatMap f ++ tl.flatMap g))) :=
        List.Perm.append_left (f a) (List.Perm.append_left (g a) List.perm_append_comm)
      have h5 : f a ++ (g a ++ (tl.flatMap f ++ tl.flatMap g)) =
          (f a ++ g a) ++ (tl.flatMap f ++ tl.flatMap g) := by simp [List.append_assoc]
      rw [h1]
      exact h2.trans (h3 ▸ h4.trans (h5 ▸ List.Perm.append_left (f a ++ g a) ih))

  have hFlatConsPerm : ∀ {α β : Type} (L : List α) (h : α → β) (g : α → List β),
      (L.flatMap (fun x => h x :: g x)).Perm (L.map h ++ L.flatMap g) := by
    intro α β L h g
    have hEq : L.map h = L.flatMap (fun x => [h x]) := by
      induction L with
      | nil => rfl
      | cons a tl ih => simp [ih]
    rw [hEq]
    exact (hFlatAppendPerm L (fun x => [h x]) g).symm

  have hFlatSplit5 : ∀ {α β : Type} (L : List α) (F₁ F₂ F₃ F₄ F₅ : α → β),
      (L.flatMap (fun x => [F₁ x, F₂ x, F₃ x, F₄ x, F₅ x])).Perm
        (L.map F₁ ++ L.map F₂ ++ L.map F₃ ++ L.map F₄ ++ L.map F₅) := by
    intro α β L F₁ F₂ F₃ F₄ F₅
    have hSing : L.flatMap (fun x => [F₅ x]) = L.map F₅ := by
      induction L with
      | nil => rfl
      | cons a tl ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
    have p1 := hFlatConsPerm L F₁ (fun x => [F₂ x, F₃ x, F₄ x, F₅ x])
    have p2 := hFlatConsPerm L F₂ (fun x => [F₃ x, F₄ x, F₅ x])
    have p3 := hFlatConsPerm L F₃ (fun x => [F₄ x, F₅ x])
    have p4 := hFlatConsPerm L F₄ (fun x => [F₅ x])
    rw [hSing] at p4
    have q3 := p3.trans (List.Perm.append_left (L.map F₃) p4)
    have q2 := p2.trans (List.Perm.append_left (L.map F₂) q3)
    have q1 := p1.trans (List.Perm.append_left (L.map F₁) q2)
    simpa only [List.append_assoc] using q1

  have hPerm5_a : ∀ {β : Type} (a b c d e : β),
      [b, e, c, a, d].Perm [a, b, c, d, e] := by
    intro β a b c d e
    exact (List.Perm.cons b (List.Perm.swap c e [a, d])).trans
      ((List.Perm.cons b (List.Perm.cons c (List.Perm.swap a e [d]))).trans
        ((List.Perm.cons b (List.Perm.swap a c [e, d])).trans
          ((List.Perm.swap a b [c, e, d]).trans
            (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.Perm.swap d e [])))))))

  have hPerm5_b : ∀ {β : Type} (a b c d e : β),
      [a, e, d, b, c].Perm [a, b, c, d, e] := by
    intro β a b c d e
    refine List.Perm.cons a ?_
    exact (List.Perm.cons e (List.Perm.swap b d [c])).trans
      ((List.Perm.swap b e [d, c]).trans
        ((List.Perm.cons b (List.Perm.cons e (List.Perm.swap c d []))).trans
          ((List.Perm.cons b (List.Perm.swap c e [d])).trans
            (List.Perm.cons b (List.Perm.cons c (List.Perm.swap d e []))))))

  have hNodup5 : ∀ {β : Type} (L₁ L₂ L₃ L₄ L₅ : List β) (tag : β → Fin 5),
      L₁.Nodup → L₂.Nodup → L₃.Nodup → L₄.Nodup → L₅.Nodup →
      (∀ x ∈ L₁, tag x = 0) → (∀ x ∈ L₂, tag x = 1) → (∀ x ∈ L₃, tag x = 2) →
      (∀ x ∈ L₄, tag x = 3) → (∀ x ∈ L₅, tag x = 4) →
      (L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₅).Nodup := by
    intro β L₁ L₂ L₃ L₄ L₅ tag h1 h2 h3 h4 h5 t1 t2 t3 t4 t5
    have h12 : (L₁ ++ L₂).Nodup := List.nodup_append.mpr ⟨h1, h2, fun x hx1 y hy2 hxy => by
      subst hxy; have := (t1 x hx1).symm.trans (t2 x hy2); revert this; decide⟩
    have h123 : (L₁ ++ L₂ ++ L₃).Nodup := List.nodup_append.mpr ⟨h12, h3, fun x hx12 y hy3 hxy => by
      subst hxy
      rcases List.mem_append.mp hx12 with hx1 | hx2
      · have := (t1 x hx1).symm.trans (t3 x hy3); revert this; decide
      · have := (t2 x hx2).symm.trans (t3 x hy3); revert this; decide⟩
    have h1234 : (L₁ ++ L₂ ++ L₃ ++ L₄).Nodup := List.nodup_append.mpr ⟨h123, h4, fun x hx y hy4 hxy => by
      subst hxy
      rcases List.mem_append.mp hx with hx12 | hx3
      · rcases List.mem_append.mp hx12 with hx1 | hx2
        · have := (t1 x hx1).symm.trans (t4 x hy4); revert this; decide
        · have := (t2 x hx2).symm.trans (t4 x hy4); revert this; decide
      · have := (t3 x hx3).symm.trans (t4 x hy4); revert this; decide⟩
    exact List.nodup_append.mpr ⟨h1234, h5, fun x hx y hy5 hxy => by
      subst hxy
      rcases List.mem_append.mp hx with hx123 | hx4
      · rcases List.mem_append.mp hx123 with hx12 | hx3
        · rcases List.mem_append.mp hx12 with hx1 | hx2
          · have := (t1 x hx1).symm.trans (t5 x hy5); revert this; decide
          · have := (t2 x hx2).symm.trans (t5 x hy5); revert this; decide
        · have := (t3 x hx3).symm.trans (t5 x hy5); revert this; decide
      · have := (t4 x hx4).symm.trans (t5 x hy5); revert this; decide⟩

  have hrIINodup : rII.Nodup := by
    refine List.Nodup.map (fun t₁ t₂ hEq => ?_) hIdxNodup
    exact Prod.ext (congrArg (fun q => q.1) hEq)
      (Prod.ext (congrArg (fun q => q.2.2.2) hEq) (congrArg (fun q => q.2.2.1) hEq))

  have hrIITopNe : ∀ q ∈ rII, q.2.2.1 ≠ q.2.2.2 := by
    intro q hq; rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩; exact (hCent_t t ht).2.2.2.symm

  have hrIITierNe : ∀ q₁ ∈ rII, ∀ q₂ ∈ rII, q₁.1 ≠ q₂.2.1 := by
    intro q₁ hq₁ q₂ hq₂ hEq
    rcases List.mem_map.mp hq₁ with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp hq₂ with ⟨t₂, ht₂, rfl⟩
    have h1 := (hCent_t t₁ ht₁).1; have h2 := hCent_min t₂ ht₂
    dsimp only at hEq; rw [hEq, h2] at h1; cases h1

  let F₁ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.1, t.2.1, t.2.1)
  let F₂ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t =>
    (t.1, if t.2.1 < t.2.2 then t.2.1 else t.2.2, if t.2.1 < t.2.2 then t.2.2 else t.2.1)
  let F₃ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.2.2, t.1, t.2.2)
  let F₄ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t =>
    (if t.2.1 < t.2.2 then t.2.1 else t.2.2, t.1, if t.2.1 < t.2.2 then t.2.2 else t.2.1)
  let F₅ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t =>
    (t.2.1, t.2.2, if t.2.1 < t.2.2 then t.2.2 else t.2.1)

  have hf001_perm : f001_raw.Perm
      (idxTris.map F₁ ++ idxTris.map F₂ ++ idxTris.map F₃ ++ idxTris.map F₄ ++ idxTris.map F₅) := by
    dsimp only [f001_raw, hsFaces001, rI, rII]
    rw [List.flatMap_map, List.flatMap_map]
    refine (hFlatAppendPerm idxTris _ _).trans ?_
    refine (List.Perm.flatMap_left idxTris (fun t _ => ?_)).trans
      (hFlatSplit5 idxTris F₁ F₂ F₃ F₄ F₅)
    dsimp only [F₁, F₂, F₃, F₄, F₅]
    by_cases hlt : t.2.1 < t.2.2
    · simp only [hlt, ↓reduceIte, List.cons_append, List.nil_append]; exact hPerm5_a _ _ _ _ _
    · simp only [hlt, ↓reduceIte, List.cons_append, List.nil_append]; exact hPerm5_b _ _ _ _ _

  let tag001 : ℕ × ℕ × ℕ → Fin 5 := fun f =>
    if isCent f.1 then
      if f.2.1 = f.2.2 then 0 else 1
    else if isCent f.2.1 then
      if f.1 = f.2.2 then 2 else 3
    else 4

  have hMinMaxEq : ∀ {u₁ v₁ u₂ v₂ : ℕ}, u₁ ≠ v₁ → u₂ ≠ v₂ →
      (if u₁ < v₁ then u₁ else v₁) = (if u₂ < v₂ then u₂ else v₂) →
      (if u₁ < v₁ then v₁ else u₁) = (if u₂ < v₂ then v₂ else u₂) →
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
    intro u₁ v₁ u₂ v₂ _ _ hmin hmax
    by_cases h1 : u₁ < v₁ <;> by_cases h2 : u₂ < v₂ <;>
      simp only [h1, h2, ↓reduceIte] at hmin hmax
    · exact Or.inl ⟨hmin, hmax⟩
    · exact Or.inr ⟨hmin, hmax⟩
    · exact Or.inr ⟨hmax, hmin⟩
    · exact Or.inl ⟨hmax, hmin⟩

  have hL1_nodup : (idxTris.map F₁).Nodup := by
    refine hIdxNodup.map_on (fun t₁ ht₁ t₂ ht₂ hEq => ?_)
    have hc : t₁.1 = t₂.1 := congrArg (fun x => x.1) hEq
    have hu : t₁.2.1 = t₂.2.1 := congrArg (fun x => x.2.1) hEq
    have ht₁' : (t₂.1, t₂.2.1, t₁.2.2) ∈ idxTris := by rwa [← hc, ← hu]
    exact Prod.ext hc (Prod.ext hu (hUniqV t₂.1 t₂.2.1 t₁.2.2 t₂.2.2 ht₁' ht₂))

  have hL2_nodup : (idxTris.map F₂).Nodup := by
    refine hIdxNodup.map_on (fun t₁ ht₁ t₂ ht₂ hEq => ?_)
    have hc : t₁.1 = t₂.1 := congrArg (fun x => x.1) hEq
    rcases hMinMaxEq (hCent_t t₁ ht₁).2.2.2 (hCent_t t₂ ht₂).2.2.2
      (congrArg (fun x => x.2.1) hEq) (congrArg (fun x => x.2.2) hEq) with ⟨hu, hv⟩ | ⟨huv, hvu⟩
    · exact Prod.ext hc (Prod.ext hu hv)
    · exfalso; exact hNoRev t₁.1 t₁.2.1 t₁.2.2 ht₁ (by rw [hc, huv, hvu]; exact ht₂)

  have hL3_nodup : (idxTris.map F₃).Nodup := by
    refine hIdxNodup.map_on (fun t₁ ht₁ t₂ ht₂ hEq => ?_)
    have hv : t₁.2.2 = t₂.2.2 := congrArg (fun x => x.1) hEq
    have hc : t₁.1 = t₂.1 := congrArg (fun x => x.2.1) hEq
    have ht₁' : (t₂.1, t₁.2.1, t₂.2.2) ∈ idxTris := by rwa [← hc, ← hv]
    exact Prod.ext hc (Prod.ext (hUniqU t₂.1 t₁.2.1 t₂.2.1 t₂.2.2 ht₁' ht₂) hv)

  have hL4_nodup : (idxTris.map F₄).Nodup := by
    refine hIdxNodup.map_on (fun t₁ ht₁ t₂ ht₂ hEq => ?_)
    have hc : t₁.1 = t₂.1 := congrArg (fun x => x.2.1) hEq
    rcases hMinMaxEq (hCent_t t₁ ht₁).2.2.2 (hCent_t t₂ ht₂).2.2.2
      (congrArg (fun x => x.1) hEq) (congrArg (fun x => x.2.2) hEq) with ⟨hu, hv⟩ | ⟨huv, hvu⟩
    · exact Prod.ext hc (Prod.ext hu hv)
    · exfalso; exact hNoRev t₁.1 t₁.2.1 t₁.2.2 ht₁ (by rw [hc, huv, hvu]; exact ht₂)

  have hL5_nodup : (idxTris.map F₅).Nodup := by
    refine hIdxNodup.map_on (fun t₁ ht₁ t₂ ht₂ hEq => ?_)
    have hu : t₁.2.1 = t₂.2.1 := congrArg (fun x => x.1) hEq
    have hv : t₁.2.2 = t₂.2.2 := congrArg (fun x => x.2.1) hEq
    have ht₁' : (t₁.1, t₂.2.1, t₂.2.2) ∈ idxTris := by rwa [← hu, ← hv]
    exact Prod.ext (hUniqC t₁.1 t₂.1 t₂.2.1 t₂.2.2 ht₁' ht₂) (Prod.ext hu hv)

  have hf001Nodup : f001_raw.Nodup := by
    refine hf001_perm.nodup_iff.mpr (hNodup5 _ _ _ _ _ tag001
      hL1_nodup hL2_nodup hL3_nodup hL4_nodup hL5_nodup ?_ ?_ ?_ ?_ ?_)
    · intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      simp [tag001, F₁, (hCent_t t ht).1]
    · intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      have hne := (hCent_t t ht).2.2.2
      have hmn_ne : (if t.2.1 < t.2.2 then t.2.1 else t.2.2) ≠
          (if t.2.1 < t.2.2 then t.2.2 else t.2.1) := by split_ifs <;> [exact hne; exact hne.symm]
      simp [tag001, F₂, (hCent_t t ht).1, hmn_ne]
    · intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      simp [tag001, F₃, (hCent_t t ht).1, (hCent_t t ht).2.2.1]
    · intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      have hne := (hCent_t t ht).2.2.2
      have hmn_ne : (if t.2.1 < t.2.2 then t.2.1 else t.2.2) ≠
          (if t.2.1 < t.2.2 then t.2.2 else t.2.1) := by split_ifs <;> [exact hne; exact hne.symm]
      simp [tag001, F₄, (hCent_t t ht).1, hCent_min t ht, hmn_ne]
    · intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      simp [tag001, F₅, (hCent_t t ht).2.1, (hCent_t t ht).2.2.1]

  have hf001Ne : ∀ f ∈ f001_raw, f.1 ≠ f.2.1 := by
    intro f hf
    have hmem := hf001_perm.mem_iff.mp hf
    rcases List.mem_append.mp hmem with h1234 | h5
    · rcases List.mem_append.mp h1234 with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨t, ht, rfl⟩
            intro h; have := (hCent_t t ht).1; rw [h, (hCent_t t ht).2.1] at this; cases this
          · rcases List.mem_map.mp h2 with ⟨t, ht, rfl⟩
            intro h; have := (hCent_t t ht).1; rw [h, hCent_min t ht] at this; cases this
        · rcases List.mem_map.mp h3 with ⟨t, ht, rfl⟩
          intro h; have := (hCent_t t ht).1; rw [← h, (hCent_t t ht).2.2.1] at this; cases this
      · rcases List.mem_map.mp h4 with ⟨t, ht, rfl⟩
        intro h; have := (hCent_t t ht).1; rw [← h, hCent_min t ht] at this; cases this
    · rcases List.mem_map.mp h5 with ⟨t, ht, rfl⟩
      exact (hCent_t t ht).2.2.2

  let G₁ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t =>
    (if t.2.1 < t.2.2 then t.2.1 else t.2.2, t.2.1, t.2.2)
  let G₂ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.1, t.2.2, t.2.1)
  let G₃ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.1, t.1, t.2.1)
  let G₄ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.1, t.2.1, t.2.2)
  let G₅ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun t => (t.1, t.2.2, t.1)

  have hf011_perm : f011_raw.Perm
      (idxTris.map G₁ ++ idxTris.map G₂ ++ idxTris.map G₃ ++ idxTris.map G₄ ++ idxTris.map G₅) := by
    dsimp only [f011_raw, hsFaces011, rII, rIII]
    rw [List.flatMap_map, List.flatMap_map]
    exact (hFlatAppendPerm idxTris _ _).trans (hFlatSplit5 idxTris G₁ G₂ G₃ G₄ G₅)

  let tag011 : ℕ × ℕ × ℕ → Fin 5 := fun g =>
    if !isCent g.1 then 0
    else if isCent g.2.1 then 2
    else if isCent g.2.2 then 4
    else if decide (g ∈ idxTris) then 3 else 1

  have hM1_nodup : (idxTris.map G₁).Nodup := by
    refine hIdxNodup.map_on (fun t₁ ht₁ t₂ ht₂ hEq => ?_)
    have hu : t₁.2.1 = t₂.2.1 := congrArg (fun x => x.2.1) hEq
    have hv : t₁.2.2 = t₂.2.2 := congrArg (fun x => x.2.2) hEq
    have ht₁' : (t₁.1, t₂.2.1, t₂.2.2) ∈ idxTris := by rwa [← hu, ← hv]
    exact Prod.ext (hUniqC t₁.1 t₂.1 t₂.2.1 t₂.2.2 ht₁' ht₂) (Prod.ext hu hv)

  have hM2_nodup : (idxTris.map G₂).Nodup := by
    refine hIdxNodup.map_on (fun t₁ _ t₂ _ hEq => ?_)
    exact Prod.ext (congrArg (fun x => x.1) hEq)
      (Prod.ext (congrArg (fun x => x.2.2) hEq) (congrArg (fun x => x.2.1) hEq))

  have hM3_nodup : (idxTris.map G₃).Nodup := by
    refine hIdxNodup.map_on (fun t₁ ht₁ t₂ ht₂ hEq => ?_)
    have hc : t₁.1 = t₂.1 := congrArg (fun x => x.1) hEq
    have hu : t₁.2.1 = t₂.2.1 := congrArg (fun x => x.2.2) hEq
    have ht₁' : (t₂.1, t₂.2.1, t₁.2.2) ∈ idxTris := by rwa [← hc, ← hu]
    exact Prod.ext hc (Prod.ext hu (hUniqV t₂.1 t₂.2.1 t₁.2.2 t₂.2.2 ht₁' ht₂))

  have hM4_nodup : (idxTris.map G₄).Nodup := by simpa [G₄] using hIdxNodup

  have hM5_nodup : (idxTris.map G₅).Nodup := by
    refine hIdxNodup.map_on (fun t₁ ht₁ t₂ ht₂ hEq => ?_)
    have hc : t₁.1 = t₂.1 := congrArg (fun x => x.1) hEq
    have hv : t₁.2.2 = t₂.2.2 := congrArg (fun x => x.2.1) hEq
    have ht₁' : (t₂.1, t₁.2.1, t₂.2.2) ∈ idxTris := by rwa [← hc, ← hv]
    exact Prod.ext hc (Prod.ext (hUniqU t₂.1 t₁.2.1 t₂.2.1 t₂.2.2 ht₁' ht₂) hv)

  have hf011Nodup : f011_raw.Nodup := by
    refine hf011_perm.nodup_iff.mpr (hNodup5 _ _ _ _ _ tag011
      hM1_nodup hM2_nodup hM3_nodup hM4_nodup hM5_nodup ?_ ?_ ?_ ?_ ?_)
    · intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      simp [tag011, G₁, hCent_min t ht]
    · intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      have hnot : (t.1, t.2.2, t.2.1) ∉ idxTris := hNoRev t.1 t.2.1 t.2.2 ht
      simp [tag011, G₂, (hCent_t t ht).1, (hCent_t t ht).2.1, (hCent_t t ht).2.2.1, hnot]
    · intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      simp [tag011, G₃, (hCent_t t ht).1]
    · intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      simp [tag011, G₄, (hCent_t t ht).1, (hCent_t t ht).2.1, (hCent_t t ht).2.2.1, ht]
    · intro x hx; rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      simp [tag011, G₅, (hCent_t t ht).1, (hCent_t t ht).2.2.1]

  have hf011Ne : ∀ g ∈ f011_raw, g.2.1 ≠ g.2.2 := by
    intro g hg
    have hmem := hf011_perm.mem_iff.mp hg
    rcases List.mem_append.mp hmem with h1234 | h5
    · rcases List.mem_append.mp h1234 with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨t, ht, rfl⟩; exact (hCent_t t ht).2.2.2
          · rcases List.mem_map.mp h2 with ⟨t, ht, rfl⟩; exact (hCent_t t ht).2.2.2.symm
        · rcases List.mem_map.mp h3 with ⟨t, ht, rfl⟩
          intro h; have := (hCent_t t ht).1; rw [h, (hCent_t t ht).2.1] at this; cases this
      · rcases List.mem_map.mp h4 with ⟨t, ht, rfl⟩; exact (hCent_t t ht).2.2.2
    · rcases List.mem_map.mp h5 with ⟨t, ht, rfl⟩
      intro h; dsimp only [G₅] at h; have := (hCent_t t ht).1
      rw [← h, (hCent_t t ht).2.2.1] at this; cases this

  have hUnpaired001 : ∀ f ∈ f001_raw,
      ((f.2.1, f.1, f.2.2) ∉ f001_raw ↔
        ∃ k : Fin M,
          let u := R + k.val
          let v := R + (k.val + 1) % M
          f = (u, v, if u < v then v else u)) := by
    intro f hf
    have hSwapMem : ∀ x, x ∈ f001_raw ↔
        x ∈ idxTris.map F₁ ++ idxTris.map F₂ ++ idxTris.map F₃ ++ idxTris.map F₄ ++ idxTris.map F₅ :=
      fun x => hf001_perm.mem_iff
    constructor
    · intro hnot
      have hmem := (hSwapMem f).mp hf
      rcases List.mem_append.mp hmem with h1234 | h5
      · exfalso; apply hnot; rw [hSwapMem]
        rcases List.mem_append.mp h1234 with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · rcases List.mem_map.mp h1 with ⟨t, ht, rfl⟩
              obtain ⟨y, hy⟩ := hPred t.1 t.2.1 t.2.2 ht
              exact List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (List.mem_map_of_mem (f := F₃) hy)))
            · rcases List.mem_map.mp h2 with ⟨t, ht, rfl⟩
              exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_map_of_mem (f := F₄) ht))
          · rcases List.mem_map.mp h3 with ⟨t, ht, rfl⟩
            obtain ⟨w, hw⟩ := hSucc t.1 t.2.1 t.2.2 ht
            exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := F₁) hw))))
        · rcases List.mem_map.mp h4 with ⟨t, ht, rfl⟩
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := F₂) ht))))
      · rcases List.mem_map.mp h5 with ⟨t, ht, rfl⟩
        have he_dir : (t.2.1, t.2.2) ∈ dirEdges₀ :=
          List.mem_flatMap.mpr ⟨t, ht, by simp⟩
        have he_bdry : (t.2.1, t.2.2) ∈ bdryEdges₀ := by
          by_contra hnb
          have hsw := hInt0Swap (t.2.1, t.2.2) he_dir hnb
          obtain ⟨c', hc'⟩ :=
            (hDirNonCent t.2.2 t.2.1 (hCent_t t ht).2.2.1 (hCent_t t ht).2.1).mp hsw
          apply hnot; rw [hSwapMem]
          have hmax_symm : (if t.2.1 < t.2.2 then t.2.2 else t.2.1) =
              (if t.2.2 < t.2.1 then t.2.1 else t.2.2) := by
            have hne := (hCent_t t ht).2.2.2; split_ifs <;> omega
          have hEqF5 : (t.2.2, t.2.1, if t.2.1 < t.2.2 then t.2.2 else t.2.1) =
              F₅ (c', t.2.2, t.2.1) := by dsimp only [F₅]; rw [hmax_symm]
          rw [hEqF5]
          exact List.mem_append_right _ (List.mem_map_of_mem hc')
        rcases List.mem_map.mp he_bdry with ⟨r, hr, hEqE⟩
        obtain ⟨hu_eq, hv_eq⟩ := Prod.mk.inj hEqE
        refine ⟨⟨r, List.mem_range.mp hr⟩, ?_⟩
        dsimp only [F₅]; rw [← hu_eq, ← hv_eq]
    · rintro ⟨k, rfl⟩ hmem_sw
      let u := R + k.val
      let v := R + (k.val + 1) % M
      have hu_nc : isCent u = false := by simp only [isCent, decide_eq_false_iff_not, u]; omega
      have hv_nc : isCent v = false := by simp only [isCent, decide_eq_false_iff_not, v]; omega
      have hsw_in := (hSwapMem (v, u, if u < v then v else u)).mp hmem_sw
      have hin5 : (v, u, if u < v then v else u) ∈ idxTris.map F₅ := by
        rcases List.mem_append.mp hsw_in with h1234 | h5
        · exfalso
          rcases List.mem_append.mp h1234 with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · rcases List.mem_map.mp h1 with ⟨t, ht, hE⟩
                have := (hCent_t t ht).1; rw [congrArg Prod.fst hE, hv_nc] at this; cases this
              · rcases List.mem_map.mp h2 with ⟨t, ht, hE⟩
                have := (hCent_t t ht).1; rw [congrArg Prod.fst hE, hv_nc] at this; cases this
            · rcases List.mem_map.mp h3 with ⟨t, ht, hE⟩
              have := (hCent_t t ht).1; rw [congrArg (fun x => x.2.1) hE, hu_nc] at this; cases this
          · rcases List.mem_map.mp h4 with ⟨t, ht, hE⟩
            have := (hCent_t t ht).1; rw [congrArg (fun x => x.2.1) hE, hu_nc] at this; cases this
        · exact h5
      rcases List.mem_map.mp hin5 with ⟨t, ht, hE⟩
      have hv_t : t.2.1 = v := congrArg Prod.fst hE
      have hu_t : t.2.2 = u := congrArg (fun x => x.2.1) hE
      have hvu_dir : (v, u) ∈ dirEdges₀ := by
        rw [← hv_t, ← hu_t]; exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      have huv_bdry : (u, v) ∈ bdryEdges₀ :=
        List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩
      exact (hBdry0InDir (u, v) huv_bdry).2 hvu_dir

  have hUnpaired011 : ∀ g ∈ f011_raw,
      ((g.1, g.2.2, g.2.1) ∉ f011_raw ↔
        ∃ k : Fin M,
          let u := R + k.val
          let v := R + (k.val + 1) % M
          g = (if u < v then u else v, u, v)) := by
    intro g hg
    have hSwapMem : ∀ x, x ∈ f011_raw ↔
        x ∈ idxTris.map G₁ ++ idxTris.map G₂ ++ idxTris.map G₃ ++ idxTris.map G₄ ++ idxTris.map G₅ :=
      fun x => hf011_perm.mem_iff
    constructor
    · intro hnot
      have hmem := (hSwapMem g).mp hg
      rcases List.mem_append.mp hmem with h1234 | h5
      · rcases List.mem_append.mp h1234 with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · rcases List.mem_map.mp h1 with ⟨t, ht, rfl⟩
              have he_dir : (t.2.1, t.2.2) ∈ dirEdges₀ :=
                List.mem_flatMap.mpr ⟨t, ht, by simp⟩
              have he_bdry : (t.2.1, t.2.2) ∈ bdryEdges₀ := by
                by_contra hnb
                have hsw := hInt0Swap (t.2.1, t.2.2) he_dir hnb
                obtain ⟨c', hc'⟩ :=
                  (hDirNonCent t.2.2 t.2.1 (hCent_t t ht).2.2.1 (hCent_t t ht).2.1).mp hsw
                apply hnot; rw [hSwapMem]
                have hmin_symm : (if t.2.1 < t.2.2 then t.2.1 else t.2.2) =
                    (if t.2.2 < t.2.1 then t.2.2 else t.2.1) := by
                  have hne := (hCent_t t ht).2.2.2; split_ifs <;> omega
                have hEqG1 : (if t.2.1 < t.2.2 then t.2.1 else t.2.2, t.2.2, t.2.1) =
                    G₁ (c', t.2.2, t.2.1) := by dsimp only [G₁]; rw [hmin_symm]
                rw [hEqG1]
                exact List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc'))))
              rcases List.mem_map.mp he_bdry with ⟨r, hr, hEqE⟩
              obtain ⟨hu_eq, hv_eq⟩ := Prod.mk.inj hEqE
              refine ⟨⟨r, List.mem_range.mp hr⟩, ?_⟩
              dsimp only [G₁]; rw [← hu_eq, ← hv_eq]
            · exfalso; apply hnot; rw [hSwapMem]
              rcases List.mem_map.mp h2 with ⟨t, ht, rfl⟩
              exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_map_of_mem (f := G₄) ht))
          · exfalso; apply hnot; rw [hSwapMem]
            rcases List.mem_map.mp h3 with ⟨t, ht, rfl⟩
            obtain ⟨y, hy⟩ := hPred t.1 t.2.1 t.2.2 ht
            change G₅ (t.1, y, t.2.1) ∈ _
            exact List.mem_append_right _ (List.mem_map_of_mem (f := G₅) hy)
        · exfalso; apply hnot; rw [hSwapMem]
          rcases List.mem_map.mp h4 with ⟨t, ht, rfl⟩
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := G₂) ht))))
      · exfalso; apply hnot; rw [hSwapMem]
        rcases List.mem_map.mp h5 with ⟨t, ht, rfl⟩
        obtain ⟨w, hw⟩ := hSucc t.1 t.2.1 t.2.2 ht
        change G₃ (t.1, t.2.2, w) ∈ _
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map_of_mem (f := G₃) hw)))
    · rintro ⟨k, rfl⟩ hmem_sw
      let u := R + k.val
      let v := R + (k.val + 1) % M
      have hm_nc : isCent (if u < v then u else v) = false := by
        split_ifs <;> simp only [isCent, decide_eq_false_iff_not, u, v] <;> omega
      have hsw_in := (hSwapMem (if u < v then u else v, v, u)).mp hmem_sw
      have hin1 : (if u < v then u else v, v, u) ∈ idxTris.map G₁ := by
        rcases List.mem_append.mp hsw_in with h1234 | h5
        · rcases List.mem_append.mp h1234 with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact h1
              · exfalso; rcases List.mem_map.mp h2 with ⟨t, ht, hE⟩
                have := (hCent_t t ht).1; rw [congrArg Prod.fst hE, hm_nc] at this; cases this
            · exfalso; rcases List.mem_map.mp h3 with ⟨t, ht, hE⟩
              have := (hCent_t t ht).1; rw [congrArg Prod.fst hE, hm_nc] at this; cases this
          · exfalso; rcases List.mem_map.mp h4 with ⟨t, ht, hE⟩
            have := (hCent_t t ht).1; rw [congrArg Prod.fst hE, hm_nc] at this; cases this
        · exfalso; rcases List.mem_map.mp h5 with ⟨t, ht, hE⟩
          have := (hCent_t t ht).1; rw [congrArg Prod.fst hE, hm_nc] at this; cases this
      rcases List.mem_map.mp hin1 with ⟨t, ht, hE⟩
      have hv_t : t.2.1 = v := congrArg (fun x => x.2.1) hE
      have hu_t : t.2.2 = u := congrArg (fun x => x.2.2) hE
      have hvu_dir : (v, u) ∈ dirEdges₀ := by
        rw [← hv_t, ← hu_t]; exact List.mem_flatMap.mpr ⟨t, ht, by simp⟩
      have huv_bdry : (u, v) ∈ bdryEdges₀ :=
        List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩
      exact (hBdry0InDir (u, v) huv_bdry).2 hvu_dir

  have hNextNe : ∀ k : Fin M, (k.val + 1) % M ≠ k.val := by
    intro k
    by_cases hlt : k.val + 1 < M
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : k.val + 1 = M := by omega
      rw [heq, Nat.mod_self]; omega

  have hBdryPairs_len : bdryPairs.length = 2 * M := by
    dsimp only [bdryPairs]
    rw [List.length_flatMap]
    have hEq : ((List.finRange M).map (fun k : Fin M =>
        ([(R + k.val, R + k.val),
          if R + k.val < R + (k.val + 1) % M then (R + k.val, R + (k.val + 1) % M)
          else (R + (k.val + 1) % M, R + k.val)]).length)) = List.replicate M 2 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp
    rw [hEq, List.sum_replicate, smul_eq_mul, mul_comm]

  have hBdryPairs_get : ∀ (k : Fin M),
      let u := R + k.val
      let v := R + (k.val + 1) % M
      have h0 : 2 * k.val < bdryPairs.length := by rw [hBdryPairs_len]; omega
      have h1 : 2 * k.val + 1 < bdryPairs.length := by rw [hBdryPairs_len]; omega
      bdryPairs[2 * k.val]'h0 = (u, u) ∧
      bdryPairs[2 * k.val + 1]'h1 = (if u < v then (u, v) else (v, u)) := by
    have hPairFlat : ∀ {α : Type} (L : List α) (f g : α → ℕ × ℕ) (i : ℕ) (hi : i < L.length),
        let out := L.flatMap (fun x => [f x, g x])
        ∃ (h0 : 2 * i < out.length) (h1 : 2 * i + 1 < out.length),
          out[2 * i]'h0 = f (L[i]'hi) ∧ out[2 * i + 1]'h1 = g (L[i]'hi) := by
      intro α L f g
      induction L with
      | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
      | cons a tl ih =>
        intro i hi
        cases i with
        | zero =>
          refine ⟨by simp [List.flatMap_cons], by simp [List.flatMap_cons], rfl, rfl⟩
        | succ j =>
          have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
          obtain ⟨h0, h1, e0, e1⟩ := ih j hj
          have hlen_tl : 2 * (j + 1) < ((a :: tl).flatMap (fun x => [f x, g x])).length := by
            simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
            omega
          have hlen_tl1 : 2 * (j + 1) + 1 < ((a :: tl).flatMap (fun x => [f x, g x])).length := by
            simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
            omega
          refine ⟨hlen_tl, hlen_tl1, ?_, ?_⟩
          · simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.getElem_cons_succ]
            exact e0
          · simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega, List.getElem_cons_succ]
            exact e1
    intro k
    have hi : k.val < (List.finRange M).length := by simp [k.isLt]
    obtain ⟨_, _, e0, e1⟩ := hPairFlat (List.finRange M)
      (fun m : Fin M => (R + m.val, R + m.val))
      (fun m : Fin M =>
        if R + m.val < R + (m.val + 1) % M then (R + m.val, R + (m.val + 1) % M)
        else (R + (m.val + 1) % M, R + m.val)) k.val hi
    have hfin : (List.finRange M)[k.val]'hi = k := by simp
    rw [hfin] at e0 e1
    exact ⟨e0, e1⟩

  have hBdryPairsNodup : bdryPairs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
    apply Fin.ext
    dsimp only at hEq ⊢
    have hi2 : i < 2 * M := hBdryPairs_len ▸ hi
    have hj2 : j < 2 * M := hBdryPairs_len ▸ hj
    let ki : Fin M := ⟨i / 2, by omega⟩
    let kj : Fin M := ⟨j / 2, by omega⟩
    obtain ⟨hi_ev, hi_od⟩ := hBdryPairs_get ki
    obtain ⟨hj_ev, hj_od⟩ := hBdryPairs_get kj
    have hOffLt : ∀ m : Fin M,
        let u := R + m.val; let v := R + (m.val + 1) % M
        (if u < v then (u, v) else (v, u)).1 < (if u < v then (u, v) else (v, u)).2 := by
      intro m
      dsimp only
      have hne : R + m.val ≠ R + (m.val + 1) % M := by have := hNextNe m; omega
      split_ifs with h
      · exact h
      · omega
    rcases Nat.mod_two_eq_zero_or_one i with hmi | hmi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hmj | hmj
    · have hi_eq : i = 2 * ki.val := by dsimp [ki]; omega
      have hj_eq : j = 2 * kj.val := by dsimp [kj]; omega
      have hgi : bdryPairs[i]'hi = bdryPairs[2 * ki.val]'(by rw [hBdryPairs_len]; omega) := by congr 1
      have hgj : bdryPairs[j]'hj = bdryPairs[2 * kj.val]'(by rw [hBdryPairs_len]; omega) := by congr 1
      rw [hgi, hgj, hi_ev, hj_ev] at hEq
      have : R + ki.val = R + kj.val := congrArg Prod.fst hEq
      omega
    · exfalso
      have hi_eq : i = 2 * ki.val := by dsimp [ki]; omega
      have hj_eq : j = 2 * kj.val + 1 := by dsimp [kj]; omega
      have hgi : bdryPairs[i]'hi = bdryPairs[2 * ki.val]'(by rw [hBdryPairs_len]; omega) := by congr 1
      have hgj : bdryPairs[j]'hj = bdryPairs[2 * kj.val + 1]'(by rw [hBdryPairs_len]; omega) := by congr 1
      rw [hgi, hgj, hi_ev, hj_od] at hEq
      have hlt := hOffLt kj
      dsimp only at hlt; rw [← hEq] at hlt
      exact Nat.lt_irrefl _ hlt
    · exfalso
      have hi_eq : i = 2 * ki.val + 1 := by dsimp [ki]; omega
      have hj_eq : j = 2 * kj.val := by dsimp [kj]; omega
      have hgi : bdryPairs[i]'hi = bdryPairs[2 * ki.val + 1]'(by rw [hBdryPairs_len]; omega) := by congr 1
      have hgj : bdryPairs[j]'hj = bdryPairs[2 * kj.val]'(by rw [hBdryPairs_len]; omega) := by congr 1
      rw [hgi, hgj, hi_od, hj_ev] at hEq
      have hlt := hOffLt ki
      dsimp only at hlt; rw [hEq] at hlt
      exact Nat.lt_irrefl _ hlt
    · have hi_eq : i = 2 * ki.val + 1 := by dsimp [ki]; omega
      have hj_eq : j = 2 * kj.val + 1 := by dsimp [kj]; omega
      have hgi : bdryPairs[i]'hi = bdryPairs[2 * ki.val + 1]'(by rw [hBdryPairs_len]; omega) := by congr 1
      have hgj : bdryPairs[j]'hj = bdryPairs[2 * kj.val + 1]'(by rw [hBdryPairs_len]; omega) := by congr 1
      rw [hgi, hgj, hi_od, hj_od] at hEq
      have hki_lt := ki.isLt
      have hkj_lt := kj.isLt
      let ni := (ki.val + 1) % M
      let nj := (kj.val + 1) % M
      have hPairEq : (ki.val = kj.val ∧ ni = nj) ∨ (ki.val = nj ∧ ni = kj.val) := by
        by_cases h1 : R + ki.val < R + ni <;> by_cases h2 : R + kj.val < R + nj <;>
          simp only [ni, nj, h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
      rcases hPairEq with ⟨hk_eq, _⟩ | ⟨h1, h2⟩
      · omega
      · exfalso
        dsimp only [ni, nj] at h1 h2
        by_cases hi1 : ki.val + 1 < M <;> by_cases hj1 : kj.val + 1 < M
        · rw [Nat.mod_eq_of_lt hi1] at h2
          rw [Nat.mod_eq_of_lt hj1] at h1
          omega
        · have hjM : kj.val + 1 = M := by omega
          rw [hjM, Nat.mod_self] at h1
          rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)] at h2
          omega
        · have hiM : ki.val + 1 = M := by omega
          rw [hiM, Nat.mod_self] at h2
          rw [← h2, zero_add, Nat.mod_eq_of_lt (by omega)] at h1
          omega
        · have hiM : ki.val + 1 = M := by omega
          rw [hiM, Nat.mod_self] at h2
          omega

  have hBdryEdgeChar : ∀ e : (ℕ × ℕ) × (ℕ × ℕ),
      e ∈ rawBdryPairEdges ↔
        ∃ k : Fin M,
          let u := R + k.val
          let v := R + (k.val + 1) % M
          let m := if u < v then u else v
          e = ((u, u), (m, u)) ∧ ¬ (u < v) ∨
          e = ((m, u), (v, v)) ∧ ¬ (u < v) ∨
          e = ((u, u), (u, v)) ∧ u < v ∨
          e = ((u, v), (v, v)) ∧ u < v := by
    intro e
    constructor
    · intro he
      rcases List.mem_map.mp he with ⟨r, _, rfl⟩
      let rv := r.val
      have hr2 : rv < 2 * M := hBdryPairs_len ▸ r.isLt
      let k : Fin M := ⟨rv / 2, by omega⟩
      let k1 : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      obtain ⟨hk0, hk1⟩ := hBdryPairs_get k
      obtain ⟨hk1_0, _⟩ := hBdryPairs_get k1
      rcases Nat.mod_two_eq_zero_or_one rv with hmr | hmr
      · have hr_eq : rv = 2 * k.val := by dsimp [k]; omega
        have hr1_mod : (rv + 1) % bdryPairs.length = 2 * k.val + 1 := by
          rw [hBdryPairs_len, hr_eq]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨k, ?_⟩
        have he1 : bdryPairs[r.val]'r.isLt = bdryPairs[2 * k.val]'(by rw [hBdryPairs_len]; omega) := by
          congr 1
        have he2 : bdryPairs[(r.val + 1) % bdryPairs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
            bdryPairs[2 * k.val + 1]'(by rw [hBdryPairs_len]; omega) := by
          congr 1
        rw [he1, he2, hk0, hk1]
        by_cases huv : R + k.val < R + (k.val + 1) % M <;> simp [huv]
      · have hr_eq : rv = 2 * k.val + 1 := by dsimp [k]; omega
        have hr1_mod : (rv + 1) % bdryPairs.length = 2 * k1.val := by
          rw [hBdryPairs_len, hr_eq]; dsimp only [k1]
          by_cases hlt : k.val + 1 < M
          · rw [Nat.mod_eq_of_lt hlt, show 2 * k.val + 1 + 1 = 2 * (k.val + 1) by omega,
              Nat.mod_eq_of_lt (by omega)]
          · have heq : k.val + 1 = M := by omega
            rw [heq, Nat.mod_self, show 2 * k.val + 1 + 1 = 2 * M by omega, Nat.mod_self, mul_zero]
        refine ⟨k, ?_⟩
        have he1 : bdryPairs[r.val]'r.isLt = bdryPairs[2 * k.val + 1]'(by rw [hBdryPairs_len]; omega) := by
          congr 1
        have he2 : bdryPairs[(r.val + 1) % bdryPairs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
            bdryPairs[2 * k1.val]'(by rw [hBdryPairs_len]; omega) := by
          congr 1
        rw [he1, he2, hk1, hk1_0]; dsimp only [k1]
        by_cases huv : R + k.val < R + (k.val + 1) % M <;> simp [huv]
    · rintro ⟨k, hCases⟩
      let k1 : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      obtain ⟨hk0, hk1⟩ := hBdryPairs_get k
      obtain ⟨hk1_0, _⟩ := hBdryPairs_get k1
      have hEven : (bdryPairs[2 * k.val]'(by rw [hBdryPairs_len]; omega),
          bdryPairs[2 * k.val + 1]'(by rw [hBdryPairs_len]; omega)) ∈ rawBdryPairEdges := by
        let r : Fin bdryPairs.length := ⟨2 * k.val, by rw [hBdryPairs_len]; omega⟩
        have hmod : (2 * k.val + 1) % bdryPairs.length = 2 * k.val + 1 := by
          rw [hBdryPairs_len]; exact Nat.mod_eq_of_lt (by omega)
        refine List.mem_map.mpr ⟨r, List.mem_finRange r, ?_⟩
        dsimp only [r]; exact Prod.ext rfl (by simp only [hmod])
      have hOdd : (bdryPairs[2 * k.val + 1]'(by rw [hBdryPairs_len]; omega),
          bdryPairs[2 * k1.val]'(by rw [hBdryPairs_len]; omega)) ∈ rawBdryPairEdges := by
        let r : Fin bdryPairs.length := ⟨2 * k.val + 1, by rw [hBdryPairs_len]; omega⟩
        have hmod : (2 * k.val + 1 + 1) % bdryPairs.length = 2 * k1.val := by
          rw [hBdryPairs_len]; dsimp only [k1]
          by_cases hlt : k.val + 1 < M
          · rw [Nat.mod_eq_of_lt hlt, show 2 * k.val + 1 + 1 = 2 * (k.val + 1) by omega,
              Nat.mod_eq_of_lt (by omega)]
          · have heq : k.val + 1 = M := by omega
            rw [heq, Nat.mod_self, show 2 * k.val + 1 + 1 = 2 * M by omega, Nat.mod_self, mul_zero]
        refine List.mem_map.mpr ⟨r, List.mem_finRange r, ?_⟩
        dsimp only [r]; exact Prod.ext rfl (by simp only [hmod])
      rw [hk0, hk1] at hEven
      rw [hk1, hk1_0] at hOdd
      dsimp only [k1] at hOdd
      rcases hCases with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
      · simpa [hn] using hEven
      · simpa [hn] using hOdd
      · simpa [hp] using hEven
      · simpa [hp] using hOdd

  have hBdryInF001 : ∀ k : Fin M,
      let u := R + k.val; let v := R + (k.val + 1) % M
      (u, v, if u < v then v else u) ∈ f001_raw := by
    intro k
    have he : (R + k.val, R + (k.val + 1) % M) ∈ bdryEdges₀ :=
      List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩
    have hu_nc : isCent (R + k.val) = false := by
      simp only [isCent, decide_eq_false_iff_not]; omega
    have hv_nc : isCent (R + (k.val + 1) % M) = false := by
      simp only [isCent, decide_eq_false_iff_not]; omega
    obtain ⟨c, hc⟩ := (hDirNonCent _ _ hu_nc hv_nc).mp (hBdry0InDir _ he).1
    exact hf001_perm.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem (f := F₅) hc))

  have hBdryInF011 : ∀ k : Fin M,
      let u := R + k.val; let v := R + (k.val + 1) % M
      (if u < v then u else v, u, v) ∈ f011_raw := by
    intro k
    have he : (R + k.val, R + (k.val + 1) % M) ∈ bdryEdges₀ :=
      List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩
    have hu_nc : isCent (R + k.val) = false := by
      simp only [isCent, decide_eq_false_iff_not]; omega
    have hv_nc : isCent (R + (k.val + 1) % M) = false := by
      simp only [isCent, decide_eq_false_iff_not]; omega
    obtain ⟨c, hc⟩ := (hDirNonCent _ _ hu_nc hv_nc).mp (hBdry0InDir _ he).1
    exact hf011_perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := G₁) hc)))))

  have hBdrySlInFaces : ∀ e ∈ rawBdryPairEdges,
      (∃ f ∈ f001_raw, e = ((f.1, f.2.2), (f.2.1, f.2.2))) ∨
      (∃ g ∈ f011_raw, e = ((g.1, g.2.1), (g.1, g.2.2))) := by
    intro e he
    obtain ⟨k, hCases⟩ := (hBdryEdgeChar e).mp he
    let u := R + k.val; let v := R + (k.val + 1) % M
    rcases hCases with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · left; refine ⟨(u, v, if u < v then v else u), hBdryInF001 k, ?_⟩; simp [u, v, hn]
    · right; refine ⟨(if u < v then u else v, u, v), hBdryInF011 k, ?_⟩; simp [u, v, hn]
    · right; refine ⟨(if u < v then u else v, u, v), hBdryInF011 k, ?_⟩; simp [u, v, hp]
    · left; refine ⟨(u, v, if u < v then v else u), hBdryInF001 k, ?_⟩; simp [u, v, hp]

  have hf001Twin : ∀ f ∈ f001_raw,
      (((f.1, f.2.2), (f.2.1, f.2.2)) ∈ rawBdryPairEdges ↔ (f.2.1, f.1, f.2.2) ∉ f001_raw) := by
    intro f hf
    rw [hUnpaired001 f hf, hBdryEdgeChar]
    have hne := hf001Ne f hf
    constructor
    · rintro ⟨k, hCases⟩
      refine ⟨k, ?_⟩
      let u := R + k.val; let v := R + (k.val + 1) % M
      rcases hCases with ⟨hEq, hn⟩ | ⟨hEq, hn⟩ | ⟨hEq, hp⟩ | ⟨hEq, hp⟩
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨⟨hf1, hfd⟩, ⟨hf21, _⟩⟩ := hEq
        dsimp only; simp only [hn, ↓reduceIte] at hf21 ⊢
        exact Prod.ext hf1 (Prod.ext hf21 hfd)
      · exfalso; simp only [Prod.mk.injEq] at hEq
        have hne_uv : u ≠ v := by have := hNextNe k; dsimp [u, v]; omega
        simp only [hn, ↓reduceIte] at hEq
        exact hne_uv (hEq.1.2.symm.trans hEq.2.2)
      · exfalso; simp only [Prod.mk.injEq] at hEq
        exact hne (hEq.1.1.trans hEq.2.1.symm)
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨⟨hf1, _⟩, ⟨hf21, hvd⟩⟩ := hEq
        dsimp only; simp only [hp, ↓reduceIte]
        exact Prod.ext hf1 (Prod.ext hf21 hvd)
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      let u := R + k.val; let v := R + (k.val + 1) % M
      by_cases huv : u < v
      · right; right; right; simp [u, v, huv]
      · left; simp [u, v, huv]

  have hf011Twin : ∀ g ∈ f011_raw,
      (((g.1, g.2.1), (g.1, g.2.2)) ∈ rawBdryPairEdges ↔ (g.1, g.2.2, g.2.1) ∉ f011_raw) := by
    intro g hg
    rw [hUnpaired011 g hg, hBdryEdgeChar]
    have hne := hf011Ne g hg
    constructor
    · rintro ⟨k, hCases⟩
      refine ⟨k, ?_⟩
      let u := R + k.val; let v := R + (k.val + 1) % M
      rcases hCases with ⟨hEq, hn⟩ | ⟨hEq, hn⟩ | ⟨hEq, hp⟩ | ⟨hEq, hp⟩
      · exfalso; simp only [Prod.mk.injEq] at hEq
        have hne_uv : u ≠ v := by have := hNextNe k; dsimp [u, v]; omega
        simp only [hn, ↓reduceIte] at hEq
        exact hne_uv (hEq.1.1.symm.trans hEq.2.1)
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨⟨hg1, hg21⟩, ⟨_, hg22⟩⟩ := hEq
        dsimp only; simp only [hn, ↓reduceIte] at hg1 ⊢
        exact Prod.ext hg1 (Prod.ext hg21 hg22)
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨⟨hg1, hg21⟩, ⟨_, hg22⟩⟩ := hEq
        dsimp only; simp only [hp, ↓reduceIte]
        exact Prod.ext hg1 (Prod.ext hg21 hg22)
      · exfalso; simp only [Prod.mk.injEq] at hEq
        exact hne (hEq.1.2.trans hEq.2.2.symm)
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      let u := R + k.val; let v := R + (k.val + 1) % M
      by_cases huv : u < v
      · right; right; left; simp [u, v, huv]
      · right; left; simp [u, v, huv]

  have hSubdiv1Pt : ∀ (Q₀ V : List (ℝ × ℝ)) (t : ℝ) (ν : Fin Q₀.length → ℝ),
      V.length = Q₀.length →
      t ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ k : Fin Q₀.length,
        let k1 := (k.val + 1) % Q₀.length
        V.getD k1 (0, 0) - V.getD k.val (0, 0) =
          (ν k) • (Q₀.getD k1 (0, 0) - Q₀.getD k.val (0, 0))) →
      (∀ k : Fin Q₀.length, 0 < 1 + s * ν k) →
      let Q_s := List.zipWith (fun p v => p + s • v) Q₀ V
      let Q_t := List.zipWith (fun p v => p + (s * t) • v) Q₀ V
      let subPts : ℕ → List ℝ := fun m =>
        if hm : m < Q₀.length then
          let μ := 1 + s * ν ⟨m, hm⟩
          [if R + m < R + (m + 1) % Q₀.length then (t * μ) / ((1 - t) + t * μ)
           else (1 - t) / ((1 - t) + t * μ)]
        else []
      let bp := (List.finRange Q₀.length).flatMap (fun k =>
        let u := R + k.val
        let v := R + (k.val + 1) % Q₀.length
        [(u, u), if u < v then (u, v) else (v, u)])
      (∀ m : ℕ, m < Q₀.length →
        List.IsChain (· < ·) ((0 : ℝ) :: (subPts m ++ [1])) ∧ (subPts m).length = 1) ∧
      subdivPoly2D Q_t subPts =
        bp.map (fun p =>
          (1 - t) • Q₀.getD (p.1 - R) (0, 0) + t • Q_s.getD (p.2 - R) (0, 0)) := by
    intro Q₀ V t ν hVlen ht hEdge hPos Q_s Q_t subPts bp
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1mt : 0 < 1 - t := by linarith
    have hQs_len : Q_s.length = Q₀.length := by simp [Q_s, hVlen]
    have hQt_len : Q_t.length = Q₀.length := by simp [Q_t, hVlen]
    have hGetD_Q0 : ∀ (i : ℕ) (hi : i < Q₀.length), Q₀.getD i (0, 0) = Q₀[i]'hi := by
      intro i hi; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hGetD_V : ∀ (i : ℕ) (hi : i < Q₀.length), V.getD i (0, 0) = V[i]'(hVlen ▸ hi) := by
      intro i hi; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hVlen ▸ hi), Option.getD_some]
    have hGetD_Qs : ∀ (i : ℕ) (hi : i < Q₀.length),
        Q_s.getD i (0, 0) = Q₀[i]'hi + s • V[i]'(hVlen ▸ hi) := by
      intro i hi; have hi_s : i < Q_s.length := hQs_len ▸ hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_s, Option.getD_some]
      exact List.getElem_zipWith
    have hGet_Qt : ∀ (i : ℕ) (hi : i < Q_t.length),
        Q_t[i]'hi = Q₀[i]'(hQt_len ▸ hi) + (s * t) • V[i]'(hVlen ▸ hQt_len ▸ hi) :=
      fun _ _ => List.getElem_zipWith
    refine ⟨?_, ?_⟩
    · intro m hm
      dsimp only [subPts]; simp only [hm, ↓reduceDIte]
      let μ := 1 + s * ν ⟨m, hm⟩
      have hμ : 0 < μ := hPos ⟨m, hm⟩
      have hden : 0 < (1 - t) + t * μ := by positivity
      have hθ_bounds :
          0 < (if R + m < R + (m + 1) % Q₀.length then (t * μ) / ((1 - t) + t * μ)
               else (1 - t) / ((1 - t) + t * μ)) ∧
          (if R + m < R + (m + 1) % Q₀.length then (t * μ) / ((1 - t) + t * μ)
           else (1 - t) / ((1 - t) + t * μ)) < 1 := by
        split_ifs
        · exact ⟨div_pos (mul_pos ht0 hμ) hden, (div_lt_one hden).mpr (by linarith)⟩
        · exact ⟨div_pos h1mt hden, (div_lt_one hden).mpr (by nlinarith)⟩
      simp only [List.singleton_append]
      exact ⟨List.isChain_cons_cons.mpr ⟨hθ_bounds.1,
        List.isChain_cons_cons.mpr ⟨hθ_bounds.2, List.isChain_singleton 1⟩⟩, rfl⟩
    · unfold subdivPoly2D; dsimp only [bp]; rw [List.map_flatMap]
      have hFinCast : ∀ {β : Type} (n₁ n₂ : ℕ) (hn : n₁ = n₂) (f : Fin n₁ → List β) (g : Fin n₂ → List β),
          (∀ i : ℕ, ∀ (h1 : i < n₁) (h2 : i < n₂), f ⟨i, h1⟩ = g ⟨i, h2⟩) →
          (List.finRange n₁).flatMap f = (List.finRange n₂).flatMap g := by
        intro β n₁ n₂ hn f g hfg; subst hn; congr 1; funext k; exact hfg k.val k.isLt k.isLt
      refine hFinCast Q_t.length Q₀.length hQt_len _ _ (fun m hm_t hm => ?_)
      have hm1 : (m + 1) % Q₀.length < Q₀.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hm)
      have hm1_t : (m + 1) % Q_t.length < Q_t.length := by simpa only [hQt_len] using hm1
      dsimp only [subPts]
      simp only [hm, ↓reduceDIte, List.map_cons, List.map_nil]
      have hmod_eq : (m + 1) % Q_t.length = (m + 1) % Q₀.length := by rw [hQt_len]
      have hq0 : Q_t[m]'hm_t = Q₀[m]'hm + (s * t) • V[m]'(hVlen ▸ hm) := hGet_Qt m hm_t
      have hq1 : Q_t[(m + 1) % Q_t.length]'hm1_t =
          Q₀[(m + 1) % Q₀.length]'hm1 + (s * t) • V[(m + 1) % Q₀.length]'(hVlen ▸ hm1) := by
        have h := hGet_Qt ((m + 1) % Q_t.length) hm1_t
        simpa only [hmod_eq] using h
      have hSub1 : R + m - R = m := Nat.add_sub_cancel_left R m
      have hSub2 : R + (m + 1) % Q₀.length - R = (m + 1) % Q₀.length := Nat.add_sub_cancel_left R _
      have hE := hEdge ⟨m, hm⟩; dsimp only at hE
      rw [hGetD_Q0 m hm, hGetD_Q0 ((m + 1) % Q₀.length) hm1,
          hGetD_V m hm, hGetD_V ((m + 1) % Q₀.length) hm1] at hE
      have hV1 : V[(m + 1) % Q₀.length]'(hVlen ▸ hm1) =
          V[m]'(hVlen ▸ hm) + (ν ⟨m, hm⟩) • (Q₀[(m + 1) % Q₀.length]'hm1 - Q₀[m]'hm) := by
        rw [← hE]; abel
      let μ := 1 + s * ν ⟨m, hm⟩
      have hμ : 0 < μ := hPos ⟨m, hm⟩
      have hden_ne : (1 - t) + t * μ ≠ 0 := ne_of_gt (by positivity)
      rw [hq0, hq1]
      congr 1
      · rw [hSub1, hGetD_Q0 m hm, hGetD_Qs m hm]
        ext <;> simp only [sub_zero, one_smul, zero_smul, add_zero,
          Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
      · refine congrArg (· :: []) ?_
        by_cases huv : R + m < R + (m + 1) % Q₀.length
        · simp only [huv, ↓reduceIte, hSub1, hSub2,
            hGetD_Q0 m hm, hGetD_Qs ((m + 1) % Q₀.length) hm1, hV1]
          dsimp only [μ] at hden_ne ⊢
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> field_simp [hden_ne] <;> ring
        · simp only [huv, ↓reduceIte, hSub1, hSub2,
            hGetD_Q0 ((m + 1) % Q₀.length) hm1, hGetD_Qs m hm, hV1]
          dsimp only [μ] at hden_ne ⊢
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> field_simp [hden_ne] <;> ring

  
  let N_v : ℕ := activeV.length
  have hNv_pos : 0 < N_v := by
    rcases List.exists_mem_of_ne_nil idxTris hIdxNe with ⟨τ₀, hτ₀⟩
    have hm : τ₀.1 ∈ activeV :=
      List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨τ₀, hτ₀, by simp⟩)
    exact List.length_pos_of_mem hm

  let valOf : Fin N_v → ℕ := fun i => activeV[i.val]'i.isLt
  have hActNodup : activeV.Nodup := List.nodup_dedup _
  have hValOf_inj : Function.Injective valOf :=
    fun _ _ h => Fin.ext (hActNodup.getElem_inj_iff.mp h)

  let idxV : ℕ → Fin N_v := fun w =>
    if hw : w ∈ activeV then ⟨activeV.idxOf w, List.idxOf_lt_length_of_mem hw⟩
    else ⟨0, hNv_pos⟩

  have hValIdx : ∀ {w : ℕ}, w ∈ activeV → valOf (idxV w) = w := by
    intro w hw
    dsimp only [valOf, idxV]
    simp only [hw, ↓reduceDIte, List.getElem_idxOf]

  have hIdxVal : ∀ (i : Fin N_v), idxV (valOf i) = i := by
    intro i
    apply hValOf_inj
    exact hValIdx (List.getElem_mem i.isLt)

  have hIdxV_inj : ∀ {w₁ w₂ : ℕ}, w₁ ∈ activeV → w₂ ∈ activeV → idxV w₁ = idxV w₂ → w₁ = w₂ := by
    intro w₁ w₂ h1 h2 hEq
    rw [← hValIdx h1, ← hValIdx h2, hEq]

  have hTriAct : ∀ t ∈ idxTris, t.1 ∈ activeV ∧ t.2.1 ∈ activeV ∧ t.2.2 ∈ activeV := by
    intro t ht
    exact ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
           List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
           List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)⟩

  have hActBdry : ∀ r < M, R + r ∈ activeV := by
    intro r hr
    obtain ⟨c, hc, _⟩ := (hBdryTwin ⟨r, hr⟩).1
    exact (hTriAct _ hc).2.1

  have hActI : ∀ q ∈ rI,
      q.1 ∈ activeV ∧ q.2.1 ∈ activeV ∧ q.2.2.1 ∈ activeV ∧ q.2.2.2 ∈ activeV := by
    intro q hq; rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hTriAct t ht
    exact ⟨h1, h2, h3, by split_ifs <;> assumption⟩

  have hActII : ∀ q ∈ rII,
      q.1 ∈ activeV ∧ q.2.1 ∈ activeV ∧ q.2.2.1 ∈ activeV ∧ q.2.2.2 ∈ activeV := by
    intro q hq; rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hTriAct t ht
    exact ⟨h1, by split_ifs <;> assumption, h3, h2⟩

  have hActIII : ∀ q ∈ rIII,
      q.1 ∈ activeV ∧ q.2.1 ∈ activeV ∧ q.2.2.1 ∈ activeV ∧ q.2.2.2 ∈ activeV := by
    intro q hq; rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hTriAct t ht
    exact ⟨h1, h1, h2, h3⟩

  have hActBdryPairs : ∀ p ∈ bdryPairs, p.1 ∈ activeV ∧ p.2 ∈ activeV := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨k, _, hkp⟩
    have hu := hActBdry k.val k.isLt
    have hv := hActBdry ((k.val + 1) % M) (Nat.mod_lt _ hM_pos)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkp
    rcases hkp with rfl | rfl
    · exact ⟨hu, hu⟩
    · split_ifs <;> [exact ⟨hu, hv⟩; exact ⟨hv, hu⟩]

  let V0_dom : Fin N_v → ℝ × ℝ := fun i => evalIdxVert2D intDom P_dom₀ (valOf i)
  let V0_tgt : Fin N_v → ℝ × ℝ := fun i => evalIdxVert2D intTgt P_tgt₀ (valOf i)
  let V1_dom : Fin N_v → ℝ × ℝ := fun i => evalIdxVert2D intDom Pd_1 (valOf i)
  let V1_tgt : Fin N_v → ℝ × ℝ := fun i => evalIdxVert2D intTgt Pt_1 (valOf i)

  let mapTet4 : ℕ × ℕ × ℕ × ℕ → Fin N_v × Fin N_v × Fin N_v × Fin N_v :=
    fun q => (idxV q.1, idxV q.2.1, idxV q.2.2.1, idxV q.2.2.2)
  let tetsI : List (Fin N_v × Fin N_v × Fin N_v × Fin N_v) := rI.map mapTet4
  let tetsII : List (Fin N_v × Fin N_v × Fin N_v × Fin N_v) := rII.map mapTet4
  let tetsIII : List (Fin N_v × Fin N_v × Fin N_v × Fin N_v) := rIII.map mapTet4

  have htetsI_ne : tetsI ≠ [] := by
    dsimp only [tetsI, rI]
    intro hnil
    exact hIdxNe (List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp hnil))

  have hDetI : ∀ q ∈ tetsI,
      0 < det2D (V0_dom q.2.1 - V0_dom q.1) (V0_dom q.2.2.1 - V0_dom q.1) ∧
      0 < (σ₂ : ℝ) * det2D (V0_tgt q.2.1 - V0_tgt q.1) (V0_tgt q.2.2.1 - V0_tgt q.1) := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨qr, hqr, rfl⟩
    rcases List.mem_map.mp hqr with ⟨τ, hτ, rfl⟩
    obtain ⟨hc, hu, hv⟩ := hTriAct τ hτ
    have hD := hDets_s τ hτ
    dsimp only [V0_dom, V0_tgt, mapTet4]
    rw [hValIdx hc, hValIdx hu, hValIdx hv]
    exact ⟨hD.1, hD.2.2.2.1⟩

  have hDetII : ∀ q ∈ tetsII,
      0 < det2D (V0_dom q.2.1 - V0_dom q.1) (V1_dom q.2.2.1 - V1_dom q.2.2.2) ∧
      0 < (σ₂ : ℝ) * det2D (V0_tgt q.2.1 - V0_tgt q.1) (V1_tgt q.2.2.1 - V1_tgt q.2.2.2) := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨qr, hqr, rfl⟩
    rcases List.mem_map.mp hqr with ⟨τ, hτ, rfl⟩
    obtain ⟨hc, hu, hv⟩ := hTriAct τ hτ
    have hm : (if τ.2.1 < τ.2.2 then τ.2.1 else τ.2.2) ∈ activeV := by split_ifs <;> assumption
    have hD := hDets_s τ hτ
    dsimp only [V0_dom, V0_tgt, V1_dom, V1_tgt, mapTet4]
    rw [hValIdx hc, hValIdx hm, hValIdx hv, hValIdx hu]
    exact ⟨hD.2.1, hD.2.2.2.2.1⟩

  have hDetIII : ∀ q ∈ tetsIII,
      0 < det2D (V1_dom q.2.2.1 - V1_dom q.2.1) (V1_dom q.2.2.2 - V1_dom q.2.1) ∧
      0 < (σ₂ : ℝ) * det2D (V1_tgt q.2.2.1 - V1_tgt q.2.1) (V1_tgt q.2.2.2 - V1_tgt q.2.1) := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨qr, hqr, rfl⟩
    rcases List.mem_map.mp hqr with ⟨τ, hτ, rfl⟩
    obtain ⟨hc, hu, hv⟩ := hTriAct τ hτ
    have hD := hDets_s τ hτ
    dsimp only [V1_dom, V1_tgt, mapTet4]
    rw [hValIdx hc, hValIdx hu, hValIdx hv]
    exact ⟨hD.2.2.1, hD.2.2.2.2.2⟩

  have hV0_props : ∀ u₀ : Fin N_v,
      φ (V0_dom u₀) = V0_tgt u₀ ∧ V0_dom u₀ ∈ jordanDisk2D P_dom₀ := by
    intro u₀
    obtain ⟨_, hφ_eq, hmem⟩ := hActV_props (valOf u₀) (List.getElem_mem u₀.isLt)
    exact ⟨hφ_eq, hmem⟩

  have hBaseCov : ∀ d ∈ idxTris.map (evalIdxTri2D intDom P_dom₀),
      ∃ q ∈ tetsI, (V0_dom q.1, V0_dom q.2.1, V0_dom q.2.2.1) = d := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨τ, hτ, rfl⟩
    obtain ⟨hc, hu, hv⟩ := hTriAct τ hτ
    let qr := (τ.1, τ.2.1, τ.2.2, if τ.2.1 < τ.2.2 then τ.2.2 else τ.2.1)
    have hq_mem : mapTet4 qr ∈ tetsI :=
      List.mem_map_of_mem (List.mem_map_of_mem hτ)
    refine ⟨mapTet4 qr, hq_mem, ?_⟩
    dsimp only [V0_dom, mapTet4, qr, evalIdxTri2D]
    rw [hValIdx hc, hValIdx hu, hValIdx hv]

  have hBaseI : ∀ q ∈ tetsI, ∃ τ ∈ idxTris,
      (V0_dom q.1, V0_dom q.2.1, V0_dom q.2.2.1) = evalIdxTri2D intDom P_dom₀ τ ∧
      (V0_tgt q.1, V0_tgt q.2.1, V0_tgt q.2.2.1) = evalIdxTri2D intTgt P_tgt₀ τ := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨qr, hqr, rfl⟩
    rcases List.mem_map.mp hqr with ⟨τ, hτ, rfl⟩
    obtain ⟨hc, hu, hv⟩ := hTriAct τ hτ
    refine ⟨τ, hτ, ?_, ?_⟩ <;>
      (dsimp only [V0_dom, V0_tgt, mapTet4, evalIdxTri2D]; rw [hValIdx hc, hValIdx hu, hValIdx hv])

  have hBaseII : ∀ q ∈ tetsII, ∃ τ ∈ idxTris,
      let d := evalIdxTri2D intDom P_dom₀ τ
      let u := evalIdxTri2D intTgt P_tgt₀ τ
      (V0_dom q.1 = d.1 ∧ V0_tgt q.1 = u.1) ∧
      ((V0_dom q.2.1 = d.2.1 ∧ V0_tgt q.2.1 = u.2.1) ∨
       (V0_dom q.2.1 = d.2.2 ∧ V0_tgt q.2.1 = u.2.2)) := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨qr, hqr, rfl⟩
    rcases List.mem_map.mp hqr with ⟨τ, hτ, rfl⟩
    obtain ⟨hc, hu, hv⟩ := hTriAct τ hτ
    refine ⟨τ, hτ, ?_, ?_⟩
    · dsimp only [V0_dom, V0_tgt, mapTet4, evalIdxTri2D]; rw [hValIdx hc]; exact ⟨rfl, rfl⟩
    · dsimp only [V0_dom, V0_tgt, mapTet4, evalIdxTri2D]
      by_cases hlt : τ.2.1 < τ.2.2
      · left; rw [if_pos hlt, hValIdx hu]; exact ⟨rfl, rfl⟩
      · right; rw [if_neg hlt, hValIdx hv]; exact ⟨rfl, rfl⟩

  have hTopII_in_III : ∀ q ∈ tetsII, ∃ q' ∈ tetsIII, q.2.2.1 = q'.2.2.2 ∧ q.2.2.2 = q'.2.2.1 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨qr, hqr, rfl⟩
    rcases List.mem_map.mp hqr with ⟨τ, hτ, rfl⟩
    exact ⟨mapTet4 (τ.1, τ.1, τ.2.1, τ.2.2),
      List.mem_map_of_mem (List.mem_map_of_mem hτ), rfl, rfl⟩

  
  let rawTopTris : List (Fin N_v × Fin N_v × Fin N_v) :=
    tetsIII.map (fun q => (q.2.1, q.2.2.1, q.2.2.2))
  have hPd1_len : Pd_1.length = M := by simp [Pd_1, M, hvDom_len]
  have hPt1_len : Pt_1.length = M := by simp [Pt_1, M, hvTgt_len, ← hLen_dom_tgt]

  have hTopMesh_ex : ∃ (bdryIdx1 : ℕ → Fin N_v) (intEdges1 : List (Fin N_v × Fin N_v)),
      (∀ w₁ : Fin N_v, ∃ τ ∈ rawTopTris, w₁ = τ.1 ∨ w₁ = τ.2.1 ∨ w₁ = τ.2.2) ∧
      (∀ r : Fin Pd_1.length, V1_dom (bdryIdx1 r.val) = Pd_1[r.val]'r.isLt) ∧
      (∀ r : Fin Pt_1.length, V1_tgt (bdryIdx1 r.val) = Pt_1[r.val]'r.isLt) ∧
      let dirEdges1 := rawTopTris.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
      let bdryEdges1 := (List.range Pd_1.length).map (fun r => (bdryIdx1 r, bdryIdx1 ((r + 1) % Pd_1.length)))
      dirEdges1.Nodup ∧ dirEdges1.Perm (bdryEdges1 ++ intEdges1 ++ intEdges1.map Prod.swap) := by
    let bdryIdx1 : ℕ → Fin N_v := fun r => idxV (R + r)
    let mapE : ℕ × ℕ → Fin N_v × Fin N_v := fun e => (idxV e.1, idxV e.2)
    have hRawTopEq : rawTopTris = idxTris.map (fun t => (idxV t.1, idxV t.2.1, idxV t.2.2)) := by
      dsimp only [rawTopTris, tetsIII, rIII, mapTet4]
      rw [List.map_map, List.map_map]; rfl
    let dirEdges1 := rawTopTris.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
    let bdryEdges1 := (List.range Pd_1.length).map (fun r => (bdryIdx1 r, bdryIdx1 ((r + 1) % Pd_1.length)))
    have hDir1_eq : dirEdges1 = dirEdges₀.map mapE := by
      dsimp only [dirEdges1, dirEdges₀, mapE]
      rw [hRawTopEq, List.flatMap_map, List.map_flatMap]; rfl
    have hBdry1_eq : bdryEdges1 = bdryEdges₀.map mapE := by
      dsimp only [bdryEdges1, bdryEdges₀, bdryIdx1, mapE]
      rw [hPd1_len, List.map_map]; rfl
    have hDir0Act : ∀ e ∈ dirEdges₀, e.1 ∈ activeV ∧ e.2 ∈ activeV := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨t, ht, hmem⟩
      obtain ⟨h1, h2, h3⟩ := hTriAct t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h3⟩
      · exact ⟨h3, h1⟩
    have hMapE_inj : ∀ {e₁ e₂ : ℕ × ℕ},
        (e₁.1 ∈ activeV ∧ e₁.2 ∈ activeV) → (e₂.1 ∈ activeV ∧ e₂.2 ∈ activeV) →
        mapE e₁ = mapE e₂ → e₁ = e₂ := by
      intro e₁ e₂ h1 h2 hEq
      exact Prod.ext (hIdxV_inj h1.1 h2.1 (congrArg Prod.fst hEq))
        (hIdxV_inj h1.2 h2.2 (congrArg Prod.snd hEq))
    have hDir1Nodup : dirEdges1.Nodup := by
      rw [hDir1_eq]
      exact hDir0Nodup.map_on (fun x hx y hy hxy => hMapE_inj (hDir0Act x hx) (hDir0Act y hy) hxy)
    have hBdry1Nodup : bdryEdges1.Nodup := by
      rw [hBdry1_eq]
      exact hBdry0Nodup.map_on (fun x hx y hy hxy =>
        hMapE_inj (hDir0Act x (hBdry0InDir x hx).1) (hDir0Act y (hBdry0InDir y hy).1) hxy)
    have hDir1Ne : ∀ e' ∈ dirEdges1, e'.1 ≠ e'.2 := by
      intro e' he'; rw [hDir1_eq] at he'
      rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      intro hEq; exact hDir0Ne e he (hIdxV_inj (hDir0Act e he).1 (hDir0Act e he).2 hEq)
    have hBdry1InDir : ∀ e' ∈ bdryEdges1, e' ∈ dirEdges1 := by
      intro e' he'; rw [hBdry1_eq] at he'; rw [hDir1_eq]
      rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      exact List.mem_map_of_mem (hBdry0InDir e he).1
    have hDir1Twin : ∀ e' ∈ dirEdges1, (e' ∈ bdryEdges1 ↔ Prod.swap e' ∉ dirEdges1) := by
      intro e' he'; rw [hDir1_eq] at he'
      rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      have heAct := hDir0Act e he
      have hL : mapE e ∈ bdryEdges1 ↔ e ∈ bdryEdges₀ := by
        rw [hBdry1_eq]; constructor
        · intro hm; rcases List.mem_map.mp hm with ⟨x, hx, hxe⟩
          exact (hMapE_inj (hDir0Act x (hBdry0InDir x hx).1) heAct hxe) ▸ hx
        · exact List.mem_map_of_mem
      have hR : Prod.swap (mapE e) ∈ dirEdges1 ↔ Prod.swap e ∈ dirEdges₀ := by
        rw [show Prod.swap (mapE e) = mapE (Prod.swap e) from rfl, hDir1_eq]; constructor
        · intro hm; rcases List.mem_map.mp hm with ⟨x, hx, hxe⟩
          exact (hMapE_inj (hDir0Act x hx) ⟨heAct.2, heAct.1⟩ hxe) ▸ hx
        · exact List.mem_map_of_mem
      rw [hL, not_iff_not.mpr hR]
      exact ⟨fun hb => (hBdry0InDir e hb).2, fun hns => by_contra fun hnb => hns (hInt0Swap e he hnb)⟩
    obtain ⟨intEdges1, hPerm1⟩ :=
      hPermEngine1 N_v Pd_1.length rawTopTris bdryIdx1
        hDir1Nodup hBdry1Nodup hDir1Ne hBdry1InDir hDir1Twin
    refine ⟨bdryIdx1, intEdges1, ?_, ?_, ?_, hDir1Nodup, hPerm1⟩
    · intro w₁
      have hw_mem : valOf w₁ ∈ activeV := List.getElem_mem w₁.isLt
      rcases List.mem_flatMap.mp (List.mem_dedup.mp hw_mem) with ⟨t, ht, hmem⟩
      refine ⟨(idxV t.1, idxV t.2.1, idxV t.2.2), ?_, ?_⟩
      · rw [hRawTopEq]; exact List.mem_map_of_mem ht
      · rw [← hIdxVal w₁]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2 | h3
        · left; rw [h1]
        · right; left; rw [h2]
        · right; right; rw [h3]
    · intro r
      have hr : r.val < M := hPd1_len ▸ r.isLt
      dsimp only [V1_dom, bdryIdx1]
      rw [hValIdx (hActBdry r.val hr)]
      unfold evalIdxVert2D
      have hn : ¬ (R + r.val < intDom.length) := by dsimp [R]; omega
      have hsub : R + r.val - intDom.length = r.val := Nat.add_sub_cancel_left _ _
      simp only [hn, ↓reduceIte, hsub, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem r.isLt, Option.getD_some]
    · intro r
      have hr : r.val < M := hPt1_len ▸ r.isLt
      dsimp only [V1_tgt, bdryIdx1]
      rw [hValIdx (hActBdry r.val hr)]
      unfold evalIdxVert2D
      have hn : ¬ (R + r.val < intTgt.length) := by rw [hIntTgtLen]; dsimp [R]; omega
      have hsub : R + r.val - intTgt.length = r.val := by rw [hIntTgtLen]; exact Nat.add_sub_cancel_left _ _
      simp only [hn, ↓reduceIte, hsub, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem r.isLt, Option.getD_some]

  
  have hSliceMesh_all : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      let rawSliceTris : List ((Fin N_v × Fin N_v) × (Fin N_v × Fin N_v) × (Fin N_v × Fin N_v)) :=
        (tetsI.map (fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.2.1, q.2.2.2)))) ++
        (tetsII.flatMap (fun q =>
          [((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.1, q.2.2.1)),
           ((q.1, q.2.2.2), (q.2.1, q.2.2.1), (q.1, q.2.2.1))])) ++
        (tetsIII.map (fun q => ((q.1, q.2.1), (q.1, q.2.2.1), (q.1, q.2.2.2))))
      ∃ (K_sl : ℕ) (pairOf : Fin K_sl → Fin N_v × Fin N_v)
        (subPts_dom subPts_tgt : ℕ → List ℝ)
        (bdryIdx_t : ℕ → Fin K_sl)
        (sliceTris : List (Fin K_sl × Fin K_sl × Fin K_sl))
        (intEdges_t : List (Fin K_sl × Fin K_sl)),
        Function.Injective pairOf ∧
        sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) = rawSliceTris ∧
        (∀ m : ℕ, m < M →
          List.IsChain (· < ·) ((0 : ℝ) :: (subPts_dom m ++ [1])) ∧
          List.IsChain (· < ·) ((0 : ℝ) :: (subPts_tgt m ++ [1])) ∧
          (subPts_dom m).length = (subPts_tgt m).length) ∧
        (∀ α : Fin K_sl, ∃ τ ∈ sliceTris, α = τ.1 ∨ α = τ.2.1 ∨ α = τ.2.2) ∧
        (let V_sl_dom : Fin K_sl → ℝ × ℝ := fun α =>
           (1 - t) • V0_dom (pairOf α).1 + t • V1_dom (pairOf α).2
         let V_sl_tgt : Fin K_sl → ℝ × ℝ := fun α =>
           (1 - t) • V0_tgt (pairOf α).1 + t • V1_tgt (pairOf α).2
         let Pd_sub := subdivPoly2D (Pd_t t) subPts_dom
         let Pt_sub := subdivPoly2D (Pt_t t) subPts_tgt
         (∀ r : Fin Pd_sub.length, V_sl_dom (bdryIdx_t r.val) = Pd_sub[r.val]'r.isLt) ∧
         (∀ r : Fin Pt_sub.length, V_sl_tgt (bdryIdx_t r.val) = Pt_sub[r.val]'r.isLt) ∧
         let dirEdges_t := sliceTris.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)])
         let bdryEdges_t := (List.range Pd_sub.length).map (fun r =>
           (bdryIdx_t r, bdryIdx_t ((r + 1) % Pd_sub.length)))
         dirEdges_t.Nodup ∧
         dirEdges_t.Perm (bdryEdges_t ++ intEdges_t ++ intEdges_t.map Prod.swap)) := by
    intro t ht rawSliceTris
    let mapPair : ℕ × ℕ → Fin N_v × Fin N_v := fun p => (idxV p.1, idxV p.2)
    let mapF3 : ℕ × ℕ × ℕ → Fin N_v × Fin N_v × Fin N_v := fun f => (idxV f.1, idxV f.2.1, idxV f.2.2)
    let rawBdryPairsFin : List (Fin N_v × Fin N_v) := bdryPairs.map mapPair

    have hActF001 : ∀ f ∈ f001_raw, f.1 ∈ activeV ∧ f.2.1 ∈ activeV ∧ f.2.2 ∈ activeV := by
      intro f hf; dsimp only [f001_raw, hsFaces001] at hf
      rcases List.mem_append.mp hf with hfI | hfII
      · rcases List.mem_flatMap.mp hfI with ⟨q, hq, hqf⟩
        obtain ⟨ha1, ha2, ha3, ha4⟩ := hActI q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqf
        rcases hqf with rfl | rfl | rfl <;> [exact ⟨ha1, ha2, ha4⟩; exact ⟨ha2, ha3, ha4⟩; exact ⟨ha3, ha1, ha4⟩]
      · rcases List.mem_flatMap.mp hfII with ⟨q, hq, hqf⟩
        obtain ⟨ha1, ha2, ha3, ha4⟩ := hActII q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqf
        rcases hqf with rfl | rfl <;> [exact ⟨ha1, ha2, ha4⟩; exact ⟨ha2, ha1, ha3⟩]

    have hActF011 : ∀ g ∈ f011_raw, g.1 ∈ activeV ∧ g.2.1 ∈ activeV ∧ g.2.2 ∈ activeV := by
      intro g hg; dsimp only [f011_raw, hsFaces011] at hg
      rcases List.mem_append.mp hg with hgII | hgIII
      · rcases List.mem_flatMap.mp hgII with ⟨q, hq, hqg⟩
        obtain ⟨ha1, ha2, ha3, ha4⟩ := hActII q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqg
        rcases hqg with rfl | rfl <;> [exact ⟨ha2, ha4, ha3⟩; exact ⟨ha1, ha3, ha4⟩]
      · rcases List.mem_flatMap.mp hgIII with ⟨q, hq, hqg⟩
        obtain ⟨ha1, ha2, ha3, ha4⟩ := hActIII q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqg
        rcases hqg with rfl | rfl | rfl <;> [exact ⟨ha1, ha2, ha3⟩; exact ⟨ha1, ha3, ha4⟩; exact ⟨ha1, ha4, ha2⟩]

    have hMapPair_inj : ∀ {p₁ p₂ : ℕ × ℕ},
        (p₁.1 ∈ activeV ∧ p₁.2 ∈ activeV) → (p₂.1 ∈ activeV ∧ p₂.2 ∈ activeV) →
        mapPair p₁ = mapPair p₂ → p₁ = p₂ := by
      intro p₁ p₂ h1 h2 heq
      exact Prod.ext (hIdxV_inj h1.1 h2.1 (congrArg Prod.fst heq))
        (hIdxV_inj h1.2 h2.2 (congrArg Prod.snd heq))

    have hMapF3_inj : ∀ {f₁ f₂ : ℕ × ℕ × ℕ},
        (f₁.1 ∈ activeV ∧ f₁.2.1 ∈ activeV ∧ f₁.2.2 ∈ activeV) →
        (f₂.1 ∈ activeV ∧ f₂.2.1 ∈ activeV ∧ f₂.2.2 ∈ activeV) →
        mapF3 f₁ = mapF3 f₂ → f₁ = f₂ := by
      intro f₁ f₂ h1 h2 heq
      exact Prod.ext (hIdxV_inj h1.1 h2.1 (congrArg Prod.fst heq))
        (Prod.ext (hIdxV_inj h1.2.1 h2.2.1 (congrArg (fun x => x.2.1) heq))
          (hIdxV_inj h1.2.2 h2.2.2 (congrArg (fun x => x.2.2) heq)))

    have hf001_eq : hsFaces001 tetsI tetsII = f001_raw.map mapF3 := by
      dsimp only [hsFaces001, f001_raw, tetsI, tetsII, mapTet4, mapF3]
      simp only [List.map_append, List.flatMap_map, List.map_flatMap]; rfl
    have hf011_eq : hsFaces011 tetsII tetsIII = f011_raw.map mapF3 := by
      dsimp only [hsFaces011, f011_raw, tetsII, tetsIII, mapTet4, mapF3]
      simp only [List.map_append, List.flatMap_map, List.map_flatMap]; rfl

    have htetsII_nodup : tetsII.Nodup := by
      dsimp only [tetsII]
      refine hrIINodup.map_on (fun x hx y hy hxy => ?_)
      obtain ⟨hx1, hx2, hx3, hx4⟩ := hActII x hx
      obtain ⟨hy1, hy2, hy3, hy4⟩ := hActII y hy
      exact Prod.ext (hIdxV_inj hx1 hy1 (congrArg Prod.fst hxy))
        (Prod.ext (hIdxV_inj hx2 hy2 (congrArg (fun z => z.2.1) hxy))
          (Prod.ext (hIdxV_inj hx3 hy3 (congrArg (fun z => z.2.2.1) hxy))
            (hIdxV_inj hx4 hy4 (congrArg (fun z => z.2.2.2) hxy))))

    have hBdryPairsFinNodup : rawBdryPairsFin.Nodup :=
      hBdryPairsNodup.map_on (fun x hx y hy hxy =>
        hMapPair_inj (hActBdryPairs x hx) (hActBdryPairs y hy) hxy)
    have hBdryPairsFinGe3 : 3 ≤ rawBdryPairsFin.length := by
      dsimp only [rawBdryPairsFin]; rw [List.length_map, hBdryPairs_len]; omega
    have hf001FinNodup : (hsFaces001 tetsI tetsII).Nodup := by
      rw [hf001_eq]
      exact hf001Nodup.map_on (fun x hx y hy hxy => hMapF3_inj (hActF001 x hx) (hActF001 y hy) hxy)
    have hf011FinNodup : (hsFaces011 tetsII tetsIII).Nodup := by
      rw [hf011_eq]
      exact hf011Nodup.map_on (fun x hx y hy hxy => hMapF3_inj (hActF011 x hx) (hActF011 y hy) hxy)
    have hf001FinNe : ∀ f' ∈ hsFaces001 tetsI tetsII, f'.1 ≠ f'.2.1 := by
      intro f' hf'; rw [hf001_eq] at hf'
      rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
      intro hEq; exact hf001Ne f hf (hIdxV_inj (hActF001 f hf).1 (hActF001 f hf).2.1 hEq)
    have hf011FinNe : ∀ g' ∈ hsFaces011 tetsII tetsIII, g'.2.1 ≠ g'.2.2 := by
      intro g' hg'; rw [hf011_eq] at hg'
      rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
      intro hEq; exact hf011Ne g hg (hIdxV_inj (hActF011 g hg).2.1 (hActF011 g hg).2.2 hEq)
    have htetsIITopNe : ∀ q' ∈ tetsII, q'.2.2.1 ≠ q'.2.2.2 := by
      intro q' hq'; rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
      intro hEq; exact hrIITopNe q hq (hIdxV_inj (hActII q hq).2.2.1 (hActII q hq).2.2.2 hEq)
    have htetsIITierNe : ∀ q₁' ∈ tetsII, ∀ q₂' ∈ tetsII, q₁'.1 ≠ q₂'.2.1 := by
      intro q₁' hq₁' q₂' hq₂'
      rcases List.mem_map.mp hq₁' with ⟨q₁, hq₁, rfl⟩
      rcases List.mem_map.mp hq₂' with ⟨q₂, hq₂, rfl⟩
      intro hEq; exact hrIITierNe q₁ hq₁ q₂ hq₂ (hIdxV_inj (hActII q₁ hq₁).1 (hActII q₂ hq₂).2.1 hEq)

    let rawBdryEdgesFin := (List.finRange rawBdryPairsFin.length).map (fun r =>
      (rawBdryPairsFin[r.val]'r.isLt,
       rawBdryPairsFin[(r.val + 1) % rawBdryPairsFin.length]'(Nat.mod_lt _
         (Nat.zero_lt_of_lt r.isLt))))
    have hRawBdryEdgesFin_eq :
        rawBdryEdgesFin = rawBdryPairEdges.map (fun e => (mapPair e.1, mapPair e.2)) := by
      apply List.ext_getElem
      · simp [rawBdryEdgesFin, rawBdryPairEdges, rawBdryPairsFin]
      · intro i hi1 hi2; simp [rawBdryEdgesFin, rawBdryPairEdges, rawBdryPairsFin]
    have hActRawBdryEdge : ∀ e ∈ rawBdryPairEdges,
        (e.1.1 ∈ activeV ∧ e.1.2 ∈ activeV) ∧ (e.2.1 ∈ activeV ∧ e.2.2 ∈ activeV) := by
      intro e he; rcases List.mem_map.mp he with ⟨r, _, rfl⟩
      exact ⟨hActBdryPairs _ (List.getElem_mem r.isLt),
        hActBdryPairs _ (List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))⟩

    have hBdryFinInFaces : ∀ e' ∈ rawBdryEdgesFin,
        (∃ f' ∈ hsFaces001 tetsI tetsII, e' = ((f'.1, f'.2.2), (f'.2.1, f'.2.2))) ∨
        (∃ g' ∈ hsFaces011 tetsII tetsIII, e' = ((g'.1, g'.2.1), (g'.1, g'.2.2))) := by
      intro e' he'; rw [hRawBdryEdgesFin_eq] at he'
      rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      rcases hBdrySlInFaces e he with ⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩
      · left; refine ⟨mapF3 f, ?_, rfl⟩; rw [hf001_eq]; exact List.mem_map_of_mem hf
      · right; refine ⟨mapF3 g, ?_, rfl⟩; rw [hf011_eq]; exact List.mem_map_of_mem hg

    have hf001FinTwin : ∀ f' ∈ hsFaces001 tetsI tetsII,
        (((f'.1, f'.2.2), (f'.2.1, f'.2.2)) ∈ rawBdryEdgesFin ↔
          (f'.2.1, f'.1, f'.2.2) ∉ hsFaces001 tetsI tetsII) := by
      intro f' hf'; rw [hf001_eq] at hf'
      rcases List.mem_map.mp hf' with ⟨f, hf, rfl⟩
      have hfAct := hActF001 f hf
      have hLhs : ((idxV f.1, idxV f.2.2), (idxV f.2.1, idxV f.2.2)) ∈ rawBdryEdgesFin ↔
          ((f.1, f.2.2), (f.2.1, f.2.2)) ∈ rawBdryPairEdges := by
        rw [hRawBdryEdgesFin_eq]; constructor
        · intro hm; rcases List.mem_map.mp hm with ⟨e, he, hee⟩
          obtain ⟨he1, he2⟩ := hActRawBdryEdge e he
          have hp1 := hMapPair_inj (p₁ := e.1) (p₂ := (f.1, f.2.2)) he1 ⟨hfAct.1, hfAct.2.2⟩
            (congrArg Prod.fst hee)
          have hp2 := hMapPair_inj (p₁ := e.2) (p₂ := (f.2.1, f.2.2)) he2 ⟨hfAct.2.1, hfAct.2.2⟩
            (congrArg Prod.snd hee)
          have he_eq : e = ((f.1, f.2.2), (f.2.1, f.2.2)) := Prod.ext hp1 hp2
          rwa [← he_eq]
        · exact List.mem_map_of_mem
      have hRhs : (idxV f.2.1, idxV f.1, idxV f.2.2) ∈ hsFaces001 tetsI tetsII ↔
          (f.2.1, f.1, f.2.2) ∈ f001_raw := by
        rw [show (idxV f.2.1, idxV f.1, idxV f.2.2) = mapF3 (f.2.1, f.1, f.2.2) from rfl, hf001_eq]
        constructor
        · intro hm; rcases List.mem_map.mp hm with ⟨x, hx, hxf⟩
          have hx_eq : x = (f.2.1, f.1, f.2.2) :=
            hMapF3_inj (f₁ := x) (f₂ := (f.2.1, f.1, f.2.2))
              (hActF001 x hx) ⟨hfAct.2.1, hfAct.1, hfAct.2.2⟩ hxf
          rwa [← hx_eq]
        · exact List.mem_map_of_mem
      rw [hLhs, not_iff_not.mpr hRhs]
      exact hf001Twin f hf

    have hf011FinTwin : ∀ g' ∈ hsFaces011 tetsII tetsIII,
        (((g'.1, g'.2.1), (g'.1, g'.2.2)) ∈ rawBdryEdgesFin ↔
          (g'.1, g'.2.2, g'.2.1) ∉ hsFaces011 tetsII tetsIII) := by
      intro g' hg'; rw [hf011_eq] at hg'
      rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
      have hgAct := hActF011 g hg
      have hLhs : ((idxV g.1, idxV g.2.1), (idxV g.1, idxV g.2.2)) ∈ rawBdryEdgesFin ↔
          ((g.1, g.2.1), (g.1, g.2.2)) ∈ rawBdryPairEdges := by
        rw [hRawBdryEdgesFin_eq]; constructor
        · intro hm; rcases List.mem_map.mp hm with ⟨e, he, hee⟩
          obtain ⟨he1, he2⟩ := hActRawBdryEdge e he
          have hp1 := hMapPair_inj (p₁ := e.1) (p₂ := (g.1, g.2.1)) he1 ⟨hgAct.1, hgAct.2.1⟩
            (congrArg Prod.fst hee)
          have hp2 := hMapPair_inj (p₁ := e.2) (p₂ := (g.1, g.2.2)) he2 ⟨hgAct.1, hgAct.2.2⟩
            (congrArg Prod.snd hee)
          have he_eq : e = ((g.1, g.2.1), (g.1, g.2.2)) := Prod.ext hp1 hp2
          rwa [← he_eq]
        · exact List.mem_map_of_mem
      have hRhs : (idxV g.1, idxV g.2.2, idxV g.2.1) ∈ hsFaces011 tetsII tetsIII ↔
          (g.1, g.2.2, g.2.1) ∈ f011_raw := by
        rw [show (idxV g.1, idxV g.2.2, idxV g.2.1) = mapF3 (g.1, g.2.2, g.2.1) from rfl, hf011_eq]
        constructor
        · intro hm; rcases List.mem_map.mp hm with ⟨x, hx, hxg⟩
          have hx_eq : x = (g.1, g.2.2, g.2.1) :=
            hMapF3_inj (f₁ := x) (f₂ := (g.1, g.2.2, g.2.1))
              (hActF011 x hx) ⟨hgAct.1, hgAct.2.2, hgAct.2.1⟩ hxg
          rwa [← hx_eq]
        · exact List.mem_map_of_mem
      rw [hLhs, not_iff_not.mpr hRhs]
      exact hf011Twin g hg

    obtain ⟨K_sl, pairOf, bdryIdx_sl, sliceTris, intEdges_sl,
      hPairInj, hSliceMapEq, hSlInc, hBdrySlPair, hDirSlNodup, hDirSlPerm⟩ :=
      hPermEngineSl N_v N_v tetsI tetsII tetsIII rawBdryPairsFin
        htetsI_ne htetsII_nodup hBdryPairsFinNodup hBdryPairsFinGe3
        hf001FinNodup hf011FinNodup hf001FinNe hf011FinNe
        htetsIITopNe htetsIITierNe hBdryFinInFaces hf001FinTwin hf011FinTwin

    let ν_tgt_cast : Fin P_tgt₀.length → ℝ :=
      fun k => ν_tgt ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen_dom_tgt.symm⟩
    have hPosDom : ∀ k : Fin P_dom₀.length, 0 < 1 + s * ν_dom k :=
      fun k => by linarith [(hScale_s k).1]
    have hPosTgt : ∀ k : Fin P_tgt₀.length, 0 < 1 + s * ν_tgt_cast k :=
      fun k => by dsimp [ν_tgt_cast]; linarith [(hScale_s ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen_dom_tgt.symm⟩).2]
    have hEdgeTgtCast : ∀ k : Fin P_tgt₀.length,
        let k1 := (k.val + 1) % P_tgt₀.length
        vTgt.getD k1 (0, 0) - vTgt.getD k.val (0, 0) =
          (ν_tgt_cast k) • (P_tgt₀.getD k1 (0, 0) - P_tgt₀.getD k.val (0, 0)) := by
      intro k
      have hk := hν_tgt_spec ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hLen_dom_tgt.symm⟩
      have hmod : (k.val + 1) % P_tgt₀.length = (k.val + 1) % P_dom₀.length := by
        rw [hLen_dom_tgt]
      dsimp only [ν_tgt_cast]
      rw [hmod]
      exact hk

    obtain ⟨hChainDom, hSubDom_eq⟩ :=
      hSubdiv1Pt P_dom₀ vDom t ν_dom hvDom_len ht hν_dom_spec hPosDom
    obtain ⟨hChainTgt, hSubTgt_eq⟩ :=
      hSubdiv1Pt P_tgt₀ vTgt t ν_tgt_cast hvTgt_len ht hEdgeTgtCast hPosTgt

    let subPts_dom : ℕ → List ℝ := fun m =>
      if hm : m < P_dom₀.length then
        let μ := 1 + s * ν_dom ⟨m, hm⟩
        [if R + m < R + (m + 1) % P_dom₀.length then (t * μ) / ((1 - t) + t * μ)
         else (1 - t) / ((1 - t) + t * μ)]
      else []
    let subPts_tgt : ℕ → List ℝ := fun m =>
      if hm : m < P_tgt₀.length then
        let μ := 1 + s * ν_tgt_cast ⟨m, hm⟩
        [if R + m < R + (m + 1) % P_tgt₀.length then (t * μ) / ((1 - t) + t * μ)
         else (1 - t) / ((1 - t) + t * μ)]
      else []

    have hBpTgt_eq :
        (List.finRange P_tgt₀.length).flatMap (fun k =>
          let u := R + k.val; let v := R + (k.val + 1) % P_tgt₀.length
          [(u, u), if u < v then (u, v) else (v, u)]) = bdryPairs := by
      dsimp only [bdryPairs, M]
      have hFinCast2 : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (f : Fin n₁ → List (ℕ × ℕ)) (g : Fin n₂ → List (ℕ × ℕ)),
          (∀ i : ℕ, ∀ (h1 : i < n₁) (h2 : i < n₂), f ⟨i, h1⟩ = g ⟨i, h2⟩) →
          (List.finRange n₁).flatMap f = (List.finRange n₂).flatMap g := by
        intro n₁ n₂ hn f g hfg; subst hn; congr 1; funext k; exact hfg k.val k.isLt k.isLt
      exact hFinCast2 P_tgt₀.length P_dom₀.length hLen_dom_tgt.symm _ _
        (fun i _ _ => by simp [hLen_dom_tgt])

    have hBdryPairGeR : ∀ p ∈ bdryPairs, R ≤ p.1 ∧ R ≤ p.2 := by
      intro p hp; rcases List.mem_flatMap.mp hp with ⟨k, _, hkp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkp
      rcases hkp with rfl | rfl
      · exact ⟨Nat.le_add_right R _, Nat.le_add_right R _⟩
      · split_ifs <;> exact ⟨Nat.le_add_right R _, Nat.le_add_right R _⟩

    let Pd_sub := subdivPoly2D (Pd_t t) subPts_dom
    let Pt_sub := subdivPoly2D (Pt_t t) subPts_tgt
    have hPd_sub_len : Pd_sub.length = rawBdryPairsFin.length := by
      change (subdivPoly2D (Pd_t t) subPts_dom).length = rawBdryPairsFin.length
      rw [hSubDom_eq, List.length_map]; dsimp only [rawBdryPairsFin, bdryPairs, M]
      rw [List.length_map]
    have hPt_sub_len : Pt_sub.length = rawBdryPairsFin.length := by
      change (subdivPoly2D (Pt_t t) subPts_tgt).length = rawBdryPairsFin.length
      rw [hSubTgt_eq, hBpTgt_eq, List.length_map, List.length_map]

    refine ⟨K_sl, pairOf, subPts_dom, subPts_tgt, bdryIdx_sl, sliceTris, intEdges_sl,
      hPairInj, hSliceMapEq, ?_, hSlInc, ?_, ?_, hDirSlNodup, ?_⟩
    · intro m hm
      have hm_tgt : m < P_tgt₀.length := hLen_dom_tgt ▸ hm
      obtain ⟨hc1, hl1⟩ := hChainDom m hm
      obtain ⟨hc2, hl2⟩ := hChainTgt m hm_tgt
      exact ⟨hc1, hc2, hl1.trans hl2.symm⟩
    · intro r
      have hrFin : r.val < rawBdryPairsFin.length := hPd_sub_len ▸ r.isLt
      have hrRaw : r.val < bdryPairs.length := by simpa [rawBdryPairsFin] using hrFin
      have hPairEq : pairOf (bdryIdx_sl r.val) = mapPair (bdryPairs[r.val]'hrRaw) := by
        simpa [rawBdryPairsFin] using hBdrySlPair ⟨r.val, hrFin⟩
      obtain ⟨ha0, ha1⟩ := hActBdryPairs _ (List.getElem_mem hrRaw)
      obtain ⟨hge0, hge1⟩ := hBdryPairGeR _ (List.getElem_mem hrRaw)
      dsimp only
      rw [hPairEq]; dsimp only [mapPair, V0_dom, V1_dom]
      rw [hValIdx ha0, hValIdx ha1]
      have hev0 : evalIdxVert2D intDom P_dom₀ (bdryPairs[r.val]'hrRaw).1 =
          P_dom₀.getD ((bdryPairs[r.val]'hrRaw).1 - R) (0, 0) := by
        unfold evalIdxVert2D
        have hn : ¬ ((bdryPairs[r.val]'hrRaw).1 < intDom.length) := by dsimp [R] at hge0; omega
        simp [hn, R]
      have hev1 : evalIdxVert2D intDom Pd_1 (bdryPairs[r.val]'hrRaw).2 =
          Pd_1.getD ((bdryPairs[r.val]'hrRaw).2 - R) (0, 0) := by
        unfold evalIdxVert2D
        have hn : ¬ ((bdryPairs[r.val]'hrRaw).2 < intDom.length) := by dsimp [R] at hge1; omega
        simp [hn, R]
      rw [hev0, hev1]
      have hSubElem : Pd_sub[r.val]'r.isLt =
          (bdryPairs.map (fun p =>
            (1 - t) • P_dom₀.getD (p.1 - R) (0, 0) +
            t • Pd_1.getD (p.2 - R) (0, 0)))[r.val]'(by rw [List.length_map]; exact hrRaw) := by
        congr 1
      rw [hSubElem, List.getElem_map]
    · intro r
      have hrFin : r.val < rawBdryPairsFin.length := hPt_sub_len ▸ r.isLt
      have hrRaw : r.val < bdryPairs.length := by simpa [rawBdryPairsFin] using hrFin
      have hPairEq : pairOf (bdryIdx_sl r.val) = mapPair (bdryPairs[r.val]'hrRaw) := by
        simpa [rawBdryPairsFin] using hBdrySlPair ⟨r.val, hrFin⟩
      obtain ⟨ha0, ha1⟩ := hActBdryPairs _ (List.getElem_mem hrRaw)
      obtain ⟨hge0, hge1⟩ := hBdryPairGeR _ (List.getElem_mem hrRaw)
      dsimp only
      rw [hPairEq]; dsimp only [mapPair, V0_tgt, V1_tgt]
      rw [hValIdx ha0, hValIdx ha1]
      have hev0 : evalIdxVert2D intTgt P_tgt₀ (bdryPairs[r.val]'hrRaw).1 =
          P_tgt₀.getD ((bdryPairs[r.val]'hrRaw).1 - R) (0, 0) := by
        unfold evalIdxVert2D; rw [hIntTgtLen]
        have hn : ¬ ((bdryPairs[r.val]'hrRaw).1 < intDom.length) := by dsimp [R] at hge0; omega
        simp [hn, R]
      have hev1 : evalIdxVert2D intTgt Pt_1 (bdryPairs[r.val]'hrRaw).2 =
          Pt_1.getD ((bdryPairs[r.val]'hrRaw).2 - R) (0, 0) := by
        unfold evalIdxVert2D; rw [hIntTgtLen]
        have hn : ¬ ((bdryPairs[r.val]'hrRaw).2 < intDom.length) := by dsimp [R] at hge1; omega
        simp [hn, R]
      rw [hev0, hev1]
      have hPtSubEq : Pt_sub = bdryPairs.map (fun p =>
          (1 - t) • P_tgt₀.getD (p.1 - R) (0, 0) +
          t • Pt_1.getD (p.2 - R) (0, 0)) := by
        change subdivPoly2D (Pt_t t) subPts_tgt = _
        rw [hSubTgt_eq, hBpTgt_eq]
      have hSubElem : Pt_sub[r.val]'r.isLt =
          (bdryPairs.map (fun p =>
            (1 - t) • P_tgt₀.getD (p.1 - R) (0, 0) +
            t • Pt_1.getD (p.2 - R) (0, 0)))[r.val]'(by rw [List.length_map]; exact hrRaw) := by
        congr 1
      rw [hSubElem, List.getElem_map]
    · change (List.flatMap (fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]) sliceTris).Perm
        ((List.range Pd_sub.length).map (fun r =>
          (bdryIdx_sl r, bdryIdx_sl ((r + 1) % Pd_sub.length))) ++
          intEdges_sl ++ intEdges_sl.map Prod.swap)
      rw [hPd_sub_len]
      exact hDirSlPerm

  
  
  
  obtain ⟨hTetBary, hSlabI, hSlabII, hSlabIII, _, _⟩ := tet3_slab_bary_and_trapezoid_seam
  obtain ⟨_, hSubdivInv, hMeshConf⟩ := indexed_tri_mesh_winding_conforming

  have hPd_0 : Pd_t 0 = P_dom₀ := by
    dsimp only [Pd_t]
    apply List.ext_getElem
    · simp [hvDom_len]
    · intro i hi1 hi2; rw [List.getElem_zipWith]; simp

  have hPt_0 : Pt_t 0 = P_tgt₀ := by
    dsimp only [Pt_t]
    apply List.ext_getElem
    · simp [hvTgt_len]
    · intro i hi1 hi2; rw [List.getElem_zipWith]; simp

  have hPd_1 : Pd_t 1 = Pd_1 := by dsimp only [Pd_t, Pd_1]; simp only [mul_one]
  have hPt_1 : Pt_t 1 = Pt_1 := by dsimp only [Pt_t, Pt_1]; simp only [mul_one]

  let mkPairI : (Fin N_v × Fin N_v × Fin N_v × Fin N_v) → Tet3 × Tet3 := fun q =>
    ((mkCubePt (V0_dom q.1) 0, mkCubePt (V0_dom q.2.1) 0,
      mkCubePt (V0_dom q.2.2.1) 0, mkCubePt (V1_dom q.2.2.2) 1),
     (mkCubePt (V0_tgt q.1) z₀, mkCubePt (V0_tgt q.2.1) z₀,
      mkCubePt (V0_tgt q.2.2.1) z₀, mkCubePt (V1_tgt q.2.2.2) (z₀ + slope_z)))
  let mkPairII : (Fin N_v × Fin N_v × Fin N_v × Fin N_v) → Tet3 × Tet3 := fun q =>
    ((mkCubePt (V0_dom q.1) 0, mkCubePt (V0_dom q.2.1) 0,
      mkCubePt (V1_dom q.2.2.1) 1, mkCubePt (V1_dom q.2.2.2) 1),
     (mkCubePt (V0_tgt q.1) z₀, mkCubePt (V0_tgt q.2.1) z₀,
      mkCubePt (V1_tgt q.2.2.1) (z₀ + slope_z), mkCubePt (V1_tgt q.2.2.2) (z₀ + slope_z)))
  let mkPairIII : (Fin N_v × Fin N_v × Fin N_v × Fin N_v) → Tet3 × Tet3 := fun q =>
    ((mkCubePt (V0_dom q.1) 0, mkCubePt (V1_dom q.2.1) 1,
      mkCubePt (V1_dom q.2.2.1) 1, mkCubePt (V1_dom q.2.2.2) 1),
     (mkCubePt (V0_tgt q.1) z₀, mkCubePt (V1_tgt q.2.1) (z₀ + slope_z),
      mkCubePt (V1_tgt q.2.2.1) (z₀ + slope_z), mkCubePt (V1_tgt q.2.2.2) (z₀ + slope_z)))

  let blocks : List ((Tet3 × Tet3) ×
      List ((Fin N_v × Fin N_v) × (Fin N_v × Fin N_v) × (Fin N_v × Fin N_v))) :=
    (tetsI.map (fun q => (mkPairI q, [((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.2.1, q.2.2.2))]))) ++
    (tetsII.map (fun q => (mkPairII q,
      [((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.1, q.2.2.1)),
       ((q.1, q.2.2.2), (q.2.1, q.2.2.1), (q.1, q.2.2.1))]))) ++
    (tetsIII.map (fun q => (mkPairIII q, [((q.1, q.2.1), (q.1, q.2.2.1), (q.1, q.2.2.2))])))
  let allPairs : List (Tet3 × Tet3) := blocks.map Prod.fst
  let cells_half : List PolyCell3 := allPairs.map (fun P => tetCell P.1)

  have hMapFstPair : ∀ {α β γ : Type} (L : List α) (f : α → β) (g : α → γ),
      (L.map (fun q => (f q, g q))).map Prod.fst = L.map f := by
    intro α β γ L f g; rw [List.map_map]; rfl
  have hFlatSndSing : ∀ {α β γ : Type} (L : List α) (f : α → β) (g : α → γ),
      (L.map (fun q => (f q, [g q]))).flatMap Prod.snd = L.map g := by
    intro α β γ L f g
    induction L with
    | nil => rfl
    | cons hd tl ih => simp [ih]
  have hFlatSndList : ∀ {α β γ : Type} (L : List α) (f : α → β) (g : α → List γ),
      (L.map (fun q => (f q, g q))).flatMap Prod.snd = L.flatMap g := by
    intro α β γ L f g; rw [List.flatMap_map]

  have hallPairs_eq : allPairs =
      tetsI.map mkPairI ++ tetsII.map mkPairII ++ tetsIII.map mkPairIII := by
    dsimp only [allPairs, blocks]
    rw [List.map_append, List.map_append,
        hMapFstPair tetsI, hMapFstPair tetsII, hMapFstPair tetsIII]

  have hPairBasic : ∀ P ∈ allPairs,
      0 < tetDet P.1 ∧
      (interior (polyCellSet (tetCell P.1))).Nonempty ∧
      (∀ x : R3, (tetAffineMap P.1 P.2 x) 2 = z₀ + slope_z * (x 2)) ∧
      (∀ x ∈ polyCellSet (tetCell P.1), x 2 ∈ Set.Icc (0 : ℝ) 1) := by
    intro P hP; rw [hallPairs_eq] at hP
    rcases List.mem_append.mp hP with hI_II | hIII
    · rcases List.mem_append.mp hI_II with hI | hII
      · rcases List.mem_map.mp hI with ⟨q, hq, rfl⟩
        have hSl := hSlabI (V0_dom q.1) (V0_dom q.2.1) (V0_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V0_tgt q.2.1) (V0_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
        have hd : 0 < tetDet (mkPairI q).1 := by rw [hSl.1]; exact (hDetI q hq).1
        exact ⟨hd, (hTetBary (mkPairI q).1 (mkPairI q).2 hd).2.2.1, (hSl.2.2 hd).1, (hSl.2.2 hd).2.1⟩
      · rcases List.mem_map.mp hII with ⟨q, hq, rfl⟩
        have hSl := hSlabII (V0_dom q.1) (V0_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V0_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
        have hd : 0 < tetDet (mkPairII q).1 := by rw [hSl.1]; exact (hDetII q hq).1
        exact ⟨hd, (hTetBary (mkPairII q).1 (mkPairII q).2 hd).2.2.1, (hSl.2.2 hd).1, (hSl.2.2 hd).2.1⟩
    · rcases List.mem_map.mp hIII with ⟨q, hq, rfl⟩
      have hSl := hSlabIII (V0_dom q.1) (V1_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
        (V0_tgt q.1) (V1_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
      have hd : 0 < tetDet (mkPairIII q).1 := by rw [hSl.1]; exact (hDetIII q hq).1
      exact ⟨hd, (hTetBary (mkPairIII q).1 (mkPairIII q).2 hd).2.2.1, (hSl.2.2 hd).1, (hSl.2.2 hd).2.1⟩

  
  obtain ⟨bdryIdx1, intEdges1, hVertInc1, hBdryDom1, hBdryTgt1, hEdgesNodup1, hEdgesPerm1⟩ :=
    hTopMesh_ex
  obtain ⟨hSimp_Pd1, _, hSimp_Pt1⟩ := hSlices s ⟨le_of_lt hs_pos, hs_le_slab⟩
  have hTopNonempty : rawTopTris ≠ [] := by
    rcases List.exists_mem_of_ne_nil tetsI htetsI_ne with ⟨q0, _⟩
    obtain ⟨τ0, hτ0, _⟩ := hVertInc1 q0.2.2.2
    exact List.ne_nil_of_mem hτ0
  have hDetTop_dom : ∀ τ ∈ rawTopTris,
      0 < ((1 : ℤ) : ℝ) * det2D (V1_dom τ.2.1 - V1_dom τ.1) (V1_dom τ.2.2 - V1_dom τ.1) := by
    intro τ hτ; rcases List.mem_map.mp hτ with ⟨q, hq, rfl⟩; simpa using (hDetIII q hq).1
  have hDetTop_tgt : ∀ τ ∈ rawTopTris,
      0 < (σ₂ : ℝ) * det2D (V1_tgt τ.2.1 - V1_tgt τ.1) (V1_tgt τ.2.2 - V1_tgt τ.1) := by
    intro τ hτ; rcases List.mem_map.mp hτ with ⟨q, hq, rfl⟩; exact (hDetIII q hq).2
  obtain ⟨_, _, _, _, hCov_top_dom, hInter_top_dom⟩ :=
    hMeshConf N_v V1_dom 1 Pd_1 bdryIdx1 rawTopTris intEdges1
      (Or.inl rfl) hSimp_Pd1 hTopNonempty hDetTop_dom hVertInc1 hBdryDom1
      ⟨hEdgesNodup1, hEdgesPerm1⟩
  have hPdPt1_len_eq : Pd_1.length = Pt_1.length := hPd1_len.trans hPt1_len.symm
  obtain ⟨_, _, _, _, hCov_top_tgt, hInter_top_tgt⟩ :=
    hMeshConf N_v V1_tgt σ₂ Pt_1 bdryIdx1 rawTopTris intEdges1
      hσ₂_cases hSimp_Pt1 hTopNonempty hDetTop_tgt hVertInc1 hBdryTgt1
      ⟨hEdgesNodup1, hPdPt1_len_eq ▸ hEdgesPerm1⟩

  
  have hAtZ0 : ∀ P ∈ allPairs, ∀ x ∈ polyCellSet (tetCell P.1), x 2 = 0 →
      (x 0, x 1) ∈ jordanDisk2D P_dom₀ ∧
      tetAffineMap P.1 P.2 x = mkCubePt (φ (x 0, x 1)) z₀ := by
    intro P hP x hx hx2
    have hx_mk : mkCubePt (x 0, x 1) 0 = x := by rw [← hx2]; exact hMk_self x
    rw [← hx_mk] at hx; rw [hallPairs_eq] at hP
    rcases List.mem_append.mp hP with hI_II | hIII
    · rcases List.mem_append.mp hI_II with hI | hII
      · rcases List.mem_map.mp hI with ⟨q, hq, rfl⟩
        have hSl := hSlabI (V0_dom q.1) (V0_dom q.2.1) (V0_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V0_tgt q.2.1) (V0_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
        have hd : 0 < tetDet (mkPairI q).1 := by rw [hSl.1]; exact (hDetI q hq).1
        have h0 := (hSl.2.2 hd).2.2 0 ⟨le_rfl, zero_le_one⟩ (x 0, x 1)
        obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ := h0.1.mp hx
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hp_eq
        have hMap := h0.2 β₀ β₁ β₂ hβsum
        simp only [sub_zero, one_smul, zero_smul, add_zero, mul_zero] at hMap
        obtain ⟨t, ht, hd_eq, hu_eq⟩ := hBaseI q hq
        let d := evalIdxTri2D intDom P_dom₀ t
        let u := evalIdxTri2D intTgt P_tgt₀ t
        have hd1 : V0_dom q.1 = d.1 := congrArg Prod.fst hd_eq
        have hd2 : V0_dom q.2.1 = d.2.1 := congrArg (Prod.fst ∘ Prod.snd) hd_eq
        have hd3 : V0_dom q.2.2.1 = d.2.2 := congrArg (Prod.snd ∘ Prod.snd) hd_eq
        have hu1 : V0_tgt q.1 = u.1 := congrArg Prod.fst hu_eq
        have hu2 : V0_tgt q.2.1 = u.2.1 := congrArg (Prod.fst ∘ Prod.snd) hu_eq
        have hu3 : V0_tgt q.2.2.1 = u.2.2 := congrArg (Prod.snd ∘ Prod.snd) hu_eq
        have hp_in_d : (x 0, x 1) ∈ triHull2D d :=
          (hTriHull_iff d.1 d.2.1 d.2.2 (x 0, x 1)).mpr
            ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, by rw [← hd1, ← hd2, ← hd3]; exact hp_eq⟩
        have hp_in_dom0 : (x 0, x 1) ∈ jordanDisk2D P_dom₀ := by
          rw [← hCov_dom0]; exact Set.mem_iUnion₂.mpr ⟨d, List.mem_map_of_mem ht, hp_in_d⟩
        have hφ_eq : φ (x 0, x 1) =
            β₀ • V0_tgt q.1 + β₁ • V0_tgt q.2.1 + β₂ • V0_tgt q.2.2.1 := by
          rw [hp_eq, hd1, hd2, hd3, hu1, hu2, hu3]
          exact hBary_φ0 t ht β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβsum
        refine ⟨hp_in_dom0, ?_⟩
        conv_lhs => rw [← hx_mk, hp_eq]
        rw [hMap, ← hφ_eq]
      · rcases List.mem_map.mp hII with ⟨q, hq, rfl⟩
        have hSl := hSlabII (V0_dom q.1) (V0_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V0_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
        have hd : 0 < tetDet (mkPairII q).1 := by rw [hSl.1]; exact (hDetII q hq).1
        obtain ⟨β, ⟨hβ0, hβ1⟩, hp_eq, hMap⟩ := ((hSl.2.2 hd).2.2.1 (x 0, x 1)).mp hx
        rw [hx_mk] at hMap
        obtain ⟨t, ht, ⟨hd1, hu1⟩, hOr⟩ := hBaseII q hq
        let d := evalIdxTri2D intDom P_dom₀ t
        let u := evalIdxTri2D intTgt P_tgt₀ t
        rcases hOr with ⟨hd2, hu2⟩ | ⟨hd3, hu3⟩
        · have hp_comb : (x 0, x 1) = (1 - β) • d.1 + β • d.2.1 + (0 : ℝ) • d.2.2 := by
            rw [hp_eq, hd1, hd2, zero_smul, add_zero]
          have hp_in_dom0 : (x 0, x 1) ∈ jordanDisk2D P_dom₀ := by
            rw [← hCov_dom0]
            exact Set.mem_iUnion₂.mpr ⟨d, List.mem_map_of_mem ht,
              (hTriHull_iff _ _ _ _).mpr ⟨1 - β, β, 0, by linarith, hβ0, le_rfl, by ring, hp_comb⟩⟩
          have hφ_eq : φ (x 0, x 1) = (1 - β) • V0_tgt q.1 + β • V0_tgt q.2.1 := by
            rw [hp_comb, hBary_φ0 t ht (1 - β) β 0 (by linarith) hβ0 le_rfl (by ring),
              zero_smul, add_zero, ← hu1, ← hu2]
          exact ⟨hp_in_dom0, by rw [hMap, ← hφ_eq]⟩
        · have hp_comb : (x 0, x 1) = (1 - β) • d.1 + (0 : ℝ) • d.2.1 + β • d.2.2 := by
            rw [hp_eq, hd1, hd3, zero_smul, add_zero]
          have hp_in_dom0 : (x 0, x 1) ∈ jordanDisk2D P_dom₀ := by
            rw [← hCov_dom0]
            exact Set.mem_iUnion₂.mpr ⟨d, List.mem_map_of_mem ht,
              (hTriHull_iff _ _ _ _).mpr ⟨1 - β, 0, β, by linarith, le_rfl, hβ0, by ring, hp_comb⟩⟩
          have hφ_eq : φ (x 0, x 1) = (1 - β) • V0_tgt q.1 + β • V0_tgt q.2.1 := by
            rw [hp_comb, hBary_φ0 t ht (1 - β) 0 β (by linarith) le_rfl hβ0 (by ring),
              zero_smul, add_zero, ← hu1, ← hu3]
          exact ⟨hp_in_dom0, by rw [hMap, ← hφ_eq]⟩
    · rcases List.mem_map.mp hIII with ⟨q, hq, rfl⟩
      have hSl := hSlabIII (V0_dom q.1) (V1_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
        (V0_tgt q.1) (V1_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
      have hd : 0 < tetDet (mkPairIII q).1 := by rw [hSl.1]; exact (hDetIII q hq).1
      obtain ⟨hp_eq, hMap⟩ := ((hSl.2.2 hd).2.2.1 (x 0, x 1)).mp hx
      rw [hx_mk] at hMap
      obtain ⟨hφ_v, hv_in⟩ := hV0_props q.1
      exact ⟨hp_eq ▸ hv_in, by rw [hMap, hp_eq, hφ_v]⟩

  have hAtZ1 : ∀ P ∈ allPairs, ∀ x ∈ polyCellSet (tetCell P.1), x 2 = 1 →
      ∃ τ ∈ rawTopTris, ∃ β₀ β₁ β₂ : ℝ,
        0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
        (x 0, x 1) = β₀ • V1_dom τ.1 + β₁ • V1_dom τ.2.1 + β₂ • V1_dom τ.2.2 ∧
        tetAffineMap P.1 P.2 x =
          mkCubePt (β₀ • V1_tgt τ.1 + β₁ • V1_tgt τ.2.1 + β₂ • V1_tgt τ.2.2)
            (z₀ + slope_z) := by
    intro P hP x hx hx2
    have hx_mk : mkCubePt (x 0, x 1) 1 = x := by rw [← hx2]; exact hMk_self x
    rw [← hx_mk] at hx; rw [hallPairs_eq] at hP
    rcases List.mem_append.mp hP with hI_II | hIII
    · rcases List.mem_append.mp hI_II with hI | hII
      · rcases List.mem_map.mp hI with ⟨q, hq, rfl⟩
        have hSl := hSlabI (V0_dom q.1) (V0_dom q.2.1) (V0_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V0_tgt q.2.1) (V0_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
        have hd : 0 < tetDet (mkPairI q).1 := by rw [hSl.1]; exact (hDetI q hq).1
        have h1 := (hSl.2.2 hd).2.2 1 ⟨zero_le_one, le_rfl⟩ (x 0, x 1)
        obtain ⟨β₀, β₁, β₂, _, _, _, hβsum, hp_eq⟩ := h1.1.mp hx
        have hMap := h1.2 β₀ β₁ β₂ hβsum
        rw [← hp_eq] at hMap
        simp only [sub_self, zero_smul, zero_add, one_smul, mul_one] at hp_eq hMap
        have hp_v : (x 0, x 1) = V1_dom q.2.2.2 := by
          rw [hp_eq, ← add_smul, ← add_smul, hβsum, one_smul]
        have hMap_v : tetAffineMap (mkPairI q).1 (mkPairI q).2 x =
            mkCubePt (V1_tgt q.2.2.2) (z₀ + slope_z) := by
          rw [← hx_mk, hMap, ← add_smul, ← add_smul, hβsum, one_smul]
        obtain ⟨τ, hτ, hOr⟩ := hVertInc1 q.2.2.2
        rcases hOr with hEq1 | hEq2 | hEq3
        · exact ⟨τ, hτ, 1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num,
            by simp [hp_v, ← hEq1], by simp [hMap_v, ← hEq1]⟩
        · exact ⟨τ, hτ, 0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num,
            by simp [hp_v, ← hEq2], by simp [hMap_v, ← hEq2]⟩
        · exact ⟨τ, hτ, 0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num,
            by simp [hp_v, ← hEq3], by simp [hMap_v, ← hEq3]⟩
      · rcases List.mem_map.mp hII with ⟨q, hq, rfl⟩
        have hSl := hSlabII (V0_dom q.1) (V0_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V0_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
        have hd : 0 < tetDet (mkPairII q).1 := by rw [hSl.1]; exact (hDetII q hq).1
        obtain ⟨β, ⟨hβ0, _⟩, hp_eq, hMap⟩ := ((hSl.2.2 hd).2.2.2.1 (x 0, x 1)).mp hx
        rw [hx_mk] at hMap
        obtain ⟨q', hq', he1, he2⟩ := hTopII_in_III q hq
        let τ : Fin N_v × Fin N_v × Fin N_v := (q'.2.1, q'.2.2.1, q'.2.2.2)
        refine ⟨τ, List.mem_map_of_mem hq', 0, β, 1 - β, le_rfl, hβ0, by linarith, by ring, ?_, ?_⟩
        · dsimp only [τ]; rw [zero_smul, zero_add, ← he2, ← he1, hp_eq, add_comm]
        · dsimp only [τ]; rw [hMap, zero_smul, zero_add, ← he2, ← he1, add_comm]
    · rcases List.mem_map.mp hIII with ⟨q, hq, rfl⟩
      have hSl := hSlabIII (V0_dom q.1) (V1_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
        (V0_tgt q.1) (V1_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
      have hd : 0 < tetDet (mkPairIII q).1 := by rw [hSl.1]; exact (hDetIII q hq).1
      have h1 := (hSl.2.2 hd).2.2.2 1 ⟨zero_le_one, le_rfl⟩ (x 0, x 1)
      obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ := h1.1.mp hx
      have hMap := h1.2 β₀ β₁ β₂ hβsum
      rw [← hp_eq] at hMap
      simp only [sub_self, zero_smul, zero_add, one_smul, mul_one] at hp_eq hMap
      rw [hx_mk] at hMap
      exact ⟨(q.2.1, q.2.2.1, q.2.2.2), List.mem_map_of_mem hq,
        β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq, hMap⟩

  have hSliceAt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (K_sl : ℕ) (pairOf : Fin K_sl → Fin N_v × Fin N_v)
        (sliceTris : List (Fin K_sl × Fin K_sl × Fin K_sl)),
        let V_sl_dom : Fin K_sl → ℝ × ℝ := fun α =>
          (1 - t) • V0_dom (pairOf α).1 + t • V1_dom (pairOf α).2
        let V_sl_tgt : Fin K_sl → ℝ × ℝ := fun α =>
          (1 - t) • V0_tgt (pairOf α).1 + t • V1_tgt (pairOf α).2
        Function.Injective pairOf ∧
        sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) =
          blocks.flatMap Prod.snd ∧
        sliceTris.Nodup ∧
        (∀ τ ∈ sliceTris,
          0 < det2D (V_sl_dom τ.2.1 - V_sl_dom τ.1) (V_sl_dom τ.2.2 - V_sl_dom τ.1) ∧
          0 < (σ₂ : ℝ) * det2D (V_sl_tgt τ.2.1 - V_sl_tgt τ.1) (V_sl_tgt τ.2.2 - V_sl_tgt τ.1)) ∧
        List.Pairwise (fun τ₁ τ₂ =>
          Disjoint (triInt2D (V_sl_dom τ₁.1, V_sl_dom τ₁.2.1, V_sl_dom τ₁.2.2))
                   (triInt2D (V_sl_dom τ₂.1, V_sl_dom τ₂.2.1, V_sl_dom τ₂.2.2))) sliceTris ∧
        (⋃ τ ∈ sliceTris, triHull2D (V_sl_dom τ.1, V_sl_dom τ.2.1, V_sl_dom τ.2.2)) =
          jordanDisk2D (Pd_t t) ∧
        (⋃ τ ∈ sliceTris, triHull2D (V_sl_tgt τ.1, V_sl_tgt τ.2.1, V_sl_tgt τ.2.2)) =
          jordanDisk2D (Pt_t t) ∧
        (∀ τ₁ ∈ sliceTris, ∀ τ₂ ∈ sliceTris,
          triHull2D (V_sl_dom τ₁.1, V_sl_dom τ₁.2.1, V_sl_dom τ₁.2.2) ∩
            triHull2D (V_sl_dom τ₂.1, V_sl_dom τ₂.2.1, V_sl_dom τ₂.2.2) =
          convexHull ℝ (V_sl_dom ''
            (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K_sl)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2})) ∧
          triHull2D (V_sl_tgt τ₁.1, V_sl_tgt τ₁.2.1, V_sl_tgt τ₁.2.2) ∩
            triHull2D (V_sl_tgt τ₂.1, V_sl_tgt τ₂.2.1, V_sl_tgt τ₂.2.2) =
          convexHull ℝ (V_sl_tgt ''
            (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set (Fin K_sl)) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}))) ∧
        (∀ B ∈ blocks, ∀ p : ℝ × ℝ,
          (mkCubePt p t ∈ polyCellSet (tetCell B.1.1) ↔
            ∃ e ∈ B.2, ∃ β₀ β₁ β₂ : ℝ,
              0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
              p = β₀ • ((1 - t) • V0_dom e.1.1 + t • V1_dom e.1.2) +
                  β₁ • ((1 - t) • V0_dom e.2.1.1 + t • V1_dom e.2.1.2) +
                  β₂ • ((1 - t) • V0_dom e.2.2.1 + t • V1_dom e.2.2.2)) ∧
          (∀ e ∈ B.2, ∀ β₀ β₁ β₂ : ℝ,
            0 ≤ β₀ → 0 ≤ β₁ → 0 ≤ β₂ → β₀ + β₁ + β₂ = 1 →
            p = β₀ • ((1 - t) • V0_dom e.1.1 + t • V1_dom e.1.2) +
                β₁ • ((1 - t) • V0_dom e.2.1.1 + t • V1_dom e.2.1.2) +
                β₂ • ((1 - t) • V0_dom e.2.2.1 + t • V1_dom e.2.2.2) →
            tetAffineMap B.1.1 B.1.2 (mkCubePt p t) =
              mkCubePt
                (β₀ • ((1 - t) • V0_tgt e.1.1 + t • V1_tgt e.1.2) +
                 β₁ • ((1 - t) • V0_tgt e.2.1.1 + t • V1_tgt e.2.1.2) +
                 β₂ • ((1 - t) • V0_tgt e.2.2.1 + t • V1_tgt e.2.2.2))
                (z₀ + slope_z * t))) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1mt : 0 < 1 - t := by linarith
    obtain ⟨K_sl, pairOf, subPts_dom, subPts_tgt, bdryIdx_t, sliceTris, intEdges_t,
        hInjPair, hMapRaw, hChain_t, hVertInc_t,
        hBdryDom_t, hBdryTgt_t, hEdgesNodup_t, hEdgesPerm_t⟩ := hSliceMesh_all t ht
    let V_sl_dom : Fin K_sl → ℝ × ℝ := fun α =>
      (1 - t) • V0_dom (pairOf α).1 + t • V1_dom (pairOf α).2
    let V_sl_tgt : Fin K_sl → ℝ × ℝ := fun α =>
      (1 - t) • V0_tgt (pairOf α).1 + t • V1_tgt (pairOf α).2
    have hBlocksFlat : blocks.flatMap Prod.snd =
        (tetsI.map (fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.2.1, q.2.2.2)))) ++
        (tetsII.flatMap (fun q =>
          [((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.1, q.2.2.1)),
           ((q.1, q.2.2.2), (q.2.1, q.2.2.1), (q.1, q.2.2.1))])) ++
        (tetsIII.map (fun q => ((q.1, q.2.1), (q.1, q.2.2.1), (q.1, q.2.2.2)))) := by
      dsimp only [blocks]
      rw [List.flatMap_append, List.flatMap_append,
          hFlatSndSing tetsI, hFlatSndList tetsII, hFlatSndSing tetsIII]
    have hMapBlocks : sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) =
        blocks.flatMap Prod.snd := hMapRaw.trans hBlocksFlat.symm
    have hSliceNe : sliceTris ≠ [] := by
      intro hNil; rw [hNil, List.map_nil] at hMapRaw
      rcases List.exists_mem_of_ne_nil tetsI htetsI_ne with ⟨q0, hq0⟩
      have hMem : ((q0.1, q0.2.2.2), (q0.2.1, q0.2.2.2), (q0.2.2.1, q0.2.2.2)) ∈
          (tetsI.map (fun q => ((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.2.1, q.2.2.2)))) ++
          (tetsII.flatMap (fun q =>
            [((q.1, q.2.2.2), (q.2.1, q.2.2.2), (q.2.1, q.2.2.1)),
             ((q.1, q.2.2.2), (q.2.1, q.2.2.1), (q.1, q.2.2.1))])) ++
          (tetsIII.map (fun q => ((q.1, q.2.1), (q.1, q.2.2.1), (q.1, q.2.2.2)))) :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hq0))
      rw [← hMapRaw] at hMem; cases hMem
    have hDetRaw : ∀ e ∈ blocks.flatMap Prod.snd,
        0 < det2D (((1 - t) • V0_dom e.2.1.1 + t • V1_dom e.2.1.2) -
                   ((1 - t) • V0_dom e.1.1 + t • V1_dom e.1.2))
                  (((1 - t) • V0_dom e.2.2.1 + t • V1_dom e.2.2.2) -
                   ((1 - t) • V0_dom e.1.1 + t • V1_dom e.1.2)) ∧
        0 < (σ₂ : ℝ) *
            det2D (((1 - t) • V0_tgt e.2.1.1 + t • V1_tgt e.2.1.2) -
                   ((1 - t) • V0_tgt e.1.1 + t • V1_tgt e.1.2))
                  (((1 - t) • V0_tgt e.2.2.1 + t • V1_tgt e.2.2.2) -
                   ((1 - t) • V0_tgt e.1.1 + t • V1_tgt e.1.2)) := by
      intro e he; rw [hBlocksFlat] at he
      rcases List.mem_append.mp he with hI_II | hIII
      · rcases List.mem_append.mp hI_II with hI | hII
        · rcases List.mem_map.mp hI with ⟨q, hq, rfl⟩
          obtain ⟨hd_d, hd_t⟩ := hDetI q hq
          have heq_d : det2D (((1 - t) • V0_dom q.2.1 + t • V1_dom q.2.2.2) -
              ((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2))
              (((1 - t) • V0_dom q.2.2.1 + t • V1_dom q.2.2.2) -
              ((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2)) =
              (1 - t) ^ 2 * det2D (V0_dom q.2.1 - V0_dom q.1) (V0_dom q.2.2.1 - V0_dom q.1) := by
            dsimp only [det2D]
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
          have heq_t : det2D (((1 - t) • V0_tgt q.2.1 + t • V1_tgt q.2.2.2) -
              ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2))
              (((1 - t) • V0_tgt q.2.2.1 + t • V1_tgt q.2.2.2) -
              ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2)) =
              (1 - t) ^ 2 * det2D (V0_tgt q.2.1 - V0_tgt q.1) (V0_tgt q.2.2.1 - V0_tgt q.1) := by
            dsimp only [det2D]
            simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
              Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
          rw [heq_d, heq_t]
          exact ⟨mul_pos (pow_pos h1mt 2) hd_d, by
            calc 0 < (1 - t) ^ 2 * ((σ₂ : ℝ) *
                det2D (V0_tgt q.2.1 - V0_tgt q.1) (V0_tgt q.2.2.1 - V0_tgt q.1)) :=
                  mul_pos (pow_pos h1mt 2) hd_t
              _ = _ := by ring⟩
        · rcases List.mem_flatMap.mp hII with ⟨q, hq, he_pair⟩
          obtain ⟨hd_d, hd_t⟩ := hDetII q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_pair
          rcases he_pair with rfl | rfl
          · have heq_d : det2D (((1 - t) • V0_dom q.2.1 + t • V1_dom q.2.2.2) -
                ((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2))
                (((1 - t) • V0_dom q.2.1 + t • V1_dom q.2.2.1) -
                ((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2)) =
                t * (1 - t) * det2D (V0_dom q.2.1 - V0_dom q.1) (V1_dom q.2.2.1 - V1_dom q.2.2.2) := by
              dsimp only [det2D]
              simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
            have heq_t : det2D (((1 - t) • V0_tgt q.2.1 + t • V1_tgt q.2.2.2) -
                ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2))
                (((1 - t) • V0_tgt q.2.1 + t • V1_tgt q.2.2.1) -
                ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2)) =
                t * (1 - t) * det2D (V0_tgt q.2.1 - V0_tgt q.1) (V1_tgt q.2.2.1 - V1_tgt q.2.2.2) := by
              dsimp only [det2D]
              simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
            rw [heq_d, heq_t]
            exact ⟨mul_pos (mul_pos ht0 h1mt) hd_d, by
              calc 0 < (t * (1 - t)) * ((σ₂ : ℝ) *
                  det2D (V0_tgt q.2.1 - V0_tgt q.1) (V1_tgt q.2.2.1 - V1_tgt q.2.2.2)) :=
                    mul_pos (mul_pos ht0 h1mt) hd_t
                _ = _ := by ring⟩
          · have heq_d : det2D (((1 - t) • V0_dom q.2.1 + t • V1_dom q.2.2.1) -
                ((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2))
                (((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.1) -
                ((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2)) =
                t * (1 - t) * det2D (V0_dom q.2.1 - V0_dom q.1) (V1_dom q.2.2.1 - V1_dom q.2.2.2) := by
              dsimp only [det2D]
              simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
            have heq_t : det2D (((1 - t) • V0_tgt q.2.1 + t • V1_tgt q.2.2.1) -
                ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2))
                (((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.1) -
                ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2)) =
                t * (1 - t) * det2D (V0_tgt q.2.1 - V0_tgt q.1) (V1_tgt q.2.2.1 - V1_tgt q.2.2.2) := by
              dsimp only [det2D]
              simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
                Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
            rw [heq_d, heq_t]
            exact ⟨mul_pos (mul_pos ht0 h1mt) hd_d, by
              calc 0 < (t * (1 - t)) * ((σ₂ : ℝ) *
                  det2D (V0_tgt q.2.1 - V0_tgt q.1) (V1_tgt q.2.2.1 - V1_tgt q.2.2.2)) :=
                    mul_pos (mul_pos ht0 h1mt) hd_t
                _ = _ := by ring⟩
      · rcases List.mem_map.mp hIII with ⟨q, hq, rfl⟩
        obtain ⟨hd_d, hd_t⟩ := hDetIII q hq
        have heq_d : det2D (((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.1) -
            ((1 - t) • V0_dom q.1 + t • V1_dom q.2.1))
            (((1 - t) • V0_dom q.1 + t • V1_dom q.2.2.2) -
            ((1 - t) • V0_dom q.1 + t • V1_dom q.2.1)) =
            t ^ 2 * det2D (V1_dom q.2.2.1 - V1_dom q.2.1) (V1_dom q.2.2.2 - V1_dom q.2.1) := by
          dsimp only [det2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
        have heq_t : det2D (((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.1) -
            ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.1))
            (((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.2.2) -
            ((1 - t) • V0_tgt q.1 + t • V1_tgt q.2.1)) =
            t ^ 2 * det2D (V1_tgt q.2.2.1 - V1_tgt q.2.1) (V1_tgt q.2.2.2 - V1_tgt q.2.1) := by
          dsimp only [det2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
        rw [heq_d, heq_t]
        exact ⟨mul_pos (pow_pos ht0 2) hd_d, by
          calc 0 < t ^ 2 * ((σ₂ : ℝ) *
              det2D (V1_tgt q.2.2.1 - V1_tgt q.2.1) (V1_tgt q.2.2.2 - V1_tgt q.2.1)) :=
                mul_pos (pow_pos ht0 2) hd_t
            _ = _ := by ring⟩
    have hDetSl : ∀ τ ∈ sliceTris,
        0 < det2D (V_sl_dom τ.2.1 - V_sl_dom τ.1) (V_sl_dom τ.2.2 - V_sl_dom τ.1) ∧
        0 < (σ₂ : ℝ) * det2D (V_sl_tgt τ.2.1 - V_sl_tgt τ.1) (V_sl_tgt τ.2.2 - V_sl_tgt τ.1) := by
      intro τ hτ
      exact hDetRaw (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)
        (by rw [← hMapBlocks]; exact List.mem_map_of_mem hτ)
    have hst_slab : s * t ∈ Set.Icc (0 : ℝ) ε_slab :=
      ⟨le_of_lt (mul_pos hs_pos ht0),
       le_trans (mul_le_of_le_one_right (le_of_lt hs_pos) (le_of_lt ht1)) hs_le_slab⟩
    obtain ⟨hSimp_Pdt, _, hSimp_Ptt⟩ := hSlices (s * t) hst_slab
    have hLen_Pdt : (Pd_t t).length = M := by dsimp [Pd_t, M]; simp [hvDom_len]
    have hLen_Ptt : (Pt_t t).length = M := by dsimp [Pt_t, M]; simp [hvTgt_len, ← hLen_dom_tgt]
    obtain ⟨hSimp_Pdt_sub, _, _, hDisk_Pdt_sub⟩ :=
      hSubdivInv (Pd_t t) subPts_dom hSimp_Pdt
        (fun m hm => (hChain_t m (Nat.lt_of_lt_of_eq hm hLen_Pdt)).1)
    obtain ⟨hSimp_Ptt_sub, _, _, hDisk_Ptt_sub⟩ :=
      hSubdivInv (Pt_t t) subPts_tgt hSimp_Ptt
        (fun m hm => (hChain_t m (Nat.lt_of_lt_of_eq hm hLen_Ptt)).2.1)
    obtain ⟨_, _, hNodup_sl, hPW_sl_dom, hCov_sl_dom, hInter_sl_dom⟩ :=
      hMeshConf K_sl V_sl_dom 1 (subdivPoly2D (Pd_t t) subPts_dom) bdryIdx_t sliceTris intEdges_t
        (Or.inl rfl) hSimp_Pdt_sub hSliceNe
        (fun τ hτ => by rw [Int.cast_one, one_mul]; exact (hDetSl τ hτ).1) hVertInc_t hBdryDom_t
        ⟨hEdgesNodup_t, hEdgesPerm_t⟩
    have hLen_subt_eq :
        (subdivPoly2D (Pd_t t) subPts_dom).length =
        (subdivPoly2D (Pt_t t) subPts_tgt).length :=
      hSubdivLenEq2 (Pd_t t) (Pt_t t) subPts_dom subPts_tgt (hLen_Pdt.trans hLen_Ptt.symm)
        (fun m hm => (hChain_t m (Nat.lt_of_lt_of_eq hm hLen_Pdt)).2.2)
    obtain ⟨_, _, _, _, hCov_sl_tgt, hInter_sl_tgt⟩ :=
      hMeshConf K_sl V_sl_tgt σ₂ (subdivPoly2D (Pt_t t) subPts_tgt) bdryIdx_t sliceTris intEdges_t
        hσ₂_cases hSimp_Ptt_sub hSliceNe
        (fun τ hτ => (hDetSl τ hτ).2) hVertInc_t hBdryTgt_t
        ⟨hEdgesNodup_t, by rw [← hLen_subt_eq]; exact hEdgesPerm_t⟩
    refine ⟨K_sl, pairOf, sliceTris, hInjPair, hMapBlocks, hNodup_sl, hDetSl, hPW_sl_dom,
      hCov_sl_dom.trans hDisk_Pdt_sub, hCov_sl_tgt.trans hDisk_Ptt_sub,
      fun τ₁ hτ₁ τ₂ hτ₂ => ⟨hInter_sl_dom τ₁ hτ₁ τ₂ hτ₂, hInter_sl_tgt τ₁ hτ₁ τ₂ hτ₂⟩, ?_⟩
    intro B hB p; dsimp only [blocks] at hB
    rcases List.mem_append.mp hB with hI_II | hIII
    · rcases List.mem_append.mp hI_II with hI | hII
      · rcases List.mem_map.mp hI with ⟨q, hq, rfl⟩
        have hSl := hSlabI (V0_dom q.1) (V0_dom q.2.1) (V0_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V0_tgt q.2.1) (V0_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
        have hd : 0 < tetDet (mkPairI q).1 := by rw [hSl.1]; exact (hDetI q hq).1
        have htI := (hSl.2.2 hd).2.2 t ⟨le_of_lt ht0, le_of_lt ht1⟩ p
        refine ⟨by simp only [List.mem_singleton, exists_eq_left]; exact htI.1, ?_⟩
        intro e he β₀ β₁ β₂ _ _ _ hβsum hp_eq
        dsimp only at he ⊢
        rw [List.mem_singleton.mp he] at hp_eq ⊢; rw [hp_eq]; exact htI.2 β₀ β₁ β₂ hβsum
      · rcases List.mem_map.mp hII with ⟨q, hq, rfl⟩
        have hSl := hSlabII (V0_dom q.1) (V0_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V0_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
        have hd : 0 < tetDet (mkPairII q).1 := by rw [hSl.1]; exact (hDetII q hq).1
        have htII := (hSl.2.2 hd).2.2.2.2 t ht
        refine ⟨?_, ?_⟩
        · rw [htII.2.2.1 p, Set.mem_union, hTriHull_iff, hTriHull_iff]
          simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        · intro e he β₀ β₁ β₂ _ _ _ hβsum hp_eq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · rw [hp_eq]; exact (htII.2.2.2 β₀ β₁ β₂ hβsum).1
          · rw [hp_eq]; exact (htII.2.2.2 β₀ β₁ β₂ hβsum).2
    · rcases List.mem_map.mp hIII with ⟨q, hq, rfl⟩
      have hSl := hSlabIII (V0_dom q.1) (V1_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
        (V0_tgt q.1) (V1_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
      have hd : 0 < tetDet (mkPairIII q).1 := by rw [hSl.1]; exact (hDetIII q hq).1
      have htIII := (hSl.2.2 hd).2.2.2 t ⟨le_of_lt ht0, le_of_lt ht1⟩ p
      refine ⟨by simp only [List.mem_singleton, exists_eq_left]; exact htIII.1, ?_⟩
      intro e he β₀ β₁ β₂ _ _ _ hβsum hp_eq
      dsimp only at he ⊢
      rw [List.mem_singleton.mp he] at hp_eq ⊢; rw [hp_eq]; exact htIII.2 β₀ β₁ β₂ hβsum

  
  have hDhalf_eq : D_half = {x : R3 | ∃ H ∈ cells_half, x ∈ polyCellSet H} := by
    ext x
    simp only [D_half, cells_half, Set.mem_setOf_eq, List.mem_map]
    constructor
    · rintro ⟨⟨hx2_0, hx2_1⟩, hx_disk⟩
      have hx_mk : mkCubePt (x 0, x 1) (x 2) = x := hMk_self x
      rcases eq_or_lt_of_le hx2_0 with hz0 | hx2_pos
      · have hz : x 2 = 0 := hz0.symm
        rw [hz, hPd_0, ← hCov_dom0] at hx_disk
        rcases Set.mem_iUnion₂.mp hx_disk with ⟨d, hd_mem, hp_d⟩
        obtain ⟨q, hq, hq_eq⟩ := hBaseCov d hd_mem
        obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ :=
          (hTriHull_iff d.1 d.2.1 d.2.2 (x 0, x 1)).mp hp_d
        have hP_mem : mkPairI q ∈ allPairs := by
          rw [hallPairs_eq]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hq))
        refine ⟨tetCell (mkPairI q).1, ⟨mkPairI q, hP_mem, rfl⟩, ?_⟩
        rw [← hx_mk, hz]
        have hSl := hSlabI (V0_dom q.1) (V0_dom q.2.1) (V0_dom q.2.2.1) (V1_dom q.2.2.2)
          (V0_tgt q.1) (V0_tgt q.2.1) (V0_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
        have hd : 0 < tetDet (mkPairI q).1 := by rw [hSl.1]; exact (hDetI q hq).1
        rw [((hSl.2.2 hd).2.2 0 ⟨le_rfl, zero_le_one⟩ (x 0, x 1)).1]
        refine ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, ?_⟩
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        have h1 : V0_dom q.1 = d.1 := congrArg Prod.fst hq_eq
        have h2 : V0_dom q.2.1 = d.2.1 := congrArg (Prod.fst ∘ Prod.snd) hq_eq
        have h3 : V0_dom q.2.2.1 = d.2.2 := congrArg (Prod.snd ∘ Prod.snd) hq_eq
        rw [h1, h2, h3]; exact hp_eq
      · rcases eq_or_lt_of_le hx2_1 with hz1 | hx2_lt1
        · rw [hz1, hPd_1, ← hCov_top_dom] at hx_disk
          rcases Set.mem_iUnion₂.mp hx_disk with ⟨τ, hτ, hp_τ⟩
          rcases List.mem_map.mp hτ with ⟨q, hq, rfl⟩
          obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ :=
            (hTriHull_iff _ _ _ (x 0, x 1)).mp hp_τ
          have hP_mem : mkPairIII q ∈ allPairs := by
            rw [hallPairs_eq]; exact List.mem_append_right _ (List.mem_map_of_mem hq)
          refine ⟨tetCell (mkPairIII q).1, ⟨mkPairIII q, hP_mem, rfl⟩, ?_⟩
          rw [← hx_mk, hz1]
          have hSl := hSlabIII (V0_dom q.1) (V1_dom q.2.1) (V1_dom q.2.2.1) (V1_dom q.2.2.2)
            (V0_tgt q.1) (V1_tgt q.2.1) (V1_tgt q.2.2.1) (V1_tgt q.2.2.2) z₀ slope_z
          have hd : 0 < tetDet (mkPairIII q).1 := by rw [hSl.1]; exact (hDetIII q hq).1
          rw [((hSl.2.2 hd).2.2.2 1 ⟨zero_le_one, le_rfl⟩ (x 0, x 1)).1]
          refine ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, ?_⟩
          simpa only [sub_self, zero_smul, zero_add, one_smul] using hp_eq
        · obtain ⟨K_sl, pairOf, sliceTris, _, hMapB, _, _, _, hCov_t, _, _, hBlkIff⟩ :=
            hSliceAt (x 2) ⟨hx2_pos, hx2_lt1⟩
          rw [← hCov_t] at hx_disk
          rcases Set.mem_iUnion₂.mp hx_disk with ⟨τ, hτ, hp_τ⟩
          obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ :=
            (hTriHull_iff _ _ _ (x 0, x 1)).mp hp_τ
          have he_mem : (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2) ∈ blocks.flatMap Prod.snd := by
            rw [← hMapB]; exact List.mem_map_of_mem hτ
          rcases List.mem_flatMap.mp he_mem with ⟨B, hB, heB⟩
          refine ⟨tetCell B.1.1, ⟨B.1, List.mem_map_of_mem hB, rfl⟩, ?_⟩
          rw [← hx_mk]
          exact ((hBlkIff B hB (x 0, x 1)).1).mpr
            ⟨(pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2), heB, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩
    · rintro ⟨_, ⟨P, hP, rfl⟩, hx⟩
      have hx2_Icc : x 2 ∈ Set.Icc (0 : ℝ) 1 := (hPairBasic P hP).2.2.2 x hx
      refine ⟨hx2_Icc, ?_⟩
      rcases eq_or_lt_of_le hx2_Icc.1 with hz0 | hz_pos
      · have hz : x 2 = 0 := hz0.symm
        rw [hz, hPd_0]; exact (hAtZ0 P hP x hx hz).1
      · rcases eq_or_lt_of_le hx2_Icc.2 with hz1 | hz_lt1
        · obtain ⟨τ, hτ, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq, _⟩ := hAtZ1 P hP x hx hz1
          rw [hz1, hPd_1, ← hCov_top_dom]
          exact Set.mem_iUnion₂.mpr ⟨τ, hτ,
            (hTriHull_iff _ _ _ _).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩⟩
        · obtain ⟨K_sl, pairOf, sliceTris, _, hMapB, _, _, _, hCov_t, _, _, hBlkIff⟩ :=
            hSliceAt (x 2) ⟨hz_pos, hz_lt1⟩
          rcases List.mem_map.mp hP with ⟨B, hB, rfl⟩
          have hx_mk : mkCubePt (x 0, x 1) (x 2) = x := hMk_self x
          rw [← hx_mk] at hx
          obtain ⟨e, heB, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ :=
            ((hBlkIff B hB (x 0, x 1)).1).mp hx
          have he_raw : e ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
            rw [hMapB]; exact List.mem_flatMap.mpr ⟨B, hB, heB⟩
          rcases List.mem_map.mp he_raw with ⟨τ, hτ, rfl⟩
          rw [← hCov_t]
          exact Set.mem_iUnion₂.mpr ⟨τ, hτ,
            (hTriHull_iff _ _ _ _).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩⟩

  
  have hPart_half : IsPolyCellPartition D_half cells_half := by
    refine ⟨?_, ?_, hDhalf_eq⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨P, hP, rfl⟩
      exact (hPairBasic P hP).2.1
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      have hlen_cells : cells_half.length = blocks.length := by
        dsimp only [cells_half, allPairs]; rw [List.length_map, List.length_map]
      let ib : Fin blocks.length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen_cells⟩
      let jb : Fin blocks.length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hlen_cells⟩
      have hij_b : ib ≠ jb :=
        fun h => hij (Fin.ext (congrArg (fun u : Fin blocks.length => u.val) h))
      have hci : cells_half[i.val]'i.isLt = tetCell (blocks[ib.val]'ib.isLt).1.1 := by
        dsimp only [cells_half, allPairs, ib]; rw [List.getElem_map, List.getElem_map]
      have hcj : cells_half[j.val]'j.isLt = tetCell (blocks[jb.val]'jb.isLt).1.1 := by
        dsimp only [cells_half, allPairs, jb]; rw [List.getElem_map, List.getElem_map]
      change x ∈ interior (polyCellSet (cells_half[i.val]'i.isLt)) at hxi
      change x ∈ interior (polyCellSet (cells_half[j.val]'j.isLt)) at hxj
      rw [hci] at hxi; rw [hcj] at hxj
      let Bi := blocks[ib.val]'ib.isLt
      let Bj := blocks[jb.val]'jb.isLt
      have hBi_mem : Bi ∈ blocks := List.getElem_mem _
      have hBj_mem : Bj ∈ blocks := List.getElem_mem _
      have hPi_mem : Bi.1 ∈ allPairs := List.mem_map_of_mem hBi_mem
      have hdi : 0 < tetDet Bi.1.1 := (hPairBasic Bi.1 hPi_mem).1
      have ht_Ioo : x 2 ∈ Set.Ioo (0 : ℝ) 1 := by
        have hb_pos := ((hTetBary Bi.1.1 Bi.1.2 hdi).2.1 x).mp hxi
        have hx_exp := (hTetBary Bi.1.1 Bi.1.2 hdi).2.2.2.2 x
        have hb_sum : tetBary0 Bi.1.1 x + tetBary1 Bi.1.1 x +
            tetBary2 Bi.1.1 x + tetBary3 Bi.1.1 x = 1 := by unfold tetBary0; ring
        have hPi' := hPi_mem; rw [hallPairs_eq] at hPi'
        rcases List.mem_append.mp hPi' with hI_II | hIII
        · rcases List.mem_append.mp hI_II with hI | hII
          · rcases List.mem_map.mp hI with ⟨q, _, hEqP⟩
            have hv0 : Bi.1.1.1 2 = 0 := by rw [← hEqP]; exact hMk_2 _ 0
            have hv1 : Bi.1.1.2.1 2 = 0 := by rw [← hEqP]; exact hMk_2 _ 0
            have hv2 : Bi.1.1.2.2.1 2 = 0 := by rw [← hEqP]; exact hMk_2 _ 0
            have hv3 : Bi.1.1.2.2.2 2 = 1 := by rw [← hEqP]; exact hMk_2 _ 1
            have hz_eq : x 2 = tetBary3 Bi.1.1 x := by
              have h2 := congrArg (fun v : R3 => v 2) hx_exp
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, hv1, hv2, hv3] at h2
              linarith
            exact ⟨by linarith [hb_pos.2.2.2], by linarith [hb_pos.1, hb_pos.2.1, hb_pos.2.2.1]⟩
          · rcases List.mem_map.mp hII with ⟨q, _, hEqP⟩
            have hv0 : Bi.1.1.1 2 = 0 := by rw [← hEqP]; exact hMk_2 _ 0
            have hv1 : Bi.1.1.2.1 2 = 0 := by rw [← hEqP]; exact hMk_2 _ 0
            have hv2 : Bi.1.1.2.2.1 2 = 1 := by rw [← hEqP]; exact hMk_2 _ 1
            have hv3 : Bi.1.1.2.2.2 2 = 1 := by rw [← hEqP]; exact hMk_2 _ 1
            have hz_eq : x 2 = tetBary2 Bi.1.1 x + tetBary3 Bi.1.1 x := by
              have h2 := congrArg (fun v : R3 => v 2) hx_exp
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, hv1, hv2, hv3] at h2
              linarith
            exact ⟨by linarith [hb_pos.2.2.1, hb_pos.2.2.2], by linarith [hb_pos.1, hb_pos.2.1]⟩
        · rcases List.mem_map.mp hIII with ⟨q, _, hEqP⟩
          have hv0 : Bi.1.1.1 2 = 0 := by rw [← hEqP]; exact hMk_2 _ 0
          have hv1 : Bi.1.1.2.1 2 = 1 := by rw [← hEqP]; exact hMk_2 _ 1
          have hv2 : Bi.1.1.2.2.1 2 = 1 := by rw [← hEqP]; exact hMk_2 _ 1
          have hv3 : Bi.1.1.2.2.2 2 = 1 := by rw [← hEqP]; exact hMk_2 _ 1
          have hz_eq : x 2 = tetBary1 Bi.1.1 x + tetBary2 Bi.1.1 x + tetBary3 Bi.1.1 x := by
            have h2 := congrArg (fun v : R3 => v 2) hx_exp
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, hv1, hv2, hv3] at h2
            linarith
          exact ⟨by linarith [hb_pos.2.1, hb_pos.2.2.1, hb_pos.2.2.2], by linarith [hb_pos.1]⟩
      let t := x 2
      obtain ⟨K_sl, pairOf, sliceTris, hInjP, hMapB, hNodupSl, _, hPW_sl, _, _, _, hBlkIff⟩ :=
        hSliceAt t ht_Ioo
      let V_sl_dom : Fin K_sl → ℝ × ℝ := fun α =>
        (1 - t) • V0_dom (pairOf α).1 + t • V1_dom (pairOf α).2
      have hOpenSlice : IsOpen {p : ℝ × ℝ |
          mkCubePt p t ∈ interior (polyCellSet (tetCell Bi.1.1)) ∩
                         interior (polyCellSet (tetCell Bj.1.1))} :=
        (isOpen_interior.inter isOpen_interior).preimage (hCont_mk_z t)
      have hp_in_open : (x 0, x 1) ∈ {p : ℝ × ℝ |
          mkCubePt p t ∈ interior (polyCellSet (tetCell Bi.1.1)) ∩
                         interior (polyCellSet (tetCell Bj.1.1))} := by
        rw [Set.mem_setOf_eq]; dsimp only [t]; rw [hMk_self x]; exact ⟨hxi, hxj⟩
      obtain ⟨ρ, hρ_pos, hBallSub⟩ := Metric.isOpen_iff.mp hOpenSlice (x 0, x 1) hp_in_open
      let allSegs : List ((ℝ × ℝ) × (ℝ × ℝ)) := sliceTris.flatMap (fun τ =>
        [(V_sl_dom τ.1, V_sl_dom τ.2.1),
         (V_sl_dom τ.2.1, V_sl_dom τ.2.2),
         (V_sl_dom τ.2.2, V_sl_dom τ.1)])
      obtain ⟨p₀, hp₀_dist, hp₀_avoid⟩ := hSegAvoid (x 0, x 1) ρ hρ_pos allSegs
      obtain ⟨hp₀_int_i, hp₀_int_j⟩ := hBallSub hp₀_dist
      obtain ⟨ei, hei_B, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp₀_ei⟩ :=
        ((hBlkIff Bi hBi_mem p₀).1).mp (interior_subset hp₀_int_i)
      obtain ⟨ej, hej_B, γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγsum, hp₀_ej⟩ :=
        ((hBlkIff Bj hBj_mem p₀).1).mp (interior_subset hp₀_int_j)
      have hInjPair3 : Function.Injective
          (fun τ : Fin K_sl × Fin K_sl × Fin K_sl => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
        rintro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ h
        exact Prod.ext (hInjP (congrArg Prod.fst h))
          (Prod.ext (hInjP (congrArg (Prod.fst ∘ Prod.snd) h))
            (hInjP (congrArg (Prod.snd ∘ Prod.snd) h)))
      have hRawNodup : (blocks.flatMap Prod.snd).Nodup := by
        rw [← hMapB]; exact hNodupSl.map hInjPair3
      have hei_ne_ej : ei ≠ ej := fun hEq => by
        rw [hEq] at hei_B; exact hFlatMapDisj blocks Prod.snd hRawNodup hij_b hei_B hej_B
      have hei_map : ei ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
        rw [hMapB]; exact List.mem_flatMap.mpr ⟨Bi, hBi_mem, hei_B⟩
      have hej_map : ej ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
        rw [hMapB]; exact List.mem_flatMap.mpr ⟨Bj, hBj_mem, hej_B⟩
      rcases List.mem_map.mp hei_map with ⟨τi, hτi, rfl⟩
      rcases List.mem_map.mp hej_map with ⟨τj, hτj, rfl⟩
      have hτ_ne : τi ≠ τj := fun hEq => hei_ne_ej (by rw [hEq])
      have hp₀_not_edge : ∀ τ ∈ sliceTris,
          p₀ ∉ triEdges2D (V_sl_dom τ.1, V_sl_dom τ.2.1, V_sl_dom τ.2.2) := by
        intro τ hτ hEdge
        rcases hEdge with (h1 | h2) | h3
        · exact hp₀_avoid (V_sl_dom τ.1, V_sl_dom τ.2.1) (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) h1
        · exact hp₀_avoid (V_sl_dom τ.2.1, V_sl_dom τ.2.2) (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) h2
        · exact hp₀_avoid (V_sl_dom τ.2.2, V_sl_dom τ.1) (List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩) h3
      have hp₀_triInt_i : p₀ ∈ triInt2D (V_sl_dom τi.1, V_sl_dom τi.2.1, V_sl_dom τi.2.2) :=
        ⟨(hTriHull_iff _ _ _ p₀).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp₀_ei⟩,
         hp₀_not_edge τi hτi⟩
      have hp₀_triInt_j : p₀ ∈ triInt2D (V_sl_dom τj.1, V_sl_dom τj.2.1, V_sl_dom τj.2.2) :=
        ⟨(hTriHull_iff _ _ _ p₀).mpr ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγsum, hp₀_ej⟩,
         hp₀_not_edge τj hτj⟩
      rcases List.mem_iff_getElem.mp hτi with ⟨ii, hii, hτi_eq⟩
      rcases List.mem_iff_getElem.mp hτj with ⟨jj, hjj, hτj_eq⟩
      have hij_idx : ii ≠ jj := fun h => hτ_ne (by rw [← hτi_eq, ← hτj_eq]; congr 1)
      have hPW_get := List.pairwise_iff_getElem.mp hPW_sl
      have hDisj_ij : Disjoint
          (triInt2D (V_sl_dom τi.1, V_sl_dom τi.2.1, V_sl_dom τi.2.2))
          (triInt2D (V_sl_dom τj.1, V_sl_dom τj.2.1, V_sl_dom τj.2.2)) := by
        rw [← hτi_eq, ← hτj_eq]
        rcases lt_trichotomy ii jj with hlt | heq | hgt
        · exact hPW_get ii jj hii hjj hlt
        · exact absurd heq hij_idx
        · exact (hPW_get jj ii hjj hii hgt).symm
      exact Set.disjoint_left.mp hDisj_ij hp₀_triInt_i hp₀_triInt_j

  
  have hOverlap : ∀ P₁ ∈ allPairs, ∀ P₂ ∈ allPairs,
      ∀ x ∈ polyCellSet (tetCell P₁.1), x ∈ polyCellSet (tetCell P₂.1) →
      tetAffineMap P₁.1 P₁.2 x = tetAffineMap P₂.1 P₂.2 x := by
    intro P₁ hP₁ P₂ hP₂ x hx₁ hx₂
    obtain ⟨hx2_0, hx2_1⟩ := (hPairBasic P₁ hP₁).2.2.2 x hx₁
    rcases eq_or_lt_of_le hx2_0 with hz0 | hz_pos
    · rw [(hAtZ0 P₁ hP₁ x hx₁ hz0.symm).2, (hAtZ0 P₂ hP₂ x hx₂ hz0.symm).2]
    · rcases eq_or_lt_of_le hx2_1 with hz1 | hz_lt1
      · obtain ⟨τ₁, hτ₁, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hp₁, hM₁⟩ := hAtZ1 P₁ hP₁ x hx₁ hz1
        obtain ⟨τ₂, hτ₂, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hp₂, hM₂⟩ := hAtZ1 P₂ hP₂ x hx₂ hz1
        have hTgtEq := hBaryTransfer V1_dom V1_tgt rawTopTris
          (fun τ hτ => by
            have h := hDetTop_dom τ hτ; rw [Int.cast_one, one_mul] at h; exact ne_of_gt h)
          hInter_top_dom
          hτ₁ hτ₂ hα₀ hα₁ hα₂ hα hβ₀ hβ₁ hβ₂ hβ (hp₁.symm.trans hp₂)
        rw [hM₁, hM₂, hTgtEq]
      · obtain ⟨K_sl, pairOf, sliceTris, _, hMapB, _, hDetSl, _, _, _, hInterSl, hBlkIff⟩ :=
          hSliceAt (x 2) ⟨hz_pos, hz_lt1⟩
        rcases List.mem_map.mp hP₁ with ⟨B₁, hB₁, rfl⟩
        rcases List.mem_map.mp hP₂ with ⟨B₂, hB₂, rfl⟩
        have hx_mk : mkCubePt (x 0, x 1) (x 2) = x := hMk_self x
        rw [← hx_mk] at hx₁ hx₂ ⊢
        obtain ⟨e₁, he₁B, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hp₁⟩ :=
          ((hBlkIff B₁ hB₁ (x 0, x 1)).1).mp hx₁
        obtain ⟨e₂, he₂B, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hp₂⟩ :=
          ((hBlkIff B₂ hB₂ (x 0, x 1)).1).mp hx₂
        have hM₁ := (hBlkIff B₁ hB₁ (x 0, x 1)).2 e₁ he₁B α₀ α₁ α₂ hα₀ hα₁ hα₂ hα hp₁
        have hM₂ := (hBlkIff B₂ hB₂ (x 0, x 1)).2 e₂ he₂B β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβ hp₂
        have he₁_map : e₁ ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
          rw [hMapB]; exact List.mem_flatMap.mpr ⟨B₁, hB₁, he₁B⟩
        have he₂_map : e₂ ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
          rw [hMapB]; exact List.mem_flatMap.mpr ⟨B₂, hB₂, he₂B⟩
        rcases List.mem_map.mp he₁_map with ⟨τ₁, hτ₁, rfl⟩
        rcases List.mem_map.mp he₂_map with ⟨τ₂, hτ₂, rfl⟩
        let V_sl_dom : Fin K_sl → ℝ × ℝ := fun α =>
          (1 - x 2) • V0_dom (pairOf α).1 + (x 2) • V1_dom (pairOf α).2
        let V_sl_tgt : Fin K_sl → ℝ × ℝ := fun α =>
          (1 - x 2) • V0_tgt (pairOf α).1 + (x 2) • V1_tgt (pairOf α).2
        have hTgtEq := hBaryTransfer V_sl_dom V_sl_tgt sliceTris
          (fun τ hτ => ne_of_gt (hDetSl τ hτ).1)
          (fun τa hτa τb hτb => (hInterSl τa hτa τb hτb).1)
          hτ₁ hτ₂ hα₀ hα₁ hα₂ hα hβ₀ hβ₁ hβ₂ hβ (hp₁.symm.trans hp₂)
        rw [hM₁, hM₂]
        exact congrArg (fun p => mkCubePt p (z₀ + slope_z * x 2)) hTgtEq

  let Ψ_half : R3 → R3 := fun x =>
    match allPairs.find? (fun P => @decide (x ∈ polyCellSet (tetCell P.1))
        (Classical.propDecidable _)) with
    | some P => tetAffineMap P.1 P.2 x
    | none => 0

  have hEqOn_cell : ∀ P ∈ allPairs,
      Set.EqOn Ψ_half (tetAffineMap P.1 P.2) (polyCellSet (tetCell P.1)) := by
    intro P hP x hx
    dsimp only [Ψ_half]
    cases hFind : allPairs.find? (fun Q => @decide (x ∈ polyCellSet (tetCell Q.1))
        (Classical.propDecidable _)) with
    | none =>
      exfalso
      have hFalse := List.find?_eq_none.mp hFind P hP
      simp only [decide_eq_true_eq] at hFalse
      exact hFalse hx
    | some Q =>
      have hQ_mem : Q ∈ allPairs := List.mem_of_find?_eq_some hFind
      have hxQ : x ∈ polyCellSet (tetCell Q.1) := by
        simpa only [decide_eq_true_eq] using List.find?_some hFind
      exact hOverlap Q hQ_mem P hP x hxQ hx

  have hCont_half : ContinuousOn Ψ_half D_half := by
    rw [hDhalf_eq]
    have hClosedMap : ∀ (L : List (Tet3 × Tet3)),
        IsClosed {x : R3 | ∃ H ∈ L.map (fun P => tetCell P.1), x ∈ polyCellSet H} := by
      intro L
      induction L with
      | nil =>
        simp only [List.map_nil]
        have hE : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by ext x; simp
        rw [hE]; exact isClosed_empty
      | cons Q tl ih_c =>
        have hU : {x : R3 | ∃ H ∈ (Q :: tl).map (fun P => tetCell P.1), x ∈ polyCellSet H} =
            polyCellSet (tetCell Q.1) ∪
            {x : R3 | ∃ H ∈ tl.map (fun P => tetCell P.1), x ∈ polyCellSet H} := by
          ext x; simp only [List.map_cons, List.mem_cons, exists_eq_or_imp,
            Set.mem_union, Set.mem_setOf_eq]
        rw [hU]; exact (hClosedCell _).union ih_c
    have hSubCont : ∀ (L : List (Tet3 × Tet3)),
        (∀ P ∈ L, P ∈ allPairs) →
        ContinuousOn Ψ_half {x : R3 | ∃ H ∈ L.map (fun P => tetCell P.1), x ∈ polyCellSet H} := by
      intro L
      induction L with
      | nil =>
        intro _; simp only [List.map_nil]
        have hEmpty : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by ext x; simp
        rw [hEmpty]; exact continuousOn_empty Ψ_half
      | cons P₀ rest ih =>
        intro hSub
        have hP₀ : P₀ ∈ allPairs := hSub P₀ List.mem_cons_self
        have hRest : ∀ P ∈ rest, P ∈ allPairs := fun P hP => hSub P (List.mem_cons_of_mem _ hP)
        let S₀ := polyCellSet (tetCell P₀.1)
        let S_rest := {x : R3 | ∃ H ∈ rest.map (fun P => tetCell P.1), x ∈ polyCellSet H}
        have hUnion : {x : R3 | ∃ H ∈ (P₀ :: rest).map (fun P => tetCell P.1), x ∈ polyCellSet H} =
            S₀ ∪ S_rest := by
          ext x; simp only [S₀, S_rest, List.map_cons, List.mem_cons, exists_eq_or_imp,
            Set.mem_union, Set.mem_setOf_eq]
        rw [hUnion]
        have hCont₀ : ContinuousOn Ψ_half S₀ :=
          ((tetAffineMap P₀.1 P₀.2).continuous_of_finiteDimensional.continuousOn).congr
            (hEqOn_cell P₀ hP₀)
        exact ContinuousOn.union_of_isClosed hCont₀ (ih hRest) (hClosedCell _) (hClosedMap rest)
    exact hSubCont allPairs (fun _ h => h)

  have hPA_half : IsPiecewiseAffineMapOn D_half Ψ_half := by
    refine ⟨hCont_half, cells_half, hPart_half, ?_⟩
    intro H hH
    rcases List.mem_map.mp hH with ⟨P, hP, rfl⟩
    exact ⟨tetAffineMap P.1 P.2, hEqOn_cell P hP⟩

  have hTarget_half : ∀ x ∈ D_half,
      ((Ψ_half x) 0, (Ψ_half x) 1) ∈ jordanDisk2D (Pt_t (x 2)) ∧
      (Ψ_half x) 2 = z₀ + slope_z * (x 2) := by
    intro x hxD
    have hx_ex : ∃ H ∈ cells_half, x ∈ polyCellSet H := by rw [hDhalf_eq] at hxD; exact hxD
    rcases hx_ex with ⟨H, hH_mem, hxP⟩
    rcases List.mem_map.mp hH_mem with ⟨P, hP, rfl⟩
    rw [hEqOn_cell P hP hxP]
    refine ⟨?_, (hPairBasic P hP).2.2.1 x⟩
    obtain ⟨hx2_0, hx2_1⟩ := (hPairBasic P hP).2.2.2 x hxP
    rcases eq_or_lt_of_le hx2_0 with hz0 | hz_pos
    · have hz : x 2 = 0 := hz0.symm
      obtain ⟨hp_in_dom0, hMap0⟩ := hAtZ0 P hP x hxP hz
      rw [hMap0, hMk_0, hMk_1, Prod.mk.eta, hz, hPt_0]
      exact hMaps_φ0 hp_in_dom0
    · rcases eq_or_lt_of_le hx2_1 with hz1 | hz_lt1
      · obtain ⟨τ, hτ, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, _, hMap1⟩ := hAtZ1 P hP x hxP hz1
        rw [hMap1, hMk_0, hMk_1, Prod.mk.eta, hz1, hPt_1, ← hCov_top_tgt]
        exact Set.mem_iUnion₂.mpr ⟨τ, hτ,
          (hTriHull_iff _ _ _ _).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩⟩
      · obtain ⟨K_sl, pairOf, sliceTris, _, hMapB, _, _, _, _, hCovTgt_t, _, hBlkIff⟩ :=
          hSliceAt (x 2) ⟨hz_pos, hz_lt1⟩
        rcases List.mem_map.mp hP with ⟨B, hB, rfl⟩
        have hx_mk : mkCubePt (x 0, x 1) (x 2) = x := hMk_self x
        rw [← hx_mk] at hxP ⊢
        obtain ⟨e, heB, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hp_eq⟩ :=
          ((hBlkIff B hB (x 0, x 1)).1).mp hxP
        have hMap_t := (hBlkIff B hB (x 0, x 1)).2 e heB β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβsum hp_eq
        have he_map : e ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
          rw [hMapB]; exact List.mem_flatMap.mpr ⟨B, hB, heB⟩
        rcases List.mem_map.mp he_map with ⟨τ, hτ, rfl⟩
        rw [hMk_2, hMap_t, hMk_0, hMk_1, Prod.mk.eta, ← hCovTgt_t]
        exact Set.mem_iUnion₂.mpr ⟨τ, hτ,
          (hTriHull_iff _ _ _ _).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩⟩

  have hBase_half : ∀ p ∈ jordanDisk2D P_dom₀, Ψ_half (mkCubePt p 0) = mkCubePt (φ p) z₀ := by
    intro p hp
    have hxD : mkCubePt p 0 ∈ D_half := by
      refine ⟨⟨by rw [hMk_2], by rw [hMk_2]; exact zero_le_one⟩, ?_⟩
      rw [hMk_0, hMk_1, hMk_2, Prod.mk.eta, hPd_0]; exact hp
    rw [hDhalf_eq] at hxD
    rcases hxD with ⟨H, hH_mem, hxP⟩
    rcases List.mem_map.mp hH_mem with ⟨P, hP, rfl⟩
    rw [hEqOn_cell P hP hxP]
    simpa only [hMk_0, hMk_1, Prod.mk.eta] using (hAtZ0 P hP (mkCubePt p 0) hxP (hMk_2 p 0)).2

  have hInj_half : Set.InjOn Ψ_half D_half := by
    intro x₁ hx₁D x₂ hx₂D hΨ_eq
    have hz_eq_tgt : z₀ + slope_z * (x₁ 2) = z₀ + slope_z * (x₂ 2) := by
      rw [← (hTarget_half x₁ hx₁D).2, ← (hTarget_half x₂ hx₂D).2, hΨ_eq]
    have hz_eq : x₁ 2 = x₂ 2 := mul_left_cancel₀ hSlope_ne (by linarith)
    rw [hDhalf_eq] at hx₁D hx₂D
    rcases hx₁D with ⟨H₁, hH₁_mem, hx₁P⟩
    rcases List.mem_map.mp hH₁_mem with ⟨P₁, hP₁, rfl⟩
    rcases hx₂D with ⟨H₂, hH₂_mem, hx₂P⟩
    rcases List.mem_map.mp hH₂_mem with ⟨P₂, hP₂, rfl⟩
    rw [hEqOn_cell P₁ hP₁ hx₁P, hEqOn_cell P₂ hP₂ hx₂P] at hΨ_eq
    obtain ⟨hx2_0, hx2_1⟩ := (hPairBasic P₁ hP₁).2.2.2 x₁ hx₁P
    have hxy_eq : (x₁ 0, x₁ 1) = (x₂ 0, x₂ 1) := by
      rcases eq_or_lt_of_le hx2_0 with hz0 | hz_pos
      · have hz₁ : x₁ 2 = 0 := hz0.symm
        have hz₂ : x₂ 2 = 0 := hz_eq.symm.trans hz₁
        obtain ⟨hp₁_dom0, hM₁⟩ := hAtZ0 P₁ hP₁ x₁ hx₁P hz₁
        obtain ⟨hp₂_dom0, hM₂⟩ := hAtZ0 P₂ hP₂ x₂ hx₂P hz₂
        rw [hM₁, hM₂] at hΨ_eq
        have hφ_eq : φ (x₁ 0, x₁ 1) = φ (x₂ 0, x₂ 1) :=
          Prod.ext (by simpa only [hMk_0] using congrArg (fun v : R3 => v 0) hΨ_eq)
                   (by simpa only [hMk_1] using congrArg (fun v : R3 => v 1) hΨ_eq)
        calc (x₁ 0, x₁ 1) = φ_inv (φ (x₁ 0, x₁ 1)) := (hLeft_φ0 _ hp₁_dom0).symm
          _ = φ_inv (φ (x₂ 0, x₂ 1)) := by rw [hφ_eq]
          _ = (x₂ 0, x₂ 1) := hLeft_φ0 _ hp₂_dom0
      · rcases eq_or_lt_of_le hx2_1 with hz1 | hz_lt1
        · have hz₂ : x₂ 2 = 1 := hz_eq.symm.trans hz1
          obtain ⟨τ₁, hτ₁, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hp₁, hM₁⟩ := hAtZ1 P₁ hP₁ x₁ hx₁P hz1
          obtain ⟨τ₂, hτ₂, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hp₂, hM₂⟩ := hAtZ1 P₂ hP₂ x₂ hx₂P hz₂
          rw [hM₁, hM₂] at hΨ_eq
          have hTgtCombEq :
              α₀ • V1_tgt τ₁.1 + α₁ • V1_tgt τ₁.2.1 + α₂ • V1_tgt τ₁.2.2 =
              β₀ • V1_tgt τ₂.1 + β₁ • V1_tgt τ₂.2.1 + β₂ • V1_tgt τ₂.2.2 :=
            Prod.ext (by simpa only [hMk_0] using congrArg (fun v : R3 => v 0) hΨ_eq)
                     (by simpa only [hMk_1] using congrArg (fun v : R3 => v 1) hΨ_eq)
          have hDetTopTgt_ne : ∀ τ ∈ rawTopTris,
              det2D (V1_tgt τ.2.1 - V1_tgt τ.1) (V1_tgt τ.2.2 - V1_tgt τ.1) ≠ 0 := by
            intro τ hτ h0; have hpos := hDetTop_tgt τ hτ; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
          have hDomEq := hBaryTransfer V1_tgt V1_dom rawTopTris hDetTopTgt_ne hInter_top_tgt
            hτ₁ hτ₂ hα₀ hα₁ hα₂ hα hβ₀ hβ₁ hβ₂ hβ hTgtCombEq
          exact hp₁.trans (hDomEq.trans hp₂.symm)
        · let t := x₁ 2
          obtain ⟨K_sl, pairOf, sliceTris, _, hMapB, _, hDetSl, _, _, _, hInterSl, hBlkIff⟩ :=
            hSliceAt t ⟨hz_pos, hz_lt1⟩
          rcases List.mem_map.mp hP₁ with ⟨B₁, hB₁, rfl⟩
          rcases List.mem_map.mp hP₂ with ⟨B₂, hB₂, rfl⟩
          have hx₁_mk : mkCubePt (x₁ 0, x₁ 1) t = x₁ := hMk_self x₁
          have hx₂_mk : mkCubePt (x₂ 0, x₂ 1) t = x₂ := by dsimp [t]; rw [hz_eq]; exact hMk_self x₂
          rw [← hx₁_mk] at hx₁P hΨ_eq; rw [← hx₂_mk] at hx₂P hΨ_eq
          obtain ⟨e₁, he₁B, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, hp₁⟩ :=
            ((hBlkIff B₁ hB₁ (x₁ 0, x₁ 1)).1).mp hx₁P
          obtain ⟨e₂, he₂B, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, hp₂⟩ :=
            ((hBlkIff B₂ hB₂ (x₂ 0, x₂ 1)).1).mp hx₂P
          have hM₁ := (hBlkIff B₁ hB₁ (x₁ 0, x₁ 1)).2 e₁ he₁B α₀ α₁ α₂ hα₀ hα₁ hα₂ hα hp₁
          have hM₂ := (hBlkIff B₂ hB₂ (x₂ 0, x₂ 1)).2 e₂ he₂B β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβ hp₂
          rw [hM₁, hM₂] at hΨ_eq
          have he₁_map : e₁ ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
            rw [hMapB]; exact List.mem_flatMap.mpr ⟨B₁, hB₁, he₁B⟩
          have he₂_map : e₂ ∈ sliceTris.map (fun τ => (pairOf τ.1, pairOf τ.2.1, pairOf τ.2.2)) := by
            rw [hMapB]; exact List.mem_flatMap.mpr ⟨B₂, hB₂, he₂B⟩
          rcases List.mem_map.mp he₁_map with ⟨τ₁, hτ₁, rfl⟩
          rcases List.mem_map.mp he₂_map with ⟨τ₂, hτ₂, rfl⟩
          let V_sl_dom : Fin K_sl → ℝ × ℝ := fun α =>
            (1 - t) • V0_dom (pairOf α).1 + t • V1_dom (pairOf α).2
          let V_sl_tgt : Fin K_sl → ℝ × ℝ := fun α =>
            (1 - t) • V0_tgt (pairOf α).1 + t • V1_tgt (pairOf α).2
          have hTgtCombEq :
              α₀ • V_sl_tgt τ₁.1 + α₁ • V_sl_tgt τ₁.2.1 + α₂ • V_sl_tgt τ₁.2.2 =
              β₀ • V_sl_tgt τ₂.1 + β₁ • V_sl_tgt τ₂.2.1 + β₂ • V_sl_tgt τ₂.2.2 :=
            Prod.ext (by simpa only [hMk_0] using congrArg (fun v : R3 => v 0) hΨ_eq)
                     (by simpa only [hMk_1] using congrArg (fun v : R3 => v 1) hΨ_eq)
          have hDetSlTgt_ne : ∀ τ ∈ sliceTris,
              det2D (V_sl_tgt τ.2.1 - V_sl_tgt τ.1) (V_sl_tgt τ.2.2 - V_sl_tgt τ.1) ≠ 0 := by
            intro τ hτ h0; have hpos := (hDetSl τ hτ).2; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
          have hDomEq := hBaryTransfer V_sl_tgt V_sl_dom sliceTris hDetSlTgt_ne
            (fun τa hτa τb hτb => (hInterSl τa hτa τb hτb).2)
            hτ₁ hτ₂ hα₀ hα₁ hα₂ hα hβ₀ hβ₁ hβ₂ hβ hTgtCombEq
          exact hp₁.trans (hDomEq.trans hp₂.symm)
    rw [← hMk_self x₁, ← hMk_self x₂, hxy_eq, hz_eq]

  
  have hEvalFace : ∀ {P : Tet3 × Tet3}, P ∈ allPairs →
      ∀ {b₀ b₁ b₂ b₃ : ℝ}, 0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ → b₀ + b₁ + b₂ + b₃ = 1 →
      Ψ_half (b₀ • P.1.1 + b₁ • P.1.2.1 + b₂ • P.1.2.2.1 + b₃ • P.1.2.2.2) =
        b₀ • P.2.1 + b₁ • P.2.2.1 + b₂ • P.2.2.2.1 + b₃ • P.2.2.2.2 := by
    intro P hP b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hbsum
    have hd : 0 < tetDet P.1 := (hPairBasic P hP).1
    have hBary := hTetBary P.1 P.2 hd
    let x := b₀ • P.1.1 + b₁ • P.1.2.1 + b₂ • P.1.2.2.1 + b₃ • P.1.2.2.2
    obtain ⟨he0, he1, he2, he3, hAff⟩ := hBary.2.2.2.1 b₀ b₁ b₂ b₃ hbsum
    have hx_in : x ∈ polyCellSet (tetCell P.1) := by
      rw [hBary.1 x, he0, he1, he2, he3]
      exact ⟨hb₀, hb₁, hb₂, hb₃⟩
    change Ψ_half x = _
    rw [hEqOn_cell P hP hx_in]
    exact hAff

  have hGetD_Pdt : ∀ (t : ℝ) (m : ℕ), m < M →
      (Pd_t t).getD m (0, 0) =
        (1 - t) • P_dom₀.getD m (0, 0) + t • (Pd_t 1).getD m (0, 0) := by
    intro t m hm
    have hm_dom : m < P_dom₀.length := hm
    have hm_v : m < vDom.length := by dsimp [M] at hm; omega
    have hm_t : m < (Pd_t t).length := by dsimp [Pd_t]; simp [hvDom_len, hm_dom]
    have hm_1 : m < (Pd_t 1).length := by dsimp [Pd_t]; simp [hvDom_len, hm_dom]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hm_dom, List.getElem?_eq_getElem hm_t,
      List.getElem?_eq_getElem hm_1, Option.getD_some]
    dsimp only [Pd_t]
    rw [List.getElem_zipWith, List.getElem_zipWith]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring

  have hGetD_Ptt : ∀ (t : ℝ) (m : ℕ), m < M →
      (Pt_t t).getD m (0, 0) =
        (1 - t) • P_tgt₀.getD m (0, 0) + t • (Pt_t 1).getD m (0, 0) := by
    intro t m hm
    have hm_tgt : m < P_tgt₀.length := by dsimp [M] at hm; omega
    have hm_v : m < vTgt.length := by omega
    have hm_t : m < (Pt_t t).length := by dsimp [Pt_t]; simp [hvTgt_len, hm_tgt]
    have hm_1 : m < (Pt_t 1).length := by dsimp [Pt_t]; simp [hvTgt_len, hm_tgt]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hm_tgt, List.getElem?_eq_getElem hm_t,
      List.getElem?_eq_getElem hm_1, Option.getD_some]
    dsimp only [Pt_t]
    rw [List.getElem_zipWith, List.getElem_zipWith]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring

  have hWallData : ∀ k : Fin P_dom₀.length,
      let k1 := (k.val + 1) % P_dom₀.length
      let A₀ := P_dom₀.getD k.val (0, 0)
      let B₀ := P_dom₀.getD k1 (0, 0)
      let A₁ := (Pd_t 1).getD k.val (0, 0)
      let B₁ := (Pd_t 1).getD k1 (0, 0)
      let A₀' := P_tgt₀.getD k.val (0, 0)
      let B₀' := P_tgt₀.getD k1 (0, 0)
      let A₁' := (Pt_t 1).getD k.val (0, 0)
      let B₁' := (Pt_t 1).getD k1 (0, 0)
      let fwdDiag := decide (R + k.val < R + k1)
      let panels2 : List ((R3 × R3 × R3) × (R3 × R3 × R3)) :=
        if fwdDiag then
          [((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt B₁ 1),
            (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt B₁' (z₀ + slope_z))),
           ((mkCubePt A₀ 0, mkCubePt B₁ 1, mkCubePt A₁ 1),
            (mkCubePt A₀' z₀, mkCubePt B₁' (z₀ + slope_z), mkCubePt A₁' (z₀ + slope_z)))]
        else
          [((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt A₁ 1),
            (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt A₁' (z₀ + slope_z))),
           ((mkCubePt B₀ 0, mkCubePt B₁ 1, mkCubePt A₁ 1),
            (mkCubePt B₀' z₀, mkCubePt B₁' (z₀ + slope_z), mkCubePt A₁' (z₀ + slope_z)))]
      0 < 1 + s * ν_dom k ∧
      0 < 1 + s * ν_tgt k ∧
      B₁ - A₁ = (1 + s * ν_dom k) • (B₀ - A₀) ∧
      B₁' - A₁' = (1 + s * ν_tgt k) • (B₀' - A₀') ∧
      (∀ pan ∈ panels2, ∀ {c₀ c₁ c₂ : ℝ},
        0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
        Ψ_half (c₀ • pan.1.1 + c₁ • pan.1.2.1 + c₂ • pan.1.2.2) =
          c₀ • pan.2.1 + c₁ • pan.2.2.1 + c₂ • pan.2.2.2) := by
    intro k k1 A₀ B₀ A₁ B₁ A₀' B₀' A₁' B₁' fwdDiag panels2
    have hk_lt : k.val < M := k.isLt
    have hk1_lt : k1 < M := Nat.mod_lt _ hM_pos
    have hμd_pos : 0 < 1 + s * ν_dom k := by linarith [(hScale_s k).1]
    have hμt_pos : 0 < 1 + s * ν_tgt k := by linarith [(hScale_s k).2]
    have hGetPd1 : ∀ m < M, (Pd_t 1).getD m (0, 0) = P_dom₀.getD m (0, 0) + s • vDom.getD m (0, 0) := by
      intro m hm
      have hm_dom : m < P_dom₀.length := hm
      have hm_v : m < vDom.length := by omega
      have hm_1 : m < (Pd_t 1).length := by dsimp [Pd_t]; simp [hvDom_len, hm_dom]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hm_dom, List.getElem?_eq_getElem hm_v,
        List.getElem?_eq_getElem hm_1, Option.getD_some]
      dsimp only [Pd_t]; rw [List.getElem_zipWith]; simp only [mul_one]
    have hGetPt1 : ∀ m < M, (Pt_t 1).getD m (0, 0) = P_tgt₀.getD m (0, 0) + s • vTgt.getD m (0, 0) := by
      intro m hm
      have hm_t : m < P_tgt₀.length := by dsimp [M] at hm; omega
      have hm_v : m < vTgt.length := by omega
      have hm_1 : m < (Pt_t 1).length := by dsimp [Pt_t]; simp [hvTgt_len, hm_t]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hm_t, List.getElem?_eq_getElem hm_v,
        List.getElem?_eq_getElem hm_1, Option.getD_some]
      dsimp only [Pt_t]; rw [List.getElem_zipWith]; simp only [mul_one]
    have hPar_d : B₁ - A₁ = (1 + s * ν_dom k) • (B₀ - A₀) := by
      dsimp only [A₁, B₁, A₀, B₀]
      rw [hGetPd1 k.val hk_lt, hGetPd1 k1 hk1_lt]
      calc (P_dom₀.getD k1 (0, 0) + s • vDom.getD k1 (0, 0)) -
           (P_dom₀.getD k.val (0, 0) + s • vDom.getD k.val (0, 0))
          = (P_dom₀.getD k1 (0, 0) - P_dom₀.getD k.val (0, 0)) +
            s • (vDom.getD k1 (0, 0) - vDom.getD k.val (0, 0)) := by rw [smul_sub]; abel
        _ = (1 : ℝ) • (P_dom₀.getD k1 (0, 0) - P_dom₀.getD k.val (0, 0)) +
            (s * ν_dom k) • (P_dom₀.getD k1 (0, 0) - P_dom₀.getD k.val (0, 0)) := by
              rw [hν_dom_spec k, smul_smul, one_smul]
        _ = (1 + s * ν_dom k) • (P_dom₀.getD k1 (0, 0) - P_dom₀.getD k.val (0, 0)) :=
              (add_smul _ _ _).symm
    have hPar_t : B₁' - A₁' = (1 + s * ν_tgt k) • (B₀' - A₀') := by
      dsimp only [A₁', B₁', A₀', B₀']
      rw [hGetPt1 k.val hk_lt, hGetPt1 k1 hk1_lt]
      calc (P_tgt₀.getD k1 (0, 0) + s • vTgt.getD k1 (0, 0)) -
           (P_tgt₀.getD k.val (0, 0) + s • vTgt.getD k.val (0, 0))
          = (P_tgt₀.getD k1 (0, 0) - P_tgt₀.getD k.val (0, 0)) +
            s • (vTgt.getD k1 (0, 0) - vTgt.getD k.val (0, 0)) := by rw [smul_sub]; abel
        _ = (1 : ℝ) • (P_tgt₀.getD k1 (0, 0) - P_tgt₀.getD k.val (0, 0)) +
            (s * ν_tgt k) • (P_tgt₀.getD k1 (0, 0) - P_tgt₀.getD k.val (0, 0)) := by
              rw [hν_tgt_spec k, smul_smul, one_smul]
        _ = (1 + s * ν_tgt k) • (P_tgt₀.getD k1 (0, 0) - P_tgt₀.getD k.val (0, 0)) :=
              (add_smul _ _ _).symm
    refine ⟨hμd_pos, hμt_pos, hPar_d, hPar_t, ?_⟩
    obtain ⟨c, hc_mem, _⟩ := (hBdryTwin k).1
    let τ_k : ℕ × ℕ × ℕ := (c, R + k.val, R + k1)
    have hτ_k : τ_k ∈ idxTris := hc_mem
    obtain ⟨hc_act, hu_act, hv_act⟩ := hTriAct τ_k hτ_k
    let qI := mapTet4 (c, R + k.val, R + k1, if R + k.val < R + k1 then R + k1 else R + k.val)
    let qII := mapTet4 (c, if R + k.val < R + k1 then R + k.val else R + k1, R + k1, R + k.val)
    have hqrI_mem :
        (c, R + k.val, R + k1, if R + k.val < R + k1 then R + k1 else R + k.val) ∈ rI :=
      List.mem_map_of_mem (f := fun t : ℕ × ℕ × ℕ =>
        (t.1, t.2.1, t.2.2, if t.2.1 < t.2.2 then t.2.2 else t.2.1)) hτ_k
    have hqI_in : qI ∈ tetsI := List.mem_map_of_mem (f := mapTet4) hqrI_mem
    have hqI_mem : mkPairI qI ∈ allPairs := by
      rw [hallPairs_eq]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hqI_in))
    have hqrII_mem :
        (c, if R + k.val < R + k1 then R + k.val else R + k1, R + k1, R + k.val) ∈ rII :=
      List.mem_map_of_mem (f := fun t : ℕ × ℕ × ℕ =>
        (t.1, if t.2.1 < t.2.2 then t.2.1 else t.2.2, t.2.2, t.2.1)) hτ_k
    have hqII_in : qII ∈ tetsII := List.mem_map_of_mem (f := mapTet4) hqrII_mem
    have hqII_mem : mkPairII qII ∈ allPairs := by
      rw [hallPairs_eq]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hqII_in))
    have hn_u : ¬ (R + k.val < intDom.length) := by dsimp [R]; omega
    have hn_v : ¬ (R + k1 < intDom.length) := by dsimp [R]; omega
    have hsub_u : R + k.val - intDom.length = k.val := by dsimp [R]; omega
    have hsub_v : R + k1 - intDom.length = k1 := by dsimp [R]; omega
    have hV0d_u : V0_dom (idxV (R + k.val)) = A₀ := by
      dsimp only [V0_dom, A₀]; rw [hValIdx hu_act]; unfold evalIdxVert2D
      rw [if_neg hn_u, hsub_u]
    have hV0d_v : V0_dom (idxV (R + k1)) = B₀ := by
      dsimp only [V0_dom, B₀]; rw [hValIdx hv_act]; unfold evalIdxVert2D
      rw [if_neg hn_v, hsub_v]
    have hV1d_u : V1_dom (idxV (R + k.val)) = A₁ := by
      dsimp only [V1_dom, A₁]; rw [hPd_1, hValIdx hu_act]; unfold evalIdxVert2D
      rw [if_neg hn_u, hsub_u]
    have hV1d_v : V1_dom (idxV (R + k1)) = B₁ := by
      dsimp only [V1_dom, B₁]; rw [hPd_1, hValIdx hv_act]; unfold evalIdxVert2D
      rw [if_neg hn_v, hsub_v]
    have hV0t_u : V0_tgt (idxV (R + k.val)) = A₀' := by
      dsimp only [V0_tgt, A₀']; rw [hValIdx hu_act]; unfold evalIdxVert2D; rw [hIntTgtLen]
      rw [if_neg hn_u, hsub_u]
    have hV0t_v : V0_tgt (idxV (R + k1)) = B₀' := by
      dsimp only [V0_tgt, B₀']; rw [hValIdx hv_act]; unfold evalIdxVert2D; rw [hIntTgtLen]
      rw [if_neg hn_v, hsub_v]
    have hV1t_u : V1_tgt (idxV (R + k.val)) = A₁' := by
      dsimp only [V1_tgt, A₁']; rw [hPt_1, hValIdx hu_act]; unfold evalIdxVert2D; rw [hIntTgtLen]
      rw [if_neg hn_u, hsub_u]
    have hV1t_v : V1_tgt (idxV (R + k1)) = B₁' := by
      dsimp only [V1_tgt, B₁']; rw [hPt_1, hValIdx hv_act]; unfold evalIdxVert2D; rw [hIntTgtLen]
      rw [if_neg hn_v, hsub_v]
    intro pan hpan c₀ c₁ c₂ hc₀ hc₁ hc₂ hcsum
    have hcsum4 : (0 : ℝ) + c₀ + c₁ + c₂ = 1 := by linarith
    dsimp only [panels2, fwdDiag] at hpan
    by_cases huv : R + k.val < R + k1
    · simp only [decide_eq_true huv, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hpan
      rcases hpan with rfl | rfl
      · have hEv := hEvalFace hqI_mem le_rfl hc₀ hc₁ hc₂ hcsum4
        dsimp only [mkPairI, qI, mapTet4] at hEv
        simp only [huv, ↓reduceIte, zero_smul, zero_add,
          hV0d_u, hV0d_v, hV1d_v, hV0t_u, hV0t_v, hV1t_v] at hEv
        exact hEv
      · have hEv := hEvalFace hqII_mem le_rfl hc₀ hc₁ hc₂ hcsum4
        dsimp only [mkPairII, qII, mapTet4] at hEv
        simp only [huv, ↓reduceIte, zero_smul, zero_add,
          hV0d_u, hV1d_v, hV1d_u, hV0t_u, hV1t_v, hV1t_u] at hEv
        exact hEv
    · simp only [decide_eq_false huv, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hpan
      rcases hpan with rfl | rfl
      · have hEv := hEvalFace hqI_mem le_rfl hc₀ hc₁ hc₂ hcsum4
        dsimp only [mkPairI, qI, mapTet4] at hEv
        simp only [huv, ↓reduceIte, zero_smul, zero_add,
          hV0d_u, hV0d_v, hV1d_u, hV0t_u, hV0t_v, hV1t_u] at hEv
        exact hEv
      · have hEv := hEvalFace hqII_mem le_rfl hc₀ hc₁ hc₂ hcsum4
        dsimp only [mkPairII, qII, mapTet4] at hEv
        simp only [huv, ↓reduceIte, zero_smul, zero_add,
          hV0d_v, hV1d_v, hV1d_u, hV0t_v, hV1t_v, hV1t_u] at hEv
        exact hEv

  have hWallSurj : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin P_dom₀.length,
      let k1 := (k.val + 1) % P_dom₀.length
      ∀ w ∈ segment ℝ ((Pt_t t).getD k.val (0, 0)) ((Pt_t t).getD k1 (0, 0)),
        ∃ p ∈ segment ℝ ((Pd_t t).getD k.val (0, 0)) ((Pd_t t).getD k1 (0, 0)),
          Ψ_half (mkCubePt p t) = mkCubePt w (z₀ + slope_z * t) := by
    intro t ht k k1 w hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨β, hβ, rfl⟩
    dsimp only
    obtain ⟨hμd, hμt, hPar_d, hPar_t, hΨ_pan⟩ := hWallData k
    let A₀ := P_dom₀.getD k.val (0, 0)
    let B₀ := P_dom₀.getD k1 (0, 0)
    let A₁ := (Pd_t 1).getD k.val (0, 0)
    let B₁ := (Pd_t 1).getD k1 (0, 0)
    let A₀' := P_tgt₀.getD k.val (0, 0)
    let B₀' := P_tgt₀.getD k1 (0, 0)
    let A₁' := (Pt_t 1).getD k.val (0, 0)
    let B₁' := (Pt_t 1).getD k1 (0, 0)
    let fwdDiag := decide (R + k.val < R + k1)
    obtain ⟨α, hα, pan', hpan', c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, hTgtEq, hDomEq⟩ :=
      hParamWallFwd A₀' B₀' A₁' B₁' A₀ B₀ A₁ B₁
        (1 + s * ν_tgt k) (1 + s * ν_dom k) z₀ slope_z 0 1 fwdDiag
        hμt hμd hPar_t hPar_d t ht β hβ
    have hk_lt : k.val < M := k.isLt
    have hk1_lt : k1 < M := Nat.mod_lt _ hM_pos
    let p := (1 - α) • (Pd_t t).getD k.val (0, 0) + α • (Pd_t t).getD k1 (0, 0)
    have hp_seg : p ∈ segment ℝ ((Pd_t t).getD k.val (0, 0)) ((Pd_t t).getD k1 (0, 0)) := by
      rw [segment_eq_image]; exact ⟨α, hα, rfl⟩
    have hp_mk : mkCubePt p t = c₀ • pan'.2.1 + c₁ • pan'.2.2.1 + c₂ • pan'.2.2.2 := by
      dsimp only [p]
      rw [hGetD_Pdt t k.val hk_lt, hGetD_Pdt t k1 hk1_lt]
      simpa only [zero_add, one_mul] using hDomEq
    have hw_mk : mkCubePt ((1 - β) • (Pt_t t).getD k.val (0, 0) + β • (Pt_t t).getD k1 (0, 0))
        (z₀ + slope_z * t) = c₀ • pan'.1.1 + c₁ • pan'.1.2.1 + c₂ • pan'.1.2.2 := by
      rw [hGetD_Ptt t k.val hk_lt, hGetD_Ptt t k1 hk1_lt]
      exact hTgtEq
    have hpan'' : pan' ∈
        (if fwdDiag then
          [((mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt B₁' (z₀ + slope_z)),
            (mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt B₁ 1)),
           ((mkCubePt A₀' z₀, mkCubePt B₁' (z₀ + slope_z), mkCubePt A₁' (z₀ + slope_z)),
            (mkCubePt A₀ 0, mkCubePt B₁ 1, mkCubePt A₁ 1))]
        else
          [((mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt A₁' (z₀ + slope_z)),
            (mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt A₁ 1)),
           ((mkCubePt B₀' z₀, mkCubePt B₁' (z₀ + slope_z), mkCubePt A₁' (z₀ + slope_z)),
            (mkCubePt B₀ 0, mkCubePt B₁ 1, mkCubePt A₁ 1))]) := by
      simpa only [zero_add] using hpan'
    have hSwapMem : (pan'.2, pan'.1) ∈
        (if fwdDiag then
          [((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt B₁ 1),
            (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt B₁' (z₀ + slope_z))),
           ((mkCubePt A₀ 0, mkCubePt B₁ 1, mkCubePt A₁ 1),
            (mkCubePt A₀' z₀, mkCubePt B₁' (z₀ + slope_z), mkCubePt A₁' (z₀ + slope_z)))]
        else
          [((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt A₁ 1),
            (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt A₁' (z₀ + slope_z))),
           ((mkCubePt B₀ 0, mkCubePt B₁ 1, mkCubePt A₁ 1),
            (mkCubePt B₀' z₀, mkCubePt B₁' (z₀ + slope_z), mkCubePt A₁' (z₀ + slope_z)))]) := by
      by_cases hfd : fwdDiag = true
      · rw [if_pos hfd, List.mem_cons, List.mem_singleton] at hpan'' ⊢
        rcases hpan'' with rfl | rfl
        · left; rfl
        · right; rfl
      · rw [if_neg hfd, List.mem_cons, List.mem_singleton] at hpan'' ⊢
        rcases hpan'' with rfl | rfl
        · left; rfl
        · right; rfl
    refine ⟨p, hp_seg, ?_⟩
    rw [hp_mk, hw_mk]
    exact hΨ_pan (pan'.2, pan'.1) hSwapMem hc₀ hc₁ hc₂ hcsum

  have hWallFwd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin P_dom₀.length,
      let k1 := (k.val + 1) % P_dom₀.length
      ∀ p ∈ segment ℝ ((Pd_t t).getD k.val (0, 0)) ((Pd_t t).getD k1 (0, 0)),
        ∃ w ∈ segment ℝ ((Pt_t t).getD k.val (0, 0)) ((Pt_t t).getD k1 (0, 0)),
          Ψ_half (mkCubePt p t) = mkCubePt w (z₀ + slope_z * t) := by
    intro t ht k k1 p hp
    rw [segment_eq_image] at hp
    rcases hp with ⟨α, hα, rfl⟩
    dsimp only
    obtain ⟨hμd, hμt, hPar_d, hPar_t, hΨ_pan⟩ := hWallData k
    let A₀ := P_dom₀.getD k.val (0, 0)
    let B₀ := P_dom₀.getD k1 (0, 0)
    let A₁ := (Pd_t 1).getD k.val (0, 0)
    let B₁ := (Pd_t 1).getD k1 (0, 0)
    let A₀' := P_tgt₀.getD k.val (0, 0)
    let B₀' := P_tgt₀.getD k1 (0, 0)
    let A₁' := (Pt_t 1).getD k.val (0, 0)
    let B₁' := (Pt_t 1).getD k1 (0, 0)
    let fwdDiag := decide (R + k.val < R + k1)
    obtain ⟨β, hβ, pan, hpan, c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, hDomEq, hTgtEq⟩ :=
      hParamWallFwd A₀ B₀ A₁ B₁ A₀' B₀' A₁' B₁'
        (1 + s * ν_dom k) (1 + s * ν_tgt k) 0 1 z₀ slope_z fwdDiag
        hμd hμt hPar_d hPar_t t ht α hα
    have hk_lt : k.val < M := k.isLt
    have hk1_lt : k1 < M := Nat.mod_lt _ hM_pos
    let w := (1 - β) • (Pt_t t).getD k.val (0, 0) + β • (Pt_t t).getD k1 (0, 0)
    have hw_seg : w ∈ segment ℝ ((Pt_t t).getD k.val (0, 0)) ((Pt_t t).getD k1 (0, 0)) := by
      rw [segment_eq_image]; exact ⟨β, hβ, rfl⟩
    have hp_mk : mkCubePt ((1 - α) • (Pd_t t).getD k.val (0, 0) + α • (Pd_t t).getD k1 (0, 0)) t =
        c₀ • pan.1.1 + c₁ • pan.1.2.1 + c₂ • pan.1.2.2 := by
      rw [hGetD_Pdt t k.val hk_lt, hGetD_Pdt t k1 hk1_lt]
      simpa only [zero_add, one_mul] using hDomEq
    have hw_mk : mkCubePt w (z₀ + slope_z * t) =
        c₀ • pan.2.1 + c₁ • pan.2.2.1 + c₂ • pan.2.2.2 := by
      dsimp only [w]
      rw [hGetD_Ptt t k.val hk_lt, hGetD_Ptt t k1 hk1_lt]
      exact hTgtEq
    have hpan' : pan ∈
        (if fwdDiag then
          [((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt B₁ 1),
            (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt B₁' (z₀ + slope_z))),
           ((mkCubePt A₀ 0, mkCubePt B₁ 1, mkCubePt A₁ 1),
            (mkCubePt A₀' z₀, mkCubePt B₁' (z₀ + slope_z), mkCubePt A₁' (z₀ + slope_z)))]
        else
          [((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt A₁ 1),
            (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt A₁' (z₀ + slope_z))),
           ((mkCubePt B₀ 0, mkCubePt B₁ 1, mkCubePt A₁ 1),
            (mkCubePt B₀' z₀, mkCubePt B₁' (z₀ + slope_z), mkCubePt A₁' (z₀ + slope_z)))]) := by
      simpa only [zero_add] using hpan
    refine ⟨w, hw_seg, ?_⟩
    rw [hp_mk, hw_mk]
    exact hΨ_pan pan hpan' hc₀ hc₁ hc₂ hcsum

  have hWallAff : ∀ k : Fin P_dom₀.length,
      let k1 := (k.val + 1) % P_dom₀.length
      ∀ A : R3 →ᵃ[ℝ] R3,
        A (mkCubePt (P_dom₀.getD k.val (0, 0)) 0) = mkCubePt (P_tgt₀.getD k.val (0, 0)) z₀ →
        A (mkCubePt (P_dom₀.getD k1 (0, 0)) 0) = mkCubePt (P_tgt₀.getD k1 (0, 0)) z₀ →
        A (mkCubePt ((Pd_t 1).getD k.val (0, 0)) 1) = mkCubePt ((Pt_t 1).getD k.val (0, 0)) (z₀ + slope_z) →
        A (mkCubePt ((Pd_t 1).getD k1 (0, 0)) 1) = mkCubePt ((Pt_t 1).getD k1 (0, 0)) (z₀ + slope_z) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let x_seg := mkCubePt ((1 - α) • (Pd_t t).getD k.val (0, 0) + α • (Pd_t t).getD k1 (0, 0)) t
          Ψ_half x_seg = A x_seg := by
    intro k k1 A hC0 hC1 hC2 hC3 t ht α hα x_seg
    obtain ⟨hμd, hμt, hPar_d, hPar_t, hΨ_pan⟩ := hWallData k
    let A₀ := P_dom₀.getD k.val (0, 0)
    let B₀ := P_dom₀.getD k1 (0, 0)
    let A₁ := (Pd_t 1).getD k.val (0, 0)
    let B₁ := (Pd_t 1).getD k1 (0, 0)
    let A₀' := P_tgt₀.getD k.val (0, 0)
    let B₀' := P_tgt₀.getD k1 (0, 0)
    let A₁' := (Pt_t 1).getD k.val (0, 0)
    let B₁' := (Pt_t 1).getD k1 (0, 0)
    let fwdDiag := decide (R + k.val < R + k1)
    obtain ⟨_, _, pan, hpan, c₀, c₁, c₂, hc₀, hc₁, hc₂, hcsum, hDomEq, _⟩ :=
      hParamWallFwd A₀ B₀ A₁ B₁ A₀' B₀' A₁' B₁'
        (1 + s * ν_dom k) (1 + s * ν_tgt k) 0 1 z₀ slope_z fwdDiag
        hμd hμt hPar_d hPar_t t ht α hα
    have hk_lt : k.val < M := k.isLt
    have hk1_lt : k1 < M := Nat.mod_lt _ hM_pos
    have hx_eq : x_seg = c₀ • pan.1.1 + c₁ • pan.1.2.1 + c₂ • pan.1.2.2 := by
      dsimp only [x_seg]
      rw [hGetD_Pdt t k.val hk_lt, hGetD_Pdt t k1 hk1_lt]
      simpa only [zero_add, one_mul] using hDomEq
    have hpan' : pan ∈
        (if fwdDiag then
          [((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt B₁ 1),
            (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt B₁' (z₀ + slope_z))),
           ((mkCubePt A₀ 0, mkCubePt B₁ 1, mkCubePt A₁ 1),
            (mkCubePt A₀' z₀, mkCubePt B₁' (z₀ + slope_z), mkCubePt A₁' (z₀ + slope_z)))]
        else
          [((mkCubePt A₀ 0, mkCubePt B₀ 0, mkCubePt A₁ 1),
            (mkCubePt A₀' z₀, mkCubePt B₀' z₀, mkCubePt A₁' (z₀ + slope_z))),
           ((mkCubePt B₀ 0, mkCubePt B₁ 1, mkCubePt A₁ 1),
            (mkCubePt B₀' z₀, mkCubePt B₁' (z₀ + slope_z), mkCubePt A₁' (z₀ + slope_z)))]) := by
      simpa only [zero_add] using hpan
    rw [hx_eq, hΨ_pan pan hpan' hc₀ hc₁ hc₂ hcsum, hAffComb3 A pan.1.1 pan.1.2.1 pan.1.2.2 c₀ c₁ c₂ hcsum]
    by_cases hfd : fwdDiag = true
    · rw [if_pos hfd, List.mem_cons, List.mem_singleton] at hpan'
      rcases hpan' with rfl | rfl
      · dsimp only [A₀, B₀, A₁, B₁, A₀', B₀', A₁', B₁']; rw [hC0, hC1, hC3]
      · dsimp only [A₀, B₀, A₁, B₁, A₀', B₀', A₁', B₁']; rw [hC0, hC3, hC2]
    · rw [if_neg hfd, List.mem_cons, List.mem_singleton] at hpan'
      rcases hpan' with rfl | rfl
      · dsimp only [A₀, B₀, A₁, B₁, A₀', B₀', A₁', B₁']; rw [hC0, hC1, hC2]
      · dsimp only [A₀, B₀, A₁, B₁, A₀', B₀', A₁', B₁']; rw [hC1, hC3, hC2]

  exact ⟨cells_half, Ψ_half, hPart_half, hPA_half, hInj_half,
    hTarget_half, hBase_half, hWallSurj, hWallFwd, hWallAff⟩


theorem nobs_kept_region_bounded_cell_partition : ∀ (σ_side_sel : Bool) (ρ₀ ε₀ s_star ε δ₀ σ_side κ : ℝ) (Φ₂₁ : R3 → R3),
      ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 8) →
      0 < ε₀ → ε₀ ≤ 1 →
      0 < s_star → 0 < ε → s_star + ε ≤ ε₀ →
      0 < δ₀ → 4 * (s_star + ε) < δ₀ →
      (σ_side = 1 ∨ σ_side = -1) →
      (κ = 1 ∨ κ = -1) →
      (let σ := nobsSideSign σ_side_sel
       let X₂ := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}
       let W_keep := {x : R3 | x ∈ closedCube3 1 ∧
         (ρ₀ / 2 ≤ σ * (x 0 + 1 / 2) ∨
          (0 ≤ σ * (x 0 + 1 / 2) ∧ σ * (x 0 + 1 / 2) ≤ ρ₀ / 2 ∧
           δ₀ ≤ nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ x))}
       IsPiecewiseAffineMapOn X₂ Φ₂₁ →
       (∀ x ∈ closedCube3 1, σ * (x 0 + 1 / 2) = ρ₀ / 2 →
         δ₀ < nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ x) →
       (∀ x ∈ closedCube3 1, 0 ≤ σ * (x 0 + 1 / 2) → σ * (x 0 + 1 / 2) ≤ ρ₀ / 2 →
         nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ x = δ₀ →
         ∃ q_hi ∈ closedSquare2 1,
           0 ≤ σ * (q_hi.1 + 1 / 2) ∧ σ * (q_hi.1 + 1 / 2) ≤ ρ₀ / 2 ∧
           ∀ lam ∈ Set.Ioc (0 : ℝ) 1,
             δ₀ < nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ
               (mkCubePt ((1 - lam) • (x 0, x 1) + lam • q_hi) (x 2))) →
       ∃ cells_keep : List PolyCell3, IsPolyCellPartition W_keep cells_keep) :=
by
  classical
  intro σ_side_sel ρ₀ ε₀ s_star ε δ₀ σ_side κ Φ₂₁ hρ₀ _hε₀ hε₀_le1 hs_star hε hsε_le_ε₀
    _hδ₀ _h4sε _hσ_side _hκ σ X₂ W_keep hPA_Φ₂₁ _hOuter hSeam

  have hσ_cases : σ = 1 ∨ σ = -1 := by
    cases σ_side_sel <;> simp [σ, nobsSideSign]
  have hσ_sq : σ * σ = 1 := by
    rcases hσ_cases with h | h <;> rw [h] <;> ring
  have hσ_abs : |σ| = 1 := by
    rcases hσ_cases with h | h <;> rw [h] <;> norm_num

  have hCont_coord : ∀ k : Fin 3, Continuous (fun x : R3 => x k) :=
    fun k => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k

  have hInner_eq : ∀ u x : R3, inner ℝ u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := by
    intro u x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring

  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

  have hInner_mkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [hInner_eq, hMkR3_0, hMkR3_1, hMkR3_2]

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  let n_col : R3 := BraidClosure.mkR3 σ 0 0

  have he₀_inner : ∀ x : R3, inner ℝ e₀ x = x 0 := fun x => by
    dsimp [e₀]; rw [hInner_mkR3]; ring
  have he₁_inner : ∀ x : R3, inner ℝ e₁ x = x 1 := fun x => by
    dsimp [e₁]; rw [hInner_mkR3]; ring
  have he₂_inner : ∀ x : R3, inner ℝ e₂ x = x 2 := fun x => by
    dsimp [e₂]; rw [hInner_mkR3]; ring
  have hn_col_inner : ∀ x : R3, inner ℝ n_col x = σ * x 0 := fun x => by
    dsimp [n_col]; rw [hInner_mkR3]; ring

  have hn_col_norm : ‖n_col‖ = 1 := by
    have hsq : ‖n_col‖ ^ 2 = ∑ i : Fin 3, ‖n_col.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) n_col
    rw [Fin.sum_univ_three] at hsq
    have h0 : ‖n_col.ofLp 0‖ ^ 2 = 1 := by
      change |σ| ^ 2 = 1
      rw [hσ_abs]; norm_num
    have h1 : ‖n_col.ofLp 1‖ ^ 2 = 0 := by change |(0 : ℝ)| ^ 2 = 0; norm_num
    have h2 : ‖n_col.ofLp 2‖ ^ 2 = 0 := by change |(0 : ℝ)| ^ 2 = 0; norm_num
    rw [h0, h1, h2] at hsq
    have hnn : 0 ≤ ‖n_col‖ := norm_nonneg n_col
    nlinarith

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x; simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const

  have hClosedUnion : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hE : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hE]; exact isClosed_empty
    | cons hd tl ih =>
      have hU : {x : R3 | ∃ H ∈ hd :: tl, x ∈ polyCellSet H} =
          polyCellSet hd ∪ {x : R3 | ∃ H ∈ tl, x ∈ polyCellSet H} := by
        ext x; simp
      rw [hU]
      exact (hClosedCell hd).union ih

  have hOpenCoverHit : ∀ (L : List PolyCell3) (W : Set R3),
      IsOpen W → W.Nonempty → (∀ y ∈ W, ∃ H ∈ L, y ∈ polyCellSet H) →
      ∃ H ∈ L, ∃ y ∈ W, y ∈ interior (polyCellSet H) := by
    intro L
    induction L with
    | nil =>
      intro W _ hNe hCov
      rcases hNe with ⟨y₀, hy₀⟩
      rcases hCov y₀ hy₀ with ⟨H, hH, _⟩
      cases hH
    | cons H₀ tl ih =>
      intro W hOpenW hNe hCov
      rcases hNe with ⟨y₀, hy₀⟩
      by_cases hSub : W ⊆ polyCellSet H₀
      · exact ⟨H₀, List.mem_cons_self, y₀, hy₀, interior_maximal hSub hOpenW hy₀⟩
      · obtain ⟨y₁, hy₁W, hy₁_not⟩ := Set.not_subset.mp hSub
        let W' : Set R3 := W ∩ (polyCellSet H₀)ᶜ
        have hOpenW' : IsOpen W' := hOpenW.inter (hClosedCell H₀).isOpen_compl
        have hNeW' : W'.Nonempty := ⟨y₁, hy₁W, hy₁_not⟩
        have hCovW' : ∀ y ∈ W', ∃ H ∈ tl, y ∈ polyCellSet H := by
          intro y hy
          rcases hCov y hy.1 with ⟨H, hH_mem, hyH⟩
          rcases List.mem_cons.mp hH_mem with rfl | hH_tl
          · exact absurd hyH hy.2
          · exact ⟨H, hH_tl, hyH⟩
        obtain ⟨H, hH_tl, y, hyW', hy_int⟩ := ih W' hOpenW' hNeW' hCovW'
        exact ⟨H, List.mem_cons_of_mem _ hH_tl, y, hyW'.1, hy_int⟩

  have hCell_append : ∀ (L₁ L₂ : PolyCell3) (x : R3),
      x ∈ polyCellSet (L₁ ++ L₂) ↔ x ∈ polyCellSet L₁ ∧ x ∈ polyCellSet L₂ := by
    intro L₁ L₂ x
    simp only [polyCellSet, List.mem_append]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
           fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩

  let cubePlanes : PolyCell3 :=
    [(e₀, 1), (-e₀, 1), (e₁, 1), (-e₁, 1), (e₂, 1), (-e₂, 1)]
  have hCubePlanes_iff : ∀ x : R3, x ∈ polyCellSet cubePlanes ↔ x ∈ closedCube3 1 := by
    intro x
    simp only [cubePlanes, polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, inner_neg_left, he₀_inner, he₁_inner, he₂_inner]
    constructor
    · rintro ⟨h0p, h0n, h1p, h1n, h2p, h2n⟩ k
      fin_cases k
      · change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith, h0p⟩
      · change |x 1| ≤ 1; exact abs_le.mpr ⟨by linarith, h1p⟩
      · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, h2p⟩
    · intro hx
      rcases abs_le.mp (hx 0) with ⟨h0n, h0p⟩
      rcases abs_le.mp (hx 1) with ⟨h1n, h1p⟩
      rcases abs_le.mp (hx 2) with ⟨h2n, h2p⟩
      exact ⟨h0p, by linarith, h1p, by linarith, h2p, by linarith⟩

  let W_far : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ ρ₀ / 2 ≤ σ * (x 0 + 1 / 2)}
  let H_far : PolyCell3 := cubePlanes ++ [(-n_col, -((ρ₀ - σ) / 2))]

  have hHfar_set : polyCellSet H_far = W_far := by
    ext x
    rw [hCell_append, hCubePlanes_iff]
    simp only [polyCellSet, Set.mem_ofPred_eq, List.mem_singleton, forall_eq,
      inner_neg_left, hn_col_inner, W_far]
    constructor
    · rintro ⟨hxc, hle⟩; exact ⟨hxc, by linarith⟩
    · rintro ⟨hxc, hge⟩; exact ⟨hxc, by linarith⟩

  have hHfar_int : (interior (polyCellSet H_far)).Nonempty := by
    let O_far : Set R3 := {x : R3 | (∀ k : Fin 3, |x k| < 1) ∧ ρ₀ / 2 < σ * (x 0 + 1 / 2)}
    have hOpen_Ofar : IsOpen O_far := by
      have hEq : O_far = (⋂ k : Fin 3, {x : R3 | |x k| < 1}) ∩
          {x : R3 | ρ₀ / 2 < σ * (x 0 + 1 / 2)} := by
        ext x; simp [O_far]
      rw [hEq]
      exact (isOpen_iInter_of_finite fun k => isOpen_lt (hCont_coord k).abs continuous_const).inter
        (isOpen_lt continuous_const (continuous_const.mul ((hCont_coord 0).add continuous_const)))
    have hSub_Ofar : O_far ⊆ polyCellSet H_far := by
      rw [hHfar_set]
      intro x hx
      exact ⟨fun k => le_of_lt (hx.1 k), le_of_lt hx.2⟩
    let c_far : R3 := BraidClosure.mkR3 (-1 / 2 + σ * (1 / 4)) 0 0
    have hc_far_mem : c_far ∈ O_far := by
      refine ⟨?_, ?_⟩
      · intro k
        fin_cases k
        · change |-1 / 2 + σ * (1 / 4)| < 1
          rcases hσ_cases with h | h <;> rw [h] <;> norm_num
        · change |(0 : ℝ)| < 1; norm_num
        · change |(0 : ℝ)| < 1; norm_num
      · change ρ₀ / 2 < σ * ((-1 / 2 + σ * (1 / 4)) + 1 / 2)
        have hEq : σ * ((-1 / 2 + σ * (1 / 4)) + 1 / 2) = (σ * σ) * (1 / 4) := by ring
        rw [hEq, hσ_sq]
        linarith [hρ₀.2]
    exact ⟨c_far, interior_maximal hSub_Ofar hOpen_Ofar hc_far_mem⟩

  have hPart_far : IsPolyCellPartition W_far [H_far] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_singleton.mp hH with rfl
      exact hHfar_int
    · intro i j hij
      exfalso
      have hi := i.isLt
      have hj := j.isLt
      simp only [List.length_singleton] at hi hj
      exact hij (Fin.ext (by omega))
    · ext x
      simp only [List.mem_singleton, exists_eq_left, Set.mem_ofPred_eq]
      rw [← hHfar_set]

  let S_in : Set R3 :=
    {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ σ * (x 0 + 1 / 2) ∧ σ * (x 0 + 1 / 2) ≤ ρ₀ / 2}
  let O_in : Set R3 :=
    {x : R3 | (∀ k : Fin 3, |x k| < 1) ∧ 0 < σ * (x 0 + 1 / 2) ∧ σ * (x 0 + 1 / 2) < ρ₀ / 2}

  have hOpen_Oin : IsOpen O_in := by
    have hEq : O_in = (⋂ k : Fin 3, {x : R3 | |x k| < 1}) ∩
        ({x : R3 | 0 < σ * (x 0 + 1 / 2)} ∩ {x : R3 | σ * (x 0 + 1 / 2) < ρ₀ / 2}) := by
      ext x; simp [O_in]
    rw [hEq]
    exact (isOpen_iInter_of_finite fun k => isOpen_lt (hCont_coord k).abs continuous_const).inter
      ((isOpen_lt continuous_const
          (continuous_const.mul ((hCont_coord 0).add continuous_const))).inter
       (isOpen_lt (continuous_const.mul ((hCont_coord 0).add continuous_const))
          continuous_const))

  have hOin_sub_Sin : O_in ⊆ S_in := by
    intro x hx
    exact ⟨fun k => le_of_lt (hx.1 k), le_of_lt hx.2.1, le_of_lt hx.2.2⟩

  let c_in : R3 := BraidClosure.mkR3 (-1 / 2 + σ * (ρ₀ / 4)) 0 0
  have hc_in_Oin : c_in ∈ O_in := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · change |-1 / 2 + σ * (ρ₀ / 4)| < 1
        rcases hσ_cases with h | h <;> rw [h]
        · exact abs_lt.mpr ⟨by linarith [hρ₀.1, hρ₀.2], by linarith [hρ₀.1, hρ₀.2]⟩
        · exact abs_lt.mpr ⟨by linarith [hρ₀.1, hρ₀.2], by linarith [hρ₀.1, hρ₀.2]⟩
      · change |(0 : ℝ)| < 1; norm_num
      · change |(0 : ℝ)| < 1; norm_num
    · change 0 < σ * ((-1 / 2 + σ * (ρ₀ / 4)) + 1 / 2)
      have hEq : σ * ((-1 / 2 + σ * (ρ₀ / 4)) + 1 / 2) = (σ * σ) * (ρ₀ / 4) := by ring
      rw [hEq, hσ_sq]; linarith [hρ₀.1]
    · change σ * ((-1 / 2 + σ * (ρ₀ / 4)) + 1 / 2) < ρ₀ / 2
      have hEq : σ * ((-1 / 2 + σ * (ρ₀ / 4)) + 1 / 2) = (σ * σ) * (ρ₀ / 4) := by ring
      rw [hEq, hσ_sq]; linarith [hρ₀.1]

  have hc_in_u : σ * (c_in 0 + 1 / 2) = ρ₀ / 4 := by
    change σ * ((-1 / 2 + σ * (ρ₀ / 4)) + 1 / 2) = ρ₀ / 4
    calc σ * ((-1 / 2 + σ * (ρ₀ / 4)) + 1 / 2)
        = (σ * σ) * (ρ₀ / 4) := by ring
      _ = ρ₀ / 4 := by rw [hσ_sq, one_mul]

  have hConv_Sin : ∀ {x : R3} {t : ℝ}, x ∈ S_in → t ∈ Set.Icc (0 : ℝ) 1 →
      (1 - t) • x + t • c_in ∈ S_in := by
    intro x t hx ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    refine ⟨?_, ?_, ?_⟩
    · intro k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hxk : |x k| ≤ 1 := hx.1 k
      have hck : |c_in k| ≤ 1 := le_of_lt (hc_in_Oin.1 k)
      calc |(1 - t) * x k + t * c_in k|
          ≤ |(1 - t) * x k| + |t * c_in k| := abs_add_le _ _
        _ = (1 - t) * |x k| + t * |c_in k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
        _ ≤ (1 - t) * 1 + t * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hxk ht1) (mul_le_mul_of_nonneg_left hck ht0)
        _ = 1 := by ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hLin : σ * (((1 - t) * x 0 + t * c_in 0) + 1 / 2) =
          (1 - t) * (σ * (x 0 + 1 / 2)) + t * (σ * (c_in 0 + 1 / 2)) := by ring
      rw [hLin, hc_in_u]
      nlinarith [hx.2.1, hρ₀.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hLin : σ * (((1 - t) * x 0 + t * c_in 0) + 1 / 2) =
          (1 - t) * (σ * (x 0 + 1 / 2)) + t * (σ * (c_in 0 + 1 / 2)) := by ring
      rw [hLin, hc_in_u]
      nlinarith [hx.2.2, hρ₀.1]

  have hConv_Oin : ∀ {x : R3} {t : ℝ}, x ∈ S_in → t ∈ Set.Ioc (0 : ℝ) 1 →
      (1 - t) • x + t • c_in ∈ O_in := by
    intro x t hx ht
    have ht_pos : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    refine ⟨?_, ?_, ?_⟩
    · intro k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hxk : |x k| ≤ 1 := hx.1 k
      have hck : |c_in k| < 1 := hc_in_Oin.1 k
      have hle1 : |(1 - t) * x k + t * c_in k| ≤ (1 - t) * |x k| + t * |c_in k| := by
        calc |(1 - t) * x k + t * c_in k|
            ≤ |(1 - t) * x k| + |t * c_in k| := abs_add_le _ _
          _ = (1 - t) * |x k| + t * |c_in k| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg (le_of_lt ht_pos)]
      nlinarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hLin : σ * (((1 - t) * x 0 + t * c_in 0) + 1 / 2) =
          (1 - t) * (σ * (x 0 + 1 / 2)) + t * (σ * (c_in 0 + 1 / 2)) := by ring
      rw [hLin, hc_in_u]
      nlinarith [hx.2.1, hρ₀.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hLin : σ * (((1 - t) * x 0 + t * c_in 0) + 1 / 2) =
          (1 - t) * (σ * (x 0 + 1 / 2)) + t * (σ * (c_in 0 + 1 / 2)) := by ring
      rw [hLin, hc_in_u]
      nlinarith [hx.2.2, hρ₀.1]

  let Θ_in : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (x 1) (s_star + ε * x 2)
  let Θ_inv : R3 → R3 := fun y => BraidClosure.mkR3 (y 0) (y 1) ((y 2 - s_star) / ε)

  have hCont_Θin : Continuous Θ_in := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
    fin_cases k <;> dsimp [Θ_in, BraidClosure.mkR3]
    · exact hCont_coord 0
    · exact hCont_coord 1
    · exact continuous_const.add (continuous_const.mul (hCont_coord 2))

  have hCont_Θinv : Continuous Θ_inv := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
    fin_cases k <;> dsimp [Θ_inv, BraidClosure.mkR3]
    · exact hCont_coord 0
    · exact hCont_coord 1
    · exact ((hCont_coord 2).sub continuous_const).div_const ε

  have hε_ne : ε ≠ 0 := ne_of_gt hε

  have hΘ_left : ∀ x : R3, Θ_inv (Θ_in x) = x := by
    intro x
    ext k
    fin_cases k <;> simp [Θ_in, Θ_inv, BraidClosure.mkR3]
    exact mul_div_cancel_left₀ (x 2) hε_ne

  have hΘ_right : ∀ y : R3, Θ_in (Θ_inv y) = y := by
    intro y
    ext k
    fin_cases k <;> simp [Θ_in, Θ_inv, BraidClosure.mkR3]
    rw [mul_div_cancel₀ _ hε_ne]; ring

  have hCutoff_Sin : ∀ {x : R3}, x ∈ S_in → nobsCollarCutoff σ ρ₀ (x 0) = 1 := by
    intro x hx
    have hdiv : (σ * (x 0 + 1 / 2)) / (ρ₀ / 2) ≤ 1 :=
      (div_le_one (by linarith [hρ₀.1])).mpr hx.2.2
    unfold nobsCollarCutoff
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]

  have hShear_Sin : ∀ {x : R3}, x ∈ S_in → nobsCollarShear3 σ ρ₀ s_star ε x = Θ_in x := by
    intro x hx
    ext k
    fin_cases k <;> simp [nobsCollarShear3, Θ_in, BraidClosure.mkR3, hCutoff_Sin hx]

  have hMaps_Θin : Set.MapsTo Θ_in S_in X₂ := by
    intro x hx
    rcases abs_le.mp (hx.1 2) with ⟨hz_lo, hz_hi⟩
    have hz_ε0 : |s_star + ε * x 2| ≤ ε₀ :=
      abs_le.mpr ⟨by nlinarith [hs_star, hε, hsε_le_ε₀], by nlinarith [hs_star, hε, hsε_le_ε₀]⟩
    have hz_1 : |s_star + ε * x 2| ≤ 1 := le_trans hz_ε0 hε₀_le1
    refine ⟨?_, ?_, hz_ε0⟩
    · intro k
      fin_cases k
      · exact hx.1 0
      · exact hx.1 1
      · exact hz_1
    · change (x 0, x 1) ∈ nobsCollar2D σ ρ₀
      exact ⟨⟨hx.1 0, hx.1 1⟩, hx.2.1, by linarith [hx.2.2, hρ₀.1]⟩

  let cutFn : R3 → ℝ := nobsCapCutHeight Φ₂₁ σ ρ₀ s_star ε σ_side κ

  have hCut_eq_Sin : ∀ {x : R3}, x ∈ S_in →
      cutFn x = σ_side * (Φ₂₁ (Θ_in x)) 2 - κ * (s_star + ε * x 2) := by
    intro x hx
    dsimp [cutFn, nobsCapCutHeight]
    rw [hShear_Sin hx]

  have hCont_cut : ContinuousOn cutFn S_in := by
    have hCont_rhs : ContinuousOn
        (fun x : R3 => σ_side * (Φ₂₁ (Θ_in x)) 2 - κ * (s_star + ε * x 2)) S_in := by
      have hΦΘ : ContinuousOn (fun x : R3 => Φ₂₁ (Θ_in x)) S_in :=
        hPA_Φ₂₁.1.comp hCont_Θin.continuousOn hMaps_Θin
      have hΦΘ2 : ContinuousOn (fun x : R3 => (Φ₂₁ (Θ_in x)) 2) S_in :=
        (hCont_coord 2).comp_continuousOn hΦΘ
      exact (continuousOn_const.mul hΦΘ2).sub
        (continuousOn_const.mul
          (continuousOn_const.add (continuousOn_const.mul (hCont_coord 2).continuousOn)))
    exact hCont_rhs.congr fun x hx => hCut_eq_Sin hx

  let W_col_keep : Set R3 :=
    {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ σ * (x 0 + 1 / 2) ∧
      σ * (x 0 + 1 / 2) ≤ ρ₀ / 2 ∧ δ₀ ≤ cutFn x}

  obtain ⟨_hCont_Φ, cells_Φ, hPart_Φ, hAff_Φ⟩ := hPA_Φ₂₁
  let H_Φ : Fin cells_Φ.length → PolyCell3 := fun i => cells_Φ[i.val]'i.isLt
  let A_Φ : Fin cells_Φ.length → (R3 →ᵃ[ℝ] R3) := fun i =>
    Classical.choose (hAff_Φ (H_Φ i) (List.getElem_mem _))
  have hA_Φ_eq : ∀ i : Fin cells_Φ.length, Set.EqOn Φ₂₁ (A_Φ i) (polyCellSet (H_Φ i)) :=
    fun i => Classical.choose_spec (hAff_Φ (H_Φ i) (List.getElem_mem _))

  let box_Sin : PolyCell3 :=
    cubePlanes ++ [(-n_col, σ / 2), (n_col, (ρ₀ - σ) / 2)]

  have hBoxSin_iff : ∀ x : R3, x ∈ polyCellSet box_Sin ↔ x ∈ S_in := by
    intro x
    rw [hCell_append, hCubePlanes_iff]
    simp only [polyCellSet, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, inner_neg_left, hn_col_inner, S_in]
    constructor
    · rintro ⟨hxc, h1, h2⟩; exact ⟨hxc, by linarith, by linarith⟩
    · rintro ⟨hxc, h1, h2⟩; exact ⟨hxc, by linarith, by linarith⟩

  let pullTheta : PolyCell3 → PolyCell3 := fun H =>
    H.map (fun p => (BraidClosure.mkR3 (p.1 0) (p.1 1) (ε * p.1 2), p.2 - s_star * p.1 2))

  have hPullTheta_iff : ∀ (H : PolyCell3) (x : R3),
      x ∈ polyCellSet (pullTheta H) ↔ Θ_in x ∈ polyCellSet H := by
    intro H x
    simp only [pullTheta, polyCellSet, List.mem_map, Set.mem_ofPred_eq]
    constructor
    · intro h p hp
      have hq := h (BraidClosure.mkR3 (p.1 0) (p.1 1) (ε * p.1 2), p.2 - s_star * p.1 2) ⟨p, hp, rfl⟩
      dsimp only at hq
      rw [hInner_mkR3] at hq
      rw [hInner_eq]
      change p.1 0 * x 0 + p.1 1 * x 1 + p.1 2 * (s_star + ε * x 2) ≤ p.2
      linarith
    · rintro h _ ⟨p, hp, rfl⟩
      dsimp only
      rw [hInner_mkR3]
      have hp' := h p hp
      rw [hInner_eq] at hp'
      change p.1 0 * x 0 + p.1 1 * x 1 + p.1 2 * (s_star + ε * x 2) ≤ p.2 at hp'
      linarith

  let w_Φ : Fin cells_Φ.length → R3 := fun i =>
    BraidClosure.mkR3 (σ_side * ((A_Φ i).linear e₀) 2)
                      (σ_side * ((A_Φ i).linear e₁) 2)
                      (ε * (σ_side * ((A_Φ i).linear e₂) 2 - κ))
  let c_Φ : Fin cells_Φ.length → ℝ := fun i =>
    σ_side * (A_Φ i 0) 2 + s_star * (σ_side * ((A_Φ i).linear e₂) 2 - κ)

  have hAff_eval : ∀ (A : R3 →ᵃ[ℝ] R3) (y : R3), A y = A.linear y + A 0 := by
    intro A y
    simpa only [vadd_eq_add, add_zero] using A.map_vadd (0 : R3) y

  have hΘin_decomp : ∀ x : R3,
      Θ_in x = (x 0) • e₀ + (x 1) • e₁ + (s_star + ε * x 2) • e₂ := by
    intro x
    ext k
    fin_cases k <;> simp [Θ_in, e₀, e₁, e₂, BraidClosure.mkR3]

  have hCut_aff : ∀ (i : Fin cells_Φ.length) {x : R3},
      x ∈ S_in → Θ_in x ∈ polyCellSet (H_Φ i) →
      cutFn x = inner ℝ (w_Φ i) x + c_Φ i := by
    intro i x hxSin hxCell
    rw [hCut_eq_Sin hxSin, hA_Φ_eq i hxCell, hAff_eval (A_Φ i) (Θ_in x),
        hΘin_decomp x, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w_Φ, c_Φ, hInner_mkR3]
    ring

  let H_cut : Fin cells_Φ.length → PolyCell3 := fun i =>
    box_Sin ++ pullTheta (H_Φ i) ++ [(-w_Φ i, c_Φ i - δ₀)]

  have hHcut_mem : ∀ (i : Fin cells_Φ.length) (x : R3),
      x ∈ polyCellSet (H_cut i) ↔
        x ∈ S_in ∧ Θ_in x ∈ polyCellSet (H_Φ i) ∧ δ₀ ≤ cutFn x := by
    intro i x
    dsimp only [H_cut]
    rw [hCell_append, hCell_append, hBoxSin_iff, hPullTheta_iff]
    simp only [polyCellSet, List.mem_singleton, forall_eq, inner_neg_left, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hxS, hxΘ⟩, hcut⟩
      have hEq := hCut_aff i hxS hxΘ
      exact ⟨hxS, hxΘ, by linarith⟩
    · rintro ⟨hxS, hxΘ, hge⟩
      have hEq := hCut_aff i hxS hxΘ
      exact ⟨⟨hxS, hxΘ⟩, by linarith⟩

  let keepFn : Fin cells_Φ.length → Option PolyCell3 := fun i =>
    if (interior (polyCellSet (H_cut i))).Nonempty then some (H_cut i) else none
  let cells_col_keep : List PolyCell3 := (List.finRange cells_Φ.length).filterMap keepFn

  have hInt_push : ∀ (i : Fin cells_Φ.length) {z : R3},
      z ∈ interior (polyCellSet (H_cut i)) → Θ_in z ∈ interior (polyCellSet (H_Φ i)) := by
    intro i z hz
    let U_pre : Set R3 := Θ_inv ⁻¹' interior (polyCellSet (H_cut i))
    have hOpen_Upre : IsOpen U_pre := isOpen_interior.preimage hCont_Θinv
    have hz_mem : Θ_in z ∈ U_pre := by
      change Θ_inv (Θ_in z) ∈ interior (polyCellSet (H_cut i))
      rw [hΘ_left]; exact hz
    have hSub_Upre : U_pre ⊆ polyCellSet (H_Φ i) := by
      intro y hy
      have hy_cut : Θ_inv y ∈ polyCellSet (H_cut i) := interior_subset hy
      have hy_Θ : Θ_in (Θ_inv y) ∈ polyCellSet (H_Φ i) := ((hHcut_mem i _).mp hy_cut).2.1
      rwa [hΘ_right] at hy_Θ
    exact interior_maximal hSub_Upre hOpen_Upre hz_mem

  have hPW_filterMap : ∀ {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
      {l : List α} {f : α → Option β},
      List.Pairwise R l →
      (∀ a b : α, R a b → ∀ qa qb : β, f a = some qa → f b = some qb → S qa qb) →
      List.Pairwise S (l.filterMap f) := by
    intro α β R S l f hPW hImp
    induction hPW with
    | nil => exact List.Pairwise.nil
    | @cons a tl ha _htl ih =>
      simp only [List.filterMap_cons]
      cases hfa : f a with
      | none => exact ih
      | some qa =>
        refine List.Pairwise.cons (fun qb hqb => ?_) ih
        rcases List.mem_filterMap.mp hqb with ⟨b, hb, hfb⟩
        exact hImp a b (ha b hb) qa qb hfa hfb

  have hPW_disj : ∀ {L : List PolyCell3},
      List.Pairwise (fun A B => Disjoint (interior (polyCellSet A)) (interior (polyCellSet B))) L →
      ∀ i j : Fin L.length, i ≠ j →
        Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) := by
    intro L hPW
    induction L with
    | nil => intro i; exact Fin.elim0 i
    | cons hd tl ih =>
      rw [List.pairwise_cons] at hPW
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl hij
        | succ j' =>
          have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
          change Disjoint (interior (polyCellSet hd)) (interior (polyCellSet (tl[j']'hj')))
          exact hPW.1 (tl[j']'hj') (List.getElem_mem hj')
      | succ i' =>
        have hi' : i' < tl.length := Nat.lt_of_succ_lt_succ hi
        cases j with
        | zero =>
          change Disjoint (interior (polyCellSet (tl[i']'hi'))) (interior (polyCellSet hd))
          exact (hPW.1 (tl[i']'hi') (List.getElem_mem hi')).symm
        | succ j' =>
          have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
          change Disjoint (interior (polyCellSet (tl[i']'hi'))) (interior (polyCellSet (tl[j']'hj')))
          exact ih hPW.2 ⟨i', hi'⟩ ⟨j', hj'⟩ (fun h => hij (by injection h with h'; subst h'; rfl))

  have hCol_ne : ∀ Q ∈ cells_col_keep, (interior (polyCellSet Q)).Nonempty := by
    intro Q hQ
    rcases List.mem_filterMap.mp hQ with ⟨i, _, hfi⟩
    dsimp [keepFn] at hfi
    split_ifs at hfi with hne
    injection hfi with hEq
    rwa [← hEq]

  have hCol_disj : ∀ i j : Fin cells_col_keep.length, i ≠ j →
      Disjoint (interior (polyCellSet cells_col_keep[i]))
               (interior (polyCellSet cells_col_keep[j])) := by
    apply hPW_disj
    have hNodupPW : List.Pairwise (· ≠ ·) (List.finRange cells_Φ.length) :=
      List.nodup_finRange cells_Φ.length
    refine hPW_filterMap hNodupPW ?_
    intro a b hab qa qb hfa hfb
    dsimp [keepFn] at hfa hfb
    split_ifs at hfa with ha_ne
    split_ifs at hfb with hb_ne
    injection hfa with hqa
    injection hfb with hqb
    subst hqa; subst hqb
    rw [Set.disjoint_left]
    intro z hza hzb
    exact Set.disjoint_left.mp (hPart_Φ.2.1 a b hab) (hInt_push a hza) (hInt_push b hzb)

  have hMem_getIdx : ∀ {α : Type} {L : List α} {x : α},
      x ∈ L → ∃ i : Fin L.length, x = L[i.val]'i.isLt := by
    intro α L x hx
    induction L with
    | nil => cases hx
    | cons hd tl ih =>
      rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
      · obtain ⟨⟨k, hk⟩, rfl⟩ := ih htl
        exact ⟨⟨k + 1, Nat.succ_lt_succ hk⟩, rfl⟩

  let U_union : Set R3 := {x : R3 | ∃ Q ∈ cells_col_keep, x ∈ polyCellSet Q}
  have hClosedU : IsClosed U_union := hClosedUnion cells_col_keep

  have hU_sub_Wcol : U_union ⊆ W_col_keep := by
    rintro x ⟨Q, hQ, hxQ⟩
    rcases List.mem_filterMap.mp hQ with ⟨i, _, hfi⟩
    dsimp [keepFn] at hfi
    split_ifs at hfi with hne
    injection hfi with hEq
    subst hEq
    obtain ⟨hxSin, _, hge⟩ := (hHcut_mem i x).mp hxQ
    exact ⟨hxSin.1, hxSin.2.1, hxSin.2.2, hge⟩

  let U_strict : Set R3 := {x : R3 | x ∈ S_in ∧ δ₀ < cutFn x}

  have hStrict_sub_U : U_strict ⊆ U_union := by
    intro x hx
    rw [← hClosedU.closure_eq, mem_closure_iff]
    intro O hOpenO hxO
    let γ : ℝ → R3 := fun t => (1 - t) • x + t • c_in
    have hCont_γ : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = x := by
      dsimp [γ]; simp
    have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) S_in :=
      fun t ht => hConv_Sin hx.1 ht
    have hOpen_preO : IsOpen (γ ⁻¹' O) := hOpenO.preimage hCont_γ
    have h0_preO : (0 : ℝ) ∈ γ ⁻¹' O := by
      change γ 0 ∈ O; rwa [hγ0]
    obtain ⟨r_O, hr_O_pos, hBall_O⟩ := Metric.isOpen_iff.mp hOpen_preO 0 h0_preO
    have hCont_g : ContinuousOn (fun t : ℝ => cutFn (γ t)) (Set.Icc (0 : ℝ) 1) :=
      hCont_cut.comp hCont_γ.continuousOn hγ_maps
    have hη_pos : 0 < cutFn (γ 0) - δ₀ := by
      rw [hγ0]; linarith [hx.2]
    obtain ⟨r_cut, hr_cut_pos, hBall_cut⟩ :=
      Metric.continuousOn_iff.mp hCont_g 0 ⟨le_rfl, zero_le_one⟩ (cutFn (γ 0) - δ₀) hη_pos
    let t₀ : ℝ := min (1 / 2) (min (r_O / 2) (r_cut / 2))
    have ht₀_pos : 0 < t₀ :=
      lt_min (by norm_num) (lt_min (by linarith) (by linarith))
    have ht₀_le_half : t₀ ≤ 1 / 2 := min_le_left _ _
    have ht₀_le_rO : t₀ ≤ r_O / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have ht₀_le_rcut : t₀ ≤ r_cut / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have ht₀_Ioc : t₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht₀_pos, by linarith⟩
    have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht₀_pos, by linarith⟩
    let x_t : R3 := γ t₀
    have hxt_O : x_t ∈ O := by
      apply hBall_O
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      linarith
    have hxt_Oin : x_t ∈ O_in := hConv_Oin hx.1 ht₀_Ioc
    have hxt_cut : δ₀ < cutFn x_t := by
      have hdist_t : dist t₀ 0 < r_cut := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]; linarith
      have hd := hBall_cut t₀ ht₀_Icc hdist_t
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]

    let V : Set R3 := {z : R3 | (z ∈ O ∧ z ∈ O_in) ∧ δ₀ < cutFn z}
    have hOpenV : IsOpen V := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have hnhds1 : O ∩ O_in ∈ nhds z := (hOpenO.inter hOpen_Oin).mem_nhds hz.1
      have hContAt : ContinuousAt cutFn z :=
        (hCont_cut.mono hOin_sub_Sin).continuousAt (hOpen_Oin.mem_nhds hz.1.2)
      have hnhds2 : cutFn ⁻¹' Set.Ioi δ₀ ∈ nhds z :=
        hContAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hz.2)
      exact Filter.inter_mem hnhds1 hnhds2
    have hxt_V : x_t ∈ V := ⟨⟨hxt_O, hxt_Oin⟩, hxt_cut⟩

    let W : Set R3 := Θ_inv ⁻¹' V
    have hOpenW : IsOpen W := hOpenV.preimage hCont_Θinv
    have hNeW : W.Nonempty := by
      refine ⟨Θ_in x_t, ?_⟩
      change Θ_inv (Θ_in x_t) ∈ V
      rwa [hΘ_left]
    have hCovW : ∀ y ∈ W, ∃ H ∈ cells_Φ, y ∈ polyCellSet H := by
      intro y hy
      have hy_Sin : Θ_inv y ∈ S_in := hOin_sub_Sin hy.1.2
      have hy_X2 : y ∈ X₂ := by
        rw [← hΘ_right y]
        exact hMaps_Θin hy_Sin
      rw [hPart_Φ.2.2] at hy_X2
      exact hy_X2

    obtain ⟨H_hit, hH_hit_mem, y_star, hy_star_W, hy_star_int⟩ :=
      hOpenCoverHit cells_Φ W hOpenW hNeW hCovW
    obtain ⟨i, hHi_eq⟩ := hMem_getIdx hH_hit_mem
    have hy_star_int_i : y_star ∈ interior (polyCellSet (H_Φ i)) := by
      dsimp [H_Φ]; rwa [← hHi_eq]

    let z_star : R3 := Θ_inv y_star
    have hz_star_V : z_star ∈ V := hy_star_W
    have hΘ_zstar : Θ_in z_star = y_star := hΘ_right y_star

    let U_star : Set R3 := V ∩ (Θ_in ⁻¹' interior (polyCellSet (H_Φ i)))
    have hOpen_Ustar : IsOpen U_star :=
      hOpenV.inter (isOpen_interior.preimage hCont_Θin)
    have hz_Ustar : z_star ∈ U_star := by
      refine ⟨hz_star_V, ?_⟩
      change Θ_in z_star ∈ interior (polyCellSet (H_Φ i))
      rwa [hΘ_zstar]
    have hSub_Ustar : U_star ⊆ polyCellSet (H_cut i) := by
      intro z hz
      refine (hHcut_mem i z).mpr ⟨hOin_sub_Sin hz.1.1.2, interior_subset hz.2, le_of_lt hz.1.2⟩
    have hz_int_cut : z_star ∈ interior (polyCellSet (H_cut i)) :=
      interior_maximal hSub_Ustar hOpen_Ustar hz_Ustar
    have hKeep_i : H_cut i ∈ cells_col_keep := by
      refine List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      have hne_i : (interior (polyCellSet (H_cut i))).Nonempty := ⟨z_star, hz_int_cut⟩
      simp [keepFn, hne_i]
    exact ⟨z_star, hz_star_V.1.1, H_cut i, hKeep_i, interior_subset hz_int_cut⟩

  have hWcol_sub_U : W_col_keep ⊆ U_union := by
    intro x hx
    rcases lt_or_eq_of_le hx.2.2.2 with hlt | hEq
    · exact hStrict_sub_U ⟨⟨hx.1, hx.2.1, hx.2.2.1⟩, hlt⟩
    · obtain ⟨q_hi, hq_sq, hq_u0, hq_urho, hq_asc⟩ :=
        hSeam x hx.1 hx.2.1 hx.2.2.1 hEq.symm
      let p_lam : ℝ → R3 := fun lam => mkCubePt ((1 - lam) • (x 0, x 1) + lam • q_hi) (x 2)
      have hCont_plam : Continuous p_lam := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => ?_)
        fin_cases k <;> dsimp [p_lam, mkCubePt, BraidClosure.mkR3]
        · exact ((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)
        · exact ((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)
        · exact continuous_const
      have hplam_0 : p_lam 0 = x := by
        ext k; fin_cases k <;> simp [p_lam, mkCubePt, BraidClosure.mkR3]
      have hplam_U : ∀ lam ∈ Set.Ioc (0 : ℝ) 1, p_lam lam ∈ U_union := by
        intro lam hlam
        apply hStrict_sub_U
        have hlam0 : 0 ≤ lam := le_of_lt hlam.1
        have hlam1 : 0 ≤ 1 - lam := by linarith [hlam.2]
        refine ⟨⟨?_, ?_, ?_⟩, hq_asc lam hlam⟩
        · intro k
          fin_cases k
          · change |(1 - lam) * x 0 + lam * q_hi.1| ≤ 1
            have hx0 : |x 0| ≤ 1 := hx.1 0
            have hq0 : |q_hi.1| ≤ 1 := hq_sq.1
            calc |(1 - lam) * x 0 + lam * q_hi.1|
                ≤ |(1 - lam) * x 0| + |lam * q_hi.1| := abs_add_le _ _
              _ = (1 - lam) * |x 0| + lam * |q_hi.1| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hlam1, abs_of_nonneg hlam0]
              _ ≤ (1 - lam) * 1 + lam * 1 :=
                  add_le_add (mul_le_mul_of_nonneg_left hx0 hlam1)
                             (mul_le_mul_of_nonneg_left hq0 hlam0)
              _ = 1 := by ring
          · change |(1 - lam) * x 1 + lam * q_hi.2| ≤ 1
            have hx1 : |x 1| ≤ 1 := hx.1 1
            have hq1 : |q_hi.2| ≤ 1 := hq_sq.2
            calc |(1 - lam) * x 1 + lam * q_hi.2|
                ≤ |(1 - lam) * x 1| + |lam * q_hi.2| := abs_add_le _ _
              _ = (1 - lam) * |x 1| + lam * |q_hi.2| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hlam1, abs_of_nonneg hlam0]
              _ ≤ (1 - lam) * 1 + lam * 1 :=
                  add_le_add (mul_le_mul_of_nonneg_left hx1 hlam1)
                             (mul_le_mul_of_nonneg_left hq1 hlam0)
              _ = 1 := by ring
          · exact hx.1 2
        · change 0 ≤ σ * (((1 - lam) * x 0 + lam * q_hi.1) + 1 / 2)
          have hLin : σ * (((1 - lam) * x 0 + lam * q_hi.1) + 1 / 2) =
              (1 - lam) * (σ * (x 0 + 1 / 2)) + lam * (σ * (q_hi.1 + 1 / 2)) := by ring
          rw [hLin]
          nlinarith [hx.2.1, hq_u0]
        · change σ * (((1 - lam) * x 0 + lam * q_hi.1) + 1 / 2) ≤ ρ₀ / 2
          have hLin : σ * (((1 - lam) * x 0 + lam * q_hi.1) + 1 / 2) =
              (1 - lam) * (σ * (x 0 + 1 / 2)) + lam * (σ * (q_hi.1 + 1 / 2)) := by ring
          rw [hLin]
          nlinarith [hx.2.2.1, hq_urho]
      rw [← hClosedU.closure_eq, mem_closure_iff]
      intro O hOpenO hxO
      have hOpen_pre : IsOpen (p_lam ⁻¹' O) := hOpenO.preimage hCont_plam
      have h0_pre : (0 : ℝ) ∈ p_lam ⁻¹' O := by
        change p_lam 0 ∈ O; rwa [hplam_0]
      obtain ⟨r_p, hr_p_pos, hBall_p⟩ := Metric.isOpen_iff.mp hOpen_pre 0 h0_pre
      let lam₀ : ℝ := min (1 / 2) (r_p / 2)
      have hlam₀_pos : 0 < lam₀ := lt_min (by norm_num) (by linarith)
      have hlam₀_le1 : lam₀ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have hlam₀_le_rp : lam₀ ≤ r_p / 2 := min_le_right _ _
      have hp_O : p_lam lam₀ ∈ O := by
        apply hBall_p
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hlam₀_pos]
        linarith
      exact ⟨p_lam lam₀, hp_O, hplam_U lam₀ ⟨hlam₀_pos, hlam₀_le1⟩⟩

  have hPart_col : IsPolyCellPartition W_col_keep cells_col_keep :=
    ⟨hCol_ne, hCol_disj, Set.Subset.antisymm hWcol_sub_U hU_sub_Wcol⟩

  have hUnion_keep : W_keep = W_far ∪ W_col_keep := by
    ext x
    simp only [W_keep, W_far, W_col_keep, cutFn, Set.mem_union, Set.mem_ofPred_eq]
    exact and_or_left

  have hDisj_keep : Disjoint (interior W_far) (interior W_col_keep) := by
    rw [Set.disjoint_left]
    intro x hx_far hx_col
    have hfar_ge : ρ₀ / 2 ≤ σ * (x 0 + 1 / 2) := (interior_subset hx_far).2
    obtain ⟨r, hr_pos, hBall_col⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_col
    let y : R3 := x + (r / 2) • n_col
    have hy_ball : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by linarith), hn_col_norm]
      linarith
    have hy_col : y ∈ W_col_keep := interior_subset (hBall_col hy_ball)
    have hy_le : σ * (y 0 + 1 / 2) ≤ ρ₀ / 2 := hy_col.2.2.1
    have hy0 : y 0 = x 0 + (r / 2) * σ := by
      simp [y, n_col, BraidClosure.mkR3]
    have hy_u : σ * (y 0 + 1 / 2) = σ * (x 0 + 1 / 2) + r / 2 := by
      rw [hy0]
      calc σ * (x 0 + r / 2 * σ + 1 / 2)
          = σ * (x 0 + 1 / 2) + (r / 2) * (σ * σ) := by ring
        _ = σ * (x 0 + 1 / 2) + r / 2 := by rw [hσ_sq, mul_one]
    linarith

  have hCell_sub_part : ∀ {S : Set R3} {L : List PolyCell3},
      IsPolyCellPartition S L → ∀ H ∈ L, polyCellSet H ⊆ S := by
    intro S L hP H hH x hx
    rw [hP.2.2]
    exact ⟨H, hH, hx⟩

  have hPaste_part : ∀ {S₁ S₂ : Set R3} {L₁ L₂ : List PolyCell3},
      IsPolyCellPartition S₁ L₁ →
      IsPolyCellPartition S₂ L₂ →
      Disjoint (interior S₁) (interior S₂) →
      IsPolyCellPartition (S₁ ∪ S₂) (L₁ ++ L₂) := by
    intro S₁ S₂ L₁ L₂ hP₁ hP₂ hDisj
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_append.mp hH with h1 | h2
      · exact hP₁.1 H h1
      · exact hP₂.1 H h2
    · intro i j hij
      have hi_tot : i.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using i.isLt
      have hj_tot : j.val < L₁.length + L₂.length := by
        simpa only [List.length_append] using j.isLt
      change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
        (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
      by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
      · rw [List.getElem_append_left hi, List.getElem_append_left hj]
        exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        have hSub1 : interior (polyCellSet (L₁[i.val]'hi)) ⊆ interior S₁ :=
          interior_mono (hCell_sub_part hP₁ _ (List.getElem_mem _))
        have hSub2 : interior (polyCellSet (L₂[j.val - L₁.length]'(by omega))) ⊆ interior S₂ :=
          interior_mono (hCell_sub_part hP₂ _ (List.getElem_mem _))
        exact hDisj.mono hSub1 hSub2
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        have hSub1 : interior (polyCellSet (L₂[i.val - L₁.length]'(by omega))) ⊆ interior S₂ :=
          interior_mono (hCell_sub_part hP₂ _ (List.getElem_mem _))
        have hSub2 : interior (polyCellSet (L₁[j.val]'hj)) ⊆ interior S₁ :=
          interior_mono (hCell_sub_part hP₁ _ (List.getElem_mem _))
        exact hDisj.symm.mono hSub1 hSub2
      · have hi' : L₁.length ≤ i.val := Nat.le_of_not_lt hi
        have hj' : L₁.length ≤ j.val := Nat.le_of_not_lt hj
        have hi2 : i.val - L₁.length < L₂.length := by omega
        have hj2 : j.val - L₁.length < L₂.length := by omega
        rw [List.getElem_append_right hi', List.getElem_append_right hj']
        exact hP₂.2.1 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩
          (fun h => hij (Fin.ext (by have := Fin.mk.inj h; omega)))
    · ext x
      rw [hP₁.2.2, hP₂.2.2]
      simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
      exact ⟨fun h => h.elim (fun ⟨H, hH, hx⟩ => ⟨H, Or.inl hH, hx⟩)
                             (fun ⟨H, hH, hx⟩ => ⟨H, Or.inr hH, hx⟩),
             fun ⟨H, hH, hx⟩ => hH.elim (fun h1 => Or.inl ⟨H, h1, hx⟩)
                                        (fun h2 => Or.inr ⟨H, h2, hx⟩)⟩

  refine ⟨[H_far] ++ cells_col_keep, ?_⟩
  rw [hUnion_keep]
  exact hPaste_part hPart_far hPart_col hDisj_keep

