import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part87
import Submission.ConwayDiagram.SharedPL.Part89

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem core_surf_rim_band_excision_and_oriented_bdry_subedges (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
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
    (hFrameZero : ∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ →
      r₁ < r₂ →
      IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0)
    (E_Δ Λ_rim : R3 → R3)
    (S T_rim : List AnnTri3)
    (V_pin : List R3)
    (hInj_E : Set.InjOn E_Δ (closedCube3 1))
    (hDisj_rim_bdryS : Disjoint (E_Δ '' sreCubeRimSet) (annBdryCarrier S))
    (hOri_S : IsOrientedTriSurf2 S)
    (hOri_rim : IsOrientedTriSurf2 T_rim)
    (hCar_rim : annSurfCarrier T_rim = sreCubeRimSet)
    (hAff_E_rim : ∀ τ ∈ T_rim, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn E_Δ A (annTriSet τ))
    (hRim_tri_S : ∀ τ ∈ T_rim, ∃ t ∈ S, E_Δ '' annTriSet τ ⊆ annTriSet t)
    (hBij_Λ : Set.BijOn Λ_rim sreCubeRimSet (planarFrame 0 1 2))
    (hBdry_Λ :
      Λ_rim '' {x : R3 | x ∈ closedCube3 1 ∧ max (|x 0|) (|x 1|) = 1 ∧ |x 2| = 1} =
        planarFrameBdry 0 1 ∪ planarFrameBdry 0 2)
    (hAff_Λ : ∀ τ ∈ T_rim, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Λ_rim B (annTriSet τ)) :
    ∃ (S_rem : List AnnTri3) (B_S₁ B_seam_pos B_seam_neg : List (R3 × R3)),
      IsOrientedTriSurf2 S_rem ∧
      annNegTwoChi S_rem = annNegTwoChi S ∧
      annSurfCarrier S_rem ⊆ annSurfCarrier S ∧
      annSurfCarrier S = annSurfCarrier S_rem ∪ E_Δ '' sreCubeRimSet ∧
      annSurfCarrier S_rem ∩ (E_Δ '' sreCubeRimSet) =
        E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) ∧
      (annBdryEdges S_rem).Perm (B_S₁ ++ B_seam_pos ++ B_seam_neg) ∧
      B_S₁.Nodup ∧
      {z : R3 | ∃ e ∈ B_S₁, z ∈ segment ℝ e.1 e.2} = annBdryCarrier S ∧
      (∀ v ∈ annSurfVerts S, v ∈ annBdryCarrier S → ∃ e ∈ B_S₁, v = e.1 ∨ v = e.2) ∧
      (∀ e₁ ∈ B_S₁, ∀ e₂ ∈ B_S₁, e₁ ≠ e₂ →
        Disjoint (openSegment ℝ e₁.1 e₁.2) (openSegment ℝ e₂.1 e₂.2)) ∧
      (∀ e ∈ B_S₁,
        e.1 ≠ e.2 ∧
        (∀ e' ∈ B_S₁, e'.1 ∉ openSegment ℝ e.1 e.2 ∧ e'.2 ∉ openSegment ℝ e.1 e.2) ∧
        ∃ e₀ ∈ annBdryEdges S, ∃ α β : ℝ,
          0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
          e.1 = (1 - α) • e₀.1 + α • e₀.2 ∧
          e.2 = (1 - β) • e₀.1 + β • e₀.2) ∧
      (∀ τ ∈ S_rem, triCentroid τ ∉ annBdryCarrier S) ∧
      sreIsCapSeamEdges E_Δ 1 V_pin B_seam_pos ∧
      sreIsCapSeamEdges E_Δ (-1) V_pin B_seam_neg :=
by
  classical
  
  
  
  have hInner3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]

  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun a b c => by
    simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun a b c => by
    simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun a b c => by
    simp [BraidClosure.mkR3]

  have hExtR3 : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hDecTrue : ∀ {P : Prop}, P → @decide P (Classical.propDecidable P) = true :=
    fun {P} hP => @decide_eq_true P (Classical.propDecidable P) hP

  have hDecNot : ∀ {P : Prop}, ¬ P → ¬ (@decide P (Classical.propDecidable P) = true) :=
    fun {P} hnp hd => hnp ((@decide_eq_true_eq P (Classical.propDecidable P)).mp hd)

  have hMemSurfVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro K v
    dsimp only [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false]

  have hMemBdryEdges : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
    intro K e
    dsimp only [annBdryEdges]
    rw [List.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)]

  have hMemTriConv : ∀ (p₀ p₁ p₂ z : R3),
      z ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          z = w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
    intro p₀ p₁ p₂ z
    let C : Set R3 := {x : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
      w₀ + w₁ + w₂ = 1 ∧ x = w₀ • p₀ + w₁ • p₁ + w₂ • p₂}
    have hConvC : Convex ℝ C := by
      rintro x ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hus, rfl⟩
        y ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvs, rfl⟩ a b ha hb hab
      refine ⟨a * u₀ + b * v₀, a * u₁ + b * v₁, a * u₂ + b * v₂,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hSubC : ({p₀, p₁, p₂} : Set R3) ⊆ C := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    constructor
    · exact fun hz => convexHull_min hSubC hConvC hz
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
      have hp₀_mem : p₀ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
        subset_convexHull ℝ _ (Or.inl rfl)
      have hp₁_mem : p₁ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
        subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      have hp₂_mem : p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
        subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
      by_cases h12 : w₁ + w₂ = 0
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0]
        simpa using hp₀_mem
      · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have h12_ne : w₁ + w₂ ≠ 0 := ne_of_gt h12_pos
        let q : R3 := (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂
        have hq_mem : q ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          (convex_convexHull ℝ _ ) hp₁_mem hp₂_mem (div_nonneg hw₁ h12_pos.le)
            (div_nonneg hw₂ h12_pos.le) (by field_simp [h12_ne])
        have hcomb : w₀ • p₀ + (w₁ + w₂) • q ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
          (convex_convexHull ℝ _) hp₀_mem hq_mem hw₀ h12_pos.le (by linarith)
        have heq : w₀ • p₀ + (w₁ + w₂) • q = w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
          ext i
          dsimp only [q]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [h12_ne]
          ring
        rwa [← heq]

  have hDistinct3 : ∀ {p₀ p₁ p₂ : R3},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) → p₀ ≠ p₁ ∧ p₁ ≠ p₂ ∧ p₂ ≠ p₀ := by
    intro p₀ p₁ p₂ hnc
    refine ⟨?_, ?_, ?_⟩
    · intro heq; subst heq
      refine hnc ((collinear_pair ℝ p₀ p₂).subset ?_)
      intro x hx; rcases hx with rfl | rfl | rfl <;> simp
    · intro heq; subst heq
      refine hnc ((collinear_pair ℝ p₀ p₁).subset ?_)
      intro x hx; rcases hx with rfl | rfl | rfl <;> simp
    · intro heq; subst heq
      refine hnc ((collinear_pair ℝ p₂ p₁).subset ?_)
      intro x hx; rcases hx with rfl | rfl | rfl <;> simp

  have hZeroFirst : ∀ {q₀ q₁ q₂ : R3},
      ¬ Collinear ℝ ({q₀, q₁, q₂} : Set R3) →
      ∀ {c₀ c₁ c₂ : ℝ}, c₀ + c₁ + c₂ = 0 → c₀ • q₀ + c₁ • q₁ + c₂ • q₂ = 0 → c₀ = 0 := by
    intro q₀ q₁ q₂ hnc c₀ c₁ c₂ hsum hvec
    by_contra hc₀
    refine hnc ((collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr ⟨q₂, q₁ - q₂, ?_⟩)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp0 | hp1 | hp2
    · rw [hp0]
      refine ⟨-c₁ / c₀, ?_⟩
      ext i
      have hi : c₀ * q₀ i + c₁ * q₁ i + c₂ * q₂ i = 0 := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun x : R3 => x i) hvec
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hc₀]
      linear_combination hi - (q₂ i) * hsum
    · rw [hp1]; refine ⟨1, ?_⟩; simp [vadd_eq_add]
    · rw [hp2]; refine ⟨0, ?_⟩; simp [vadd_eq_add]

  have hBaryUniq : ∀ {p₀ p₁ p₂ : R3},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ {d₀ d₁ d₂ : ℝ}, d₀ + d₁ + d₂ = 0 → d₀ • p₀ + d₁ • p₁ + d₂ • p₂ = 0 →
        d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 := by
    intro p₀ p₁ p₂ hnc d₀ d₁ d₂ hsum hvec
    have hd₀ : d₀ = 0 := hZeroFirst hnc hsum hvec
    have hnc1 : ¬ Collinear ℝ ({p₁, p₂, p₀} : Set R3) := by
      intro hc
      refine hnc (hc.subset ?_)
      intro x hx; rcases hx with rfl | rfl | rfl <;> simp
    have hd₁ : d₁ = 0 := hZeroFirst hnc1 (by linarith : d₁ + d₂ + d₀ = 0) (by
      rw [show d₁ • p₁ + d₂ • p₂ + d₀ • p₀ = d₀ • p₀ + d₁ • p₁ + d₂ • p₂ by abel]
      exact hvec)
    exact ⟨hd₀, hd₁, by linarith⟩

  have hThreeDistinctPerm : ∀ {a b c x y z : R3},
      a ≠ b → b ≠ c → c ≠ a →
      a ∈ ({x, y, z} : Set R3) →
      b ∈ ({x, y, z} : Set R3) →
      c ∈ ({x, y, z} : Set R3) →
      a + b + c = x + y + z ∧ ({x, y, z} : Set R3) ⊆ {a, b, c} := by
    intro a b c x y z hab hbc hca ha hb hc
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with hbx | hby | hbz <;>
      rcases hc with hcx | hcy | hcz
    all_goals try (exfalso; exact hab hbx.symm)
    all_goals try (exfalso; exact hab hby.symm)
    all_goals try (exfalso; exact hab hbz.symm)
    all_goals try (exfalso; exact hca hcx)
    all_goals try (exfalso; exact hca hcy)
    all_goals try (exfalso; exact hca hcz)
    all_goals try (exfalso; exact hbc (hbx.trans hcx.symm))
    all_goals try (exfalso; exact hbc (hby.trans hcy.symm))
    all_goals try (exfalso; exact hbc (hbz.trans hcz.symm))
    all_goals
      subst_vars
      refine ⟨by abel, ?_⟩
      intro w hw
      rcases hw with rfl | rfl | rfl <;> simp

  
  
  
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

  let coordPlanes : R3 → List (R3 × ℝ) := fun z =>
    [(BraidClosure.mkR3 1 0 0, z 0),
     (BraidClosure.mkR3 0 1 0, z 1),
     (BraidClosure.mkR3 0 0 1, z 2)]

  have hCrossNormPos : ∀ {q₀ q₁ q₂ : R3},
      ¬ Collinear ℝ ({q₀, q₁, q₂} : Set R3) →
      0 < inner ℝ (crossR3 (q₁ - q₀) (q₂ - q₀)) (crossR3 (q₁ - q₀) (q₂ - q₀)) := by
    intro q₀ q₁ q₂ hnc
    let u := q₁ - q₀
    let v := q₂ - q₀
    let n := crossR3 u v
    have hD_eq : inner ℝ n n = (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 := by
      rw [hInner3]; ring
    have hD_nonneg : 0 ≤ inner ℝ n n := by rw [hD_eq]; positivity
    rcases lt_or_eq_of_le hD_nonneg with hpos | hzero
    · exact hpos
    · exfalso
      have hn0 : n 0 = 0 := by nlinarith [hD_eq, hzero]
      have hn1 : n 1 = 0 := by nlinarith [hD_eq, hzero]
      have hn2 : n 2 = 0 := by nlinarith [hD_eq, hzero]
      have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := by
        simpa [n, crossR3, hMkR3_0] using hn0
      have hc1 : u 2 * v 0 - u 0 * v 2 = 0 := by
        simpa [n, crossR3, hMkR3_1] using hn1
      have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := by
        simpa [n, crossR3, hMkR3_2] using hn2
      have hne01 : q₀ ≠ q₁ := (hDistinct3 hnc).1
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne01.symm
      have hU_pos : 0 < (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
        by_contra hle
        have hu0 : u 0 = 0 := by nlinarith
        have hu1 : u 1 = 0 := by nlinarith
        have hu2 : u 2 = 0 := by nlinarith
        apply hu_ne
        ext i; fin_cases i
        · exact hu0
        · exact hu1
        · exact hu2
      have hU_ne : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 ≠ 0 := ne_of_gt hU_pos
      let r : ℝ := (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) / ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2)
      refine hnc ((collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr ⟨q₀, u, ?_⟩)
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp0 | hp1 | hp2
      · rw [hp0]; exact ⟨0, by simp [vadd_eq_add]⟩
      · rw [hp1]; exact ⟨1, by simp [u, vadd_eq_add]⟩
      · rw [hp2]
        refine ⟨r, ?_⟩
        have hv0 : q₂ 0 = v 0 + q₀ 0 := by simp [v]
        have hv1 : q₂ 1 = v 1 + q₀ 1 := by simp [v]
        have hv2 : q₂ 2 = v 2 + q₀ 2 := by simp [v]
        refine hExtR3 ?_ ?_ ?_
        · simp only [r, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hv0]
          field_simp [hU_ne]
          linear_combination -(u 1) * hc2 + (u 2) * hc1
        · simp only [r, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hv1]
          field_simp [hU_ne]
          linear_combination -(u 2) * hc0 + (u 0) * hc2
        · simp only [r, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hv2]
          field_simp [hU_ne]
          linear_combination -(u 0) * hc1 + (u 1) * hc0

  have hFiveHalfspaces : ∀ {t : AnnTri3},
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      (∀ z ∈ annTriSet t, ∀ p ∈ triHalfspaces t, inner ℝ p.1 z ≤ p.2) ∧
      (∀ z : R3, (∀ p ∈ triHalfspaces t, inner ℝ p.1 z ≤ p.2) → z ∈ annTriSet t) ∧
      (∀ α₀ α₁ α₂ : ℝ, 0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 →
        ∀ p ∈ (triHalfspaces t).drop 2,
          inner ℝ p.1 (α₀ • t.1 + α₁ • t.2.1 + α₂ • t.2.2) < p.2) := by
    intro t hnc
    let q₀ := t.1
    let q₁ := t.2.1
    let q₂ := t.2.2
    let u := q₁ - q₀
    let v := q₂ - q₀
    let n := crossR3 u v
    let D := inner ℝ n n
    let w₁ := crossR3 v n
    let w₂ := crossR3 n u
    have hD_pos : 0 < D := hCrossNormPos hnc
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hnu : inner ℝ n u = 0 := by
      rw [hInner3]; dsimp only [n, crossR3]; rw [hMkR3_0, hMkR3_1, hMkR3_2]; ring
    have hnv : inner ℝ n v = 0 := by
      rw [hInner3]; dsimp only [n, crossR3]; rw [hMkR3_0, hMkR3_1, hMkR3_2]; ring
    have hw₁u : inner ℝ w₁ u = D := by
      dsimp only [D]
      rw [hInner3, hInner3]
      dsimp only [w₁, n, crossR3]
      rw [hMkR3_0, hMkR3_1, hMkR3_2, hMkR3_0, hMkR3_1, hMkR3_2]
      ring
    have hw₁v : inner ℝ w₁ v = 0 := by
      rw [hInner3]
      dsimp only [w₁, n, crossR3]
      rw [hMkR3_0, hMkR3_1, hMkR3_2, hMkR3_0, hMkR3_1, hMkR3_2]
      ring
    have hw₂u : inner ℝ w₂ u = 0 := by
      rw [hInner3]
      dsimp only [w₂, n, crossR3]
      rw [hMkR3_0, hMkR3_1, hMkR3_2, hMkR3_0, hMkR3_1, hMkR3_2]
      ring
    have hw₂v : inner ℝ w₂ v = D := by
      dsimp only [D]
      rw [hInner3, hInner3]
      dsimp only [w₂, n, crossR3]
      rw [hMkR3_0, hMkR3_1, hMkR3_2, hMkR3_0, hMkR3_1, hMkR3_2]
      ring
    have hLagrange : ∀ δ : R3,
        D • δ = (inner ℝ w₁ δ) • u + (inner ℝ w₂ δ) • v + (inner ℝ n δ) • n := by
      intro δ
      refine hExtR3 ?_ ?_ ?_ <;> {
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp only [D]
        rw [hInner3, hInner3, hInner3, hInner3]
        dsimp only [w₁, w₂, n, crossR3]
        rw [hMkR3_0, hMkR3_1, hMkR3_2, hMkR3_0, hMkR3_1, hMkR3_2, hMkR3_0, hMkR3_1, hMkR3_2]
        ring
      }
    have hCombEval : ∀ (α₀ α₁ α₂ : ℝ), α₀ + α₁ + α₂ = 1 →
        let z := α₀ • q₀ + α₁ • q₁ + α₂ • q₂
        inner ℝ n z = inner ℝ n q₀ ∧
        inner ℝ (-n) z = inner ℝ (-n) q₀ ∧
        inner ℝ (-w₁) z = inner ℝ (-w₁) q₀ - α₁ * D ∧
        inner ℝ (-w₂) z = inner ℝ (-w₂) q₀ - α₂ * D ∧
        inner ℝ (w₁ + w₂) z = inner ℝ (w₁ + w₂) q₀ + D - α₀ * D := by
      intro α₀ α₁ α₂ hsum z
      have hz_sub : z - q₀ = α₁ • u + α₂ • v := by
        ext i
        dsimp only [z, u, v]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (q₀ i) * hsum
      have hlin : ∀ a : R3, inner ℝ a z = inner ℝ a q₀ + α₁ * inner ℝ a u + α₂ * inner ℝ a v := by
        intro a
        have h1 : inner ℝ a (z - q₀) = inner ℝ a z - inner ℝ a q₀ := inner_sub_right a z q₀
        have h2 : inner ℝ a (z - q₀) = α₁ * inner ℝ a u + α₂ * inner ℝ a v := by
          rw [hz_sub, inner_add_right, inner_smul_right, inner_smul_right]
        linarith
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hlin n, hnu, hnv]; ring
      · rw [inner_neg_left, inner_neg_left, hlin n, hnu, hnv]; ring
      · rw [inner_neg_left, inner_neg_left, hlin w₁, hw₁u, hw₁v]; ring
      · rw [inner_neg_left, inner_neg_left, hlin w₂, hw₂u, hw₂v]; ring
      · rw [inner_add_left, inner_add_left, hlin w₁, hlin w₂, hw₁u, hw₁v, hw₂u, hw₂v]
        linear_combination D * hsum
    refine ⟨?_, ?_, ?_⟩
    · intro z hz p hp
      rcases (hMemTriConv q₀ q₁ q₂ z).mp hz with ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
      obtain ⟨e1, e2, e3, e4, e5⟩ := hCombEval α₀ α₁ α₂ hsum
      dsimp only [triHalfspaces] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · linarith
      · linarith
      · nlinarith
      · nlinarith
      · nlinarith
    · intro z hall
      have hp1 : inner ℝ n z ≤ inner ℝ n q₀ :=
        hall (n, inner ℝ n q₀) (by dsimp only [triHalfspaces]; exact List.mem_cons_self)
      have hp2 : inner ℝ (-n) z ≤ inner ℝ (-n) q₀ :=
        hall (-n, inner ℝ (-n) q₀) (by dsimp only [triHalfspaces]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hp3 : inner ℝ (-w₁) z ≤ inner ℝ (-w₁) q₀ :=
        hall (-w₁, inner ℝ (-w₁) q₀) (by
          dsimp only [triHalfspaces]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hp4 : inner ℝ (-w₂) z ≤ inner ℝ (-w₂) q₀ :=
        hall (-w₂, inner ℝ (-w₂) q₀) (by
          dsimp only [triHalfspaces]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hp5 : inner ℝ (w₁ + w₂) z ≤ inner ℝ (w₁ + w₂) q₀ + D :=
        hall (w₁ + w₂, inner ℝ (w₁ + w₂) q₀ + D) (by
          dsimp only [triHalfspaces]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      rw [inner_neg_left, inner_neg_left] at hp2 hp3 hp4
      rw [inner_add_left, inner_add_left] at hp5
      let δ := z - q₀
      have hnδ : inner ℝ n δ = 0 := by
        rw [inner_sub_right]; linarith
      have hw₁δ : 0 ≤ inner ℝ w₁ δ := by
        rw [inner_sub_right]; linarith
      have hw₂δ : 0 ≤ inner ℝ w₂ δ := by
        rw [inner_sub_right]; linarith
      have hw12δ : inner ℝ w₁ δ + inner ℝ w₂ δ ≤ D := by
        rw [inner_sub_right, inner_sub_right]; linarith
      let α₁ := inner ℝ w₁ δ / D
      let α₂ := inner ℝ w₂ δ / D
      let α₀ := 1 - α₁ - α₂
      have hα₁ : 0 ≤ α₁ := div_nonneg hw₁δ hD_pos.le
      have hα₂ : 0 ≤ α₂ := div_nonneg hw₂δ hD_pos.le
      have hα12 : α₁ + α₂ ≤ 1 := by
        dsimp only [α₁, α₂]
        rw [← add_div, div_le_one hD_pos]
        exact hw12δ
      have hα₀ : 0 ≤ α₀ := by dsimp [α₀]; linarith
      refine (hMemTriConv q₀ q₁ q₂ z).mpr ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, by dsimp [α₀]; ring, ?_⟩
      have hL := hLagrange δ
      rw [hnδ, zero_smul, add_zero] at hL
      ext i
      have hLi : D * (z i - q₀ i) = inner ℝ w₁ δ * (q₁ i - q₀ i) + inner ℝ w₂ δ * (q₂ i - q₀ i) := by
        simpa [δ, u, v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          congrArg (fun x : R3 => x i) hL
      dsimp only [α₀, α₁, α₂]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hD_ne]
      linarith
    · intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum p hp
      obtain ⟨_, _, e3, e4, e5⟩ := hCombEval α₀ α₁ α₂ hsum
      dsimp only [triHalfspaces, List.drop] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · nlinarith
      · nlinarith
      · nlinarith

  have hCentroidProp : ∀ (σ : AnnTri3) (p : R3 × ℝ),
      ((∀ y ∈ annTriSet σ, inner ℝ p.1 y ≤ p.2) ∨
       (∀ y ∈ annTriSet σ, p.2 ≤ inner ℝ p.1 y)) →
      inner ℝ p.1 (triCentroid σ) ≤ p.2 →
      ∀ y ∈ annTriSet σ, inner ℝ p.1 y ≤ p.2 := by
    intro σ p hsign hcent
    rcases hsign with hle | hge
    · exact hle
    · intro y hy
      have h0 : p.2 ≤ inner ℝ p.1 σ.1 := hge σ.1 (subset_convexHull ℝ _ (Or.inl rfl))
      have h1 : p.2 ≤ inner ℝ p.1 σ.2.1 := hge σ.2.1 (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
      have h2 : p.2 ≤ inner ℝ p.1 σ.2.2 := hge σ.2.2 (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
      have hc : inner ℝ p.1 (triCentroid σ) =
          (1 / 3 : ℝ) * (inner ℝ p.1 σ.1 + inner ℝ p.1 σ.2.1 + inner ℝ p.1 σ.2.2) := by
        dsimp only [triCentroid]
        rw [inner_smul_right, inner_add_right, inner_add_right]
      have eq0 : inner ℝ p.1 σ.1 = p.2 := by linarith
      have eq1 : inner ℝ p.1 σ.2.1 = p.2 := by linarith
      have eq2 : inner ℝ p.1 σ.2.2 = p.2 := by linarith
      rcases (hMemTriConv σ.1 σ.2.1 σ.2.2 y).mp hy with ⟨w₀, w₁, w₂, _, _, _, hsum, rfl⟩
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        eq0, eq1, eq2]
      have heq_p2 : w₀ * p.2 + w₁ * p.2 + w₂ * p.2 = p.2 := by linear_combination p.2 * hsum
      exact heq_p2.le

  have hParallelNormal : ∀ {n_t u_h v_h d : R3},
      0 < inner ℝ n_t n_t →
      inner ℝ n_t u_h = 0 →
      inner ℝ n_t v_h = 0 →
      inner ℝ n_t d = 0 →
      inner ℝ (crossR3 u_h v_h) d = 0 := by
    intro n_t u_h v_h d hDt hu hv hd
    let n_h := crossR3 u_h v_h
    have hDt_ne : inner ℝ n_t n_t ≠ 0 := ne_of_gt hDt
    have hCrossZero : crossR3 n_t n_h = 0 := by
      have hu' : n_t 0 * u_h 0 + n_t 1 * u_h 1 + n_t 2 * u_h 2 = 0 := by rwa [← hInner3]
      have hv' : n_t 0 * v_h 0 + n_t 1 * v_h 1 + n_t 2 * v_h 2 = 0 := by rwa [← hInner3]
      refine hExtR3 ?_ ?_ ?_
      · dsimp only [n_h, crossR3]
        rw [hMkR3_0, hMkR3_1, hMkR3_2, PiLp.zero_apply]
        linear_combination (u_h 0) * hv' - (v_h 0) * hu'
      · dsimp only [n_h, crossR3]
        rw [hMkR3_1, hMkR3_2, hMkR3_0, PiLp.zero_apply]
        linear_combination (u_h 1) * hv' - (v_h 1) * hu'
      · dsimp only [n_h, crossR3]
        rw [hMkR3_2, hMkR3_0, hMkR3_1, PiLp.zero_apply]
        linear_combination (u_h 2) * hv' - (v_h 2) * hu'
    have hBaccab0 : (inner ℝ n_t n_t) * n_h 0 = (inner ℝ n_t n_h) * n_t 0 := by
      have hci : (crossR3 n_t (crossR3 n_t n_h)) 0 = 0 := by
        rw [hCrossZero]; dsimp only [crossR3]; rw [hMkR3_0]; simp
      rw [hInner3, hInner3]
      dsimp only [crossR3] at hci
      rw [hMkR3_0, hMkR3_1, hMkR3_2] at hci
      linear_combination -hci
    have hBaccab1 : (inner ℝ n_t n_t) * n_h 1 = (inner ℝ n_t n_h) * n_t 1 := by
      have hci : (crossR3 n_t (crossR3 n_t n_h)) 1 = 0 := by
        rw [hCrossZero]; dsimp only [crossR3]; rw [hMkR3_1]; simp
      rw [hInner3, hInner3]
      dsimp only [crossR3] at hci
      rw [hMkR3_1, hMkR3_2, hMkR3_0] at hci
      linear_combination -hci
    have hBaccab2 : (inner ℝ n_t n_t) * n_h 2 = (inner ℝ n_t n_h) * n_t 2 := by
      have hci : (crossR3 n_t (crossR3 n_t n_h)) 2 = 0 := by
        rw [hCrossZero]; dsimp only [crossR3]; rw [hMkR3_2]; simp
      rw [hInner3, hInner3]
      dsimp only [crossR3] at hci
      rw [hMkR3_2, hMkR3_0, hMkR3_1] at hci
      linear_combination -hci
    have hScale : inner ℝ n_t n_t * inner ℝ n_h d = inner ℝ n_t n_h * inner ℝ n_t d := by
      rw [hInner3 n_h d, hInner3 n_t d]
      linear_combination (d 0) * hBaccab0 + (d 1) * hBaccab1 + (d 2) * hBaccab2
    rw [hd, mul_zero] at hScale
    exact (mul_eq_zero.mp hScale).resolve_left hDt_ne

  have hClosed_Car : ∀ K : List AnnTri3, IsClosed (annSurfCarrier K) := by
    intro K
    suffices hComp : IsCompact (annSurfCarrier K) from hComp.isClosed
    induction K with
    | nil =>
      have hEmpty : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
      rw [hEmpty]; exact isCompact_empty
    | cons t ts ih =>
      have hCons : annSurfCarrier (t :: ts) = annTriSet t ∪ annSurfCarrier ts := by
        ext y; simp [annSurfCarrier]
      rw [hCons]
      have hFin : ({t.1, t.2.1, t.2.2} : Set R3).Finite := by simp
      exact (hFin.isCompact_convexHull (𝕜 := ℝ)).union ih

  
  
  
  have hSinglePlaneCut : ∀ (w : R3) (b : ℝ) (M : List AnnTri3),
      (∀ v ∈ annSurfVerts M, v ∈ annSurfVerts (cutSurfByPlane w b M)) ∧
      (∀ e ∈ annBdryEdges (cutSurfByPlane w b M),
        ∃ d ∈ annBdryEdges M, ∃ α β : ℝ,
          0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
          e.1 = (1 - α) • d.1 + α • d.2 ∧
          e.2 = (1 - β) • d.1 + β • d.2) := by
    intro w b M
    let h : R3 → ℝ := fun x => inner ℝ w x - b
    have hEdgeRootFormula : ∀ {p q : R3}, h p * h q < 0 →
        let θ := -(h p) / (h q - h p)
        0 < θ ∧ θ < 1 ∧ edgeRoot w b p q = (1 - θ) • p + θ • q := by
      intro p q hpq
      dsimp only
      let θ := -(h p) / (h q - h p)
      have hbounds : 0 < θ ∧ θ < 1 ∧ h q - h p ≠ 0 ∧ h p - h q ≠ 0 := by
        rcases mul_neg_iff.mp hpq with ⟨hp_pos, hq_neg⟩ | ⟨hp_neg, hq_pos⟩
        · have hd_neg : h q - h p < 0 := by linarith
          have hθ_pos : 0 < θ := div_pos_of_neg_of_neg (by linarith) hd_neg
          have h1θ_pos : 0 < 1 - θ := by
            have heq : 1 - θ = h q / (h q - h p) := by
              dsimp only [θ]; field_simp [ne_of_lt hd_neg]; ring
            rw [heq]; exact div_pos_of_neg_of_neg hq_neg hd_neg
          exact ⟨hθ_pos, by linarith, ne_of_lt hd_neg, by linarith⟩
        · have hd_pos : 0 < h q - h p := by linarith
          have hθ_pos : 0 < θ := div_pos (by linarith) hd_pos
          have h1θ_pos : 0 < 1 - θ := by
            have heq : 1 - θ = h q / (h q - h p) := by
              dsimp only [θ]; field_simp [ne_of_gt hd_pos]; ring
            rw [heq]; exact div_pos hq_pos hd_pos
          exact ⟨hθ_pos, by linarith, ne_of_gt hd_pos, by linarith⟩
      rcases hbounds with ⟨hθ0, hθ1, hne1, hne2⟩
      refine ⟨hθ0, hθ1, ?_⟩
      dsimp only [edgeRoot]
      split_ifs
      · rfl
      · dsimp only [h] at hne1 hne2
        ext i
        dsimp only [θ, h]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hne1, hne2]
        ring
    have hEdgeRootSymm : ∀ {p q : R3}, h p * h q < 0 → edgeRoot w b p q = edgeRoot w b q p := by
      intro p q hpq
      have hqp : h q * h p < 0 := by linarith [mul_comm (h p) (h q)]
      obtain ⟨_, _, eq1⟩ := hEdgeRootFormula hpq
      obtain ⟨_, _, eq2⟩ := hEdgeRootFormula hqp
      have hne1 : h q - h p ≠ 0 := by
        intro hz; rw [sub_eq_zero.mp hz] at hpq; nlinarith [sq_nonneg (h p)]
      have hne2 : h p - h q ≠ 0 := by
        intro hz; exact hne1 (by linarith)
      rw [eq1, eq2]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hne1, hne2]
      ring
    let cutEdge : R3 × R3 → List (R3 × R3) := fun d =>
      if @decide (h d.1 * h d.2 < 0) (Classical.propDecidable _) then
        [(d.1, edgeRoot w b d.1 d.2), (edgeRoot w b d.1 d.2, d.2)]
      else
        [d]
    have hCutEdgeParam : ∀ (d : R3 × R3), ∀ e ∈ cutEdge d,
        ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
          e.1 = (1 - α) • d.1 + α • d.2 ∧ e.2 = (1 - β) • d.1 + β • d.2 := by
      intro d e he
      dsimp only [cutEdge] at he
      by_cases hneg : h d.1 * h d.2 < 0
      · rw [ite_eq_left (hDecTrue hneg)] at he
        obtain ⟨hθ0, hθ1, hM⟩ := hEdgeRootFormula hneg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨0, -(h d.1) / (h d.2 - h d.1), le_rfl, hθ0, hθ1.le, by simp, hM⟩
        · exact ⟨-(h d.1) / (h d.2 - h d.1), 1, hθ0.le, hθ1, le_rfl, hM, by simp⟩
      · rw [ite_eq_right (hDecNot hneg)] at he
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨0, 1, le_rfl, zero_lt_one, le_rfl, by simp, by simp⟩
    have hCutEdgeSwap : ∀ (d : R3 × R3), ∀ e ∈ cutEdge d,
        (e.2, e.1) ∈ cutEdge (d.2, d.1) := by
      intro d e he
      dsimp only [cutEdge] at he ⊢
      by_cases hneg : h d.1 * h d.2 < 0
      · have hneg' : h d.2 * h d.1 < 0 := by linarith [mul_comm (h d.1) (h d.2)]
        rw [ite_eq_left (hDecTrue hneg)] at he
        rw [ite_eq_left (hDecTrue hneg'), hEdgeRootSymm hneg']
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have hneg' : ¬ (h d.2 * h d.1 < 0) := by
          intro hc; exact hneg (by linarith [mul_comm (h d.1) (h d.2)])
        rw [ite_eq_right (hDecNot hneg)] at he
        rw [ite_eq_right (hDecNot hneg')]
        simp only [List.mem_singleton] at he ⊢
        subst he; rfl
    have hVertexHitHelper : ∀ (a b_v c : R3),
        ¬ ((0 ≤ h a ∧ 0 ≤ h b_v ∧ 0 ≤ h c) ∨ (h a ≤ 0 ∧ h b_v ≤ 0 ∧ h c ≤ 0)) →
        h a = 0 →
        let r := edgeRoot w b b_v c
        let L := ([(a, b_v, r), (a, r, c)] : List AnnTri3)
        let eds := ([(a, b_v), (b_v, c), (c, a)] : List (R3 × R3))
        (∀ v ∈ ([a, b_v, c] : List R3), ∃ t' ∈ L, v = t'.1 ∨ v = t'.2.1 ∨ v = t'.2.2) ∧
        (∀ d ∈ eds, ∀ e ∈ cutEdge d, e ∈ annDirEdges L) ∧
        (∀ e ∈ annDirEdges L, (e.2, e.1) ∈ annDirEdges L ∨ ∃ d ∈ eds, e ∈ cutEdge d) := by
      intro a b_v c hnotB1 ha0 r L eds
      have hbc_neg : h b_v * h c < 0 := by
        by_contra hge
        have hge' : 0 ≤ h b_v * h c := not_lt.mp hge
        rcases le_total 0 (h b_v) with hb0 | hb0
        · rcases le_total 0 (h c) with hc0 | hc0
          · exact hnotB1 (Or.inl ⟨by linarith, hb0, hc0⟩)
          · have hbc0 : h b_v * h c = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hb0 hc0) hge'
            rcases mul_eq_zero.mp hbc0 with hb_z | hc_z
            · exact hnotB1 (Or.inr ⟨by linarith, by linarith, hc0⟩)
            · exact hnotB1 (Or.inl ⟨by linarith, hb0, by linarith⟩)
        · rcases le_total (h c) 0 with hc0 | hc0
          · exact hnotB1 (Or.inr ⟨by linarith, hb0, hc0⟩)
          · have hbc0 : h b_v * h c = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg hb0 hc0) hge'
            rcases mul_eq_zero.mp hbc0 with hb_z | hc_z
            · exact hnotB1 (Or.inl ⟨by linarith, by linarith, hc0⟩)
            · exact hnotB1 (Or.inr ⟨by linarith, hb0, by linarith⟩)
      have hab_nneg : ¬ (h a * h b_v < 0) := by rw [ha0, zero_mul]; exact lt_irrefl 0
      have hca_nneg : ¬ (h c * h a < 0) := by rw [ha0, mul_zero]; exact lt_irrefl 0
      have hce_ab : cutEdge (a, b_v) = [(a, b_v)] := by
        dsimp only [cutEdge]; rw [ite_eq_right (hDecNot hab_nneg)]
      have hce_bc : cutEdge (b_v, c) = [(b_v, r), (r, c)] := by
        dsimp only [cutEdge, r]; rw [ite_eq_left (hDecTrue hbc_neg)]
      have hce_ca : cutEdge (c, a) = [(c, a)] := by
        dsimp only [cutEdge]; rw [ite_eq_right (hDecNot hca_nneg)]
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with hva | hvb | hvc
        · rw [hva]; exact ⟨(a, b_v, r), by simp [L], Or.inl rfl⟩
        · rw [hvb]; exact ⟨(a, b_v, r), by simp [L], Or.inr (Or.inl rfl)⟩
        · rw [hvc]; exact ⟨(a, r, c), by simp [L], Or.inr (Or.inr rfl)⟩
      · intro d hd e he
        simp only [eds, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · rw [hce_ab] at he; simp only [List.mem_singleton] at he; subst he; simp [L, annDirEdges]
        · rw [hce_bc] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> simp [L, annDirEdges]
        · rw [hce_ca] at he; simp only [List.mem_singleton] at he; subst he; simp [L, annDirEdges]
      · intro e he
        dsimp only [L, annDirEdges] at he
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact Or.inr ⟨(a, b_v), by simp [eds], by rw [hce_ab]; simp⟩
        · exact Or.inr ⟨(b_v, c), by simp [eds], by rw [hce_bc]; simp⟩
        · exact Or.inl (by simp [L, annDirEdges])
        · exact Or.inl (by simp [L, annDirEdges])
        · exact Or.inr ⟨(b_v, c), by simp [eds], by rw [hce_bc]; simp⟩
        · exact Or.inr ⟨(c, a), by simp [eds], by rw [hce_ca]; simp⟩
    have hOneVsTwoHelper : ∀ (a b_v c : R3),
        h a * h b_v < 0 → h a * h c < 0 →
        let M₁ := edgeRoot w b a b_v
        let M₂ := edgeRoot w b a c
        let L := ([(a, M₁, M₂), (M₁, b_v, c), (M₁, c, M₂)] : List AnnTri3)
        let eds := ([(a, b_v), (b_v, c), (c, a)] : List (R3 × R3))
        (∀ v ∈ ([a, b_v, c] : List R3), ∃ t' ∈ L, v = t'.1 ∨ v = t'.2.1 ∨ v = t'.2.2) ∧
        (∀ d ∈ eds, ∀ e ∈ cutEdge d, e ∈ annDirEdges L) ∧
        (∀ e ∈ annDirEdges L, (e.2, e.1) ∈ annDirEdges L ∨ ∃ d ∈ eds, e ∈ cutEdge d) := by
      intro a b_v c hab hac M₁ M₂ L eds
      have hbc_nneg : ¬ (h b_v * h c < 0) := by
        intro hbc
        have hprod : 0 < (h a * h b_v) * (h a * h c) := mul_pos_of_neg_of_neg hab hac
        have hsq : 0 ≤ (h a) ^ 2 := sq_nonneg (h a)
        nlinarith
      have hca : h c * h a < 0 := by linarith [mul_comm (h a) (h c)]
      have hM₂_symm : edgeRoot w b c a = M₂ := hEdgeRootSymm hca
      have hce_ab : cutEdge (a, b_v) = [(a, M₁), (M₁, b_v)] := by
        dsimp only [cutEdge, M₁]; rw [ite_eq_left (hDecTrue hab)]
      have hce_bc : cutEdge (b_v, c) = [(b_v, c)] := by
        dsimp only [cutEdge]; rw [ite_eq_right (hDecNot hbc_nneg)]
      have hce_ca : cutEdge (c, a) = [(c, M₂), (M₂, a)] := by
        dsimp only [cutEdge]; rw [ite_eq_left (hDecTrue hca), hM₂_symm]
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with hva | hvb | hvc
        · rw [hva]; exact ⟨(a, M₁, M₂), by simp [L], Or.inl rfl⟩
        · rw [hvb]; exact ⟨(M₁, b_v, c), by simp [L], Or.inr (Or.inl rfl)⟩
        · rw [hvc]; exact ⟨(M₁, b_v, c), by simp [L], Or.inr (Or.inr rfl)⟩
      · intro d hd e he
        simp only [eds, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · rw [hce_ab] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> simp [L, annDirEdges]
        · rw [hce_bc] at he; simp only [List.mem_singleton] at he; subst he; simp [L, annDirEdges]
        · rw [hce_ca] at he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> simp [L, annDirEdges]
      · intro e he
        dsimp only [L, annDirEdges] at he
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact Or.inr ⟨(a, b_v), by simp [eds], by rw [hce_ab]; simp⟩
        · exact Or.inl (by simp [L, annDirEdges])
        · exact Or.inr ⟨(c, a), by simp [eds], by rw [hce_ca]; simp⟩
        · exact Or.inr ⟨(a, b_v), by simp [eds], by rw [hce_ab]; simp⟩
        · exact Or.inr ⟨(b_v, c), by simp [eds], by rw [hce_bc]; simp⟩
        · exact Or.inl (by simp [L, annDirEdges])
        · exact Or.inl (by simp [L, annDirEdges])
        · exact Or.inr ⟨(c, a), by simp [eds], by rw [hce_ca]; simp⟩
        · exact Or.inl (by simp [L, annDirEdges])
    have hTriBranches : ∀ t : AnnTri3,
        let L := cutTriByPlane w b t
        let eds := ([(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] : List (R3 × R3))
        (∀ v ∈ ([t.1, t.2.1, t.2.2] : List R3), ∃ t' ∈ L, v = t'.1 ∨ v = t'.2.1 ∨ v = t'.2.2) ∧
        (∀ d ∈ eds, ∀ e ∈ cutEdge d, e ∈ annDirEdges L) ∧
        (∀ e ∈ annDirEdges L, (e.2, e.1) ∈ annDirEdges L ∨ ∃ d ∈ eds, e ∈ cutEdge d) := by
      rintro ⟨p₀, p₁, p₂⟩
      dsimp only [cutTriByPlane]
      by_cases hB1 : (0 ≤ h p₀ ∧ 0 ≤ h p₁ ∧ 0 ≤ h p₂) ∨ (h p₀ ≤ 0 ∧ h p₁ ≤ 0 ∧ h p₂ ≤ 0)
      · rw [ite_eq_left (hDecTrue hB1)]
        have hn01 : ¬ (h p₀ * h p₁ < 0) := by
          rcases hB1 with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;> nlinarith
        have hn12 : ¬ (h p₁ * h p₂ < 0) := by
          rcases hB1 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> nlinarith
        have hn20 : ¬ (h p₂ * h p₀ < 0) := by
          rcases hB1 with ⟨h0, _, h2⟩ | ⟨h0, _, h2⟩ <;> nlinarith
        have hce01 : cutEdge (p₀, p₁) = [(p₀, p₁)] := by
          dsimp only [cutEdge]; rw [ite_eq_right (hDecNot hn01)]
        have hce12 : cutEdge (p₁, p₂) = [(p₁, p₂)] := by
          dsimp only [cutEdge]; rw [ite_eq_right (hDecNot hn12)]
        have hce20 : cutEdge (p₂, p₀) = [(p₂, p₀)] := by
          dsimp only [cutEdge]; rw [ite_eq_right (hDecNot hn20)]
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          exact ⟨(p₀, p₁, p₂), by simp, hv⟩
        · intro d hd e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl
          · rw [hce01] at he; simp only [List.mem_singleton] at he; subst he; simp [annDirEdges]
          · rw [hce12] at he; simp only [List.mem_singleton] at he; subst he; simp [annDirEdges]
          · rw [hce20] at he; simp only [List.mem_singleton] at he; subst he; simp [annDirEdges]
        · intro e he
          dsimp only [annDirEdges] at he
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact Or.inr ⟨(p₀, p₁), by simp, by rw [hce01]; simp⟩
          · exact Or.inr ⟨(p₁, p₂), by simp, by rw [hce12]; simp⟩
          · exact Or.inr ⟨(p₂, p₀), by simp, by rw [hce20]; simp⟩
      · rw [ite_eq_right (hDecNot hB1)]
        by_cases hp0 : h p₀ = 0
        · rw [ite_eq_left (hDecTrue hp0)]
          exact hVertexHitHelper p₀ p₁ p₂ hB1 hp0
        · rw [ite_eq_right (hDecNot hp0)]
          by_cases hp1 : h p₁ = 0
          · rw [ite_eq_left (hDecTrue hp1)]
            have hB1' : ¬ ((0 ≤ h p₁ ∧ 0 ≤ h p₂ ∧ 0 ≤ h p₀) ∨ (h p₁ ≤ 0 ∧ h p₂ ≤ 0 ∧ h p₀ ≤ 0)) := by
              rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
              · exact hB1 (Or.inl ⟨c, a, b⟩)
              · exact hB1 (Or.inr ⟨c, a, b⟩)
            obtain ⟨hv, hfwd, hbwd⟩ := hVertexHitHelper p₁ p₂ p₀ hB1' hp1
            refine ⟨?_, ?_, ?_⟩
            · intro v hv_mem
              apply hv v
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem ⊢
              rcases hv_mem with rfl | rfl | rfl <;> simp
            · intro d hd e he
              apply hfwd d _ e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
              rcases hd with rfl | rfl | rfl <;> simp
            · intro e he
              rcases hbwd e he with hrev | ⟨d, hd, hed⟩
              · exact Or.inl hrev
              · refine Or.inr ⟨d, ?_, hed⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
                rcases hd with rfl | rfl | rfl <;> simp
          · rw [ite_eq_right (hDecNot hp1)]
            by_cases hp2 : h p₂ = 0
            · rw [ite_eq_left (hDecTrue hp2)]
              have hB1' : ¬ ((0 ≤ h p₂ ∧ 0 ≤ h p₀ ∧ 0 ≤ h p₁) ∨ (h p₂ ≤ 0 ∧ h p₀ ≤ 0 ∧ h p₁ ≤ 0)) := by
                rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
                · exact hB1 (Or.inl ⟨b, c, a⟩)
                · exact hB1 (Or.inr ⟨b, c, a⟩)
              obtain ⟨hv, hfwd, hbwd⟩ := hVertexHitHelper p₂ p₀ p₁ hB1' hp2
              refine ⟨?_, ?_, ?_⟩
              · intro v hv_mem
                apply hv v
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem ⊢
                rcases hv_mem with rfl | rfl | rfl <;> simp
              · intro d hd e he
                apply hfwd d _ e he
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
                rcases hd with rfl | rfl | rfl <;> simp
              · intro e he
                rcases hbwd e he with hrev | ⟨d, hd, hed⟩
                · exact Or.inl hrev
                · refine Or.inr ⟨d, ?_, hed⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
                  rcases hd with rfl | rfl | rfl <;> simp
            · rw [ite_eq_right (hDecNot hp2)]
              by_cases hB5 : h p₀ * h p₁ < 0 ∧ h p₀ * h p₂ < 0
              · rw [ite_eq_left (hDecTrue hB5)]
                exact hOneVsTwoHelper p₀ p₁ p₂ hB5.1 hB5.2
              · rw [ite_eq_right (hDecNot hB5)]
                by_cases hB6 : h p₁ * h p₂ < 0 ∧ h p₁ * h p₀ < 0
                · rw [ite_eq_left (hDecTrue hB6)]
                  obtain ⟨hv, hfwd, hbwd⟩ := hOneVsTwoHelper p₁ p₂ p₀ hB6.1 hB6.2
                  refine ⟨?_, ?_, ?_⟩
                  · intro v hv_mem
                    apply hv v
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem ⊢
                    rcases hv_mem with rfl | rfl | rfl <;> simp
                  · intro d hd e he
                    apply hfwd d _ e he
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
                    rcases hd with rfl | rfl | rfl <;> simp
                  · intro e he
                    rcases hbwd e he with hrev | ⟨d, hd, hed⟩
                    · exact Or.inl hrev
                    · refine Or.inr ⟨d, ?_, hed⟩
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
                      rcases hd with rfl | rfl | rfl <;> simp
                · rw [ite_eq_right (hDecNot hB6)]
                  have hB7 : h p₂ * h p₀ < 0 ∧ h p₂ * h p₁ < 0 := by
                    rcases lt_or_gt_of_ne hp0 with s0 | s0 <;>
                      rcases lt_or_gt_of_ne hp1 with s1 | s1 <;>
                      rcases lt_or_gt_of_ne hp2 with s2 | s2
                    · exfalso; exact hB1 (Or.inr ⟨s0.le, s1.le, s2.le⟩)
                    · exact ⟨mul_neg_of_pos_of_neg s2 s0, mul_neg_of_pos_of_neg s2 s1⟩
                    · exfalso; exact hB6 ⟨mul_neg_of_pos_of_neg s1 s2, mul_neg_of_pos_of_neg s1 s0⟩
                    · exfalso; exact hB5 ⟨mul_neg_of_neg_of_pos s0 s1, mul_neg_of_neg_of_pos s0 s2⟩
                    · exfalso; exact hB5 ⟨mul_neg_of_pos_of_neg s0 s1, mul_neg_of_pos_of_neg s0 s2⟩
                    · exfalso; exact hB6 ⟨mul_neg_of_neg_of_pos s1 s2, mul_neg_of_neg_of_pos s1 s0⟩
                    · exact ⟨mul_neg_of_neg_of_pos s2 s0, mul_neg_of_neg_of_pos s2 s1⟩
                    · exfalso; exact hB1 (Or.inl ⟨s0.le, s1.le, s2.le⟩)
                  obtain ⟨hv, hfwd, hbwd⟩ := hOneVsTwoHelper p₂ p₀ p₁ hB7.1 hB7.2
                  refine ⟨?_, ?_, ?_⟩
                  · intro v hv_mem
                    apply hv v
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_mem ⊢
                    rcases hv_mem with rfl | rfl | rfl <;> simp
                  · intro d hd e he
                    apply hfwd d _ e he
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
                    rcases hd with rfl | rfl | rfl <;> simp
                  · intro e he
                    rcases hbwd e he with hrev | ⟨d, hd, hed⟩
                    · exact Or.inl hrev
                    · refine Or.inr ⟨d, ?_, hed⟩
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
                      rcases hd with rfl | rfl | rfl <;> simp
    have hDirFlat : ∀ (M₀ : List AnnTri3) (e : R3 × R3),
        e ∈ annDirEdges (cutSurfByPlane w b M₀) ↔
          ∃ t ∈ M₀, e ∈ annDirEdges (cutTriByPlane w b t) := by
      intro M₀ e
      dsimp only [cutSurfByPlane, annDirEdges]
      simp only [List.mem_flatMap]
      constructor
      · rintro ⟨t', ⟨t, ht, ht'⟩, het'⟩; exact ⟨t, ht, t', ht', het'⟩
      · rintro ⟨t, ht, t', ht', het'⟩; exact ⟨t', ⟨t, ht, ht'⟩, het'⟩
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [hMemSurfVerts] at hv ⊢
      rcases hv with ⟨t, ht, hvt⟩
      have hv_list : v ∈ ([t.1, t.2.1, t.2.2] : List R3) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hvt
      obtain ⟨t', ht', hvt'⟩ := (hTriBranches t).1 v hv_list
      exact ⟨t', List.mem_flatMap.mpr ⟨t, ht, ht'⟩, hvt'⟩
    · intro e he
      rw [hMemBdryEdges] at he
      rcases he with ⟨he_dir, hrev_ndir⟩
      rw [hDirFlat] at he_dir
      rcases he_dir with ⟨t₁, ht₁, he_t₁⟩
      have hrev_nt₁ : (e.2, e.1) ∉ annDirEdges (cutTriByPlane w b t₁) := fun hrev =>
        hrev_ndir ((hDirFlat M (e.2, e.1)).mpr ⟨t₁, ht₁, hrev⟩)
      rcases (hTriBranches t₁).2.2 e he_t₁ with hrev | ⟨d, hd_t₁, hed⟩
      · exact absurd hrev hrev_nt₁
      · have hd_dir : d ∈ annDirEdges M :=
          List.mem_flatMap.mpr ⟨t₁, ht₁, hd_t₁⟩
        have hd_nrev : (d.2, d.1) ∉ annDirEdges M := by
          intro hd_rev
          rcases List.mem_flatMap.mp hd_rev with ⟨t₂, ht₂, hd_t₂⟩
          have he_swap : (e.2, e.1) ∈ cutEdge (d.2, d.1) := hCutEdgeSwap d e hed
          have he_rev_t₂ : (e.2, e.1) ∈ annDirEdges (cutTriByPlane w b t₂) :=
            (hTriBranches t₂).2.1 (d.2, d.1) hd_t₂ (e.2, e.1) he_swap
          exact hrev_ndir ((hDirFlat M (e.2, e.1)).mpr ⟨t₂, ht₂, he_rev_t₂⟩)
        obtain ⟨α, β, hα0, hαβ, hβ1, he1, he2⟩ := hCutEdgeParam d e hed
        exact ⟨d, (hMemBdryEdges M d).mpr ⟨hd_dir, hd_nrev⟩, α, β, hα0, hαβ, hβ1, he1, he2⟩

  have hPlanesCut : ∀ (planes : List (R3 × ℝ)) (M : List AnnTri3),
      (∀ v ∈ annSurfVerts M, v ∈ annSurfVerts (cutSurfByPlanes planes M)) ∧
      (∀ e ∈ annBdryEdges (cutSurfByPlanes planes M),
        ∃ e₀ ∈ annBdryEdges M, ∃ α β : ℝ,
          0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
          e.1 = (1 - α) • e₀.1 + α • e₀.2 ∧
          e.2 = (1 - β) • e₀.1 + β • e₀.2) := by
    intro planes
    induction planes with
    | nil =>
      intro M
      dsimp only [cutSurfByPlanes, List.foldl_nil]
      refine ⟨fun _ hv => hv, fun e he => ⟨e, he, 0, 1, le_rfl, zero_lt_one, le_rfl, by simp, by simp⟩⟩
    | cons p ps ih =>
      intro M
      dsimp only [cutSurfByPlanes, List.foldl_cons]
      let M₁ := cutSurfByPlane p.1 p.2 M
      obtain ⟨hV1, hB1⟩ := hSinglePlaneCut p.1 p.2 M
      obtain ⟨hV2, hB2⟩ := ih M₁
      refine ⟨fun v hv => hV2 v (hV1 v hv), ?_⟩
      intro e he
      obtain ⟨e₁, he₁, α₂, β₂, hα₂0, hα₂β₂, hβ₂1, he1_eq, he2_eq⟩ := hB2 e he
      obtain ⟨e₀, he₀, α₁, β₁, hα₁0, hα₁β₁, hβ₁1, hd1_eq, hd2_eq⟩ := hB1 e₁ he₁
      let α' := α₁ + α₂ * (β₁ - α₁)
      let β' := α₁ + β₂ * (β₁ - α₁)
      have hdiff1 : 0 < β₁ - α₁ := by linarith
      have hdiff2 : 0 < β₂ - α₂ := by linarith
      refine ⟨e₀, he₀, α', β', by positivity, ?_, ?_, ?_, ?_⟩
      · dsimp only [α', β']
        have hm : 0 < (β₂ - α₂) * (β₁ - α₁) := mul_pos hdiff2 hdiff1
        linarith
      · dsimp only [β']
        nlinarith
      · rw [he1_eq, hd1_eq, hd2_eq]
        ext i
        dsimp only [α']
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · rw [he2_eq, hd1_eq, hd2_eq]
        ext i
        dsimp only [β']
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring

  
  
  
  have hPosPersist : ∀ {M : List AnnTri3}, IsOrientedTriSurf2 M →
      ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ M → t₂ ∈ M →
      ∀ {w₀ w₁ w₂ : ℝ}, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        w₀ • t₁.1 + w₁ • t₁.2.1 + w₂ • t₁.2.2 ∈ annTriSet t₂ →
        (0 < w₀ → t₁.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) ∧
        (0 < w₁ → t₁.2.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) ∧
        (0 < w₂ → t₁.2.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro M hOri t₁ t₂ ht₁ ht₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum hz₂
    let z := w₀ • t₁.1 + w₁ • t₁.2.1 + w₂ • t₁.2.2
    have hz₁ : z ∈ annTriSet t₁ :=
      (hMemTriConv t₁.1 t₁.2.1 t₁.2.2 z).mpr ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    have hz_int : z ∈ convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      rw [← hOri.2.2.2.1 t₁ ht₁ t₂ ht₂]
      exact ⟨hz₁, hz₂⟩
    have hnc₁ : ¬ Collinear ℝ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := hOri.2.2.1 t₁ ht₁
    refine ⟨?_, ?_, ?_⟩
    · intro hw₀_pos
      by_contra hnot
      have hsub : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆
          {t₁.2.1, t₁.2.1, t₁.2.2} := by
        rintro x ⟨hx₁, hx₂⟩
        rcases hx₁ with rfl | rfl | rfl
        · exact False.elim (hnot hx₂)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      rcases (hMemTriConv t₁.2.1 t₁.2.1 t₁.2.2 z).mp (convexHull_mono hsub hz_int) with
        ⟨u₀, u₁, u₂, _, _, _, hus, hzeq⟩
      have hdiff : (w₀ - 0) • t₁.1 + (w₁ - (u₀ + u₁)) • t₁.2.1 + (w₂ - u₂) • t₁.2.2 = 0 := by
        ext i
        have hi := congrArg (fun x : R3 => x i) hzeq
        dsimp only [z] at hi
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
        linarith
      have h0 := (hBaryUniq hnc₁ (by linarith) hdiff).1
      linarith
    · intro hw₁_pos
      by_contra hnot
      have hsub : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆
          {t₁.1, t₁.1, t₁.2.2} := by
        rintro x ⟨hx₁, hx₂⟩
        rcases hx₁ with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hnot hx₂)
        · exact Or.inr (Or.inr rfl)
      rcases (hMemTriConv t₁.1 t₁.1 t₁.2.2 z).mp (convexHull_mono hsub hz_int) with
        ⟨u₀, u₁, u₂, _, _, _, hus, hzeq⟩
      have hdiff : (w₀ - (u₀ + u₁)) • t₁.1 + (w₁ - 0) • t₁.2.1 + (w₂ - u₂) • t₁.2.2 = 0 := by
        ext i
        have hi := congrArg (fun x : R3 => x i) hzeq
        dsimp only [z] at hi
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
        linarith
      have h1 := (hBaryUniq hnc₁ (by linarith) hdiff).2.1
      linarith
    · intro hw₂_pos
      by_contra hnot
      have hsub : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆
          {t₁.1, t₁.2.1, t₁.2.1} := by
        rintro x ⟨hx₁, hx₂⟩
        rcases hx₁ with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (hnot hx₂)
      rcases (hMemTriConv t₁.1 t₁.2.1 t₁.2.1 z).mp (convexHull_mono hsub hz_int) with
        ⟨u₀, u₁, u₂, _, _, _, hus, hzeq⟩
      have hdiff : (w₀ - u₀) • t₁.1 + (w₁ - (u₁ + u₂)) • t₁.2.1 + (w₂ - 0) • t₁.2.2 = 0 := by
        ext i
        have hi := congrArg (fun x : R3 => x i) hzeq
        dsimp only [z] at hi
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
        linarith
      have h2 := (hBaryUniq hnc₁ (by linarith) hdiff).2.2
      linarith

  have hNoPillows : ∀ {M : List AnnTri3}, IsOrientedTriSurf2 M →
      ∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁ ≠ t₂ →
        ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ≠ {t₂.1, t₂.2.1, t₂.2.2} := by
    intro M hOri t₁ ht₁ t₂ ht₂ hne hset
    obtain ⟨hNodup_M, hDirNodup, hNonCol, _, hFans⟩ := hOri
    obtain ⟨hab, hbc, hca⟩ := hDistinct3 (hNonCol t₁ ht₁)
    obtain ⟨hd₂_ab, hd₂_bc, hd₂_ca⟩ := hDistinct3 (hNonCol t₂ ht₂)
    have hDisjDir : ∀ e : R3 × R3,
        e ∈ ([(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)] : List (R3 × R3)) →
        e ∉ ([(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] : List (R3 × R3)) := by
      have hPair := (List.nodup_flatMap.mp hDirNodup).2
      rcases List.mem_iff_getElem.mp ht₁ with ⟨i₁, hi₁, rfl⟩
      rcases List.mem_iff_getElem.mp ht₂ with ⟨i₂, hi₂, rfl⟩
      have hij : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hPair i₁ i₂ hi₁ hi₂ hlt
      · intro e he₁ he₂
        exact List.pairwise_iff_getElem.mp hPair i₂ i₁ hi₂ hi₁ hgt he₂ he₁
    have hNoTwoCycleLink : ¬ ((t₁.2.1, t₁.2.2) ∈ annLinkArrows M t₁.1 ∧
        (t₁.2.2, t₁.2.1) ∈ annLinkArrows M t₁.1) := by
      rintro ⟨hbc_in, hcb_in⟩
      have ha_vert : t₁.1 ∈ annSurfVerts M :=
        (hMemSurfVerts M t₁.1).mpr ⟨t₁, ht₁, Or.inl rfl⟩
      obtain ⟨us, hus_nodup, _, hfan⟩ := hFans t₁.1 ha_vert
      rcases hfan with ⟨hlen3, hperm⟩ | ⟨hlen2, hperm⟩
      · have hbc' := hperm.mem_iff.mp hbc_in
        have hcb' := hperm.mem_iff.mp hcb_in
        rw [List.mem_map] at hbc' hcb'
        rcases hbc' with ⟨⟨i, hi⟩, _, hpair_i⟩
        rcases hcb' with ⟨⟨j, hj⟩, _, hpair_j⟩
        rcases Prod.mk.inj hpair_i with ⟨hub, huc⟩
        rcases Prod.mk.inj hpair_j with ⟨huc', hub'⟩
        have hij1 : (i + 1) % us.length = j :=
          (hus_nodup.getElem_inj_iff).mp (huc.trans huc'.symm)
        have hij2 : (j + 1) % us.length = i :=
          (hus_nodup.getElem_inj_iff).mp (hub'.trans hub.symm)
        have hi_cases : j = i + 1 ∨ (i + 1 = us.length ∧ j = 0) := by
          by_cases hlt : i + 1 < us.length
          · left; rw [← hij1, Nat.mod_eq_of_lt hlt]
          · right; have heq : i + 1 = us.length := by omega
            exact ⟨heq, by rw [← hij1, heq, Nat.mod_self]⟩
        have hj_cases : i = j + 1 ∨ (j + 1 = us.length ∧ i = 0) := by
          by_cases hlt : j + 1 < us.length
          · left; rw [← hij2, Nat.mod_eq_of_lt hlt]
          · right; have heq : j + 1 = us.length := by omega
            exact ⟨heq, by rw [← hij2, heq, Nat.mod_self]⟩
        omega
      · have hbc' := hperm.mem_iff.mp hbc_in
        have hcb' := hperm.mem_iff.mp hcb_in
        rw [List.mem_map] at hbc' hcb'
        rcases hbc' with ⟨⟨i, hi⟩, _, hpair_i⟩
        rcases hcb' with ⟨⟨j, hj⟩, _, hpair_j⟩
        rcases Prod.mk.inj hpair_i with ⟨hub, huc⟩
        rcases Prod.mk.inj hpair_j with ⟨huc', hub'⟩
        have hij1 : i + 1 = j := (hus_nodup.getElem_inj_iff).mp (huc.trans huc'.symm)
        have hij2 : j + 1 = i := (hus_nodup.getElem_inj_iff).mp (hub'.trans hub.symm)
        omega
    have ht₁_lk : (t₁.2.1, t₁.2.2) ∈ annLinkArrows M t₁.1 := by
      dsimp only [annLinkArrows]
      rw [List.mem_filterMap]
      exact ⟨t₁, ht₁, by rw [ite_eq_left (hDecTrue (rfl : t₁.1 = t₁.1))]⟩
    have hm1 : t₂.1 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := by rw [hset]; simp
    have hm2 : t₂.2.1 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := by rw [hset]; simp
    have hm3 : t₂.2.2 ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := by rw [hset]; simp
    rcases t₁ with ⟨a, b, c⟩
    rcases t₂ with ⟨x, y, z⟩
    dsimp only at hab hbc hca hd₂_ab hd₂_bc hd₂_ca hm1 hm2 hm3 ht₁_lk hNoTwoCycleLink hDisjDir
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2 hm3
    rcases hm1 with hx1 | hx2 | hx3 <;>
      rcases hm2 with hy1 | hy2 | hy3 <;>
      rcases hm3 with hz1 | hz2 | hz3
    all_goals try (exact hd₂_ab (hx1.trans hy1.symm))
    all_goals try (exact hd₂_ab (hx2.trans hy2.symm))
    all_goals try (exact hd₂_ab (hx3.trans hy3.symm))
    all_goals try (exact hd₂_ca (hz1.trans hx1.symm))
    all_goals try (exact hd₂_ca (hz2.trans hx2.symm))
    all_goals try (exact hd₂_ca (hz3.trans hx3.symm))
    all_goals try (exact hd₂_bc (hy1.trans hz1.symm))
    all_goals try (exact hd₂_bc (hy2.trans hz2.symm))
    all_goals try (exact hd₂_bc (hy3.trans hz3.symm))
    · exact hne (by rw [hx1, hy2, hz3])
    · have ht₂' : (a, c, b) ∈ M := by rwa [← hx1, ← hy3, ← hz2]
      refine hNoTwoCycleLink ⟨ht₁_lk, ?_⟩
      dsimp only [annLinkArrows]; rw [List.mem_filterMap]
      exact ⟨(a, c, b), ht₂', by dsimp only; rw [ite_eq_left (hDecTrue (rfl : a = a))]⟩
    · have ht₂' : (b, a, c) ∈ M := by rwa [← hx2, ← hy1, ← hz3]
      refine hNoTwoCycleLink ⟨ht₁_lk, ?_⟩
      dsimp only [annLinkArrows]; rw [List.mem_filterMap]
      exact ⟨(b, a, c), ht₂', by dsimp only; rw [ite_eq_right (hDecNot hab), ite_eq_left (hDecTrue (rfl : a = a))]⟩
    · rw [hx2, hy3, hz1] at hDisjDir
      exact hDisjDir (a, b) (by simp) (by simp)
    · rw [hx3, hy1, hz2] at hDisjDir
      exact hDisjDir (a, b) (by simp) (by simp)
    · have ht₂' : (c, b, a) ∈ M := by rwa [← hx3, ← hy2, ← hz1]
      refine hNoTwoCycleLink ⟨ht₁_lk, ?_⟩
      dsimp only [annLinkArrows]; rw [List.mem_filterMap]
      exact ⟨(c, b, a), ht₂', by
        dsimp only
        rw [ite_eq_right (hDecNot hca.symm), ite_eq_right (hDecNot hab), ite_eq_left (hDecTrue (rfl : a = a))]⟩

  have hSurfBdryProps : ∀ {M : List AnnTri3}, IsOrientedTriSurf2 M →
      let B := annBdryEdges M
      B.Nodup ∧
      (∀ v ∈ annSurfVerts M, v ∈ annBdryCarrier M → ∃ e ∈ B, v = e.1 ∨ v = e.2) ∧
      (∀ e₁ ∈ B, ∀ e₂ ∈ B, e₁ ≠ e₂ →
        Disjoint (openSegment ℝ e₁.1 e₁.2) (openSegment ℝ e₂.1 e₂.2)) ∧
      (∀ e ∈ B,
        e.1 ≠ e.2 ∧
        (∀ e' ∈ B, e'.1 ∉ openSegment ℝ e.1 e.2 ∧ e'.2 ∉ openSegment ℝ e.1 e.2)) ∧
      (∀ τ ∈ M, triCentroid τ ∉ annBdryCarrier M) := by
    intro M hOri B
    have hNodup_B : B.Nodup := hOri.2.1.filter _
    have hDirEdgeTri : ∀ e ∈ annDirEdges M,
        e.1 ≠ e.2 ∧ e.1 ∈ annSurfVerts M ∧ e.2 ∈ annSurfVerts M ∧
        ∃ t ∈ M, e = (t.1, t.2.1) ∨ e = (t.2.1, t.2.2) ∨ e = (t.2.2, t.1) := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨t, ht, het⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at het
      obtain ⟨hab, hbc, hca⟩ := hDistinct3 (hOri.2.2.1 t ht)
      rcases het with rfl | rfl | rfl
      · exact ⟨hab, (hMemSurfVerts M t.1).mpr ⟨t, ht, Or.inl rfl⟩,
          (hMemSurfVerts M t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩, t, ht, Or.inl rfl⟩
      · exact ⟨hbc, (hMemSurfVerts M t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩,
          (hMemSurfVerts M t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩, t, ht, Or.inr (Or.inl rfl)⟩
      · exact ⟨hca, (hMemSurfVerts M t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩,
          (hMemSurfVerts M t.1).mpr ⟨t, ht, Or.inl rfl⟩, t, ht, Or.inr (Or.inr rfl)⟩
    have hNoVertInOpenSeg : ∀ v ∈ annSurfVerts M, ∀ e ∈ annDirEdges M,
        v ∉ openSegment ℝ e.1 e.2 := by
      intro v hv e he hv_open
      rcases (hMemSurfVerts M v).mp hv with ⟨t₁, ht₁, hvt₁⟩
      obtain ⟨_, _, _, t₂, ht₂, het₂⟩ := hDirEdgeTri e he
      rw [openSegment_eq_image] at hv_open
      rcases hv_open with ⟨θ, ⟨hθ0, hθ1⟩, hveq⟩
      have hv_in_t₂ : v ∈ annTriSet t₂ := by
        rw [← hveq]
        rcases het₂ with rfl | rfl | rfl
        · exact (hMemTriConv t₂.1 t₂.2.1 t₂.2.2 _).mpr
            ⟨1 - θ, θ, 0, by linarith, hθ0.le, le_rfl, by ring,
              by ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
        · exact (hMemTriConv t₂.1 t₂.2.1 t₂.2.2 _).mpr
            ⟨0, 1 - θ, θ, le_rfl, by linarith, hθ0.le, by ring,
              by ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
        · exact (hMemTriConv t₂.1 t₂.2.1 t₂.2.2 _).mpr
            ⟨θ, 0, 1 - θ, hθ0.le, le_rfl, by linarith, by ring,
              by ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
      have hv_in_Vt₂ : v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
        rcases hvt₁ with rfl | rfl | rfl
        · exact (hPosPersist hOri ht₁ ht₂ zero_le_one le_rfl le_rfl (by ring)
            (by simpa using hv_in_t₂)).1 zero_lt_one
        · exact (hPosPersist hOri ht₁ ht₂ le_rfl zero_le_one le_rfl (by ring)
            (by simpa using hv_in_t₂)).2.1 zero_lt_one
        · exact (hPosPersist hOri ht₁ ht₂ le_rfl le_rfl zero_le_one (by ring)
            (by simpa using hv_in_t₂)).2.2 zero_lt_one
      have hnc₂ := hOri.2.2.1 t₂ ht₂
      have hEdgeNotVert : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
          ∀ q ∈ ({a, b, c} : Set R3), (1 - θ) • a + θ • b ≠ q := by
        intro a b c hnc q hq heq
        rcases hq with rfl | rfl | rfl
        · have hb := hBaryUniq hnc (by ring : ((1 - θ) - 1) + θ + 0 = 0) (by
            ext i; have hi := congrArg (fun x : R3 => x i) heq
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
            linarith)
          linarith [hb.2.1]
        · have hb := hBaryUniq hnc (by ring : (1 - θ) + (θ - 1) + 0 = 0) (by
            ext i; have hi := congrArg (fun x : R3 => x i) heq
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
            linarith)
          linarith [hb.1]
        · have hb := hBaryUniq hnc (by ring : (1 - θ) + θ + (-1) = 0) (by
            ext i; have hi := congrArg (fun x : R3 => x i) heq
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
            linarith)
          linarith [hb.2.2]
      rcases het₂ with rfl | rfl | rfl
      · exact hEdgeNotVert hnc₂ v hv_in_Vt₂ hveq
      · have hnc₂' : ¬ Collinear ℝ ({t₂.2.1, t₂.2.2, t₂.1} : Set R3) := fun hc =>
          hnc₂ (hc.subset fun x hx => by rcases hx with rfl | rfl | rfl <;> simp)
        exact hEdgeNotVert hnc₂' v (by rcases hv_in_Vt₂ with rfl | rfl | rfl <;> simp) hveq
      · have hnc₂' : ¬ Collinear ℝ ({t₂.2.2, t₂.1, t₂.2.1} : Set R3) := fun hc =>
          hnc₂ (hc.subset fun x hx => by rcases hx with rfl | rfl | rfl <;> simp)
        exact hEdgeNotVert hnc₂' v (by rcases hv_in_Vt₂ with rfl | rfl | rfl <;> simp) hveq
    refine ⟨hNodup_B, ?_, ?_, ?_, ?_⟩
    · intro v hv hv_bdry
      rcases hv_bdry with ⟨e, heB, hv_seg⟩
      have he_dir : e ∈ annDirEdges M := ((hMemBdryEdges M e).mp heB).1
      rw [segment_eq_image] at hv_seg
      rcases hv_seg with ⟨θ, ⟨hθ0, hθ1⟩, hveq⟩
      rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · refine ⟨e, heB, Or.inl ?_⟩
        rw [← hveq]; simp
      · rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
        · refine ⟨e, heB, Or.inr ?_⟩
          rw [← hveq]; simp
        · exfalso
          refine hNoVertInOpenSeg v hv e he_dir ?_
          rw [openSegment_eq_image]
          exact ⟨θ, ⟨hθ_pos, hθ_lt1⟩, hveq⟩
    · intro e₁ he₁ e₂ he₂ hne
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      have he₁_bdry := (hMemBdryEdges M e₁).mp he₁
      have he₂_bdry := (hMemBdryEdges M e₂).mp he₂
      obtain ⟨he₁_ne, _, _, t₁, ht₁, het₁⟩ := hDirEdgeTri e₁ he₁_bdry.1
      obtain ⟨_, _, _, t₂, ht₂, het₂⟩ := hDirEdgeTri e₂ he₂_bdry.1
      rw [openSegment_eq_image] at hz₁ hz₂
      rcases hz₁ with ⟨θ₁, ⟨hθ₁0, hθ₁1⟩, hz₁_eq⟩
      rcases hz₂ with ⟨θ₂, ⟨hθ₂0, hθ₂1⟩, hz₂_eq⟩
      have hz_in_t₂ : z ∈ annTriSet t₂ := by
        rw [← hz₂_eq]
        rcases het₂ with rfl | rfl | rfl
        · exact (hMemTriConv t₂.1 t₂.2.1 t₂.2.2 _).mpr
            ⟨1 - θ₂, θ₂, 0, by linarith, hθ₂0.le, le_rfl, by ring,
              by ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
        · exact (hMemTriConv t₂.1 t₂.2.1 t₂.2.2 _).mpr
            ⟨0, 1 - θ₂, θ₂, le_rfl, by linarith, hθ₂0.le, by ring,
              by ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
        · exact (hMemTriConv t₂.1 t₂.2.1 t₂.2.2 _).mpr
            ⟨θ₂, 0, 1 - θ₂, hθ₂0.le, le_rfl, by linarith, by ring,
              by ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
      have he₁_in_Vt₂ : e₁.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
          e₁.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
        rcases het₁ with rfl | rfl | rfl
        · have hz_rew : (1 - θ₁) • t₁.1 + θ₁ • t₁.2.1 + (0 : ℝ) • t₁.2.2 ∈ annTriSet t₂ := by
            convert hz_in_t₂ using 1
            rw [← hz₁_eq]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hp := hPosPersist hOri ht₁ ht₂ (by linarith : 0 ≤ 1 - θ₁) hθ₁0.le le_rfl (by ring) hz_rew
          exact ⟨hp.1 (by linarith), hp.2.1 hθ₁0⟩
        · have hz_rew : (0 : ℝ) • t₁.1 + (1 - θ₁) • t₁.2.1 + θ₁ • t₁.2.2 ∈ annTriSet t₂ := by
            convert hz_in_t₂ using 1
            rw [← hz₁_eq]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hp := hPosPersist hOri ht₁ ht₂ le_rfl (by linarith : 0 ≤ 1 - θ₁) hθ₁0.le (by ring) hz_rew
          exact ⟨hp.2.1 (by linarith), hp.2.2 hθ₁0⟩
        · have hz_rew : θ₁ • t₁.1 + (0 : ℝ) • t₁.2.1 + (1 - θ₁) • t₁.2.2 ∈ annTriSet t₂ := by
            convert hz_in_t₂ using 1
            rw [← hz₁_eq]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hp := hPosPersist hOri ht₁ ht₂ hθ₁0.le le_rfl (by linarith : 0 ≤ 1 - θ₁) (by ring) hz_rew
          exact ⟨hp.2.2 (by linarith), hp.1 hθ₁0⟩
      have hSamePair : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
          e₁.1 ∈ ({a, b, c} : Set R3) → e₁.2 ∈ ({a, b, c} : Set R3) →
          (1 - θ₁) • e₁.1 + θ₁ • e₁.2 = (1 - θ₂) • a + θ₂ • b →
          e₁.1 ∈ ({a, b} : Set R3) ∧ e₁.2 ∈ ({a, b} : Set R3) := by
        intro a b c hnc h1_mem h2_mem heq
        obtain ⟨hab, hbc, hca⟩ := hDistinct3 hnc
        have hnot_c1 : e₁.1 ≠ c := by
          rintro rfl
          rcases h2_mem with h2a | h2b | h2c
          · subst h2a
            have hb := hBaryUniq hnc (by ring : (θ₁ - (1 - θ₂)) + (-θ₂) + (1 - θ₁) = 0) (by
              ext i; have hi := congrArg (fun x : R3 => x i) heq
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
              linarith)
            linarith [hb.2.2]
          · subst h2b
            have hb := hBaryUniq hnc (by ring : (-(1 - θ₂)) + (θ₁ - θ₂) + (1 - θ₁) = 0) (by
              ext i; have hi := congrArg (fun x : R3 => x i) heq
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
              linarith)
            linarith [hb.2.2]
          · exact he₁_ne h2c.symm
        have hnot_c2 : e₁.2 ≠ c := by
          rintro rfl
          rcases h1_mem with h1a | h1b | h1c
          · subst h1a
            have hb := hBaryUniq hnc (by ring : ((1 - θ₁) - (1 - θ₂)) + (-θ₂) + θ₁ = 0) (by
              ext i; have hi := congrArg (fun x : R3 => x i) heq
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
              linarith)
            linarith [hb.2.2]
          · subst h1b
            have hb := hBaryUniq hnc (by ring : (-(1 - θ₂)) + ((1 - θ₁) - θ₂) + θ₁ = 0) (by
              ext i; have hi := congrArg (fun x : R3 => x i) heq
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
              linarith)
            linarith [hb.2.2]
          · exact hnot_c1 h1c
        exact ⟨by rcases h1_mem with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h hnot_c1,
               by rcases h2_mem with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd h hnot_c2⟩
      have hnc₂ := hOri.2.2.1 t₂ ht₂
      have he₁_sub_e₂ : e₁.1 ∈ ({e₂.1, e₂.2} : Set R3) ∧ e₁.2 ∈ ({e₂.1, e₂.2} : Set R3) := by
        rcases het₂ with rfl | rfl | rfl
        · exact hSamePair hnc₂ he₁_in_Vt₂.1 he₁_in_Vt₂.2 (hz₁_eq.trans hz₂_eq.symm)
        · have hnc₂' : ¬ Collinear ℝ ({t₂.2.1, t₂.2.2, t₂.1} : Set R3) := fun hc =>
            hnc₂ (hc.subset fun x hx => by rcases hx with rfl | rfl | rfl <;> simp)
          exact hSamePair (a := t₂.2.1) (b := t₂.2.2) (c := t₂.1) hnc₂'
            (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁_in_Vt₂ ⊢;
                rcases he₁_in_Vt₂.1 with h | h | h <;> simp [h])
            (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁_in_Vt₂ ⊢;
                rcases he₁_in_Vt₂.2 with h | h | h <;> simp [h])
            (hz₁_eq.trans hz₂_eq.symm)
        · have hnc₂' : ¬ Collinear ℝ ({t₂.2.2, t₂.1, t₂.2.1} : Set R3) := fun hc =>
            hnc₂ (hc.subset fun x hx => by rcases hx with rfl | rfl | rfl <;> simp)
          exact hSamePair (a := t₂.2.2) (b := t₂.1) (c := t₂.2.1) hnc₂'
            (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁_in_Vt₂ ⊢;
                rcases he₁_in_Vt₂.1 with h | h | h <;> simp [h])
            (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁_in_Vt₂ ⊢;
                rcases he₁_in_Vt₂.2 with h | h | h <;> simp [h])
            (hz₁_eq.trans hz₂_eq.symm)
      rcases he₁_sub_e₂.1 with h11 | h12 <;> rcases he₁_sub_e₂.2 with h21 | h22
      · exact he₁_ne (h11.trans h21.symm)
      · exact hne (Prod.ext h11 h22)
      · exact he₁_bdry.2 (by rw [h12, h21]; exact he₂_bdry.1)
      · exact he₁_ne (h12.trans h22.symm)
    · intro e he
      have he_dir := ((hMemBdryEdges M e).mp he).1
      obtain ⟨hne, _, _, _⟩ := hDirEdgeTri e he_dir
      refine ⟨hne, fun e' he' => ?_⟩
      have he'_dir := ((hMemBdryEdges M e').mp he').1
      obtain ⟨_, hv1, hv2, _⟩ := hDirEdgeTri e' he'_dir
      exact ⟨hNoVertInOpenSeg e'.1 hv1 e he_dir, hNoVertInOpenSeg e'.2 hv2 e he_dir⟩
    · intro τ hτ hc_bdry
      rcases hc_bdry with ⟨e, heB, hc_seg⟩
      have he_dir := ((hMemBdryEdges M e).mp heB).1
      obtain ⟨_, _, _, σ, hσ, heσ⟩ := hDirEdgeTri e he_dir
      rw [segment_eq_image] at hc_seg
      rcases hc_seg with ⟨θ, ⟨hθ0, hθ1⟩, hceq⟩
      have hc_comb : triCentroid τ =
          (1 / 3 : ℝ) • τ.1 + (1 / 3 : ℝ) • τ.2.1 + (1 / 3 : ℝ) • τ.2.2 := by
        ext i; dsimp only [triCentroid]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hc_in_σ : triCentroid τ ∈ annTriSet σ := by
        rw [← hceq]
        rcases heσ with rfl | rfl | rfl
        · exact (hMemTriConv σ.1 σ.2.1 σ.2.2 _).mpr
            ⟨1 - θ, θ, 0, by linarith, hθ0, le_rfl, by ring,
              by ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
        · exact (hMemTriConv σ.1 σ.2.1 σ.2.2 _).mpr
            ⟨0, 1 - θ, θ, le_rfl, by linarith, hθ0, by ring,
              by ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
        · exact (hMemTriConv σ.1 σ.2.1 σ.2.2 _).mpr
            ⟨θ, 0, 1 - θ, hθ0, le_rfl, by linarith, by ring,
              by ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
      have hp := hPosPersist hOri hτ hσ (w₀ := 1 / 3) (w₁ := 1 / 3) (w₂ := 1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by ring) (by rwa [← hc_comb])
      have hm1 := hp.1 (by norm_num)
      have hm2 := hp.2.1 (by norm_num)
      have hm3 := hp.2.2 (by norm_num)
      obtain ⟨hab, hbc, hca⟩ := hDistinct3 (hOri.2.2.1 τ hτ)
      have hsum_eq := (hThreeDistinctPerm hab hbc hca hm1 hm2 hm3).1
      have hc_σ : triCentroid τ =
          (1 / 3 : ℝ) • σ.1 + (1 / 3 : ℝ) • σ.2.1 + (1 / 3 : ℝ) • σ.2.2 := by
        dsimp only [triCentroid]
        rw [hsum_eq]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hnc_σ := hOri.2.2.1 σ hσ
      rcases heσ with rfl | rfl | rfl
      · have hb := hBaryUniq hnc_σ (by ring : ((1 - θ) - 1 / 3) + (θ - 1 / 3) + (-(1 / 3)) = 0) (by
          ext i; have hi := congrArg (fun x : R3 => x i) (hceq.trans hc_σ)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
          linarith)
        linarith [hb.2.2]
      · have hb := hBaryUniq hnc_σ (by ring : (-(1 / 3)) + ((1 - θ) - 1 / 3) + (θ - 1 / 3) = 0) (by
          ext i; have hi := congrArg (fun x : R3 => x i) (hceq.trans hc_σ)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
          linarith)
        linarith [hb.1]
      · have hb := hBaryUniq hnc_σ (by ring : (θ - 1 / 3) + (-(1 / 3)) + ((1 - θ) - 1 / 3) = 0) (by
          ext i; have hi := congrArg (fun x : R3 => x i) (hceq.trans hc_σ)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
          linarith)
        linarith [hb.2.1]

  
  
  
  let mapTriE : AnnTri3 → AnnTri3 := fun τ => (E_Δ τ.1, E_Δ τ.2.1, E_Δ τ.2.2)

  have hPushRimTri : ∀ τ ∈ T_rim,
      E_Δ '' annTriSet τ = annTriSet (mapTriE τ) ∧
      ¬ Collinear ℝ ({(mapTriE τ).1, (mapTriE τ).2.1, (mapTriE τ).2.2} : Set R3) := by
    intro τ hτ
    have hτ_sub_rim : annTriSet τ ⊆ sreCubeRimSet := by
      intro x hx
      rw [← hCar_rim]
      exact ⟨τ, hτ, hx⟩
    have hτ_sub_cube : annTriSet τ ⊆ closedCube3 1 := fun x hx => (hτ_sub_rim hx).1
    obtain ⟨A, hEqA⟩ := hAff_E_rim τ hτ
    have h1 : E_Δ τ.1 = A τ.1 := hEqA (subset_convexHull ℝ _ (Or.inl rfl))
    have h2 : E_Δ τ.2.1 = A τ.2.1 := hEqA (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
    have h3 : E_Δ τ.2.2 = A τ.2.2 := hEqA (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
    have hImgEq : E_Δ '' annTriSet τ = annTriSet (mapTriE τ) := by
      rw [hEqA.image_eq]
      dsimp only [annTriSet, mapTriE]
      rw [AffineMap.image_convexHull]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inl h2.symm)
        · exact Or.inr (Or.inr h3.symm)
      · rintro (rfl | rfl | rfl)
        · exact ⟨τ.1, Or.inl rfl, h1.symm⟩
        · exact ⟨τ.2.1, Or.inr (Or.inl rfl), h2.symm⟩
        · exact ⟨τ.2.2, Or.inr (Or.inr rfl), h3.symm⟩
    refine ⟨hImgEq, ?_⟩
    intro hCol_hat
    have hnc_τ := hOri_rim.2.2.1 τ hτ
    rcases (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mp hCol_hat with ⟨p₀, d, hline⟩
    obtain ⟨r₀, hr₀⟩ := hline (E_Δ τ.1) (Or.inl rfl)
    obtain ⟨r₁, hr₁⟩ := hline (E_Δ τ.2.1) (Or.inr (Or.inl rfl))
    obtain ⟨r₂, hr₂⟩ := hline (E_Δ τ.2.2) (Or.inr (Or.inr rfl))
    rw [h1] at hr₀; rw [h2] at hr₁; rw [h3] at hr₂
    have hBetween : ∀ {a b c : R3} {ra rb rc : ℝ},
        a ∈ annTriSet τ → b ∈ annTriSet τ → c ∈ annTriSet τ →
        a ≠ c →
        A a = ra • d +ᵥ p₀ → A b = rb • d +ᵥ p₀ → A c = rc • d +ᵥ p₀ →
        ra ≤ rb → rb ≤ rc →
        Collinear ℝ ({a, b, c} : Set R3) := by
      intro a b c ra rb rc ha hb hc hac hAa hAb hAc hrab hrbc
      have hrac : ra < rc := by
        rcases lt_or_eq_of_le (hrab.trans hrbc) with hlt | heq
        · exact hlt
        · exfalso
          have hEqAC : E_Δ a = E_Δ c := by
            rw [hEqA ha, hEqA hc, hAa, hAc, heq]
          exact hac (hInj_E (hτ_sub_cube ha) (hτ_sub_cube hc) hEqAC)
      let θ : ℝ := (rb - ra) / (rc - ra)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      let m : R3 := (1 - θ) • a + θ • c
      have hm_mem : m ∈ annTriSet τ :=
        (convex_convexHull ℝ _) ha hc (by linarith) hθ0 (by ring)
      have hAm : A m = A b := by
        have hlineMap : m = AffineMap.lineMap a c θ := by
          rw [AffineMap.lineMap_apply_module]
        rw [hlineMap, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hAa, hAc, hAb]
        ext i
        dsimp only [θ]
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt (sub_pos.mpr hrac)]
        ring
      have hEm : E_Δ m = E_Δ b := by rw [hEqA hm_mem, hEqA hb, hAm]
      have hmb : m = b := hInj_E (hτ_sub_cube hm_mem) (hτ_sub_cube hb) hEm
      refine (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr ⟨a, c - a, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp [vadd_eq_add]⟩
      · refine ⟨θ, ?_⟩
        rw [← hmb]
        ext i
        dsimp only [m]
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · exact ⟨1, by simp [vadd_eq_add]⟩
    have hv1 : τ.1 ∈ annTriSet τ := subset_convexHull ℝ _ (Or.inl rfl)
    have hv2 : τ.2.1 ∈ annTriSet τ := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
    have hv3 : τ.2.2 ∈ annTriSet τ := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
    obtain ⟨hab, hbc, hca⟩ := hDistinct3 hnc_τ
    rcases le_total r₀ r₁ with h01 | h10 <;>
      rcases le_total r₁ r₂ with h12 | h21 <;>
      rcases le_total r₀ r₂ with h02 | h20
    · exact hnc_τ (hBetween hv1 hv2 hv3 hca.symm hr₀ hr₁ hr₂ h01 h12)
    · exact hnc_τ (hBetween hv1 hv2 hv3 hca.symm hr₀ hr₁ hr₂ h01 h12)
    · have hCol := hBetween hv1 hv3 hv2 hab hr₀ hr₂ hr₁ h02 h21
      exact hnc_τ (hCol.subset fun x hx => by rcases hx with rfl | rfl | rfl <;> simp)
    · have hCol := hBetween hv3 hv1 hv2 hbc.symm hr₂ hr₀ hr₁ h20 h01
      exact hnc_τ (hCol.subset fun x hx => by rcases hx with rfl | rfl | rfl <;> simp)
    · have hCol := hBetween hv2 hv1 hv3 hbc hr₁ hr₀ hr₂ h10 h02
      exact hnc_τ (hCol.subset fun x hx => by rcases hx with rfl | rfl | rfl <;> simp)
    · have hCol := hBetween hv2 hv3 hv1 hab.symm hr₁ hr₂ hr₀ h12 h20
      exact hnc_τ (hCol.subset fun x hx => by rcases hx with rfl | rfl | rfl <;> simp)
    · have hCol := hBetween hv3 hv2 hv1 hca hr₂ hr₁ hr₀ h21 h10
      exact hnc_τ (hCol.subset fun x hx => by rcases hx with rfl | rfl | rfl <;> simp)
    · have hCol := hBetween hv3 hv2 hv1 hca hr₂ hr₁ hr₀ h21 h10
      exact hnc_τ (hCol.subset fun x hx => by rcases hx with rfl | rfl | rfl <;> simp)

  let planes_seam : List (R3 × ℝ) :=
    (T_rim.flatMap fun τ => triHalfspaces (mapTriE τ)) ++
    (V_pin.flatMap fun u => coordPlanes (E_Δ u))
  let S₁ : List AnnTri3 := cutSurfByPlanes planes_seam S

  obtain ⟨_, hOri_S₁, hCar_S₁, hBdry_S₁, hChi_S₁, hParent_S₁, hSign_S₁⟩ :=
    hCutPlanes planes_seam S hOri_S

  let p_rim : AnnTri3 → Bool := fun σ =>
    @decide (triCentroid σ ∈ E_Δ '' sreCubeRimSet) (Classical.propDecidable _)
  let S_band : List AnnTri3 := S₁.filter p_rim
  let S_rem : List AnnTri3 := S₁.filter (fun σ => !p_rim σ)

  have hPerm_S₁ : S₁.Perm (S_band ++ S_rem) := (List.filter_append_perm p_rim S₁).symm

  have hBand_in_S₁ : ∀ σ ∈ S_band, σ ∈ S₁ := fun _ hσ => List.mem_of_mem_filter hσ
  have hRem_in_S₁ : ∀ τ ∈ S_rem, τ ∈ S₁ := fun _ hτ => List.mem_of_mem_filter hτ

  have hSub_Srem_S : annSurfCarrier S_rem ⊆ annSurfCarrier S := by
    rw [← hCar_S₁]
    rintro z ⟨τ, hτ, hz⟩
    exact ⟨τ, hRem_in_S₁ τ hτ, hz⟩

  have hNodup_band : S_band.Nodup :=
    (List.nodup_append.mp (hPerm_S₁.nodup_iff.mp hOri_S₁.1)).1

  have hDirNodup_band : (annDirEdges S_band).Nodup := by
    have hPermDir : (annDirEdges S₁).Perm (annDirEdges S_band ++ annDirEdges S_rem) := by
      dsimp only [annDirEdges]
      rw [← List.flatMap_append]
      exact hPerm_S₁.flatMap fun _ _ => List.Perm.refl _
    exact (List.nodup_append.mp (hPermDir.nodup_iff.mp hOri_S₁.2.1)).1

  have hNonCol_band : ∀ σ ∈ S_band, ¬ Collinear ℝ ({σ.1, σ.2.1, σ.2.2} : Set R3) :=
    fun σ hσ => hOri_S₁.2.2.1 σ (hBand_in_S₁ σ hσ)

  have hNoPillow_band : ∀ σ₁ ∈ S_band, ∀ σ₂ ∈ S_band, σ₁ ≠ σ₂ →
      ({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ≠ {σ₂.1, σ₂.2.1, σ₂.2.2} :=
    fun σ₁ hσ₁ σ₂ hσ₂ hne =>
      hNoPillows hOri_S₁ σ₁ (hBand_in_S₁ σ₁ hσ₁) σ₂ (hBand_in_S₁ σ₂ hσ₂) hne

  have hConf_band : ∀ σ₁ ∈ S_band, ∀ σ₂ ∈ S_band,
      annTriSet σ₁ ∩ annTriSet σ₂ =
        convexHull ℝ (({σ₁.1, σ₁.2.1, σ₁.2.2} : Set R3) ∩ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3)) :=
    fun σ₁ hσ₁ σ₂ hσ₂ => hOri_S₁.2.2.2.1 σ₁ (hBand_in_S₁ σ₁ hσ₁) σ₂ (hBand_in_S₁ σ₂ hσ₂)

  have hSub_band : ∀ σ ∈ S_band, ∃ τ ∈ T_rim, annTriSet σ ⊆ E_Δ '' annTriSet τ := by
    intro σ hσ
    have hσ_S₁ : σ ∈ S₁ := hBand_in_S₁ σ hσ
    have hc_rim : triCentroid σ ∈ E_Δ '' sreCubeRimSet := by
      have hflt := (List.mem_filter.mp hσ).2
      exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hflt
    rw [← hCar_rim] at hc_rim
    rcases hc_rim with ⟨x, ⟨τ, hτ, hxτ⟩, hxEq⟩
    refine ⟨τ, hτ, ?_⟩
    obtain ⟨hImg_τ, hnc_hat⟩ := hPushRimTri τ hτ
    rw [hImg_τ]
    have hc_hat : triCentroid σ ∈ annTriSet (mapTriE τ) := by
      rw [← hImg_τ]
      exact ⟨x, hxτ, hxEq⟩
    obtain ⟨hFwd_hat, hBwd_hat, _⟩ := hFiveHalfspaces hnc_hat
    intro y hy
    apply hBwd_hat y
    intro p hp
    have hp_seam : p ∈ planes_seam :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨τ, hτ, hp⟩)
    exact hCentroidProp σ p (hSign_S₁ σ hσ_S₁ p hp_seam) (hFwd_hat _ hc_hat p hp) y hy

  have hCar_band_sub : annSurfCarrier S_band ⊆ E_Δ '' sreCubeRimSet := by
    rintro z ⟨σ, hσ, hz⟩
    obtain ⟨τ, hτ, hsub⟩ := hSub_band σ hσ
    rcases hsub hz with ⟨x, hx, rfl⟩
    rw [← hCar_rim]
    exact ⟨x, ⟨τ, hτ, hx⟩, rfl⟩

  have hRim_sub_band : E_Δ '' sreCubeRimSet ⊆ annSurfCarrier S_band := by
    rw [← hCar_rim]
    rintro z ⟨x, ⟨τ, hτ, hxτ⟩, rfl⟩
    obtain ⟨hImg_τ, hnc_hat⟩ := hPushRimTri τ hτ
    obtain ⟨t_rim, ht_rim, hSub_hat_trim⟩ := hRim_tri_S τ hτ
    rw [hImg_τ] at hSub_hat_trim
    let τ_hat := mapTriE τ
    have hz_hat : E_Δ x ∈ annTriSet τ_hat := by
      change E_Δ x ∈ annTriSet (mapTriE τ)
      rw [← hImg_τ]
      exact ⟨x, hxτ, rfl⟩
    have hStrictIntInBand : ∀ α₀ α₁ α₂ : ℝ,
        0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 →
        α₀ • τ_hat.1 + α₁ • τ_hat.2.1 + α₂ • τ_hat.2.2 ∈ annSurfCarrier S_band := by
      intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
      let y := α₀ • τ_hat.1 + α₁ • τ_hat.2.1 + α₂ • τ_hat.2.2
      have hy_hat : y ∈ annTriSet τ_hat :=
        (hMemTriConv τ_hat.1 τ_hat.2.1 τ_hat.2.2 y).mpr ⟨α₀, α₁, α₂, hα₀.le, hα₁.le, hα₂.le, hsum, rfl⟩
      have hy_S : y ∈ annSurfCarrier S := ⟨t_rim, ht_rim, hSub_hat_trim hy_hat⟩
      rw [← hCar_S₁] at hy_S
      rcases hy_S with ⟨σ, hσ_S₁, hy_σ⟩
      obtain ⟨t_σ, ht_σ, hSub_σ_tσ⟩ := hParent_S₁ σ hσ_S₁
      have hy_tσ : y ∈ annTriSet t_σ := hSub_σ_tσ hy_σ
      
      rcases (hMemTriConv t_rim.1 t_rim.2.1 t_rim.2.2 τ_hat.1).mp
        (hSub_hat_trim (subset_convexHull ℝ _ (Or.inl rfl))) with
        ⟨b00, b01, b02, hb00, hb01, hb02, hbs0, heq_h0⟩
      rcases (hMemTriConv t_rim.1 t_rim.2.1 t_rim.2.2 τ_hat.2.1).mp
        (hSub_hat_trim (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))) with
        ⟨b10, b11, b12, hb10, hb11, hb12, hbs1, heq_h1⟩
      rcases (hMemTriConv t_rim.1 t_rim.2.1 t_rim.2.2 τ_hat.2.2).mp
        (hSub_hat_trim (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))) with
        ⟨b20, b21, b22, hb20, hb21, hb22, hbs2, heq_h2⟩
      let β₀ := α₀ * b00 + α₁ * b10 + α₂ * b20
      let β₁ := α₀ * b01 + α₁ * b11 + α₂ * b21
      let β₂ := α₀ * b02 + α₁ * b12 + α₂ * b22
      have hy_trim_comb : y = β₀ • t_rim.1 + β₁ • t_rim.2.1 + β₂ • t_rim.2.2 := by
        ext i
        dsimp only [y, β₀, β₁, β₂]
        rw [heq_h0, heq_h1, heq_h2]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hβ_sum : β₀ + β₁ + β₂ = 1 := by
        dsimp only [β₀, β₁, β₂]
        linear_combination α₀ * hbs0 + α₁ * hbs1 + α₂ * hbs2 + hsum
      have hThreeOnLine : ∀ {p_a p_b : R3} {s₀ t₀ s₁ t₁ s₂ t₂ : ℝ},
          s₀ + t₀ = 1 → s₁ + t₁ = 1 → s₂ + t₂ = 1 →
          τ_hat.1 = s₀ • p_a + t₀ • p_b →
          τ_hat.2.1 = s₁ • p_a + t₁ • p_b →
          τ_hat.2.2 = s₂ • p_a + t₂ • p_b →
          Collinear ℝ ({τ_hat.1, τ_hat.2.1, τ_hat.2.2} : Set R3) := by
        intro p_a p_b s₀ t₀ s₁ t₁ s₂ t₂ hs0 hs1 hs2 e0 e1 e2
        refine (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr ⟨p_a, p_b - p_a, ?_⟩
        intro q hq
        rcases hq with rfl | rfl | rfl
        · refine ⟨t₀, ?_⟩; rw [e0]; ext i
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (p_a i) * hs0
        · refine ⟨t₁, ?_⟩; rw [e1]; ext i
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (p_a i) * hs1
        · refine ⟨t₂, ?_⟩; rw [e2]; ext i
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination (p_a i) * hs2
      have hβ₀_pos : 0 < β₀ := by
        have hge : 0 ≤ β₀ := by dsimp [β₀]; positivity
        rcases lt_or_eq_of_le hge with hpos | hzero
        · exact hpos
        · exfalso
          have z0 : b00 = 0 := by dsimp [β₀] at hzero; nlinarith
          have z1 : b10 = 0 := by dsimp [β₀] at hzero; nlinarith
          have z2 : b20 = 0 := by dsimp [β₀] at hzero; nlinarith
          refine hnc_hat (hThreeOnLine (p_a := t_rim.2.1) (p_b := t_rim.2.2)
            (by linarith : b01 + b02 = 1) (by linarith : b11 + b12 = 1) (by linarith : b21 + b22 = 1)
            (by rw [heq_h0, z0]; simp) (by rw [heq_h1, z1]; simp) (by rw [heq_h2, z2]; simp))
      have hβ₁_pos : 0 < β₁ := by
        have hge : 0 ≤ β₁ := by dsimp [β₁]; positivity
        rcases lt_or_eq_of_le hge with hpos | hzero
        · exact hpos
        · exfalso
          have z0 : b01 = 0 := by dsimp [β₁] at hzero; nlinarith
          have z1 : b11 = 0 := by dsimp [β₁] at hzero; nlinarith
          have z2 : b21 = 0 := by dsimp [β₁] at hzero; nlinarith
          refine hnc_hat (hThreeOnLine (p_a := t_rim.1) (p_b := t_rim.2.2)
            (by linarith : b00 + b02 = 1) (by linarith : b10 + b12 = 1) (by linarith : b20 + b22 = 1)
            (by rw [heq_h0, z0]; simp) (by rw [heq_h1, z1]; simp) (by rw [heq_h2, z2]; simp))
      have hβ₂_pos : 0 < β₂ := by
        have hge : 0 ≤ β₂ := by dsimp [β₂]; positivity
        rcases lt_or_eq_of_le hge with hpos | hzero
        · exact hpos
        · exfalso
          have z0 : b02 = 0 := by dsimp [β₂] at hzero; nlinarith
          have z1 : b12 = 0 := by dsimp [β₂] at hzero; nlinarith
          have z2 : b22 = 0 := by dsimp [β₂] at hzero; nlinarith
          refine hnc_hat (hThreeOnLine (p_a := t_rim.1) (p_b := t_rim.2.1)
            (by linarith : b00 + b01 = 1) (by linarith : b10 + b11 = 1) (by linarith : b20 + b21 = 1)
            (by rw [heq_h0, z0]; simp) (by rw [heq_h1, z1]; simp) (by rw [heq_h2, z2]; simp))
      have hp_trim := hPosPersist hOri_S ht_rim ht_σ hβ₀_pos.le hβ₁_pos.le hβ₂_pos.le hβ_sum
        (by rwa [← hy_trim_comb])
      have hnc_trim := hOri_S.2.2.1 t_rim ht_rim
      obtain ⟨hab_tr, hbc_tr, hca_tr⟩ := hDistinct3 hnc_trim
      have hVtσ_sub : ({t_σ.1, t_σ.2.1, t_σ.2.2} : Set R3) ⊆ {t_rim.1, t_rim.2.1, t_rim.2.2} :=
        (hThreeDistinctPerm hab_tr hbc_tr hca_tr (hp_trim.1 hβ₀_pos)
          (hp_trim.2.1 hβ₁_pos) (hp_trim.2.2 hβ₂_pos)).2
      have hCent_in_σ : triCentroid σ ∈ annTriSet σ :=
        (hMemTriConv σ.1 σ.2.1 σ.2.2 (triCentroid σ)).mpr
          ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by ring, by
            ext i; dsimp only [triCentroid]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩
      have hCent_in_trim : triCentroid σ ∈ annTriSet t_rim :=
        convexHull_mono hVtσ_sub (hSub_σ_tσ hCent_in_σ)
      
      let n_t := crossR3 (t_rim.2.1 - t_rim.1) (t_rim.2.2 - t_rim.1)
      have hPlane_trim : ∀ q ∈ annTriSet t_rim, inner ℝ n_t q = inner ℝ n_t t_rim.1 := by
        intro q hq
        have hfwd := (hFiveHalfspaces hnc_trim).1 q hq
        have h1 : inner ℝ n_t q ≤ inner ℝ n_t t_rim.1 :=
          hfwd (n_t, inner ℝ n_t t_rim.1) (by dsimp only [triHalfspaces]; exact List.mem_cons_self)
        have h2 : inner ℝ (-n_t) q ≤ inner ℝ (-n_t) t_rim.1 :=
          hfwd (-n_t, inner ℝ (-n_t) t_rim.1)
            (by dsimp only [triHalfspaces]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        rw [inner_neg_left, inner_neg_left] at h2
        linarith
      have hnt_0 : inner ℝ n_t τ_hat.1 = inner ℝ n_t t_rim.1 :=
        hPlane_trim _ (hSub_hat_trim (subset_convexHull ℝ _ (Or.inl rfl)))
      have hnt_1 : inner ℝ n_t τ_hat.2.1 = inner ℝ n_t t_rim.1 :=
        hPlane_trim _ (hSub_hat_trim (subset_convexHull ℝ _ (Or.inr (Or.inl rfl))))
      have hnt_2 : inner ℝ n_t τ_hat.2.2 = inner ℝ n_t t_rim.1 :=
        hPlane_trim _ (hSub_hat_trim (subset_convexHull ℝ _ (Or.inr (Or.inr rfl))))
      have hnt_c : inner ℝ n_t (triCentroid σ) = inner ℝ n_t t_rim.1 :=
        hPlane_trim _ hCent_in_trim
      let n_h := crossR3 (τ_hat.2.1 - τ_hat.1) (τ_hat.2.2 - τ_hat.1)
      have hnh_zero : inner ℝ n_h (triCentroid σ - τ_hat.1) = 0 :=
        hParallelNormal (hCrossNormPos hnc_trim)
          (by rw [inner_sub_right, hnt_1, hnt_0, sub_self])
          (by rw [inner_sub_right, hnt_2, hnt_0, sub_self])
          (by rw [inner_sub_right, hnt_c, hnt_0, sub_self])
      have hnh_eq : inner ℝ n_h (triCentroid σ) = inner ℝ n_h τ_hat.1 := by
        rw [inner_sub_right] at hnh_zero; linarith
      obtain ⟨_, hBwd_hat, hStrict_hat⟩ := hFiveHalfspaces hnc_hat
      have hCent_in_hat : triCentroid σ ∈ annTriSet τ_hat := by
        apply hBwd_hat
        intro p hp
        have hsplit : triHalfspaces τ_hat =
            [(n_h, inner ℝ n_h τ_hat.1), (-n_h, inner ℝ (-n_h) τ_hat.1)] ++
              (triHalfspaces τ_hat).drop 2 := rfl
        rw [hsplit, List.mem_append] at hp
        rcases hp with hp_norm | hp_edge
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_norm
          rcases hp_norm with rfl | rfl
          · exact hnh_eq.le
          · rw [inner_neg_left, inner_neg_left, hnh_eq]
        · have hp_full : p ∈ triHalfspaces τ_hat := by
            rw [hsplit]; exact List.mem_append_right _ hp_edge
          have hp_seam : p ∈ planes_seam :=
            List.mem_append_left _ (List.mem_flatMap.mpr ⟨τ, hτ, hp_full⟩)
          have hy_lt : inner ℝ p.1 y < p.2 := hStrict_hat α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum p hp_edge
          rcases hSign_S₁ σ hσ_S₁ p hp_seam with hle | hge
          · exact hle _ hCent_in_σ
          · exact False.elim ((not_le_of_gt hy_lt) (hge y hy_σ))
      have hCent_in_rim : triCentroid σ ∈ E_Δ '' sreCubeRimSet := by
        have hc_img : triCentroid σ ∈ E_Δ '' annTriSet τ := by
          rw [hImg_τ]; exact hCent_in_hat
        rcases hc_img with ⟨u, hu, hEu⟩
        rw [← hCar_rim]
        exact ⟨u, ⟨τ, hτ, hu⟩, hEu⟩
      have hσ_band : σ ∈ S_band :=
        List.mem_filter.mpr ⟨hσ_S₁, (@decide_eq_true _ (Classical.propDecidable _) hCent_in_rim)⟩
      exact ⟨σ, hσ_band, hy_σ⟩
    
    rcases (hMemTriConv τ_hat.1 τ_hat.2.1 τ_hat.2.2 (E_Δ x)).mp hz_hat with
      ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hws, hEx_eq⟩
    have hInClosure : E_Δ x ∈ closure (annSurfCarrier S_band) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let c := triCentroid τ_hat
      let M_norm := ‖c - E_Δ x‖ + 1
      have hM_pos : 0 < M_norm := by linarith [norm_nonneg (c - E_Δ x)]
      let θ : ℝ := min (1 / 2) (ε / (2 * M_norm))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
      have hθ_le1 : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_le2 : θ ≤ ε / (2 * M_norm) := min_le_right _ _
      let α₀ := (1 - θ) * w₀ + θ * (1 / 3)
      let α₁ := (1 - θ) * w₁ + θ * (1 / 3)
      let α₂ := (1 - θ) * w₂ + θ * (1 / 3)
      have h1θ_nonneg : 0 ≤ 1 - θ := by linarith
      have hα₀_pos : 0 < α₀ := by dsimp [α₀]; nlinarith [mul_nonneg h1θ_nonneg hw₀]
      have hα₁_pos : 0 < α₁ := by dsimp [α₁]; nlinarith [mul_nonneg h1θ_nonneg hw₁]
      have hα₂_pos : 0 < α₂ := by dsimp [α₂]; nlinarith [mul_nonneg h1θ_nonneg hw₂]
      have hα_sum : α₀ + α₁ + α₂ = 1 := by
        dsimp [α₀, α₁, α₂]; linear_combination (1 - θ) * hws
      let y_θ := α₀ • τ_hat.1 + α₁ • τ_hat.2.1 + α₂ • τ_hat.2.2
      refine ⟨y_θ, hStrictIntInBand α₀ α₁ α₂ hα₀_pos hα₁_pos hα₂_pos hα_sum, ?_⟩
      have hy_diff : E_Δ x - y_θ = -(θ • (c - E_Δ x)) := by
        ext i
        dsimp only [y_θ, α₀, α₁, α₂, c, triCentroid]
        have hi := congrArg (fun v : R3 => v i) hEx_eq
        simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] at hi ⊢
        linear_combination (1 - θ) * hi
      rw [dist_eq_norm, hy_diff, norm_neg, norm_smul, Real.norm_of_nonneg hθ_pos.le]
      have hle_prod : θ * ‖c - E_Δ x‖ ≤ θ * M_norm :=
        mul_le_mul_of_nonneg_left (by dsimp [M_norm]; linarith) hθ_pos.le
      have hle_eps : θ * M_norm ≤ ε / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hθ_le2 hM_pos.le
        have h2 : (ε / (2 * M_norm)) * M_norm = ε / 2 := by
          field_simp [ne_of_gt hM_pos]
        linarith
      linarith
    rwa [(hClosed_Car S_band).closure_eq] at hInClosure

  have hCar_band : annSurfCarrier S_band = E_Δ '' sreCubeRimSet :=
    Set.Subset.antisymm hCar_band_sub hRim_sub_band

  have hCar_S_split : annSurfCarrier S = annSurfCarrier S_rem ∪ E_Δ '' sreCubeRimSet := by
    rw [← hCar_S₁, ← hCar_band]
    ext z
    simp only [annSurfCarrier, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨t, ht, hz⟩
      rcases List.mem_append.mp (hPerm_S₁.mem_iff.mp ht) with hband | hrem
      · exact Or.inr ⟨t, hband, hz⟩
      · exact Or.inl ⟨t, hrem, hz⟩
    · rintro (⟨t, hrem, hz⟩ | ⟨t, hband, hz⟩)
      · exact ⟨t, hRem_in_S₁ t hrem, hz⟩
      · exact ⟨t, hBand_in_S₁ t hband, hz⟩

  have hPin_verts : ∀ u ∈ V_pin, u ∈ sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1) →
      E_Δ u ∈ annSurfVerts S_band := by
    intro u hu_pin hu_cap
    have hu_rim : u ∈ sreCubeRimSet := by
      rcases hu_cap with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩
    have hz_band : E_Δ u ∈ annSurfCarrier S_band := by
      rw [hCar_band]; exact ⟨u, hu_rim, rfl⟩
    rcases hz_band with ⟨σ, hσ_band, hz_σ⟩
    have hσ_S₁ : σ ∈ S₁ := hBand_in_S₁ σ hσ_band
    let z := E_Δ u
    rcases (hMemTriConv σ.1 σ.2.1 σ.2.2 z).mp hz_σ with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hws, hzeq⟩
    have hCoordSign : ∀ i : Fin 3,
        (∀ y ∈ annTriSet σ, y i ≤ z i) ∨ (∀ y ∈ annTriSet σ, z i ≤ y i) := by
      intro i
      let e_i : R3 := if i.val = 0 then BraidClosure.mkR3 1 0 0
        else if i.val = 1 then BraidClosure.mkR3 0 1 0
        else BraidClosure.mkR3 0 0 1
      have hp_coord : (e_i, z i) ∈ coordPlanes z := by
        fin_cases i <;> simp [e_i, coordPlanes]
      have hp_seam : (e_i, z i) ∈ planes_seam :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu_pin, hp_coord⟩)
      have hinner_ei : ∀ y : R3, inner ℝ e_i y = y i := by
        intro y
        rw [hInner3]
        fin_cases i <;> dsimp [e_i] <;> rw [hMkR3_0, hMkR3_1, hMkR3_2] <;> ring
      rcases hSign_S₁ σ hσ_S₁ (e_i, z i) hp_seam with hle | hge
      · exact Or.inl fun y hy => by simpa [hinner_ei y] using hle y hy
      · exact Or.inr fun y hy => by simpa [hinner_ei y] using hge y hy
    have hv0_σ : σ.1 ∈ annTriSet σ := subset_convexHull ℝ _ (Or.inl rfl)
    have hv1_σ : σ.2.1 ∈ annTriSet σ := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
    have hv2_σ : σ.2.2 ∈ annTriSet σ := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
    have hSumZero : ∀ i : Fin 3,
        w₀ * (z i - σ.1 i) + w₁ * (z i - σ.2.1 i) + w₂ * (z i - σ.2.2 i) = 0 := by
      intro i
      have hi := congrArg (fun x : R3 => x i) hzeq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      linear_combination (z i) * hws + hi
    rw [hMemSurfVerts]
    have hw_pos : 0 < w₀ ∨ 0 < w₁ ∨ 0 < w₂ := by
      by_contra hall
      have h0 : w₀ ≤ 0 := not_lt.mp fun h => hall (Or.inl h)
      have h1 : w₁ ≤ 0 := not_lt.mp fun h => hall (Or.inr (Or.inl h))
      have h2 : w₂ ≤ 0 := not_lt.mp fun h => hall (Or.inr (Or.inr h))
      linarith
    rcases hw_pos with hw₀_p | hw₁_p | hw₂_p
    · refine ⟨σ, hσ_band, Or.inl ?_⟩
      ext i
      have hs := hSumZero i
      rcases hCoordSign i with hle | hge
      · have d0 : 0 ≤ z i - σ.1 i := sub_nonneg.mpr (hle _ hv0_σ)
        have d1 : 0 ≤ z i - σ.2.1 i := sub_nonneg.mpr (hle _ hv1_σ)
        have d2 : 0 ≤ z i - σ.2.2 i := sub_nonneg.mpr (hle _ hv2_σ)
        nlinarith
      · have d0 : z i - σ.1 i ≤ 0 := sub_nonpos.mpr (hge _ hv0_σ)
        have d1 : z i - σ.2.1 i ≤ 0 := sub_nonpos.mpr (hge _ hv1_σ)
        have d2 : z i - σ.2.2 i ≤ 0 := sub_nonpos.mpr (hge _ hv2_σ)
        nlinarith
    · refine ⟨σ, hσ_band, Or.inr (Or.inl ?_)⟩
      ext i
      have hs := hSumZero i
      rcases hCoordSign i with hle | hge
      · have d0 : 0 ≤ z i - σ.1 i := sub_nonneg.mpr (hle _ hv0_σ)
        have d1 : 0 ≤ z i - σ.2.1 i := sub_nonneg.mpr (hle _ hv1_σ)
        have d2 : 0 ≤ z i - σ.2.2 i := sub_nonneg.mpr (hle _ hv2_σ)
        nlinarith
      · have d0 : z i - σ.1 i ≤ 0 := sub_nonpos.mpr (hge _ hv0_σ)
        have d1 : z i - σ.2.1 i ≤ 0 := sub_nonpos.mpr (hge _ hv1_σ)
        have d2 : z i - σ.2.2 i ≤ 0 := sub_nonpos.mpr (hge _ hv2_σ)
        nlinarith
    · refine ⟨σ, hσ_band, Or.inr (Or.inr ?_)⟩
      ext i
      have hs := hSumZero i
      rcases hCoordSign i with hle | hge
      · have d0 : 0 ≤ z i - σ.1 i := sub_nonneg.mpr (hle _ hv0_σ)
        have d1 : 0 ≤ z i - σ.2.1 i := sub_nonneg.mpr (hle _ hv1_σ)
        have d2 : 0 ≤ z i - σ.2.2 i := sub_nonneg.mpr (hle _ hv2_σ)
        nlinarith
      · have d0 : z i - σ.1 i ≤ 0 := sub_nonpos.mpr (hge _ hv0_σ)
        have d1 : z i - σ.2.1 i ≤ 0 := sub_nonpos.mpr (hge _ hv1_σ)
        have d2 : z i - σ.2.2 i ≤ 0 := sub_nonpos.mpr (hge _ hv2_σ)
        nlinarith

  
  
  
  let B_S₁ : List (R3 × R3) := annBdryEdges S₁

  obtain ⟨hVerts_sub, hPosSub⟩ := hPlanesCut planes_seam S
  obtain ⟨hNodup_BS1, hVertInc_S₁, hDisjOpen_BS1, hEdgeAvoid_BS1, hCent_S₁⟩ :=
    hSurfBdryProps hOri_S₁

  obtain ⟨hSeg_bdry, hBdryCar_band, hDeg2_band, hZeroChi_imp⟩ :=
    rim_band_planar_frame_unfold_bdry_and_zero_chi
      hFrameZero E_Δ Λ_rim T_rim S_band
      hInj_E hCar_rim hAff_E_rim hBij_Λ hBdry_Λ hAff_Λ
      hNodup_band hDirNodup_band hNonCol_band hNoPillow_band hConf_band
      hCar_band hSub_band

  have hDisj_band_S₁ : Disjoint (annSurfCarrier S_band) (annBdryCarrier S₁) := by
    rw [hCar_band, hBdry_S₁]
    exact hDisj_rim_bdryS

  obtain ⟨hOri_band, hOri_Srem, hPerm_bdry_Srem, hChi_sum, hInter_Srem_band⟩ :=
    oriented_surf_band_excision_fan_split_and_chi
      S₁ S_band S_rem hOri_S₁ hPerm_S₁ hDisj_band_S₁ hDeg2_band

  obtain ⟨B_seam_pos, B_seam_neg, hPerm_seams, hSeam_pos, hSeam_neg⟩ :=
    rim_band_bdry_split_to_cap_seam_edges
      E_Δ T_rim S_band V_pin
      hInj_E hCar_rim hAff_E_rim hOri_band hSub_band
      hSeg_bdry hBdryCar_band hPin_verts

  have hChi_Srem : annNegTwoChi S_rem = annNegTwoChi S := by
    have hZero_band : annNegTwoChi S_band = 0 := hZeroChi_imp hOri_band
    linarith [hChi_sum, hZero_band, hChi_S₁]

  have hInter_Srem_rim :
      annSurfCarrier S_rem ∩ (E_Δ '' sreCubeRimSet) =
        E_Δ '' (sreCubeCapBdry 1 ∪ sreCubeCapBdry (-1)) := by
    rw [← hCar_band, hInter_Srem_band, hBdryCar_band]

  have hPerm_Srem_all :
      (annBdryEdges S_rem).Perm (B_S₁ ++ B_seam_pos ++ B_seam_neg) := by
    rw [List.append_assoc]
    exact hPerm_bdry_Srem.trans (hPerm_seams.append_left B_S₁)

  refine ⟨S_rem, B_S₁, B_seam_pos, B_seam_neg,
    hOri_Srem,
    hChi_Srem,
    hSub_Srem_S,
    hCar_S_split,
    hInter_Srem_rim,
    hPerm_Srem_all,
    hNodup_BS1,
    hBdry_S₁,
    ?_,
    hDisjOpen_BS1,
    ?_,
    ?_,
    hSeam_pos,
    hSeam_neg⟩
  · intro v hvS hvBdry
    rw [← hBdry_S₁] at hvBdry
    exact hVertInc_S₁ v (hVerts_sub v hvS) hvBdry
  · intro e he
    exact ⟨(hEdgeAvoid_BS1 e he).1, (hEdgeAvoid_BS1 e he).2, hPosSub e he⟩
  · intro τ hτ
    rw [← hBdry_S₁]
    exact hCent_S₁ τ (hRem_in_S₁ τ hτ)


theorem localized_kext_interface_bdry_refinement (S K_ext : List AnnTri3)
    (B_S₁ : List (R3 × R3))
    (hOri_S : IsOrientedTriSurf2 S)
    (hOri_Kext : IsOrientedTriSurf2 K_ext)
    (hOri_pre : IsOrientedTriSurf2 (S ++ K_ext))
    (hInter_S_Kext : annSurfCarrier S ∩ annSurfCarrier K_ext = annBdryCarrier S)
    (hNodup_BS1 : B_S₁.Nodup)
    (hCar_BS1 : {z : R3 | ∃ e ∈ B_S₁, z ∈ segment ℝ e.1 e.2} = annBdryCarrier S)
    (hVerts_BS1 : ∀ v ∈ annSurfVerts S, v ∈ annBdryCarrier S → ∃ e ∈ B_S₁, v = e.1 ∨ v = e.2)
    (hDisjOpen_BS1 : ∀ e₁ ∈ B_S₁, ∀ e₂ ∈ B_S₁, e₁ ≠ e₂ →
      Disjoint (openSegment ℝ e₁.1 e₁.2) (openSegment ℝ e₂.1 e₂.2))
    (hSub_BS1 : ∀ e ∈ B_S₁,
      e.1 ≠ e.2 ∧
      (∀ e' ∈ B_S₁, e'.1 ∉ openSegment ℝ e.1 e.2 ∧ e'.2 ∉ openSegment ℝ e.1 e.2) ∧
      ∃ e₀ ∈ annBdryEdges S, ∃ α β : ℝ,
        0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
        e.1 = (1 - α) • e₀.1 + α • e₀.2 ∧
        e.2 = (1 - β) • e₀.1 + β • e₀.2) :
    let splitMid : R3 × R3 → List (R3 × R3) :=
      fun e => [(e.1, (1 / 2 : ℝ) • (e.1 + e.2)), ((1 / 2 : ℝ) • (e.1 + e.2), e.2)]
    Disjoint (annSurfCarrier S) (annBdryCarrier (S ++ K_ext)) ∧
    annBdryCarrier (S ++ K_ext) ⊆ annSurfCarrier K_ext ∧
    annNegTwoChi (S ++ K_ext) = annNegTwoChi S + annNegTwoChi K_ext ∧
    ∃ K_ext' : List AnnTri3,
      IsOrientedTriSurf2 K_ext' ∧
      annSurfCarrier K_ext' = annSurfCarrier K_ext ∧
      annBdryCarrier K_ext' = annBdryCarrier K_ext ∧
      annNegTwoChi K_ext' = annNegTwoChi K_ext ∧
      (annBdryEdges K_ext').Perm
        (annBdryEdges (S ++ K_ext) ++ (B_S₁.flatMap splitMid).map Prod.swap) ∧
      (∀ t' ∈ K_ext', t' ∈ K_ext ∨
        ∃ τ ∈ K_ext, (annTriSet τ ∩ annBdryCarrier S).Nonempty ∧ annTriSet t' ⊆ annTriSet τ) :=
by
  intro splitMid
  
  
  
  have hNcolDistinct : ∀ {A B C : R3},
      ¬ Collinear ℝ ({A, B, C} : Set R3) → A ≠ B ∧ B ≠ C ∧ C ≠ A := by
    intro A B C hNcol
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact hNcol ((collinear_pair ℝ A C).subset (by
        intro z hz; rcases hz with rfl | rfl | rfl <;> simp))
    · rintro rfl
      exact hNcol ((collinear_pair ℝ A B).subset (by
        intro z hz; rcases hz with rfl | rfl | rfl <;> simp))
    · rintro rfl
      exact hNcol ((collinear_pair ℝ C B).subset (by
        intro z hz; rcases hz with rfl | rfl | rfl <;> simp))

  have hBaryUnique : ∀ {A B C : R3},
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      ∀ {w₀ w₁ w₂ u₀ u₁ u₂ : ℝ},
        w₀ + w₁ + w₂ = u₀ + u₁ + u₂ →
        w₀ • A + w₁ • B + w₂ • C = u₀ • A + u₁ • B + u₂ • C →
        w₀ = u₀ ∧ w₁ = u₁ ∧ w₂ = u₂ := by
    intro A B C hNcol w₀ w₁ w₂ u₀ u₁ u₂ hSum hVec
    have hDist := hNcolDistinct hNcol
    let d₁ : ℝ := w₁ - u₁
    let d₂ : ℝ := w₂ - u₂
    have hw₀_eq : w₀ = u₀ - d₁ - d₂ := by dsimp [d₁, d₂]; linarith
    have hLin : d₁ • (B - A) + d₂ • (C - A) = 0 := by
      have hdiff : (w₀ • A + w₁ • B + w₂ • C) - (u₀ • A + u₁ • B + u₂ • C) = 0 :=
        sub_eq_zero.mpr hVec
      calc d₁ • (B - A) + d₂ • (C - A)
          = ((u₀ - d₁ - d₂) • A + w₁ • B + w₂ • C) - (u₀ • A + u₁ • B + u₂ • C) := by
              dsimp [d₁, d₂]; module
        _ = (w₀ • A + w₁ • B + w₂ • C) - (u₀ • A + u₁ • B + u₂ • C) := by rw [← hw₀_eq]
        _ = 0 := hdiff
    have hd₁ : d₁ = 0 := by
      by_contra hd₁_ne
      have hBA : B - A = (d₁⁻¹ * (-d₂)) • (C - A) := by
        have h1 : d₁ • (B - A) = (-d₂) • (C - A) := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_left hLin
        calc B - A = d₁⁻¹ • (d₁ • (B - A)) := (inv_smul_smul₀ hd₁_ne (B - A)).symm
          _ = d₁⁻¹ • ((-d₂) • (C - A)) := by rw [h1]
          _ = (d₁⁻¹ * (-d₂)) • (C - A) := smul_smul _ _ _
      have hB_eq : B = (d₁⁻¹ * (-d₂)) • (C - A) + A := eq_add_of_sub_eq hBA
      apply hNcol
      rw [collinear_iff_of_mem (Set.mem_insert A {B, C})]
      refine ⟨C - A, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add] at hp ⊢
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨d₁⁻¹ * (-d₂), hB_eq⟩
      · exact ⟨1, by simp⟩
    have hd₂ : d₂ = 0 := by
      rw [hd₁, zero_smul, zero_add] at hLin
      rcases smul_eq_zero.mp hLin with hd₂_z | hCA_z
      · exact hd₂_z
      · exact absurd (sub_eq_zero.mp hCA_z) hDist.2.2
    exact ⟨by dsimp [d₁, d₂] at hd₁ hd₂; linarith,
      by dsimp [d₁] at hd₁; linarith,
      by dsimp [d₂] at hd₂; linarith⟩

  have hTwoHull : ∀ {F : Set R3} {X Y : R3} {r s : ℝ},
      0 ≤ r → 0 ≤ s → r + s = 1 →
      (0 < r → X ∈ convexHull ℝ F) →
      (0 < s → Y ∈ convexHull ℝ F) →
      r • X + s • Y ∈ convexHull ℝ F := by
    intro F X Y r s hr hs hrs hX hY
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hs1 : s = 1 := by linarith
      subst hs1
      simp only [zero_smul, one_smul, zero_add]
      exact hY zero_lt_one
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have hr1 : r = 1 := by linarith
        subst hr1
        simp only [one_smul, zero_smul, add_zero]
        exact hX zero_lt_one
      · exact (convex_convexHull ℝ F) (hX hr_pos) (hY hs_pos) hr hs hrs

  have hSubHullEq : ∀ {A B C : R3} (F : Set R3),
      F ⊆ ({A, B, C} : Set R3) →
      convexHull ℝ F =
        {q : R3 | ∃ w₀ w₁ w₂ : ℝ,
          0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          (0 < w₀ → A ∈ F) ∧ (0 < w₁ → B ∈ F) ∧ (0 < w₂ → C ∈ F) ∧
          q = w₀ • A + w₁ • B + w₂ • C} := by
    intro A B C F hSub
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · intro x hx
        rcases hSub hx with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num,
            fun _ => hx, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num,
            fun h => absurd h (lt_irrefl 0), fun _ => hx, fun h => absurd h (lt_irrefl 0), by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num,
            fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun _ => hx, by simp⟩
      · rintro q₁ ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hwA, hwB, hwC, rfl⟩
          q₂ ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, huA, huB, huC, rfl⟩ a b ha hb hab
        have hPosImp : ∀ {w u : ℝ} {X : R3}, 0 ≤ w → 0 ≤ u →
            (0 < w → X ∈ F) → (0 < u → X ∈ F) → 0 < a * w + b * u → X ∈ F := by
          intro w u X hw hu hwX huX hpos
          rcases eq_or_lt_of_le hw with rfl | hw_pos
          · rcases eq_or_lt_of_le hu with rfl | hu_pos
            · exfalso; simp at hpos
            · exact huX hu_pos
          · exact hwX hw_pos
        refine ⟨a * w₀ + b * u₀, a * w₁ + b * u₁, a * w₂ + b * u₂,
          add_nonneg (mul_nonneg ha hw₀) (mul_nonneg hb hu₀),
          add_nonneg (mul_nonneg ha hw₁) (mul_nonneg hb hu₁),
          add_nonneg (mul_nonneg ha hw₂) (mul_nonneg hb hu₂),
          by calc (a * w₀ + b * u₀) + (a * w₁ + b * u₁) + (a * w₂ + b * u₂)
              = a * (w₀ + w₁ + w₂) + b * (u₀ + u₁ + u₂) := by ring
            _ = 1 := by rw [hwsum, husum]; linarith,
          hPosImp hw₀ hu₀ hwA huA,
          hPosImp hw₁ hu₁ hwB huB,
          hPosImp hw₂ hu₂ hwC huC,
          by module⟩
    · rintro q ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hwA, hwB, hwC, rfl⟩
      rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with h12_z | h12_pos
      · have hw₁_z : w₁ = 0 := by linarith
        have hw₂_z : w₂ = 0 := by linarith
        have hw₀_1 : w₀ = 1 := by linarith
        subst hw₁_z; subst hw₂_z; subst hw₀_1
        simp only [one_smul, zero_smul, add_zero]
        exact subset_convexHull ℝ F (hwA zero_lt_one)
      · let s₁ : ℝ := w₁ / (w₁ + w₂)
        let s₂ : ℝ := w₂ / (w₁ + w₂)
        have hne : w₁ + w₂ ≠ 0 := ne_of_gt h12_pos
        have hs₁_nn : 0 ≤ s₁ := div_nonneg hw₁ (le_of_lt h12_pos)
        have hs₂_nn : 0 ≤ s₂ := div_nonneg hw₂ (le_of_lt h12_pos)
        have hs_sum : s₁ + s₂ = 1 := by
          dsimp [s₁, s₂]; rw [← add_div, div_self hne]
        have hBC : s₁ • B + s₂ • C ∈ convexHull ℝ F := by
          refine hTwoHull hs₁_nn hs₂_nn hs_sum (fun hs₁_pos => ?_) (fun hs₂_pos => ?_)
          · have hw₁_pos : 0 < w₁ := by
              have hmul : s₁ * (w₁ + w₂) = w₁ := div_mul_cancel₀ w₁ hne
              rw [← hmul]; exact mul_pos hs₁_pos h12_pos
            exact subset_convexHull ℝ F (hwB hw₁_pos)
          · have hw₂_pos : 0 < w₂ := by
              have hmul : s₂ * (w₁ + w₂) = w₂ := div_mul_cancel₀ w₂ hne
              rw [← hmul]; exact mul_pos hs₂_pos h12_pos
            exact subset_convexHull ℝ F (hwC hw₂_pos)
        have hEq : w₀ • A + w₁ • B + w₂ • C = w₀ • A + (w₁ + w₂) • (s₁ • B + s₂ • C) := by
          have hm1 : (w₁ + w₂) * s₁ = w₁ := mul_div_cancel₀ w₁ hne
          have hm2 : (w₁ + w₂) * s₂ = w₂ := mul_div_cancel₀ w₂ hne
          rw [smul_add, smul_smul, smul_smul, hm1, hm2, add_assoc]
        rw [hEq]
        exact hTwoHull hw₀ (le_of_lt h12_pos) (by linarith)
          (fun hw₀_pos => subset_convexHull ℝ F (hwA hw₀_pos)) (fun _ => hBC)

  have hBaryMemHull : ∀ {A B C : R3},
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      ∀ {F : Set R3}, F ⊆ ({A, B, C} : Set R3) →
      ∀ {w₀ w₁ w₂ : ℝ}, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        (w₀ • A + w₁ • B + w₂ • C ∈ convexHull ℝ F ↔
          (0 < w₀ → A ∈ F) ∧ (0 < w₁ → B ∈ F) ∧ (0 < w₂ → C ∈ F)) := by
    intro A B C hNcol F hSub w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum
    rw [hSubHullEq F hSub]
    constructor
    · rintro ⟨u₀, u₁, u₂, _, _, _, husum, huA, huB, huC, hEq⟩
      obtain ⟨rfl, rfl, rfl⟩ := hBaryUnique hNcol (hwsum.trans husum.symm) hEq
      exact ⟨huA, huB, huC⟩
    · rintro ⟨hA, hB, hC⟩
      exact ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hA, hB, hC, rfl⟩

  have hCycVertSet : ∀ {t : AnnTri3} {x y z : R3},
      (t = (x, y, z) ∨ t = (y, z, x) ∨ t = (z, x, y)) →
      ({t.1, t.2.1, t.2.2} : Set R3) = ({x, y, z} : Set R3) := by
    intro t x y z hcyc
    rcases hcyc with rfl | rfl | rfl
    · rfl
    · ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
      · intro hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · intro hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl

  have hMemVertsIff : ∀ (M : List AnnTri3) (v : R3),
      v ∈ annSurfVerts M ↔ ∃ t ∈ M, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro M v
    dsimp only [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]

  have hVertInCarrier : ∀ {M : List AnnTri3} {v : R3},
      v ∈ annSurfVerts M → v ∈ annSurfCarrier M := by
    intro M v hv
    obtain ⟨t, ht, hvt⟩ := (hMemVertsIff M v).mp hv
    exact ⟨t, ht, subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) hvt⟩

  have hDirEdgeTri : ∀ {M : List AnnTri3} {e : R3 × R3},
      e ∈ annDirEdges M →
      ∃ t ∈ M, ∃ z : R3, t = (e.1, e.2, z) ∨ t = (e.2, z, e.1) ∨ t = (z, e.1, e.2) := by
    intro M e he
    dsimp only [annDirEdges] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, het⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with h1 | h2 | h3
    · refine ⟨t, ht, t.2.2, Or.inl ?_⟩
      rcases t with ⟨a, b, c⟩; cases h1; rfl
    · refine ⟨t, ht, t.1, Or.inr (Or.inr ?_)⟩
      rcases t with ⟨a, b, c⟩; cases h2; rfl
    · refine ⟨t, ht, t.2.1, Or.inr (Or.inl ?_)⟩
      rcases t with ⟨a, b, c⟩; cases h3; rfl

  have hTwoVertsGiveDirEdge : ∀ {M : List AnnTri3} {t : AnnTri3} {x y : R3},
      t ∈ M → x ∈ ({t.1, t.2.1, t.2.2} : Set R3) → y ∈ ({t.1, t.2.1, t.2.2} : Set R3) → x ≠ y →
      (x, y) ∈ annDirEdges M ∨ (y, x) ∈ annDirEdges M := by
    intro M t x y ht hx hy hxy
    have hMem : ∀ d ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)], d ∈ annDirEdges M :=
      fun d hd => List.mem_flatMap.mpr ⟨t, ht, hd⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with hy1 | hy2 | hy3
    · exact absurd hy1.symm hxy
    · subst hy2; exact Or.inl (hMem _ (by simp))
    · subst hy3; exact Or.inr (hMem _ (by simp))
    · subst hy1; exact Or.inr (hMem _ (by simp))
    · exact absurd hy2.symm hxy
    · subst hy3; exact Or.inl (hMem _ (by simp))
    · subst hy1; exact Or.inl (hMem _ (by simp))
    · subst hy2; exact Or.inr (hMem _ (by simp))
    · exact absurd hy3.symm hxy

  have hBdryEdgesIff : ∀ (M : List AnnTri3) (e : R3 × R3),
      e ∈ annBdryEdges M ↔ e ∈ annDirEdges M ∧ (e.2, e.1) ∉ annDirEdges M := by
    intro M e
    dsimp only [annBdryEdges]
    rw [List.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, @of_decide_eq_true _ (Classical.propDecidable _) h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, @decide_eq_true _ (Classical.propDecidable _) h2⟩⟩

  have hDirEdgeProps : ∀ {M : List AnnTri3},
      IsOrientedTriSurf2 M →
      ∀ e ∈ annDirEdges M,
        e.1 ∈ annSurfVerts M ∧
        e.2 ∈ annSurfVerts M ∧
        e.1 ≠ e.2 ∧
        (∀ w ∈ annSurfVerts M, w ∉ openSegment ℝ e.1 e.2) := by
    intro M hOri e he
    obtain ⟨t₀, ht₀, z, hcyc⟩ := hDirEdgeTri he
    have hV_eq := hCycVertSet hcyc
    have hNcol : ¬ Collinear ℝ ({e.1, e.2, z} : Set R3) := by
      rw [← hV_eq]; exact hOri.2.2.1 t₀ ht₀
    have hDist := hNcolDistinct hNcol
    refine ⟨(hMemVertsIff M e.1).mpr ⟨t₀, ht₀, by rw [hV_eq]; simp⟩,
      (hMemVertsIff M e.2).mpr ⟨t₀, ht₀, by rw [hV_eq]; simp⟩,
      hDist.1, ?_⟩
    intro w hw hw_open
    obtain ⟨t₂, ht₂, hwt₂⟩ := (hMemVertsIff M w).mp hw
    rcases hw_open with ⟨a, b, ha, hb, hab, hw_eq⟩
    have hw_t₀ : w ∈ annTriSet t₀ := by
      dsimp only [annTriSet]; rw [hV_eq, hSubHullEq ({e.1, e.2, z} : Set R3) Set.Subset.rfl]
      exact ⟨a, b, 0, le_of_lt ha, le_of_lt hb, le_rfl, by linarith,
        fun _ => by simp, fun _ => by simp, fun h => absurd h (lt_irrefl 0),
        by rw [← hw_eq, zero_smul, add_zero]⟩
    have hw_t₂ : w ∈ annTriSet t₂ := subset_convexHull ℝ _ hwt₂
    have hw_inter : w ∈ convexHull ℝ
        (({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∩ ({t₀.1, t₀.2.1, t₀.2.2} : Set R3)) := by
      rw [← hOri.2.2.2.1 t₂ ht₂ t₀ ht₀]
      exact ⟨hw_t₂, hw_t₀⟩
    have hNcol₂ := hOri.2.2.1 t₂ ht₂
    have hw_in_t₀V : w ∈ ({e.1, e.2, z} : Set R3) := by
      rw [← hV_eq]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwt₂
      rcases hwt₂ with rfl | rfl | rfl
      · have hM := (hBaryMemHull hNcol₂ Set.inter_subset_left zero_le_one le_rfl le_rfl (by norm_num)).mp
          (by simpa using hw_inter)
        exact (hM.1 zero_lt_one).2
      · have hM := (hBaryMemHull hNcol₂ Set.inter_subset_left le_rfl zero_le_one le_rfl (by norm_num)).mp
          (by simpa using hw_inter)
        exact (hM.2.1 zero_lt_one).2
      · have hM := (hBaryMemHull hNcol₂ Set.inter_subset_left le_rfl le_rfl zero_le_one (by norm_num)).mp
          (by simpa using hw_inter)
        exact (hM.2.2 zero_lt_one).2
    have hw_vec : a • e.1 + b • e.2 + (0 : ℝ) • z = w := by simp [hw_eq]
    rcases hw_in_t₀V with rfl | rfl | rfl
    · have hU := hBaryUnique hNcol (by linarith : a + b + 0 = 1 + 0 + 0) (by simpa using hw_vec)
      linarith [hU.2.1]
    · have hU := hBaryUnique hNcol (by linarith : a + b + 0 = 0 + 1 + 0) (by simpa using hw_vec)
      linarith [hU.1]
    · have hU := hBaryUnique hNcol (by linarith : a + b + 0 = 0 + 0 + 1) (by simpa using hw_vec)
      linarith [hU.2.2]

  
  
  
  let linkFn : R3 → AnnTri3 → Option (R3 × R3) := fun v t =>
    if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
    else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
    else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
    else none

  have hLinkFn1 : ∀ (a b c : R3), linkFn a (a, b, c) = some (b, c) := by
    intro a b c
    dsimp [linkFn]
    simp

  have hLinkFn2 : ∀ {a b c : R3}, b ≠ a → linkFn b (a, b, c) = some (c, a) := by
    intro a b c hba
    dsimp [linkFn]
    simp [hba]

  have hLinkFn3 : ∀ {a b c : R3}, c ≠ a → c ≠ b → linkFn c (a, b, c) = some (a, b) := by
    intro a b c hca hcb
    dsimp [linkFn]
    simp [hca, hcb]

  have hLinkFnNone : ∀ {v a b c : R3}, v ≠ a → v ≠ b → v ≠ c → linkFn v (a, b, c) = none := by
    intro v a b c h1 h2 h3
    dsimp [linkFn]
    simp [h1, h2, h3]

  have hLinkFnCyc1 : ∀ {t : AnnTri3} {x y z : R3},
      x ≠ y → y ≠ z → z ≠ x →
      (t = (x, y, z) ∨ t = (y, z, x) ∨ t = (z, x, y)) →
      linkFn x t = some (y, z) ∧ linkFn y t = some (z, x) ∧ linkFn z t = some (x, y) := by
    intro t x y z hxy hyz hzx hcyc
    rcases hcyc with rfl | rfl | rfl
    · exact ⟨hLinkFn1 x y z, hLinkFn2 hxy.symm, hLinkFn3 hzx hyz.symm⟩
    · exact ⟨hLinkFn3 hxy hzx.symm, hLinkFn1 y z x, hLinkFn2 hyz.symm⟩
    · exact ⟨hLinkFn2 hzx.symm, hLinkFn3 hyz hxy.symm, hLinkFn1 z x y⟩

  let adjPairs : List R3 → List (R3 × R3) := fun L => L.zip L.tail

  have hAdjSnd : ∀ (u₀ : R3) (tl : List R3), (adjPairs (u₀ :: tl)).map Prod.snd = tl := by
    intro u₀ tl
    induction tl generalizing u₀ with
    | nil => rfl
    | cons y rest ih =>
      change ((u₀, y) :: adjPairs (y :: rest)).map Prod.snd = y :: rest
      exact congrArg (y :: ·) (ih y)

  have hAdjFst : ∀ (init : List R3) (u_last : R3),
      (adjPairs (init ++ [u_last])).map Prod.fst = init := by
    intro init u_last
    induction init with
    | nil => rfl
    | cons x rest ih =>
      cases rest with
      | nil => rfl
      | cons y r' =>
        change ((x, y) :: adjPairs ((y :: r') ++ [u_last])).map Prod.fst = x :: y :: r'
        exact congrArg (x :: ·) ih

  have hAdjMemSub : ∀ {L : List R3} {p : R3 × R3}, p ∈ adjPairs L → p.1 ∈ L ∧ p.2 ∈ L := by
    intro L
    induction L with
    | nil => intro p hp; cases hp
    | cons a rest ih =>
      cases rest with
      | nil => intro p hp; cases hp
      | cons b r' =>
        intro p hp
        change p ∈ (a, b) :: adjPairs (b :: r') at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨by simp, by simp⟩
        · exact ⟨List.mem_cons_of_mem a (ih hp').1, List.mem_cons_of_mem a (ih hp').2⟩

  have hAdjSplitAt : ∀ (L₁ : List R3) (x : R3) (L₂ : List R3),
      adjPairs (L₁ ++ x :: L₂) = adjPairs (L₁ ++ [x]) ++ adjPairs (x :: L₂) := by
    intro L₁ x L₂
    induction L₁ with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b r' =>
        change (a, b) :: adjPairs ((b :: r') ++ x :: L₂) =
          (a, b) :: (adjPairs ((b :: r') ++ [x]) ++ adjPairs (x :: L₂))
        exact congrArg ((a, b) :: ·) ih

  have hAdjInfix : ∀ (L : List R3) {x y : R3},
      (x, y) ∈ adjPairs L → ∃ L₁ L₂ : List R3, L = L₁ ++ x :: y :: L₂ := by
    intro L
    induction L with
    | nil => intro _ _ h; cases h
    | cons a rest ih =>
      cases rest with
      | nil => intro _ _ h; cases h
      | cons b r' =>
        intro x y h
        change (x, y) ∈ (a, b) :: adjPairs (b :: r') at h
        rcases List.mem_cons.mp h with hEq | hTail
        · cases hEq
          exact ⟨[], r', rfl⟩
        · obtain ⟨L₁', L₂', hEq'⟩ := ih hTail
          exact ⟨a :: L₁', L₂', by rw [hEq']; rfl⟩

  have hLinEqAdj : ∀ (us : List R3),
      ((List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(by omega), us[i.val + 1]'(by omega))) = adjPairs us := by
    intro us
    apply List.ext_getElem
    · simp [adjPairs, List.length_zip]
    · intro i h1 h2
      simp [adjPairs, List.getElem_zip, List.getElem_tail]

  have hCycEqAdj : ∀ (a : R3) (tl : List R3),
      let us := a :: tl
      ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
      adjPairs (us ++ [a]) := by
    intro a tl us
    apply List.ext_getElem
    · simp [us, adjPairs, List.length_zip]
    · intro i h1 h2
      have hi_lt : i < us.length := by simpa using h1
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast,
        adjPairs, List.getElem_zip, List.getElem_tail]
      refine Prod.ext (List.getElem_append_left hi_lt).symm ?_
      by_cases hi1 : i + 1 < us.length
      · have hmod : (i + 1) % us.length = i + 1 := Nat.mod_eq_of_lt hi1
        simp only [hmod]
        exact (List.getElem_append_left hi1).symm
      · have hi_eq : i + 1 = us.length := by omega
        have hmod : (i + 1) % us.length = 0 := by rw [hi_eq, Nat.mod_self]
        simp only [hmod]
        have h_rhs : (us ++ [a])[i + 1]'(by simp [us] at hi_lt ⊢; omega) = a := by
          rw [List.getElem_append_right (by omega)]
          have hsub : i + 1 - us.length = 0 := by omega
          simp [hsub]
        rw [h_rhs]
        rfl

  have hLinkDirEdges : ∀ {M : List AnnTri3},
      (∀ t ∈ M, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) →
      ∀ (v w : R3),
        ((v, w) ∈ annDirEdges M ↔ w ∈ (annLinkArrows M v).map Prod.fst) ∧
        ((w, v) ∈ annDirEdges M ↔ w ∈ (annLinkArrows M v).map Prod.snd) := by
    intro M hNcolM v w
    change ((v, w) ∈ M.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]) ↔
        w ∈ (M.filterMap (linkFn v)).map Prod.fst) ∧
      ((w, v) ∈ M.flatMap (fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]) ↔
        w ∈ (M.filterMap (linkFn v)).map Prod.snd)
    constructor
    · rw [List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨t, ht, hvw⟩
        rcases t with ⟨a, b, c⟩
        obtain ⟨hd12, hd23, hd31⟩ := hNcolDistinct (hNcolM (a, b, c) ht)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvw
        rcases hvw with h1 | h2 | h3
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h1
          exact ⟨(w, c), List.mem_filterMap.mpr ⟨(v, w, c), ht, hLinkFn1 v w c⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h2
          exact ⟨(w, a), List.mem_filterMap.mpr ⟨(a, v, w), ht, hLinkFn2 hd12.symm⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h3
          exact ⟨(w, b), List.mem_filterMap.mpr ⟨(w, b, v), ht, hLinkFn3 hd31 hd23.symm⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        rcases List.mem_filterMap.mp hp with ⟨⟨a, b, c⟩, ht, hopt⟩
        by_cases hv1 : v = a
        · subst hv1; rw [hLinkFn1] at hopt; cases hopt; exact ⟨(v, b, c), ht, by simp⟩
        · by_cases hv2 : v = b
          · subst hv2; rw [hLinkFn2 hv1] at hopt; cases hopt; exact ⟨(a, v, c), ht, by simp⟩
          · by_cases hv3 : v = c
            · subst hv3; rw [hLinkFn3 hv1 hv2] at hopt; cases hopt; exact ⟨(a, b, v), ht, by simp⟩
            · rw [hLinkFnNone hv1 hv2 hv3] at hopt; cases hopt
    · rw [List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨t, ht, hwv⟩
        rcases t with ⟨a, b, c⟩
        obtain ⟨hd12, hd23, hd31⟩ := hNcolDistinct (hNcolM (a, b, c) ht)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hwv
        rcases hwv with h1 | h2 | h3
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h1
          exact ⟨(c, w), List.mem_filterMap.mpr ⟨(w, v, c), ht, hLinkFn2 hd12.symm⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h2
          exact ⟨(a, w), List.mem_filterMap.mpr ⟨(a, w, v), ht, hLinkFn3 hd31 hd23.symm⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h3
          exact ⟨(b, w), List.mem_filterMap.mpr ⟨(v, b, w), ht, hLinkFn1 v b w⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        rcases List.mem_filterMap.mp hp with ⟨⟨a, b, c⟩, ht, hopt⟩
        by_cases hv1 : v = a
        · subst hv1; rw [hLinkFn1] at hopt; cases hopt; exact ⟨(v, b, c), ht, by simp⟩
        · by_cases hv2 : v = b
          · subst hv2; rw [hLinkFn2 hv1] at hopt; cases hopt; exact ⟨(a, v, c), ht, by simp⟩
          · by_cases hv3 : v = c
            · subst hv3; rw [hLinkFn3 hv1 hv2] at hopt; cases hopt; exact ⟨(a, b, v), ht, by simp⟩
            · rw [hLinkFnNone hv1 hv2 hv3] at hopt; cases hopt

  have hVertFanBdryDichotomy : ∀ {M : List AnnTri3},
      IsOrientedTriSurf2 M →
      ∀ v ∈ annSurfVerts M,
        (∀ w : R3, (v, w) ∈ annDirEdges M ↔ (w, v) ∈ annDirEdges M) ∨
        (∃ (u₀ u_last : R3) (mid : List R3),
          let us := u₀ :: (mid ++ [u_last])
          us.Nodup ∧
          v ∉ us ∧
          (annLinkArrows M v).Perm (adjPairs us) ∧
          (v, u₀) ∈ annBdryEdges M ∧
          (u_last, v) ∈ annBdryEdges M ∧
          (∀ w : R3, (v, w) ∈ annBdryEdges M → w = u₀) ∧
          (∀ w : R3, (w, v) ∈ annBdryEdges M → w = u_last) ∧
          (∀ w : R3, (v, w) ∈ annDirEdges M ↔ w = u₀ ∨ w ∈ mid) ∧
          (∀ w : R3, (w, v) ∈ annDirEdges M ↔ w ∈ mid ∨ w = u_last)) := by
    intro M hOri v hv
    obtain ⟨us, hNodup_us, hv_not_us, hFanBranch⟩ := hOri.2.2.2.2 v hv
    rcases hFanBranch with ⟨hLen3, hPermCyc⟩ | ⟨hLen2, hPermLin⟩
    · left
      cases us with
      | nil => simp at hLen3
      | cons a tl =>
        rw [hCycEqAdj a tl] at hPermCyc
        have hFstPerm : ((annLinkArrows M v).map Prod.fst).Perm (a :: tl) := by
          simpa only [hAdjFst (a :: tl) a] using hPermCyc.map Prod.fst
        have hSndPerm : ((annLinkArrows M v).map Prod.snd).Perm (tl ++ [a]) := by
          simpa only [List.cons_append, hAdjSnd a (tl ++ [a])] using hPermCyc.map Prod.snd
        intro w
        rw [(hLinkDirEdges hOri.2.2.1 v w).1, (hLinkDirEdges hOri.2.2.1 v w).2,
          hFstPerm.mem_iff, hSndPerm.mem_iff, List.mem_append, List.mem_singleton, List.mem_cons]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
    · right
      cases us with
      | nil => simp at hLen2
      | cons u₀ tl =>
        have htl_ne : tl ≠ [] := by intro h; subst h; simp at hLen2
        let mid : List R3 := tl.dropLast
        let u_last : R3 := tl.getLast htl_ne
        have htl_eq : tl = mid ++ [u_last] := (List.dropLast_append_getLast htl_ne).symm
        rw [hLinEqAdj (u₀ :: tl)] at hPermLin
        have hPermLin' : (annLinkArrows M v).Perm (adjPairs (u₀ :: (mid ++ [u_last]))) := by
          rwa [← htl_eq]
        have hFstPerm : ((annLinkArrows M v).map Prod.fst).Perm (u₀ :: mid) := by
          have hEq : u₀ :: tl = (u₀ :: mid) ++ [u_last] := by rw [htl_eq]; rfl
          rw [hEq] at hPermLin
          simpa only [hAdjFst (u₀ :: mid) u_last] using hPermLin.map Prod.fst
        have hSndPerm : ((annLinkArrows M v).map Prod.snd).Perm (mid ++ [u_last]) := by
          have h1 := hPermLin.map Prod.snd
          rw [hAdjSnd u₀ tl, htl_eq] at h1
          exact h1
        have hNodup' : (u₀ :: (mid ++ [u_last])).Nodup := by rwa [← htl_eq]
        have hv_not' : v ∉ u₀ :: (mid ++ [u_last]) := by rwa [← htl_eq]
        obtain ⟨hu₀_nmem, hNodup_tl⟩ := List.nodup_cons.mp hNodup'
        have hu₀_not_mid : u₀ ∉ mid := fun hm => hu₀_nmem (List.mem_append_left _ hm)
        have hu₀_ne_last : u₀ ≠ u_last := fun heq => hu₀_nmem (by simp [heq])
        have hlast_not_mid : u_last ∉ mid := by
          obtain ⟨_, _, hDisj⟩ := List.nodup_append.mp hNodup_tl
          exact fun hm => hDisj u_last hm u_last (List.mem_singleton_self _) rfl
        have hOutIff : ∀ w : R3, (v, w) ∈ annDirEdges M ↔ w = u₀ ∨ w ∈ mid := by
          intro w
          rw [(hLinkDirEdges hOri.2.2.1 v w).1, hFstPerm.mem_iff, List.mem_cons]
        have hInIff : ∀ w : R3, (w, v) ∈ annDirEdges M ↔ w ∈ mid ∨ w = u_last := by
          intro w
          rw [(hLinkDirEdges hOri.2.2.1 v w).2, hSndPerm.mem_iff, List.mem_append, List.mem_singleton]
        refine ⟨u₀, u_last, mid, hNodup', hv_not', hPermLin', ?_, ?_, ?_, ?_, hOutIff, hInIff⟩
        · rw [hBdryEdgesIff, hOutIff, hInIff]
          exact ⟨Or.inl rfl, fun h => h.elim hu₀_not_mid hu₀_ne_last⟩
        · rw [hBdryEdgesIff, hInIff, hOutIff]
          exact ⟨Or.inr rfl, fun h => h.elim (fun heq => hu₀_ne_last heq.symm) hlast_not_mid⟩
        · intro w hw
          rw [hBdryEdgesIff, hOutIff, hInIff] at hw
          rcases hw.1 with rfl | hmid
          · rfl
          · exact False.elim (hw.2 (Or.inl hmid))
        · intro w hw
          rw [hBdryEdgesIff, hInIff, hOutIff] at hw
          rcases hw.1 with hmid | rfl
          · exact False.elim (hw.2 (Or.inr hmid))
          · rfl

  
  have hDisjOpen_ref : ∀ e₁ ∈ annBdryEdges S, ∀ e₂ ∈ annBdryEdges S, e₁ ≠ e₂ →
      Disjoint (openSegment ℝ e₁.1 e₁.2) (openSegment ℝ e₂.1 e₂.2) := by
    intro e₁ he₁ e₂ he₂ he₁₂
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨he₁_dir, _⟩ := (hBdryEdgesIff S e₁).mp he₁
    obtain ⟨he₂_dir, he₂_nrev⟩ := (hBdryEdgesIff S e₂).mp he₂
    obtain ⟨t₁, ht₁, c₁, hcyc₁⟩ := hDirEdgeTri he₁_dir
    obtain ⟨t₂, ht₂, c₂, hcyc₂⟩ := hDirEdgeTri he₂_dir
    have hV₁ := hCycVertSet hcyc₁
    have hV₂ := hCycVertSet hcyc₂
    have hNcol₁ : ¬ Collinear ℝ ({e₁.1, e₁.2, c₁} : Set R3) := by
      rw [← hV₁]; exact hOri_S.2.2.1 t₁ ht₁
    have hNcol₂ : ¬ Collinear ℝ ({e₂.1, e₂.2, c₂} : Set R3) := by
      rw [← hV₂]; exact hOri_S.2.2.1 t₂ ht₂
    rcases hz₁ with ⟨a₁, b₁, ha₁, hb₁, hab₁, hz₁_eq⟩
    rcases hz₂ with ⟨a₂, b₂, ha₂, hb₂, hab₂, hz₂_eq⟩
    have hz_t₁ : z ∈ annTriSet t₁ := by
      dsimp only [annTriSet]; rw [hV₁, hSubHullEq ({e₁.1, e₁.2, c₁} : Set R3) Set.Subset.rfl]
      exact ⟨a₁, b₁, 0, le_of_lt ha₁, le_of_lt hb₁, le_rfl, by linarith,
        fun _ => by simp, fun _ => by simp, fun h => absurd h (lt_irrefl 0),
        by rw [← hz₁_eq, zero_smul, add_zero]⟩
    have hz_t₂ : z ∈ annTriSet t₂ := by
      dsimp only [annTriSet]; rw [hV₂, hSubHullEq ({e₂.1, e₂.2, c₂} : Set R3) Set.Subset.rfl]
      exact ⟨a₂, b₂, 0, le_of_lt ha₂, le_of_lt hb₂, le_rfl, by linarith,
        fun _ => by simp, fun _ => by simp, fun h => absurd h (lt_irrefl 0),
        by rw [← hz₂_eq, zero_smul, add_zero]⟩
    have hz_inter : a₁ • e₁.1 + b₁ • e₁.2 + (0 : ℝ) • c₁ ∈
        convexHull ℝ (({e₁.1, e₁.2, c₁} : Set R3) ∩ ({e₂.1, e₂.2, c₂} : Set R3)) := by
      rw [zero_smul, add_zero, hz₁_eq, ← hV₁, ← hV₂, ← hOri_S.2.2.2.1 t₁ ht₁ t₂ ht₂]
      exact ⟨hz_t₁, hz_t₂⟩
    have hSupp₁ := (hBaryMemHull hNcol₁ Set.inter_subset_left
      (le_of_lt ha₁) (le_of_lt hb₁) le_rfl (by linarith)).mp hz_inter
    have he11_in : e₁.1 ∈ ({e₂.1, e₂.2, c₂} : Set R3) := (hSupp₁.1 ha₁).2
    have he12_in : e₁.2 ∈ ({e₂.1, e₂.2, c₂} : Set R3) := (hSupp₁.2.1 hb₁).2
    have he₁_neq : e₁.1 ≠ e₁.2 := (hNcolDistinct hNcol₁).1
    have hEqVec : a₁ • e₁.1 + b₁ • e₁.2 = a₂ • e₂.1 + b₂ • e₂.2 + (0 : ℝ) • c₂ := by
      rw [hz₁_eq, hz₂_eq, zero_smul, add_zero]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he11_in he12_in
    rcases he11_in with h11_a | h11_b | h11_c
    · rcases he12_in with h12_a | h12_b | h12_c
      · exact he₁_neq (h11_a.trans h12_a.symm)
      · exact he₁₂ (Prod.ext h11_a h12_b)
      · rw [h11_a, h12_c] at hEqVec
        have hU := hBaryUnique hNcol₂ (by linarith : a₁ + 0 + b₁ = a₂ + b₂ + 0)
          (by calc a₁ • e₂.1 + (0 : ℝ) • e₂.2 + b₁ • c₂ = a₁ • e₂.1 + b₁ • c₂ := by module
            _ = a₂ • e₂.1 + b₂ • e₂.2 + (0 : ℝ) • c₂ := hEqVec)
        linarith [hU.2.2]
    · rcases he12_in with h12_a | h12_b | h12_c
      · exact he₂_nrev (by
          have hEqSwap : (e₂.2, e₂.1) = e₁ := Prod.ext h11_b.symm h12_a.symm
          rwa [hEqSwap])
      · exact he₁_neq (h11_b.trans h12_b.symm)
      · rw [h11_b, h12_c] at hEqVec
        have hU := hBaryUnique hNcol₂ (by linarith : 0 + a₁ + b₁ = a₂ + b₂ + 0)
          (by calc (0 : ℝ) • e₂.1 + a₁ • e₂.2 + b₁ • c₂ = a₁ • e₂.2 + b₁ • c₂ := by module
            _ = a₂ • e₂.1 + b₂ • e₂.2 + (0 : ℝ) • c₂ := hEqVec)
        linarith [hU.2.2]
    · rcases he12_in with h12_a | h12_b | h12_c
      · rw [h11_c, h12_a] at hEqVec
        have hU := hBaryUnique hNcol₂ (by linarith : b₁ + 0 + a₁ = a₂ + b₂ + 0)
          (by calc b₁ • e₂.1 + (0 : ℝ) • e₂.2 + a₁ • c₂ = a₁ • c₂ + b₁ • e₂.1 := by module
            _ = a₂ • e₂.1 + b₂ • e₂.2 + (0 : ℝ) • c₂ := hEqVec)
        linarith [hU.2.2]
      · rw [h11_c, h12_b] at hEqVec
        have hU := hBaryUnique hNcol₂ (by linarith : 0 + b₁ + a₁ = a₂ + b₂ + 0)
          (by calc (0 : ℝ) • e₂.1 + b₁ • e₂.2 + a₁ • c₂ = a₁ • c₂ + b₁ • e₂.2 := by module
            _ = a₂ • e₂.1 + b₂ • e₂.2 + (0 : ℝ) • c₂ := hEqVec)
        linarith [hU.2.2]
      · exact he₁_neq (h11_c.trans h12_c.symm)

  
  have hDirAppend : annDirEdges (S ++ K_ext) = annDirEdges S ++ annDirEdges K_ext :=
    List.flatMap_append

  have hDisjDir : ∀ e ∈ annDirEdges S, e ∉ annDirEdges K_ext := by
    have hNd := hOri_pre.2.1
    rw [hDirAppend, List.nodup_append] at hNd
    exact fun e heS heK => hNd.2.2 e heS e heK rfl

  have hRevInBdryK : ∀ e₀ ∈ annBdryEdges S, (e₀.2, e₀.1) ∈ annBdryEdges K_ext := by
    intro e₀ he₀
    obtain ⟨he₀_dir, _⟩ := (hBdryEdgesIff S e₀).mp he₀
    obtain ⟨t₁, ht₁, c₁, hcyc₁⟩ := hDirEdgeTri he₀_dir
    have hV₁ := hCycVertSet hcyc₁
    have hNcol₁ : ¬ Collinear ℝ ({e₀.1, e₀.2, c₁} : Set R3) := by
      rw [← hV₁]; exact hOri_S.2.2.1 t₁ ht₁
    let m : R3 := (1 / 2 : ℝ) • e₀.1 + (1 / 2 : ℝ) • e₀.2
    have hm_seg : m ∈ segment ℝ e₀.1 e₀.2 :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_bdryS : m ∈ annBdryCarrier S := ⟨e₀, he₀, hm_seg⟩
    rw [← hInter_S_Kext] at hm_bdryS
    rcases hm_bdryS.2 with ⟨t₂, ht₂, hm_t₂⟩
    have hm_t₁ : m ∈ annTriSet t₁ := by
      dsimp only [annTriSet]; rw [hV₁]
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hm_seg
    have hm_inter : (1 / 2 : ℝ) • e₀.1 + (1 / 2 : ℝ) • e₀.2 + (0 : ℝ) • c₁ ∈
        convexHull ℝ (({e₀.1, e₀.2, c₁} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      rw [zero_smul, add_zero, ← hV₁,
        ← hOri_pre.2.2.2.1 t₁ (List.mem_append_left _ ht₁) t₂ (List.mem_append_right _ ht₂)]
      exact ⟨hm_t₁, hm_t₂⟩
    have hSupp := (hBaryMemHull hNcol₁ Set.inter_subset_left
      (by norm_num) (by norm_num) le_rfl (by norm_num)).mp hm_inter
    have hp_in : e₀.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := (hSupp.1 (by norm_num)).2
    have hq_in : e₀.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := (hSupp.2.1 (by norm_num)).2
    have hpq_ne : e₀.1 ≠ e₀.2 := (hNcolDistinct hNcol₁).1
    have he₀_not_K : e₀ ∉ annDirEdges K_ext := hDisjDir e₀ he₀_dir
    rcases hTwoVertsGiveDirEdge ht₂ hp_in hq_in hpq_ne with h_fwd | h_rev
    · exact False.elim (he₀_not_K h_fwd)
    · exact (hBdryEdgesIff K_ext (e₀.2, e₀.1)).mpr ⟨h_rev, he₀_not_K⟩

  have hBdryPreInDirK : ∀ e ∈ annBdryEdges (S ++ K_ext), e ∈ annDirEdges K_ext := by
    intro e he
    obtain ⟨he_dir, he_nrev⟩ := (hBdryEdgesIff (S ++ K_ext) e).mp he
    rw [hDirAppend, List.mem_append] at he_dir he_nrev
    rcases he_dir with heS | heK
    · exfalso
      have he_bdryS : e ∈ annBdryEdges S :=
        (hBdryEdgesIff S e).mpr ⟨heS, fun h => he_nrev (Or.inl h)⟩
      exact he_nrev (Or.inr ((hBdryEdgesIff K_ext _).mp (hRevInBdryK e he_bdryS)).1)
    · exact heK

  
  have hSub_A2 : annBdryCarrier (S ++ K_ext) ⊆ annSurfCarrier K_ext := by
    rintro y ⟨e, he, hy_seg⟩
    obtain ⟨t, ht, z, hcyc⟩ := hDirEdgeTri (hBdryPreInDirK e he)
    have hV := hCycVertSet hcyc
    refine ⟨t, ht, ?_⟩
    dsimp only [annTriSet]; rw [hV]
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hy_seg

  
  have hPerm_Kext : (annBdryEdges K_ext).Perm
      (annBdryEdges (S ++ K_ext) ++ (annBdryEdges S).map Prod.swap) := by
    have hNd_lhs : (annBdryEdges K_ext).Nodup := hOri_Kext.2.1.filter _
    have hNd_pre : (annBdryEdges (S ++ K_ext)).Nodup := hOri_pre.2.1.filter _
    have hNd_swap : ((annBdryEdges S).map Prod.swap).Nodup :=
      (hOri_S.2.1.filter _).map Prod.swap_injective
    have hNd_rhs : (annBdryEdges (S ++ K_ext) ++ (annBdryEdges S).map Prod.swap).Nodup := by
      refine List.nodup_append.mpr ⟨hNd_pre, hNd_swap, ?_⟩
      intro e₁ he₁ e₂ he₂ hEq
      subst hEq
      rcases List.mem_map.mp he₂ with ⟨e₀, he₀, rfl⟩
      obtain ⟨_, he_nrev⟩ := (hBdryEdgesIff (S ++ K_ext) e₀.swap).mp he₁
      exact he_nrev (by
        rw [hDirAppend, List.mem_append]
        exact Or.inl ((hBdryEdgesIff S e₀).mp he₀).1)
    rw [List.perm_ext_iff_of_nodup hNd_lhs hNd_rhs]
    intro e
    rw [List.mem_append, List.mem_map]
    constructor
    · intro heK_b
      obtain ⟨heK_dir, heK_nrev⟩ := (hBdryEdgesIff K_ext e).mp heK_b
      by_cases hrevS : (e.2, e.1) ∈ annDirEdges S
      · right
        refine ⟨(e.2, e.1), (hBdryEdgesIff S (e.2, e.1)).mpr ⟨hrevS, ?_⟩, by cases e; rfl⟩
        exact fun heS => hDisjDir e heS heK_dir
      · left
        rw [hBdryEdgesIff, hDirAppend, List.mem_append, List.mem_append]
        exact ⟨Or.inr heK_dir, fun h => h.elim hrevS heK_nrev⟩
    · rintro (he_pre | ⟨e₀, he₀, rfl⟩)
      · have heK_dir := hBdryPreInDirK e he_pre
        obtain ⟨_, he_nrev⟩ := (hBdryEdgesIff (S ++ K_ext) e).mp he_pre
        rw [hDirAppend, List.mem_append] at he_nrev
        exact (hBdryEdgesIff K_ext e).mpr ⟨heK_dir, fun h => he_nrev (Or.inr h)⟩
      · exact hRevInBdryK e₀ he₀

  
  have hVerts_KS : ∀ v ∈ annSurfVerts K_ext, v ∈ annBdryCarrier S → v ∈ annSurfVerts S := by
    intro v hvK hvBdryS
    obtain ⟨t₂, ht₂, hvt₂⟩ := (hMemVertsIff K_ext v).mp hvK
    have hvCarS : v ∈ annSurfCarrier S := by
      rw [← hInter_S_Kext] at hvBdryS; exact hvBdryS.1
    rcases hvCarS with ⟨t₁, ht₁, hvt₁⟩
    have hv_inter : v ∈ convexHull ℝ
        (({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∩ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)) := by
      rw [← hOri_pre.2.2.2.1 t₂ (List.mem_append_right _ ht₂) t₁ (List.mem_append_left _ ht₁)]
      exact ⟨subset_convexHull ℝ _ hvt₂, hvt₁⟩
    have hNcol₂ := hOri_Kext.2.2.1 t₂ ht₂
    have hv_in_t₁ : v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvt₂
      rcases hvt₂ with rfl | rfl | rfl
      · exact ((hBaryMemHull hNcol₂ Set.inter_subset_left zero_le_one le_rfl le_rfl (by norm_num)).mp
          (by simpa using hv_inter)).1 zero_lt_one |>.2
      · exact ((hBaryMemHull hNcol₂ Set.inter_subset_left le_rfl zero_le_one le_rfl (by norm_num)).mp
          (by simpa using hv_inter)).2.1 zero_lt_one |>.2
      · exact ((hBaryMemHull hNcol₂ Set.inter_subset_left le_rfl le_rfl zero_le_one (by norm_num)).mp
          (by simpa using hv_inter)).2.2 zero_lt_one |>.2
    exact (hMemVertsIff S v).mpr ⟨t₁, ht₁, hv_in_t₁⟩

  
  have hSharedVertProps : ∀ v : R3,
      v ∈ annSurfVerts S → v ∈ annSurfVerts K_ext →
      v ∈ (annBdryEdges S).map Prod.fst ∧
      (∀ w : R3, (v, w) ∈ annDirEdges (S ++ K_ext) ↔ (w, v) ∈ annDirEdges (S ++ K_ext)) := by
    intro v hvS hvK
    have hvBdryS : v ∈ annBdryCarrier S := by
      rw [← hInter_S_Kext]
      exact ⟨hVertInCarrier hvS, hVertInCarrier hvK⟩
    rcases hvBdryS with ⟨e_b, he_b, hv_seg⟩
    obtain ⟨he_b_dir, he_b_nrev⟩ := (hBdryEdgesIff S e_b).mp he_b
    have hv_nopen : v ∉ openSegment ℝ e_b.1 e_b.2 := (hDirEdgeProps hOri_S e_b he_b_dir).2.2.2 v hvS
    have hv_end : v = e_b.1 ∨ v = e_b.2 := by
      by_cases h1 : e_b.1 = v
      · exact Or.inl h1.symm
      · by_cases h2 : e_b.2 = v
        · exact Or.inr h2.symm
        · exact False.elim (hv_nopen (mem_openSegment_of_ne_left_right h1 h2 hv_seg))
    rcases hVertFanBdryDichotomy hOri_S v hvS with
      hCycS | ⟨u₀, u_last, mid_S, _, _, _, hv_u₀_S, hlast_v_S, _, _, hOutS, hInS⟩
    · exfalso
      rcases hv_end with rfl | rfl
      · exact he_b_nrev ((hCycS e_b.2).mp he_b_dir)
      · exact he_b_nrev ((hCycS e_b.1).mpr he_b_dir)
    · have hu₀_v_K : (u₀, v) ∈ annBdryEdges K_ext := hRevInBdryK (v, u₀) hv_u₀_S
      have hv_last_K : (v, u_last) ∈ annBdryEdges K_ext := hRevInBdryK (u_last, v) hlast_v_S
      rcases hVertFanBdryDichotomy hOri_Kext v hvK with
        hCycK | ⟨k₀, k_last, mid_K, _, _, _, _, _, hUniqOutK, hUniqInK, hOutK, hInK⟩
      · exfalso
        obtain ⟨h_dir, h_nrev⟩ := (hBdryEdgesIff K_ext (v, u_last)).mp hv_last_K
        exact h_nrev ((hCycK u_last).mp h_dir)
      · have hk₀_eq : u_last = k₀ := hUniqOutK u_last hv_last_K
        have hklast_eq : u₀ = k_last := hUniqInK u₀ hu₀_v_K
        subst hk₀_eq; subst hklast_eq
        refine ⟨List.mem_map.mpr ⟨(v, u₀), hv_u₀_S, rfl⟩, fun w => ?_⟩
        rw [hDirAppend, List.mem_append, List.mem_append, hOutS w, hOutK w, hInS w, hInK w]
        constructor
        · rintro ((rfl | hmS) | (rfl | hmK))
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inl hmS)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inl hmK)
        · rintro ((hmS | rfl) | (hmK | rfl))
          · exact Or.inl (Or.inr hmS)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hmK)
          · exact Or.inl (Or.inl rfl)

  
  have hDisj_A1 : Disjoint (annSurfCarrier S) (annBdryCarrier (S ++ K_ext)) := by
    rw [Set.disjoint_left]
    rintro y ⟨t_S, ht_S, hy_S⟩ ⟨e, he_pre, hy_seg⟩
    have heK_dir := hBdryPreInDirK e he_pre
    obtain ⟨t_K, ht_K, c_K, hcyc_K⟩ := hDirEdgeTri heK_dir
    have hVK := hCycVertSet hcyc_K
    have hNcolK : ¬ Collinear ℝ ({e.1, e.2, c_K} : Set R3) := by
      rw [← hVK]; exact hOri_Kext.2.2.1 t_K ht_K
    rcases hy_seg with ⟨a, b, ha, hb, hab, rfl⟩
    have hy_K : a • e.1 + b • e.2 ∈ annTriSet t_K := by
      dsimp only [annTriSet]; rw [hVK]
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        ⟨a, b, ha, hb, hab, rfl⟩
    have hy_inter : a • e.1 + b • e.2 + (0 : ℝ) • c_K ∈
        convexHull ℝ (({e.1, e.2, c_K} : Set R3) ∩ ({t_S.1, t_S.2.1, t_S.2.2} : Set R3)) := by
      rw [zero_smul, add_zero, ← hVK,
        ← hOri_pre.2.2.2.1 t_K (List.mem_append_right _ ht_K) t_S (List.mem_append_left _ ht_S)]
      exact ⟨hy_K, hy_S⟩
    have hSupp := (hBaryMemHull hNcolK Set.inter_subset_left ha hb le_rfl (by linarith)).mp hy_inter
    obtain ⟨he_dir_pre, he_nrev_pre⟩ := (hBdryEdgesIff (S ++ K_ext) e).mp he_pre
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      have he2_S : e.2 ∈ annSurfVerts S :=
        (hMemVertsIff S e.2).mpr ⟨t_S, ht_S, (hSupp.2.1 hb_pos).2⟩
      have he2_K : e.2 ∈ annSurfVerts K_ext := (hDirEdgeProps hOri_Kext e heK_dir).2.1
      exact he_nrev_pre (((hSharedVertProps e.2 he2_S he2_K).2 e.1).mpr he_dir_pre)
    · have he1_S : e.1 ∈ annSurfVerts S :=
        (hMemVertsIff S e.1).mpr ⟨t_S, ht_S, (hSupp.1 ha_pos).2⟩
      have he1_K : e.1 ∈ annSurfVerts K_ext := (hDirEdgeProps hOri_Kext e heK_dir).1
      exact he_nrev_pre (((hSharedVertProps e.1 he1_S he1_K).2 e.2).mp he_dir_pre)

  
  have hChi_A3 : annNegTwoChi (S ++ K_ext) = annNegTwoChi S + annNegTwoChi K_ext := by
    letI : DecidableEq R3 := Classical.decEq R3
    have hNodup_fstBS : ((annBdryEdges S).map Prod.fst).Nodup := by
      refine List.Nodup.map_on (fun e₁ he₁ e₂ he₂ hEq1 => ?_) (hOri_S.2.1.filter _)
      have hv : e₁.1 ∈ annSurfVerts S :=
        (hDirEdgeProps hOri_S e₁ ((hBdryEdgesIff S e₁).mp he₁).1).1
      rcases hVertFanBdryDichotomy hOri_S e₁.1 hv with
        hCyc | ⟨u₀, _, _, _, _, _, _, _, hUniqOut, _, _, _⟩
      · exfalso
        obtain ⟨hd, hnr⟩ := (hBdryEdgesIff S e₁).mp he₁
        exact hnr ((hCyc e₁.2).mp hd)
      · have h21 : e₁.2 = u₀ := hUniqOut e₁.2 he₁
        have he₂' : (e₁.1, e₂.2) ∈ annBdryEdges S := by rwa [hEq1]
        have h22 : e₂.2 = u₀ := hUniqOut e₂.2 he₂'
        exact Prod.ext hEq1 (h21.trans h22.symm)
    let FS : Finset R3 := (annSurfVerts S).toFinset
    let FK : Finset R3 := (annSurfVerts K_ext).toFinset
    let FPre : Finset R3 := (annSurfVerts (S ++ K_ext)).toFinset
    let FB : Finset R3 := ((annBdryEdges S).map Prod.fst).toFinset
    have hUnionEq : FS ∪ FK = FPre := by
      ext v
      simp only [FS, FK, FPre, Finset.mem_union, List.mem_toFinset,
        hMemVertsIff, List.mem_append]
      constructor
      · rintro (⟨t, ht, hv⟩ | ⟨t, ht, hv⟩)
        · exact ⟨t, Or.inl ht, hv⟩
        · exact ⟨t, Or.inr ht, hv⟩
      · rintro ⟨t, ht | ht, hv⟩
        · exact Or.inl ⟨t, ht, hv⟩
        · exact Or.inr ⟨t, ht, hv⟩
    have hInterEq : FS ∩ FK = FB := by
      ext v
      simp only [FS, FK, FB, Finset.mem_inter, List.mem_toFinset]
      constructor
      · rintro ⟨hvS, hvK⟩
        exact (hSharedVertProps v hvS hvK).1
      · intro hvB
        rcases List.mem_map.mp hvB with ⟨e₀, he₀, rfl⟩
        have hvS : e₀.1 ∈ annSurfVerts S :=
          (hDirEdgeProps hOri_S e₀ ((hBdryEdgesIff S e₀).mp he₀).1).1
        have hvK : e₀.1 ∈ annSurfVerts K_ext :=
          (hDirEdgeProps hOri_Kext (e₀.2, e₀.1)
            ((hBdryEdgesIff K_ext _).mp (hRevInBdryK e₀ he₀)).1).2.1
        exact ⟨hvS, hvK⟩
    have hCardV : (annSurfVerts (S ++ K_ext)).length + (annBdryEdges S).length =
        (annSurfVerts S).length + (annSurfVerts K_ext).length := by
      have hc := Finset.card_union_add_card_inter FS FK
      rw [hUnionEq, hInterEq] at hc
      have cS : FS.card = (annSurfVerts S).length :=
        List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)
      have cK : FK.card = (annSurfVerts K_ext).length :=
        List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)
      have cP : FPre.card = (annSurfVerts (S ++ K_ext)).length :=
        List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)
      have cB : FB.card = (annBdryEdges S).length := by
        rw [List.toFinset_card_of_nodup hNodup_fstBS, List.length_map]
      omega
    have hCardB : (annBdryEdges K_ext).length =
        (annBdryEdges (S ++ K_ext)).length + (annBdryEdges S).length := by
      have hl := hPerm_Kext.length_eq
      rw [List.length_append, List.length_map] at hl
      exact hl
    have hCardT : (S ++ K_ext).length = S.length + K_ext.length := List.length_append
    dsimp only [annNegTwoChi]
    omega

  
  
  
  have hSegSplitUnion : ∀ {x y u : R3},
      u ∈ openSegment ℝ x y →
      segment ℝ x u ∪ segment ℝ u y = segment ℝ x y := by
    intro x y u ⟨α, β, hα, hβ, hαβ, hu_eq⟩
    apply Set.Subset.antisymm
    · have hu_seg : u ∈ segment ℝ x y := openSegment_subset_segment ℝ x y ⟨α, β, hα, hβ, hαβ, hu_eq⟩
      rintro p (hp | hp)
      · exact (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hu_seg hp
      · exact (convex_segment x y).segment_subset hu_seg (right_mem_segment ℝ x y) hp
    · rintro p ⟨a, b, ha, hb, hab, rfl⟩
      rcases le_total b β with hb_le | hb_ge
      · left
        let s : ℝ := b / β
        have hs0 : 0 ≤ s := div_nonneg hb (le_of_lt hβ)
        have hs1 : 0 ≤ 1 - s := by
          have hs_le : s ≤ 1 := by
            have hmul : s * β = b := div_mul_cancel₀ b (ne_of_gt hβ)
            nlinarith
          linarith
        refine ⟨1 - s, s, hs1, hs0, by ring, ?_⟩
        have hsβ : s * β = b := div_mul_cancel₀ b (ne_of_gt hβ)
        have hsα : 1 - s + s * α = a := by
          calc 1 - s + s * α = 1 - s * (1 - α) := by ring
            _ = 1 - s * β := by rw [show 1 - α = β by linarith]
            _ = 1 - b := by rw [hsβ]
            _ = a := by linarith
        calc (1 - s) • x + s • u
            = (1 - s) • x + s • (α • x + β • y) := by rw [← hu_eq]
          _ = (1 - s + s * α) • x + (s * β) • y := by module
          _ = a • x + b • y := by rw [hsα, hsβ]
      · right
        let s : ℝ := a / α
        have ha_le : a ≤ α := by linarith
        have hs0 : 0 ≤ s := div_nonneg ha (le_of_lt hα)
        have hs1 : 0 ≤ 1 - s := by
          have hs_le : s ≤ 1 := by
            have hmul : s * α = a := div_mul_cancel₀ a (ne_of_gt hα)
            nlinarith
          linarith
        refine ⟨s, 1 - s, hs0, hs1, by ring, ?_⟩
        have hsα : s * α = a := div_mul_cancel₀ a (ne_of_gt hα)
        have hsβ : s * β + (1 - s) = b := by
          calc s * β + (1 - s) = 1 - s * (1 - β) := by ring
            _ = 1 - s * α := by rw [show 1 - β = α by linarith]
            _ = 1 - a := by rw [hsα]
            _ = b := by linarith
        calc s • u + (1 - s) • y
            = s • (α • x + β • y) + (1 - s) • y := by rw [← hu_eq]
          _ = (s * α) • x + (s * β + (1 - s)) • y := by module
          _ = a • x + b • y := by rw [hsα, hsβ]

  have hSnocInj : ∀ {l₁ l₂ : List R3} {a b : R3},
      l₁ ++ [a] = l₂ ++ [b] → l₁ = l₂ ∧ a = b := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ a b h
      cases l₂ with
      | nil => simp at h; exact ⟨rfl, h⟩
      | cons y ys =>
        exfalso
        have hl := congrArg List.length h
        simp at hl
    | cons x xs ih =>
      intro l₂ a b h
      cases l₂ with
      | nil =>
        exfalso
        have hl := congrArg List.length h
        simp at hl
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, htail⟩ := h
        obtain ⟨rfl, rfl⟩ := ih htail
        exact ⟨rfl, rfl⟩

  have hOneStepStellarSplit : ∀ (K K₁ K₂ : List AnnTri3) (t₀ : AnnTri3)
      (x y z u : R3) (B_keep : List (R3 × R3)),
      IsOrientedTriSurf2 K →
      K = K₁ ++ t₀ :: K₂ →
      (t₀ = (x, y, z) ∨ t₀ = (y, z, x) ∨ t₀ = (z, x, y)) →
      (x, y) ∈ annBdryEdges K →
      (annBdryEdges K).Perm ((x, y) :: B_keep) →
      u ∉ annSurfVerts K →
      u ∈ openSegment ℝ x y →
      (let K' : List AnnTri3 := (x, u, z) :: (u, y, z) :: (K₁ ++ K₂)
       IsOrientedTriSurf2 K' ∧
       annTriSet (x, u, z) ⊆ annTriSet t₀ ∧
       annTriSet (u, y, z) ⊆ annTriSet t₀ ∧
       annSurfCarrier K' = annSurfCarrier K ∧
       annBdryCarrier K' = annBdryCarrier K ∧
       annNegTwoChi K' = annNegTwoChi K ∧
       (annBdryEdges K').Perm ((x, u) :: (u, y) :: B_keep) ∧
       (∀ v : R3, v ∈ annSurfVerts K' ↔ v = u ∨ v ∈ annSurfVerts K)) := by
    intro K K₁ K₂ t₀ x y z u B_keep hOri hK_eq ht₀_cyc hxy_bdry hPerm_bdry hu_nmem hu_open
    let K_rest : List AnnTri3 := K₁ ++ K₂
    let K' : List AnnTri3 := (x, u, z) :: (u, y, z) :: K_rest
    change IsOrientedTriSurf2 K' ∧
      annTriSet (x, u, z) ⊆ annTriSet t₀ ∧
      annTriSet (u, y, z) ⊆ annTriSet t₀ ∧
      annSurfCarrier K' = annSurfCarrier K ∧
      annBdryCarrier K' = annBdryCarrier K ∧
      annNegTwoChi K' = annNegTwoChi K ∧
      (annBdryEdges K').Perm ((x, u) :: (u, y) :: B_keep) ∧
      (∀ v : R3, v ∈ annSurfVerts K' ↔ v = u ∨ v ∈ annSurfVerts K)
    have hK_perm : K.Perm (t₀ :: K_rest) := by
      rw [hK_eq]; exact List.perm_middle
    have ht₀_mem : t₀ ∈ K := hK_perm.mem_iff.mpr List.mem_cons_self
    have hrest_sub : ∀ t ∈ K_rest, t ∈ K :=
      fun t ht => hK_perm.mem_iff.mpr (List.mem_cons_of_mem _ ht)
    have hV_t₀ : ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) = ({x, y, z} : Set R3) := hCycVertSet ht₀_cyc
    have hNcol_xyz : ¬ Collinear ℝ ({x, y, z} : Set R3) := by
      rw [← hV_t₀]; exact hOri.2.2.1 t₀ ht₀_mem
    obtain ⟨hxy_ne, hyz_ne, hzx_ne⟩ := hNcolDistinct hNcol_xyz
    rcases hu_open with ⟨α, β, hα, hβ, hαβ, hu_eq⟩
    have hu_open' : u ∈ openSegment ℝ x y := ⟨α, β, hα, hβ, hαβ, hu_eq⟩

    
    have hNcol_xuz : ¬ Collinear ℝ ({x, u, z} : Set R3) := by
      intro hCol
      rw [collinear_iff_of_mem (Set.mem_insert x {u, z})] at hCol
      rcases hCol with ⟨v, hv⟩
      obtain ⟨r_u, hu_v⟩ := hv u (by simp)
      obtain ⟨r_z, hz_v⟩ := hv z (by simp)
      simp only [vadd_eq_add] at hu_v hz_v
      have hux : β • (y - x) = r_u • v := by
        calc β • (y - x) = ((1 - β) • x + β • y) - x := by module
          _ = (α • x + β • y) - x := by rw [show 1 - β = α by linarith]
          _ = u - x := by rw [hu_eq]
          _ = r_u • v := sub_eq_of_eq_add hu_v
      have hyx : y - x = (β⁻¹ * r_u) • v := by
        calc y - x = β⁻¹ • (β • (y - x)) := (inv_smul_smul₀ (ne_of_gt hβ) (y - x)).symm
          _ = β⁻¹ • (r_u • v) := by rw [hux]
          _ = (β⁻¹ * r_u) • v := smul_smul _ _ _
      apply hNcol_xyz
      rw [collinear_iff_of_mem (Set.mem_insert x {y, z})]
      refine ⟨v, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add] at hp ⊢
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨β⁻¹ * r_u, eq_add_of_sub_eq hyx⟩
      · exact ⟨r_z, hz_v⟩

    have hNcol_uyz : ¬ Collinear ℝ ({u, y, z} : Set R3) := by
      intro hCol
      rw [collinear_iff_of_mem (Set.mem_insert_of_mem u (Set.mem_insert y {z}))] at hCol
      rcases hCol with ⟨v, hv⟩
      obtain ⟨r_u, hu_v⟩ := hv u (by simp)
      obtain ⟨r_z, hz_v⟩ := hv z (by simp)
      simp only [vadd_eq_add] at hu_v hz_v
      have huy : α • (x - y) = r_u • v := by
        calc α • (x - y) = (α • x + (1 - α) • y) - y := by module
          _ = (α • x + β • y) - y := by rw [show 1 - α = β by linarith]
          _ = u - y := by rw [hu_eq]
          _ = r_u • v := sub_eq_of_eq_add hu_v
      have hxy : x - y = (α⁻¹ * r_u) • v := by
        calc x - y = α⁻¹ • (α • (x - y)) := (inv_smul_smul₀ (ne_of_gt hα) (x - y)).symm
          _ = α⁻¹ • (r_u • v) := by rw [huy]
          _ = (α⁻¹ * r_u) • v := smul_smul _ _ _
      apply hNcol_xyz
      rw [collinear_iff_of_mem (Set.mem_insert_of_mem x (Set.mem_insert y {z}))]
      refine ⟨v, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add] at hp ⊢
      rcases hp with rfl | rfl | rfl
      · exact ⟨α⁻¹ * r_u, eq_add_of_sub_eq hxy⟩
      · exact ⟨0, by simp⟩
      · exact ⟨r_z, hz_v⟩

    obtain ⟨hxu_ne, huz_ne, _⟩ := hNcolDistinct hNcol_xuz
    obtain ⟨huy_ne, _, _⟩ := hNcolDistinct hNcol_uyz

    
    have hu_in_t₀ : u ∈ annTriSet t₀ := by
      dsimp only [annTriSet]; rw [hV_t₀]
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (openSegment_subset_segment ℝ x y hu_open')
    have hSub_xuz : annTriSet (x, u, z) ⊆ annTriSet t₀ := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact subset_convexHull ℝ _ (by rw [hV_t₀]; simp)
      · exact hu_in_t₀
      · exact subset_convexHull ℝ _ (by rw [hV_t₀]; simp)
    have hSub_uyz : annTriSet (u, y, z) ⊆ annTriSet t₀ := by
      refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact hu_in_t₀
      · exact subset_convexHull ℝ _ (by rw [hV_t₀]; simp)
      · exact subset_convexHull ℝ _ (by rw [hV_t₀]; simp)
    have hTriUnion : annTriSet (x, u, z) ∪ annTriSet (u, y, z) = annTriSet t₀ := by
      apply Set.Subset.antisymm (Set.union_subset hSub_xuz hSub_uyz)
      intro p hp
      dsimp only [annTriSet] at hp
      rw [hV_t₀, hSubHullEq ({x, y, z} : Set R3) Set.Subset.rfl] at hp
      rcases hp with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, _, _, _, rfl⟩
      rcases le_total w₁ (β * (w₀ + w₁)) with h_left | h_right
      · left
        dsimp only [annTriSet]
        rw [hSubHullEq ({x, u, z} : Set R3) Set.Subset.rfl]
        let b' : ℝ := w₁ / β
        let a' : ℝ := w₀ + w₁ - b'
        have hb'_nn : 0 ≤ b' := div_nonneg hw₁ (le_of_lt hβ)
        have hb'_β : b' * β = w₁ := div_mul_cancel₀ w₁ (ne_of_gt hβ)
        have ha'_nn : 0 ≤ a' := by
          have hmul_nn : 0 ≤ a' * β := by
            calc (0 : ℝ) ≤ (w₀ + w₁) * β - w₁ := by linarith
              _ = (w₀ + w₁ - b') * β := by rw [sub_mul, hb'_β]
          exact (mul_nonneg_iff_of_pos_right hβ).mp hmul_nn
        have ha'_α : a' + b' * α = w₀ := by
          calc w₀ + w₁ - b' + b' * α = w₀ + w₁ - b' * (1 - α) := by ring
            _ = w₀ + w₁ - b' * β := by rw [show 1 - α = β by linarith]
            _ = w₀ := by rw [hb'_β]; ring
        refine ⟨a', b', w₂, ha'_nn, hb'_nn, hw₂, by dsimp [a']; linarith,
          fun _ => by simp, fun _ => by simp, fun _ => by simp, ?_⟩
        calc w₀ • x + w₁ • y + w₂ • z
            = (a' + b' * α) • x + (b' * β) • y + w₂ • z := by rw [ha'_α, hb'_β]
          _ = a' • x + b' • (α • x + β • y) + w₂ • z := by module
          _ = a' • x + b' • u + w₂ • z := by rw [hu_eq]
      · right
        dsimp only [annTriSet]
        rw [hSubHullEq ({u, y, z} : Set R3) Set.Subset.rfl]
        have hw₀_le : w₀ ≤ α * (w₀ + w₁) := by
          have hsum_αβ : (α + β) * (w₀ + w₁) = w₀ + w₁ := by rw [hαβ, one_mul]
          linarith
        let b' : ℝ := w₀ / α
        let a' : ℝ := w₀ + w₁ - b'
        have hb'_nn : 0 ≤ b' := div_nonneg hw₀ (le_of_lt hα)
        have hb'_α : b' * α = w₀ := div_mul_cancel₀ w₀ (ne_of_gt hα)
        have ha'_nn : 0 ≤ a' := by
          have hmul_nn : 0 ≤ a' * α := by
            calc (0 : ℝ) ≤ (w₀ + w₁) * α - w₀ := by linarith
              _ = (w₀ + w₁ - b') * α := by rw [sub_mul, hb'_α]
          exact (mul_nonneg_iff_of_pos_right hα).mp hmul_nn
        have ha'_β : b' * β + a' = w₁ := by
          calc b' * β + (w₀ + w₁ - b') = w₀ + w₁ - b' * (1 - β) := by ring
            _ = w₀ + w₁ - b' * α := by rw [show 1 - β = α by linarith]
            _ = w₁ := by rw [hb'_α]; ring
        refine ⟨b', a', w₂, hb'_nn, ha'_nn, hw₂, by dsimp [a']; linarith,
          fun _ => by simp, fun _ => by simp, fun _ => by simp, ?_⟩
        calc w₀ • x + w₁ • y + w₂ • z
            = (b' * α) • x + (b' * β + a') • y + w₂ • z := by rw [hb'_α, ha'_β]
          _ = b' • (α • x + β • y) + a' • y + w₂ • z := by module
          _ = b' • u + a' • y + w₂ • z := by rw [hu_eq]

    have hCar_eq : annSurfCarrier K' = annSurfCarrier K := by
      ext p
      simp only [annSurfCarrier, K', List.mem_cons, Set.mem_setOf_eq]
      constructor
      · rintro ⟨t, rfl | rfl | ht_r, hp⟩
        · exact ⟨t₀, ht₀_mem, hSub_xuz hp⟩
        · exact ⟨t₀, ht₀_mem, hSub_uyz hp⟩
        · exact ⟨t, hrest_sub t ht_r, hp⟩
      · rintro ⟨t, ht, hp⟩
        rcases List.mem_cons.mp (hK_perm.mem_iff.mp ht) with rfl | ht_r
        · rw [← hTriUnion] at hp
          rcases hp with hp1 | hp2
          · exact ⟨(x, u, z), Or.inl rfl, hp1⟩
          · exact ⟨(u, y, z), Or.inr (Or.inl rfl), hp2⟩
        · exact ⟨t, Or.inr (Or.inr ht_r), hp⟩

    
    let L_keep : List (R3 × R3) := (y, z) :: (z, x) :: annDirEdges K_rest
    have hDirK_perm : (annDirEdges K).Perm ((x, y) :: L_keep) := by
      have h1 : (annDirEdges K).Perm
          ([(t₀.1, t₀.2.1), (t₀.2.1, t₀.2.2), (t₀.2.2, t₀.1)] ++ annDirEdges K_rest) := by
        rw [hK_eq]
        dsimp only [annDirEdges, K_rest]
        rw [List.flatMap_append, List.flatMap_cons, List.flatMap_append]
        change (annDirEdges K₁ ++ ((t₀.1, t₀.2.1) :: (t₀.2.1, t₀.2.2) :: (t₀.2.2, t₀.1) :: annDirEdges K₂)).Perm
          ((t₀.1, t₀.2.1) :: (t₀.2.1, t₀.2.2) :: (t₀.2.2, t₀.1) :: (annDirEdges K₁ ++ annDirEdges K₂))
        exact List.perm_middle.trans
          (List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ List.perm_middle)))
      refine h1.trans ?_
      rcases ht₀_cyc with rfl | rfl | rfl
      · exact List.Perm.refl _
      · change ([(y, z), (z, x), (x, y)] ++ annDirEdges K_rest).Perm _
        have hp : [(y, z), (z, x), (x, y)].Perm [(x, y), (y, z), (z, x)] :=
          (List.Perm.cons (y, z) (List.Perm.swap (x, y) (z, x) [])).trans
            (List.Perm.swap (x, y) (y, z) [(z, x)])
        exact hp.append_right _
      · change ([(z, x), (x, y), (y, z)] ++ annDirEdges K_rest).Perm _
        have hp : [(z, x), (x, y), (y, z)].Perm [(x, y), (y, z), (z, x)] :=
          (List.Perm.swap (x, y) (z, x) [(y, z)]).trans
            (List.Perm.cons (x, y) (List.Perm.swap (y, z) (z, x) []))
        exact hp.append_right _

    have hDirK'_perm : (annDirEdges K').Perm ((x, u) :: (u, y) :: (u, z) :: (z, u) :: L_keep) := by
      change ((x, u) :: (u, z) :: (z, x) :: (u, y) :: (y, z) :: (z, u) :: annDirEdges K_rest).Perm
        ((x, u) :: (u, y) :: (u, z) :: (z, u) :: (y, z) :: (z, x) :: annDirEdges K_rest)
      apply List.Perm.cons (x, u)
      have s1 : ((u, z) :: (z, x) :: (u, y) :: (y, z) :: (z, u) :: annDirEdges K_rest).Perm
          ((u, z) :: (u, y) :: (z, x) :: (y, z) :: (z, u) :: annDirEdges K_rest) :=
        List.Perm.cons (u, z) (List.Perm.swap (u, y) (z, x) _)
      have s2 : ((u, z) :: (u, y) :: (z, x) :: (y, z) :: (z, u) :: annDirEdges K_rest).Perm
          ((u, y) :: (u, z) :: (z, x) :: (y, z) :: (z, u) :: annDirEdges K_rest) :=
        List.Perm.swap (u, y) (u, z) _
      refine s1.trans (s2.trans (List.Perm.cons (u, y) (List.Perm.cons (u, z) ?_)))
      have s3 : ((z, x) :: (y, z) :: (z, u) :: annDirEdges K_rest).Perm
          ((z, x) :: (z, u) :: (y, z) :: annDirEdges K_rest) :=
        List.Perm.cons (z, x) (List.Perm.swap (z, u) (y, z) _)
      have s4 : ((z, x) :: (z, u) :: (y, z) :: annDirEdges K_rest).Perm
          ((z, u) :: (z, x) :: (y, z) :: annDirEdges K_rest) :=
        List.Perm.swap (z, u) (z, x) _
      exact s3.trans (s4.trans (List.Perm.cons (z, u) (List.Perm.swap (y, z) (z, x) _)))

    have hLkeep_sub : ∀ e ∈ L_keep, e ∈ annDirEdges K :=
      fun e he => hDirK_perm.mem_iff.mpr (List.mem_cons_of_mem _ he)

    have hLkeep_not_u : ∀ e ∈ L_keep, e.1 ≠ u ∧ e.2 ≠ u := by
      intro e he
      have hp := hDirEdgeProps hOri e (hLkeep_sub e he)
      exact ⟨fun h => hu_nmem (h ▸ hp.1), fun h => hu_nmem (h ▸ hp.2.1)⟩

    have hNodup_K' : K'.Nodup := by
      have hNd_rest : K_rest.Nodup := (List.nodup_cons.mp (hK_perm.nodup_iff.mp hOri.1)).2
      have h1 : (x, u, z) ∉ (u, y, z) :: K_rest := by
        simp only [List.mem_cons]
        rintro (hEq | hmem)
        · exact hxu_ne (Prod.ext_iff.mp hEq).1
        · exact hu_nmem ((hMemVertsIff K u).mpr ⟨(x, u, z), hrest_sub _ hmem, by simp⟩)
      have h2 : (u, y, z) ∉ K_rest :=
        fun hmem => hu_nmem ((hMemVertsIff K u).mpr ⟨(u, y, z), hrest_sub _ hmem, by simp⟩)
      exact List.nodup_cons.mpr ⟨h1, List.nodup_cons.mpr ⟨h2, hNd_rest⟩⟩

    have hNodup_DirK' : (annDirEdges K').Nodup := by
      refine hDirK'_perm.nodup_iff.mpr ?_
      have hNd_Lkeep : L_keep.Nodup :=
        (List.nodup_cons.mp (hDirK_perm.nodup_iff.mp hOri.2.1)).2
      have hn4 : (z, u) ∉ L_keep := fun h => (hLkeep_not_u _ h).2 rfl
      have hn3 : (u, z) ∉ (z, u) :: L_keep := by
        simp only [List.mem_cons]
        rintro (hEq | hL)
        · exact huz_ne (Prod.ext_iff.mp hEq).1
        · exact (hLkeep_not_u _ hL).1 rfl
      have hn2 : (u, y) ∉ (u, z) :: (z, u) :: L_keep := by
        simp only [List.mem_cons]
        rintro (hEq | hEq | hL)
        · exact hyz_ne (Prod.ext_iff.mp hEq).2
        · exact huz_ne (Prod.ext_iff.mp hEq).1
        · exact (hLkeep_not_u _ hL).1 rfl
      have hn1 : (x, u) ∉ (u, y) :: (u, z) :: (z, u) :: L_keep := by
        simp only [List.mem_cons]
        rintro (hEq | hEq | hEq | hL)
        · exact hxu_ne (Prod.ext_iff.mp hEq).1
        · exact hxu_ne (Prod.ext_iff.mp hEq).1
        · exact hzx_ne.symm (Prod.ext_iff.mp hEq).1
        · exact (hLkeep_not_u _ hL).2 rfl
      exact List.nodup_cons.mpr ⟨hn1, List.nodup_cons.mpr ⟨hn2,
        List.nodup_cons.mpr ⟨hn3, List.nodup_cons.mpr ⟨hn4, hNd_Lkeep⟩⟩⟩⟩

    
    have hRestNoXY : ∀ t₂ ∈ K_rest,
        ¬ (x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ y ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      intro t₂ ht₂ ⟨hx_t₂, hy_t₂⟩
      have hxy_nmem_Lkeep : (x, y) ∉ L_keep :=
        (List.nodup_cons.mp (hDirK_perm.nodup_iff.mp hOri.2.1)).1
      have hyx_nmem_K : (y, x) ∉ annDirEdges K := ((hBdryEdgesIff K (x, y)).mp hxy_bdry).2
      rcases hTwoVertsGiveDirEdge ht₂ hx_t₂ hy_t₂ hxy_ne with h_fwd | h_rev
      · exact hxy_nmem_Lkeep (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h_fwd))
      · exact hyx_nmem_K (hLkeep_sub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h_rev)))

    have hSubSib : annTriSet (x, u, z) ∩ annTriSet (u, y, z) ⊆
        convexHull ℝ (({x, u, z} : Set R3) ∩ ({u, y, z} : Set R3)) := by
      rintro p ⟨hp1, hp2⟩
      dsimp only [annTriSet] at hp1 hp2
      rw [hSubHullEq ({x, u, z} : Set R3) Set.Subset.rfl] at hp1
      rw [hSubHullEq ({u, y, z} : Set R3) Set.Subset.rfl] at hp2
      rcases hp1 with ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, _, _, _, hp1_eq⟩
      rcases hp2 with ⟨b₂, a₂, c₂, hb₂, ha₂, hc₂, hsum₂, _, _, _, hp2_eq⟩
      have hVecEq : (a₁ + b₁ * α) • x + (b₁ * β) • y + c₁ • z =
          (b₂ * α) • x + (a₂ + b₂ * β) • y + c₂ • z := by
        calc (a₁ + b₁ * α) • x + (b₁ * β) • y + c₁ • z
            = a₁ • x + b₁ • (α • x + β • y) + c₁ • z := by module
          _ = a₁ • x + b₁ • u + c₁ • z := by rw [hu_eq]
          _ = p := hp1_eq.symm
          _ = b₂ • u + a₂ • y + c₂ • z := hp2_eq
          _ = b₂ • (α • x + β • y) + a₂ • y + c₂ • z := by rw [← hu_eq]
          _ = (b₂ * α) • x + (a₂ + b₂ * β) • y + c₂ • z := by module
      have hSumEq : (a₁ + b₁ * α) + (b₁ * β) + c₁ = (b₂ * α) + (a₂ + b₂ * β) + c₂ := by
        calc (a₁ + b₁ * α) + (b₁ * β) + c₁ = a₁ + b₁ * (α + β) + c₁ := by ring
          _ = 1 := by rw [hαβ]; linarith
          _ = b₂ * (α + β) + a₂ + c₂ := by rw [hαβ]; linarith
          _ = (b₂ * α) + (a₂ + b₂ * β) + c₂ := by ring
      obtain ⟨h1, h2, _⟩ := hBaryUnique hNcol_xyz hSumEq hVecEq
      have hb_ge : 0 ≤ b₁ - b₂ := by
        have hmul : (b₁ - b₂) * β = a₂ := by linarith
        exact (mul_nonneg_iff_of_pos_right hβ).mp (by linarith)
      have ha₁_z : a₁ = 0 := by
        have hprod_nn : 0 ≤ (b₁ - b₂) * α := mul_nonneg hb_ge (le_of_lt hα)
        linarith
      subst ha₁_z
      rw [hp1_eq, (hBaryMemHull hNcol_xuz Set.inter_subset_left le_rfl hb₁ hc₁ hsum₁)]
      exact ⟨fun h => absurd h (lt_irrefl 0), fun _ => by simp, fun _ => by simp⟩

    have hSubCrossXUZ : ∀ t₂ ∈ K_rest,
        annTriSet (x, u, z) ∩ annTriSet t₂ ⊆
          convexHull ℝ (({x, u, z} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      intro t₂ ht₂ p ⟨hp1, hp2⟩
      have hp_t₀ : p ∈ annTriSet t₀ := hSub_xuz hp1
      dsimp only [annTriSet] at hp1
      rw [hSubHullEq ({x, u, z} : Set R3) Set.Subset.rfl] at hp1
      rcases hp1 with ⟨a, b, c, ha, hb, hc, hsum, _, _, _, hp_eq⟩
      have hp_xyz : p = (a + b * α) • x + (b * β) • y + c • z := by
        rw [hp_eq, ← hu_eq]; module
      have hp_inter : (a + b * α) • x + (b * β) • y + c • z ∈
          convexHull ℝ (({x, y, z} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
        rw [← hp_xyz, ← hV_t₀, ← hOri.2.2.2.1 t₀ ht₀_mem t₂ (hrest_sub t₂ ht₂)]
        exact ⟨hp_t₀, hp2⟩
      have hSupp := (hBaryMemHull hNcol_xyz Set.inter_subset_left
        (add_nonneg ha (mul_nonneg hb (le_of_lt hα)))
        (mul_nonneg hb (le_of_lt hβ)) hc
        (by calc (a + b * α) + b * β + c = a + b * (α + β) + c := by ring
          _ = 1 := by rw [hαβ]; linarith)).mp hp_inter
      have hb_z : b = 0 := by
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · rfl
        · exfalso
          have hx_in : x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) :=
            (hSupp.1 (add_pos_of_nonneg_of_pos ha (mul_pos hb_pos hα))).2
          have hy_in : y ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) :=
            (hSupp.2.1 (mul_pos hb_pos hβ)).2
          exact hRestNoXY t₂ ht₂ ⟨hx_in, hy_in⟩
      subst hb_z
      rw [hp_eq, (hBaryMemHull hNcol_xuz Set.inter_subset_left ha le_rfl hc hsum)]
      refine ⟨fun ha_pos => ⟨by simp, (hSupp.1 (by simpa using ha_pos)).2⟩,
        fun h => absurd h (lt_irrefl 0),
        fun hc_pos => ⟨by simp, (hSupp.2.2 hc_pos).2⟩⟩

    have hSubCrossUYZ : ∀ t₂ ∈ K_rest,
        annTriSet (u, y, z) ∩ annTriSet t₂ ⊆
          convexHull ℝ (({u, y, z} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      intro t₂ ht₂ p ⟨hp1, hp2⟩
      have hp_t₀ : p ∈ annTriSet t₀ := hSub_uyz hp1
      dsimp only [annTriSet] at hp1
      rw [hSubHullEq ({u, y, z} : Set R3) Set.Subset.rfl] at hp1
      rcases hp1 with ⟨b, a, c, hb, ha, hc, hsum, _, _, _, hp_eq⟩
      have hp_xyz : p = (b * α) • x + (a + b * β) • y + c • z := by
        rw [hp_eq, ← hu_eq]; module
      have hp_inter : (b * α) • x + (a + b * β) • y + c • z ∈
          convexHull ℝ (({x, y, z} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
        rw [← hp_xyz, ← hV_t₀, ← hOri.2.2.2.1 t₀ ht₀_mem t₂ (hrest_sub t₂ ht₂)]
        exact ⟨hp_t₀, hp2⟩
      have hSupp := (hBaryMemHull hNcol_xyz Set.inter_subset_left
        (mul_nonneg hb (le_of_lt hα))
        (add_nonneg ha (mul_nonneg hb (le_of_lt hβ))) hc
        (by calc b * α + (a + b * β) + c = a + b * (α + β) + c := by ring
          _ = 1 := by rw [hαβ]; linarith)).mp hp_inter
      have hb_z : b = 0 := by
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · rfl
        · exfalso
          have hx_in : x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) :=
            (hSupp.1 (mul_pos hb_pos hα)).2
          have hy_in : y ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) :=
            (hSupp.2.1 (add_pos_of_nonneg_of_pos ha (mul_pos hb_pos hβ))).2
          exact hRestNoXY t₂ ht₂ ⟨hx_in, hy_in⟩
      subst hb_z
      rw [hp_eq, (hBaryMemHull hNcol_uyz Set.inter_subset_left le_rfl ha hc hsum)]
      refine ⟨fun h => absurd h (lt_irrefl 0),
        fun ha_pos => ⟨by simp, (hSupp.2.1 (by simpa using ha_pos)).2⟩,
        fun hc_pos => ⟨by simp, (hSupp.2.2 hc_pos).2⟩⟩

    have hConf_K' : ∀ t₁ ∈ K', ∀ t₂ ∈ K',
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      intro t₁ ht₁ t₂ ht₂
      apply Set.Subset.antisymm
      · simp only [K', List.mem_cons] at ht₁ ht₂
        rcases ht₁ with rfl | rfl | ht₁_r <;> rcases ht₂ with rfl | rfl | ht₂_r
        · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
        · exact hSubSib
        · exact hSubCrossXUZ t₂ ht₂_r
        · rw [Set.inter_comm, Set.inter_comm ({u, y, z} : Set R3)]
          exact hSubSib
        · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
        · exact hSubCrossUYZ t₂ ht₂_r
        · rw [Set.inter_comm, Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)]
          exact hSubCrossXUZ t₁ ht₁_r
        · rw [Set.inter_comm, Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)]
          exact hSubCrossUYZ t₁ ht₁_r
        · rw [hOri.2.2.2.1 t₁ (hrest_sub t₁ ht₁_r) t₂ (hrest_sub t₂ ht₂_r)]
      · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right)

    
    let p_K : R3 × R3 → Bool := fun e => @decide ((e.2, e.1) ∉ annDirEdges K) (Classical.propDecidable _)
    let p_K' : R3 × R3 → Bool := fun e => @decide ((e.2, e.1) ∉ annDirEdges K') (Classical.propDecidable _)
    have hpK_xy : p_K (x, y) = true :=
      @decide_eq_true _ (Classical.propDecidable _) ((hBdryEdgesIff K (x, y)).mp hxy_bdry).2
    have hpK'_xu : p_K' (x, u) = true := by
      refine @decide_eq_true _ (Classical.propDecidable _) (fun hux => ?_)
      have hux' := hDirK'_perm.mem_iff.mp hux
      simp only [List.mem_cons] at hux'
      rcases hux' with h1 | h2 | h3 | h4 | hL
      · exact hxu_ne (Prod.ext_iff.mp h1).1.symm
      · exact hxy_ne (Prod.ext_iff.mp h2).2
      · exact hzx_ne (Prod.ext_iff.mp h3).2.symm
      · exact huz_ne (Prod.ext_iff.mp h4).1
      · exact (hLkeep_not_u _ hL).1 rfl
    have hpK'_uy : p_K' (u, y) = true := by
      refine @decide_eq_true _ (Classical.propDecidable _) (fun hyu => ?_)
      have hyu' := hDirK'_perm.mem_iff.mp hyu
      simp only [List.mem_cons] at hyu'
      rcases hyu' with h1 | h2 | h3 | h4 | hL
      · exact hxy_ne (Prod.ext_iff.mp h1).1.symm
      · exact huy_ne (Prod.ext_iff.mp h2).1.symm
      · exact huy_ne (Prod.ext_iff.mp h3).1.symm
      · exact hyz_ne (Prod.ext_iff.mp h4).1
      · exact (hLkeep_not_u _ hL).2 rfl
    have hpK'_uz : p_K' (u, z) = false :=
      @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr
        (hDirK'_perm.mem_iff.mpr (by simp)))
    have hpK'_zu : p_K' (z, u) = false :=
      @decide_eq_false _ (Classical.propDecidable _) (not_not.mpr
        (hDirK'_perm.mem_iff.mpr (by simp)))
    have hFilterCongr : L_keep.filter p_K' = L_keep.filter p_K := by
      refine List.filter_congr fun e he => ?_
      have he_not_u := hLkeep_not_u e he
      have hyx_nmem_K : (y, x) ∉ annDirEdges K := ((hBdryEdgesIff K (x, y)).mp hxy_bdry).2
      have hIff : (e.2, e.1) ∉ annDirEdges K' ↔ (e.2, e.1) ∉ annDirEdges K := by
        refine not_congr ?_
        rw [hDirK'_perm.mem_iff, hDirK_perm.mem_iff]
        simp only [List.mem_cons]
        constructor
        · rintro (h1 | h2 | h3 | h4 | hL)
          · exact False.elim (he_not_u.1 (Prod.ext_iff.mp h1).2)
          · exact False.elim (he_not_u.2 (Prod.ext_iff.mp h2).1)
          · exact False.elim (he_not_u.2 (Prod.ext_iff.mp h3).1)
          · exact False.elim (he_not_u.1 (Prod.ext_iff.mp h4).2)
          · exact Or.inr hL
        · rintro (hxy_eq | hL)
          · exfalso
            have he_yx : e = (y, x) := Prod.ext (Prod.ext_iff.mp hxy_eq).2 (Prod.ext_iff.mp hxy_eq).1
            exact hyx_nmem_K (he_yx ▸ hLkeep_sub e he)
          · exact Or.inr (Or.inr (Or.inr (Or.inr hL)))
      dsimp only [p_K', p_K]
      by_cases h : (e.2, e.1) ∉ annDirEdges K
      · rw [@decide_eq_true _ (Classical.propDecidable _) (hIff.mpr h),
            @decide_eq_true _ (Classical.propDecidable _) h]
      · rw [@decide_eq_false _ (Classical.propDecidable _) (fun h' => h (hIff.mp h')),
            @decide_eq_false _ (Classical.propDecidable _) h]

    have hBdryK_Lkeep : (annBdryEdges K).Perm ((x, y) :: L_keep.filter p_K) := by
      have hf := hDirK_perm.filter p_K
      simpa only [annBdryEdges, List.filter_cons, hpK_xy, ↓reduceIte] using hf
    have hLkeep_Bkeep : (L_keep.filter p_K).Perm B_keep :=
      (hBdryK_Lkeep.symm.trans hPerm_bdry).cons_inv
    have hPerm_bdryK' : (annBdryEdges K').Perm ((x, u) :: (u, y) :: B_keep) := by
      have hf := hDirK'_perm.filter p_K'
      simp only [List.filter_cons, hpK'_xu, hpK'_uy, hpK'_uz, hpK'_zu,
        Bool.false_eq_true, ↓reduceIte, hFilterCongr] at hf
      exact hf.trans (List.Perm.cons (x, u) (List.Perm.cons (u, y) hLkeep_Bkeep))

    have hBdryCar_eq : annBdryCarrier K' = annBdryCarrier K := by
      have hSegEq := hSegSplitUnion hu_open'
      ext p
      simp only [annBdryCarrier, Set.mem_setOf_eq]
      constructor
      · rintro ⟨e, he, hp⟩
        rcases List.mem_cons.mp (hPerm_bdryK'.mem_iff.mp he) with rfl | he'
        · exact ⟨(x, y), hxy_bdry, hSegEq ▸ Or.inl hp⟩
        · rcases List.mem_cons.mp he' with rfl | hb
          · exact ⟨(x, y), hxy_bdry, hSegEq ▸ Or.inr hp⟩
          · exact ⟨e, hPerm_bdry.mem_iff.mpr (List.mem_cons_of_mem _ hb), hp⟩
      · rintro ⟨e, he, hp⟩
        rcases List.mem_cons.mp (hPerm_bdry.mem_iff.mp he) with rfl | hb
        · rw [← hSegEq] at hp
          rcases hp with hp1 | hp2
          · exact ⟨(x, u), hPerm_bdryK'.mem_iff.mpr (by simp), hp1⟩
          · exact ⟨(u, y), hPerm_bdryK'.mem_iff.mpr (by simp), hp2⟩
        · exact ⟨e, hPerm_bdryK'.mem_iff.mpr (by simp [hb]), hp⟩

    have hVerts_K' : ∀ v : R3, v ∈ annSurfVerts K' ↔ v = u ∨ v ∈ annSurfVerts K := by
      intro v
      rw [hMemVertsIff, hMemVertsIff]
      constructor
      · rintro ⟨t, ht, hvt⟩
        simp only [K', List.mem_cons] at ht
        rcases ht with rfl | rfl | ht_r
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvt
          rcases hvt with hvx | hvu | hvz
          · subst v; exact Or.inr ⟨t₀, ht₀_mem, by rw [hV_t₀]; simp⟩
          · exact Or.inl hvu
          · subst v; exact Or.inr ⟨t₀, ht₀_mem, by rw [hV_t₀]; simp⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvt
          rcases hvt with hvu | hvy | hvz
          · exact Or.inl hvu
          · subst v; exact Or.inr ⟨t₀, ht₀_mem, by rw [hV_t₀]; simp⟩
          · subst v; exact Or.inr ⟨t₀, ht₀_mem, by rw [hV_t₀]; simp⟩
        · exact Or.inr ⟨t, hrest_sub t ht_r, hvt⟩
      · rintro (hvu | ⟨t, ht, hvt⟩)
        · subst v; exact ⟨(u, y, z), by simp [K'], by simp⟩
        · rcases List.mem_cons.mp (hK_perm.mem_iff.mp ht) with rfl | ht_r
          · rw [hV_t₀] at hvt
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvt
            rcases hvt with hvx | hvy | hvz
            · subst v; exact ⟨(x, u, z), by simp [K'], by simp⟩
            · subst v; exact ⟨(u, y, z), by simp [K'], by simp⟩
            · subst v; exact ⟨(x, u, z), by simp [K'], by simp⟩
          · exact ⟨t, by simp [K', ht_r], hvt⟩

    have hPerm_VertsK' : (annSurfVerts K').Perm (u :: annSurfVerts K) := by
      have hNd1 : (annSurfVerts K').Nodup := @List.nodup_dedup R3 (Classical.decEq R3) _
      have hNd2 : (u :: annSurfVerts K).Nodup :=
        List.nodup_cons.mpr ⟨hu_nmem, @List.nodup_dedup R3 (Classical.decEq R3) _⟩
      rw [List.perm_ext_iff_of_nodup hNd1 hNd2]
      intro v
      rw [hVerts_K', List.mem_cons]

    have hChi_eq : annNegTwoChi K' = annNegTwoChi K := by
      have hLK : K.length = K_rest.length + 1 := by
        simpa using hK_perm.length_eq
      have hLK' : K'.length = K_rest.length + 2 := rfl
      have hLB : (annBdryEdges K).length = B_keep.length + 1 := by
        simpa using hPerm_bdry.length_eq
      have hLB' : (annBdryEdges K').length = B_keep.length + 2 := by
        simpa using hPerm_bdryK'.length_eq
      have hLV' : (annSurfVerts K').length = (annSurfVerts K).length + 1 := by
        simpa using hPerm_VertsK'.length_eq
      dsimp only [annNegTwoChi]
      omega

    
    have hFans_K' : ∀ v ∈ annSurfVerts K', IsValidVertexFan (annLinkArrows K' v) v := by
      intro v hv_K'
      have ht₀_links := hLinkFnCyc1 hxy_ne hyz_ne hzx_ne ht₀_cyc
      by_cases hvu : v = u
      · 
        subst v
        have hRestNone : K_rest.filterMap (linkFn u) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro t ht
          have hvt : ∀ w ∈ ({t.1, t.2.1, t.2.2} : Set R3), u ≠ w :=
            fun w hw heq => hu_nmem ((hMemVertsIff K u).mpr ⟨t, hrest_sub t ht, heq ▸ hw⟩)
          exact hLinkFnNone (hvt t.1 (by simp)) (hvt t.2.1 (by simp)) (hvt t.2.2 (by simp))
        have hArrows_u : annLinkArrows K' u = [(z, x), (y, z)] := by
          change ((x, u, z) :: (u, y, z) :: K_rest).filterMap (linkFn u) = [(z, x), (y, z)]
          simp only [List.filterMap_cons, hLinkFn2 hxu_ne.symm, hLinkFn1 u y z, hRestNone]
        refine ⟨[y, z, x], ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨fun h => h.elim hyz_ne hxy_ne.symm, hzx_ne⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro (h1 | h2 | h3)
          · exact huy_ne h1
          · exact huz_ne h2
          · exact hxu_ne h3.symm
        · rw [hArrows_u, hLinEqAdj [y, z, x]]
          exact List.Perm.swap (y, z) (z, x) []
      · have hv_K : v ∈ annSurfVerts K := (hVerts_K' v).mp hv_K' |>.resolve_left hvu
        by_cases hvx : v = x
        · 
          subst v
          rcases hVertFanBdryDichotomy hOri x hv_K with
            hCycX | ⟨u₀, u_last, mid_x, hNd_x, hx_not, hPerm_x, _, _, hUniqOutX, _, _, _⟩
          · exfalso
            obtain ⟨hd, hnr⟩ := (hBdryEdgesIff K (x, y)).mp hxy_bdry
            exact hnr ((hCycX y).mp hd)
          · have hy_eq : y = u₀ := hUniqOutX y hxy_bdry
            subst u₀
            let tl_x : List R3 := mid_x ++ [u_last]
            have htl_ne : tl_x ≠ [] := by simp [tl_x]
            cases htl_cases : tl_x with
            | nil => exact absurd htl_cases htl_ne
            | cons u₁ rest_x =>
              have hPerm_Kx : ((y, z) :: K_rest.filterMap (linkFn x)).Perm
                  ((y, u₁) :: adjPairs (u₁ :: rest_x)) := by
                have h1 : (annLinkArrows K x).Perm ((y, z) :: K_rest.filterMap (linkFn x)) := by
                  simpa only [annLinkArrows, List.filterMap_cons, ht₀_links.1] using
                    hK_perm.filterMap (linkFn x)
                have h2 : (annLinkArrows K x).Perm (adjPairs (y :: u₁ :: rest_x)) := by
                  simpa only [tl_x, htl_cases] using hPerm_x
                exact h1.symm.trans h2
              have hNd_y : (y :: u₁ :: rest_x).Nodup := by simpa only [tl_x, htl_cases] using hNd_x
              obtain ⟨hy_nmem_tl, hNd_tlx⟩ := List.nodup_cons.mp hNd_y
              have hu₁_eq : u₁ = z := by
                have hmem := hPerm_Kx.mem_iff.mp List.mem_cons_self
                rcases List.mem_cons.mp hmem with hEq | hTail
                · exact (Prod.ext_iff.mp hEq).2.symm
                · exact False.elim (hy_nmem_tl (hAdjMemSub hTail).1)
              subst u₁
              have hRestPerm : (K_rest.filterMap (linkFn x)).Perm (adjPairs (z :: rest_x)) :=
                hPerm_Kx.cons_inv
              have hArrows_x : annLinkArrows K' x = (u, z) :: K_rest.filterMap (linkFn x) := by
                change ((x, u, z) :: (u, y, z) :: K_rest).filterMap (linkFn x) = _
                simp only [List.filterMap_cons, hLinkFn1 x u z,
                  hLinkFnNone hxu_ne hxy_ne hzx_ne.symm]
              have hu_not_tlx : u ∉ z :: rest_x := by
                intro hu_in
                have hu_snd : u ∈ ((annLinkArrows K x).map Prod.snd) := by
                  have hSndPerm : ((annLinkArrows K x).map Prod.snd).Perm (z :: rest_x) := by
                    have hp : (annLinkArrows K x).Perm (adjPairs (y :: z :: rest_x)) := by
                      simpa only [tl_x, htl_cases] using hPerm_x
                    simpa only [hAdjSnd y (z :: rest_x)] using hp.map Prod.snd
                  exact hSndPerm.mem_iff.mpr hu_in
                have hux_dir : (u, x) ∈ annDirEdges K :=
                  (hLinkDirEdges hOri.2.2.1 x u).2.mpr hu_snd
                exact hu_nmem (hDirEdgeProps hOri (u, x) hux_dir).1
              refine ⟨u :: z :: rest_x, List.nodup_cons.mpr ⟨hu_not_tlx, hNd_tlx⟩, ?_,
                Or.inr ⟨by simp, ?_⟩⟩
              · simp only [List.mem_cons]
                rintro (hxu | hxz)
                · exact hxu_ne hxu
                · have hx_not' : x ∉ y :: z :: rest_x := by
                    simpa only [tl_x, htl_cases] using hx_not
                  exact hx_not' (List.mem_cons_of_mem y (List.mem_cons.mpr hxz))
              · rw [hLinEqAdj (u :: z :: rest_x), hArrows_x]
                exact List.Perm.cons (u, z) hRestPerm
        · by_cases hvy : v = y
          · 
            subst v
            rcases hVertFanBdryDichotomy hOri y hv_K with
              hCycY | ⟨u₀, u_last, mid_y, hNd_y, hy_not, hPerm_y, _, _, _, hUniqInY, _, _⟩
            · exfalso
              obtain ⟨hd, hnr⟩ := (hBdryEdgesIff K (x, y)).mp hxy_bdry
              exact hnr ((hCycY x).mpr hd)
            · have hx_eq : x = u_last := hUniqInY x hxy_bdry
              subst u_last
              let init_y : List R3 := u₀ :: mid_y
              have hinit_ne : init_y ≠ [] := by simp [init_y]
              let init' : List R3 := init_y.dropLast
              let w_prev : R3 := init_y.getLast hinit_ne
              have hinit_eq : init_y = init' ++ [w_prev] :=
                (List.dropLast_append_getLast hinit_ne).symm
              have hus_y_eq : u₀ :: (mid_y ++ [x]) = (init' ++ [w_prev]) ++ [x] := by
                change init_y ++ [x] = (init' ++ [w_prev]) ++ [x]
                rw [hinit_eq]
              have hAdj_y : adjPairs ((init' ++ [w_prev]) ++ [x]) =
                  adjPairs (init' ++ [w_prev]) ++ [(w_prev, x)] := by
                have h := hAdjSplitAt init' w_prev [x]
                change adjPairs (init' ++ [w_prev, x]) =
                  adjPairs (init' ++ [w_prev]) ++ [(w_prev, x)] at h
                rw [List.append_assoc]
                exact h
              have hPerm_Ky : ((z, x) :: K_rest.filterMap (linkFn y)).Perm
                  ((w_prev, x) :: adjPairs (init' ++ [w_prev])) := by
                have h1 : (annLinkArrows K y).Perm ((z, x) :: K_rest.filterMap (linkFn y)) := by
                  simpa only [annLinkArrows, List.filterMap_cons, ht₀_links.2.1] using
                    hK_perm.filterMap (linkFn y)
                have h2 : (annLinkArrows K y).Perm
                    ((w_prev, x) :: adjPairs (init' ++ [w_prev])) := by
                  rw [hus_y_eq, hAdj_y] at hPerm_y
                  exact hPerm_y.trans (List.perm_append_singleton (w_prev, x) _)
                exact h1.symm.trans h2
              have hNd_y' : ((init' ++ [w_prev]) ++ [x]).Nodup := by
                have h := hNd_y; rw [hus_y_eq] at h; exact h
              have hx_not_init : x ∉ init' ++ [w_prev] := by
                obtain ⟨_, _, hDisj⟩ := List.nodup_append.mp hNd_y'
                exact fun hm => hDisj x hm x (List.mem_singleton_self _) rfl
              have hw_eq : w_prev = z := by
                have hmem := hPerm_Ky.mem_iff.mp List.mem_cons_self
                rcases List.mem_cons.mp hmem with hEq | hTail
                · exact (Prod.ext_iff.mp hEq).1.symm
                · exact False.elim (hx_not_init (hAdjMemSub hTail).2)
              rw [hw_eq] at hPerm_Ky hus_y_eq hNd_y'
              have hRestPerm : (K_rest.filterMap (linkFn y)).Perm (adjPairs (init' ++ [z])) :=
                hPerm_Ky.cons_inv
              have hArrows_y : annLinkArrows K' y = (z, u) :: K_rest.filterMap (linkFn y) := by
                change ((x, u, z) :: (u, y, z) :: K_rest).filterMap (linkFn y) = _
                simp only [List.filterMap_cons, hLinkFnNone hxy_ne.symm huy_ne.symm hyz_ne,
                  hLinkFn2 huy_ne.symm]
              have hu_not_init : u ∉ init' ++ [z] := by
                intro hu_in
                have hu_fst : u ∈ ((annLinkArrows K y).map Prod.fst) := by
                  have hFstPerm : ((annLinkArrows K y).map Prod.fst).Perm (init' ++ [z]) := by
                    rw [hus_y_eq] at hPerm_y
                    simpa only [hAdjFst (init' ++ [z]) x] using hPerm_y.map Prod.fst
                  exact hFstPerm.mem_iff.mpr hu_in
                have hyu_dir : (y, u) ∈ annDirEdges K :=
                  (hLinkDirEdges hOri.2.2.1 y u).1.mpr hu_fst
                exact hu_nmem (hDirEdgeProps hOri (y, u) hyu_dir).2.1
              have hNd_init : (init' ++ [z]).Nodup := (List.nodup_append.mp hNd_y').1
              refine ⟨(init' ++ [z]) ++ [u], ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
              · refine List.nodup_append.mpr ⟨hNd_init, List.nodup_singleton u, ?_⟩
                intro a ha b hb hab
                rw [List.mem_singleton.mp hb] at hab
                exact hu_not_init (hab ▸ ha)
              · rw [List.mem_append, List.mem_singleton]
                rintro (hy_in | hyu)
                · have hy_not' : y ∉ (init' ++ [z]) ++ [x] := by
                    have h := hy_not; rw [hus_y_eq] at h; exact h
                  exact hy_not' (List.mem_append_left _ hy_in)
                · exact huy_ne hyu.symm
              · have hAdj_new : adjPairs ((init' ++ [z]) ++ [u]) =
                    adjPairs (init' ++ [z]) ++ [(z, u)] := by
                  have h := hAdjSplitAt init' z [u]
                  change adjPairs (init' ++ [z, u]) =
                    adjPairs (init' ++ [z]) ++ [(z, u)] at h
                  rw [List.append_assoc]
                  exact h
                rw [hLinEqAdj ((init' ++ [z]) ++ [u]), hAdj_new, hArrows_y]
                exact (List.Perm.cons (z, u) hRestPerm).trans
                  (List.perm_append_singleton (z, u) _).symm
          · by_cases hvz : v = z
            · 
              subst v
              have hPerm_Kz : (annLinkArrows K z).Perm ((x, y) :: K_rest.filterMap (linkFn z)) := by
                simpa only [annLinkArrows, List.filterMap_cons, ht₀_links.2.2] using
                  hK_perm.filterMap (linkFn z)
              have hArrows_z : annLinkArrows K' z =
                  (x, u) :: (u, y) :: K_rest.filterMap (linkFn z) := by
                change ((x, u, z) :: (u, y, z) :: K_rest).filterMap (linkFn z) = _
                simp only [List.filterMap_cons, hLinkFn3 hzx_ne huz_ne.symm,
                  hLinkFn3 huz_ne.symm hyz_ne.symm]
              obtain ⟨us_z, hNd_usz, hz_not_usz, hBranch_z⟩ := hOri.2.2.2.2 z hv_K
              rcases hBranch_z with ⟨hLen3, hPermCyc⟩ | ⟨hLen2, hPermLin⟩
              · 
                cases us_z with
                | nil => simp at hLen3
                | cons a tl =>
                  rw [hCycEqAdj a tl] at hPermCyc
                  have hu_not_usz : u ∉ a :: tl := by
                    intro hu_in
                    have hFstPerm : ((annLinkArrows K z).map Prod.fst).Perm (a :: tl) := by
                      simpa only [hAdjFst (a :: tl) a] using hPermCyc.map Prod.fst
                    have hzu_dir : (z, u) ∈ annDirEdges K :=
                      (hLinkDirEdges hOri.2.2.1 z u).1.mpr (hFstPerm.mem_iff.mpr hu_in)
                    exact hu_nmem (hDirEdgeProps hOri (z, u) hzu_dir).2.1
                  have hxy_in_adj : (x, y) ∈ adjPairs ((a :: tl) ++ [a]) :=
                    hPermCyc.mem_iff.mp (hPerm_Kz.mem_iff.mpr List.mem_cons_self)
                  obtain ⟨L₁, L₂, hSplitEq⟩ := hAdjInfix ((a :: tl) ++ [a]) hxy_in_adj
                  let M : List (R3 × R3) := adjPairs (L₁ ++ [x]) ++ adjPairs (y :: L₂)
                  have hAdjOld : (adjPairs (L₁ ++ x :: y :: L₂)).Perm ((x, y) :: M) := by
                    rw [hAdjSplitAt L₁ x (y :: L₂)]
                    exact List.perm_middle
                  have hRestPerm : (K_rest.filterMap (linkFn z)).Perm M :=
                    ((hPerm_Kz.symm.trans hPermCyc).trans (hSplitEq ▸ hAdjOld)).cons_inv
                  have hAdjNew : (adjPairs (L₁ ++ x :: u :: y :: L₂)).Perm
                      ((x, u) :: (u, y) :: M) := by
                    rw [hAdjSplitAt L₁ x (u :: y :: L₂)]
                    change (adjPairs (L₁ ++ [x]) ++ (x, u) :: (u, y) :: adjPairs (y :: L₂)).Perm
                      ((x, u) :: (u, y) :: (adjPairs (L₁ ++ [x]) ++ adjPairs (y :: L₂)))
                    exact List.perm_middle.trans (List.Perm.cons (x, u) List.perm_middle)
                  have hArrowsNewPerm : (annLinkArrows K' z).Perm
                      (adjPairs (L₁ ++ x :: u :: y :: L₂)) := by
                    rw [hArrows_z]
                    exact (List.Perm.cons (x, u) (List.Perm.cons (u, y) hRestPerm)).trans
                      hAdjNew.symm
                  have hBuildCyc : ∃ tl' : List R3,
                      (a :: tl') ++ [a] = L₁ ++ x :: u :: y :: L₂ ∧
                      (a :: tl').Perm (u :: a :: tl) := by
                    cases L₂ with
                    | nil =>
                      have hEqSnoc : (a :: tl) ++ [a] = (L₁ ++ [x]) ++ [y] := by
                        simpa [List.append_assoc] using hSplitEq
                      obtain ⟨hHeadEq, hay⟩ := hSnocInj hEqSnoc
                      refine ⟨tl ++ [u], ?_, ?_⟩
                      · calc (a :: (tl ++ [u])) ++ [a]
                            = ((a :: tl) ++ [u]) ++ [a] := rfl
                          _ = ((L₁ ++ [x]) ++ [u]) ++ [y] := by rw [hHeadEq, hay]
                          _ = L₁ ++ x :: u :: y :: [] := by simp [List.append_assoc]
                      · change ((a :: tl) ++ [u]).Perm (u :: a :: tl)
                        exact List.perm_append_singleton u (a :: tl)
                    | cons d r =>
                      let L₂_ne : d :: r ≠ [] := List.cons_ne_nil d r
                      let L₂_init : List R3 := (d :: r).dropLast
                      let L₂_last : R3 := (d :: r).getLast L₂_ne
                      have hL₂_eq : d :: r = L₂_init ++ [L₂_last] :=
                        (List.dropLast_append_getLast L₂_ne).symm
                      have hEqSnoc : (a :: tl) ++ [a] = (L₁ ++ x :: y :: L₂_init) ++ [L₂_last] := by
                        rw [hL₂_eq] at hSplitEq
                        simpa [List.append_assoc] using hSplitEq
                      obtain ⟨hHeadEq, ha_last⟩ := hSnocInj hEqSnoc
                      have hL₂_eq_a : d :: r = L₂_init ++ [a] := by rw [hL₂_eq, ← ha_last]
                      cases L₁ with
                      | nil =>
                        simp only [List.nil_append, List.cons.injEq] at hHeadEq
                        obtain ⟨hax, htl_eq⟩ := hHeadEq
                        refine ⟨u :: y :: L₂_init, ?_, ?_⟩
                        · rw [hL₂_eq_a, hax]; simp
                        · rw [htl_eq]; exact List.Perm.swap u a _
                      | cons a₀ L₁' =>
                        simp only [List.cons_append, List.cons.injEq] at hHeadEq
                        obtain ⟨ha₀, htl_eq⟩ := hHeadEq
                        subst a₀
                        refine ⟨L₁' ++ x :: u :: y :: L₂_init, ?_, ?_⟩
                        · rw [hL₂_eq_a]; simp [List.append_assoc]
                        · rw [htl_eq]
                          have hEqL : a :: (L₁' ++ x :: u :: y :: L₂_init) =
                              ((a :: L₁') ++ [x]) ++ u :: (y :: L₂_init) := by
                            simp [List.append_assoc]
                          have hEqR : u :: a :: (L₁' ++ x :: y :: L₂_init) =
                              u :: (((a :: L₁') ++ [x]) ++ (y :: L₂_init)) := by
                            simp [List.append_assoc]
                          rw [hEqL, hEqR]
                          exact List.perm_middle
                  obtain ⟨tl', hCycEq, hPermUs'⟩ := hBuildCyc
                  refine ⟨a :: tl', ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
                  · exact hPermUs'.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu_not_usz, hNd_usz⟩)
                  · intro hz_in
                    rcases List.mem_cons.mp (hPermUs'.mem_iff.mp hz_in) with hzu | hz_old
                    · exact huz_ne hzu.symm
                    · exact hz_not_usz hz_old
                  · have hl := hPermUs'.length_eq
                    simp at hLen3 hl ⊢; omega
                  · rw [hCycEqAdj a tl', hCycEq]
                    exact hArrowsNewPerm
              · 
                rw [hLinEqAdj us_z] at hPermLin
                have hu_not_usz : u ∉ us_z := by
                  cases us_z with
                  | nil => simp
                  | cons a tl =>
                    intro hu_in
                    have htl_ne : tl ≠ [] := by intro h; subst h; simp at hLen2
                    have htl_eq := (List.dropLast_append_getLast htl_ne).symm
                    rcases List.mem_cons.mp hu_in with hua | htl_mem
                    · subst a
                      have hFstPerm : ((annLinkArrows K z).map Prod.fst).Perm (u :: tl.dropLast) := by
                        have hEq : u :: tl = (u :: tl.dropLast) ++ [tl.getLast htl_ne] :=
                          congrArg (u :: ·) htl_eq
                        rw [hEq] at hPermLin
                        simpa only [hAdjFst (u :: tl.dropLast) _] using hPermLin.map Prod.fst
                      have hzu_dir : (z, u) ∈ annDirEdges K :=
                        (hLinkDirEdges hOri.2.2.1 z u).1.mpr (hFstPerm.mem_iff.mpr List.mem_cons_self)
                      exact hu_nmem (hDirEdgeProps hOri (z, u) hzu_dir).2.1
                    · have hSndPerm : ((annLinkArrows K z).map Prod.snd).Perm tl := by
                        simpa only [hAdjSnd a tl] using hPermLin.map Prod.snd
                      have huz_dir : (u, z) ∈ annDirEdges K :=
                        (hLinkDirEdges hOri.2.2.1 z u).2.mpr (hSndPerm.mem_iff.mpr htl_mem)
                      exact hu_nmem (hDirEdgeProps hOri (u, z) huz_dir).1
                have hxy_in_adj : (x, y) ∈ adjPairs us_z :=
                  hPermLin.mem_iff.mp (hPerm_Kz.mem_iff.mpr List.mem_cons_self)
                obtain ⟨L₁, L₂, hSplitEq⟩ := hAdjInfix us_z hxy_in_adj
                let M : List (R3 × R3) := adjPairs (L₁ ++ [x]) ++ adjPairs (y :: L₂)
                have hAdjOld : (adjPairs (L₁ ++ x :: y :: L₂)).Perm ((x, y) :: M) := by
                  rw [hAdjSplitAt L₁ x (y :: L₂)]
                  exact List.perm_middle
                have hRestPerm : (K_rest.filterMap (linkFn z)).Perm M :=
                  ((hPerm_Kz.symm.trans hPermLin).trans (hSplitEq ▸ hAdjOld)).cons_inv
                let us'_z : List R3 := L₁ ++ x :: u :: y :: L₂
                have hAdjNew : (adjPairs us'_z).Perm ((x, u) :: (u, y) :: M) := by
                  dsimp only [us'_z]
                  rw [hAdjSplitAt L₁ x (u :: y :: L₂)]
                  change (adjPairs (L₁ ++ [x]) ++ (x, u) :: (u, y) :: adjPairs (y :: L₂)).Perm
                    ((x, u) :: (u, y) :: (adjPairs (L₁ ++ [x]) ++ adjPairs (y :: L₂)))
                  exact List.perm_middle.trans (List.Perm.cons (x, u) List.perm_middle)
                have hPermUs' : us'_z.Perm (u :: us_z) := by
                  have hEqL : us'_z = (L₁ ++ [x]) ++ u :: (y :: L₂) := by
                    simp [us'_z, List.append_assoc]
                  have hEqR : u :: us_z = u :: ((L₁ ++ [x]) ++ (y :: L₂)) := by
                    rw [hSplitEq]; simp [List.append_assoc]
                  rw [hEqL, hEqR]
                  exact List.perm_middle
                refine ⟨us'_z,
                  hPermUs'.nodup_iff.mpr (List.nodup_cons.mpr ⟨hu_not_usz, hNd_usz⟩), ?_,
                  Or.inr ⟨?_, ?_⟩⟩
                · intro hz_in
                  rcases List.mem_cons.mp (hPermUs'.mem_iff.mp hz_in) with hzu | hz_old
                  · exact huz_ne hzu.symm
                  · exact hz_not_usz hz_old
                · have hl := hPermUs'.length_eq
                  simp at hl; omega
                · rw [hLinEqAdj us'_z, hArrows_z]
                  exact (List.Perm.cons (x, u) (List.Perm.cons (u, y) hRestPerm)).trans hAdjNew.symm
            · 
              have ht₀_none : linkFn v t₀ = none := by
                rcases ht₀_cyc with rfl | rfl | rfl
                · exact hLinkFnNone hvx hvy hvz
                · exact hLinkFnNone hvy hvz hvx
                · exact hLinkFnNone hvz hvx hvy
              have hPerm_Kv : (annLinkArrows K v).Perm (K_rest.filterMap (linkFn v)) := by
                simpa only [annLinkArrows, List.filterMap_cons, ht₀_none] using
                  hK_perm.filterMap (linkFn v)
              have hArrows_v : annLinkArrows K' v = K_rest.filterMap (linkFn v) := by
                change ((x, u, z) :: (u, y, z) :: K_rest).filterMap (linkFn v) = _
                simp only [List.filterMap_cons, hLinkFnNone hvx hvu hvz, hLinkFnNone hvu hvy hvz]
              obtain ⟨us_v, hNd_v, hv_not_v, hBr_v⟩ := hOri.2.2.2.2 v hv_K
              rw [hArrows_v]
              rcases hBr_v with ⟨hl, hp⟩ | ⟨hl, hp⟩
              · exact ⟨us_v, hNd_v, hv_not_v, Or.inl ⟨hl, hPerm_Kv.symm.trans hp⟩⟩
              · exact ⟨us_v, hNd_v, hv_not_v, Or.inr ⟨hl, hPerm_Kv.symm.trans hp⟩⟩

    have hNcol_K' : ∀ t' ∈ K', ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
      intro t' ht'
      simp only [K', List.mem_cons] at ht'
      rcases ht' with rfl | rfl | ht'_r
      · exact hNcol_xuz
      · exact hNcol_uyz
      · exact hOri.2.2.1 t' (hrest_sub t' ht'_r)

    exact ⟨⟨hNodup_K', hNodup_DirK', hNcol_K', hConf_K', hFans_K'⟩,
      hSub_xuz, hSub_uyz, hCar_eq, hBdryCar_eq, hChi_eq, hPerm_bdryK', hVerts_K'⟩

  
  
  
  let B_outer : List (R3 × R3) := annBdryEdges (S ++ K_ext)
  let E_in₀ : List (R3 × R3) := (annBdryEdges S).map Prod.swap

  have hInd : ∀ (U' : List R3), (∀ w ∈ U', w ∈ annBdryCarrier S) →
      ∃ (K_cur : List AnnTri3) (E_in : List (R3 × R3)),
        IsOrientedTriSurf2 K_cur ∧
        annSurfCarrier K_cur = annSurfCarrier K_ext ∧
        annBdryCarrier K_cur = annBdryCarrier K_ext ∧
        annNegTwoChi K_cur = annNegTwoChi K_ext ∧
        (annBdryEdges K_cur).Perm (B_outer ++ E_in) ∧
        {z : R3 | ∃ e ∈ E_in, z ∈ segment ℝ e.1 e.2} = annBdryCarrier S ∧
        (∀ e ∈ E_in, ∃ e₀ ∈ annBdryEdges S, ∃ α β : ℝ,
          0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
          e.2 = (1 - α) • e₀.1 + α • e₀.2 ∧
          e.1 = (1 - β) • e₀.1 + β • e₀.2) ∧
        (∀ v : R3, v ∈ annSurfVerts K_cur ↔ v ∈ U' ∨ v ∈ annSurfVerts K_ext) ∧
        (∀ t' ∈ K_cur, t' ∈ K_ext ∨
          ∃ τ ∈ K_ext, (annTriSet τ ∩ annBdryCarrier S).Nonempty ∧ annTriSet t' ⊆ annTriSet τ) := by
    intro U'
    induction U' with
    | nil =>
      intro _
      refine ⟨K_ext, E_in₀, hOri_Kext, rfl, rfl, rfl, hPerm_Kext, ?_, ?_, ?_,
        fun t' ht' => Or.inl ht'⟩
      · ext z
        simp only [E_in₀, annBdryCarrier, List.mem_map, Set.mem_setOf_eq]
        constructor
        · rintro ⟨_, ⟨e₀, he₀, rfl⟩, hz⟩
          exact ⟨e₀, he₀, by simpa [segment_symm ℝ e₀.1 e₀.2] using hz⟩
        · rintro ⟨e₀, he₀, hz⟩
          exact ⟨e₀.swap, ⟨e₀, he₀, rfl⟩, by simpa [segment_symm ℝ e₀.2 e₀.1] using hz⟩
      · intro e he
        rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
        exact ⟨e₀, he₀, 0, 1, le_rfl, zero_lt_one, le_rfl, by simp, by simp⟩
      · intro v; simp
    | cons u us ih =>
      intro hU_all
      have hu_bdryS : u ∈ annBdryCarrier S := hU_all u List.mem_cons_self
      obtain ⟨K_us, E_in_us, hOri_us, hCar_us, hBdryCar_us, hChi_us,
        hPerm_us, hCarEin_us, hSubEin_us, hVerts_us, hOrigin_us⟩ :=
        ih (fun w hw => hU_all w (List.mem_cons_of_mem u hw))
      by_cases hu_mem : u ∈ annSurfVerts K_us
      · refine ⟨K_us, E_in_us, hOri_us, hCar_us, hBdryCar_us, hChi_us,
          hPerm_us, hCarEin_us, hSubEin_us, ?_, hOrigin_us⟩
        intro v
        rw [List.mem_cons]
        constructor
        · intro hv
          rcases (hVerts_us v).mp hv with hv_us | hv_Ke
          · exact Or.inl (Or.inr hv_us)
          · exact Or.inr hv_Ke
        · rintro ((rfl | hv_us) | hv_Ke)
          · exact hu_mem
          · exact (hVerts_us v).mpr (Or.inl hv_us)
          · exact (hVerts_us v).mpr (Or.inr hv_Ke)
      · have hu_in_Ein : ∃ e ∈ E_in_us, u ∈ segment ℝ e.1 e.2 := by
          have h := hu_bdryS; rw [← hCarEin_us] at h; exact h
        rcases hu_in_Ein with ⟨⟨x, y⟩, hxy_Ein, hu_seg⟩
        obtain ⟨E₁, E₂, hEin_split⟩ := List.mem_iff_append.mp hxy_Ein
        let B_keep : List (R3 × R3) := B_outer ++ (E₁ ++ E₂)
        have hEin_perm : E_in_us.Perm ((x, y) :: (E₁ ++ E₂)) := by
          rw [hEin_split]; exact List.perm_middle
        have hPerm_us_xy : (annBdryEdges K_us).Perm ((x, y) :: B_keep) :=
          hPerm_us.trans ((hEin_perm.append_left B_outer).trans List.perm_middle)
        have hxy_bdry_us : (x, y) ∈ annBdryEdges K_us :=
          hPerm_us_xy.mem_iff.mpr List.mem_cons_self
        have hxy_dir_us : (x, y) ∈ annDirEdges K_us :=
          ((hBdryEdgesIff K_us (x, y)).mp hxy_bdry_us).1
        have hxy_props := hDirEdgeProps hOri_us (x, y) hxy_dir_us
        have hx_ne_u : x ≠ u := fun h => hu_mem (h ▸ hxy_props.1)
        have hy_ne_u : y ≠ u := fun h => hu_mem (h ▸ hxy_props.2.1)
        have hu_open : u ∈ openSegment ℝ x y :=
          mem_openSegment_of_ne_left_right hx_ne_u hy_ne_u hu_seg
        obtain ⟨t₀, ht₀_us, z, ht₀_cyc⟩ := hDirEdgeTri hxy_dir_us
        obtain ⟨K₁, K₂, hKus_split⟩ := List.mem_iff_append.mp ht₀_us
        obtain ⟨hOri_next, hSub_xuz, hSub_uyz, hCar_next, hBdryCar_next,
          hChi_next, hPerm_bdry_next, hVerts_next⟩ :=
          hOneStepStellarSplit K_us K₁ K₂ t₀ x y z u B_keep hOri_us hKus_split
            ht₀_cyc hxy_bdry_us hPerm_us_xy hu_mem hu_open
        let K_next : List AnnTri3 := (x, u, z) :: (u, y, z) :: (K₁ ++ K₂)
        let E_in_next : List (R3 × R3) := (x, u) :: (u, y) :: (E₁ ++ E₂)
        refine ⟨K_next, E_in_next, hOri_next,
          hCar_next.trans hCar_us, hBdryCar_next.trans hBdryCar_us, hChi_next.trans hChi_us,
          ?_, ?_, ?_, ?_, ?_⟩
        · have hB_perm : ((x, u) :: (u, y) :: B_keep).Perm (B_outer ++ E_in_next) := by
            have hp : (B_outer ++ E_in_next).Perm ((x, u) :: (u, y) :: B_keep) :=
              List.perm_middle.trans (List.Perm.cons (x, u) List.perm_middle)
            exact hp.symm
          exact hPerm_bdry_next.trans hB_perm
        · have hSegEq := hSegSplitUnion hu_open
          rw [← hCarEin_us]
          ext p
          simp only [E_in_next, List.mem_cons, Set.mem_setOf_eq]
          constructor
          · rintro ⟨e, rfl | rfl | he_r, hp⟩
            · exact ⟨(x, y), hxy_Ein, hSegEq ▸ Or.inl hp⟩
            · exact ⟨(x, y), hxy_Ein, hSegEq ▸ Or.inr hp⟩
            · exact ⟨e, hEin_perm.mem_iff.mpr (List.mem_cons_of_mem _ he_r), hp⟩
          · rintro ⟨e, he, hp⟩
            rcases List.mem_cons.mp (hEin_perm.mem_iff.mp he) with rfl | he_r
            · rw [← hSegEq] at hp
              rcases hp with hp1 | hp2
              · exact ⟨(x, u), Or.inl rfl, hp1⟩
              · exact ⟨(u, y), Or.inr (Or.inl rfl), hp2⟩
            · exact ⟨e, Or.inr (Or.inr he_r), hp⟩
        · intro e he
          obtain ⟨e₀, he₀, α, β, hα0, hαβ_lt, hβ1, hy_eq, hx_eq⟩ := hSubEin_us (x, y) hxy_Ein
          rcases hu_open with ⟨a, b, ha, hb, hab, hu_ab⟩
          let μ : ℝ := a * β + b * α
          have hα_lt_μ : α < μ := by
            have hdiff : μ - α = a * (β - α) := by
              calc a * β + b * α - α = a * β + b * α - (a + b) * α := by rw [hab, one_mul]
                _ = a * (β - α) := by ring
            linarith [mul_pos ha (show 0 < β - α by linarith)]
          have hμ_lt_β : μ < β := by
            have hdiff : β - μ = b * (β - α) := by
              calc β - (a * β + b * α) = (a + b) * β - (a * β + b * α) := by rw [hab, one_mul]
                _ = b * (β - α) := by ring
            linarith [mul_pos hb (show 0 < β - α by linarith)]
          have hu_param : u = (1 - μ) • e₀.1 + μ • e₀.2 := by
            have h1μ : 1 - μ = a * (1 - β) + b * (1 - α) := by
              dsimp [μ]; linarith
            calc u = a • x + b • y := hu_ab.symm
              _ = a • ((1 - β) • e₀.1 + β • e₀.2) + b • ((1 - α) • e₀.1 + α • e₀.2) := by
                  rw [← hx_eq, ← hy_eq]
              _ = (a * (1 - β) + b * (1 - α)) • e₀.1 + (a * β + b * α) • e₀.2 := by module
              _ = (1 - μ) • e₀.1 + μ • e₀.2 := by rw [← h1μ]
          simp only [E_in_next, List.mem_cons] at he
          rcases he with rfl | rfl | he_r
          · exact ⟨e₀, he₀, μ, β, le_of_lt (lt_of_le_of_lt hα0 hα_lt_μ), hμ_lt_β, hβ1,
              hu_param, hx_eq⟩
          · exact ⟨e₀, he₀, α, μ, hα0, hα_lt_μ, le_of_lt (lt_of_lt_of_le hμ_lt_β hβ1),
              hy_eq, hu_param⟩
          · exact hSubEin_us e (hEin_perm.mem_iff.mpr (List.mem_cons_of_mem _ he_r))
        · intro v
          rw [hVerts_next, hVerts_us, List.mem_cons]
          exact or_assoc.symm
        · intro t' ht'
          have hu_in_t₀ : u ∈ annTriSet t₀ := by
            dsimp only [annTriSet]; rw [hCycVertSet ht₀_cyc]
            exact (convex_convexHull ℝ _).segment_subset
              (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hu_seg
          have ht₀_meets_S : (annTriSet t₀ ∩ annBdryCarrier S).Nonempty :=
            ⟨u, hu_in_t₀, hu_bdryS⟩
          simp only [K_next, List.mem_cons] at ht'
          rcases ht' with rfl | rfl | ht'_r
          · rcases hOrigin_us t₀ ht₀_us with ht₀_Ke | ⟨τ, hτ_Ke, hτ_ne, ht₀_sub⟩
            · exact Or.inr ⟨t₀, ht₀_Ke, ht₀_meets_S, hSub_xuz⟩
            · exact Or.inr ⟨τ, hτ_Ke, hτ_ne, hSub_xuz.trans ht₀_sub⟩
          · rcases hOrigin_us t₀ ht₀_us with ht₀_Ke | ⟨τ, hτ_Ke, hτ_ne, ht₀_sub⟩
            · exact Or.inr ⟨t₀, ht₀_Ke, ht₀_meets_S, hSub_uyz⟩
            · exact Or.inr ⟨τ, hτ_Ke, hτ_ne, hSub_uyz.trans ht₀_sub⟩
          · have ht'_us : t' ∈ K_us := by
              rw [hKus_split]
              rcases List.mem_append.mp ht'_r with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
            exact hOrigin_us t' ht'_us

  
  
  
  let B_int : List (R3 × R3) := B_S₁.flatMap splitMid
  let U_int : List R3 := B_int.flatMap (fun d => [d.1, d.2])
  let G_tgt : List (R3 × R3) := B_int.map Prod.swap

  have hMidHelper : ∀ {a b : R3}, a ≠ b →
      let m : R3 := (1 / 2 : ℝ) • (a + b)
      m ∈ openSegment ℝ a b ∧
      a ≠ m ∧ m ≠ b ∧
      openSegment ℝ a m ⊆ openSegment ℝ a b ∧
      openSegment ℝ m b ⊆ openSegment ℝ a b ∧
      m ∉ openSegment ℝ a m ∧
      m ∉ openSegment ℝ m b := by
    intro a b hab m
    have hm_open : m ∈ openSegment ℝ a b :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by dsimp [m]; module⟩
    have ha_ne_m : a ≠ m := by
      intro hEq
      have h0 : (1 / 2 : ℝ) • (b - a) = 0 := by
        calc (1 / 2 : ℝ) • (b - a) = (1 / 2 : ℝ) • (a + b) - a := by module
          _ = m - a := rfl
          _ = 0 := sub_eq_zero.mpr hEq.symm
      rcases smul_eq_zero.mp h0 with h12 | hba
      · norm_num at h12
      · exact hab (sub_eq_zero.mp hba).symm
    have hm_ne_b : m ≠ b := by
      intro hEq
      have h0 : (1 / 2 : ℝ) • (a - b) = 0 := by
        calc (1 / 2 : ℝ) • (a - b) = (1 / 2 : ℝ) • (a + b) - b := by module
          _ = m - b := rfl
          _ = 0 := sub_eq_zero.mpr hEq
      rcases smul_eq_zero.mp h0 with h12 | hab0
      · norm_num at h12
      · exact hab (sub_eq_zero.mp hab0)
    refine ⟨hm_open, ha_ne_m, hm_ne_b, ?_, ?_, ?_, ?_⟩
    · rintro z ⟨r, s, hr, hs, hrs, rfl⟩
      exact ⟨r + s / 2, s / 2, by linarith, by linarith, by linarith, by dsimp [m]; module⟩
    · rintro z ⟨r, s, hr, hs, hrs, rfl⟩
      exact ⟨r / 2, r / 2 + s, by linarith, by linarith, by linarith, by dsimp [m]; module⟩
    · rintro ⟨r, s, hr, hs, hrs, hm_eq⟩
      have h0 : (r / 2) • (a - b) = 0 := by
        have hrs' : r = 1 - s := by linarith
        calc (r / 2) • (a - b) = (r • a + s • ((1 / 2 : ℝ) • (a + b))) - (1 / 2 : ℝ) • (a + b) := by
              rw [hrs']; module
          _ = m - m := by dsimp [m] at hm_eq ⊢; rw [hm_eq]
          _ = 0 := sub_self m
      rcases smul_eq_zero.mp h0 with hr2 | hab0
      · linarith
      · exact hab (sub_eq_zero.mp hab0)
    · rintro ⟨r, s, hr, hs, hrs, hm_eq⟩
      have h0 : (s / 2) • (b - a) = 0 := by
        have hrs' : s = 1 - r := by linarith
        calc (s / 2) • (b - a) = (r • ((1 / 2 : ℝ) • (a + b)) + s • b) - (1 / 2 : ℝ) • (a + b) := by
              rw [hrs']; module
          _ = m - m := by dsimp [m] at hm_eq ⊢; rw [hm_eq]
          _ = 0 := sub_self m
      rcases smul_eq_zero.mp h0 with hs2 | hba0
      · linarith
      · exact hab (sub_eq_zero.mp hba0).symm

  have hUint_in_BdryS : ∀ w ∈ U_int, w ∈ annBdryCarrier S := by
    intro w hw
    dsimp only [U_int, B_int] at hw
    rw [List.mem_flatMap] at hw
    rcases hw with ⟨d, hd, hwd⟩
    rw [List.mem_flatMap] at hd
    rcases hd with ⟨e, he, hde⟩
    rw [← hCar_BS1]
    refine ⟨e, he, ?_⟩
    have hm_seg : (1 / 2 : ℝ) • (e.1 + e.2) ∈ segment ℝ e.1 e.2 :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    simp only [splitMid, List.mem_cons, List.not_mem_nil, or_false] at hde hwd
    rcases hde with rfl | rfl <;> rcases hwd with rfl | rfl
    · exact left_mem_segment ℝ e.1 e.2
    · exact hm_seg
    · exact hm_seg
    · exact right_mem_segment ℝ e.1 e.2

  obtain ⟨K_ext', E_in', hOri_Kext', hCar_Kext', hBdryCar_Kext', hChi_Kext',
    hPerm_Kext', hCarEin', hSubEin', hVerts_Kext', hOrigin_Kext'⟩ := hInd U_int hUint_in_BdryS

  have hNodup_Ein' : E_in'.Nodup :=
    (List.nodup_append.mp (hPerm_Kext'.nodup_iff.mp (hOri_Kext'.2.1.filter _))).2.1

  have hNodup_Bint : B_int.Nodup := by
    have hGen : ∀ L : List (R3 × R3),
        L.Nodup →
        (∀ e ∈ L, e.1 ≠ e.2) →
        (∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → Disjoint (openSegment ℝ e₁.1 e₁.2) (openSegment ℝ e₂.1 e₂.2)) →
        (L.flatMap splitMid).Nodup := by
      intro L
      induction L with
      | nil => intros; simp
      | cons e es ihL =>
        intro hNd hNe hDisj
        obtain ⟨he_nmem, hNd_es⟩ := List.nodup_cons.mp hNd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ihL hNd_es (fun x hx => hNe x (List.mem_cons_of_mem _ hx))
          (fun x₁ hx₁ x₂ hx₂ hxne =>
            hDisj x₁ (List.mem_cons_of_mem _ hx₁) x₂ (List.mem_cons_of_mem _ hx₂) hxne), ?_⟩
        · obtain ⟨_, ha_m, _, _, _, _, _⟩ := hMidHelper (hNe e List.mem_cons_self)
          simp only [splitMid, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_false_eq_true, List.nodup_nil, and_true]
          exact fun hEq => ha_m (Prod.ext_iff.mp hEq).1
        · intro d₁ hd₁ d₂ hd₂ hd_eq
          subst hd_eq
          rw [List.mem_flatMap] at hd₂
          rcases hd₂ with ⟨e', he'_es, hd_e'⟩
          have he_ne_e' : e ≠ e' := fun h => he_nmem (h ▸ he'_es)
          obtain ⟨_, ha_m1, hm_b1, hSubL1, hSubR1, _, _⟩ := hMidHelper (hNe e List.mem_cons_self)
          obtain ⟨_, ha_m2, hm_b2, hSubL2, hSubR2, _, _⟩ :=
            hMidHelper (hNe e' (List.mem_cons_of_mem _ he'_es))
          have hd_ne : d₁.1 ≠ d₁.2 := by
            simp only [splitMid, List.mem_cons, List.not_mem_nil, or_false] at hd₁
            rcases hd₁ with rfl | rfl
            · exact ha_m1
            · exact hm_b1
          let md : R3 := (1 / 2 : ℝ) • (d₁.1 + d₁.2)
          have hmd_d : md ∈ openSegment ℝ d₁.1 d₁.2 := (hMidHelper hd_ne).1
          have hmd_1 : md ∈ openSegment ℝ e.1 e.2 := by
            simp only [splitMid, List.mem_cons, List.not_mem_nil, or_false] at hd₁
            rcases hd₁ with rfl | rfl
            · exact hSubL1 hmd_d
            · exact hSubR1 hmd_d
          have hmd_2 : md ∈ openSegment ℝ e'.1 e'.2 := by
            simp only [splitMid, List.mem_cons, List.not_mem_nil, or_false] at hd_e'
            rcases hd_e' with rfl | rfl
            · exact hSubL2 hmd_d
            · exact hSubR2 hmd_d
          exact Set.disjoint_left.mp
            (hDisj e List.mem_cons_self e' (List.mem_cons_of_mem _ he'_es) he_ne_e')
            hmd_1 hmd_2
    exact hGen B_S₁ hNodup_BS1 (fun e he => (hSub_BS1 e he).1) hDisjOpen_BS1

  have hNodup_Gtgt : G_tgt.Nodup := hNodup_Bint.map Prod.swap_injective

  have hCar_Gtgt : {z : R3 | ∃ g ∈ G_tgt, z ∈ segment ℝ g.1 g.2} = annBdryCarrier S := by
    rw [← hCar_BS1]
    ext z
    simp only [G_tgt, B_int, List.mem_map, List.mem_flatMap, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨d, ⟨e, he, hd_e⟩, rfl⟩, hz⟩
      have hz_d : z ∈ segment ℝ d.1 d.2 := by simpa [segment_symm ℝ d.2 d.1] using hz
      have hSegEq := hSegSplitUnion (hMidHelper (hSub_BS1 e he).1).1
      refine ⟨e, he, ?_⟩
      simp only [splitMid, List.mem_cons, List.not_mem_nil, or_false] at hd_e
      rcases hd_e with rfl | rfl
      · exact hSegEq ▸ Or.inl hz_d
      · exact hSegEq ▸ Or.inr hz_d
    · rintro ⟨e, he, hz⟩
      have hSegEq := hSegSplitUnion (hMidHelper (hSub_BS1 e he).1).1
      rw [← hSegEq] at hz
      rcases hz with hz1 | hz2
      · refine ⟨((1 / 2 : ℝ) • (e.1 + e.2), e.1), ⟨(e.1, (1 / 2 : ℝ) • (e.1 + e.2)),
          ⟨e, he, by simp [splitMid]⟩, rfl⟩, ?_⟩
        simpa [segment_symm ℝ e.1 _] using hz1
      · refine ⟨(e.2, (1 / 2 : ℝ) • (e.1 + e.2)), ⟨((1 / 2 : ℝ) • (e.1 + e.2), e.2),
          ⟨e, he, by simp [splitMid]⟩, rfl⟩, ?_⟩
        simpa [segment_symm ℝ _ e.2] using hz2

  let IsGoodSubEdge : R3 × R3 → Prop := fun f =>
    f.1 ∈ U_int ∧
    f.2 ∈ U_int ∧
    f.1 ≠ f.2 ∧
    (∀ w ∈ U_int, w ∉ openSegment ℝ f.1 f.2) ∧
    ∃ e₀ ∈ annBdryEdges S, ∃ α β : ℝ,
      0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
      f.2 = (1 - α) • e₀.1 + α • e₀.2 ∧
      f.1 = (1 - β) • e₀.1 + β • e₀.2

  have hEin_good : ∀ f ∈ E_in', IsGoodSubEdge f := by
    intro f hf
    have hf_bdry : f ∈ annBdryEdges K_ext' :=
      hPerm_Kext'.mem_iff.mpr (List.mem_append_right _ hf)
    have hf_props := hDirEdgeProps hOri_Kext' f ((hBdryEdgesIff K_ext' f).mp hf_bdry).1
    have hEndInU : ∀ v : R3, v ∈ annSurfVerts K_ext' → v ∈ annBdryCarrier S → v ∈ U_int := by
      intro v hv_K' hv_bS
      rcases (hVerts_Kext' v).mp hv_K' with hv_U | hv_Ke
      · exact hv_U
      · obtain ⟨e, he, hve⟩ := hVerts_BS1 v (hVerts_KS v hv_Ke hv_bS) hv_bS
        dsimp only [U_int, B_int]
        rw [List.mem_flatMap]
        rcases hve with rfl | rfl
        · exact ⟨(e.1, (1 / 2 : ℝ) • (e.1 + e.2)),
            List.mem_flatMap.mpr ⟨e, he, by simp [splitMid]⟩, by simp⟩
        · exact ⟨((1 / 2 : ℝ) • (e.1 + e.2), e.2),
            List.mem_flatMap.mpr ⟨e, he, by simp [splitMid]⟩, by simp⟩
    have hf1_bS : f.1 ∈ annBdryCarrier S := by
      rw [← hCarEin']; exact ⟨f, hf, left_mem_segment ℝ f.1 f.2⟩
    have hf2_bS : f.2 ∈ annBdryCarrier S := by
      rw [← hCarEin']; exact ⟨f, hf, right_mem_segment ℝ f.1 f.2⟩
    refine ⟨hEndInU f.1 hf_props.1 hf1_bS, hEndInU f.2 hf_props.2.1 hf2_bS,
      hf_props.2.2.1,
      fun w hw => hf_props.2.2.2 w ((hVerts_Kext' w).mpr (Or.inl hw)),
      hSubEin' f hf⟩

  have hGtgt_good : ∀ g ∈ G_tgt, IsGoodSubEdge g := by
    intro g hg
    rcases List.mem_map.mp hg with ⟨d, hd_Bint, rfl⟩
    have hd_Bint' := hd_Bint
    dsimp only [B_int] at hd_Bint'
    rcases List.mem_flatMap.mp hd_Bint' with ⟨e, he, hd_e⟩
    obtain ⟨he_ne, he_no_end, e₀, he₀, α, β, hα0, hαβ_lt, hβ1, he1_eq, he2_eq⟩ := hSub_BS1 e he
    obtain ⟨_, ha_m, hm_b, hSubL, hSubR, hm_nL, hm_nR⟩ := hMidHelper he_ne
    have hm_param : (1 / 2 : ℝ) • (e.1 + e.2) =
        (1 - (α + β) / 2) • e₀.1 + ((α + β) / 2) • e₀.2 := by
      rw [he1_eq, he2_eq]; module
    have hd1_U : d.1 ∈ U_int := List.mem_flatMap.mpr ⟨d, hd_Bint, by simp⟩
    have hd2_U : d.2 ∈ U_int := List.mem_flatMap.mpr ⟨d, hd_Bint, by simp⟩
    have hd_no_U : ∀ w ∈ U_int, w ∉ openSegment ℝ d.2 d.1 := by
      intro w hw hw_open
      rw [openSegment_symm] at hw_open
      have hw_in_e : w ∈ openSegment ℝ e.1 e.2 ∧ w ≠ (1 / 2 : ℝ) • (e.1 + e.2) := by
        simp only [splitMid, List.mem_cons, List.not_mem_nil, or_false] at hd_e
        rcases hd_e with rfl | rfl
        · exact ⟨hSubL hw_open, fun h => hm_nL (h ▸ hw_open)⟩
        · exact ⟨hSubR hw_open, fun h => hm_nR (h ▸ hw_open)⟩
      dsimp only [U_int, B_int] at hw
      rcases List.mem_flatMap.mp hw with ⟨d', hd', hwd'⟩
      rcases List.mem_flatMap.mp hd' with ⟨e', he', hd'_e'⟩
      simp only [splitMid, List.mem_cons, List.not_mem_nil, or_false] at hd'_e' hwd'
      have hw_tri : w = e'.1 ∨ w = e'.2 ∨ w = (1 / 2 : ℝ) • (e'.1 + e'.2) := by
        rcases hd'_e' with rfl | rfl <;> rcases hwd' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      rcases hw_tri with rfl | rfl | rfl
      · exact (he_no_end e' he').1 hw_in_e.1
      · exact (he_no_end e' he').2 hw_in_e.1
      · by_cases he_eq : e' = e
        · subst he_eq; exact hw_in_e.2 rfl
        · have hm'_open : (1 / 2 : ℝ) • (e'.1 + e'.2) ∈ openSegment ℝ e'.1 e'.2 :=
            (hMidHelper (hSub_BS1 e' he').1).1
          exact Set.disjoint_left.mp (hDisjOpen_BS1 e' he' e he he_eq) hm'_open hw_in_e.1
    simp only [splitMid, List.mem_cons, List.not_mem_nil, or_false] at hd_e
    rcases hd_e with rfl | rfl
    · exact ⟨hd2_U, hd1_U, ha_m.symm, hd_no_U,
        e₀, he₀, α, (α + β) / 2, hα0, by linarith, by linarith, he1_eq, hm_param⟩
    · exact ⟨hd2_U, hd1_U, hm_b.symm, hd_no_U,
        e₀, he₀, (α + β) / 2, β, by linarith, by linarith, hβ1, hm_param, he2_eq⟩

  have hGoodOverlapEq : ∀ {f₁ f₂ : R3 × R3} {z : R3},
      IsGoodSubEdge f₁ → IsGoodSubEdge f₂ →
      z ∈ openSegment ℝ f₁.1 f₁.2 → z ∈ openSegment ℝ f₂.1 f₂.2 → f₁ = f₂ := by
    rintro f₁ f₂ z
      ⟨hf₁_1U, hf₁_2U, hf₁_ne, hf₁_noU, e₀₁, he₀₁, α₁, β₁, hα₁_0, hαβ₁, hβ₁_1, hf₁_2, hf₁_1⟩
      ⟨hf₂_1U, hf₂_2U, _, hf₂_noU, e₀₂, he₀₂, α₂, β₂, hα₂_0, hαβ₂, hβ₂_1, hf₂_2, hf₂_1⟩
      ⟨a₁, b₁, ha₁, hb₁, hab₁, hz₁⟩ ⟨a₂, b₂, ha₂, hb₂, hab₂, hz₂⟩
    let θ₁ : ℝ := a₁ * β₁ + b₁ * α₁
    let θ₂ : ℝ := a₂ * β₂ + b₂ * α₂
    have hθ₁_lo : α₁ < θ₁ := by
      have hd : θ₁ - α₁ = a₁ * (β₁ - α₁) := by
        calc a₁ * β₁ + b₁ * α₁ - α₁ = a₁ * β₁ + b₁ * α₁ - (a₁ + b₁) * α₁ := by rw [hab₁, one_mul]
          _ = a₁ * (β₁ - α₁) := by ring
      linarith [mul_pos ha₁ (show 0 < β₁ - α₁ by linarith)]
    have hθ₁_hi : θ₁ < β₁ := by
      have hd : β₁ - θ₁ = b₁ * (β₁ - α₁) := by
        calc β₁ - (a₁ * β₁ + b₁ * α₁) = (a₁ + b₁) * β₁ - (a₁ * β₁ + b₁ * α₁) := by rw [hab₁, one_mul]
          _ = b₁ * (β₁ - α₁) := by ring
      linarith [mul_pos hb₁ (show 0 < β₁ - α₁ by linarith)]
    have hθ₂_lo : α₂ < θ₂ := by
      have hd : θ₂ - α₂ = a₂ * (β₂ - α₂) := by
        calc a₂ * β₂ + b₂ * α₂ - α₂ = a₂ * β₂ + b₂ * α₂ - (a₂ + b₂) * α₂ := by rw [hab₂, one_mul]
          _ = a₂ * (β₂ - α₂) := by ring
      linarith [mul_pos ha₂ (show 0 < β₂ - α₂ by linarith)]
    have hθ₂_hi : θ₂ < β₂ := by
      have hd : β₂ - θ₂ = b₂ * (β₂ - α₂) := by
        calc β₂ - (a₂ * β₂ + b₂ * α₂) = (a₂ + b₂) * β₂ - (a₂ * β₂ + b₂ * α₂) := by rw [hab₂, one_mul]
          _ = b₂ * (β₂ - α₂) := by ring
      linarith [mul_pos hb₂ (show 0 < β₂ - α₂ by linarith)]
    have hz_e₁ : (1 - θ₁) • e₀₁.1 + θ₁ • e₀₁.2 = z := by
      have h1 : 1 - θ₁ = a₁ * (1 - β₁) + b₁ * (1 - α₁) := by dsimp [θ₁]; linarith
      calc (1 - θ₁) • e₀₁.1 + θ₁ • e₀₁.2
          = a₁ • ((1 - β₁) • e₀₁.1 + β₁ • e₀₁.2) + b₁ • ((1 - α₁) • e₀₁.1 + α₁ • e₀₁.2) := by
              rw [h1]; dsimp [θ₁]; module
        _ = a₁ • f₁.1 + b₁ • f₁.2 := by rw [← hf₁_1, ← hf₁_2]
        _ = z := hz₁
    have hz_e₂ : (1 - θ₂) • e₀₂.1 + θ₂ • e₀₂.2 = z := by
      have h1 : 1 - θ₂ = a₂ * (1 - β₂) + b₂ * (1 - α₂) := by dsimp [θ₂]; linarith
      calc (1 - θ₂) • e₀₂.1 + θ₂ • e₀₂.2
          = a₂ • ((1 - β₂) • e₀₂.1 + β₂ • e₀₂.2) + b₂ • ((1 - α₂) • e₀₂.1 + α₂ • e₀₂.2) := by
              rw [h1]; dsimp [θ₂]; module
        _ = a₂ • f₂.1 + b₂ • f₂.2 := by rw [← hf₂_1, ← hf₂_2]
        _ = z := hz₂
    have he₀_eq : e₀₁ = e₀₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hDisjOpen_ref e₀₁ he₀₁ e₀₂ he₀₂ hne)
        ⟨1 - θ₁, θ₁, by linarith, by linarith, by ring, hz_e₁⟩
        ⟨1 - θ₂, θ₂, by linarith, by linarith, by ring, hz_e₂⟩
    subst he₀_eq
    have he₀_ne : e₀₁.1 ≠ e₀₁.2 :=
      (hDirEdgeProps hOri_S e₀₁ ((hBdryEdgesIff S e₀₁).mp he₀₁).1).2.2.1
    have hθ_eq : θ₁ = θ₂ := by
      have h0 : (θ₁ - θ₂) • (e₀₁.2 - e₀₁.1) = 0 := by
        calc (θ₁ - θ₂) • (e₀₁.2 - e₀₁.1)
            = ((1 - θ₁) • e₀₁.1 + θ₁ • e₀₁.2) - ((1 - θ₂) • e₀₁.1 + θ₂ • e₀₁.2) := by module
          _ = z - z := by rw [hz_e₁, hz_e₂]
          _ = 0 := sub_self z
      rcases smul_eq_zero.mp h0 with hθ0 | he0
      · linarith
      · exact False.elim (he₀_ne (sub_eq_zero.mp he0).symm)
    have hParamInOpen : ∀ {f : R3 × R3} {α β t : ℝ},
        α < t → t < β →
        f.2 = (1 - α) • e₀₁.1 + α • e₀₁.2 →
        f.1 = (1 - β) • e₀₁.1 + β • e₀₁.2 →
        (1 - t) • e₀₁.1 + t • e₀₁.2 ∈ openSegment ℝ f.1 f.2 := by
      intro f α β t hαt htβ hf2 hf1
      have hba_pos : 0 < β - α := by linarith
      let s : ℝ := (β - t) / (β - α)
      have hs_pos : 0 < s := div_pos (by linarith) hba_pos
      have h1s_eq : 1 - s = (t - α) / (β - α) := by
        dsimp [s]; rw [one_sub_div (ne_of_gt hba_pos)]; ring_nf
      have h1s_pos : 0 < 1 - s := by rw [h1s_eq]; exact div_pos (by linarith) hba_pos
      refine ⟨1 - s, s, h1s_pos, hs_pos, by ring, ?_⟩
      have hsβ : (1 - s) * β + s * α = t := by
        have hm1 : (1 - s) * (β - α) = t - α := by
          rw [h1s_eq]; exact div_mul_cancel₀ _ (ne_of_gt hba_pos)
        have hm2 : s * (β - α) = β - t := div_mul_cancel₀ _ (ne_of_gt hba_pos)
        linarith
      have hs1 : (1 - s) * (1 - β) + s * (1 - α) = 1 - t := by linarith
      calc (1 - s) • f.1 + s • f.2
          = (1 - s) • ((1 - β) • e₀₁.1 + β • e₀₁.2) + s • ((1 - α) • e₀₁.1 + α • e₀₁.2) := by
              rw [hf1, hf2]
        _ = ((1 - s) * (1 - β) + s * (1 - α)) • e₀₁.1 + ((1 - s) * β + s * α) • e₀₁.2 := by module
        _ = (1 - t) • e₀₁.1 + t • e₀₁.2 := by rw [hs1, hsβ]
    have hα_eq : α₁ = α₂ := by
      rcases lt_trichotomy α₁ α₂ with hlt | heq | hgt
      · exfalso
        have hin := hParamInOpen hlt (by linarith : α₂ < β₁) hf₁_2 hf₁_1
        rw [← hf₂_2] at hin
        exact hf₁_noU f₂.2 hf₂_2U hin
      · exact heq
      · exfalso
        have hin := hParamInOpen hgt (by linarith : α₁ < β₂) hf₂_2 hf₂_1
        rw [← hf₁_2] at hin
        exact hf₂_noU f₁.2 hf₁_2U hin
    have hβ_eq : β₁ = β₂ := by
      rcases lt_trichotomy β₁ β₂ with hlt | heq | hgt
      · exfalso
        have hin := hParamInOpen (by linarith : α₂ < β₁) hlt hf₂_2 hf₂_1
        rw [← hf₁_1] at hin
        exact hf₂_noU f₁.1 hf₁_1U hin
      · exact heq
      · exfalso
        have hin := hParamInOpen (by linarith : α₁ < β₂) hgt hf₁_2 hf₁_1
        rw [← hf₂_1] at hin
        exact hf₁_noU f₂.1 hf₂_1U hin
    exact Prod.ext (by rw [hf₁_1, hf₂_1, hβ_eq]) (by rw [hf₁_2, hf₂_2, hα_eq])

  have hPerm_Ein_Gtgt : E_in'.Perm G_tgt := by
    rw [List.perm_ext_iff_of_nodup hNodup_Ein' hNodup_Gtgt]
    intro f
    constructor
    · intro hf
      have hfg := hEin_good f hf
      let mf : R3 := (1 / 2 : ℝ) • (f.1 + f.2)
      have hmf_open : mf ∈ openSegment ℝ f.1 f.2 := (hMidHelper hfg.2.2.1).1
      have hmf_notU : mf ∉ U_int := fun hU => hfg.2.2.2.1 mf hU hmf_open
      have hmf_G : mf ∈ {z : R3 | ∃ g ∈ G_tgt, z ∈ segment ℝ g.1 g.2} := by
        rw [hCar_Gtgt, ← hCarEin']
        exact ⟨f, hf, openSegment_subset_segment ℝ f.1 f.2 hmf_open⟩
      rcases hmf_G with ⟨g, hg, hmf_seg_g⟩
      have hgg := hGtgt_good g hg
      have hmf_open_g : mf ∈ openSegment ℝ g.1 g.2 :=
        mem_openSegment_of_ne_left_right
          (fun h => hmf_notU (h ▸ hgg.1))
          (fun h => hmf_notU (h ▸ hgg.2.1))
          hmf_seg_g
      rwa [hGoodOverlapEq hfg hgg hmf_open hmf_open_g]
    · intro hf
      have hfg := hGtgt_good f hf
      let mf : R3 := (1 / 2 : ℝ) • (f.1 + f.2)
      have hmf_open : mf ∈ openSegment ℝ f.1 f.2 := (hMidHelper hfg.2.2.1).1
      have hmf_notU : mf ∉ U_int := fun hU => hfg.2.2.2.1 mf hU hmf_open
      have hmf_E : mf ∈ {z : R3 | ∃ e ∈ E_in', z ∈ segment ℝ e.1 e.2} := by
        rw [hCarEin', ← hCar_Gtgt]
        exact ⟨f, hf, openSegment_subset_segment ℝ f.1 f.2 hmf_open⟩
      rcases hmf_E with ⟨e, he, hmf_seg_e⟩
      have heg := hEin_good e he
      have hmf_open_e : mf ∈ openSegment ℝ e.1 e.2 :=
        mem_openSegment_of_ne_left_right
          (fun h => hmf_notU (h ▸ heg.1))
          (fun h => hmf_notU (h ▸ heg.2.1))
          hmf_seg_e
      rwa [hGoodOverlapEq hfg heg hmf_open hmf_open_e]

  exact ⟨hDisj_A1, hSub_A2, hChi_A3, K_ext', hOri_Kext', hCar_Kext', hBdryCar_Kext',
    hChi_Kext', hPerm_Kext'.trans (hPerm_Ein_Gtgt.append_left B_outer), hOrigin_Kext'⟩


theorem barysubdiv_core_and_localized_ext_seam_gluing (S_rem D_pos₁ D_neg₁ K_ext' : List AnnTri3)
    (Q_pos Q_neg : List R3)
    (B_S₁ B_outer : List (R3 × R3)) :
    let S_rem_sd := sreBarySubdivSurf S_rem
    let D_pos := sreBarySubdivSurf D_pos₁
    let D_neg := sreBarySubdivSurf D_neg₁
    let P_pos := sreMidDoubledCycle Q_pos
    let P_neg := sreMidDoubledCycle Q_neg
    let S_surg_core := S_rem_sd ++ D_pos ++ D_neg
    let K_rem := S_rem_sd ++ K_ext'
    let K_surg := K_rem ++ D_pos ++ D_neg
    let splitMid : R3 × R3 → List (R3 × R3) :=
      fun e => [(e.1, (1 / 2 : ℝ) • (e.1 + e.2)), ((1 / 2 : ℝ) • (e.1 + e.2), e.2)]
    let X₀ : Set R3 := {z : R3 | ∃ e ∈ B_S₁, z ∈ segment ℝ e.1 e.2}
    IsOrientedTriSurf2 S_rem →
    IsOrientedTriSurf2 D_pos₁ →
    IsOrientedTriSurf2 D_neg₁ →
    3 ≤ Q_pos.length →
    Q_pos.Nodup →
    (annBdryEdges D_pos₁).Perm (compCycEdges Q_pos) →
    3 ≤ Q_neg.length →
    Q_neg.Nodup →
    (annBdryEdges D_neg₁).Perm (compCycEdges Q_neg) →
    (annBdryEdges S_rem).Perm (B_S₁ ++ compRevCycEdges Q_pos ++ compRevCycEdges Q_neg) →
    (∀ τ ∈ S_rem, triCentroid τ ∉ X₀) →
    IsOrientedTriSurf2 S_surg_core →
    IsOrientedTriSurf2 S_rem_sd →
    IsOrientedTriSurf2 D_pos →
    IsOrientedTriSurf2 D_neg →
    (annBdryEdges S_rem_sd).Perm
      (annBdryEdges S_surg_core ++ compRevCycEdges P_pos ++ compRevCycEdges P_neg) →
    IsOrientedTriSurf2 K_ext' →
    (annBdryEdges K_ext').Perm (B_outer ++ (B_S₁.flatMap splitMid).map Prod.swap) →
    annSurfCarrier S_rem_sd ∩ annSurfCarrier K_ext' = X₀ →
    Disjoint (annSurfCarrier D_pos ∪ annSurfCarrier D_neg) (annSurfCarrier K_ext') →
    Disjoint {z : R3 | ∃ e ∈ B_outer, z ∈ segment ℝ e.1 e.2} (annSurfCarrier S_surg_core) →
    IsOrientedTriSurf2 K_surg ∧
    IsOrientedTriSurf2 K_rem ∧
    (annBdryEdges K_rem).Perm
      (B_outer ++ compRevCycEdges P_pos ++ compRevCycEdges P_neg) ∧
    (annBdryEdges K_surg).Perm B_outer ∧
    annNegTwoChi K_surg = annNegTwoChi S_surg_core + annNegTwoChi K_ext' :=
by
  intro S_rem_sd D_pos D_neg P_pos P_neg S_surg_core K_rem K_surg splitMid X₀
    hOri_Srem hOri_Dpos1 hOri_Dneg1
    hLen_Qpos hNodup_Qpos hBdry_Qpos
    hLen_Qneg hNodup_Qneg hBdry_Qneg
    hPerm_Srem hCent_Srem
    hOri_Ssurg hOri_Sremsd hOri_Dpos hOri_Dneg
    hPerm_Sremsd_surg
    hOri_Kext' hPerm_Kext' hInter_Sremsd_Kext' hDisj_caps_Kext' hDisj_outer_Ssurg
  letI : DecidableEq R3 := Classical.decEq R3

  
  
  
  have hTriDist : ∀ {p₀ p₁ p₂ : R3},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) → p₀ ≠ p₁ ∧ p₁ ≠ p₂ ∧ p₀ ≠ p₂ := by
    intro p₀ p₁ p₂ hNC
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact hNC ((collinear_pair ℝ p₀ p₂).subset (by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp))
    · rintro rfl
      exact hNC ((collinear_pair ℝ p₀ p₁).subset (by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp))
    · rintro rfl
      exact hNC ((collinear_pair ℝ p₀ p₁).subset (by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp))

  have hHullInter3 : ∀ {p₀ p₁ p₂ : R3}
      (hNC : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3))
      {A B : Set R3}
      (hA : A ⊆ ({p₀, p₁, p₂} : Set R3))
      (hB : B ⊆ ({p₀, p₁, p₂} : Set R3)),
      convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
    intro p₀ p₁ p₂ hNC A B hA hB
    rcases hTriDist hNC with ⟨hne01, hne12, hne02⟩
    have hAff3 : AffineIndependent ℝ ![p₀, p₁, p₂] :=
      affineIndependent_iff_not_collinear_set.mpr hNC
    let s : Finset R3 := {p₀, p₁, p₂}
    let t₁ : Finset R3 := s.filter (fun x => @decide (x ∈ A) (Classical.propDecidable _))
    let t₂ : Finset R3 := s.filter (fun x => @decide (x ∈ B) (Classical.propDecidable _))
    have ht₁_coe : (t₁ : Set R3) = A := by
      ext x
      simp only [t₁, Finset.mem_coe, Finset.mem_filter, decide_eq_true_eq]
      refine ⟨fun h => h.2, fun hx => ⟨?_, hx⟩⟩
      simpa only [s, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] using hA hx
    have ht₂_coe : (t₂ : Set R3) = B := by
      ext x
      simp only [t₂, Finset.mem_coe, Finset.mem_filter, decide_eq_true_eq]
      refine ⟨fun h => h.2, fun hx => ⟨?_, hx⟩⟩
      simpa only [s, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] using hB hx
    let idx : ↥s → Fin 3 := fun x =>
      if x.1 = p₀ then 0 else if x.1 = p₁ then 1 else 2
    have hComp : (![p₀, p₁, p₂] ∘ idx) = (Subtype.val : ↥s → R3) := by
      funext x
      have hx_mem : x.1 = p₀ ∨ x.1 = p₁ ∨ x.1 = p₂ := by
        simpa only [s, Finset.mem_insert, Finset.mem_singleton] using x.2
      dsimp only [Function.comp_apply, idx]
      rcases hx_mem with h0 | h1 | h2
      · simp only [h0, ↓reduceIte]; rfl
      · simp only [h1, hne01.symm, ↓reduceIte]; rfl
      · simp only [h2, hne02.symm, hne12.symm, ↓reduceIte]; rfl
    have hInj_idx : Function.Injective idx := by
      intro x y hxy
      have hval : (![p₀, p₁, p₂] ∘ idx) x = (![p₀, p₁, p₂] ∘ idx) y :=
        congrArg ![p₀, p₁, p₂] hxy
      rw [hComp] at hval
      exact Subtype.ext hval
    have hAff_s : AffineIndependent ℝ (Subtype.val : ↥s → R3) := by
      have h := hAff3.comp_embedding ⟨idx, hInj_idx⟩
      change AffineIndependent ℝ (![p₀, p₁, p₂] ∘ idx) at h
      rwa [hComp] at h
    have ht₁_sub : t₁ ⊆ s := Finset.filter_subset _ s
    have ht₂_sub : t₂ ⊆ s := Finset.filter_subset _ s
    have hInter := hAff_s.convexHull_inter ht₁_sub ht₂_sub
    rw [ht₁_coe, ht₂_coe] at hInter
    exact hInter.symm

  have hMemVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro K v
    dsimp only [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]

  have hVertInCar : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K → v ∈ annSurfCarrier K := by
    intro K v hv
    rcases (hMemVerts K v).mp hv with ⟨t, ht, hvt⟩
    exact ⟨t, ht, subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) hvt⟩

  have hDirEdgeVerts : ∀ (K : List AnnTri3) (d : R3 × R3),
      d ∈ annDirEdges K → d.1 ∈ annSurfVerts K ∧ d.2 ∈ annSurfVerts K := by
    intro K d hd
    dsimp only [annDirEdges] at hd
    rw [List.mem_flatMap] at hd
    rcases hd with ⟨t, ht, hdt⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdt
    rcases hdt with rfl | rfl | rfl
    · exact ⟨(hMemVerts K t.1).mpr ⟨t, ht, by simp⟩,
             (hMemVerts K t.2.1).mpr ⟨t, ht, by simp⟩⟩
    · exact ⟨(hMemVerts K t.2.1).mpr ⟨t, ht, by simp⟩,
             (hMemVerts K t.2.2).mpr ⟨t, ht, by simp⟩⟩
    · exact ⟨(hMemVerts K t.2.2).mpr ⟨t, ht, by simp⟩,
             (hMemVerts K t.1).mpr ⟨t, ht, by simp⟩⟩

  have hTriEdgesInDir : ∀ (K : List AnnTri3) (τ : AnnTri3), τ ∈ K →
      (τ.1, τ.2.1) ∈ annDirEdges K ∧
      (τ.2.1, τ.2.2) ∈ annDirEdges K ∧
      (τ.2.2, τ.1) ∈ annDirEdges K := by
    intro K τ hτ
    dsimp only [annDirEdges]
    exact ⟨List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩,
           List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩,
           List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩⟩

  have hDirAppend : ∀ M₁ M₂ : List AnnTri3,
      annDirEdges (M₁ ++ M₂) = annDirEdges M₁ ++ annDirEdges M₂ := by
    intro M₁ M₂
    dsimp only [annDirEdges]
    exact List.flatMap_append

  have hVertsAppend : ∀ (M₁ M₂ : List AnnTri3) (v : R3),
      v ∈ annSurfVerts (M₁ ++ M₂) ↔ v ∈ annSurfVerts M₁ ∨ v ∈ annSurfVerts M₂ := by
    intro M₁ M₂ v
    rw [hMemVerts, hMemVerts, hMemVerts]
    simp only [List.mem_append]
    exact ⟨fun ⟨t, ht, hv⟩ => ht.elim (fun h => Or.inl ⟨t, h, hv⟩) (fun h => Or.inr ⟨t, h, hv⟩),
           fun h => h.elim (fun ⟨t, ht, hv⟩ => ⟨t, Or.inl ht, hv⟩)
                           (fun ⟨t, ht, hv⟩ => ⟨t, Or.inr ht, hv⟩)⟩

  have hCarAppend : ∀ A B : List AnnTri3,
      annSurfCarrier (A ++ B) = annSurfCarrier A ∪ annSurfCarrier B := by
    intro A B
    ext z
    simp only [annSurfCarrier, List.mem_append, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨t, ht | ht, hz⟩
      · exact Or.inl ⟨t, ht, hz⟩
      · exact Or.inr ⟨t, ht, hz⟩
    · rintro (⟨t, ht, hz⟩ | ⟨t, ht, hz⟩)
      · exact ⟨t, Or.inl ht, hz⟩
      · exact ⟨t, Or.inr ht, hz⟩

  have hBdrySubCar : ∀ K : List AnnTri3, annBdryCarrier K ⊆ annSurfCarrier K := by
    rintro K z ⟨e, he_bdry, hz_seg⟩
    have he_dir : e ∈ annDirEdges K := (List.mem_filter.mp he_bdry).1
    dsimp only [annDirEdges] at he_dir
    rw [List.mem_flatMap] at he_dir
    rcases he_dir with ⟨t, ht, he_mem⟩
    refine ⟨t, ht, ?_⟩
    have hConv : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
    have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ annTriSet t := subset_convexHull ℝ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_mem
    rcases he_mem with rfl | rfl | rfl
    · exact hConv.segment_subset (hSub (by simp)) (hSub (by simp)) hz_seg
    · exact hConv.segment_subset (hSub (by simp)) (hSub (by simp)) hz_seg
    · exact hConv.segment_subset (hSub (by simp)) (hSub (by simp)) hz_seg

  have hPredMod : ∀ {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (hi : i < n),
      ((i + n - 1) % n + 1) % n = i := by
    intro n hn i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega : n - 1 < n), show n - 1 + 1 = n by omega, Nat.mod_self]
    · have h1 : i + n - 1 = (i - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < n),
        show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]

  
  
  
  have hLinkL1 : ∀ {K : List AnnTri3} {v x y : R3},
      (x, y) ∈ annLinkArrows K v →
      (v, x) ∈ annDirEdges K ∧ (y, v) ∈ annDirEdges K ∧ (x, y) ∈ annDirEdges K ∧
      ∃ τ ∈ K, ({τ.1, τ.2.1, τ.2.2} : Set R3) ⊆ ({v, x, y} : Set R3) := by
    intro K v x y hxy
    dsimp only [annLinkArrows] at hxy
    rw [List.mem_filterMap] at hxy
    rcases hxy with ⟨t, ht, hopt⟩
    simp only [decide_eq_true_eq] at hopt
    rcases hTriEdgesInDir K t ht with ⟨he12, he23, he31⟩
    split_ifs at hopt with h1 h2 h3
    · cases hopt
      subst h1
      exact ⟨he12, he31, he23, t, ht, Set.Subset.rfl⟩
    · cases hopt
      subst h2
      refine ⟨he23, he12, he31, t, ht, ?_⟩
      rintro z (rfl | rfl | rfl) <;> simp
    · cases hopt
      subst h3
      refine ⟨he31, he23, he12, t, ht, ?_⟩
      rintro z (rfl | rfl | rfl) <;> simp

  have hLinkL2 : ∀ {K : List AnnTri3}
      (hNC : ∀ t ∈ K, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3))
      {v x : R3},
      (v, x) ∈ annDirEdges K ↔ ∃ y : R3, (x, y) ∈ annLinkArrows K v := by
    intro K hNC v x
    constructor
    · intro hvx
      dsimp only [annDirEdges] at hvx
      rw [List.mem_flatMap] at hvx
      rcases hvx with ⟨t, ht, hdt⟩
      rcases hTriDist (hNC t ht) with ⟨hne12, hne23, hne13⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdt
      rcases hdt with hEq | hEq | hEq
      · cases hEq
        refine ⟨t.2.2, ?_⟩
        dsimp only [annLinkArrows]
        rw [List.mem_filterMap]
        refine ⟨t, ht, ?_⟩
        simp only [decide_eq_true_eq, ↓reduceIte]
      · cases hEq
        refine ⟨t.1, ?_⟩
        dsimp only [annLinkArrows]
        rw [List.mem_filterMap]
        refine ⟨t, ht, ?_⟩
        simp only [decide_eq_true_eq, hne12.symm, ↓reduceIte]
      · cases hEq
        refine ⟨t.2.1, ?_⟩
        dsimp only [annLinkArrows]
        rw [List.mem_filterMap]
        refine ⟨t, ht, ?_⟩
        simp only [decide_eq_true_eq, hne13.symm, hne23.symm, ↓reduceIte]
    · rintro ⟨y, hxy⟩
      exact (hLinkL1 hxy).1

  have hLinkL3 : ∀ {K : List AnnTri3}
      (hNC : ∀ t ∈ K, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3))
      {v y : R3},
      (y, v) ∈ annDirEdges K ↔ ∃ x : R3, (x, y) ∈ annLinkArrows K v := by
    intro K hNC v y
    constructor
    · intro hyv
      dsimp only [annDirEdges] at hyv
      rw [List.mem_flatMap] at hyv
      rcases hyv with ⟨t, ht, hdt⟩
      rcases hTriDist (hNC t ht) with ⟨hne12, hne23, hne13⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdt
      rcases hdt with hEq | hEq | hEq
      · cases hEq
        refine ⟨t.2.2, ?_⟩
        dsimp only [annLinkArrows]
        rw [List.mem_filterMap]
        refine ⟨t, ht, ?_⟩
        simp only [decide_eq_true_eq, hne12.symm, ↓reduceIte]
      · cases hEq
        refine ⟨t.1, ?_⟩
        dsimp only [annLinkArrows]
        rw [List.mem_filterMap]
        refine ⟨t, ht, ?_⟩
        simp only [decide_eq_true_eq, hne13.symm, hne23.symm, ↓reduceIte]
      · cases hEq
        refine ⟨t.2.1, ?_⟩
        dsimp only [annLinkArrows]
        rw [List.mem_filterMap]
        refine ⟨t, ht, ?_⟩
        simp only [decide_eq_true_eq, ↓reduceIte]
    · rintro ⟨x, hxy⟩
      exact (hLinkL1 hxy).2.1

  have hLinkL4 : ∀ {K : List AnnTri3} {v : R3},
      v ∉ annSurfVerts K → annLinkArrows K v = [] := by
    intro K v hv
    dsimp only [annLinkArrows]
    rw [List.filterMap_eq_nil_iff]
    intro t ht
    simp only [decide_eq_true_eq]
    split_ifs with h1 h2 h3
    · exact False.elim (hv ((hMemVerts K v).mpr ⟨t, ht, by simp [h1]⟩))
    · exact False.elim (hv ((hMemVerts K v).mpr ⟨t, ht, by simp [h2]⟩))
    · exact False.elim (hv ((hMemVerts K v).mpr ⟨t, ht, by simp [h3]⟩))
    · rfl

  have hBdryVertFan : ∀ {K : List AnnTri3} (hOri : IsOrientedTriSurf2 K)
      {v : R3} (hEx : ∃ e₀ ∈ annBdryEdges K, v = e₀.1 ∨ v = e₀.2),
      ∃ us : List R3,
        us.Nodup ∧
        v ∉ us ∧
        2 ≤ us.length ∧
        (annLinkArrows K v).Perm ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by omega), us[i.val + 1]'(by omega))) ∧
        (∀ h0 : 0 < us.length, (v, us[0]'h0) ∈ annBdryEdges K) ∧
        (∀ (w : R3) (h0 : 0 < us.length), (v, w) ∈ annBdryEdges K → w = us[0]'h0) ∧
        (∀ hL : us.length - 1 < us.length, (us[us.length - 1]'hL, v) ∈ annBdryEdges K) ∧
        (∀ (w : R3) (hL : us.length - 1 < us.length),
          (w, v) ∈ annBdryEdges K → w = us[us.length - 1]'hL) ∧
        (∀ (k : ℕ) (hk : k + 1 < us.length), 0 < k →
          (v, us[k]'(Nat.lt_of_succ_lt hk)) ∈ annDirEdges K ∧
          (us[k]'(Nat.lt_of_succ_lt hk), v) ∈ annDirEdges K) ∧
        (∀ z ∈ us, z ∈ annSurfVerts K) := by
    intro K hOri v ⟨e₀, he₀, hv_e₀⟩
    dsimp only [annBdryEdges] at he₀
    rw [List.mem_filter] at he₀
    simp only [decide_eq_true_eq] at he₀
    rcases he₀ with ⟨he₀_dir, he₀_rev⟩
    have hv_vert : v ∈ annSurfVerts K := by
      rcases hv_e₀ with rfl | rfl
      · exact (hDirEdgeVerts K e₀ he₀_dir).1
      · exact (hDirEdgeVerts K e₀ he₀_dir).2
    obtain ⟨us, hNodup_us, hv_not_us, hBranches⟩ := hOri.2.2.2.2 v hv_vert
    rcases hBranches with ⟨hLen3, hPermCyc⟩ | ⟨hLen2, hPermLin⟩
    · exfalso
      rcases hv_e₀ with hve1 | hve2
      · have hv_out : (v, e₀.2) ∈ annDirEdges K := by
          rw [hve1]; exact he₀_dir
        have hv_nrev : (e₀.2, v) ∉ annDirEdges K := by
          rw [hve1]; exact he₀_rev
        obtain ⟨y₀, hy₀⟩ := (hLinkL2 hOri.2.2.1).mp hv_out
        have hMemCyc := hPermCyc.mem_iff.mp hy₀
        rw [List.mem_map] at hMemCyc
        rcases hMemCyc with ⟨i, _, hEq⟩
        have hui : us[i.val]'i.isLt = e₀.2 := congrArg Prod.fst hEq
        let iprev : ℕ := (i.val + us.length - 1) % us.length
        have hiprev_lt : iprev < us.length := Nat.mod_lt _ (by omega)
        have hiprev_succ : (iprev + 1) % us.length = i.val :=
          hPredMod (by omega : 2 ≤ us.length) i.val i.isLt
        have hBad : (us[iprev]'hiprev_lt, e₀.2) ∈ annLinkArrows K v := by
          refine hPermCyc.mem_iff.mpr ?_
          rw [List.mem_map]
          refine ⟨⟨iprev, hiprev_lt⟩, List.mem_finRange _, ?_⟩
          refine Prod.ext rfl ?_
          simp only [hiprev_succ]
          exact hui
        exact hv_nrev (hLinkL1 hBad).2.1
      · have hv_in : (e₀.1, v) ∈ annDirEdges K := by
          rw [hve2]; exact he₀_dir
        have hv_nrev : (v, e₀.1) ∉ annDirEdges K := by
          rw [hve2]; exact he₀_rev
        obtain ⟨x₀, hx₀⟩ := (hLinkL3 hOri.2.2.1).mp hv_in
        have hMemCyc := hPermCyc.mem_iff.mp hx₀
        rw [List.mem_map] at hMemCyc
        rcases hMemCyc with ⟨i, _, hEq⟩
        let inext : ℕ := (i.val + 1) % us.length
        have hinext_lt : inext < us.length := Nat.mod_lt _ (by omega)
        have huinext : us[inext]'hinext_lt = e₀.1 := congrArg Prod.snd hEq
        let inext2 : ℕ := (inext + 1) % us.length
        have hinext2_lt : inext2 < us.length := Nat.mod_lt _ (by omega)
        have hBad : (e₀.1, us[inext2]'hinext2_lt) ∈ annLinkArrows K v := by
          refine hPermCyc.mem_iff.mpr ?_
          rw [List.mem_map]
          exact ⟨⟨inext, hinext_lt⟩, List.mem_finRange _, Prod.ext huinext rfl⟩
        exact hv_nrev (hLinkL1 hBad).1
    · refine ⟨us, hNodup_us, hv_not_us, hLen2, hPermLin, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h0
        have hMem0 : (us[0]'h0, us[1]'(by omega)) ∈ annLinkArrows K v := by
          refine hPermLin.mem_iff.mpr ?_
          rw [List.mem_map]
          exact ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
        dsimp only [annBdryEdges]
        rw [List.mem_filter]
        simp only [decide_eq_true_eq]
        refine ⟨(hLinkL1 hMem0).1, fun hrev => ?_⟩
        obtain ⟨x, hx⟩ := (hLinkL3 hOri.2.2.1).mp hrev
        have hMemLin := hPermLin.mem_iff.mp hx
        rw [List.mem_map] at hMemLin
        rcases hMemLin with ⟨j, _, hEq⟩
        have hj_eq : j.val + 1 = 0 :=
          (hNodup_us.getElem_inj_iff (hi := by omega) (hj := h0)).mp (congrArg Prod.snd hEq)
        omega
      · intro w h0 hvw
        dsimp only [annBdryEdges] at hvw
        rw [List.mem_filter] at hvw
        simp only [decide_eq_true_eq] at hvw
        rcases hvw with ⟨hvw_dir, hvw_rev⟩
        obtain ⟨y, hy⟩ := (hLinkL2 hOri.2.2.1).mp hvw_dir
        have hMemLin := hPermLin.mem_iff.mp hy
        rw [List.mem_map] at hMemLin
        rcases hMemLin with ⟨i, _, hEq⟩
        have hui : us[i.val]'(by omega) = w := congrArg Prod.fst hEq
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · simpa only [hi0] using hui.symm
        · exfalso
          have hprev : i.val - 1 < us.length - 1 := by omega
          have hBad : (us[i.val - 1]'(by omega), w) ∈ annLinkArrows K v := by
            refine hPermLin.mem_iff.mpr ?_
            rw [List.mem_map]
            refine ⟨⟨i.val - 1, hprev⟩, List.mem_finRange _, ?_⟩
            refine Prod.ext rfl ?_
            have hidx : i.val - 1 + 1 = i.val := by omega
            simp only [hidx]
            exact hui
          exact hvw_rev (hLinkL1 hBad).2.1
      · intro hL
        have hMemL : (us[us.length - 2]'(by omega), us[us.length - 1]'hL) ∈ annLinkArrows K v := by
          refine hPermLin.mem_iff.mpr ?_
          rw [List.mem_map]
          refine ⟨⟨us.length - 2, by omega⟩, List.mem_finRange _, ?_⟩
          refine Prod.ext rfl ?_
          have hidx : us.length - 2 + 1 = us.length - 1 := by omega
          simp only [hidx]
        dsimp only [annBdryEdges]
        rw [List.mem_filter]
        simp only [decide_eq_true_eq]
        refine ⟨(hLinkL1 hMemL).2.1, fun hrev => ?_⟩
        obtain ⟨y, hy⟩ := (hLinkL2 hOri.2.2.1).mp hrev
        have hMemLin := hPermLin.mem_iff.mp hy
        rw [List.mem_map] at hMemLin
        rcases hMemLin with ⟨i, _, hEq⟩
        have hi_eq : i.val = us.length - 1 :=
          (hNodup_us.getElem_inj_iff (hi := by omega) (hj := hL)).mp (congrArg Prod.fst hEq)
        have := i.isLt
        omega
      · intro w hL hwv
        dsimp only [annBdryEdges] at hwv
        rw [List.mem_filter] at hwv
        simp only [decide_eq_true_eq] at hwv
        rcases hwv with ⟨hwv_dir, hwv_rev⟩
        obtain ⟨x, hx⟩ := (hLinkL3 hOri.2.2.1).mp hwv_dir
        have hMemLin := hPermLin.mem_iff.mp hx
        rw [List.mem_map] at hMemLin
        rcases hMemLin with ⟨j, _, hEq⟩
        have huj : us[j.val + 1]'(by omega) = w := congrArg Prod.snd hEq
        by_cases hj_end : j.val + 1 = us.length - 1
        · simp only [← hj_end]
          exact huj.symm
        · exfalso
          have hnext : j.val + 1 < us.length - 1 := by have := j.isLt; omega
          have hBad : (w, us[j.val + 2]'(by omega)) ∈ annLinkArrows K v := by
            refine hPermLin.mem_iff.mpr ?_
            rw [List.mem_map]
            exact ⟨⟨j.val + 1, hnext⟩, List.mem_finRange _, Prod.ext huj rfl⟩
          exact hwv_rev (hLinkL1 hBad).1
      · intro k hk hkpos
        have hMem1 : (us[k]'(Nat.lt_of_succ_lt hk), us[k + 1]'hk) ∈ annLinkArrows K v := by
          refine hPermLin.mem_iff.mpr ?_
          rw [List.mem_map]
          exact ⟨⟨k, by omega⟩, List.mem_finRange _, rfl⟩
        have hMem2 : (us[k - 1]'(by omega), us[k]'(Nat.lt_of_succ_lt hk)) ∈ annLinkArrows K v := by
          refine hPermLin.mem_iff.mpr ?_
          rw [List.mem_map]
          refine ⟨⟨k - 1, by omega⟩, List.mem_finRange _, ?_⟩
          refine Prod.ext rfl ?_
          have hidx : k - 1 + 1 = k := by omega
          simp only [hidx]
        exact ⟨(hLinkL1 hMem1).1, (hLinkL1 hMem2).2.1⟩
      · intro z hz
        rcases List.mem_iff_getElem.mp hz with ⟨k, hk, rfl⟩
        by_cases hk_lt : k < us.length - 1
        · have hMem : (us[k]'hk, us[k + 1]'(by omega)) ∈ annLinkArrows K v := by
            refine hPermLin.mem_iff.mpr ?_
            rw [List.mem_map]
            exact ⟨⟨k, hk_lt⟩, List.mem_finRange _, rfl⟩
          exact (hDirEdgeVerts K _ (hLinkL1 hMem).1).2
        · have hk_eq : k = us.length - 1 := by omega
          have hMem : (us[us.length - 2]'(by omega), us[k]'hk) ∈ annLinkArrows K v := by
            refine hPermLin.mem_iff.mpr ?_
            rw [List.mem_map]
            refine ⟨⟨us.length - 2, by omega⟩, List.mem_finRange _, ?_⟩
            refine Prod.ext rfl ?_
            have hidx : us.length - 2 + 1 = k := by omega
            simp only [hidx]
          exact (hDirEdgeVerts K _ (hLinkL1 hMem).2.1).1

  
  
  
  have hOneSidedGlue :
      ∀ (M₁ M₂ : List AnnTri3) (B_rest₁ B_rest₂ B_int : List (R3 × R3)),
        let X₀_s : Set R3 := {z : R3 | ∃ d ∈ B_int, z ∈ segment ℝ d.1 d.2}
        let V₀_s : Set R3 := {w : R3 | ∃ d ∈ B_int, w = d.1 ∨ w = d.2}
        IsOrientedTriSurf2 M₁ →
        IsOrientedTriSurf2 M₂ →
        (annBdryEdges M₁).Perm (B_rest₁ ++ B_int) →
        (annBdryEdges M₂).Perm (B_rest₂ ++ B_int.map Prod.swap) →
        Disjoint {z : R3 | ∃ e ∈ B_rest₁, z ∈ segment ℝ e.1 e.2} (annSurfCarrier M₂) →
        Disjoint {z : R3 | ∃ e ∈ B_rest₂, z ∈ segment ℝ e.1 e.2} (annSurfCarrier M₁) →
        annSurfCarrier M₁ ∩ annSurfCarrier M₂ = X₀_s →
        (∀ τ ∈ M₁,
          annTriSet τ ∩ X₀_s =
            convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ V₀_s)) →
        (∀ d ∈ annDirEdges M₁, d.1 ∈ V₀_s → d.2 ∈ V₀_s → d ∈ B_int) →
        (∀ τ ∈ M₁, ¬ (({τ.1, τ.2.1, τ.2.2} : Set R3) ⊆ V₀_s)) →
        IsOrientedTriSurf2 (M₁ ++ M₂) ∧
        (annBdryEdges (M₁ ++ M₂)).Perm (B_rest₁ ++ B_rest₂) ∧
        annNegTwoChi (M₁ ++ M₂) = annNegTwoChi M₁ + annNegTwoChi M₂ := by
    intro M₁ M₂ B_rest₁ B_rest₂ B_int X₀_s V₀_s
      hOri₁ hOri₂ hBdry₁ hBdry₂ hDisj₁ hDisj₂ hInter hFull₁ hEdges₁ hNotAll₁

    have hSub₁ : ∀ d ∈ B_int, d ∈ annBdryEdges M₁ :=
      fun _ hd => hBdry₁.mem_iff.mpr (List.mem_append_right B_rest₁ hd)
    have hSub₂ : ∀ d ∈ B_int, (d.2, d.1) ∈ annBdryEdges M₂ := by
      intro d hd
      refine hBdry₂.mem_iff.mpr (List.mem_append_right B_rest₂ ?_)
      exact List.mem_map.mpr ⟨d, hd, rfl⟩
    have hDirSub₁ : ∀ d ∈ B_int, d ∈ annDirEdges M₁ :=
      fun d hd => (List.mem_filter.mp (hSub₁ d hd)).1
    have hDirSub₂ : ∀ d ∈ B_int, (d.2, d.1) ∈ annDirEdges M₂ :=
      fun d hd => (List.mem_filter.mp (hSub₂ d hd)).1

    
    have hVerts₁₂ : ∀ v : R3, (v ∈ annSurfVerts M₁ ∧ v ∈ annSurfVerts M₂) ↔ v ∈ V₀_s := by
      intro v
      constructor
      · rintro ⟨hv₁, hv₂⟩
        rcases (hMemVerts M₁ v).mp hv₁ with ⟨τ₁, hτ₁, hvτ₁⟩
        have hv_car₁ : v ∈ annSurfCarrier M₁ :=
          ⟨τ₁, hτ₁, subset_convexHull ℝ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) hvτ₁⟩
        have hv_car₂ : v ∈ annSurfCarrier M₂ := hVertInCar M₂ v hv₂
        have hv_X₀ : v ∈ X₀_s := by
          rw [← hInter]
          exact ⟨hv_car₁, hv_car₂⟩
        have hv_full : v ∈ convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ V₀_s) := by
          rw [← hFull₁ τ₁ hτ₁]
          exact ⟨subset_convexHull ℝ _ hvτ₁, hv_X₀⟩
        have hv_sing : v ∈ convexHull ℝ ({v} : Set R3) := subset_convexHull ℝ {v} rfl
        have hSubA : ({v} : Set R3) ⊆ {τ₁.1, τ₁.2.1, τ₁.2.2} :=
          Set.singleton_subset_iff.mpr hvτ₁
        have hSubB : (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ V₀_s) ⊆ {τ₁.1, τ₁.2.1, τ₁.2.2} :=
          Set.inter_subset_left
        have hv_inter : v ∈ convexHull ℝ
            (({v} : Set R3) ∩ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ V₀_s)) := by
          rw [← hHullInter3 (hOri₁.2.2.1 τ₁ hτ₁) hSubA hSubB]
          exact ⟨hv_sing, hv_full⟩
        by_contra hv_not_V₀
        have hEmpty : (({v} : Set R3) ∩ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ V₀_s)) = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl _ hxV₀
          exact hv_not_V₀ hxV₀
        rw [hEmpty, convexHull_empty] at hv_inter
        exact hv_inter
      · rintro ⟨d, hd, hvd⟩
        have hd₁ := hDirEdgeVerts M₁ d (hDirSub₁ d hd)
        have hd₂ := hDirEdgeVerts M₂ (d.2, d.1) (hDirSub₂ d hd)
        rcases hvd with rfl | rfl
        · exact ⟨hd₁.1, hd₂.2⟩
        · exact ⟨hd₁.2, hd₂.1⟩

    
    have hDisjDir_12 : ∀ d ∈ annDirEdges M₁, d ∉ annDirEdges M₂ := by
      intro d hd₁ hd₂
      have hd1_V₀ : d.1 ∈ V₀_s :=
        (hVerts₁₂ d.1).mp ⟨(hDirEdgeVerts M₁ d hd₁).1, (hDirEdgeVerts M₂ d hd₂).1⟩
      have hd2_V₀ : d.2 ∈ V₀_s :=
        (hVerts₁₂ d.2).mp ⟨(hDirEdgeVerts M₁ d hd₁).2, (hDirEdgeVerts M₂ d hd₂).2⟩
      have hd_int : d ∈ B_int := hEdges₁ d hd₁ hd1_V₀ hd2_V₀
      have hswap_bdry : (d.2, d.1) ∈ annBdryEdges M₂ := hSub₂ d hd_int
      dsimp only [annBdryEdges] at hswap_bdry
      rw [List.mem_filter] at hswap_bdry
      simp only [decide_eq_true_eq] at hswap_bdry
      exact hswap_bdry.2 hd₂

    have hDirNodup_12 : (annDirEdges (M₁ ++ M₂)).Nodup := by
      rw [hDirAppend M₁ M₂]
      exact List.nodup_append.mpr
        ⟨hOri₁.2.1, hOri₂.2.1, fun d₁ hd₁ d₂ hd₂ hEq => hDisjDir_12 d₁ hd₁ (hEq ▸ hd₂)⟩

    have hNodup_12 : (M₁ ++ M₂).Nodup := by
      refine List.nodup_append.mpr ⟨hOri₁.1, hOri₂.1, fun τ₁ hτ₁ τ₂ hτ₂ hEq => ?_⟩
      subst hEq
      exact hDisjDir_12 (τ₁.1, τ₁.2.1) (hTriEdgesInDir M₁ τ₁ hτ₁).1 (hTriEdgesInDir M₂ τ₁ hτ₂).1

    have hNonCol_12 : ∀ t ∈ M₁ ++ M₂, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro t ht
      rcases List.mem_append.mp ht with ht₁ | ht₂
      · exact hOri₁.2.2.1 t ht₁
      · exact hOri₂.2.2.1 t ht₂

    have hCrossConf_12 : ∀ τ₁ ∈ M₁, ∀ τ₂ ∈ M₂,
        annTriSet τ₁ ∩ annTriSet τ₂ =
          convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) := by
      intro τ₁ hτ₁ τ₂ hτ₂
      apply Set.Subset.antisymm
      · intro z ⟨hz₁, hz₂⟩
        have hz_X₀ : z ∈ X₀_s := by
          rw [← hInter]
          exact ⟨⟨τ₁, hτ₁, hz₁⟩, ⟨τ₂, hτ₂, hz₂⟩⟩
        let F₁ : Set R3 := ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ V₀_s
        have hz_F₁ : z ∈ convexHull ℝ F₁ := by
          rw [← hFull₁ τ₁ hτ₁]
          exact ⟨hz₁, hz_X₀⟩
        have hEdgeInM₂ : ∀ u w : R3, (u, w) ∈ annDirEdges M₁ → u ∈ V₀_s → w ∈ V₀_s →
            ∃ σ₂ ∈ M₂, ({u, w} : Set R3) ⊆ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3) := by
          intro u w huw₁ huV hwV
          have hdir₂ : (w, u) ∈ annDirEdges M₂ := hDirSub₂ (u, w) (hEdges₁ (u, w) huw₁ huV hwV)
          dsimp only [annDirEdges] at hdir₂
          rw [List.mem_flatMap] at hdir₂
          rcases hdir₂ with ⟨σ₂, hσ₂, hmem⟩
          refine ⟨σ₂, hσ₂, ?_⟩
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with hEq | hEq | hEq <;> cases hEq <;> rcases hx with rfl | rfl <;> simp
        have hVertInM₂ : ∀ u : R3, u ∈ V₀_s →
            ∃ σ₂ ∈ M₂, ({u} : Set R3) ⊆ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3) := by
          intro u huV
          rcases (hMemVerts M₂ u).mp ((hVerts₁₂ u).mpr huV).2 with ⟨σ₂, hσ₂, huσ₂⟩
          exact ⟨σ₂, hσ₂, Set.singleton_subset_iff.mpr huσ₂⟩
        have hCoverF₁ : F₁ = ∅ ∨ ∃ σ₂ ∈ M₂, F₁ ⊆ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3) := by
          rcases hTriEdgesInDir M₁ τ₁ hτ₁ with ⟨he12, he23, he31⟩
          by_cases ha : τ₁.1 ∈ V₀_s
          · by_cases hb : τ₁.2.1 ∈ V₀_s
            · by_cases hc : τ₁.2.2 ∈ V₀_s
              · exfalso
                apply hNotAll₁ τ₁ hτ₁
                rintro x (rfl | rfl | rfl)
                · exact ha
                · exact hb
                · exact hc
              · rcases hEdgeInM₂ τ₁.1 τ₁.2.1 he12 ha hb with ⟨σ₂, hσ₂, hsub⟩
                refine Or.inr ⟨σ₂, hσ₂, fun x hx => hsub ?_⟩
                rcases hx with ⟨hxV, hxV₀⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV ⊢
                rcases hxV with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact False.elim (hc hxV₀)
            · by_cases hc : τ₁.2.2 ∈ V₀_s
              · rcases hEdgeInM₂ τ₁.2.2 τ₁.1 he31 hc ha with ⟨σ₂, hσ₂, hsub⟩
                refine Or.inr ⟨σ₂, hσ₂, fun x hx => hsub ?_⟩
                rcases hx with ⟨hxV, hxV₀⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV ⊢
                rcases hxV with rfl | rfl | rfl
                · exact Or.inr rfl
                · exact False.elim (hb hxV₀)
                · exact Or.inl rfl
              · rcases hVertInM₂ τ₁.1 ha with ⟨σ₂, hσ₂, hsub⟩
                refine Or.inr ⟨σ₂, hσ₂, fun x hx => hsub ?_⟩
                rcases hx with ⟨hxV, hxV₀⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV ⊢
                rcases hxV with rfl | rfl | rfl
                · rfl
                · exact False.elim (hb hxV₀)
                · exact False.elim (hc hxV₀)
          · by_cases hb : τ₁.2.1 ∈ V₀_s
            · by_cases hc : τ₁.2.2 ∈ V₀_s
              · rcases hEdgeInM₂ τ₁.2.1 τ₁.2.2 he23 hb hc with ⟨σ₂, hσ₂, hsub⟩
                refine Or.inr ⟨σ₂, hσ₂, fun x hx => hsub ?_⟩
                rcases hx with ⟨hxV, hxV₀⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV ⊢
                rcases hxV with rfl | rfl | rfl
                · exact False.elim (ha hxV₀)
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rcases hVertInM₂ τ₁.2.1 hb with ⟨σ₂, hσ₂, hsub⟩
                refine Or.inr ⟨σ₂, hσ₂, fun x hx => hsub ?_⟩
                rcases hx with ⟨hxV, hxV₀⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV ⊢
                rcases hxV with rfl | rfl | rfl
                · exact False.elim (ha hxV₀)
                · rfl
                · exact False.elim (hc hxV₀)
            · by_cases hc : τ₁.2.2 ∈ V₀_s
              · rcases hVertInM₂ τ₁.2.2 hc with ⟨σ₂, hσ₂, hsub⟩
                refine Or.inr ⟨σ₂, hσ₂, fun x hx => hsub ?_⟩
                rcases hx with ⟨hxV, hxV₀⟩
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV ⊢
                rcases hxV with rfl | rfl | rfl
                · exact False.elim (ha hxV₀)
                · exact False.elim (hb hxV₀)
                · rfl
              · left
                ext x
                simp only [F₁, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                  Set.mem_empty_iff_false, iff_false, not_and]
                rintro (rfl | rfl | rfl) hxV₀
                · exact ha hxV₀
                · exact hb hxV₀
                · exact hc hxV₀
        rcases hCoverF₁ with hEmpty | ⟨σ₂, hσ₂, hF₁_sub⟩
        · rw [hEmpty, convexHull_empty] at hz_F₁
          exact False.elim hz_F₁
        · have hz_σ₂ : z ∈ annTriSet σ₂ := convexHull_mono hF₁_sub hz_F₁
          have hz_σ₂τ₂ : z ∈ convexHull ℝ
              (({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) := by
            rw [← hOri₂.2.2.2.1 σ₂ hσ₂ τ₂ hτ₂]
            exact ⟨hz_σ₂, hz₂⟩
          have hz_inter : z ∈ convexHull ℝ
              (F₁ ∩ (({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3))) := by
            rw [← hHullInter3 (hOri₂.2.2.1 σ₂ hσ₂) hF₁_sub Set.inter_subset_left]
            exact ⟨hz_F₁, hz_σ₂τ₂⟩
          have hSub_end :
              F₁ ∩ (({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) ⊆
                ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) :=
            fun _ hx => ⟨hx.1.1, hx.2.2⟩
          exact convexHull_mono hSub_end hz_inter
      · intro z hz
        exact ⟨convexHull_mono Set.inter_subset_left hz,
               convexHull_mono Set.inter_subset_right hz⟩

    have hConf_12 : ∀ t₁ ∈ M₁ ++ M₂, ∀ t₂ ∈ M₁ ++ M₂,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      intro t₁ ht₁ t₂ ht₂
      rcases List.mem_append.mp ht₁ with ht₁M₁ | ht₁M₂
      · rcases List.mem_append.mp ht₂ with ht₂M₁ | ht₂M₂
        · exact hOri₁.2.2.2.1 t₁ ht₁M₁ t₂ ht₂M₁
        · exact hCrossConf_12 t₁ ht₁M₁ t₂ ht₂M₂
      · rcases List.mem_append.mp ht₂ with ht₂M₁ | ht₂M₂
        · rw [Set.inter_comm (annTriSet t₁) (annTriSet t₂),
              Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)]
          exact hCrossConf_12 t₂ ht₂M₁ t₁ ht₁M₂
        · exact hOri₂.2.2.2.1 t₁ ht₁M₂ t₂ ht₂M₂

    
    have hNoRest₁ : ∀ e ∈ B_rest₁, e.1 ∉ V₀_s ∧ e.2 ∉ V₀_s := by
      intro e he
      refine ⟨fun he1 => ?_, fun he2 => ?_⟩
      · exact Set.disjoint_left.mp hDisj₁
          ⟨e, he, left_mem_segment ℝ e.1 e.2⟩
          (hVertInCar M₂ e.1 ((hVerts₁₂ e.1).mpr he1).2)
      · exact Set.disjoint_left.mp hDisj₁
          ⟨e, he, right_mem_segment ℝ e.1 e.2⟩
          (hVertInCar M₂ e.2 ((hVerts₁₂ e.2).mpr he2).2)

    have hV₀_fan₁ : ∀ v ∈ V₀_s,
        ∃ us₁ : List R3,
          us₁.Nodup ∧
          v ∉ us₁ ∧
          2 ≤ us₁.length ∧
          (annLinkArrows M₁ v).Perm ((List.finRange (us₁.length - 1)).map fun i =>
            (us₁[i.val]'(by omega), us₁[i.val + 1]'(by omega))) ∧
          (∀ h0 : 0 < us₁.length, (v, us₁[0]'h0) ∈ B_int) ∧
          (∀ (w : R3) (h0 : 0 < us₁.length), (v, w) ∈ annBdryEdges M₁ → w = us₁[0]'h0) ∧
          (∀ hL : us₁.length - 1 < us₁.length, (us₁[us₁.length - 1]'hL, v) ∈ B_int) ∧
          (∀ (k : ℕ) (hk : k + 1 < us₁.length), 0 < k →
            (v, us₁[k]'(Nat.lt_of_succ_lt hk)) ∈ annDirEdges M₁ ∧
            (us₁[k]'(Nat.lt_of_succ_lt hk), v) ∈ annDirEdges M₁) ∧
          (∀ z ∈ us₁, z ∈ annSurfVerts M₁) := by
      intro v hv
      rcases hv with ⟨d₀, hd₀, hvd₀⟩
      have hv_V₀ : v ∈ V₀_s := ⟨d₀, hd₀, hvd₀⟩
      obtain ⟨us₁, hNodup₁, hvNot₁, hLen2₁, hPerm₁, hOutBdry₁, hOutUniq₁,
          hInBdry₁, _, hInt₁, hSubVerts₁⟩ :=
        hBdryVertFan hOri₁ ⟨d₀, hSub₁ d₀ hd₀, hvd₀⟩
      refine ⟨us₁, hNodup₁, hvNot₁, hLen2₁, hPerm₁, ?_, hOutUniq₁, ?_, hInt₁, hSubVerts₁⟩
      · intro h0
        rcases List.mem_append.mp (hBdry₁.mem_iff.mp (hOutBdry₁ h0)) with h_rest | h_int
        · exact False.elim ((hNoRest₁ _ h_rest).1 hv_V₀)
        · exact h_int
      · intro hL
        rcases List.mem_append.mp (hBdry₁.mem_iff.mp (hInBdry₁ hL)) with h_rest | h_int
        · exact False.elim ((hNoRest₁ _ h_rest).2 hv_V₀)
        · exact h_int

    have hFstMem : ∀ v : R3, v ∈ B_int.map Prod.fst ↔ v ∈ V₀_s := by
      intro v
      rw [List.mem_map]
      constructor
      · rintro ⟨d, hd, rfl⟩
        exact ⟨d, hd, Or.inl rfl⟩
      · intro hv
        obtain ⟨us₁, _, _, hLen2₁, _, hOutInt₁, _, _, _, _⟩ := hV₀_fan₁ v hv
        exact ⟨(v, us₁[0]'(by omega)), hOutInt₁ (by omega), rfl⟩

    have hNodupBdry₁ : (annBdryEdges M₁).Nodup :=
      hOri₁.2.1.filter _
    have hNodupBint : B_int.Nodup :=
      (List.nodup_append.mp (hBdry₁.nodup_iff.mp hNodupBdry₁)).2.1

    have hNodupFst : (B_int.map Prod.fst).Nodup := by
      refine List.Nodup.map_on ?_ hNodupBint
      intro d₁ hd₁ d₂ hd₂ hEq1
      have hv : d₁.1 ∈ V₀_s := ⟨d₁, hd₁, Or.inl rfl⟩
      obtain ⟨us₁, _, _, hLen2₁, _, _, hOutUniq₁, _, _, _⟩ := hV₀_fan₁ d₁.1 hv
      have hd₁_bdry : (d₁.1, d₁.2) ∈ annBdryEdges M₁ := hSub₁ d₁ hd₁
      have hd₂_bdry : (d₁.1, d₂.2) ∈ annBdryEdges M₁ := by
        rw [hEq1]
        exact hSub₁ d₂ hd₂
      have hEq2 : d₁.2 = d₂.2 :=
        (hOutUniq₁ d₁.2 (by omega) hd₁_bdry).trans (hOutUniq₁ d₂.2 (by omega) hd₂_bdry).symm
      exact Prod.ext hEq1 hEq2

    have hFans_12 : ∀ v ∈ annSurfVerts (M₁ ++ M₂),
        IsValidVertexFan (annLinkArrows (M₁ ++ M₂) v) v := by
      intro v hv12
      have hArrowsAppend : annLinkArrows (M₁ ++ M₂) v = annLinkArrows M₁ v ++ annLinkArrows M₂ v := by
        dsimp only [annLinkArrows]
        exact List.filterMap_append
      by_cases hvV₀ : v ∈ V₀_s
      · obtain ⟨us₁, hNodup₁, hvNot₁, hLen2₁, hPerm₁, hOutInt₁, _, hInInt₁, hInt₁, hSubVerts₁⟩ :=
          hV₀_fan₁ v hvV₀
        let x_out : R3 := us₁[0]'(by omega)
        let x_in : R3 := us₁[us₁.length - 1]'(by omega)
        have hOut_Bint : (v, x_out) ∈ B_int := hOutInt₁ (by omega)
        have hIn_Bint : (x_in, v) ∈ B_int := hInInt₁ (by omega)
        have hx_out_V₀ : x_out ∈ V₀_s := ⟨(v, x_out), hOut_Bint, Or.inr rfl⟩
        have hx_in_V₀ : x_in ∈ V₀_s := ⟨(x_in, v), hIn_Bint, Or.inl rfl⟩
        have hLen3₁ : 3 ≤ us₁.length := by
          by_contra hlt
          have hEq2 : us₁.length = 2 := by omega
          have hArrow : (x_out, x_in) ∈ annLinkArrows M₁ v := by
            refine hPerm₁.mem_iff.mpr ?_
            rw [List.mem_map]
            refine ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
            refine Prod.ext rfl ?_
            dsimp only [x_in]
            have hidx : (0 : ℕ) + 1 = us₁.length - 1 := by omega
            simp only [hidx]
          rcases (hLinkL1 hArrow).2.2.2 with ⟨τ, hτ, hτ_sub⟩
          apply hNotAll₁ τ hτ
          intro w hw
          rcases hτ_sub hw with rfl | rfl | rfl
          · exact hvV₀
          · exact hx_out_V₀
          · exact hx_in_V₀
        have hv_xin_M₂ : (v, x_in) ∈ annBdryEdges M₂ := hSub₂ (x_in, v) hIn_Bint
        have hxout_v_M₂ : (x_out, v) ∈ annBdryEdges M₂ := hSub₂ (v, x_out) hOut_Bint
        obtain ⟨us₂, hNodup₂, hvNot₂, hLen2₂, hPerm₂, _, hOutUniq₂, _, hInUniq₂, _, hSubVerts₂⟩ :=
          hBdryVertFan hOri₂ ⟨(v, x_in), hv_xin_M₂, Or.inl rfl⟩
        have hus₂_0 : ∀ h0 : 0 < us₂.length, us₂[0]'h0 = x_in :=
          fun h0 => (hOutUniq₂ x_in h0 hv_xin_M₂).symm
        have hus₂_L : ∀ hL : us₂.length - 1 < us₂.length, us₂[us₂.length - 1]'hL = x_out :=
          fun hL => (hInUniq₂ x_out hL hxout_v_M₂).symm
        let A : List R3 := us₁.dropLast
        let B : List R3 := us₂.dropLast
        let us_cyc : List R3 := A ++ B
        have ha : A.length = us₁.length - 1 := List.length_dropLast
        have hb : B.length = us₂.length - 1 := List.length_dropLast
        have hSplit₁ : A ++ [x_in] = us₁ := by
          have hne : us₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
          have h := List.dropLast_append_getLast hne
          rw [List.getLast_eq_getElem hne] at h
          exact h
        have hSplit₂ : B ++ [x_out] = us₂ := by
          have hne : us₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
          have h := List.dropLast_append_getLast hne
          rw [List.getLast_eq_getElem hne, hus₂_L (by omega)] at h
          exact h
        have hNodup₁' : (A ++ [x_in]).Nodup := by rwa [hSplit₁]
        have hNodup₂' : (B ++ [x_out]).Nodup := by rwa [hSplit₂]
        have hNodupA : A.Nodup := (List.nodup_append.mp hNodup₁').1
        have hNodupB : B.Nodup := (List.nodup_append.mp hNodup₂').1
        have hx_out_not_B : x_out ∉ B := by
          intro hxB
          exact (List.nodup_append.mp hNodup₂').2.2 x_out hxB x_out
            (List.mem_singleton.mpr rfl) rfl
        have hDisjAB : ∀ z ∈ A, z ∉ B := by
          intro z hzA hzB
          rcases List.mem_iff_getElem.mp hzA with ⟨j, hjA, rfl⟩
          have hj_lt : j < us₁.length - 1 := by omega
          have hA_eq : A[j]'hjA = us₁[j]'(by omega) := List.getElem_dropLast hjA
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · rw [hA_eq] at hzB
            exact hx_out_not_B hzB
          · rcases hInt₁ j (by omega) hjpos with ⟨hvz₁, hzv₁⟩
            have hz_vert₁ : us₁[j]'(by omega) ∈ annSurfVerts M₁ :=
              hSubVerts₁ _ (List.getElem_mem (by omega))
            have hz_vert₂ : us₁[j]'(by omega) ∈ annSurfVerts M₂ := by
              rw [← hA_eq]
              exact hSubVerts₂ _ (List.dropLast_subset us₂ hzB)
            have hzV₀ : us₁[j]'(by omega) ∈ V₀_s :=
              (hVerts₁₂ _).mp ⟨hz_vert₁, hz_vert₂⟩
            have hvz_int : (v, us₁[j]'(by omega)) ∈ B_int :=
              hEdges₁ _ hvz₁ hvV₀ hzV₀
            have hvz_bdry : (v, us₁[j]'(by omega)) ∈ annBdryEdges M₁ :=
              hSub₁ _ hvz_int
            dsimp only [annBdryEdges] at hvz_bdry
            rw [List.mem_filter] at hvz_bdry
            simp only [decide_eq_true_eq] at hvz_bdry
            exact hvz_bdry.2 hzv₁
        have hNodup_cyc : us_cyc.Nodup :=
          List.nodup_append.mpr ⟨hNodupA, hNodupB, fun a ha' b hb' hab => hDisjAB a ha' (hab ▸ hb')⟩
        have hv_not_cyc : v ∉ us_cyc := by
          intro hv_in
          rcases List.mem_append.mp hv_in with hvA | hvB
          · exact hvNot₁ (List.dropLast_subset us₁ hvA)
          · exact hvNot₂ (List.dropLast_subset us₂ hvB)
        have hLen_cyc : 3 ≤ us_cyc.length := by
          dsimp only [us_cyc]
          rw [List.length_append, ha, hb]
          omega
        have hSpliceEq :
            ((List.finRange (us₁.length - 1)).map fun i =>
              (us₁[i.val]'(by omega), us₁[i.val + 1]'(by omega))) ++
            ((List.finRange (us₂.length - 1)).map fun i =>
              (us₂[i.val]'(by omega), us₂[i.val + 1]'(by omega))) =
            (List.finRange us_cyc.length).map fun i =>
              (us_cyc[i.val]'i.isLt,
               us_cyc[(i.val + 1) % us_cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
          dsimp only [us_cyc]
          refine List.ext_getElem ?_ ?_
          · simp only [List.length_append, List.length_map, List.length_finRange, ha, hb]
          · intro k hk1 hk2
            simp only [List.length_map, List.length_finRange, List.length_append, ha, hb] at hk2
            rw [List.getElem_map, List.getElem_finRange]
            by_cases hk_lt_a : k < us₁.length - 1
            · rw [List.getElem_append_left (by
                simp only [List.length_map, List.length_finRange]; exact hk_lt_a)]
              rw [List.getElem_map, List.getElem_finRange]
              have hkA : k < A.length := by omega
              have hfst : (A ++ B)[k]'(by rw [List.length_append]; omega) = us₁[k]'(by omega) := by
                rw [List.getElem_append_left hkA, List.getElem_dropLast]
              by_cases hk_last₁ : k + 1 < us₁.length - 1
              · have hk1A : k + 1 < A.length := by omega
                have hmod : (k + 1) % (A ++ B).length = k + 1 :=
                  Nat.mod_eq_of_lt (by rw [List.length_append]; omega)
                have hsnd : (A ++ B)[(k + 1) % (A ++ B).length]'(
                    Nat.mod_lt _ (by rw [List.length_append]; omega)) = us₁[k + 1]'(by omega) := by
                  simp only [hmod]
                  rw [List.getElem_append_left hk1A, List.getElem_dropLast]
                exact Prod.ext hfst.symm hsnd.symm
              · have hmod : (k + 1) % (A ++ B).length = A.length := by
                  rw [Nat.mod_eq_of_lt (by rw [List.length_append]; omega)]
                  omega
                have hsnd : (A ++ B)[(k + 1) % (A ++ B).length]'(
                    Nat.mod_lt _ (by rw [List.length_append]; omega)) = us₁[k + 1]'(by omega) := by
                  simp only [hmod]
                  rw [List.getElem_append_right (le_refl A.length)]
                  simp only [Nat.sub_self]
                  dsimp only [B]
                  rw [List.getElem_dropLast, hus₂_0 (by omega)]
                  dsimp only [x_in]
                  have hidx : k + 1 = us₁.length - 1 := by omega
                  simp only [hidx]
                exact Prod.ext hfst.symm hsnd.symm
            · have hk_ge_a : us₁.length - 1 ≤ k := by omega
              rw [List.getElem_append_right (by
                simp only [List.length_map, List.length_finRange]; exact hk_ge_a)]
              simp only [List.length_map, List.length_finRange]
              rw [List.getElem_map, List.getElem_finRange]
              have hk_ge_A : A.length ≤ k := by omega
              have hfst : (A ++ B)[k]'(by rw [List.length_append]; omega) =
                  us₂[k - (us₁.length - 1)]'(by omega) := by
                rw [List.getElem_append_right hk_ge_A, List.getElem_dropLast]
                simp only [ha]
              by_cases hk_last₂ : k + 1 < (us₁.length - 1) + (us₂.length - 1)
              · have hmod : (k + 1) % (A ++ B).length = k + 1 :=
                  Nat.mod_eq_of_lt (by rw [List.length_append]; omega)
                have hk1_ge_A : A.length ≤ k + 1 := by omega
                have hsnd : (A ++ B)[(k + 1) % (A ++ B).length]'(
                    Nat.mod_lt _ (by rw [List.length_append]; omega)) =
                    us₂[k - (us₁.length - 1) + 1]'(by omega) := by
                  simp only [hmod]
                  rw [List.getElem_append_right hk1_ge_A, List.getElem_dropLast]
                  have hidx : k + 1 - A.length = k - (us₁.length - 1) + 1 := by omega
                  simp only [hidx]
                exact Prod.ext hfst.symm hsnd.symm
              · have hk_eq : k + 1 = (A ++ B).length := by rw [List.length_append]; omega
                have hmod : (k + 1) % (A ++ B).length = 0 := by rw [hk_eq, Nat.mod_self]
                have hsnd : (A ++ B)[(k + 1) % (A ++ B).length]'(
                    Nat.mod_lt _ (by rw [List.length_append]; omega)) =
                    us₂[k - (us₁.length - 1) + 1]'(by omega) := by
                  simp only [hmod]
                  rw [List.getElem_append_left (by omega : 0 < A.length),
                    List.getElem_dropLast]
                  have hidx : k - (us₁.length - 1) + 1 = us₂.length - 1 := by omega
                  simp only [hidx, hus₂_L (by omega)]
                  rfl
                exact Prod.ext hfst.symm hsnd.symm
        refine ⟨us_cyc, hNodup_cyc, hv_not_cyc, Or.inl ⟨hLen_cyc, ?_⟩⟩
        rw [hArrowsAppend, ← hSpliceEq]
        exact hPerm₁.append hPerm₂
      · by_cases hv₂ : v ∈ annSurfVerts M₂
        · have hvNot₁ : v ∉ annSurfVerts M₁ := fun hv₁ => hvV₀ ((hVerts₁₂ v).mp ⟨hv₁, hv₂⟩)
          rw [hArrowsAppend, hLinkL4 hvNot₁, List.nil_append]
          exact hOri₂.2.2.2.2 v hv₂
        · have hv₁ : v ∈ annSurfVerts M₁ := by
            rcases (hVertsAppend M₁ M₂ v).mp hv12 with h | h
            · exact h
            · exact False.elim (hv₂ h)
          rw [hArrowsAppend, hLinkL4 hv₂, List.append_nil]
          exact hOri₁.2.2.2.2 v hv₁

    have hOri_12 : IsOrientedTriSurf2 (M₁ ++ M₂) :=
      ⟨hNodup_12, hDirNodup_12, hNonCol_12, hConf_12, hFans_12⟩

    
    let p₁ : R3 × R3 → Bool := fun e =>
      @decide ((e.2, e.1) ∉ annDirEdges M₁) (Classical.propDecidable _)
    let p₂ : R3 × R3 → Bool := fun e =>
      @decide ((e.2, e.1) ∉ annDirEdges M₂) (Classical.propDecidable _)
    let p₁₂ : R3 × R3 → Bool := fun e =>
      @decide ((e.2, e.1) ∉ annDirEdges (M₁ ++ M₂)) (Classical.propDecidable _)

    have hp₁₂_21 : p₁₂ = fun e => p₂ e && p₁ e := by
      funext e
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true]
      dsimp only [p₁₂, p₂, p₁]
      rw [@decide_eq_true_eq _ (Classical.propDecidable _),
          @decide_eq_true_eq _ (Classical.propDecidable _),
          @decide_eq_true_eq _ (Classical.propDecidable _),
          hDirAppend M₁ M₂, List.mem_append, not_or]
      exact and_comm

    have hp₁₂_12 : p₁₂ = fun e => p₁ e && p₂ e := by
      funext e
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true]
      dsimp only [p₁₂, p₂, p₁]
      rw [@decide_eq_true_eq _ (Classical.propDecidable _),
          @decide_eq_true_eq _ (Classical.propDecidable _),
          @decide_eq_true_eq _ (Classical.propDecidable _),
          hDirAppend M₁ M₂, List.mem_append, not_or]

    have hBdry12_split :
        annBdryEdges (M₁ ++ M₂) = (annBdryEdges M₁).filter p₂ ++ (annBdryEdges M₂).filter p₁ := by
      change (annDirEdges (M₁ ++ M₂)).filter p₁₂ =
        ((annDirEdges M₁).filter p₁).filter p₂ ++ ((annDirEdges M₂).filter p₂).filter p₁
      rw [hDirAppend M₁ M₂, List.filter_append, List.filter_filter, List.filter_filter,
        ← hp₁₂_21, ← hp₁₂_12]

    have hCancel_Bint₁ : B_int.filter p₂ = [] := by
      rw [List.filter_eq_nil_iff]
      intro d hd hp
      simp only [p₂, decide_eq_true_eq] at hp
      exact hp (hDirSub₂ d hd)

    have hKeep_Brest₁ : B_rest₁.filter p₂ = B_rest₁ := by
      rw [List.filter_eq_self]
      intro e he
      simp only [p₂, decide_eq_true_eq]
      intro hrev₂
      exact Set.disjoint_left.mp hDisj₁
        ⟨e, he, left_mem_segment ℝ e.1 e.2⟩
        (hVertInCar M₂ e.1 (hDirEdgeVerts M₂ (e.2, e.1) hrev₂).2)

    have hCancel_Bint₂ : (B_int.map Prod.swap).filter p₁ = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he hp
      simp only [p₁, decide_eq_true_eq] at hp
      rcases List.mem_map.mp he with ⟨d, hd, rfl⟩
      exact hp (hDirSub₁ d hd)

    have hKeep_Brest₂ : B_rest₂.filter p₁ = B_rest₂ := by
      rw [List.filter_eq_self]
      intro e he
      simp only [p₁, decide_eq_true_eq]
      intro hrev₁
      exact Set.disjoint_left.mp hDisj₂
        ⟨e, he, left_mem_segment ℝ e.1 e.2⟩
        (hVertInCar M₁ e.1 (hDirEdgeVerts M₁ (e.2, e.1) hrev₁).2)

    have hPerm_bdry12 : (annBdryEdges (M₁ ++ M₂)).Perm (B_rest₁ ++ B_rest₂) := by
      rw [hBdry12_split]
      have h1 := hBdry₁.filter p₂
      rw [List.filter_append, hCancel_Bint₁, List.append_nil, hKeep_Brest₁] at h1
      have h2 := hBdry₂.filter p₁
      rw [List.filter_append, hCancel_Bint₂, List.append_nil, hKeep_Brest₂] at h2
      exact h1.append h2

    let V₁ : Finset R3 := (annSurfVerts M₁).toFinset
    let V₂ : Finset R3 := (annSurfVerts M₂).toFinset
    let V₁₂ : Finset R3 := (annSurfVerts (M₁ ++ M₂)).toFinset
    let V_int : Finset R3 := (B_int.map Prod.fst).toFinset

    have hCard_V₁ : V₁.card = (annSurfVerts M₁).length :=
      List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)
    have hCard_V₂ : V₂.card = (annSurfVerts M₂).length :=
      List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)
    have hCard_V₁₂ : V₁₂.card = (annSurfVerts (M₁ ++ M₂)).length :=
      List.toFinset_card_of_nodup (@List.nodup_dedup R3 (Classical.decEq R3) _)
    have hCard_Vint : V_int.card = B_int.length :=
      (List.toFinset_card_of_nodup hNodupFst).trans (List.length_map _)

    have hUnion_V : V₁ ∪ V₂ = V₁₂ := by
      ext v
      simp only [V₁, V₂, V₁₂, Finset.mem_union, List.mem_toFinset]
      exact (hVertsAppend M₁ M₂ v).symm

    have hInter_V : V₁ ∩ V₂ = V_int := by
      ext v
      simp only [V₁, V₂, V_int, Finset.mem_inter, List.mem_toFinset]
      exact (hVerts₁₂ v).trans (hFstMem v).symm

    have hVertSum :
        (annSurfVerts (M₁ ++ M₂)).length + B_int.length =
          (annSurfVerts M₁).length + (annSurfVerts M₂).length := by
      have h := Finset.card_union_add_card_inter V₁ V₂
      rwa [hUnion_V, hInter_V, hCard_V₁₂, hCard_Vint, hCard_V₁, hCard_V₂] at h

    have hLenBdry₁ : (annBdryEdges M₁).length = B_rest₁.length + B_int.length := by
      rw [hBdry₁.length_eq, List.length_append]
    have hLenBdry₂ : (annBdryEdges M₂).length = B_rest₂.length + B_int.length := by
      rw [hBdry₂.length_eq, List.length_append, List.length_map]
    have hLenBdry₁₂ : (annBdryEdges (M₁ ++ M₂)).length = B_rest₁.length + B_rest₂.length := by
      rw [hPerm_bdry12.length_eq, List.length_append]

    have hChi_12 : annNegTwoChi (M₁ ++ M₂) = annNegTwoChi M₁ + annNegTwoChi M₂ := by
      dsimp only [annNegTwoChi]
      rw [List.length_append, hLenBdry₁₂, hLenBdry₁, hLenBdry₂]
      omega

    exact ⟨hOri_12, hPerm_bdry12, hChi_12⟩

  
  
  
  let B_int : List (R3 × R3) := B_S₁.flatMap splitMid
  let X₀_int : Set R3 := {z : R3 | ∃ d ∈ B_int, z ∈ segment ℝ d.1 d.2}
  let V₀_int : Set R3 := {w : R3 | ∃ d ∈ B_int, w = d.1 ∨ w = d.2}

  have hSplitSeg : ∀ a b : R3,
      let m := (1 / 2 : ℝ) • (a + b)
      segment ℝ a m ∪ segment ℝ m b = segment ℝ a b := by
    intro a b
    dsimp only
    let m : R3 := (1 / 2 : ℝ) • (a + b)
    have hm_seg : m ∈ segment ℝ a b := by
      rw [segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp [m]
      module
    apply Set.Subset.antisymm
    · rintro z (hz1 | hz2)
      · exact (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hm_seg hz1
      · exact (convex_segment a b).segment_subset hm_seg (right_mem_segment ℝ a b) hz2
    · intro z hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      rcases le_total θ (1 / 2) with hle | hge
      · left
        rw [segment_eq_image]
        refine ⟨2 * θ, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp [m]
        module
      · right
        rw [segment_eq_image]
        refine ⟨2 * θ - 1, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp [m]
        module

  have hX₀_eq : X₀_int = X₀ := by
    ext z
    simp only [X₀_int, X₀, B_int, Set.mem_setOf_eq, List.mem_flatMap]
    constructor
    · rintro ⟨d, ⟨e, he, hd⟩, hz⟩
      refine ⟨e, he, ?_⟩
      rw [← hSplitSeg e.1 e.2]
      dsimp only [splitMid] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact Or.inl hz
      · exact Or.inr hz
    · rintro ⟨e, he, hz⟩
      rw [← hSplitSeg e.1 e.2] at hz
      rcases hz with hz1 | hz2
      · exact ⟨(e.1, (1 / 2 : ℝ) • (e.1 + e.2)),
          ⟨e, he, by dsimp [splitMid]; simp⟩, hz1⟩
      · exact ⟨((1 / 2 : ℝ) • (e.1 + e.2), e.2),
          ⟨e, he, by dsimp [splitMid]; simp⟩, hz2⟩

  have hV₀_eq : V₀_int =
      {w : R3 | ∃ e ∈ B_S₁, w = e.1 ∨ w = e.2 ∨ w = (1 / 2 : ℝ) • (e.1 + e.2)} := by
    ext w
    simp only [V₀_int, B_int, Set.mem_setOf_eq, List.mem_flatMap]
    constructor
    · rintro ⟨d, ⟨e, he, hd⟩, hw⟩
      refine ⟨e, he, ?_⟩
      dsimp only [splitMid] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · rcases hw with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
    · rintro ⟨e, he, rfl | rfl | rfl⟩
      · exact ⟨(e.1, (1 / 2 : ℝ) • (e.1 + e.2)),
          ⟨e, he, by dsimp [splitMid]; simp⟩, Or.inl rfl⟩
      · exact ⟨((1 / 2 : ℝ) • (e.1 + e.2), e.2),
          ⟨e, he, by dsimp [splitMid]; simp⟩, Or.inr rfl⟩
      · exact ⟨(e.1, (1 / 2 : ℝ) • (e.1 + e.2)),
          ⟨e, he, by dsimp [splitMid]; simp⟩, Or.inr rfl⟩

  have hV₀_sub_X₀ : V₀_int ⊆ X₀_int := by
    rintro w ⟨d, hd, rfl | rfl⟩
    · exact ⟨d, hd, left_mem_segment ℝ d.1 d.2⟩
    · exact ⟨d, hd, right_mem_segment ℝ d.1 d.2⟩

  have hX₀_sub_Kext' : X₀_int ⊆ annSurfCarrier K_ext' := by
    rw [hX₀_eq, ← hInter_Sremsd_Kext']
    exact Set.inter_subset_right

  obtain ⟨hBdryPerm_Srem, _, _, _⟩ :=
    barysubdiv_bdry_chi_and_mid_doubled_cycle S_rem hOri_Srem
  obtain ⟨hBdryPerm_Dpos1, _, _, hCyc_Dpos1⟩ :=
    barysubdiv_bdry_chi_and_mid_doubled_cycle D_pos₁ hOri_Dpos1
  obtain ⟨_, _, hCycEq_Ppos, hRevPerm_Ppos⟩ :=
    hCyc_Dpos1 Q_pos hLen_Qpos hNodup_Qpos hBdry_Qpos
  have hBdry_Dpos : (annBdryEdges D_pos).Perm (compCycEdges P_pos) := by
    change (annBdryEdges (sreBarySubdivSurf D_pos₁)).Perm (compCycEdges (sreMidDoubledCycle Q_pos))
    rw [hCycEq_Ppos]
    exact hBdryPerm_Dpos1.trans (hBdry_Qpos.flatMap_right splitMid)

  obtain ⟨hBdryPerm_Dneg1, _, _, hCyc_Dneg1⟩ :=
    barysubdiv_bdry_chi_and_mid_doubled_cycle D_neg₁ hOri_Dneg1
  obtain ⟨_, _, hCycEq_Pneg, hRevPerm_Pneg⟩ :=
    hCyc_Dneg1 Q_neg hLen_Qneg hNodup_Qneg hBdry_Qneg
  have hBdry_Dneg : (annBdryEdges D_neg).Perm (compCycEdges P_neg) := by
    change (annBdryEdges (sreBarySubdivSurf D_neg₁)).Perm (compCycEdges (sreMidDoubledCycle Q_neg))
    rw [hCycEq_Pneg]
    exact hBdryPerm_Dneg1.trans (hBdry_Qneg.flatMap_right splitMid)

  have hPerm_Sremsd_Bint :
      (annBdryEdges S_rem_sd).Perm
        (B_int ++ compRevCycEdges P_pos ++ compRevCycEdges P_neg) := by
    have h1 : ((annBdryEdges S_rem).flatMap splitMid).Perm
        ((B_S₁ ++ compRevCycEdges Q_pos ++ compRevCycEdges Q_neg).flatMap splitMid) :=
      hPerm_Srem.flatMap_right splitMid
    rw [List.flatMap_append, List.flatMap_append] at h1
    exact hBdryPerm_Srem.trans
      (h1.trans (((List.Perm.refl B_int).append hRevPerm_Ppos).append hRevPerm_Pneg))

  have hBdry_Ssurg : (annBdryEdges S_surg_core).Perm ([] ++ B_int) := by
    have hStep1 :=
      (List.perm_append_right_iff (compRevCycEdges P_neg)).mp
        (hPerm_Sremsd_surg.symm.trans hPerm_Sremsd_Bint)
    have hStep2 :=
      (List.perm_append_right_iff (compRevCycEdges P_pos)).mp hStep1
    simpa only [List.nil_append] using hStep2

  let B_caps : List (R3 × R3) := compRevCycEdges P_pos ++ compRevCycEdges P_neg

  have hBdry_Sremsd : (annBdryEdges S_rem_sd).Perm (B_caps ++ B_int) :=
    hPerm_Sremsd_Bint.trans
      ((List.Perm.of_eq
          (List.append_assoc B_int (compRevCycEdges P_pos) (compRevCycEdges P_neg))).trans
        List.perm_append_comm)

  have hBS₁_sub : ∀ e ∈ B_S₁, e ∈ annBdryEdges S_rem :=
    fun _ he => hPerm_Srem.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ he))

  obtain ⟨_, _, _, _, _, _, hTrace_Srem⟩ :=
    barysubdiv_carrier_conforming_and_seam_trace S_rem hOri_Srem
  obtain ⟨hFull_Ssd_raw, hEdges_Ssd_raw⟩ := hTrace_Srem B_S₁ hBS₁_sub

  have hFull_Ssd : ∀ τ ∈ S_rem_sd,
      annTriSet τ ∩ X₀_int =
        convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ V₀_int) := by
    intro τ hτ
    rw [hX₀_eq, hV₀_eq]
    exact hFull_Ssd_raw τ hτ

  have hEdges_Ssd : ∀ d ∈ annDirEdges S_rem_sd,
      d.1 ∈ V₀_int → d.2 ∈ V₀_int → d ∈ B_int := by
    intro d hd hd1 hd2
    rw [hV₀_eq] at hd1 hd2
    obtain ⟨e, he, hcases⟩ := hEdges_Ssd_raw d hd hd1 hd2
    dsimp only [B_int, splitMid]
    rw [List.mem_flatMap]
    refine ⟨e, he, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hcases

  have hNotAll_Ssd : ∀ τ ∈ S_rem_sd, ¬ (({τ.1, τ.2.1, τ.2.2} : Set R3) ⊆ V₀_int) := by
    intro τ hτ hSub
    dsimp only [S_rem_sd, sreBarySubdivSurf] at hτ
    rw [List.mem_flatMap] at hτ
    rcases hτ with ⟨σ, hσ, hτ_sub⟩
    have hc_eq : τ.2.2 = triCentroid σ := by
      dsimp only [sreBarySubdivTri] at hτ_sub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_sub
      rcases hτ_sub with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hc_V₀ : triCentroid σ ∈ V₀_int := by
      rw [← hc_eq]
      exact hSub (by simp)
    have hc_X₀ : triCentroid σ ∈ X₀ := by
      rw [← hX₀_eq]
      exact hV₀_sub_X₀ hc_V₀
    exact hCent_Srem σ hσ hc_X₀

  have hCar_Ssurg :
      annSurfCarrier S_surg_core =
        annSurfCarrier S_rem_sd ∪ (annSurfCarrier D_pos ∪ annSurfCarrier D_neg) := by
    change annSurfCarrier ((S_rem_sd ++ D_pos) ++ D_neg) = _
    rw [hCarAppend, hCarAppend, Set.union_assoc]

  have hInter_Ssurg_Kext' :
      annSurfCarrier S_surg_core ∩ annSurfCarrier K_ext' = X₀_int := by
    rw [hCar_Ssurg, Set.union_inter_distrib_right, hDisj_caps_Kext'.inter_eq,
      Set.union_empty, hInter_Sremsd_Kext', hX₀_eq]

  have hCapTriDisj : ∀ τ : AnnTri3,
      τ ∈ D_pos ∨ τ ∈ D_neg →
      annTriSet τ ⊆ annSurfCarrier D_pos ∪ annSurfCarrier D_neg := by
    intro τ hτ z hz
    rcases hτ with h_pos | h_neg
    · exact Or.inl ⟨τ, h_pos, hz⟩
    · exact Or.inr ⟨τ, h_neg, hz⟩

  have hFull_Ssurg : ∀ τ ∈ S_surg_core,
      annTriSet τ ∩ X₀_int =
        convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ V₀_int) := by
    intro τ hτ
    dsimp only [S_surg_core] at hτ
    rcases List.mem_append.mp hτ with hτ_12 | hτ_neg
    · rcases List.mem_append.mp hτ_12 with hτ_sd | hτ_pos
      · exact hFull_Ssd τ hτ_sd
      · have hEmpty1 : annTriSet τ ∩ X₀_int = ∅ := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hzτ hzX
          exact Set.disjoint_left.mp hDisj_caps_Kext'
            (Or.inl ⟨τ, hτ_pos, hzτ⟩) (hX₀_sub_Kext' hzX)
        have hEmpty2 : (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ V₀_int) = ∅ := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hwτ hwV
          exact Set.disjoint_left.mp hDisj_caps_Kext'
            (Or.inl ⟨τ, hτ_pos, subset_convexHull ℝ _ hwτ⟩)
            (hX₀_sub_Kext' (hV₀_sub_X₀ hwV))
        rw [hEmpty1, hEmpty2, convexHull_empty]
    · have hEmpty1 : annTriSet τ ∩ X₀_int = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzτ hzX
        exact Set.disjoint_left.mp hDisj_caps_Kext'
          (Or.inr ⟨τ, hτ_neg, hzτ⟩) (hX₀_sub_Kext' hzX)
      have hEmpty2 : (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ V₀_int) = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hwτ hwV
        exact Set.disjoint_left.mp hDisj_caps_Kext'
          (Or.inr ⟨τ, hτ_neg, subset_convexHull ℝ _ hwτ⟩)
          (hX₀_sub_Kext' (hV₀_sub_X₀ hwV))
      rw [hEmpty1, hEmpty2, convexHull_empty]

  have hEdges_Ssurg : ∀ d ∈ annDirEdges S_surg_core,
      d.1 ∈ V₀_int → d.2 ∈ V₀_int → d ∈ B_int := by
    intro d hd hd1 hd2
    change d ∈ annDirEdges ((S_rem_sd ++ D_pos) ++ D_neg) at hd
    rw [hDirAppend, hDirAppend, List.mem_append, List.mem_append] at hd
    rcases hd with (hd_sd | hd_pos) | hd_neg
    · exact hEdges_Ssd d hd_sd hd1 hd2
    · exfalso
      exact Set.disjoint_left.mp hDisj_caps_Kext'
        (Or.inl (hVertInCar D_pos d.1 (hDirEdgeVerts D_pos d hd_pos).1))
        (hX₀_sub_Kext' (hV₀_sub_X₀ hd1))
    · exfalso
      exact Set.disjoint_left.mp hDisj_caps_Kext'
        (Or.inr (hVertInCar D_neg d.1 (hDirEdgeVerts D_neg d hd_neg).1))
        (hX₀_sub_Kext' (hV₀_sub_X₀ hd1))

  have hNotAll_Ssurg : ∀ τ ∈ S_surg_core, ¬ (({τ.1, τ.2.1, τ.2.2} : Set R3) ⊆ V₀_int) := by
    intro τ hτ hSub
    have hτ1_mem : τ.1 ∈ annTriSet τ :=
      subset_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) (by simp)
    have hτ1_Kext' : τ.1 ∈ annSurfCarrier K_ext' :=
      hX₀_sub_Kext' (hV₀_sub_X₀ (hSub (by simp)))
    dsimp only [S_surg_core] at hτ
    rcases List.mem_append.mp hτ with hτ_12 | hτ_neg
    · rcases List.mem_append.mp hτ_12 with hτ_sd | hτ_pos
      · exact hNotAll_Ssd τ hτ_sd hSub
      · exact Set.disjoint_left.mp hDisj_caps_Kext' (Or.inl ⟨τ, hτ_pos, hτ1_mem⟩) hτ1_Kext'
    · exact Set.disjoint_left.mp hDisj_caps_Kext' (Or.inr ⟨τ, hτ_neg, hτ1_mem⟩) hτ1_Kext'

  have hDisj_Bcaps :
      Disjoint {z : R3 | ∃ e ∈ B_caps, z ∈ segment ℝ e.1 e.2} (annSurfCarrier K_ext') := by
    rw [Set.disjoint_left]
    rintro z ⟨e, he, hz_seg⟩ hz_Kext'
    rcases List.mem_append.mp he with he_pos | he_neg
    · dsimp only [compRevCycEdges] at he_pos
      rw [List.mem_map] at he_pos
      rcases he_pos with ⟨⟨a, b⟩, hab_cyc, rfl⟩
      have hab_bdry : (a, b) ∈ annBdryEdges D_pos := hBdry_Dpos.mem_iff.mpr hab_cyc
      have hz_bdry : z ∈ annBdryCarrier D_pos :=
        ⟨(a, b), hab_bdry, by simpa only [segment_symm ℝ b a] using hz_seg⟩
      exact Set.disjoint_left.mp hDisj_caps_Kext' (Or.inl (hBdrySubCar D_pos hz_bdry)) hz_Kext'
    · dsimp only [compRevCycEdges] at he_neg
      rw [List.mem_map] at he_neg
      rcases he_neg with ⟨⟨a, b⟩, hab_cyc, rfl⟩
      have hab_bdry : (a, b) ∈ annBdryEdges D_neg := hBdry_Dneg.mem_iff.mpr hab_cyc
      have hz_bdry : z ∈ annBdryCarrier D_neg :=
        ⟨(a, b), hab_bdry, by simpa only [segment_symm ℝ b a] using hz_seg⟩
      exact Set.disjoint_left.mp hDisj_caps_Kext' (Or.inr (hBdrySubCar D_neg hz_bdry)) hz_Kext'

  have hDisj_outer_Ssd :
      Disjoint {z : R3 | ∃ e ∈ B_outer, z ∈ segment ℝ e.1 e.2} (annSurfCarrier S_rem_sd) := by
    rw [Set.disjoint_left]
    intro z hz_out hz_sd
    refine Set.disjoint_left.mp hDisj_outer_Ssurg hz_out ?_
    rw [hCar_Ssurg]
    exact Or.inl hz_sd

  have hDisj_empty :
      Disjoint {z : R3 | ∃ e ∈ ([] : List (R3 × R3)), z ∈ segment ℝ e.1 e.2}
        (annSurfCarrier K_ext') := by
    rw [Set.disjoint_left]
    rintro z ⟨e, he, _⟩ _
    exact False.elim (List.not_mem_nil he)

  
  
  
  have hInter_Ssd_Kext'_int :
      annSurfCarrier S_rem_sd ∩ annSurfCarrier K_ext' = X₀_int :=
    hInter_Sremsd_Kext'.trans hX₀_eq.symm

  obtain ⟨hOri_Krem, hBdry_Krem_raw, _⟩ :=
    hOneSidedGlue S_rem_sd K_ext' B_caps B_outer B_int
      hOri_Sremsd hOri_Kext' hBdry_Sremsd hPerm_Kext'
      hDisj_Bcaps hDisj_outer_Ssd hInter_Ssd_Kext'_int
      hFull_Ssd hEdges_Ssd hNotAll_Ssd

  have hBdry_Krem :
      (annBdryEdges K_rem).Perm
        (B_outer ++ compRevCycEdges P_pos ++ compRevCycEdges P_neg) :=
    hBdry_Krem_raw.trans
      (List.perm_append_comm.trans
        (List.Perm.of_eq
          (List.append_assoc B_outer (compRevCycEdges P_pos) (compRevCycEdges P_neg)).symm))

  obtain ⟨hOri_SK, hBdry_SK_raw, hChi_SK⟩ :=
    hOneSidedGlue S_surg_core K_ext' [] B_outer B_int
      hOri_Ssurg hOri_Kext' hBdry_Ssurg hPerm_Kext'
      hDisj_empty hDisj_outer_Ssurg hInter_Ssurg_Kext'
      hFull_Ssurg hEdges_Ssurg hNotAll_Ssurg

  have hBdry_SK : (annBdryEdges (S_surg_core ++ K_ext')).Perm B_outer := by
    simpa only [List.nil_append] using hBdry_SK_raw

  have hPermTris : (S_surg_core ++ K_ext').Perm K_surg := by
    have hEq₁ : S_surg_core ++ K_ext' = S_rem_sd ++ ((D_pos ++ D_neg) ++ K_ext') := by
      calc S_surg_core ++ K_ext'
          = ((S_rem_sd ++ D_pos) ++ D_neg) ++ K_ext' := rfl
        _ = (S_rem_sd ++ (D_pos ++ D_neg)) ++ K_ext' := by
            rw [List.append_assoc S_rem_sd D_pos D_neg]
        _ = S_rem_sd ++ ((D_pos ++ D_neg) ++ K_ext') :=
            List.append_assoc S_rem_sd (D_pos ++ D_neg) K_ext'
    have hEq₂ : K_surg = S_rem_sd ++ (K_ext' ++ (D_pos ++ D_neg)) := by
      calc K_surg
          = ((S_rem_sd ++ K_ext') ++ D_pos) ++ D_neg := rfl
        _ = (S_rem_sd ++ K_ext') ++ (D_pos ++ D_neg) :=
            List.append_assoc (S_rem_sd ++ K_ext') D_pos D_neg
        _ = S_rem_sd ++ (K_ext' ++ (D_pos ++ D_neg)) :=
            List.append_assoc S_rem_sd K_ext' (D_pos ++ D_neg)
    rw [hEq₁, hEq₂]
    exact List.Perm.append_left S_rem_sd List.perm_append_comm

  have hDirPerm : (annDirEdges (S_surg_core ++ K_ext')).Perm (annDirEdges K_surg) :=
    hPermTris.flatMap_right _

  have hBdryPredEq :
      (fun e : R3 × R3 =>
        @decide ((e.2, e.1) ∉ annDirEdges (S_surg_core ++ K_ext')) (Classical.propDecidable _)) =
      (fun e : R3 × R3 =>
        @decide ((e.2, e.1) ∉ annDirEdges K_surg) (Classical.propDecidable _)) := by
    funext e
    apply Bool.eq_iff_iff.mpr
    rw [@decide_eq_true_eq _ (Classical.propDecidable _),
        @decide_eq_true_eq _ (Classical.propDecidable _)]
    exact not_congr (hDirPerm.mem_iff)

  have hBdryPerm_SK_surg :
      (annBdryEdges (S_surg_core ++ K_ext')).Perm (annBdryEdges K_surg) := by
    dsimp only [annBdryEdges]
    rw [hBdryPredEq]
    exact hDirPerm.filter _

  have hBdry_Ksurg : (annBdryEdges K_surg).Perm B_outer :=
    hBdryPerm_SK_surg.symm.trans hBdry_SK

  have hVertsMemEq : ∀ v : R3,
      v ∈ annSurfVerts (S_surg_core ++ K_ext') ↔ v ∈ annSurfVerts K_surg := by
    intro v
    rw [hMemVerts, hMemVerts]
    exact ⟨fun ⟨t, ht, hv⟩ => ⟨t, hPermTris.mem_iff.mp ht, hv⟩,
           fun ⟨t, ht, hv⟩ => ⟨t, hPermTris.mem_iff.mpr ht, hv⟩⟩

  have hVertsPerm_SK_surg :
      (annSurfVerts (S_surg_core ++ K_ext')).Perm (annSurfVerts K_surg) :=
    (List.perm_ext_iff_of_nodup
      (@List.nodup_dedup R3 (Classical.decEq R3) _)
      (@List.nodup_dedup R3 (Classical.decEq R3) _)).mpr hVertsMemEq

  have hChi_Ksurg :
      annNegTwoChi K_surg = annNegTwoChi S_surg_core + annNegTwoChi K_ext' := by
    have hEqChi : annNegTwoChi K_surg = annNegTwoChi (S_surg_core ++ K_ext') := by
      dsimp only [annNegTwoChi]
      rw [hPermTris.length_eq, hBdryPerm_SK_surg.length_eq, hVertsPerm_SK_surg.length_eq]
    exact hEqChi.trans hChi_SK

  have hOri_Ksurg : IsOrientedTriSurf2 K_surg := by
    refine ⟨hPermTris.nodup_iff.mp hOri_SK.1,
            hDirPerm.nodup_iff.mp hOri_SK.2.1,
            fun t ht => hOri_SK.2.2.1 t (hPermTris.mem_iff.mpr ht),
            fun t₁ ht₁ t₂ ht₂ =>
              hOri_SK.2.2.2.1 t₁ (hPermTris.mem_iff.mpr ht₁) t₂ (hPermTris.mem_iff.mpr ht₂),
            ?_⟩
    intro v hv_surg
    have hv_SK : v ∈ annSurfVerts (S_surg_core ++ K_ext') := (hVertsMemEq v).mpr hv_surg
    obtain ⟨us, hNodup_us, hvNot_us, hBranches⟩ := hOri_SK.2.2.2.2 v hv_SK
    have hLA : (annLinkArrows (S_surg_core ++ K_ext') v).Perm (annLinkArrows K_surg v) :=
      hPermTris.filterMap _
    rcases hBranches with ⟨hLen3, hPermCyc⟩ | ⟨hLen2, hPermLin⟩
    · exact ⟨us, hNodup_us, hvNot_us, Or.inl ⟨hLen3, hLA.symm.trans hPermCyc⟩⟩
    · exact ⟨us, hNodup_us, hvNot_us, Or.inr ⟨hLen2, hLA.symm.trans hPermLin⟩⟩

  exact ⟨hOri_Ksurg, hOri_Krem, hBdry_Krem, hBdry_Ksurg, hChi_Ksurg⟩

