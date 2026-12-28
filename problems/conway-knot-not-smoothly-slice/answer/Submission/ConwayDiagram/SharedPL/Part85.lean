import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part01

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut_surf_by_plane_carrier_sign_and_noncollinear : ∀ (w : R3) (b : ℝ) (S : List AnnTri3),
      (∀ t ∈ S, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) →
      (let S₁ := cutSurfByPlane w b S;
       (S ≠ [] → S₁ ≠ []) ∧
       annSurfCarrier S₁ = annSurfCarrier S ∧
       (∀ t' ∈ S₁, ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S₁,
         (∀ y ∈ annTriSet t', inner ℝ w y ≤ b) ∨
         (∀ y ∈ annTriSet t', b ≤ inner ℝ w y)) ∧
       (∀ t' ∈ S₁, ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3))) :=
by
  intro w b S hS
  dsimp only
  let h : R3 → ℝ := fun x => inner ℝ w x - b
  have hAff : ∀ (a c : R3) (α β : ℝ), α + β = 1 →
      h (α • a + β • c) = α * h a + β * h c := by
    intro a c α β hαβ
    dsimp only [h]
    calc inner ℝ w (α • a + β • c) - b
        = α * inner ℝ w a + β * inner ℝ w c - 1 * b := by
            rw [inner_add_right, inner_smul_right, inner_smul_right, one_mul]
      _ = α * inner ℝ w a + β * inner ℝ w c - (α + β) * b := by rw [hαβ]
      _ = α * (inner ℝ w a - b) + β * (inner ℝ w c - b) := by ring
  have hConvLe : Convex ℝ {y : R3 | inner ℝ w y ≤ b} := by
    intro x hx y hy α β hα hβ hαβ
    change inner ℝ w (α • x + β • y) ≤ b
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc α * inner ℝ w x + β * inner ℝ w y
        ≤ α * b + β * b :=
          add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
      _ = (α + β) * b := by ring
      _ = b := by rw [hαβ, one_mul]
  have hConvGe : Convex ℝ {y : R3 | b ≤ inner ℝ w y} := by
    intro x hx y hy α β hα hβ hαβ
    change b ≤ inner ℝ w (α • x + β • y)
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc b = (α + β) * b := by rw [hαβ, one_mul]
      _ = α * b + β * b := by ring
      _ ≤ α * inner ℝ w x + β * inner ℝ w y :=
          add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
  have hTriSign : ∀ (X Y Z : R3),
      ((h X ≤ 0 ∧ h Y ≤ 0 ∧ h Z ≤ 0) ∨ (0 ≤ h X ∧ 0 ≤ h Y ∧ 0 ≤ h Z)) →
      (∀ y ∈ annTriSet (X, Y, Z), inner ℝ w y ≤ b) ∨
      (∀ y ∈ annTriSet (X, Y, Z), b ≤ inner ℝ w y) := by
    rintro X Y Z (⟨hX, hY, hZ⟩ | ⟨hX, hY, hZ⟩)
    · left
      refine convexHull_min ?_ hConvLe
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;>
        change inner ℝ w _ ≤ b <;> dsimp only [h] at hX hY hZ <;> linarith
    · right
      refine convexHull_min ?_ hConvGe
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;>
        change b ≤ inner ℝ w _ <;> dsimp only [h] at hX hY hZ <;> linarith
  have hRootCore : ∀ (a c : R3), h a * h c < 0 →
      let lam := -h a / (h c - h a)
      0 < lam ∧ lam < 1 ∧ h ((1 - lam) • a + lam • c) = 0 := by
    intro a c hac
    dsimp only
    let lam : ℝ := -h a / (h c - h a)
    have hBounds : 0 < lam ∧ lam < 1 ∧ h c - h a ≠ 0 := by
      rcases lt_trichotomy (h a) 0 with han | haz | hap
      · have hcp : 0 < h c := by nlinarith
        refine ⟨div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith), by linarith⟩
      · exfalso; rw [haz, zero_mul] at hac; exact lt_irrefl 0 hac
      · have hcn : h c < 0 := by nlinarith
        refine ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
          (div_lt_one_of_neg (by linarith)).mpr (by linarith), by linarith⟩
    refine ⟨hBounds.1, hBounds.2.1, ?_⟩
    rw [hAff a c (1 - lam) lam (by ring)]
    have hmul : lam * (h c - h a) = -h a := div_mul_cancel₀ (-h a) hBounds.2.2
    linear_combination hmul
  have hEdgeRoot : ∀ (p q : R3), h p * h q < 0 →
      ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧
        edgeRoot w b p q = (1 - μ) • p + μ • q ∧
        h (edgeRoot w b p q) = 0 := by
    intro p q hpq
    unfold edgeRoot
    by_cases hLex : lexLeR3 p q
    · have hDec : @decide (lexLeR3 p q) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hLex
      simp only [hDec, ↓reduceIte]
      obtain ⟨h0, h1, hroot⟩ := hRootCore p q hpq
      exact ⟨-h p / (h q - h p), h0, h1, rfl, hroot⟩
    · have hDec : @decide (lexLeR3 p q) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hLex
      simp only [hDec, Bool.false_eq_true, ↓reduceIte]
      have hqp : h q * h p < 0 := by linarith
      obtain ⟨h0, h1, hroot⟩ := hRootCore q p hqp
      let lam' : ℝ := -h q / (h p - h q)
      refine ⟨1 - lam', by dsimp [lam']; linarith, by dsimp [lam']; linarith, ?_, hroot⟩
      change (1 - lam') • q + lam' • p = (1 - (1 - lam')) • p + (1 - lam') • q
      rw [sub_sub_cancel, add_comm]
  have hBaryIff : ∀ (A B C y : R3),
      y ∈ annTriSet (A, B, C) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          y = α • A + β • B + γ • C := by
    intro A B C y
    constructor
    · intro hy
      let S_bary : Set R3 :=
        {z : R3 | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          z = α • A + β • B + γ • C}
      have hSub : ({A, B, C} : Set R3) ⊆ S_bary := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S_bary := by
        rintro z₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
          z₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ u v hu hv huv
        refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
          by positivity, by positivity, by positivity, ?_, ?_⟩
        · calc (u * α₁ + v * α₂) + (u * β₁ + v * β₂) + (u * γ₁ + v * γ₂)
              = u * (α₁ + β₁ + γ₁) + v * (α₂ + β₂ + γ₂) := by ring
            _ = u * 1 + v * 1 := by rw [hsum₁, hsum₂]
            _ = 1 := by linarith
        · ext i
          simp
          ring
      exact convexHull_min hSub hConv hy
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hA_mem : A ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB_mem : B ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC_mem : C ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
      rcases eq_or_lt_of_le (add_nonneg hβ hγ) with h0 | hpos
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        rw [hα1, hβ0, hγ0]
        simpa using hA_mem
      · let s : ℝ := β + γ
        have hs_ne : s ≠ 0 := ne_of_gt hpos
        let q : R3 := (β / s) • B + (γ / s) • C
        have hq_mem : q ∈ annTriSet (A, B, C) := by
          refine (convex_convexHull ℝ _) hB_mem hC_mem
            (div_nonneg hβ (le_of_lt hpos)) (div_nonneg hγ (le_of_lt hpos)) ?_
          dsimp only [s]
          field_simp [hs_ne]
        have hcomb : α • A + s • q ∈ annTriSet (A, B, C) :=
          (convex_convexHull ℝ _) hA_mem hq_mem hα (le_of_lt hpos) (by dsimp [s]; linarith)
        have hEq : α • A + s • q = α • A + β • B + γ • C := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ β hs_ne, mul_div_cancel₀ γ hs_ne,
            ← add_assoc]
        rwa [← hEq]
  have hSetCyc : ∀ (A B C : R3), ({B, C, A} : Set R3) = {A, B, C} := by
    intro A B C; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hSetSwap : ∀ (A B C : R3), ({A, C, B} : Set R3) = {A, B, C} := by
    intro A B C; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hTriSetCyc : ∀ (A B C : R3), annTriSet (B, C, A) = annTriSet (A, B, C) := by
    intro A B C; unfold annTriSet; rw [hSetCyc]
  have hNCCyc : ∀ {A B C : R3},
      ¬ Collinear ℝ ({A, B, C} : Set R3) → ¬ Collinear ℝ ({B, C, A} : Set R3) := by
    intro A B C hNC; rw [hSetCyc]; exact hNC
  have hNCSwap : ∀ {A B C : R3},
      ¬ Collinear ℝ ({A, B, C} : Set R3) → ¬ Collinear ℝ ({A, C, B} : Set R3) := by
    intro A B C hNC; rw [hSetSwap]; exact hNC
  have hNC_aux : ∀ (X Y Z W : R3) (ν : ℝ),
      ¬ Collinear ℝ ({X, Y, Z} : Set R3) →
      ν ≠ 0 →
      W = (1 - ν) • Y + ν • Z →
      ¬ Collinear ℝ ({X, Y, W} : Set R3) := by
    intro X Y Z W ν hNC hν hW hCol
    have hX_mem : X ∈ ({X, Y, W} : Set R3) := by simp
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem hX_mem).mp hCol
    obtain ⟨r_Y, hr_Y⟩ := hv Y (by simp)
    obtain ⟨r_W, hr_W⟩ := hv W (by simp)
    rw [vadd_eq_add] at hr_Y hr_W
    let r_Z : ℝ := ν⁻¹ * (r_W - (1 - ν) * r_Y)
    have hr_Z : Z = r_Z • v +ᵥ X := by
      rw [vadd_eq_add]
      ext i
      have hWi := congr_arg (fun u : R3 => u i) hW
      have hYi := congr_arg (fun u : R3 => u i) hr_Y
      have hWi' := congr_arg (fun u : R3 => u i) hr_W
      simp at hWi hYi hWi' ⊢
      rw [hYi, hWi'] at hWi
      have hνZ : ν * Z i = (r_W - (1 - ν) * r_Y) * v i + ν * X i := by
        linear_combination -hWi
      calc Z i = ν⁻¹ * (ν * Z i) := by rw [inv_mul_cancel_left₀ hν]
        _ = ν⁻¹ * ((r_W - (1 - ν) * r_Y) * v i + ν * X i) := by rw [hνZ]
        _ = ν⁻¹ * (r_W - (1 - ν) * r_Y) * v i + (ν⁻¹ * ν) * X i := by ring
        _ = r_Z * v i + X i := by dsimp [r_Z]; rw [inv_mul_cancel₀ hν, one_mul]
    apply hNC
    refine (collinear_iff_of_mem (by simp : X ∈ ({X, Y, Z} : Set R3))).mpr ⟨v, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨r_Y, by rwa [vadd_eq_add]⟩
    · exact ⟨r_Z, hr_Z⟩
  have hSplitEdge : ∀ (A B C M : R3) (μ : ℝ),
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      0 < μ → μ < 1 →
      M = (1 - μ) • B + μ • C →
      ¬ Collinear ℝ ({A, B, M} : Set R3) ∧
      ¬ Collinear ℝ ({A, M, C} : Set R3) ∧
      annTriSet (A, B, C) = annTriSet (A, B, M) ∪ annTriSet (A, M, C) := by
    intro A B C M μ hNC hμ0 hμ1 hM
    have hNC1 : ¬ Collinear ℝ ({A, B, M} : Set R3) :=
      hNC_aux A B C M μ hNC (ne_of_gt hμ0) hM
    have hNC2 : ¬ Collinear ℝ ({A, M, C} : Set R3) := by
      have hM_swap : M = (1 - (1 - μ)) • C + (1 - μ) • B := by
        rw [sub_sub_cancel, add_comm, hM]
      exact hNCSwap (hNC_aux A C B M (1 - μ) (hNCSwap hNC) (by linarith) hM_swap)
    refine ⟨hNC1, hNC2, Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨w_A, w_B, w_C, hw_A, hw_B, hw_C, hsum, rfl⟩ := (hBaryIff A B C y).mp hy
      have hμ_ne : μ ≠ 0 := ne_of_gt hμ0
      have h1μ0 : 0 < 1 - μ := by linarith
      have h1μ_ne : 1 - μ ≠ 0 := ne_of_gt h1μ0
      rcases le_total ((1 - μ) * w_C) (μ * w_B) with hle | hge
      · left
        rw [hBaryIff]
        let α' : ℝ := w_A
        let β' : ℝ := (μ * w_B - (1 - μ) * w_C) / μ
        let γ' : ℝ := w_C / μ
        refine ⟨α', β', γ', hw_A, div_nonneg (by linarith) (le_of_lt hμ0),
          div_nonneg hw_C (le_of_lt hμ0), ?_, ?_⟩
        · dsimp only [α', β', γ']
          field_simp [hμ_ne]
          linear_combination μ * hsum
        · have hB_c : β' + γ' * (1 - μ) = w_B := by
            dsimp only [β', γ']; field_simp [hμ_ne]; ring
          have hC_c : γ' * μ = w_C := div_mul_cancel₀ w_C hμ_ne
          ext i
          have hMi := congr_arg (fun u : R3 => u i) hM
          simp at hMi ⊢
          rw [hMi]
          linear_combination -hB_c * B i - hC_c * C i
      · right
        rw [hBaryIff]
        let α' : ℝ := w_A
        let β' : ℝ := w_B / (1 - μ)
        let γ' : ℝ := ((1 - μ) * w_C - μ * w_B) / (1 - μ)
        refine ⟨α', β', γ', hw_A, div_nonneg hw_B (le_of_lt h1μ0),
          div_nonneg (by linarith) (le_of_lt h1μ0), ?_, ?_⟩
        · dsimp only [α', β', γ']
          field_simp [h1μ_ne]
          linear_combination (1 - μ) * hsum
        · have hB_c : β' * (1 - μ) = w_B := div_mul_cancel₀ w_B h1μ_ne
          have hC_c : β' * μ + γ' = w_C := by
            dsimp only [β', γ']; field_simp [h1μ_ne]; ring
          ext i
          have hMi := congr_arg (fun u : R3 => u i) hM
          simp at hMi ⊢
          rw [hMi]
          linear_combination -hB_c * B i - hC_c * C i
    · have hA_in : A ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB_in : B ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC_in : C ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hM_in : M ∈ annTriSet (A, B, C) := by
        rw [hM]
        exact (convex_convexHull ℝ _) hB_in hC_in (by linarith) (le_of_lt hμ0) (by ring)
      rintro y (hy1 | hy2)
      · refine convexHull_min ?_ (convex_convexHull ℝ _) hy1
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact hA_in
        · exact hB_in
        · exact hM_in
      · refine convexHull_min ?_ (convex_convexHull ℝ _) hy2
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact hA_in
        · exact hM_in
        · exact hC_in
  let P_tri : AnnTri3 → List AnnTri3 → Prop := fun t L =>
    L ≠ [] ∧
    annSurfCarrier L = annTriSet t ∧
    (∀ τ ∈ L,
      (∀ y ∈ annTriSet τ, inner ℝ w y ≤ b) ∨
      (∀ y ∈ annTriSet τ, b ≤ inner ℝ w y)) ∧
    (∀ τ ∈ L, ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3))
  have hPTriCyc : ∀ (A B C : R3) (L : List AnnTri3),
      P_tri (B, C, A) L → P_tri (A, B, C) L := by
    rintro A B C L ⟨hNe, hCar, hSign, hNC'⟩
    exact ⟨hNe, hCar.trans (hTriSetCyc A B C), hSign, hNC'⟩
  have hOneZeroCase : ∀ (A B C : R3),
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      h A = 0 →
      h B * h C < 0 →
      P_tri (A, B, C) [(A, B, edgeRoot w b B C), (A, edgeRoot w b B C, C)] := by
    intro A B C hNC hA0 hBC
    let M := edgeRoot w b B C
    obtain ⟨μ, hμ0, hμ1, hM, hM0⟩ := hEdgeRoot B C hBC
    obtain ⟨hNC1, hNC2, hHull⟩ := hSplitEdge A B C M μ hNC hμ0 hμ1 hM
    refine ⟨by simp, ?_, ?_, ?_⟩
    · ext y
      simp only [annSurfCarrier, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq, hHull,
        Set.mem_union]
      constructor
      · rintro ⟨τ, rfl | rfl, hy⟩
        · exact Or.inl hy
        · exact Or.inr hy
      · rintro (hy | hy)
        · exact ⟨(A, B, M), Or.inl rfl, hy⟩
        · exact ⟨(A, M, C), Or.inr rfl, hy⟩
    · intro τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl
      · rcases le_total (h B) 0 with hB_le | hB_ge
        · exact hTriSign A B M (Or.inl ⟨by linarith, hB_le, by linarith⟩)
        · exact hTriSign A B M (Or.inr ⟨by linarith, hB_ge, by linarith⟩)
      · rcases le_total (h C) 0 with hC_le | hC_ge
        · exact hTriSign A M C (Or.inl ⟨by linarith, by linarith, hC_le⟩)
        · exact hTriSign A M C (Or.inr ⟨by linarith, by linarith, hC_ge⟩)
    · intro τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl
      · exact hNC1
      · exact hNC2
  have hQuadCase : ∀ (A B C : R3),
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      h A * h B < 0 →
      h A * h C < 0 →
      let M₁ := edgeRoot w b A B
      let M₂ := edgeRoot w b A C
      P_tri (A, B, C) [(A, M₁, M₂), (M₁, B, C), (M₁, C, M₂)] := by
    intro A B C hNC hAB hAC
    dsimp only
    let M₁ := edgeRoot w b A B
    let M₂ := edgeRoot w b A C
    obtain ⟨μ₁, hμ₁0, hμ₁1, hM₁, hM₁0⟩ := hEdgeRoot A B hAB
    obtain ⟨μ₂, hμ₂0, hμ₂1, hM₂, hM₂0⟩ := hEdgeRoot A C hAC
    have hNC_CAB : ¬ Collinear ℝ ({C, A, B} : Set R3) := hNCCyc (hNCCyc hNC)
    obtain ⟨hNC_CAM₁, hNC_CM₁B, hHull1⟩ := hSplitEdge C A B M₁ μ₁ hNC_CAB hμ₁0 hμ₁1 hM₁
    have hNC_M₁CA : ¬ Collinear ℝ ({M₁, C, A} : Set R3) := hNCCyc (hNCCyc hNC_CAM₁)
    have hNC_M₁BC : ¬ Collinear ℝ ({M₁, B, C} : Set R3) := hNCCyc hNC_CM₁B
    have hM₂_swap : M₂ = (1 - (1 - μ₂)) • C + (1 - μ₂) • A := by
      dsimp only [M₂]
      rw [hM₂, sub_sub_cancel, add_comm]
    obtain ⟨hNC_M₁CM₂, hNC_M₁M₂A, hHull2⟩ :=
      hSplitEdge M₁ C A M₂ (1 - μ₂) hNC_M₁CA (by linarith) (by linarith) hM₂_swap
    have hNC_AM₁M₂ : ¬ Collinear ℝ ({A, M₁, M₂} : Set R3) := hNCCyc (hNCCyc hNC_M₁M₂A)
    have hHullTot :
        annTriSet (A, B, C) =
          annTriSet (A, M₁, M₂) ∪ annTriSet (M₁, B, C) ∪ annTriSet (M₁, C, M₂) := by
      have hCAB_eq : annTriSet (C, A, B) = annTriSet (A, B, C) :=
        (hTriSetCyc B C A).trans (hTriSetCyc A B C)
      have hCAM₁_eq : annTriSet (C, A, M₁) = annTriSet (M₁, C, A) :=
        hTriSetCyc M₁ C A
      have hCM₁B_eq : annTriSet (C, M₁, B) = annTriSet (M₁, B, C) :=
        (hTriSetCyc C M₁ B).symm
      have hM₁M₂A_eq : annTriSet (M₁, M₂, A) = annTriSet (A, M₁, M₂) :=
        hTriSetCyc A M₁ M₂
      rw [← hCAB_eq, hHull1, hCAM₁_eq, hCM₁B_eq, hHull2, hM₁M₂A_eq]
      ext y
      simp only [Set.mem_union]
      tauto
    refine ⟨by simp, ?_, ?_, ?_⟩
    · ext y
      simp only [annSurfCarrier, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
        hHullTot, Set.mem_union]
      constructor
      · rintro ⟨τ, rfl | rfl | rfl, hy⟩
        · exact Or.inl (Or.inl hy)
        · exact Or.inl (Or.inr hy)
        · exact Or.inr hy
      · rintro ((hy | hy) | hy)
        · exact ⟨(A, M₁, M₂), Or.inl rfl, hy⟩
        · exact ⟨(M₁, B, C), Or.inr (Or.inl rfl), hy⟩
        · exact ⟨(M₁, C, M₂), Or.inr (Or.inr rfl), hy⟩
    · intro τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl
      · rcases le_total (h A) 0 with hA_le | hA_ge
        · exact hTriSign A M₁ M₂ (Or.inl ⟨hA_le, by linarith, by linarith⟩)
        · exact hTriSign A M₁ M₂ (Or.inr ⟨hA_ge, by linarith, by linarith⟩)
      · rcases lt_trichotomy (h A) 0 with hAn | hAz | hAp
        · have hBp : 0 < h B := by nlinarith
          have hCp : 0 < h C := by nlinarith
          exact hTriSign M₁ B C (Or.inr ⟨by linarith, le_of_lt hBp, le_of_lt hCp⟩)
        · exfalso; rw [hAz, zero_mul] at hAB; exact lt_irrefl 0 hAB
        · have hBn : h B < 0 := by nlinarith
          have hCn : h C < 0 := by nlinarith
          exact hTriSign M₁ B C (Or.inl ⟨by linarith, le_of_lt hBn, le_of_lt hCn⟩)
      · rcases le_total (h C) 0 with hC_le | hC_ge
        · exact hTriSign M₁ C M₂ (Or.inl ⟨by linarith, hC_le, by linarith⟩)
        · exact hTriSign M₁ C M₂ (Or.inr ⟨by linarith, hC_ge, by linarith⟩)
    · intro τ hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl
      · exact hNC_AM₁M₂
      · exact hNC_M₁BC
      · exact hNC_M₁CM₂
  have hZeroSignOpp : ∀ {x y z : ℝ},
      ¬ ((0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0)) →
      x = 0 → y * z < 0 := by
    intro x y z hNotG hx0
    rcases lt_trichotomy y 0 with hyn | hy0 | hyp <;>
      rcases lt_trichotomy z 0 with hzn | hz0 | hzp
    · exfalso; exact hNotG (Or.inr ⟨by linarith, le_of_lt hyn, le_of_lt hzn⟩)
    · exfalso; exact hNotG (Or.inr ⟨by linarith, le_of_lt hyn, by linarith⟩)
    · nlinarith
    · exfalso; exact hNotG (Or.inr ⟨by linarith, by linarith, le_of_lt hzn⟩)
    · exfalso; exact hNotG (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · exfalso; exact hNotG (Or.inl ⟨by linarith, by linarith, le_of_lt hzp⟩)
    · nlinarith
    · exfalso; exact hNotG (Or.inl ⟨by linarith, le_of_lt hyp, by linarith⟩)
    · exfalso; exact hNotG (Or.inl ⟨by linarith, le_of_lt hyp, le_of_lt hzp⟩)
  have hCutTri : ∀ t : AnnTri3,
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      P_tri t (cutTriByPlane w b t) := by
    rintro ⟨p₀, p₁, p₂⟩ hNC
    dsimp only [ h ] at *
    unfold cutTriByPlane
    dsimp only
    by_cases hG1 : (0 ≤ inner ℝ w p₀ - b ∧ 0 ≤ inner ℝ w p₁ - b ∧ 0 ≤ inner ℝ w p₂ - b) ∨
        (inner ℝ w p₀ - b ≤ 0 ∧ inner ℝ w p₁ - b ≤ 0 ∧ inner ℝ w p₂ - b ≤ 0)
    · have hDec1 : @decide ((0 ≤ inner ℝ w p₀ - b ∧ 0 ≤ inner ℝ w p₁ - b ∧ 0 ≤ inner ℝ w p₂ - b) ∨
          (inner ℝ w p₀ - b ≤ 0 ∧ inner ℝ w p₁ - b ≤ 0 ∧ inner ℝ w p₂ - b ≤ 0))
          (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hG1
      simp only [hDec1, ↓reduceIte]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · ext y
        simp [annSurfCarrier]
      · intro τ hτ
        simp only [List.mem_singleton] at hτ
        subst hτ
        rcases hG1 with hGe | hLe
        · exact hTriSign p₀ p₁ p₂ (Or.inr hGe)
        · exact hTriSign p₀ p₁ p₂ (Or.inl hLe)
      · intro τ hτ
        simp only [List.mem_singleton] at hτ
        subst hτ
        exact hNC
    · have hDec1 : @decide ((0 ≤ inner ℝ w p₀ - b ∧ 0 ≤ inner ℝ w p₁ - b ∧ 0 ≤ inner ℝ w p₂ - b) ∨
          (inner ℝ w p₀ - b ≤ 0 ∧ inner ℝ w p₁ - b ≤ 0 ∧ inner ℝ w p₂ - b ≤ 0))
          (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hG1
      simp only [hDec1, Bool.false_eq_true, ↓reduceIte]
      by_cases hG2 : inner ℝ w p₀ - b = 0
      · have hDec2 : @decide (inner ℝ w p₀ - b = 0) (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) hG2
      
        simp only [hDec2, ↓reduceIte]
        exact hOneZeroCase p₀ p₁ p₂ hNC hG2 (hZeroSignOpp hG1 hG2)
      · have hDec2 : @decide (inner ℝ w p₀ - b = 0) (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) hG2
        simp only [hDec2, Bool.false_eq_true, ↓reduceIte]
        by_cases hG3 : inner ℝ w p₁ - b = 0
        · have hDec3 : @decide (inner ℝ w p₁ - b = 0) (Classical.propDecidable _) = true :=
            @decide_eq_true _ (Classical.propDecidable _) hG3
          simp only [hDec3, ↓reduceIte]
          have hG1' : ¬ ((0 ≤ inner ℝ w p₁ - b ∧ 0 ≤ inner ℝ w p₂ - b ∧ 0 ≤ inner ℝ w p₀ - b) ∨
              (inner ℝ w p₁ - b ≤ 0 ∧ inner ℝ w p₂ - b ≤ 0 ∧ inner ℝ w p₀ - b ≤ 0)) := by
            tauto
          exact hPTriCyc p₀ p₁ p₂ _ (hOneZeroCase p₁ p₂ p₀ (hNCCyc hNC) hG3 (hZeroSignOpp hG1' hG3))
        · have hDec3 : @decide (inner ℝ w p₁ - b = 0) (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) hG3
          simp only [hDec3, Bool.false_eq_true, ↓reduceIte]
          by_cases hG4 : inner ℝ w p₂ - b = 0
          · have hDec4 : @decide (inner ℝ w p₂ - b = 0) (Classical.propDecidable _) = true :=
              @decide_eq_true _ (Classical.propDecidable _) hG4
            simp only [hDec4, ↓reduceIte]
            have hG1'' : ¬ ((0 ≤ inner ℝ w p₂ - b ∧ 0 ≤ inner ℝ w p₀ - b ∧ 0 ≤ inner ℝ w p₁ - b) ∨
                (inner ℝ w p₂ - b ≤ 0 ∧ inner ℝ w p₀ - b ≤ 0 ∧ inner ℝ w p₁ - b ≤ 0)) := by
              tauto
            exact hPTriCyc p₀ p₁ p₂ _ (hPTriCyc p₁ p₂ p₀ _
              (hOneZeroCase p₂ p₀ p₁ (hNCCyc (hNCCyc hNC)) hG4 (hZeroSignOpp hG1'' hG4)))
          · have hDec4 : @decide (inner ℝ w p₂ - b = 0) (Classical.propDecidable _) = false :=
              @decide_eq_false _ (Classical.propDecidable _) hG4
            simp only [hDec4, Bool.false_eq_true, ↓reduceIte]
            by_cases hG5 : (inner ℝ w p₀ - b) * (inner ℝ w p₁ - b) < 0 ∧
                (inner ℝ w p₀ - b) * (inner ℝ w p₂ - b) < 0
            · have hDec5 : @decide ((inner ℝ w p₀ - b) * (inner ℝ w p₁ - b) < 0 ∧
                  (inner ℝ w p₀ - b) * (inner ℝ w p₂ - b) < 0)
                  (Classical.propDecidable _) = true :=
                @decide_eq_true _ (Classical.propDecidable _) hG5
              simp only [hDec5, ↓reduceIte]
              exact hQuadCase p₀ p₁ p₂ hNC hG5.1 hG5.2
            · have hDec5 : @decide ((inner ℝ w p₀ - b) * (inner ℝ w p₁ - b) < 0 ∧
                  (inner ℝ w p₀ - b) * (inner ℝ w p₂ - b) < 0)
                  (Classical.propDecidable _) = false :=
                @decide_eq_false _ (Classical.propDecidable _) hG5
              simp only [hDec5, Bool.false_eq_true, ↓reduceIte]
              by_cases hG6 : (inner ℝ w p₁ - b) * (inner ℝ w p₂ - b) < 0 ∧
                  (inner ℝ w p₁ - b) * (inner ℝ w p₀ - b) < 0
              · have hDec6 : @decide ((inner ℝ w p₁ - b) * (inner ℝ w p₂ - b) < 0 ∧
                    (inner ℝ w p₁ - b) * (inner ℝ w p₀ - b) < 0)
                    (Classical.propDecidable _) = true :=
                  @decide_eq_true _ (Classical.propDecidable _) hG6
                simp only [hDec6, ↓reduceIte]
                exact hPTriCyc p₀ p₁ p₂ _ (hQuadCase p₁ p₂ p₀ (hNCCyc hNC) hG6.1 hG6.2)
              · have hDec6 : @decide ((inner ℝ w p₁ - b) * (inner ℝ w p₂ - b) < 0 ∧
                    (inner ℝ w p₁ - b) * (inner ℝ w p₀ - b) < 0)
                    (Classical.propDecidable _) = false :=
                  @decide_eq_false _ (Classical.propDecidable _) hG6
                simp only [hDec6, Bool.false_eq_true, ↓reduceIte]
                have hG7 : (inner ℝ w p₂ - b) * (inner ℝ w p₀ - b) < 0 ∧
                    (inner ℝ w p₂ - b) * (inner ℝ w p₁ - b) < 0 := by
                  rcases lt_or_gt_of_ne hG2 with hp₀n | hp₀p <;>
                    rcases lt_or_gt_of_ne hG3 with hp₁n | hp₁p <;>
                    rcases lt_or_gt_of_ne hG4 with hp₂n | hp₂p
                  · exfalso; exact hG1 (Or.inr ⟨le_of_lt hp₀n, le_of_lt hp₁n, le_of_lt hp₂n⟩)
                  · exact ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hG6 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hG5 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hG5 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hG6 ⟨by nlinarith, by nlinarith⟩
                  · exact ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hG1 (Or.inl ⟨le_of_lt hp₀p, le_of_lt hp₁p, le_of_lt hp₂p⟩)
                exact hPTriCyc p₀ p₁ p₂ _ (hPTriCyc p₁ p₂ p₀ _
                  (hQuadCase p₂ p₀ p₁ (hNCCyc (hNCCyc hNC)) hG7.1 hG7.2))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hNe hNil
    cases S with
    | nil => exact hNe rfl
    | cons t₀ ts =>
        have ht₀_nil : cutTriByPlane w b t₀ = [] :=
          List.flatMap_eq_nil_iff.mp hNil t₀ List.mem_cons_self
        exact (hCutTri t₀ (hS t₀ List.mem_cons_self)).1 ht₀_nil
  · ext y
    simp only [annSurfCarrier, cutSurfByPlane, List.mem_flatMap, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t', ⟨t, ht, ht'⟩, hy⟩
      have hy_t : y ∈ annTriSet t := by
        rw [← (hCutTri t (hS t ht)).2.1]
        exact ⟨t', ht', hy⟩
      exact ⟨t, ht, hy_t⟩
    · rintro ⟨t, ht, hy⟩
      rw [← (hCutTri t (hS t ht)).2.1] at hy
      rcases hy with ⟨t', ht', hy'⟩
      exact ⟨t', ⟨t, ht, ht'⟩, hy'⟩
  · intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
    refine ⟨t, ht, fun y hy => ?_⟩
    rw [← (hCutTri t (hS t ht)).2.1]
    exact ⟨t', ht'_in, hy⟩
  · intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
    exact (hCutTri t (hS t ht)).2.2.1 t' ht'_in
  · intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨t, ht, ht'_in⟩
    exact (hCutTri t (hS t ht)).2.2.2 t' ht'_in


theorem cut_surf_by_plane_nodup_and_conforming : ∀ (w : R3) (b : ℝ) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S₁ := cutSurfByPlane w b S;
       S₁.Nodup ∧
       (annDirEdges S₁).Nodup ∧
       (∀ t₁ ∈ S₁, ∀ t₂ ∈ S₁,
         annTriSet t₁ ∩ annTriSet t₂ =
           convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)))) :=
by
  intro w b S hS
  obtain ⟨hNodupS, hDirNodupS, hNCS, hInterS, hFansS⟩ := hS
  let h : R3 → ℝ := fun x => inner ℝ w x - b
  have dec_true : ∀ {P : Prop}, P → @decide P (Classical.propDecidable _) = true :=
    fun hp => @decide_eq_true _ (Classical.propDecidable _) hp
  have dec_false : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable _) = false :=
    fun hp => @decide_eq_false _ (Classical.propDecidable _) hp

  
  
  
  have hAff : ∀ (x y : R3) (α β : ℝ), α + β = 1 →
      h (α • x + β • y) = α * h x + β * h y := by
    intro x y α β hαβ
    dsimp only [h]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    linear_combination b * hαβ

  have hLexTotal : ∀ p q : R3, lexLeR3 p q ∨ lexLeR3 q p := by
    intro p q
    unfold lexLeR3
    rcases lt_trichotomy (p 0) (q 0) with h0 | h0 | h0
    · exact Or.inl (Or.inl h0)
    · rcases lt_trichotomy (p 1) (q 1) with h1 | h1 | h1
      · exact Or.inl (Or.inr ⟨h0, Or.inl h1⟩)
      · rcases le_total (p 2) (q 2) with h2 | h2
        · exact Or.inl (Or.inr ⟨h0, Or.inr ⟨h1, h2⟩⟩)
        · exact Or.inr (Or.inr ⟨h0.symm, Or.inr ⟨h1.symm, h2⟩⟩)
      · exact Or.inr (Or.inr ⟨h0.symm, Or.inl h1⟩)
    · exact Or.inr (Or.inl h0)

  have hLexAntisymm : ∀ {p q : R3}, lexLeR3 p q → lexLeR3 q p → p = q := by
    intro p q hpq hqp
    unfold lexLeR3 at hpq hqp
    have h0 : p 0 = q 0 := by
      rcases hpq with h0a | ⟨h0a, _⟩ <;> rcases hqp with h0b | ⟨h0b, _⟩ <;> linarith
    have h1 : p 1 = q 1 := by
      rcases hpq with h0a | ⟨_, h1a | ⟨h1a, _⟩⟩ <;>
        rcases hqp with h0b | ⟨_, h1b | ⟨h1b, _⟩⟩ <;> linarith
    have h2 : p 2 = q 2 := by
      rcases hpq with h0a | ⟨_, h1a | ⟨_, h2a⟩⟩ <;>
        rcases hqp with h0b | ⟨_, h1b | ⟨_, h2b⟩⟩ <;> linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hEdgeRootSymm : ∀ p q : R3, edgeRoot w b p q = edgeRoot w b q p := by
    intro p q
    by_cases hpq_eq : p = q
    · rw [hpq_eq]
    · by_cases hl : lexLeR3 p q
      · have hnl : ¬ lexLeR3 q p := fun hqp => hpq_eq (hLexAntisymm hl hqp)
        unfold edgeRoot
        rw [dec_true hl, dec_false hnl]
        simp only [Bool.false_eq_true, ↓reduceIte]
      · have hl' : lexLeR3 q p := (hLexTotal p q).resolve_left hl
        unfold edgeRoot
        rw [dec_false hl, dec_true hl']
        simp only [Bool.false_eq_true, ↓reduceIte]

  have hRoot1D : ∀ (a c : R3), h a * h c < 0 →
      let lam := -h a / (h c - h a)
      0 < lam ∧ lam < 1 ∧ h ((1 - lam) • a + lam • c) = 0 := by
    intro a c hac
    dsimp only
    have hdiff_ne : h c - h a ≠ 0 := by
      intro hzero
      have hca : h c = h a := sub_eq_zero.mp hzero
      rw [hca] at hac
      exact not_lt_of_ge (mul_self_nonneg (h a)) hac
    have hbounds : 0 < -h a / (h c - h a) ∧ -h a / (h c - h a) < 1 := by
      rcases lt_trichotomy (h a) 0 with ha_neg | ha_zero | ha_pos
      · have hc_pos : 0 < h c := by
          by_contra hc_le
          have hprod : 0 ≤ h a * h c :=
            mul_nonneg_of_nonpos_of_nonpos (le_of_lt ha_neg) (not_lt.mp hc_le)
          linarith
        have hden : 0 < h c - h a := by linarith
        exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
      · exfalso
        rw [ha_zero, zero_mul] at hac
        exact lt_irrefl 0 hac
      · have hc_neg : h c < 0 := by
          by_contra hc_ge
          have hprod : 0 ≤ h a * h c :=
            mul_nonneg (le_of_lt ha_pos) (not_lt.mp hc_ge)
          linarith
        have hden : h c - h a < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg (by linarith) hden,
          (div_lt_one_of_neg hden).mpr (by linarith)⟩
    refine ⟨hbounds.1, hbounds.2, ?_⟩
    rw [hAff a c _ _ (by ring)]
    have hcalc : (1 - -h a / (h c - h a)) * h a + (-h a / (h c - h a)) * h c =
        h a + (-h a / (h c - h a)) * (h c - h a) := by ring
    rw [hcalc, div_mul_cancel₀ (-h a) hdiff_ne]
    ring

  have hEdgeRoot : ∀ (p q : R3), h p * h q < 0 →
      (∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ edgeRoot w b p q = (1 - μ) • p + μ • q) ∧
      edgeRoot w b p q ∈ openSegment ℝ p q ∧
      h (edgeRoot w b p q) = 0 := by
    intro p q hpq
    have hEx : (∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ edgeRoot w b p q = (1 - μ) • p + μ • q) ∧
        h (edgeRoot w b p q) = 0 := by
      by_cases hl : lexLeR3 p q
      · obtain ⟨h0, h1, hz⟩ := hRoot1D p q hpq
        have hEq : edgeRoot w b p q = (1 - (-h p / (h q - h p))) • p + (-h p / (h q - h p)) • q := by
          unfold edgeRoot
          rw [dec_true hl]
          simp only [↓reduceIte, h]
        rw [hEq]
        exact ⟨⟨-h p / (h q - h p), h0, h1, rfl⟩, hz⟩
      · have hqp : h q * h p < 0 := by linarith [mul_comm (h p) (h q)]
        obtain ⟨h0, h1, hz⟩ := hRoot1D q p hqp
        let lam' := -h q / (h p - h q)
        have hEq : edgeRoot w b p q = (1 - lam') • q + lam' • p := by
          unfold edgeRoot
          rw [dec_false hl]
          simp only [Bool.false_eq_true, ↓reduceIte, h, lam']
        rw [hEq]
        refine ⟨⟨1 - lam', by linarith, by linarith, by module⟩, hz⟩
    obtain ⟨⟨μ, hμ0, hμ1, hEq⟩, hz⟩ := hEx
    refine ⟨⟨μ, hμ0, hμ1, hEq⟩, ?_, hz⟩
    rw [openSegment_eq_image₂ ℝ p q]
    exact ⟨(1 - μ, μ), ⟨by linarith, hμ0, by ring⟩, hEq.symm⟩

  have hConvLe : Convex ℝ {y : R3 | inner ℝ w y ≤ b} := by
    intro x hx y hy α β hα hβ hαβ
    change inner ℝ w (α • x + β • y) ≤ b
    have hx' : inner ℝ w x ≤ b := hx
    have hy' : inner ℝ w y ≤ b := hy
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc α * inner ℝ w x + β * inner ℝ w y
        ≤ α * b + β * b :=
          add_le_add (mul_le_mul_of_nonneg_left hx' hα) (mul_le_mul_of_nonneg_left hy' hβ)
      _ = (α + β) * b := by ring
      _ = b := by rw [hαβ, one_mul]

  have hConvGe : Convex ℝ {y : R3 | b ≤ inner ℝ w y} := by
    intro x hx y hy α β hα hβ hαβ
    change b ≤ inner ℝ w (α • x + β • y)
    have hx' : b ≤ inner ℝ w x := hx
    have hy' : b ≤ inner ℝ w y := hy
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc b = (α + β) * b := by rw [hαβ, one_mul]
      _ = α * b + β * b := by ring
      _ ≤ α * inner ℝ w x + β * inner ℝ w y :=
          add_le_add (mul_le_mul_of_nonneg_left hx' hα) (mul_le_mul_of_nonneg_left hy' hβ)

  have hTriSign : ∀ (P Q R : R3),
      ((h P ≤ 0 ∧ h Q ≤ 0 ∧ h R ≤ 0) ∨ (0 ≤ h P ∧ 0 ≤ h Q ∧ 0 ≤ h R)) →
      ((∀ y ∈ annTriSet (P, Q, R), inner ℝ w y ≤ b) ∨
       (∀ y ∈ annTriSet (P, Q, R), b ≤ inner ℝ w y)) := by
    rintro P Q R (⟨hP, hQ, hR⟩ | ⟨hP, hQ, hR⟩)
    · left
      refine convexHull_min ?_ hConvLe
      intro y hy
      dsimp only [h] at hP hQ hR
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      change inner ℝ w y ≤ b
      rcases hy with rfl | rfl | rfl <;> linarith
    · right
      refine convexHull_min ?_ hConvGe
      intro y hy
      dsimp only [h] at hP hQ hR
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      change b ≤ inner ℝ w y
      rcases hy with rfl | rfl | rfl <;> linarith

  
  
  
  have hSubPairHull : ∀ (u v : R3) (B : Set R3), B ⊆ ({u, v} : Set R3) →
      ¬ (u ∈ B ∧ v ∈ B) → convexHull ℝ B ⊆ B := by
    intro u v B hB hnot
    have hSub : B.Subsingleton := by
      intro x hx y hy
      rcases hB hx with rfl | rfl <;> rcases hB hy with rfl | rfl
      · rfl
      · exfalso; exact hnot ⟨hx, hy⟩
      · exfalso; exact hnot ⟨hy, hx⟩
      · rfl
    exact convexHull_min Set.Subset.rfl hSub.convex

  have hHullInterPair : ∀ (u v : R3) (B₁ B₂ : Set R3),
      B₁ ⊆ ({u, v} : Set R3) → B₂ ⊆ ({u, v} : Set R3) →
      convexHull ℝ B₁ ∩ convexHull ℝ B₂ = convexHull ℝ (B₁ ∩ B₂) := by
    intro u v B₁ B₂ hB₁ hB₂
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right))
    rintro x ⟨hx₁, hx₂⟩
    by_cases hfull₁ : u ∈ B₁ ∧ v ∈ B₁
    · have hInterEq : B₁ ∩ B₂ = B₂ :=
        Set.inter_eq_self_of_subset_right (fun z hz => by
          rcases hB₂ hz with rfl | rfl
          · exact hfull₁.1
          · exact hfull₁.2)
      rwa [hInterEq]
    · by_cases hfull₂ : u ∈ B₂ ∧ v ∈ B₂
      · have hInterEq : B₁ ∩ B₂ = B₁ :=
          Set.inter_eq_self_of_subset_left (fun z hz => by
            rcases hB₁ hz with rfl | rfl
            · exact hfull₂.1
            · exact hfull₂.2)
        rwa [hInterEq]
      · exact subset_convexHull ℝ (B₁ ∩ B₂)
          ⟨hSubPairHull u v B₁ hB₁ hfull₁ hx₁, hSubPairHull u v B₂ hB₂ hfull₂ hx₂⟩

  have hSplitOppInter : ∀ (p q : R3) (B₁ B₂ : Set R3),
      h p * h q < 0 →
      B₁ ⊆ ({p, edgeRoot w b p q} : Set R3) →
      B₂ ⊆ ({edgeRoot w b p q, q} : Set R3) →
      convexHull ℝ B₁ ∩ convexHull ℝ B₂ = convexHull ℝ (B₁ ∩ B₂) := by
    intro p q B₁ B₂ hpq hB₁ hB₂
    let M := edgeRoot w b p q
    have hM0 : h M = 0 := (hEdgeRoot p q hpq).2.2
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right))
    rintro x ⟨hx₁, hx₂⟩
    have hx_seg₁ : x ∈ segment ℝ p M := by
      rw [← convexHull_pair]
      exact convexHull_mono hB₁ hx₁
    have hx_seg₂ : x ∈ segment ℝ M q := by
      rw [← convexHull_pair]
      exact convexHull_mono hB₂ hx₂
    rw [segment_eq_image ℝ p M] at hx_seg₁
    rw [segment_eq_image ℝ M q] at hx_seg₂
    rcases hx_seg₁ with ⟨s, ⟨hs0, hs1⟩, hxs⟩
    rcases hx_seg₂ with ⟨r, ⟨hr0, hr1⟩, hxr⟩
    have hxh₁ : h x = (1 - s) * h p := by
      rw [← hxs, hAff p M (1 - s) s (by ring), hM0, mul_zero, add_zero]
    have hxh₂ : h x = r * h q := by
      rw [← hxr, hAff M q (1 - r) r (by ring), hM0, mul_zero, zero_add]
    have hsq : (h x) ^ 2 = ((1 - s) * r) * (h p * h q) := by
      have hprod : ((1 - s) * h p) * (r * h q) = (h x) ^ 2 := by
        rw [← hxh₁, ← hxh₂, sq]
      linarith
    have hsr_nonneg : 0 ≤ (1 - s) * r := mul_nonneg (by linarith) hr0
    have hsq_nonneg : 0 ≤ (h x) ^ 2 := sq_nonneg (h x)
    have hsr_zero : (1 - s) * r = 0 := by nlinarith
    have hxM : x = M := by
      rcases mul_eq_zero.mp hsr_zero with hs_eq | hr_eq
      · have hs_one : s = 1 := by linarith
        rw [← hxs, hs_one]; simp
      · rw [← hxr, hr_eq]; simp
    have hM_in_B₁ : M ∈ B₁ := by
      by_contra hnot₁
      have hSubP : B₁ ⊆ {p} := by
        intro z hz
        have hz' := hB₁ hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
        rcases hz' with rfl | hM
        · rfl
        · exfalso; subst hM; exact hnot₁ hz
      have hxp : x ∈ ({p} : Set R3) := by
        simpa only [convexHull_singleton] using convexHull_mono hSubP hx₁
      have hMp : M = p := hxM.symm.trans hxp
      rw [← hMp, hM0, zero_mul] at hpq
      exact lt_irrefl 0 hpq
    have hM_in_B₂ : M ∈ B₂ := by
      by_contra hnot₂
      have hSubQ : B₂ ⊆ {q} := by
        intro z hz
        have hz' := hB₂ hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
        rcases hz' with hM | rfl
        · exfalso; subst hM; exact hnot₂ hz
        · rfl
      have hxq : x ∈ ({q} : Set R3) := by
        simpa only [convexHull_singleton] using convexHull_mono hSubQ hx₂
      have hMq : M = q := hxM.symm.trans hxq
      rw [← hMq, hM0, mul_zero] at hpq
      exact lt_irrefl 0 hpq
    rw [hxM]
    exact subset_convexHull ℝ (B₁ ∩ B₂) ⟨hM_in_B₁, hM_in_B₂⟩

  have hSplitSegInter : ∀ (p q : R3) (A₁ A₂ : Set R3),
      h p * h q < 0 →
      A₁ ⊆ ({p, edgeRoot w b p q, q} : Set R3) →
      A₂ ⊆ ({p, edgeRoot w b p q, q} : Set R3) →
      ((∀ y ∈ A₁, inner ℝ w y ≤ b) ∨ (∀ y ∈ A₁, b ≤ inner ℝ w y)) →
      ((∀ y ∈ A₂, inner ℝ w y ≤ b) ∨ (∀ y ∈ A₂, b ≤ inner ℝ w y)) →
      convexHull ℝ A₁ ∩ convexHull ℝ A₂ = convexHull ℝ (A₁ ∩ A₂) := by
    intro p q A₁ A₂ hpq hA₁ hA₂ hS₁ hS₂
    let M := edgeRoot w b p q
    have hSide : ∀ (A : Set R3), A ⊆ ({p, M, q} : Set R3) →
        ((∀ y ∈ A, inner ℝ w y ≤ b) ∨ (∀ y ∈ A, b ≤ inner ℝ w y)) →
        A ⊆ ({p, M} : Set R3) ∨ A ⊆ ({M, q} : Set R3) := by
      intro A hA hSA
      have hnot_pq : ¬ (p ∈ A ∧ q ∈ A) := by
        rintro ⟨hpA, hqA⟩
        rcases hSA with hle | hge
        · have hp_le : h p ≤ 0 := by dsimp [h]; linarith [hle p hpA]
          have hq_le : h q ≤ 0 := by dsimp [h]; linarith [hle q hqA]
          linarith [mul_nonneg_of_nonpos_of_nonpos hp_le hq_le]
        · have hp_ge : 0 ≤ h p := by dsimp [h]; linarith [hge p hpA]
          have hq_ge : 0 ≤ h q := by dsimp [h]; linarith [hge q hqA]
          linarith [mul_nonneg hp_ge hq_ge]
      by_cases hqA : q ∈ A
      · right
        have hpA : p ∉ A := fun hpA => hnot_pq ⟨hpA, hqA⟩
        intro z hz
        rcases hA hz with rfl | hM | hq
        · exfalso; exact hpA hz
        · exact Or.inl hM
        · exact Or.inr hq
      · left
        intro z hz
        rcases hA hz with rfl | hM | rfl
        · exact Or.inl rfl
        · exact Or.inr hM
        · exfalso; exact hqA hz
    rcases hSide A₁ hA₁ hS₁ with h₁L | h₁R <;> rcases hSide A₂ hA₂ hS₂ with h₂L | h₂R
    · exact hHullInterPair p M A₁ A₂ h₁L h₂L
    · exact hSplitOppInter p q A₁ A₂ hpq h₁L h₂R
    · rw [Set.inter_comm (convexHull ℝ A₁), hSplitOppInter p q A₂ A₁ hpq h₂L h₁R,
        Set.inter_comm A₂ A₁]
    · exact hHullInterPair M q A₁ A₂ h₁R h₂R

  
  
  
  have hTriBary : ∀ (A B C x : R3),
      x ∈ annTriSet (A, B, C) ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          x = w₀ • A + w₁ • B + w₂ • C := by
    intro A B C x
    constructor
    · intro hx
      let T : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧ z = w₀ • A + w₁ • B + w₂ • C}
      have hSub : ({A, B, C} : Set R3) ⊆ T := by
        rintro z (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ T := by
        rintro y₁ ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, rfl⟩
          y₂ ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, rfl⟩ α β hα hβ hαβ
        refine ⟨α * u₀ + β * v₀, α * u₁ + β * v₁, α * u₂ + β * v₂,
          add_nonneg (mul_nonneg hα hu₀) (mul_nonneg hβ hv₀),
          add_nonneg (mul_nonneg hα hu₁) (mul_nonneg hβ hv₁),
          add_nonneg (mul_nonneg hα hu₂) (mul_nonneg hβ hv₂),
          by linear_combination α * husum + β * hvsum + hαβ,
          by module⟩
      exact convexHull_min hSub hConv hx
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩
      have hA : A ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hConv := convex_convexHull ℝ ({A, B, C} : Set R3)
      by_cases hw12 : w₁ + w₂ = 0
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0]
        simpa using hA
      · have hw12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hw12)
        have hq : (w₁ / (w₁ + w₂)) • B + (w₂ / (w₁ + w₂)) • C ∈ annTriSet (A, B, C) :=
          hConv hB hC (div_nonneg hw₁ hw12_pos.le) (div_nonneg hw₂ hw12_pos.le)
            (by rw [← add_div, div_self hw12])
        have hEq : w₀ • A + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • B + (w₂ / (w₁ + w₂)) • C) =
            w₀ • A + w₁ • B + w₂ • C := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw12, mul_div_cancel₀ _ hw12]
          abel
        rw [← hEq]
        exact hConv hA hq hw₀ hw12_pos.le (by linarith)

  have hBaryUniq : ∀ {A B C : R3}, ¬ Collinear ℝ ({A, B, C} : Set R3) →
      (A ≠ B ∧ B ≠ C ∧ C ≠ A) ∧
      (∀ u₀ u₁ u₂ v₀ v₁ v₂ : ℝ,
        u₀ + u₁ + u₂ = 1 → v₀ + v₁ + v₂ = 1 →
        u₀ • A + u₁ • B + u₂ • C = v₀ • A + v₁ • B + v₂ • C →
        u₀ = v₀ ∧ u₁ = v₁ ∧ u₂ = v₂) := by
    intro A B C hNC
    have hDist : A ≠ B ∧ B ≠ C ∧ C ≠ A := by
      refine ⟨?_, ?_, ?_⟩
      · intro hab
        have hSet : ({A, B, C} : Set R3) = {B, C} := by ext z; simp [hab]
        exact hNC (by rw [hSet]; exact collinear_pair ℝ B C)
      · intro hbc
        have hSet : ({A, B, C} : Set R3) = {A, C} := by ext z; simp [hbc]
        exact hNC (by rw [hSet]; exact collinear_pair ℝ A C)
      · intro hca
        have hSet : ({A, B, C} : Set R3) = {A, B} := by ext z; simp [hca]; tauto
        exact hNC (by rw [hSet]; exact collinear_pair ℝ A B)
    refine ⟨hDist, ?_⟩
    intro u₀ u₁ u₂ v₀ v₁ v₂ husum hvsum hEq
    have hrel : (u₁ - v₁) • (B - A) + (u₂ - v₂) • (C - A) = 0 := by
      have hu0 : u₀ = 1 - u₁ - u₂ := by linarith
      have hv0 : v₀ = 1 - v₁ - v₂ := by linarith
      rw [hu0, hv0] at hEq
      calc (u₁ - v₁) • (B - A) + (u₂ - v₂) • (C - A)
          = ((1 - u₁ - u₂) • A + u₁ • B + u₂ • C) -
            ((1 - v₁ - v₂) • A + v₁ • B + v₂ • C) := by module
        _ = 0 := sub_eq_zero.mpr hEq
    have hu₁_eq : u₁ = v₁ := by
      by_contra hne₁
      have hd₁ : u₁ - v₁ ≠ 0 := sub_ne_zero.mpr hne₁
      have hBA : B - A = (-(u₂ - v₂) / (u₁ - v₁)) • (C - A) := by
        have hmul := congrArg ((u₁ - v₁)⁻¹ • ·) hrel
        simp only [smul_add, smul_zero, inv_smul_smul₀ hd₁] at hmul
        have hneg := eq_neg_of_add_eq_zero_left hmul
        rw [hneg, smul_smul, ← neg_smul]
        congr 1
        rw [div_eq_inv_mul]
        ring
      have hCol : Collinear ℝ ({A, B, C} : Set R3) := by
        rw [collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set R3))]
        refine ⟨C - A, ?_⟩
        rintro p (rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · refine ⟨-(u₂ - v₂) / (u₁ - v₁), ?_⟩
          rw [vadd_eq_add, ← hBA, sub_add_cancel]
        · exact ⟨1, by simp [vadd_eq_add]⟩
      exact hNC hCol
    have hu₂_eq : u₂ = v₂ := by
      by_contra hne₂
      have hd₂ : u₂ - v₂ ≠ 0 := sub_ne_zero.mpr hne₂
      rw [hu₁_eq, sub_self, zero_smul, zero_add] at hrel
      have hCA : C - A = 0 := (smul_eq_zero.mp hrel).resolve_left hd₂
      exact hDist.2.2 (sub_eq_zero.mp hCA)
    exact ⟨by linarith, hu₁_eq, hu₂_eq⟩

  have hMemHullSub : ∀ (q₀ q₁ q₂ : R3) (F : Set R3) (β₀ β₁ β₂ : ℝ),
      0 ≤ β₀ → 0 ≤ β₁ → 0 ≤ β₂ → β₀ + β₁ + β₂ = 1 →
      (0 < β₀ → q₀ ∈ F) → (0 < β₁ → q₁ ∈ F) → (0 < β₂ → q₂ ∈ F) →
      β₀ • q₀ + β₁ • q₁ + β₂ • q₂ ∈ convexHull ℝ (({q₀, q₁, q₂} : Set R3) ∩ F) := by
    intro q₀ q₁ q₂ F β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hsum h0 h1 h2
    let G := ({q₀, q₁, q₂} : Set R3) ∩ F
    have hConv := convex_convexHull ℝ G
    have hq₀ : 0 < β₀ → q₀ ∈ convexHull ℝ G :=
      fun hp => subset_convexHull ℝ G ⟨by simp, h0 hp⟩
    have hq₁ : 0 < β₁ → q₁ ∈ convexHull ℝ G :=
      fun hp => subset_convexHull ℝ G ⟨by simp, h1 hp⟩
    have hq₂ : 0 < β₂ → q₂ ∈ convexHull ℝ G :=
      fun hp => subset_convexHull ℝ G ⟨by simp, h2 hp⟩
    rcases eq_or_lt_of_le hβ₀ with rfl | h0_pos
    · rcases eq_or_lt_of_le hβ₁ with rfl | h1_pos
      · have hβ₂1 : β₂ = 1 := by linarith
        have hq₂' : q₂ ∈ convexHull ℝ G := hq₂ (by linarith)
        rw [hβ₂1]; simpa using hq₂'
      · rcases eq_or_lt_of_le hβ₂ with rfl | h2_pos
        · have hβ₁1 : β₁ = 1 := by linarith
          have hq₁' : q₁ ∈ convexHull ℝ G := hq₁ (by linarith)
          rw [hβ₁1]; simpa using hq₁'
        · simpa using hConv (hq₁ h1_pos) (hq₂ h2_pos) hβ₁ hβ₂ (by linarith)
    · by_cases h12 : β₁ + β₂ = 0
      · have hβ₁0 : β₁ = 0 := by linarith
        have hβ₂0 : β₂ = 0 := by linarith
        have hβ₀1 : β₀ = 1 := by linarith
        have hq₀' : q₀ ∈ convexHull ℝ G := hq₀ h0_pos
        rw [hβ₀1, hβ₁0, hβ₂0]; simpa using hq₀'
      · have h12_pos : 0 < β₁ + β₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have hbc : (β₁ / (β₁ + β₂)) • q₁ + (β₂ / (β₁ + β₂)) • q₂ ∈ convexHull ℝ G := by
          rcases eq_or_lt_of_le hβ₁ with rfl | h1_pos
          · have hβ₂_eq : β₂ / (0 + β₂) = 1 := by
              rw [zero_add, div_self (by linarith)]
            rw [zero_div, zero_smul, zero_add, hβ₂_eq, one_smul]
            exact hq₂ (by linarith)
          · rcases eq_or_lt_of_le hβ₂ with rfl | h2_pos
            · have hβ₁_eq : β₁ / (β₁ + 0) = 1 := by
                rw [add_zero, div_self h1_pos.ne']
              rw [zero_div, zero_smul, add_zero, hβ₁_eq, one_smul]
              exact hq₁ h1_pos
            · exact hConv (hq₁ h1_pos) (hq₂ h2_pos)
                (div_nonneg hβ₁ h12_pos.le) (div_nonneg hβ₂ h12_pos.le)
                (by rw [← add_div, div_self h12])
        have hEq : β₀ • q₀ + (β₁ + β₂) • ((β₁ / (β₁ + β₂)) • q₁ + (β₂ / (β₁ + β₂)) • q₂) =
            β₀ • q₀ + β₁ • q₁ + β₂ • q₂ := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12]
          abel
        rw [← hEq]
        exact hConv (hq₀ h0_pos) hbc hβ₀ h12_pos.le (by linarith)

  have hHullSubTri : ∀ {p₀ p₁ p₂ : R3} (J : Set R3),
      J ⊆ ({p₀, p₁, p₂} : Set R3) →
      convexHull ℝ J =
        {z : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          (p₀ ∉ J → w₀ = 0) ∧ (p₁ ∉ J → w₁ = 0) ∧ (p₂ ∉ J → w₂ = 0) ∧
          z = w₀ • p₀ + w₁ • p₁ + w₂ • p₂} := by
    intro p₀ p₁ p₂ J hJ
    let CJ : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      (p₀ ∉ J → w₀ = 0) ∧ (p₁ ∉ J → w₁ = 0) ∧ (p₂ ∉ J → w₂ = 0) ∧
      z = w₀ • p₀ + w₁ • p₁ + w₂ • p₂}
    refine Set.Subset.antisymm ?_ ?_
    · refine convexHull_min ?_ ?_
      · intro v hv
        rcases hJ hv with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
            fun hnot => absurd hv hnot, fun _ => rfl, fun _ => rfl, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
            fun _ => rfl, fun hnot => absurd hv hnot, fun _ => rfl, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
            fun _ => rfl, fun _ => rfl, fun hnot => absurd hv hnot, by simp⟩
      · rintro y₁ ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, hu0J, hu1J, hu2J, rfl⟩
          y₂ ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, hv0J, hv1J, hv2J, rfl⟩ α β hα hβ hαβ
        refine ⟨α * u₀ + β * v₀, α * u₁ + β * v₁, α * u₂ + β * v₂,
          add_nonneg (mul_nonneg hα hu₀) (mul_nonneg hβ hv₀),
          add_nonneg (mul_nonneg hα hu₁) (mul_nonneg hβ hv₁),
          add_nonneg (mul_nonneg hα hu₂) (mul_nonneg hβ hv₂),
          by linear_combination α * husum + β * hvsum + hαβ,
          fun h0 => by rw [hu0J h0, hv0J h0]; ring,
          fun h1 => by rw [hu1J h1, hv1J h1]; ring,
          fun h2 => by rw [hu2J h2, hv2J h2]; ring,
          by module⟩
    · rintro z ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, hw0J, hw1J, hw2J, rfl⟩
      refine convexHull_mono Set.inter_subset_right
        (hMemHullSub p₀ p₁ p₂ J w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum ?_ ?_ ?_)
      · intro hp; by_contra hn; exact hp.ne' (hw0J hn)
      · intro hp; by_contra hn; exact hp.ne' (hw1J hn)
      · intro hp; by_contra hn; exact hp.ne' (hw2J hn)

  have hSubRestrict : ∀ (t : AnnTri3), ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      ∀ (J : Set R3), J ⊆ ({t.1, t.2.1, t.2.2} : Set R3) →
      ∀ (τ : AnnTri3), annTriSet τ ⊆ annTriSet t →
      annTriSet τ ∩ convexHull ℝ J =
        convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ convexHull ℝ J) := by
    rintro ⟨p₀, p₁, p₂⟩ hNC J hJ ⟨q₀, q₁, q₂⟩ hτ_sub
    refine Set.Subset.antisymm ?_
      (convexHull_min
        (fun z hz => ⟨subset_convexHull ℝ _ hz.1, hz.2⟩)
        ((convex_convexHull ℝ _).inter (convex_convexHull ℝ J)))
    rintro x ⟨hxτ, hxJ⟩
    obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩ := (hTriBary q₀ q₁ q₂ x).mp hxτ
    obtain ⟨w00, w01, w02, hw00, hw01, hw02, hw0sum, hq₀_eq⟩ :=
      (hTriBary p₀ p₁ p₂ q₀).mp (hτ_sub (subset_convexHull ℝ _ (by simp)))
    obtain ⟨w10, w11, w12, hw10, hw11, hw12, hw1sum, hq₁_eq⟩ :=
      (hTriBary p₀ p₁ p₂ q₁).mp (hτ_sub (subset_convexHull ℝ _ (by simp)))
    obtain ⟨w20, w21, w22, hw20, hw21, hw22, hw2sum, hq₂_eq⟩ :=
      (hTriBary p₀ p₁ p₂ q₂).mp (hτ_sub (subset_convexHull ℝ _ (by simp)))
    have hxJ' := hxJ
    rw [hHullSubTri J hJ] at hxJ'
    obtain ⟨u₀, u₁, u₂, _, _, _, husum, hu0J, hu1J, hu2J, hx_u⟩ := hxJ'
    have hx_comb : β₀ • q₀ + β₁ • q₁ + β₂ • q₂ =
        (β₀ * w00 + β₁ * w10 + β₂ * w20) • p₀ +
        (β₀ * w01 + β₁ * w11 + β₂ * w21) • p₁ +
        (β₀ * w02 + β₁ * w12 + β₂ * w22) • p₂ := by
      rw [hq₀_eq, hq₁_eq, hq₂_eq]; module
    have hEq_u : (β₀ * w00 + β₁ * w10 + β₂ * w20) • p₀ +
        (β₀ * w01 + β₁ * w11 + β₂ * w21) • p₁ +
        (β₀ * w02 + β₁ * w12 + β₂ * w22) • p₂ = u₀ • p₀ + u₁ • p₁ + u₂ • p₂ :=
      hx_comb.symm.trans hx_u
    obtain ⟨heq0, heq1, heq2⟩ := (hBaryUniq hNC).2 _ _ _ u₀ u₁ u₂
      (by linear_combination β₀ * hw0sum + β₁ * hw1sum + β₂ * hw2sum + hβsum)
      husum hEq_u
    refine hMemHullSub q₀ q₁ q₂ (convexHull ℝ J) β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβsum ?_ ?_ ?_
    · intro h0_pos
      rw [hHullSubTri J hJ]
      refine ⟨w00, w01, w02, hw00, hw01, hw02, hw0sum, ?_, ?_, ?_, hq₀_eq⟩
      · intro hp; have hu := hu0J hp; nlinarith [mul_nonneg hβ₁ hw10, mul_nonneg hβ₂ hw20]
      · intro hp; have hu := hu1J hp; nlinarith [mul_nonneg hβ₁ hw11, mul_nonneg hβ₂ hw21]
      · intro hp; have hu := hu2J hp; nlinarith [mul_nonneg hβ₁ hw12, mul_nonneg hβ₂ hw22]
    · intro h1_pos
      rw [hHullSubTri J hJ]
      refine ⟨w10, w11, w12, hw10, hw11, hw12, hw1sum, ?_, ?_, ?_, hq₁_eq⟩
      · intro hp; have hu := hu0J hp; nlinarith [mul_nonneg hβ₀ hw00, mul_nonneg hβ₂ hw20]
      · intro hp; have hu := hu1J hp; nlinarith [mul_nonneg hβ₀ hw01, mul_nonneg hβ₂ hw21]
      · intro hp; have hu := hu2J hp; nlinarith [mul_nonneg hβ₀ hw02, mul_nonneg hβ₂ hw22]
    · intro h2_pos
      rw [hHullSubTri J hJ]
      refine ⟨w20, w21, w22, hw20, hw21, hw22, hw2sum, ?_, ?_, ?_, hq₂_eq⟩
      · intro hp; have hu := hu0J hp; nlinarith [mul_nonneg hβ₀ hw00, mul_nonneg hβ₁ hw10]
      · intro hp; have hu := hu1J hp; nlinarith [mul_nonneg hβ₀ hw01, mul_nonneg hβ₁ hw11]
      · intro hp; have hu := hu2J hp; nlinarith [mul_nonneg hβ₀ hw02, mul_nonneg hβ₁ hw12]

  have hVertMemSurf : ∀ {t : AnnTri3}, t ∈ S → ∀ {z : R3}, z ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      z ∈ annSurfVerts S := by
    intro t ht z hz
    unfold annSurfVerts
    let _ : DecidableEq R3 := Classical.decEq R3
    rw [List.mem_dedup, List.mem_flatMap]
    refine ⟨t, ht, ?_⟩
    rcases hz with rfl | rfl | rfl <;> simp

  have hParentDirDisj : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ S → t₂ ∈ S → t₁ ≠ t₂ →
      ∀ {e : R3 × R3}, e ∈ [(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)] →
      e ∉ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] := by
    intro t₁ t₂ ht₁ ht₂ hne e he₁ he₂
    let f : AnnTri3 → List (R3 × R3) := fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
    have hPair : S.Pairwise (Function.onFun List.Disjoint f) :=
      (List.nodup_flatMap.mp hDirNodupS).2
    have _ : Std.Symm (Function.onFun List.Disjoint f) := ⟨fun _ _ hd => hd.symm⟩
    exact List.disjoint_left.mp (hPair.forall ht₁ ht₂ hne) he₁ he₂

  have hNoPillows : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ S → t₂ ∈ S →
      ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} → t₁ = t₂ := by
    rintro ⟨a, b₀, c⟩ ⟨d, e, g⟩ ht₁ ht₂ hSetEq
    by_contra hne
    obtain ⟨⟨hab, hbc, hca⟩, _⟩ := hBaryUniq (hNCS (a, b₀, c) ht₁)
    obtain ⟨⟨hde, heg, hgd⟩, _⟩ := hBaryUniq (hNCS (d, e, g) ht₂)
    have hd_mem : d ∈ ({a, b₀, c} : Set R3) := by rw [hSetEq]; simp
    have he_mem : e ∈ ({a, b₀, c} : Set R3) := by rw [hSetEq]; simp
    have hg_mem : g ∈ ({a, b₀, c} : Set R3) := by rw [hSetEq]; simp
    have hOddContra : ((d = a ∧ e = c ∧ g = b₀) ∨ (d = c ∧ e = b₀ ∧ g = a) ∨
        (d = b₀ ∧ e = a ∧ g = c)) → False := by
      intro hOdd
      have ha_vert : a ∈ annSurfVerts S := hVertMemSurf ht₁ (by simp)
      have hbc_arr : (b₀, c) ∈ annLinkArrows S a := by
        unfold annLinkArrows
        rw [List.mem_filterMap]
        refine ⟨(a, b₀, c), ht₁, ?_⟩
        rw [dec_true rfl]
        simp only [↓reduceIte]
      have hcb_arr : (c, b₀) ∈ annLinkArrows S a := by
        unfold annLinkArrows
        rw [List.mem_filterMap]
        refine ⟨(d, e, g), ht₂, ?_⟩
        rcases hOdd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rw [dec_true rfl]; simp only [↓reduceIte]
        · rw [dec_false hca.symm, dec_false hab, dec_true rfl]
          simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [dec_false hab, dec_true rfl]
          simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨us, hus_nodup, _, hFan⟩ := hFansS a ha_vert
      rcases hFan with ⟨hk3, hPerm⟩ | ⟨hk2, hPerm⟩
      · have hbc_in := (hPerm.mem_iff.mp hbc_arr)
        have hcb_in := (hPerm.mem_iff.mp hcb_arr)
        rw [List.mem_map] at hbc_in hcb_in
        rcases hbc_in with ⟨i, _, hi_eq⟩
        rcases hcb_in with ⟨j, _, hj_eq⟩
        rcases Prod.mk.inj hi_eq with ⟨hib, hic⟩
        rcases Prod.mk.inj hj_eq with ⟨hjc, hjb⟩
        have hj_idx : j.val = (i.val + 1) % us.length :=
          (hus_nodup.getElem_inj_iff).mp (hjc.trans hic.symm)
        have hi_idx : i.val = (j.val + 1) % us.length :=
          (hus_nodup.getElem_inj_iff).mp (hib.trans hjb.symm)
        have hi_lt : i.val < us.length := i.isLt
        have hj_lt : j.val < us.length := j.isLt
        by_cases hi1 : i.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hi1] at hj_idx
          by_cases hj1 : j.val + 1 < us.length
          · rw [Nat.mod_eq_of_lt hj1] at hi_idx
            omega
          · have hjk : j.val + 1 = us.length := by omega
            rw [hjk, Nat.mod_self] at hi_idx
            omega
        · have hik : i.val + 1 = us.length := by omega
          rw [hik, Nat.mod_self] at hj_idx
          have hj1 : j.val + 1 < us.length := by omega
          rw [Nat.mod_eq_of_lt hj1] at hi_idx
          omega
      · have hbc_in := (hPerm.mem_iff.mp hbc_arr)
        have hcb_in := (hPerm.mem_iff.mp hcb_arr)
        rw [List.mem_map] at hbc_in hcb_in
        rcases hbc_in with ⟨i, _, hi_eq⟩
        rcases hcb_in with ⟨j, _, hj_eq⟩
        rcases Prod.mk.inj hi_eq with ⟨hib, hic⟩
        rcases Prod.mk.inj hj_eq with ⟨hjc, hjb⟩
        have hj_idx : j.val = i.val + 1 :=
          (hus_nodup.getElem_inj_iff).mp (hjc.trans hic.symm)
        have hi_idx : i.val = j.val + 1 :=
          (hus_nodup.getElem_inj_iff).mp (hib.trans hjb.symm)
        omega
    rcases hd_mem with rfl | rfl | rfl <;>
      rcases he_mem with rfl | rfl | rfl <;>
      rcases hg_mem with rfl | rfl | rfl
    all_goals
      try (exact hde rfl)
      try (exact heg rfl)
      try (exact hgd rfl)
    · exact hne rfl
    · exact hOddContra (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact hOddContra (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · exact hParentDirDisj ht₁ ht₂ hne (List.Mem.head _) (by simp)
    · exact hParentDirDisj ht₁ ht₂ hne (List.Mem.head _) (by simp)
    · exact hOddContra (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

  have hSubThreeEq : ∀ {a b₀ c : R3} {V₂ : Set R3} {p q r : R3},
      a ≠ b₀ → b₀ ≠ c → c ≠ a → V₂ = ({p, q, r} : Set R3) →
      a ∈ V₂ → b₀ ∈ V₂ → c ∈ V₂ → ({a, b₀, c} : Set R3) = V₂ := by
    intro a b₀ c V₂ p q r hab hbc hca rfl ha hb hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with hap | haq | har <;>
      rcases hb with hbp | hbq | hbr <;>
      rcases hc with hcp | hcq | hcr
    all_goals
      try (exfalso; exact hab (hap.trans hbp.symm))
      try (exfalso; exact hab (haq.trans hbq.symm))
      try (exfalso; exact hab (har.trans hbr.symm))
      try (exfalso; exact hca (hcp.trans hap.symm))
      try (exfalso; exact hca (hcq.trans haq.symm))
      try (exfalso; exact hca (hcr.trans har.symm))
      try (exfalso; exact hbc (hbp.trans hcp.symm))
      try (exfalso; exact hbc (hbq.trans hcq.symm))
      try (exfalso; exact hbc (hbr.trans hcr.symm))
      try (rw [hap, hbq, hcr])
      try (rw [hap, hbr, hcq]; ext z; simp; tauto)
      try (rw [haq, hbp, hcr]; ext z; simp; tauto)
      try (rw [haq, hbr, hcp]; ext z; simp; tauto)
      try (rw [har, hbp, hcq]; ext z; simp; tauto)
      try (rw [har, hbq, hcp]; ext z; simp; tauto)

  have hTrichot : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ S → t₂ ∈ S → t₁ ≠ t₂ →
      let J := ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)
      J = ∅ ∨ (∃ v : R3, J = {v}) ∨ (∃ p q : R3, p ≠ q ∧ J = {p, q}) := by
    rintro ⟨a, b₀, c⟩ t₂ ht₁ ht₂ hne
    obtain ⟨⟨hab, hbc, hca⟩, _⟩ := hBaryUniq (hNCS (a, b₀, c) ht₁)
    let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
    change ({a, b₀, c} : Set R3) ∩ V₂ = ∅ ∨
      (∃ v : R3, ({a, b₀, c} : Set R3) ∩ V₂ = {v}) ∨
      (∃ p q : R3, p ≠ q ∧ ({a, b₀, c} : Set R3) ∩ V₂ = {p, q})
    by_cases ha : a ∈ V₂ <;> by_cases hb : b₀ ∈ V₂ <;> by_cases hc : c ∈ V₂
    · exfalso
      exact hne (hNoPillows ht₁ ht₂ (hSubThreeEq hab hbc hca rfl ha hb hc))
    · right; right; refine ⟨a, b₀, hab, ?_⟩
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hz hc
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr (Or.inl rfl), hb⟩
    · right; right; refine ⟨a, c, hca.symm, ?_⟩
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩
        · exact Or.inl rfl
        · exact absurd hz hb
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr (Or.inr rfl), hc⟩
    · right; left; refine ⟨a, ?_⟩
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩
        · rfl
        · exact absurd hz hb
        · exact absurd hz hc
      · rintro rfl; exact ⟨Or.inl rfl, ha⟩
    · right; right; refine ⟨b₀, c, hbc, ?_⟩
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩
        · exact absurd hz ha
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hb⟩
        · exact ⟨Or.inr (Or.inr rfl), hc⟩
    · right; left; refine ⟨b₀, ?_⟩
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩
        · exact absurd hz ha
        · rfl
        · exact absurd hz hc
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hb⟩
    · right; left; refine ⟨c, ?_⟩
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hz⟩
        · exact absurd hz ha
        · exact absurd hz hb
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hc⟩
    · left
      ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl | rfl, hz⟩
      · exact ha hz
      · exact hb hz
      · exact hc hz

  have hOpenIntRig : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ S → t₂ ∈ S →
      ∀ (α₀ α₁ α₂ : ℝ), 0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 →
      (α₀ • t₁.1 + α₁ • t₁.2.1 + α₂ • t₁.2.2) ∈ annTriSet t₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hz₂
    let z := α₀ • t₁.1 + α₁ • t₁.2.1 + α₂ • t₁.2.2
    have hz₁ : z ∈ annTriSet t₁ :=
      (hTriBary t₁.1 t₁.2.1 t₁.2.2 z).mpr ⟨α₀, α₁, α₂, hα₀.le, hα₁.le, hα₂.le, hsum, rfl⟩
    let J := ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)
    have hzJ : z ∈ convexHull ℝ J := by
      rw [← hInterS t₁ ht₁ t₂ ht₂]
      exact ⟨hz₁, hz₂⟩
    rw [hHullSubTri J Set.inter_subset_left] at hzJ
    obtain ⟨u₀, u₁, u₂, _, _, _, husum, hu0J, hu1J, hu2J, hz_u⟩ := hzJ
    obtain ⟨⟨hab, hbc, hca⟩, hUniq⟩ := hBaryUniq (hNCS t₁ ht₁)
    obtain ⟨heq0, heq1, heq2⟩ := hUniq α₀ α₁ α₂ u₀ u₁ u₂ hsum husum hz_u
    have h0_in : t₁.1 ∈ J := by by_contra hn; linarith [hu0J hn]
    have h1_in : t₁.2.1 ∈ J := by by_contra hn; linarith [hu1J hn]
    have h2_in : t₁.2.2 ∈ J := by by_contra hn; linarith [hu2J hn]
    exact hNoPillows ht₁ ht₂ (hSubThreeEq hab hbc hca rfl h0_in.2 h1_in.2 h2_in.2)

  have hIndVert : ∀ {p₀ p₁ p₂ u : R3} (r : ℝ),
      p₀ ≠ p₁ → p₁ ≠ p₂ → p₂ ≠ p₀ → u ∈ ({p₀, p₁, p₂} : Set R3) →
      let _ : DecidableEq R3 := Classical.decEq R3
      ((if p₀ = u then r else 0) + (if p₁ = u then r else 0) + (if p₂ = u then r else 0) = r) ∧
      ((if p₀ = u then r else 0) • p₀ + (if p₁ = u then r else 0) • p₁ +
        (if p₂ = u then r else 0) • p₂ = r • u) := by
    intro p₀ p₁ p₂ u r h01 h12 h20 hu
    let _ : DecidableEq R3 := Classical.decEq R3
    rcases hu with rfl | rfl | rfl
    · simp [h01.symm, h20]
    · simp [h01, h12.symm]
    · simp [h20.symm, h12]

  have hOpenEdgeInTri : ∀ {t t' : AnnTri3}, t ∈ S → t' ∈ S →
      ∀ {u v : R3}, u ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      v ∈ ({t.1, t.2.1, t.2.2} : Set R3) → u ≠ v →
      ∀ {x : R3}, x ∈ openSegment ℝ u v → x ∈ annTriSet t' →
      u ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) ∧ v ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
    rintro ⟨p₀, p₁, p₂⟩ t' ht ht' u v hu hv huv x hx_open hx_t'
    let _ : DecidableEq R3 := Classical.decEq R3
    obtain ⟨⟨h01, h12, h20⟩, hUniq⟩ := hBaryUniq (hNCS (p₀, p₁, p₂) ht)
    rw [openSegment_eq_image₂ ℝ u v] at hx_open
    rcases hx_open with ⟨⟨a, c⟩, ⟨ha, hc, hac⟩, rfl⟩
    let w₀ : ℝ := (if p₀ = u then a else 0) + (if p₀ = v then c else 0)
    let w₁ : ℝ := (if p₁ = u then a else 0) + (if p₁ = v then c else 0)
    let w₂ : ℝ := (if p₂ = u then a else 0) + (if p₂ = v then c else 0)
    obtain ⟨hsu, hvu⟩ := hIndVert a h01 h12 h20 hu
    obtain ⟨hsv, hvv⟩ := hIndVert c h01 h12 h20 hv
    have hw_sum : w₀ + w₁ + w₂ = 1 := by
      dsimp only [w₀, w₁, w₂]; linarith
    have hw_comb : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = a • u + c • v := by
      dsimp only [w₀, w₁, w₂]
      calc ((if p₀ = u then a else 0) + (if p₀ = v then c else 0)) • p₀ +
            ((if p₁ = u then a else 0) + (if p₁ = v then c else 0)) • p₁ +
            ((if p₂ = u then a else 0) + (if p₂ = v then c else 0)) • p₂
          = ((if p₀ = u then a else 0) • p₀ + (if p₁ = u then a else 0) • p₁ +
              (if p₂ = u then a else 0) • p₂) +
            ((if p₀ = v then c else 0) • p₀ + (if p₁ = v then c else 0) • p₁ +
              (if p₂ = v then c else 0) • p₂) := by module
        _ = a • u + c • v := by rw [hvu, hvv]
    have hx_t : a • u + c • v ∈ annTriSet (p₀, p₁, p₂) := by
      rw [hTriBary]
      refine ⟨w₀, w₁, w₂, ?_, ?_, ?_, hw_sum, hw_comb.symm⟩
      · dsimp [w₀]; split_ifs <;> linarith
      · dsimp [w₁]; split_ifs <;> linarith
      · dsimp [w₂]; split_ifs <;> linarith
    let J := ({p₀, p₁, p₂} : Set R3) ∩ ({t'.1, t'.2.1, t'.2.2} : Set R3)
    have hxJ : a • u + c • v ∈ convexHull ℝ J := by
      rw [← hInterS (p₀, p₁, p₂) ht t' ht']
      exact ⟨hx_t, hx_t'⟩
    rw [hHullSubTri J Set.inter_subset_left] at hxJ
    obtain ⟨u₀, u₁, u₂, _, _, _, husum, hu0J, hu1J, hu2J, hx_u⟩ := hxJ
    obtain ⟨heq0, heq1, heq2⟩ := hUniq w₀ w₁ w₂ u₀ u₁ u₂ hw_sum husum (hw_comb.trans hx_u)
    have hu_in_J : u ∈ J := by
      rcases hu with rfl | rfl | rfl
      · by_contra hn; have := hu0J hn; dsimp [w₀] at heq0; simp [huv] at heq0; linarith
      · by_contra hn; have := hu1J hn; dsimp [w₁] at heq1; simp [huv] at heq1; linarith
      · by_contra hn; have := hu2J hn; dsimp [w₂] at heq2; simp [huv] at heq2; linarith
    have hv_in_J : v ∈ J := by
      rcases hv with rfl | rfl | rfl
      · by_contra hn; have := hu0J hn; dsimp [w₀] at heq0; simp [huv.symm] at heq0; linarith
      · by_contra hn; have := hu1J hn; dsimp [w₁] at heq1; simp [huv.symm] at heq1; linarith
      · by_contra hn; have := hu2J hn; dsimp [w₂] at heq2; simp [huv.symm] at heq2; linarith
    exact ⟨hu_in_J.2, hv_in_J.2⟩

  have hOpenNotVert : ∀ {t : AnnTri3}, t ∈ S →
      ∀ {u v : R3}, u ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      v ∈ ({t.1, t.2.1, t.2.2} : Set R3) → u ≠ v →
      ∀ {x : R3}, x ∈ openSegment ℝ u v → x ∉ annSurfVerts S := by
    intro t ht u v hu hv huv x hx_open hx_vert
    let _ : DecidableEq R3 := Classical.decEq R3
    unfold annSurfVerts at hx_vert
    rw [List.mem_dedup, List.mem_flatMap] at hx_vert
    rcases hx_vert with ⟨⟨p₀, p₁, p₂⟩, ht', hx_list⟩
    have hx_set : x ∈ ({p₀, p₁, p₂} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_list
      exact hx_list
    have hx_tri' : x ∈ annTriSet (p₀, p₁, p₂) := subset_convexHull ℝ _ hx_set
    obtain ⟨hu', hv'⟩ := hOpenEdgeInTri ht ht' hu hv huv hx_open hx_tri'
    obtain ⟨⟨h01, h12, h20⟩, hUniq⟩ := hBaryUniq (hNCS (p₀, p₁, p₂) ht')
    rw [openSegment_eq_image₂ ℝ u v] at hx_open
    rcases hx_open with ⟨⟨a, c⟩, ⟨ha, hc, hac⟩, hxeq⟩
    let w₀ : ℝ := (if p₀ = u then a else 0) + (if p₀ = v then c else 0)
    let w₁ : ℝ := (if p₁ = u then a else 0) + (if p₁ = v then c else 0)
    let w₂ : ℝ := (if p₂ = u then a else 0) + (if p₂ = v then c else 0)
    obtain ⟨hsu, hvu⟩ := hIndVert a h01 h12 h20 hu'
    obtain ⟨hsv, hvv⟩ := hIndVert c h01 h12 h20 hv'
    have hw_sum : w₀ + w₁ + w₂ = 1 := by dsimp only [w₀, w₁, w₂]; linarith
    have hw_comb : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = x := by
      rw [← hxeq]
      dsimp only [w₀, w₁, w₂]
      calc ((if p₀ = u then a else 0) + (if p₀ = v then c else 0)) • p₀ +
            ((if p₁ = u then a else 0) + (if p₁ = v then c else 0)) • p₁ +
            ((if p₂ = u then a else 0) + (if p₂ = v then c else 0)) • p₂
          = ((if p₀ = u then a else 0) • p₀ + (if p₁ = u then a else 0) • p₁ +
              (if p₂ = u then a else 0) • p₂) +
            ((if p₀ = v then c else 0) • p₀ + (if p₁ = v then c else 0) • p₁ +
              (if p₂ = v then c else 0) • p₂) := by module
        _ = a • u + c • v := by rw [hvu, hvv]
    let b₀ : ℝ := if p₀ = x then 1 else 0
    let b₁ : ℝ := if p₁ = x then 1 else 0
    let b₂ : ℝ := if p₂ = x then 1 else 0
    obtain ⟨hsx, hvx⟩ := hIndVert (1 : ℝ) h01 h12 h20 hx_set
    have hb_sum : b₀ + b₁ + b₂ = 1 := hsx
    have hb_comb : b₀ • p₀ + b₁ • p₁ + b₂ • p₂ = x := by
      dsimp only [b₀, b₁, b₂]
      rw [hvx, one_smul]
    obtain ⟨heq0, heq1, heq2⟩ :=
      hUniq w₀ w₁ w₂ b₀ b₁ b₂ hw_sum hb_sum (hw_comb.trans hb_comb.symm)
    by_cases hux : u = x
    · have hvx_ne : v ≠ x := fun hvx => huv (hux.trans hvx.symm)
      rcases hv' with rfl | rfl | rfl
      · dsimp [w₀, b₀] at heq0; simp [huv.symm, hvx_ne] at heq0; linarith
      · dsimp [w₁, b₁] at heq1; simp [huv.symm, hvx_ne] at heq1; linarith
      · dsimp [w₂, b₂] at heq2; simp [huv.symm, hvx_ne] at heq2; linarith
    · rcases hu' with rfl | rfl | rfl
      · dsimp [w₀, b₀] at heq0; simp [huv, hux] at heq0; linarith
      · dsimp [w₁, b₁] at heq1; simp [huv, hux] at heq1; linarith
      · dsimp [w₂, b₂] at heq2; simp [huv, hux] at heq2; linarith

  have hOpenPairInj : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ S → t₂ ∈ S →
      ∀ {u₁ v₁ u₂ v₂ : R3},
      u₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) → v₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      u₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) → v₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
      u₁ ≠ v₁ → u₂ ≠ v₂ →
      ∀ {x : R3}, x ∈ openSegment ℝ u₁ v₁ → x ∈ openSegment ℝ u₂ v₂ →
      ({u₁, v₁} : Set R3) = {u₂, v₂} := by
    rintro t₁ ⟨p₀, p₁, p₂⟩ ht₁ ht₂ u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ huv₁ huv₂ x hx₁ hx₂
    let _ : DecidableEq R3 := Classical.decEq R3
    have hSub₂_uv : ({u₂, v₂} : Set R3) ⊆ {p₀, p₁, p₂} := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    have hx_tri₂ : x ∈ annTriSet (p₀, p₁, p₂) :=
      convexHull_mono hSub₂_uv
        (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ u₂ v₂ hx₂)
    obtain ⟨hu₁', hv₁'⟩ := hOpenEdgeInTri ht₁ ht₂ hu₁ hv₁ huv₁ hx₁ hx_tri₂
    obtain ⟨⟨h01, h12, h20⟩, hUniq⟩ := hBaryUniq (hNCS (p₀, p₁, p₂) ht₂)
    rw [openSegment_eq_image₂ ℝ u₁ v₁] at hx₁
    rw [openSegment_eq_image₂ ℝ u₂ v₂] at hx₂
    rcases hx₁ with ⟨⟨a₁, c₁⟩, ⟨ha₁, hc₁, hac₁⟩, hxeq₁⟩
    rcases hx₂ with ⟨⟨a₂, c₂⟩, ⟨ha₂, hc₂, hac₂⟩, hxeq₂⟩
    let w₀ : ℝ := (if p₀ = u₁ then a₁ else 0) + (if p₀ = v₁ then c₁ else 0)
    let w₁ : ℝ := (if p₁ = u₁ then a₁ else 0) + (if p₁ = v₁ then c₁ else 0)
    let w₂ : ℝ := (if p₂ = u₁ then a₁ else 0) + (if p₂ = v₁ then c₁ else 0)
    let z₀ : ℝ := (if p₀ = u₂ then a₂ else 0) + (if p₀ = v₂ then c₂ else 0)
    let z₁ : ℝ := (if p₁ = u₂ then a₂ else 0) + (if p₁ = v₂ then c₂ else 0)
    let z₂ : ℝ := (if p₂ = u₂ then a₂ else 0) + (if p₂ = v₂ then c₂ else 0)
    obtain ⟨hsu₁, hvu₁⟩ := hIndVert a₁ h01 h12 h20 hu₁'
    obtain ⟨hsv₁, hvv₁⟩ := hIndVert c₁ h01 h12 h20 hv₁'
    obtain ⟨hsu₂, hvu₂⟩ := hIndVert a₂ h01 h12 h20 hu₂
    obtain ⟨hsv₂, hvv₂⟩ := hIndVert c₂ h01 h12 h20 hv₂
    have hw_comb : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = x := by
      rw [← hxeq₁]; dsimp only [w₀, w₁, w₂]
      calc ((if p₀ = u₁ then a₁ else 0) + (if p₀ = v₁ then c₁ else 0)) • p₀ +
            ((if p₁ = u₁ then a₁ else 0) + (if p₁ = v₁ then c₁ else 0)) • p₁ +
            ((if p₂ = u₁ then a₁ else 0) + (if p₂ = v₁ then c₁ else 0)) • p₂
          = ((if p₀ = u₁ then a₁ else 0) • p₀ + (if p₁ = u₁ then a₁ else 0) • p₁ +
              (if p₂ = u₁ then a₁ else 0) • p₂) +
            ((if p₀ = v₁ then c₁ else 0) • p₀ + (if p₁ = v₁ then c₁ else 0) • p₁ +
              (if p₂ = v₁ then c₁ else 0) • p₂) := by module
        _ = a₁ • u₁ + c₁ • v₁ := by rw [hvu₁, hvv₁]
    have hz_comb : z₀ • p₀ + z₁ • p₁ + z₂ • p₂ = x := by
      rw [← hxeq₂]; dsimp only [z₀, z₁, z₂]
      calc ((if p₀ = u₂ then a₂ else 0) + (if p₀ = v₂ then c₂ else 0)) • p₀ +
            ((if p₁ = u₂ then a₂ else 0) + (if p₁ = v₂ then c₂ else 0)) • p₁ +
            ((if p₂ = u₂ then a₂ else 0) + (if p₂ = v₂ then c₂ else 0)) • p₂
          = ((if p₀ = u₂ then a₂ else 0) • p₀ + (if p₁ = u₂ then a₂ else 0) • p₁ +
              (if p₂ = u₂ then a₂ else 0) • p₂) +
            ((if p₀ = v₂ then c₂ else 0) • p₀ + (if p₁ = v₂ then c₂ else 0) • p₁ +
              (if p₂ = v₂ then c₂ else 0) • p₂) := by module
        _ = a₂ • u₂ + c₂ • v₂ := by rw [hvu₂, hvv₂]
    obtain ⟨heq0, heq1, heq2⟩ := hUniq w₀ w₁ w₂ z₀ z₁ z₂
      (by dsimp [w₀, w₁, w₂]; linarith)
      (by dsimp [z₀, z₁, z₂]; linarith)
      (hw_comb.trans hz_comb.symm)
    have hPosW : ∀ {p : R3},
        0 < (if p = u₁ then a₁ else 0) + (if p = v₁ then c₁ else 0) ↔ p ∈ ({u₁, v₁} : Set R3) := by
      intro p
      by_cases hp₁ : p = u₁
      · subst hp₁; simp [huv₁]; linarith
      · by_cases hp₂ : p = v₁
        · subst hp₂; simp [hp₁]; linarith
        · simp [hp₁, hp₂]
    have hPosZ : ∀ {p : R3},
        0 < (if p = u₂ then a₂ else 0) + (if p = v₂ then c₂ else 0) ↔ p ∈ ({u₂, v₂} : Set R3) := by
      intro p
      by_cases hp₁ : p = u₂
      · subst hp₁; simp [huv₂]; linarith
      · by_cases hp₂ : p = v₂
        · subst hp₂; simp [hp₁]; linarith
        · simp [hp₁, hp₂]
    dsimp only [w₀, w₁, w₂, z₀, z₁, z₂] at heq0 heq1 heq2
    ext q
    constructor
    · intro hq
      have hq_tri : q ∈ ({p₀, p₁, p₂} : Set R3) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl <;> assumption
      rcases hq_tri with rfl | rfl | rfl
      · have hw_p := hPosW.mpr hq; rw [heq0] at hw_p; exact hPosZ.mp hw_p
      · have hw_p := hPosW.mpr hq; rw [heq1] at hw_p; exact hPosZ.mp hw_p
      · have hw_p := hPosW.mpr hq; rw [heq2] at hw_p; exact hPosZ.mp hw_p
    · intro hq
      have hq_tri : q ∈ ({p₀, p₁, p₂} : Set R3) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl <;> assumption
      rcases hq_tri with rfl | rfl | rfl
      · have hz_p := hPosZ.mpr hq; rw [← heq0] at hz_p; exact hPosW.mp hz_p
      · have hz_p := hPosZ.mpr hq; rw [← heq1] at hz_p; exact hPosW.mp hz_p
      · have hz_p := hPosZ.mpr hq; rw [← heq2] at hz_p; exact hPosW.mp hz_p

  
  
  
  let LocalCutSpec : R3 → R3 → R3 → List AnnTri3 → Prop := fun A B C L =>
    (annDirEdges L).Nodup ∧
    (∀ τ ∈ L,
      annTriSet τ ⊆ annTriSet (A, B, C) ∧
      ((∀ y ∈ annTriSet τ, inner ℝ w y ≤ b) ∨ (∀ y ∈ annTriSet τ, b ≤ inner ℝ w y)) ∧
      (∀ z ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3),
        z ∈ ({A, B, C} : Set R3) ∨
        ∃ u ∈ ({A, B, C} : Set R3), ∃ v ∈ ({A, B, C} : Set R3),
          h u * h v < 0 ∧ z = edgeRoot w b u v)) ∧
    (∀ τ₁ ∈ L, ∀ τ₂ ∈ L,
      annTriSet τ₁ ∩ annTriSet τ₂ =
        convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3))) ∧
    (∀ e' ∈ annDirEdges L,
      (∃ e ∈ [(A, B), (B, C), (C, A)],
        (¬ (h e.1 * h e.2 < 0) ∧ e' = e) ∨
        (h e.1 * h e.2 < 0 ∧ (e' = (e.1, edgeRoot w b e.1 e.2) ∨ e' = (edgeRoot w b e.1 e.2, e.2)))) ∨
      (∃ α₀ α₁ α₂ : ℝ, 0 < α₀ ∧ 0 < α₁ ∧ 0 < α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        (1 / 2 : ℝ) • (e'.1 + e'.2) = α₀ • A + α₁ • B + α₂ • C))

  have hLocalCutShift : ∀ {A B C : R3} {L : List AnnTri3},
      LocalCutSpec B C A L → LocalCutSpec A B C L := by
    intro A B C L ⟨hNodupL, hTrisL, hInterL, hEdgesL⟩
    have hSetEq : ({B, C, A} : Set R3) = {A, B, C} := by ext z; simp; tauto
    have hTriSetEq : annTriSet (B, C, A) = annTriSet (A, B, C) := by
      unfold annTriSet; rw [hSetEq]
    refine ⟨hNodupL, ?_, hInterL, ?_⟩
    · intro τ hτ
      obtain ⟨hSub, hSign, hVert⟩ := hTrisL τ hτ
      rw [hTriSetEq] at hSub
      refine ⟨hSub, hSign, ?_⟩
      intro z hz
      rcases hVert z hz with hz_in | ⟨u, hu, v, hv, huv, rfl⟩
      · rw [hSetEq] at hz_in; exact Or.inl hz_in
      · rw [hSetEq] at hu hv; exact Or.inr ⟨u, hu, v, hv, huv, rfl⟩
    · intro e' he'
      rcases hEdgesL e' he' with ⟨e, he, hPerim⟩ | ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hMid⟩
      · refine Or.inl ⟨e, ?_, hPerim⟩
        rcases List.mem_cons.mp he with rfl | he
        · simp
        · rcases List.mem_cons.mp he with rfl | he
          · simp
          · simp at he; subst he; simp
      · exact Or.inr ⟨β₂, β₀, β₁, hβ₂, hβ₀, hβ₁, by linarith, by rw [hMid]; abel⟩

  have hInterRhsSub : ∀ (τ₁ τ₂ : AnnTri3),
      convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) ⊆
        annTriSet τ₁ ∩ annTriSet τ₂ :=
    fun τ₁ τ₂ => convexHull_min
      (fun _ hz => ⟨subset_convexHull ℝ _ hz.1, subset_convexHull ℝ _ hz.2⟩)
      ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))

  have hInterDiag : ∀ (τ : AnnTri3),
      annTriSet τ ∩ annTriSet τ =
        convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ ({τ.1, τ.2.1, τ.2.2} : Set R3)) := by
    intro τ; simp only [Set.inter_self, annTriSet]

  have hInterComm : ∀ {τ₁ τ₂ : AnnTri3},
      annTriSet τ₁ ∩ annTriSet τ₂ =
        convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) →
      annTriSet τ₂ ∩ annTriSet τ₁ =
        convexHull ℝ (({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3)) := by
    intro τ₁ τ₂ hEq
    rw [Set.inter_comm (annTriSet τ₂), hEq,
      Set.inter_comm ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)]

  have hNoCutSpec : ∀ (A B C : R3), ¬ Collinear ℝ ({A, B, C} : Set R3) →
      ((0 ≤ h A ∧ 0 ≤ h B ∧ 0 ≤ h C) ∨ (h A ≤ 0 ∧ h B ≤ 0 ∧ h C ≤ 0)) →
      LocalCutSpec A B C [(A, B, C)] := by
    intro A B C hNC hSame
    obtain ⟨⟨hab, hbc, hca⟩, _⟩ := hBaryUniq hNC
    refine ⟨?_, ?_, ?_, ?_⟩
    · change List.Nodup [(A, B), (B, C), (C, A)]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hab h1
        · exact hab h2.symm
      · simp only [List.mem_singleton, Prod.mk.injEq]
        rintro ⟨h1, _⟩
        exact hbc h1
    · intro τ hτ
      simp only [List.mem_singleton] at hτ; subst hτ
      refine ⟨Set.Subset.rfl, hTriSign A B C hSame.symm, fun z hz => Or.inl hz⟩
    · intro τ₁ hτ₁ τ₂ hτ₂
      simp only [List.mem_singleton] at hτ₁ hτ₂; subst hτ₁; subst hτ₂
      exact hInterDiag (A, B, C)
    · intro e' he'
      change e' ∈ [(A, B), (B, C), (C, A)] at he'
      refine Or.inl ⟨e', he', Or.inl ⟨?_, rfl⟩⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · rcases hSame with ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩
        · exact not_lt_of_ge (mul_nonneg ha hb)
        · exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos ha hb)
      · rcases List.mem_cons.mp he' with rfl | he'
        · rcases hSame with ⟨_, hb, hc⟩ | ⟨_, hb, hc⟩
          · exact not_lt_of_ge (mul_nonneg hb hc)
          · exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hb hc)
        · simp only [List.mem_singleton] at he'; subst he'
          rcases hSame with ⟨ha, _, hc⟩ | ⟨ha, _, hc⟩
          · exact not_lt_of_ge (mul_nonneg hc ha)
          · exact not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hc ha)

  have hOneZeroSpec : ∀ (A B C : R3), ¬ Collinear ℝ ({A, B, C} : Set R3) →
      h A = 0 → h B * h C < 0 →
      LocalCutSpec A B C [(A, B, edgeRoot w b B C), (A, edgeRoot w b B C, C)] := by
    intro A B C hNC hA0 hBC
    let M := edgeRoot w b B C
    obtain ⟨⟨μ, hμ0, hμ1, hM_eq₀⟩, _, hM0⟩ := hEdgeRoot B C hBC
    have hM_eq : M = (1 - μ) • B + μ • C := hM_eq₀
    obtain ⟨⟨hab, hbc, hca⟩, hUniq⟩ := hBaryUniq hNC
    have hM_bary : M = (0 : ℝ) • A + (1 - μ) • B + μ • C := by rw [hM_eq]; module
    have hMA : M ≠ A := by
      intro hEq
      have hRhs : M = (1 : ℝ) • A + (0 : ℝ) • B + (0 : ℝ) • C := by rw [hEq]; simp
      obtain ⟨h0, _, _⟩ := hUniq 0 (1 - μ) μ 1 0 0 (by ring) (by ring) (hM_bary.symm.trans hRhs)
      linarith
    have hMB : M ≠ B := by
      intro hEq
      have hRhs : M = (0 : ℝ) • A + (1 : ℝ) • B + (0 : ℝ) • C := by rw [hEq]; simp
      obtain ⟨_, _, h2⟩ := hUniq 0 (1 - μ) μ 0 1 0 (by ring) (by ring) (hM_bary.symm.trans hRhs)
      linarith
    have hMC : M ≠ C := by
      intro hEq
      have hRhs : M = (0 : ℝ) • A + (0 : ℝ) • B + (1 : ℝ) • C := by rw [hEq]; simp
      obtain ⟨_, h1, _⟩ := hUniq 0 (1 - μ) μ 0 0 1 (by ring) (by ring) (hM_bary.symm.trans hRhs)
      linarith
    have hM_in_ABC : M ∈ annTriSet (A, B, C) :=
      (hTriBary A B C M).mpr ⟨0, 1 - μ, μ, le_rfl, by linarith, hμ0.le, by ring, hM_bary⟩
    have hA_in_ABC : A ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
    have hB_in_ABC : B ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
    have hC_in_ABC : C ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change List.Nodup [(A, B), (B, M), (M, A), (A, M), (M, C), (C, A)]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
        List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hab h1
        · exact hMA h1.symm
        · exact hMB h2.symm
        · exact hMA h1.symm
        · exact hca h1.symm
      · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hMB h1.symm
        · exact hab h1.symm
        · exact hMB h1.symm
        · exact hbc h1
      · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hMA h1
        · exact hca h2.symm
        · exact hMC h1
      · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hMA h1.symm
        · exact hca h1.symm
      · simp only [List.mem_singleton, Prod.mk.injEq]
        rintro ⟨h1, _⟩; exact hMC h1
    · intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · refine ⟨convexHull_min (by rintro z (rfl | rfl | rfl) <;> assumption)
            (convex_convexHull ℝ _),
          hTriSign A B M (by
            rcases le_total (h B) 0 with hb0 | hb0
            · exact Or.inl ⟨by linarith, hb0, by linarith⟩
            · exact Or.inr ⟨by linarith, hb0, by linarith⟩),
          ?_⟩
        rintro z (rfl | rfl | rfl)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨B, by simp, C, by simp, hBC, rfl⟩
      · simp only [List.mem_singleton] at hτ; subst hτ
        refine ⟨convexHull_min (by rintro z (rfl | rfl | rfl) <;> assumption)
            (convex_convexHull ℝ _),
          hTriSign A M C (by
            rcases le_total (h C) 0 with hc0 | hc0
            · exact Or.inl ⟨by linarith, by linarith, hc0⟩
            · exact Or.inr ⟨by linarith, by linarith, hc0⟩),
          ?_⟩
        rintro z (rfl | rfl | rfl)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨B, by simp, C, by simp, hBC, rfl⟩
        · exact Or.inl (by simp)
    · have h12 : annTriSet (A, B, M) ∩ annTriSet (A, M, C) =
          convexHull ℝ (({A, B, M} : Set R3) ∩ ({A, M, C} : Set R3)) := by
        refine Set.Subset.antisymm ?_ (hInterRhsSub (A, B, M) (A, M, C))
        rintro x ⟨hx₁, hx₂⟩
        obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, hxu⟩ := (hTriBary A B M x).mp hx₁
        obtain ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, hxv⟩ := (hTriBary A M C x).mp hx₂
        have hEqABC : u₀ • A + (u₁ + (1 - μ) * u₂) • B + (μ * u₂) • C =
            v₀ • A + ((1 - μ) * v₁) • B + (μ * v₁ + v₂) • C := by
          calc u₀ • A + (u₁ + (1 - μ) * u₂) • B + (μ * u₂) • C
              = u₀ • A + u₁ • B + u₂ • ((1 - μ) • B + μ • C) := by module
            _ = u₀ • A + u₁ • B + u₂ • M := by rw [← hM_eq]
            _ = v₀ • A + v₁ • M + v₂ • C := hxu.symm.trans hxv
            _ = v₀ • A + v₁ • ((1 - μ) • B + μ • C) + v₂ • C := by rw [hM_eq]
            _ = v₀ • A + ((1 - μ) * v₁) • B + (μ * v₁ + v₂) • C := by module
        obtain ⟨_, heqB, heqC⟩ := hUniq u₀ (u₁ + (1 - μ) * u₂) (μ * u₂)
          v₀ ((1 - μ) * v₁) (μ * v₁ + v₂) (by linarith) (by linarith) hEqABC
        have hu₁0 : u₁ = 0 := by nlinarith
        rw [hxu, hu₁0, zero_smul, add_zero]
        have hA_mem : A ∈ convexHull ℝ (({A, B, M} : Set R3) ∩ {A, M, C}) :=
          subset_convexHull ℝ _ (show A ∈ ({A, B, M} : Set R3) ∩ {A, M, C} by simp)
        have hM_mem : M ∈ convexHull ℝ (({A, B, M} : Set R3) ∩ {A, M, C}) :=
          subset_convexHull ℝ _ (show M ∈ ({A, B, M} : Set R3) ∩ {A, M, C} by simp)
        exact (convex_convexHull ℝ _) hA_mem hM_mem hu₀ hu₂ (by linarith)
      intro τ₁ hτ₁ τ₂ hτ₂
      rcases List.mem_cons.mp hτ₁ with rfl | hτ₁ <;> rcases List.mem_cons.mp hτ₂ with rfl | hτ₂
      · exact hInterDiag _
      · simp only [List.mem_singleton] at hτ₂; subst hτ₂; exact h12
      · simp only [List.mem_singleton] at hτ₁; subst hτ₁; exact hInterComm h12
      · simp only [List.mem_singleton] at hτ₁ hτ₂; subst hτ₁; subst hτ₂; exact hInterDiag _
    · intro e' he'
      change e' ∈ [(A, B), (B, M), (M, A), (A, M), (M, C), (C, A)] at he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact Or.inl ⟨(A, B), by simp, Or.inl ⟨by rw [hA0, zero_mul]; exact lt_irrefl 0, rfl⟩⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact Or.inl ⟨(B, C), by simp, Or.inr ⟨hBC, Or.inl rfl⟩⟩
        · rcases List.mem_cons.mp he' with rfl | he'
          · exact Or.inr ⟨1 / 2, (1 - μ) / 2, μ / 2, by linarith, by linarith, by linarith,
              by ring, by dsimp; rw [hM_eq]; module⟩
          · rcases List.mem_cons.mp he' with rfl | he'
            · exact Or.inr ⟨1 / 2, (1 - μ) / 2, μ / 2, by linarith, by linarith, by linarith,
                by ring, by dsimp; rw [hM_eq]; module⟩
            · rcases List.mem_cons.mp he' with rfl | he'
              · exact Or.inl ⟨(B, C), by simp, Or.inr ⟨hBC, Or.inr rfl⟩⟩
              · simp only [List.mem_singleton] at he'; subst he'
                exact Or.inl ⟨(C, A), by simp,
                  Or.inl ⟨by rw [hA0, mul_zero]; exact lt_irrefl 0, rfl⟩⟩

  have hZeroZeroSpec : ∀ (A B C : R3), ¬ Collinear ℝ ({A, B, C} : Set R3) →
      h A * h B < 0 → h A * h C < 0 →
      LocalCutSpec A B C
        [(A, edgeRoot w b A B, edgeRoot w b A C),
         (edgeRoot w b A B, B, C),
         (edgeRoot w b A B, C, edgeRoot w b A C)] := by
    intro A B C hNC hAB hAC
    let M₁ := edgeRoot w b A B
    let M₂ := edgeRoot w b A C
    obtain ⟨⟨μ₁, hμ₁0, hμ₁1, hM₁_eq₀⟩, _, hM₁0⟩ := hEdgeRoot A B hAB
    obtain ⟨⟨μ₂, hμ₂0, hμ₂1, hM₂_eq₀⟩, _, hM₂0⟩ := hEdgeRoot A C hAC
    have hM₁_eq : M₁ = (1 - μ₁) • A + μ₁ • B := hM₁_eq₀
    have hM₂_eq : M₂ = (1 - μ₂) • A + μ₂ • C := hM₂_eq₀
    obtain ⟨⟨hab, hbc, hca⟩, hUniq⟩ := hBaryUniq hNC
    have hBC_pos : 0 < h B * h C := by
      rcases lt_trichotomy (h A) 0 with ha_neg | ha_zero | ha_pos
      · have hb_pos : 0 < h B := by
          by_contra hle; linarith [mul_nonneg_of_nonpos_of_nonpos ha_neg.le (not_lt.mp hle)]
        have hc_pos : 0 < h C := by
          by_contra hle; linarith [mul_nonneg_of_nonpos_of_nonpos ha_neg.le (not_lt.mp hle)]
        exact mul_pos hb_pos hc_pos
      · exfalso; rw [ha_zero, zero_mul] at hAB; exact lt_irrefl 0 hAB
      · have hb_neg : h B < 0 := by
          by_contra hge; linarith [mul_nonneg ha_pos.le (not_lt.mp hge)]
        have hc_neg : h C < 0 := by
          by_contra hge; linarith [mul_nonneg ha_pos.le (not_lt.mp hge)]
        exact mul_pos_of_neg_of_neg hb_neg hc_neg
    have hCA : h C * h A < 0 := by linarith [mul_comm (h A) (h C)]
    have hM₂_symm : M₂ = edgeRoot w b C A := hEdgeRootSymm A C
    have hM₁_bary : M₁ = (1 - μ₁) • A + μ₁ • B + (0 : ℝ) • C := by rw [hM₁_eq]; module
    have hM₂_bary : M₂ = (1 - μ₂) • A + (0 : ℝ) • B + μ₂ • C := by rw [hM₂_eq]; module
    have hM₁A : M₁ ≠ A := fun he => by
      have hRhs : M₁ = (1 : ℝ) • A + (0 : ℝ) • B + (0 : ℝ) • C := by rw [he]; simp
      obtain ⟨_, h1, _⟩ := hUniq (1 - μ₁) μ₁ 0 1 0 0 (by ring) (by ring)
        (hM₁_bary.symm.trans hRhs); linarith
    have hM₁B : M₁ ≠ B := fun he => by
      have hRhs : M₁ = (0 : ℝ) • A + (1 : ℝ) • B + (0 : ℝ) • C := by rw [he]; simp
      obtain ⟨h0, _, _⟩ := hUniq (1 - μ₁) μ₁ 0 0 1 0 (by ring) (by ring)
        (hM₁_bary.symm.trans hRhs); linarith
    have hM₁C : M₁ ≠ C := fun he => by
      have hRhs : M₁ = (0 : ℝ) • A + (0 : ℝ) • B + (1 : ℝ) • C := by rw [he]; simp
      obtain ⟨_, _, h2⟩ := hUniq (1 - μ₁) μ₁ 0 0 0 1 (by ring) (by ring)
        (hM₁_bary.symm.trans hRhs); linarith
    have hM₂A : M₂ ≠ A := fun he => by
      have hRhs : M₂ = (1 : ℝ) • A + (0 : ℝ) • B + (0 : ℝ) • C := by rw [he]; simp
      obtain ⟨_, _, h2⟩ := hUniq (1 - μ₂) 0 μ₂ 1 0 0 (by ring) (by ring)
        (hM₂_bary.symm.trans hRhs); linarith
    have hM₂B : M₂ ≠ B := fun he => by
      have hRhs : M₂ = (0 : ℝ) • A + (1 : ℝ) • B + (0 : ℝ) • C := by rw [he]; simp
      obtain ⟨_, h1, _⟩ := hUniq (1 - μ₂) 0 μ₂ 0 1 0 (by ring) (by ring)
        (hM₂_bary.symm.trans hRhs); linarith
    have hM₂C : M₂ ≠ C := fun he => by
      have hRhs : M₂ = (0 : ℝ) • A + (0 : ℝ) • B + (1 : ℝ) • C := by rw [he]; simp
      obtain ⟨h0, _, _⟩ := hUniq (1 - μ₂) 0 μ₂ 0 0 1 (by ring) (by ring)
        (hM₂_bary.symm.trans hRhs); linarith
    have hM₁M₂ : M₁ ≠ M₂ := fun he => by
      obtain ⟨_, h1, _⟩ := hUniq (1 - μ₁) μ₁ 0 (1 - μ₂) 0 μ₂ (by ring) (by ring)
        (hM₁_bary.symm.trans (he.trans hM₂_bary)); linarith
    have hM₁_in_ABC : M₁ ∈ annTriSet (A, B, C) :=
      (hTriBary A B C M₁).mpr ⟨1 - μ₁, μ₁, 0, by linarith, hμ₁0.le, le_rfl, by ring, hM₁_bary⟩
    have hM₂_in_ABC : M₂ ∈ annTriSet (A, B, C) :=
      (hTriBary A B C M₂).mpr ⟨1 - μ₂, 0, μ₂, by linarith, le_rfl, hμ₂0.le, by ring, hM₂_bary⟩
    have hA_in_ABC : A ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
    have hB_in_ABC : B ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
    have hC_in_ABC : C ∈ annTriSet (A, B, C) := subset_convexHull ℝ _ (by simp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change List.Nodup
        [(A, M₁), (M₁, M₂), (M₂, A), (M₁, B), (B, C), (C, M₁), (M₁, C), (C, M₂), (M₂, M₁)]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
        List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
        List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩⟩⟩⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hM₁A h1.symm
        · exact hM₂A h1.symm
        · exact hM₁A h1.symm
        · exact hab h1
        · exact hca h1.symm
        · exact hM₁A h1.symm
        · exact hca h1.symm
        · exact hM₂A h1.symm
      · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hM₁M₂ h1
        · exact hM₂B h2
        · exact hM₁B h1
        · exact hM₁C h1
        · exact hM₂C h2
        · exact hM₁C h1
        · exact hM₁M₂ h1
      · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact hM₁M₂ h1.symm
        · exact hM₂B h1
        · exact hM₂C h1
        · exact hM₁M₂ h1.symm
        · exact hM₂C h1
        · exact hM₁A h2.symm
      · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hM₁B h1
        · exact hM₁C h1
        · exact hbc h2
        · exact hM₁C h1
        · exact hM₁M₂ h1
      · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hbc h1
        · exact hM₁B h1.symm
        · exact hbc h1
        · exact hM₂B h1.symm
      · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hM₁C h1.symm
        · exact hM₁M₂ h2
        · exact hM₂C h1.symm
      · simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hM₁C h1
        · exact hM₁M₂ h1
      · simp only [List.mem_singleton, Prod.mk.injEq]
        rintro ⟨h1, _⟩; exact hM₂C h1.symm
    · intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · refine ⟨convexHull_min (by rintro z (rfl | rfl | rfl) <;> assumption)
            (convex_convexHull ℝ _),
          hTriSign A M₁ M₂ (by
            rcases le_total (h A) 0 with ha0 | ha0
            · exact Or.inl ⟨ha0, by linarith, by linarith⟩
            · exact Or.inr ⟨ha0, by linarith, by linarith⟩),
          ?_⟩
        rintro z (rfl | rfl | rfl)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨A, by simp, B, by simp, hAB, rfl⟩
        · exact Or.inr ⟨A, by simp, C, by simp, hAC, rfl⟩
      · rcases List.mem_cons.mp hτ with rfl | hτ
        · refine ⟨convexHull_min (by rintro z (rfl | rfl | rfl) <;> assumption)
              (convex_convexHull ℝ _),
            hTriSign M₁ B C (by
              have hb_ne : h B ≠ 0 := fun hb0 => by rw [hb0, zero_mul] at hBC_pos; linarith
              rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
              · have hc_neg : h C < 0 := by
                  by_contra hge; linarith [mul_nonpos_of_nonpos_of_nonneg hb_neg.le (not_lt.mp hge)]
                exact Or.inl ⟨by linarith, hb_neg.le, hc_neg.le⟩
              · have hc_pos : 0 < h C := by
                  by_contra hle; linarith [mul_nonpos_of_nonneg_of_nonpos hb_pos.le (not_lt.mp hle)]
                exact Or.inr ⟨by linarith, hb_pos.le, hc_pos.le⟩),
            ?_⟩
          rintro z (rfl | rfl | rfl)
          · exact Or.inr ⟨A, by simp, B, by simp, hAB, rfl⟩
          · exact Or.inl (by simp)
          · exact Or.inl (by simp)
        · simp only [List.mem_singleton] at hτ; subst hτ
          refine ⟨convexHull_min (by rintro z (rfl | rfl | rfl) <;> assumption)
              (convex_convexHull ℝ _),
            hTriSign M₁ C M₂ (by
              rcases le_total (h C) 0 with hc0 | hc0
              · exact Or.inl ⟨by linarith, hc0, by linarith⟩
              · exact Or.inr ⟨by linarith, hc0, by linarith⟩),
            ?_⟩
          rintro z (rfl | rfl | rfl)
          · exact Or.inr ⟨A, by simp, B, by simp, hAB, rfl⟩
          · exact Or.inl (by simp)
          · exact Or.inr ⟨A, by simp, C, by simp, hAC, rfl⟩
    · let τ₁ : AnnTri3 := (A, M₁, M₂)
      let τ₂ : AnnTri3 := (M₁, B, C)
      let τ₃ : AnnTri3 := (M₁, C, M₂)
      have h12 : annTriSet τ₁ ∩ annTriSet τ₂ =
          convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) := by
        refine Set.Subset.antisymm ?_ (hInterRhsSub τ₁ τ₂)
        rintro x ⟨hx₁, hx₂⟩
        obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, hxu⟩ := (hTriBary A M₁ M₂ x).mp hx₁
        obtain ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, hxv⟩ := (hTriBary M₁ B C x).mp hx₂
        have hEqABC :
            (u₀ + (1 - μ₁) * u₁ + (1 - μ₂) * u₂) • A + (μ₁ * u₁) • B + (μ₂ * u₂) • C =
            ((1 - μ₁) * v₀) • A + (μ₁ * v₀ + v₁) • B + v₂ • C := by
          calc (u₀ + (1 - μ₁) * u₁ + (1 - μ₂) * u₂) • A + (μ₁ * u₁) • B + (μ₂ * u₂) • C
              = u₀ • A + u₁ • ((1 - μ₁) • A + μ₁ • B) + u₂ • ((1 - μ₂) • A + μ₂ • C) := by module
            _ = u₀ • A + u₁ • M₁ + u₂ • M₂ := by rw [← hM₁_eq, ← hM₂_eq]
            _ = v₀ • M₁ + v₁ • B + v₂ • C := hxu.symm.trans hxv
            _ = v₀ • ((1 - μ₁) • A + μ₁ • B) + v₁ • B + v₂ • C := by rw [hM₁_eq]
            _ = ((1 - μ₁) * v₀) • A + (μ₁ * v₀ + v₁) • B + v₂ • C := by module
        obtain ⟨heqA, heqB, _⟩ := hUniq _ _ _ _ _ _ (by linarith) (by linarith) hEqABC
        have huv_ge : 0 ≤ u₁ - v₀ := by nlinarith
        have hu₀0 : u₀ = 0 := by
          nlinarith [mul_nonneg (show 0 ≤ 1 - μ₁ by linarith) huv_ge,
            mul_nonneg (show 0 ≤ 1 - μ₂ by linarith) hu₂]
        have hu₂0 : u₂ = 0 := by
          nlinarith [mul_nonneg (show 0 ≤ 1 - μ₁ by linarith) huv_ge]
        have hu₁1 : u₁ = 1 := by linarith
        rw [hxu, hu₀0, hu₁1, hu₂0, zero_smul, one_smul, zero_smul, zero_add, add_zero]
        exact subset_convexHull ℝ _
          (show M₁ ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2} by simp [τ₁, τ₂])
      have h13 : annTriSet τ₁ ∩ annTriSet τ₃ =
          convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₃.1, τ₃.2.1, τ₃.2.2} : Set R3)) := by
        refine Set.Subset.antisymm ?_ (hInterRhsSub τ₁ τ₃)
        rintro x ⟨hx₁, hx₃⟩
        obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, hxu⟩ := (hTriBary A M₁ M₂ x).mp hx₁
        obtain ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, hxv⟩ := (hTriBary M₁ C M₂ x).mp hx₃
        have hEqABC :
            (u₀ + (1 - μ₁) * u₁ + (1 - μ₂) * u₂) • A + (μ₁ * u₁) • B + (μ₂ * u₂) • C =
            ((1 - μ₁) * v₀ + (1 - μ₂) * v₂) • A + (μ₁ * v₀) • B + (v₁ + μ₂ * v₂) • C := by
          calc (u₀ + (1 - μ₁) * u₁ + (1 - μ₂) * u₂) • A + (μ₁ * u₁) • B + (μ₂ * u₂) • C
              = u₀ • A + u₁ • ((1 - μ₁) • A + μ₁ • B) + u₂ • ((1 - μ₂) • A + μ₂ • C) := by module
            _ = u₀ • A + u₁ • M₁ + u₂ • M₂ := by rw [← hM₁_eq, ← hM₂_eq]
            _ = v₀ • M₁ + v₁ • C + v₂ • M₂ := hxu.symm.trans hxv
            _ = v₀ • ((1 - μ₁) • A + μ₁ • B) + v₁ • C + v₂ • ((1 - μ₂) • A + μ₂ • C) := by
                rw [hM₁_eq, hM₂_eq]
            _ = ((1 - μ₁) * v₀ + (1 - μ₂) * v₂) • A + (μ₁ * v₀) • B + (v₁ + μ₂ * v₂) • C := by
                module
        obtain ⟨heqA, heqB, heqC⟩ := hUniq _ _ _ _ _ _ (by linarith) (by linarith) hEqABC
        have hu₁_eq : u₁ = v₀ := by nlinarith
        have huv₂_ge : 0 ≤ u₂ - v₂ := by nlinarith
        have hu₀0 : u₀ = 0 := by
          nlinarith [mul_nonneg (show 0 ≤ 1 - μ₂ by linarith) huv₂_ge]
        rw [hxu, hu₀0, zero_smul, zero_add]
        exact (convex_convexHull ℝ _)
          (subset_convexHull ℝ _
            (show M₁ ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {τ₃.1, τ₃.2.1, τ₃.2.2} by simp [τ₁, τ₃]))
          (subset_convexHull ℝ _
            (show M₂ ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {τ₃.1, τ₃.2.1, τ₃.2.2} by simp [τ₁, τ₃]))
          hu₁ hu₂ (by linarith)
      have h23 : annTriSet τ₂ ∩ annTriSet τ₃ =
          convexHull ℝ (({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ ({τ₃.1, τ₃.2.1, τ₃.2.2} : Set R3)) := by
        refine Set.Subset.antisymm ?_ (hInterRhsSub τ₂ τ₃)
        rintro x ⟨hx₂, hx₃⟩
        obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, hxu⟩ := (hTriBary M₁ B C x).mp hx₂
        obtain ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, hxv⟩ := (hTriBary M₁ C M₂ x).mp hx₃
        have hEqABC :
            ((1 - μ₁) * u₀) • A + (μ₁ * u₀ + u₁) • B + u₂ • C =
            ((1 - μ₁) * v₀ + (1 - μ₂) * v₂) • A + (μ₁ * v₀) • B + (v₁ + μ₂ * v₂) • C := by
          calc ((1 - μ₁) * u₀) • A + (μ₁ * u₀ + u₁) • B + u₂ • C
              = u₀ • ((1 - μ₁) • A + μ₁ • B) + u₁ • B + u₂ • C := by module
            _ = u₀ • M₁ + u₁ • B + u₂ • C := by rw [← hM₁_eq]
            _ = v₀ • M₁ + v₁ • C + v₂ • M₂ := hxu.symm.trans hxv
            _ = v₀ • ((1 - μ₁) • A + μ₁ • B) + v₁ • C + v₂ • ((1 - μ₂) • A + μ₂ • C) := by
                rw [hM₁_eq, hM₂_eq]
            _ = ((1 - μ₁) * v₀ + (1 - μ₂) * v₂) • A + (μ₁ * v₀) • B + (v₁ + μ₂ * v₂) • C := by
                module
        obtain ⟨heqA, heqB, _⟩ := hUniq _ _ _ _ _ _ (by linarith) (by linarith) hEqABC
        have hvu₀_ge : 0 ≤ v₀ - u₀ := by nlinarith
        have hvu₀_zero : v₀ - u₀ = 0 := by
          nlinarith [mul_nonneg (show 0 ≤ 1 - μ₂ by linarith) hv₂]
        have hu₁0 : u₁ = 0 := by nlinarith
        rw [hxu, hu₁0, zero_smul, add_zero]
        exact (convex_convexHull ℝ _)
          (subset_convexHull ℝ _
            (show M₁ ∈ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ {τ₃.1, τ₃.2.1, τ₃.2.2} by simp [τ₂, τ₃]))
          (subset_convexHull ℝ _
            (show C ∈ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ {τ₃.1, τ₃.2.1, τ₃.2.2} by simp [τ₂, τ₃]))
          hu₀ hu₂ (by linarith)
      intro σ₁ hσ₁ σ₂ hσ₂
      change σ₁ ∈ [τ₁, τ₂, τ₃] at hσ₁
      change σ₂ ∈ [τ₁, τ₂, τ₃] at hσ₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ₁ hσ₂
      rcases hσ₁ with rfl | rfl | rfl <;> rcases hσ₂ with rfl | rfl | rfl
      · exact hInterDiag _
      · exact h12
      · exact h13
      · exact hInterComm h12
      · exact hInterDiag _
      · exact h23
      · exact hInterComm h13
      · exact hInterComm h23
      · exact hInterDiag _
    · intro e' he'
      change e' ∈ [(A, M₁), (M₁, M₂), (M₂, A), (M₁, B), (B, C), (C, M₁), (M₁, C), (C, M₂), (M₂, M₁)] at he'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
      rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨(A, B), by simp, Or.inr ⟨hAB, Or.inl rfl⟩⟩
      · exact Or.inr ⟨(2 - μ₁ - μ₂) / 2, μ₁ / 2, μ₂ / 2, by linarith, by linarith, by linarith,
          by ring, by dsimp; rw [hM₁_eq, hM₂_eq]; module⟩
      · refine Or.inl ⟨(C, A), by simp, Or.inr ⟨hCA, Or.inr ?_⟩⟩
        dsimp only; rw [← hM₂_symm]
      · exact Or.inl ⟨(A, B), by simp, Or.inr ⟨hAB, Or.inr rfl⟩⟩
      · exact Or.inl ⟨(B, C), by simp, Or.inl ⟨not_lt_of_ge hBC_pos.le, rfl⟩⟩
      · exact Or.inr ⟨(1 - μ₁) / 2, μ₁ / 2, 1 / 2, by linarith, by linarith, by linarith,
          by ring, by dsimp; rw [hM₁_eq]; module⟩
      · exact Or.inr ⟨(1 - μ₁) / 2, μ₁ / 2, 1 / 2, by linarith, by linarith, by linarith,
          by ring, by dsimp; rw [hM₁_eq]; module⟩
      · refine Or.inl ⟨(C, A), by simp, Or.inr ⟨hCA, Or.inl ?_⟩⟩
        dsimp only; rw [← hM₂_symm]
      · exact Or.inr ⟨(2 - μ₁ - μ₂) / 2, μ₁ / 2, μ₂ / 2, by linarith, by linarith, by linarith,
          by ring, by dsimp; rw [hM₁_eq, hM₂_eq]; module⟩

  have hZeroOpp : ∀ {x y z : ℝ},
      ¬ ((0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0)) → x = 0 → y * z < 0 := by
    intro x y z hnot hx0
    rcases lt_trichotomy y 0 with hy_neg | hy_zero | hy_pos
    · have hz_pos : 0 < z := by
        by_contra hle; exact hnot (Or.inr ⟨by linarith, hy_neg.le, not_lt.mp hle⟩)
      exact mul_neg_of_neg_of_pos hy_neg hz_pos
    · exfalso
      rcases le_total 0 z with hz | hz
      · exact hnot (Or.inl ⟨by linarith, by linarith, hz⟩)
      · exact hnot (Or.inr ⟨by linarith, by linarith, hz⟩)
    · have hz_neg : z < 0 := by
        by_contra hge; exact hnot (Or.inl ⟨by linarith, hy_pos.le, not_lt.mp hge⟩)
      exact mul_neg_of_pos_of_neg hy_pos hz_neg

  have hCutTriLocal : ∀ (t : AnnTri3), t ∈ S →
      LocalCutSpec t.1 t.2.1 t.2.2 (cutTriByPlane w b t) := by
    rintro ⟨p₀, p₁, p₂⟩ ht
    have hNC : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) := hNCS (p₀, p₁, p₂) ht
    have hNC₁ : ¬ Collinear ℝ ({p₁, p₂, p₀} : Set R3) := by
      have hSet : ({p₁, p₂, p₀} : Set R3) = {p₀, p₁, p₂} := by ext z; simp; tauto
      rw [hSet]; exact hNC
    have hNC₂ : ¬ Collinear ℝ ({p₂, p₀, p₁} : Set R3) := by
      have hSet : ({p₂, p₀, p₁} : Set R3) = {p₀, p₁, p₂} := by ext z; simp; tauto
      rw [hSet]; exact hNC
    unfold cutTriByPlane
    dsimp only
    change LocalCutSpec p₀ p₁ p₂
      (if @decide ((0 ≤ h p₀ ∧ 0 ≤ h p₁ ∧ 0 ≤ h p₂) ∨ (h p₀ ≤ 0 ∧ h p₁ ≤ 0 ∧ h p₂ ≤ 0))
          (Classical.propDecidable _) then [(p₀, p₁, p₂)]
       else if @decide (h p₀ = 0) (Classical.propDecidable _) then
         [(p₀, p₁, edgeRoot w b p₁ p₂), (p₀, edgeRoot w b p₁ p₂, p₂)]
       else if @decide (h p₁ = 0) (Classical.propDecidable _) then
         [(p₁, p₂, edgeRoot w b p₂ p₀), (p₁, edgeRoot w b p₂ p₀, p₀)]
       else if @decide (h p₂ = 0) (Classical.propDecidable _) then
         [(p₂, p₀, edgeRoot w b p₀ p₁), (p₂, edgeRoot w b p₀ p₁, p₁)]
       else if @decide (h p₀ * h p₁ < 0 ∧ h p₀ * h p₂ < 0) (Classical.propDecidable _) then
         [(p₀, edgeRoot w b p₀ p₁, edgeRoot w b p₀ p₂),
          (edgeRoot w b p₀ p₁, p₁, p₂),
          (edgeRoot w b p₀ p₁, p₂, edgeRoot w b p₀ p₂)]
       else if @decide (h p₁ * h p₂ < 0 ∧ h p₁ * h p₀ < 0) (Classical.propDecidable _) then
         [(p₁, edgeRoot w b p₁ p₂, edgeRoot w b p₁ p₀),
          (edgeRoot w b p₁ p₂, p₂, p₀),
          (edgeRoot w b p₁ p₂, p₀, edgeRoot w b p₁ p₀)]
       else
         [(p₂, edgeRoot w b p₂ p₀, edgeRoot w b p₂ p₁),
          (edgeRoot w b p₂ p₀, p₀, p₁),
          (edgeRoot w b p₂ p₀, p₁, edgeRoot w b p₂ p₁)])
    by_cases hB1 : (0 ≤ h p₀ ∧ 0 ≤ h p₁ ∧ 0 ≤ h p₂) ∨ (h p₀ ≤ 0 ∧ h p₁ ≤ 0 ∧ h p₂ ≤ 0)
    · rw [dec_true hB1]; simp only [↓reduceIte]
      exact hNoCutSpec p₀ p₁ p₂ hNC hB1
    · rw [dec_false hB1]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hB2 : h p₀ = 0
      · rw [dec_true hB2]; simp only [↓reduceIte]
        exact hOneZeroSpec p₀ p₁ p₂ hNC hB2 (hZeroOpp hB1 hB2)
      · rw [dec_false hB2]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hB3 : h p₁ = 0
        · rw [dec_true hB3]; simp only [↓reduceIte]
          have hB1' : ¬ ((0 ≤ h p₁ ∧ 0 ≤ h p₂ ∧ 0 ≤ h p₀) ∨
              (h p₁ ≤ 0 ∧ h p₂ ≤ 0 ∧ h p₀ ≤ 0)) := by tauto
          exact hLocalCutShift (hOneZeroSpec p₁ p₂ p₀ hNC₁ hB3 (hZeroOpp hB1' hB3))
        · rw [dec_false hB3]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hB4 : h p₂ = 0
          · rw [dec_true hB4]; simp only [↓reduceIte]
            have hB1'' : ¬ ((0 ≤ h p₂ ∧ 0 ≤ h p₀ ∧ 0 ≤ h p₁) ∨
                (h p₂ ≤ 0 ∧ h p₀ ≤ 0 ∧ h p₁ ≤ 0)) := by tauto
            exact hLocalCutShift (hLocalCutShift
              (hOneZeroSpec p₂ p₀ p₁ hNC₂ hB4 (hZeroOpp hB1'' hB4)))
          · rw [dec_false hB4]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hB5 : h p₀ * h p₁ < 0 ∧ h p₀ * h p₂ < 0
            · rw [dec_true hB5]; simp only [↓reduceIte]
              exact hZeroZeroSpec p₀ p₁ p₂ hNC hB5.1 hB5.2
            · rw [dec_false hB5]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hB6 : h p₁ * h p₂ < 0 ∧ h p₁ * h p₀ < 0
              · rw [dec_true hB6]; simp only [↓reduceIte]
                exact hLocalCutShift (hZeroZeroSpec p₁ p₂ p₀ hNC₁ hB6.1 hB6.2)
              · rw [dec_false hB6]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hB7 : h p₂ * h p₀ < 0 ∧ h p₂ * h p₁ < 0 := by
                  rcases lt_or_gt_of_ne hB2 with s0 | s0 <;>
                    rcases lt_or_gt_of_ne hB3 with s1 | s1 <;>
                    rcases lt_or_gt_of_ne hB4 with s2 | s2
                  · exfalso; exact hB1 (Or.inr ⟨s0.le, s1.le, s2.le⟩)
                  · exact ⟨mul_neg_of_pos_of_neg s2 s0, mul_neg_of_pos_of_neg s2 s1⟩
                  · exfalso
                    exact hB6 ⟨mul_neg_of_pos_of_neg s1 s2, mul_neg_of_pos_of_neg s1 s0⟩
                  · exfalso
                    exact hB5 ⟨mul_neg_of_neg_of_pos s0 s1, mul_neg_of_neg_of_pos s0 s2⟩
                  · exfalso
                    exact hB5 ⟨mul_neg_of_pos_of_neg s0 s1, mul_neg_of_pos_of_neg s0 s2⟩
                  · exfalso
                    exact hB6 ⟨mul_neg_of_neg_of_pos s1 s2, mul_neg_of_neg_of_pos s1 s0⟩
                  · exact ⟨mul_neg_of_neg_of_pos s2 s0, mul_neg_of_neg_of_pos s2 s1⟩
                  · exfalso; exact hB1 (Or.inl ⟨s0.le, s1.le, s2.le⟩)
                exact hLocalCutShift (hLocalCutShift (hZeroZeroSpec p₂ p₀ p₁ hNC₂ hB7.1 hB7.2))

  
  
  
  let S₁ := cutSurfByPlane w b S
  have hDirMidInTri : ∀ {t : AnnTri3}, t ∈ S → ∀ {e' : R3 × R3},
      e' ∈ annDirEdges (cutTriByPlane w b t) →
      (1 / 2 : ℝ) • (e'.1 + e'.2) ∈ annTriSet t := by
    intro t ht e' he'
    unfold annDirEdges at he'
    rw [List.mem_flatMap] at he'
    rcases he' with ⟨τ, hτ, he'_mem⟩
    have hSub : annTriSet τ ⊆ annTriSet t := ((hCutTriLocal t ht).2.1 τ hτ).1
    have he₁ : e'.1 ∈ annTriSet t := by
      refine hSub (subset_convexHull ℝ _ ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'_mem
      rcases he'_mem with rfl | rfl | rfl <;> simp
    have he₂ : e'.2 ∈ annTriSet t := by
      refine hSub (subset_convexHull ℝ _ ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he'_mem
      rcases he'_mem with rfl | rfl | rfl <;> simp
    rw [smul_add]
    exact (convex_convexHull ℝ _) he₁ he₂ (by norm_num) (by norm_num) (by norm_num)

  have hPerimProps : ∀ {t : AnnTri3}, t ∈ S → ∀ {e : R3 × R3},
      e ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
      e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
      e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
      e.1 ≠ e.2 ∧
      e.1 ∈ annSurfVerts S ∧
      e.2 ∈ annSurfVerts S := by
    intro t ht e he
    obtain ⟨⟨h01, h12, h20⟩, _⟩ := hBaryUniq (hNCS t ht)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨by simp, by simp, h01, hVertMemSurf ht (by simp), hVertMemSurf ht (by simp)⟩
    · exact ⟨by simp, by simp, h12, hVertMemSurf ht (by simp), hVertMemSurf ht (by simp)⟩
    · exact ⟨by simp, by simp, h20, hVertMemSurf ht (by simp), hVertMemSurf ht (by simp)⟩

  have hDirNodup₁ : (annDirEdges S₁).Nodup := by
    have hAssoc : annDirEdges S₁ = S.flatMap (fun t => annDirEdges (cutTriByPlane w b t)) := by
      unfold annDirEdges S₁ cutSurfByPlane
      exact List.flatMap_assoc
    rw [hAssoc, List.nodup_flatMap]
    refine ⟨fun t ht => (hCutTriLocal t ht).1, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hNodupS)
    intro t₁ t₂ ht₁ ht₂ hne
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro e' he₁ he₂
    have hm₁ : (1 / 2 : ℝ) • (e'.1 + e'.2) ∈ annTriSet t₁ := hDirMidInTri ht₁ he₁
    have hm₂ : (1 / 2 : ℝ) • (e'.1 + e'.2) ∈ annTriSet t₂ := hDirMidInTri ht₂ he₂
    rcases (hCutTriLocal t₁ ht₁).2.2.2 e' he₁ with
        ⟨e₁, he₁_p, hSplit₁⟩ | ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, hMid₁⟩
    · rcases (hCutTriLocal t₂ ht₂).2.2.2 e' he₂ with
          ⟨e₂, he₂_p, hSplit₂⟩ | ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, hMid₂⟩
      · obtain ⟨hu₁, hv₁, huv₁, hu₁S, hv₁S⟩ := hPerimProps ht₁ he₁_p
        obtain ⟨hu₂, hv₂, huv₂, hu₂S, hv₂S⟩ := hPerimProps ht₂ he₂_p
        have he12_ne : e₁ ≠ e₂ := fun heq => hParentDirDisj ht₁ ht₂ hne he₁_p (heq ▸ he₂_p)
        have he12_eq : e₁ = e₂ := by
          rcases hSplit₁ with ⟨_, rfl⟩ | ⟨hcr₁, he₁_half⟩ <;>
            rcases hSplit₂ with ⟨_, heq₂⟩ | ⟨hcr₂, he₂_half⟩
          · exact heq₂
          · exfalso
            have hM₂_not : edgeRoot w b e₂.1 e₂.2 ∉ annSurfVerts S :=
              hOpenNotVert ht₂ hu₂ hv₂ huv₂ (hEdgeRoot e₂.1 e₂.2 hcr₂).2.1
            rcases he₂_half with he₂_eq | he₂_eq
            · exact hM₂_not ((Prod.mk.inj he₂_eq).2 ▸ hv₁S)
            · exact hM₂_not ((Prod.mk.inj he₂_eq).1 ▸ hu₁S)
          · exfalso
            have hM₁_not : edgeRoot w b e₁.1 e₁.2 ∉ annSurfVerts S :=
              hOpenNotVert ht₁ hu₁ hv₁ huv₁ (hEdgeRoot e₁.1 e₁.2 hcr₁).2.1
            rcases he₁_half with rfl | rfl
            · exact hM₁_not ((Prod.mk.inj heq₂).2.symm ▸ hv₂S)
            · exact hM₁_not ((Prod.mk.inj heq₂).1.symm ▸ hu₂S)
          · have hM₁_open := (hEdgeRoot e₁.1 e₁.2 hcr₁).2.1
            have hM₂_open := (hEdgeRoot e₂.1 e₂.2 hcr₂).2.1
            have hM₁_not : edgeRoot w b e₁.1 e₁.2 ∉ annSurfVerts S :=
              hOpenNotVert ht₁ hu₁ hv₁ huv₁ hM₁_open
            have hM₂_not : edgeRoot w b e₂.1 e₂.2 ∉ annSurfVerts S :=
              hOpenNotVert ht₂ hu₂ hv₂ huv₂ hM₂_open
            rcases he₁_half with rfl | rfl <;> rcases he₂_half with he₂_eq | he₂_eq
            · rcases Prod.mk.inj he₂_eq with ⟨hfst, hsnd⟩
              have hPairEq : ({e₁.1, e₁.2} : Set R3) = {e₂.1, e₂.2} :=
                hOpenPairInj ht₁ ht₂ hu₁ hv₁ hu₂ hv₂ huv₁ huv₂ hM₁_open (hsnd ▸ hM₂_open)
              have hv_in : e₁.2 ∈ ({e₂.1, e₂.2} : Set R3) := by rw [← hPairEq]; simp
              rcases hv_in with hv_eq | hv_eq
              · exfalso; exact huv₁ (hfst.trans hv_eq.symm)
              · exact Prod.ext hfst hv_eq
            · exfalso
              exact hM₂_not ((Prod.mk.inj he₂_eq).1 ▸ hu₁S)
            · exfalso
              exact hM₁_not ((Prod.mk.inj he₂_eq).1.symm ▸ hu₂S)
            · rcases Prod.mk.inj he₂_eq with ⟨hfst, hsnd⟩
              have hPairEq : ({e₁.1, e₁.2} : Set R3) = {e₂.1, e₂.2} :=
                hOpenPairInj ht₁ ht₂ hu₁ hv₁ hu₂ hv₂ huv₁ huv₂ hM₁_open (hfst ▸ hM₂_open)
              have hu_in : e₁.1 ∈ ({e₂.1, e₂.2} : Set R3) := by rw [← hPairEq]; simp
              rcases hu_in with hu_eq | hu_eq
              · exact Prod.ext hu_eq hsnd
              · exfalso; exact huv₁ (hu_eq.trans hsnd.symm)
        exact he12_ne he12_eq
      · rw [hMid₂] at hm₁
        exact hne (hOpenIntRig ht₂ ht₁ β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβsum hm₁).symm
    · rw [hMid₁] at hm₂
      exact hne (hOpenIntRig ht₁ ht₂ α₀ α₁ α₂ hα₀ hα₁ hα₂ hαsum hm₂)

  have hNodup₁ : S₁.Nodup := by
    have hSublist : ∀ (K : List AnnTri3),
        (K.map fun τ => (τ.1, τ.2.1)).Sublist (annDirEdges K) := by
      intro K
      induction K with
      | nil => exact List.Sublist.slnil
      | cons τ Ks ih =>
          unfold annDirEdges at ih ⊢
          rw [List.map_cons, List.flatMap_cons]
          exact List.Sublist.cons_cons (τ.1, τ.2.1)
            (List.Sublist.cons (τ.2.1, τ.2.2) (List.Sublist.cons (τ.2.2, τ.1) ih))
    exact List.Nodup.of_map _ ((hSublist S₁).nodup hDirNodup₁)

  have hVertInSeg : ∀ {t τ : AnnTri3}, t ∈ S → τ ∈ cutTriByPlane w b t →
      ∀ {p q : R3}, p ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      q ∈ ({t.1, t.2.1, t.2.2} : Set R3) → p ≠ q →
      ∀ {z : R3}, z ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ segment ℝ p q →
      z ∈ ({p, q} : Set R3) ∨ (h p * h q < 0 ∧ z = edgeRoot w b p q) := by
    intro t τ ht hτ p q hp hq hpq z ⟨hz_vert, hz_seg⟩
    have hpS : p ∈ annSurfVerts S := hVertMemSurf ht hp
    have hqS : q ∈ annSurfVerts S := hVertMemSurf ht hq
    rcases ((hCutTriLocal t ht).2.1 τ hτ).2.2 z hz_vert with
        hz_old | ⟨u, hu, v, hv, huv_cr, rfl⟩
    · by_cases hzp : z = p
      · exact Or.inl (by simp [hzp])
      · by_cases hzq : z = q
        · exact Or.inl (by simp [hzq])
        · exfalso
          have hz_open : z ∈ openSegment ℝ p q :=
            mem_openSegment_of_ne_left_right (Ne.symm hzp) (Ne.symm hzq) hz_seg
          exact hOpenNotVert ht hp hq hpq hz_open (hVertMemSurf ht hz_old)
    · have huv_ne : u ≠ v := fun heq => by
        rw [heq] at huv_cr
        exact not_lt_of_ge (mul_self_nonneg (h v)) huv_cr
      have hz_uv : edgeRoot w b u v ∈ openSegment ℝ u v := (hEdgeRoot u v huv_cr).2.1
      have hz_notS : edgeRoot w b u v ∉ annSurfVerts S :=
        hOpenNotVert ht hu hv huv_ne hz_uv
      have hpz : p ≠ edgeRoot w b u v := fun heq => hz_notS (heq ▸ hpS)
      have hqz : q ≠ edgeRoot w b u v := fun heq => hz_notS (heq ▸ hqS)
      have hz_pq : edgeRoot w b u v ∈ openSegment ℝ p q :=
        mem_openSegment_of_ne_left_right hpz hqz hz_seg
      have hPairEq : ({u, v} : Set R3) = {p, q} :=
        hOpenPairInj ht ht hu hv hp hq huv_ne hpq hz_uv hz_pq
      have hu_pq : u = p ∨ u = q := by
        have hm : u ∈ ({p, q} : Set R3) := by rw [← hPairEq]; simp
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
      have hv_pq : v = p ∨ v = q := by
        have hm : v ∈ ({p, q} : Set R3) := by rw [← hPairEq]; simp
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
      rcases hu_pq with hu_eq | hu_eq <;> rcases hv_pq with hv_eq | hv_eq
      · exact absurd (hu_eq.trans hv_eq.symm) huv_ne
      · rw [hu_eq, hv_eq] at huv_cr ⊢
        exact Or.inr ⟨huv_cr, rfl⟩
      · rw [hu_eq, hv_eq] at huv_cr ⊢
        exact Or.inr ⟨by linarith [mul_comm (h q) (h p)], hEdgeRootSymm q p⟩
      · exact absurd (hu_eq.trans hv_eq.symm) huv_ne

  have hInter₁ : ∀ τ₁ ∈ S₁, ∀ τ₂ ∈ S₁,
      annTriSet τ₁ ∩ annTriSet τ₂ =
        convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) := by
    intro τ₁ hτ₁ τ₂ hτ₂
    unfold S₁ cutSurfByPlane at hτ₁ hτ₂
    rw [List.mem_flatMap] at hτ₁ hτ₂
    rcases hτ₁ with ⟨t₁, ht₁, hτ₁_in⟩
    rcases hτ₂ with ⟨t₂, ht₂, hτ₂_in⟩
    by_cases hEqP : t₁ = t₂
    · subst hEqP
      exact (hCutTriLocal t₁ ht₁).2.2.1 τ₁ hτ₁_in τ₂ hτ₂_in
    · obtain ⟨hSub₁, hSign₁, _⟩ := (hCutTriLocal t₁ ht₁).2.1 τ₁ hτ₁_in
      obtain ⟨hSub₂, hSign₂, _⟩ := (hCutTriLocal t₂ ht₂).2.1 τ₂ hτ₂_in
      let J := ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)
      let I := convexHull ℝ J
      have hParentInter : annTriSet t₁ ∩ annTriSet t₂ = I := hInterS t₁ ht₁ t₂ ht₂
      have hReduce : annTriSet τ₁ ∩ annTriSet τ₂ =
          (annTriSet τ₁ ∩ I) ∩ (annTriSet τ₂ ∩ I) := by
        rw [← hParentInter]
        ext x
        simp only [Set.mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hSub₁ h1, hSub₂ h2⟩, ⟨h2, hSub₁ h1, hSub₂ h2⟩⟩,
               fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩⟩
      let A₁ := ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ I
      let A₂ := ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ I
      have hR₁ : annTriSet τ₁ ∩ I = convexHull ℝ A₁ :=
        hSubRestrict t₁ (hNCS t₁ ht₁) J Set.inter_subset_left τ₁ hSub₁
      have hR₂ : annTriSet τ₂ ∩ I = convexHull ℝ A₂ :=
        hSubRestrict t₂ (hNCS t₂ ht₂) J Set.inter_subset_right τ₂ hSub₂
      have hA_inter : A₁ ∩ A₂ =
          ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) := by
        ext z
        simp only [A₁, A₂, Set.mem_inter_iff]
        constructor
        · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          have hzI : z ∈ I := by
            rw [← hParentInter]
            exact ⟨hSub₁ (subset_convexHull ℝ _ h1), hSub₂ (subset_convexHull ℝ _ h2)⟩
          exact ⟨⟨h1, hzI⟩, ⟨h2, hzI⟩⟩
      rw [hReduce, hR₁, hR₂, ← hA_inter]
      rcases hTrichot ht₁ ht₂ hEqP with hJ_empty | ⟨v, hJ_sing⟩ | ⟨p, q, hpq, hJ_pair⟩
      · have hI_empty : I = ∅ := by dsimp only [I, J]; rw [hJ_empty, convexHull_empty]
        have hA₁_empty : A₁ = ∅ := by dsimp only [A₁]; rw [hI_empty, Set.inter_empty]
        have hA₂_empty : A₂ = ∅ := by dsimp only [A₂]; rw [hI_empty, Set.inter_empty]
        rw [hA₁_empty, hA₂_empty, Set.inter_self, Set.inter_self]
      · have hI_sing : I = {v} := by dsimp only [I, J]; rw [hJ_sing, convexHull_singleton]
        exact hHullInterPair v v A₁ A₂
          (fun z hz => by have := hz.2; rw [hI_sing] at this; exact Or.inl this)
          (fun z hz => by have := hz.2; rw [hI_sing] at this; exact Or.inl this)
      · have hI_seg : I = segment ℝ p q := by dsimp only [I, J]; rw [hJ_pair, convexHull_pair]
        have hp_J : p ∈ J := by dsimp only [J]; rw [hJ_pair]; simp
        have hq_J : q ∈ J := by dsimp only [J]; rw [hJ_pair]; simp
        by_cases hCross : h p * h q < 0
        · refine hSplitSegInter p q A₁ A₂ hCross ?_ ?_ ?_ ?_
          · intro z hz
            have hz' : z ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ segment ℝ p q :=
              ⟨hz.1, hI_seg ▸ hz.2⟩
            rcases hVertInSeg ht₁ hτ₁_in hp_J.1 hq_J.1 hpq hz' with (rfl | rfl) | ⟨_, rfl⟩
            · simp
            · simp
            · simp
          · intro z hz
            have hz' : z ∈ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ segment ℝ p q :=
              ⟨hz.1, hI_seg ▸ hz.2⟩
            rcases hVertInSeg ht₂ hτ₂_in hp_J.2 hq_J.2 hpq hz' with (rfl | rfl) | ⟨_, rfl⟩
            · simp
            · simp
            · simp
          · rcases hSign₁ with hle | hge
            · exact Or.inl fun y hy => hle y (subset_convexHull ℝ _ hy.1)
            · exact Or.inr fun y hy => hge y (subset_convexHull ℝ _ hy.1)
          · rcases hSign₂ with hle | hge
            · exact Or.inl fun y hy => hle y (subset_convexHull ℝ _ hy.1)
            · exact Or.inr fun y hy => hge y (subset_convexHull ℝ _ hy.1)
        · refine hHullInterPair p q A₁ A₂ ?_ ?_
          · intro z hz
            have hz' : z ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ segment ℝ p q :=
              ⟨hz.1, hI_seg ▸ hz.2⟩
            rcases hVertInSeg ht₁ hτ₁_in hp_J.1 hq_J.1 hpq hz' with h_pq | ⟨hcr, _⟩
            · exact h_pq
            · exact absurd hcr hCross
          · intro z hz
            have hz' : z ∈ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ segment ℝ p q :=
              ⟨hz.1, hI_seg ▸ hz.2⟩
            rcases hVertInSeg ht₂ hτ₂_in hp_J.2 hq_J.2 hpq hz' with h_pq | ⟨hcr, _⟩
            · exact h_pq
            · exact absurd hcr hCross

  exact ⟨hNodup₁, hDirNodup₁, hInter₁⟩


theorem cut_surf_by_plane_preserves_vertex_fans : ∀ (w : R3) (b : ℝ) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S₁ := cutSurfByPlane w b S;
       ∀ v ∈ annSurfVerts S₁, IsValidVertexFan (annLinkArrows S₁ v) v) :=
by
 have part1_rigidity (w : R3) (b : ℝ) (S : List AnnTri3) (hS : IsOrientedTriSurf2 S) :
    (∀ p q : R3, edgeRoot w b p q = edgeRoot w b q p) ∧
    (∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) ∧
    (∀ t₁ ∈ S, ∀ t₂ ∈ S,
      ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} → t₁ = t₂) ∧
    (∀ t ∈ S, ∀ p ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∀ q ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      (inner ℝ w p - b) * (inner ℝ w q - b) < 0 → edgeRoot w b p q ∉ annSurfVerts S) ∧
    (∀ t₁ ∈ S, ∀ p₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3), ∀ q₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3),
      ∀ t₂ ∈ S, ∀ p₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3), ∀ q₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3),
      (inner ℝ w p₁ - b) * (inner ℝ w q₁ - b) < 0 →
      (inner ℝ w p₂ - b) * (inner ℝ w q₂ - b) < 0 →
      edgeRoot w b p₁ q₁ = edgeRoot w b p₂ q₂ →
      (p₁ = p₂ ∧ q₁ = q₂) ∨ (p₁ = q₂ ∧ q₁ = p₂)) ∧
    (∀ v ∈ annSurfVerts (cutSurfByPlane w b S),
      v ∈ annSurfVerts S ∨
      ∃ p q : R3, (p, q) ∈ annDirEdges S ∧
        (inner ℝ w p - b) * (inner ℝ w q - b) < 0 ∧ v = edgeRoot w b p q) := by
  obtain ⟨hNodupS, hDirNodup, hNC_all, hInter, hFans⟩ := hS
  have hDecT : ∀ (P : Prop) (inst : Decidable P), P → @decide P inst = true :=
    fun _ _ hp => decide_eq_true hp
  have hDecF : ∀ (P : Prop) (inst : Decidable P), ¬ P → @decide P inst = false :=
    fun _ _ hnp => decide_eq_false hnp
  have hMemVerts : ∀ (K : List AnnTri3) (z : R3),
      z ∈ annSurfVerts K ↔ ∃ t ∈ K, z ∈ ([t.1, t.2.1, t.2.2] : List R3) := by
    intro K z
    classical
    simp [annSurfVerts]
  have hLexTot : ∀ p q : R3, lexLeR3 p q ∨ lexLeR3 q p := by
    intro p q
    dsimp only [lexLeR3]
    rcases lt_trichotomy (p 0) (q 0) with h0 | h0 | h0
    · exact Or.inl (Or.inl h0)
    · rcases lt_trichotomy (p 1) (q 1) with h1 | h1 | h1
      · exact Or.inl (Or.inr ⟨h0, Or.inl h1⟩)
      · rcases le_total (p 2) (q 2) with h2 | h2
        · exact Or.inl (Or.inr ⟨h0, Or.inr ⟨h1, h2⟩⟩)
        · exact Or.inr (Or.inr ⟨h0.symm, Or.inr ⟨h1.symm, h2⟩⟩)
      · exact Or.inr (Or.inr ⟨h0.symm, Or.inl h1⟩)
    · exact Or.inr (Or.inl h0)
  have hLexAnti : ∀ p q : R3, lexLeR3 p q → lexLeR3 q p → p = q := by
    intro p q hpq hqp
    dsimp only [lexLeR3] at hpq hqp
    have h0 : p 0 = q 0 := by
      rcases hpq with h | ⟨h, _⟩ <;> rcases hqp with h' | ⟨h', _⟩ <;> linarith
    have h1 : p 1 = q 1 := by
      rcases hpq with h | ⟨_, h | ⟨h, _⟩⟩ <;> rcases hqp with h' | ⟨_, h' | ⟨h', _⟩⟩ <;> linarith
    have h2 : p 2 = q 2 := by
      rcases hpq with h | ⟨_, h | ⟨_, h⟩⟩ <;> rcases hqp with h' | ⟨_, h' | ⟨_, h'⟩⟩ <;> linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hSymm : ∀ p q : R3, edgeRoot w b p q = edgeRoot w b q p := by
    intro p q
    by_cases hpq_eq : p = q
    · subst hpq_eq; rfl
    · rcases hLexTot p q with hpq | hqp
      · have hnqp : ¬ lexLeR3 q p := fun h => hpq_eq (hLexAnti p q hpq h)
        dsimp only [edgeRoot]
        simp only [hDecT _ _ hpq, hDecF _ _ hnqp, Bool.false_eq_true, ↓reduceIte]
      · have hnpq : ¬ lexLeR3 p q := fun h => hpq_eq (hLexAnti p q h hqp)
        dsimp only [edgeRoot]
        simp only [hDecF _ _ hnpq, hDecT _ _ hqp, Bool.false_eq_true, ↓reduceIte]
  have hRoot1D : ∀ a c : ℝ, a * c < 0 → 0 < -a / (c - a) ∧ -a / (c - a) < 1 := by
    intro a c hac
    have hne : a ≠ 0 := fun ha => by rw [ha, zero_mul] at hac; exact lt_irrefl 0 hac
    rcases lt_or_gt_of_ne hne with ha_neg | ha_pos
    · have hc_pos : 0 < c := by nlinarith
      have hden : 0 < c - a := by linarith
      exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
    · have hc_neg : c < 0 := by nlinarith
      have hden : 0 < a - c := by linarith
      have hrew : -a / (c - a) = a / (a - c) := by
        rw [show c - a = -(a - c) by ring, neg_div_neg_eq]
      rw [hrew]
      exact ⟨div_pos ha_pos hden, (div_lt_one hden).mpr (by linarith)⟩
  have hRootWeight : ∀ p q : R3, (inner ℝ w p - b) * (inner ℝ w q - b) < 0 →
      ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ edgeRoot w b p q = (1 - μ) • p + μ • q := by
    intro p q hpq
    by_cases hlex : lexLeR3 p q
    · obtain ⟨h0, h1⟩ := hRoot1D (inner ℝ w p - b) (inner ℝ w q - b) hpq
      refine ⟨-(inner ℝ w p - b) / ((inner ℝ w q - b) - (inner ℝ w p - b)), h0, h1, ?_⟩
      dsimp only [edgeRoot]
      simp only [hDecT _ _ hlex, ↓reduceIte]
    · have hqp : (inner ℝ w q - b) * (inner ℝ w p - b) < 0 := by linarith
      obtain ⟨h0, h1⟩ := hRoot1D (inner ℝ w q - b) (inner ℝ w p - b) hqp
      let lam := -(inner ℝ w q - b) / ((inner ℝ w p - b) - (inner ℝ w q - b))
      refine ⟨1 - lam, by dsimp [lam]; linarith, by dsimp [lam]; linarith, ?_⟩
      dsimp only [edgeRoot]
      simp only [hDecF _ _ hlex, Bool.false_eq_true, ↓reduceIte]
      rw [sub_sub_cancel, add_comm]
  have hDistNC : ∀ A B C : R3, ¬ Collinear ℝ ({A, B, C} : Set R3) →
      A ≠ B ∧ B ≠ C ∧ C ≠ A := by
    intro A B C hNC
    refine ⟨?_, ?_, ?_⟩
    · intro hAB
      have hEq : ({A, B, C} : Set R3) = {B, C} := by ext z; simp [hAB]
      rw [hEq] at hNC
      exact hNC (collinear_pair ℝ B C)
    · intro hBC
      have hEq : ({A, B, C} : Set R3) = {A, C} := by ext z; simp [hBC]
      rw [hEq] at hNC
      exact hNC (collinear_pair ℝ A C)
    · intro hCA
      have hEq : ({A, B, C} : Set R3) = {A, B} := by ext z; simp [hCA, or_comm]
      rw [hEq] at hNC
      exact hNC (collinear_pair ℝ A B)
  have hDist : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
    fun t ht => hDistNC t.1 t.2.1 t.2.2 (hNC_all t ht)
  have hBaryUniq : ∀ A B C : R3, ¬ Collinear ℝ ({A, B, C} : Set R3) →
      ∀ w₀ w₁ w₂ u₀ u₁ u₂ : ℝ,
        w₀ + w₁ + w₂ = 1 → u₀ + u₁ + u₂ = 1 →
        w₀ • A + w₁ • B + w₂ • C = u₀ • A + u₁ • B + u₂ • C →
        w₀ = u₀ ∧ w₁ = u₁ ∧ w₂ = u₂ := by
    intro A B C hNC w₀ w₁ w₂ u₀ u₁ u₂ hw hu hEq
    have hCoord : ∀ i : Fin 3,
        (w₁ - u₁) * (B i - A i) + (w₂ - u₂) * (C i - A i) = 0 := by
      intro i
      have hi : (w₀ • A + w₁ • B + w₂ • C) i = (u₀ • A + u₁ • B + u₂ • C) i :=
        congrArg (fun x : R3 => x i) hEq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      have hw0 : w₀ = 1 - w₁ - w₂ := by linarith
      have hu0 : u₀ = 1 - u₁ - u₂ := by linarith
      rw [hw0, hu0] at hi
      linarith
    have hw1 : w₁ = u₁ := by
      by_contra h1
      have hne : w₁ - u₁ ≠ 0 := sub_ne_zero.mpr h1
      let d : ℝ := -(w₂ - u₂) / (w₁ - u₁)
      have hB : d • (C - A) + A = B := by
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, d]
        have hc := hCoord i
        field_simp [hne]
        linarith
      apply hNC
      rw [collinear_iff_of_mem (show A ∈ ({A, B, C} : Set R3) by simp)]
      refine ⟨C - A, fun x hx => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨d, by rw [vadd_eq_add, hB]⟩
      · exact ⟨1, by simp [vadd_eq_add]⟩
    have hw2 : w₂ = u₂ := by
      by_contra h2
      have hne : w₂ - u₂ ≠ 0 := sub_ne_zero.mpr h2
      let d : ℝ := -(w₁ - u₁) / (w₂ - u₂)
      have hC : d • (B - A) + A = C := by
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, d]
        have hc := hCoord i
        field_simp [hne]
        linarith
      apply hNC
      rw [collinear_iff_of_mem (show A ∈ ({A, B, C} : Set R3) by simp)]
      refine ⟨B - A, fun x hx => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [vadd_eq_add]⟩
      · exact ⟨d, by rw [vadd_eq_add, hC]⟩
    exact ⟨by linarith, hw1, hw2⟩
  have hHullSupp : ∀ (A B C : R3) (F : Set R3), F ⊆ ({A, B, C} : Set R3) →
      ∀ x ∈ convexHull ℝ F,
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          (0 < w₀ → A ∈ F) ∧ (0 < w₁ → B ∈ F) ∧ (0 < w₂ → C ∈ F) ∧
          x = w₀ • A + w₁ • B + w₂ • C := by
    intro A B C F hF
    let R : Set R3 := {x | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      (0 < w₀ → A ∈ F) ∧ (0 < w₁ → B ∈ F) ∧ (0 < w₂ → C ∈ F) ∧
      x = w₀ • A + w₁ • B + w₂ • C}
    have hSub : F ⊆ R := by
      intro z hz
      have hz3 := hF hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz3
      rcases hz3 with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
          fun _ => hz, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
          fun h => absurd h (lt_irrefl 0), fun _ => hz, fun h => absurd h (lt_irrefl 0), by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
          fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun _ => hz, by simp⟩
    have hConv : Convex ℝ R := by
      rintro x ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hws, hs₀, hs₁, hs₂, rfl⟩
             y ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hus, ht₀, ht₁, ht₂, rfl⟩ a c ha hc hac
      refine ⟨a * w₀ + c * u₀, a * w₁ + c * u₁, a * w₂ + c * u₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
      · intro hp
        by_cases hw : 0 < w₀
        · exact hs₀ hw
        · exact ht₀ (by nlinarith)
      · intro hp
        by_cases hw : 0 < w₁
        · exact hs₁ hw
        · exact ht₁ (by nlinarith)
      · intro hp
        by_cases hw : 0 < w₂
        · exact hs₂ hw
        · exact ht₂ (by nlinarith)
      · ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    exact fun x hx => convexHull_min hSub hConv hx
  have hTwoPtBary : ∀ (A B C p q : R3) (μ : ℝ),
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      p ∈ ({A, B, C} : Set R3) → q ∈ ({A, B, C} : Set R3) →
      p ≠ q → 0 < μ → μ < 1 →
      ∃ u₀ u₁ u₂ : ℝ, u₀ + u₁ + u₂ = 1 ∧
        (1 - μ) • p + μ • q = u₀ • A + u₁ • B + u₂ • C ∧
        u₀ < 1 ∧ u₁ < 1 ∧ u₂ < 1 ∧
        (0 < u₀ ↔ A = p ∨ A = q) ∧
        (0 < u₁ ↔ B = p ∨ B = q) ∧
        (0 < u₂ ↔ C = p ∨ C = q) := by
    intro A B C p q μ hNC hp hq hpq hμ0 hμ1
    obtain ⟨hAB, hBC, hCA⟩ := hDistNC A B C hNC
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · refine ⟨1 - μ, μ, 0, by ring, by simp, by linarith, hμ1, by norm_num, ?_, ?_, ?_⟩
      · exact ⟨fun _ => Or.inl rfl, fun _ => by linarith⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => hμ0⟩
      · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => h.elim (fun e => False.elim (hCA e)) (fun e => False.elim (hBC e.symm))⟩
    · refine ⟨1 - μ, 0, μ, by ring, by simp, by linarith, by norm_num, hμ1, ?_, ?_, ?_⟩
      · exact ⟨fun _ => Or.inl rfl, fun _ => by linarith⟩
      · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => h.elim (fun e => False.elim (hAB e.symm)) (fun e => False.elim (hBC e))⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => hμ0⟩
    · refine ⟨μ, 1 - μ, 0, by ring, by simp [add_comm], hμ1, by linarith, by norm_num, ?_, ?_, ?_⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => hμ0⟩
      · exact ⟨fun _ => Or.inl rfl, fun _ => by linarith⟩
      · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => h.elim (fun e => False.elim (hBC e.symm)) (fun e => False.elim (hCA e))⟩
    · exact absurd rfl hpq
    · refine ⟨0, 1 - μ, μ, by ring, by simp, by norm_num, by linarith, hμ1, ?_, ?_, ?_⟩
      · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => h.elim (fun e => False.elim (hAB e)) (fun e => False.elim (hCA e.symm))⟩
      · exact ⟨fun _ => Or.inl rfl, fun _ => by linarith⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => hμ0⟩
    · refine ⟨μ, 0, 1 - μ, by ring, by simp [add_comm], hμ1, by norm_num, by linarith, ?_, ?_, ?_⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => hμ0⟩
      · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => h.elim (fun e => False.elim (hBC e)) (fun e => False.elim (hAB e.symm))⟩
      · exact ⟨fun _ => Or.inl rfl, fun _ => by linarith⟩
    · refine ⟨0, μ, 1 - μ, by ring, by simp [add_comm], by norm_num, hμ1, by linarith, ?_, ?_, ?_⟩
      · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => h.elim (fun e => False.elim (hCA e.symm)) (fun e => False.elim (hAB e))⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => hμ0⟩
      · exact ⟨fun _ => Or.inl rfl, fun _ => by linarith⟩
    · exact absurd rfl hpq
  have hOpenEdge : ∀ t ∈ S, ∀ p ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      ∀ q ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      (inner ℝ w p - b) * (inner ℝ w q - b) < 0 →
      ∀ t' ∈ S, edgeRoot w b p q ∈ annTriSet t' →
        p ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) ∧ q ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
    intro t ht p hp q hq hcross t' ht' hMem'
    have hpq_ne : p ≠ q := fun heq => by
      rw [heq] at hcross
      exact not_le_of_gt hcross (mul_self_nonneg _)
    obtain ⟨μ, hμ0, hμ1, hRootEq⟩ := hRootWeight p q hcross
    have hMem_t : edgeRoot w b p q ∈ annTriSet t := by
      rw [hRootEq]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)
        (by linarith) (by linarith) (by ring)
    have hInInter : edgeRoot w b p q ∈ annTriSet t ∩ annTriSet t' := ⟨hMem_t, hMem'⟩
    rw [hInter t ht t' ht'] at hInInter
    obtain ⟨w₀, w₁, w₂, _, _, _, hws, hs₀, hs₁, hs₂, hComb⟩ :=
      hHullSupp t.1 t.2.1 t.2.2 _ Set.inter_subset_left _ hInInter
    obtain ⟨u₀, u₁, u₂, hus, huComb, _, _, _, hiff₀, hiff₁, hiff₂⟩ :=
      hTwoPtBary t.1 t.2.1 t.2.2 p q μ (hNC_all t ht) hp hq hpq_ne hμ0 hμ1
    rw [hRootEq] at hComb
    obtain ⟨rfl, rfl, rfl⟩ :=
      hBaryUniq t.1 t.2.1 t.2.2 (hNC_all t ht) w₀ w₁ w₂ u₀ u₁ u₂ hws hus (hComb.symm.trans huComb)
    have hInBoth : ∀ z ∈ ({t.1, t.2.1, t.2.2} : Set R3), (z = p ∨ z = q) →
        z ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
      intro z hz hzp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact (hs₀ (hiff₀.mpr hzp)).2
      · exact (hs₁ (hiff₁.mpr hzp)).2
      · exact (hs₂ (hiff₂.mpr hzp)).2
    exact ⟨hInBoth p hp (Or.inl rfl), hInBoth q hq (Or.inr rfl)⟩
  have hDisj : ∀ t ∈ S, ∀ p ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      ∀ q ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      (inner ℝ w p - b) * (inner ℝ w q - b) < 0 → edgeRoot w b p q ∉ annSurfVerts S := by
    intro t ht p hp q hq hcross hMemV
    rw [hMemVerts] at hMemV
    obtain ⟨t', ht', hvt'⟩ := hMemV
    have hpq_ne : p ≠ q := fun heq => by
      rw [heq] at hcross
      exact not_le_of_gt hcross (mul_self_nonneg _)
    obtain ⟨μ, hμ0, hμ1, hRootEq⟩ := hRootWeight p q hcross
    have hMem_t : edgeRoot w b p q ∈ annTriSet t := by
      rw [hRootEq]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)
        (by linarith) (by linarith) (by ring)
    have hvt'_set : edgeRoot w b p q ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvt'
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hvt'
    have hInInter : edgeRoot w b p q ∈ annTriSet t' ∩ annTriSet t :=
      ⟨subset_convexHull ℝ _ hvt'_set, hMem_t⟩
    rw [hInter t' ht' t ht] at hInInter
    obtain ⟨w₀, w₁, w₂, _, _, _, hws, hs₀, hs₁, hs₂, hComb'⟩ :=
      hHullSupp t'.1 t'.2.1 t'.2.2 _ Set.inter_subset_left _ hInInter
    have hIn_t : edgeRoot w b p q ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvt'_set
      rcases hvt'_set with hEq | hEq | hEq
      · have hU := hBaryUniq t'.1 t'.2.1 t'.2.2 (hNC_all t' ht') w₀ w₁ w₂ 1 0 0 hws (by norm_num)
          (by simpa [hEq] using hComb'.symm)
        rw [hEq]; exact (hs₀ (by linarith [hU.1])).2
      · have hU := hBaryUniq t'.1 t'.2.1 t'.2.2 (hNC_all t' ht') w₀ w₁ w₂ 0 1 0 hws (by norm_num)
          (by simpa [hEq] using hComb'.symm)
        rw [hEq]; exact (hs₁ (by linarith [hU.2.1])).2
      · have hU := hBaryUniq t'.1 t'.2.1 t'.2.2 (hNC_all t' ht') w₀ w₁ w₂ 0 0 1 hws (by norm_num)
          (by simpa [hEq] using hComb'.symm)
        rw [hEq]; exact (hs₂ (by linarith [hU.2.2])).2
    obtain ⟨u₀, u₁, u₂, hus, huComb, hu0_lt, hu1_lt, hu2_lt, _, _, _⟩ :=
      hTwoPtBary t.1 t.2.1 t.2.2 p q μ (hNC_all t ht) hp hq hpq_ne hμ0 hμ1
    rw [← hRootEq] at huComb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hIn_t
    rcases hIn_t with hEq | hEq | hEq
    · have hU := hBaryUniq t.1 t.2.1 t.2.2 (hNC_all t ht) u₀ u₁ u₂ 1 0 0 hus (by norm_num)
        (by simpa [hEq] using huComb.symm)
      linarith [hU.1]
    · have hU := hBaryUniq t.1 t.2.1 t.2.2 (hNC_all t ht) u₀ u₁ u₂ 0 1 0 hus (by norm_num)
        (by simpa [hEq] using huComb.symm)
      linarith [hU.2.1]
    · have hU := hBaryUniq t.1 t.2.1 t.2.2 (hNC_all t ht) u₀ u₁ u₂ 0 0 1 hus (by norm_num)
        (by simpa [hEq] using huComb.symm)
      linarith [hU.2.2]
  have hInj : ∀ t₁ ∈ S, ∀ p₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3),
      ∀ q₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3),
      ∀ t₂ ∈ S, ∀ p₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3),
      ∀ q₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3),
      (inner ℝ w p₁ - b) * (inner ℝ w q₁ - b) < 0 →
      (inner ℝ w p₂ - b) * (inner ℝ w q₂ - b) < 0 →
      edgeRoot w b p₁ q₁ = edgeRoot w b p₂ q₂ →
      (p₁ = p₂ ∧ q₁ = q₂) ∨ (p₁ = q₂ ∧ q₁ = p₂) := by
    intro t₁ ht₁ p₁ hp₁ q₁ hq₁ t₂ ht₂ p₂ hp₂ q₂ hq₂ hc₁ hc₂ hRootEq
    have hne₁ : p₁ ≠ q₁ := fun heq => by rw [heq] at hc₁; exact not_le_of_gt hc₁ (mul_self_nonneg _)
    have hne₂ : p₂ ≠ q₂ := fun heq => by rw [heq] at hc₂; exact not_le_of_gt hc₂ (mul_self_nonneg _)
    obtain ⟨μ₁, hμ₁0, hμ₁1, hEq₁⟩ := hRootWeight p₁ q₁ hc₁
    obtain ⟨μ₂, hμ₂0, hμ₂1, hEq₂⟩ := hRootWeight p₂ q₂ hc₂
    have hMem₁ : edgeRoot w b p₁ q₁ ∈ annTriSet t₁ := by
      rw [hEq₁]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp₁) (subset_convexHull ℝ _ hq₁)
        (by linarith) (by linarith) (by ring)
    have hMem₁' : edgeRoot w b p₂ q₂ ∈ annTriSet t₁ := hRootEq ▸ hMem₁
    obtain ⟨hp₂_t₁, hq₂_t₁⟩ := hOpenEdge t₂ ht₂ p₂ hp₂ q₂ hq₂ hc₂ t₁ ht₁ hMem₁'
    obtain ⟨u₀, u₁, u₂, hus, huComb, _, _, _, hu0, hu1, hu2⟩ :=
      hTwoPtBary t₁.1 t₁.2.1 t₁.2.2 p₁ q₁ μ₁ (hNC_all t₁ ht₁) hp₁ hq₁ hne₁ hμ₁0 hμ₁1
    obtain ⟨v₀, v₁, v₂, hvs, hvComb, _, _, _, hv0, hv1, hv2⟩ :=
      hTwoPtBary t₁.1 t₁.2.1 t₁.2.2 p₂ q₂ μ₂ (hNC_all t₁ ht₁) hp₂_t₁ hq₂_t₁ hne₂ hμ₂0 hμ₂1
    have hSameComb : u₀ • t₁.1 + u₁ • t₁.2.1 + u₂ • t₁.2.2 =
        v₀ • t₁.1 + v₁ • t₁.2.1 + v₂ • t₁.2.2 := by
      rw [← huComb, ← hEq₁, hRootEq, hEq₂, hvComb]
    obtain ⟨rfl, rfl, rfl⟩ :=
      hBaryUniq t₁.1 t₁.2.1 t₁.2.2 (hNC_all t₁ ht₁) u₀ u₁ u₂ v₀ v₁ v₂ hus hvs hSameComb
    have hSupportEq : ∀ z ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3),
        (z = p₁ ∨ z = q₁) ↔ (z = p₂ ∨ z = q₂) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact hu0.symm.trans hv0
      · exact hu1.symm.trans hv1
      · exact hu2.symm.trans hv2
    have hp₁_in : p₁ = p₂ ∨ p₁ = q₂ := (hSupportEq p₁ hp₁).mp (Or.inl rfl)
    have hq₁_in : q₁ = p₂ ∨ q₁ = q₂ := (hSupportEq q₁ hq₁).mp (Or.inr rfl)
    rcases hp₁_in with rfl | rfl
    · rcases hq₁_in with hq | rfl
      · exact absurd hq.symm hne₁
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hq₁_in with rfl | hq
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd hq.symm hne₁
  have hModSucc : ∀ {a k : ℕ}, a < k →
      (a + 1) % k = a + 1 ∨ (a + 1 = k ∧ (a + 1) % k = 0) := by
    intro a k hak
    by_cases hlt : a + 1 < k
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · have heq : a + 1 = k := by omega
      exact Or.inr ⟨heq, by rw [heq, Nat.mod_self]⟩
  have hFanNoOpp : ∀ (arrows : List (R3 × R3)) (v x y : R3),
      IsValidVertexFan arrows v → (x, y) ∈ arrows → (y, x) ∈ arrows → False := by
    rintro arrows v x y ⟨us, hNodup, _, hBranch⟩ hxy hyx
    rcases hBranch with ⟨hk, hPerm⟩ | ⟨hk, hPerm⟩
    · rw [hPerm.mem_iff] at hxy hyx
      rcases List.mem_map.mp hxy with ⟨i, _, hi⟩
      rcases List.mem_map.mp hyx with ⟨j, _, hj⟩
      have hi1 : us[i.val] = x := (Prod.mk.inj hi).1
      have hi2 : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = y := (Prod.mk.inj hi).2
      have hj1 : us[j.val] = y := (Prod.mk.inj hj).1
      have hj2 : us[(j.val + 1) % us.length]'(Nat.mod_lt _ (by omega)) = x := (Prod.mk.inj hj).2
      have hij1 : i.val = (j.val + 1) % us.length :=
        (hNodup.getElem_inj_iff).mp (hi1.trans hj2.symm)
      have hij2 : j.val = (i.val + 1) % us.length :=
        (hNodup.getElem_inj_iff).mp (hj1.trans hi2.symm)
      have hi_lt : i.val < us.length := i.isLt
      have hj_lt : j.val < us.length := j.isLt
      rcases hModSucc hi_lt with hm1 | ⟨he1, hm1⟩ <;>
        rcases hModSucc hj_lt with hm2 | ⟨he2, hm2⟩ <;> omega
    · rw [hPerm.mem_iff] at hxy hyx
      rcases List.mem_map.mp hxy with ⟨i, _, hi⟩
      rcases List.mem_map.mp hyx with ⟨j, _, hj⟩
      have hi1 : us[i.val] = x := (Prod.mk.inj hi).1
      have hi2 : us[i.val + 1] = y := (Prod.mk.inj hi).2
      have hj1 : us[j.val] = y := (Prod.mk.inj hj).1
      have hj2 : us[j.val + 1] = x := (Prod.mk.inj hj).2
      have hij1 : i.val = j.val + 1 :=
        (hNodup.getElem_inj_iff).mp (hi1.trans hj2.symm)
      have hij2 : j.val = i.val + 1 :=
        (hNodup.getElem_inj_iff).mp (hj1.trans hi2.symm)
      omega
  have hFlatMapUniq : ∀ {α β : Type} {L : List α} {f : α → List β},
      (L.flatMap f).Nodup → ∀ {a₁ a₂ : α} {e : β},
      a₁ ∈ L → a₂ ∈ L → e ∈ f a₁ → e ∈ f a₂ → a₁ = a₂ := by
    intro α β L f
    induction L with
    | nil => intro _ _ _ _ h1; nomatch h1
    | cons x xs ih =>
        intro hNod a₁ a₂ e ha₁ ha₂ he₁ he₂
        rw [List.flatMap_cons, List.nodup_append] at hNod
        obtain ⟨_, hNod_xs, hDisj_x⟩ := hNod
        rcases List.mem_cons.mp ha₁ with rfl | hm₁ <;>
          rcases List.mem_cons.mp ha₂ with rfl | hm₂
        · rfl
        · exfalso
          exact hDisj_x e he₁ e (List.mem_flatMap.mpr ⟨a₂, hm₂, he₂⟩) rfl
        · exfalso
          exact hDisj_x e he₂ e (List.mem_flatMap.mpr ⟨a₁, hm₁, he₁⟩) rfl
        · exact ih hNod_xs hm₁ hm₂ he₁ he₂
  have hNoPillow : ∀ t₁ ∈ S, ∀ t₂ ∈ S,
      ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} → t₁ = t₂ := by
    rintro ⟨a, c, d⟩ ht₁ ⟨x, y, z⟩ ht₂ hSetEq
    obtain ⟨hac, hcd, hda⟩ := hDist (a, c, d) ht₁
    dsimp only at hac hcd hda
    obtain ⟨hxy, hyz, hzx⟩ := hDist (x, y, z) ht₂
    dsimp only at hxy hyz hzx
    have hx_in : x = a ∨ x = c ∨ x = d := by
      have hx : x ∈ ({a, c, d} : Set R3) := by rw [hSetEq]; simp
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
    have hy_in : y = a ∨ y = c ∨ y = d := by
      have hy : y ∈ ({a, c, d} : Set R3) := by rw [hSetEq]; simp
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy
    have hz_in : z = a ∨ z = c ∨ z = d := by
      have hz : z ∈ ({a, c, d} : Set R3) := by rw [hSetEq]; simp
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz
    have ha_vert : a ∈ annSurfVerts S :=
      (hMemVerts S a).mpr ⟨(a, c, d), ht₁, by simp⟩
    have ha_cd : (c, d) ∈ annLinkArrows S a := by
      dsimp only [annLinkArrows]
      rw [List.mem_filterMap]
      exact ⟨(a, c, d), ht₁, by simp⟩
    rcases hx_in with hx | hx | hx <;> subst x <;>
      rcases hy_in with hy | hy | hy <;> subst y <;>
      rcases hz_in with hz | hz | hz <;> subst z
    all_goals try exact absurd rfl hxy
    all_goals try exact absurd rfl hyz
    all_goals try exact absurd rfl hzx
    · rfl
    · exfalso
      have ha_dc : (d, c) ∈ annLinkArrows S a := by
        dsimp only [annLinkArrows]
        rw [List.mem_filterMap]
        exact ⟨(a, d, c), ht₂, by simp⟩
      exact hFanNoOpp _ a c d (hFans a ha_vert) ha_cd ha_dc
    · exfalso
      have ha_dc : (d, c) ∈ annLinkArrows S a := by
        dsimp only [annLinkArrows]
        rw [List.mem_filterMap]
        exact ⟨(c, a, d), ht₂, by simp [hac]⟩
      exact hFanNoOpp _ a c d (hFans a ha_vert) ha_cd ha_dc
    · exact hFlatMapUniq hDirNodup ht₁ ht₂ (e := (a, c)) (by simp) (by simp)
    · exact hFlatMapUniq hDirNodup ht₁ ht₂ (e := (a, c)) (by simp) (by simp)
    · exfalso
      have ha_dc : (d, c) ∈ annLinkArrows S a := by
        dsimp only [annLinkArrows]
        rw [List.mem_filterMap]
        exact ⟨(d, c, a), ht₂, by simp [hac, hda.symm]⟩
      exact hFanNoOpp _ a c d (hFans a ha_vert) ha_cd ha_dc
  have hVerts : ∀ v ∈ annSurfVerts (cutSurfByPlane w b S),
      v ∈ annSurfVerts S ∨
      ∃ p q : R3, (p, q) ∈ annDirEdges S ∧
        (inner ℝ w p - b) * (inner ℝ w q - b) < 0 ∧ v = edgeRoot w b p q := by
    intro v hv
    rw [hMemVerts] at hv
    obtain ⟨τ, hτ_cut, hv_τ⟩ := hv
    rcases List.mem_flatMap.mp hτ_cut with ⟨⟨p₀, p₁, p₂⟩, ht, hτ⟩
    have hp₀_V : p₀ ∈ annSurfVerts S := (hMemVerts S p₀).mpr ⟨(p₀, p₁, p₂), ht, by simp⟩
    have hp₁_V : p₁ ∈ annSurfVerts S := (hMemVerts S p₁).mpr ⟨(p₀, p₁, p₂), ht, by simp⟩
    have hp₂_V : p₂ ∈ annSurfVerts S := (hMemVerts S p₂).mpr ⟨(p₀, p₁, p₂), ht, by simp⟩
    have he₀₁ : (p₀, p₁) ∈ annDirEdges S :=
      List.mem_flatMap.mpr ⟨(p₀, p₁, p₂), ht, by simp⟩
    have he₁₂ : (p₁, p₂) ∈ annDirEdges S :=
      List.mem_flatMap.mpr ⟨(p₀, p₁, p₂), ht, by simp⟩
    have he₂₀ : (p₂, p₀) ∈ annDirEdges S :=
      List.mem_flatMap.mpr ⟨(p₀, p₁, p₂), ht, by simp⟩
    let h : R3 → ℝ := fun x => inner ℝ w x - b
    by_cases hB1 : (0 ≤ h p₀ ∧ 0 ≤ h p₁ ∧ 0 ≤ h p₂) ∨ (h p₀ ≤ 0 ∧ h p₁ ≤ 0 ∧ h p₂ ≤ 0)
    · dsimp only [cutTriByPlane] at hτ
      rw [hDecT _ _ hB1] at hτ
      simp only [↓reduceIte, List.mem_singleton] at hτ
      subst hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_τ
      rcases hv_τ with rfl | rfl | rfl
      · exact Or.inl hp₀_V
      · exact Or.inl hp₁_V
      · exact Or.inl hp₂_V
    · by_cases hB2 : h p₀ = 0
      · have hc₁₂ : h p₁ * h p₂ < 0 := by
          by_contra hc
          apply hB1
          rcases le_or_gt 0 (h p₁) with hp₁ | hp₁
          · rcases le_or_gt 0 (h p₂) with hp₂ | hp₂
            · exact Or.inl ⟨le_of_eq hB2.symm, hp₁, hp₂⟩
            · have hp₁0 : h p₁ = 0 := by nlinarith
              exact Or.inr ⟨le_of_eq hB2, le_of_eq hp₁0, le_of_lt hp₂⟩
          · rcases le_or_gt (h p₂) 0 with hp₂ | hp₂
            · exact Or.inr ⟨le_of_eq hB2, le_of_lt hp₁, hp₂⟩
            · exfalso; nlinarith
        dsimp only [cutTriByPlane] at hτ
        rw [hDecF _ _ hB1, hDecT _ _ hB2] at hτ
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_τ <;>
          rcases hv_τ with rfl | rfl | rfl
        · exact Or.inl hp₀_V
        · exact Or.inl hp₁_V
        · exact Or.inr ⟨p₁, p₂, he₁₂, hc₁₂, rfl⟩
        · exact Or.inl hp₀_V
        · exact Or.inr ⟨p₁, p₂, he₁₂, hc₁₂, rfl⟩
        · exact Or.inl hp₂_V
      · by_cases hB3 : h p₁ = 0
        · have hc₂₀ : h p₂ * h p₀ < 0 := by
            by_contra hc
            apply hB1
            rcases lt_or_gt_of_ne hB2 with hp₀ | hp₀ <;>
              rcases le_or_gt 0 (h p₂) with hp₂ | hp₂
            · have hp₂0 : h p₂ = 0 := by nlinarith
              exact Or.inr ⟨le_of_lt hp₀, le_of_eq hB3, le_of_eq hp₂0⟩
            · exact Or.inr ⟨le_of_lt hp₀, le_of_eq hB3, le_of_lt hp₂⟩
            · exact Or.inl ⟨le_of_lt hp₀, le_of_eq hB3.symm, hp₂⟩
            · exfalso; nlinarith
          dsimp only [cutTriByPlane] at hτ
          rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecT _ _ hB3] at hτ
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
          rcases hτ with rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_τ <;>
            rcases hv_τ with rfl | rfl | rfl
          · exact Or.inl hp₁_V
          · exact Or.inl hp₂_V
          · exact Or.inr ⟨p₂, p₀, he₂₀, hc₂₀, rfl⟩
          · exact Or.inl hp₁_V
          · exact Or.inr ⟨p₂, p₀, he₂₀, hc₂₀, rfl⟩
          · exact Or.inl hp₀_V
        · by_cases hB4 : h p₂ = 0
          · have hc₀₁ : h p₀ * h p₁ < 0 := by
              by_contra hc
              apply hB1
              rcases lt_or_gt_of_ne hB2 with hp₀ | hp₀ <;>
                rcases lt_or_gt_of_ne hB3 with hp₁ | hp₁
              · exact Or.inr ⟨le_of_lt hp₀, le_of_lt hp₁, le_of_eq hB4⟩
              · exfalso; nlinarith
              · exfalso; nlinarith
              · exact Or.inl ⟨le_of_lt hp₀, le_of_lt hp₁, le_of_eq hB4.symm⟩
            dsimp only [cutTriByPlane] at hτ
            rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecT _ _ hB4] at hτ
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
            rcases hτ with rfl | rfl <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_τ <;>
              rcases hv_τ with rfl | rfl | rfl
            · exact Or.inl hp₂_V
            · exact Or.inl hp₀_V
            · exact Or.inr ⟨p₀, p₁, he₀₁, hc₀₁, rfl⟩
            · exact Or.inl hp₂_V
            · exact Or.inr ⟨p₀, p₁, he₀₁, hc₀₁, rfl⟩
            · exact Or.inl hp₁_V
          · by_cases hB5 : h p₀ * h p₁ < 0 ∧ h p₀ * h p₂ < 0
            · dsimp only [cutTriByPlane] at hτ
              rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecF _ _ hB4, hDecT _ _ hB5] at hτ
              simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
              rcases hτ with rfl | rfl | rfl <;>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_τ <;>
                rcases hv_τ with rfl | rfl | rfl
              · exact Or.inl hp₀_V
              · exact Or.inr ⟨p₀, p₁, he₀₁, hB5.1, rfl⟩
              · exact Or.inr ⟨p₂, p₀, he₂₀, by linarith [hB5.2], hSymm p₀ p₂⟩
              · exact Or.inr ⟨p₀, p₁, he₀₁, hB5.1, rfl⟩
              · exact Or.inl hp₁_V
              · exact Or.inl hp₂_V
              · exact Or.inr ⟨p₀, p₁, he₀₁, hB5.1, rfl⟩
              · exact Or.inl hp₂_V
              · exact Or.inr ⟨p₂, p₀, he₂₀, by linarith [hB5.2], hSymm p₀ p₂⟩
            · by_cases hB6 : h p₁ * h p₂ < 0 ∧ h p₁ * h p₀ < 0
              · dsimp only [cutTriByPlane] at hτ
                rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecF _ _ hB4,
                    hDecF _ _ hB5, hDecT _ _ hB6] at hτ
                simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
                rcases hτ with rfl | rfl | rfl <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_τ <;>
                  rcases hv_τ with rfl | rfl | rfl
                · exact Or.inl hp₁_V
                · exact Or.inr ⟨p₁, p₂, he₁₂, hB6.1, rfl⟩
                · exact Or.inr ⟨p₀, p₁, he₀₁, by linarith [hB6.2], hSymm p₁ p₀⟩
                · exact Or.inr ⟨p₁, p₂, he₁₂, hB6.1, rfl⟩
                · exact Or.inl hp₂_V
                · exact Or.inl hp₀_V
                · exact Or.inr ⟨p₁, p₂, he₁₂, hB6.1, rfl⟩
                · exact Or.inl hp₀_V
                · exact Or.inr ⟨p₀, p₁, he₀₁, by linarith [hB6.2], hSymm p₁ p₀⟩
              · have hB7 : h p₂ * h p₀ < 0 ∧ h p₂ * h p₁ < 0 := by
                  rcases lt_or_gt_of_ne hB2 with hp₀ | hp₀ <;>
                    rcases lt_or_gt_of_ne hB3 with hp₁ | hp₁ <;>
                    rcases lt_or_gt_of_ne hB4 with hp₂ | hp₂
                  · exfalso; exact hB1 (Or.inr ⟨le_of_lt hp₀, le_of_lt hp₁, le_of_lt hp₂⟩)
                  · exact ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB6 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB5 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB5 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB6 ⟨by nlinarith, by nlinarith⟩
                  · exact ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB1 (Or.inl ⟨le_of_lt hp₀, le_of_lt hp₁, le_of_lt hp₂⟩)
                dsimp only [cutTriByPlane] at hτ
                rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecF _ _ hB4,
                    hDecF _ _ hB5, hDecF _ _ hB6] at hτ
                simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
                rcases hτ with rfl | rfl | rfl <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_τ <;>
                  rcases hv_τ with rfl | rfl | rfl
                · exact Or.inl hp₂_V
                · exact Or.inr ⟨p₂, p₀, he₂₀, hB7.1, rfl⟩
                · exact Or.inr ⟨p₁, p₂, he₁₂, by linarith [hB7.2], hSymm p₂ p₁⟩
                · exact Or.inr ⟨p₂, p₀, he₂₀, hB7.1, rfl⟩
                · exact Or.inl hp₀_V
                · exact Or.inl hp₁_V
                · exact Or.inr ⟨p₂, p₀, he₂₀, hB7.1, rfl⟩
                · exact Or.inl hp₁_V
                · exact Or.inr ⟨p₁, p₂, he₁₂, by linarith [hB7.2], hSymm p₂ p₁⟩
  exact ⟨hSymm, hDist, hNoPillow, hDisj, hInj, hVerts⟩
 have part_cut_rot_and_lists (w : R3) (b : ℝ) :
    (∀ (L₁ L₂ : List AnnTri3) (z : R3),
      annLinkArrows (L₁ ++ L₂) z = annLinkArrows L₁ z ++ annLinkArrows L₂ z) ∧
    (∀ (L : List AnnTri3) (f : AnnTri3 → List AnnTri3) (z : R3),
      annLinkArrows (L.flatMap f) z = L.flatMap (fun t => annLinkArrows (f t) z)) ∧
    (∀ (p₀ p₁ p₂ z : R3),
      p₀ ≠ p₁ → p₁ ≠ p₂ → p₂ ≠ p₀ →
      annLinkArrows (cutTriByPlane w b (p₁, p₂, p₀)) z =
        annLinkArrows (cutTriByPlane w b (p₀, p₁, p₂)) z) := by
  have hDecT : ∀ (P : Prop) (inst : Decidable P), P → @decide P inst = true :=
    fun _ _ hp => decide_eq_true hp
  have hDecF : ∀ (P : Prop) (inst : Decidable P), ¬ P → @decide P inst = false :=
    fun _ _ hnp => decide_eq_false hnp
  have hApp : ∀ (L₁ L₂ : List AnnTri3) (z : R3),
      annLinkArrows (L₁ ++ L₂) z = annLinkArrows L₁ z ++ annLinkArrows L₂ z := by
    intro L₁ L₂ z
    simp [annLinkArrows, List.filterMap_append]
  have hFlat : ∀ (L : List AnnTri3) (f : AnnTri3 → List AnnTri3) (z : R3),
      annLinkArrows (L.flatMap f) z = L.flatMap (fun t => annLinkArrows (f t) z) := by
    intro L f z
    induction L with
    | nil => rfl
    | cons t ts ih => simp [List.flatMap_cons, hApp, ih]
  refine ⟨hApp, hFlat, ?_⟩
  intro p₀ p₁ p₂ z h01 h12 h20
  let h : R3 → ℝ := fun x => inner ℝ w x - b
  by_cases hB1 : (0 ≤ h p₀ ∧ 0 ≤ h p₁ ∧ 0 ≤ h p₂) ∨ (h p₀ ≤ 0 ∧ h p₁ ≤ 0 ∧ h p₂ ≤ 0)
  · have hB1' : (0 ≤ h p₁ ∧ 0 ≤ h p₂ ∧ 0 ≤ h p₀) ∨ (h p₁ ≤ 0 ∧ h p₂ ≤ 0 ∧ h p₀ ≤ 0) := by
      rcases hB1 with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
      · exact Or.inl ⟨a1, a2, a0⟩
      · exact Or.inr ⟨a1, a2, a0⟩
    have hCut1 : cutTriByPlane w b (p₁, p₂, p₀) = [(p₁, p₂, p₀)] := by
      dsimp only [cutTriByPlane]; rw [hDecT _ _ hB1']; rfl
    have hCut0 : cutTriByPlane w b (p₀, p₁, p₂) = [(p₀, p₁, p₂)] := by
      dsimp only [cutTriByPlane]; rw [hDecT _ _ hB1]; rfl
    rw [hCut1, hCut0]
    by_cases hz0 : z = p₀
    · subst z; simp [annLinkArrows, h01, h20.symm]
    · by_cases hz1 : z = p₁
      · subst z; simp [annLinkArrows, h01.symm]
      · by_cases hz2 : z = p₂
        · subst z; simp [annLinkArrows, h20, h12.symm]
        · simp [annLinkArrows, hz0, hz1, hz2]
  · have hnB1' : ¬ ((0 ≤ h p₁ ∧ 0 ≤ h p₂ ∧ 0 ≤ h p₀) ∨ (h p₁ ≤ 0 ∧ h p₂ ≤ 0 ∧ h p₀ ≤ 0)) := by
      rintro (⟨a1, a2, a0⟩ | ⟨a1, a2, a0⟩)
      · exact hB1 (Or.inl ⟨a0, a1, a2⟩)
      · exact hB1 (Or.inr ⟨a0, a1, a2⟩)
    suffices hEqCut : cutTriByPlane w b (p₁, p₂, p₀) = cutTriByPlane w b (p₀, p₁, p₂) by
      rw [hEqCut]
    by_cases hp0 : h p₀ = 0
    · have hp1 : h p₁ ≠ 0 := by
        intro e1
        rcases le_total 0 (h p₂) with hp2 | hp2
        · exact hB1 (Or.inl ⟨le_of_eq hp0.symm, le_of_eq e1.symm, hp2⟩)
        · exact hB1 (Or.inr ⟨le_of_eq hp0, le_of_eq e1, hp2⟩)
      have hp2 : h p₂ ≠ 0 := by
        intro e2
        rcases le_total 0 (h p₁) with hp1' | hp1'
        · exact hB1 (Or.inl ⟨le_of_eq hp0.symm, hp1', le_of_eq e2.symm⟩)
        · exact hB1 (Or.inr ⟨le_of_eq hp0, hp1', le_of_eq e2⟩)
      dsimp only [cutTriByPlane]
      dsimp only [h] at hnB1' hB1 hp0 hp1 hp2
      simp only [hDecF _ _ hnB1', hDecF _ _ hB1, hDecF _ _ hp1, hDecF _ _ hp2,
        hDecT _ _ hp0, Bool.false_eq_true, ↓reduceIte]
    · by_cases hp1 : h p₁ = 0
      · have hp2 : h p₂ ≠ 0 := by
          intro e2
          rcases le_total 0 (h p₀) with hp0' | hp0'
          · exact hB1 (Or.inl ⟨hp0', le_of_eq hp1.symm, le_of_eq e2.symm⟩)
          · exact hB1 (Or.inr ⟨hp0', le_of_eq hp1, le_of_eq e2⟩)
        dsimp only [cutTriByPlane]
        dsimp only [h] at hnB1' hB1 hp0 hp1 hp2
        simp only [hDecF _ _ hnB1', hDecF _ _ hB1, hDecF _ _ hp0, hDecT _ _ hp1,
          Bool.false_eq_true, ↓reduceIte]
      · by_cases hp2 : h p₂ = 0
        · dsimp only [cutTriByPlane]
          dsimp only [h] at hnB1' hB1 hp0 hp1 hp2
          simp only [hDecF _ _ hnB1', hDecF _ _ hB1, hDecF _ _ hp0, hDecF _ _ hp1,
            hDecT _ _ hp2, Bool.false_eq_true, ↓reduceIte]
        · by_cases c0 : h p₀ * h p₁ < 0 ∧ h p₀ * h p₂ < 0
          · have hpos12 : 0 < h p₁ * h p₂ := by
              rcases lt_or_gt_of_ne hp0 with s0 | s0
              · have s1 : 0 < h p₁ := by nlinarith [c0.1]
                have s2 : 0 < h p₂ := by nlinarith [c0.2]
                exact mul_pos s1 s2
              · have s1 : h p₁ < 0 := by nlinarith [c0.1]
                have s2 : h p₂ < 0 := by nlinarith [c0.2]
                exact mul_pos_of_neg_of_neg s1 s2
            have nc1 : ¬ (h p₁ * h p₂ < 0 ∧ h p₁ * h p₀ < 0) := fun hc => by linarith [hc.1]
            have nc2 : ¬ (h p₂ * h p₀ < 0 ∧ h p₂ * h p₁ < 0) := fun hc => by linarith [hc.2]
            dsimp only [cutTriByPlane]
            dsimp only [h] at hnB1' hB1 hp0 hp1 hp2 c0 nc1 nc2
            simp only [hDecF _ _ hnB1', hDecF _ _ hB1, hDecF _ _ hp0, hDecF _ _ hp1,
              hDecF _ _ hp2, hDecT _ _ c0, hDecF _ _ nc1, hDecF _ _ nc2,
              Bool.false_eq_true, ↓reduceIte]
          · by_cases c1 : h p₁ * h p₂ < 0 ∧ h p₁ * h p₀ < 0
            · dsimp only [cutTriByPlane]
              dsimp only [h] at hnB1' hB1 hp0 hp1 hp2 c0 c1
              simp only [hDecF _ _ hnB1', hDecF _ _ hB1, hDecF _ _ hp0, hDecF _ _ hp1,
                hDecF _ _ hp2, hDecF _ _ c0, hDecT _ _ c1, Bool.false_eq_true, ↓reduceIte]
            · have c2 : h p₂ * h p₀ < 0 ∧ h p₂ * h p₁ < 0 := by
                rcases lt_or_gt_of_ne hp0 with s0 | s0 <;>
                  rcases lt_or_gt_of_ne hp1 with s1 | s1 <;>
                  rcases lt_or_gt_of_ne hp2 with s2 | s2
                · exfalso; exact hB1 (Or.inr ⟨le_of_lt s0, le_of_lt s1, le_of_lt s2⟩)
                · exact ⟨by nlinarith, by nlinarith⟩
                · exfalso; exact c1 ⟨by nlinarith, by nlinarith⟩
                · exfalso; exact c0 ⟨by nlinarith, by nlinarith⟩
                · exfalso; exact c0 ⟨by nlinarith, by nlinarith⟩
                · exfalso; exact c1 ⟨by nlinarith, by nlinarith⟩
                · exact ⟨by nlinarith, by nlinarith⟩
                · exfalso; exact hB1 (Or.inl ⟨le_of_lt s0, le_of_lt s1, le_of_lt s2⟩)
              dsimp only [cutTriByPlane]
              dsimp only [h] at hnB1' hB1 hp0 hp1 hp2 c0 c1 c2
              simp only [hDecF _ _ hnB1', hDecF _ _ hB1, hDecF _ _ hp0, hDecF _ _ hp1,
                hDecF _ _ hp2, hDecF _ _ c0, hDecF _ _ c1, hDecT _ _ c2,
                Bool.false_eq_true, ↓reduceIte]
 have part2_old_fan (w : R3) (b : ℝ) (S : List AnnTri3) (v : R3)
    (hv : v ∈ annSurfVerts S)
    (hFan : IsValidVertexFan (annLinkArrows S v) v)
    (hSymm : ∀ p q : R3, edgeRoot w b p q = edgeRoot w b q p)
    (hDist : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
    (hDisj : ∀ t ∈ S, ∀ p ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∀ q ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      (inner ℝ w p - b) * (inner ℝ w q - b) < 0 → edgeRoot w b p q ∉ annSurfVerts S)
    (hInj : ∀ t₁ ∈ S, ∀ p₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3), ∀ q₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3),
      ∀ t₂ ∈ S, ∀ p₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3), ∀ q₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3),
      (inner ℝ w p₁ - b) * (inner ℝ w q₁ - b) < 0 →
      (inner ℝ w p₂ - b) * (inner ℝ w q₂ - b) < 0 →
      edgeRoot w b p₁ q₁ = edgeRoot w b p₂ q₂ →
      (p₁ = p₂ ∧ q₁ = q₂) ∨ (p₁ = q₂ ∧ q₁ = p₂)) :
    IsValidVertexFan (annLinkArrows (cutSurfByPlane w b S) v) v := by
  obtain ⟨_, hArrowsFlat, hCutRot⟩ := part_cut_rot_and_lists w b
  have hDecT : ∀ (P : Prop) (inst : Decidable P), P → @decide P inst = true :=
    fun _ _ hp => decide_eq_true hp
  have hDecF : ∀ (P : Prop) (inst : Decidable P), ¬ P → @decide P inst = false :=
    fun _ _ hnp => decide_eq_false hnp
  have hMemVerts : ∀ (K : List AnnTri3) (z : R3),
      z ∈ annSurfVerts K ↔ ∃ t ∈ K, z ∈ ([t.1, t.2.1, t.2.2] : List R3) := by
    intro K z
    classical
    simp [annSurfVerts]
  let h : R3 → ℝ := fun x => inner ℝ w x - b
  let rhoVert : R3 → R3 := fun u =>
    if @decide (h v * h u < 0) (Classical.propDecidable _) then edgeRoot w b v u else u
  let splitPred : R3 → R3 → Prop := fun x y =>
    (h v = 0 ∧ h x * h y < 0) ∨ (h v * h x < 0 ∧ 0 < h v * h y)
  let expandArrow : R3 × R3 → List (R3 × R3) := fun e =>
    if @decide (splitPred e.1 e.2) (Classical.propDecidable _) then
      [(rhoVert e.1, edgeRoot w b e.1 e.2), (edgeRoot w b e.1 e.2, rhoVert e.2)]
    else
      [(rhoVert e.1, rhoVert e.2)]
  let spliceStep : R3 × R3 → List R3 := fun e =>
    if @decide (splitPred e.1 e.2) (Classical.propDecidable _) then
      [rhoVert e.1, edgeRoot w b e.1 e.2]
    else
      [rhoVert e.1]
  have hSubTriVert : ∀ (p₀ p₁ p₂ z : R3),
      ∀ τ ∈ cutTriByPlane w b (p₀, p₁, p₂), z ∈ ([τ.1, τ.2.1, τ.2.2] : List R3) →
        z ∈ ({p₀, p₁, p₂} : Set R3) ∨
        ∃ a ∈ ({p₀, p₁, p₂} : Set R3), ∃ c ∈ ({p₀, p₁, p₂} : Set R3),
          h a * h c < 0 ∧ z = edgeRoot w b a c := by
    intro p₀ p₁ p₂ z τ hτ hz
    by_cases hB1 : (0 ≤ h p₀ ∧ 0 ≤ h p₁ ∧ 0 ≤ h p₂) ∨ (h p₀ ≤ 0 ∧ h p₁ ≤ 0 ∧ h p₂ ≤ 0)
    · dsimp only [cutTriByPlane] at hτ
      rw [hDecT _ _ hB1] at hτ
      simp only [↓reduceIte, List.mem_singleton] at hτ
      subst hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      exact Or.inl (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz)
    · by_cases hB2 : h p₀ = 0
      · have hc₁₂ : h p₁ * h p₂ < 0 := by
          by_contra hc; apply hB1
          rcases le_or_gt 0 (h p₁) with hp₁ | hp₁
          · rcases le_or_gt 0 (h p₂) with hp₂ | hp₂
            · exact Or.inl ⟨le_of_eq hB2.symm, hp₁, hp₂⟩
            · exact Or.inr ⟨le_of_eq hB2, le_of_eq (by nlinarith), le_of_lt hp₂⟩
          · rcases le_or_gt (h p₂) 0 with hp₂ | hp₂
            · exact Or.inr ⟨le_of_eq hB2, le_of_lt hp₁, hp₂⟩
            · exfalso; nlinarith
        dsimp only [cutTriByPlane] at hτ
        rw [hDecF _ _ hB1, hDecT _ _ hB2] at hτ
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
          rcases hz with rfl | rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨p₁, by simp, p₂, by simp, hc₁₂, rfl⟩
        · exact Or.inl (by simp)
        · exact Or.inr ⟨p₁, by simp, p₂, by simp, hc₁₂, rfl⟩
        · exact Or.inl (by simp)
      · by_cases hB3 : h p₁ = 0
        · have hc₂₀ : h p₂ * h p₀ < 0 := by
            by_contra hc; apply hB1
            rcases lt_or_gt_of_ne hB2 with hp₀ | hp₀ <;>
              rcases le_or_gt 0 (h p₂) with hp₂ | hp₂
            · exact Or.inr ⟨le_of_lt hp₀, le_of_eq hB3, le_of_eq (by nlinarith)⟩
            · exact Or.inr ⟨le_of_lt hp₀, le_of_eq hB3, le_of_lt hp₂⟩
            · exact Or.inl ⟨le_of_lt hp₀, le_of_eq hB3.symm, hp₂⟩
            · exfalso; nlinarith
          dsimp only [cutTriByPlane] at hτ
          rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecT _ _ hB3] at hτ
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
          rcases hτ with rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
            rcases hz with rfl | rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inl (by simp)
          · exact Or.inr ⟨p₂, by simp, p₀, by simp, hc₂₀, rfl⟩
          · exact Or.inl (by simp)
          · exact Or.inr ⟨p₂, by simp, p₀, by simp, hc₂₀, rfl⟩
          · exact Or.inl (by simp)
        · by_cases hB4 : h p₂ = 0
          · have hc₀₁ : h p₀ * h p₁ < 0 := by
              by_contra hc; apply hB1
              rcases lt_or_gt_of_ne hB2 with hp₀ | hp₀ <;>
                rcases lt_or_gt_of_ne hB3 with hp₁ | hp₁
              · exact Or.inr ⟨le_of_lt hp₀, le_of_lt hp₁, le_of_eq hB4⟩
              · exfalso; nlinarith
              · exfalso; nlinarith
              · exact Or.inl ⟨le_of_lt hp₀, le_of_lt hp₁, le_of_eq hB4.symm⟩
            dsimp only [cutTriByPlane] at hτ
            rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecT _ _ hB4] at hτ
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
            rcases hτ with rfl | rfl <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
              rcases hz with rfl | rfl | rfl
            · exact Or.inl (by simp)
            · exact Or.inl (by simp)
            · exact Or.inr ⟨p₀, by simp, p₁, by simp, hc₀₁, rfl⟩
            · exact Or.inl (by simp)
            · exact Or.inr ⟨p₀, by simp, p₁, by simp, hc₀₁, rfl⟩
            · exact Or.inl (by simp)
          · by_cases hB5 : h p₀ * h p₁ < 0 ∧ h p₀ * h p₂ < 0
            · dsimp only [cutTriByPlane] at hτ
              rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecF _ _ hB4, hDecT _ _ hB5] at hτ
              simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
              rcases hτ with rfl | rfl | rfl <;>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
                rcases hz with rfl | rfl | rfl
              · exact Or.inl (by simp)
              · exact Or.inr ⟨p₀, by simp, p₁, by simp, hB5.1, rfl⟩
              · exact Or.inr ⟨p₀, by simp, p₂, by simp, hB5.2, rfl⟩
              · exact Or.inr ⟨p₀, by simp, p₁, by simp, hB5.1, rfl⟩
              · exact Or.inl (by simp)
              · exact Or.inl (by simp)
              · exact Or.inr ⟨p₀, by simp, p₁, by simp, hB5.1, rfl⟩
              · exact Or.inl (by simp)
              · exact Or.inr ⟨p₀, by simp, p₂, by simp, hB5.2, rfl⟩
            · by_cases hB6 : h p₁ * h p₂ < 0 ∧ h p₁ * h p₀ < 0
              · dsimp only [cutTriByPlane] at hτ
                rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecF _ _ hB4,
                    hDecF _ _ hB5, hDecT _ _ hB6] at hτ
                simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
                rcases hτ with rfl | rfl | rfl <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
                  rcases hz with rfl | rfl | rfl
                · exact Or.inl (by simp)
                · exact Or.inr ⟨p₁, by simp, p₂, by simp, hB6.1, rfl⟩
                · exact Or.inr ⟨p₁, by simp, p₀, by simp, hB6.2, rfl⟩
                · exact Or.inr ⟨p₁, by simp, p₂, by simp, hB6.1, rfl⟩
                · exact Or.inl (by simp)
                · exact Or.inl (by simp)
                · exact Or.inr ⟨p₁, by simp, p₂, by simp, hB6.1, rfl⟩
                · exact Or.inl (by simp)
                · exact Or.inr ⟨p₁, by simp, p₀, by simp, hB6.2, rfl⟩
              · have hB7 : h p₂ * h p₀ < 0 ∧ h p₂ * h p₁ < 0 := by
                  rcases lt_or_gt_of_ne hB2 with hp₀ | hp₀ <;>
                    rcases lt_or_gt_of_ne hB3 with hp₁ | hp₁ <;>
                    rcases lt_or_gt_of_ne hB4 with hp₂ | hp₂
                  · exfalso; exact hB1 (Or.inr ⟨le_of_lt hp₀, le_of_lt hp₁, le_of_lt hp₂⟩)
                  · exact ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB6 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB5 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB5 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB6 ⟨by nlinarith, by nlinarith⟩
                  · exact ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB1 (Or.inl ⟨le_of_lt hp₀, le_of_lt hp₁, le_of_lt hp₂⟩)
                dsimp only [cutTriByPlane] at hτ
                rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecF _ _ hB4,
                    hDecF _ _ hB5, hDecF _ _ hB6] at hτ
                simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
                rcases hτ with rfl | rfl | rfl <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
                  rcases hz with rfl | rfl | rfl
                · exact Or.inl (by simp)
                · exact Or.inr ⟨p₂, by simp, p₀, by simp, hB7.1, rfl⟩
                · exact Or.inr ⟨p₂, by simp, p₁, by simp, hB7.2, rfl⟩
                · exact Or.inr ⟨p₂, by simp, p₀, by simp, hB7.1, rfl⟩
                · exact Or.inl (by simp)
                · exact Or.inl (by simp)
                · exact Or.inr ⟨p₂, by simp, p₀, by simp, hB7.1, rfl⟩
                · exact Or.inl (by simp)
                · exact Or.inr ⟨p₂, by simp, p₁, by simp, hB7.2, rfl⟩
  have hCanonTri : ∀ (x y : R3) (t : AnnTri3), t ∈ S →
      v ≠ x → x ≠ y → y ≠ v →
      ({v, x, y} : Set R3) ⊆ {t.1, t.2.1, t.2.2} →
      (annLinkArrows (cutTriByPlane w b (v, x, y)) v).Perm (expandArrow (x, y)) := by
    intro x y t ht hvx hxy hyv hSub
    have hv_t : v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := hSub (by simp)
    have hx_t : x ∈ ({t.1, t.2.1, t.2.2} : Set R3) := hSub (by simp)
    have hy_t : y ∈ ({t.1, t.2.1, t.2.2} : Set R3) := hSub (by simp)
    have hv_ne_root : ∀ a ∈ ({v, x, y} : Set R3), ∀ c ∈ ({v, x, y} : Set R3),
        h a * h c < 0 → v ≠ edgeRoot w b a c :=
      fun a ha c hc hac hEq => hDisj t ht a (hSub ha) c (hSub hc) hac (hEq ▸ hv)
    by_cases hB1 : (0 ≤ h v ∧ 0 ≤ h x ∧ 0 ≤ h y) ∨ (h v ≤ 0 ∧ h x ≤ 0 ∧ h y ≤ 0)
    · have hCut : cutTriByPlane w b (v, x, y) = [(v, x, y)] := by
        dsimp only [cutTriByPlane]; rw [hDecT _ _ hB1]; rfl
      have hnvx : ¬ (h v * h x < 0) := by
        rcases hB1 with ⟨a0, a1, _⟩ | ⟨a0, a1, _⟩ <;> nlinarith
      have hnvy : ¬ (h v * h y < 0) := by
        rcases hB1 with ⟨a0, _, a2⟩ | ⟨a0, _, a2⟩ <;> nlinarith
      have hnsp : ¬ splitPred x y := by
        rintro (⟨_, hxy_neg⟩ | ⟨hvx_neg, _⟩)
        · rcases hB1 with ⟨_, a1, a2⟩ | ⟨_, a1, a2⟩ <;> nlinarith
        · exact hnvx hvx_neg
      rw [hCut]
      dsimp only [annLinkArrows, expandArrow, rhoVert]
      simp [decide_eq_true_eq, hnsp, hnvx, hnvy]
    · by_cases hB2 : h v = 0
      · have hcxy : h x * h y < 0 := by
          by_contra hc; apply hB1
          rcases le_or_gt 0 (h x) with hx0 | hx0
          · rcases le_or_gt 0 (h y) with hy0 | hy0
            · exact Or.inl ⟨le_of_eq hB2.symm, hx0, hy0⟩
            · exact Or.inr ⟨le_of_eq hB2, le_of_eq (by nlinarith), le_of_lt hy0⟩
          · rcases le_or_gt (h y) 0 with hy0 | hy0
            · exact Or.inr ⟨le_of_eq hB2, le_of_lt hx0, hy0⟩
            · exfalso; nlinarith
        have hsp : splitPred x y := Or.inl ⟨hB2, hcxy⟩
        have hnvx : ¬ (h v * h x < 0) := by rw [hB2, zero_mul]; exact lt_irrefl 0
        have hnvy : ¬ (h v * h y < 0) := by rw [hB2, zero_mul]; exact lt_irrefl 0
        have hCut : cutTriByPlane w b (v, x, y) =
            [(v, x, edgeRoot w b x y), (v, edgeRoot w b x y, y)] := by
          dsimp only [cutTriByPlane]
          rw [hDecF _ _ hB1, hDecT _ _ hB2]; rfl
        rw [hCut]
        dsimp only [annLinkArrows, expandArrow, rhoVert]
        simp [decide_eq_true_eq, hsp, hnvx, hnvy]
      · by_cases hB3 : h x = 0
        · have hcyv : h y * h v < 0 := by
            by_contra hc; apply hB1
            rcases lt_or_gt_of_ne hB2 with hv0 | hv0 <;>
              rcases le_or_gt 0 (h y) with hy0 | hy0
            · exact Or.inr ⟨le_of_lt hv0, le_of_eq hB3, le_of_eq (by nlinarith)⟩
            · exact Or.inr ⟨le_of_lt hv0, le_of_eq hB3, le_of_lt hy0⟩
            · exact Or.inl ⟨le_of_lt hv0, le_of_eq hB3.symm, hy0⟩
            · exfalso; nlinarith
          have hcvy : h v * h y < 0 := by linarith
          have hnvx : ¬ (h v * h x < 0) := by rw [hB3, mul_zero]; exact lt_irrefl 0
          have hnsp : ¬ splitPred x y := by
            rintro (⟨hv0, _⟩ | ⟨hvx_neg, _⟩)
            · exact hB2 hv0
            · exact hnvx hvx_neg
          have hvM : v ≠ edgeRoot w b v y := by
            rw [hSymm v y]; exact hv_ne_root y (by simp) v (by simp) hcyv
          have hCut : cutTriByPlane w b (v, x, y) =
              [(x, y, edgeRoot w b y v), (x, edgeRoot w b y v, v)] := by
            dsimp only [cutTriByPlane]
            rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecT _ _ hB3]; rfl
          rw [hCut, hSymm y v]
          dsimp only [annLinkArrows, expandArrow, rhoVert]
          simp [hvx, hyv.symm, hvM, hnsp, hnvx, hcvy]
        · by_cases hB4 : h y = 0
          · have hcvx : h v * h x < 0 := by
              by_contra hc; apply hB1
              rcases lt_or_gt_of_ne hB2 with hv0 | hv0 <;>
                rcases lt_or_gt_of_ne hB3 with hx0 | hx0
              · exact Or.inr ⟨le_of_lt hv0, le_of_lt hx0, le_of_eq hB4⟩
              · exfalso; nlinarith
              · exfalso; nlinarith
              · exact Or.inl ⟨le_of_lt hv0, le_of_lt hx0, le_of_eq hB4.symm⟩
            have hnvy : ¬ (h v * h y < 0) := by rw [hB4, mul_zero]; exact lt_irrefl 0
            have hnsp : ¬ splitPred x y := by
              rintro (⟨hv0, _⟩ | ⟨_, hvy_pos⟩)
              · exact hB2 hv0
              · rw [hB4, mul_zero] at hvy_pos; exact lt_irrefl 0 hvy_pos
            have hvM : v ≠ edgeRoot w b v x := hv_ne_root v (by simp) x (by simp) hcvx
            have hCut : cutTriByPlane w b (v, x, y) =
                [(y, v, edgeRoot w b v x), (y, edgeRoot w b v x, x)] := by
              dsimp only [cutTriByPlane]
              rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecT _ _ hB4]; rfl
            rw [hCut]
            dsimp only [annLinkArrows, expandArrow, rhoVert]
            simp [decide_eq_true_eq, hvx, hyv.symm, hvM, hnsp, hcvx, hnvy]
          · by_cases hB5 : h v * h x < 0 ∧ h v * h y < 0
            · have hnsp : ¬ splitPred x y := by
                rintro (⟨hv0, _⟩ | ⟨_, hvy_pos⟩)
                · exact hB2 hv0
                · linarith [hB5.2]
              have hvM1 : v ≠ edgeRoot w b v x := hv_ne_root v (by simp) x (by simp) hB5.1
              have hvM2 : v ≠ edgeRoot w b v y := hv_ne_root v (by simp) y (by simp) hB5.2
              have hCut : cutTriByPlane w b (v, x, y) =
                  [(v, edgeRoot w b v x, edgeRoot w b v y),
                   (edgeRoot w b v x, x, y),
                   (edgeRoot w b v x, y, edgeRoot w b v y)] := by
                dsimp only [cutTriByPlane]
                rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecF _ _ hB4, hDecT _ _ hB5]; rfl
              rw [hCut]
              dsimp only [annLinkArrows, expandArrow, rhoVert]
              simp [decide_eq_true_eq, hvx, hyv.symm, hvM1, hvM2, hnsp, hB5.1, hB5.2]
            · by_cases hB6 : h x * h y < 0 ∧ h x * h v < 0
              · have hcvx : h v * h x < 0 := by linarith [hB6.2]
                have hvy_pos : 0 < h v * h y := by
                  rcases lt_or_gt_of_ne hB3 with hx0 | hx0
                  · have s1 : 0 < h y := by nlinarith [hB6.1]
                    have s2 : 0 < h v := by nlinarith [hB6.2]
                    exact mul_pos s2 s1
                  · have s1 : h y < 0 := by nlinarith [hB6.1]
                    have s2 : h v < 0 := by nlinarith [hB6.2]
                    exact mul_pos_of_neg_of_neg s2 s1
                have hnvy : ¬ (h v * h y < 0) := by linarith
                have hsp : splitPred x y := Or.inr ⟨hcvx, hvy_pos⟩
                have hvM1 : v ≠ edgeRoot w b x y := hv_ne_root x (by simp) y (by simp) hB6.1
                have hvM2 : v ≠ edgeRoot w b v x := by
                  rw [hSymm v x]; exact hv_ne_root x (by simp) v (by simp) hB6.2
                have hCut : cutTriByPlane w b (v, x, y) =
                    [(x, edgeRoot w b x y, edgeRoot w b x v),
                     (edgeRoot w b x y, y, v),
                     (edgeRoot w b x y, v, edgeRoot w b x v)] := by
                  dsimp only [cutTriByPlane]
                  rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecF _ _ hB4,
                      hDecF _ _ hB5, hDecT _ _ hB6]; rfl
                rw [hCut, hSymm x v]
                have hL : annLinkArrows
                    [(x, edgeRoot w b x y, edgeRoot w b v x),
                     (edgeRoot w b x y, y, v),
                     (edgeRoot w b x y, v, edgeRoot w b v x)] v =
                    [(edgeRoot w b x y, y), (edgeRoot w b v x, edgeRoot w b x y)] := by
                  dsimp only [annLinkArrows]
                  simp [hvx, hyv.symm, hvM1, hvM2]
                have hR : expandArrow (x, y) =
                    [(edgeRoot w b v x, edgeRoot w b x y), (edgeRoot w b x y, y)] := by
                  dsimp only [expandArrow, rhoVert]
                  simp [hsp, hcvx, hnvy]
                rw [hL, hR]
                exact List.Perm.swap _ _ []
              · have hB7 : h y * h v < 0 ∧ h y * h x < 0 ∧ 0 < h v * h x := by
                  rcases lt_or_gt_of_ne hB2 with hv0 | hv0 <;>
                    rcases lt_or_gt_of_ne hB3 with hx0 | hx0 <;>
                    rcases lt_or_gt_of_ne hB4 with hy0 | hy0
                  · exfalso; exact hB1 (Or.inr ⟨le_of_lt hv0, le_of_lt hx0, le_of_lt hy0⟩)
                  · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
                  · exfalso; exact hB6 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB5 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB5 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB6 ⟨by nlinarith, by nlinarith⟩
                  · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
                  · exfalso; exact hB1 (Or.inl ⟨le_of_lt hv0, le_of_lt hx0, le_of_lt hy0⟩)
                have hcvy : h v * h y < 0 := by linarith [hB7.1]
                have hnvx : ¬ (h v * h x < 0) := by linarith [hB7.2.2]
                have hnsp : ¬ splitPred x y := by
                  rintro (⟨hv0, _⟩ | ⟨hvx_neg, _⟩)
                  · exact hB2 hv0
                  · exact hnvx hvx_neg
                have hvM1 : v ≠ edgeRoot w b v y := by
                  rw [hSymm v y]; exact hv_ne_root y (by simp) v (by simp) hB7.1
                have hvM2 : v ≠ edgeRoot w b y x := hv_ne_root y (by simp) x (by simp) hB7.2.1
                have hCut : cutTriByPlane w b (v, x, y) =
                    [(y, edgeRoot w b y v, edgeRoot w b y x),
                     (edgeRoot w b y v, v, x),
                     (edgeRoot w b y v, x, edgeRoot w b y x)] := by
                  dsimp only [cutTriByPlane]
                  rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecF _ _ hB4,
                      hDecF _ _ hB5, hDecF _ _ hB6]; rfl
                rw [hCut, hSymm y v]
                dsimp only [annLinkArrows, expandArrow, rhoVert]
                simp [hvx, hyv.symm, hvM1, hvM2, hnsp, hnvx, hcvy]
  have hSingleTri : ∀ t ∈ S,
      (annLinkArrows (cutTriByPlane w b t) v).Perm ((annLinkArrows [t] v).flatMap expandArrow) := by
    rintro ⟨p₀, p₁, p₂⟩ ht
    obtain ⟨h01, h12, h20⟩ := hDist (p₀, p₁, p₂) ht
    dsimp only at h01 h12 h20
    by_cases hv0 : v = p₀
    · subst v
      have hR : annLinkArrows [(p₀, p₁, p₂)] p₀ = [(p₁, p₂)] := by
        simp [annLinkArrows]
      rw [hR, List.flatMap_singleton]
      exact hCanonTri p₁ p₂ (p₀, p₁, p₂) ht h01 h12 h20 Set.Subset.rfl
    · by_cases hv1 : v = p₁
      · subst v
        have hR : annLinkArrows [(p₀, p₁, p₂)] p₁ = [(p₂, p₀)] := by
          simp [annLinkArrows, hv0]
        rw [hR, List.flatMap_singleton, ← hCutRot p₀ p₁ p₂ p₁ h01 h12 h20]
        refine hCanonTri p₂ p₀ (p₀, p₁, p₂) ht h12 h20 h01 ?_
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        tauto
      · by_cases hv2 : v = p₂
        · subst v
          have hR : annLinkArrows [(p₀, p₁, p₂)] p₂ = [(p₀, p₁)] := by
            simp [annLinkArrows, hv0, hv1]
          rw [hR, List.flatMap_singleton, ← hCutRot p₀ p₁ p₂ p₂ h01 h12 h20,
              ← hCutRot p₁ p₂ p₀ p₂ h12 h20 h01]
          refine hCanonTri p₀ p₁ (p₀, p₁, p₂) ht h20 h01 h12 ?_
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
          tauto
        · have hR : annLinkArrows [(p₀, p₁, p₂)] v = [] := by
            simp [annLinkArrows, hv0, hv1, hv2]
          have hL : annLinkArrows (cutTriByPlane w b (p₀, p₁, p₂)) v = [] := by
            dsimp only [annLinkArrows]
            rw [List.filterMap_eq_nil_iff]
            intro τ hτ
            have hv_ne_τ : v ≠ τ.1 ∧ v ≠ τ.2.1 ∧ v ≠ τ.2.2 := by
              have hchk : ∀ q ∈ ([τ.1, τ.2.1, τ.2.2] : List R3), v ≠ q := by
                intro q hq hEq
                rcases hSubTriVert p₀ p₁ p₂ v τ hτ (hEq ▸ hq) with hv_in | ⟨a, ha, c, hc, hac, hv_root⟩
                · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_in
                  rcases hv_in with h | h | h
                  · exact hv0 h
                  · exact hv1 h
                  · exact hv2 h
                · exact hDisj (p₀, p₁, p₂) ht a ha c hc hac (hv_root ▸ hv)
              exact ⟨hchk τ.1 (by simp), hchk τ.2.1 (by simp), hchk τ.2.2 (by simp)⟩
            simp [hv_ne_τ.1, hv_ne_τ.2.1, hv_ne_τ.2.2]
          rw [hL, hR]
          exact List.Perm.refl []
  have hSurfPerm : (annLinkArrows (cutSurfByPlane w b S) v).Perm
      ((annLinkArrows S v).flatMap expandArrow) := by
    dsimp only [cutSurfByPlane]
    rw [hArrowsFlat]
    have hId : annLinkArrows S v = S.flatMap (fun t => annLinkArrows [t] v) := by
      conv_lhs => rw [show S = S.flatMap (fun t => [t]) by simp]
      exact hArrowsFlat S (fun t => [t]) v
    rw [hId, List.flatMap_assoc]
    have hLift : ∀ L : List AnnTri3, (∀ t ∈ L, t ∈ S) →
        (L.flatMap (fun t => annLinkArrows (cutTriByPlane w b t) v)).Perm
          (L.flatMap (fun t => (annLinkArrows [t] v).flatMap expandArrow)) := by
      intro L
      induction L with
      | nil => intro _; exact List.Perm.refl []
      | cons t ts ih =>
          intro hSubL
          simp only [List.flatMap_cons]
          exact (hSingleTri t (hSubL t List.mem_cons_self)).append
            (ih (fun t' ht' => hSubL t' (List.mem_cons_of_mem t ht')))
    exact hLift S (fun _ ht => ht)
  let adjPairs : List R3 → List (R3 × R3) := fun L => L.zip L.tail
  have hAdjEq : ∀ L : List R3,
      (List.finRange (L.length - 1)).map (fun i =>
        (L[i.val]'(by omega), L[i.val + 1]'(by omega))) = adjPairs L := by
    intro L
    apply List.ext_getElem
    · simp [adjPairs]
    · intro i hi1 hi2; simp [adjPairs]
  have hCycEq : ∀ (L : List R3) (hL : 0 < L.length),
      (List.finRange L.length).map (fun i =>
        (L[i.val]'i.isLt,
         L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
        adjPairs (L ++ [L[0]'hL]) := by
    intro L hL
    apply List.ext_getElem
    · simp [adjPairs]
    · intro i hi1 hi2
      have hi_lt : i < L.length := by simpa using hi1
      have hLHS : ((List.finRange L.length).map (fun j =>
          (L[j.val]'j.isLt,
           L[(j.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))))[i]'hi1 =
          (L[i]'hi_lt, L[(i + 1) % L.length]'(Nat.mod_lt _ hL)) := by
        simp
      have hRHS : (adjPairs (L ++ [L[0]'hL]))[i]'hi2 =
          ((L ++ [L[0]'hL])[i]'(by simp; omega),
           (L ++ [L[0]'hL])[i + 1]'(by simp; omega)) := by
        simp [adjPairs]
      rw [hLHS, hRHS, List.getElem_append_left hi_lt]
      congr 1
      by_cases hlt : i + 1 < L.length
      · rw [List.getElem_append_left hlt]
        congr 1
        exact Nat.mod_eq_of_lt hlt
      · have heq : i + 1 = L.length := by omega
        simp only [heq, List.getElem_append_right (le_refl L.length),
          Nat.sub_self, List.getElem_singleton]
        congr 1
        exact Nat.mod_self L.length
  let headOr : List R3 → R3 → R3 := fun L z =>
    match L with
    | [] => z
    | x :: _ => x
  have hChainHead : ∀ (L : List R3) (z : R3),
      ∃ tail : List R3,
        (adjPairs (L ++ [z])).flatMap spliceStep ++ [rhoVert z] =
          rhoVert (headOr L z) :: tail := by
    intro L z
    cases L with
    | nil => exact ⟨[], by simp [adjPairs, headOr]⟩
    | cons x xs =>
        cases xs with
        | nil =>
            dsimp only [adjPairs, spliceStep, headOr]
            simp only [List.cons_append, List.nil_append, List.tail_cons,
              List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil]
            by_cases hsp : splitPred x z <;> simp [hsp]
        | cons y ys =>
            dsimp only [adjPairs, spliceStep, headOr]
            simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.flatMap_cons]
            by_cases hsp : splitPred x y <;> simp [hsp]
  have hChainSplicing : ∀ (L : List R3) (z : R3),
      adjPairs ((adjPairs (L ++ [z])).flatMap spliceStep ++ [rhoVert z]) =
        (adjPairs (L ++ [z])).flatMap expandArrow := by
    intro L z
    induction L with
    | nil => simp [adjPairs]
    | cons x xs ih =>
        let y : R3 := headOr xs z
        have hPairCons : adjPairs ((x :: xs) ++ [z]) = (x, y) :: adjPairs (xs ++ [z]) := by
          cases xs <;> rfl
        rw [hPairCons, List.flatMap_cons, List.flatMap_cons, List.append_assoc]
        obtain ⟨tail, hHead⟩ := hChainHead xs z
        have hLHS : adjPairs (spliceStep (x, y) ++
              ((adjPairs (xs ++ [z])).flatMap spliceStep ++ [rhoVert z])) =
            expandArrow (x, y) ++
              adjPairs ((adjPairs (xs ++ [z])).flatMap spliceStep ++ [rhoVert z]) := by
          rw [hHead]
          change adjPairs (spliceStep (x, y) ++ (rhoVert y :: tail)) =
            expandArrow (x, y) ++ adjPairs (rhoVert y :: tail)
          dsimp only [spliceStep, expandArrow, adjPairs]
          by_cases hsp : splitPred x y <;> simp [hsp]
        rw [hLHS, ih]
  have hPermFlatMap : ∀ {L₁ L₂ : List (R3 × R3)}, L₁.Perm L₂ →
      (L₁.flatMap expandArrow).Perm (L₂.flatMap expandArrow) := by
    intro L₁ L₂ hP
    induction hP with
    | nil => exact List.Perm.refl []
    | cons e _ ih =>
        simp only [List.flatMap_cons]
        exact List.Perm.append_left (expandArrow e) ih
    | swap e₁ e₂ rest =>
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hFlatMapLen : ∀ {α β : Type} (L : List α) (g : α → List β),
      (∀ a ∈ L, 1 ≤ (g a).length) → L.length ≤ (L.flatMap g).length := by
    intro α β L g
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
        intro h1
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have ha1 := h1 a List.mem_cons_self
        have has := ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))
        omega
  have hStepLen : ∀ e : R3 × R3, 1 ≤ (spliceStep e).length := by
    intro e; dsimp only [spliceStep]; split_ifs <;> simp
  have hSplitCross : ∀ x y : R3, splitPred x y → h x * h y < 0 := by
    rintro x y (⟨_, hc⟩ | ⟨hvx, hvy⟩)
    · exact hc
    · rcases lt_trichotomy (h v) 0 with hv0 | hv0 | hv0
      · have sx : 0 < h x := by nlinarith
        have sy : h y < 0 := by nlinarith
        nlinarith
      · rw [hv0, zero_mul] at hvx; exact absurd hvx (lt_irrefl 0)
      · have sx : h x < 0 := by nlinarith
        have sy : 0 < h y := by nlinarith
        nlinarith
  have hArrowInfo : ∀ x y : R3, (x, y) ∈ annLinkArrows S v →
      ∃ t ∈ S, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        x ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        y ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        v ≠ x ∧ x ≠ y ∧ y ≠ v := by
    intro x y hxy
    dsimp only [annLinkArrows] at hxy
    rcases List.mem_filterMap.mp hxy with ⟨t, ht, hOpt⟩
    obtain ⟨d01, d12, d20⟩ := hDist t ht
    by_cases e0 : v = t.1
    · rw [hDecT _ _ e0] at hOpt
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOpt
      rcases hOpt with ⟨rfl, rfl⟩
      exact ⟨t, ht, by simp [e0], by simp, by simp, e0 ▸ d01, d12, e0 ▸ d20⟩
    · by_cases e1 : v = t.2.1
      · rw [hDecF _ _ e0, hDecT _ _ e1] at hOpt
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOpt
        rcases hOpt with ⟨rfl, rfl⟩
        exact ⟨t, ht, by simp [e1], by simp, by simp, e1 ▸ d12, d20, e1 ▸ d01⟩
      · by_cases e2 : v = t.2.2
        · rw [hDecF _ _ e0, hDecF _ _ e1, hDecT _ _ e2] at hOpt
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOpt
          rcases hOpt with ⟨rfl, rfl⟩
          exact ⟨t, ht, by simp [e2], by simp, by simp, e2 ▸ d20, d01, e2 ▸ d12⟩
        · rw [hDecF _ _ e0, hDecF _ _ e1, hDecF _ _ e2] at hOpt
          simp at hOpt
  let IsNbr : R3 → Prop := fun u =>
    ∃ t ∈ S, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ u ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ u ≠ v
  have hNbrVert : ∀ u : R3, IsNbr u → u ∈ annSurfVerts S := by
    rintro u ⟨t, ht, _, hu_t, _⟩
    rw [hMemVerts]
    refine ⟨t, ht, ?_⟩
    simpa only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hu_t
  have hRhoNeV : ∀ u : R3, IsNbr u → rhoVert u ≠ v := by
    rintro u ⟨t, ht, hv_t, hu_t, huv⟩
    dsimp only [rhoVert]
    by_cases hc : h v * h u < 0
    · rw [hDecT _ _ hc]; simp only [↓reduceIte]
      intro hEq
      have hMemRoot : edgeRoot w b v u ∈ annSurfVerts S := by rwa [hEq]
      exact hDisj t ht v hv_t u hu_t hc hMemRoot
    · rw [hDecF _ _ hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact huv
  have hRhoInj : ∀ u₁ u₂ : R3, IsNbr u₁ → IsNbr u₂ → rhoVert u₁ = rhoVert u₂ → u₁ = u₂ := by
    intro u₁ u₂ hn₁ hn₂ hEq
    have hu₁_V := hNbrVert u₁ hn₁
    have hu₂_V := hNbrVert u₂ hn₂
    obtain ⟨t₁, ht₁, hv₁, hu₁_t, hu₁_ne⟩ := hn₁
    obtain ⟨t₂, ht₂, hv₂, hu₂_t, hu₂_ne⟩ := hn₂
    dsimp only [rhoVert] at hEq
    by_cases hc₁ : h v * h u₁ < 0 <;> by_cases hc₂ : h v * h u₂ < 0
    · rw [hDecT _ _ hc₁, hDecT _ _ hc₂] at hEq
      simp only [↓reduceIte] at hEq
      rcases hInj t₁ ht₁ v hv₁ u₁ hu₁_t t₂ ht₂ v hv₂ u₂ hu₂_t hc₁ hc₂ hEq with ⟨_, he⟩ | ⟨hv_u₂, _⟩
      · exact he
      · exact absurd hv_u₂.symm hu₂_ne
    · rw [hDecT _ _ hc₁, hDecF _ _ hc₂] at hEq
      simp only [Bool.false_eq_true, ↓reduceIte] at hEq
      exact absurd (hEq ▸ hu₂_V) (hDisj t₁ ht₁ v hv₁ u₁ hu₁_t hc₁)
    · rw [hDecF _ _ hc₁, hDecT _ _ hc₂] at hEq
      simp only [Bool.false_eq_true, ↓reduceIte] at hEq
      exact absurd (hEq.symm ▸ hu₁_V) (hDisj t₂ ht₂ v hv₂ u₂ hu₂_t hc₂)
    · rw [hDecF _ _ hc₁, hDecF _ _ hc₂] at hEq
      simpa only [Bool.false_eq_true, ↓reduceIte] using hEq
  have hRhoNeEdge : ∀ u x₂ y₂ : R3, IsNbr u → (x₂, y₂) ∈ annLinkArrows S v →
      h x₂ * h y₂ < 0 → rhoVert u ≠ edgeRoot w b x₂ y₂ := by
    intro u x₂ y₂ hn hArr₂ hc₂ hEq
    have hu_V := hNbrVert u hn
    obtain ⟨t₁, ht₁, hv₁, hu_t, _⟩ := hn
    obtain ⟨t₂, ht₂, _, hx₂_t, hy₂_t, hvx₂, _, hy₂v⟩ := hArrowInfo x₂ y₂ hArr₂
    dsimp only [rhoVert] at hEq
    by_cases hc₁ : h v * h u < 0
    · rw [hDecT _ _ hc₁] at hEq; simp only [↓reduceIte] at hEq
      rcases hInj t₁ ht₁ v hv₁ u hu_t t₂ ht₂ x₂ hx₂_t y₂ hy₂_t hc₁ hc₂ hEq with ⟨e, _⟩ | ⟨e, _⟩
      · exact hvx₂ e
      · exact hy₂v e.symm
    · rw [hDecF _ _ hc₁] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
      exact hDisj t₂ ht₂ x₂ hx₂_t y₂ hy₂_t hc₂ (hEq ▸ hu_V)
  have hStepMem : ∀ (x y z : R3), z ∈ spliceStep (x, y) →
      z = rhoVert x ∨ (h x * h y < 0 ∧ z = edgeRoot w b x y) := by
    intro x y z hz
    dsimp only [spliceStep] at hz
    by_cases hsp : splitPred x y
    · rw [hDecT _ _ hsp] at hz
      simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨hSplitCross x y hsp, rfl⟩
    · rw [hDecF _ _ hsp] at hz
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hz
      exact Or.inl hz
  have hStepNodup : ∀ e ∈ annLinkArrows S v, (spliceStep e).Nodup := by
    rintro ⟨x, y⟩ he
    obtain ⟨t, ht, hv_t, hx_t, _, hvx, _, _⟩ := hArrowInfo x y he
    have hn_x : IsNbr x := ⟨t, ht, hv_t, hx_t, hvx.symm⟩
    dsimp only [spliceStep]
    by_cases hsp : splitPred x y
    · rw [hDecT _ _ hsp]
      simp [hRhoNeEdge x x y hn_x he (hSplitCross x y hsp)]
    · rw [hDecF _ _ hsp]; simp
  have hModSucc : ∀ {a k : ℕ}, a < k →
      (a + 1) % k = a + 1 ∨ (a + 1 = k ∧ (a + 1) % k = 0) := by
    intro a k _
    by_cases hlt : a + 1 < k
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · have heq : a + 1 = k := by omega
      exact Or.inr ⟨heq, by rw [heq, Nat.mod_self]⟩
  obtain ⟨us, hNodup_us, hv_not_us, hBranch⟩ := hFan
  rcases hBranch with ⟨hk, hPerm⟩ | ⟨hk, hPerm⟩
  · have hPos : 0 < us.length := by omega
    let u₀ : R3 := us[0]'hPos
    let cycPairs : List (R3 × R3) :=
      (List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
    have hCycEq_us : cycPairs = adjPairs (us ++ [u₀]) := hCycEq us hPos
    let P : List (R3 × R3) := adjPairs (us ++ [u₀])
    have hPermP : (annLinkArrows S v).Perm P := by dsimp only [P]; rwa [← hCycEq_us]
    let us' : List R3 := P.flatMap spliceStep
    have hLenP : P.length = us.length := by simp [P, adjPairs]
    have hk' : 3 ≤ us'.length := by
      have hle := hFlatMapLen P spliceStep (fun e _ => hStepLen e)
      dsimp only [us']
      omega
    have hus'_head : us'[0]'(by omega) = rhoVert u₀ := by
      have hHeadGen : ∀ (L : List R3) (h3 : 3 ≤ L.length)
          (h0 : 0 < ((adjPairs (L ++ [L[0]'(by omega)])).flatMap spliceStep).length),
          ((adjPairs (L ++ [L[0]'(by omega)])).flatMap spliceStep)[0]'h0 =
            rhoVert (L[0]'(by omega)) := by
        rintro (_ | ⟨w₀, _ | ⟨w₁, rest⟩⟩) h3 h0
        · simp at h3
        · simp at h3
        · dsimp only [adjPairs, spliceStep]
          simp only [List.cons_append, List.tail_cons, List.zip_cons_cons,
            List.flatMap_cons, List.getElem_cons_zero]
          by_cases hsp : splitPred w₀ w₁ <;> simp [hsp]
      exact hHeadGen us hk (by change 0 < us'.length; omega)
    have hPermOut : (annLinkArrows (cutSurfByPlane w b S) v).Perm
        ((List.finRange us'.length).map fun i =>
          (us'[i.val]'i.isLt,
           us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
      rw [hCycEq us' (by omega), hus'_head]
      dsimp only [us', P]
      rw [hChainSplicing us u₀]
      exact hSurfPerm.trans (hPermFlatMap hPermP)
    have hv_not_us' : v ∉ us' := by
      intro hv_in
      rcases List.mem_flatMap.mp hv_in with ⟨⟨x, y⟩, hxyP, hv_step⟩
      have hxyS : (x, y) ∈ annLinkArrows S v := hPermP.symm.subset hxyP
      obtain ⟨t, ht, hv_t, hx_t, hy_t, hvx, _, _⟩ := hArrowInfo x y hxyS
      rcases hStepMem x y v hv_step with hv_rho | ⟨hc, hv_root⟩
      · exact hRhoNeV x ⟨t, ht, hv_t, hx_t, hvx.symm⟩ hv_rho.symm
      · exact hDisj t ht x hx_t y hy_t hc (by rwa [← hv_root])
    have hNodup_us' : us'.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun e he => hStepNodup e (hPermP.symm.subset he), ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hlt
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro z hz₁ hz₂
      have hPi : ∀ r (hr : r < P.length),
          P[r]'hr = (us[r]'(by omega), us[(r + 1) % us.length]'(Nat.mod_lt _ hPos)) := by
        intro r hr
        have hEqCyc : P = cycPairs := hCycEq_us.symm
        simp [hEqCyc, cycPairs]
      have hArr₁ : (us[i₁]'(by omega), us[(i₁ + 1) % us.length]'(Nat.mod_lt _ hPos)) ∈
          annLinkArrows S v := by
        rw [← hPi i₁ hi₁]; exact hPermP.symm.subset (List.getElem_mem hi₁)
      have hArr₂ : (us[i₂]'(by omega), us[(i₂ + 1) % us.length]'(Nat.mod_lt _ hPos)) ∈
          annLinkArrows S v := by
        rw [← hPi i₂ hi₂]; exact hPermP.symm.subset (List.getElem_mem hi₂)
      rw [hPi i₁ hi₁] at hz₁
      rw [hPi i₂ hi₂] at hz₂
      obtain ⟨t₁, ht₁, hv₁, hx₁_t, hy₁_t, hvx₁, _, _⟩ := hArrowInfo _ _ hArr₁
      obtain ⟨t₂, ht₂, hv₂, hx₂_t, hy₂_t, hvx₂, _, _⟩ := hArrowInfo _ _ hArr₂
      have hn₁ : IsNbr (us[i₁]'(by omega)) := ⟨t₁, ht₁, hv₁, hx₁_t, hvx₁.symm⟩
      have hn₂ : IsNbr (us[i₂]'(by omega)) := ⟨t₂, ht₂, hv₂, hx₂_t, hvx₂.symm⟩
      rcases hStepMem _ _ z hz₁ with rfl | ⟨hc₁, rfl⟩ <;>
        rcases hStepMem _ _ _ hz₂ with hEq | ⟨hc₂, hEq⟩
      · have hij := (hNodup_us.getElem_inj_iff).mp (hRhoInj _ _ hn₁ hn₂ hEq)
        omega
      · exact hRhoNeEdge _ _ _ hn₁ hArr₂ hc₂ hEq
      · exact hRhoNeEdge _ _ _ hn₂ hArr₁ hc₁ hEq.symm
      · rcases hInj t₁ ht₁ _ hx₁_t _ hy₁_t t₂ ht₂ _ hx₂_t _ hy₂_t hc₁ hc₂ hEq with
          ⟨hxEq, _⟩ | ⟨hCross1, hCross2⟩
        · have hij := (hNodup_us.getElem_inj_iff).mp hxEq
          omega
        · have hm₁ : i₁ = (i₂ + 1) % us.length := (hNodup_us.getElem_inj_iff).mp hCross1
          have hm₂ : (i₁ + 1) % us.length = i₂ := (hNodup_us.getElem_inj_iff).mp hCross2
          rcases hModSucc (show i₁ < us.length by omega) with s1 | ⟨e1, s1⟩ <;>
            rcases hModSucc (show i₂ < us.length by omega) with s2 | ⟨e2, s2⟩ <;> omega
    exact ⟨us', hNodup_us', hv_not_us', Or.inl ⟨hk', hPermOut⟩⟩
  · have hNeNil : us ≠ [] := by intro he; simp [he] at hk
    let L₀ : List R3 := us.dropLast
    let z_last : R3 := us.getLast hNeNil
    have hDrop : L₀ ++ [z_last] = us := List.dropLast_append_getLast hNeNil
    let linPairs : List (R3 × R3) :=
      (List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(by omega), us[i.val + 1]'(by omega))
    let Q : List (R3 × R3) := adjPairs us
    have hLinEq : linPairs = Q := hAdjEq us
    have hPermQ : (annLinkArrows S v).Perm Q := by rwa [← hLinEq]
    let us' : List R3 := Q.flatMap spliceStep ++ [rhoVert z_last]
    have hLenQ : Q.length = us.length - 1 := by simp [Q, adjPairs]
    have hk' : 2 ≤ us'.length := by
      have hle := hFlatMapLen Q spliceStep (fun e _ => hStepLen e)
      simp only [us', List.length_append, List.length_singleton]
      omega
    have hPermOut : (annLinkArrows (cutSurfByPlane w b S) v).Perm
        ((List.finRange (us'.length - 1)).map fun i =>
          (us'[i.val]'(by omega), us'[i.val + 1]'(by omega))) := by
      rw [hAdjEq us']
      have hSpliced : adjPairs us' = Q.flatMap expandArrow := by
        dsimp only [us', Q]
        rw [← hDrop]
        exact hChainSplicing L₀ z_last
      rw [hSpliced]
      exact hSurfPerm.trans (hPermFlatMap hPermQ)
    have hz_eq_idx : z_last = us[us.length - 1]'(by omega) := List.getLast_eq_getElem hNeNil
    have hQi : ∀ r (hr : r < Q.length),
        Q[r]'hr = (us[r]'(by omega), us[r + 1]'(by omega)) := by
      intro r hr
      simp [Q, adjPairs]
    have hLastArr : (us[us.length - 2]'(by omega), z_last) ∈ annLinkArrows S v := by
      have hidx : us.length - 2 < Q.length := by omega
      have hMemQ : Q[us.length - 2]'hidx ∈ Q := List.getElem_mem hidx
      rw [hQi (us.length - 2) hidx] at hMemQ
      have hEqIdx : us[us.length - 2 + 1]'(by omega) = z_last := by
        rw [hz_eq_idx]; congr 1; omega
      rw [hEqIdx] at hMemQ
      exact hPermQ.symm.subset hMemQ
    obtain ⟨t_last, ht_last, hv_last, _, hz_t, _, _, hzv_last⟩ := hArrowInfo _ _ hLastArr
    have hn_last : IsNbr z_last := ⟨t_last, ht_last, hv_last, hz_t, hzv_last⟩
    have hv_not_us' : v ∉ us' := by
      intro hv_in
      rcases List.mem_append.mp hv_in with hv_flat | hv_end
      · rcases List.mem_flatMap.mp hv_flat with ⟨⟨x, y⟩, hxyQ, hv_step⟩
        have hxyS : (x, y) ∈ annLinkArrows S v := hPermQ.symm.subset hxyQ
        obtain ⟨t, ht, hv_t, hx_t, hy_t, hvx, _, _⟩ := hArrowInfo x y hxyS
        rcases hStepMem x y v hv_step with hv_rho | ⟨hc, hv_root⟩
        · exact hRhoNeV x ⟨t, ht, hv_t, hx_t, hvx.symm⟩ hv_rho.symm
        · exact hDisj t ht x hx_t y hy_t hc (by rwa [← hv_root])
      · simp only [List.mem_singleton] at hv_end
        exact hRhoNeV z_last hn_last hv_end.symm
    have hNodup_flat : (Q.flatMap spliceStep).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun e he => hStepNodup e (hPermQ.symm.subset he), ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hlt
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro z hz₁ hz₂
      have hArr₁ : (us[i₁]'(by omega), us[i₁ + 1]'(by omega)) ∈ annLinkArrows S v := by
        rw [← hQi i₁ hi₁]; exact hPermQ.symm.subset (List.getElem_mem hi₁)
      have hArr₂ : (us[i₂]'(by omega), us[i₂ + 1]'(by omega)) ∈ annLinkArrows S v := by
        rw [← hQi i₂ hi₂]; exact hPermQ.symm.subset (List.getElem_mem hi₂)
      rw [hQi i₁ hi₁] at hz₁
      rw [hQi i₂ hi₂] at hz₂
      obtain ⟨t₁, ht₁, hv₁, hx₁_t, hy₁_t, hvx₁, _, _⟩ := hArrowInfo _ _ hArr₁
      obtain ⟨t₂, ht₂, hv₂, hx₂_t, hy₂_t, hvx₂, _, _⟩ := hArrowInfo _ _ hArr₂
      have hn₁ : IsNbr (us[i₁]'(by omega)) := ⟨t₁, ht₁, hv₁, hx₁_t, hvx₁.symm⟩
      have hn₂ : IsNbr (us[i₂]'(by omega)) := ⟨t₂, ht₂, hv₂, hx₂_t, hvx₂.symm⟩
      rcases hStepMem _ _ z hz₁ with rfl | ⟨hc₁, rfl⟩ <;>
        rcases hStepMem _ _ _ hz₂ with hEq | ⟨hc₂, hEq⟩
      · have hij := (hNodup_us.getElem_inj_iff).mp (hRhoInj _ _ hn₁ hn₂ hEq)
        omega
      · exact hRhoNeEdge _ _ _ hn₁ hArr₂ hc₂ hEq
      · exact hRhoNeEdge _ _ _ hn₂ hArr₁ hc₁ hEq.symm
      · rcases hInj t₁ ht₁ _ hx₁_t _ hy₁_t t₂ ht₂ _ hx₂_t _ hy₂_t hc₁ hc₂ hEq with
          ⟨hxEq, _⟩ | ⟨hCross1, hCross2⟩
        · have hij := (hNodup_us.getElem_inj_iff).mp hxEq
          omega
        · have hm₁ : i₁ = i₂ + 1 := (hNodup_us.getElem_inj_iff).mp hCross1
          have hm₂ : i₁ + 1 = i₂ := (hNodup_us.getElem_inj_iff).mp hCross2
          omega
    have hNodup_us' : us'.Nodup := by
      dsimp only [us']
      rw [List.nodup_append]
      refine ⟨hNodup_flat, List.nodup_singleton _, ?_⟩
      intro z hz_flat b' hz_end hEq_zb
      subst b'
      simp only [List.mem_singleton] at hz_end
      subst hz_end
      rcases List.mem_flatMap.mp hz_flat with ⟨e, heQ, hz_step⟩
      rcases List.mem_iff_getElem.mp heQ with ⟨r, hr, rfl⟩
      have hArr_r : (us[r]'(by omega), us[r + 1]'(by omega)) ∈ annLinkArrows S v := by
        rw [← hQi r hr]; exact hPermQ.symm.subset (List.getElem_mem hr)
      rw [hQi r hr] at hz_step
      obtain ⟨t_r, ht_r, hv_r, hx_r, _, hvx_r, _, _⟩ := hArrowInfo _ _ hArr_r
      have hn_r : IsNbr (us[r]'(by omega)) := ⟨t_r, ht_r, hv_r, hx_r, hvx_r.symm⟩
      rcases hStepMem _ _ _ hz_step with hEq | ⟨hc_r, hEq⟩
      · have heq_u : us[r]'(by omega) = us[us.length - 1]'(by omega) := by
          rw [← hz_eq_idx]
          exact hRhoInj _ _ hn_r hn_last hEq.symm
        have hr_eq := (hNodup_us.getElem_inj_iff).mp heq_u
        omega
      · exact hRhoNeEdge _ _ _ hn_last hArr_r hc_r hEq
    exact ⟨us', hNodup_us', hv_not_us', Or.inr ⟨hk', hPermOut⟩⟩
 have part3_new_fan (w : R3) (b : ℝ) (S : List AnnTri3) (p q : R3)
    (hNodupS : S.Nodup)
    (hDirNodup : (annDirEdges S).Nodup)
    (hSymm : ∀ x y : R3, edgeRoot w b x y = edgeRoot w b y x)
    (hDist : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1)
    (hNoPillow : ∀ t₁ ∈ S, ∀ t₂ ∈ S,
      ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} → t₁ = t₂)
    (hDisj : ∀ t ∈ S, ∀ x ∈ ({t.1, t.2.1, t.2.2} : Set R3), ∀ y ∈ ({t.1, t.2.1, t.2.2} : Set R3),
      (inner ℝ w x - b) * (inner ℝ w y - b) < 0 → edgeRoot w b x y ∉ annSurfVerts S)
    (hInj : ∀ t₁ ∈ S, ∀ x₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3), ∀ y₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3),
      ∀ t₂ ∈ S, ∀ x₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3), ∀ y₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3),
      (inner ℝ w x₁ - b) * (inner ℝ w y₁ - b) < 0 →
      (inner ℝ w x₂ - b) * (inner ℝ w y₂ - b) < 0 →
      edgeRoot w b x₁ y₁ = edgeRoot w b x₂ y₂ →
      (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂))
    (hpq_edge : (p, q) ∈ annDirEdges S)
    (hpq_cross : (inner ℝ w p - b) * (inner ℝ w q - b) < 0) :
    IsValidVertexFan (annLinkArrows (cutSurfByPlane w b S) (edgeRoot w b p q))
      (edgeRoot w b p q) := by
  obtain ⟨_, hArrowsFlat, hCutRot⟩ := part_cut_rot_and_lists w b
  have hDecT : ∀ (P : Prop) (inst : Decidable P), P → @decide P inst = true :=
    fun _ _ hp => decide_eq_true hp
  have hDecF : ∀ (P : Prop) (inst : Decidable P), ¬ P → @decide P inst = false :=
    fun _ _ hnp => decide_eq_false hnp
  have hMemVerts : ∀ (K : List AnnTri3) (z : R3),
      z ∈ annSurfVerts K ↔ ∃ t ∈ K, z ∈ ([t.1, t.2.1, t.2.2] : List R3) := by
    intro K z
    classical
    simp [annSurfVerts]
  let h : R3 → ℝ := fun x => inner ℝ w x - b
  let M : R3 := edgeRoot w b p q
  let triEdges : AnnTri3 → List (R3 × R3) := fun t =>
    [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
  let adjPairs : List R3 → List (R3 × R3) := fun L => L.zip L.tail
  let midChain : R3 → R3 → R3 → List R3 := fun u v r =>
    if @decide (h r = 0) (Classical.propDecidable _) then [r]
    else if @decide (0 < h r * h u) (Classical.propDecidable _) then [edgeRoot w b v r]
    else [r, edgeRoot w b u r]
  have hpq_ne : p ≠ q := fun heq => by
    rw [heq] at hpq_cross; exact not_le_of_gt hpq_cross (mul_self_nonneg _)
  have hAdjEq : ∀ L : List R3,
      (List.finRange (L.length - 1)).map (fun i =>
        (L[i.val]'(by omega), L[i.val + 1]'(by omega))) = adjPairs L := by
    intro L
    apply List.ext_getElem
    · simp [adjPairs]
    · intro i hi1 hi2; simp [adjPairs]
  have hCycEq : ∀ (L : List R3) (hL : 0 < L.length),
      (List.finRange L.length).map (fun i =>
        (L[i.val]'i.isLt,
         L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
        adjPairs (L ++ [L[0]'hL]) := by
    intro L hL
    apply List.ext_getElem
    · simp [adjPairs]
    · intro i hi1 hi2
      have hi_lt : i < L.length := by simpa using hi1
      have hLHS : ((List.finRange L.length).map (fun j =>
          (L[j.val]'j.isLt,
           L[(j.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))))[i]'hi1 =
          (L[i]'hi_lt, L[(i + 1) % L.length]'(Nat.mod_lt _ hL)) := by
        simp
      have hRHS : (adjPairs (L ++ [L[0]'hL]))[i]'hi2 =
          ((L ++ [L[0]'hL])[i]'(by simp; omega),
           (L ++ [L[0]'hL])[i + 1]'(by simp; omega)) := by
        simp [adjPairs]
      rw [hLHS, hRHS, List.getElem_append_left hi_lt]
      congr 1
      by_cases hlt : i + 1 < L.length
      · rw [List.getElem_append_left hlt]
        congr 1
        exact Nat.mod_eq_of_lt hlt
      · have heq : i + 1 = L.length := by omega
        simp only [heq, List.getElem_append_right (le_refl L.length),
          Nat.sub_self, List.getElem_singleton]
        congr 1
        exact Nat.mod_self L.length
  have hAdjAppend : ∀ (A : List R3) (y : R3) (rest : List R3),
      adjPairs (A ++ y :: rest) = adjPairs (A ++ [y]) ++ adjPairs (y :: rest) := by
    intro A y rest
    induction A with
    | nil => simp [adjPairs]
    | cons a as ih =>
        cases as with
        | nil => simp [adjPairs]
        | cons a₂ as' =>
            simp only [adjPairs, List.cons_append, List.tail_cons, List.zip_cons_cons] at ih ⊢
            rw [ih]
  have hFlatMapUniq : ∀ {α β : Type} {L : List α} {f : α → List β},
      (L.flatMap f).Nodup → ∀ {a₁ a₂ : α} {e : β},
      a₁ ∈ L → a₂ ∈ L → e ∈ f a₁ → e ∈ f a₂ → a₁ = a₂ := by
    intro α β L f
    induction L with
    | nil => intro _ _ _ _ h1; nomatch h1
    | cons x xs ih =>
        intro hNod a₁ a₂ e ha₁ ha₂ he₁ he₂
        rw [List.flatMap_cons, List.nodup_append] at hNod
        obtain ⟨_, hNod_xs, hDisj_x⟩ := hNod
        rcases List.mem_cons.mp ha₁ with rfl | hm₁ <;>
          rcases List.mem_cons.mp ha₂ with rfl | hm₂
        · rfl
        · exact absurd (List.mem_flatMap.mpr ⟨a₂, hm₂, he₂⟩) fun hm => hDisj_x e he₁ e hm rfl
        · exact absurd (List.mem_flatMap.mpr ⟨a₁, hm₁, he₁⟩) fun hm => hDisj_x e he₂ e hm rfl
        · exact ih hNod_xs hm₁ hm₂ he₁ he₂
  have hLoc1 : ∀ {α β : Type} (L : List α) (g : α → List β) (i₁ : Fin L.length),
      (∀ j : Fin L.length, j ≠ i₁ → g (L[j.val]'j.isLt) = []) →
      L.flatMap g = g (L[i₁.val]'i₁.isLt) := by
    intro α β L g
    induction L with
    | nil => intro i₁; exact Fin.elim0 i₁
    | cons x xs ih =>
        intro i₁ hZero
        rcases i₁ with ⟨_ | k, hk⟩
        · simp only [List.flatMap_cons, List.getElem_cons_zero]
          have hEmpty : xs.flatMap g = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro y hy
            rcases List.mem_iff_getElem.mp hy with ⟨r, hr, rfl⟩
            exact hZero ⟨r + 1, Nat.succ_lt_succ hr⟩ (by intro he; cases he)
          rw [hEmpty, List.append_nil]
        · simp only [List.flatMap_cons, List.getElem_cons_succ]
          have hx0 : g x = [] := hZero ⟨0, Nat.zero_lt_succ _⟩ (by intro he; cases he)
          rw [hx0, List.nil_append]
          exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun j hj =>
            hZero ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
              (fun he => hj (Fin.ext (Nat.succ.inj (Fin.mk.inj he)))))
  have hLoc2 : ∀ {α β : Type} (L : List α) (g : α → List β) (i₁ i₂ : Fin L.length),
      i₁ ≠ i₂ →
      (∀ j : Fin L.length, j ≠ i₁ → j ≠ i₂ → g (L[j.val]'j.isLt) = []) →
      (L.flatMap g).Perm (g (L[i₁.val]'i₁.isLt) ++ g (L[i₂.val]'i₂.isLt)) := by
    intro α β L g
    induction L with
    | nil => intro i₁; exact Fin.elim0 i₁
    | cons x xs ih =>
        intro i₁ i₂ hne hZero
        rcases i₁ with ⟨_ | k₁, hk₁⟩ <;> rcases i₂ with ⟨_ | k₂, hk₂⟩
        · exact absurd rfl hne
        · simp only [List.flatMap_cons, List.getElem_cons_zero, List.getElem_cons_succ]
          have hRest : xs.flatMap g = g (xs[k₂]'(Nat.lt_of_succ_lt_succ hk₂)) :=
            hLoc1 xs g ⟨k₂, Nat.lt_of_succ_lt_succ hk₂⟩ (fun j hj =>
              hZero ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
                (by intro he; cases he)
                (fun he => hj (Fin.ext (Nat.succ.inj (Fin.mk.inj he)))))
          rw [hRest]
        · simp only [List.flatMap_cons, List.getElem_cons_zero, List.getElem_cons_succ]
          have hRest : xs.flatMap g = g (xs[k₁]'(Nat.lt_of_succ_lt_succ hk₁)) :=
            hLoc1 xs g ⟨k₁, Nat.lt_of_succ_lt_succ hk₁⟩ (fun j hj =>
              hZero ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
                (fun he => hj (Fin.ext (Nat.succ.inj (Fin.mk.inj he))))
                (by intro he; cases he))
          rw [hRest]
          exact List.perm_append_comm
        · simp only [List.flatMap_cons, List.getElem_cons_succ]
          have hx0 : g x = [] := hZero ⟨0, Nat.zero_lt_succ _⟩
            (by intro he; cases he) (by intro he; cases he)
          rw [hx0, List.nil_append]
          exact ih ⟨k₁, Nat.lt_of_succ_lt_succ hk₁⟩ ⟨k₂, Nat.lt_of_succ_lt_succ hk₂⟩
            (fun he => hne (Fin.ext (congrArg Nat.succ (Fin.mk.inj he))))
            (fun j hj₁ hj₂ => hZero ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
              (fun he => hj₁ (Fin.ext (Nat.succ.inj (Fin.mk.inj he))))
              (fun he => hj₂ (Fin.ext (Nat.succ.inj (Fin.mk.inj he)))))
  have hSubTriVert : ∀ (p₀ p₁ p₂ z : R3),
      ∀ τ ∈ cutTriByPlane w b (p₀, p₁, p₂), z ∈ ([τ.1, τ.2.1, τ.2.2] : List R3) →
        z ∈ ({p₀, p₁, p₂} : Set R3) ∨
        ∃ a ∈ ({p₀, p₁, p₂} : Set R3), ∃ c ∈ ({p₀, p₁, p₂} : Set R3),
          h a * h c < 0 ∧ z = edgeRoot w b a c := by
    intro p₀ p₁ p₂ z τ hτ hz
    by_cases hB1 : (0 ≤ h p₀ ∧ 0 ≤ h p₁ ∧ 0 ≤ h p₂) ∨ (h p₀ ≤ 0 ∧ h p₁ ≤ 0 ∧ h p₂ ≤ 0)
    · dsimp only [cutTriByPlane] at hτ
      rw [hDecT _ _ hB1] at hτ
      simp only [↓reduceIte, List.mem_singleton] at hτ
      subst hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      exact Or.inl (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz)
    · by_cases hB2 : h p₀ = 0
      · have hc₁₂ : h p₁ * h p₂ < 0 := by
          by_contra hc; apply hB1
          rcases le_or_gt 0 (h p₁) with hp₁ | hp₁
          · rcases le_or_gt 0 (h p₂) with hp₂ | hp₂
            · exact Or.inl ⟨le_of_eq hB2.symm, hp₁, hp₂⟩
            · exact Or.inr ⟨le_of_eq hB2, le_of_eq (by nlinarith), le_of_lt hp₂⟩
          · rcases le_or_gt (h p₂) 0 with hp₂ | hp₂
            · exact Or.inr ⟨le_of_eq hB2, le_of_lt hp₁, hp₂⟩
            · exfalso; nlinarith
        dsimp only [cutTriByPlane] at hτ
        rw [hDecF _ _ hB1, hDecT _ _ hB2] at hτ
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
          rcases hz with rfl | rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨p₁, by simp, p₂, by simp, hc₁₂, rfl⟩
        · exact Or.inl (by simp)
        · exact Or.inr ⟨p₁, by simp, p₂, by simp, hc₁₂, rfl⟩
        · exact Or.inl (by simp)
      · by_cases hB3 : h p₁ = 0
        · have hc₂₀ : h p₂ * h p₀ < 0 := by
            by_contra hc; apply hB1
            rcases lt_or_gt_of_ne hB2 with hp₀ | hp₀ <;>
              rcases le_or_gt 0 (h p₂) with hp₂ | hp₂
            · exact Or.inr ⟨le_of_lt hp₀, le_of_eq hB3, le_of_eq (by nlinarith)⟩
            · exact Or.inr ⟨le_of_lt hp₀, le_of_eq hB3, le_of_lt hp₂⟩
            · exact Or.inl ⟨le_of_lt hp₀, le_of_eq hB3.symm, hp₂⟩
            · exfalso; nlinarith
          dsimp only [cutTriByPlane] at hτ
          rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecT _ _ hB3] at hτ
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
          rcases hτ with rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
            rcases hz with rfl | rfl | rfl
          · exact Or.inl (by simp)
          · exact Or.inl (by simp)
          · exact Or.inr ⟨p₂, by simp, p₀, by simp, hc₂₀, rfl⟩
          · exact Or.inl (by simp)
          · exact Or.inr ⟨p₂, by simp, p₀, by simp, hc₂₀, rfl⟩
          · exact Or.inl (by simp)
        · by_cases hB4 : h p₂ = 0
          · have hc₀₁ : h p₀ * h p₁ < 0 := by
              by_contra hc; apply hB1
              rcases lt_or_gt_of_ne hB2 with hp₀ | hp₀ <;>
                rcases lt_or_gt_of_ne hB3 with hp₁ | hp₁
              · exact Or.inr ⟨le_of_lt hp₀, le_of_lt hp₁, le_of_eq hB4⟩
              · exfalso; nlinarith
              · exfalso; nlinarith
              · exact Or.inl ⟨le_of_lt hp₀, le_of_lt hp₁, le_of_eq hB4.symm⟩
            dsimp only [cutTriByPlane] at hτ
            rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecT _ _ hB4] at hτ
            simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
            rcases hτ with rfl | rfl <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
              rcases hz with rfl | rfl | rfl
            · exact Or.inl (by simp)
            · exact Or.inl (by simp)
            · exact Or.inr ⟨p₀, by simp, p₁, by simp, hc₀₁, rfl⟩
            · exact Or.inl (by simp)
            · exact Or.inr ⟨p₀, by simp, p₁, by simp, hc₀₁, rfl⟩
            · exact Or.inl (by simp)
          · by_cases hB5 : h p₀ * h p₁ < 0 ∧ h p₀ * h p₂ < 0
            · dsimp only [cutTriByPlane] at hτ
              rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecF _ _ hB4, hDecT _ _ hB5] at hτ
              simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
              rcases hτ with rfl | rfl | rfl <;>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
                rcases hz with rfl | rfl | rfl
              · exact Or.inl (by simp)
              · exact Or.inr ⟨p₀, by simp, p₁, by simp, hB5.1, rfl⟩
              · exact Or.inr ⟨p₀, by simp, p₂, by simp, hB5.2, rfl⟩
              · exact Or.inr ⟨p₀, by simp, p₁, by simp, hB5.1, rfl⟩
              · exact Or.inl (by simp)
              · exact Or.inl (by simp)
              · exact Or.inr ⟨p₀, by simp, p₁, by simp, hB5.1, rfl⟩
              · exact Or.inl (by simp)
              · exact Or.inr ⟨p₀, by simp, p₂, by simp, hB5.2, rfl⟩
            · by_cases hB6 : h p₁ * h p₂ < 0 ∧ h p₁ * h p₀ < 0
              · dsimp only [cutTriByPlane] at hτ
                rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecF _ _ hB4,
                    hDecF _ _ hB5, hDecT _ _ hB6] at hτ
                simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
                rcases hτ with rfl | rfl | rfl <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
                  rcases hz with rfl | rfl | rfl
                · exact Or.inl (by simp)
                · exact Or.inr ⟨p₁, by simp, p₂, by simp, hB6.1, rfl⟩
                · exact Or.inr ⟨p₁, by simp, p₀, by simp, hB6.2, rfl⟩
                · exact Or.inr ⟨p₁, by simp, p₂, by simp, hB6.1, rfl⟩
                · exact Or.inl (by simp)
                · exact Or.inl (by simp)
                · exact Or.inr ⟨p₁, by simp, p₂, by simp, hB6.1, rfl⟩
                · exact Or.inl (by simp)
                · exact Or.inr ⟨p₁, by simp, p₀, by simp, hB6.2, rfl⟩
              · have hB7 : h p₂ * h p₀ < 0 ∧ h p₂ * h p₁ < 0 := by
                  rcases lt_or_gt_of_ne hB2 with hp₀ | hp₀ <;>
                    rcases lt_or_gt_of_ne hB3 with hp₁ | hp₁ <;>
                    rcases lt_or_gt_of_ne hB4 with hp₂ | hp₂
                  · exfalso; exact hB1 (Or.inr ⟨le_of_lt hp₀, le_of_lt hp₁, le_of_lt hp₂⟩)
                  · exact ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB6 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB5 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB5 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB6 ⟨by nlinarith, by nlinarith⟩
                  · exact ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hB1 (Or.inl ⟨le_of_lt hp₀, le_of_lt hp₁, le_of_lt hp₂⟩)
                dsimp only [cutTriByPlane] at hτ
                rw [hDecF _ _ hB1, hDecF _ _ hB2, hDecF _ _ hB3, hDecF _ _ hB4,
                    hDecF _ _ hB5, hDecF _ _ hB6] at hτ
                simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hτ
                rcases hτ with rfl | rfl | rfl <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
                  rcases hz with rfl | rfl | rfl
                · exact Or.inl (by simp)
                · exact Or.inr ⟨p₂, by simp, p₀, by simp, hB7.1, rfl⟩
                · exact Or.inr ⟨p₂, by simp, p₁, by simp, hB7.2, rfl⟩
                · exact Or.inr ⟨p₂, by simp, p₀, by simp, hB7.1, rfl⟩
                · exact Or.inl (by simp)
                · exact Or.inl (by simp)
                · exact Or.inr ⟨p₂, by simp, p₀, by simp, hB7.1, rfl⟩
                · exact Or.inl (by simp)
                · exact Or.inr ⟨p₂, by simp, p₁, by simp, hB7.2, rfl⟩
  rcases List.mem_flatMap.mp hpq_edge with ⟨t_pos_raw, ht_pos_raw, hpq_in_raw⟩
  rcases List.mem_iff_getElem.mp ht_pos_raw with ⟨idx_p_val, hidx_p_lt, hEq_tpos⟩
  let i_pos : Fin S.length := ⟨idx_p_val, hidx_p_lt⟩
  let t_pos : AnnTri3 := S[i_pos.val]'i_pos.isLt
  have ht_pos : t_pos ∈ S := List.getElem_mem i_pos.isLt
  have hpq_tpos : (p, q) ∈ triEdges t_pos := by
    dsimp only [t_pos, triEdges]; rwa [hEq_tpos]
  have hp_in_tpos : p ∈ ({t_pos.1, t_pos.2.1, t_pos.2.2} : Set R3) := by
    simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq_tpos
    rcases hpq_tpos with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hq_in_tpos : q ∈ ({t_pos.1, t_pos.2.1, t_pos.2.2} : Set R3) := by
    simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq_tpos
    rcases hpq_tpos with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  have hM_not_V : M ∉ annSurfVerts S :=
    hDisj t_pos ht_pos p hp_in_tpos q hq_in_tpos hpq_cross
  have hInactiveZero : ∀ t ∈ S, (p, q) ∉ triEdges t → (q, p) ∉ triEdges t →
      annLinkArrows (cutTriByPlane w b t) M = [] := by
    rintro ⟨a, c, d⟩ ht hnpq hnqp
    dsimp only [annLinkArrows]
    rw [List.filterMap_eq_nil_iff]
    intro τ hτ
    obtain ⟨dac, dcd, dda⟩ := hDist (a, c, d) ht
    dsimp only at dac dcd dda
    have hM_ne_τ : ∀ q' ∈ ([τ.1, τ.2.1, τ.2.2] : List R3), M ≠ q' := by
      intro q' hq' hEq
      rcases hSubTriVert a c d M τ hτ (hEq ▸ hq') with hM_in | ⟨x, hx, y, hy, hxy_c, hM_eq⟩
      · apply hM_not_V
        rw [hMemVerts]
        refine ⟨(a, c, d), ht, ?_⟩
        simpa only [List.mem_cons, List.not_mem_nil, or_false,
          Set.mem_insert_iff, Set.mem_singleton_iff] using hM_in
      · have hpq_in : p ∈ ({a, c, d} : Set R3) ∧ q ∈ ({a, c, d} : Set R3) := by
          rcases hInj t_pos ht_pos p hp_in_tpos q hq_in_tpos (a, c, d) ht x hx y hy
              hpq_cross hxy_c hM_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hx, hy⟩
          · exact ⟨hy, hx⟩
        rcases hpq_in with ⟨hp_t, hq_t⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_t hq_t
        rcases hp_t with rfl | rfl | rfl <;> rcases hq_t with rfl | rfl | rfl
        · exact hpq_ne rfl
        · exact hnpq (by simp [triEdges])
        · exact hnqp (by simp [triEdges])
        · exact hnqp (by simp [triEdges])
        · exact hpq_ne rfl
        · exact hnpq (by simp [triEdges])
        · exact hnpq (by simp [triEdges])
        · exact hnqp (by simp [triEdges])
        · exact hpq_ne rfl
    simp [hM_ne_τ τ.1 (by simp), hM_ne_τ τ.2.1 (by simp),
      hM_ne_τ τ.2.2 (by simp)]
  have hExtract3rd : ∀ (u v : R3) (t : AnnTri3), t ∈ S → (u, v) ∈ triEdges t →
      ∃ r : R3, ({t.1, t.2.1, t.2.2} : Set R3) = {u, v, r} ∧
        u ≠ v ∧ v ≠ r ∧ r ≠ u ∧
        ∀ z : R3, annLinkArrows (cutTriByPlane w b t) z =
          annLinkArrows (cutTriByPlane w b (u, v, r)) z := by
    rintro u v ⟨a, c, d⟩ ht huv
    obtain ⟨dac, dcd, dda⟩ := hDist (a, c, d) ht
    dsimp only at dac dcd dda
    simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨d, rfl, dac, dcd, dda, fun _ => rfl⟩
    · refine ⟨a, ?_, dcd, dda, dac, fun z => (hCutRot a u v z dac dcd dda).symm⟩
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · refine ⟨c, ?_, dda, dac, dcd, fun z => hCutRot u v c z dda dac dcd⟩
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hSingleSide : ∀ (u v r : R3) (t : AnnTri3), t ∈ S →
      ({t.1, t.2.1, t.2.2} : Set R3) = {u, v, r} →
      u ≠ v → v ≠ r → r ≠ u → h u * h v < 0 →
      (annLinkArrows (cutTriByPlane w b (u, v, r)) (edgeRoot w b u v)).Perm
        (adjPairs ([v] ++ midChain u v r ++ [u])) ∧
      1 ≤ (midChain u v r).length ∧
      (midChain u v r).Nodup ∧
      (∀ z ∈ midChain u v r,
        z = r ∨ (h v * h r < 0 ∧ z = edgeRoot w b v r) ∨
        (h u * h r < 0 ∧ z = edgeRoot w b u r)) := by
    intro u v r t ht hSetEq huv hvr hru hc_uv
    have hu_t : u ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by rw [hSetEq]; simp
    have hv_t : v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by rw [hSetEq]; simp
    have hr_t : r ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by rw [hSetEq]; simp
    have hu_V : u ∈ annSurfVerts S :=
      (hMemVerts S u).mpr ⟨t, ht, by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hu_t⟩
    have hv_V : v ∈ annSurfVerts S :=
      (hMemVerts S v).mpr ⟨t, ht, by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hv_t⟩
    have hr_V : r ∈ annSurfVerts S :=
      (hMemVerts S r).mpr ⟨t, ht, by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hr_t⟩
    let M_uv : R3 := edgeRoot w b u v
    have hMuv_not : M_uv ∉ annSurfVerts S := hDisj t ht u hu_t v hv_t hc_uv
    have hMu : M_uv ≠ u := fun e => hMuv_not (e ▸ hu_V)
    have hMv : M_uv ≠ v := fun e => hMuv_not (e ▸ hv_V)
    have hMr : M_uv ≠ r := fun e => hMuv_not (e ▸ hr_V)
    have hnB1 : ¬ ((0 ≤ h u ∧ 0 ≤ h v ∧ 0 ≤ h r) ∨ (h u ≤ 0 ∧ h v ≤ 0 ∧ h r ≤ 0)) := by
      rintro (⟨a0, a1, _⟩ | ⟨a0, a1, _⟩) <;> nlinarith
    have hnu0 : h u ≠ 0 := fun e => by rw [e, zero_mul] at hc_uv; exact lt_irrefl 0 hc_uv
    have hnv0 : h v ≠ 0 := fun e => by rw [e, mul_zero] at hc_uv; exact lt_irrefl 0 hc_uv
    by_cases hr0 : h r = 0
    · have hCut : cutTriByPlane w b (u, v, r) = [(r, u, M_uv), (r, M_uv, v)] := by
        dsimp only [cutTriByPlane, M_uv]
        rw [hDecF _ _ hnB1, hDecF _ _ hnu0, hDecF _ _ hnv0, hDecT _ _ hr0]; rfl
      have hMid : midChain u v r = [r] := by
        dsimp only [midChain]; simp [hr0]
      rw [hCut, hMid]
      refine ⟨?_, by simp, List.nodup_singleton r, fun z hz => Or.inl (List.mem_singleton.mp hz)⟩
      have hL : annLinkArrows [(r, u, M_uv), (r, M_uv, v)] M_uv = [(r, u), (v, r)] := by
        dsimp only [annLinkArrows]
        simp [hMu, hMr]
      have hR : adjPairs ([v] ++ [r] ++ [u]) = [(v, r), (r, u)] := rfl
      rw [hL, hR]
      exact List.Perm.swap _ _ []
    · by_cases hru_pos : 0 < h r * h u
      · have hcvr : h v * h r < 0 := by
          rcases lt_or_gt_of_ne hnu0 with su | su
          · have sv : 0 < h v := by nlinarith
            have sr : h r < 0 := by nlinarith
            nlinarith
          · have sv : h v < 0 := by nlinarith
            have sr : 0 < h r := by nlinarith
            nlinarith
        have hc_vu : h v * h u < 0 := by linarith
        have hnB5 : ¬ (h u * h v < 0 ∧ h u * h r < 0) := fun hc => by linarith [hc.2]
        have hB6 : h v * h r < 0 ∧ h v * h u < 0 := ⟨hcvr, hc_vu⟩
        let M₁ : R3 := edgeRoot w b v r
        have hM_ne_M1 : M_uv ≠ M₁ := by
          intro hEq
          rcases hInj t ht u hu_t v hv_t t ht v hv_t r hr_t hc_uv hcvr hEq with
            ⟨e1, _⟩ | ⟨e1, _⟩
          · exact huv e1
          · exact hru e1.symm
        have hCut : cutTriByPlane w b (u, v, r) =
            [(v, M₁, M_uv), (M₁, r, u), (M₁, u, M_uv)] := by
          dsimp only [cutTriByPlane, M₁, M_uv]
          rw [hDecF _ _ hnB1, hDecF _ _ hnu0, hDecF _ _ hnv0, hDecF _ _ hr0,
              hDecF _ _ hnB5, hDecT _ _ hB6, hSymm v u]; rfl
        have hMid : midChain u v r = [M₁] := by
          dsimp only [midChain, M₁]
          rw [hDecF _ _ hr0, hDecT _ _ hru_pos]; rfl
        rw [hCut, hMid]
        refine ⟨?_, by simp, List.nodup_singleton M₁,
          fun z hz => Or.inr (Or.inl ⟨hcvr, List.mem_singleton.mp hz⟩)⟩
        have hL : annLinkArrows [(v, M₁, M_uv), (M₁, r, u), (M₁, u, M_uv)] M_uv =
            [(v, M₁), (M₁, u)] := by
          dsimp only [annLinkArrows]
          simp [decide_eq_true_eq, hMu, hMv, hMr, hM_ne_M1]
        rw [hL]
        exact List.Perm.refl _
      · have hcur : h u * h r < 0 := by
          rcases lt_or_gt_of_ne hr0 with sr | sr <;>
            rcases lt_or_gt_of_ne hnu0 with su | su <;> nlinarith
        have hB5 : h u * h v < 0 ∧ h u * h r < 0 := ⟨hc_uv, hcur⟩
        let M₂ : R3 := edgeRoot w b u r
        have hM_ne_M2 : M_uv ≠ M₂ := by
          intro hEq
          rcases hInj t ht u hu_t v hv_t t ht u hu_t r hr_t hc_uv hcur hEq with
            ⟨_, e2⟩ | ⟨e1, _⟩
          · exact hvr e2
          · exact hru e1.symm
        have hr_ne_M2 : r ≠ M₂ := fun e =>
          hDisj t ht u hu_t r hr_t hcur (by change M₂ ∈ annSurfVerts S; rwa [← e])
        have hCut : cutTriByPlane w b (u, v, r) =
            [(u, M_uv, M₂), (M_uv, v, r), (M_uv, r, M₂)] := by
          dsimp only [cutTriByPlane, M_uv, M₂]
          rw [hDecF _ _ hnB1, hDecF _ _ hnu0, hDecF _ _ hnv0, hDecF _ _ hr0, hDecT _ _ hB5]; rfl
        have hMid : midChain u v r = [r, M₂] := by
          dsimp only [midChain, M₂]
          rw [hDecF _ _ hr0, hDecF _ _ hru_pos]; rfl
        rw [hCut, hMid]
        refine ⟨?_, by simp, ?_, ?_⟩
        · have hL : annLinkArrows [(u, M_uv, M₂), (M_uv, v, r), (M_uv, r, M₂)] M_uv =
              [(M₂, u), (v, r), (r, M₂)] := by
            dsimp only [annLinkArrows]
            simp [hMu]
          have hR : adjPairs ([v] ++ [r, M₂] ++ [u]) = [(v, r), (r, M₂), (M₂, u)] := rfl
          rw [hL, hR]
          exact (List.Perm.swap (v, r) (M₂, u) [(r, M₂)]).trans
            (List.Perm.cons (v, r) (List.Perm.swap (r, M₂) (M₂, u) []))
        · simp [hr_ne_M2]
        · intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hcur, rfl⟩)
  obtain ⟨r_pos, hSet_pos, _, hqr_pos, hrp_pos, hRot_pos⟩ :=
    hExtract3rd p q t_pos ht_pos hpq_tpos
  obtain ⟨hPerm_pos, hLen_pos, hNod_pos, hMem_pos⟩ :=
    hSingleSide p q r_pos t_pos ht_pos hSet_pos hpq_ne hqr_pos hrp_pos hpq_cross
  have hp_V : p ∈ annSurfVerts S :=
    (hMemVerts S p).mpr ⟨t_pos, ht_pos, by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hp_in_tpos⟩
  have hq_V : q ∈ annSurfVerts S :=
    (hMemVerts S q).mpr ⟨t_pos, ht_pos, by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hq_in_tpos⟩
  have hr_pos_in : r_pos ∈ ({t_pos.1, t_pos.2.1, t_pos.2.2} : Set R3) := by rw [hSet_pos]; simp
  have hr_pos_V : r_pos ∈ annSurfVerts S :=
    (hMemVerts S r_pos).mpr ⟨t_pos, ht_pos, by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hr_pos_in⟩
  have hMid_not_pqM : ∀ (u v r : R3) (t : AnnTri3), t ∈ S →
      ({t.1, t.2.1, t.2.2} : Set R3) = {u, v, r} →
      ({u, v} : Set R3) = {p, q} →
      v ≠ r → r ≠ u →
      (∀ z ∈ midChain u v r,
        z = r ∨ (h v * h r < 0 ∧ z = edgeRoot w b v r) ∨
        (h u * h r < 0 ∧ z = edgeRoot w b u r)) →
      ∀ z ∈ midChain u v r, z ≠ p ∧ z ≠ q ∧ z ≠ M := by
    intro u v r t ht hSet_t hSet_uv hvr hru hMem_m z hz
    have hu_t : u ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by rw [hSet_t]; simp
    have hv_t : v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by rw [hSet_t]; simp
    have hr_t : r ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by rw [hSet_t]; simp
    have hr_V : r ∈ annSurfVerts S :=
      (hMemVerts S r).mpr ⟨t, ht, by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hr_t⟩
    have hr_not_pq : r ∉ ({p, q} : Set R3) := by
      rw [← hSet_uv]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact hru rfl
      · exact hvr rfl
    have hr_ne_p : r ≠ p := fun e => hr_not_pq (by simp [e])
    have hr_ne_q : r ≠ q := fun e => hr_not_pq (by simp [e])
    rcases hMem_m z hz with rfl | ⟨hcvr, rfl⟩ | ⟨hcur, rfl⟩
    · exact ⟨hr_ne_p, hr_ne_q, fun e => hM_not_V (by rwa [← e])⟩
    · have hnotV := hDisj t ht v hv_t r hr_t hcvr
      refine ⟨fun e => hnotV (by rwa [e]), fun e => hnotV (by rwa [e]), fun e => ?_⟩
      rcases hInj t ht v hv_t r hr_t t_pos ht_pos p hp_in_tpos q hq_in_tpos hcvr hpq_cross e with
        ⟨_, er⟩ | ⟨_, er⟩
      · exact hr_ne_q er
      · exact hr_ne_p er
    · have hnotV := hDisj t ht u hu_t r hr_t hcur
      refine ⟨fun e => hnotV (by rwa [e]), fun e => hnotV (by rwa [e]), fun e => ?_⟩
      rcases hInj t ht u hu_t r hr_t t_pos ht_pos p hp_in_tpos q hq_in_tpos hcur hpq_cross e with
        ⟨_, er⟩ | ⟨_, er⟩
      · exact hr_ne_q er
      · exact hr_ne_p er
  by_cases hqp_edge : (q, p) ∈ annDirEdges S
  · rcases List.mem_flatMap.mp hqp_edge with ⟨t_neg_raw, ht_neg_raw, hqp_in_raw⟩
    rcases List.mem_iff_getElem.mp ht_neg_raw with ⟨idx_n_val, hidx_n_lt, hEq_tneg⟩
    let i_neg : Fin S.length := ⟨idx_n_val, hidx_n_lt⟩
    let t_neg : AnnTri3 := S[i_neg.val]'i_neg.isLt
    have ht_neg : t_neg ∈ S := List.getElem_mem i_neg.isLt
    have hqp_tneg : (q, p) ∈ triEdges t_neg := by
      dsimp only [t_neg, triEdges]; rwa [hEq_tneg]
    have hqp_cross : h q * h p < 0 := by linarith
    have ht_ne : t_pos ≠ t_neg := by
      intro hEqT
      rw [← hEqT] at hqp_tneg
      obtain ⟨d01, d12, d20⟩ := hDist t_pos ht_pos
      simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpq_tpos hqp_tneg
      rcases hpq_tpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hqp_tneg with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hpq_ne e2
      · exact d20 e2.symm
      · exact d12 e1
      · exact d20 e1
      · exact hpq_ne e2
      · exact d01 e2.symm
      · exact d12 e2.symm
      · exact d01 e1
      · exact hpq_ne e2
    have hi_ne : i_pos ≠ i_neg := fun e => ht_ne (by dsimp only [t_pos, t_neg]; rw [e])
    obtain ⟨r_neg, hSet_neg, _, hpr_neg, hrq_neg, hRot_neg⟩ :=
      hExtract3rd q p t_neg ht_neg hqp_tneg
    obtain ⟨hPerm_neg, hLen_neg, hNod_neg, hMem_neg⟩ :=
      hSingleSide q p r_neg t_neg ht_neg hSet_neg hpq_ne.symm hpr_neg hrq_neg hqp_cross
    have hr_ne : r_pos ≠ r_neg := by
      intro hrEq
      apply ht_ne
      apply hNoPillow t_pos ht_pos t_neg ht_neg
      rw [hSet_pos, hSet_neg, hrEq]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hSurfTwo : (annLinkArrows (cutSurfByPlane w b S) M).Perm
        (annLinkArrows (cutTriByPlane w b t_pos) M ++
         annLinkArrows (cutTriByPlane w b t_neg) M) := by
      dsimp only [cutSurfByPlane]
      rw [hArrowsFlat]
      refine hLoc2 S (fun t => annLinkArrows (cutTriByPlane w b t) M) i_pos i_neg hi_ne ?_
      intro j hj₁ hj₂
      refine hInactiveZero (S[j.val]'j.isLt) (List.getElem_mem j.isLt) ?_ ?_
      · intro hpq_j
        have hEqT : S[j.val]'j.isLt = t_pos :=
          hFlatMapUniq hDirNodup (List.getElem_mem j.isLt) ht_pos hpq_j hpq_tpos
        exact hj₁ (Fin.ext ((hNodupS.getElem_inj_iff).mp hEqT))
      · intro hqp_j
        have hEqT : S[j.val]'j.isLt = t_neg :=
          hFlatMapUniq hDirNodup (List.getElem_mem j.isLt) ht_neg hqp_j hqp_tneg
        exact hj₂ (Fin.ext ((hNodupS.getElem_inj_iff).mp hEqT))
    let mid_p : List R3 := midChain p q r_pos
    let mid_n : List R3 := midChain q p r_neg
    let us_M : List R3 := [q] ++ mid_p ++ [p] ++ mid_n
    have hk_M : 3 ≤ us_M.length := by
      simp only [us_M, List.length_append, List.length_singleton, mid_p, mid_n]
      omega
    have hus_M0 : us_M[0]'(by omega) = q := rfl
    have hPermCyc : (annLinkArrows (cutSurfByPlane w b S) M).Perm
        ((List.finRange us_M.length).map fun i =>
          (us_M[i.val]'i.isLt,
           us_M[(i.val + 1) % us_M.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
      rw [hCycEq us_M (by omega), hus_M0]
      have hSplitAdj : adjPairs (us_M ++ [q]) =
          adjPairs ([q] ++ mid_p ++ [p]) ++ adjPairs ([p] ++ mid_n ++ [q]) := by
        have hAssoc : us_M ++ [q] = ([q] ++ mid_p) ++ p :: (mid_n ++ [q]) := by
          simp [us_M]
        rw [hAssoc, hAdjAppend ([q] ++ mid_p) p (mid_n ++ [q])]
        simp
      rw [hSplitAdj]
      have hP1 : (annLinkArrows (cutTriByPlane w b t_pos) M).Perm
          (adjPairs ([q] ++ mid_p ++ [p])) := by
        rw [hRot_pos M]; exact hPerm_pos
      have hP2 : (annLinkArrows (cutTriByPlane w b t_neg) M).Perm
          (adjPairs ([p] ++ mid_n ++ [q])) := by
        rw [hRot_neg M, show M = edgeRoot w b q p from hSymm p q]; exact hPerm_neg
      exact hSurfTwo.trans (hP1.append hP2)
    have hSep_pos := hMid_not_pqM p q r_pos t_pos ht_pos hSet_pos rfl hqr_pos hrp_pos hMem_pos
    have hSep_neg := hMid_not_pqM q p r_neg t_neg ht_neg hSet_neg
      (by ext z; simp [or_comm]) hpr_neg hrq_neg hMem_neg
    have hDisj_mids : List.Disjoint mid_p mid_n := by
      rw [List.disjoint_left]
      intro z hz_p hz_n
      have hr_neg_in : r_neg ∈ ({t_neg.1, t_neg.2.1, t_neg.2.2} : Set R3) := by rw [hSet_neg]; simp
      have hr_neg_V : r_neg ∈ annSurfVerts S :=
        (hMemVerts S r_neg).mpr ⟨t_neg, ht_neg, by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hr_neg_in⟩
      have hp_in_tneg : p ∈ ({t_neg.1, t_neg.2.1, t_neg.2.2} : Set R3) := by rw [hSet_neg]; simp
      have hq_in_tneg : q ∈ ({t_neg.1, t_neg.2.1, t_neg.2.2} : Set R3) := by rw [hSet_neg]; simp
      rcases hMem_pos z hz_p with rfl | ⟨hc1, rfl⟩ | ⟨hc1, rfl⟩ <;>
        rcases hMem_neg _ hz_n with hEq | ⟨hc2, hEq⟩ | ⟨hc2, hEq⟩
      · exact hr_ne hEq
      · exact hDisj t_neg ht_neg p hp_in_tneg r_neg hr_neg_in hc2 (by rwa [← hEq])
      · exact hDisj t_neg ht_neg q hq_in_tneg r_neg hr_neg_in hc2 (by rwa [← hEq])
      · exact hDisj t_pos ht_pos q hq_in_tpos r_pos hr_pos_in hc1 (by rwa [hEq])
      · rcases hInj t_pos ht_pos q hq_in_tpos r_pos hr_pos_in
            t_neg ht_neg p hp_in_tneg r_neg hr_neg_in hc1 hc2 hEq with ⟨_, er⟩ | ⟨_, er⟩
        · exact hr_ne er
        · exact hrp_pos er
      · rcases hInj t_pos ht_pos q hq_in_tpos r_pos hr_pos_in
            t_neg ht_neg q hq_in_tneg r_neg hr_neg_in hc1 hc2 hEq with ⟨_, er⟩ | ⟨_, er⟩
        · exact hr_ne er
        · exact hqr_pos er.symm
      · exact hDisj t_pos ht_pos p hp_in_tpos r_pos hr_pos_in hc1 (by rwa [hEq])
      · rcases hInj t_pos ht_pos p hp_in_tpos r_pos hr_pos_in
            t_neg ht_neg p hp_in_tneg r_neg hr_neg_in hc1 hc2 hEq with ⟨_, er⟩ | ⟨_, er⟩
        · exact hr_ne er
        · exact hrp_pos er
      · rcases hInj t_pos ht_pos p hp_in_tpos r_pos hr_pos_in
            t_neg ht_neg q hq_in_tneg r_neg hr_neg_in hc1 hc2 hEq with ⟨_, er⟩ | ⟨_, er⟩
        · exact hr_ne er
        · exact hqr_pos er.symm
    have hM_not_usM : M ∉ us_M := by
      simp only [us_M, List.mem_append, List.mem_singleton]
      rintro (((hMq | hm_p) | hMp) | hm_n)
      · exact hM_not_V (by rwa [hMq])
      · exact (hSep_pos M hm_p).2.2 rfl
      · exact hM_not_V (by rwa [hMp])
      · exact (hSep_neg M hm_n).2.2 rfl
    have hNod_usM : us_M.Nodup := by
      have h1 : ([q] ++ mid_p).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_singleton q, hNod_pos, ?_⟩
        intro z hz1 b' hz2 hEq_zb
        subst b'
        exact (hSep_pos z hz2).2.1 (List.mem_singleton.mp hz1)
      have h2 : (([q] ++ mid_p) ++ [p]).Nodup := by
        rw [List.nodup_append]
        refine ⟨h1, List.nodup_singleton p, ?_⟩
        intro z hz1 b' hz2 hEq_zb
        subst b'
        have hzp : z = p := List.mem_singleton.mp hz2
        rcases List.mem_append.mp hz1 with hzq | hzm
        · exact hpq_ne (hzp.symm.trans (List.mem_singleton.mp hzq))
        · exact (hSep_pos z hzm).1 hzp
      dsimp only [us_M]
      rw [List.nodup_append]
      refine ⟨h2, hNod_neg, ?_⟩
      intro z hz1 b' hz2 hEq_zb
      subst b'
      rcases List.mem_append.mp hz1 with hza | hzp
      · rcases List.mem_append.mp hza with hzq | hzm
        · exact (hSep_neg z hz2).2.1 (List.mem_singleton.mp hzq)
        · exact List.disjoint_left.mp hDisj_mids hzm hz2
      · exact (hSep_neg z hz2).1 (List.mem_singleton.mp hzp)
    exact ⟨us_M, hNod_usM, hM_not_usM, Or.inl ⟨hk_M, hPermCyc⟩⟩
  · have hSurfOne : annLinkArrows (cutSurfByPlane w b S) M =
        annLinkArrows (cutTriByPlane w b t_pos) M := by
      dsimp only [cutSurfByPlane]
      rw [hArrowsFlat]
      refine hLoc1 S (fun t => annLinkArrows (cutTriByPlane w b t) M) i_pos ?_
      intro j hj
      refine hInactiveZero (S[j.val]'j.isLt) (List.getElem_mem j.isLt) ?_ ?_
      · intro hpq_j
        have hEqT : S[j.val]'j.isLt = t_pos :=
          hFlatMapUniq hDirNodup (List.getElem_mem j.isLt) ht_pos hpq_j hpq_tpos
        exact hj (Fin.ext ((hNodupS.getElem_inj_iff).mp hEqT))
      · intro hqp_j
        exact hqp_edge (List.mem_flatMap.mpr ⟨S[j.val]'j.isLt, List.getElem_mem j.isLt, hqp_j⟩)
    let mid_p : List R3 := midChain p q r_pos
    let us_M : List R3 := [q] ++ mid_p ++ [p]
    have hk_M : 2 ≤ us_M.length := by
      simp only [us_M, List.length_append, List.length_singleton, mid_p]
      omega
    have hPermLin : (annLinkArrows (cutSurfByPlane w b S) M).Perm
        ((List.finRange (us_M.length - 1)).map fun i =>
          (us_M[i.val]'(by omega), us_M[i.val + 1]'(by omega))) := by
      rw [hSurfOne, hRot_pos M, hAdjEq us_M]
      exact hPerm_pos
    have hSep_pos := hMid_not_pqM p q r_pos t_pos ht_pos hSet_pos rfl hqr_pos hrp_pos hMem_pos
    have hM_not_usM : M ∉ us_M := by
      simp only [us_M, List.mem_append, List.mem_singleton]
      rintro ((hMq | hm_p) | hMp)
      · exact hM_not_V (by rwa [hMq])
      · exact (hSep_pos M hm_p).2.2 rfl
      · exact hM_not_V (by rwa [hMp])
    have hNod_usM : us_M.Nodup := by
      have h1 : ([q] ++ mid_p).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_singleton q, hNod_pos, ?_⟩
        intro z hz1 b' hz2 hEq_zb
        subst b'
        exact (hSep_pos z hz2).2.1 (List.mem_singleton.mp hz1)
      dsimp only [us_M]
      rw [List.nodup_append]
      refine ⟨h1, List.nodup_singleton p, ?_⟩
      intro z hz1 b' hz2 hEq_zb
      subst b'
      have hzp : z = p := List.mem_singleton.mp hz2
      rcases List.mem_append.mp hz1 with hzq | hzm
      · exact hpq_ne (hzp.symm.trans (List.mem_singleton.mp hzq))
      · exact (hSep_pos z hzm).1 hzp
    exact ⟨us_M, hNod_usM, hM_not_usM, Or.inr ⟨hk_M, hPermLin⟩⟩
 intro w b S hS
 dsimp only
 intro v hv
 obtain ⟨hSymm, hDist, hNoPillow, hDisj, hInj, hVerts⟩ := part1_rigidity w b S hS
 rcases hVerts v hv with hv_old | ⟨p, q, hpq_edge, hpq_cross, rfl⟩
 · exact part2_old_fan w b S v hv_old (hS.2.2.2.2 v hv_old) hSymm hDist hDisj hInj
 · exact part3_new_fan w b S p q hS.1 hS.2.1 hSymm hDist hNoPillow hDisj hInj hpq_edge hpq_cross


theorem cut_surf_by_plane_bdry_and_chi : ∀ (w : R3) (b : ℝ) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S₁ := cutSurfByPlane w b S;
       annBdryCarrier S₁ = annBdryCarrier S ∧
       annNegTwoChi S₁ = annNegTwoChi S) :=
by
  intro w b S hS
  dsimp only
  let h : R3 → ℝ := fun x => inner ℝ w x - b
  let pCross : R3 × R3 → Bool := fun e =>
    @decide (h e.1 * h e.2 < 0) (Classical.propDecidable _)
  let splitE : R3 × R3 → List (R3 × R3) := fun e =>
    if pCross e then [(e.1, edgeRoot w b e.1 e.2), (edgeRoot w b e.1 e.2, e.2)] else [e]
  let triE : AnnTri3 → List (R3 × R3) := fun t =>
    [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
  have hDecT : ∀ {P : Prop}, P → @decide P (Classical.propDecidable _) = true :=
    fun hP => @decide_eq_true _ (Classical.propDecidable _) hP
  have hDecF : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable _) = false :=
    fun hP => @decide_eq_false _ (Classical.propDecidable _) hP
  have hpCrossT : ∀ {e : R3 × R3}, h e.1 * h e.2 < 0 → pCross e = true :=
    fun hp => hDecT hp
  have hpCrossF : ∀ {e : R3 × R3}, ¬ (h e.1 * h e.2 < 0) → pCross e = false :=
    fun hp => hDecF hp
  have hpCrossIff : ∀ e : R3 × R3, pCross e = true ↔ h e.1 * h e.2 < 0 := by
    intro e
    by_cases hp : h e.1 * h e.2 < 0
    · exact ⟨fun _ => hp, fun _ => hpCrossT hp⟩
    · simp [hpCrossF hp, hp]
  have hSurfVertsNodup : ∀ K : List AnnTri3, (annSurfVerts K).Nodup := by
    intro K
    unfold annSurfVerts
    exact @List.nodup_dedup R3 (Classical.decEq R3) _
  have hMemSurfVerts : ∀ (K : List AnnTri3) (z : R3),
      z ∈ annSurfVerts K ↔ ∃ t ∈ K, z ∈ ([t.1, t.2.1, t.2.2] : List R3) := by
    intro K z
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]

  
  
  
  have hLexTot : ∀ p q : R3, lexLeR3 p q ∨ lexLeR3 q p := by
    intro p q
    unfold lexLeR3
    rcases lt_trichotomy (p 0) (q 0) with h0 | h0 | h0
    · exact Or.inl (Or.inl h0)
    · rcases lt_trichotomy (p 1) (q 1) with h1 | h1 | h1
      · exact Or.inl (Or.inr ⟨h0, Or.inl h1⟩)
      · rcases le_total (p 2) (q 2) with h2 | h2
        · exact Or.inl (Or.inr ⟨h0, Or.inr ⟨h1, h2⟩⟩)
        · exact Or.inr (Or.inr ⟨h0.symm, Or.inr ⟨h1.symm, h2⟩⟩)
      · exact Or.inr (Or.inr ⟨h0.symm, Or.inl h1⟩)
    · exact Or.inr (Or.inl h0)

  have hLexAnti : ∀ {p q : R3}, lexLeR3 p q → lexLeR3 q p → p = q := by
    intro p q hpq hqp
    unfold lexLeR3 at hpq hqp
    have hCoords : p 0 = q 0 ∧ p 1 = q 1 ∧ p 2 = q 2 := by
      rcases hpq with h0 | ⟨h0, h1 | ⟨h1, h2⟩⟩ <;>
        rcases hqp with g0 | ⟨g0, g1 | ⟨g1, g2⟩⟩ <;>
        refine ⟨by linarith, by linarith, by linarith⟩
    ext i
    fin_cases i
    · simpa using hCoords.1
    · simpa using hCoords.2.1
    · simpa using hCoords.2.2

  have hRootSymm : ∀ p q : R3, edgeRoot w b p q = edgeRoot w b q p := by
    intro p q
    by_cases hpq : p = q
    · subst hpq; rfl
    · unfold edgeRoot
      by_cases h1 : lexLeR3 p q
      · have h2 : ¬ lexLeR3 q p := fun h => hpq (hLexAnti h1 h)
        rw [hDecT h1, hDecF h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
      · have h2 : lexLeR3 q p := (hLexTot p q).resolve_left h1
        rw [hDecF h1, hDecT h2]
        simp only [Bool.false_eq_true, ↓reduceIte]

  have hAff : ∀ (a c : R3) (α β : ℝ), α + β = 1 →
      h (α • a + β • c) = α * h a + β * h c := by
    intro a c α β hαβ
    dsimp only [h]
    calc inner ℝ w (α • a + β • c) - b
        = α * inner ℝ w a + β * inner ℝ w c - 1 * b := by
            rw [inner_add_right, inner_smul_right, inner_smul_right, one_mul]
      _ = α * inner ℝ w a + β * inner ℝ w c - (α + β) * b := by rw [hαβ]
      _ = α * (inner ℝ w a - b) + β * (inner ℝ w c - b) := by ring

  have hRootCore : ∀ (a c : R3), h a * h c < 0 →
      let lam := -h a / (h c - h a)
      0 < lam ∧ lam < 1 ∧ h ((1 - lam) • a + lam • c) = 0 := by
    intro a c hac
    dsimp only
    let lam : ℝ := -h a / (h c - h a)
    have hBounds : 0 < lam ∧ lam < 1 ∧ h c - h a ≠ 0 := by
      rcases lt_trichotomy (h a) 0 with han | haz | hap
      · have hcp : 0 < h c := by nlinarith
        refine ⟨div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith), by linarith⟩
      · exfalso; rw [haz, zero_mul] at hac; exact lt_irrefl 0 hac
      · have hcn : h c < 0 := by nlinarith
        refine ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
          (div_lt_one_of_neg (by linarith)).mpr (by linarith), by linarith⟩
    refine ⟨hBounds.1, hBounds.2.1, ?_⟩
    rw [hAff a c (1 - lam) lam (by ring)]
    have hmul : lam * (h c - h a) = -h a := div_mul_cancel₀ (-h a) hBounds.2.2
    linear_combination hmul

  have hEdgeRoot : ∀ (p q : R3), h p * h q < 0 →
      ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧
        edgeRoot w b p q = (1 - μ) • p + μ • q ∧
        h (edgeRoot w b p q) = 0 := by
    intro p q hpq
    unfold edgeRoot
    by_cases hLex : lexLeR3 p q
    · rw [hDecT hLex]
      simp only [↓reduceIte]
      obtain ⟨h0, h1, hroot⟩ := hRootCore p q hpq
      exact ⟨-h p / (h q - h p), h0, h1, rfl, hroot⟩
    · rw [hDecF hLex]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hqp : h q * h p < 0 := by linarith
      obtain ⟨h0, h1, hroot⟩ := hRootCore q p hqp
      let lam' : ℝ := -h q / (h p - h q)
      refine ⟨1 - lam', by dsimp [lam']; linarith, by dsimp [lam']; linarith, ?_, hroot⟩
      change (1 - lam') • q + lam' • p = (1 - (1 - lam')) • p + (1 - lam') • q
      rw [sub_sub_cancel, add_comm]

  have hSegUnion : ∀ p q : R3, h p * h q < 0 →
      segment ℝ p (edgeRoot w b p q) ∪ segment ℝ (edgeRoot w b p q) q = segment ℝ p q := by
    intro p q hpq
    let M := edgeRoot w b p q
    obtain ⟨μ, hμ0, hμ1, hM, _⟩ := hEdgeRoot p q hpq
    have hM_seg : M ∈ segment ℝ p q := by
      rw [segment_eq_image]
      exact ⟨μ, ⟨le_of_lt hμ0, le_of_lt hμ1⟩, hM.symm⟩
    refine Set.Subset.antisymm
      (Set.union_subset
        ((convex_segment p q).segment_subset (left_mem_segment ℝ p q) hM_seg)
        ((convex_segment p q).segment_subset hM_seg (right_mem_segment ℝ p q))) ?_
    intro y hy
    rw [segment_eq_image] at hy
    rcases hy with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    rcases le_total θ μ with hle | hge
    · left
      rw [segment_eq_image]
      refine ⟨θ / μ, ⟨div_nonneg hθ0 (le_of_lt hμ0), (div_le_one hμ0).mpr hle⟩, ?_⟩
      have hsμ : (θ / μ) * μ = θ := div_mul_cancel₀ θ (ne_of_gt hμ0)
      ext i
      have hMi := congr_arg (fun u : R3 => u i) hM
      simp at hMi ⊢
      rw [hMi]
      linear_combination hsμ * (q i - p i)
    · right
      rw [segment_eq_image]
      have h1μ : 0 < 1 - μ := by linarith
      refine ⟨(θ - μ) / (1 - μ),
        ⟨div_nonneg (by linarith) (le_of_lt h1μ), (div_le_one h1μ).mpr (by linarith)⟩, ?_⟩
      have hs1μ : ((θ - μ) / (1 - μ)) * (1 - μ) = θ - μ :=
        div_mul_cancel₀ (θ - μ) (ne_of_gt h1μ)
      ext i
      have hMi := congr_arg (fun u : R3 => u i) hM
      simp at hMi ⊢
      rw [hMi]
      linear_combination hs1μ * (q i - p i)

  
  
  
  have hColOfLine : ∀ (x y z : R3) (r : ℝ),
      x = y + r • (z - y) → Collinear ℝ ({x, y, z} : Set R3) := by
    intro x y z r hx
    refine (collinear_iff_of_mem (by simp : y ∈ ({x, y, z} : Set R3))).mpr ⟨z - y, ?_⟩
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨r, by rw [vadd_eq_add, add_comm, ← hx]⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by rw [one_smul, vadd_eq_add, sub_add_cancel]⟩

  have hColFromRel : ∀ (p q c : R3) (α β γ : ℝ),
      α ≠ 0 → α + β + γ = 0 →
      (∀ i : Fin 3, α * p i + β * q i + γ * c i = 0) →
      Collinear ℝ ({p, q, c} : Set R3) := by
    intro p q c α β γ hα hsum hrel
    let r : ℝ := -γ / α
    have hr : r * α = -γ := div_mul_cancel₀ (-γ) hα
    refine hColOfLine p q c r ?_
    ext i
    have hi : p i = q i + r * (c i - q i) :=
      mul_left_cancel₀ hα (by linear_combination (hrel i) - hsum * q i - hr * (c i - q i))
    simpa using hi

  have hSubSeg : ∀ {J : Set R3} (a c : R3),
      J ⊆ ({a, c} : Set R3) → convexHull ℝ J ⊆ segment ℝ a c := by
    intro J a c hJ
    refine convexHull_min (hJ.trans ?_) (convex_segment a c)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · rw [hx]; exact left_mem_segment ℝ a c
    · rw [hx]; exact right_mem_segment ℝ a c

  have hVertRig : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ S → t₂ ∈ S →
      ∀ v : R3, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) → v ∈ annTriSet t₁ →
      v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := by
    intro t₁ t₂ ht₁ ht₂ v hv₂ hv₁
    by_contra hv_not
    have hv_inter : v ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hv₁, subset_convexHull ℝ _ hv₂⟩
    rw [hS.2.2.2.1 t₁ ht₁ t₂ ht₂] at hv_inter
    have hNC₂ : ¬ Collinear ℝ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := hS.2.2.1 t₂ ht₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv₂
    rcases hv₂ with rfl | rfl | rfl
    · have hSub : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆
          {t₂.2.1, t₂.2.2} := by
        rintro z ⟨hz₁, hz₂⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₂ ⊢
        rcases hz₂ with rfl | hrest
        · exact absurd hz₁ hv_not
        · exact hrest
      have hSeg := hSubSeg t₂.2.1 t₂.2.2 hSub hv_inter
      rw [segment_eq_image] at hSeg
      rcases hSeg with ⟨s, _, hs⟩
      refine hNC₂ (hColOfLine t₂.1 t₂.2.1 t₂.2.2 s ?_)
      ext i
      have hsi := congr_arg (fun u : R3 => u i) hs
      simp at hsi ⊢
      linarith
    · have hSub : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆
          {t₂.1, t₂.2.2} := by
        rintro z ⟨hz₁, hz₂⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₂ ⊢
        rcases hz₂ with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hz₁ hv_not
        · exact Or.inr rfl
      have hSeg := hSubSeg t₂.1 t₂.2.2 hSub hv_inter
      rw [segment_eq_image] at hSeg
      rcases hSeg with ⟨s, _, hs⟩
      have hCol : Collinear ℝ ({t₂.2.1, t₂.1, t₂.2.2} : Set R3) := by
        refine hColOfLine t₂.2.1 t₂.1 t₂.2.2 s ?_
        ext i
        have hsi := congr_arg (fun u : R3 => u i) hs
        simp at hsi ⊢
        linarith
      have hEq : ({t₂.2.1, t₂.1, t₂.2.2} : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hEq] at hCol
      exact hNC₂ hCol
    · have hSub : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆
          {t₂.1, t₂.2.1} := by
        rintro z ⟨hz₁, hz₂⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₂ ⊢
        rcases hz₂ with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hz₁ hv_not
      have hSeg := hSubSeg t₂.1 t₂.2.1 hSub hv_inter
      rw [segment_eq_image] at hSeg
      rcases hSeg with ⟨s, _, hs⟩
      have hCol : Collinear ℝ ({t₂.2.2, t₂.1, t₂.2.1} : Set R3) := by
        refine hColOfLine t₂.2.2 t₂.1 t₂.2.1 s ?_
        ext i
        have hsi := congr_arg (fun u : R3 => u i) hs
        simp at hsi ⊢
        linarith
      have hEq : ({t₂.2.2, t₂.1, t₂.2.1} : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hEq] at hCol
      exact hNC₂ hCol

  have hThirdVert : ∀ (t : AnnTri3) {p q : R3},
      p ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      q ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      p ≠ q →
      ∃ r : R3, ({t.1, t.2.1, t.2.2} : Set R3) = {p, q, r} := by
    intro t p q hp hq hpq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨t.2.2, rfl⟩
    · refine ⟨t.2.1, ?_⟩; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · refine ⟨t.2.2, ?_⟩; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · exact absurd rfl hpq
    · refine ⟨t.1, ?_⟩; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · refine ⟨t.2.1, ?_⟩; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · refine ⟨t.1, ?_⟩; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · exact absurd rfl hpq

  have hRootNotVert : ∀ {t₁ : AnnTri3}, t₁ ∈ S → ∀ {p q : R3},
      p ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      q ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      h p * h q < 0 →
      edgeRoot w b p q ∉ annSurfVerts S := by
    intro t₁ ht₁ p q hp hq hpq hMem
    let M := edgeRoot w b p q
    obtain ⟨μ, hμ0, hμ1, hM, hM0⟩ := hEdgeRoot p q hpq
    have hpq_ne : p ≠ q := by
      intro heq; rw [heq] at hpq; nlinarith [mul_self_nonneg (h q)]
    have hM_ne_p : M ≠ p := by
      intro heq; dsimp only [M] at heq; rw [heq] at hM0; rw [hM0, zero_mul] at hpq
      exact lt_irrefl 0 hpq
    have hM_ne_q : M ≠ q := by
      intro heq; dsimp only [M] at heq; rw [heq] at hM0; rw [hM0, mul_zero] at hpq
      exact lt_irrefl 0 hpq
    have hM_t₁ : M ∈ annTriSet t₁ := by
      dsimp only [M]; rw [hM]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq)
        (by linarith) (le_of_lt hμ0) (by ring)
    obtain ⟨t₂, ht₂, hM_list⟩ := (hMemSurfVerts S M).mp hMem
    have hM_V₂ : M ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM_list
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hM_list
    have hM_V₁ : M ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := hVertRig ht₁ ht₂ M hM_V₂ hM_t₁
    obtain ⟨r₁, hr₁⟩ := hThirdVert t₁ hp hq hpq_ne
    rw [hr₁] at hM_V₁
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM_V₁
    rcases hM_V₁ with hMp | hMq | hMr
    · exact hM_ne_p hMp
    · exact hM_ne_q hMq
    · have hCol : Collinear ℝ ({r₁, p, q} : Set R3) := by
        refine hColOfLine r₁ p q μ ?_
        rw [← hMr]
        dsimp only [M]
        rw [hM]
        ext i; simp; ring
      have hEq : ({r₁, p, q} : Set R3) = {t₁.1, t₁.2.1, t₁.2.2} := by
        rw [hr₁]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hEq] at hCol
      exact hS.2.2.1 t₁ ht₁ hCol

  have hOpenEdgeRig : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ S → t₂ ∈ S → ∀ {p₁ q₁ M : R3} {μ₁ : ℝ},
      p₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      q₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      p₁ ≠ q₁ → 0 < μ₁ → μ₁ < 1 →
      M = (1 - μ₁) • p₁ + μ₁ • q₁ →
      M ∈ annTriSet t₂ →
      p₁ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
    intro t₁ t₂ ht₁ ht₂ p₁ q₁ M μ₁ hp₁ hq₁ hp₁q₁ hμ₁0 hμ₁1 hM hM_t₂
    by_contra hp₁_not
    obtain ⟨r₁, hr₁⟩ := hThirdVert t₁ hp₁ hq₁ hp₁q₁
    have hM_t₁ : M ∈ annTriSet t₁ := by
      rw [hM]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp₁) (subset_convexHull ℝ _ hq₁)
        (by linarith) (le_of_lt hμ₁0) (by ring)
    have hM_inter : M ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hM_t₁, hM_t₂⟩
    rw [hS.2.2.2.1 t₁ ht₁ t₂ ht₂] at hM_inter
    have hSub : ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆ {q₁, r₁} := by
      rintro z ⟨hz₁, hz₂⟩
      rw [hr₁] at hz₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₁ ⊢
      rcases hz₁ with rfl | hrest
      · exact absurd hz₂ hp₁_not
      · exact hrest
    have hSeg := hSubSeg q₁ r₁ hSub hM_inter
    rw [segment_eq_image] at hSeg
    rcases hSeg with ⟨s, _, hs⟩
    have hCol : Collinear ℝ ({p₁, q₁, r₁} : Set R3) := by
      refine hColFromRel p₁ q₁ r₁ (1 - μ₁) (μ₁ - (1 - s)) (-s) (by linarith) (by ring) ?_
      intro i
      have hMi := congr_arg (fun u : R3 => u i) hM
      have hsi := congr_arg (fun u : R3 => u i) hs
      simp at hMi hsi
      linarith
    rw [← hr₁] at hCol
    exact hS.2.2.1 t₁ ht₁ hCol

  have hSubPair : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ S → t₂ ∈ S → ∀ {p₁ q₁ p₂ q₂ : R3},
      p₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      q₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      p₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
      q₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
      h p₁ * h q₁ < 0 →
      h p₂ * h q₂ < 0 →
      edgeRoot w b p₁ q₁ = edgeRoot w b p₂ q₂ →
      p₁ ∈ ({p₂, q₂} : Set R3) := by
    intro t₁ t₂ ht₁ ht₂ p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hEqRoot
    by_contra hp₁_not
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp₁_not
    rcases hp₁_not with ⟨hp₁p₂, hp₁q₂⟩
    have hp₁q₁ : p₁ ≠ q₁ := by
      intro heq; rw [heq] at hpq₁; nlinarith [mul_self_nonneg (h q₁)]
    have hp₂q₂ : p₂ ≠ q₂ := by
      intro heq; rw [heq] at hpq₂; nlinarith [mul_self_nonneg (h q₂)]
    obtain ⟨μ₁, hμ₁0, hμ₁1, hM₁, _⟩ := hEdgeRoot p₁ q₁ hpq₁
    obtain ⟨μ₂, hμ₂0, hμ₂1, hM₂, _⟩ := hEdgeRoot p₂ q₂ hpq₂
    let M := edgeRoot w b p₁ q₁
    have hM_t₂ : M ∈ annTriSet t₂ := by
      dsimp only [M]; rw [hEqRoot, hM₂]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp₂) (subset_convexHull ℝ _ hq₂)
        (by linarith) (le_of_lt hμ₂0) (by ring)
    have hp₁_V₂ : p₁ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) :=
      hOpenEdgeRig ht₁ ht₂ hp₁ hq₁ hp₁q₁ hμ₁0 hμ₁1 hM₁ hM_t₂
    have hM₁_swap : M = (1 - (1 - μ₁)) • q₁ + (1 - μ₁) • p₁ := by
      dsimp only [M]; rw [hM₁, sub_sub_cancel, add_comm]
    have hq₁_V₂ : q₁ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) :=
      hOpenEdgeRig ht₁ ht₂ hq₁ hp₁ hp₁q₁.symm (by linarith) (by linarith) hM₁_swap hM_t₂
    have hVt₂ : ({p₁, p₂, q₂} : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁_V₂ hp₂ hq₂
      rcases hp₁_V₂ with h1 | h1 | h1 <;>
        rcases hp₂ with h2 | h2 | h2 <;>
        rcases hq₂ with h3 | h3 | h3
      all_goals first
        | exact absurd (h1.trans h2.symm) hp₁p₂
        | exact absurd (h1.trans h3.symm) hp₁q₂
        | exact absurd (h2.trans h3.symm) hp₂q₂
        | (ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [h1, h2, h3]; try tauto)
    have hq₁_3 : q₁ ∈ ({p₁, p₂, q₂} : Set R3) := by rwa [hVt₂]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq₁_3
    have hEqComb : (1 - μ₁) • p₁ + μ₁ • q₁ = (1 - μ₂) • p₂ + μ₂ • q₂ := by
      rw [← hM₁, hEqRoot, hM₂]
    rcases hq₁_3 with hq₁_eq | hq₁_eq | hq₁_eq
    · exact hp₁q₁ hq₁_eq.symm
    · rw [hq₁_eq] at hEqComb
      have hCol : Collinear ℝ ({p₁, p₂, q₂} : Set R3) := by
        refine hColFromRel p₁ p₂ q₂ (1 - μ₁) (μ₁ - (1 - μ₂)) (-μ₂) (by linarith) (by ring) ?_
        intro i
        have hi := congr_arg (fun u : R3 => u i) hEqComb
        simp at hi
        linarith
      rw [hVt₂] at hCol
      exact hS.2.2.1 t₂ ht₂ hCol
    · rw [hq₁_eq] at hEqComb
      have hCol : Collinear ℝ ({p₁, q₂, p₂} : Set R3) := by
        refine hColFromRel p₁ q₂ p₂ (1 - μ₁) (μ₁ - μ₂) (-(1 - μ₂)) (by linarith) (by ring) ?_
        intro i
        have hi := congr_arg (fun u : R3 => u i) hEqComb
        simp at hi
        linarith
      have hSwap : ({p₁, q₂, p₂} : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} := by
        rw [← hVt₂]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hSwap] at hCol
      exact hS.2.2.1 t₂ ht₂ hCol

  have hRootPairInj : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ S → t₂ ∈ S → ∀ {p₁ q₁ p₂ q₂ : R3},
      p₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      q₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      p₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
      q₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
      h p₁ * h q₁ < 0 →
      h p₂ * h q₂ < 0 →
      edgeRoot w b p₁ q₁ = edgeRoot w b p₂ q₂ →
      ({p₁, q₁} : Set R3) = {p₂, q₂} := by
    intro t₁ t₂ ht₁ ht₂ p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hEqRoot
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx
      · rw [hx]; exact hSubPair ht₁ ht₂ hp₁ hq₁ hp₂ hq₂ hpq₁ hpq₂ hEqRoot
      · rw [hx]; exact hSubPair ht₁ ht₂ hq₁ hp₁ hp₂ hq₂ (by linarith) hpq₂
          ((hRootSymm q₁ p₁).trans hEqRoot)
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx
      · rw [hx]; exact hSubPair ht₂ ht₁ hp₂ hq₂ hp₁ hq₁ hpq₂ hpq₁ hEqRoot.symm
      · rw [hx]; exact hSubPair ht₂ ht₁ hq₂ hp₂ hp₁ hq₁ (by linarith) hpq₁
          ((hRootSymm q₂ p₂).trans hEqRoot.symm)

  
  
  
  have hPull : ∀ {α : Type} (a : α) (l₁ l₂ : List α),
      (l₁ ++ a :: l₂).Perm (a :: (l₁ ++ l₂)) := by
    intro α a l₁ l₂
    induction l₁ with
    | nil => exact List.Perm.refl _
    | cons x xs ih => exact (List.Perm.cons x ih).trans (List.Perm.swap a x _)

  have hPerm9 : ∀ {α : Type} (e1 c1 e5 e2 e3 c3 c4 e4 c2 : α),
      [e1, c1, e5, e2, e3, c3, c4, e4, c2].Perm
        [e1, e2, e3, e4, e5, c1, c2, c3, c4] := by
    intro α e1 c1 e5 e2 e3 c3 c4 e4 c2
    refine List.Perm.cons e1 ?_
    refine (hPull e2 [c1, e5] [e3, c3, c4, e4, c2]).trans (List.Perm.cons e2 ?_)
    refine (hPull e3 [c1, e5] [c3, c4, e4, c2]).trans (List.Perm.cons e3 ?_)
    refine (hPull e4 [c1, e5, c3, c4] [c2]).trans (List.Perm.cons e4 ?_)
    refine (hPull e5 [c1] [c3, c4, c2]).trans (List.Perm.cons e5 ?_)
    refine List.Perm.cons c1 ?_
    exact (hPull c2 [c3, c4] []).trans (List.Perm.refl _)

  have hSetCyc : ∀ (A B C : R3), ({B, C, A} : Set R3) = {A, B, C} := by
    intro A B C; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

  have hNCCyc : ∀ {A B C : R3},
      ¬ Collinear ℝ ({A, B, C} : Set R3) → ¬ Collinear ℝ ({B, C, A} : Set R3) := by
    intro A B C hNC; rw [hSetCyc]; exact hNC

  have hNotMemPair : ∀ {A B C : R3},
      ¬ Collinear ℝ ({A, B, C} : Set R3) → A ∉ ({B, C} : Set R3) := by
    intro A B C hNC hMem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hMem
    rcases hMem with hEqA | hEqA
    · rw [hEqA] at hNC
      have hEq : ({B, B, C} : Set R3) = {B, C} := by simp
      rw [hEq] at hNC
      exact hNC (collinear_pair ℝ B C)
    · rw [hEqA] at hNC
      have hEq : ({C, B, C} : Set R3) = {B, C} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hEq] at hNC
      exact hNC (collinear_pair ℝ B C)

  let CutTriSpec : AnnTri3 → List AnnTri3 → Prop := fun t L =>
    L.length = 1 + ((triE t).filter pCross).length ∧
    (∀ z : R3,
      (∃ τ ∈ L, z ∈ ([τ.1, τ.2.1, τ.2.2] : List R3)) ↔
        z ∈ ([t.1, t.2.1, t.2.2] : List R3) ∨
          ∃ e ∈ triE t, h e.1 * h e.2 < 0 ∧ z = edgeRoot w b e.1 e.2) ∧
    ∃ chords : List (R3 × R3),
      (annDirEdges L).Perm ((triE t).flatMap splitE ++ chords) ∧
      (∀ c ∈ chords, (c.2, c.1) ∈ chords) ∧
      (∀ c ∈ chords,
        (∃ e₁ ∈ triE t, ∃ e₂ ∈ triE t,
          h e₁.1 * h e₁.2 < 0 ∧ h e₂.1 * h e₂.2 < 0 ∧
          c = (edgeRoot w b e₁.1 e₁.2, edgeRoot w b e₂.1 e₂.2)) ∨
        (∃ A B C : R3,
          ({A, B, C} : Set R3) = {t.1, t.2.1, t.2.2} ∧
          A ∉ ({B, C} : Set R3) ∧
          h B * h C < 0 ∧
          (c = (A, edgeRoot w b B C) ∨ c = (edgeRoot w b B C, A))))

  have hCutSpecCyc : ∀ (A B C : R3) (L : List AnnTri3),
      CutTriSpec (B, C, A) L → CutTriSpec (A, B, C) L := by
    rintro A B C L ⟨hLen, hVert, chords, hPerm, hSym, hShape⟩
    have hPermE : (triE (B, C, A)).Perm (triE (A, B, C)) := by
      change ([(B, C), (C, A)] ++ [(A, B)]).Perm ([(A, B)] ++ [(B, C), (C, A)])
      exact List.perm_append_comm
    have hPermFlat : ((triE (B, C, A)).flatMap splitE).Perm
        ((triE (A, B, C)).flatMap splitE) := by
      change (([(B, C), (C, A)] ++ [(A, B)]).flatMap splitE).Perm
        (([(A, B)] ++ [(B, C), (C, A)]).flatMap splitE)
      rw [List.flatMap_append, List.flatMap_append]
      exact List.perm_append_comm
    refine ⟨?_, ?_, chords, hPerm.trans (hPermFlat.append_right chords), hSym, ?_⟩
    · rw [hLen, (hPermE.filter pCross).length_eq]
    · intro z
      rw [hVert z]
      have hV : z ∈ ([B, C, A] : List R3) ↔ z ∈ ([A, B, C] : List R3) := by simp; tauto
      have hE : (∃ e ∈ triE (B, C, A), h e.1 * h e.2 < 0 ∧ z = edgeRoot w b e.1 e.2) ↔
          (∃ e ∈ triE (A, B, C), h e.1 * h e.2 < 0 ∧ z = edgeRoot w b e.1 e.2) := by
        constructor
        · rintro ⟨e, he, hp⟩; exact ⟨e, hPermE.mem_iff.mp he, hp⟩
        · rintro ⟨e, he, hp⟩; exact ⟨e, hPermE.mem_iff.mpr he, hp⟩
      rw [hV, hE]
    · intro c hc
      rcases hShape c hc with ⟨e₁, he₁, e₂, he₂, hp₁, hp₂, hc_eq⟩ |
          ⟨A', B', C', hSet, hNot, hBC', hc_eq⟩
      · exact Or.inl ⟨e₁, hPermE.mem_iff.mp he₁, e₂, hPermE.mem_iff.mp he₂, hp₁, hp₂, hc_eq⟩
      · exact Or.inr ⟨A', B', C', hSet.trans (hSetCyc A B C), hNot, hBC', hc_eq⟩

  have hCutModel1 : ∀ (A B C : R3),
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      h A = 0 →
      h B * h C < 0 →
      CutTriSpec (A, B, C) [(A, B, edgeRoot w b B C), (A, edgeRoot w b B C, C)] := by
    intro A B C hNC hA0 hBC
    let M := edgeRoot w b B C
    have hnAB : ¬ (h A * h B < 0) := by rw [hA0, zero_mul]; exact lt_irrefl 0
    have hnCA : ¬ (h C * h A < 0) := by rw [hA0, mul_zero]; exact lt_irrefl 0
    have hpAB : pCross (A, B) = false := hpCrossF hnAB
    have hpBC : pCross (B, C) = true := hpCrossT hBC
    have hpCA : pCross (C, A) = false := hpCrossF hnCA
    have hA_not : A ∉ ({B, C} : Set R3) := hNotMemPair hNC
    refine ⟨?_, ?_, [(M, A), (A, M)], ?_, ?_, ?_⟩
    · dsimp only [triE]
      simp [List.filter, hpAB, hpBC, hpCA]
    · intro z
      dsimp only [triE]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨τ, hτ | hτ, hz⟩ <;> rw [hτ] at hz <;> dsimp only at hz
        · rcases hz with hz | hz | hz
          · exact Or.inl (Or.inl hz)
          · exact Or.inl (Or.inr (Or.inl hz))
          · exact Or.inr ⟨(B, C), Or.inr (Or.inl rfl), hBC, hz⟩
        · rcases hz with hz | hz | hz
          · exact Or.inl (Or.inl hz)
          · exact Or.inr ⟨(B, C), Or.inr (Or.inl rfl), hBC, hz⟩
          · exact Or.inl (Or.inr (Or.inr hz))
      · rintro ((hz | hz | hz) | ⟨e, he | he | he, he_cr, hz⟩)
        · exact ⟨(A, B, M), Or.inl rfl, Or.inl hz⟩
        · exact ⟨(A, B, M), Or.inl rfl, Or.inr (Or.inl hz)⟩
        · exact ⟨(A, M, C), Or.inr rfl, Or.inr (Or.inr hz)⟩
        · rw [he] at he_cr; exact absurd he_cr hnAB
        · rw [he] at hz; exact ⟨(A, B, M), Or.inl rfl, Or.inr (Or.inr hz)⟩
        · rw [he] at he_cr; exact absurd he_cr hnCA
    · have hSplit : (triE (A, B, C)).flatMap splitE = [(A, B), (B, M), (M, C), (C, A)] := by
        dsimp only [triE, splitE]
        simp [hpAB, hpBC, hpCA, M]
      rw [hSplit]
      change [(A, B), (B, M), (M, A), (A, M), (M, C), (C, A)].Perm
        [(A, B), (B, M), (M, C), (C, A), (M, A), (A, M)]
      refine List.Perm.cons (A, B) (List.Perm.cons (B, M) ?_)
      change ([(M, A), (A, M)] ++ [(M, C), (C, A)]).Perm
        ([(M, C), (C, A)] ++ [(M, A), (A, M)])
      exact List.perm_append_comm
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      rcases hc with rfl | rfl <;> simp
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr ⟨A, B, C, rfl, hA_not, hBC, Or.inr rfl⟩
      · exact Or.inr ⟨A, B, C, rfl, hA_not, hBC, Or.inl rfl⟩

  have hCutModel2 : ∀ (A B C : R3),
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      h A * h B < 0 →
      h A * h C < 0 →
      ¬ (h B * h C < 0) →
      let M₁ := edgeRoot w b A B
      let M₂ := edgeRoot w b A C
      CutTriSpec (A, B, C) [(A, M₁, M₂), (M₁, B, C), (M₁, C, M₂)] := by
    intro A B C hNC hAB hAC hnBC
    dsimp only
    let M₁ := edgeRoot w b A B
    let M₂ := edgeRoot w b A C
    have hCA : h C * h A < 0 := by linarith
    have hpAB : pCross (A, B) = true := hpCrossT hAB
    have hpBC : pCross (B, C) = false := hpCrossF hnBC
    have hpCA : pCross (C, A) = true := hpCrossT hCA
    have hM₂_CA : edgeRoot w b C A = M₂ := hRootSymm C A
    have hSetCAB : ({C, A, B} : Set R3) = {A, B, C} :=
      (hSetCyc B C A).trans (hSetCyc A B C)
    have hC_not : C ∉ ({A, B} : Set R3) := hNotMemPair (hNCCyc (hNCCyc hNC))
    refine ⟨?_, ?_, [(M₁, M₂), (M₂, M₁), (C, M₁), (M₁, C)], ?_, ?_, ?_⟩
    · dsimp only [triE]
      simp [List.filter, hpAB, hpBC, hpCA]
    · intro z
      dsimp only [triE]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨τ, hτ | hτ | hτ, hz⟩ <;> rw [hτ] at hz <;> dsimp only at hz
        · rcases hz with hz | hz | hz
          · exact Or.inl (Or.inl hz)
          · exact Or.inr ⟨(A, B), Or.inl rfl, hAB, hz⟩
          · exact Or.inr ⟨(C, A), Or.inr (Or.inr rfl), hCA, hz.trans hM₂_CA.symm⟩
        · rcases hz with hz | hz | hz
          · exact Or.inr ⟨(A, B), Or.inl rfl, hAB, hz⟩
          · exact Or.inl (Or.inr (Or.inl hz))
          · exact Or.inl (Or.inr (Or.inr hz))
        · rcases hz with hz | hz | hz
          · exact Or.inr ⟨(A, B), Or.inl rfl, hAB, hz⟩
          · exact Or.inl (Or.inr (Or.inr hz))
          · exact Or.inr ⟨(C, A), Or.inr (Or.inr rfl), hCA, hz.trans hM₂_CA.symm⟩
      · rintro ((hz | hz | hz) | ⟨e, he | he | he, he_cr, hz⟩)
        · exact ⟨(A, M₁, M₂), Or.inl rfl, Or.inl hz⟩
        · exact ⟨(M₁, B, C), Or.inr (Or.inl rfl), Or.inr (Or.inl hz)⟩
        · exact ⟨(M₁, B, C), Or.inr (Or.inl rfl), Or.inr (Or.inr hz)⟩
        · rw [he] at hz; exact ⟨(A, M₁, M₂), Or.inl rfl, Or.inr (Or.inl hz)⟩
        · rw [he] at he_cr; exact absurd he_cr hnBC
        · rw [he] at hz; dsimp only at hz; rw [hM₂_CA] at hz
          exact ⟨(A, M₁, M₂), Or.inl rfl, Or.inr (Or.inr hz)⟩
    · have hSplit : (triE (A, B, C)).flatMap splitE =
          [(A, M₁), (M₁, B), (B, C), (C, M₂), (M₂, A)] := by
        dsimp only [triE, splitE]
        simp [hpAB, hpBC, hpCA, hM₂_CA, M₁, M₂]
      rw [hSplit]
      exact hPerm9 (A, M₁) (M₁, M₂) (M₂, A) (M₁, B) (B, C) (C, M₁) (M₁, C) (C, M₂) (M₂, M₁)
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      rcases hc with rfl | rfl | rfl | rfl <;> simp
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨(A, B), by simp [triE], (C, A), by simp [triE], hAB, hCA,
          by rw [hM₂_CA]⟩
      · exact Or.inl ⟨(C, A), by simp [triE], (A, B), by simp [triE], hCA, hAB,
          by rw [hM₂_CA]⟩
      · exact Or.inr ⟨C, A, B, hSetCAB, hC_not, hAB, Or.inl rfl⟩
      · exact Or.inr ⟨C, A, B, hSetCAB, hC_not, hAB, Or.inr rfl⟩

  have hZeroSignOpp : ∀ {x y z : ℝ},
      ¬ ((0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0)) →
      x = 0 → y * z < 0 := by
    intro x y z hNotG hx0
    rcases lt_trichotomy y 0 with hyn | hy0 | hyp <;>
      rcases lt_trichotomy z 0 with hzn | hz0 | hzp
    · exfalso; exact hNotG (Or.inr ⟨by linarith, le_of_lt hyn, le_of_lt hzn⟩)
    · exfalso; exact hNotG (Or.inr ⟨by linarith, le_of_lt hyn, by linarith⟩)
    · nlinarith
    · exfalso; exact hNotG (Or.inr ⟨by linarith, by linarith, le_of_lt hzn⟩)
    · exfalso; exact hNotG (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · exfalso; exact hNotG (Or.inl ⟨by linarith, by linarith, le_of_lt hzp⟩)
    · nlinarith
    · exfalso; exact hNotG (Or.inl ⟨by linarith, le_of_lt hyp, by linarith⟩)
    · exfalso; exact hNotG (Or.inl ⟨by linarith, le_of_lt hyp, le_of_lt hzp⟩)

  have hCutTri : ∀ t : AnnTri3,
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      CutTriSpec t (cutTriByPlane w b t) := by
    rintro ⟨p₀, p₁, p₂⟩ hNC
    unfold cutTriByPlane
    dsimp only
    by_cases hG1 : (0 ≤ inner ℝ w p₀ - b ∧ 0 ≤ inner ℝ w p₁ - b ∧ 0 ≤ inner ℝ w p₂ - b) ∨
        (inner ℝ w p₀ - b ≤ 0 ∧ inner ℝ w p₁ - b ≤ 0 ∧ inner ℝ w p₂ - b ≤ 0)
    · rw [hDecT hG1]
      simp only [↓reduceIte]
      have hn01 : ¬ (h p₀ * h p₁ < 0) := by
        dsimp only [h]; rcases hG1 with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;> nlinarith
      have hn12 : ¬ (h p₁ * h p₂ < 0) := by
        dsimp only [h]; rcases hG1 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> nlinarith
      have hn20 : ¬ (h p₂ * h p₀ < 0) := by
        dsimp only [h]; rcases hG1 with ⟨h0, _, h2⟩ | ⟨h0, _, h2⟩ <;> nlinarith
      have hp01 : pCross (p₀, p₁) = false := hpCrossF hn01
      have hp12 : pCross (p₁, p₂) = false := hpCrossF hn12
      have hp20 : pCross (p₂, p₀) = false := hpCrossF hn20
      refine ⟨?_, ?_, [], ?_, ?_, ?_⟩
      · dsimp only [triE]; simp [List.filter, hp01, hp12, hp20]
      · intro z
        dsimp only [triE]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨_, rfl, hz⟩; exact Or.inl hz
        · rintro (hz | ⟨e, rfl | rfl | rfl, he_cr, _⟩)
          · exact ⟨(p₀, p₁, p₂), rfl, hz⟩
          · exact absurd he_cr hn01
          · exact absurd he_cr hn12
          · exact absurd he_cr hn20
      · dsimp only [triE, splitE, annDirEdges]
        simp only [List.append_nil, List.flatMap_cons, List.flatMap_nil, hp01, hp12, hp20,
          Bool.false_eq_true, ↓reduceIte]
        exact List.Perm.refl _
      · intro _ hc; nomatch hc
      · intro _ hc; nomatch hc
    · rw [hDecF hG1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hG2 : inner ℝ w p₀ - b = 0
      · rw [hDecT hG2]
        simp only [↓reduceIte]
        exact hCutModel1 p₀ p₁ p₂ hNC hG2 (hZeroSignOpp hG1 hG2)
      · rw [hDecF hG2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hG3 : inner ℝ w p₁ - b = 0
        · rw [hDecT hG3]
          simp only [↓reduceIte]
          have hG1' : ¬ ((0 ≤ inner ℝ w p₁ - b ∧ 0 ≤ inner ℝ w p₂ - b ∧ 0 ≤ inner ℝ w p₀ - b) ∨
              (inner ℝ w p₁ - b ≤ 0 ∧ inner ℝ w p₂ - b ≤ 0 ∧ inner ℝ w p₀ - b ≤ 0)) := by tauto
          exact hCutSpecCyc p₀ p₁ p₂ _ (hCutModel1 p₁ p₂ p₀ (hNCCyc hNC) hG3 (hZeroSignOpp hG1' hG3))
        · rw [hDecF hG3]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hG4 : inner ℝ w p₂ - b = 0
          · rw [hDecT hG4]
            simp only [↓reduceIte]
            have hG1'' : ¬ ((0 ≤ inner ℝ w p₂ - b ∧ 0 ≤ inner ℝ w p₀ - b ∧ 0 ≤ inner ℝ w p₁ - b) ∨
                (inner ℝ w p₂ - b ≤ 0 ∧ inner ℝ w p₀ - b ≤ 0 ∧ inner ℝ w p₁ - b ≤ 0)) := by tauto
            exact hCutSpecCyc p₀ p₁ p₂ _ (hCutSpecCyc p₁ p₂ p₀ _
              (hCutModel1 p₂ p₀ p₁ (hNCCyc (hNCCyc hNC)) hG4 (hZeroSignOpp hG1'' hG4)))
          · rw [hDecF hG4]
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hG5 : (inner ℝ w p₀ - b) * (inner ℝ w p₁ - b) < 0 ∧
                (inner ℝ w p₀ - b) * (inner ℝ w p₂ - b) < 0
            · rw [hDecT hG5]
              simp only [↓reduceIte]
              have hn12 : ¬ (h p₁ * h p₂ < 0) := by
                intro hlt
                have hpos : 0 < ((inner ℝ w p₀ - b) * (inner ℝ w p₁ - b)) *
                    ((inner ℝ w p₀ - b) * (inner ℝ w p₂ - b)) :=
                  mul_pos_of_neg_of_neg hG5.1 hG5.2
                have hsq : 0 ≤ (inner ℝ w p₀ - b) ^ 2 := sq_nonneg _
                dsimp only [h] at hlt
                nlinarith
              exact hCutModel2 p₀ p₁ p₂ hNC hG5.1 hG5.2 hn12
            · rw [hDecF hG5]
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hG6 : (inner ℝ w p₁ - b) * (inner ℝ w p₂ - b) < 0 ∧
                  (inner ℝ w p₁ - b) * (inner ℝ w p₀ - b) < 0
              · rw [hDecT hG6]
                simp only [↓reduceIte]
                have hn20 : ¬ (h p₂ * h p₀ < 0) := by
                  intro hlt
                  have hpos : 0 < ((inner ℝ w p₁ - b) * (inner ℝ w p₂ - b)) *
                      ((inner ℝ w p₁ - b) * (inner ℝ w p₀ - b)) :=
                    mul_pos_of_neg_of_neg hG6.1 hG6.2
                  have hsq : 0 ≤ (inner ℝ w p₁ - b) ^ 2 := sq_nonneg _
                  dsimp only [h] at hlt
                  nlinarith
                exact hCutSpecCyc p₀ p₁ p₂ _ (hCutModel2 p₁ p₂ p₀ (hNCCyc hNC) hG6.1 hG6.2 hn20)
              · rw [hDecF hG6]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hG7 : h p₂ * h p₀ < 0 ∧ h p₂ * h p₁ < 0 ∧ ¬ (h p₀ * h p₁ < 0) := by
                  dsimp only [h]
                  rcases lt_or_gt_of_ne hG2 with hp₀n | hp₀p <;>
                    rcases lt_or_gt_of_ne hG3 with hp₁n | hp₁p <;>
                    rcases lt_or_gt_of_ne hG4 with hp₂n | hp₂p
                  · exfalso; exact hG1 (Or.inr ⟨le_of_lt hp₀n, le_of_lt hp₁n, le_of_lt hp₂n⟩)
                  · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
                  · exfalso; exact hG6 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hG5 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hG5 ⟨by nlinarith, by nlinarith⟩
                  · exfalso; exact hG6 ⟨by nlinarith, by nlinarith⟩
                  · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
                  · exfalso; exact hG1 (Or.inl ⟨le_of_lt hp₀p, le_of_lt hp₁p, le_of_lt hp₂p⟩)
                exact hCutSpecCyc p₀ p₁ p₂ _ (hCutSpecCyc p₁ p₂ p₀ _
                  (hCutModel2 p₂ p₀ p₁ (hNCCyc (hNCCyc hNC)) hG7.1 hG7.2.1 hG7.2.2))

  
  
  
  have hDoubleCount : ∀ (E : List (R3 × R3)) (V₀ V₁ : List R3),
      E.Nodup →
      V₀.Nodup →
      V₁.Nodup →
      (∀ e ∈ E, h e.1 * h e.2 < 0 → edgeRoot w b e.1 e.2 ∉ V₀) →
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, h e₁.1 * h e₁.2 < 0 → h e₂.1 * h e₂.2 < 0 →
        edgeRoot w b e₁.1 e₁.2 = edgeRoot w b e₂.1 e₂.2 →
        e₁ = e₂ ∨ e₁ = (e₂.2, e₂.1)) →
      (∀ z : R3, z ∈ V₁ ↔ z ∈ V₀ ∨ ∃ e ∈ E, h e.1 * h e.2 < 0 ∧ z = edgeRoot w b e.1 e.2) →
      2 * V₁.length = 2 * V₀.length + (E.filter pCross).length +
        ((E.filter (fun e => @decide ((e.2, e.1) ∉ E) (Classical.propDecidable _))).filter
          pCross).length := by
    intro E V₀ V₁ hENodup hV₀Nodup hV₁Nodup hDisjV hPairInj hVertIff
    classical
    let pBdryE : R3 × R3 → Bool := fun e =>
      @decide ((e.2, e.1) ∉ E) (Classical.propDecidable _)
    let g : R3 × R3 → R3 := fun e => edgeRoot w b e.1 e.2
    let D_cross : Finset (R3 × R3) := (E.filter pCross).toFinset
    let B_cross : Finset (R3 × R3) := ((E.filter pBdryE).filter pCross).toFinset
    have hD_card : D_cross.card = (E.filter pCross).length :=
      List.toFinset_card_of_nodup (hENodup.filter _)
    have hB_card : B_cross.card = ((E.filter pBdryE).filter pCross).length :=
      List.toFinset_card_of_nodup ((hENodup.filter _).filter _)
    have hMemD : ∀ e : R3 × R3, e ∈ D_cross ↔ e ∈ E ∧ h e.1 * h e.2 < 0 := by
      intro e
      rw [List.mem_toFinset, List.mem_filter, hpCrossIff]
    have hB_eq : D_cross.filter (fun e => ¬ ((e.2, e.1) ∈ E)) = B_cross := by
      ext e
      rw [Finset.mem_filter, hMemD, List.mem_toFinset, List.mem_filter, List.mem_filter,
        hpCrossIff]
      have hBdryIff : pBdryE e = true ↔ (e.2, e.1) ∉ E := by
        by_cases hrev : (e.2, e.1) ∉ E
        · exact ⟨fun _ => hrev, fun _ => hDecT hrev⟩
        · simp [pBdryE, hrev]
      rw [hBdryIff]
      tauto
    let F₀ : Finset R3 := V₀.toFinset
    let F₁ : Finset R3 := V₁.toFinset
    let V_new : Finset R3 := D_cross.image g
    have hF₀_card : F₀.card = V₀.length := List.toFinset_card_of_nodup hV₀Nodup
    have hF₁_card : F₁.card = V₁.length := List.toFinset_card_of_nodup hV₁Nodup
    have hF₁_eq : F₁ = F₀ ∪ V_new := by
      ext z
      rw [List.mem_toFinset, Finset.mem_union, List.mem_toFinset, Finset.mem_image, hVertIff z]
      constructor
      · rintro (hz | ⟨e, he, hcr, rfl⟩)
        · exact Or.inl hz
        · exact Or.inr ⟨e, (hMemD e).mpr ⟨he, hcr⟩, rfl⟩
      · rintro (hz | ⟨e, heD, rfl⟩)
        · exact Or.inl hz
        · obtain ⟨he, hcr⟩ := (hMemD e).mp heD
          exact Or.inr ⟨e, he, hcr, rfl⟩
    have hDisjF : Disjoint F₀ V_new := by
      rw [Finset.disjoint_left]
      intro z hz₀ hz_new
      rw [List.mem_toFinset] at hz₀
      rcases Finset.mem_image.mp hz_new with ⟨e, heD, rfl⟩
      obtain ⟨he, hcr⟩ := (hMemD e).mp heD
      exact hDisjV e he hcr hz₀
    have hVertCard : V₁.length = V₀.length + V_new.card := by
      rw [← hF₁_card, ← hF₀_card, hF₁_eq, Finset.card_union_of_disjoint hDisjF]
    let wt : R3 × R3 → ℕ := fun e => if (e.2, e.1) ∈ E then 1 else 2
    have hSumDirect : ∑ e ∈ D_cross, wt e = D_cross.card + B_cross.card := by
      have hSplitSum := Finset.sum_filter_add_sum_filter_not D_cross (fun e => (e.2, e.1) ∈ E) wt
      have hSplitCard :=
        Finset.card_filter_add_card_filter_not (s := D_cross) (fun e => (e.2, e.1) ∈ E)
      have hSum1 : ∑ e ∈ D_cross.filter (fun e => (e.2, e.1) ∈ E), wt e =
          (D_cross.filter (fun e => (e.2, e.1) ∈ E)).card := by
        have hEq1 : ∑ e ∈ D_cross.filter (fun e => (e.2, e.1) ∈ E), wt e =
            ∑ _ ∈ D_cross.filter (fun e => (e.2, e.1) ∈ E), 1 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hmem := (Finset.mem_filter.mp he).2
          dsimp only [wt]
          simp [hmem]
        rw [hEq1, Finset.sum_const, smul_eq_mul, mul_one]
      have hSum2 : ∑ e ∈ D_cross.filter (fun e => ¬ ((e.2, e.1) ∈ E)), wt e =
          2 * B_cross.card := by
        have hEq2 : ∑ e ∈ D_cross.filter (fun e => ¬ ((e.2, e.1) ∈ E)), wt e =
            ∑ _ ∈ D_cross.filter (fun e => ¬ ((e.2, e.1) ∈ E)), 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          have hmem := (Finset.mem_filter.mp he).2
          dsimp only [wt]
          simp [hmem]
        rw [hEq2, hB_eq, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hB_eq] at hSplitCard
      omega
    have hSumFib : ∑ M ∈ V_new, ∑ e ∈ D_cross.filter (fun e => g e = M), wt e =
        ∑ e ∈ D_cross, wt e :=
      Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_image_of_mem g he) wt
    have hFibConst : ∀ M ∈ V_new, ∑ e ∈ D_cross.filter (fun e => g e = M), wt e = 2 := by
      intro M hM
      rcases Finset.mem_image.mp hM with ⟨e₀, he₀D, rfl⟩
      obtain ⟨he₀E, he₀Cr⟩ := (hMemD e₀).mp he₀D
      have he₀_ne_swap : e₀ ≠ (e₀.2, e₀.1) := by
        intro heq
        have h12 : e₀.1 = e₀.2 := (Prod.ext_iff.mp heq).1
        rw [h12] at he₀Cr
        nlinarith [mul_self_nonneg (h e₀.2)]
      by_cases hRev : (e₀.2, e₀.1) ∈ E
      · have hFibPair : D_cross.filter (fun e => g e = g e₀) = {e₀, (e₀.2, e₀.1)} := by
          ext e
          rw [Finset.mem_filter, hMemD, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨heE, heCr⟩, hge⟩
            exact hPairInj e heE e₀ he₀E heCr he₀Cr hge
          · rintro (rfl | rfl)
            · exact ⟨⟨he₀E, he₀Cr⟩, rfl⟩
            · exact ⟨⟨hRev, by linarith⟩, hRootSymm e₀.2 e₀.1⟩
        rw [hFibPair, Finset.sum_pair he₀_ne_swap]
        have hwt1 : wt e₀ = 1 := by dsimp only [wt]; simp [hRev]
        have hwt2 : wt (e₀.2, e₀.1) = 1 := by dsimp only [wt]; simp [he₀E]
        omega
      · have hFibSing : D_cross.filter (fun e => g e = g e₀) = {e₀} := by
          ext e
          rw [Finset.mem_filter, hMemD, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨heE, heCr⟩, hge⟩
            rcases hPairInj e heE e₀ he₀E heCr he₀Cr hge with rfl | rfl
            · rfl
            · exact absurd heE hRev
          · rintro rfl
            exact ⟨⟨he₀E, he₀Cr⟩, rfl⟩
        rw [hFibSing, Finset.sum_singleton]
        dsimp only [wt]
        simp [hRev]
    have hSum2V : ∑ M ∈ V_new, ∑ e ∈ D_cross.filter (fun e => g e = M), wt e =
        2 * V_new.card := by
      rw [Finset.sum_congr rfl hFibConst, Finset.sum_const, smul_eq_mul, mul_comm]
    dsimp only [pBdryE] at hB_card
    omega

  
  
  
  let S₁ := cutSurfByPlane w b S
  have hNC : ∀ t ∈ S, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := hS.2.2.1

  have hLenS₁ : S₁.length = S.length + ((annDirEdges S).filter pCross).length := by
    suffices ∀ L : List AnnTri3,
        (∀ t ∈ L, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) →
        (cutSurfByPlane w b L).length = L.length + ((annDirEdges L).filter pCross).length from
      this S hNC
    intro L
    induction L with
    | nil =>
        intro _
        simp [cutSurfByPlane, annDirEdges]
    | cons t ts ih =>
        intro hL
        have ht : ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := hL t List.mem_cons_self
        have hts : ∀ t' ∈ ts, ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) :=
          fun t' ht' => hL t' (List.mem_cons_of_mem _ ht')
        have h1 := (hCutTri t ht).1
        have h2 := ih hts
        change (cutTriByPlane w b t ++ cutSurfByPlane w b ts).length =
          (t :: ts).length + ((triE t ++ annDirEdges ts).filter pCross).length
        rw [List.length_append, List.filter_append, List.length_append, List.length_cons]
        omega

  have hVertsS₁ : ∀ z : R3,
      z ∈ annSurfVerts S₁ ↔
        z ∈ annSurfVerts S ∨
          ∃ e ∈ annDirEdges S, h e.1 * h e.2 < 0 ∧ z = edgeRoot w b e.1 e.2 := by
    intro z
    rw [hMemSurfVerts S₁ z, hMemSurfVerts S z]
    dsimp only [S₁, cutSurfByPlane, annDirEdges]
    constructor
    · rintro ⟨τ, hτ, hz⟩
      rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_in⟩
      rcases ((hCutTri t (hNC t ht)).2.1 z).mp ⟨τ, hτ_in, hz⟩ with hz_t | ⟨e, he, hcr, rfl⟩
      · exact Or.inl ⟨t, ht, hz_t⟩
      · exact Or.inr ⟨e, List.mem_flatMap.mpr ⟨t, ht, he⟩, hcr, rfl⟩
    · rintro (⟨t, ht, hz_t⟩ | ⟨e, he, hcr, rfl⟩)
      · obtain ⟨τ, hτ_in, hz⟩ := ((hCutTri t (hNC t ht)).2.1 z).mpr (Or.inl hz_t)
        exact ⟨τ, List.mem_flatMap.mpr ⟨t, ht, hτ_in⟩, hz⟩
      · rcases List.mem_flatMap.mp he with ⟨t, ht, he_in⟩
        obtain ⟨τ, hτ_in, hz⟩ :=
          ((hCutTri t (hNC t ht)).2.1 (edgeRoot w b e.1 e.2)).mpr (Or.inr ⟨e, he_in, hcr, rfl⟩)
        exact ⟨τ, List.mem_flatMap.mpr ⟨t, ht, hτ_in⟩, hz⟩

  let chordsOf : AnnTri3 → List (R3 × R3) := fun t =>
    @dite _ (¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) (Classical.propDecidable _)
      (fun ht => Classical.choose (hCutTri t ht).2.2)
      (fun _ => [])

  have hChordsSpec : ∀ t : AnnTri3,
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      (annDirEdges (cutTriByPlane w b t)).Perm ((triE t).flatMap splitE ++ chordsOf t) ∧
      (∀ c ∈ chordsOf t, (c.2, c.1) ∈ chordsOf t) ∧
      (∀ c ∈ chordsOf t,
        (∃ e₁ ∈ triE t, ∃ e₂ ∈ triE t,
          h e₁.1 * h e₁.2 < 0 ∧ h e₂.1 * h e₂.2 < 0 ∧
          c = (edgeRoot w b e₁.1 e₁.2, edgeRoot w b e₂.1 e₂.2)) ∨
        (∃ A B C : R3,
          ({A, B, C} : Set R3) = {t.1, t.2.1, t.2.2} ∧
          A ∉ ({B, C} : Set R3) ∧
          h B * h C < 0 ∧
          (c = (A, edgeRoot w b B C) ∨ c = (edgeRoot w b B C, A)))) := by
    intro t ht
    have hEqCh : chordsOf t = Classical.choose (hCutTri t ht).2.2 := by
      dsimp only [chordsOf]
      split_ifs
      rfl
    rw [hEqCh]
    exact Classical.choose_spec (hCutTri t ht).2.2

  have hFlatAppendPerm : ∀ (L : List AnnTri3) (f g : AnnTri3 → List (R3 × R3)),
      (L.flatMap (fun t => f t ++ g t)).Perm (L.flatMap f ++ L.flatMap g) := by
    intro L f g
    induction L with
    | nil => exact List.Perm.refl _
    | cons t ts ih =>
        simp only [List.flatMap_cons]
        have hMid : ((f t ++ g t) ++ (ts.flatMap f ++ ts.flatMap g)).Perm
            ((f t ++ ts.flatMap f) ++ (g t ++ ts.flatMap g)) := by
          rw [List.append_assoc, List.append_assoc]
          refine List.Perm.append_left (f t) ?_
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right (ts.flatMap g) List.perm_append_comm
        exact (List.Perm.append_left (f t ++ g t) ih).trans hMid

  have hDirPerm : (annDirEdges S₁).Perm
      ((annDirEdges S).flatMap splitE ++ S.flatMap chordsOf) := by
    have hAssoc1 : annDirEdges S₁ = S.flatMap (fun t => annDirEdges (cutTriByPlane w b t)) := by
      dsimp only [S₁, cutSurfByPlane, annDirEdges]
      rw [List.flatMap_assoc]
    have hAssoc2 : (annDirEdges S).flatMap splitE =
        S.flatMap (fun t => (triE t).flatMap splitE) := by
      dsimp only [annDirEdges, triE]
      rw [List.flatMap_assoc]
    rw [hAssoc1, hAssoc2]
    exact (List.Perm.flatMap_left S (fun t ht => (hChordsSpec t (hNC t ht)).1)).trans
      (hFlatAppendPerm S (fun t => (triE t).flatMap splitE) chordsOf)

  have hMemDirEnds : ∀ {e : R3 × R3}, e ∈ annDirEdges S →
      ∃ t ∈ S,
        e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        e.1 ∈ annSurfVerts S ∧
        e.2 ∈ annSurfVerts S := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, he_t⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
    rcases he_t with rfl | rfl | rfl
    · exact ⟨t, ht, by simp, by simp,
        (hMemSurfVerts S t.1).mpr ⟨t, ht, by simp⟩,
        (hMemSurfVerts S t.2.1).mpr ⟨t, ht, by simp⟩⟩
    · exact ⟨t, ht, by simp, by simp,
        (hMemSurfVerts S t.2.1).mpr ⟨t, ht, by simp⟩,
        (hMemSurfVerts S t.2.2).mpr ⟨t, ht, by simp⟩⟩
    · exact ⟨t, ht, by simp, by simp,
        (hMemSurfVerts S t.2.2).mpr ⟨t, ht, by simp⟩,
        (hMemSurfVerts S t.1).mpr ⟨t, ht, by simp⟩⟩

  have hTriEMemEnds : ∀ {t : AnnTri3} {e : R3 × R3}, e ∈ triE t →
      e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧ e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro t e he
    dsimp only [triE] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

  have hSubRevIff : ∀ e ∈ annDirEdges S, ∀ e' ∈ splitE e,
      (e'.2, e'.1) ∈ annDirEdges S₁ ↔ (e.2, e.1) ∈ annDirEdges S := by
    rintro ⟨u, v⟩ huv e' he'
    obtain ⟨t₁, ht₁, hu_t₁, hv_t₁, hu_V, hv_V⟩ := hMemDirEnds huv
    dsimp only at hu_t₁ hv_t₁ hu_V hv_V ⊢
    constructor
    · intro hRev₁
      have hMemU := hDirPerm.mem_iff.mp hRev₁
      rw [List.mem_append] at hMemU
      by_cases hcr : h u * h v < 0
      · have huv_ne : u ≠ v := by
          intro heq; rw [heq] at hcr; nlinarith [mul_self_nonneg (h v)]
        let M := edgeRoot w b u v
        have hM_not : M ∉ annSurfVerts S := hRootNotVert ht₁ hu_t₁ hv_t₁ hcr
        have hSplit_uv : splitE (u, v) = [(u, M), (M, v)] := by
          dsimp only [splitE]; rw [hpCrossT hcr]; simp [M]
        rw [hSplit_uv] at he'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
        rcases hMemU with hInSplit | hInChords
        · rcases List.mem_flatMap.mp hInSplit with ⟨⟨p, q⟩, hpq, hRev_pq⟩
          obtain ⟨t₂, ht₂, hp_t₂, hq_t₂, hp_V, hq_V⟩ := hMemDirEnds hpq
          dsimp only at hp_t₂ hq_t₂ hp_V hq_V
          by_cases hcr_pq : h p * h q < 0
          · let M' := edgeRoot w b p q
            have hM'_not : M' ∉ annSurfVerts S := hRootNotVert ht₂ hp_t₂ hq_t₂ hcr_pq
            have hSplit_pq : splitE (p, q) = [(p, M'), (M', q)] := by
              dsimp only [splitE]; rw [hpCrossT hcr_pq]; simp [M']
            rw [hSplit_pq] at hRev_pq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hRev_pq
            rcases he' with rfl | rfl <;> rcases hRev_pq with hEq | hEq
            · exfalso
              have hMp : M = p := (Prod.ext_iff.mp hEq).1
              exact hM_not (hMp ▸ hp_V)
            · obtain ⟨hMM', huq⟩ := Prod.ext_iff.mp hEq
              dsimp only at hMM' huq
              have hPair := hRootPairInj ht₁ ht₂ hu_t₁ hv_t₁ hp_t₂ hq_t₂ hcr hcr_pq hMM'
              have hv_pq : v ∈ ({p, q} : Set R3) := by rw [← hPair]; simp
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_pq
              rcases hv_pq with rfl | hvq
              · subst huq; exact hpq
              · exact absurd (huq.trans hvq.symm) huv_ne
            · obtain ⟨hvp, hMM'⟩ := Prod.ext_iff.mp hEq
              dsimp only at hvp hMM'
              have hPair := hRootPairInj ht₁ ht₂ hu_t₁ hv_t₁ hp_t₂ hq_t₂ hcr hcr_pq hMM'
              have hu_pq : u ∈ ({p, q} : Set R3) := by rw [← hPair]; simp
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_pq
              rcases hu_pq with hup | rfl
              · exact absurd (hup.trans hvp.symm) huv_ne
              · subst hvp; exact hpq
            · exfalso
              have hMq : M = q := (Prod.ext_iff.mp hEq).2
              exact hM_not (hMq ▸ hq_V)
          · exfalso
            have hSplit_pq : splitE (p, q) = [(p, q)] := by
              dsimp only [splitE]; rw [hpCrossF hcr_pq]; simp
            rw [hSplit_pq, List.mem_singleton] at hRev_pq
            rcases he' with rfl | rfl
            · have hMp : M = p := (Prod.ext_iff.mp hRev_pq).1
              exact hM_not (hMp ▸ hp_V)
            · have hMq : M = q := (Prod.ext_iff.mp hRev_pq).2
              exact hM_not (hMq ▸ hq_V)
        · exfalso
          rcases List.mem_flatMap.mp hInChords with ⟨t₂, ht₂, hc_mem⟩
          rcases (hChordsSpec t₂ (hNC t₂ ht₂)).2.2 _ hc_mem with
            ⟨e₁, he₁, e₂, he₂, hcr₁, hcr₂, hc_eq⟩ |
            ⟨A, B, C, hSetABC, hA_not, hBC, hc_eq⟩
          · have hM₁_not : edgeRoot w b e₁.1 e₁.2 ∉ annSurfVerts S :=
              hRootNotVert ht₂ (hTriEMemEnds he₁).1 (hTriEMemEnds he₁).2 hcr₁
            have hM₂_not : edgeRoot w b e₂.1 e₂.2 ∉ annSurfVerts S :=
              hRootNotVert ht₂ (hTriEMemEnds he₂).1 (hTriEMemEnds he₂).2 hcr₂
            rcases he' with rfl | rfl
            · have hu_eq : u = edgeRoot w b e₂.1 e₂.2 := (Prod.ext_iff.mp hc_eq).2
              exact hM₂_not (hu_eq ▸ hu_V)
            · have hv_eq : v = edgeRoot w b e₁.1 e₁.2 := (Prod.ext_iff.mp hc_eq).1
              exact hM₁_not (hv_eq ▸ hv_V)
          · have hA_t₂ : A ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by rw [← hSetABC]; simp
            have hB_t₂ : B ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by rw [← hSetABC]; simp
            have hC_t₂ : C ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by rw [← hSetABC]; simp
            have hA_V : A ∈ annSurfVerts S := by
              rw [hMemSurfVerts]
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA_t₂
              rcases hA_t₂ with rfl | rfl | rfl <;> exact ⟨t₂, ht₂, by simp⟩
            have hMBC_not : edgeRoot w b B C ∉ annSurfVerts S :=
              hRootNotVert ht₂ hB_t₂ hC_t₂ hBC
            rcases he' with rfl | rfl <;> rcases hc_eq with hc_eq | hc_eq
            · have hMA : M = A := (Prod.ext_iff.mp hc_eq).1
              exact hM_not (hMA ▸ hA_V)
            · obtain ⟨hMM', huA⟩ := Prod.ext_iff.mp hc_eq
              dsimp only at hMM' huA
              have hPair := hRootPairInj ht₁ ht₂ hu_t₁ hv_t₁ hB_t₂ hC_t₂ hcr hBC hMM'
              exact hA_not (by rw [← hPair, ← huA]; simp)
            · obtain ⟨hvA, hMM'⟩ := Prod.ext_iff.mp hc_eq
              dsimp only at hvA hMM'
              have hPair := hRootPairInj ht₁ ht₂ hu_t₁ hv_t₁ hB_t₂ hC_t₂ hcr hBC hMM'
              exact hA_not (by rw [← hPair, ← hvA]; simp)
            · have hMA : M = A := (Prod.ext_iff.mp hc_eq).2
              exact hM_not (hMA ▸ hA_V)
      · have hSplit_uv : splitE (u, v) = [(u, v)] := by
          dsimp only [splitE]; rw [hpCrossF hcr]; simp
        rw [hSplit_uv, List.mem_singleton] at he'
        subst he'
        dsimp only at hMemU
        rcases hMemU with hInSplit | hInChords
        · rcases List.mem_flatMap.mp hInSplit with ⟨⟨p, q⟩, hpq, hRev_pq⟩
          obtain ⟨t₂, ht₂, hp_t₂, hq_t₂, _, _⟩ := hMemDirEnds hpq
          dsimp only at hp_t₂ hq_t₂
          by_cases hcr_pq : h p * h q < 0
          · exfalso
            have hM'_not : edgeRoot w b p q ∉ annSurfVerts S :=
              hRootNotVert ht₂ hp_t₂ hq_t₂ hcr_pq
            have hSplit_pq : splitE (p, q) =
                [(p, edgeRoot w b p q), (edgeRoot w b p q, q)] := by
              dsimp only [splitE]; rw [hpCrossT hcr_pq]; simp
            rw [hSplit_pq] at hRev_pq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hRev_pq
            rcases hRev_pq with hEq | hEq
            · have hu_eq : u = edgeRoot w b p q := (Prod.ext_iff.mp hEq).2
              rw [← hu_eq] at hM'_not
              exact hM'_not hu_V
            · have hv_eq : v = edgeRoot w b p q := (Prod.ext_iff.mp hEq).1
              rw [← hv_eq] at hM'_not
              exact hM'_not hv_V
          · have hSplit_pq : splitE (p, q) = [(p, q)] := by
              dsimp only [splitE]; rw [hpCrossF hcr_pq]; simp
            rw [hSplit_pq, List.mem_singleton] at hRev_pq
            rwa [hRev_pq]
        · exfalso
          rcases List.mem_flatMap.mp hInChords with ⟨t₂, ht₂, hc_mem⟩
          rcases (hChordsSpec t₂ (hNC t₂ ht₂)).2.2 _ hc_mem with
            ⟨e₁, he₁, _, _, hcr₁, _, hc_eq⟩ |
            ⟨A, B, C, hSetABC, _, hBC, hc_eq⟩
          · have hM₁_not : edgeRoot w b e₁.1 e₁.2 ∉ annSurfVerts S :=
              hRootNotVert ht₂ (hTriEMemEnds he₁).1 (hTriEMemEnds he₁).2 hcr₁
            have hv_eq : v = edgeRoot w b e₁.1 e₁.2 := (Prod.ext_iff.mp hc_eq).1
            rw [← hv_eq] at hM₁_not
            exact hM₁_not hv_V
          · have hB_t₂ : B ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by rw [← hSetABC]; simp
            have hC_t₂ : C ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by rw [← hSetABC]; simp
            have hMBC_not : edgeRoot w b B C ∉ annSurfVerts S :=
              hRootNotVert ht₂ hB_t₂ hC_t₂ hBC
            rcases hc_eq with hc_eq | hc_eq
            · have hu_eq : u = edgeRoot w b B C := (Prod.ext_iff.mp hc_eq).2
              rw [← hu_eq] at hMBC_not
              exact hMBC_not hu_V
            · have hv_eq : v = edgeRoot w b B C := (Prod.ext_iff.mp hc_eq).1
              rw [← hv_eq] at hMBC_not
              exact hMBC_not hv_V
    · intro hvu
      refine hDirPerm.mem_iff.mpr (List.mem_append.mpr (Or.inl ?_))
      refine List.mem_flatMap.mpr ⟨(v, u), hvu, ?_⟩
      by_cases hcr : h u * h v < 0
      · have hcr_vu : h v * h u < 0 := by linarith
        have hSplit_uv : splitE (u, v) = [(u, edgeRoot w b u v), (edgeRoot w b u v, v)] := by
          dsimp only [splitE]; rw [hpCrossT hcr]; simp
        have hSplit_vu : splitE (v, u) = [(v, edgeRoot w b u v), (edgeRoot w b u v, u)] := by
          dsimp only [splitE]; rw [hpCrossT hcr_vu, hRootSymm v u]; simp
        rw [hSplit_uv] at he'
        rw [hSplit_vu]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he' ⊢
        rcases he' with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have hn_vu : ¬ (h v * h u < 0) := by linarith
        have hSplit_uv : splitE (u, v) = [(u, v)] := by
          dsimp only [splitE]; rw [hpCrossF hcr]; simp
        have hSplit_vu : splitE (v, u) = [(v, u)] := by
          dsimp only [splitE]; rw [hpCrossF hn_vu]; simp
        rw [hSplit_uv, List.mem_singleton] at he'
        subst he'
        rw [hSplit_vu]
        exact List.mem_singleton.mpr rfl

  let pBdry₁ : R3 × R3 → Bool := fun e' =>
    @decide ((e'.2, e'.1) ∉ annDirEdges S₁) (Classical.propDecidable _)
  let pBdry₀ : R3 × R3 → Bool := fun e =>
    @decide ((e.2, e.1) ∉ annDirEdges S) (Classical.propDecidable _)

  have hChordsFilterNil : (S.flatMap chordsOf).filter pBdry₁ = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    rcases List.mem_flatMap.mp hc with ⟨t, ht, hc_t⟩
    have hSwap_t : (c.2, c.1) ∈ chordsOf t := (hChordsSpec t (hNC t ht)).2.1 c hc_t
    have hSwap_S₁ : (c.2, c.1) ∈ annDirEdges S₁ :=
      hDirPerm.mem_iff.mpr (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨t, ht, hSwap_t⟩)))
    have hFalse : pBdry₁ c = false := hDecF (fun hnot => hnot hSwap_S₁)
    simp [hFalse]

  have hFilterFlatComm : ∀ L : List (R3 × R3),
      (∀ e ∈ L, ∀ e' ∈ splitE e, pBdry₁ e' = pBdry₀ e) →
      (L.flatMap splitE).filter pBdry₁ = (L.filter pBdry₀).flatMap splitE := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons e es ih =>
        intro hEqP
        have he_eq : ∀ e' ∈ splitE e, pBdry₁ e' = pBdry₀ e :=
          fun e' he' => hEqP e List.mem_cons_self e' he'
        have hes_eq : ∀ x ∈ es, ∀ e' ∈ splitE x, pBdry₁ e' = pBdry₀ x :=
          fun x hx e' he' => hEqP x (List.mem_cons_of_mem _ hx) e' he'
        simp only [List.flatMap_cons, List.filter_append, List.filter_cons, ih hes_eq]
        cases hb : pBdry₀ e
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hNil : (splitE e).filter pBdry₁ = [] := by
            rw [List.filter_eq_nil_iff]
            intro e' he'
            rw [he_eq e' he', hb]
            simp
          rw [hNil, List.nil_append]
        · simp only [↓reduceIte, List.flatMap_cons]
          have hSelf : (splitE e).filter pBdry₁ = splitE e := by
            rw [List.filter_eq_self]
            intro e' he'
            rw [he_eq e' he', hb]
          rw [hSelf]

  have hBdryPerm : (annBdryEdges S₁).Perm ((annBdryEdges S).flatMap splitE) := by
    have hP1 : (annBdryEdges S₁).Perm
        (((annDirEdges S).flatMap splitE).filter pBdry₁ ++
          (S.flatMap chordsOf).filter pBdry₁) := by
      unfold annBdryEdges
      rw [← List.filter_append]
      exact hDirPerm.filter pBdry₁
    rw [hChordsFilterNil, List.append_nil] at hP1
    have hComm : ((annDirEdges S).flatMap splitE).filter pBdry₁ =
        (annBdryEdges S).flatMap splitE := by
      unfold annBdryEdges
      refine hFilterFlatComm (annDirEdges S) fun e he e' he' => ?_
      by_cases hrev : (e.2, e.1) ∈ annDirEdges S
      · have hrev₁ : (e'.2, e'.1) ∈ annDirEdges S₁ := (hSubRevIff e he e' he').mpr hrev
        have h1 : pBdry₁ e' = false := hDecF (fun hn => hn hrev₁)
        have h0 : pBdry₀ e = false := hDecF (fun hn => hn hrev)
        rw [h1, h0]
      · have hnrev₁ : (e'.2, e'.1) ∉ annDirEdges S₁ :=
          fun hrev₁ => hrev ((hSubRevIff e he e' he').mp hrev₁)
        have h1 : pBdry₁ e' = true := hDecT hnrev₁
        have h0 : pBdry₀ e = true := hDecT hrev
        rw [h1, h0]
    rwa [hComm] at hP1

  have hSplitSegEq : ∀ (e : R3 × R3) (y : R3),
      (∃ e' ∈ splitE e, y ∈ segment ℝ e'.1 e'.2) ↔ y ∈ segment ℝ e.1 e.2 := by
    intro e y
    by_cases hcr : h e.1 * h e.2 < 0
    · have hSplit : splitE e = [(e.1, edgeRoot w b e.1 e.2), (edgeRoot w b e.1 e.2, e.2)] := by
        dsimp only [splitE]; rw [hpCrossT hcr]; simp
      rw [hSplit, ← hSegUnion e.1 e.2 hcr, Set.mem_union]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨_, rfl | rfl, hy⟩
        · exact Or.inl hy
        · exact Or.inr hy
      · rintro (hy | hy)
        · exact ⟨(e.1, edgeRoot w b e.1 e.2), Or.inl rfl, hy⟩
        · exact ⟨(edgeRoot w b e.1 e.2, e.2), Or.inr rfl, hy⟩
    · have hSplit : splitE e = [e] := by
        dsimp only [splitE]; rw [hpCrossF hcr]; simp
      rw [hSplit]
      simp

  have hBdryCarrierEq : annBdryCarrier S₁ = annBdryCarrier S := by
    ext y
    change (∃ e' ∈ annBdryEdges S₁, y ∈ segment ℝ e'.1 e'.2) ↔
      (∃ e ∈ annBdryEdges S, y ∈ segment ℝ e.1 e.2)
    constructor
    · rintro ⟨e', he', hy⟩
      have he'_flat := hBdryPerm.mem_iff.mp he'
      rcases List.mem_flatMap.mp he'_flat with ⟨e, he, he'_in⟩
      exact ⟨e, he, (hSplitSegEq e y).mp ⟨e', he'_in, hy⟩⟩
    · rintro ⟨e, he, hy⟩
      obtain ⟨e', he'_in, hy'⟩ := (hSplitSegEq e y).mpr hy
      exact ⟨e', hBdryPerm.mem_iff.mpr (List.mem_flatMap.mpr ⟨e, he, he'_in⟩), hy'⟩

  have hFlatSplitLen : ∀ L : List (R3 × R3),
      (L.flatMap splitE).length = L.length + (L.filter pCross).length := by
    intro L
    induction L with
    | nil => simp
    | cons e es ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.filter_cons, ih]
        dsimp only [splitE]
        cases hp : pCross e <;> simp <;> omega

  have hBdryLenEq : (annBdryEdges S₁).length =
      (annBdryEdges S).length + ((annBdryEdges S).filter pCross).length := by
    rw [hBdryPerm.length_eq, hFlatSplitLen]

  have hVertDoubleEq : 2 * (annSurfVerts S₁).length =
      2 * (annSurfVerts S).length +
        ((annDirEdges S).filter pCross).length +
        ((annBdryEdges S).filter pCross).length := by
    refine hDoubleCount (annDirEdges S) (annSurfVerts S) (annSurfVerts S₁)
      hS.2.1 (hSurfVertsNodup S) (hSurfVertsNodup S₁) ?_ ?_ hVertsS₁
    · intro e he hcr
      obtain ⟨t₁, ht₁, he1, he2, _, _⟩ := hMemDirEnds he
      exact hRootNotVert ht₁ he1 he2 hcr
    · intro e₁ he₁ e₂ he₂ hcr₁ hcr₂ hEqRoot
      have he₁_ne : e₁.1 ≠ e₁.2 := by
        intro heq; rw [heq] at hcr₁; nlinarith [mul_self_nonneg (h e₁.2)]
      obtain ⟨t₁, ht₁, h1a, h1b, _, _⟩ := hMemDirEnds he₁
      obtain ⟨t₂, ht₂, h2a, h2b, _, _⟩ := hMemDirEnds he₂
      have hPair := hRootPairInj ht₁ ht₂ h1a h1b h2a h2b hcr₁ hcr₂ hEqRoot
      have ha_mem : e₁.1 ∈ ({e₂.1, e₂.2} : Set R3) := by rw [← hPair]; simp
      have hb_mem : e₁.2 ∈ ({e₂.1, e₂.2} : Set R3) := by rw [← hPair]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hb_mem
      rcases ha_mem with ha | ha <;> rcases hb_mem with hb | hb
      · exact absurd (ha.trans hb.symm) he₁_ne
      · exact Or.inl (Prod.ext ha hb)
      · exact Or.inr (Prod.ext ha hb)
      · exact absurd (ha.trans hb.symm) he₁_ne

  have hChiEq : annNegTwoChi S₁ = annNegTwoChi S := by
    unfold annNegTwoChi
    omega

  exact ⟨hBdryCarrierEq, hChiEq⟩


theorem cut_surf_by_planes_preserves_surf_and_chi : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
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
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))) :=
by
  have hStep : ∀ (w : R3) (b : ℝ) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S₁ := cutSurfByPlane w b S;
       (S ≠ [] → S₁ ≠ []) ∧
       IsOrientedTriSurf2 S₁ ∧
       annSurfCarrier S₁ = annSurfCarrier S ∧
       annBdryCarrier S₁ = annBdryCarrier S ∧
       annNegTwoChi S₁ = annNegTwoChi S ∧
       (∀ t' ∈ S₁, ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S₁,
         (∀ y ∈ annTriSet t', inner ℝ w y ≤ b) ∨
         (∀ y ∈ annTriSet t', b ≤ inner ℝ w y))) := by
    intro w b S hS
    obtain ⟨hNe₁, hCar₁, hSub₁, hSign₁, hNC₁⟩ :=
      cut_surf_by_plane_carrier_sign_and_noncollinear w b S hS.2.2.1
    obtain ⟨hNodup₁, hDirNodup₁, hInter₁⟩ :=
      cut_surf_by_plane_nodup_and_conforming w b S hS
    have hFans₁ := cut_surf_by_plane_preserves_vertex_fans w b S hS
    obtain ⟨hBdry₁, hChi₁⟩ := cut_surf_by_plane_bdry_and_chi w b S hS
    exact ⟨hNe₁, ⟨hNodup₁, hDirNodup₁, hNC₁, hInter₁, hFans₁⟩,
      hCar₁, hBdry₁, hChi₁, hSub₁, hSign₁⟩
  intro planes
  induction planes with
  | nil =>
      intro S hS
      exact ⟨id, hS, rfl, rfl, rfl,
        fun t' ht' => ⟨t', ht', Set.Subset.rfl⟩,
        fun _ _ _ hp => nomatch hp⟩
  | cons q qs ih =>
      intro S hS
      dsimp only [cutSurfByPlanes, List.foldl_cons]
      obtain ⟨hNe₁, hSurf₁, hCar₁, hBdry₁, hChi₁, hSub₁, hSign₁⟩ :=
        hStep q.1 q.2 S hS
      obtain ⟨hNe', hSurf', hCar', hBdry', hChi', hSub', hSign'⟩ :=
        ih (cutSurfByPlane q.1 q.2 S) hSurf₁
      refine ⟨fun hNe => hNe' (hNe₁ hNe), hSurf', hCar'.trans hCar₁,
        hBdry'.trans hBdry₁, hChi'.trans hChi₁, ?_, ?_⟩
      · intro t' ht'
        obtain ⟨t₁, ht₁, hsub'⟩ := hSub' t' ht'
        obtain ⟨t, ht, hsub₁⟩ := hSub₁ t₁ ht₁
        exact ⟨t, ht, Set.Subset.trans hsub' hsub₁⟩
      · intro t' ht' p hp
        rcases List.mem_cons.mp hp with rfl | hps
        · obtain ⟨t₁, ht₁, hsub'⟩ := hSub' t' ht'
          rcases hSign₁ t₁ ht₁ with hle | hge
          · exact Or.inl (fun y hy => hle y (hsub' hy))
          · exact Or.inr (fun y hy => hge y (hsub' hy))
        · exact hSign' t' ht' p hps

