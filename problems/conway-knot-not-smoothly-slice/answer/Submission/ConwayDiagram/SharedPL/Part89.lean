import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem barysubdiv_carrier_conforming_and_seam_trace (K : List AnnTri3)
    (hOri : IsOrientedTriSurf2 K) :
    let K' := sreBarySubdivSurf K
    (K ≠ [] → K' ≠ []) ∧
    annSurfCarrier K' = annSurfCarrier K ∧
    K'.Nodup ∧
    (annDirEdges K').Nodup ∧
    (∀ τ ∈ K', ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)) ∧
    (∀ τ₁ ∈ K', ∀ τ₂ ∈ K',
      annTriSet τ₁ ∩ annTriSet τ₂ =
        convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3))) ∧
    (∀ E₀ : List (R3 × R3), (∀ e ∈ E₀, e ∈ annBdryEdges K) →
      (let X₀ : Set R3 := {z : R3 | ∃ e ∈ E₀, z ∈ segment ℝ e.1 e.2}
       let V₀ : Set R3 := {w : R3 | ∃ e ∈ E₀, w = e.1 ∨ w = e.2 ∨ w = (1 / 2 : ℝ) • (e.1 + e.2)}
       (∀ τ ∈ K',
         annTriSet τ ∩ X₀ =
           convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ V₀)) ∧
       (∀ d ∈ annDirEdges K', d.1 ∈ V₀ → d.2 ∈ V₀ →
         ∃ e ∈ E₀, d = (e.1, (1 / 2 : ℝ) • (e.1 + e.2)) ∨
           d = ((1 / 2 : ℝ) • (e.1 + e.2), e.2)))) :=
by
  intro K'
  obtain ⟨hNodupK, hDirNodupK, hNC_K, hInterK, hFansK⟩ := hOri

  have dec_true : ∀ {P : Prop}, P → @decide P (Classical.propDecidable P) = true :=
    fun {P} h => @decide_eq_true P (Classical.propDecidable P) h
  have dec_false : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable P) = false :=
    fun {P} h => @decide_eq_false P (Classical.propDecidable P) h

  have set_swap12 : ∀ (x y z : R3), ({x, y, z} : Set R3) = {y, x, z} := by
    intro x y z; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have set_perm_120 : ∀ (x y z : R3), ({y, z, x} : Set R3) = {x, y, z} := by
    intro x y z; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have set_perm_210 : ∀ (x y z : R3), ({z, y, x} : Set R3) = {x, y, z} := by
    intro x y z; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have set_perm_201 : ∀ (x y z : R3), ({z, x, y} : Set R3) = {x, y, z} := by
    intro x y z; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have set_perm_021 : ∀ (x y z : R3), ({x, z, y} : Set R3) = {x, y, z} := by
    intro x y z; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

  have hOpenSegBary : ∀ (u v x : R3),
      x ∈ openSegment ℝ u v ↔
        ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ a + c = 1 ∧ x = a • u + c • v := by
    intro u v x
    rw [openSegment_eq_image₂]
    constructor
    · rintro ⟨⟨a, c⟩, ⟨ha, hc, hac⟩, hx⟩
      exact ⟨a, c, ha, hc, hac, hx.symm⟩
    · rintro ⟨a, c, ha, hc, hac, rfl⟩
      exact ⟨(a, c), ⟨ha, hc, hac⟩, rfl⟩

  have hCentroidEq : ∀ t : AnnTri3,
      triCentroid t = (1 / 3 : ℝ) • (t.1 + t.2.1 + t.2.2) := fun _ => rfl

  
  
  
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

  have hPermNC : ∀ {p₀ p₁ p₂ A B C : R3},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ({A, B, C} : Set R3) = {p₀, p₁, p₂} →
      ¬ Collinear ℝ ({A, B, C} : Set R3) := by
    intro p₀ p₁ p₂ A B C hNC hSet
    rwa [hSet]

  have hChamberNC : ∀ {A B C : R3}, ¬ Collinear ℝ ({A, B, C} : Set R3) →
      ¬ Collinear ℝ ({A, (1 / 2 : ℝ) • (A + B), (1 / 3 : ℝ) • (A + B + C)} : Set R3) := by
    intro A B C hNC hCol
    rw [collinear_iff_of_mem (by
      simp : A ∈ ({A, (1 / 2 : ℝ) • (A + B), (1 / 3 : ℝ) • (A + B + C)} : Set R3))] at hCol
    rcases hCol with ⟨v, hv⟩
    rcases hv ((1 / 2 : ℝ) • (A + B)) (by simp) with ⟨r₁, hr₁⟩
    rcases hv ((1 / 3 : ℝ) • (A + B + C)) (by simp) with ⟨r₂, hr₂⟩
    rw [vadd_eq_add] at hr₁ hr₂
    apply hNC
    rw [collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set R3))]
    refine ⟨v, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp
    · exact ⟨0, by rw [hp]; simp⟩
    · refine ⟨2 * r₁, ?_⟩
      rw [hp, vadd_eq_add]
      calc B = (2 : ℝ) • ((1 / 2 : ℝ) • (A + B)) - A := by module
        _ = (2 : ℝ) • (r₁ • v + A) - A := by rw [hr₁]
        _ = (2 * r₁) • v + A := by module
    · refine ⟨3 * r₂ - 2 * r₁, ?_⟩
      rw [hp, vadd_eq_add]
      calc C = (3 : ℝ) • ((1 / 3 : ℝ) • (A + B + C)) -
               (2 : ℝ) • ((1 / 2 : ℝ) • (A + B)) := by module
        _ = (3 : ℝ) • (r₂ • v + A) - (2 : ℝ) • (r₁ • v + A) := by rw [hr₂, hr₁]
        _ = (3 * r₂ - 2 * r₁) • v + A := by module

  have hChamberNCOf : ∀ (A B C M G : R3) (S : Set R3),
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      S = ({A, M, G} : Set R3) →
      M = (1 / 2 : ℝ) • (A + B) →
      G = (1 / 3 : ℝ) • (A + B + C) →
      ¬ Collinear ℝ S := by
    intro A B C M G S hNC hS hM hG
    rw [hS, hM, hG]
    exact hChamberNC hNC

  have hChamberBary : ∀ (A B C y : R3),
      y ∈ convexHull ℝ ({A, (1 / 2 : ℝ) • (A + B), (1 / 3 : ℝ) • (A + B + C)} : Set R3) ↔
        ∃ wA wB wC : ℝ, 0 ≤ wC ∧ wC ≤ wB ∧ wB ≤ wA ∧ wA + wB + wC = 1 ∧
          y = wA • A + wB • B + wC • C := by
    intro A B C y
    change y ∈ annTriSet (A, (1 / 2 : ℝ) • (A + B), (1 / 3 : ℝ) • (A + B + C)) ↔ _
    rw [hTriBary]
    constructor
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      refine ⟨α + β / 2 + γ / 3, β / 2 + γ / 3, γ / 3,
        by linarith, by linarith, by linarith, by linarith, by module⟩
    · rintro ⟨wA, wB, wC, hwC, hwCB, hwBA, hsum, rfl⟩
      refine ⟨wA - wB, 2 * (wB - wC), 3 * wC,
        by linarith, by linarith, by linarith, by linarith, by module⟩

  have hChamberBaryOf : ∀ (A B C M G : R3) (S : Set R3),
      S = ({A, M, G} : Set R3) →
      M = (1 / 2 : ℝ) • (A + B) →
      G = (1 / 3 : ℝ) • (A + B + C) →
      ∀ y : R3, y ∈ convexHull ℝ S ↔
        ∃ wA wB wC : ℝ, 0 ≤ wC ∧ wC ≤ wB ∧ wB ≤ wA ∧ wA + wB + wC = 1 ∧
          y = wA • A + wB • B + wC • C := by
    intro A B C M G S hS hM hG y
    rw [hS, hM, hG]
    exact hChamberBary A B C y

  
  have hT1 : ∀ (A B C M₁ G : R3) (S₁ S₂ : Set R3),
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      S₁ = ({A, M₁, G} : Set R3) →
      S₂ = ({B, M₁, G} : Set R3) →
      M₁ = (1 / 2 : ℝ) • (A + B) →
      G = (1 / 3 : ℝ) • (A + B + C) →
      convexHull ℝ S₁ ∩ convexHull ℝ S₂ ⊆ convexHull ℝ (S₁ ∩ S₂) := by
    intro A B C M₁ G S₁ S₂ hNC hS₁ hS₂ hM₁ hG y ⟨hy₁, hy₂⟩
    obtain ⟨uA, uB, uC, huC, huCB, huBA, husum, hy_u⟩ :=
      (hChamberBaryOf A B C M₁ G S₁ hS₁ hM₁ hG y).mp hy₁
    obtain ⟨vB, vA, vC, hvC, hvCA, hvAB, hvsum, hy_v⟩ :=
      (hChamberBaryOf B A C M₁ G S₂ hS₂ (by rw [hM₁]; module) (by rw [hG]; module) y).mp hy₂
    have hEq_uv : uA • A + uB • B + uC • C = vA • A + vB • B + vC • C := by
      calc uA • A + uB • B + uC • C = y := hy_u.symm
        _ = vB • B + vA • A + vC • C := hy_v
        _ = vA • A + vB • B + vC • C := by abel
    obtain ⟨rfl, rfl, rfl⟩ := (hBaryUniq hNC).2 uA uB uC vA vB vC husum (by linarith) hEq_uv
    have huAB : uA = uB := le_antisymm hvAB huBA
    have hy_comb : y = (2 * (uB - uC)) • M₁ + (3 * uC) • G := by
      rw [hy_u, huAB, hM₁, hG]; module
    have hM_in : M₁ ∈ convexHull ℝ (S₁ ∩ S₂) :=
      subset_convexHull ℝ _ ⟨by rw [hS₁]; simp, by rw [hS₂]; simp⟩
    have hG_in : G ∈ convexHull ℝ (S₁ ∩ S₂) :=
      subset_convexHull ℝ _ ⟨by rw [hS₁]; simp, by rw [hS₂]; simp⟩
    rw [hy_comb]
    exact (convex_convexHull ℝ (S₁ ∩ S₂)) hM_in hG_in
      (by linarith) (by linarith) (by linarith)

  have hT2 : ∀ (A B C M₁ M₂ G : R3) (S₁ S₂ : Set R3),
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      S₁ = ({A, M₁, G} : Set R3) →
      S₂ = ({A, M₂, G} : Set R3) →
      M₁ = (1 / 2 : ℝ) • (A + B) →
      M₂ = (1 / 2 : ℝ) • (A + C) →
      G = (1 / 3 : ℝ) • (A + B + C) →
      convexHull ℝ S₁ ∩ convexHull ℝ S₂ ⊆ convexHull ℝ (S₁ ∩ S₂) := by
    intro A B C M₁ M₂ G S₁ S₂ hNC hS₁ hS₂ hM₁ hM₂ hG y ⟨hy₁, hy₂⟩
    obtain ⟨uA, uB, uC, huC, huCB, huBA, husum, hy_u⟩ :=
      (hChamberBaryOf A B C M₁ G S₁ hS₁ hM₁ hG y).mp hy₁
    obtain ⟨vA, vC, vB, hvB, hvBC, hvCA, hvsum, hy_v⟩ :=
      (hChamberBaryOf A C B M₂ G S₂ hS₂ hM₂ (by rw [hG]; module) y).mp hy₂
    have hEq_uv : uA • A + uB • B + uC • C = vA • A + vB • B + vC • C := by
      calc uA • A + uB • B + uC • C = y := hy_u.symm
        _ = vA • A + vC • C + vB • B := hy_v
        _ = vA • A + vB • B + vC • C := by abel
    obtain ⟨rfl, rfl, rfl⟩ := (hBaryUniq hNC).2 uA uB uC vA vB vC husum (by linarith) hEq_uv
    have huBC : uB = uC := le_antisymm hvBC huCB
    have hy_comb : y = (uA - uB) • A + (3 * uC) • G := by
      rw [hy_u, huBC, hG]; module
    have hA_in : A ∈ convexHull ℝ (S₁ ∩ S₂) :=
      subset_convexHull ℝ _ ⟨by rw [hS₁]; simp, by rw [hS₂]; simp⟩
    have hG_in : G ∈ convexHull ℝ (S₁ ∩ S₂) :=
      subset_convexHull ℝ _ ⟨by rw [hS₁]; simp, by rw [hS₂]; simp⟩
    rw [hy_comb]
    exact (convex_convexHull ℝ (S₁ ∩ S₂)) hA_in hG_in
      (by linarith) (by linarith) (by linarith)

  have hT3 : ∀ (A B C M₁ M₂ G : R3) (S₁ S₂ : Set R3),
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      S₁ = ({A, M₁, G} : Set R3) →
      S₂ = ({B, M₂, G} : Set R3) →
      M₁ = (1 / 2 : ℝ) • (A + B) →
      M₂ = (1 / 2 : ℝ) • (B + C) →
      G = (1 / 3 : ℝ) • (A + B + C) →
      convexHull ℝ S₁ ∩ convexHull ℝ S₂ ⊆ convexHull ℝ (S₁ ∩ S₂) := by
    intro A B C M₁ M₂ G S₁ S₂ hNC hS₁ hS₂ hM₁ hM₂ hG y ⟨hy₁, hy₂⟩
    obtain ⟨uA, uB, uC, huC, huCB, huBA, husum, hy_u⟩ :=
      (hChamberBaryOf A B C M₁ G S₁ hS₁ hM₁ hG y).mp hy₁
    obtain ⟨vB, vC, vA, hvA, hvAC, hvCB, hvsum, hy_v⟩ :=
      (hChamberBaryOf B C A M₂ G S₂ hS₂ hM₂ (by rw [hG]; module) y).mp hy₂
    have hEq_uv : uA • A + uB • B + uC • C = vA • A + vB • B + vC • C := by
      calc uA • A + uB • B + uC • C = y := hy_u.symm
        _ = vB • B + vC • C + vA • A := hy_v
        _ = vA • A + vB • B + vC • C := by abel
    obtain ⟨rfl, rfl, rfl⟩ := (hBaryUniq hNC).2 uA uB uC vA vB vC husum (by linarith) hEq_uv
    have huA3 : uA = 1 / 3 := by linarith
    have huB3 : uB = 1 / 3 := by linarith
    have huC3 : uC = 1 / 3 := by linarith
    have hyG : y = G := by rw [hy_u, huA3, huB3, huC3, hG]; module
    rw [hyG]
    exact subset_convexHull ℝ _ ⟨by rw [hS₁]; simp, by rw [hS₂]; simp⟩

  have hT4 : ∀ (A B C M₁ M₂ G : R3) (S₁ S₂ : Set R3),
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      S₁ = ({A, M₁, G} : Set R3) →
      S₂ = ({C, M₂, G} : Set R3) →
      M₁ = (1 / 2 : ℝ) • (A + B) →
      M₂ = (1 / 2 : ℝ) • (C + B) →
      G = (1 / 3 : ℝ) • (A + B + C) →
      convexHull ℝ S₁ ∩ convexHull ℝ S₂ ⊆ convexHull ℝ (S₁ ∩ S₂) := by
    intro A B C M₁ M₂ G S₁ S₂ hNC hS₁ hS₂ hM₁ hM₂ hG y ⟨hy₁, hy₂⟩
    obtain ⟨uA, uB, uC, huC, huCB, huBA, husum, hy_u⟩ :=
      (hChamberBaryOf A B C M₁ G S₁ hS₁ hM₁ hG y).mp hy₁
    obtain ⟨vC, vB, vA, hvA, hvAB, hvBC, hvsum, hy_v⟩ :=
      (hChamberBaryOf C B A M₂ G S₂ hS₂ hM₂ (by rw [hG]; module) y).mp hy₂
    have hEq_uv : uA • A + uB • B + uC • C = vA • A + vB • B + vC • C := by
      calc uA • A + uB • B + uC • C = y := hy_u.symm
        _ = vC • C + vB • B + vA • A := hy_v
        _ = vA • A + vB • B + vC • C := by abel
    obtain ⟨rfl, rfl, rfl⟩ := (hBaryUniq hNC).2 uA uB uC vA vB vC husum (by linarith) hEq_uv
    have huA3 : uA = 1 / 3 := by linarith
    have huB3 : uB = 1 / 3 := by linarith
    have huC3 : uC = 1 / 3 := by linarith
    have hyG : y = G := by rw [hy_u, huA3, huB3, huC3, hG]; module
    rw [hyG]
    exact subset_convexHull ℝ _ ⟨by rw [hS₁]; simp, by rw [hS₂]; simp⟩

  
  have hSingleTri : ∀ (t : AnnTri3), ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      let L := sreBarySubdivTri t
      L ≠ [] ∧
      {y : R3 | ∃ τ ∈ L, y ∈ annTriSet τ} = annTriSet t ∧
      (annDirEdges L).Nodup ∧
      (∀ τ ∈ L, ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)) ∧
      (∀ τ₁ ∈ L, ∀ τ₂ ∈ L,
        annTriSet τ₁ ∩ annTriSet τ₂ =
          convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3))) ∧
      (∀ τ ∈ L, ∃ e ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)], ∃ a : R3,
        let m := (1 / 2 : ℝ) • (e.1 + e.2)
        ((a = e.1 ∧ τ = (e.1, m, triCentroid t)) ∨ (a = e.2 ∧ τ = (m, e.2, triCentroid t))) ∧
        ∀ y ∈ annTriSet τ,
          (∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            y = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2) ∨
          y ∈ segment ℝ a m) := by
    rintro ⟨p₀, p₁, p₂⟩ hNC
    dsimp only
    set c : R3 := triCentroid (p₀, p₁, p₂)
    set m₀₁ : R3 := (1 / 2 : ℝ) • (p₀ + p₁)
    set m₁₂ : R3 := (1 / 2 : ℝ) • (p₁ + p₂)
    set m₂₀ : R3 := (1 / 2 : ℝ) • (p₂ + p₀)
    have hc_eq : c = (1 / 3 : ℝ) • (p₀ + p₁ + p₂) := hCentroidEq (p₀, p₁, p₂)
    have hMem0 : (p₀, m₀₁, c) ∈ sreBarySubdivTri (p₀, p₁, p₂) := List.Mem.head _
    have hMem1 : (m₀₁, p₁, c) ∈ sreBarySubdivTri (p₀, p₁, p₂) :=
      List.Mem.tail _ (List.Mem.head _)
    have hMem2 : (p₁, m₁₂, c) ∈ sreBarySubdivTri (p₀, p₁, p₂) :=
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    have hMem3 : (m₁₂, p₂, c) ∈ sreBarySubdivTri (p₀, p₁, p₂) :=
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hMem4 : (p₂, m₂₀, c) ∈ sreBarySubdivTri (p₀, p₁, p₂) :=
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have hMem5 : (m₂₀, p₀, c) ∈ sreBarySubdivTri (p₀, p₁, p₂) :=
      List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    have hp₀_in : p₀ ∈ annTriSet (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
    have hp₁_in : p₁ ∈ annTriSet (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
    have hp₂_in : p₂ ∈ annTriSet (p₀, p₁, p₂) := subset_convexHull ℝ _ (by simp)
    have hm₀₁_in : m₀₁ ∈ annTriSet (p₀, p₁, p₂) :=
      (hTriBary p₀ p₁ p₂ m₀₁).mpr ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, by norm_num,
        by norm_num, by dsimp [m₀₁]; module⟩
    have hm₁₂_in : m₁₂ ∈ annTriSet (p₀, p₁, p₂) :=
      (hTriBary p₀ p₁ p₂ m₁₂).mpr ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        by norm_num, by dsimp [m₁₂]; module⟩
    have hm₂₀_in : m₂₀ ∈ annTriSet (p₀, p₁, p₂) :=
      (hTriBary p₀ p₁ p₂ m₂₀).mpr ⟨1 / 2, 0, 1 / 2, by norm_num, by norm_num, by norm_num,
        by norm_num, by dsimp [m₂₀]; module⟩
    have hc_in : c ∈ annTriSet (p₀, p₁, p₂) :=
      (hTriBary p₀ p₁ p₂ c).mpr ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num,
        by norm_num, by rw [hc_eq]; module⟩
    have hNC_102 : ¬ Collinear ℝ ({p₁, p₀, p₂} : Set R3) :=
      hPermNC hNC (set_swap12 p₁ p₀ p₂)
    have hNC_120 : ¬ Collinear ℝ ({p₁, p₂, p₀} : Set R3) :=
      hPermNC hNC (set_perm_120 p₀ p₁ p₂)
    have hNC_210 : ¬ Collinear ℝ ({p₂, p₁, p₀} : Set R3) :=
      hPermNC hNC (set_perm_210 p₀ p₁ p₂)
    have hNC_201 : ¬ Collinear ℝ ({p₂, p₀, p₁} : Set R3) :=
      hPermNC hNC (set_perm_201 p₀ p₁ p₂)
    have hNC_021 : ¬ Collinear ℝ ({p₀, p₂, p₁} : Set R3) :=
      hPermNC hNC (set_perm_021 p₀ p₁ p₂)
    refine ⟨by simp [sreBarySubdivTri], ?_, ?_, ?_, ?_, ?_⟩
    · 
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨τ, hτ, hy⟩
        have hConvT := convex_convexHull ℝ ({p₀, p₁, p₂} : Set R3)
        simp only [sreBarySubdivTri, List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl
        · refine convexHull_min ?_ hConvT hy
          rintro z (rfl | rfl | rfl); exacts [hp₀_in, hm₀₁_in, hc_in]
        · refine convexHull_min ?_ hConvT hy
          rintro z (rfl | rfl | rfl); exacts [hm₀₁_in, hp₁_in, hc_in]
        · refine convexHull_min ?_ hConvT hy
          rintro z (rfl | rfl | rfl); exacts [hp₁_in, hm₁₂_in, hc_in]
        · refine convexHull_min ?_ hConvT hy
          rintro z (rfl | rfl | rfl); exacts [hm₁₂_in, hp₂_in, hc_in]
        · refine convexHull_min ?_ hConvT hy
          rintro z (rfl | rfl | rfl); exacts [hp₂_in, hm₂₀_in, hc_in]
        · refine convexHull_min ?_ hConvT hy
          rintro z (rfl | rfl | rfl); exacts [hm₂₀_in, hp₀_in, hc_in]
      · intro y hy
        obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ := (hTriBary p₀ p₁ p₂ y).mp hy
        rcases le_total w₀ w₁ with h01 | h10 <;>
          rcases le_total w₁ w₂ with h12 | h21 <;>
          rcases le_total w₀ w₂ with h02 | h20
        · 
          refine ⟨(m₁₂, p₂, c), hMem3, ?_⟩
          exact (hChamberBaryOf p₂ p₁ p₀ m₁₂ c ({m₁₂, p₂, c} : Set R3)
            (set_swap12 m₁₂ p₂ c) (by dsimp [m₁₂]; module) (by rw [hc_eq]; module) _).mpr
            ⟨w₂, w₁, w₀, hw₀, h01, h12, by linarith, by abel⟩
        · 
          refine ⟨(p₀, m₀₁, c), hMem0, ?_⟩
          exact (hChamberBaryOf p₀ p₁ p₂ m₀₁ c ({p₀, m₀₁, c} : Set R3)
            rfl rfl hc_eq _).mpr
            ⟨w₀, w₁, w₂, hw₂, by linarith, by linarith, hsum, rfl⟩
        · 
          refine ⟨(p₁, m₁₂, c), hMem2, ?_⟩
          exact (hChamberBaryOf p₁ p₂ p₀ m₁₂ c ({p₁, m₁₂, c} : Set R3)
            rfl rfl (by rw [hc_eq]; module) _).mpr
            ⟨w₁, w₂, w₀, hw₀, h02, h21, by linarith, by abel⟩
        · 
          refine ⟨(m₀₁, p₁, c), hMem1, ?_⟩
          exact (hChamberBaryOf p₁ p₀ p₂ m₀₁ c ({m₀₁, p₁, c} : Set R3)
            (set_swap12 m₀₁ p₁ c) (by dsimp [m₀₁]; module) (by rw [hc_eq]; module) _).mpr
            ⟨w₁, w₀, w₂, hw₂, h20, h01, by linarith, by abel⟩
        · 
          refine ⟨(p₂, m₂₀, c), hMem4, ?_⟩
          exact (hChamberBaryOf p₂ p₀ p₁ m₂₀ c ({p₂, m₂₀, c} : Set R3)
            rfl rfl (by rw [hc_eq]; module) _).mpr
            ⟨w₂, w₀, w₁, hw₁, h10, h02, by linarith, by abel⟩
        · 
          refine ⟨(m₂₀, p₀, c), hMem5, ?_⟩
          exact (hChamberBaryOf p₀ p₂ p₁ m₂₀ c ({m₂₀, p₀, c} : Set R3)
            (set_swap12 m₂₀ p₀ c) (by dsimp [m₂₀]; module) (by rw [hc_eq]; module) _).mpr
            ⟨w₀, w₂, w₁, hw₁, h12, h20, by linarith, by abel⟩
        · 
          refine ⟨(p₀, m₀₁, c), hMem0, ?_⟩
          exact (hChamberBaryOf p₀ p₁ p₂ m₀₁ c ({p₀, m₀₁, c} : Set R3)
            rfl rfl hc_eq _).mpr
            ⟨w₀, w₁, w₂, hw₂, by linarith, by linarith, hsum, rfl⟩
        · 
          refine ⟨(p₀, m₀₁, c), hMem0, ?_⟩
          exact (hChamberBaryOf p₀ p₁ p₂ m₀₁ c ({p₀, m₀₁, c} : Set R3)
            rfl rfl hc_eq _).mpr
            ⟨w₀, w₁, w₂, hw₂, h21, h10, hsum, rfl⟩
    · 
      let pt7 : Fin 7 → R3 := fun k =>
        match k.val with
        | 0 => p₀
        | 1 => p₁
        | 2 => p₂
        | 3 => m₀₁
        | 4 => m₁₂
        | 5 => m₂₀
        | _ => c
      let w7 : Fin 7 → ℝ × ℝ × ℝ := fun k =>
        match k.val with
        | 0 => (1, 0, 0)
        | 1 => (0, 1, 0)
        | 2 => (0, 0, 1)
        | 3 => (1 / 2, 1 / 2, 0)
        | 4 => (0, 1 / 2, 1 / 2)
        | 5 => (1 / 2, 0, 1 / 2)
        | _ => (1 / 3, 1 / 3, 1 / 3)
      have hw7_sum : ∀ k : Fin 7, (w7 k).1 + (w7 k).2.1 + (w7 k).2.2 = 1 := by
        intro k; fin_cases k <;> norm_num [w7]
      have hpt7_eq : ∀ k : Fin 7,
          pt7 k = (w7 k).1 • p₀ + (w7 k).2.1 • p₁ + (w7 k).2.2 • p₂ := by
        intro k
        fin_cases k
        · change p₀ = (1 : ℝ) • p₀ + (0 : ℝ) • p₁ + (0 : ℝ) • p₂; module
        · change p₁ = (0 : ℝ) • p₀ + (1 : ℝ) • p₁ + (0 : ℝ) • p₂; module
        · change p₂ = (0 : ℝ) • p₀ + (0 : ℝ) • p₁ + (1 : ℝ) • p₂; module
        · change m₀₁ = (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁ + (0 : ℝ) • p₂
          dsimp [m₀₁]; module
        · change m₁₂ = (0 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
          dsimp [m₁₂]; module
        · change m₂₀ = (1 / 2 : ℝ) • p₀ + (0 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
          dsimp [m₂₀]; module
        · change c = (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂
          rw [hc_eq]; module
      have hInj_pt7 : Function.Injective pt7 := by
        intro i j hij
        rw [hpt7_eq i, hpt7_eq j] at hij
        obtain ⟨he0, he1, he2⟩ :=
          (hBaryUniq hNC).2 _ _ _ _ _ _ (hw7_sum i) (hw7_sum j) hij
        fin_cases i <;> fin_cases j <;>
          first | rfl | (exfalso; revert he0 he1 he2; norm_num [w7])
      let idx18 : List (Fin 7 × Fin 7) :=
        [(0, 3), (3, 6), (6, 0),
         (3, 1), (1, 6), (6, 3),
         (1, 4), (4, 6), (6, 1),
         (4, 2), (2, 6), (6, 4),
         (2, 5), (5, 6), (6, 2),
         (5, 0), (0, 6), (6, 5)]
      have hIdxNodup : idx18.Nodup := by decide
      have hInjPair : Function.Injective (fun q : Fin 7 × Fin 7 => (pt7 q.1, pt7 q.2)) := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
        rcases Prod.mk.inj hEq with ⟨ha, hb⟩
        exact Prod.ext (hInj_pt7 ha) (hInj_pt7 hb)
      have hEdgesEq : annDirEdges (sreBarySubdivTri (p₀, p₁, p₂)) =
          idx18.map (fun q => (pt7 q.1, pt7 q.2)) := rfl
      rw [hEdgesEq]
      exact hIdxNodup.map hInjPair
    · 
      intro τ hτ
      simp only [sreBarySubdivTri, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hChamberNCOf p₀ p₁ p₂ m₀₁ c _ hNC rfl rfl hc_eq
      · exact hChamberNCOf p₁ p₀ p₂ m₀₁ c _ hNC_102 (set_swap12 m₀₁ p₁ c)
          (by dsimp [m₀₁]; module) (by rw [hc_eq]; module)
      · exact hChamberNCOf p₁ p₂ p₀ m₁₂ c _ hNC_120 rfl rfl (by rw [hc_eq]; module)
      · exact hChamberNCOf p₂ p₁ p₀ m₁₂ c _ hNC_210 (set_swap12 m₁₂ p₂ c)
          (by dsimp [m₁₂]; module) (by rw [hc_eq]; module)
      · exact hChamberNCOf p₂ p₀ p₁ m₂₀ c _ hNC_201 rfl rfl (by rw [hc_eq]; module)
      · exact hChamberNCOf p₀ p₂ p₁ m₂₀ c _ hNC_021 (set_swap12 m₂₀ p₀ c)
          (by dsimp [m₂₀]; module) (by rw [hc_eq]; module)
    · 
      have hSymm : ∀ {τ₁ τ₂ : AnnTri3},
          convexHull ℝ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩
            convexHull ℝ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ⊆
            convexHull ℝ (({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ {τ₁.1, τ₁.2.1, τ₁.2.2}) →
          convexHull ℝ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩
            convexHull ℝ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ⊆
            convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {τ₂.1, τ₂.2.1, τ₂.2.2}) := by
        intro τ₁ τ₂ h
        rw [Set.inter_comm (convexHull ℝ _), Set.inter_comm ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3)]
        exact h
      have h01 : convexHull ℝ ({p₀, m₀₁, c} : Set R3) ∩ convexHull ℝ ({m₀₁, p₁, c} : Set R3) ⊆
          convexHull ℝ (({p₀, m₀₁, c} : Set R3) ∩ {m₀₁, p₁, c}) :=
        hT1 p₀ p₁ p₂ m₀₁ c _ _ hNC rfl (set_swap12 m₀₁ p₁ c) rfl hc_eq
      have h02 : convexHull ℝ ({p₀, m₀₁, c} : Set R3) ∩ convexHull ℝ ({p₁, m₁₂, c} : Set R3) ⊆
          convexHull ℝ (({p₀, m₀₁, c} : Set R3) ∩ {p₁, m₁₂, c}) :=
        hT3 p₀ p₁ p₂ m₀₁ m₁₂ c _ _ hNC rfl rfl rfl rfl hc_eq
      have h03 : convexHull ℝ ({p₀, m₀₁, c} : Set R3) ∩ convexHull ℝ ({m₁₂, p₂, c} : Set R3) ⊆
          convexHull ℝ (({p₀, m₀₁, c} : Set R3) ∩ {m₁₂, p₂, c}) :=
        hT4 p₀ p₁ p₂ m₀₁ m₁₂ c _ _ hNC rfl (set_swap12 m₁₂ p₂ c) rfl
          (by dsimp [m₁₂]; module) hc_eq
      have h04 : convexHull ℝ ({p₀, m₀₁, c} : Set R3) ∩ convexHull ℝ ({p₂, m₂₀, c} : Set R3) ⊆
          convexHull ℝ (({p₀, m₀₁, c} : Set R3) ∩ {p₂, m₂₀, c}) :=
        hSymm (τ₁ := (p₀, m₀₁, c)) (τ₂ := (p₂, m₂₀, c))
          (hT3 p₂ p₀ p₁ m₂₀ m₀₁ c _ _ hNC_201 rfl rfl rfl rfl (by rw [hc_eq]; module))
      have h05 : convexHull ℝ ({p₀, m₀₁, c} : Set R3) ∩ convexHull ℝ ({m₂₀, p₀, c} : Set R3) ⊆
          convexHull ℝ (({p₀, m₀₁, c} : Set R3) ∩ {m₂₀, p₀, c}) :=
        hT2 p₀ p₁ p₂ m₀₁ m₂₀ c _ _ hNC rfl (set_swap12 m₂₀ p₀ c) rfl
          (by dsimp [m₂₀]; module) hc_eq
      have h12 : convexHull ℝ ({m₀₁, p₁, c} : Set R3) ∩ convexHull ℝ ({p₁, m₁₂, c} : Set R3) ⊆
          convexHull ℝ (({m₀₁, p₁, c} : Set R3) ∩ {p₁, m₁₂, c}) :=
        hT2 p₁ p₀ p₂ m₀₁ m₁₂ c _ _ hNC_102 (set_swap12 m₀₁ p₁ c) rfl
          (by dsimp [m₀₁]; module) rfl (by rw [hc_eq]; module)
      have h13 : convexHull ℝ ({m₀₁, p₁, c} : Set R3) ∩ convexHull ℝ ({m₁₂, p₂, c} : Set R3) ⊆
          convexHull ℝ (({m₀₁, p₁, c} : Set R3) ∩ {m₁₂, p₂, c}) :=
        hSymm (τ₁ := (m₀₁, p₁, c)) (τ₂ := (m₁₂, p₂, c))
          (hT3 p₂ p₁ p₀ m₁₂ m₀₁ c _ _ hNC_210 (set_swap12 m₁₂ p₂ c) (set_swap12 m₀₁ p₁ c)
            (by dsimp [m₁₂]; module) (by dsimp [m₀₁]; module) (by rw [hc_eq]; module))
      have h14 : convexHull ℝ ({m₀₁, p₁, c} : Set R3) ∩ convexHull ℝ ({p₂, m₂₀, c} : Set R3) ⊆
          convexHull ℝ (({m₀₁, p₁, c} : Set R3) ∩ {p₂, m₂₀, c}) :=
        hT4 p₁ p₀ p₂ m₀₁ m₂₀ c _ _ hNC_102 (set_swap12 m₀₁ p₁ c) rfl
          (by dsimp [m₀₁]; module) rfl (by rw [hc_eq]; module)
      have h15 : convexHull ℝ ({m₀₁, p₁, c} : Set R3) ∩ convexHull ℝ ({m₂₀, p₀, c} : Set R3) ⊆
          convexHull ℝ (({m₀₁, p₁, c} : Set R3) ∩ {m₂₀, p₀, c}) :=
        hT3 p₁ p₀ p₂ m₀₁ m₂₀ c _ _ hNC_102 (set_swap12 m₀₁ p₁ c) (set_swap12 m₂₀ p₀ c)
          (by dsimp [m₀₁]; module) (by dsimp [m₂₀]; module) (by rw [hc_eq]; module)
      have h23 : convexHull ℝ ({p₁, m₁₂, c} : Set R3) ∩ convexHull ℝ ({m₁₂, p₂, c} : Set R3) ⊆
          convexHull ℝ (({p₁, m₁₂, c} : Set R3) ∩ {m₁₂, p₂, c}) :=
        hT1 p₁ p₂ p₀ m₁₂ c _ _ hNC_120 rfl (set_swap12 m₁₂ p₂ c) rfl (by rw [hc_eq]; module)
      have h24 : convexHull ℝ ({p₁, m₁₂, c} : Set R3) ∩ convexHull ℝ ({p₂, m₂₀, c} : Set R3) ⊆
          convexHull ℝ (({p₁, m₁₂, c} : Set R3) ∩ {p₂, m₂₀, c}) :=
        hT3 p₁ p₂ p₀ m₁₂ m₂₀ c _ _ hNC_120 rfl rfl rfl rfl (by rw [hc_eq]; module)
      have h25 : convexHull ℝ ({p₁, m₁₂, c} : Set R3) ∩ convexHull ℝ ({m₂₀, p₀, c} : Set R3) ⊆
          convexHull ℝ (({p₁, m₁₂, c} : Set R3) ∩ {m₂₀, p₀, c}) :=
        hT4 p₁ p₂ p₀ m₁₂ m₂₀ c _ _ hNC_120 rfl (set_swap12 m₂₀ p₀ c) rfl
          (by dsimp [m₂₀]; module) (by rw [hc_eq]; module)
      have h34 : convexHull ℝ ({m₁₂, p₂, c} : Set R3) ∩ convexHull ℝ ({p₂, m₂₀, c} : Set R3) ⊆
          convexHull ℝ (({m₁₂, p₂, c} : Set R3) ∩ {p₂, m₂₀, c}) :=
        hT2 p₂ p₁ p₀ m₁₂ m₂₀ c _ _ hNC_210 (set_swap12 m₁₂ p₂ c) rfl
          (by dsimp [m₁₂]; module) rfl (by rw [hc_eq]; module)
      have h35 : convexHull ℝ ({m₁₂, p₂, c} : Set R3) ∩ convexHull ℝ ({m₂₀, p₀, c} : Set R3) ⊆
          convexHull ℝ (({m₁₂, p₂, c} : Set R3) ∩ {m₂₀, p₀, c}) :=
        hSymm (τ₁ := (m₁₂, p₂, c)) (τ₂ := (m₂₀, p₀, c))
          (hT3 p₀ p₂ p₁ m₂₀ m₁₂ c _ _ hNC_021 (set_swap12 m₂₀ p₀ c) (set_swap12 m₁₂ p₂ c)
            (by dsimp [m₂₀]; module) (by dsimp [m₁₂]; module) (by rw [hc_eq]; module))
      have h45 : convexHull ℝ ({p₂, m₂₀, c} : Set R3) ∩ convexHull ℝ ({m₂₀, p₀, c} : Set R3) ⊆
          convexHull ℝ (({p₂, m₂₀, c} : Set R3) ∩ {m₂₀, p₀, c}) :=
        hT1 p₂ p₀ p₁ m₂₀ c _ _ hNC_201 rfl (set_swap12 m₂₀ p₀ c) rfl (by rw [hc_eq]; module)
      intro τ₁ hτ₁ τ₂ hτ₂
      refine Set.Subset.antisymm ?_
        (Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right))
      simp only [sreBarySubdivTri, List.mem_cons, List.not_mem_nil, or_false] at hτ₁ hτ₂
      rcases hτ₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hτ₂ with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
      · exact h01
      · exact h02
      · exact h03
      · exact h04
      · exact h05
      · exact hSymm h01
      · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
      · exact h12
      · exact h13
      · exact h14
      · exact h15
      · exact hSymm h02
      · exact hSymm h12
      · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
      · exact h23
      · exact h24
      · exact h25
      · exact hSymm h03
      · exact hSymm h13
      · exact hSymm h23
      · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
      · exact h34
      · exact h35
      · exact hSymm h04
      · exact hSymm h14
      · exact hSymm h24
      · exact hSymm h34
      · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
      · exact h45
      · exact hSymm h05
      · exact hSymm h15
      · exact hSymm h25
      · exact hSymm h35
      · exact hSymm h45
      · rw [Set.inter_self, Set.inter_self]; exact Set.Subset.rfl
    · 
      have hSubDichot : ∀ {q₀ q₁ : R3},
          q₀ ∈ annTriSet (p₀, p₁, p₂) → q₁ ∈ annTriSet (p₀, p₁, p₂) →
          ∀ y ∈ annTriSet (q₀, q₁, c),
          (∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            y = w₀ • p₀ + w₁ • p₁ + w₂ • p₂) ∨
          y ∈ segment ℝ q₀ q₁ := by
        intro q₀ q₁ hq₀ hq₁ y hy
        obtain ⟨β₀, β₁, γ, hβ₀, hβ₁, hγ, hsum, rfl⟩ := (hTriBary q₀ q₁ c y).mp hy
        rcases eq_or_lt_of_le hγ with rfl | hγ_pos
        · right
          rw [segment_eq_image₂]
          exact ⟨(β₀, β₁), ⟨hβ₀, hβ₁, by linarith⟩, by simp⟩
        · left
          obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, husum, hq₀_eq⟩ := (hTriBary p₀ p₁ p₂ q₀).mp hq₀
          obtain ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvsum, hq₁_eq⟩ := (hTriBary p₀ p₁ p₂ q₁).mp hq₁
          refine ⟨β₀ * u₀ + β₁ * v₀ + γ / 3,
                  β₀ * u₁ + β₁ * v₁ + γ / 3,
                  β₀ * u₂ + β₁ * v₂ + γ / 3,
                  by nlinarith, by nlinarith, by nlinarith,
                  by linear_combination β₀ * husum + β₁ * hvsum + hsum,
                  by rw [hq₀_eq, hq₁_eq, hc_eq]; module⟩
      intro τ hτ
      simp only [sreBarySubdivTri, List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨(p₀, p₁), by simp, p₀, Or.inl ⟨rfl, rfl⟩,
          fun y hy => hSubDichot hp₀_in hm₀₁_in y hy⟩
      · refine ⟨(p₀, p₁), by simp, p₁, Or.inr ⟨rfl, rfl⟩, fun y hy => ?_⟩
        rcases hSubDichot hm₀₁_in hp₁_in y hy with hInt | hSeg
        · exact Or.inl hInt
        · exact Or.inr (by rwa [segment_symm])
      · refine ⟨(p₁, p₂), by simp, p₁, Or.inl ⟨rfl, rfl⟩,
          fun y hy => hSubDichot hp₁_in hm₁₂_in y hy⟩
      · refine ⟨(p₁, p₂), by simp, p₂, Or.inr ⟨rfl, rfl⟩, fun y hy => ?_⟩
        rcases hSubDichot hm₁₂_in hp₂_in y hy with hInt | hSeg
        · exact Or.inl hInt
        · exact Or.inr (by rwa [segment_symm])
      · refine ⟨(p₂, p₀), by simp, p₂, Or.inl ⟨rfl, rfl⟩,
          fun y hy => hSubDichot hp₂_in hm₂₀_in y hy⟩
      · refine ⟨(p₂, p₀), by simp, p₀, Or.inr ⟨rfl, rfl⟩, fun y hy => ?_⟩
        rcases hSubDichot hm₂₀_in hp₀_in y hy with hInt | hSeg
        · exact Or.inl hInt
        · exact Or.inr (by rwa [segment_symm])

  
  
  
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

  have hVertMemK : ∀ {t : AnnTri3}, t ∈ K → ∀ {z : R3}, z ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
      z ∈ annSurfVerts K := by
    intro t ht z hz
    dsimp only [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    refine ⟨t, ht, ?_⟩
    rcases hz with rfl | rfl | rfl <;> simp

  have hParentDirDisj : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ K → t₂ ∈ K → t₁ ≠ t₂ →
      ∀ {e : R3 × R3}, e ∈ [(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)] →
      e ∉ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] := by
    intro t₁ t₂ ht₁ ht₂ hne e he₁ he₂
    let f : AnnTri3 → List (R3 × R3) := fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]
    have hPair : K.Pairwise (Function.onFun List.Disjoint f) :=
      (List.nodup_flatMap.mp hDirNodupK).2
    have _ : Std.Symm (Function.onFun List.Disjoint f) := ⟨fun _ _ hd => hd.symm⟩
    exact List.disjoint_left.mp (hPair.forall ht₁ ht₂ hne) he₁ he₂

  have hNoPillows : ∀ {t₁ t₂ : AnnTri3}, t₁ ∈ K → t₂ ∈ K →
      ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) = {t₂.1, t₂.2.1, t₂.2.2} → t₁ = t₂ := by
    rintro ⟨a, b₀, c⟩ ⟨d, e, g⟩ ht₁ ht₂ hSetEq
    by_contra hne
    obtain ⟨⟨hab, hbc, hca⟩, _⟩ := hBaryUniq (hNC_K (a, b₀, c) ht₁)
    obtain ⟨⟨hde, heg, hgd⟩, _⟩ := hBaryUniq (hNC_K (d, e, g) ht₂)
    have hd_mem : d ∈ ({a, b₀, c} : Set R3) := by rw [hSetEq]; simp
    have he_mem : e ∈ ({a, b₀, c} : Set R3) := by rw [hSetEq]; simp
    have hg_mem : g ∈ ({a, b₀, c} : Set R3) := by rw [hSetEq]; simp
    have hOddContra : ((d = a ∧ e = c ∧ g = b₀) ∨ (d = c ∧ e = b₀ ∧ g = a) ∨
        (d = b₀ ∧ e = a ∧ g = c)) → False := by
      intro hOdd
      have ha_vert : a ∈ annSurfVerts K := hVertMemK ht₁ (by simp)
      have hbc_arr : (b₀, c) ∈ annLinkArrows K a := by
        unfold annLinkArrows
        rw [List.mem_filterMap]
        refine ⟨(a, b₀, c), ht₁, ?_⟩
        rw [dec_true rfl]
        simp only [↓reduceIte]
      have hcb_arr : (c, b₀) ∈ annLinkArrows K a := by
        unfold annLinkArrows
        rw [List.mem_filterMap]
        refine ⟨(d, e, g), ht₂, ?_⟩
        rcases hOdd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rw [dec_true rfl]; simp only [↓reduceIte]
        · rw [dec_false hca.symm, dec_false hab, dec_true rfl]
          simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [dec_false hab, dec_true rfl]
          simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨us, hus_nodup, _, hFan⟩ := hFansK a ha_vert
      rcases hFan with ⟨hk3, hPerm⟩ | ⟨hk2, hPerm⟩
      · have hbc_in := hPerm.mem_iff.mp hbc_arr
        have hcb_in := hPerm.mem_iff.mp hcb_arr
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
      · have hbc_in := hPerm.mem_iff.mp hbc_arr
        have hcb_in := hPerm.mem_iff.mp hcb_arr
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

  have hSubThreeEq : ∀ {a b₀ c p q r : R3},
      a ≠ b₀ → b₀ ≠ c → c ≠ a →
      a ∈ ({p, q, r} : Set R3) → b₀ ∈ ({p, q, r} : Set R3) → c ∈ ({p, q, r} : Set R3) →
      ({a, b₀, c} : Set R3) = {p, q, r} := by
    intro a b₀ c p q r hab hbc hca ha hb hc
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

  
  have hIntRig : ∀ {t₁ : AnnTri3}, t₁ ∈ K → ∀ (w₀ w₁ w₂ : ℝ),
      0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
      let z := w₀ • t₁.1 + w₁ • t₁.2.1 + w₂ • t₁.2.2
      (∀ {t₂ : AnnTri3}, t₂ ∈ K → z ∈ annTriSet t₂ → t₁ = t₂) ∧
      (∀ {t₂ : AnnTri3}, t₂ ∈ K → ∀ {u v : R3},
        u ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
        v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
        z ∉ segment ℝ u v) := by
    rintro ⟨p₀, p₁, p₂⟩ ht₁ w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum
    dsimp only
    set z : R3 := w₀ • p₀ + w₁ • p₁ + w₂ • p₂
    have hz_in1 : z ∈ annTriSet (p₀, p₁, p₂) :=
      (hTriBary p₀ p₁ p₂ z).mpr ⟨w₀, w₁, w₂, hw₀.le, hw₁.le, hw₂.le, hwsum, rfl⟩
    obtain ⟨⟨hp01, hp12, hp20⟩, hUniq1⟩ := hBaryUniq (hNC_K (p₀, p₁, p₂) ht₁)
    have hUniqTri : ∀ {t₂ : AnnTri3}, t₂ ∈ K → z ∈ annTriSet t₂ → (p₀, p₁, p₂) = t₂ := by
      intro t₂ ht₂ hz_in2
      let J := ({p₀, p₁, p₂} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}
      have hzJ : z ∈ convexHull ℝ J := by
        rw [← hInterK (p₀, p₁, p₂) ht₁ t₂ ht₂]
        exact ⟨hz_in1, hz_in2⟩
      rw [hHullSubTri J Set.inter_subset_left] at hzJ
      obtain ⟨v₀, v₁, v₂, _, _, _, hvsum, hv0J, hv1J, hv2J, hz_v⟩ := hzJ
      obtain ⟨he0, he1, he2⟩ := hUniq1 w₀ w₁ w₂ v₀ v₁ v₂ hwsum hvsum hz_v
      have hp0J : p₀ ∈ J := by by_contra hn; linarith [hv0J hn]
      have hp1J : p₁ ∈ J := by by_contra hn; linarith [hv1J hn]
      have hp2J : p₂ ∈ J := by by_contra hn; linarith [hv2J hn]
      exact hNoPillows ht₁ ht₂ (hSubThreeEq hp01 hp12 hp20 hp0J.2 hp1J.2 hp2J.2)
    refine ⟨hUniqTri, ?_⟩
    intro t₂ ht₂ u v hu hv hz_seg
    have hz_in2 : z ∈ annTriSet t₂ :=
      (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv) hz_seg
    have ht_eq := hUniqTri ht₂ hz_in2
    subst ht_eq
    have hz_hull : z ∈ convexHull ℝ ({u, v} : Set R3) := by
      rwa [convexHull_pair]
    have huv_sub : ({u, v} : Set R3) ⊆ {p₀, p₁, p₂} := by
      rintro x (rfl | rfl); exacts [hu, hv]
    rw [hHullSubTri ({u, v} : Set R3) huv_sub] at hz_hull
    obtain ⟨v₀, v₁, v₂, _, _, _, hvsum, hv0, hv1, hv2, hz_v⟩ := hz_hull
    obtain ⟨he0, he1, he2⟩ := hUniq1 w₀ w₁ w₂ v₀ v₁ v₂ hwsum hvsum hz_v
    have hp0_uv : p₀ ∈ ({u, v} : Set R3) := by by_contra hn; linarith [hv0 hn]
    have hp1_uv : p₁ ∈ ({u, v} : Set R3) := by by_contra hn; linarith [hv1 hn]
    have hp2_uv : p₂ ∈ ({u, v} : Set R3) := by by_contra hn; linarith [hv2 hn]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp0_uv hp1_uv hp2_uv
    rcases hp0_uv with h0 | h0 <;> rcases hp1_uv with h1 | h1 <;> rcases hp2_uv with h2 | h2
    all_goals
      first
      | exact hp01 (h0.trans h1.symm)
      | exact hp12 (h1.trans h2.symm)
      | exact hp20 (h2.trans h0.symm)

  
  have hEdgeRig : ∀ {t₁ : AnnTri3}, t₁ ∈ K →
      ∀ {u₁ v₁ : R3},
      u₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      v₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      u₁ ≠ v₁ →
      (∀ x ∈ openSegment ℝ u₁ v₁, x ∉ annSurfVerts K) ∧
      (∀ {t₂ : AnnTri3}, t₂ ∈ K →
        ∀ {u₂ v₂ : R3},
        u₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
        v₂ ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
        u₂ ≠ v₂ →
        ∀ x ∈ openSegment ℝ u₁ v₁, x ∈ openSegment ℝ u₂ v₂ →
        ({u₁, v₁} : Set R3) = {u₂, v₂}) := by
    classical
    have hInd : ∀ {p₀ p₁ p₂ u : R3} (r : ℝ),
        p₀ ≠ p₁ → p₁ ≠ p₂ → p₂ ≠ p₀ →
        u ∈ ({p₀, p₁, p₂} : Set R3) →
        let d₀ := if u = p₀ then r else 0
        let d₁ := if u = p₁ then r else 0
        let d₂ := if u = p₂ then r else 0
        d₀ + d₁ + d₂ = r ∧ d₀ • p₀ + d₁ • p₁ + d₂ • p₂ = r • u := by
      intro p₀ p₁ p₂ u r hp01 hp12 hp20 hu
      dsimp only
      rcases hu with rfl | rfl | rfl
      · simp [hp01, hp20.symm]
      · simp [hp01.symm, hp12]
      · simp [hp20, hp12.symm]
    have hOpenInTri : ∀ {t₁ t' : AnnTri3}, t₁ ∈ K → t' ∈ K →
        ∀ {u₁ v₁ x : R3},
        u₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
        v₁ ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
        u₁ ≠ v₁ →
        x ∈ openSegment ℝ u₁ v₁ →
        x ∈ annTriSet t' →
        u₁ ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) ∧
        v₁ ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
      rintro ⟨p₀, p₁, p₂⟩ t' ht₁ ht' u₁ v₁ x hu₁ hv₁ huv₁ hx_open hx_t'
      obtain ⟨⟨hp01, hp12, hp20⟩, hUniq1⟩ := hBaryUniq (hNC_K (p₀, p₁, p₂) ht₁)
      have hx_t₁ : x ∈ annTriSet (p₀, p₁, p₂) :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ hu₁) (subset_convexHull ℝ _ hv₁)
          (openSegment_subset_segment ℝ u₁ v₁ hx_open)
      let J := ({p₀, p₁, p₂} : Set R3) ∩ {t'.1, t'.2.1, t'.2.2}
      have hxJ : x ∈ convexHull ℝ J := by
        rw [← hInterK (p₀, p₁, p₂) ht₁ t' ht']
        exact ⟨hx_t₁, hx_t'⟩
      rw [hHullSubTri J Set.inter_subset_left] at hxJ
      obtain ⟨w₀, w₁, w₂, _, _, _, hwsum, hw0J, hw1J, hw2J, hx_w⟩ := hxJ
      rw [hOpenSegBary] at hx_open
      obtain ⟨a, c, ha, hc, hac, hx_eq⟩ := hx_open
      obtain ⟨hsum_u, hcomb_u⟩ := hInd a hp01 hp12 hp20 hu₁
      obtain ⟨hsum_v, hcomb_v⟩ := hInd c hp01 hp12 hp20 hv₁
      let du₀ := if u₁ = p₀ then a else 0
      let du₁ := if u₁ = p₁ then a else 0
      let du₂ := if u₁ = p₂ then a else 0
      let dv₀ := if v₁ = p₀ then c else 0
      let dv₁ := if v₁ = p₁ then c else 0
      let dv₂ := if v₁ = p₂ then c else 0
      have hdv_nonneg : 0 ≤ dv₀ ∧ 0 ≤ dv₁ ∧ 0 ≤ dv₂ := by
        dsimp [dv₀, dv₁, dv₂]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> linarith
      have hdu_nonneg : 0 ≤ du₀ ∧ 0 ≤ du₁ ∧ 0 ≤ du₂ := by
        dsimp [du₀, du₁, du₂]; refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> linarith
      have hEq_w : (du₀ + dv₀) • p₀ + (du₁ + dv₁) • p₁ + (du₂ + dv₂) • p₂ =
          w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
        calc (du₀ + dv₀) • p₀ + (du₁ + dv₁) • p₁ + (du₂ + dv₂) • p₂
            = (du₀ • p₀ + du₁ • p₁ + du₂ • p₂) + (dv₀ • p₀ + dv₁ • p₁ + dv₂ • p₂) := by module
          _ = a • u₁ + c • v₁ := by rw [hcomb_u, hcomb_v]
          _ = x := hx_eq.symm
          _ = w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := hx_w
      obtain ⟨he0, he1, he2⟩ := hUniq1 _ _ _ w₀ w₁ w₂
        (by linear_combination hsum_u + hsum_v + hac) hwsum hEq_w
      constructor
      · rcases hu₁ with rfl | rfl | rfl
        · have hpJ : u₁ ∈ J := by
            by_contra hn; have := hw0J hn; dsimp [du₀] at he0; simp at he0; linarith [hdv_nonneg.1]
          exact hpJ.2
        · have hpJ : u₁ ∈ J := by
            by_contra hn; have := hw1J hn; dsimp [du₁] at he1; simp at he1; linarith [hdv_nonneg.2.1]
          exact hpJ.2
        · have hpJ : u₁ ∈ J := by
            by_contra hn; have := hw2J hn; dsimp [du₂] at he2; simp at he2; linarith [hdv_nonneg.2.2]
          exact hpJ.2
      · rcases hv₁ with rfl | rfl | rfl
        · have hpJ : v₁ ∈ J := by
            by_contra hn; have := hw0J hn; dsimp [dv₀] at he0; simp at he0; linarith [hdu_nonneg.1]
          exact hpJ.2
        · have hpJ : v₁ ∈ J := by
            by_contra hn; have := hw1J hn; dsimp [dv₁] at he1; simp at he1; linarith [hdu_nonneg.2.1]
          exact hpJ.2
        · have hpJ : v₁ ∈ J := by
            by_contra hn; have := hw2J hn; dsimp [dv₂] at he2; simp at he2; linarith [hdu_nonneg.2.2]
          exact hpJ.2
    intro t₁ ht₁ u₁ v₁ hu₁ hv₁ huv₁
    refine ⟨?_, ?_⟩
    · intro x hx_open hx_vert
      dsimp only [annSurfVerts] at hx_vert
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hx_vert
      rcases hx_vert with ⟨⟨p₀, p₁, p₂⟩, ht', hx_mem⟩
      have hx_set : x ∈ ({p₀, p₁, p₂} : Set R3) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_mem
        rcases hx_mem with rfl | rfl | rfl <;> simp
      have hx_tri : x ∈ annTriSet (p₀, p₁, p₂) := subset_convexHull ℝ _ hx_set
      obtain ⟨hu₁', hv₁'⟩ := hOpenInTri ht₁ ht' hu₁ hv₁ huv₁ hx_open hx_tri
      obtain ⟨⟨hp01, hp12, hp20⟩, hUniq'⟩ := hBaryUniq (hNC_K (p₀, p₁, p₂) ht')
      dsimp only at hu₁' hv₁' hp01 hp12 hp20 hUniq'
      rw [hOpenSegBary] at hx_open
      obtain ⟨a, c, ha, hc, hac, hx_eq⟩ := hx_open
      obtain ⟨hsum_u, hcomb_u⟩ := hInd a hp01 hp12 hp20 hu₁'
      obtain ⟨hsum_v, hcomb_v⟩ := hInd c hp01 hp12 hp20 hv₁'
      obtain ⟨hsum_x, hcomb_x⟩ := hInd 1 hp01 hp12 hp20 hx_set
      have hEq_x :
          ((if u₁ = p₀ then a else 0) + (if v₁ = p₀ then c else 0)) • p₀ +
          ((if u₁ = p₁ then a else 0) + (if v₁ = p₁ then c else 0)) • p₁ +
          ((if u₁ = p₂ then a else 0) + (if v₁ = p₂ then c else 0)) • p₂ =
          (if x = p₀ then (1 : ℝ) else 0) • p₀ +
          (if x = p₁ then (1 : ℝ) else 0) • p₁ +
          (if x = p₂ then (1 : ℝ) else 0) • p₂ := by
        calc _ = ((if u₁ = p₀ then a else 0) • p₀ + (if u₁ = p₁ then a else 0) • p₁ +
                  (if u₁ = p₂ then a else 0) • p₂) +
                 ((if v₁ = p₀ then c else 0) • p₀ + (if v₁ = p₁ then c else 0) • p₁ +
                  (if v₁ = p₂ then c else 0) • p₂) := by module
          _ = a • u₁ + c • v₁ := by rw [hcomb_u, hcomb_v]
          _ = (1 : ℝ) • x := by rw [← hx_eq, one_smul]
          _ = _ := hcomb_x.symm
      obtain ⟨he0, he1, he2⟩ := hUniq' _ _ _ _ _ _
        (by linear_combination hsum_u + hsum_v + hac) hsum_x hEq_x
      by_cases hux : u₁ = x
      · have hvx : v₁ ≠ x := fun h => huv₁ (hux.trans h.symm)
        rcases hv₁' with rfl | rfl | rfl
        · simp [hvx.symm] at he0
          have : 0 ≤ (if u₁ = v₁ then a else 0) := by split_ifs <;> linarith
          linarith
        · simp [hvx.symm] at he1
          have : 0 ≤ (if u₁ = v₁ then a else 0) := by split_ifs <;> linarith
          linarith
        · simp [hvx.symm] at he2
          have : 0 ≤ (if u₁ = v₁ then a else 0) := by split_ifs <;> linarith
          linarith
      · rcases hu₁' with rfl | rfl | rfl
        · simp [Ne.symm hux] at he0
          have : 0 ≤ (if v₁ = u₁ then c else 0) := by split_ifs <;> linarith
          linarith
        · simp [Ne.symm hux] at he1
          have : 0 ≤ (if v₁ = u₁ then c else 0) := by split_ifs <;> linarith
          linarith
        · simp [Ne.symm hux] at he2
          have : 0 ≤ (if v₁ = u₁ then c else 0) := by split_ifs <;> linarith
          linarith
    · rintro ⟨p₀, p₁, p₂⟩ ht₂ u₂ v₂ hu₂ hv₂ huv₂ x hx_open₁ hx_open₂
      have hx_tri₂ : x ∈ annTriSet (p₀, p₁, p₂) :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ hu₂) (subset_convexHull ℝ _ hv₂)
          (openSegment_subset_segment ℝ u₂ v₂ hx_open₂)
      obtain ⟨hu₁', hv₁'⟩ := hOpenInTri ht₁ ht₂ hu₁ hv₁ huv₁ hx_open₁ hx_tri₂
      obtain ⟨⟨hp01, hp12, hp20⟩, hUniq₂⟩ := hBaryUniq (hNC_K (p₀, p₁, p₂) ht₂)
      dsimp only at hu₁' hv₁' hu₂ hv₂ hp01 hp12 hp20 hUniq₂
      rw [hOpenSegBary] at hx_open₁ hx_open₂
      obtain ⟨a₁, c₁, ha₁, hc₁, hac₁, hx₁⟩ := hx_open₁
      obtain ⟨a₂, c₂, ha₂, hc₂, hac₂, hx₂⟩ := hx_open₂
      obtain ⟨hsum_u1, hcomb_u1⟩ := hInd a₁ hp01 hp12 hp20 hu₁'
      obtain ⟨hsum_v1, hcomb_v1⟩ := hInd c₁ hp01 hp12 hp20 hv₁'
      obtain ⟨hsum_u2, hcomb_u2⟩ := hInd a₂ hp01 hp12 hp20 hu₂
      obtain ⟨hsum_v2, hcomb_v2⟩ := hInd c₂ hp01 hp12 hp20 hv₂
      have hEq_12 :
          ((if u₁ = p₀ then a₁ else 0) + (if v₁ = p₀ then c₁ else 0)) • p₀ +
          ((if u₁ = p₁ then a₁ else 0) + (if v₁ = p₁ then c₁ else 0)) • p₁ +
          ((if u₁ = p₂ then a₁ else 0) + (if v₁ = p₂ then c₁ else 0)) • p₂ =
          ((if u₂ = p₀ then a₂ else 0) + (if v₂ = p₀ then c₂ else 0)) • p₀ +
          ((if u₂ = p₁ then a₂ else 0) + (if v₂ = p₁ then c₂ else 0)) • p₁ +
          ((if u₂ = p₂ then a₂ else 0) + (if v₂ = p₂ then c₂ else 0)) • p₂ := by
        calc _ = ((if u₁ = p₀ then a₁ else 0) • p₀ + (if u₁ = p₁ then a₁ else 0) • p₁ +
                  (if u₁ = p₂ then a₁ else 0) • p₂) +
                 ((if v₁ = p₀ then c₁ else 0) • p₀ + (if v₁ = p₁ then c₁ else 0) • p₁ +
                  (if v₁ = p₂ then c₁ else 0) • p₂) := by module
          _ = a₁ • u₁ + c₁ • v₁ := by rw [hcomb_u1, hcomb_v1]
          _ = x := hx₁.symm
          _ = a₂ • u₂ + c₂ • v₂ := hx₂
          _ = ((if u₂ = p₀ then a₂ else 0) • p₀ + (if u₂ = p₁ then a₂ else 0) • p₁ +
               (if u₂ = p₂ then a₂ else 0) • p₂) +
              ((if v₂ = p₀ then c₂ else 0) • p₀ + (if v₂ = p₁ then c₂ else 0) • p₁ +
               (if v₂ = p₂ then c₂ else 0) • p₂) := by rw [hcomb_u2, hcomb_v2]
          _ = _ := by module
      obtain ⟨he0, he1, he2⟩ := hUniq₂ _ _ _ _ _ _
        (by linear_combination hsum_u1 + hsum_v1 + hac₁)
        (by linear_combination hsum_u2 + hsum_v2 + hac₂) hEq_12
      have hPosIff : ∀ (u v q : R3) (a c : ℝ), 0 < a → 0 < c →
          (0 < (if u = q then a else 0) + (if v = q then c else 0) ↔
            q ∈ ({u, v} : Set R3)) := by
        intro u v q a c ha hc
        constructor
        · intro hpos
          by_cases h1 : u = q
          · simp [h1]
          · by_cases h2 : v = q
            · simp [h2]
            · simp only [h1, h2, ↓reduceIte] at hpos
              linarith
        · intro hmem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with hq | hq
          · have h1 : u = q := hq.symm
            simp only [h1, ↓reduceIte]
            have : 0 ≤ (if v = q then c else 0) := by split_ifs <;> linarith
            linarith
          · have h2 : v = q := hq.symm
            simp only [h2, ↓reduceIte]
            have : 0 ≤ (if u = q then a else 0) := by split_ifs <;> linarith
            linarith
      have hMemIff : ∀ q ∈ ({p₀, p₁, p₂} : Set R3),
          q ∈ ({u₁, v₁} : Set R3) ↔ q ∈ ({u₂, v₂} : Set R3) := by
        rintro q (rfl | rfl | rfl)
        · rw [← hPosIff u₁ v₁ q a₁ c₁ ha₁ hc₁, ← hPosIff u₂ v₂ q a₂ c₂ ha₂ hc₂, he0]
        · rw [← hPosIff u₁ v₁ q a₁ c₁ ha₁ hc₁, ← hPosIff u₂ v₂ q a₂ c₂ ha₂ hc₂, he1]
        · rw [← hPosIff u₁ v₁ q a₁ c₁ ha₁ hc₁, ← hPosIff u₂ v₂ q a₂ c₂ ha₂ hc₂, he2]
      ext q
      constructor
      · intro hq
        have hqP : q ∈ ({p₀, p₁, p₂} : Set R3) := by
          rcases hq with rfl | rfl; exacts [hu₁', hv₁']
        exact (hMemIff q hqP).mp hq
      · intro hq
        have hqP : q ∈ ({p₀, p₁, p₂} : Set R3) := by
          rcases hq with rfl | rfl; exacts [hu₂, hv₂]
        exact (hMemIff q hqP).mpr hq

  
  
  
  have hMidOpen : ∀ u v : R3, (1 / 2 : ℝ) • (u + v) ∈ openSegment ℝ u v := by
    intro u v
    rw [hOpenSegBary]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩

  have hMidSeg : ∀ u v : R3, (1 / 2 : ℝ) • (u + v) ∈ segment ℝ u v :=
    fun u v => openSegment_subset_segment ℝ u v (hMidOpen u v)

  have hMidCancel : ∀ {p q p₂ q₂ : R3},
      (1 / 2 : ℝ) • (p + q) = (1 / 2 : ℝ) • (p₂ + q₂) →
      (p = p₂ → q = q₂) ∧ (q = q₂ → p = p₂) := by
    intro p q p₂ q₂ hm
    have hsum : p + q = p₂ + q₂ :=
      smul_right_injective R3 (by norm_num : (1 / 2 : ℝ) ≠ 0) hm
    exact ⟨fun hp => add_left_cancel (by rwa [hp] at hsum),
           fun hq => add_right_cancel (by rwa [hq] at hsum)⟩

  have hPairEqCases : ∀ {p q u v : R3}, p ≠ q →
      ({p, q} : Set R3) = {u, v} → (p = u ∧ q = v) ∨ (p = v ∧ q = u) := by
    intro p q u v hpq hSet
    have hp : p ∈ ({u, v} : Set R3) := by rw [← hSet]; simp
    have hq : q ∈ ({u, v} : Set R3) := by rw [← hSet]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hpq

  have hPairMidEq : ∀ {p q u v : R3}, p ≠ q →
      ({p, q} : Set R3) = {u, v} →
      (1 / 2 : ℝ) • (p + q) = (1 / 2 : ℝ) • (u + v) := by
    intro p q u v hpq hSet
    rcases hPairEqCases hpq hSet with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [add_comm]

  have hHalfSegClass : ∀ {p q a y : R3},
      a ∈ ({p, q} : Set R3) →
      y ∈ segment ℝ a ((1 / 2 : ℝ) • (p + q)) →
      y = a ∨ y ∈ openSegment ℝ p q := by
    intro p q a y ha hy
    rw [segment_eq_image] at hy
    rcases hy with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
    · left; simp
    · right
      rw [hOpenSegBary]
      rcases ha with rfl | rfl
      · exact ⟨1 - θ / 2, θ / 2, by linarith, by linarith, by linarith, by module⟩
      · exact ⟨θ / 2, 1 - θ / 2, by linarith, by linarith, by linarith, by module⟩

  have hOppHalf : ∀ {p q y : R3}, p ≠ q →
      y ∈ segment ℝ p ((1 / 2 : ℝ) • (p + q)) →
      y ∈ segment ℝ q ((1 / 2 : ℝ) • (p + q)) →
      y = (1 / 2 : ℝ) • (p + q) := by
    intro p q y hpq hy₁ hy₂
    rw [segment_eq_image] at hy₁ hy₂
    rcases hy₁ with ⟨θ₁, ⟨hθ₁0, hθ₁1⟩, hy₁_eq⟩
    rcases hy₂ with ⟨θ₂, ⟨hθ₂0, hθ₂1⟩, hy₂_eq⟩
    dsimp only at hy₁_eq hy₂_eq
    have hdiff : (1 - (θ₁ + θ₂) / 2) • (p - q) = 0 := by
      calc (1 - (θ₁ + θ₂) / 2) • (p - q)
          = ((1 - θ₁) • p + θ₁ • ((1 / 2 : ℝ) • (p + q))) -
            ((1 - θ₂) • q + θ₂ • ((1 / 2 : ℝ) • (p + q))) := by module
        _ = y - y := by rw [hy₁_eq, hy₂_eq]
        _ = 0 := sub_self y
    have hcoeff : 1 - (θ₁ + θ₂) / 2 = 0 :=
      (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hpq)
    have hθ₁_one : θ₁ = 1 := by linarith
    rw [← hy₁_eq, hθ₁_one]
    simp

  have hHalfSegInter : ∀ {p q p₂ q₂ a₁ a₂ : R3},
      p ≠ q → p₂ ≠ q₂ →
      (∀ x ∈ openSegment ℝ p q, x ≠ p₂ ∧ x ≠ q₂) →
      (∀ x ∈ openSegment ℝ p₂ q₂, x ≠ p ∧ x ≠ q) →
      (∀ x ∈ openSegment ℝ p q, x ∈ openSegment ℝ p₂ q₂ → ({p, q} : Set R3) = {p₂, q₂}) →
      a₁ ∈ ({p, q} : Set R3) →
      a₂ ∈ ({p₂, q₂} : Set R3) →
      let m := (1 / 2 : ℝ) • (p + q)
      let m₂ := (1 / 2 : ℝ) • (p₂ + q₂)
      segment ℝ a₁ m ∩ segment ℝ a₂ m₂ =
        convexHull ℝ (({a₁, m} : Set R3) ∩ {a₂, m₂}) := by
    intro p q p₂ q₂ a₁ a₂ hpq hpq₂ hSep1 hSep2 hPair ha₁ ha₂
    dsimp only
    set m : R3 := (1 / 2 : ℝ) • (p + q)
    set m₂ : R3 := (1 / 2 : ℝ) • (p₂ + q₂)
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨hy₁, hy₂⟩
      rcases hHalfSegClass ha₁ hy₁ with rfl | hy_op₁ <;>
        rcases hHalfSegClass ha₂ hy₂ with hy_eq₂ | hy_op₂
      · exact subset_convexHull ℝ _ ⟨by simp, by simp [hy_eq₂]⟩
      · exfalso
        rcases ha₁ with rfl | rfl
        · exact (hSep2 _ hy_op₂).1 rfl
        · exact (hSep2 _ hy_op₂).2 rfl
      · exfalso
        subst hy_eq₂
        rcases ha₂ with rfl | rfl
        · exact (hSep1 _ hy_op₁).1 rfl
        · exact (hSep1 _ hy_op₁).2 rfl
      · have hSetEq : ({p, q} : Set R3) = {p₂, q₂} := hPair y hy_op₁ hy_op₂
        have hm_eq : m = m₂ := hPairMidEq hpq hSetEq
        have ha₂_pq : a₂ ∈ ({p, q} : Set R3) := by rwa [hSetEq]
        by_cases ha_eq : a₁ = a₂
        · subst ha_eq
          rw [← hm_eq]
          have hSub : ({a₁, m} : Set R3) ⊆ ({a₁, m} : Set R3) ∩ {a₁, m} := by simp
          exact convexHull_mono hSub (by rwa [convexHull_pair])
        · rw [← hm_eq] at hy₂ ⊢
          have hy_m : y = m := by
            rcases ha₁ with rfl | rfl <;> rcases ha₂_pq with rfl | rfl
            · exact absurd rfl ha_eq
            · exact hOppHalf hpq hy₁ hy₂
            · exact hOppHalf hpq hy₂ hy₁
            · exact absurd rfl ha_eq
          rw [hy_m]
          exact subset_convexHull ℝ _ ⟨by simp, by simp⟩
    · refine convexHull_min ?_ ((convex_segment a₁ m).inter (convex_segment a₂ m₂))
      rintro z ⟨hz₁, hz₂⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₁ hz₂
      constructor
      · rcases hz₁ with hz₁ | hz₁ <;> rw [hz₁]
        · exact left_mem_segment ℝ a₁ m
        · exact right_mem_segment ℝ a₁ m
      · rcases hz₂ with hz₂ | hz₂ <;> rw [hz₂]
        · exact left_mem_segment ℝ a₂ m₂
        · exact right_mem_segment ℝ a₂ m₂

  have hHalfSegSeam : ∀ {p q : R3}, p ≠ q →
      ∀ (E₀ : List (R3 × R3)),
      (∀ e ∈ E₀, e.1 ≠ e.2 ∧
        (∀ x ∈ openSegment ℝ p q, x ≠ e.1 ∧ x ≠ e.2) ∧
        (∀ x ∈ openSegment ℝ e.1 e.2, x ≠ p ∧ x ≠ q) ∧
        (∀ x ∈ openSegment ℝ p q, x ∈ openSegment ℝ e.1 e.2 → ({p, q} : Set R3) = {e.1, e.2})) →
      let m := (1 / 2 : ℝ) • (p + q)
      let X₀ : Set R3 := {z : R3 | ∃ e ∈ E₀, z ∈ segment ℝ e.1 e.2}
      let V₀ : Set R3 := {w : R3 | ∃ e ∈ E₀, w = e.1 ∨ w = e.2 ∨ w = (1 / 2 : ℝ) • (e.1 + e.2)}
      (∀ a ∈ ({p, q} : Set R3),
        segment ℝ a m ∩ X₀ = convexHull ℝ (({a, m} : Set R3) ∩ V₀)) ∧
      (m ∈ V₀ → ∃ e ∈ E₀, ({p, q} : Set R3) = {e.1, e.2} ∧ m = (1 / 2 : ℝ) • (e.1 + e.2)) := by
    intro p q hpq E₀ hE₀
    dsimp only
    set m : R3 := (1 / 2 : ℝ) • (p + q)
    let X₀ : Set R3 := {z : R3 | ∃ e ∈ E₀, z ∈ segment ℝ e.1 e.2}
    let V₀ : Set R3 := {w : R3 | ∃ e ∈ E₀, w = e.1 ∨ w = e.2 ∨ w = (1 / 2 : ℝ) • (e.1 + e.2)}
    have hV₀_sub_X₀ : V₀ ⊆ X₀ := by
      rintro w ⟨e, he, rfl | rfl | rfl⟩
      · exact ⟨e, he, left_mem_segment ℝ e.1 e.2⟩
      · exact ⟨e, he, right_mem_segment ℝ e.1 e.2⟩
      · exact ⟨e, he, hMidSeg e.1 e.2⟩
    have hMidExt : m ∈ V₀ →
        ∃ e ∈ E₀, ({p, q} : Set R3) = {e.1, e.2} ∧ m = (1 / 2 : ℝ) • (e.1 + e.2) := by
      rintro ⟨e, he, hm_cases⟩
      obtain ⟨_, hSep1, _, hPair⟩ := hE₀ e he
      have hm_open_pq : m ∈ openSegment ℝ p q := hMidOpen p q
      obtain ⟨hm_ne1, hm_ne2⟩ := hSep1 m hm_open_pq
      rcases hm_cases with hm1 | hm2 | hm_mid
      · exact absurd hm1 hm_ne1
      · exact absurd hm2 hm_ne2
      · have hm_open_e : m ∈ openSegment ℝ e.1 e.2 := by
          rw [hm_mid]; exact hMidOpen e.1 e.2
        exact ⟨e, he, hPair m hm_open_pq hm_open_e, hm_mid⟩
    refine ⟨?_, hMidExt⟩
    intro a ha
    refine Set.Subset.antisymm ?_ ?_
    · rintro z ⟨hz_am, ⟨e, he, hz_e⟩⟩
      obtain ⟨_, hSep1, hSep2, hPair⟩ := hE₀ e he
      rcases hHalfSegClass ha hz_am with rfl | hz_open_pq
      · have ha_end : z = e.1 ∨ z = e.2 := by
          by_contra hnot
          have hne1 : e.1 ≠ z := fun h => hnot (Or.inl h.symm)
          have hne2 : e.2 ≠ z := fun h => hnot (Or.inr h.symm)
          have hz_open_e : z ∈ openSegment ℝ e.1 e.2 :=
            mem_openSegment_of_ne_left_right hne1 hne2 hz_e
          rcases ha with rfl | rfl
          · exact (hSep2 _ hz_open_e).1 rfl
          · exact (hSep2 _ hz_open_e).2 rfl
        have hz_V₀ : z ∈ V₀ := by
          rcases ha_end with h1 | h2
          · exact ⟨e, he, Or.inl h1⟩
          · exact ⟨e, he, Or.inr (Or.inl h2)⟩
        exact subset_convexHull ℝ _ ⟨by simp, hz_V₀⟩
      · obtain ⟨hz_ne1, hz_ne2⟩ := hSep1 z hz_open_pq
        have hz_open_e : z ∈ openSegment ℝ e.1 e.2 :=
          mem_openSegment_of_ne_left_right hz_ne1.symm hz_ne2.symm hz_e
        have hSetEq : ({p, q} : Set R3) = {e.1, e.2} := hPair z hz_open_pq hz_open_e
        have hm_eq : m = (1 / 2 : ℝ) • (e.1 + e.2) := hPairMidEq hpq hSetEq
        have ha_V₀ : a ∈ V₀ := by
          have ha_e : a ∈ ({e.1, e.2} : Set R3) := by rwa [← hSetEq]
          rcases ha_e with rfl | rfl
          · exact ⟨e, he, Or.inl rfl⟩
          · exact ⟨e, he, Or.inr (Or.inl rfl)⟩
        have hm_V₀ : m ∈ V₀ := ⟨e, he, Or.inr (Or.inr hm_eq)⟩
        have hSub : ({a, m} : Set R3) ⊆ ({a, m} : Set R3) ∩ V₀ := by
          rintro w (rfl | rfl); exacts [⟨by simp, ha_V₀⟩, ⟨by simp, hm_V₀⟩]
        exact convexHull_mono hSub (by rwa [convexHull_pair])
    · by_cases hm_V₀ : m ∈ V₀
      · obtain ⟨e, he, hSetEq, hm_eq⟩ := hMidExt hm_V₀
        have ha_seg_e : a ∈ segment ℝ e.1 e.2 := by
          have ha_e : a ∈ ({e.1, e.2} : Set R3) := by rwa [← hSetEq]
          rcases ha_e with rfl | rfl
          · exact left_mem_segment ℝ e.1 e.2
          · exact right_mem_segment ℝ e.1 e.2
        have hm_seg_e : m ∈ segment ℝ e.1 e.2 := by
          rw [hm_eq]; exact hMidSeg e.1 e.2
        have hSubSingle :
            convexHull ℝ (({a, m} : Set R3) ∩ V₀) ⊆ segment ℝ a m ∩ segment ℝ e.1 e.2 := by
          refine convexHull_min ?_ ((convex_segment a m).inter (convex_segment e.1 e.2))
          rintro w ⟨hw_am, _⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw_am
          rcases hw_am with hw | hw <;> rw [hw]
          · exact ⟨left_mem_segment ℝ a m, ha_seg_e⟩
          · exact ⟨right_mem_segment ℝ a m, hm_seg_e⟩
        intro z hz
        obtain ⟨hz1, hz2⟩ := hSubSingle hz
        exact ⟨hz1, ⟨e, he, hz2⟩⟩
      · by_cases ha_V₀ : a ∈ V₀
        · have hEqSing : (({a, m} : Set R3) ∩ V₀) = {a} := by
            ext w
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | rfl, hw⟩
              · rfl
              · exact absurd hw hm_V₀
            · rintro rfl
              exact ⟨Or.inl rfl, ha_V₀⟩
          rw [hEqSing, convexHull_singleton]
          intro z hz
          rw [Set.mem_singleton_iff] at hz
          rw [hz]
          exact ⟨left_mem_segment ℝ a m, hV₀_sub_X₀ ha_V₀⟩
        · have hEqEmp : (({a, m} : Set R3) ∩ V₀) = ∅ := by
            ext w
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro (rfl | rfl)
            · exact ha_V₀
            · exact hm_V₀
          rw [hEqEmp, convexHull_empty]
          exact Set.empty_subset _

  
  
  
  have hSubTriInParent : ∀ {t τ : AnnTri3}, t ∈ K → τ ∈ sreBarySubdivTri t →
      annTriSet τ ⊆ annTriSet t := by
    intro t τ ht hτ y hy
    rw [← (hSingleTri t (hNC_K t ht)).2.1]
    exact ⟨τ, hτ, hy⟩

  have hCentroidRig : ∀ {t₁ : AnnTri3}, t₁ ∈ K →
      (∀ {t₂ : AnnTri3}, t₂ ∈ K → triCentroid t₁ ∈ annTriSet t₂ → t₁ = t₂) ∧
      (∀ {t₂ : AnnTri3}, t₂ ∈ K → ∀ {u v : R3},
        u ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
        v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) →
        triCentroid t₁ ∉ segment ℝ u v) := by
    intro t₁ ht₁
    have hc_bary : triCentroid t₁ =
        (1 / 3 : ℝ) • t₁.1 + (1 / 3 : ℝ) • t₁.2.1 + (1 / 3 : ℝ) • t₁.2.2 := by
      rw [hCentroidEq t₁]; module
    have hRig := hIntRig ht₁ (1 / 3) (1 / 3) (1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← hc_bary] at hRig
    exact hRig

  have hDirEdgeProps : ∀ {t : AnnTri3}, t ∈ K →
      ∀ {e : R3 × R3}, e ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
      e.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
      e.2 ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
      e.1 ≠ e.2 ∧
      e.1 ∈ annSurfVerts K ∧
      e.2 ∈ annSurfVerts K := by
    intro t ht e he
    obtain ⟨⟨h01, h12, h20⟩, _⟩ := hBaryUniq (hNC_K t ht)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨by simp, by simp, h01, hVertMemK ht (by simp), hVertMemK ht (by simp)⟩
    · exact ⟨by simp, by simp, h12, hVertMemK ht (by simp), hVertMemK ht (by simp)⟩
    · exact ⟨by simp, by simp, h20, hVertMemK ht (by simp), hVertMemK ht (by simp)⟩

  
  have hNeImp : K ≠ [] → K' ≠ [] := by
    cases K with
    | nil => intro h; exact absurd rfl h
    | cons t ts =>
        intro _ hnil
        have h := List.flatMap_eq_nil_iff.mp hnil t List.mem_cons_self
        simp [sreBarySubdivTri] at h

  
  have hCarrierEq : annSurfCarrier K' = annSurfCarrier K := by
    ext y
    change (∃ τ ∈ K.flatMap sreBarySubdivTri, y ∈ annTriSet τ) ↔ ∃ t ∈ K, y ∈ annTriSet t
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨τ, ⟨t, ht, hτ⟩, hy⟩
      exact ⟨t, ht, hSubTriInParent ht hτ hy⟩
    · rintro ⟨t, ht, hy⟩
      rw [← (hSingleTri t (hNC_K t ht)).2.1] at hy
      rcases hy with ⟨τ, hτ, hyτ⟩
      exact ⟨τ, ⟨t, ht, hτ⟩, hyτ⟩

  
  have hDirNodup' : (annDirEdges K').Nodup := by
    have hFlatEq : annDirEdges K' = K.flatMap (fun t => annDirEdges (sreBarySubdivTri t)) := by
      dsimp only [K', annDirEdges, sreBarySubdivSurf]
      rw [List.flatMap_assoc]
    rw [hFlatEq, List.nodup_flatMap]
    refine ⟨fun t ht => (hSingleTri t (hNC_K t ht)).2.2.1, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hNodupK)
    intro t₁ t₂ ht₁ ht₂ hne
    change List.Disjoint (annDirEdges (sreBarySubdivTri t₁)) (annDirEdges (sreBarySubdivTri t₂))
    rw [List.disjoint_left]
    intro d hd₁ hd₂
    dsimp only [annDirEdges] at hd₁ hd₂
    rw [List.mem_flatMap] at hd₁ hd₂
    rcases hd₁ with ⟨τ₁, hτ₁, hdτ₁⟩
    rcases hd₂ with ⟨τ₂, hτ₂, hdτ₂⟩
    have hd_in_τ₁ : d.1 ∈ annTriSet τ₁ ∧ d.2 ∈ annTriSet τ₁ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdτ₁
      rcases hdτ₁ with rfl | rfl | rfl <;>
        exact ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
    have hd_in_τ₂ : d.1 ∈ annTriSet τ₂ ∧ d.2 ∈ annTriSet τ₂ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdτ₂
      rcases hdτ₂ with rfl | rfl | rfl <;>
        exact ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩
    have hd_in_t₁ : d.1 ∈ annTriSet t₁ ∧ d.2 ∈ annTriSet t₁ :=
      ⟨hSubTriInParent ht₁ hτ₁ hd_in_τ₁.1, hSubTriInParent ht₁ hτ₁ hd_in_τ₁.2⟩
    have hd_in_t₂ : d.1 ∈ annTriSet t₂ ∧ d.2 ∈ annTriSet t₂ :=
      ⟨hSubTriInParent ht₂ hτ₂ hd_in_τ₂.1, hSubTriInParent ht₂ hτ₂ hd_in_τ₂.2⟩
    obtain ⟨e₁, he₁, a₁, hcases₁, _⟩ := (hSingleTri t₁ (hNC_K t₁ ht₁)).2.2.2.2.2 τ₁ hτ₁
    obtain ⟨e₂, he₂, a₂, hcases₂, _⟩ := (hSingleTri t₂ (hNC_K t₂ ht₂)).2.2.2.2.2 τ₂ hτ₂
    have hτ₁_c : τ₁.2.2 = triCentroid t₁ := by
      rcases hcases₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    have hτ₂_c : τ₂.2.2 = triCentroid t₂ := by
      rcases hcases₂ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    have hd_ne_c₁ : d.1 ≠ τ₁.2.2 ∧ d.2 ≠ τ₁.2.2 := by
      rw [hτ₁_c]
      exact ⟨fun h => hne ((hCentroidRig ht₁).1 ht₂ (h ▸ hd_in_t₂.1)),
             fun h => hne ((hCentroidRig ht₁).1 ht₂ (h ▸ hd_in_t₂.2))⟩
    have hd_ne_c₂ : d.1 ≠ τ₂.2.2 ∧ d.2 ≠ τ₂.2.2 := by
      rw [hτ₂_c]
      exact ⟨fun h => hne ((hCentroidRig ht₂).1 ht₁ (h ▸ hd_in_t₁.1)).symm,
             fun h => hne ((hCentroidRig ht₂).1 ht₁ (h ▸ hd_in_t₁.2)).symm⟩
    have hd_eq₁ : d = (τ₁.1, τ₁.2.1) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdτ₁
      rcases hdτ₁ with h | h | h
      · exact h
      · exfalso; exact hd_ne_c₁.2 (congrArg Prod.snd h)
      · exfalso; exact hd_ne_c₁.1 (congrArg Prod.fst h)
    have hd_eq₂ : d = (τ₂.1, τ₂.2.1) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdτ₂
      rcases hdτ₂ with h | h | h
      · exact h
      · exfalso; exact hd_ne_c₂.2 (congrArg Prod.snd h)
      · exfalso; exact hd_ne_c₂.1 (congrArg Prod.fst h)
    obtain ⟨he₁_1, he₁_2, he₁_ne, he₁_v1, he₁_v2⟩ := hDirEdgeProps ht₁ he₁
    obtain ⟨he₂_1, he₂_2, he₂_ne, he₂_v1, he₂_v2⟩ := hDirEdgeProps ht₂ he₂
    set m₁ : R3 := (1 / 2 : ℝ) • (e₁.1 + e₁.2)
    set m₂ : R3 := (1 / 2 : ℝ) • (e₂.1 + e₂.2)
    have hm₁_not_vert : m₁ ∉ annSurfVerts K :=
      (hEdgeRig ht₁ he₁_1 he₁_2 he₁_ne).1 m₁ (hMidOpen e₁.1 e₁.2)
    have hm₂_not_vert : m₂ ∉ annSurfVerts K :=
      (hEdgeRig ht₂ he₂_1 he₂_2 he₂_ne).1 m₂ (hMidOpen e₂.1 e₂.2)
    have hd_pair₁ : d = (e₁.1, m₁) ∨ d = (m₁, e₁.2) := by
      rcases hcases₁ with ⟨_, hτ⟩ | ⟨_, hτ⟩
      · left; rw [hd_eq₁, hτ]
      · right; rw [hd_eq₁, hτ]
    have hd_pair₂ : d = (e₂.1, m₂) ∨ d = (m₂, e₂.2) := by
      rcases hcases₂ with ⟨_, hτ⟩ | ⟨_, hτ⟩
      · left; rw [hd_eq₂, hτ]
      · right; rw [hd_eq₂, hτ]
    have he_eq : e₁ = e₂ := by
      rcases hd_pair₁ with hp₁ | hp₁ <;> rcases hd_pair₂ with hp₂ | hp₂
      · have hEq := hp₁.symm.trans hp₂
        rcases Prod.mk.inj hEq with ⟨h1, hm⟩
        exact Prod.ext h1 ((hMidCancel hm).1 h1)
      · have hEq := hp₁.symm.trans hp₂
        rcases Prod.mk.inj hEq with ⟨h1, _⟩
        exact absurd (h1 ▸ he₁_v1) hm₂_not_vert
      · have hEq := hp₁.symm.trans hp₂
        rcases Prod.mk.inj hEq with ⟨h1, _⟩
        exact absurd (h1.symm ▸ he₂_v1) hm₁_not_vert
      · have hEq := hp₁.symm.trans hp₂
        rcases Prod.mk.inj hEq with ⟨hm, h2⟩
        exact Prod.ext ((hMidCancel hm).2 h2) h2
    exact hParentDirDisj ht₁ ht₂ hne he₁ (he_eq ▸ he₂)

  
  have hNodup' : K'.Nodup := by
    have hSublist : ∀ L : List AnnTri3,
        (L.map fun τ => (τ.1, τ.2.1)).Sublist (annDirEdges L) := by
      intro L
      induction L with
      | nil => exact List.Sublist.slnil
      | cons τ ts ih =>
          dsimp only [List.map, annDirEdges, List.flatMap_cons]
          exact List.Sublist.cons_cons (τ.1, τ.2.1)
            (List.Sublist.cons _ (List.Sublist.cons _ ih))
    exact List.Nodup.of_map _ ((hSublist K').nodup hDirNodup')

  
  have hNonCol' : ∀ τ ∈ K', ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
    intro τ hτ
    dsimp only [K', sreBarySubdivSurf] at hτ
    rw [List.mem_flatMap] at hτ
    rcases hτ with ⟨t, ht, hτt⟩
    exact (hSingleTri t (hNC_K t ht)).2.2.2.1 τ hτt

  
  have hConf' : ∀ τ₁ ∈ K', ∀ τ₂ ∈ K',
      annTriSet τ₁ ∩ annTriSet τ₂ =
        convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) := by
    intro τ₁ hτ₁ τ₂ hτ₂
    dsimp only [K', sreBarySubdivSurf] at hτ₁ hτ₂
    rw [List.mem_flatMap] at hτ₁ hτ₂
    rcases hτ₁ with ⟨t₁, ht₁, hτ₁_mem⟩
    rcases hτ₂ with ⟨t₂, ht₂, hτ₂_mem⟩
    by_cases ht_eq : t₁ = t₂
    · subst ht_eq
      exact (hSingleTri t₁ (hNC_K t₁ ht₁)).2.2.2.2.1 τ₁ hτ₁_mem τ₂ hτ₂_mem
    · refine Set.Subset.antisymm ?_
        (Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right))
      rintro y ⟨hy₁, hy₂⟩
      have hy_t₁ : y ∈ annTriSet t₁ := hSubTriInParent ht₁ hτ₁_mem hy₁
      have hy_t₂ : y ∈ annTriSet t₂ := hSubTriInParent ht₂ hτ₂_mem hy₂
      obtain ⟨e₁, he₁, a₁, hcases₁, hdichot₁⟩ :=
        (hSingleTri t₁ (hNC_K t₁ ht₁)).2.2.2.2.2 τ₁ hτ₁_mem
      obtain ⟨e₂, he₂, a₂, hcases₂, hdichot₂⟩ :=
        (hSingleTri t₂ (hNC_K t₂ ht₂)).2.2.2.2.2 τ₂ hτ₂_mem
      set m₁ : R3 := (1 / 2 : ℝ) • (e₁.1 + e₁.2)
      set m₂ : R3 := (1 / 2 : ℝ) • (e₂.1 + e₂.2)
      have hy_seg₁ : y ∈ segment ℝ a₁ m₁ := by
        rcases hdichot₁ y hy₁ with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩ | hseg
        · exfalso
          exact ht_eq ((hIntRig ht₁ w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum).1 ht₂ hy_t₂)
        · exact hseg
      have hy_seg₂ : y ∈ segment ℝ a₂ m₂ := by
        rcases hdichot₂ y hy₂ with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩ | hseg
        · exfalso
          exact ht_eq ((hIntRig ht₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum).1 ht₁ hy_t₁).symm
        · exact hseg
      obtain ⟨he₁_1, he₁_2, he₁_ne, _, _⟩ := hDirEdgeProps ht₁ he₁
      obtain ⟨he₂_1, he₂_2, he₂_ne, he₂_v1, he₂_v2⟩ := hDirEdgeProps ht₂ he₂
      obtain ⟨_, _, _, he₁_v1, he₁_v2⟩ := hDirEdgeProps ht₁ he₁
      have ha₁_mem : a₁ ∈ ({e₁.1, e₁.2} : Set R3) := by
        rcases hcases₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have ha₂_mem : a₂ ∈ ({e₂.1, e₂.2} : Set R3) := by
        rcases hcases₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hSep1 : ∀ x ∈ openSegment ℝ e₁.1 e₁.2, x ≠ e₂.1 ∧ x ≠ e₂.2 := by
        intro x hx
        have hnv := (hEdgeRig ht₁ he₁_1 he₁_2 he₁_ne).1 x hx
        exact ⟨fun h => hnv (h ▸ he₂_v1), fun h => hnv (h ▸ he₂_v2)⟩
      have hSep2 : ∀ x ∈ openSegment ℝ e₂.1 e₂.2, x ≠ e₁.1 ∧ x ≠ e₁.2 := by
        intro x hx
        have hnv := (hEdgeRig ht₂ he₂_1 he₂_2 he₂_ne).1 x hx
        exact ⟨fun h => hnv (h ▸ he₁_v1), fun h => hnv (h ▸ he₁_v2)⟩
      have hPair : ∀ x ∈ openSegment ℝ e₁.1 e₁.2, x ∈ openSegment ℝ e₂.1 e₂.2 →
          ({e₁.1, e₁.2} : Set R3) = {e₂.1, e₂.2} :=
        (hEdgeRig ht₁ he₁_1 he₁_2 he₁_ne).2 ht₂ he₂_1 he₂_2 he₂_ne
      have hy_inter : y ∈ convexHull ℝ (({a₁, m₁} : Set R3) ∩ {a₂, m₂}) := by
        rw [← hHalfSegInter he₁_ne he₂_ne hSep1 hSep2 hPair ha₁_mem ha₂_mem]
        exact ⟨hy_seg₁, hy_seg₂⟩
      have hSub₁ : ({a₁, m₁} : Set R3) ⊆ {τ₁.1, τ₁.2.1, τ₁.2.2} := by
        rcases hcases₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (rintro z (rfl | rfl) <;> simp [m₁])
      have hSub₂ : ({a₂, m₂} : Set R3) ⊆ {τ₂.1, τ₂.2.1, τ₂.2.2} := by
        rcases hcases₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (rintro z (rfl | rfl) <;> simp [m₂])
      exact convexHull_mono (Set.inter_subset_inter hSub₁ hSub₂) hy_inter

  
  have hSeamTrace : ∀ E₀ : List (R3 × R3), (∀ e ∈ E₀, e ∈ annBdryEdges K) →
      (let X₀ : Set R3 := {z : R3 | ∃ e ∈ E₀, z ∈ segment ℝ e.1 e.2}
       let V₀ : Set R3 := {w : R3 | ∃ e ∈ E₀, w = e.1 ∨ w = e.2 ∨ w = (1 / 2 : ℝ) • (e.1 + e.2)}
       (∀ τ ∈ K',
         annTriSet τ ∩ X₀ =
           convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ V₀)) ∧
       (∀ d ∈ annDirEdges K', d.1 ∈ V₀ → d.2 ∈ V₀ →
         ∃ e ∈ E₀, d = (e.1, (1 / 2 : ℝ) • (e.1 + e.2)) ∨
           d = ((1 / 2 : ℝ) • (e.1 + e.2), e.2))) := by
    intro E₀ hSubE₀ X₀ V₀
    have hUnpackE₀ : ∀ {e : R3 × R3}, e ∈ E₀ →
        (e.2, e.1) ∉ annDirEdges K ∧
        ∃ t_e ∈ K, e ∈ [(t_e.1, t_e.2.1), (t_e.2.1, t_e.2.2), (t_e.2.2, t_e.1)] := by
      intro e he
      have hbdry := hSubE₀ e he
      unfold annBdryEdges at hbdry
      obtain ⟨hdir, hdec⟩ := List.mem_filter.mp hbdry
      have hnot_rev : (e.2, e.1) ∉ annDirEdges K := by
        intro hrev
        rw [dec_false (not_not.mpr hrev)] at hdec
        cases hdec
      unfold annDirEdges at hdir
      rw [List.mem_flatMap] at hdir
      exact ⟨hnot_rev, hdir⟩
    have hV₀_sub_X₀ : V₀ ⊆ X₀ := by
      rintro w ⟨e, he, rfl | rfl | rfl⟩
      · exact ⟨e, he, left_mem_segment ℝ e.1 e.2⟩
      · exact ⟨e, he, right_mem_segment ℝ e.1 e.2⟩
      · exact ⟨e, he, hMidSeg e.1 e.2⟩
    have hIntNotX₀ : ∀ {t : AnnTri3}, t ∈ K → ∀ (w₀ w₁ w₂ : ℝ),
        0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
        w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 ∉ X₀ := by
      rintro t ht w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum ⟨e, he, hz_seg⟩
      obtain ⟨_, t_e, ht_e, he_mem⟩ := hUnpackE₀ he
      obtain ⟨he1, he2, _, _, _⟩ := hDirEdgeProps ht_e he_mem
      exact (hIntRig ht w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum).2 ht_e he1 he2 hz_seg
    have hCentroidNotV₀ : ∀ {t : AnnTri3}, t ∈ K → triCentroid t ∉ V₀ := by
      intro t ht hcV
      have hc_bary : triCentroid t =
          (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 := by
        rw [hCentroidEq t]; module
      have hcX : triCentroid t ∈ X₀ := hV₀_sub_X₀ hcV
      rw [hc_bary] at hcX
      exact hIntNotX₀ ht (1 / 3) (1 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcX
    have hSepForEdge : ∀ {t : AnnTri3}, t ∈ K →
        ∀ {e_t : R3 × R3}, e_t ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
        ∀ e ∈ E₀, e.1 ≠ e.2 ∧
          (∀ x ∈ openSegment ℝ e_t.1 e_t.2, x ≠ e.1 ∧ x ≠ e.2) ∧
          (∀ x ∈ openSegment ℝ e.1 e.2, x ≠ e_t.1 ∧ x ≠ e_t.2) ∧
          (∀ x ∈ openSegment ℝ e_t.1 e_t.2, x ∈ openSegment ℝ e.1 e.2 →
            ({e_t.1, e_t.2} : Set R3) = {e.1, e.2}) := by
      intro t ht e_t he_t e he
      obtain ⟨et1, et2, et_ne, et_v1, et_v2⟩ := hDirEdgeProps ht he_t
      obtain ⟨_, t_e, ht_e, he_mem⟩ := hUnpackE₀ he
      obtain ⟨he1, he2, he_ne, he_v1, he_v2⟩ := hDirEdgeProps ht_e he_mem
      refine ⟨he_ne, ?_, ?_, (hEdgeRig ht et1 et2 et_ne).2 ht_e he1 he2 he_ne⟩
      · intro x hx
        have hnv := (hEdgeRig ht et1 et2 et_ne).1 x hx
        exact ⟨fun h => hnv (h ▸ he_v1), fun h => hnv (h ▸ he_v2)⟩
      · intro x hx
        have hnv := (hEdgeRig ht_e he1 he2 he_ne).1 x hx
        exact ⟨fun h => hnv (h ▸ et_v1), fun h => hnv (h ▸ et_v2)⟩
    refine ⟨?_, ?_⟩
    · 
      intro τ hτ
      dsimp only [K', sreBarySubdivSurf] at hτ
      rw [List.mem_flatMap] at hτ
      rcases hτ with ⟨t, ht, hτ_mem⟩
      obtain ⟨e_t, he_t, a, hcases, hdichot⟩ :=
        (hSingleTri t (hNC_K t ht)).2.2.2.2.2 τ hτ_mem
      obtain ⟨_, _, et_ne, _, _⟩ := hDirEdgeProps ht he_t
      set m : R3 := (1 / 2 : ℝ) • (e_t.1 + e_t.2)
      have ha_mem : a ∈ ({e_t.1, e_t.2} : Set R3) := by
        rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hVertTau : ({τ.1, τ.2.1, τ.2.2} : Set R3) = {a, m, triCentroid t} := by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · ext w; simp [m]; tauto
      have hVertInterEq : (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ V₀) = ({a, m} : Set R3) ∩ V₀ := by
        rw [hVertTau]
        ext w
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hwV⟩
          · exact ⟨Or.inl rfl, hwV⟩
          · exact ⟨Or.inr rfl, hwV⟩
          · exact absurd hwV (hCentroidNotV₀ ht)
        · rintro ⟨rfl | rfl, hwV⟩
          · exact ⟨Or.inl rfl, hwV⟩
          · exact ⟨Or.inr (Or.inl rfl), hwV⟩
      have hSetInterEq : annTriSet τ ∩ X₀ = segment ℝ a m ∩ X₀ := by
        refine Set.Subset.antisymm ?_ ?_
        · rintro z ⟨hzτ, hzX⟩
          rcases hdichot z hzτ with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hwsum, rfl⟩ | hz_seg
          · exact absurd hzX (hIntNotX₀ ht w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum)
          · exact ⟨hz_seg, hzX⟩
        · rintro z ⟨hz_seg, hzX⟩
          have ha_in : a ∈ annTriSet τ := by
            unfold annTriSet; rw [hVertTau]; exact subset_convexHull ℝ _ (by simp)
          have hm_in : m ∈ annTriSet τ := by
            unfold annTriSet; rw [hVertTau]; exact subset_convexHull ℝ _ (by simp)
          exact ⟨(convex_convexHull ℝ _).segment_subset ha_in hm_in hz_seg, hzX⟩
      rw [hSetInterEq, hVertInterEq]
      exact (hHalfSegSeam et_ne E₀ (hSepForEdge ht he_t)).1 a ha_mem
    · 
      intro d hd hd1 hd2
      dsimp only [K', annDirEdges, sreBarySubdivSurf] at hd
      rw [List.flatMap_assoc, List.mem_flatMap] at hd
      rcases hd with ⟨t, ht, hd_sub⟩
      rw [List.mem_flatMap] at hd_sub
      rcases hd_sub with ⟨τ, hτ_mem, hdτ⟩
      obtain ⟨e_t, he_t, a, hcases, _⟩ :=
        (hSingleTri t (hNC_K t ht)).2.2.2.2.2 τ hτ_mem
      obtain ⟨_, _, et_ne, _, _⟩ := hDirEdgeProps ht he_t
      have hτ_c : τ.2.2 = triCentroid t := by
        rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      have hd_eq : d = (τ.1, τ.2.1) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hdτ
        rcases hdτ with h | h | h
        · exact h
        · exfalso; rw [h, hτ_c] at hd2; exact hCentroidNotV₀ ht hd2
        · exfalso; rw [h, hτ_c] at hd1; exact hCentroidNotV₀ ht hd1
      set m : R3 := (1 / 2 : ℝ) • (e_t.1 + e_t.2)
      have hd_half : d = (e_t.1, m) ∨ d = (m, e_t.2) := by
        rcases hcases with ⟨_, hτ⟩ | ⟨_, hτ⟩
        · left; rw [hd_eq, hτ]
        · right; rw [hd_eq, hτ]
      have hm_V₀ : m ∈ V₀ := by
        rcases hd_half with h | h
        · rw [h] at hd2; exact hd2
        · rw [h] at hd1; exact hd1
      obtain ⟨e, he, hPairEq, hm_eq⟩ :=
        (hHalfSegSeam et_ne E₀ (hSepForEdge ht he_t)).2 hm_V₀
      obtain ⟨hnot_rev, _⟩ := hUnpackE₀ he
      have het_dir : e_t ∈ annDirEdges K := by
        unfold annDirEdges; rw [List.mem_flatMap]; exact ⟨t, ht, he_t⟩
      have het_eq_e : e_t = e := by
        rcases hPairEqCases et_ne hPairEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso
          have hrev_eq : e_t = (e.2, e.1) := Prod.ext h1 h2
          exact hnot_rev (hrev_eq ▸ het_dir)
      refine ⟨e, he, ?_⟩
      rcases hd_half with h | h
      · left; dsimp only [m] at h; rw [h, het_eq_e]
      · right; dsimp only [m] at h; rw [h, het_eq_e]

  exact ⟨hNeImp, hCarrierEq, hNodup', hDirNodup', hNonCol', hConf', hSeamTrace⟩


theorem barysubdiv_preserves_vertex_fans (K : List AnnTri3)
    (hOri : IsOrientedTriSurf2 K) :
    ∀ v ∈ annSurfVerts (sreBarySubdivSurf K),
      IsValidVertexFan (annLinkArrows (sreBarySubdivSurf K) v) v :=
by
  obtain ⟨hNodupK, hDirNodup, hNC_all, hInter, hFans⟩ := hOri
  have hDecT : ∀ (P : Prop) (inst : Decidable P), P → @decide P inst = true :=
    fun _ _ hp => decide_eq_true hp
  have hDecF : ∀ (P : Prop) (inst : Decidable P), ¬ P → @decide P inst = false :=
    fun _ _ hnp => decide_eq_false hnp
  have hMemVerts : ∀ (L : List AnnTri3) (z : R3),
      z ∈ annSurfVerts L ↔ ∃ t ∈ L, z ∈ ([t.1, t.2.1, t.2.2] : List R3) := by
    intro L z
    dsimp only [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]

  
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

  have hDist : ∀ t ∈ K, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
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

  let pt7 : R3 → R3 → R3 → Fin 7 → R3 := fun p₀ p₁ p₂ k =>
    match k.val with
    | 0 => p₀
    | 1 => (1 / 2 : ℝ) • (p₀ + p₁)
    | 2 => p₁
    | 3 => (1 / 2 : ℝ) • (p₁ + p₂)
    | 4 => p₂
    | 5 => (1 / 2 : ℝ) • (p₂ + p₀)
    | _ => triCentroid (p₀, p₁, p₂)

  let wt7 : Fin 7 → ℝ × ℝ × ℝ := fun k =>
    match k.val with
    | 0 => (1, 0, 0)
    | 1 => (1 / 2, 1 / 2, 0)
    | 2 => (0, 1, 0)
    | 3 => (0, 1 / 2, 1 / 2)
    | 4 => (0, 0, 1)
    | 5 => (1 / 2, 0, 1 / 2)
    | _ => (1 / 3, 1 / 3, 1 / 3)

  have hWt7Sum : ∀ k : Fin 7, (wt7 k).1 + (wt7 k).2.1 + (wt7 k).2.2 = 1 := by
    intro k; fin_cases k <;> norm_num [wt7]

  have hPt7Comb : ∀ (p₀ p₁ p₂ : R3) (k : Fin 7),
      pt7 p₀ p₁ p₂ k =
        (wt7 k).1 • p₀ + (wt7 k).2.1 • p₁ + (wt7 k).2.2 • p₂ := by
    intro p₀ p₁ p₂ k
    fin_cases k <;> {
      ext i
      simp only [pt7, wt7, triCentroid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    }

  have hPt7Inj : ∀ (p₀ p₁ p₂ : R3), ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ (j₁ j₂ : Fin 7), pt7 p₀ p₁ p₂ j₁ = pt7 p₀ p₁ p₂ j₂ → j₁ = j₂ := by
    intro p₀ p₁ p₂ hNC j₁ j₂ hEq
    rw [hPt7Comb p₀ p₁ p₂ j₁, hPt7Comb p₀ p₁ p₂ j₂] at hEq
    obtain ⟨e₀, e₁, _⟩ := hBaryUniq p₀ p₁ p₂ hNC
      (wt7 j₁).1 (wt7 j₁).2.1 (wt7 j₁).2.2
      (wt7 j₂).1 (wt7 j₂).2.1 (wt7 j₂).2.2
      (hWt7Sum j₁) (hWt7Sum j₂) hEq
    fin_cases j₁ <;> fin_cases j₂ <;>
      first | rfl | (try norm_num [wt7] at e₀; try norm_num [wt7] at e₁)

  have hPt7Ne : ∀ (p₀ p₁ p₂ : R3), ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ (j₁ j₂ : Fin 7), j₁ ≠ j₂ → pt7 p₀ p₁ p₂ j₁ ≠ pt7 p₀ p₁ p₂ j₂ :=
    fun p₀ p₁ p₂ hNC j₁ j₂ hne hEq => hne (hPt7Inj p₀ p₁ p₂ hNC j₁ j₂ hEq)

  have hPt7InSet : ∀ (t : AnnTri3) (k : Fin 7),
      pt7 t.1 t.2.1 t.2.2 k ∈ annTriSet t := by
    intro t k
    have hp₀ : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hp₁ : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hp₂ : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
    have hConv : Convex ℝ (annTriSet t) := convex_convexHull ℝ _
    have hm₀₁ : (1 / 2 : ℝ) • (t.1 + t.2.1) ∈ annTriSet t := by
      rw [smul_add]; exact hConv hp₀ hp₁ (by norm_num) (by norm_num) (by norm_num)
    have hm₁₂ : (1 / 2 : ℝ) • (t.2.1 + t.2.2) ∈ annTriSet t := by
      rw [smul_add]; exact hConv hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
    have hm₂₀ : (1 / 2 : ℝ) • (t.2.2 + t.1) ∈ annTriSet t := by
      rw [smul_add]; exact hConv hp₂ hp₀ (by norm_num) (by norm_num) (by norm_num)
    have hc : triCentroid t ∈ annTriSet t := by
      have hEq : triCentroid t =
          (1 / 3 : ℝ) • t.1 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (t.2.1 + t.2.2)) := by
        ext i; simp only [triCentroid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hEq]; exact hConv hp₀ hm₁₂ (by norm_num) (by norm_num) (by norm_num)
    fin_cases k
    · exact hp₀
    · exact hm₀₁
    · exact hp₁
    · exact hm₁₂
    · exact hp₂
    · exact hm₂₀
    · exact hc

  have hSubTriClassify : ∀ (t τ : AnnTri3), τ ∈ sreBarySubdivTri t →
      ∀ q ∈ ([τ.1, τ.2.1, τ.2.2] : List R3), ∃ k : Fin 7, q = pt7 t.1 t.2.1 t.2.2 k := by
    rintro ⟨p₀, p₁, p₂⟩ τ hτ q hq
    dsimp only [sreBarySubdivTri] at hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ hq
    rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨6, rfl⟩

  have hSubTriVertInSet : ∀ (t τ : AnnTri3), τ ∈ sreBarySubdivTri t →
      ∀ q ∈ ([τ.1, τ.2.1, τ.2.2] : List R3), q ∈ annTriSet t := by
    intro t τ hτ q hq
    obtain ⟨k, rfl⟩ := hSubTriClassify t τ hτ q hq
    exact hPt7InSet t k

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

  have hSupportTrans : ∀ t₁ ∈ K, ∀ t₂ ∈ K, ∀ (z : R3) (u₀ u₁ u₂ : ℝ),
      z ∈ annTriSet t₁ → z ∈ annTriSet t₂ →
      u₀ + u₁ + u₂ = 1 →
      z = u₀ • t₁.1 + u₁ • t₁.2.1 + u₂ • t₁.2.2 →
      (0 < u₀ → t₁.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) ∧
      (0 < u₁ → t₁.2.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) ∧
      (0 < u₂ → t₁.2.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂ z u₀ u₁ u₂ hz₁ hz₂ hus hzComb
    have hInInter : z ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hz₁, hz₂⟩
    rw [hInter t₁ ht₁ t₂ ht₂] at hInInter
    obtain ⟨w₀, w₁, w₂, _, _, _, hws, hs₀, hs₁, hs₂, hwComb⟩ :=
      hHullSupp t₁.1 t₁.2.1 t₁.2.2 _ Set.inter_subset_left z hInInter
    obtain ⟨rfl, rfl, rfl⟩ :=
      hBaryUniq t₁.1 t₁.2.1 t₁.2.2 (hNC_all t₁ ht₁) w₀ w₁ w₂ u₀ u₁ u₂ hws hus
        (hwComb.symm.trans hzComb)
    exact ⟨fun h => (hs₀ h).2, fun h => (hs₁ h).2, fun h => (hs₂ h).2⟩

  have hModSucc : ∀ {a k : ℕ}, a < k →
      (a + 1) % k = a + 1 ∨ (a + 1 = k ∧ (a + 1) % k = 0) := by
    intro a k _
    by_cases hlt : a + 1 < k
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · have heq : a + 1 = k := by omega
      exact Or.inr ⟨heq, by rw [heq, Nat.mod_self]⟩

  have hFanNoOpp : ∀ (arrows : List (R3 × R3)) (w x y : R3),
      IsValidVertexFan arrows w → (x, y) ∈ arrows → (y, x) ∈ arrows → False := by
    rintro arrows w x y ⟨us, hNodup, _, hBranch⟩ hxy hyx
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
      rcases hModSucc i.isLt with hm1 | ⟨he1, hm1⟩ <;>
        rcases hModSucc j.isLt with hm2 | ⟨he2, hm2⟩ <;> omega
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
        · exact absurd (List.mem_flatMap.mpr ⟨a₂, hm₂, he₂⟩) fun hm => hDisj_x e he₁ e hm rfl
        · exact absurd (List.mem_flatMap.mpr ⟨a₁, hm₁, he₁⟩) fun hm => hDisj_x e he₂ e hm rfl
        · exact ih hNod_xs hm₁ hm₂ he₁ he₂

  have hNoPillow : ∀ t₁ ∈ K, ∀ t₂ ∈ K,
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
    have ha_vert : a ∈ annSurfVerts K :=
      (hMemVerts K a).mpr ⟨(a, c, d), ht₁, by simp⟩
    have ha_cd : (c, d) ∈ annLinkArrows K a := by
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
      have ha_dc : (d, c) ∈ annLinkArrows K a := by
        dsimp only [annLinkArrows]; rw [List.mem_filterMap]
        exact ⟨(a, d, c), ht₂, by simp⟩
      exact hFanNoOpp _ a c d (hFans a ha_vert) ha_cd ha_dc
    · exfalso
      have ha_dc : (d, c) ∈ annLinkArrows K a := by
        dsimp only [annLinkArrows]; rw [List.mem_filterMap]
        exact ⟨(c, a, d), ht₂, by simp [hac]⟩
      exact hFanNoOpp _ a c d (hFans a ha_vert) ha_cd ha_dc
    · exact hFlatMapUniq hDirNodup ht₁ ht₂ (e := (a, c)) (by simp) (by simp)
    · exact hFlatMapUniq hDirNodup ht₁ ht₂ (e := (a, c)) (by simp) (by simp)
    · exfalso
      have ha_dc : (d, c) ∈ annLinkArrows K a := by
        dsimp only [annLinkArrows]; rw [List.mem_filterMap]
        exact ⟨(d, c, a), ht₂, by simp [hac, hda.symm]⟩
      exact hFanNoOpp _ a c d (hFans a ha_vert) ha_cd ha_dc

  have hThreeSetEq : ∀ (a c d x y z : R3),
      a ≠ c → c ≠ d → d ≠ a →
      a ∈ ({x, y, z} : Set R3) →
      c ∈ ({x, y, z} : Set R3) →
      d ∈ ({x, y, z} : Set R3) →
      ({a, c, d} : Set R3) = {x, y, z} := by
    intro a c d x y z hac hcd hda ha hc hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hc hd
    rcases ha with ha | ha | ha <;> subst a <;>
      rcases hc with hc | hc | hc <;> subst c <;>
      rcases hd with hd | hd | hd <;> subst d
    all_goals try exact absurd rfl hac
    all_goals try exact absurd rfl hcd
    all_goals try exact absurd rfl hda
    all_goals (ext w; constructor <;> intro hw <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢ <;> tauto)

  have hVertRig : ∀ v ∈ annSurfVerts K, ∀ t ∈ K,
      v ∈ annTriSet t → v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro v hv t ht hvt
    obtain ⟨t₀, ht₀, hvt₀⟩ := (hMemVerts K v).mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvt₀
    rcases hvt₀ with rfl | rfl | rfl
    · exact (hSupportTrans t₀ ht₀ t ht t₀.1 1 0 0
        (hPt7InSet t₀ 0) hvt (by norm_num) (by simp)).1 (by norm_num)
    · exact (hSupportTrans t₀ ht₀ t ht t₀.2.1 0 1 0
        (hPt7InSet t₀ 2) hvt (by norm_num) (by simp)).2.1 (by norm_num)
    · exact (hSupportTrans t₀ ht₀ t ht t₀.2.2 0 0 1
        (hPt7InSet t₀ 4) hvt (by norm_num) (by simp)).2.2 (by norm_num)

  have hOpenEdge : ∀ t₁ ∈ K, ∀ p ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3),
      ∀ q ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3), p ≠ q →
      ∀ t₂ ∈ K, (1 / 2 : ℝ) • (p + q) ∈ annTriSet t₂ →
        p ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ q ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
    intro t₁ ht₁ p hp q hq hpq t₂ ht₂ hm₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · have hS := hSupportTrans t₁ ht₁ t₂ ht₂ _ (1 / 2) (1 / 2) 0
        (hPt7InSet t₁ 1) hm₂ (by norm_num) (hPt7Comb t₁.1 t₁.2.1 t₁.2.2 1)
      exact ⟨hS.1 (by norm_num), hS.2.1 (by norm_num)⟩
    · have hEq : (1 / 2 : ℝ) • (t₁.1 + t₁.2.2) = pt7 t₁.1 t₁.2.1 t₁.2.2 5 :=
        show (1 / 2 : ℝ) • (t₁.1 + t₁.2.2) = (1 / 2 : ℝ) • (t₁.2.2 + t₁.1) by rw [add_comm]
      rw [hEq] at hm₂
      have hS := hSupportTrans t₁ ht₁ t₂ ht₂ _ (1 / 2) 0 (1 / 2)
        (hPt7InSet t₁ 5) hm₂ (by norm_num) (hPt7Comb t₁.1 t₁.2.1 t₁.2.2 5)
      exact ⟨hS.1 (by norm_num), hS.2.2 (by norm_num)⟩
    · have hEq : (1 / 2 : ℝ) • (t₁.2.1 + t₁.1) = pt7 t₁.1 t₁.2.1 t₁.2.2 1 :=
        show (1 / 2 : ℝ) • (t₁.2.1 + t₁.1) = (1 / 2 : ℝ) • (t₁.1 + t₁.2.1) by rw [add_comm]
      rw [hEq] at hm₂
      have hS := hSupportTrans t₁ ht₁ t₂ ht₂ _ (1 / 2) (1 / 2) 0
        (hPt7InSet t₁ 1) hm₂ (by norm_num) (hPt7Comb t₁.1 t₁.2.1 t₁.2.2 1)
      exact ⟨hS.2.1 (by norm_num), hS.1 (by norm_num)⟩
    · exact absurd rfl hpq
    · have hS := hSupportTrans t₁ ht₁ t₂ ht₂ _ 0 (1 / 2) (1 / 2)
        (hPt7InSet t₁ 3) hm₂ (by norm_num) (hPt7Comb t₁.1 t₁.2.1 t₁.2.2 3)
      exact ⟨hS.2.1 (by norm_num), hS.2.2 (by norm_num)⟩
    · have hS := hSupportTrans t₁ ht₁ t₂ ht₂ _ (1 / 2) 0 (1 / 2)
        (hPt7InSet t₁ 5) hm₂ (by norm_num) (hPt7Comb t₁.1 t₁.2.1 t₁.2.2 5)
      exact ⟨hS.2.2 (by norm_num), hS.1 (by norm_num)⟩
    · have hEq : (1 / 2 : ℝ) • (t₁.2.2 + t₁.2.1) = pt7 t₁.1 t₁.2.1 t₁.2.2 3 :=
        show (1 / 2 : ℝ) • (t₁.2.2 + t₁.2.1) = (1 / 2 : ℝ) • (t₁.2.1 + t₁.2.2) by rw [add_comm]
      rw [hEq] at hm₂
      have hS := hSupportTrans t₁ ht₁ t₂ ht₂ _ 0 (1 / 2) (1 / 2)
        (hPt7InSet t₁ 3) hm₂ (by norm_num) (hPt7Comb t₁.1 t₁.2.1 t₁.2.2 3)
      exact ⟨hS.2.2 (by norm_num), hS.2.1 (by norm_num)⟩
    · exact absurd rfl hpq

  have hOpenInt : ∀ t₁ ∈ K, ∀ t₂ ∈ K,
      triCentroid t₁ ∈ annTriSet t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hc₂
    obtain ⟨d01, d12, d20⟩ := hDist t₁ ht₁
    have hS := hSupportTrans t₁ ht₁ t₂ ht₂ (triCentroid t₁) (1 / 3) (1 / 3) (1 / 3)
      (hPt7InSet t₁ 6) hc₂ (by norm_num) (hPt7Comb t₁.1 t₁.2.1 t₁.2.2 6)
    have hSetEq := hThreeSetEq t₁.1 t₁.2.1 t₁.2.2 t₂.1 t₂.2.1 t₂.2.2 d01 d12 d20
      (hS.1 (by norm_num)) (hS.2.1 (by norm_num)) (hS.2.2 (by norm_num))
    exact hNoPillow t₁ ht₁ t₂ ht₂ hSetEq

  have hCentInj : ∀ t₁ ∈ K, ∀ t₂ ∈ K,
      triCentroid t₁ = triCentroid t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hEq
    exact hOpenInt t₁ ht₁ t₂ ht₂ (hEq ▸ hPt7InSet t₂ 6)

  have hCentNeVert : ∀ t₁ ∈ K, ∀ v ∈ annSurfVerts K, triCentroid t₁ ≠ v := by
    intro t₁ ht₁ v hv hEq
    obtain ⟨t₀, ht₀, hvt₀⟩ := (hMemVerts K v).mp hv
    have hv_in_set : v ∈ annTriSet t₀ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvt₀
      rcases hvt₀ with rfl | rfl | rfl
      · exact hPt7InSet t₀ 0
      · exact hPt7InSet t₀ 2
      · exact hPt7InSet t₀ 4
    have ht10 : t₁ = t₀ := hOpenInt t₁ ht₁ t₀ ht₀ (hEq ▸ hv_in_set)
    subst t₀
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvt₀
    rcases hvt₀ with rfl | rfl | rfl
    · exact hPt7Ne t₁.1 t₁.2.1 t₁.2.2 (hNC_all t₁ ht₁) 6 0 (by decide) hEq
    · exact hPt7Ne t₁.1 t₁.2.1 t₁.2.2 (hNC_all t₁ ht₁) 6 2 (by decide) hEq
    · exact hPt7Ne t₁.1 t₁.2.1 t₁.2.2 (hNC_all t₁ ht₁) 6 4 (by decide) hEq

  have hMidNeCent : ∀ t₁ ∈ K, ∀ p ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3),
      ∀ q ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3), p ≠ q →
      ∀ t₂ ∈ K, (1 / 2 : ℝ) • (p + q) ≠ triCentroid t₂ := by
    intro t₁ ht₁ p hp q hq hpq t₂ ht₂ hEq
    have hk_ex : ∃ k : Fin 7, k ≠ 6 ∧ (1 / 2 : ℝ) • (p + q) = pt7 t₁.1 t₁.2.1 t₁.2.2 k := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨5, by decide,
          show (1 / 2 : ℝ) • (t₁.1 + t₁.2.2) = (1 / 2 : ℝ) • (t₁.2.2 + t₁.1) by rw [add_comm]⟩
      · exact ⟨1, by decide,
          show (1 / 2 : ℝ) • (t₁.2.1 + t₁.1) = (1 / 2 : ℝ) • (t₁.1 + t₁.2.1) by rw [add_comm]⟩
      · exact absurd rfl hpq
      · exact ⟨3, by decide, rfl⟩
      · exact ⟨5, by decide, rfl⟩
      · exact ⟨3, by decide,
          show (1 / 2 : ℝ) • (t₁.2.2 + t₁.2.1) = (1 / 2 : ℝ) • (t₁.2.1 + t₁.2.2) by rw [add_comm]⟩
      · exact absurd rfl hpq
    obtain ⟨k, hk_ne, hm_eq⟩ := hk_ex
    have hm_in : (1 / 2 : ℝ) • (p + q) ∈ annTriSet t₁ := hm_eq ▸ hPt7InSet t₁ k
    have ht21 : t₂ = t₁ := hOpenInt t₂ ht₂ t₁ ht₁ (hEq ▸ hm_in)
    subst t₂
    exact hk_ne (hPt7Inj t₁.1 t₁.2.1 t₁.2.2 (hNC_all t₁ ht₁) k 6 (hm_eq.symm.trans hEq))

  
  have hCentRot : ∀ p₀ p₁ p₂ : R3,
      triCentroid (p₁, p₂, p₀) = triCentroid (p₀, p₁, p₂) := by
    intro p₀ p₁ p₂
    ext i
    simp only [triCentroid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hRotSubdiv : ∀ p₀ p₁ p₂ z : R3,
      (annLinkArrows (sreBarySubdivTri (p₁, p₂, p₀)) z).Perm
        (annLinkArrows (sreBarySubdivTri (p₀, p₁, p₂)) z) := by
    intro p₀ p₁ p₂ z
    let c := triCentroid (p₀, p₁, p₂)
    let m01 := (1 / 2 : ℝ) • (p₀ + p₁)
    let m12 := (1 / 2 : ℝ) • (p₁ + p₂)
    let m20 := (1 / 2 : ℝ) • (p₂ + p₀)
    let A : List AnnTri3 := [(p₀, m01, c), (m01, p₁, c)]
    let B : List AnnTri3 := [(p₁, m12, c), (m12, p₂, c), (p₂, m20, c), (m20, p₀, c)]
    have h1 : sreBarySubdivTri (p₀, p₁, p₂) = A ++ B := rfl
    have h2 : sreBarySubdivTri (p₁, p₂, p₀) = B ++ A := by
      dsimp only [sreBarySubdivTri, A, B, c, m01, m12, m20]
      rw [hCentRot p₀ p₁ p₂]
      rfl
    rw [h1, h2]
    dsimp only [annLinkArrows]
    rw [List.filterMap_append, List.filterMap_append]
    exact List.perm_append_comm

  have hArrowsSubdivFlat : ∀ (L : List AnnTri3) (z : R3),
      annLinkArrows (sreBarySubdivSurf L) z =
        L.flatMap (fun t => annLinkArrows (sreBarySubdivTri t) z) := by
    intro L z
    dsimp only [sreBarySubdivSurf, annLinkArrows]
    exact List.filterMap_flatMap

  have hFilterMapSingletonFlat : ∀ {α β : Type} (f : α → Option β) (L : List α),
      L.flatMap (fun a => List.filterMap f [a]) = List.filterMap f L := by
    intro α β f L
    induction L with
    | nil => rfl
    | cons a as ih =>
        rw [List.flatMap_cons, ih, ← List.filterMap_append]
        rfl

  have hArrowsSingleFlat : ∀ (L : List AnnTri3) (z : R3),
      L.flatMap (fun t => annLinkArrows [t] z) = annLinkArrows L z :=
    fun L z => hFilterMapSingletonFlat _ L

  have hFlatMapPerm : ∀ {α β : Type} (L : List α) (f g : α → List β),
      (∀ a ∈ L, (f a).Perm (g a)) → (L.flatMap f).Perm (L.flatMap g) := by
    intro α β L f g
    induction L with
    | nil => intro _; exact List.Perm.refl []
    | cons a as ih =>
        intro hfg
        simp only [List.flatMap_cons]
        exact (hfg a List.mem_cons_self).append
          (ih fun x hx => hfg x (List.mem_cons_of_mem a hx))

  have hPermFlatMapRight : ∀ {α β : Type} {L₁ L₂ : List α} (g : α → List β),
      L₁.Perm L₂ → (L₁.flatMap g).Perm (L₂.flatMap g) := by
    intro α β L₁ L₂ g hP
    induction hP with
    | nil => exact List.Perm.refl []
    | cons e _ ih =>
        simp only [List.flatMap_cons]
        exact List.Perm.append_left (g e) ih
    | swap e₁ e₂ rest =>
        simp only [List.flatMap_cons, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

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

  have hMidSelf : ∀ a b : R3, (1 / 2 : ℝ) • (a + b) = a ↔ b = a := by
    intro a b
    constructor
    · intro h
      ext i
      have hi := congrArg (fun p : R3 => p i) h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      linarith
    · rintro rfl
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

  have hMidInj : ∀ v u₁ u₂ : R3,
      (1 / 2 : ℝ) • (v + u₁) = (1 / 2 : ℝ) • (v + u₂) → u₁ = u₂ := by
    intro v u₁ u₂ h
    ext i
    have hi := congrArg (fun p : R3 => p i) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    linarith

  
  have hStratum0 : ∀ v ∈ annSurfVerts K,
      IsValidVertexFan (annLinkArrows (sreBarySubdivSurf K) v) v := by
    intro v hv
    let midV : R3 → R3 := fun u => (1 / 2 : ℝ) • (v + u)
    let expandOld : R3 × R3 → List (R3 × R3) := fun e =>
      [(midV e.1, (1 / 3 : ℝ) • (v + e.1 + e.2)),
       ((1 / 3 : ℝ) • (v + e.1 + e.2), midV e.2)]
    let spliceOldStep : R3 × R3 → List R3 := fun e =>
      [midV e.1, (1 / 3 : ℝ) • (v + e.1 + e.2)]

    have hCanOld : ∀ x y : R3, ¬ Collinear ℝ ({v, x, y} : Set R3) →
        annLinkArrows (sreBarySubdivTri (v, x, y)) v = expandOld (x, y) := by
      intro x y hNC
      have h01 : v ≠ (1 / 2 : ℝ) • (v + x) := hPt7Ne v x y hNC 0 1 (by decide)
      have h02 : v ≠ x := hPt7Ne v x y hNC 0 2 (by decide)
      have h03 : v ≠ (1 / 2 : ℝ) • (x + y) := hPt7Ne v x y hNC 0 3 (by decide)
      have h04 : v ≠ y := hPt7Ne v x y hNC 0 4 (by decide)
      have h05 : v ≠ (1 / 2 : ℝ) • (y + v) := hPt7Ne v x y hNC 0 5 (by decide)
      have h06 : v ≠ triCentroid (v, x, y) := hPt7Ne v x y hNC 0 6 (by decide)
      dsimp only [sreBarySubdivTri, annLinkArrows, expandOld, midV]
      simp only [List.filterMap_cons, List.filterMap_nil, decide_eq_true_eq,
        h01, h02, h03, h04, h05, h06, ↓reduceIte]
      dsimp only [triCentroid]
      rw [add_comm y v]

    have hTriPermOld : ∀ t ∈ K,
        (annLinkArrows (sreBarySubdivTri t) v).Perm
          ((annLinkArrows [t] v).flatMap expandOld) := by
      rintro ⟨p₀, p₁, p₂⟩ ht
      have hNC := hNC_all (p₀, p₁, p₂) ht
      by_cases e0 : v = p₀
      · subst p₀
        have hR : annLinkArrows [(v, p₁, p₂)] v = [(p₁, p₂)] := by
          dsimp only [annLinkArrows]; simp
        rw [hR, List.flatMap_singleton, hCanOld p₁ p₂ hNC]
      · by_cases e1 : v = p₁
        · subst p₁
          have hR : annLinkArrows [(p₀, v, p₂)] v = [(p₂, p₀)] := by
            dsimp only [annLinkArrows]; simp [e0]
          have hNC1 : ¬ Collinear ℝ ({v, p₂, p₀} : Set R3) := by
            have hSet : ({v, p₂, p₀} : Set R3) = {p₀, v, p₂} := by
              ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            rwa [hSet]
          rw [hR, List.flatMap_singleton, ← hCanOld p₂ p₀ hNC1]
          exact (hRotSubdiv p₀ v p₂ v).symm
        · by_cases e2 : v = p₂
          · subst p₂
            have hR : annLinkArrows [(p₀, p₁, v)] v = [(p₀, p₁)] := by
              dsimp only [annLinkArrows]; simp [e0, e1]
            have hNC2 : ¬ Collinear ℝ ({v, p₀, p₁} : Set R3) := by
              have hSet : ({v, p₀, p₁} : Set R3) = {p₀, p₁, v} := by
                ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              rwa [hSet]
            rw [hR, List.flatMap_singleton, ← hCanOld p₀ p₁ hNC2]
            exact (hRotSubdiv p₀ p₁ v v).symm.trans (hRotSubdiv p₁ v p₀ v).symm
          · have hR : annLinkArrows [(p₀, p₁, p₂)] v = [] := by
              dsimp only [annLinkArrows]; simp [e0, e1, e2]
            have hL : annLinkArrows (sreBarySubdivTri (p₀, p₁, p₂)) v = [] := by
              dsimp only [annLinkArrows]
              rw [List.filterMap_eq_nil_iff]
              intro τ hτ
              have hne : ∀ q ∈ ([τ.1, τ.2.1, τ.2.2] : List R3), v ≠ q := by
                intro q hq hEq
                have hv_in : v ∈ annTriSet (p₀, p₁, p₂) :=
                  hEq ▸ hSubTriVertInSet (p₀, p₁, p₂) τ hτ q hq
                have hv_V := hVertRig v hv (p₀, p₁, p₂) ht hv_in
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_V
                rcases hv_V with h0 | h1 | h2
                · exact e0 h0
                · exact e1 h1
                · exact e2 h2
              simp [hne τ.1 (by simp), hne τ.2.1 (by simp), hne τ.2.2 (by simp)]
            rw [hL, hR]; simp

    have hSurfPermOld :
        (annLinkArrows (sreBarySubdivSurf K) v).Perm
          ((annLinkArrows K v).flatMap expandOld) := by
      rw [hArrowsSubdivFlat K v]
      have h1 := hFlatMapPerm K
        (fun t => annLinkArrows (sreBarySubdivTri t) v)
        (fun t => (annLinkArrows [t] v).flatMap expandOld)
        hTriPermOld
      rw [← List.flatMap_assoc, hArrowsSingleFlat K v] at h1
      exact h1

    let headOr : List R3 → R3 → R3 := fun L z =>
      match L with
      | [] => z
      | x :: _ => x

    have hChainHeadOld : ∀ (L : List R3) (z : R3),
        ∃ tail : List R3,
          (adjPairs (L ++ [z])).flatMap spliceOldStep ++ [midV z] =
            midV (headOr L z) :: tail := by
      intro L z
      cases L with
      | nil => exact ⟨[], by simp [adjPairs, headOr]⟩
      | cons x xs =>
          cases xs <;> simp [adjPairs, spliceOldStep, headOr]

    have hChainSplicingOld : ∀ (L : List R3) (z : R3),
        adjPairs ((adjPairs (L ++ [z])).flatMap spliceOldStep ++ [midV z]) =
          (adjPairs (L ++ [z])).flatMap expandOld := by
      intro L z
      induction L with
      | nil => simp [adjPairs]
      | cons x xs ih =>
          let y : R3 := headOr xs z
          have hPairCons : adjPairs ((x :: xs) ++ [z]) = (x, y) :: adjPairs (xs ++ [z]) := by
            cases xs <;> rfl
          rw [hPairCons, List.flatMap_cons, List.flatMap_cons, List.append_assoc]
          obtain ⟨tail, hHead⟩ := hChainHeadOld xs z
          have hLHS : adjPairs (spliceOldStep (x, y) ++
                ((adjPairs (xs ++ [z])).flatMap spliceOldStep ++ [midV z])) =
              expandOld (x, y) ++
                adjPairs ((adjPairs (xs ++ [z])).flatMap spliceOldStep ++ [midV z]) := by
            rw [hHead]
            rfl
          rw [hLHS, ih]

    have hArrowInfo : ∀ x y : R3, (x, y) ∈ annLinkArrows K v →
        ∃ t ∈ K,
          annLinkArrows [t] v = [(x, y)] ∧
          v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          x ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          y ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
          v ≠ x ∧ x ≠ y ∧ y ≠ v ∧
          (1 / 3 : ℝ) • (v + x + y) = triCentroid t := by
      intro x y hxy
      dsimp only [annLinkArrows] at hxy
      rcases List.mem_filterMap.mp hxy with ⟨t, ht, hOpt⟩
      obtain ⟨d01, d12, d20⟩ := hDist t ht
      by_cases e0 : v = t.1
      · rw [hDecT _ _ e0] at hOpt
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOpt
        rcases hOpt with ⟨rfl, rfl⟩
        refine ⟨t, ht, ?_, by simp [e0], by simp, by simp, e0 ▸ d01, d12, e0 ▸ d20, ?_⟩
        · dsimp only [annLinkArrows]
          rw [List.filterMap_cons, List.filterMap_nil, hDecT _ _ e0]
          rfl
        · rw [e0]; rfl
      · by_cases e1 : v = t.2.1
        · rw [hDecF _ _ e0, hDecT _ _ e1] at hOpt
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOpt
          rcases hOpt with ⟨rfl, rfl⟩
          refine ⟨t, ht, ?_, by simp [e1], by simp, by simp, e1 ▸ d12, d20, e1 ▸ d01, ?_⟩
          · dsimp only [annLinkArrows]
            rw [List.filterMap_cons, List.filterMap_nil, hDecF _ _ e0, hDecT _ _ e1]
            rfl
          · rw [e1]
            ext i; simp only [triCentroid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        · by_cases e2 : v = t.2.2
          · rw [hDecF _ _ e0, hDecF _ _ e1, hDecT _ _ e2] at hOpt
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOpt
            rcases hOpt with ⟨rfl, rfl⟩
            refine ⟨t, ht, ?_, by simp [e2], by simp, by simp, e2 ▸ d20, d01, e2 ▸ d12, ?_⟩
            · dsimp only [annLinkArrows]
              rw [List.filterMap_cons, List.filterMap_nil, hDecF _ _ e0, hDecF _ _ e1, hDecT _ _ e2]
              rfl
            · rw [e2]
              ext i; simp only [triCentroid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · rw [hDecF _ _ e0, hDecF _ _ e1, hDecF _ _ e2] at hOpt
            simp at hOpt

    have hStepNodup : ∀ e ∈ annLinkArrows K v, (spliceOldStep e).Nodup := by
      rintro ⟨x, y⟩ he
      obtain ⟨t, ht, _, hv_t, hx_t, _, hvx, _, _, hc_eq⟩ := hArrowInfo x y he
      dsimp only [spliceOldStep, midV]
      rw [hc_eq]
      exact List.nodup_cons.mpr
        ⟨by simp only [List.mem_singleton]; exact hMidNeCent t ht v hv_t x hx_t hvx t ht,
         List.nodup_singleton _⟩

    have hFlatLen2 : ∀ L : List (R3 × R3),
        (L.flatMap spliceOldStep).length = 2 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons e es ih =>
          rw [List.flatMap_cons, List.length_append, ih]
          dsimp only [spliceOldStep]
          simp only [List.length_cons, List.length_nil]
          omega

    obtain ⟨us, hNodup_us, _, hBranch⟩ := hFans v hv
    rcases hBranch with ⟨hk, hPerm⟩ | ⟨hk, hPerm⟩
    · 
      have hPos : 0 < us.length := by omega
      let u₀ : R3 := us[0]'hPos
      let P : List (R3 × R3) := adjPairs (us ++ [u₀])
      have hPermP : (annLinkArrows K v).Perm P := by
        dsimp only [P]
        rwa [← hCycEq us hPos]
      let us' : List R3 := P.flatMap spliceOldStep
      have hLenP : P.length = us.length := by simp [P, adjPairs]
      have hk' : 3 ≤ us'.length := by
        have h2 := hFlatLen2 P
        dsimp only [us']; omega
      have hus'_head : us'[0]'(by omega) = midV u₀ := by
        have hHeadGen : ∀ (L : List R3) (h3 : 3 ≤ L.length)
            (h0 : 0 < ((adjPairs (L ++ [L[0]'(by omega)])).flatMap spliceOldStep).length),
            ((adjPairs (L ++ [L[0]'(by omega)])).flatMap spliceOldStep)[0]'h0 =
              midV (L[0]'(by omega)) := by
          rintro (_ | ⟨w₀, _ | ⟨w₁, rest⟩⟩) h3 h0
          · simp at h3
          · simp at h3
          · rfl
        exact hHeadGen us hk (by change 0 < us'.length; omega)
      have hPermOut : (annLinkArrows (sreBarySubdivSurf K) v).Perm
          ((List.finRange us'.length).map fun i =>
            (us'[i.val]'i.isLt,
             us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
        rw [hCycEq us' (by omega), hus'_head]
        dsimp only [us', P]
        rw [hChainSplicingOld us u₀]
        exact hSurfPermOld.trans (hPermFlatMapRight expandOld hPermP)
      have hv_not_us' : v ∉ us' := by
        intro hv_in
        rcases List.mem_flatMap.mp hv_in with ⟨⟨x, y⟩, hxyP, hv_step⟩
        have hxyK : (x, y) ∈ annLinkArrows K v := hPermP.symm.subset hxyP
        obtain ⟨t, ht, _, _, _, _, hvx, _, _, hc_eq⟩ := hArrowInfo x y hxyK
        simp only [spliceOldStep, midV, List.mem_cons, List.not_mem_nil, or_false] at hv_step
        rcases hv_step with hv_mid | hv_cent
        · exact hvx ((hMidSelf v x).mp hv_mid.symm).symm
        · rw [hc_eq] at hv_cent
          exact hCentNeVert t ht v hv hv_cent.symm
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
          let cycPairs : List (R3 × R3) :=
            (List.finRange us.length).map fun i =>
              (us[i.val]'i.isLt,
               us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
          have hEqCyc : P = cycPairs := (hCycEq us hPos).symm
          simp [hEqCyc, cycPairs]
        have hArr₁ : P[i₁]'hi₁ ∈ annLinkArrows K v := hPermP.symm.subset (List.getElem_mem hi₁)
        have hArr₂ : P[i₂]'hi₂ ∈ annLinkArrows K v := hPermP.symm.subset (List.getElem_mem hi₂)
        rw [hPi i₁ hi₁] at hArr₁ hz₁
        rw [hPi i₂ hi₂] at hArr₂ hz₂
        obtain ⟨t₁, ht₁, hS₁, hv₁, hx₁, _, hvx₁, _, _, hc₁⟩ := hArrowInfo _ _ hArr₁
        obtain ⟨t₂, ht₂, hS₂, hv₂, hx₂, _, hvx₂, _, _, hc₂⟩ := hArrowInfo _ _ hArr₂
        simp only [spliceOldStep, midV, hc₁, List.mem_cons, List.not_mem_nil, or_false] at hz₁
        simp only [spliceOldStep, midV, hc₂, List.mem_cons, List.not_mem_nil, or_false] at hz₂
        rcases hz₁ with rfl | rfl <;> rcases hz₂ with hEq | hEq
        · have hij := (hNodup_us.getElem_inj_iff).mp (hMidInj v _ _ hEq)
          omega
        · exact hMidNeCent t₁ ht₁ v hv₁ _ hx₁ hvx₁ t₂ ht₂ hEq
        · exact hMidNeCent t₂ ht₂ v hv₂ _ hx₂ hvx₂ t₁ ht₁ hEq.symm
        · have htEq : t₁ = t₂ := hCentInj t₁ ht₁ t₂ ht₂ hEq
          rw [htEq] at hS₁
          have hPairEq := hS₁.symm.trans hS₂
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hPairEq
          have hij := (hNodup_us.getElem_inj_iff).mp hPairEq.1
          omega
      exact ⟨us', hNodup_us', hv_not_us', Or.inl ⟨hk', hPermOut⟩⟩
    · 
      have hNeNil : us ≠ [] := by intro he; simp [he] at hk
      let L₀ : List R3 := us.dropLast
      let z_last : R3 := us.getLast hNeNil
      have hDrop : L₀ ++ [z_last] = us := List.dropLast_append_getLast hNeNil
      let Q : List (R3 × R3) := adjPairs us
      have hPermQ : (annLinkArrows K v).Perm Q := by
        dsimp only [Q]
        rwa [← hAdjEq us]
      let us' : List R3 := Q.flatMap spliceOldStep ++ [midV z_last]
      have hLenQ : Q.length = us.length - 1 := by simp [Q, adjPairs]
      have hk' : 2 ≤ us'.length := by
        have h2 := hFlatLen2 Q
        simp only [us', List.length_append, List.length_singleton]
        omega
      have hPermOut : (annLinkArrows (sreBarySubdivSurf K) v).Perm
          ((List.finRange (us'.length - 1)).map fun i =>
            (us'[i.val]'(by omega), us'[i.val + 1]'(by omega))) := by
        rw [hAdjEq us']
        have hSpliced : adjPairs us' = Q.flatMap expandOld := by
          dsimp only [us', Q]
          rw [← hDrop]
          exact hChainSplicingOld L₀ z_last
        rw [hSpliced]
        exact hSurfPermOld.trans (hPermFlatMapRight expandOld hPermQ)
      have hz_eq_idx : z_last = us[us.length - 1]'(by omega) := List.getLast_eq_getElem hNeNil
      have hQi : ∀ r (hr : r < Q.length),
          Q[r]'hr = (us[r]'(by omega), us[r + 1]'(by omega)) := by
        intro r hr; simp [Q, adjPairs]
      have hLastArr : (us[us.length - 2]'(by omega), z_last) ∈ annLinkArrows K v := by
        have hidx : us.length - 2 < Q.length := by omega
        have hMemQ : Q[us.length - 2]'hidx ∈ Q := List.getElem_mem hidx
        rw [hQi (us.length - 2) hidx] at hMemQ
        have hEqIdx : us[us.length - 2 + 1]'(by omega) = z_last := by
          rw [hz_eq_idx]; congr 1; omega
        rw [hEqIdx] at hMemQ
        exact hPermQ.symm.subset hMemQ
      obtain ⟨t_last, ht_last, _, hv_last, _, hz_last_t, _, _, hzv_last, _⟩ :=
        hArrowInfo _ _ hLastArr
      have hv_not_us' : v ∉ us' := by
        intro hv_in
        rcases List.mem_append.mp hv_in with hv_flat | hv_end
        · rcases List.mem_flatMap.mp hv_flat with ⟨⟨x, y⟩, hxyQ, hv_step⟩
          have hxyK : (x, y) ∈ annLinkArrows K v := hPermQ.symm.subset hxyQ
          obtain ⟨t, ht, _, _, _, _, hvx, _, _, hc_eq⟩ := hArrowInfo x y hxyK
          simp only [spliceOldStep, midV, List.mem_cons, List.not_mem_nil, or_false] at hv_step
          rcases hv_step with hv_mid | hv_cent
          · exact hvx ((hMidSelf v x).mp hv_mid.symm).symm
          · rw [hc_eq] at hv_cent
            exact hCentNeVert t ht v hv hv_cent.symm
        · simp only [List.mem_singleton, midV] at hv_end
          exact hzv_last ((hMidSelf v z_last).mp hv_end.symm)
      have hNodup_flat : (Q.flatMap spliceOldStep).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun e he => hStepNodup e (hPermQ.symm.subset he), ?_⟩
        rw [List.pairwise_iff_getElem]
        intro i₁ i₂ hi₁ hi₂ hlt
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro z hz₁ hz₂
        have hArr₁ : Q[i₁]'hi₁ ∈ annLinkArrows K v := hPermQ.symm.subset (List.getElem_mem hi₁)
        have hArr₂ : Q[i₂]'hi₂ ∈ annLinkArrows K v := hPermQ.symm.subset (List.getElem_mem hi₂)
        rw [hQi i₁ hi₁] at hArr₁ hz₁
        rw [hQi i₂ hi₂] at hArr₂ hz₂
        obtain ⟨t₁, ht₁, hS₁, hv₁, hx₁, _, hvx₁, _, _, hc₁⟩ := hArrowInfo _ _ hArr₁
        obtain ⟨t₂, ht₂, hS₂, hv₂, hx₂, _, hvx₂, _, _, hc₂⟩ := hArrowInfo _ _ hArr₂
        simp only [spliceOldStep, midV, hc₁, List.mem_cons, List.not_mem_nil, or_false] at hz₁
        simp only [spliceOldStep, midV, hc₂, List.mem_cons, List.not_mem_nil, or_false] at hz₂
        rcases hz₁ with rfl | rfl <;> rcases hz₂ with hEq | hEq
        · have hij := (hNodup_us.getElem_inj_iff).mp (hMidInj v _ _ hEq)
          omega
        · exact hMidNeCent t₁ ht₁ v hv₁ _ hx₁ hvx₁ t₂ ht₂ hEq
        · exact hMidNeCent t₂ ht₂ v hv₂ _ hx₂ hvx₂ t₁ ht₁ hEq.symm
        · have htEq : t₁ = t₂ := hCentInj t₁ ht₁ t₂ ht₂ hEq
          rw [htEq] at hS₁
          have hPairEq := hS₁.symm.trans hS₂
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hPairEq
          have hij := (hNodup_us.getElem_inj_iff).mp hPairEq.1
          omega
      have hNodup_us' : us'.Nodup := by
        dsimp only [us']
        rw [List.nodup_append]
        refine ⟨hNodup_flat, List.nodup_singleton _, ?_⟩
        intro z hz_flat b' hz_end hEq_zb
        subst b'
        simp only [List.mem_singleton] at hz_end
        subst z
        rcases List.mem_flatMap.mp hz_flat with ⟨e, heQ, hz_step⟩
        rcases List.mem_iff_getElem.mp heQ with ⟨r, hr, rfl⟩
        have hArr_r : Q[r]'hr ∈ annLinkArrows K v := hPermQ.symm.subset (List.getElem_mem hr)
        rw [hQi r hr] at hArr_r hz_step
        obtain ⟨t_r, ht_r, _, _, _, _, _, _, _, hc_r⟩ := hArrowInfo _ _ hArr_r
        simp only [spliceOldStep, midV, hc_r, List.mem_cons, List.not_mem_nil, or_false] at hz_step
        rcases hz_step with hEq_mid | hEq_cent
        · have heq_u : us[r]'(by omega) = us[us.length - 1]'(by omega) := by
            rw [← hz_eq_idx]
            exact hMidInj v _ _ hEq_mid.symm
          have hr_eq := (hNodup_us.getElem_inj_iff).mp heq_u
          omega
        · exact hMidNeCent t_last ht_last v hv_last z_last hz_last_t hzv_last.symm t_r ht_r
            hEq_cent
      exact ⟨us', hNodup_us', hv_not_us', Or.inr ⟨hk', hPermOut⟩⟩

  
  have hStratum1 : ∀ a b : R3, (a, b) ∈ annDirEdges K →
      IsValidVertexFan
        (annLinkArrows (sreBarySubdivSurf K) ((1 / 2 : ℝ) • (a + b)))
        ((1 / 2 : ℝ) • (a + b)) := by
    intro a b hab_edge
    let m : R3 := (1 / 2 : ℝ) • (a + b)
    let triEdges : AnnTri3 → List (R3 × R3) := fun t =>
      [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

    have hCanMid : ∀ u w r : R3, ¬ Collinear ℝ ({u, w, r} : Set R3) →
        (annLinkArrows (sreBarySubdivTri (u, w, r)) ((1 / 2 : ℝ) • (u + w))).Perm
          [(w, triCentroid (u, w, r)), (triCentroid (u, w, r), u)] := by
      intro u w r hNC
      have h10 : (1 / 2 : ℝ) • (u + w) ≠ u := hPt7Ne u w r hNC 1 0 (by decide)
      have h12 : (1 / 2 : ℝ) • (u + w) ≠ w := hPt7Ne u w r hNC 1 2 (by decide)
      have h13 : (1 / 2 : ℝ) • (u + w) ≠ (1 / 2 : ℝ) • (w + r) := hPt7Ne u w r hNC 1 3 (by decide)
      have h14 : (1 / 2 : ℝ) • (u + w) ≠ r := hPt7Ne u w r hNC 1 4 (by decide)
      have h15 : (1 / 2 : ℝ) • (u + w) ≠ (1 / 2 : ℝ) • (r + u) := hPt7Ne u w r hNC 1 5 (by decide)
      have h16 : (1 / 2 : ℝ) • (u + w) ≠ triCentroid (u, w, r) := hPt7Ne u w r hNC 1 6 (by decide)
      have hEval : annLinkArrows (sreBarySubdivTri (u, w, r)) ((1 / 2 : ℝ) • (u + w)) =
          [(triCentroid (u, w, r), u), (w, triCentroid (u, w, r))] := by
        dsimp only [sreBarySubdivTri, annLinkArrows]
        simp only [List.filterMap_cons, List.filterMap_nil, decide_eq_true_eq,
          h10, h12, h13, h14, h15, h16, ↓reduceIte]
      rw [hEval]
      exact List.Perm.swap _ _ []

    have hTriMid : ∀ t ∈ K, ∀ u w : R3, (u, w) ∈ triEdges t →
        (annLinkArrows (sreBarySubdivTri t) ((1 / 2 : ℝ) • (u + w))).Perm
          [(w, triCentroid t), (triCentroid t, u)] := by
      rintro ⟨p₀, p₁, p₂⟩ ht u w huv
      have hNC := hNC_all (p₀, p₁, p₂) ht
      simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hCanMid u w p₂ hNC
      · have hNC1 : ¬ Collinear ℝ ({u, w, p₀} : Set R3) := by
          have hSet : ({u, w, p₀} : Set R3) = {p₀, u, w} := by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rwa [hSet]
        rw [← hCentRot p₀ u w]
        exact (hRotSubdiv p₀ u w _).symm.trans (hCanMid u w p₀ hNC1)
      · have hNC2 : ¬ Collinear ℝ ({u, w, p₁} : Set R3) := by
          have hSet : ({u, w, p₁} : Set R3) = {w, p₁, u} := by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rwa [hSet]
        rw [hCentRot u w p₁]
        exact (hRotSubdiv u w p₁ _).trans (hCanMid u w p₁ hNC2)

    rcases List.mem_flatMap.mp hab_edge with ⟨t_pos_raw, ht_pos_raw, hab_raw⟩
    rcases List.mem_iff_getElem.mp ht_pos_raw with ⟨idx_p, hidx_p_lt, hEq_tpos⟩
    let i_pos : Fin K.length := ⟨idx_p, hidx_p_lt⟩
    let t_pos : AnnTri3 := K[i_pos.val]'i_pos.isLt
    have ht_pos : t_pos ∈ K := List.getElem_mem i_pos.isLt
    have hab_tpos : (a, b) ∈ triEdges t_pos := by
      dsimp only [t_pos, triEdges]; rwa [hEq_tpos]
    have ha_tpos : a ∈ ({t_pos.1, t_pos.2.1, t_pos.2.2} : Set R3) := by
      simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab_tpos
      rcases hab_tpos with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    have hb_tpos : b ∈ ({t_pos.1, t_pos.2.1, t_pos.2.2} : Set R3) := by
      simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab_tpos
      rcases hab_tpos with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hab_ne : a ≠ b := by
      obtain ⟨d01, d12, d20⟩ := hDist t_pos ht_pos
      simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab_tpos
      rcases hab_tpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact d01
      · exact d12
      · exact d20
    have ha_V : a ∈ annSurfVerts K :=
      (hMemVerts K a).mpr ⟨t_pos, ht_pos,
        by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using ha_tpos⟩
    have hb_V : b ∈ annSurfVerts K :=
      (hMemVerts K b).mpr ⟨t_pos, ht_pos,
        by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hb_tpos⟩

    have hInactiveMid : ∀ t ∈ K, (a, b) ∉ triEdges t → (b, a) ∉ triEdges t →
        annLinkArrows (sreBarySubdivTri t) m = [] := by
      rintro ⟨p₀, p₁, p₂⟩ ht hnab hnba
      dsimp only [annLinkArrows]
      rw [List.filterMap_eq_nil_iff]
      intro τ hτ
      have hm_ne : ∀ q ∈ ([τ.1, τ.2.1, τ.2.2] : List R3), m ≠ q := by
        intro q hq hEq
        have hm_in : m ∈ annTriSet (p₀, p₁, p₂) :=
          hEq ▸ hSubTriVertInSet (p₀, p₁, p₂) τ hτ q hq
        obtain ⟨ha_t, hb_t⟩ :=
          hOpenEdge t_pos ht_pos a ha_tpos b hb_tpos hab_ne (p₀, p₁, p₂) ht hm_in
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_t hb_t
        rcases ha_t with rfl | rfl | rfl <;> rcases hb_t with rfl | rfl | rfl
        · exact hab_ne rfl
        · exact hnab (by simp [triEdges])
        · exact hnba (by simp [triEdges])
        · exact hnba (by simp [triEdges])
        · exact hab_ne rfl
        · exact hnab (by simp [triEdges])
        · exact hnab (by simp [triEdges])
        · exact hnba (by simp [triEdges])
        · exact hab_ne rfl
      simp [hm_ne τ.1 (by simp), hm_ne τ.2.1 (by simp), hm_ne τ.2.2 (by simp)]

    let c_pos : R3 := triCentroid t_pos
    have hm_ne_a : m ≠ a := fun h => hab_ne.symm ((hMidSelf a b).mp h)
    have hm_ne_b : m ≠ b := fun h => by
      have hb_eq : (1 / 2 : ℝ) • (b + a) = b := by rw [add_comm]; exact h
      exact hab_ne ((hMidSelf b a).mp hb_eq)
    have hm_ne_cpos : m ≠ c_pos := hMidNeCent t_pos ht_pos a ha_tpos b hb_tpos hab_ne t_pos ht_pos
    have hcpos_ne_a : c_pos ≠ a := hCentNeVert t_pos ht_pos a ha_V
    have hcpos_ne_b : c_pos ≠ b := hCentNeVert t_pos ht_pos b hb_V

    by_cases hba_edge : (b, a) ∈ annDirEdges K
    · 
      rcases List.mem_flatMap.mp hba_edge with ⟨t_neg_raw, ht_neg_raw, hba_raw⟩
      rcases List.mem_iff_getElem.mp ht_neg_raw with ⟨idx_n, hidx_n_lt, hEq_tneg⟩
      let i_neg : Fin K.length := ⟨idx_n, hidx_n_lt⟩
      let t_neg : AnnTri3 := K[i_neg.val]'i_neg.isLt
      have ht_neg : t_neg ∈ K := List.getElem_mem i_neg.isLt
      have hba_tneg : (b, a) ∈ triEdges t_neg := by
        dsimp only [t_neg, triEdges]; rwa [hEq_tneg]
      have ht_ne : t_pos ≠ t_neg := by
        intro hEqT
        rw [← hEqT] at hba_tneg
        obtain ⟨d01, d12, d20⟩ := hDist t_pos ht_pos
        simp only [triEdges, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hab_tpos hba_tneg
        rcases hab_tpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hba_tneg with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact hab_ne e2
        · exact d20 e2.symm
        · exact d12 e1
        · exact d20 e1
        · exact hab_ne e2
        · exact d01 e2.symm
        · exact d12 e2.symm
        · exact d01 e1
        · exact hab_ne e2
      have hi_ne : i_pos ≠ i_neg := fun e => ht_ne (by dsimp only [t_pos, t_neg]; rw [e])
      have hSurfTwo : (annLinkArrows (sreBarySubdivSurf K) m).Perm
          (annLinkArrows (sreBarySubdivTri t_pos) m ++
           annLinkArrows (sreBarySubdivTri t_neg) m) := by
        rw [hArrowsSubdivFlat K m]
        refine hLoc2 K (fun t => annLinkArrows (sreBarySubdivTri t) m) i_pos i_neg hi_ne ?_
        intro j hj₁ hj₂
        refine hInactiveMid (K[j.val]'j.isLt) (List.getElem_mem j.isLt) ?_ ?_
        · intro hab_j
          have hEqT : K[j.val]'j.isLt = t_pos :=
            hFlatMapUniq hDirNodup (List.getElem_mem j.isLt) ht_pos hab_j hab_tpos
          exact hj₁ (Fin.ext ((hNodupK.getElem_inj_iff).mp hEqT))
        · intro hba_j
          have hEqT : K[j.val]'j.isLt = t_neg :=
            hFlatMapUniq hDirNodup (List.getElem_mem j.isLt) ht_neg hba_j hba_tneg
          exact hj₂ (Fin.ext ((hNodupK.getElem_inj_iff).mp hEqT))
      let c_neg : R3 := triCentroid t_neg
      have hm_ne_cneg : m ≠ c_neg := hMidNeCent t_pos ht_pos a ha_tpos b hb_tpos hab_ne t_neg ht_neg
      have hcneg_ne_a : c_neg ≠ a := hCentNeVert t_neg ht_neg a ha_V
      have hcneg_ne_b : c_neg ≠ b := hCentNeVert t_neg ht_neg b hb_V
      have hc_ne : c_pos ≠ c_neg := fun hEq => ht_ne (hCentInj t_pos ht_pos t_neg ht_neg hEq)
      have hP_pos : (annLinkArrows (sreBarySubdivTri t_pos) m).Perm
          [(b, c_pos), (c_pos, a)] := hTriMid t_pos ht_pos a b hab_tpos
      have hP_neg : (annLinkArrows (sreBarySubdivTri t_neg) m).Perm
          [(a, c_neg), (c_neg, b)] := by
        have hm_symm : m = (1 / 2 : ℝ) • (b + a) := by dsimp [m]; rw [add_comm]
        rw [hm_symm]
        exact hTriMid t_neg ht_neg b a hba_tneg
      let us : List R3 := [b, c_pos, a, c_neg]
      have hNod_us : us.Nodup := by
        dsimp only [us]
        simp [hcpos_ne_b.symm, hab_ne.symm, hcneg_ne_b.symm, hcpos_ne_a, hc_ne, hcneg_ne_a.symm]
      have hm_not_us : m ∉ us := by
        dsimp only [us]
        simp [hm_ne_b, hm_ne_cpos, hm_ne_a, hm_ne_cneg]
      refine ⟨us, hNod_us, hm_not_us, Or.inl ⟨by simp [us], ?_⟩⟩
      rw [hCycEq us (by simp [us])]
      have hCyc4 : adjPairs (us ++ [us[0]'(by simp [us])]) =
          [(b, c_pos), (c_pos, a)] ++ [(a, c_neg), (c_neg, b)] := rfl
      rw [hCyc4]
      exact hSurfTwo.trans (hP_pos.append hP_neg)
    · 
      have hSurfOne : annLinkArrows (sreBarySubdivSurf K) m =
          annLinkArrows (sreBarySubdivTri t_pos) m := by
        rw [hArrowsSubdivFlat K m]
        refine hLoc1 K (fun t => annLinkArrows (sreBarySubdivTri t) m) i_pos ?_
        intro j hj
        refine hInactiveMid (K[j.val]'j.isLt) (List.getElem_mem j.isLt) ?_ ?_
        · intro hab_j
          have hEqT : K[j.val]'j.isLt = t_pos :=
            hFlatMapUniq hDirNodup (List.getElem_mem j.isLt) ht_pos hab_j hab_tpos
          exact hj (Fin.ext ((hNodupK.getElem_inj_iff).mp hEqT))
        · intro hba_j
          exact hba_edge (List.mem_flatMap.mpr ⟨K[j.val]'j.isLt, List.getElem_mem j.isLt, hba_j⟩)
      let us : List R3 := [b, c_pos, a]
      have hNod_us : us.Nodup := by
        dsimp only [us]
        simp [hcpos_ne_b.symm, hab_ne.symm, hcpos_ne_a]
      have hm_not_us : m ∉ us := by
        dsimp only [us]
        simp [hm_ne_b, hm_ne_cpos, hm_ne_a]
      refine ⟨us, hNod_us, hm_not_us, Or.inr ⟨by simp [us], ?_⟩⟩
      rw [hSurfOne, hAdjEq us]
      exact hTriMid t_pos ht_pos a b hab_tpos

  
  have hStratum2 : ∀ t ∈ K,
      IsValidVertexFan
        (annLinkArrows (sreBarySubdivSurf K) (triCentroid t))
        (triCentroid t) := by
    intro t ht
    let c : R3 := triCentroid t
    rcases List.mem_iff_getElem.mp ht with ⟨idx₀, hidx₀_lt, hEq_t⟩
    let i₀ : Fin K.length := ⟨idx₀, hidx₀_lt⟩
    have hSurfCent : annLinkArrows (sreBarySubdivSurf K) c =
        annLinkArrows (sreBarySubdivTri t) c := by
      rw [hArrowsSubdivFlat K c, ← hEq_t]
      refine hLoc1 K (fun t' => annLinkArrows (sreBarySubdivTri t') c) i₀ ?_
      intro j hj
      have hne_t : K[j.val]'j.isLt ≠ t := by
        rw [← hEq_t]
        intro hEqK
        exact hj (Fin.ext ((hNodupK.getElem_inj_iff).mp hEqK))
      dsimp only [annLinkArrows]
      rw [List.filterMap_eq_nil_iff]
      intro τ hτ
      have hc_ne : ∀ q ∈ ([τ.1, τ.2.1, τ.2.2] : List R3), c ≠ q := by
        intro q hq hEqC
        have hc_in : c ∈ annTriSet (K[j.val]'j.isLt) :=
          hEqC ▸ hSubTriVertInSet (K[j.val]'j.isLt) τ hτ q hq
        exact hne_t (hOpenInt t ht (K[j.val]'j.isLt) (List.getElem_mem j.isLt) hc_in).symm
      simp [hc_ne τ.1 (by simp), hc_ne τ.2.1 (by simp), hc_ne τ.2.2 (by simp)]
    rcases t with ⟨p₀, p₁, p₂⟩
    have hNC := hNC_all (p₀, p₁, p₂) ht
    have h60 : c ≠ p₀ := hPt7Ne p₀ p₁ p₂ hNC 6 0 (by decide)
    have h61 : c ≠ (1 / 2 : ℝ) • (p₀ + p₁) := hPt7Ne p₀ p₁ p₂ hNC 6 1 (by decide)
    have h62 : c ≠ p₁ := hPt7Ne p₀ p₁ p₂ hNC 6 2 (by decide)
    have h63 : c ≠ (1 / 2 : ℝ) • (p₁ + p₂) := hPt7Ne p₀ p₁ p₂ hNC 6 3 (by decide)
    have h64 : c ≠ p₂ := hPt7Ne p₀ p₁ p₂ hNC 6 4 (by decide)
    have h65 : c ≠ (1 / 2 : ℝ) • (p₂ + p₀) := hPt7Ne p₀ p₁ p₂ hNC 6 5 (by decide)
    let m01 : R3 := (1 / 2 : ℝ) • (p₀ + p₁)
    let m12 : R3 := (1 / 2 : ℝ) • (p₁ + p₂)
    let m20 : R3 := (1 / 2 : ℝ) • (p₂ + p₀)
    have hEvalCent : annLinkArrows (sreBarySubdivTri (p₀, p₁, p₂)) c =
        [(p₀, m01), (m01, p₁), (p₁, m12), (m12, p₂), (p₂, m20), (m20, p₀)] := by
      dsimp only [c] at h60 h61 h62 h63 h64 h65 ⊢
      dsimp only [sreBarySubdivTri, annLinkArrows, m01, m12, m20]
      simp only [List.filterMap_cons, List.filterMap_nil, decide_eq_true_eq,
        h60, h61, h62, h63, h64, h65, ↓reduceIte]
    let idxs6 : List (Fin 7) := [0, 1, 2, 3, 4, 5]
    let us : List R3 := [p₀, m01, p₁, m12, p₂, m20]
    have hus_map : us = idxs6.map (pt7 p₀ p₁ p₂) := rfl
    have hNod_us : us.Nodup := by
      rw [hus_map]
      exact (by decide : idxs6.Nodup).map (fun j₁ j₂ h => hPt7Inj p₀ p₁ p₂ hNC j₁ j₂ h)
    have hc_not_us : c ∉ us := by
      rw [hus_map]
      intro hc_in
      rcases List.mem_map.mp hc_in with ⟨k, hk_mem, hk_eq⟩
      have hk6 : k = 6 := hPt7Inj p₀ p₁ p₂ hNC k 6 hk_eq
      subst k
      revert hk_mem
      decide
    refine ⟨us, hNod_us, hc_not_us, Or.inl ⟨by simp [us], ?_⟩⟩
    rw [hSurfCent, hEvalCent, hCycEq us (by simp [us])]
    exact List.Perm.refl _

  
  intro v hv
  obtain ⟨τ, hτ_sub, hv_τ⟩ := (hMemVerts (sreBarySubdivSurf K) v).mp hv
  dsimp only [sreBarySubdivSurf] at hτ_sub
  rcases List.mem_flatMap.mp hτ_sub with ⟨t, ht, hτ⟩
  obtain ⟨k, rfl⟩ := hSubTriClassify t τ hτ v hv_τ
  fin_cases k
  · exact hStratum0 t.1 ((hMemVerts K t.1).mpr ⟨t, ht, by simp⟩)
  · exact hStratum1 t.1 t.2.1 (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
  · exact hStratum0 t.2.1 ((hMemVerts K t.2.1).mpr ⟨t, ht, by simp⟩)
  · exact hStratum1 t.2.1 t.2.2 (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
  · exact hStratum0 t.2.2 ((hMemVerts K t.2.2).mpr ⟨t, ht, by simp⟩)
  · exact hStratum1 t.2.2 t.1 (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
  · exact hStratum2 t ht


theorem barysubdiv_bdry_chi_and_mid_doubled_cycle (K : List AnnTri3)
    (hOri : IsOrientedTriSurf2 K) :
    let K' := sreBarySubdivSurf K
    let splitMid : R3 × R3 → List (R3 × R3) :=
      fun e => [(e.1, (1 / 2 : ℝ) • (e.1 + e.2)), ((1 / 2 : ℝ) • (e.1 + e.2), e.2)]
    (annBdryEdges K').Perm ((annBdryEdges K).flatMap splitMid) ∧
    annBdryCarrier K' = annBdryCarrier K ∧
    annNegTwoChi K' = annNegTwoChi K ∧
    (∀ Q : List R3, 3 ≤ Q.length → Q.Nodup →
      (annBdryEdges K).Perm (compCycEdges Q) →
      (let P := sreMidDoubledCycle Q
       6 ≤ P.length ∧
       P.Nodup ∧
       compCycEdges P = (compCycEdges Q).flatMap splitMid ∧
       ((compRevCycEdges Q).flatMap splitMid).Perm (compRevCycEdges P))) :=
by
  intro K' splitMid
  obtain ⟨hKNodup, hDirNodup, hNonCol, hConf, hFans⟩ := hOri

  have hDecT : ∀ {P : Prop}, P → @decide P (Classical.propDecidable P) = true :=
    fun {P} h => @decide_eq_true P (Classical.propDecidable P) h
  have hDecF : ∀ {P : Prop}, ¬ P → @decide P (Classical.propDecidable P) = false :=
    fun {P} h => @decide_eq_false P (Classical.propDecidable P) h

  have hMemVerts : ∀ (S : List AnnTri3) (z : R3),
      z ∈ annSurfVerts S ↔ ∃ t ∈ S, z = t.1 ∨ z = t.2.1 ∨ z = t.2.2 := by
    intro S z
    dsimp only [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false]

  have hNodupVerts : ∀ S : List AnnTri3, (annSurfVerts S).Nodup := by
    intro S
    dsimp only [annSurfVerts]
    exact @List.nodup_dedup R3 (Classical.decEq R3) _

  
  
  
  have hColFromRel : ∀ (x y z : R3) (α β γ : ℝ),
      α ≠ 0 → α + β + γ = 0 → α • x + β • y + γ • z = 0 →
      Collinear ℝ ({x, y, z} : Set R3) := by
    intro x y z α β γ hα hsum hrel
    rw [collinear_iff_of_mem (show y ∈ ({x, y, z} : Set R3) by simp)]
    refine ⟨z - y, ?_⟩
    rintro p (rfl | rfl | rfl)
    · refine ⟨-γ / α, ?_⟩
      have hmul : α * (-γ / α) = -γ := by field_simp [hα]
      have hβ : β = -α - γ := by linarith
      have hw : α • (p - ((-γ / α) • (z - y) + y)) = 0 := by
        calc α • (p - ((-γ / α) • (z - y) + y))
            = α • p - (α * (-γ / α)) • (z - y) - α • y := by
                rw [smul_sub, smul_add, smul_smul, sub_add_eq_sub_sub]
          _ = α • p - (-γ) • (z - y) - α • y := by rw [hmul]
          _ = α • p + (-α - γ) • y + γ • z := by module
          _ = α • p + β • y + γ • z := by rw [hβ]
          _ = 0 := hrel
      have hw0 : p - ((-γ / α) • (z - y) + y) = 0 := by
        simpa [hw] using (inv_smul_smul₀ hα (p - ((-γ / α) • (z - y) + y))).symm
      exact sub_eq_zero.mp hw0
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

  have hTriDist : ∀ t ∈ K, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      apply hNonCol t ht
      refine (collinear_pair ℝ t.2.1 t.2.2).subset ?_
      rintro w (rfl | rfl | rfl) <;> simp [heq]
    · intro heq
      apply hNonCol t ht
      refine (collinear_pair ℝ t.1 t.2.2).subset ?_
      rintro w (rfl | rfl | rfl) <;> simp [heq]
    · intro heq
      apply hNonCol t ht
      refine (collinear_pair ℝ t.1 t.2.1).subset ?_
      rintro w (rfl | rfl | rfl) <;> simp [heq]

  have hEdgeEnds : ∀ e ∈ annDirEdges K,
      e.1 ≠ e.2 ∧ e.1 ∈ annSurfVerts K ∧ e.2 ∈ annSurfVerts K := by
    intro e he
    dsimp only [annDirEdges] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, het⟩
    have hd := hTriDist t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with rfl | rfl | rfl
    · exact ⟨hd.1, (hMemVerts K t.1).mpr ⟨t, ht, Or.inl rfl⟩,
        (hMemVerts K t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨hd.2.1, (hMemVerts K t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩,
        (hMemVerts K t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
    · exact ⟨hd.2.2, (hMemVerts K t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩,
        (hMemVerts K t.1).mpr ⟨t, ht, Or.inl rfl⟩⟩

  have hCombInTri : ∀ (t₁ : AnnTri3) (p q r : R3) (α β γ : ℝ),
      p ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      q ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      r ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • p + β • q + γ • r ∈ annTriSet t₁ := by
    intro t₁ p q r α β γ hp hq hr hα hβ hγ hsum
    have hp_in : p ∈ annTriSet t₁ := subset_convexHull ℝ _ hp
    have hq_in : q ∈ annTriSet t₁ := subset_convexHull ℝ _ hq
    have hr_in : r ∈ annTriSet t₁ := subset_convexHull ℝ _ hr
    have hConv : Convex ℝ (annTriSet t₁) := convex_convexHull ℝ _
    by_cases hβγ : β + γ = 0
    · have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have hα1 : α = 1 := by linarith
      simpa [hα1, hβ0, hγ0] using hp_in
    · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hβγ)
      let u : R3 := (β / (β + γ)) • q + (γ / (β + γ)) • r
      have hu_in : u ∈ annTriSet t₁ :=
        hConv hq_in hr_in (div_nonneg hβ (le_of_lt hβγ_pos))
          (div_nonneg hγ (le_of_lt hβγ_pos)) (by field_simp [ne_of_gt hβγ_pos])
      have hz_eq : α • p + (β + γ) • u = α • p + β • q + γ • r := by
        have hb1 : (β + γ) * (β / (β + γ)) = β := by field_simp [ne_of_gt hβγ_pos]
        have hc1 : (β + γ) * (γ / (β + γ)) = γ := by field_simp [ne_of_gt hβγ_pos]
        dsimp only [u]
        rw [smul_add, smul_smul, smul_smul, hb1, hc1, ← add_assoc]
      rw [← hz_eq]
      exact hConv hp_in hu_in hα (le_of_lt hβγ_pos) (by linarith)

  have hSupportSub : ∀ (t₁ t₂ : AnnTri3), t₁ ∈ K → t₂ ∈ K →
      ∀ (p q r : R3) (α β γ : ℝ),
        p ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
        q ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
        r ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) →
        ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ⊆ {p, q, r} →
        0 < α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        α • p + β • q + γ • r ∈ annTriSet t₂ →
        p ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
    intro t₁ t₂ ht₁ ht₂ p q r α β γ hp hq hr hsub₁ hα hβ hγ hsum hz₂
    by_contra hp_not
    let z : R3 := α • p + β • q + γ • r
    have hz₁ : z ∈ annTriSet t₁ := hCombInTri t₁ p q r α β γ hp hq hr (le_of_lt hα) hβ hγ hsum
    have hz_int : z ∈ annTriSet t₁ ∩ annTriSet t₂ := ⟨hz₁, hz₂⟩
    rw [hConf t₁ ht₁ t₂ ht₂] at hz_int
    have hInterSub :
        (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ⊆ {q, r} := by
      rintro w ⟨hw₁, hw₂⟩
      rcases hsub₁ hw₁ with rfl | hqr
      · exact False.elim (hp_not hw₂)
      · exact hqr
    have hz_seg : z ∈ segment ℝ q r := by
      simpa only [convexHull_pair] using convexHull_mono hInterSub hz_int
    rw [segment_eq_image] at hz_seg
    rcases hz_seg with ⟨θ, ⟨_, _⟩, hθ_eq⟩
    have hrel : α • p + (β - (1 - θ)) • q + (γ - θ) • r = 0 := by
      calc α • p + (β - (1 - θ)) • q + (γ - θ) • r
          = (α • p + β • q + γ • r) - ((1 - θ) • q + θ • r) := by module
        _ = z - z := by dsimp only [z] at hθ_eq ⊢; rw [hθ_eq]
        _ = 0 := sub_self z
    exact hNonCol t₁ ht₁
      ((hColFromRel p q r α (β - (1 - θ)) (γ - θ) (ne_of_gt hα) (by linarith) hrel).subset hsub₁)

  have hVertInTri : ∀ v ∈ annSurfVerts K, ∀ t₁ ∈ K,
      v ∈ annTriSet t₁ → v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := by
    intro v hv t₁ ht₁ hv_in
    rcases (hMemVerts K v).mp hv with ⟨t₂, ht₂, rfl | rfl | rfl⟩
    · refine hSupportSub t₂ t₁ ht₂ ht₁ t₂.1 t₂.2.1 t₂.2.2 1 0 0
        (by simp) (by simp) (by simp) (by intro w hw; exact hw)
        zero_lt_one le_rfl le_rfl (by norm_num) ?_
      simpa using hv_in
    · refine hSupportSub t₂ t₁ ht₂ ht₁ t₂.2.1 t₂.2.2 t₂.1 1 0 0
        (by simp) (by simp) (by simp)
        (by rintro w (rfl | rfl | rfl) <;> simp)
        zero_lt_one le_rfl le_rfl (by norm_num) ?_
      simpa using hv_in
    · refine hSupportSub t₂ t₁ ht₂ ht₁ t₂.2.2 t₂.1 t₂.2.1 1 0 0
        (by simp) (by simp) (by simp)
        (by rintro w (rfl | rfl | rfl) <;> simp)
        zero_lt_one le_rfl le_rfl (by norm_num) ?_
      simpa using hv_in

  have hMidNotVert : ∀ e ∈ annDirEdges K, (1 / 2 : ℝ) • (e.1 + e.2) ∉ annSurfVerts K := by
    intro e he hm_vert
    dsimp only [annDirEdges] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t, ht, het⟩
    rcases t with ⟨a, b, c⟩
    have hd := hTriDist (a, b, c) ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    have hHalfEq : ∀ u v w : R3, (1 / 2 : ℝ) • (u + v) = w → u + v = (2 : ℝ) • w := by
      intro u v w h
      have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • (u + v)) = (2 : ℝ) • w := congrArg ((2 : ℝ) • ·) h
      rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
      exact h2
    rcases het with rfl | rfl | rfl
    · have hm_in : (1 / 2 : ℝ) • (a + b) ∈ annTriSet (a, b, c) := by
        have hEq : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b + (0 : ℝ) • c = (1 / 2 : ℝ) • (a + b) := by
          module
        rw [← hEq]
        exact hCombInTri (a, b, c) a b c (1 / 2) (1 / 2) 0
          (by simp) (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases hVertInTri _ hm_vert (a, b, c) ht hm_in with hm | hm | hm
      · have h2 := hHalfEq a b a hm
        have hrel : (-1 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c = 0 := by
          calc (-1 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c = (a + b) - (2 : ℝ) • a := by module
            _ = 0 := by rw [h2, sub_self]
        exact hNonCol (a, b, c) ht (hColFromRel a b c (-1) 1 0 (by norm_num) (by norm_num) hrel)
      · have h2 := hHalfEq a b b hm
        have hrel : (1 : ℝ) • a + (-1 : ℝ) • b + (0 : ℝ) • c = 0 := by
          calc (1 : ℝ) • a + (-1 : ℝ) • b + (0 : ℝ) • c = (a + b) - (2 : ℝ) • b := by module
            _ = 0 := by rw [h2, sub_self]
        exact hNonCol (a, b, c) ht (hColFromRel a b c 1 (-1) 0 (by norm_num) (by norm_num) hrel)
      · have h2 := hHalfEq a b c hm
        have hrel : (1 : ℝ) • a + (1 : ℝ) • b + (-2 : ℝ) • c = 0 := by
          calc (1 : ℝ) • a + (1 : ℝ) • b + (-2 : ℝ) • c = (a + b) - (2 : ℝ) • c := by module
            _ = 0 := by rw [h2, sub_self]
        exact hNonCol (a, b, c) ht (hColFromRel a b c 1 1 (-2) (by norm_num) (by norm_num) hrel)
    · have hm_in : (1 / 2 : ℝ) • (b + c) ∈ annTriSet (a, b, c) := by
        have hEq : (0 : ℝ) • a + (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c = (1 / 2 : ℝ) • (b + c) := by
          module
        rw [← hEq]
        exact hCombInTri (a, b, c) a b c 0 (1 / 2) (1 / 2)
          (by simp) (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases hVertInTri _ hm_vert (a, b, c) ht hm_in with hm | hm | hm
      · have h2 := hHalfEq b c a hm
        have hrel : (-2 : ℝ) • a + (1 : ℝ) • b + (1 : ℝ) • c = 0 := by
          calc (-2 : ℝ) • a + (1 : ℝ) • b + (1 : ℝ) • c = (b + c) - (2 : ℝ) • a := by module
            _ = 0 := by rw [h2, sub_self]
        exact hNonCol (a, b, c) ht (hColFromRel a b c (-2) 1 1 (by norm_num) (by norm_num) hrel)
      · have h2 := hHalfEq b c b hm
        have hbc : b = c := by
          have hc0 : c - b = (b + c) - (2 : ℝ) • b := by module
          exact (sub_eq_zero.mp (by rw [hc0, h2, sub_self])).symm
        exact hd.2.1 hbc
      · have h2 := hHalfEq b c c hm
        have hbc : b = c := by
          have hb0 : b - c = (b + c) - (2 : ℝ) • c := by module
          exact sub_eq_zero.mp (by rw [hb0, h2, sub_self])
        exact hd.2.1 hbc
    · have hm_in : (1 / 2 : ℝ) • (c + a) ∈ annTriSet (a, b, c) := by
        have hEq : (1 / 2 : ℝ) • a + (0 : ℝ) • b + (1 / 2 : ℝ) • c = (1 / 2 : ℝ) • (c + a) := by
          module
        rw [← hEq]
        exact hCombInTri (a, b, c) a b c (1 / 2) 0 (1 / 2)
          (by simp) (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases hVertInTri _ hm_vert (a, b, c) ht hm_in with hm | hm | hm
      · have h2 := hHalfEq c a a hm
        have hca : c = a := by
          have hc0 : c - a = (c + a) - (2 : ℝ) • a := by module
          exact sub_eq_zero.mp (by rw [hc0, h2, sub_self])
        exact hd.2.2 hca
      · have h2 := hHalfEq c a b hm
        have hrel : (1 : ℝ) • a + (-2 : ℝ) • b + (1 : ℝ) • c = 0 := by
          calc (1 : ℝ) • a + (-2 : ℝ) • b + (1 : ℝ) • c = (c + a) - (2 : ℝ) • b := by module
            _ = 0 := by rw [h2, sub_self]
        exact hNonCol (a, b, c) ht (hColFromRel a b c 1 (-2) 1 (by norm_num) (by norm_num) hrel)
      · have h2 := hHalfEq c a c hm
        have hca : c = a := by
          have ha0 : a - c = (c + a) - (2 : ℝ) • c := by module
          exact (sub_eq_zero.mp (by rw [ha0, h2, sub_self])).symm
        exact hd.2.2 hca

  have hCentInTri : ∀ t : AnnTri3, triCentroid t ∈ annTriSet t := by
    intro ⟨a, b, c⟩
    have hEq : (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c = triCentroid (a, b, c) := by
      dsimp only [triCentroid]
      module
    rw [← hEq]
    exact hCombInTri (a, b, c) a b c (1 / 3) (1 / 3) (1 / 3)
      (by simp) (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have hCentNotVert : ∀ t ∈ K, triCentroid t ∉ annSurfVerts K := by
    intro ⟨a, b, c⟩ ht hg_vert
    have h3 : ∀ w : R3, triCentroid (a, b, c) = w → a + b + c = (3 : ℝ) • w := by
      intro w hw
      have h := congrArg ((3 : ℝ) • ·) hw
      dsimp only [triCentroid] at h
      rw [smul_smul] at h
      norm_num at h
      exact h
    rcases hVertInTri _ hg_vert (a, b, c) ht (hCentInTri (a, b, c)) with hg | hg | hg
    · have hs := h3 a hg
      have hrel : (-2 : ℝ) • a + (1 : ℝ) • b + (1 : ℝ) • c = 0 := by
        calc (-2 : ℝ) • a + (1 : ℝ) • b + (1 : ℝ) • c = (a + b + c) - (3 : ℝ) • a := by module
          _ = 0 := by rw [hs, sub_self]
      exact hNonCol (a, b, c) ht (hColFromRel a b c (-2) 1 1 (by norm_num) (by norm_num) hrel)
    · have hs := h3 b hg
      have hrel : (1 : ℝ) • a + (-2 : ℝ) • b + (1 : ℝ) • c = 0 := by
        calc (1 : ℝ) • a + (-2 : ℝ) • b + (1 : ℝ) • c = (a + b + c) - (3 : ℝ) • b := by module
          _ = 0 := by rw [hs, sub_self]
      exact hNonCol (a, b, c) ht (hColFromRel a b c 1 (-2) 1 (by norm_num) (by norm_num) hrel)
    · have hs := h3 c hg
      have hrel : (1 : ℝ) • a + (1 : ℝ) • b + (-2 : ℝ) • c = 0 := by
        calc (1 : ℝ) • a + (1 : ℝ) • b + (-2 : ℝ) • c = (a + b + c) - (3 : ℝ) • c := by module
          _ = 0 := by rw [hs, sub_self]
      exact hNonCol (a, b, c) ht (hColFromRel a b c 1 1 (-2) (by norm_num) (by norm_num) hrel)

  have hEdgeSupport : ∀ e ∈ annDirEdges K, ∀ t₂ ∈ K,
      (1 / 2 : ℝ) • (e.1 + e.2) ∈ annTriSet t₂ →
      e.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ e.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
    intro e he t₂ ht₂ hm_in
    dsimp only [annDirEdges] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨t₁, ht₁, het⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with rfl | rfl | rfl
    · refine ⟨hSupportSub t₁ t₂ ht₁ ht₂ t₁.1 t₁.2.1 t₁.2.2 (1 / 2) (1 / 2) 0
          (by simp) (by simp) (by simp) (by intro w hw; exact hw)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by convert hm_in using 1; module),
        hSupportSub t₁ t₂ ht₁ ht₂ t₁.2.1 t₁.1 t₁.2.2 (1 / 2) (1 / 2) 0
          (by simp) (by simp) (by simp) (by rintro w (rfl | rfl | rfl) <;> simp)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by convert hm_in using 1; module)⟩
    · refine ⟨hSupportSub t₁ t₂ ht₁ ht₂ t₁.2.1 t₁.2.2 t₁.1 (1 / 2) (1 / 2) 0
          (by simp) (by simp) (by simp) (by rintro w (rfl | rfl | rfl) <;> simp)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by convert hm_in using 1; module),
        hSupportSub t₁ t₂ ht₁ ht₂ t₁.2.2 t₁.2.1 t₁.1 (1 / 2) (1 / 2) 0
          (by simp) (by simp) (by simp) (by rintro w (rfl | rfl | rfl) <;> simp)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by convert hm_in using 1; module)⟩
    · refine ⟨hSupportSub t₁ t₂ ht₁ ht₂ t₁.2.2 t₁.1 t₁.2.1 (1 / 2) (1 / 2) 0
          (by simp) (by simp) (by simp) (by rintro w (rfl | rfl | rfl) <;> simp)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by convert hm_in using 1; module),
        hSupportSub t₁ t₂ ht₁ ht₂ t₁.1 t₁.2.2 t₁.2.1 (1 / 2) (1 / 2) 0
          (by simp) (by simp) (by simp) (by rintro w (rfl | rfl | rfl) <;> simp)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by convert hm_in using 1; module)⟩

  have hCentNeMid : ∀ t ∈ K, ∀ e ∈ annDirEdges K,
      triCentroid t ≠ (1 / 2 : ℝ) • (e.1 + e.2) := by
    intro ⟨a, b, c⟩ ht e he hEq
    have hpq_ne : e.1 ≠ e.2 := (hEdgeEnds e he).1
    have hm_in : (1 / 2 : ℝ) • (e.1 + e.2) ∈ annTriSet (a, b, c) := by
      rw [← hEq]
      exact hCentInTri (a, b, c)
    obtain ⟨hp_mem, hq_mem⟩ := hEdgeSupport e he (a, b, c) ht hm_in
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp_mem hq_mem
    have h6 : (2 : ℝ) • (a + b + c) = (3 : ℝ) • (e.1 + e.2) := by
      have h : (6 : ℝ) • triCentroid (a, b, c) = (6 : ℝ) • ((1 / 2 : ℝ) • (e.1 + e.2)) :=
        congrArg ((6 : ℝ) • ·) hEq
      dsimp only [triCentroid] at h
      rw [smul_smul, smul_smul, show (6 : ℝ) * (1 / 3) = 2 by norm_num,
        show (6 : ℝ) * (1 / 2) = 3 by norm_num] at h
      exact h
    rcases hp_mem with hp | hp | hp <;> rcases hq_mem with hq | hq | hq
    · exact hpq_ne (hp.trans hq.symm)
    · rw [hp, hq] at h6
      have hrel : (-1 : ℝ) • a + (-1 : ℝ) • b + (2 : ℝ) • c = 0 := by
        calc (-1 : ℝ) • a + (-1 : ℝ) • b + (2 : ℝ) • c
            = (2 : ℝ) • (a + b + c) - (3 : ℝ) • (a + b) := by module
          _ = 0 := by rw [h6, sub_self]
      exact hNonCol (a, b, c) ht (hColFromRel a b c (-1) (-1) 2 (by norm_num) (by norm_num) hrel)
    · rw [hp, hq] at h6
      have hrel : (-1 : ℝ) • a + (2 : ℝ) • b + (-1 : ℝ) • c = 0 := by
        calc (-1 : ℝ) • a + (2 : ℝ) • b + (-1 : ℝ) • c
            = (2 : ℝ) • (a + b + c) - (3 : ℝ) • (a + c) := by module
          _ = 0 := by rw [h6, sub_self]
      exact hNonCol (a, b, c) ht (hColFromRel a b c (-1) 2 (-1) (by norm_num) (by norm_num) hrel)
    · rw [hp, hq] at h6
      have hrel : (-1 : ℝ) • a + (-1 : ℝ) • b + (2 : ℝ) • c = 0 := by
        calc (-1 : ℝ) • a + (-1 : ℝ) • b + (2 : ℝ) • c
            = (2 : ℝ) • (a + b + c) - (3 : ℝ) • (b + a) := by module
          _ = 0 := by rw [h6, sub_self]
      exact hNonCol (a, b, c) ht (hColFromRel a b c (-1) (-1) 2 (by norm_num) (by norm_num) hrel)
    · exact hpq_ne (hp.trans hq.symm)
    · rw [hp, hq] at h6
      have hrel : (2 : ℝ) • a + (-1 : ℝ) • b + (-1 : ℝ) • c = 0 := by
        calc (2 : ℝ) • a + (-1 : ℝ) • b + (-1 : ℝ) • c
            = (2 : ℝ) • (a + b + c) - (3 : ℝ) • (b + c) := by module
          _ = 0 := by rw [h6, sub_self]
      exact hNonCol (a, b, c) ht (hColFromRel a b c 2 (-1) (-1) (by norm_num) (by norm_num) hrel)
    · rw [hp, hq] at h6
      have hrel : (-1 : ℝ) • a + (2 : ℝ) • b + (-1 : ℝ) • c = 0 := by
        calc (-1 : ℝ) • a + (2 : ℝ) • b + (-1 : ℝ) • c
            = (2 : ℝ) • (a + b + c) - (3 : ℝ) • (c + a) := by module
          _ = 0 := by rw [h6, sub_self]
      exact hNonCol (a, b, c) ht (hColFromRel a b c (-1) 2 (-1) (by norm_num) (by norm_num) hrel)
    · rw [hp, hq] at h6
      have hrel : (2 : ℝ) • a + (-1 : ℝ) • b + (-1 : ℝ) • c = 0 := by
        calc (2 : ℝ) • a + (-1 : ℝ) • b + (-1 : ℝ) • c
            = (2 : ℝ) • (a + b + c) - (3 : ℝ) • (c + b) := by module
          _ = 0 := by rw [h6, sub_self]
      exact hNonCol (a, b, c) ht (hColFromRel a b c 2 (-1) (-1) (by norm_num) (by norm_num) hrel)
    · exact hpq_ne (hp.trans hq.symm)

  have hMidInj : ∀ e₁ ∈ annDirEdges K, ∀ e₂ ∈ annDirEdges K,
      (1 / 2 : ℝ) • (e₁.1 + e₁.2) = (1 / 2 : ℝ) • (e₂.1 + e₂.2) →
      e₁ = e₂ ∨ e₁ = (e₂.2, e₂.1) := by
    intro e₁ he₁ e₂ he₂ hMid
    have hAdd : e₁.1 + e₁.2 = e₂.1 + e₂.2 := by
      have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • (e₁.1 + e₁.2)) =
          (2 : ℝ) • ((1 / 2 : ℝ) • (e₂.1 + e₂.2)) := congrArg ((2 : ℝ) • ·) hMid
      rw [smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul] at h2
      exact h2
    have hne₁ : e₁.1 ≠ e₁.2 := (hEdgeEnds e₁ he₁).1
    have hne₂ : e₂.1 ≠ e₂.2 := (hEdgeEnds e₂ he₂).1
    have he₂_tri : ∃ t₂ ∈ K,
        e₂.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
        e₂.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
        (1 / 2 : ℝ) • (e₂.1 + e₂.2) ∈ annTriSet t₂ := by
      dsimp only [annDirEdges] at he₂
      rw [List.mem_flatMap] at he₂
      rcases he₂ with ⟨t₂, ht₂, het₂⟩
      have hConv : Convex ℝ (annTriSet t₂) := convex_convexHull ℝ _
      have hSub : ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ⊆ annTriSet t₂ := subset_convexHull ℝ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at het₂
      have hm_comb : ∀ u v : R3, u ∈ annTriSet t₂ → v ∈ annTriSet t₂ →
          (1 / 2 : ℝ) • (u + v) ∈ annTriSet t₂ := by
        intro u v hu hv
        have hEq : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • (u + v) := by module
        rw [← hEq]
        exact hConv hu hv (by norm_num) (by norm_num) (by norm_num)
      rcases het₂ with rfl | rfl | rfl
      · exact ⟨t₂, ht₂, by simp, by simp, hm_comb _ _ (hSub (by simp)) (hSub (by simp))⟩
      · exact ⟨t₂, ht₂, by simp, by simp, hm_comb _ _ (hSub (by simp)) (hSub (by simp))⟩
      · exact ⟨t₂, ht₂, by simp, by simp, hm_comb _ _ (hSub (by simp)) (hSub (by simp))⟩
    obtain ⟨t₂, ht₂, hq₁, hq₂, hm₂_in⟩ := he₂_tri
    rw [← hMid] at hm₂_in
    obtain ⟨hp₁, hp₂⟩ := hEdgeSupport e₁ he₁ t₂ ht₂ hm₂_in
    by_cases h11 : e₁.1 = e₂.1
    · left
      have h22 : e₁.2 = e₂.2 := by
        have h0 : e₁.2 - e₂.2 = (e₁.1 + e₁.2) - (e₂.1 + e₂.2) - (e₁.1 - e₂.1) := by abel
        exact sub_eq_zero.mp (by rw [h0, hAdd, h11, sub_self, sub_self, sub_self])
      exact Prod.ext h11 h22
    · by_cases h12 : e₁.1 = e₂.2
      · right
        have h21 : e₁.2 = e₂.1 := by
          have h0 : e₁.2 - e₂.1 = (e₁.1 + e₁.2) - (e₂.1 + e₂.2) - (e₁.1 - e₂.2) := by abel
          exact sub_eq_zero.mp (by rw [h0, hAdd, h12, sub_self, sub_self, sub_self])
        exact Prod.ext h12 h21
      · by_cases h21 : e₁.2 = e₂.1
        · right
          have h12' : e₁.1 = e₂.2 := by
            have h0 : e₁.1 - e₂.2 = (e₁.1 + e₁.2) - (e₂.1 + e₂.2) - (e₁.2 - e₂.1) := by abel
            exact sub_eq_zero.mp (by rw [h0, hAdd, h21, sub_self, sub_self, sub_self])
          exact Prod.ext h12' h21
        · by_cases h22 : e₁.2 = e₂.2
          · left
            have h11' : e₁.1 = e₂.1 := by
              have h0 : e₁.1 - e₂.1 = (e₁.1 + e₁.2) - (e₂.1 + e₂.2) - (e₁.2 - e₂.2) := by abel
              exact sub_eq_zero.mp (by rw [h0, hAdd, h22, sub_self, sub_self, sub_self])
            exact Prod.ext h11' h22
          · exfalso
            rcases hp₁ with hp₁ | hp₁ | hp₁ <;>
            rcases hp₂ with hp₂ | hp₂ | hp₂ <;>
            rcases hq₁ with hq₁ | hq₁ | hq₁ <;>
            rcases hq₂ with hq₂ | hq₂ | hq₂ <;>
            first
            | exact hne₁ (hp₁.trans hp₂.symm)
            | exact hne₂ (hq₁.trans hq₂.symm)
            | exact h11 (hp₁.trans hq₁.symm)
            | exact h12 (hp₁.trans hq₂.symm)
            | exact h21 (hp₂.trans hq₁.symm)
            | exact h22 (hp₂.trans hq₂.symm)

  let triE : AnnTri3 → List (R3 × R3) :=
    fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

  have hDisjTriE : ∀ t₁ ∈ K, ∀ t₂ ∈ K, t₁ ≠ t₂ → List.Disjoint (triE t₁) (triE t₂) := by
    have hPair : K.Pairwise (Function.onFun List.Disjoint triE) :=
      (List.nodup_flatMap.mp hDirNodup).2
    have hAux : ∀ L : List AnnTri3, L.Pairwise (Function.onFun List.Disjoint triE) →
        ∀ t₁ ∈ L, ∀ t₂ ∈ L, t₁ ≠ t₂ → List.Disjoint (triE t₁) (triE t₂) := by
      intro L hP
      induction L with
      | nil => intro _ h; cases h
      | cons u us ih =>
        rw [List.pairwise_cons] at hP
        intro t₁ ht₁ t₂ ht₂ hne
        rcases List.mem_cons.mp ht₁ with rfl | ht₁' <;>
        rcases List.mem_cons.mp ht₂ with rfl | ht₂'
        · exact False.elim (hne rfl)
        · exact hP.1 t₂ ht₂'
        · exact (hP.1 t₁ ht₁').symm
        · exact ih hP.2 t₁ ht₁' t₂ ht₂' hne
    exact hAux K hPair

  have hNoOppFan : ∀ (a b c : R3), a ∈ annSurfVerts K →
      (b, c) ∈ annLinkArrows K a → (c, b) ∈ annLinkArrows K a → False := by
    intro a b c ha hbc hcb
    obtain ⟨us, hNodupUs, _, hFanCases⟩ := hFans a ha
    rcases hFanCases with ⟨hLen3, hPerm⟩ | ⟨hLen2, hPerm⟩
    · have hbc' := hPerm.mem_iff.mp hbc
      have hcb' := hPerm.mem_iff.mp hcb
      rw [List.mem_map] at hbc' hcb'
      rcases hbc' with ⟨i, _, hi_eq⟩
      rcases hcb' with ⟨j, _, hj_eq⟩
      have hi1 : us[i.val]'i.isLt = b := Prod.mk.inj hi_eq |>.1
      have hi2 : us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = c :=
        Prod.mk.inj hi_eq |>.2
      have hj1 : us[j.val]'j.isLt = c := Prod.mk.inj hj_eq |>.1
      have hj2 : us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) = b :=
        Prod.mk.inj hj_eq |>.2
      have hij : (i.val + 1) % us.length = j.val :=
        (List.Nodup.getElem_inj_iff hNodupUs).mp (hi2.trans hj1.symm)
      have hji : (j.val + 1) % us.length = i.val :=
        (List.Nodup.getElem_inj_iff hNodupUs).mp (hj2.trans hi1.symm)
      have hi_lt : i.val < us.length := i.isLt
      have hj_lt : j.val < us.length := j.isLt
      by_cases hi_step : i.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt hi_step] at hij
        by_cases hj_step : j.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hj_step] at hji
          omega
        · have hj_end : j.val + 1 = us.length := by omega
          rw [hj_end, Nat.mod_self] at hji
          omega
      · have hi_end : i.val + 1 = us.length := by omega
        rw [hi_end, Nat.mod_self] at hij
        have hj_step : j.val + 1 < us.length := by omega
        rw [Nat.mod_eq_of_lt hj_step] at hji
        omega
    · have hbc' := hPerm.mem_iff.mp hbc
      have hcb' := hPerm.mem_iff.mp hcb
      rw [List.mem_map] at hbc' hcb'
      rcases hbc' with ⟨i, _, hi_eq⟩
      rcases hcb' with ⟨j, _, hj_eq⟩
      have hi1 : us[i.val]'(by omega) = b := Prod.mk.inj hi_eq |>.1
      have hi2 : us[i.val + 1]'(by omega) = c := Prod.mk.inj hi_eq |>.2
      have hj1 : us[j.val]'(by omega) = c := Prod.mk.inj hj_eq |>.1
      have hj2 : us[j.val + 1]'(by omega) = b := Prod.mk.inj hj_eq |>.2
      have hij : i.val + 1 = j.val :=
        (List.Nodup.getElem_inj_iff hNodupUs).mp (hi2.trans hj1.symm)
      have hji : j.val + 1 = i.val :=
        (List.Nodup.getElem_inj_iff hNodupUs).mp (hj2.trans hi1.symm)
      omega

  have hCentInj : ∀ t₁ ∈ K, ∀ t₂ ∈ K, triCentroid t₁ = triCentroid t₂ → t₁ = t₂ := by
    intro ⟨a, b, c⟩ ht₁ ⟨x, y, z⟩ ht₂ hEq
    have hSum : a + b + c = x + y + z := by
      have h3 := congrArg ((3 : ℝ) • ·) hEq
      dsimp only [triCentroid] at h3
      rw [smul_smul, smul_smul] at h3
      norm_num at h3
      exact h3
    have hd₁ := hTriDist (a, b, c) ht₁
    have hab : a ≠ b := hd₁.1
    have hbc : b ≠ c := hd₁.2.1
    have hca : c ≠ a := hd₁.2.2
    have hac : a ≠ c := hca.symm
    have hg_in₂ : triCentroid (a, b, c) ∈ annTriSet (x, y, z) := by
      rw [hEq]
      exact hCentInTri (x, y, z)
    have ha_mem : a ∈ ({x, y, z} : Set R3) :=
      hSupportSub (a, b, c) (x, y, z) ht₁ ht₂ a b c (1 / 3) (1 / 3) (1 / 3)
        (by simp) (by simp) (by simp) (by intro w hw; exact hw)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by convert hg_in₂ using 1; dsimp [triCentroid]; module)
    have hb_mem : b ∈ ({x, y, z} : Set R3) :=
      hSupportSub (a, b, c) (x, y, z) ht₁ ht₂ b c a (1 / 3) (1 / 3) (1 / 3)
        (by simp) (by simp) (by simp) (by rintro w (rfl | rfl | rfl) <;> simp)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by convert hg_in₂ using 1; dsimp [triCentroid]; module)
    have ha_vert : a ∈ annSurfVerts K := (hMemVerts K a).mpr ⟨(a, b, c), ht₁, Or.inl rfl⟩
    have hbc_lk : (b, c) ∈ annLinkArrows K a := by
      dsimp only [annLinkArrows]
      rw [List.mem_filterMap]
      refine ⟨(a, b, c), ht₁, ?_⟩
      rw [hDecT (rfl : a = a)]
      simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hb_mem
    rcases ha_mem with ha_eq | ha_eq | ha_eq <;>
    rcases hb_mem with hb_eq | hb_eq | hb_eq
    · exact False.elim (hab (ha_eq.trans hb_eq.symm))
    · have hc_eq : c = z := by
        have h0 : c - z = (a + b + c) - (x + y + z) - (a - x) - (b - y) := by abel
        exact sub_eq_zero.mp (by rw [h0, hSum, ha_eq, hb_eq]; abel)
      rw [ha_eq, hb_eq, hc_eq]
    · exfalso
      have hc_eq : c = y := by
        have h0 : c - y = (a + b + c) - (x + y + z) - (a - x) - (b - z) := by abel
        exact sub_eq_zero.mp (by rw [h0, hSum, ha_eq, hb_eq]; abel)
      have hcb_lk : (c, b) ∈ annLinkArrows K a := by
        dsimp only [annLinkArrows]
        rw [List.mem_filterMap]
        refine ⟨(x, y, z), ht₂, ?_⟩
        rw [← ha_eq, ← hc_eq, ← hb_eq, hDecT (rfl : a = a)]
        simp
      exact hNoOppFan a b c ha_vert hbc_lk hcb_lk
    · exfalso
      have hc_eq : c = z := by
        have h0 : c - z = (a + b + c) - (x + y + z) - (a - y) - (b - x) := by abel
        exact sub_eq_zero.mp (by rw [h0, hSum, ha_eq, hb_eq]; abel)
      have hcb_lk : (c, b) ∈ annLinkArrows K a := by
        dsimp only [annLinkArrows]
        rw [List.mem_filterMap]
        refine ⟨(x, y, z), ht₂, ?_⟩
        rw [← hb_eq, ← ha_eq, ← hc_eq, hDecF hab, hDecT (rfl : a = a)]
        simp
      exact hNoOppFan a b c ha_vert hbc_lk hcb_lk
    · exact False.elim (hab (ha_eq.trans hb_eq.symm))
    · exfalso
      have hc_eq : c = x := by
        have h0 : c - x = (a + b + c) - (x + y + z) - (a - y) - (b - z) := by abel
        exact sub_eq_zero.mp (by rw [h0, hSum, ha_eq, hb_eq]; abel)
      have ht_ne : ((a, b, c) : AnnTri3) ≠ (x, y, z) := by
        intro hEqT
        exact hac ((Prod.mk.inj hEqT).1.trans hc_eq.symm)
      exact @hDisjTriE (a, b, c) ht₁ (x, y, z) ht₂ ht_ne (a, b)
        (by dsimp [triE]; simp)
        (by dsimp [triE]; rw [← ha_eq, ← hb_eq]; simp)
    · exfalso
      have hc_eq : c = y := by
        have h0 : c - y = (a + b + c) - (x + y + z) - (a - z) - (b - x) := by abel
        exact sub_eq_zero.mp (by rw [h0, hSum, ha_eq, hb_eq]; abel)
      have ht_ne : ((a, b, c) : AnnTri3) ≠ (x, y, z) := by
        intro hEqT
        exact hab ((Prod.mk.inj hEqT).1.trans hb_eq.symm)
      exact @hDisjTriE (a, b, c) ht₁ (x, y, z) ht₂ ht_ne (a, b)
        (by dsimp [triE]; simp)
        (by dsimp [triE]; rw [← ha_eq, ← hb_eq]; simp)
    · exfalso
      have hc_eq : c = x := by
        have h0 : c - x = (a + b + c) - (x + y + z) - (a - z) - (b - y) := by abel
        exact sub_eq_zero.mp (by rw [h0, hSum, ha_eq, hb_eq]; abel)
      have hcb_lk : (c, b) ∈ annLinkArrows K a := by
        dsimp only [annLinkArrows]
        rw [List.mem_filterMap]
        refine ⟨(x, y, z), ht₂, ?_⟩
        rw [← hc_eq, ← hb_eq, ← ha_eq, hDecF hac, hDecF hab, hDecT (rfl : a = a)]
        simp
      exact hNoOppFan a b c ha_vert hbc_lk hcb_lk
    · exact False.elim (hab (ha_eq.trans hb_eq.symm))

  
  
  
  have hFlatAppendPerm : ∀ {α β : Type} (L : List α) (f g : α → List β),
      (L.flatMap (fun x => f x ++ g x)).Perm (L.flatMap f ++ L.flatMap g) := by
    intro α β L f g
    induction L with
    | nil => exact List.Perm.refl []
    | cons x xs ih =>
      simp only [List.flatMap_cons]
      have h1 : (f x ++ g x ++ xs.flatMap (fun y => f y ++ g y)).Perm
          (f x ++ (g x ++ (xs.flatMap f ++ xs.flatMap g))) := by
        simpa only [List.append_assoc] using ih.append_left (f x ++ g x)
      have h2 : (f x ++ (g x ++ (xs.flatMap f ++ xs.flatMap g))).Perm
          ((f x ++ xs.flatMap f) ++ (g x ++ xs.flatMap g)) := by
        rw [List.append_assoc (f x)]
        refine List.Perm.append_left (f x) ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right (xs.flatMap g)
      exact h1.trans h2

  have hPermFlatCongr : ∀ {α β : Type} (L : List α) (f g : α → List β),
      (∀ x ∈ L, (f x).Perm (g x)) → (L.flatMap f).Perm (L.flatMap g) := by
    intro α β L f g hfg
    induction L with
    | nil => exact List.Perm.refl []
    | cons x xs ih =>
      simp only [List.flatMap_cons]
      exact (hfg x (List.mem_cons_self ..)).append
        (ih (fun y hy => hfg y (List.mem_cons_of_mem x hy)))

  have hFlatPure : ∀ {α : Type} (L : List α), L.flatMap (fun x => [x]) = L := by
    intro α L
    induction L with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons, List.singleton_append, ih]

  let spokes : AnnTri3 → List (R3 × R3) :=
    fun t => ((triE t).flatMap splitMid).flatMap (fun d => [(d.2, triCentroid t), (triCentroid t, d.1)])

  have hSpokesCent : ∀ (t : AnnTri3) (s : R3 × R3),
      s ∈ spokes t → s.1 = triCentroid t ∨ s.2 = triCentroid t := by
    intro t s hs
    dsimp only [spokes] at hs
    rw [List.mem_flatMap] at hs
    rcases hs with ⟨d, _, hs_in⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_in
    rcases hs_in with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

  have hSpokesRev : ∀ (t : AnnTri3) (s : R3 × R3),
      s ∈ spokes t → (s.2, s.1) ∈ spokes t := by
    intro ⟨p0, p1, p2⟩ s hs
    dsimp only [spokes, triE, splitMid] at hs ⊢
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

  have hTriDirPerm : ∀ t : AnnTri3,
      (annDirEdges (sreBarySubdivTri t)).Perm (((triE t).flatMap splitMid) ++ spokes t) := by
    intro t
    have hSubEq : sreBarySubdivTri t =
        ((triE t).flatMap splitMid).map (fun d => (d.1, d.2, triCentroid t)) := rfl
    have hDirEq : annDirEdges (sreBarySubdivTri t) =
        ((triE t).flatMap splitMid).flatMap
          (fun d => [d] ++ [(d.2, triCentroid t), (triCentroid t, d.1)]) := by
      dsimp only [annDirEdges]
      rw [hSubEq, List.flatMap_map]
      rfl
    rw [hDirEq]
    have hP := hFlatAppendPerm ((triE t).flatMap splitMid)
      (fun d => [d]) (fun d => [(d.2, triCentroid t), (triCentroid t, d.1)])
    rwa [hFlatPure] at hP

  have hDirPerm : (annDirEdges K').Perm
      (((annDirEdges K).flatMap splitMid) ++ K.flatMap spokes) := by
    have hAssoc1 : annDirEdges K' = K.flatMap (fun t => annDirEdges (sreBarySubdivTri t)) := by
      dsimp only [K', sreBarySubdivSurf, annDirEdges]
      rw [List.flatMap_assoc]
    have hAssoc2 : (annDirEdges K).flatMap splitMid =
        K.flatMap (fun t => (triE t).flatMap splitMid) := by
      dsimp only [annDirEdges, triE]
      rw [List.flatMap_assoc]
    rw [hAssoc1, hAssoc2]
    exact (hPermFlatCongr K _ _ (fun t _ => hTriDirPerm t)).trans
      (hFlatAppendPerm K (fun t => (triE t).flatMap splitMid) spokes)

  have hSubRevIff : ∀ e ∈ annDirEdges K, ∀ d ∈ splitMid e,
      (d.2, d.1) ∈ annDirEdges K' ↔ (e.2, e.1) ∈ annDirEdges K := by
    intro ⟨u, v⟩ he d hd
    have hu_vert : u ∈ annSurfVerts K := (hEdgeEnds (u, v) he).2.1
    have hv_vert : v ∈ annSurfVerts K := (hEdgeEnds (u, v) he).2.2
    have hm_not : (1 / 2 : ℝ) • (u + v) ∉ annSurfVerts K := hMidNotVert (u, v) he
    constructor
    · intro hd_rev
      have hd_mem := hDirPerm.mem_iff.mp hd_rev
      rcases List.mem_append.mp hd_mem with hd_perim | hd_spoke
      · rw [List.mem_flatMap] at hd_perim
        rcases hd_perim with ⟨⟨p, q⟩, hpq, hd_in_pq⟩
        have hp_vert : p ∈ annSurfVerts K := (hEdgeEnds (p, q) hpq).2.1
        have hq_vert : q ∈ annSurfVerts K := (hEdgeEnds (p, q) hpq).2.2
        have hmpq_not : (1 / 2 : ℝ) • (p + q) ∉ annSurfVerts K := hMidNotVert (p, q) hpq
        dsimp only [splitMid] at hd hd_in_pq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd hd_in_pq
        rcases hd with rfl | rfl <;> rcases hd_in_pq with hEq | hEq
        · dsimp only at hEq
          have hm_p : (1 / 2 : ℝ) • (u + v) = p := Prod.mk.inj hEq |>.1
          exact False.elim (hm_not (hm_p ▸ hp_vert))
        · dsimp only at hEq
          obtain ⟨hm_eq, hu_q⟩ := Prod.mk.inj hEq
          have hAdd : u + v = p + q := by
            have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • (u + v)) =
                (2 : ℝ) • ((1 / 2 : ℝ) • (p + q)) := congrArg ((2 : ℝ) • ·) hm_eq
            rw [smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul] at h2
            exact h2
          have hv_p : v = p := by
            have h0 : v - p = (u + v) - (p + q) - (u - q) := by abel
            exact sub_eq_zero.mp (by rw [h0, hAdd, hu_q]; abel)
          dsimp only
          rwa [hv_p, hu_q]
        · dsimp only at hEq
          obtain ⟨hv_p, hm_eq⟩ := Prod.mk.inj hEq
          have hAdd : u + v = p + q := by
            have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • (u + v)) =
                (2 : ℝ) • ((1 / 2 : ℝ) • (p + q)) := congrArg ((2 : ℝ) • ·) hm_eq
            rw [smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul] at h2
            exact h2
          have hu_q : u = q := by
            have h0 : u - q = (u + v) - (p + q) - (v - p) := by abel
            exact sub_eq_zero.mp (by rw [h0, hAdd, hv_p]; abel)
          dsimp only
          rwa [hv_p, hu_q]
        · dsimp only at hEq
          have hv_mpq : v = (1 / 2 : ℝ) • (p + q) := Prod.mk.inj hEq |>.1
          exact False.elim (hmpq_not (hv_mpq ▸ hv_vert))
      · exfalso
        rw [List.mem_flatMap] at hd_spoke
        rcases hd_spoke with ⟨t₂, ht₂, hs₂⟩
        have hCent := hSpokesCent t₂ (d.2, d.1) hs₂
        dsimp only [splitMid] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rcases hCent with hC | hC
        · exact hCentNeMid t₂ ht₂ (u, v) he hC.symm
        · exact hCentNotVert t₂ ht₂ (hC.symm ▸ hu_vert)
        · exact hCentNotVert t₂ ht₂ (hC.symm ▸ hv_vert)
        · exact hCentNeMid t₂ ht₂ (u, v) he hC.symm
    · intro hvu
      refine hDirPerm.mem_iff.mpr (List.mem_append_left _ ?_)
      rw [List.mem_flatMap]
      refine ⟨(v, u), hvu, ?_⟩
      dsimp only [splitMid] at hd ⊢
      rw [add_comm v u]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl

  let pBdry' : R3 × R3 → Bool :=
    fun d => @decide ((d.2, d.1) ∉ annDirEdges K') (Classical.propDecidable _)
  let pBdry : R3 × R3 → Bool :=
    fun e => @decide ((e.2, e.1) ∉ annDirEdges K) (Classical.propDecidable _)

  have hFilterSpokes : (K.flatMap spokes).filter pBdry' = [] := by
    rw [List.filter_eq_nil_iff]
    intro s hs
    rw [List.mem_flatMap] at hs
    rcases hs with ⟨t, ht, hst⟩
    have hs_rev : (s.2, s.1) ∈ annDirEdges K' :=
      hDirPerm.mem_iff.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hSpokesRev t s hst⟩))
    dsimp only [pBdry']
    rw [hDecF (fun hn => hn hs_rev)]
    decide

  have hFilterPerimAux : ∀ L : List (R3 × R3),
      (∀ e ∈ L, e ∈ annDirEdges K) →
      (L.flatMap splitMid).filter pBdry' = (L.filter pBdry).flatMap splitMid := by
    intro L hL
    induction L with
    | nil => rfl
    | cons e es ih =>
      have he : e ∈ annDirEdges K := hL e (List.mem_cons_self ..)
      have hes : ∀ x ∈ es, x ∈ annDirEdges K := fun x hx => hL x (List.mem_cons_of_mem e hx)
      simp only [List.flatMap_cons, List.filter_append, ih hes]
      by_cases hrev : (e.2, e.1) ∈ annDirEdges K
      · have hpB : pBdry e = false := hDecF (fun hn => hn hrev)
        have hSplitNil : (splitMid e).filter pBdry' = [] := by
          rw [List.filter_eq_nil_iff]
          intro d hd
          have hd_rev : (d.2, d.1) ∈ annDirEdges K' := (hSubRevIff e he d hd).mpr hrev
          dsimp only [pBdry']
          rw [hDecF (fun hn => hn hd_rev)]
          decide
        rw [hSplitNil, List.filter_cons_of_neg (by rw [hpB]; decide), List.nil_append]
      · have hpB : pBdry e = true := hDecT hrev
        have hSplitSelf : (splitMid e).filter pBdry' = splitMid e := by
          rw [List.filter_eq_self]
          intro d hd
          have hd_nrev : (d.2, d.1) ∉ annDirEdges K' :=
            fun h' => hrev ((hSubRevIff e he d hd).mp h')
          exact hDecT hd_nrev
        rw [hSplitSelf, List.filter_cons_of_pos hpB, List.flatMap_cons]

  have hBdryPerm : (annBdryEdges K').Perm ((annBdryEdges K).flatMap splitMid) := by
    have hP := List.Perm.filter pBdry' hDirPerm
    change (annBdryEdges K').Perm _ at hP
    rw [List.filter_append, hFilterSpokes, List.append_nil,
      hFilterPerimAux (annDirEdges K) (fun _ h => h)] at hP
    exact hP

  have hSplitSeg : ∀ a b : R3,
      segment ℝ a ((1 / 2 : ℝ) • (a + b)) ∪ segment ℝ ((1 / 2 : ℝ) • (a + b)) b =
        segment ℝ a b := by
    intro a b
    set m : R3 := (1 / 2 : ℝ) • (a + b)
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

  have hBdryCarEq : annBdryCarrier K' = annBdryCarrier K := by
    ext z
    simp only [annBdryCarrier, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d, hd, hz⟩
      have hd' := hBdryPerm.mem_iff.mp hd
      rw [List.mem_flatMap] at hd'
      rcases hd' with ⟨e, he, hd_in⟩
      refine ⟨e, he, ?_⟩
      rw [← hSplitSeg e.1 e.2]
      dsimp only [splitMid] at hd_in
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_in
      rcases hd_in with rfl | rfl
      · exact Or.inl hz
      · exact Or.inr hz
    · rintro ⟨e, he, hz⟩
      rw [← hSplitSeg e.1 e.2] at hz
      rcases hz with hz1 | hz2
      · refine ⟨(e.1, (1 / 2 : ℝ) • (e.1 + e.2)), hBdryPerm.mem_iff.mpr ?_, hz1⟩
        exact List.mem_flatMap.mpr ⟨e, he, by dsimp [splitMid]; simp⟩
      · refine ⟨((1 / 2 : ℝ) • (e.1 + e.2), e.2), hBdryPerm.mem_iff.mpr ?_, hz2⟩
        exact List.mem_flatMap.mpr ⟨e, he, by dsimp [splitMid]; simp⟩

  have hLenK' : K'.length = 6 * K.length := by
    have hAux : ∀ L : List AnnTri3, (L.flatMap sreBarySubdivTri).length = 6 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [ih]
        have h6 : (sreBarySubdivTri t).length = 6 := rfl
        omega
    exact hAux K

  have hLenDirK : (annDirEdges K).length = 3 * K.length := by
    have hAux : ∀ L : List AnnTri3, (annDirEdges L).length = 3 * L.length := by
      intro L
      dsimp only [annDirEdges]
      induction L with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        rw [ih]
        omega
    exact hAux K

  have hLenSplitMid : ∀ L : List (R3 × R3), (L.flatMap splitMid).length = 2 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [ih]
      have h2 : (splitMid e).length = 2 := rfl
      omega

  have hLenBdryK' : (annBdryEdges K').length = 2 * (annBdryEdges K).length :=
    hBdryPerm.length_eq.trans (hLenSplitMid (annBdryEdges K))

  have hVertsK'_iff : ∀ z : R3,
      z ∈ annSurfVerts K' ↔
        z ∈ annSurfVerts K ∨
        (∃ e ∈ annDirEdges K, z = (1 / 2 : ℝ) • (e.1 + e.2)) ∨
        (∃ t ∈ K, z = triCentroid t) := by
    intro z
    rw [hMemVerts K', hMemVerts K]
    dsimp only [K', sreBarySubdivSurf, annDirEdges]
    simp only [List.mem_flatMap]
    have hTriV : ∀ t : AnnTri3,
        (∃ τ ∈ sreBarySubdivTri t, z = τ.1 ∨ z = τ.2.1 ∨ z = τ.2.2) ↔
          (z = t.1 ∨ z = t.2.1 ∨ z = t.2.2) ∨
          (∃ e ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)],
            z = (1 / 2 : ℝ) • (e.1 + e.2)) ∨
          z = triCentroid t := by
      intro ⟨p0, p1, p2⟩
      dsimp only [sreBarySubdivTri]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      tauto
    constructor
    · rintro ⟨τ, ⟨t, ht, hτ_in⟩, hτ_v⟩
      rcases (hTriV t).mp ⟨τ, hτ_in, hτ_v⟩ with hv | ⟨e, het, hm⟩ | hc
      · exact Or.inl ⟨t, ht, hv⟩
      · exact Or.inr (Or.inl ⟨e, ⟨t, ht, het⟩, hm⟩)
      · exact Or.inr (Or.inr ⟨t, ht, hc⟩)
    · rintro (⟨t, ht, hv⟩ | ⟨e, ⟨t, ht, het⟩, hm⟩ | ⟨t, ht, hc⟩)
      · rcases (hTriV t).mpr (Or.inl hv) with ⟨τ, hτ_in, hτ_v⟩
        exact ⟨τ, ⟨t, ht, hτ_in⟩, hτ_v⟩
      · rcases (hTriV t).mpr (Or.inr (Or.inl ⟨e, het, hm⟩)) with ⟨τ, hτ_in, hτ_v⟩
        exact ⟨τ, ⟨t, ht, hτ_in⟩, hτ_v⟩
      · rcases (hTriV t).mpr (Or.inr (Or.inr hc)) with ⟨τ, hτ_in, hτ_v⟩
        exact ⟨τ, ⟨t, ht, hτ_in⟩, hτ_v⟩

  have hChiEq : annNegTwoChi K' = annNegTwoChi K := by
    classical
    let μ : R3 × R3 → R3 := fun e => (1 / 2 : ℝ) • (e.1 + e.2)
    let F' : Finset R3 := (annSurfVerts K').toFinset
    let V₀ : Finset R3 := (annSurfVerts K).toFinset
    let D_E : Finset (R3 × R3) := (annDirEdges K).toFinset
    let V₁ : Finset R3 := D_E.image μ
    let V₂ : Finset R3 := K.toFinset.image triCentroid

    have hCardF' : F'.card = (annSurfVerts K').length :=
      List.toFinset_card_of_nodup (hNodupVerts K')
    have hCardV₀ : V₀.card = (annSurfVerts K).length :=
      List.toFinset_card_of_nodup (hNodupVerts K)
    have hCardDE : D_E.card = 3 * K.length :=
      (List.toFinset_card_of_nodup hDirNodup).trans hLenDirK
    have hCardK : K.toFinset.card = K.length :=
      List.toFinset_card_of_nodup hKNodup
    have hCardV₂ : V₂.card = K.length := by
      dsimp only [V₂]
      rw [Finset.card_image_of_injOn]
      · exact hCardK
      · intro t₁ ht₁ t₂ ht₂ hEq
        exact hCentInj t₁ (List.mem_toFinset.mp ht₁) t₂ (List.mem_toFinset.mp ht₂) hEq

    have hF'_eq : F' = (V₀ ∪ V₁) ∪ V₂ := by
      ext z
      simp only [F', V₀, V₁, V₂, D_E, List.mem_toFinset, Finset.mem_union, Finset.mem_image]
      rw [hVertsK'_iff z]
      dsimp only [μ]
      constructor
      · rintro (h0 | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr ⟨e, he, rfl⟩)
        · exact Or.inr ⟨t, ht, rfl⟩
      · rintro ((h0 | ⟨e, he, rfl⟩) | ⟨t, ht, rfl⟩)
        · exact Or.inl h0
        · exact Or.inr (Or.inl ⟨e, he, rfl⟩)
        · exact Or.inr (Or.inr ⟨t, ht, rfl⟩)

    have hDisj01 : Disjoint V₀ V₁ := by
      rw [Finset.disjoint_left]
      rintro z hz₀ hz₁
      rw [List.mem_toFinset] at hz₀
      rcases Finset.mem_image.mp hz₁ with ⟨e, he, rfl⟩
      exact hMidNotVert e (List.mem_toFinset.mp he) hz₀

    have hDisj01_2 : Disjoint (V₀ ∪ V₁) V₂ := by
      rw [Finset.disjoint_left]
      rintro z hz₀₁ hz₂
      rcases Finset.mem_image.mp hz₂ with ⟨t, ht, rfl⟩
      have ht' : t ∈ K := List.mem_toFinset.mp ht
      rcases Finset.mem_union.mp hz₀₁ with hz₀ | hz₁
      · exact hCentNotVert t ht' (List.mem_toFinset.mp hz₀)
      · rcases Finset.mem_image.mp hz₁ with ⟨e, he, hEq⟩
        exact hCentNeMid t ht' e (List.mem_toFinset.mp he) hEq.symm

    have hLenVertsK' :
        (annSurfVerts K').length = (annSurfVerts K).length + V₁.card + K.length := by
      rw [← hCardF', hF'_eq, Finset.card_union_of_disjoint hDisj01_2,
        Finset.card_union_of_disjoint hDisj01, hCardV₀, hCardV₂]

    let wt : R3 × R3 → ℕ := fun e => if (e.2, e.1) ∈ annDirEdges K then 1 else 2

    have hBdryNodup : (annBdryEdges K).Nodup := hDirNodup.filter _
    have hBdryFinsetEq :
        D_E.filter (fun e => (e.2, e.1) ∉ annDirEdges K) = (annBdryEdges K).toFinset := by
      ext e
      simp only [D_E, Finset.mem_filter, List.mem_toFinset, annBdryEdges, List.mem_filter]
      constructor
      · rintro ⟨he, hnrev⟩
        exact ⟨he, hDecT hnrev⟩
      · rintro ⟨he, hdec⟩
        refine ⟨he, ?_⟩
        intro hrev
        rw [hDecF (fun hn => hn hrev)] at hdec
        cases hdec

    have hSumDirect : (∑ e ∈ D_E, wt e) = 3 * K.length + (annBdryEdges K).length := by
      have hwt_split : ∀ e : R3 × R3,
          wt e = 1 + (if (e.2, e.1) ∉ annDirEdges K then 1 else 0) := by
        intro e
        dsimp only [wt]
        by_cases h : (e.2, e.1) ∈ annDirEdges K <;> simp [h]
      simp_rw [hwt_split]
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.card_filter, hBdryFinsetEq, List.toFinset_card_of_nodup hBdryNodup, hCardDE]

    have hSumFiber : ∀ m ∈ V₁, (∑ e ∈ D_E.filter (fun e => μ e = m), wt e) = 2 := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨e₀, he₀_fin, rfl⟩
      have he₀ : e₀ ∈ annDirEdges K := List.mem_toFinset.mp he₀_fin
      have hne_swap : e₀ ≠ (e₀.2, e₀.1) := by
        intro hEq
        exact (hEdgeEnds e₀ he₀).1 (Prod.mk.inj hEq |>.1)
      by_cases hrev₀ : (e₀.2, e₀.1) ∈ annDirEdges K
      · have hFibPair : D_E.filter (fun e => μ e = μ e₀) = {e₀, (e₀.2, e₀.1)} := by
          ext e
          simp only [D_E, Finset.mem_filter, List.mem_toFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨he, hμ⟩
            exact hMidInj e he e₀ he₀ hμ
          · rintro (rfl | rfl)
            · exact ⟨he₀, rfl⟩
            · refine ⟨hrev₀, ?_⟩
              dsimp only [μ]
              rw [add_comm]
        rw [hFibPair, Finset.sum_pair hne_swap]
        have hw1 : wt e₀ = 1 := by simp only [wt, hrev₀, ↓reduceIte]
        have hw2 : wt (e₀.2, e₀.1) = 1 := by simp only [wt, he₀, ↓reduceIte]
        omega
      · have hFibSing : D_E.filter (fun e => μ e = μ e₀) = {e₀} := by
          ext e
          simp only [D_E, Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨he, hμ⟩
            rcases hMidInj e he e₀ he₀ hμ with rfl | rfl
            · rfl
            · exact False.elim (hrev₀ he)
          · rintro rfl
            exact ⟨he₀, rfl⟩
        rw [hFibSing, Finset.sum_singleton]
        simp only [wt, hrev₀, ↓reduceIte]

    have hDoubleV₁ : 2 * V₁.card = 3 * K.length + (annBdryEdges K).length := by
      have hFibEq := Finset.sum_fiberwise_of_maps_to (s := D_E) (t := V₁) (g := μ)
        (fun e he => Finset.mem_image_of_mem μ he) wt
      rw [Finset.sum_congr rfl hSumFiber, Finset.sum_const, smul_eq_mul, hSumDirect] at hFibEq
      omega

    dsimp only [annNegTwoChi]
    rw [hLenK', hLenBdryK', hLenVertsK']
    omega

  
  
  
  have hFlat2 : ∀ {α β : Type} (l : List α) (f g : α → β),
      let M := l.flatMap (fun x => [f x, g x])
      ∃ hLen : M.length = 2 * l.length,
        ∀ (q : ℕ) (hq : q < l.length),
          M[2 * q]'(by omega) = f (l[q]'hq) ∧
          M[2 * q + 1]'(by omega) = g (l[q]'hq) := by
    intro α β l f g
    induction l with
    | nil =>
      exact ⟨rfl, fun _ hq => False.elim (Nat.not_lt_zero _ hq)⟩
    | cons x xs ih =>
      dsimp only
      obtain ⟨ihLen, ihGet⟩ := ih
      have hLen : ((x :: xs).flatMap (fun y => [f y, g y])).length = 2 * (x :: xs).length := by
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ihLen]
        omega
      refine ⟨hLen, ?_⟩
      intro q hq
      cases q with
      | zero =>
        exact ⟨rfl, rfl⟩
      | succ q' =>
        have hq' : q' < xs.length := Nat.lt_of_succ_lt_succ hq
        obtain ⟨heven, hodd⟩ := ihGet q' hq'
        refine ⟨?_, ?_⟩
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append]
          have hIdx : 2 * (q' + 1) = (2 * q') + 1 + 1 := by omega
          trans (xs.flatMap (fun y => [f y, g y]))[2 * q']'(by omega)
          · simp only [hIdx, List.getElem_cons_succ]
          · simpa only [List.getElem_cons_succ] using heven
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append]
          have hIdx : 2 * (q' + 1) + 1 = (2 * q' + 1) + 1 + 1 := by omega
          trans (xs.flatMap (fun y => [f y, g y]))[2 * q' + 1]'(by omega)
          · simp only [hIdx, List.getElem_cons_succ]
          · simpa only [List.getElem_cons_succ] using hodd

  refine ⟨hBdryPerm, hBdryCarEq, hChiEq, ?_⟩
  intro Q hLenQ hNodupQ hPermQ
  intro P
  set n : ℕ := Q.length
  have hn_pos : 0 < n := by omega

  have hCycInBdry : ∀ e ∈ compCycEdges Q,
      e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
    intro e he
    have he_bdry : e ∈ annBdryEdges K := hPermQ.mem_iff.mpr he
    obtain ⟨he_dir, hdec⟩ := List.mem_filter.mp he_bdry
    refine ⟨he_dir, ?_⟩
    intro hrev
    rw [hDecF (fun hn => hn hrev)] at hdec
    cases hdec

  have hQVertNeMid : ∀ v ∈ Q, ∀ e ∈ compCycEdges Q, v ≠ (1 / 2 : ℝ) • (e.1 + e.2) := by
    intro v hv e he hEq
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
    let ev : R3 × R3 := (Q[i]'hi, Q[(i + 1) % n]'(Nat.mod_lt _ hn_pos))
    have hev_cyc : ev ∈ compCycEdges Q := by
      dsimp only [compCycEdges]
      exact List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
    have hv_vert : Q[i]'hi ∈ annSurfVerts K := (hEdgeEnds ev (hCycInBdry ev hev_cyc).1).2.1
    exact hMidNotVert e (hCycInBdry e he).1 (hEq ▸ hv_vert)

  have hQMidInj : ∀ e₁ ∈ compCycEdges Q, ∀ e₂ ∈ compCycEdges Q,
      (1 / 2 : ℝ) • (e₁.1 + e₁.2) = (1 / 2 : ℝ) • (e₂.1 + e₂.2) → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hMid
    rcases hMidInj e₁ (hCycInBdry e₁ he₁).1 e₂ (hCycInBdry e₂ he₂).1 hMid with hEq | hRev
    · exact hEq
    · exfalso
      exact (hCycInBdry e₂ he₂).2 (hRev ▸ (hCycInBdry e₁ he₁).1)

  let fP : Fin n → R3 := fun i => Q[i.val]'i.isLt
  let gP : Fin n → R3 := fun i =>
    (1 / 2 : ℝ) • (Q[i.val]'i.isLt + Q[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos))
  obtain ⟨hPLen_raw, hPGet_raw⟩ := hFlat2 (List.finRange n) fP gP
  have hPLen : P.length = 2 * n := by
    change ((List.finRange n).flatMap (fun i => [fP i, gP i])).length = 2 * n
    rw [hPLen_raw, List.length_finRange]
  have hLen6 : 6 ≤ P.length := by omega

  have hPNodup : P.Nodup := by
    dsimp only [P, sreMidDoubledCycle]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_self, and_true]
      have he_i : (Q[i.val]'i.isLt, Q[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos)) ∈ compCycEdges Q :=
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      exact hQVertNeMid (Q[i.val]'i.isLt) (List.getElem_mem _) _ he_i
    · refine (List.nodup_finRange n).pairwise_of_forall_ne ?_
      intro i _ j _ hij w hwi hwj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwi hwj
      have he_i : (Q[i.val]'i.isLt, Q[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos)) ∈ compCycEdges Q :=
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      have he_j : (Q[j.val]'j.isLt, Q[(j.val + 1) % n]'(Nat.mod_lt _ hn_pos)) ∈ compCycEdges Q :=
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
      rcases hwi with rfl | rfl <;> rcases hwj with hEq | hEq
      · exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodupQ).mp hEq))
      · exact hQVertNeMid (Q[i.val]'i.isLt) (List.getElem_mem _) _ he_j hEq
      · exact hQVertNeMid (Q[j.val]'j.isLt) (List.getElem_mem _) _ he_i hEq.symm
      · have he_eq := hQMidInj _ he_i _ he_j hEq
        have hQi_eq : Q[i.val]'i.isLt = Q[j.val]'j.isLt := Prod.mk.inj he_eq |>.1
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hNodupQ).mp hQi_eq))

  have hCycEqP : compCycEdges P = (compCycEdges Q).flatMap splitMid := by
    let fR : Fin n → R3 × R3 := fun i => (fP i, gP i)
    let gR : Fin n → R3 × R3 := fun i =>
      (gP i, Q[(i.val + 1) % n]'(Nat.mod_lt _ hn_pos))
    have hREq : (compCycEdges Q).flatMap splitMid =
        (List.finRange n).flatMap (fun i => [fR i, gR i]) := by
      dsimp only [compCycEdges, splitMid, fR, gR, fP, gP]
      rw [List.flatMap_map]
    rw [hREq]
    let R : List (R3 × R3) := (List.finRange n).flatMap (fun i => [fR i, gR i])
    change compCycEdges P = R
    obtain ⟨hRLen_raw, hRGet_raw⟩ := hFlat2 (List.finRange n) fR gR
    have hRLen : R.length = 2 * n := by
      dsimp only [R]
      rw [hRLen_raw, List.length_finRange]
    have hCycPLen : (compCycEdges P).length = 2 * n := by
      dsimp only [compCycEdges]
      rw [List.length_map, List.length_finRange, hPLen]
    refine List.ext_getElem (hCycPLen.trans hRLen.symm) ?_
    intro k hk1 hk2
    have hk_2n : k < 2 * n := by omega
    let q : ℕ := k / 2
    have hq_lt : q < n := by omega
    have hq_fin : q < (List.finRange n).length := by rw [List.length_finRange]; exact hq_lt
    have hFinRange_get : ∀ (m : ℕ) (hm : m < n) (hm' : m < (List.finRange n).length),
        (List.finRange n)[m]'hm' = ⟨m, hm⟩ := by
      intro m hm hm'
      apply Fin.ext
      simp [List.getElem_finRange]
    obtain ⟨hPeven, hPodd⟩ := hPGet_raw q hq_fin
    rw [hFinRange_get q hq_lt hq_fin] at hPeven hPodd
    obtain ⟨hReven, hRodd⟩ := hRGet_raw q hq_fin
    rw [hFinRange_get q hq_lt hq_fin] at hReven hRodd
    have hLhs_k : (compCycEdges P)[k]'hk1 =
        (P[k]'(by omega), P[(k + 1) % P.length]'(Nat.mod_lt _ (by omega))) := by
      simp only [compCycEdges, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    rw [hLhs_k]
    rcases Nat.mod_two_eq_zero_or_one k with hk_even | hk_odd
    · have hk_eq : k = 2 * q := by omega
      have hMod : (k + 1) % P.length = 2 * q + 1 := by
        rw [hPLen, hk_eq]
        exact Nat.mod_eq_of_lt (by omega)
      have hP1 : P[k]'(by omega) = fP ⟨q, hq_lt⟩ := by
        trans P[2 * q]'(by omega)
        · congr 1
        · exact hPeven
      have hP2 : P[(k + 1) % P.length]'(Nat.mod_lt _ (by omega)) = gP ⟨q, hq_lt⟩ := by
        trans P[2 * q + 1]'(by omega)
        · congr 1
        · exact hPodd
      have hRk : R[k]'hk2 = fR ⟨q, hq_lt⟩ := by
        trans R[2 * q]'(by omega)
        · congr 1
        · exact hReven
      rw [hP1, hP2]
      exact hRk.symm
    · have hk_eq : k = 2 * q + 1 := by omega
      let q' : ℕ := (q + 1) % n
      have hq'_lt : q' < n := Nat.mod_lt _ hn_pos
      have hq'_fin : q' < (List.finRange n).length := by rw [List.length_finRange]; exact hq'_lt
      have hPeven' := (hPGet_raw q' hq'_fin).1
      rw [hFinRange_get q' hq'_lt hq'_fin] at hPeven'
      have hMod : (k + 1) % P.length = 2 * q' := by
        rw [hPLen, hk_eq]
        dsimp only [q']
        by_cases hq1 : q + 1 < n
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hq1]
          omega
        · have hqn : q + 1 = n := by omega
          have h2n : 2 * q + 1 + 1 = 2 * n := by omega
          rw [h2n, hqn, Nat.mod_self, Nat.mod_self]
      have hP1 : P[k]'(by omega) = gP ⟨q, hq_lt⟩ := by
        trans P[2 * q + 1]'(by omega)
        · congr 1
        · exact hPodd
      have hP2 : P[(k + 1) % P.length]'(Nat.mod_lt _ (by omega)) = fP ⟨q', hq'_lt⟩ := by
        trans P[2 * q']'(by omega)
        · congr 1
        · exact hPeven'
      have hRk : R[k]'hk2 = gR ⟨q, hq_lt⟩ := by
        trans R[2 * q + 1]'(by omega)
        · congr 1
        · exact hRodd
      rw [hP1, hP2]
      exact hRk.symm

  have hRevPermP : ((compRevCycEdges Q).flatMap splitMid).Perm (compRevCycEdges P) := by
    dsimp only [compRevCycEdges]
    rw [List.flatMap_map, hCycEqP, List.map_flatMap]
    refine hPermFlatCongr (compCycEdges Q) _ _ ?_
    rintro ⟨a, b⟩ _
    dsimp only [splitMid, List.map]
    rw [add_comm b a]
    exact List.Perm.swap _ _ []

  exact ⟨hLen6, hPNodup, hCycEqP, hRevPermP⟩


theorem gluing_single_cap_along_full_seam (M D : List AnnTri3)
    (P : List R3) (B_rest : List (R3 × R3))
    (hOri_M : IsOrientedTriSurf2 M)
    (hOri_D : IsOrientedTriSurf2 D)
    (hLen_P : 4 ≤ P.length)
    (hNodup_P : P.Nodup)
    (hBdry_D : (annBdryEdges D).Perm (compCycEdges P))
    (hBdry_M : (annBdryEdges M).Perm (B_rest ++ compRevCycEdges P))
    (hDisj_Brest : Disjoint {z : R3 | ∃ e ∈ B_rest, z ∈ segment ℝ e.1 e.2} (annSurfCarrier D))
    (hInter_DM : annSurfCarrier D ∩ annSurfCarrier M = annBdryCarrier D)
    (hFull_D : ∀ τ ∈ D,
      annTriSet τ ∩ annBdryCarrier D =
        convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ {w : R3 | w ∈ P}))
    (hEdges_D : ∀ d ∈ annDirEdges D, d.1 ∈ P → d.2 ∈ P → d ∈ compCycEdges P)
    (hFull_M : ∀ τ ∈ M,
      annTriSet τ ∩ annBdryCarrier D =
        convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ {w : R3 | w ∈ P}))
    (hEdges_M : ∀ d ∈ annDirEdges M, d.1 ∈ P → d.2 ∈ P → d ∈ compRevCycEdges P) :
    IsOrientedTriSurf2 (M ++ D) ∧
    (annBdryEdges (M ++ D)).Perm B_rest ∧
    annNegTwoChi (M ++ D) = annNegTwoChi M + annNegTwoChi D ∧
    (∀ v ∈ annSurfVerts D, v ∈ annSurfVerts M ↔ v ∈ P) :=
by
  letI : DecidableEq R3 := Classical.decEq R3

  
  
  
  have hTriDist : ∀ {p₀ p₁ p₂ : R3},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) → p₀ ≠ p₁ ∧ p₁ ≠ p₂ ∧ p₀ ≠ p₂ := by
    intro p₀ p₁ p₂ hNC
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact hNC ((collinear_pair ℝ p₀ p₂).subset (by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> tauto))
    · rintro rfl
      exact hNC ((collinear_pair ℝ p₀ p₁).subset (by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> tauto))
    · rintro rfl
      exact hNC ((collinear_pair ℝ p₀ p₁).subset (by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> tauto))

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

  have hDirAppend : annDirEdges (M ++ D) = annDirEdges M ++ annDirEdges D := by
    dsimp only [annDirEdges]
    exact List.flatMap_append

  have hVertsAppend : ∀ v : R3,
      v ∈ annSurfVerts (M ++ D) ↔ v ∈ annSurfVerts M ∨ v ∈ annSurfVerts D := by
    intro v
    rw [hMemVerts, hMemVerts, hMemVerts]
    simp only [List.mem_append]
    exact ⟨fun ⟨t, ht, hv⟩ => ht.elim (fun h => Or.inl ⟨t, h, hv⟩) (fun h => Or.inr ⟨t, h, hv⟩),
           fun h => h.elim (fun ⟨t, ht, hv⟩ => ⟨t, Or.inl ht, hv⟩)
                           (fun ⟨t, ht, hv⟩ => ⟨t, Or.inr ht, hv⟩)⟩

  have hSub_D : ∀ e ∈ compCycEdges P, e ∈ annBdryEdges D :=
    fun _ he => hBdry_D.mem_iff.mpr he
  have hSub_M : ∀ e ∈ compRevCycEdges P, e ∈ annBdryEdges M :=
    fun _ he => hBdry_M.mem_iff.mpr (List.mem_append_right B_rest he)
  have hDirSub_D : ∀ e ∈ compCycEdges P, e ∈ annDirEdges D :=
    fun _ he => (List.mem_filter.mp (hSub_D _ he)).1
  have hDirSub_M : ∀ e ∈ compRevCycEdges P, e ∈ annDirEdges M :=
    fun _ he => (List.mem_filter.mp (hSub_M _ he)).1

  have hMemRevIff : ∀ d : R3 × R3,
      d ∈ compRevCycEdges P ↔ (d.2, d.1) ∈ compCycEdges P := by
    rintro ⟨u, w⟩
    dsimp only [compRevCycEdges]
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      cases heq
      exact hab
    · intro hwu
      exact ⟨(w, u), hwu, rfl⟩

  have hPredMod : ∀ {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (hi : i < n),
      ((i + n - 1) % n + 1) % n = i := by
    intro n hn i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega : n - 1 < n), show n - 1 + 1 = n by omega, Nat.mod_self]
    · have h1 : i + n - 1 = (i - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < n),
        show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]

  have hP_in_DM : ∀ w ∈ P, w ∈ annSurfVerts D ∧ w ∈ annSurfVerts M := by
    intro w hw
    rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
    have hPosP : 0 < P.length := by omega
    let e : R3 × R3 := (P[i]'hi, P[(i + 1) % P.length]'(Nat.mod_lt _ hPosP))
    have he_cyc : e ∈ compCycEdges P := by
      dsimp only [compCycEdges]
      rw [List.mem_map]
      exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
    have he_rev : (e.2, e.1) ∈ compRevCycEdges P := (hMemRevIff (e.2, e.1)).mpr he_cyc
    exact ⟨(hDirEdgeVerts D e (hDirSub_D e he_cyc)).1,
           (hDirEdgeVerts M (e.2, e.1) (hDirSub_M (e.2, e.1) he_rev)).2⟩

  have hCycAsymm : ∀ d : R3 × R3, d ∈ compCycEdges P → d ∉ compRevCycEdges P := by
    rintro ⟨u, w⟩ h1 h2
    have h2' : (w, u) ∈ compCycEdges P := (hMemRevIff (u, w)).mp h2
    dsimp only [compCycEdges] at h1 h2'
    rw [List.mem_map] at h1 h2'
    rcases h1 with ⟨⟨i, hi⟩, _, hEq1⟩
    rcases h2' with ⟨⟨j, hj⟩, _, hEq2⟩
    dsimp only at hEq1 hEq2
    have hu1 : P[i]'hi = u := congrArg Prod.fst hEq1
    have hw1 : P[(i + 1) % P.length]'(Nat.mod_lt _ (by omega)) = w := congrArg Prod.snd hEq1
    have hw2 : P[j]'hj = w := congrArg Prod.fst hEq2
    have hu2 : P[(j + 1) % P.length]'(Nat.mod_lt _ (by omega)) = u := congrArg Prod.snd hEq2
    have hj_eq : j = (i + 1) % P.length :=
      (hNodup_P.getElem_inj_iff (hi := hj) (hj := Nat.mod_lt _ (by omega))).mp (hw2.trans hw1.symm)
    have hi_eq : i = (j + 1) % P.length :=
      (hNodup_P.getElem_inj_iff (hi := hi) (hj := Nat.mod_lt _ (by omega))).mp (hu1.trans hu2.symm)
    by_cases h_i1 : i + 1 < P.length
    · rw [Nat.mod_eq_of_lt h_i1] at hj_eq
      by_cases h_j1 : j + 1 < P.length
      · rw [Nat.mod_eq_of_lt h_j1] at hi_eq
        omega
      · have hj_m : j + 1 = P.length := by omega
        rw [hj_m, Nat.mod_self] at hi_eq
        omega
    · have hi_m : i + 1 = P.length := by omega
      rw [hi_m, Nat.mod_self] at hj_eq
      subst hj_eq
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < P.length)] at hi_eq
      omega

  have hNo3Cyc : ∀ a b c : R3,
      (a, b) ∈ compCycEdges P → (b, c) ∈ compCycEdges P → (c, a) ∉ compCycEdges P := by
    intro a b c hab hbc hca
    dsimp only [compCycEdges] at hab hbc hca
    rw [List.mem_map] at hab hbc hca
    rcases hab with ⟨⟨i, hi⟩, _, hEq1⟩
    rcases hbc with ⟨⟨j, hj⟩, _, hEq2⟩
    rcases hca with ⟨⟨k, hk⟩, _, hEq3⟩
    dsimp only at hEq1 hEq2 hEq3
    have hj_eq : j = (i + 1) % P.length :=
      (hNodup_P.getElem_inj_iff (hi := hj) (hj := Nat.mod_lt _ (by omega))).mp
        ((congrArg Prod.fst hEq2).trans (congrArg Prod.snd hEq1).symm)
    have hk_eq : k = (j + 1) % P.length :=
      (hNodup_P.getElem_inj_iff (hi := hk) (hj := Nat.mod_lt _ (by omega))).mp
        ((congrArg Prod.fst hEq3).trans (congrArg Prod.snd hEq2).symm)
    have hi_eq : i = (k + 1) % P.length :=
      (hNodup_P.getElem_inj_iff (hi := hi) (hj := Nat.mod_lt _ (by omega))).mp
        ((congrArg Prod.fst hEq1).trans (congrArg Prod.snd hEq3).symm)
    by_cases h1 : i + 1 = P.length
    · rw [h1, Nat.mod_self] at hj_eq
      subst hj_eq
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < P.length)] at hk_eq
      subst hk_eq
      rw [Nat.mod_eq_of_lt (by omega : 2 < P.length)] at hi_eq
      omega
    · rw [Nat.mod_eq_of_lt (by omega : i + 1 < P.length)] at hj_eq
      subst hj_eq
      by_cases h2 : i + 2 = P.length
      · rw [show i + 1 + 1 = P.length by omega, Nat.mod_self] at hk_eq
        subst hk_eq
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < P.length)] at hi_eq
        omega
      · rw [Nat.mod_eq_of_lt (by omega : i + 1 + 1 < P.length)] at hk_eq
        subst hk_eq
        by_cases h3 : i + 3 = P.length
        · rw [show i + 1 + 1 + 1 = P.length by omega, Nat.mod_self] at hi_eq
          omega
        · rw [Nat.mod_eq_of_lt (by omega : i + 1 + 1 + 1 < P.length)] at hi_eq
          omega

  have hNo3RevCyc : ∀ a b c : R3,
      (a, b) ∈ compRevCycEdges P → (b, c) ∈ compRevCycEdges P → (c, a) ∉ compRevCycEdges P := by
    intro a b c hab hbc hca
    exact hNo3Cyc c b a
      ((hMemRevIff (b, c)).mp hbc)
      ((hMemRevIff (a, b)).mp hab)
      ((hMemRevIff (c, a)).mp hca)

  have hTriEdgesInDir : ∀ (K : List AnnTri3) (τ : AnnTri3), τ ∈ K →
      (τ.1, τ.2.1) ∈ annDirEdges K ∧
      (τ.2.1, τ.2.2) ∈ annDirEdges K ∧
      (τ.2.2, τ.1) ∈ annDirEdges K := by
    intro K τ hτ
    dsimp only [annDirEdges]
    exact ⟨List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩,
           List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩,
           List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩⟩

  have hNoAllSeam_M : ∀ τ ∈ M, ¬ (τ.1 ∈ P ∧ τ.2.1 ∈ P ∧ τ.2.2 ∈ P) := by
    rintro τ hτ ⟨h1, h2, h3⟩
    rcases hTriEdgesInDir M τ hτ with ⟨he12, he23, he31⟩
    exact hNo3RevCyc τ.1 τ.2.1 τ.2.2
      (hEdges_M _ he12 h1 h2) (hEdges_M _ he23 h2 h3) (hEdges_M _ he31 h3 h1)

  
  
  
  have hVerts_DM : ∀ v ∈ annSurfVerts D, v ∈ annSurfVerts M ↔ v ∈ P := by
    intro v hvD
    constructor
    · intro hvM
      rcases (hMemVerts D v).mp hvD with ⟨τ₁, hτ₁, hvτ₁⟩
      have hv_carD : v ∈ annSurfCarrier D :=
        ⟨τ₁, hτ₁, subset_convexHull ℝ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) hvτ₁⟩
      have hv_carM : v ∈ annSurfCarrier M := hVertInCar M v hvM
      have hv_bdry : v ∈ annBdryCarrier D := by
        rw [← hInter_DM]
        exact ⟨hv_carD, hv_carM⟩
      have hv_full : v ∈ convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {w : R3 | w ∈ P}) := by
        rw [← hFull_D τ₁ hτ₁]
        exact ⟨subset_convexHull ℝ _ hvτ₁, hv_bdry⟩
      have hv_sing : v ∈ convexHull ℝ ({v} : Set R3) := subset_convexHull ℝ {v} rfl
      have hSub1 : ({v} : Set R3) ⊆ {τ₁.1, τ₁.2.1, τ₁.2.2} :=
        Set.singleton_subset_iff.mpr hvτ₁
      have hSub2 : (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {w : R3 | w ∈ P}) ⊆
          {τ₁.1, τ₁.2.1, τ₁.2.2} := Set.inter_subset_left
      have hv_inter : v ∈ convexHull ℝ
          (({v} : Set R3) ∩ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {w : R3 | w ∈ P})) := by
        rw [← hHullInter3 (hOri_D.2.2.1 τ₁ hτ₁) hSub1 hSub2]
        exact ⟨hv_sing, hv_full⟩
      by_contra hv_not_P
      have hEmpty : (({v} : Set R3) ∩ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {w : R3 | w ∈ P})) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl _ hxP
        exact hv_not_P hxP
      rw [hEmpty, convexHull_empty] at hv_inter
      exact hv_inter
    · intro hvP
      exact (hP_in_DM v hvP).2

  have hDisjDir_MD : ∀ d ∈ annDirEdges M, d ∉ annDirEdges D := by
    intro d hdM hdD
    have hd1P : d.1 ∈ P :=
      (hVerts_DM d.1 (hDirEdgeVerts D d hdD).1).mp (hDirEdgeVerts M d hdM).1
    have hd2P : d.2 ∈ P :=
      (hVerts_DM d.2 (hDirEdgeVerts D d hdD).2).mp (hDirEdgeVerts M d hdM).2
    exact hCycAsymm d (hEdges_D d hdD hd1P hd2P) (hEdges_M d hdM hd1P hd2P)

  have hDirNodup_MD : (annDirEdges (M ++ D)).Nodup := by
    rw [hDirAppend]
    exact List.nodup_append.mpr
      ⟨hOri_M.2.1, hOri_D.2.1, fun d₁ hd₁ d₂ hd₂ hEq => hDisjDir_MD d₁ hd₁ (hEq ▸ hd₂)⟩

  have hNodup_MD : (M ++ D).Nodup := by
    refine List.nodup_append.mpr ⟨hOri_M.1, hOri_D.1, fun τ₁ hτ₁ τ₂ hτ₂ hEq => ?_⟩
    subst hEq
    exact hDisjDir_MD (τ₁.1, τ₁.2.1) (hTriEdgesInDir M τ₁ hτ₁).1 (hTriEdgesInDir D τ₁ hτ₂).1

  have hNonCol_MD : ∀ t ∈ M ++ D, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro t ht
    rcases List.mem_append.mp ht with htM | htD
    · exact hOri_M.2.2.1 t htM
    · exact hOri_D.2.2.1 t htD

  have hCrossConf_DM : ∀ τ₁ ∈ D, ∀ τ₂ ∈ M,
      annTriSet τ₁ ∩ annTriSet τ₂ =
        convexHull ℝ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3)) := by
    intro τ₁ hτ₁ τ₂ hτ₂
    apply Set.Subset.antisymm
    · intro z ⟨hz₁, hz₂⟩
      have hz_bdry : z ∈ annBdryCarrier D := by
        rw [← hInter_DM]
        exact ⟨⟨τ₁, hτ₁, hz₁⟩, ⟨τ₂, hτ₂, hz₂⟩⟩
      let F₁ : Set R3 := ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ {w : R3 | w ∈ P}
      let F₂ : Set R3 := ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) ∩ {w : R3 | w ∈ P}
      have hz_F₁ : z ∈ convexHull ℝ F₁ := by
        rw [← hFull_D τ₁ hτ₁]
        exact ⟨hz₁, hz_bdry⟩
      have hz_F₂ : z ∈ convexHull ℝ F₂ := by
        rw [← hFull_M τ₂ hτ₂]
        exact ⟨hz₂, hz_bdry⟩
      have hEdgeInD : ∀ u w : R3, (u, w) ∈ annDirEdges M → u ∈ P → w ∈ P →
          ∃ σ₂ ∈ D, ({u, w} : Set R3) ⊆ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3) := by
        intro u w huwM huP hwP
        have hrev : (u, w) ∈ compRevCycEdges P := hEdges_M (u, w) huwM huP hwP
        have hcyc : (w, u) ∈ compCycEdges P := (hMemRevIff (u, w)).mp hrev
        have hdirD : (w, u) ∈ annDirEdges D := hDirSub_D (w, u) hcyc
        dsimp only [annDirEdges] at hdirD
        rw [List.mem_flatMap] at hdirD
        rcases hdirD with ⟨σ₂, hσ₂, hmem⟩
        refine ⟨σ₂, hσ₂, ?_⟩
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hEq | hEq | hEq <;> cases hEq <;> rcases hx with rfl | rfl <;> tauto
      have hVertInD : ∀ u : R3, u ∈ P →
          ∃ σ₂ ∈ D, ({u} : Set R3) ⊆ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3) := by
        intro u huP
        rcases (hMemVerts D u).mp (hP_in_DM u huP).1 with ⟨σ₂, hσ₂, huσ₂⟩
        exact ⟨σ₂, hσ₂, Set.singleton_subset_iff.mpr huσ₂⟩
      have hCoverF₂ : F₂ = ∅ ∨ ∃ σ₂ ∈ D, F₂ ⊆ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3) := by
        rcases hTriEdgesInDir M τ₂ hτ₂ with ⟨he12, he23, he31⟩
        by_cases ha : τ₂.1 ∈ P
        · by_cases hb : τ₂.2.1 ∈ P
          · by_cases hc : τ₂.2.2 ∈ P
            · exact False.elim (hNoAllSeam_M τ₂ hτ₂ ⟨ha, hb, hc⟩)
            · rcases hEdgeInD τ₂.1 τ₂.2.1 he12 ha hb with ⟨σ₂, hσ₂, hsub⟩
              refine Or.inr ⟨σ₂, hσ₂, fun x hx => hsub ?_⟩
              rcases hx with ⟨hxV, hxP⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV ⊢
              rcases hxV with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hc hxP)
          · by_cases hc : τ₂.2.2 ∈ P
            · rcases hEdgeInD τ₂.2.2 τ₂.1 he31 hc ha with ⟨σ₂, hσ₂, hsub⟩
              refine Or.inr ⟨σ₂, hσ₂, fun x hx => hsub ?_⟩
              rcases hx with ⟨hxV, hxP⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV ⊢
              rcases hxV with rfl | rfl | rfl
              · exact Or.inr rfl
              · exact False.elim (hb hxP)
              · exact Or.inl rfl
            · rcases hVertInD τ₂.1 ha with ⟨σ₂, hσ₂, hsub⟩
              refine Or.inr ⟨σ₂, hσ₂, fun x hx => hsub ?_⟩
              rcases hx with ⟨hxV, hxP⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV ⊢
              rcases hxV with rfl | rfl | rfl
              · rfl
              · exact False.elim (hb hxP)
              · exact False.elim (hc hxP)
        · by_cases hb : τ₂.2.1 ∈ P
          · by_cases hc : τ₂.2.2 ∈ P
            · rcases hEdgeInD τ₂.2.1 τ₂.2.2 he23 hb hc with ⟨σ₂, hσ₂, hsub⟩
              refine Or.inr ⟨σ₂, hσ₂, fun x hx => hsub ?_⟩
              rcases hx with ⟨hxV, hxP⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV ⊢
              rcases hxV with rfl | rfl | rfl
              · exact False.elim (ha hxP)
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rcases hVertInD τ₂.2.1 hb with ⟨σ₂, hσ₂, hsub⟩
              refine Or.inr ⟨σ₂, hσ₂, fun x hx => hsub ?_⟩
              rcases hx with ⟨hxV, hxP⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV ⊢
              rcases hxV with rfl | rfl | rfl
              · exact False.elim (ha hxP)
              · rfl
              · exact False.elim (hc hxP)
          · by_cases hc : τ₂.2.2 ∈ P
            · rcases hVertInD τ₂.2.2 hc with ⟨σ₂, hσ₂, hsub⟩
              refine Or.inr ⟨σ₂, hσ₂, fun x hx => hsub ?_⟩
              rcases hx with ⟨hxV, hxP⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxV ⊢
              rcases hxV with rfl | rfl | rfl
              · exact False.elim (ha hxP)
              · exact False.elim (hb hxP)
              · rfl
            · left
              ext x
              simp only [F₂, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              rintro (rfl | rfl | rfl) hxP
              · exact ha hxP
              · exact hb hxP
              · exact hc hxP
      rcases hCoverF₂ with hEmpty | ⟨σ₂, hσ₂, hF₂_sub⟩
      · rw [hEmpty, convexHull_empty] at hz_F₂
        exact False.elim hz_F₂
      · have hz_σ₂ : z ∈ annTriSet σ₂ := convexHull_mono hF₂_sub hz_F₂
        have hz_τ₁σ₂ : z ∈ convexHull ℝ
            (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3)) := by
          rw [← hOri_D.2.2.2.1 τ₁ hτ₁ σ₂ hσ₂]
          exact ⟨hz₁, hz_σ₂⟩
        have hz_step1 : z ∈ convexHull ℝ
            (F₁ ∩ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3))) := by
          rw [← hHullInter3 (hOri_D.2.2.1 τ₁ hτ₁) Set.inter_subset_left Set.inter_subset_left]
          exact ⟨hz_F₁, hz_τ₁σ₂⟩
        have hSub_step1 :
            F₁ ∩ (({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3)) ⊆
              F₁ ∩ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3) :=
          fun _ hx => ⟨hx.1, hx.2.2⟩
        have hz_step1' : z ∈ convexHull ℝ (F₁ ∩ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3)) :=
          convexHull_mono hSub_step1 hz_step1
        have hz_step2 : z ∈ convexHull ℝ
            ((F₁ ∩ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3)) ∩ F₂) := by
          rw [← hHullInter3 (hOri_D.2.2.1 σ₂ hσ₂) Set.inter_subset_right hF₂_sub]
          exact ⟨hz_step1', hz_F₂⟩
        have hSub_step2 :
            (F₁ ∩ ({σ₂.1, σ₂.2.1, σ₂.2.2} : Set R3)) ∩ F₂ ⊆
              ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) ∩ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) :=
          fun _ hx => ⟨hx.1.1.1, hx.2.1⟩
        exact convexHull_mono hSub_step2 hz_step2
    · intro z hz
      exact ⟨convexHull_mono Set.inter_subset_left hz,
             convexHull_mono Set.inter_subset_right hz⟩

  have hConf_MD : ∀ t₁ ∈ M ++ D, ∀ t₂ ∈ M ++ D,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂
    rcases List.mem_append.mp ht₁ with ht₁M | ht₁D
    · rcases List.mem_append.mp ht₂ with ht₂M | ht₂D
      · exact hOri_M.2.2.2.1 t₁ ht₁M t₂ ht₂M
      · rw [Set.inter_comm (annTriSet t₁) (annTriSet t₂),
            Set.inter_comm ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)]
        exact hCrossConf_DM t₂ ht₂D t₁ ht₁M
    · rcases List.mem_append.mp ht₂ with ht₂M | ht₂D
      · exact hCrossConf_DM t₁ ht₁D t₂ ht₂M
      · exact hOri_D.2.2.2.1 t₁ ht₁D t₂ ht₂D

  
  
  
  have hLinkL1 : ∀ {K : List AnnTri3} {v x y : R3},
      (x, y) ∈ annLinkArrows K v →
      (v, x) ∈ annDirEdges K ∧ (y, v) ∈ annDirEdges K ∧ (x, y) ∈ annDirEdges K := by
    intro K v x y hxy
    dsimp only [annLinkArrows] at hxy
    rw [List.mem_filterMap] at hxy
    rcases hxy with ⟨t, ht, hopt⟩
    simp only [decide_eq_true_eq] at hopt
    rcases hTriEdgesInDir K t ht with ⟨he12, he23, he31⟩
    split_ifs at hopt with h1 h2 h3
    · cases hopt
      subst h1
      exact ⟨he12, he31, he23⟩
    · cases hopt
      subst h2
      exact ⟨he23, he12, he31⟩
    · cases hopt
      subst h3
      exact ⟨he31, he23, he12⟩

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

  have hBdryFan : ∀ {K : List AnnTri3} (hOri : IsOrientedTriSurf2 K)
      {v w_out w_in : R3}
      (hOut : (v, w_out) ∈ annBdryEdges K)
      (hIn : (w_in, v) ∈ annBdryEdges K),
      ∃ us : List R3,
        us.Nodup ∧
        v ∉ us ∧
        2 ≤ us.length ∧
        (annLinkArrows K v).Perm ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by omega), us[i.val + 1]'(by omega))) ∧
        (∀ h0 : 0 < us.length, us[0]'h0 = w_out) ∧
        (∀ hL : us.length - 1 < us.length, us[us.length - 1]'hL = w_in) ∧
        (∀ (k : ℕ) (hk : k + 1 < us.length), 0 < k →
          (v, us[k]'(Nat.lt_of_succ_lt hk)) ∈ annDirEdges K ∧
          (us[k]'(Nat.lt_of_succ_lt hk), v) ∈ annDirEdges K) ∧
        (∀ z ∈ us, z ∈ annSurfVerts K) := by
    intro K hOri v w_out w_in hOut hIn
    dsimp only [annBdryEdges] at hOut hIn
    rw [List.mem_filter] at hOut hIn
    simp only [decide_eq_true_eq] at hOut hIn
    rcases hOut with ⟨hOut_dir, hOut_rev⟩
    rcases hIn with ⟨hIn_dir, hIn_rev⟩
    have hv_vert : v ∈ annSurfVerts K := (hDirEdgeVerts K (v, w_out) hOut_dir).1
    obtain ⟨us, hNodup_us, hv_not_us, hBranches⟩ := hOri.2.2.2.2 v hv_vert
    obtain ⟨y₀, hy₀⟩ := (hLinkL2 hOri.2.2.1).mp hOut_dir
    obtain ⟨x₀, hx₀⟩ := (hLinkL3 hOri.2.2.1).mp hIn_dir
    have hNoIn_out : ∀ x : R3, (x, w_out) ∉ annLinkArrows K v :=
      fun x hx => hOut_rev ((hLinkL3 hOri.2.2.1).mpr ⟨x, hx⟩)
    have hNoOut_in : ∀ y : R3, (w_in, y) ∉ annLinkArrows K v :=
      fun y hy => hIn_rev ((hLinkL2 hOri.2.2.1).mpr ⟨y, hy⟩)
    rcases hBranches with ⟨hLen3, hPermCyc⟩ | ⟨hLen2, hPermLin⟩
    · exfalso
      have hMemCyc := hPermCyc.mem_iff.mp hy₀
      rw [List.mem_map] at hMemCyc
      rcases hMemCyc with ⟨i, _, hEq⟩
      have hui : us[i.val]'i.isLt = w_out := congrArg Prod.fst hEq
      let iprev : ℕ := (i.val + us.length - 1) % us.length
      have hiprev_lt : iprev < us.length := Nat.mod_lt _ (by omega)
      have hiprev_succ : (iprev + 1) % us.length = i.val :=
        hPredMod (by omega : 2 ≤ us.length) i.val i.isLt
      have hBadMem : (us[iprev]'hiprev_lt, w_out) ∈ annLinkArrows K v := by
        refine hPermCyc.mem_iff.mpr ?_
        rw [List.mem_map]
        refine ⟨⟨iprev, hiprev_lt⟩, List.mem_finRange _, ?_⟩
        refine Prod.ext rfl ?_
        simp only [hiprev_succ]
        exact hui
      exact hNoIn_out (us[iprev]'hiprev_lt) hBadMem
    · refine ⟨us, hNodup_us, hv_not_us, hLen2, hPermLin, ?_, ?_, ?_, ?_⟩
      · intro h0
        have hMemLin := hPermLin.mem_iff.mp hy₀
        rw [List.mem_map] at hMemLin
        rcases hMemLin with ⟨i, _, hEq⟩
        have hui : us[i.val]'(by omega) = w_out := congrArg Prod.fst hEq
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · simpa only [hi0] using hui
        · exfalso
          have hprev : i.val - 1 < us.length - 1 := by omega
          have hBad : (us[i.val - 1]'(by omega), w_out) ∈ annLinkArrows K v := by
            refine hPermLin.mem_iff.mpr ?_
            rw [List.mem_map]
            refine ⟨⟨i.val - 1, hprev⟩, List.mem_finRange _, ?_⟩
            refine Prod.ext rfl ?_
            have hidx : i.val - 1 + 1 = i.val := by omega
            simp only [hidx]
            exact hui
          exact hNoIn_out _ hBad
      · intro hL
        have hMemLin := hPermLin.mem_iff.mp hx₀
        rw [List.mem_map] at hMemLin
        rcases hMemLin with ⟨j, _, hEq⟩
        have huj : us[j.val + 1]'(by omega) = w_in := congrArg Prod.snd hEq
        by_cases hj_end : j.val + 1 = us.length - 1
        · simp only [← hj_end]
          exact huj
        · exfalso
          have hnext : j.val + 1 < us.length - 1 := by have := j.isLt; omega
          have hBad : (w_in, us[j.val + 2]'(by omega)) ∈ annLinkArrows K v := by
            refine hPermLin.mem_iff.mpr ?_
            rw [List.mem_map]
            refine ⟨⟨j.val + 1, hnext⟩, List.mem_finRange _, ?_⟩
            exact Prod.ext huj rfl
          exact hNoOut_in _ hBad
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

  have hFans_MD : ∀ v ∈ annSurfVerts (M ++ D), IsValidVertexFan (annLinkArrows (M ++ D) v) v := by
    intro v hvMD
    have hArrowsAppend : annLinkArrows (M ++ D) v = annLinkArrows M v ++ annLinkArrows D v := by
      dsimp only [annLinkArrows]
      exact List.filterMap_append
    by_cases hvP : v ∈ P
    · rcases List.mem_iff_getElem.mp hvP with ⟨j, hj, rfl⟩
      set v := P[j]'hj
      have hPosP : 0 < P.length := by omega
      let j_next : ℕ := (j + 1) % P.length
      let j_prev : ℕ := (j + P.length - 1) % P.length
      have hj_next : j_next < P.length := Nat.mod_lt _ hPosP
      have hj_prev : j_prev < P.length := Nat.mod_lt _ hPosP
      let w_next : R3 := P[j_next]'hj_next
      let w_prev : R3 := P[j_prev]'hj_prev
      have hw_next_P : w_next ∈ P := List.getElem_mem hj_next
      have hw_prev_P : w_prev ∈ P := List.getElem_mem hj_prev
      have hv_next_cyc : (v, w_next) ∈ compCycEdges P := by
        dsimp only [compCycEdges]
        rw [List.mem_map]
        exact ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩
      have hprev_v_cyc : (w_prev, v) ∈ compCycEdges P := by
        dsimp only [compCycEdges]
        rw [List.mem_map]
        refine ⟨⟨j_prev, hj_prev⟩, List.mem_finRange _, ?_⟩
        refine Prod.ext rfl ?_
        have hmod : (j_prev + 1) % P.length = j :=
          hPredMod (by omega : 2 ≤ P.length) j hj
        simp only [hmod, v]
      have hv_prev_rev : (v, w_prev) ∈ compRevCycEdges P := (hMemRevIff (v, w_prev)).mpr hprev_v_cyc
      have hnext_v_rev : (w_next, v) ∈ compRevCycEdges P := (hMemRevIff (w_next, v)).mpr hv_next_cyc
      obtain ⟨usM, hNodupM, hvNotM, hLen2M, hPermM, hM0, hML, hIntM, hSubVertsM⟩ :=
        hBdryFan hOri_M (hSub_M _ hv_prev_rev) (hSub_M _ hnext_v_rev)
      obtain ⟨usD, hNodupD, hvNotD, hLen2D, hPermD, hD0, hDL, hIntD, hSubVertsD⟩ :=
        hBdryFan hOri_D (hSub_D _ hv_next_cyc) (hSub_D _ hprev_v_cyc)
      have hLen3M : 3 ≤ usM.length := by
        by_contra hlt
        have hEq2 : usM.length = 2 := by omega
        have hArrow : (w_prev, w_next) ∈ annLinkArrows M v := by
          refine hPermM.mem_iff.mpr ?_
          rw [List.mem_map]
          refine ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
          refine Prod.ext (hM0 (by omega)) ?_
          have hidx : (0 : ℕ) + 1 = usM.length - 1 := by omega
          simp only [hidx, hML (by omega)]
        rcases hLinkL1 hArrow with ⟨he1, he2, he3⟩
        exact hNo3RevCyc v w_prev w_next
          (hEdges_M _ he1 hvP hw_prev_P)
          (hEdges_M _ he3 hw_prev_P hw_next_P)
          (hEdges_M _ he2 hw_next_P hvP)
      have hLen3D : 3 ≤ usD.length := by
        by_contra hlt
        have hEq2 : usD.length = 2 := by omega
        have hArrow : (w_next, w_prev) ∈ annLinkArrows D v := by
          refine hPermD.mem_iff.mpr ?_
          rw [List.mem_map]
          refine ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
          refine Prod.ext (hD0 (by omega)) ?_
          have hidx : (0 : ℕ) + 1 = usD.length - 1 := by omega
          simp only [hidx, hDL (by omega)]
        rcases hLinkL1 hArrow with ⟨he1, he2, he3⟩
        exact hNo3Cyc v w_next w_prev
          (hEdges_D _ he1 hvP hw_next_P)
          (hEdges_D _ he3 hw_next_P hw_prev_P)
          (hEdges_D _ he2 hw_prev_P hvP)
      let A : List R3 := usM.dropLast
      let B : List R3 := usD.dropLast
      let us_cyc : List R3 := A ++ B
      have ha : A.length = usM.length - 1 := List.length_dropLast
      have hb : B.length = usD.length - 1 := List.length_dropLast
      have hSplitM : A ++ [w_next] = usM := by
        have hne : usM ≠ [] := List.ne_nil_of_length_pos (by omega)
        have h := List.dropLast_append_getLast hne
        rw [List.getLast_eq_getElem hne, hML (by omega)] at h
        exact h
      have hSplitD : B ++ [w_prev] = usD := by
        have hne : usD ≠ [] := List.ne_nil_of_length_pos (by omega)
        have h := List.dropLast_append_getLast hne
        rw [List.getLast_eq_getElem hne, hDL (by omega)] at h
        exact h
      have hNodupM' : (A ++ [w_next]).Nodup := by rwa [hSplitM]
      have hNodupD' : (B ++ [w_prev]).Nodup := by rwa [hSplitD]
      have hNodupA : A.Nodup := (List.nodup_append.mp hNodupM').1
      have hw_next_not_A : w_next ∉ A := by
        intro hwA
        exact (List.nodup_append.mp hNodupM').2.2 w_next hwA w_next (List.mem_singleton.mpr rfl) rfl
      have hNodupB : B.Nodup := (List.nodup_append.mp hNodupD').1
      have hDisjAB : ∀ z ∈ A, z ∉ B := by
        intro z hzA hzB
        have hz_usM : z ∈ usM := by
          rw [← hSplitM]
          exact List.mem_append_left _ hzA
        rcases List.mem_iff_getElem.mp hzB with ⟨k, hkB, rfl⟩
        have hk_lt : k < usD.length - 1 := by omega
        have hB_eq : B[k]'hkB = usD[k]'(by omega) := List.getElem_dropLast hkB
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [hB_eq, hD0 (by omega)] at hzA
          exact hw_next_not_A hzA
        · rcases hIntD k (by omega) hkpos with ⟨hvz_D, hzv_D⟩
          have hz_vertM : B[k]'hkB ∈ annSurfVerts M := hSubVertsM _ hz_usM
          have hz_vertD : usD[k]'(by omega) ∈ annSurfVerts D :=
            hSubVertsD _ (List.getElem_mem (by omega))
          rw [hB_eq] at hz_vertM
          have hzP : usD[k]'(by omega) ∈ P := (hVerts_DM _ hz_vertD).mp hz_vertM
          have h1 : (v, usD[k]'(by omega)) ∈ compCycEdges P := hEdges_D _ hvz_D hvP hzP
          have h2 : (usD[k]'(by omega), v) ∈ compCycEdges P := hEdges_D _ hzv_D hzP hvP
          exact hCycAsymm (v, usD[k]'(by omega)) h1 ((hMemRevIff _).mpr h2)
      have hNodup_cyc : us_cyc.Nodup :=
        List.nodup_append.mpr ⟨hNodupA, hNodupB, fun a ha b hb hab => hDisjAB a ha (hab ▸ hb)⟩
      have hv_not_cyc : v ∉ us_cyc := by
        intro hv_in
        rcases List.mem_append.mp hv_in with hvA | hvB
        · exact hvNotM (List.dropLast_subset usM hvA)
        · exact hvNotD (List.dropLast_subset usD hvB)
      have hLen_cyc : 3 ≤ us_cyc.length := by
        dsimp only [us_cyc]
        rw [List.length_append, ha, hb]
        omega
      have hSpliceEq :
          ((List.finRange (usM.length - 1)).map fun i =>
            (usM[i.val]'(by omega), usM[i.val + 1]'(by omega))) ++
          ((List.finRange (usD.length - 1)).map fun i =>
            (usD[i.val]'(by omega), usD[i.val + 1]'(by omega))) =
          (List.finRange us_cyc.length).map fun i =>
            (us_cyc[i.val]'i.isLt,
             us_cyc[(i.val + 1) % us_cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        dsimp only [us_cyc]
        refine List.ext_getElem ?_ ?_
        · simp only [List.length_append, List.length_map, List.length_finRange, ha, hb]
        · intro k hk1 hk2
          simp only [List.length_map, List.length_finRange, List.length_append, ha, hb] at hk2
          rw [List.getElem_map, List.getElem_finRange]
          by_cases hk_lt_a : k < usM.length - 1
          · rw [List.getElem_append_left (by
              simp only [List.length_map, List.length_finRange]; exact hk_lt_a)]
            rw [List.getElem_map, List.getElem_finRange]
            have hkA : k < A.length := by omega
            have hfst : (A ++ B)[k]'(by rw [List.length_append]; omega) = usM[k]'(by omega) := by
              rw [List.getElem_append_left hkA, List.getElem_dropLast]
            by_cases hk_lastM : k + 1 < usM.length - 1
            · have hk1A : k + 1 < A.length := by omega
              have hmod : (k + 1) % (A ++ B).length = k + 1 :=
                Nat.mod_eq_of_lt (by rw [List.length_append]; omega)
              have hsnd : (A ++ B)[(k + 1) % (A ++ B).length]'(
                  Nat.mod_lt _ (by rw [List.length_append]; omega)) = usM[k + 1]'(by omega) := by
                simp only [hmod]
                rw [List.getElem_append_left hk1A, List.getElem_dropLast]
              exact Prod.ext hfst.symm hsnd.symm
            · have hmod : (k + 1) % (A ++ B).length = A.length := by
                rw [Nat.mod_eq_of_lt (by rw [List.length_append]; omega)]
                omega
              have hsnd : (A ++ B)[(k + 1) % (A ++ B).length]'(
                  Nat.mod_lt _ (by rw [List.length_append]; omega)) = usM[k + 1]'(by omega) := by
                simp only [hmod]
                rw [List.getElem_append_right (le_refl A.length)]
                simp only [Nat.sub_self]
                dsimp only [B]
                rw [List.getElem_dropLast, hD0 (by omega)]
                have hidx : k + 1 = usM.length - 1 := by omega
                simp only [hidx, hML (by omega)]
              exact Prod.ext hfst.symm hsnd.symm
          · have hk_ge_a : usM.length - 1 ≤ k := by omega
            rw [List.getElem_append_right (by
              simp only [List.length_map, List.length_finRange]; exact hk_ge_a)]
            simp only [List.length_map, List.length_finRange]
            rw [List.getElem_map, List.getElem_finRange]
            have hk_ge_A : A.length ≤ k := by omega
            have hfst : (A ++ B)[k]'(by rw [List.length_append]; omega) =
                usD[k - (usM.length - 1)]'(by omega) := by
              rw [List.getElem_append_right hk_ge_A, List.getElem_dropLast]
              simp only [ha]
            by_cases hk_lastD : k + 1 < (usM.length - 1) + (usD.length - 1)
            · have hmod : (k + 1) % (A ++ B).length = k + 1 :=
                Nat.mod_eq_of_lt (by rw [List.length_append]; omega)
              have hk1_ge_A : A.length ≤ k + 1 := by omega
              have hsnd : (A ++ B)[(k + 1) % (A ++ B).length]'(
                  Nat.mod_lt _ (by rw [List.length_append]; omega)) =
                  usD[k - (usM.length - 1) + 1]'(by omega) := by
                simp only [hmod]
                rw [List.getElem_append_right hk1_ge_A, List.getElem_dropLast]
                have hidx : k + 1 - A.length = k - (usM.length - 1) + 1 := by omega
                simp only [hidx]
              exact Prod.ext hfst.symm hsnd.symm
            · have hk_eq : k + 1 = (A ++ B).length := by rw [List.length_append]; omega
              have hmod : (k + 1) % (A ++ B).length = 0 := by rw [hk_eq, Nat.mod_self]
              have hsnd : (A ++ B)[(k + 1) % (A ++ B).length]'(
                  Nat.mod_lt _ (by rw [List.length_append]; omega)) =
                  usD[k - (usM.length - 1) + 1]'(by omega) := by
                simp only [hmod]
                rw [List.getElem_append_left (by omega : 0 < A.length),
                  List.getElem_dropLast, hM0 (by omega)]
                have hidx : k - (usM.length - 1) + 1 = usD.length - 1 := by omega
                simp only [hidx, hDL (by omega)]
              exact Prod.ext hfst.symm hsnd.symm
      refine ⟨us_cyc, hNodup_cyc, hv_not_cyc, Or.inl ⟨hLen_cyc, ?_⟩⟩
      rw [hArrowsAppend, ← hSpliceEq]
      exact hPermM.append hPermD
    · by_cases hvD : v ∈ annSurfVerts D
      · have hvNotVertM : v ∉ annSurfVerts M := fun hvM => hvP ((hVerts_DM v hvD).mp hvM)
        rw [hArrowsAppend, hLinkL4 hvNotVertM, List.nil_append]
        exact hOri_D.2.2.2.2 v hvD
      · have hvM : v ∈ annSurfVerts M := by
          rcases (hVertsAppend v).mp hvMD with h | h
          · exact h
          · exact False.elim (hvD h)
        rw [hArrowsAppend, hLinkL4 hvD, List.append_nil]
        exact hOri_M.2.2.2.2 v hvM

  have hOri_MD : IsOrientedTriSurf2 (M ++ D) :=
    ⟨hNodup_MD, hDirNodup_MD, hNonCol_MD, hConf_MD, hFans_MD⟩

  
  
  
  let pM : R3 × R3 → Bool := fun e =>
    @decide ((e.2, e.1) ∉ annDirEdges M) (Classical.propDecidable _)
  let pD : R3 × R3 → Bool := fun e =>
    @decide ((e.2, e.1) ∉ annDirEdges D) (Classical.propDecidable _)
  let pMD : R3 × R3 → Bool := fun e =>
    @decide ((e.2, e.1) ∉ annDirEdges (M ++ D)) (Classical.propDecidable _)

  have hpMD_DM : pMD = fun e => pD e && pM e := by
    funext e
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true]
    dsimp only [pMD, pD, pM]
    rw [@decide_eq_true_eq _ (Classical.propDecidable _),
        @decide_eq_true_eq _ (Classical.propDecidable _),
        @decide_eq_true_eq _ (Classical.propDecidable _),
        hDirAppend, List.mem_append, not_or]
    exact and_comm

  have hpMD_MD : pMD = fun e => pM e && pD e := by
    funext e
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true]
    dsimp only [pMD, pD, pM]
    rw [@decide_eq_true_eq _ (Classical.propDecidable _),
        @decide_eq_true_eq _ (Classical.propDecidable _),
        @decide_eq_true_eq _ (Classical.propDecidable _),
        hDirAppend, List.mem_append, not_or]

  have hBdryMD_split :
      annBdryEdges (M ++ D) = (annBdryEdges M).filter pD ++ (annBdryEdges D).filter pM := by
    change (annDirEdges (M ++ D)).filter pMD =
      ((annDirEdges M).filter pM).filter pD ++ ((annDirEdges D).filter pD).filter pM
    rw [hDirAppend, List.filter_append, List.filter_filter, List.filter_filter,
      ← hpMD_DM, ← hpMD_MD]

  have hCancel_D : (annBdryEdges D).filter pM = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [pM, decide_eq_true_eq] at hp
    have he_cyc : e ∈ compCycEdges P := hBdry_D.mem_iff.mp he
    have he_rev : (e.2, e.1) ∈ compRevCycEdges P := (hMemRevIff (e.2, e.1)).mpr he_cyc
    exact hp (hDirSub_M (e.2, e.1) he_rev)

  have hCancel_revP : (compRevCycEdges P).filter pD = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [pD, decide_eq_true_eq] at hp
    have he_cyc : (e.2, e.1) ∈ compCycEdges P := (hMemRevIff e).mp he
    exact hp (hDirSub_D (e.2, e.1) he_cyc)

  have hKeep_Brest : B_rest.filter pD = B_rest := by
    rw [List.filter_eq_self]
    intro e he
    simp only [pD, decide_eq_true_eq]
    intro hrevD
    have he1_seg : e.1 ∈ {z : R3 | ∃ d ∈ B_rest, z ∈ segment ℝ d.1 d.2} :=
      ⟨e, he, left_mem_segment ℝ e.1 e.2⟩
    have he1_carD : e.1 ∈ annSurfCarrier D :=
      hVertInCar D e.1 (hDirEdgeVerts D (e.2, e.1) hrevD).2
    exact Set.disjoint_left.mp hDisj_Brest he1_seg he1_carD

  have hPerm_bdryMD : (annBdryEdges (M ++ D)).Perm B_rest := by
    rw [hBdryMD_split, hCancel_D, List.append_nil]
    have h1 := hBdry_M.filter pD
    rwa [List.filter_append, hCancel_revP, List.append_nil, hKeep_Brest] at h1

  let V_M : Finset R3 := (annSurfVerts M).toFinset
  let V_D : Finset R3 := (annSurfVerts D).toFinset
  let V_MD : Finset R3 := (annSurfVerts (M ++ D)).toFinset
  let V_P : Finset R3 := P.toFinset

  have hNodup_VM : (annSurfVerts M).Nodup := @List.nodup_dedup R3 (Classical.decEq R3) _
  have hNodup_VD : (annSurfVerts D).Nodup := @List.nodup_dedup R3 (Classical.decEq R3) _
  have hNodup_VMD : (annSurfVerts (M ++ D)).Nodup := @List.nodup_dedup R3 (Classical.decEq R3) _

  have hCard_VM : V_M.card = (annSurfVerts M).length := List.toFinset_card_of_nodup hNodup_VM
  have hCard_VD : V_D.card = (annSurfVerts D).length := List.toFinset_card_of_nodup hNodup_VD
  have hCard_VMD : V_MD.card = (annSurfVerts (M ++ D)).length :=
    List.toFinset_card_of_nodup hNodup_VMD
  have hCard_VP : V_P.card = P.length := List.toFinset_card_of_nodup hNodup_P

  have hUnion_V : V_M ∪ V_D = V_MD := by
    ext v
    simp only [V_M, V_D, V_MD, Finset.mem_union, List.mem_toFinset]
    exact (hVertsAppend v).symm

  have hInter_V : V_M ∩ V_D = V_P := by
    ext v
    simp only [V_M, V_D, V_P, Finset.mem_inter, List.mem_toFinset]
    exact ⟨fun ⟨hvM, hvD⟩ => (hVerts_DM v hvD).mp hvM,
           fun hvP => ⟨(hP_in_DM v hvP).2, (hP_in_DM v hvP).1⟩⟩

  have hVertSum :
      (annSurfVerts (M ++ D)).length + P.length =
        (annSurfVerts M).length + (annSurfVerts D).length := by
    have h := Finset.card_union_add_card_inter V_M V_D
    rwa [hUnion_V, hInter_V, hCard_VMD, hCard_VP, hCard_VM, hCard_VD] at h

  have hLenCyc : (compCycEdges P).length = P.length := by
    dsimp only [compCycEdges]
    rw [List.length_map, List.length_finRange]
  have hLenRevCyc : (compRevCycEdges P).length = P.length := by
    dsimp only [compRevCycEdges]
    rw [List.length_map, hLenCyc]
  have hLenBdry_MD : (annBdryEdges (M ++ D)).length = B_rest.length := hPerm_bdryMD.length_eq
  have hLenBdry_D : (annBdryEdges D).length = P.length := hBdry_D.length_eq.trans hLenCyc
  have hLenBdry_M : (annBdryEdges M).length = B_rest.length + P.length := by
    rw [hBdry_M.length_eq, List.length_append, hLenRevCyc]

  have hChi_MD : annNegTwoChi (M ++ D) = annNegTwoChi M + annNegTwoChi D := by
    dsimp only [annNegTwoChi]
    rw [List.length_append, hLenBdry_MD, hLenBdry_M, hLenBdry_D]
    omega

  exact ⟨hOri_MD, hPerm_bdryMD, hChi_MD, hVerts_DM⟩


theorem barysubdiv_cap_gluing_oriented_surf_and_chi (K_rem₀ D_pos₁ D_neg₁ : List AnnTri3)
    (Q_pos Q_neg : List R3)
    (B_ext : List (R3 × R3))
    (hOri_rem : IsOrientedTriSurf2 K_rem₀)
    (hOri_pos : IsOrientedTriSurf2 D_pos₁)
    (hOri_neg : IsOrientedTriSurf2 D_neg₁)
    (hNe_pos : D_pos₁ ≠ [])
    (hNe_neg : D_neg₁ ≠ [])
    (hChi_pos : annNegTwoChi D_pos₁ = -2)
    (hChi_neg : annNegTwoChi D_neg₁ = -2)
    (hConn_pos : IsPreconnected (annSurfCarrier D_pos₁))
    (hConn_neg : IsPreconnected (annSurfCarrier D_neg₁))
    (hLen_Qpos : 3 ≤ Q_pos.length)
    (hNodup_Qpos : Q_pos.Nodup)
    (hBdry_Qpos : (annBdryEdges D_pos₁).Perm (compCycEdges Q_pos))
    (hLen_Qneg : 3 ≤ Q_neg.length)
    (hNodup_Qneg : Q_neg.Nodup)
    (hBdry_Qneg : (annBdryEdges D_neg₁).Perm (compCycEdges Q_neg))
    (hPerm_rem : (annBdryEdges K_rem₀).Perm
      (B_ext ++ compRevCycEdges Q_pos ++ compRevCycEdges Q_neg))
    (hDisj_Bext : Disjoint {z : R3 | ∃ e ∈ B_ext, z ∈ segment ℝ e.1 e.2}
      (annSurfCarrier D_pos₁ ∪ annSurfCarrier D_neg₁))
    (hDisj_caps : Disjoint (annSurfCarrier D_pos₁) (annSurfCarrier D_neg₁))
    (hInter_pos : annSurfCarrier D_pos₁ ∩ annSurfCarrier K_rem₀ = annBdryCarrier D_pos₁)
    (hInter_neg : annSurfCarrier D_neg₁ ∩ annSurfCarrier K_rem₀ = annBdryCarrier D_neg₁) :
    let K_rem := sreBarySubdivSurf K_rem₀
    let D_pos := sreBarySubdivSurf D_pos₁
    let D_neg := sreBarySubdivSurf D_neg₁
    let P_pos := sreMidDoubledCycle Q_pos
    let P_neg := sreMidDoubledCycle Q_neg
    let K_surg := K_rem ++ D_pos ++ D_neg
    IsOrientedTriSurf2 K_surg ∧
    IsOrientedTriSurf2 K_rem ∧
    IsOrientedTriSurf2 D_pos ∧
    IsOrientedTriSurf2 D_neg ∧
    annNegTwoChi K_surg + 4 = annNegTwoChi K_rem₀ ∧
    annNegTwoChi D_pos = -2 ∧
    annNegTwoChi D_neg = -2 ∧
    D_pos ≠ [] ∧
    D_neg ≠ [] ∧
    IsPreconnected (annSurfCarrier D_pos) ∧
    IsPreconnected (annSurfCarrier D_neg) ∧
    3 ≤ P_pos.length ∧
    P_pos.Nodup ∧
    (annBdryEdges D_pos).Perm (compCycEdges P_pos) ∧
    3 ≤ P_neg.length ∧
    P_neg.Nodup ∧
    (annBdryEdges D_neg).Perm (compCycEdges P_neg) ∧
    (annBdryEdges K_rem).Perm
      (annBdryEdges K_surg ++ compRevCycEdges P_pos ++ compRevCycEdges P_neg) ∧
    annSurfCarrier K_rem = annSurfCarrier K_rem₀ ∧
    annSurfCarrier D_pos = annSurfCarrier D_pos₁ ∧
    annSurfCarrier D_neg = annSurfCarrier D_neg₁ ∧
    annBdryCarrier D_pos = annBdryCarrier D_pos₁ ∧
    annBdryCarrier D_neg = annBdryCarrier D_neg₁ ∧
    annBdryCarrier K_surg = {z : R3 | ∃ e ∈ B_ext, z ∈ segment ℝ e.1 e.2} ∧
    Disjoint (annSurfCarrier D_pos) (annSurfCarrier D_neg) ∧
    annSurfCarrier D_pos ∩ annSurfCarrier K_rem = annBdryCarrier D_pos ∧
    annSurfCarrier D_neg ∩ annSurfCarrier K_rem = annBdryCarrier D_neg ∧
    (∀ v ∈ annSurfVerts D_pos, v ∈ annSurfVerts K_rem ↔ v ∈ P_pos) ∧
    (∀ v ∈ annSurfVerts D_neg, v ∈ annSurfVerts K_rem ↔ v ∈ P_neg) ∧
    (∀ v ∈ annSurfVerts D_pos, v ∉ annSurfVerts D_neg) :=
by
  intro K_rem D_pos D_neg P_pos P_neg K_surg
  let splitMid : R3 × R3 → List (R3 × R3) :=
    fun e => [(e.1, (1 / 2 : ℝ) • (e.1 + e.2)), ((1 / 2 : ℝ) • (e.1 + e.2), e.2)]
  let B_ext' : List (R3 × R3) := B_ext.flatMap splitMid

  have hSplitSeg : ∀ a b : R3,
      segment ℝ a ((1 / 2 : ℝ) • (a + b)) ∪ segment ℝ ((1 / 2 : ℝ) • (a + b)) b =
        segment ℝ a b := by
    intro a b
    set m : R3 := (1 / 2 : ℝ) • (a + b)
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

  have hFlatSegEq : ∀ L : List (R3 × R3),
      {z : R3 | ∃ e ∈ L.flatMap splitMid, z ∈ segment ℝ e.1 e.2} =
        {z : R3 | ∃ e ∈ L, z ∈ segment ℝ e.1 e.2} := by
    intro L
    ext z
    simp only [Set.mem_setOf_eq, List.mem_flatMap]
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

  have hCar_append : ∀ A B : List AnnTri3,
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

  have hVert_in_Car : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K → v ∈ annSurfCarrier K := by
    intro K v hv
    dsimp only [annSurfVerts] at hv
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap] at hv
    rcases hv with ⟨t, ht, hvt⟩
    refine ⟨t, ht, subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvt
    rcases hvt with rfl | rfl | rfl <;> simp

  have hDirEdge_in_Car : ∀ (K : List AnnTri3) (d : R3 × R3),
      d ∈ annDirEdges K → d.1 ∈ annSurfCarrier K ∧ d.2 ∈ annSurfCarrier K := by
    intro K d hd
    dsimp only [annDirEdges] at hd
    rw [List.mem_flatMap] at hd
    rcases hd with ⟨t, ht, hdt⟩
    have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ annTriSet t := subset_convexHull ℝ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdt
    rcases hdt with rfl | rfl | rfl
    · exact ⟨⟨t, ht, hSub (by simp)⟩, ⟨t, ht, hSub (by simp)⟩⟩
    · exact ⟨⟨t, ht, hSub (by simp)⟩, ⟨t, ht, hSub (by simp)⟩⟩
    · exact ⟨⟨t, ht, hSub (by simp)⟩, ⟨t, ht, hSub (by simp)⟩⟩

  have hBdry_sub_Car : ∀ K : List AnnTri3, annBdryCarrier K ⊆ annSurfCarrier K := by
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

  obtain ⟨_, hCar_rem, hNodup_rem, hDirNodup_rem, hNonCol_rem, hConf_rem, hTrace_rem⟩ :=
    barysubdiv_carrier_conforming_and_seam_trace K_rem₀ hOri_rem
  have hFans_rem := barysubdiv_preserves_vertex_fans K_rem₀ hOri_rem
  have hOri_Krem : IsOrientedTriSurf2 K_rem :=
    ⟨hNodup_rem, hDirNodup_rem, hNonCol_rem, hConf_rem, hFans_rem⟩
  obtain ⟨hBdryPerm_rem, _, hChi_rem, _⟩ :=
    barysubdiv_bdry_chi_and_mid_doubled_cycle K_rem₀ hOri_rem
  change annNegTwoChi K_rem = annNegTwoChi K_rem₀ at hChi_rem

  obtain ⟨hNeImp_pos, hCar_Dpos, hNodup_Dpos, hDirNodup_Dpos, hNonCol_Dpos, hConf_Dpos,
      hTrace_Dpos⟩ :=
    barysubdiv_carrier_conforming_and_seam_trace D_pos₁ hOri_pos
  have hFans_Dpos := barysubdiv_preserves_vertex_fans D_pos₁ hOri_pos
  have hOri_Dpos : IsOrientedTriSurf2 D_pos :=
    ⟨hNodup_Dpos, hDirNodup_Dpos, hNonCol_Dpos, hConf_Dpos, hFans_Dpos⟩
  have hNe_Dpos : D_pos ≠ [] := hNeImp_pos hNe_pos
  obtain ⟨hBdryPerm_Dpos, hBdryCar_Dpos, hChi_Dpos_eq, hCyc_Dpos⟩ :=
    barysubdiv_bdry_chi_and_mid_doubled_cycle D_pos₁ hOri_pos
  have hChi_Dpos : annNegTwoChi D_pos = -2 := hChi_Dpos_eq.trans hChi_pos
  obtain ⟨hLen6_Ppos, hNodup_Ppos, hCycEq_Ppos, hRevPerm_Ppos⟩ :=
    hCyc_Dpos Q_pos hLen_Qpos hNodup_Qpos hBdry_Qpos
  change 6 ≤ P_pos.length at hLen6_Ppos
  have hBdry_Ppos : (annBdryEdges D_pos).Perm (compCycEdges P_pos) := by
    rw [hCycEq_Ppos]
    exact hBdryPerm_Dpos.trans (hBdry_Qpos.flatMap_right splitMid)

  obtain ⟨hNeImp_neg, hCar_Dneg, hNodup_Dneg, hDirNodup_Dneg, hNonCol_Dneg, hConf_Dneg,
      hTrace_Dneg⟩ :=
    barysubdiv_carrier_conforming_and_seam_trace D_neg₁ hOri_neg
  have hFans_Dneg := barysubdiv_preserves_vertex_fans D_neg₁ hOri_neg
  have hOri_Dneg : IsOrientedTriSurf2 D_neg :=
    ⟨hNodup_Dneg, hDirNodup_Dneg, hNonCol_Dneg, hConf_Dneg, hFans_Dneg⟩
  have hNe_Dneg : D_neg ≠ [] := hNeImp_neg hNe_neg
  obtain ⟨hBdryPerm_Dneg, hBdryCar_Dneg, hChi_Dneg_eq, hCyc_Dneg⟩ :=
    barysubdiv_bdry_chi_and_mid_doubled_cycle D_neg₁ hOri_neg
  have hChi_Dneg : annNegTwoChi D_neg = -2 := hChi_Dneg_eq.trans hChi_neg
  obtain ⟨hLen6_Pneg, hNodup_Pneg, hCycEq_Pneg, hRevPerm_Pneg⟩ :=
    hCyc_Dneg Q_neg hLen_Qneg hNodup_Qneg hBdry_Qneg
  change 6 ≤ P_neg.length at hLen6_Pneg
  have hBdry_Pneg : (annBdryEdges D_neg).Perm (compCycEdges P_neg) := by
    rw [hCycEq_Pneg]
    exact hBdryPerm_Dneg.trans (hBdry_Qneg.flatMap_right splitMid)

  have hConn_Dpos : IsPreconnected (annSurfCarrier D_pos) := by
    rwa [hCar_Dpos]
  have hConn_Dneg : IsPreconnected (annSurfCarrier D_neg) := by
    rwa [hCar_Dneg]
  have hDisj_Dpm : Disjoint (annSurfCarrier D_pos) (annSurfCarrier D_neg) := by
    rwa [hCar_Dpos, hCar_Dneg]
  have hInter_Dpos_rem : annSurfCarrier D_pos ∩ annSurfCarrier K_rem = annBdryCarrier D_pos := by
    rw [hCar_Dpos, hCar_rem, hBdryCar_Dpos]
    exact hInter_pos
  have hInter_Dneg_rem : annSurfCarrier D_neg ∩ annSurfCarrier K_rem = annBdryCarrier D_neg := by
    rw [hCar_Dneg, hCar_rem, hBdryCar_Dneg]
    exact hInter_neg

  have hPerm_Krem :
      (annBdryEdges K_rem).Perm
        (B_ext' ++ compRevCycEdges P_pos ++ compRevCycEdges P_neg) := by
    have h1 : ((annBdryEdges K_rem₀).flatMap splitMid).Perm
        ((B_ext ++ compRevCycEdges Q_pos ++ compRevCycEdges Q_neg).flatMap splitMid) :=
      hPerm_rem.flatMap_right splitMid
    rw [List.flatMap_append, List.flatMap_append] at h1
    exact hBdryPerm_rem.trans
      (h1.trans (((List.Perm.refl B_ext').append hRevPerm_Ppos).append hRevPerm_Pneg))

  have hV0_cyc : ∀ Q : List R3,
      {w : R3 | ∃ e ∈ compCycEdges Q, w = e.1 ∨ w = e.2 ∨ w = (1 / 2 : ℝ) • (e.1 + e.2)} =
        {w : R3 | w ∈ sreMidDoubledCycle Q} := by
    intro Q
    ext w
    simp only [Set.mem_setOf_eq, sreMidDoubledCycle, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨e, he, hw⟩
      dsimp only [compCycEdges] at he
      rw [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      rcases hw with rfl | rfl | rfl
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨⟨(i.val + 1) % Q.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩, Or.inl rfl⟩
      · exact ⟨i, Or.inr rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · refine ⟨(Q[i.val]'i.isLt,
            Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))), ?_, Or.inl rfl⟩
        dsimp only [compCycEdges]
        rw [List.mem_map]
        exact ⟨i, List.mem_finRange i, rfl⟩
      · refine ⟨(Q[i.val]'i.isLt,
            Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))), ?_,
            Or.inr (Or.inr rfl)⟩
        dsimp only [compCycEdges]
        rw [List.mem_map]
        exact ⟨i, List.mem_finRange i, rfl⟩

  have hV0_rev : ∀ Q : List R3,
      {w : R3 | ∃ e ∈ compRevCycEdges Q, w = e.1 ∨ w = e.2 ∨ w = (1 / 2 : ℝ) • (e.1 + e.2)} =
        {w : R3 | w ∈ sreMidDoubledCycle Q} := by
    intro Q
    rw [← hV0_cyc Q]
    ext w
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨e, he, hw⟩
      dsimp only [compRevCycEdges] at he
      rw [List.mem_map] at he
      rcases he with ⟨⟨a, b⟩, hab, rfl⟩
      refine ⟨(a, b), hab, ?_⟩
      dsimp only at hw ⊢
      rcases hw with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · right; right; rw [add_comm]
    · rintro ⟨⟨a, b⟩, hab, hw⟩
      refine ⟨(b, a), ?_, ?_⟩
      · dsimp only [compRevCycEdges]
        rw [List.mem_map]
        exact ⟨(a, b), hab, rfl⟩
      · dsimp only at hw ⊢
        rcases hw with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · right; right; rw [add_comm]

  have hX0_rev : ∀ (D₁ : List AnnTri3) (Q : List R3),
      IsOrientedTriSurf2 D₁ →
      (annBdryEdges D₁).Perm (compCycEdges Q) →
      {z : R3 | ∃ e ∈ compRevCycEdges Q, z ∈ segment ℝ e.1 e.2} =
        annBdryCarrier (sreBarySubdivSurf D₁) := by
    intro D₁ Q hOri_D1 hBdry_Q
    obtain ⟨_, hBC, _, _⟩ := barysubdiv_bdry_chi_and_mid_doubled_cycle D₁ hOri_D1
    rw [hBC]
    ext z
    simp only [annBdryCarrier, Set.mem_setOf_eq]
    constructor
    · rintro ⟨e, he, hz⟩
      dsimp only [compRevCycEdges] at he
      rw [List.mem_map] at he
      rcases he with ⟨⟨a, b⟩, hab, rfl⟩
      refine ⟨(a, b), hBdry_Q.mem_iff.mpr hab, ?_⟩
      simpa only [segment_symm ℝ b a] using hz
    · rintro ⟨⟨a, b⟩, hab, hz⟩
      refine ⟨(b, a), ?_, ?_⟩
      · dsimp only [compRevCycEdges]
        rw [List.mem_map]
        exact ⟨(a, b), hBdry_Q.mem_iff.mp hab, rfl⟩
      · simpa only [segment_symm ℝ a b] using hz

  have hCapBridge : ∀ (D₁ : List AnnTri3) (Q : List R3),
      IsOrientedTriSurf2 D₁ →
      3 ≤ Q.length →
      Q.Nodup →
      (annBdryEdges D₁).Perm (compCycEdges Q) →
      (∀ e ∈ compRevCycEdges Q, e ∈ annBdryEdges K_rem₀) →
      let D := sreBarySubdivSurf D₁
      let P := sreMidDoubledCycle Q
      (∀ τ ∈ D,
        annTriSet τ ∩ annBdryCarrier D =
          convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ {w : R3 | w ∈ P})) ∧
      (∀ d ∈ annDirEdges D, d.1 ∈ P → d.2 ∈ P → d ∈ compCycEdges P) ∧
      (∀ τ ∈ K_rem,
        annTriSet τ ∩ annBdryCarrier D =
          convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ {w : R3 | w ∈ P})) ∧
      (∀ d ∈ annDirEdges K_rem, d.1 ∈ P → d.2 ∈ P → d ∈ compRevCycEdges P) := by
    intro D₁ Q hOri_D1 hLen_Q hNodup_Q hBdry_Q hSub_rem
    dsimp only
    obtain ⟨_, _, _, _, _, _, hTr_D1⟩ :=
      barysubdiv_carrier_conforming_and_seam_trace D₁ hOri_D1
    obtain ⟨_, hBC_D1, _, hCyc_D1⟩ :=
      barysubdiv_bdry_chi_and_mid_doubled_cycle D₁ hOri_D1
    obtain ⟨_, _, hCycEq, hRevPerm⟩ := hCyc_D1 Q hLen_Q hNodup_Q hBdry_Q
    obtain ⟨hFull_D_raw, hEdges_D_raw⟩ := hTr_D1 (annBdryEdges D₁) (fun _ h => h)
    obtain ⟨hFull_R_raw, hEdges_R_raw⟩ := hTrace_rem (compRevCycEdges Q) hSub_rem
    have hV0_D1 :
        {w : R3 | ∃ e ∈ annBdryEdges D₁, w = e.1 ∨ w = e.2 ∨ w = (1 / 2 : ℝ) • (e.1 + e.2)} =
          {w : R3 | w ∈ sreMidDoubledCycle Q} := by
      rw [← hV0_cyc Q]
      ext w
      simp only [Set.mem_setOf_eq]
      exact ⟨fun ⟨e, he, hw⟩ => ⟨e, hBdry_Q.mem_iff.mp he, hw⟩,
             fun ⟨e, he, hw⟩ => ⟨e, hBdry_Q.mem_iff.mpr he, hw⟩⟩
    have hX0_D1 :
        {z : R3 | ∃ e ∈ annBdryEdges D₁, z ∈ segment ℝ e.1 e.2} =
          annBdryCarrier (sreBarySubdivSurf D₁) := hBC_D1.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro τ hτ
      have h := hFull_D_raw τ hτ
      rwa [hX0_D1, hV0_D1] at h
    · intro d hd hd1 hd2
      have hd1' : d.1 ∈ {w : R3 | ∃ e ∈ annBdryEdges D₁,
          w = e.1 ∨ w = e.2 ∨ w = (1 / 2 : ℝ) • (e.1 + e.2)} := by
        rw [hV0_D1]; exact hd1
      have hd2' : d.2 ∈ {w : R3 | ∃ e ∈ annBdryEdges D₁,
          w = e.1 ∨ w = e.2 ∨ w = (1 / 2 : ℝ) • (e.1 + e.2)} := by
        rw [hV0_D1]; exact hd2
      obtain ⟨e, he, hcases⟩ := hEdges_D_raw d hd hd1' hd2'
      rw [hCycEq]
      refine (hBdry_Q.flatMap_right splitMid).mem_iff.mp ?_
      rw [List.mem_flatMap]
      refine ⟨e, he, ?_⟩
      dsimp only [splitMid]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hcases
    · intro τ hτ
      have h := hFull_R_raw τ hτ
      rwa [hX0_rev D₁ Q hOri_D1 hBdry_Q, hV0_rev Q] at h
    · intro d hd hd1 hd2
      have hd1' : d.1 ∈ {w : R3 | ∃ e ∈ compRevCycEdges Q,
          w = e.1 ∨ w = e.2 ∨ w = (1 / 2 : ℝ) • (e.1 + e.2)} := by
        rw [hV0_rev Q]; exact hd1
      have hd2' : d.2 ∈ {w : R3 | ∃ e ∈ compRevCycEdges Q,
          w = e.1 ∨ w = e.2 ∨ w = (1 / 2 : ℝ) • (e.1 + e.2)} := by
        rw [hV0_rev Q]; exact hd2
      obtain ⟨e, he, hcases⟩ := hEdges_R_raw d hd hd1' hd2'
      refine hRevPerm.mem_iff.mp ?_
      rw [List.mem_flatMap]
      refine ⟨e, he, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hcases

  have hSub_Qpos : ∀ e ∈ compRevCycEdges Q_pos, e ∈ annBdryEdges K_rem₀ := by
    intro e he
    refine hPerm_rem.mem_iff.mpr ?_
    exact List.mem_append_left _ (List.mem_append_right _ he)

  have hSub_Qneg : ∀ e ∈ compRevCycEdges Q_neg, e ∈ annBdryEdges K_rem₀ := by
    intro e he
    refine hPerm_rem.mem_iff.mpr ?_
    exact List.mem_append_right _ he

  obtain ⟨hFull_Dpos, hEdges_Dpos, hFull_Krem_pos, hEdges_Krem_pos⟩ :=
    hCapBridge D_pos₁ Q_pos hOri_pos hLen_Qpos hNodup_Qpos hBdry_Qpos hSub_Qpos
  obtain ⟨hFull_Dneg, hEdges_Dneg, hFull_Krem_neg, hEdges_Krem_neg⟩ :=
    hCapBridge D_neg₁ Q_neg hOri_neg hLen_Qneg hNodup_Qneg hBdry_Qneg hSub_Qneg

  have hPerm_Krem_pos :
      (annBdryEdges K_rem).Perm
        ((B_ext' ++ compRevCycEdges P_neg) ++ compRevCycEdges P_pos) :=
    hPerm_Krem.trans
      ((List.Perm.of_eq
          (List.append_assoc B_ext' (compRevCycEdges P_pos) (compRevCycEdges P_neg))).trans
        ((List.Perm.append_left B_ext' List.perm_append_comm).trans
          (List.Perm.of_eq
            (List.append_assoc B_ext' (compRevCycEdges P_neg) (compRevCycEdges P_pos)).symm)))

  have hDisj_rest1 :
      Disjoint
        {z : R3 | ∃ e ∈ B_ext' ++ compRevCycEdges P_neg, z ∈ segment ℝ e.1 e.2}
        (annSurfCarrier D_pos) := by
    rw [Set.disjoint_left]
    rintro z ⟨e, he, hz_seg⟩ hz_pos
    rcases List.mem_append.mp he with he_B | he_P
    · have hz_B : z ∈ {w : R3 | ∃ d ∈ B_ext, w ∈ segment ℝ d.1 d.2} := by
        rw [← hFlatSegEq B_ext]
        exact ⟨e, he_B, hz_seg⟩
      have hz_pos1 : z ∈ annSurfCarrier D_pos₁ := by rwa [← hCar_Dpos]
      exact Set.disjoint_left.mp hDisj_Bext hz_B (Or.inl hz_pos1)
    · dsimp only [compRevCycEdges] at he_P
      rw [List.mem_map] at he_P
      rcases he_P with ⟨⟨a, b⟩, hab_cyc, rfl⟩
      have hab_bdry : (a, b) ∈ annBdryEdges D_neg := hBdry_Pneg.mem_iff.mpr hab_cyc
      have hz_bdry : z ∈ annBdryCarrier D_neg :=
        ⟨(a, b), hab_bdry, by simpa only [segment_symm ℝ b a] using hz_seg⟩
      exact Set.disjoint_left.mp hDisj_Dpm hz_pos (hBdry_sub_Car D_neg hz_bdry)

  obtain ⟨hOri_M1, hPerm_M1, hChi_M1, hVerts_pos⟩ :=
    gluing_single_cap_along_full_seam K_rem D_pos P_pos (B_ext' ++ compRevCycEdges P_neg)
      hOri_Krem hOri_Dpos (by omega) hNodup_Ppos hBdry_Ppos hPerm_Krem_pos
      hDisj_rest1 hInter_Dpos_rem hFull_Dpos hEdges_Dpos hFull_Krem_pos hEdges_Krem_pos

  have hDisj_rest2 :
      Disjoint {z : R3 | ∃ e ∈ B_ext', z ∈ segment ℝ e.1 e.2} (annSurfCarrier D_neg) := by
    rw [Set.disjoint_left]
    rintro z ⟨e, he_B, hz_seg⟩ hz_neg
    have hz_B : z ∈ {w : R3 | ∃ d ∈ B_ext, w ∈ segment ℝ d.1 d.2} := by
      rw [← hFlatSegEq B_ext]
      exact ⟨e, he_B, hz_seg⟩
    have hz_neg1 : z ∈ annSurfCarrier D_neg₁ := by rwa [← hCar_Dneg]
    exact Set.disjoint_left.mp hDisj_Bext hz_B (Or.inr hz_neg1)

  have hInter_M1 :
      annSurfCarrier D_neg ∩ annSurfCarrier (K_rem ++ D_pos) = annBdryCarrier D_neg := by
    rw [hCar_append, Set.inter_union_distrib_left, hDisj_Dpm.symm.inter_eq, Set.union_empty]
    exact hInter_Dneg_rem

  have hPneg_in_Car : ∀ w ∈ P_neg, w ∈ annSurfCarrier D_neg := by
    intro w hw
    rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
    have hPos_len : 0 < P_neg.length := by omega
    let e : R3 × R3 := (P_neg[i]'hi, P_neg[(i + 1) % P_neg.length]'(Nat.mod_lt _ hPos_len))
    have he_cyc : e ∈ compCycEdges P_neg := by
      dsimp only [compCycEdges]
      rw [List.mem_map]
      exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
    have he_bdry : e ∈ annBdryEdges D_neg := hBdry_Pneg.mem_iff.mpr he_cyc
    have he_dir : e ∈ annDirEdges D_neg := (List.mem_filter.mp he_bdry).1
    exact (hDirEdge_in_Car D_neg e he_dir).1

  have hFull_M1_neg :
      ∀ τ ∈ K_rem ++ D_pos,
        annTriSet τ ∩ annBdryCarrier D_neg =
          convexHull ℝ (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ {w : R3 | w ∈ P_neg}) := by
    intro τ hτ
    rcases List.mem_append.mp hτ with hτ_rem | hτ_pos
    · exact hFull_Krem_neg τ hτ_rem
    · have hEmpty1 : annTriSet τ ∩ annBdryCarrier D_neg = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz_τ hz_bdry
        exact Set.disjoint_left.mp hDisj_Dpm ⟨τ, hτ_pos, hz_τ⟩ (hBdry_sub_Car D_neg hz_bdry)
      have hEmpty2 : (({τ.1, τ.2.1, τ.2.2} : Set R3) ∩ {w : R3 | w ∈ P_neg}) = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hw_τ hw_P
        exact Set.disjoint_left.mp hDisj_Dpm
          ⟨τ, hτ_pos, subset_convexHull ℝ _ hw_τ⟩ (hPneg_in_Car w hw_P)
      rw [hEmpty1, hEmpty2, convexHull_empty]

  have hEdges_M1_neg :
      ∀ d ∈ annDirEdges (K_rem ++ D_pos), d.1 ∈ P_neg → d.2 ∈ P_neg →
        d ∈ compRevCycEdges P_neg := by
    intro d hd hd1 hd2
    dsimp only [annDirEdges] at hd
    rw [List.flatMap_append, List.mem_append] at hd
    rcases hd with hd_rem | hd_pos
    · exact hEdges_Krem_neg d hd_rem hd1 hd2
    · exfalso
      exact Set.disjoint_left.mp hDisj_Dpm
        (hDirEdge_in_Car D_pos d hd_pos).1 (hPneg_in_Car d.1 hd1)

  obtain ⟨hOri_surg, hPerm_surg, hChi_surg, hVerts_M1_neg⟩ :=
    gluing_single_cap_along_full_seam (K_rem ++ D_pos) D_neg P_neg B_ext'
      hOri_M1 hOri_Dneg (by omega) hNodup_Pneg hBdry_Pneg hPerm_M1
      hDisj_rest2 hInter_M1 hFull_Dneg hEdges_Dneg hFull_M1_neg hEdges_M1_neg

  have hChi_final : annNegTwoChi K_surg + 4 = annNegTwoChi K_rem₀ := by
    rw [show K_surg = (K_rem ++ D_pos) ++ D_neg from rfl, hChi_surg, hChi_M1, hChi_rem,
      hChi_Dpos, hChi_Dneg]
    omega

  have hPerm_rem_surg :
      (annBdryEdges K_rem).Perm
        (annBdryEdges K_surg ++ compRevCycEdges P_pos ++ compRevCycEdges P_neg) :=
    hPerm_Krem.trans
      (((hPerm_surg.symm).append_right (compRevCycEdges P_pos)).append_right
        (compRevCycEdges P_neg))

  have hBdryCar_surg :
      annBdryCarrier K_surg = {z : R3 | ∃ e ∈ B_ext, z ∈ segment ℝ e.1 e.2} := by
    have h1 : annBdryCarrier K_surg = {z : R3 | ∃ e ∈ B_ext', z ∈ segment ℝ e.1 e.2} := by
      ext z
      simp only [annBdryCarrier, Set.mem_setOf_eq]
      exact ⟨fun ⟨e, he, hz⟩ => ⟨e, hPerm_surg.mem_iff.mp he, hz⟩,
             fun ⟨e, he, hz⟩ => ⟨e, hPerm_surg.mem_iff.mpr he, hz⟩⟩
    exact h1.trans (hFlatSegEq B_ext)

  have hVerts_disj : ∀ v ∈ annSurfVerts D_pos, v ∉ annSurfVerts D_neg :=
    fun v hv_pos hv_neg =>
      Set.disjoint_left.mp hDisj_Dpm (hVert_in_Car D_pos v hv_pos) (hVert_in_Car D_neg v hv_neg)

  have hVerts_neg : ∀ v ∈ annSurfVerts D_neg, v ∈ annSurfVerts K_rem ↔ v ∈ P_neg := by
    intro v hv_neg
    have hv_not_pos : v ∉ annSurfVerts D_pos := fun hv_pos => hVerts_disj v hv_pos hv_neg
    have hMem_M1 : v ∈ annSurfVerts (K_rem ++ D_pos) ↔ v ∈ annSurfVerts K_rem := by
      dsimp only [annSurfVerts]
      rw [@List.mem_dedup R3 (Classical.decEq R3), @List.mem_dedup R3 (Classical.decEq R3),
        List.flatMap_append, List.mem_append]
      constructor
      · rintro (h_rem | h_pos)
        · exact h_rem
        · exfalso
          apply hv_not_pos
          dsimp only [annSurfVerts]
          rwa [@List.mem_dedup R3 (Classical.decEq R3)]
      · exact Or.inl
    exact hMem_M1.symm.trans (hVerts_M1_neg v hv_neg)

  exact ⟨hOri_surg, hOri_Krem, hOri_Dpos, hOri_Dneg,
    hChi_final, hChi_Dpos, hChi_Dneg, hNe_Dpos, hNe_Dneg,
    hConn_Dpos, hConn_Dneg,
    by omega, hNodup_Ppos, hBdry_Ppos,
    by omega, hNodup_Pneg, hBdry_Pneg,
    hPerm_rem_surg,
    hCar_rem, hCar_Dpos, hCar_Dneg,
    hBdryCar_Dpos, hBdryCar_Dneg, hBdryCar_surg,
    hDisj_Dpm, hInter_Dpos_rem, hInter_Dneg_rem,
    hVerts_pos, hVerts_neg, hVerts_disj⟩

