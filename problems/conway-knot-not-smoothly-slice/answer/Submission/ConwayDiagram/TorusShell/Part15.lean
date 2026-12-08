import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part08

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_tsl_oriented_surf_conical_star_and_relint : ∀ (S : List AnnTri3) (σ_ori : ℝ) (p : R3),
      IsOrientedTriSurf2 S →
      (σ_ori = 1 ∨ σ_ori = -1) →
      p ∈ annSurfCarrier S →
      p ∉ annBdryCarrier S →
      (∀ τ ∈ S, Convex ℝ (csus_tsl_triRelInt τ) ∧ csus_tsl_triNormal σ_ori τ ≠ 0) ∧
      (∀ τ ∈ S, ∀ q ∈ csus_tsl_triRelInt τ,
        ∃ r_q : ℝ, 0 < r_q ∧
          Metric.ball q r_q ∩ annSurfCarrier S =
            {y : R3 | y ∈ Metric.ball q r_q ∧ inner ℝ (csus_tsl_triNormal σ_ori τ) (y - q) = 0}) ∧
      ∃ U : List R3,
        let L := U.length
        let u := fun k : ℕ => U.getD (k % L) 0
        3 ≤ L ∧
        U.Nodup ∧
        p ∉ U ∧
        (∀ i < L, ¬ Collinear ℝ ({p, u i, u (i + 1)} : Set R3)) ∧
        (∀ i < L, annTriSet (p, u i, u (i + 1)) ∩ annTriSet (p, u (i + 1), u (i + 2)) =
          segment ℝ p (u (i + 1))) ∧
        (∀ i < L, ∀ j < L, i ≠ j → (i + 1) % L ≠ j → (j + 1) % L ≠ i →
          annTriSet (p, u i, u (i + 1)) ∩ annTriSet (p, u j, u (j + 1)) = {p}) ∧
        ({y : R3 | ∃ τ ∈ S, p ∈ annTriSet τ ∧ y ∈ annTriSet τ} =
          {y : R3 | ∃ i < L, y ∈ annTriSet (p, u i, u (i + 1))}) ∧
        (∀ i < L, ∃ τ ∈ S, ∃ κ : ℝ,
          p ∈ annTriSet τ ∧ 0 < κ ∧
          csus_tsl_triRelInt (p, u i, u (i + 1)) ⊆ csus_tsl_triRelInt τ ∧
          csus_tsl_triNormal σ_ori (p, u i, u (i + 1)) = κ • csus_tsl_triNormal σ_ori τ) ∧
        (∀ τ ∈ S, p ∈ annTriSet τ → ∃ i < L, ∃ κ : ℝ,
          0 < κ ∧
          csus_tsl_triRelInt (p, u i, u (i + 1)) ⊆ csus_tsl_triRelInt τ ∧
          csus_tsl_triNormal σ_ori (p, u i, u (i + 1)) = κ • csus_tsl_triNormal σ_ori τ) :=
by
  intro S σ_ori p hS hσ_ori hp_in hp_nb
  obtain ⟨hNodup, hDirNodup, hNonColl, hConform, hFans⟩ := hS

  have hσ_ne : σ_ori ≠ 0 := by
    rcases hσ_ori with rfl | rfl <;> norm_num

  have hInner_eq : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring

  
  have hCyc3 : ∀ (x y z : R3) (τ : AnnTri3),
      (τ = (x, y, z) ∨ τ = (y, z, x) ∨ τ = (z, x, y)) →
      ({τ.1, τ.2.1, τ.2.2} : Set R3) = {x, y, z} ∧
      annTriSet τ = annTriSet (x, y, z) ∧
      csus_tsl_triRelInt τ = csus_tsl_triRelInt (x, y, z) ∧
      csus_tsl_triNormal σ_ori τ = csus_tsl_triNormal σ_ori (x, y, z) := by
    intro x y z τ hτ_cyc
    have hSet : ({τ.1, τ.2.1, τ.2.2} : Set R3) = {x, y, z} := by
      rcases hτ_cyc with rfl | rfl | rfl
      · rfl
      · ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hTri : annTriSet τ = annTriSet (x, y, z) := by
      unfold annTriSet
      rw [hSet]
    have hRel : csus_tsl_triRelInt τ = csus_tsl_triRelInt (x, y, z) := by
      rcases hτ_cyc with rfl | rfl | rfl
      · rfl
      · ext w
        change (w ∈ annTriSet (y, z, x) ∧ w ∉ segment ℝ y z ∧ w ∉ segment ℝ z x ∧ w ∉ segment ℝ x y) ↔
          (w ∈ annTriSet (x, y, z) ∧ w ∉ segment ℝ x y ∧ w ∉ segment ℝ y z ∧ w ∉ segment ℝ z x)
        rw [hTri]
        tauto
      · ext w
        change (w ∈ annTriSet (z, x, y) ∧ w ∉ segment ℝ z x ∧ w ∉ segment ℝ x y ∧ w ∉ segment ℝ y z) ↔
          (w ∈ annTriSet (x, y, z) ∧ w ∉ segment ℝ x y ∧ w ∉ segment ℝ y z ∧ w ∉ segment ℝ z x)
        rw [hTri]
        tauto
    have hNorm : csus_tsl_triNormal σ_ori τ = csus_tsl_triNormal σ_ori (x, y, z) := by
      rcases hτ_cyc with rfl | rfl | rfl
      · rfl
      · change σ_ori • crossR3 (x - y) (z - y) = σ_ori • crossR3 (z - x) (y - x)
        congr 1
        ext k
        fin_cases k <;> simp [crossR3, BraidClosure.mkR3] <;> ring
      · change σ_ori • crossR3 (y - z) (x - z) = σ_ori • crossR3 (z - x) (y - x)
        congr 1
        ext k
        fin_cases k <;> simp [crossR3, BraidClosure.mkR3] <;> ring
    exact ⟨hSet, hTri, hRel, hNorm⟩

  have hSet3Eq : ∀ {p₀ p₁ p₂ q₀ q₁ q₂ : R3},
      p₀ ≠ p₁ → p₁ ≠ p₂ → p₂ ≠ p₀ →
      p₀ ∈ ({q₀, q₁, q₂} : Set R3) →
      p₁ ∈ ({q₀, q₁, q₂} : Set R3) →
      p₂ ∈ ({q₀, q₁, q₂} : Set R3) →
      ({p₀, p₁, p₂} : Set R3) = {q₀, q₁, q₂} := by
    intro p₀ p₁ p₂ q₀ q₁ q₂ h01 h12 h20 hp₀ hp₁ hp₂
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp₀ hp₁ hp₂ ⊢
    rcases hp₀ with rfl | rfl | rfl <;>
      rcases hp₁ with rfl | rfl | rfl <;>
      rcases hp₂ with rfl | rfl | rfl <;>
      tauto

  
  have hTripleCross : ∀ u v : R3,
      crossR3 v (crossR3 u v) = (inner ℝ v v) • u - (inner ℝ u v) • v := by
    intro u v
    rw [hInner_eq v v, hInner_eq u v]
    ext k
    fin_cases k <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have hCramerId : ∀ u v z : R3,
      let N := crossR3 u v
      let D := inner ℝ N N
      let g₁ := crossR3 N u
      let g₂ := crossR3 v N
      inner ℝ N u = 0 ∧
      inner ℝ N v = 0 ∧
      inner ℝ g₁ u = 0 ∧
      inner ℝ g₂ v = 0 ∧
      inner ℝ g₁ v = D ∧
      inner ℝ g₂ u = D ∧
      D • z = (inner ℝ g₁ z) • v + (inner ℝ g₂ z) • u + (inner ℝ N z) • N := by
    intro u v z
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hInner_eq]; simp [crossR3, BraidClosure.mkR3]; ring
    · rw [hInner_eq]; simp [crossR3, BraidClosure.mkR3]; ring
    · rw [hInner_eq]; simp [crossR3, BraidClosure.mkR3]; ring
    · rw [hInner_eq]; simp [crossR3, BraidClosure.mkR3]; ring
    · rw [hInner_eq, hInner_eq]; simp [crossR3, BraidClosure.mkR3]; ring
    · rw [hInner_eq, hInner_eq]; simp [crossR3, BraidClosure.mkR3]; ring
    · rw [hInner_eq, hInner_eq, hInner_eq, hInner_eq]
      ext k
      fin_cases k <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have hNonCollIff : ∀ p₀ p₁ p₂ : R3,
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) ↔ crossR3 (p₂ - p₀) (p₁ - p₀) ≠ 0 := by
    intro p₀ p₁ p₂
    constructor
    · intro hNC hZero
      let u := p₂ - p₀
      let v := p₁ - p₀
      by_cases hv : v = 0
      · have hp10 : p₁ = p₀ := sub_eq_zero.mp hv
        apply hNC
        rw [hp10]
        have hPair : ({p₀, p₀, p₂} : Set R3) = {p₀, p₂} := by
          ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hPair]
        exact collinear_pair ℝ p₀ p₂
      · have hv_pos : 0 < inner ℝ v v := by
          rw [real_inner_self_eq_norm_mul_norm]
          exact mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hv)
        have hv_ne : inner ℝ v v ≠ 0 := ne_of_gt hv_pos
        have htc := hTripleCross u v
        change crossR3 v (crossR3 (p₂ - p₀) (p₁ - p₀)) = _ at htc
        rw [hZero] at htc
        have hc0 : crossR3 v 0 = 0 := by
          ext k; fin_cases k <;> simp [crossR3, BraidClosure.mkR3]
        rw [hc0] at htc
        have hu_eq : u = (inner ℝ u v / inner ℝ v v) • v := by
          have h1 : (inner ℝ v v) • u = (inner ℝ u v) • v := sub_eq_zero.mp htc.symm
          calc u = (inner ℝ v v)⁻¹ • ((inner ℝ v v) • u) := by rw [inv_smul_smul₀ hv_ne]
            _ = (inner ℝ v v)⁻¹ • ((inner ℝ u v) • v) := by rw [h1]
            _ = (inner ℝ u v / inner ℝ v v) • v := by rw [smul_smul, div_eq_inv_mul]
        apply hNC
        rw [collinear_iff_of_mem (Set.mem_insert p₀ _)]
        refine ⟨v, ?_⟩
        intro x hx
        rcases hx with rfl | rfl | hx2
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp [vadd_eq_add, v]⟩
        · rw [Set.mem_singleton_iff] at hx2
          subst hx2
          refine ⟨inner ℝ u v / inner ℝ v v, ?_⟩
          simp only [vadd_eq_add]
          rw [← hu_eq]
          dsimp only [u]
          abel
    · intro hNe hCol
      apply hNe
      rw [collinear_iff_of_mem (Set.mem_insert p₀ _)] at hCol
      obtain ⟨w, hw⟩ := hCol
      obtain ⟨r₁, hr₁⟩ := hw p₁ (Set.mem_insert_of_mem _ (Set.mem_insert p₁ _))
      obtain ⟨r₂, hr₂⟩ := hw p₂ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton p₂)))
      simp only [vadd_eq_add] at hr₁ hr₂
      have hv : p₁ - p₀ = r₁ • w := by rw [hr₁]; abel
      have hu : p₂ - p₀ = r₂ • w := by rw [hr₂]; abel
      rw [hu, hv]
      ext k
      fin_cases k <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have hNonCollDistinct : ∀ {p₀ p₁ p₂ : R3},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      p₀ ≠ p₁ ∧ p₁ ≠ p₂ ∧ p₂ ≠ p₀ := by
    intro p₀ p₁ p₂ hNC
    refine ⟨?_, ?_, ?_⟩
    · intro h01
      apply hNC
      rw [h01]
      have hP : ({p₁, p₁, p₂} : Set R3) = {p₁, p₂} := by ext w; simp
      rw [hP]; exact collinear_pair ℝ p₁ p₂
    · intro h12
      apply hNC
      rw [h12]
      have hP : ({p₀, p₂, p₂} : Set R3) = {p₀, p₂} := by ext w; simp
      rw [hP]; exact collinear_pair ℝ p₀ p₂
    · intro h20
      apply hNC
      rw [h20]
      have hP : ({p₀, p₁, p₀} : Set R3) = {p₀, p₁} := by ext w; simp [or_comm]
      rw [hP]; exact collinear_pair ℝ p₀ p₁

  have hTriSetBary : ∀ (p₀ p₁ p₂ y : R3),
      y ∈ annTriSet (p₀, p₁, p₂) ↔
        ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₀ + a₁ + a₂ = 1 ∧
          y = a₀ • p₀ + a₁ • p₁ + a₂ • p₂ := by
    intro p₀ p₁ p₂ y
    constructor
    · intro hy
      let C : Set R3 := {z : R3 | ∃ a₀ a₁ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧
        a₀ + a₁ + a₂ = 1 ∧ z = a₀ • p₀ + a₁ • p₁ + a₂ • p₂}
      have hSub : ({p₀, p₁, p₂} : Set R3) ⊆ C := by
        intro z hz
        rcases hz with rfl | rfl | hz2
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · rw [Set.mem_singleton_iff] at hz2; subst hz2
          exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvC : Convex ℝ C := by
        rintro x ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha_sum, rfl⟩
          z ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb_sum, rfl⟩ α β hα hβ hαβ
        refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
          by positivity, by positivity, by positivity, ?_, ?_⟩
        · calc (α * a₀ + β * b₀) + (α * a₁ + β * b₁) + (α * a₂ + β * b₂)
              = α * (a₀ + a₁ + a₂) + β * (b₀ + b₁ + b₂) := by ring
            _ = α * 1 + β * 1 := by rw [ha_sum, hb_sum]
            _ = 1 := by linarith
        · ext k
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
      exact convexHull_min hSub hConvC hy
    · rintro ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, rfl⟩
      have hConvH : Convex ℝ (annTriSet (p₀, p₁, p₂)) := convex_convexHull ℝ _
      have hp₀_mem : p₀ ∈ annTriSet (p₀, p₁, p₂) :=
        subset_convexHull ℝ _ (Set.mem_insert p₀ _)
      have hp₁_mem : p₁ ∈ annTriSet (p₀, p₁, p₂) :=
        subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert p₁ _))
      have hp₂_mem : p₂ ∈ annTriSet (p₀, p₁, p₂) :=
        subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton p₂)))
      by_cases h12 : a₁ + a₂ = 0
      · have ha₁0 : a₁ = 0 := by linarith
        have ha₂0 : a₂ = 0 := by linarith
        have ha₀1 : a₀ = 1 := by linarith
        rw [ha₀1, ha₁0, ha₂0]
        simpa using hp₀_mem
      · have h12_pos : 0 < a₁ + a₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let q : R3 := (a₁ / (a₁ + a₂)) • p₁ + (a₂ / (a₁ + a₂)) • p₂
        have hq_mem : q ∈ annTriSet (p₀, p₁, p₂) := by
          refine hConvH hp₁_mem hp₂_mem (div_nonneg ha₁ (le_of_lt h12_pos))
            (div_nonneg ha₂ (le_of_lt h12_pos)) ?_
          rw [← add_div, div_self h12]
        have hcomb : a₀ • p₀ + a₁ • p₁ + a₂ • p₂ = a₀ • p₀ + (a₁ + a₂) • q := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12, add_assoc]
        rw [hcomb]
        exact hConvH hp₀_mem hq_mem ha₀ (le_of_lt h12_pos) (by linarith)

  have hBaryRecover : ∀ {p₀ p₁ p₂ : R3},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ (a₀ a₁ a₂ : ℝ), a₀ + a₁ + a₂ = 1 →
      let u := p₂ - p₀
      let v := p₁ - p₀
      let N := crossR3 u v
      let D := inner ℝ N N
      let g₁ := crossR3 N u
      let g₂ := crossR3 v N
      let y := a₀ • p₀ + a₁ • p₁ + a₂ • p₂
      0 < D ∧
      inner ℝ N (y - p₀) = 0 ∧
      inner ℝ g₁ (y - p₀) / D = a₁ ∧
      inner ℝ g₂ (y - p₀) / D = a₂ ∧
      1 - inner ℝ g₁ (y - p₀) / D - inner ℝ g₂ (y - p₀) / D = a₀ := by
    intro p₀ p₁ p₂ hNC a₀ a₁ a₂ hsum
    dsimp only
    let u := p₂ - p₀
    let v := p₁ - p₀
    let N := crossR3 u v
    have hN_ne : N ≠ 0 := (hNonCollIff p₀ p₁ p₂).mp hNC
    have hD_pos : 0 < inner ℝ N N := by
      rw [real_inner_self_eq_norm_mul_norm]
      exact mul_pos (norm_pos_iff.mpr hN_ne) (norm_pos_iff.mpr hN_ne)
    have hD_ne : inner ℝ N N ≠ 0 := ne_of_gt hD_pos
    obtain ⟨hNu, hNv, hg₁u, hg₂v, hg₁v, hg₂u, _⟩ := hCramerId u v 0
    have hy_sub : (a₀ • p₀ + a₁ • p₁ + a₂ • p₂) - p₀ = a₁ • v + a₂ • u := by
      have ha₀ : a₀ = 1 - a₁ - a₂ := by linarith
      rw [ha₀]
      dsimp only [u, v]
      ext k
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hN_y : inner ℝ N ((a₀ • p₀ + a₁ • p₁ + a₂ • p₂) - p₀) = 0 := by
      rw [hy_sub, inner_add_right, inner_smul_right, inner_smul_right, hNv, hNu]
      ring
    have hg₁_y : inner ℝ (crossR3 N u) ((a₀ • p₀ + a₁ • p₁ + a₂ • p₂) - p₀) / inner ℝ N N = a₁ := by
      rw [hy_sub, inner_add_right, inner_smul_right, inner_smul_right, hg₁v, hg₁u]
      field_simp [hD_ne]
      ring
    have hg₂_y : inner ℝ (crossR3 v N) ((a₀ • p₀ + a₁ • p₁ + a₂ • p₂) - p₀) / inner ℝ N N = a₂ := by
      rw [hy_sub, inner_add_right, inner_smul_right, inner_smul_right, hg₂v, hg₂u]
      field_simp [hD_ne]
      ring
    refine ⟨hD_pos, hN_y, hg₁_y, hg₂_y, ?_⟩
    rw [hg₁_y, hg₂_y]
    linarith

  have hBaryUniq : ∀ {p₀ p₁ p₂ : R3},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ),
        a₀ • p₀ + a₁ • p₁ + a₂ • p₂ = b₀ • p₀ + b₁ • p₁ + b₂ • p₂ →
        a₀ + a₁ + a₂ = 1 →
        b₀ + b₁ + b₂ = 1 →
        a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
    intro p₀ p₁ p₂ hNC a₀ a₁ a₂ b₀ b₁ b₂ hEq ha hb
    obtain ⟨_, _, ha₁, ha₂, ha₀⟩ := hBaryRecover hNC a₀ a₁ a₂ ha
    obtain ⟨_, _, hb₁, hb₂, hb₀⟩ := hBaryRecover hNC b₀ b₁ b₂ hb
    rw [hEq] at ha₁ ha₂ ha₀
    exact ⟨ha₀.symm.trans hb₀, ha₁.symm.trans hb₁, ha₂.symm.trans hb₂⟩

  have hBaryReconstruct : ∀ {p₀ p₁ p₂ : R3},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ y : R3,
        let u := p₂ - p₀
        let v := p₁ - p₀
        let N := crossR3 u v
        let D := inner ℝ N N
        let w₁ := inner ℝ (crossR3 N u) (y - p₀) / D
        let w₂ := inner ℝ (crossR3 v N) (y - p₀) / D
        let w₀ := 1 - w₁ - w₂
        inner ℝ N (y - p₀) = 0 →
        y = w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
    intro p₀ p₁ p₂ hNC y
    dsimp only
    intro hNy
    let u := p₂ - p₀
    let v := p₁ - p₀
    let N := crossR3 u v
    have hN_ne : N ≠ 0 := (hNonCollIff p₀ p₁ p₂).mp hNC
    have hD_pos : 0 < inner ℝ N N := by
      rw [real_inner_self_eq_norm_mul_norm]
      exact mul_pos (norm_pos_iff.mpr hN_ne) (norm_pos_iff.mpr hN_ne)
    have hD_ne : inner ℝ N N ≠ 0 := ne_of_gt hD_pos
    have hcram := (hCramerId u v (y - p₀)).2.2.2.2.2.2
    change (inner ℝ N N) • (y - p₀) =
      (inner ℝ (crossR3 N u) (y - p₀)) • v +
      (inner ℝ (crossR3 v N) (y - p₀)) • u +
      (inner ℝ N (y - p₀)) • N at hcram
    rw [hNy, zero_smul, add_zero] at hcram
    have hsub_eq : y - p₀ =
        (inner ℝ (crossR3 N u) (y - p₀) / inner ℝ N N) • v +
        (inner ℝ (crossR3 v N) (y - p₀) / inner ℝ N N) • u := by
      calc y - p₀ = (inner ℝ N N)⁻¹ • ((inner ℝ N N) • (y - p₀)) := by
            rw [inv_smul_smul₀ hD_ne]
        _ = (inner ℝ N N)⁻¹ • ((inner ℝ (crossR3 N u) (y - p₀)) • v +
              (inner ℝ (crossR3 v N) (y - p₀)) • u) := by rw [hcram]
        _ = (inner ℝ (crossR3 N u) (y - p₀) / inner ℝ N N) • v +
              (inner ℝ (crossR3 v N) (y - p₀) / inner ℝ N N) • u := by
            rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
    have hy_eq : y = p₀ + (y - p₀) := by abel
    conv_lhs => rw [hy_eq, hsub_eq]
    dsimp only [u, v]
    ext k
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hRelIntBary : ∀ {p₀ p₁ p₂ : R3},
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      ∀ y : R3,
        y ∈ csus_tsl_triRelInt (p₀, p₁, p₂) ↔
          ∃ a₀ a₁ a₂ : ℝ, 0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ a₀ + a₁ + a₂ = 1 ∧
            y = a₀ • p₀ + a₁ • p₁ + a₂ • p₂ := by
    intro p₀ p₁ p₂ hNC y
    constructor
    · rintro ⟨hy_tri, hy_n01, hy_n12, hy_n20⟩
      obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, rfl⟩ := (hTriSetBary p₀ p₁ p₂ y).mp hy_tri
      have ha₀_ne : a₀ ≠ 0 := by
        intro h0
        apply hy_n12
        refine ⟨a₁, a₂, ha₁, ha₂, by linarith, ?_⟩
        rw [h0, zero_smul, zero_add]
      have ha₁_ne : a₁ ≠ 0 := by
        intro h0
        apply hy_n20
        refine ⟨a₂, a₀, ha₂, ha₀, by linarith, ?_⟩
        rw [h0, zero_smul, add_zero, add_comm]
      have ha₂_ne : a₂ ≠ 0 := by
        intro h0
        apply hy_n01
        refine ⟨a₀, a₁, ha₀, ha₁, by linarith, ?_⟩
        rw [h0, zero_smul, add_zero]
      exact ⟨a₀, a₁, a₂, lt_of_le_of_ne ha₀ ha₀_ne.symm,
        lt_of_le_of_ne ha₁ ha₁_ne.symm, lt_of_le_of_ne ha₂ ha₂_ne.symm, hsum, rfl⟩
    · rintro ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum, rfl⟩
      refine ⟨(hTriSetBary p₀ p₁ p₂ _).mpr
        ⟨a₀, a₁, a₂, le_of_lt ha₀, le_of_lt ha₁, le_of_lt ha₂, hsum, rfl⟩, ?_, ?_, ?_⟩
      · rintro ⟨α, β, _, _, hαβ, hEq⟩
        have hEq' : a₀ • p₀ + a₁ • p₁ + a₂ • p₂ = α • p₀ + β • p₁ + (0 : ℝ) • p₂ := by
          rw [zero_smul, add_zero, hEq]
        have h := (hBaryUniq hNC a₀ a₁ a₂ α β 0 hEq' hsum (by linarith)).2.2
        linarith
      · rintro ⟨α, β, _, _, hαβ, hEq⟩
        have hEq' : a₀ • p₀ + a₁ • p₁ + a₂ • p₂ = (0 : ℝ) • p₀ + α • p₁ + β • p₂ := by
          rw [zero_smul, zero_add, hEq]
        have h := (hBaryUniq hNC a₀ a₁ a₂ 0 α β hEq' hsum (by linarith)).1
        linarith
      · rintro ⟨α, β, _, _, hαβ, hEq⟩
        have hEq' : a₀ • p₀ + a₁ • p₁ + a₂ • p₂ = β • p₀ + (0 : ℝ) • p₁ + α • p₂ := by
          rw [zero_smul, add_zero, add_comm (β • p₀), hEq]
        have h := (hBaryUniq hNC a₀ a₁ a₂ β 0 α hEq' hsum (by linarith)).2.1
        linarith

  
  have hConj1 : ∀ τ ∈ S, Convex ℝ (csus_tsl_triRelInt τ) ∧ csus_tsl_triNormal σ_ori τ ≠ 0 := by
    intro τ hτ
    have hNC : ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3) := hNonColl τ hτ
    have hEta : τ = (τ.1, τ.2.1, τ.2.2) := rfl
    refine ⟨?_, ?_⟩
    · intro x hx y hy α β hα hβ hαβ
      rw [hEta] at hx hy ⊢
      obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha_sum, rfl⟩ := (hRelIntBary hNC x).mp hx
      obtain ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hb_sum, rfl⟩ := (hRelIntBary hNC y).mp hy
      rw [hRelIntBary hNC]
      have hpos_comb : ∀ {c d : ℝ}, 0 < c → 0 < d → 0 < α * c + β * d := by
        intro c d hc hd
        rcases eq_or_lt_of_le hα with rfl | hα_pos
        · have hβ1 : β = 1 := by linarith
          rw [zero_mul, zero_add, hβ1, one_mul]
          exact hd
        · have h1 : 0 < α * c := mul_pos hα_pos hc
          have h2 : 0 ≤ β * d := mul_nonneg hβ (le_of_lt hd)
          linarith
      refine ⟨α * a₀ + β * b₀, α * a₁ + β * b₁, α * a₂ + β * b₂,
        hpos_comb ha₀ hb₀, hpos_comb ha₁ hb₁, hpos_comb ha₂ hb₂, ?_, ?_⟩
      · calc (α * a₀ + β * b₀) + (α * a₁ + β * b₁) + (α * a₂ + β * b₂)
            = α * (a₀ + a₁ + a₂) + β * (b₀ + b₁ + b₂) := by ring
          _ = α * 1 + β * 1 := by rw [ha_sum, hb_sum]
          _ = 1 := by linarith
      · ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    · exact smul_ne_zero hσ_ne ((hNonCollIff τ.1 τ.2.1 τ.2.2).mp hNC)

  have hConj2 : ∀ τ ∈ S, ∀ q ∈ csus_tsl_triRelInt τ,
      ∃ r_q : ℝ, 0 < r_q ∧
        Metric.ball q r_q ∩ annSurfCarrier S =
          {y : R3 | y ∈ Metric.ball q r_q ∧ inner ℝ (csus_tsl_triNormal σ_ori τ) (y - q) = 0} := by
    intro τ hτ q hq
    let p₀ := τ.1
    let p₁ := τ.2.1
    let p₂ := τ.2.2
    have hNC : ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) := hNonColl τ hτ
    obtain ⟨h01, h12, h20⟩ := hNonCollDistinct hNC
    obtain ⟨a₀_q, a₁_q, a₂_q, ha₀_q, ha₁_q, ha₂_q, hsum_q, hq_eq⟩ := (hRelIntBary hNC q).mp hq
    obtain ⟨hD_pos, hNq, hw₁_q, hw₂_q, hw₀_q⟩ := hBaryRecover hNC a₀_q a₁_q a₂_q hsum_q
    let u := p₂ - p₀
    let v := p₁ - p₀
    let N := crossR3 u v
    let D := inner ℝ N N
    let g₁ := crossR3 N u
    let g₂ := crossR3 v N
    change 0 < D at hD_pos
    rw [← hq_eq] at hNq hw₁_q hw₂_q hw₀_q
    change inner ℝ N (q - p₀) = 0 at hNq
    change inner ℝ g₁ (q - p₀) / D = a₁_q at hw₁_q
    change inner ℝ g₂ (q - p₀) / D = a₂_q at hw₂_q
    change 1 - inner ℝ g₁ (q - p₀) / D - inner ℝ g₂ (q - p₀) / D = a₀_q at hw₀_q

    let m_q : ℝ := min a₀_q (min a₁_q a₂_q)
    have hm_pos : 0 < m_q := lt_min ha₀_q (lt_min ha₁_q ha₂_q)
    have hm_le0 : m_q ≤ a₀_q := min_le_left _ _
    have hm_le1 : m_q ≤ a₁_q := le_trans (min_le_right _ _) (min_le_left _ _)
    have hm_le2 : m_q ≤ a₂_q := le_trans (min_le_right _ _) (min_le_right _ _)
    let denom : ℝ := 2 * (‖g₁‖ + ‖g₂‖ + 1)
    have hdenom_pos : 0 < denom := by positivity
    let r_bary : ℝ := (m_q * D) / denom
    have hr_bary_pos : 0 < r_bary := div_pos (mul_pos hm_pos hD_pos) hdenom_pos

    have hBaryBall : ∀ y ∈ Metric.ball q r_bary,
        inner ℝ (csus_tsl_triNormal σ_ori τ) (y - q) = 0 → y ∈ annTriSet τ := by
      intro y hy_ball hOrtho
      have hdist : ‖y - q‖ < r_bary := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      have hN_yq : inner ℝ N (y - q) = 0 := by
        change inner ℝ (σ_ori • N) (y - q) = 0 at hOrtho
        rw [inner_smul_left] at hOrtho
        simp only [RCLike.conj_to_real] at hOrtho
        exact (mul_eq_zero.mp hOrtho).resolve_left hσ_ne
      have hN_yp₀ : inner ℝ N (y - p₀) = 0 := by
        have hsplit : y - p₀ = (y - q) + (q - p₀) := by abel
        rw [hsplit, inner_add_right, hN_yq, hNq, add_zero]
      let w₁ : ℝ := inner ℝ g₁ (y - p₀) / D
      let w₂ : ℝ := inner ℝ g₂ (y - p₀) / D
      let w₀ : ℝ := 1 - w₁ - w₂
      have hw₁_diff : |w₁ - a₁_q| ≤ ‖g₁‖ * ‖y - q‖ / D := by
        rw [← hw₁_q, ← sub_div, abs_div, abs_of_pos hD_pos]
        have hsp : (y - p₀) - (q - p₀) = y - q := by abel
        rw [← inner_sub_right, hsp]
        exact div_le_div_of_nonneg_right (abs_real_inner_le_norm g₁ (y - q)) (le_of_lt hD_pos)
      have hw₂_diff : |w₂ - a₂_q| ≤ ‖g₂‖ * ‖y - q‖ / D := by
        rw [← hw₂_q, ← sub_div, abs_div, abs_of_pos hD_pos]
        have hsp : (y - p₀) - (q - p₀) = y - q := by abel
        rw [← inner_sub_right, hsp]
        exact div_le_div_of_nonneg_right (abs_real_inner_le_norm g₂ (y - q)) (le_of_lt hD_pos)
      have hsum_diff : |w₁ - a₁_q| + |w₂ - a₂_q| < m_q / 2 := by
        have h1 : |w₁ - a₁_q| + |w₂ - a₂_q| ≤ (‖g₁‖ + ‖g₂‖) * ‖y - q‖ / D := by
          calc |w₁ - a₁_q| + |w₂ - a₂_q|
              ≤ ‖g₁‖ * ‖y - q‖ / D + ‖g₂‖ * ‖y - q‖ / D := add_le_add hw₁_diff hw₂_diff
            _ = (‖g₁‖ + ‖g₂‖) * ‖y - q‖ / D := by ring
        have h2 : (‖g₁‖ + ‖g₂‖) * ‖y - q‖ ≤ (‖g₁‖ + ‖g₂‖ + 1) * ‖y - q‖ := by
          nlinarith [norm_nonneg (y - q)]
        have h3 : (‖g₁‖ + ‖g₂‖ + 1) * ‖y - q‖ < (‖g₁‖ + ‖g₂‖ + 1) * r_bary :=
          mul_lt_mul_of_pos_left hdist (by positivity)
        have h4 : (‖g₁‖ + ‖g₂‖ + 1) * r_bary / D = m_q / 2 := by
          dsimp only [r_bary, denom]
          field_simp [ne_of_gt hD_pos, ne_of_gt hdenom_pos]
        have h5 : (‖g₁‖ + ‖g₂‖) * ‖y - q‖ / D < (‖g₁‖ + ‖g₂‖ + 1) * r_bary / D :=
          (div_lt_div_iff_of_pos_right hD_pos).mpr (lt_of_le_of_lt h2 h3)
        linarith
      have hw₁_pos : 0 < w₁ := by
        have hlo := (abs_le.mp (le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hsum_diff))).1
        linarith
      have hw₂_pos : 0 < w₂ := by
        have hlo := (abs_le.mp (le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hsum_diff))).1
        linarith
      have hw₀_pos : 0 < w₀ := by
        have hd0 : w₀ - a₀_q = -(w₁ - a₁_q) - (w₂ - a₂_q) := by
          dsimp only [w₀]
          linarith [hw₀_q, hw₁_q, hw₂_q]
        have h1 : -(w₁ - a₁_q) ≥ -|w₁ - a₁_q| := neg_le_neg (le_abs_self _)
        have h2 : -(w₂ - a₂_q) ≥ -|w₂ - a₂_q| := neg_le_neg (le_abs_self _)
        linarith
      have hy_rec := hBaryReconstruct hNC y hN_yp₀
      exact (hTriSetBary p₀ p₁ p₂ y).mpr
        ⟨w₀, w₁, w₂, le_of_lt hw₀_pos, le_of_lt hw₁_pos, le_of_lt hw₂_pos, by dsimp only [w₀]; ring, hy_rec⟩

    have hIncSameSet : ∀ τ' ∈ S, q ∈ annTriSet τ' → annTriSet τ' = annTriSet τ := by
      intro τ' hτ' hq'
      have hInter := hConform τ hτ τ' hτ'
      have hq_in : q ∈ convexHull ℝ (({p₀, p₁, p₂} : Set R3) ∩ {τ'.1, τ'.2.1, τ'.2.2}) := by
        rw [← hInter]
        exact ⟨hq.1, hq'⟩
      have hp₀_in : p₀ ∈ ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) := by
        by_contra hn
        have hSub : ({p₀, p₁, p₂} : Set R3) ∩ {τ'.1, τ'.2.1, τ'.2.2} ⊆ {p₁, p₂} := by
          intro w hw
          rcases hw.1 with rfl | hw12
          · exact False.elim (hn hw.2)
          · exact hw12
        have hq_seg : q ∈ segment ℝ p₁ p₂ := by
          rw [← convexHull_pair]
          exact convexHull_mono hSub hq_in
        exact hq.2.2.1 hq_seg
      have hp₁_in : p₁ ∈ ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) := by
        by_contra hn
        have hSub : ({p₀, p₁, p₂} : Set R3) ∩ {τ'.1, τ'.2.1, τ'.2.2} ⊆ {p₂, p₀} := by
          intro w hw
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
          rcases hw.1 with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact False.elim (hn hw.2)
          · exact Or.inl rfl
        have hq_seg : q ∈ segment ℝ p₂ p₀ := by
          rw [← convexHull_pair]
          exact convexHull_mono hSub hq_in
        exact hq.2.2.2 hq_seg
      have hp₂_in : p₂ ∈ ({τ'.1, τ'.2.1, τ'.2.2} : Set R3) := by
        by_contra hn
        have hSub : ({p₀, p₁, p₂} : Set R3) ∩ {τ'.1, τ'.2.1, τ'.2.2} ⊆ {p₀, p₁} := by
          intro w hw
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
          rcases hw.1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (hn hw.2)
        have hq_seg : q ∈ segment ℝ p₀ p₁ := by
          rw [← convexHull_pair]
          exact convexHull_mono hSub hq_in
        exact hq.2.1 hq_seg
      have hVertEq := hSet3Eq h01 h12 h20 hp₀_in hp₁_in hp₂_in
      unfold annTriSet
      rw [hVertEq]

    have hClosedOther : ∀ L : List AnnTri3,
        IsClosed {y : R3 | ∃ τ' ∈ L, q ∉ annTriSet τ' ∧ y ∈ annTriSet τ'} := by
      intro L
      induction L with
      | nil =>
        have hEmp : {y : R3 | ∃ τ' ∈ ([] : List AnnTri3), q ∉ annTriSet τ' ∧ y ∈ annTriSet τ'} = ∅ := by
          ext y; simp
        rw [hEmp]; exact isClosed_empty
      | cons hd tl ih =>
        by_cases hq_hd : q ∈ annTriSet hd
        · have hEq : {y : R3 | ∃ τ' ∈ hd :: tl, q ∉ annTriSet τ' ∧ y ∈ annTriSet τ'} =
              {y : R3 | ∃ τ' ∈ tl, q ∉ annTriSet τ' ∧ y ∈ annTriSet τ'} := by
            ext y
            simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, hq_hd, not_true_eq_false,
              false_and, false_or]
          rw [hEq]; exact ih
        · have hEq : {y : R3 | ∃ τ' ∈ hd :: tl, q ∉ annTriSet τ' ∧ y ∈ annTriSet τ'} =
              annTriSet hd ∪ {y : R3 | ∃ τ' ∈ tl, q ∉ annTriSet τ' ∧ y ∈ annTriSet τ'} := by
            ext y
            simp only [Set.mem_ofPred_eq, Set.mem_union, List.mem_cons, exists_eq_or_imp, hq_hd,
              not_false_eq_true, true_and]
          rw [hEq]
          have hFin : ({hd.1, hd.2.1, hd.2.2} : Set R3).Finite := by simp
          exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed.union ih

    let C_other : Set R3 := {y : R3 | ∃ τ' ∈ S, q ∉ annTriSet τ' ∧ y ∈ annTriSet τ'}
    have hOpenCompl : IsOpen C_otherᶜ := (hClosedOther S).isOpen_compl
    have hq_compl : q ∈ C_otherᶜ := by
      rintro ⟨τ', _, hnq, hq_in⟩
      exact hnq hq_in
    obtain ⟨R_other, hR_other_pos, hBall_other⟩ := Metric.isOpen_iff.mp hOpenCompl q hq_compl
    let r_q : ℝ := min r_bary R_other
    have hr_q_pos : 0 < r_q := lt_min hr_bary_pos hR_other_pos
    refine ⟨r_q, hr_q_pos, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hy_ball, τ', hτ', hy_τ'⟩
      refine ⟨hy_ball, ?_⟩
      have hy_compl : y ∈ C_otherᶜ :=
        hBall_other (Metric.ball_subset_ball (min_le_right _ _) hy_ball)
      have hq_τ' : q ∈ annTriSet τ' := by
        by_contra hnq
        exact hy_compl ⟨τ', hτ', hnq, hy_τ'⟩
      have hy_τ : y ∈ annTriSet τ := by rwa [← hIncSameSet τ' hτ' hq_τ']
      obtain ⟨b₀, b₁, b₂, _, _, _, hb_sum, rfl⟩ := (hTriSetBary p₀ p₁ p₂ y).mp hy_τ
      have hNy : inner ℝ N ((b₀ • p₀ + b₁ • p₁ + b₂ • p₂) - p₀) = 0 :=
        (hBaryRecover hNC b₀ b₁ b₂ hb_sum).2.1
      change inner ℝ (σ_ori • N) ((b₀ • p₀ + b₁ • p₁ + b₂ • p₂) - q) = 0
      have hsp : (b₀ • p₀ + b₁ • p₁ + b₂ • p₂) - q =
          ((b₀ • p₀ + b₁ • p₁ + b₂ • p₂) - p₀) - (q - p₀) := by abel
      rw [inner_smul_left, hsp, inner_sub_right, hNy, hNq, sub_zero, mul_zero]
    · rintro ⟨hy_ball, hOrtho⟩
      refine ⟨hy_ball, τ, hτ, ?_⟩
      exact hBaryBall y (Metric.ball_subset_ball (min_le_left _ _) hy_ball) hOrtho

  
  have hSurfVertIff : ∀ v : R3,
      v ∈ annSurfVerts S ↔ ∃ t ∈ S, v = t.1 ∨ v = t.2.1 ∨ v = t.2.2 := by
    intro v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false]

  have hDirEdgesIff : ∀ e : R3 × R3,
      e ∈ annDirEdges S ↔ ∃ t ∈ S, e = (t.1, t.2.1) ∨ e = (t.2.1, t.2.2) ∨ e = (t.2.2, t.1) := by
    intro e
    unfold annDirEdges
    rw [List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false]

  have hTriUniq : ∀ {t₁ t₂ : AnnTri3} {e : R3 × R3},
      t₁ ∈ S → t₂ ∈ S →
      (e = (t₁.1, t₁.2.1) ∨ e = (t₁.2.1, t₁.2.2) ∨ e = (t₁.2.2, t₁.1)) →
      (e = (t₂.1, t₂.2.1) ∨ e = (t₂.2.1, t₂.2.2) ∨ e = (t₂.2.2, t₂.1)) →
      t₁ = t₂ := by
    intro t₁ t₂ e
    have hGen : ∀ (L : List AnnTri3), (annDirEdges L).Nodup →
        ∀ {t₁ t₂ : AnnTri3} {e : R3 × R3},
          t₁ ∈ L → t₂ ∈ L →
          (e = (t₁.1, t₁.2.1) ∨ e = (t₁.2.1, t₁.2.2) ∨ e = (t₁.2.2, t₁.1)) →
          (e = (t₂.1, t₂.2.1) ∨ e = (t₂.2.1, t₂.2.2) ∨ e = (t₂.2.2, t₂.1)) →
          t₁ = t₂ := by
      intro L
      induction L with
      | nil =>
        intro _ _ _ _ h1
        exact False.elim (List.not_mem_nil h1)
      | cons hd tl ih =>
        intro hNd t₁ t₂ e ht₁ ht₂ he₁ he₂
        have hCons : annDirEdges (hd :: tl) =
            [(hd.1, hd.2.1), (hd.2.1, hd.2.2), (hd.2.2, hd.1)] ++ annDirEdges tl := rfl
        rw [hCons, List.nodup_append] at hNd
        obtain ⟨_, hNd_tl, hDisj⟩ := hNd
        rcases List.mem_cons.mp ht₁ with rfl | ht₁_tl <;>
          rcases List.mem_cons.mp ht₂ with rfl | ht₂_tl
        · rfl
        · exfalso
          have h_in1 : e ∈ [(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; exact he₁
          have h_in2 : e ∈ annDirEdges tl := by
            unfold annDirEdges; rw [List.mem_flatMap]
            exact ⟨t₂, ht₂_tl, by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact he₂⟩
          exact hDisj e h_in1 e h_in2 rfl
        · exfalso
          have h_in1 : e ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]; exact he₂
          have h_in2 : e ∈ annDirEdges tl := by
            unfold annDirEdges; rw [List.mem_flatMap]
            exact ⟨t₁, ht₁_tl, by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact he₁⟩
          exact hDisj e h_in1 e h_in2 rfl
        · exact ih hNd_tl ht₁_tl ht₂_tl he₁ he₂
    exact hGen S hDirNodup

  have hLinkIff : ∀ (v x y : R3),
      (x, y) ∈ annLinkArrows S v ↔
        ∃ t ∈ S, t = (v, x, y) ∨ t = (x, y, v) ∨ t = (y, v, x) := by
    intro v x y
    unfold annLinkArrows
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, hOpt⟩
      refine ⟨t, ht, ?_⟩
      by_cases hv1 : v = t.1
      · have hd1 : @decide (v = t.1) (Classical.propDecidable _) = true :=
          (@decide_eq_true_iff (v = t.1) (Classical.propDecidable _)).mpr hv1
        rw [hd1] at hOpt
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOpt
        left
        rcases t with ⟨t0, t1, t2⟩
        dsimp only at hv1 hOpt
        rw [← hv1, hOpt.1, hOpt.2]
      · have hd1 : @decide (v = t.1) (Classical.propDecidable _) = false :=
          (@decide_eq_false_iff_not (v = t.1) (Classical.propDecidable _)).mpr hv1
        rw [hd1] at hOpt
        simp only [Bool.false_eq_true, ↓reduceIte] at hOpt
        by_cases hv2 : v = t.2.1
        · have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = true :=
            (@decide_eq_true_iff (v = t.2.1) (Classical.propDecidable _)).mpr hv2
          rw [hd2] at hOpt
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOpt
          right; right
          rcases t with ⟨t0, t1, t2⟩
          dsimp only at hv2 hOpt
          rw [← hv2, hOpt.1, hOpt.2]
        · have hd2 : @decide (v = t.2.1) (Classical.propDecidable _) = false :=
            (@decide_eq_false_iff_not (v = t.2.1) (Classical.propDecidable _)).mpr hv2
          rw [hd2] at hOpt
          simp only [Bool.false_eq_true, ↓reduceIte] at hOpt
          by_cases hv3 : v = t.2.2
          · have hd3 : @decide (v = t.2.2) (Classical.propDecidable _) = true :=
              (@decide_eq_true_iff (v = t.2.2) (Classical.propDecidable _)).mpr hv3
            rw [hd3] at hOpt
            simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hOpt
            right; left
            rcases t with ⟨t0, t1, t2⟩
            dsimp only at hv3 hOpt
            rw [← hv3, hOpt.1, hOpt.2]
          · have hd3 : @decide (v = t.2.2) (Classical.propDecidable _) = false :=
              (@decide_eq_false_iff_not (v = t.2.2) (Classical.propDecidable _)).mpr hv3
            rw [hd3] at hOpt
            simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hOpt
    · rintro ⟨t, ht, hCyc⟩
      obtain ⟨h01, h12, h20⟩ := hNonCollDistinct (hNonColl t ht)
      refine ⟨t, ht, ?_⟩
      rcases hCyc with rfl | rfl | rfl
      · have hd1 : @decide (v = v) (Classical.propDecidable _) = true :=
          (@decide_eq_true_iff (v = v) (Classical.propDecidable _)).mpr rfl
        dsimp only
        rw [hd1]
        rfl
      · dsimp only at h01 h12 h20 ⊢
        have hd1 : @decide (v = x) (Classical.propDecidable _) = false :=
          (@decide_eq_false_iff_not (v = x) (Classical.propDecidable _)).mpr h20
        have hd2 : @decide (v = y) (Classical.propDecidable _) = false :=
          (@decide_eq_false_iff_not (v = y) (Classical.propDecidable _)).mpr h12.symm
        have hd3 : @decide (v = v) (Classical.propDecidable _) = true :=
          (@decide_eq_true_iff (v = v) (Classical.propDecidable _)).mpr rfl
        rw [hd1, hd2, hd3]
        rfl
      · dsimp only at h01 h12 h20 ⊢
        have hd1 : @decide (v = y) (Classical.propDecidable _) = false :=
          (@decide_eq_false_iff_not (v = y) (Classical.propDecidable _)).mpr h01.symm
        have hd2 : @decide (v = v) (Classical.propDecidable _) = true :=
          (@decide_eq_true_iff (v = v) (Classical.propDecidable _)).mpr rfl
        rw [hd1, hd2]
        rfl

  have hNoOppArrows : ∀ {v b d : R3},
      v ∈ annSurfVerts S →
      (b, d) ∈ annLinkArrows S v →
      (d, b) ∈ annLinkArrows S v →
      False := by
    intro v b d hv hbd hdb
    obtain ⟨us, hus_nd, _, hBranch⟩ := hFans v hv
    rcases hBranch with ⟨hm3, hPerm⟩ | ⟨_, hPerm⟩
    · rw [hPerm.mem_iff, List.mem_map] at hbd hdb
      obtain ⟨i, _, hi_eq⟩ := hbd
      obtain ⟨j, _, hj_eq⟩ := hdb
      rw [Prod.mk.injEq] at hi_eq hj_eq
      have h1 : (i.val + 1) % us.length = j.val :=
        (hus_nd.getElem_inj_iff).mp (hi_eq.2.trans hj_eq.1.symm)
      have h2 : (j.val + 1) % us.length = i.val :=
        (hus_nd.getElem_inj_iff).mp (hj_eq.2.trans hi_eq.1.symm)
      have hi_lt : i.val < us.length := i.isLt
      have hj_lt : j.val < us.length := j.isLt
      by_cases hi1 : i.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt hi1] at h1
        by_cases hj1 : j.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hj1] at h2
          omega
        · have hj_end : j.val + 1 = us.length := by omega
          rw [hj_end, Nat.mod_self] at h2
          omega
      · have hi_end : i.val + 1 = us.length := by omega
        rw [hi_end, Nat.mod_self] at h1
        have hj1 : j.val + 1 < us.length := by omega
        rw [Nat.mod_eq_of_lt hj1] at h2
        omega
    · rw [hPerm.mem_iff, List.mem_map] at hbd hdb
      obtain ⟨i, _, hi_eq⟩ := hbd
      obtain ⟨j, _, hj_eq⟩ := hdb
      rw [Prod.mk.injEq] at hi_eq hj_eq
      have h1 : i.val + 1 = j.val :=
        (hus_nd.getElem_inj_iff).mp (hi_eq.2.trans hj_eq.1.symm)
      have h2 : j.val + 1 = i.val :=
        (hus_nd.getElem_inj_iff).mp (hj_eq.2.trans hi_eq.1.symm)
      omega

  have hNoPillow : ∀ {τ₁ τ₂ : AnnTri3},
      τ₁ ∈ S → τ₂ ∈ S →
      ({τ₁.1, τ₁.2.1, τ₁.2.2} : Set R3) = {τ₂.1, τ₂.2.1, τ₂.2.2} →
      τ₁ = τ₂ := by
    intro τ₁ τ₂ hτ₁ hτ₂ hSetEq
    let a := τ₁.1
    let b := τ₁.2.1
    let d := τ₁.2.2
    have ha_vert : a ∈ annSurfVerts S := (hSurfVertIff a).mpr ⟨τ₁, hτ₁, Or.inl rfl⟩
    have hbd_link : (b, d) ∈ annLinkArrows S a :=
      (hLinkIff a b d).mpr ⟨τ₁, hτ₁, Or.inl rfl⟩
    have ha_in₂ : a ∈ ({τ₂.1, τ₂.2.1, τ₂.2.2} : Set R3) := by
      rw [← hSetEq]; exact Set.mem_insert a _
    have hCyc₂ : ∃ x y : R3, τ₂ = (a, x, y) ∨ τ₂ = (x, y, a) ∨ τ₂ = (y, a, x) := by
      rcases ha_in₂ with ha1 | ha2 | ha3
      · exact ⟨τ₂.2.1, τ₂.2.2, Or.inl (by rcases τ₂ with ⟨u0, u1, u2⟩; dsimp only at ha1 ⊢; rw [← ha1])⟩
      · exact ⟨τ₂.2.2, τ₂.1, Or.inr (Or.inr (by rcases τ₂ with ⟨u0, u1, u2⟩; dsimp only at ha2 ⊢; rw [← ha2]))⟩
      · rw [Set.mem_singleton_iff] at ha3
        exact ⟨τ₂.1, τ₂.2.1, Or.inr (Or.inl (by rcases τ₂ with ⟨u0, u1, u2⟩; dsimp only at ha3 ⊢; rw [← ha3]))⟩
    obtain ⟨x, y, hτ₂_cyc⟩ := hCyc₂
    have hxy_link : (x, y) ∈ annLinkArrows S a := (hLinkIff a x y).mpr ⟨τ₂, hτ₂, hτ₂_cyc⟩
    have hNC₂ : ¬ Collinear ℝ ({a, x, y} : Set R3) := by
      rw [← (hCyc3 a x y τ₂ hτ₂_cyc).1]
      exact hNonColl τ₂ hτ₂
    obtain ⟨hax, hxy, hya⟩ := hNonCollDistinct hNC₂
    have hSet₂ : ({a, b, d} : Set R3) = {a, x, y} :=
      hSetEq.trans (hCyc3 a x y τ₂ hτ₂_cyc).1
    have hx_mem : x ∈ ({a, b, d} : Set R3) := by
      rw [hSet₂]; exact Set.mem_insert_of_mem _ (Set.mem_insert x _)
    have hy_mem : y ∈ ({a, b, d} : Set R3) := by
      rw [hSet₂]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton y))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem hy_mem
    have hx_bd : x = b ∨ x = d := hx_mem.resolve_left hax.symm
    have hy_bd : y = b ∨ y = d := hy_mem.resolve_left hya
    rcases hx_bd with rfl | rfl <;> rcases hy_bd with rfl | rfl
    · exact False.elim (hxy rfl)
    · have hab₁ : (a, b) = (τ₁.1, τ₁.2.1) ∨ (a, b) = (τ₁.2.1, τ₁.2.2) ∨ (a, b) = (τ₁.2.2, τ₁.1) :=
        Or.inl rfl
      have hab₂ : (a, b) = (τ₂.1, τ₂.2.1) ∨ (a, b) = (τ₂.2.1, τ₂.2.2) ∨ (a, b) = (τ₂.2.2, τ₂.1) := by
        rcases hτ₂_cyc with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      exact hTriUniq hτ₁ hτ₂ hab₁ hab₂
    · exact False.elim (hNoOppArrows ha_vert hxy_link hbd_link)
    · exact False.elim (hxy rfl)

  have hNotBdryEdge : ∀ {x y : R3},
      (x, y) ∈ annDirEdges S → p ∈ segment ℝ x y → (y, x) ∈ annDirEdges S := by
    intro x y hxy hp_seg
    by_contra hnyx
    apply hp_nb
    refine ⟨(x, y), ?_, hp_seg⟩
    unfold annBdryEdges
    rw [List.mem_filter]
    exact ⟨hxy, (@decide_eq_true_iff ((y, x) ∉ annDirEdges S) (Classical.propDecidable _)).mpr hnyx⟩

  
  have hEdgeSplit : ∀ {x₀ x₁ x₂ : R3} {t : ℝ},
      ¬ Collinear ℝ ({x₀, x₁, x₂} : Set R3) →
      0 < t → t < 1 →
      p = (1 - t) • x₀ + t • x₁ →
      csus_tsl_triNormal σ_ori (p, x₁, x₂) = (1 - t) • csus_tsl_triNormal σ_ori (x₀, x₁, x₂) ∧
      csus_tsl_triNormal σ_ori (p, x₂, x₀) = t • csus_tsl_triNormal σ_ori (x₀, x₁, x₂) ∧
      ¬ Collinear ℝ ({p, x₁, x₂} : Set R3) ∧
      ¬ Collinear ℝ ({p, x₂, x₀} : Set R3) ∧
      csus_tsl_triRelInt (p, x₁, x₂) ⊆ csus_tsl_triRelInt (x₀, x₁, x₂) ∧
      csus_tsl_triRelInt (p, x₂, x₀) ⊆ csus_tsl_triRelInt (x₀, x₁, x₂) ∧
      annTriSet (x₀, x₁, x₂) = annTriSet (p, x₁, x₂) ∪ annTriSet (p, x₂, x₀) ∧
      annTriSet (p, x₁, x₂) ∩ annTriSet (p, x₂, x₀) = segment ℝ p x₂ ∧
      annTriSet (p, x₁, x₂) ∩ segment ℝ x₀ x₁ = segment ℝ p x₁ ∧
      annTriSet (p, x₂, x₀) ∩ segment ℝ x₀ x₁ = segment ℝ p x₀ := by
    intro x₀ x₁ x₂ t hNC ht0 ht1 hp_eq
    have h1t0 : 0 < 1 - t := by linarith
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t0
    have hCross_base : crossR3 (x₂ - x₀) (x₁ - x₀) ≠ 0 := (hNonCollIff x₀ x₁ x₂).mp hNC
    have hCrossR : crossR3 (x₂ - p) (x₁ - p) = (1 - t) • crossR3 (x₂ - x₀) (x₁ - x₀) := by
      rw [hp_eq]
      ext k
      fin_cases k <;> simp [crossR3, BraidClosure.mkR3] <;> ring
    have hCrossL : crossR3 (x₀ - p) (x₂ - p) = t • crossR3 (x₂ - x₀) (x₁ - x₀) := by
      rw [hp_eq]
      ext k
      fin_cases k <;> simp [crossR3, BraidClosure.mkR3] <;> ring
    have hNormR : csus_tsl_triNormal σ_ori (p, x₁, x₂) = (1 - t) • csus_tsl_triNormal σ_ori (x₀, x₁, x₂) := by
      unfold csus_tsl_triNormal
      dsimp only
      rw [hCrossR, smul_comm]
    have hNormL : csus_tsl_triNormal σ_ori (p, x₂, x₀) = t • csus_tsl_triNormal σ_ori (x₀, x₁, x₂) := by
      unfold csus_tsl_triNormal
      dsimp only
      rw [hCrossL, smul_comm]
    have hNCR : ¬ Collinear ℝ ({p, x₁, x₂} : Set R3) :=
      (hNonCollIff p x₁ x₂).mpr (by rw [hCrossR]; exact smul_ne_zero h1t_ne hCross_base)
    have hNCL : ¬ Collinear ℝ ({p, x₂, x₀} : Set R3) :=
      (hNonCollIff p x₂ x₀).mpr (by rw [hCrossL]; exact smul_ne_zero ht_ne hCross_base)
    have hRelR : csus_tsl_triRelInt (p, x₁, x₂) ⊆ csus_tsl_triRelInt (x₀, x₁, x₂) := by
      intro y hy
      obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ_sum, rfl⟩ := (hRelIntBary hNCR y).mp hy
      rw [hRelIntBary hNC]
      refine ⟨β₀ * (1 - t), β₀ * t + β₁, β₂, by positivity, by positivity, hβ₂, by linarith, ?_⟩
      rw [hp_eq]
      ext k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hRelL : csus_tsl_triRelInt (p, x₂, x₀) ⊆ csus_tsl_triRelInt (x₀, x₁, x₂) := by
      intro y hy
      obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ_sum, rfl⟩ := (hRelIntBary hNCL y).mp hy
      rw [hRelIntBary hNC]
      refine ⟨β₀ * (1 - t) + β₂, β₀ * t, β₁, by positivity, by positivity, hβ₁, by linarith, ?_⟩
      rw [hp_eq]
      ext k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hp_in_base : p ∈ annTriSet (x₀, x₁, x₂) :=
      (hTriSetBary x₀ x₁ x₂ p).mpr ⟨1 - t, t, 0, le_of_lt h1t0, le_of_lt ht0, le_rfl, by ring,
        by rw [zero_smul, add_zero]; exact hp_eq⟩
    have hUnion : annTriSet (x₀, x₁, x₂) = annTriSet (p, x₁, x₂) ∪ annTriSet (p, x₂, x₀) := by
      ext y
      simp only [Set.mem_union]
      constructor
      · intro hy
        obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, ha_sum, rfl⟩ := (hTriSetBary x₀ x₁ x₂ y).mp hy
        by_cases hcmp : t * a₀ ≤ (1 - t) * a₁
        · left
          rw [hTriSetBary]
          refine ⟨a₀ / (1 - t), a₁ - t * a₀ / (1 - t), a₂,
            div_nonneg ha₀ (le_of_lt h1t0), ?_, ha₂, ?_, ?_⟩
          · rw [sub_nonneg, div_le_iff₀ h1t0]
            linarith
          · field_simp [h1t_ne]
            nlinarith
          · rw [hp_eq]
            ext k
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [h1t_ne]
            ring
        · right
          have hcmp' : (1 - t) * a₁ ≤ t * a₀ := le_of_not_ge hcmp
          rw [hTriSetBary]
          refine ⟨a₁ / t, a₂, a₀ - (1 - t) * a₁ / t,
            div_nonneg ha₁ (le_of_lt ht0), ha₂, ?_, ?_, ?_⟩
          · rw [sub_nonneg, div_le_iff₀ ht0]
            linarith
          · field_simp [ht_ne]
            nlinarith
          · rw [hp_eq]
            ext k
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [ht_ne]
            ring
      · rintro (hyR | hyL)
        · refine convexHull_min ?_ (convex_convexHull ℝ _) hyR
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl | rfl
          · exact hp_in_base
          · exact subset_convexHull ℝ _ (by simp)
          · exact subset_convexHull ℝ _ (by simp)
        · refine convexHull_min ?_ (convex_convexHull ℝ _) hyL
          intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl | rfl
          · exact hp_in_base
          · exact subset_convexHull ℝ _ (by simp)
          · exact subset_convexHull ℝ _ (by simp)
    have hSpoke : annTriSet (p, x₁, x₂) ∩ annTriSet (p, x₂, x₀) = segment ℝ p x₂ := by
      ext y
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hyR, hyL⟩
        obtain ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁, hlam₂, hlam_sum, hyR_eq⟩ := (hTriSetBary p x₁ x₂ y).mp hyR
        obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμ_sum, hyL_eq⟩ := (hTriSetBary p x₂ x₀ y).mp hyL
        have hEq_base :
            (lam₀ * (1 - t)) • x₀ + (lam₀ * t + lam₁) • x₁ + lam₂ • x₂ =
            (μ₀ * (1 - t) + μ₂) • x₀ + (μ₀ * t) • x₁ + μ₁ • x₂ := by
          have h1 : y = (lam₀ * (1 - t)) • x₀ + (lam₀ * t + lam₁) • x₁ + lam₂ • x₂ := by
            rw [hyR_eq, hp_eq]
            ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have h2 : y = (μ₀ * (1 - t) + μ₂) • x₀ + (μ₀ * t) • x₁ + μ₁ • x₂ := by
            rw [hyL_eq, hp_eq]
            ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          exact h1.symm.trans h2
        obtain ⟨hc0, hc1, _⟩ := hBaryUniq hNC
          (lam₀ * (1 - t)) (lam₀ * t + lam₁) lam₂
          (μ₀ * (1 - t) + μ₂) (μ₀ * t) μ₁
          hEq_base (by linarith) (by linarith)
        have hlam₁_zero : lam₁ = 0 := by nlinarith
        refine ⟨lam₀, lam₂, hlam₀, hlam₂, by linarith, ?_⟩
        rw [hyR_eq, hlam₁_zero, zero_smul, add_zero]
      · intro hy_seg
        rw [← convexHull_pair] at hy_seg
        exact ⟨convexHull_mono (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> simp) hy_seg,
          convexHull_mono (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> simp) hy_seg⟩
    have hBaseR : annTriSet (p, x₁, x₂) ∩ segment ℝ x₀ x₁ = segment ℝ p x₁ := by
      ext y
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hyR, ⟨α, β, _, _, hαβ, hy_seg⟩⟩
        obtain ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁, _, hlam_sum, hyR_eq⟩ := (hTriSetBary p x₁ x₂ y).mp hyR
        have hEq_base :
            (lam₀ * (1 - t)) • x₀ + (lam₀ * t + lam₁) • x₁ + lam₂ • x₂ =
            α • x₀ + β • x₁ + (0 : ℝ) • x₂ := by
          have h1 : y = (lam₀ * (1 - t)) • x₀ + (lam₀ * t + lam₁) • x₁ + lam₂ • x₂ := by
            rw [hyR_eq, hp_eq]
            ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [zero_smul, add_zero, hy_seg, h1]
        have hlam₂_zero : lam₂ = 0 :=
          (hBaryUniq hNC (lam₀ * (1 - t)) (lam₀ * t + lam₁) lam₂ α β 0 hEq_base (by linarith) (by linarith)).2.2
        refine ⟨lam₀, lam₁, hlam₀, hlam₁, by linarith, ?_⟩
        rw [hyR_eq, hlam₂_zero, zero_smul, add_zero]
      · intro hy_seg
        refine ⟨?_, ?_⟩
        · rw [← convexHull_pair] at hy_seg
          exact convexHull_mono (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> simp) hy_seg
        · have hp_seg : p ∈ segment ℝ x₀ x₁ := ⟨1 - t, t, le_of_lt h1t0, le_of_lt ht0, by ring, hp_eq.symm⟩
          exact (convex_segment x₀ x₁).segment_subset hp_seg (right_mem_segment ℝ x₀ x₁) hy_seg
    have hBaseL : annTriSet (p, x₂, x₀) ∩ segment ℝ x₀ x₁ = segment ℝ p x₀ := by
      ext y
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hyL, ⟨α, β, _, _, hαβ, hy_seg⟩⟩
        obtain ⟨μ₀, μ₁, μ₂, hμ₀, _, hμ₂, hμ_sum, hyL_eq⟩ := (hTriSetBary p x₂ x₀ y).mp hyL
        have hEq_base :
            (μ₀ * (1 - t) + μ₂) • x₀ + (μ₀ * t) • x₁ + μ₁ • x₂ =
            α • x₀ + β • x₁ + (0 : ℝ) • x₂ := by
          have h1 : y = (μ₀ * (1 - t) + μ₂) • x₀ + (μ₀ * t) • x₁ + μ₁ • x₂ := by
            rw [hyL_eq, hp_eq]
            ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [zero_smul, add_zero, hy_seg, h1]
        have hμ₁_zero : μ₁ = 0 :=
          (hBaryUniq hNC (μ₀ * (1 - t) + μ₂) (μ₀ * t) μ₁ α β 0 hEq_base (by linarith) (by linarith)).2.2
        refine ⟨μ₀, μ₂, hμ₀, hμ₂, by linarith, ?_⟩
        rw [hyL_eq, hμ₁_zero, zero_smul, add_zero]
      · intro hy_seg
        refine ⟨?_, ?_⟩
        · rw [← convexHull_pair] at hy_seg
          exact convexHull_mono (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> simp) hy_seg
        · have hp_seg : p ∈ segment ℝ x₀ x₁ := ⟨1 - t, t, le_of_lt h1t0, le_of_lt ht0, by ring, hp_eq.symm⟩
          exact (convex_segment x₀ x₁).segment_subset hp_seg (left_mem_segment ℝ x₀ x₁) hy_seg
    exact ⟨hNormR, hNormL, hNCR, hNCL, hRelR, hRelL, hUnion, hSpoke, hBaseR, hBaseL⟩

  
  have hStellarOne : ∀ {x₀ x₁ x₂ : R3} {c₀ c₁ c₂ : ℝ},
      ¬ Collinear ℝ ({x₀, x₁, x₂} : Set R3) →
      0 < c₀ → 0 < c₁ → 0 < c₂ → c₀ + c₁ + c₂ = 1 →
      p = c₀ • x₀ + c₁ • x₁ + c₂ • x₂ →
      csus_tsl_triNormal σ_ori (p, x₀, x₁) = c₂ • csus_tsl_triNormal σ_ori (x₀, x₁, x₂) ∧
      ¬ Collinear ℝ ({p, x₀, x₁} : Set R3) ∧
      csus_tsl_triRelInt (p, x₀, x₁) ⊆ csus_tsl_triRelInt (x₀, x₁, x₂) ∧
      annTriSet (p, x₀, x₁) ∩ annTriSet (p, x₁, x₂) = segment ℝ p x₁ ∧
      (∀ {w₀ w₁ w₂ : ℝ}, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        w₂ / c₂ ≤ w₀ / c₀ → w₂ / c₂ ≤ w₁ / c₁ →
        w₀ • x₀ + w₁ • x₁ + w₂ • x₂ ∈ annTriSet (p, x₀, x₁)) := by
    intro x₀ x₁ x₂ c₀ c₁ c₂ hNC hc₀ hc₁ hc₂ hc_sum hp_eq
    have hc₂_ne : c₂ ≠ 0 := ne_of_gt hc₂
    have hCross_base : crossR3 (x₂ - x₀) (x₁ - x₀) ≠ 0 := (hNonCollIff x₀ x₁ x₂).mp hNC
    have hCrossSub : crossR3 (x₁ - p) (x₀ - p) = c₂ • crossR3 (x₂ - x₀) (x₁ - x₀) := by
      have hc₀_eq : c₀ = 1 - c₁ - c₂ := by linarith
      rw [hp_eq, hc₀_eq]
      ext k
      fin_cases k <;> simp [crossR3, BraidClosure.mkR3] <;> ring
    have hNormSub : csus_tsl_triNormal σ_ori (p, x₀, x₁) = c₂ • csus_tsl_triNormal σ_ori (x₀, x₁, x₂) := by
      unfold csus_tsl_triNormal
      dsimp only
      rw [hCrossSub, smul_comm]
    have hNCSub : ¬ Collinear ℝ ({p, x₀, x₁} : Set R3) :=
      (hNonCollIff p x₀ x₁).mpr (by rw [hCrossSub]; exact smul_ne_zero hc₂_ne hCross_base)
    have hRelSub : csus_tsl_triRelInt (p, x₀, x₁) ⊆ csus_tsl_triRelInt (x₀, x₁, x₂) := by
      intro y hy
      obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ_sum, rfl⟩ := (hRelIntBary hNCSub y).mp hy
      rw [hRelIntBary hNC]
      refine ⟨β₀ * c₀ + β₁, β₀ * c₁ + β₂, β₀ * c₂,
        by positivity, by positivity, by positivity, ?_, ?_⟩
      · calc (β₀ * c₀ + β₁) + (β₀ * c₁ + β₂) + β₀ * c₂
            = β₀ * (c₀ + c₁ + c₂) + β₁ + β₂ := by ring
          _ = β₀ * 1 + β₁ + β₂ := by rw [hc_sum]
          _ = 1 := by linarith
      · rw [hp_eq]
        ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    have hAdjSpoke : annTriSet (p, x₀, x₁) ∩ annTriSet (p, x₁, x₂) = segment ℝ p x₁ := by
      ext y
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hy01, hy12⟩
        obtain ⟨lam₀, lam₁, lam₂, hlam₀, hlam₁, hlam₂, hlam_sum, hy01_eq⟩ := (hTriSetBary p x₀ x₁ y).mp hy01
        obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμ_sum, hy12_eq⟩ := (hTriSetBary p x₁ x₂ y).mp hy12
        have hsum1 : (lam₀ * c₀ + lam₁) + (lam₀ * c₁ + lam₂) + lam₀ * c₂ = 1 := by
          calc (lam₀ * c₀ + lam₁) + (lam₀ * c₁ + lam₂) + lam₀ * c₂
              = lam₀ * (c₀ + c₁ + c₂) + lam₁ + lam₂ := by ring
            _ = lam₀ * 1 + lam₁ + lam₂ := by rw [hc_sum]
            _ = 1 := by linarith
        have hsum2 : (μ₀ * c₀) + (μ₀ * c₁ + μ₁) + (μ₀ * c₂ + μ₂) = 1 := by
          calc (μ₀ * c₀) + (μ₀ * c₁ + μ₁) + (μ₀ * c₂ + μ₂)
              = μ₀ * (c₀ + c₁ + c₂) + μ₁ + μ₂ := by ring
            _ = μ₀ * 1 + μ₁ + μ₂ := by rw [hc_sum]
            _ = 1 := by linarith
        have hEq_base :
            (lam₀ * c₀ + lam₁) • x₀ + (lam₀ * c₁ + lam₂) • x₁ + (lam₀ * c₂) • x₂ =
            (μ₀ * c₀) • x₀ + (μ₀ * c₁ + μ₁) • x₁ + (μ₀ * c₂ + μ₂) • x₂ := by
          have h1 : y = (lam₀ * c₀ + lam₁) • x₀ + (lam₀ * c₁ + lam₂) • x₁ + (lam₀ * c₂) • x₂ := by
            rw [hy01_eq, hp_eq]
            ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have h2 : y = (μ₀ * c₀) • x₀ + (μ₀ * c₁ + μ₁) • x₁ + (μ₀ * c₂ + μ₂) • x₂ := by
            rw [hy12_eq, hp_eq]
            ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          exact h1.symm.trans h2
        obtain ⟨hb0, _, hb2⟩ := hBaryUniq hNC
          (lam₀ * c₀ + lam₁) (lam₀ * c₁ + lam₂) (lam₀ * c₂)
          (μ₀ * c₀) (μ₀ * c₁ + μ₁) (μ₀ * c₂ + μ₂)
          hEq_base hsum1 hsum2
        have hlam₁_zero : lam₁ = 0 := by nlinarith
        refine ⟨lam₀, lam₂, hlam₀, hlam₂, by linarith, ?_⟩
        rw [hy01_eq, hlam₁_zero, zero_smul, add_zero]
      · intro hy_seg
        rw [← convexHull_pair] at hy_seg
        exact ⟨convexHull_mono (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> simp) hy_seg,
          convexHull_mono (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> simp) hy_seg⟩
    have hRatioMem : ∀ {w₀ w₁ w₂ : ℝ}, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        w₂ / c₂ ≤ w₀ / c₀ → w₂ / c₂ ≤ w₁ / c₁ →
        w₀ • x₀ + w₁ • x₁ + w₂ • x₂ ∈ annTriSet (p, x₀, x₁) := by
      intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum hr0 hr1
      rw [hTriSetBary]
      have hle0 : (w₂ / c₂) * c₀ ≤ w₀ := (le_div_iff₀ hc₀).mp hr0
      have hle1 : (w₂ / c₂) * c₁ ≤ w₁ := (le_div_iff₀ hc₁).mp hr1
      refine ⟨w₂ / c₂, w₀ - (w₂ / c₂) * c₀, w₁ - (w₂ / c₂) * c₁,
        div_nonneg hw₂ (le_of_lt hc₂), by linarith, by linarith, ?_, ?_⟩
      · have hc₀₁ : c₀ + c₁ = 1 - c₂ := by linarith
        calc w₂ / c₂ + (w₀ - (w₂ / c₂) * c₀) + (w₁ - (w₂ / c₂) * c₁)
            = w₀ + w₁ + (w₂ / c₂) * (1 - (c₀ + c₁)) := by ring
          _ = w₀ + w₁ + (w₂ / c₂) * c₂ := by rw [hc₀₁]; ring
          _ = w₀ + w₁ + w₂ := by rw [div_mul_cancel₀ _ hc₂_ne]
          _ = 1 := hw_sum
      · rw [hp_eq]
        ext k
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hc₂_ne]
        ring
    exact ⟨hNormSub, hNCSub, hRelSub, hAdjSpoke, hRatioMem⟩

  
  refine ⟨hConj1, hConj2, ?_⟩
  by_cases hp_vert : p ∈ annSurfVerts S
  · 
    obtain ⟨τ₀, hτ₀, hp_τ₀⟩ := (hSurfVertIff p).mp hp_vert
    have hNC₀ : ¬ Collinear ℝ ({τ₀.1, τ₀.2.1, τ₀.2.2} : Set R3) := hNonColl τ₀ hτ₀
    have hp_in_τ₀ : p ∈ annTriSet τ₀ := by
      refine subset_convexHull ℝ _ ?_
      rcases hp_τ₀ with rfl | rfl | rfl <;> simp

    have hVertInc : ∀ τ ∈ S, p ∈ annTriSet τ ↔ p ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
      intro τ hτ
      constructor
      · intro hp_τ
        by_contra hnp
        have hp_inter : p ∈ convexHull ℝ (({τ₀.1, τ₀.2.1, τ₀.2.2} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2}) := by
          rw [← hConform τ₀ hτ₀ τ hτ]
          exact ⟨hp_in_τ₀, hp_τ⟩
        rcases hp_τ₀ with hp0 | hp1 | hp2
        · have hSub : ({τ₀.1, τ₀.2.1, τ₀.2.2} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2} ⊆ {τ₀.2.1, τ₀.2.2} := by
            intro w hw
            rcases hw.1 with hw0 | hw_rest
            · exfalso; rw [← hp0] at hw0; rw [hw0] at hw; exact hnp hw.2
            · exact hw_rest
          have hp_seg : p ∈ segment ℝ τ₀.2.1 τ₀.2.2 := by
            rw [← convexHull_pair]; exact convexHull_mono hSub hp_inter
          rcases hp_seg with ⟨α, β, _, _, hαβ, hEq⟩
          have hEq' : (1 : ℝ) • τ₀.1 + (0 : ℝ) • τ₀.2.1 + (0 : ℝ) • τ₀.2.2 =
              (0 : ℝ) • τ₀.1 + α • τ₀.2.1 + β • τ₀.2.2 := by
            simp only [one_smul, zero_smul, add_zero, zero_add]
            rw [← hp0, hEq]
          have h10 := (hBaryUniq hNC₀ 1 0 0 0 α β hEq' (by norm_num) (by linarith)).1
          norm_num at h10
        · have hSub : ({τ₀.1, τ₀.2.1, τ₀.2.2} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2} ⊆ {τ₀.2.2, τ₀.1} := by
            intro w hw
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
            rcases hw.1 with rfl | rfl | rfl
            · exact Or.inr rfl
            · exfalso; rw [← hp1] at hw; exact hnp (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact hw.2)
            · exact Or.inl rfl
          have hp_seg : p ∈ segment ℝ τ₀.2.2 τ₀.1 := by
            rw [← convexHull_pair]; exact convexHull_mono hSub hp_inter
          rcases hp_seg with ⟨α, β, _, _, hαβ, hEq⟩
          have hEq' : (0 : ℝ) • τ₀.1 + (1 : ℝ) • τ₀.2.1 + (0 : ℝ) • τ₀.2.2 =
              β • τ₀.1 + (0 : ℝ) • τ₀.2.1 + α • τ₀.2.2 := by
            simp only [one_smul, zero_smul, add_zero, zero_add]
            rw [← hp1, ← hEq, add_comm]
          have h10 := (hBaryUniq hNC₀ 0 1 0 β 0 α hEq' (by norm_num) (by linarith)).2.1
          norm_num at h10
        · have hSub : ({τ₀.1, τ₀.2.1, τ₀.2.2} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2} ⊆ {τ₀.1, τ₀.2.1} := by
            intro w hw
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
            rcases hw.1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exfalso; rw [← hp2] at hw; exact hnp (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact hw.2)
          have hp_seg : p ∈ segment ℝ τ₀.1 τ₀.2.1 := by
            rw [← convexHull_pair]; exact convexHull_mono hSub hp_inter
          rcases hp_seg with ⟨α, β, _, _, hαβ, hEq⟩
          have hEq' : (0 : ℝ) • τ₀.1 + (0 : ℝ) • τ₀.2.1 + (1 : ℝ) • τ₀.2.2 =
              α • τ₀.1 + β • τ₀.2.1 + (0 : ℝ) • τ₀.2.2 := by
            simp only [one_smul, zero_smul, add_zero, zero_add]
            rw [← hp2, hEq]
          have h10 := (hBaryUniq hNC₀ 0 0 1 α β 0 hEq' (by norm_num) (by linarith)).2.2
          norm_num at h10
      · exact fun hp_mem => subset_convexHull ℝ _ hp_mem

    obtain ⟨us, hus_nd, hp_nus, hBranch⟩ := hFans p hp_vert
    rcases hBranch with ⟨hm3, hPerm⟩ | ⟨hm2, hPerm⟩
    · 
      refine ⟨us, hm3, hus_nd, hp_nus, ?_⟩
      let L := us.length
      let u : ℕ → R3 := fun k => us.getD (k % L) 0
      have hL_pos : 0 < L := by omega
      have hu_eq : ∀ k : ℕ, u k = us[k % L]'(Nat.mod_lt k hL_pos) :=
        fun k => List.getD_eq_getElem us 0 (Nat.mod_lt k hL_pos)
      have hu_lt : ∀ {k : ℕ} (hk : k < us.length), u k = us[k]'hk := by
        intro k hk
        rw [hu_eq k]
        congr 1
        exact Nat.mod_eq_of_lt hk
      have hu_inj : ∀ {a b : ℕ}, u a = u b → a % L = b % L := by
        intro a b hab_eq
        rw [hu_eq a, hu_eq b] at hab_eq
        exact (hus_nd.getElem_inj_iff).mp hab_eq
      have hFwdCyc : ∀ i (hi : i < L),
          ∃ τ ∈ S, τ = (p, u i, u (i + 1)) ∨ τ = (u i, u (i + 1), p) ∨ τ = (u (i + 1), p, u i) := by
        intro i hi
        have hArrow : (u i, u (i + 1)) ∈ annLinkArrows S p := by
          rw [hPerm.mem_iff, List.mem_map]
          exact ⟨⟨i, hi⟩, List.mem_finRange _, Prod.ext (hu_lt hi).symm (hu_eq (i + 1)).symm⟩
        exact (hLinkIff p (u i) (u (i + 1))).mp hArrow
      have hBwdCyc : ∀ τ ∈ S, p ∈ annTriSet τ →
          ∃ i < L, τ = (p, u i, u (i + 1)) ∨ τ = (u i, u (i + 1), p) ∨ τ = (u (i + 1), p, u i) := by
        intro τ hτ hp_τ
        have hp_mem : p ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) := (hVertInc τ hτ).mp hp_τ
        have hEx : ∃ x y : R3, τ = (p, x, y) ∨ τ = (x, y, p) ∨ τ = (y, p, x) := by
          rcases hp_mem with h0 | h1 | h2
          · exact ⟨τ.2.1, τ.2.2, Or.inl (by rcases τ with ⟨a0, a1, a2⟩; dsimp only at h0 ⊢; rw [← h0])⟩
          · exact ⟨τ.2.2, τ.1, Or.inr (Or.inr (by rcases τ with ⟨a0, a1, a2⟩; dsimp only at h1 ⊢; rw [← h1]))⟩
          · rw [Set.mem_singleton_iff] at h2
            exact ⟨τ.1, τ.2.1, Or.inr (Or.inl (by rcases τ with ⟨a0, a1, a2⟩; dsimp only at h2 ⊢; rw [← h2]))⟩
        obtain ⟨x, y, hτ_cyc⟩ := hEx
        have hxy : (x, y) ∈ annLinkArrows S p := (hLinkIff p x y).mpr ⟨τ, hτ, hτ_cyc⟩
        rw [hPerm.mem_iff, List.mem_map] at hxy
        obtain ⟨⟨i, hi⟩, _, hxy_eq⟩ := hxy
        rw [Prod.mk.injEq] at hxy_eq
        refine ⟨i, hi, ?_⟩
        have hx_eq : x = u i := ((hu_lt hi).trans hxy_eq.1).symm
        have hy_eq : y = u (i + 1) := ((hu_eq (i + 1)).trans hxy_eq.2).symm
        rw [← hx_eq, ← hy_eq]
        exact hτ_cyc

      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        obtain ⟨τ_i, hτ_i, hcyc_i⟩ := hFwdCyc i hi
        rw [← (hCyc3 p (u i) (u (i + 1)) τ_i hcyc_i).1]
        exact hNonColl τ_i hτ_i
      · intro i hi
        let i' := (i + 1) % L
        have hi' : i' < L := Nat.mod_lt _ hL_pos
        have hu_i' : u i' = u (i + 1) := by dsimp only [u, i']; rw [Nat.mod_mod]
        have hu_i'1 : u (i' + 1) = u (i + 2) := by dsimp only [u, i']; rw [Nat.mod_add_mod]
        obtain ⟨τ₁, hτ₁, hcyc₁⟩ := hFwdCyc i hi
        obtain ⟨τ₂, hτ₂, hcyc₂⟩ := hFwdCyc i' hi'
        rw [hu_i', hu_i'1] at hcyc₂
        obtain ⟨hS₁, hT₁, _, _⟩ := hCyc3 p (u i) (u (i + 1)) τ₁ hcyc₁
        obtain ⟨hS₂, hT₂, _, _⟩ := hCyc3 p (u (i + 1)) (u (i + 2)) τ₂ hcyc₂
        rw [← hT₁, ← hT₂, hConform τ₁ hτ₁ τ₂ hτ₂, hS₁, hS₂]
        have hui_np : u i ≠ p := by
          intro hEq; apply hp_nus; rw [← hEq, hu_eq]; exact List.getElem_mem _
        have hui_n1 : u i ≠ u (i + 1) := by
          intro hEq
          have hmod := hu_inj hEq
          rw [Nat.mod_eq_of_lt hi] at hmod
          by_cases hlt : i + 1 < L
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · have heq : i + 1 = L := by omega
            rw [heq, Nat.mod_self] at hmod; omega
        have hui_n2 : u i ≠ u (i + 2) := by
          intro hEq
          have hmod := hu_inj hEq
          rw [Nat.mod_eq_of_lt hi] at hmod
          by_cases hlt : i + 2 < L
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · have hsub : (i + 2) % L = i + 2 - L := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hmod; omega
        have hInterSet : ({p, u i, u (i + 1)} : Set R3) ∩ {p, u (i + 1), u (i + 2)} = {p, u (i + 1)} := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hR⟩
            · exact Or.inl rfl
            · rcases hR with h | h | h
              · exact False.elim (hui_np h)
              · exact False.elim (hui_n1 h)
              · exact False.elim (hui_n2 h)
            · exact Or.inr rfl
          · rintro (rfl | rfl) <;> simp
        rw [hInterSet, convexHull_pair]
      · intro i hi j hj hij hi1j hj1i
        obtain ⟨τ₁, hτ₁, hcyc₁⟩ := hFwdCyc i hi
        obtain ⟨τ₂, hτ₂, hcyc₂⟩ := hFwdCyc j hj
        obtain ⟨hS₁, hT₁, _, _⟩ := hCyc3 p (u i) (u (i + 1)) τ₁ hcyc₁
        obtain ⟨hS₂, hT₂, _, _⟩ := hCyc3 p (u j) (u (j + 1)) τ₂ hcyc₂
        rw [← hT₁, ← hT₂, hConform τ₁ hτ₁ τ₂ hτ₂, hS₁, hS₂]
        have hu_np : ∀ k : ℕ, u k ≠ p := by
          intro k hEq; apply hp_nus; rw [← hEq, hu_eq]; exact List.getElem_mem _
        have hui_uj : u i ≠ u j := by
          intro hEq
          have hmod := hu_inj hEq
          rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
          exact hij hmod
        have hui_uj1 : u i ≠ u (j + 1) := by
          intro hEq
          have hmod := hu_inj hEq
          rw [Nat.mod_eq_of_lt hi] at hmod
          exact hj1i hmod.symm
        have hui1_uj : u (i + 1) ≠ u j := by
          intro hEq
          have hmod := hu_inj hEq
          rw [Nat.mod_eq_of_lt hj] at hmod
          exact hi1j hmod
        have hui1_uj1 : u (i + 1) ≠ u (j + 1) := by
          intro hEq
          have hmod := hu_inj hEq
          by_cases h1 : i + 1 < L <;> by_cases h2 : j + 1 < L
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
          · have he2 : j + 1 = L := by omega
            rw [Nat.mod_eq_of_lt h1, he2, Nat.mod_self] at hmod; omega
          · have he1 : i + 1 = L := by omega
            rw [he1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
          · omega
        have hInterSet : ({p, u i, u (i + 1)} : Set R3) ∩ {p, u j, u (j + 1)} = {p} := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hR⟩
            · rfl
            · rcases hR with h | h | h
              · exact False.elim (hu_np i h)
              · exact False.elim (hui_uj h)
              · exact False.elim (hui_uj1 h)
            · rcases hR with h | h | h
              · exact False.elim (hu_np (i + 1) h)
              · exact False.elim (hui1_uj h)
              · exact False.elim (hui1_uj1 h)
          · rintro rfl; simp
        rw [hInterSet, convexHull_singleton]
      · ext y
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨τ, hτ, hp_τ, hy_τ⟩
          obtain ⟨i, hi, hcyc⟩ := hBwdCyc τ hτ hp_τ
          rw [(hCyc3 p (u i) (u (i + 1)) τ hcyc).2.1] at hy_τ
          exact ⟨i, hi, hy_τ⟩
        · rintro ⟨i, hi, hy_i⟩
          obtain ⟨τ_i, hτ_i, hcyc_i⟩ := hFwdCyc i hi
          obtain ⟨hS_i, hT_i, _, _⟩ := hCyc3 p (u i) (u (i + 1)) τ_i hcyc_i
          refine ⟨τ_i, hτ_i, ?_, ?_⟩
          · rw [hT_i]; exact subset_convexHull ℝ _ (Set.mem_insert p _)
          · rwa [hT_i]
      · intro i hi
        obtain ⟨τ_i, hτ_i, hcyc_i⟩ := hFwdCyc i hi
        obtain ⟨_, hT_i, hR_i, hN_i⟩ := hCyc3 p (u i) (u (i + 1)) τ_i hcyc_i
        refine ⟨τ_i, hτ_i, 1, ?_, zero_lt_one, le_of_eq hR_i.symm, ?_⟩
        · rw [hT_i]; exact subset_convexHull ℝ _ (Set.mem_insert p _)
        · rw [one_smul, hN_i]
      · intro τ hτ hp_τ
        obtain ⟨i, hi, hcyc⟩ := hBwdCyc τ hτ hp_τ
        obtain ⟨_, _, hR_i, hN_i⟩ := hCyc3 p (u i) (u (i + 1)) τ hcyc
        refine ⟨i, hi, 1, zero_lt_one, le_of_eq hR_i.symm, ?_⟩
        rw [one_smul, hN_i]
    · 
      exfalso
      have h0_sub : 0 < us.length - 1 := by omega
      have hArrow0 : (us[0]'(by omega), us[1]'(by omega)) ∈ annLinkArrows S p := by
        rw [hPerm.mem_iff, List.mem_map]
        exact ⟨⟨0, h0_sub⟩, List.mem_finRange _, rfl⟩
      obtain ⟨t₀, ht₀, hcyc₀⟩ := (hLinkIff p (us[0]'(by omega)) (us[1]'(by omega))).mp hArrow0
      have hDir_out : (p, us[0]'(by omega)) ∈ annDirEdges S := by
        rw [hDirEdgesIff]
        refine ⟨t₀, ht₀, ?_⟩
        rcases hcyc₀ with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      have hDir_in : (us[0]'(by omega), p) ∈ annDirEdges S :=
        hNotBdryEdge hDir_out (left_mem_segment ℝ p _)
      obtain ⟨t₁, ht₁, he₁⟩ := (hDirEdgesIff _).mp hDir_in
      have hInArrow : ∃ w : R3, (w, us[0]'(by omega)) ∈ annLinkArrows S p := by
        rcases he₁ with h1 | h2 | h3
        · rw [Prod.mk.injEq] at h1
          refine ⟨t₁.2.2, (hLinkIff p t₁.2.2 (us[0]'(by omega))).mpr ⟨t₁, ht₁, Or.inr (Or.inr ?_)⟩⟩
          rcases t₁ with ⟨a0, a1, a2⟩; dsimp only at h1 ⊢; rw [← h1.1, ← h1.2]
        · rw [Prod.mk.injEq] at h2
          refine ⟨t₁.1, (hLinkIff p t₁.1 (us[0]'(by omega))).mpr ⟨t₁, ht₁, Or.inr (Or.inl ?_)⟩⟩
          rcases t₁ with ⟨a0, a1, a2⟩; dsimp only at h2 ⊢; rw [← h2.1, ← h2.2]
        · rw [Prod.mk.injEq] at h3
          refine ⟨t₁.2.1, (hLinkIff p t₁.2.1 (us[0]'(by omega))).mpr ⟨t₁, ht₁, Or.inl ?_⟩⟩
          rcases t₁ with ⟨a0, a1, a2⟩; dsimp only at h3 ⊢; rw [← h3.1, ← h3.2]
      obtain ⟨w, hw_arr⟩ := hInArrow
      rw [hPerm.mem_iff, List.mem_map] at hw_arr
      obtain ⟨j, _, hj_eq⟩ := hw_arr
      rw [Prod.mk.injEq] at hj_eq
      have hj0 : j.val + 1 = 0 := (hus_nd.getElem_inj_iff).mp hj_eq.2
      omega
  · 
    obtain ⟨τ₁, hτ₁, hp_τ₁⟩ := hp_in
    by_cases hp_rel₁ : p ∈ csus_tsl_triRelInt τ₁
    · 
      let a := τ₁.1
      let b := τ₁.2.1
      let d := τ₁.2.2
      have hτ₁_eq : τ₁ = (a, b, d) := rfl
      have hNC₁ : ¬ Collinear ℝ ({a, b, d} : Set R3) := hNonColl τ₁ hτ₁
      obtain ⟨hab, hbd, hda⟩ := hNonCollDistinct hNC₁

      have hUniqInc : ∀ τ ∈ S, p ∈ annTriSet τ ↔ τ = τ₁ := by
        intro τ hτ
        constructor
        · intro hp_τ
          have hp_inter : p ∈ convexHull ℝ (({a, b, d} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2}) := by
            rw [← hConform τ₁ hτ₁ τ hτ]
            exact ⟨hp_τ₁, hp_τ⟩
          have ha_in : a ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
            by_contra hn
            have hSub : ({a, b, d} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2} ⊆ {b, d} := by
              intro w hw
              rcases hw.1 with rfl | hrest
              · exact False.elim (hn hw.2)
              · exact hrest
            have hp_seg : p ∈ segment ℝ b d := by
              rw [← convexHull_pair]; exact convexHull_mono hSub hp_inter
            exact hp_rel₁.2.2.1 hp_seg
          have hb_in : b ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
            by_contra hn
            have hSub : ({a, b, d} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2} ⊆ {d, a} := by
              intro w hw
              simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
              rcases hw.1 with rfl | rfl | rfl
              · exact Or.inr rfl
              · exact False.elim (hn hw.2)
              · exact Or.inl rfl
            have hp_seg : p ∈ segment ℝ d a := by
              rw [← convexHull_pair]; exact convexHull_mono hSub hp_inter
            exact hp_rel₁.2.2.2 hp_seg
          have hd_in : d ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
            by_contra hn
            have hSub : ({a, b, d} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2} ⊆ {a, b} := by
              intro w hw
              simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
              rcases hw.1 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hn hw.2)
            have hp_seg : p ∈ segment ℝ a b := by
              rw [← convexHull_pair]; exact convexHull_mono hSub hp_inter
            exact hp_rel₁.2.1 hp_seg
          exact hNoPillow hτ hτ₁ (hSet3Eq hab hbd hda ha_in hb_in hd_in).symm
        · rintro rfl; exact hp_τ₁

      obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, hp_bary⟩ := (hRelIntBary hNC₁ p).mp hp_rel₁
      have hNC_bda : ¬ Collinear ℝ ({b, d, a} : Set R3) := by
        rw [(hCyc3 a b d (b, d, a) (Or.inr (Or.inl rfl))).1]; exact hNC₁
      have hNC_dab : ¬ Collinear ℝ ({d, a, b} : Set R3) := by
        rw [(hCyc3 a b d (d, a, b) (Or.inr (Or.inr rfl))).1]; exact hNC₁
      have hp_bda : p = α₁ • b + α₂ • d + α₀ • a := by rw [hp_bary]; abel
      have hp_dab : p = α₂ • d + α₀ • a + α₁ • b := by rw [hp_bary]; abel

      obtain ⟨hNorm0, hNC_sub0, hRel0, hSpoke0, hRat0⟩ :=
        hStellarOne hNC₁ hα₀ hα₁ hα₂ hα_sum hp_bary
      obtain ⟨hNorm1, hNC_sub1, hRel1, hSpoke1, hRat1⟩ :=
        hStellarOne hNC_bda hα₁ hα₂ hα₀ (by linarith) hp_bda
      obtain ⟨hNorm2, hNC_sub2, hRel2, hSpoke2, hRat2⟩ :=
        hStellarOne hNC_dab hα₂ hα₀ hα₁ (by linarith) hp_dab

      obtain ⟨_, _, hRelEq_bda, hNormEq_bda⟩ := hCyc3 a b d (b, d, a) (Or.inr (Or.inl rfl))
      obtain ⟨_, _, hRelEq_dab, hNormEq_dab⟩ := hCyc3 a b d (d, a, b) (Or.inr (Or.inr rfl))
      rw [hRelEq_bda] at hRel1
      rw [hNormEq_bda] at hNorm1
      rw [hRelEq_dab] at hRel2
      rw [hNormEq_dab] at hNorm2

      let U : List R3 := [a, b, d]
      refine ⟨U, by simp [U], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hab, hda.symm⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact hbd
      · simp only [U, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨?_, ?_, ?_⟩
        · intro hpa; exact hp_rel₁.2.1 (by rw [hpa]; exact left_mem_segment ℝ a b)
        · intro hpb; exact hp_rel₁.2.2.1 (by rw [hpb]; exact left_mem_segment ℝ b d)
        · intro hpd; exact hp_rel₁.2.2.2 (by rw [hpd]; exact left_mem_segment ℝ d a)
      · intro i hi
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [U] at hi; omega
        rcases hi3 with rfl | rfl | rfl
        · simpa [U, List.getD] using hNC_sub0
        · simpa [U, List.getD] using hNC_sub1
        · simpa [U, List.getD] using hNC_sub2
      · intro i hi
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [U] at hi; omega
        rcases hi3 with rfl | rfl | rfl
        · simpa [U, List.getD] using hSpoke0
        · simpa [U, List.getD] using hSpoke1
        · simpa [U, List.getD] using hSpoke2
      · intro i hi j hj hij hi1j hj1i
        simp only [U, List.length_cons, List.length_nil] at hi hj hi1j hj1i
        omega
      · ext y
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨τ, hτ, hp_τ, hy_τ⟩
          have hEq := (hUniqInc τ hτ).mp hp_τ
          rw [hEq, hτ₁_eq] at hy_τ
          obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, rfl⟩ := (hTriSetBary a b d y).mp hy_τ
          by_cases hc0 : w₂ / α₂ ≤ w₀ / α₀ ∧ w₂ / α₂ ≤ w₁ / α₁
          · refine ⟨0, by simp [U], ?_⟩
            simpa [U, List.getD] using hRat0 hw₀ hw₁ hw₂ hw_sum hc0.1 hc0.2
          · by_cases hc1 : w₀ / α₀ ≤ w₁ / α₁ ∧ w₀ / α₀ ≤ w₂ / α₂
            · refine ⟨1, by simp [U], ?_⟩
              have heq_w : w₀ • a + w₁ • b + w₂ • d = w₁ • b + w₂ • d + w₀ • a := by abel
              rw [heq_w]
              simpa [U, List.getD] using hRat1 hw₁ hw₂ hw₀ (by linarith) hc1.1 hc1.2
            · refine ⟨2, by simp [U], ?_⟩
              have hc2_0 : w₁ / α₁ ≤ w₀ / α₀ := by
                by_contra hgt
                have hlt1 : w₀ / α₀ < w₁ / α₁ := not_le.mp hgt
                by_cases h02 : w₀ / α₀ ≤ w₂ / α₂
                · exact hc1 ⟨le_of_lt hlt1, h02⟩
                · exact hc0 ⟨le_of_lt (not_le.mp h02), le_of_lt (lt_trans (not_le.mp h02) hlt1)⟩
              have hc2_2 : w₁ / α₁ ≤ w₂ / α₂ := by
                by_contra hgt
                exact hc0 ⟨le_trans (le_of_lt (not_le.mp hgt)) hc2_0, le_of_lt (not_le.mp hgt)⟩
              have heq_w : w₀ • a + w₁ • b + w₂ • d = w₂ • d + w₀ • a + w₁ • b := by abel
              rw [heq_w]
              simpa [U, List.getD] using hRat2 hw₂ hw₀ hw₁ (by linarith) hc2_2 hc2_0
        · rintro ⟨i, hi, hy_i⟩
          refine ⟨τ₁, hτ₁, hp_τ₁, ?_⟩
          rw [hτ₁_eq]
          have hp_in_abd : p ∈ annTriSet (a, b, d) := hp_τ₁
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [U] at hi; omega
          rcases hi3 with rfl | rfl | rfl
          · change y ∈ annTriSet (p, a, b) at hy_i
            refine convexHull_min ?_ (convex_convexHull ℝ _) hy_i
            intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with rfl | rfl | rfl
            · exact hp_in_abd
            · exact subset_convexHull ℝ _ (by simp)
            · exact subset_convexHull ℝ _ (by simp)
          · change y ∈ annTriSet (p, b, d) at hy_i
            refine convexHull_min ?_ (convex_convexHull ℝ _) hy_i
            intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with rfl | rfl | rfl
            · exact hp_in_abd
            · exact subset_convexHull ℝ _ (by simp)
            · exact subset_convexHull ℝ _ (by simp)
          · have hu2 : U.getD (2 % U.length) 0 = d := by simp [U, List.getD]
            have hu3 : U.getD ((2 + 1) % U.length) 0 = a := by simp [U, List.getD]
            rw [hu2, hu3] at hy_i
            refine convexHull_min ?_ (convex_convexHull ℝ _) hy_i
            intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
            rcases hw with rfl | rfl | rfl
            · exact hp_in_abd
            · exact subset_convexHull ℝ _ (by simp)
            · exact subset_convexHull ℝ _ (by simp)
      · intro i hi
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [U] at hi; omega
        rcases hi3 with rfl | rfl | rfl
        · exact ⟨τ₁, hτ₁, α₂, hp_τ₁, hα₂, by simpa [U, List.getD] using hRel0,
            by simpa [U, List.getD] using hNorm0⟩
        · exact ⟨τ₁, hτ₁, α₀, hp_τ₁, hα₀, by simpa [U, List.getD] using hRel1,
            by simpa [U, List.getD] using hNorm1⟩
        · exact ⟨τ₁, hτ₁, α₁, hp_τ₁, hα₁, by simpa [U, List.getD] using hRel2,
            by simpa [U, List.getD] using hNorm2⟩
      · intro τ hτ hp_τ
        have hEq := (hUniqInc τ hτ).mp hp_τ
        subst hEq
        exact ⟨0, by simp [U], α₂, hα₂, by simpa [U, List.getD] using hRel0,
          by simpa [U, List.getD] using hNorm0⟩
    · 
      have hp_edges : p ∈ segment ℝ τ₁.1 τ₁.2.1 ∨ p ∈ segment ℝ τ₁.2.1 τ₁.2.2 ∨ p ∈ segment ℝ τ₁.2.2 τ₁.1 := by
        by_contra hnone
        exact hp_rel₁ ⟨hp_τ₁, fun h => hnone (Or.inl h),
          fun h => hnone (Or.inr (Or.inl h)),
          fun h => hnone (Or.inr (Or.inr h))⟩
      have hNorm₁ : ∃ a b d₁ : R3,
          (τ₁ = (a, b, d₁) ∨ τ₁ = (b, d₁, a) ∨ τ₁ = (d₁, a, b)) ∧ p ∈ segment ℝ a b := by
        rcases hp_edges with h01 | h12 | h20
        · exact ⟨τ₁.1, τ₁.2.1, τ₁.2.2, Or.inl rfl, h01⟩
        · exact ⟨τ₁.2.1, τ₁.2.2, τ₁.1, Or.inr (Or.inr rfl), h12⟩
        · exact ⟨τ₁.2.2, τ₁.1, τ₁.2.1, Or.inr (Or.inl rfl), h20⟩
      obtain ⟨a, b, d₁, hcyc₁, hp_seg_ab⟩ := hNorm₁
      obtain ⟨hSet₁, hTri₁, hRel₁, hNorm_τ₁⟩ := hCyc3 a b d₁ τ₁ hcyc₁
      have hNC₁ : ¬ Collinear ℝ ({a, b, d₁} : Set R3) := by
        rw [← hSet₁]; exact hNonColl τ₁ hτ₁
      obtain ⟨hab, hbd₁, hd₁a⟩ := hNonCollDistinct hNC₁

      have ha_vert : a ∈ annSurfVerts S := by
        rw [hSurfVertIff]
        refine ⟨τ₁, hτ₁, ?_⟩
        rcases hcyc₁ with rfl | rfl | rfl <;> simp
      have hb_vert : b ∈ annSurfVerts S := by
        rw [hSurfVertIff]
        refine ⟨τ₁, hτ₁, ?_⟩
        rcases hcyc₁ with rfl | rfl | rfl <;> simp
      have hp_ne_a : p ≠ a := fun h => hp_vert (h ▸ ha_vert)
      have hp_ne_b : p ≠ b := fun h => hp_vert (h ▸ hb_vert)

      obtain ⟨α_ab, θ, hα_nn, hθ_nn, hαθ_sum, hp_ab_eq⟩ := id hp_seg_ab
      have hθ_pos : 0 < θ := by
        refine lt_of_le_of_ne hθ_nn ?_
        intro h0
        subst h0
        have hα1 : α_ab = 1 := by linarith
        rw [hα1, one_smul, zero_smul, add_zero] at hp_ab_eq
        exact hp_ne_a hp_ab_eq.symm
      have hθ_lt1 : θ < 1 := by
        have hα_pos : 0 < α_ab := by
          refine lt_of_le_of_ne hα_nn ?_
          intro h0
          subst h0
          have hθ1 : θ = 1 := by linarith
          rw [hθ1, zero_smul, zero_add, one_smul] at hp_ab_eq
          exact hp_ne_b hp_ab_eq.symm
        linarith
      have h1θ_pos : 0 < 1 - θ := by linarith
      have h1θ_lt1 : 1 - θ < 1 := by linarith
      have hp_eq1 : p = (1 - θ) • a + θ • b := by
        have hα_eq : α_ab = 1 - θ := by linarith
        rw [← hα_eq]
        exact hp_ab_eq.symm
      have hp_eq2 : p = (1 - (1 - θ)) • b + (1 - θ) • a := by
        rw [hp_eq1]
        ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

      have hab_dir : (a, b) ∈ annDirEdges S := by
        rw [hDirEdgesIff]
        refine ⟨τ₁, hτ₁, ?_⟩
        rcases hcyc₁ with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      have hba_dir : (b, a) ∈ annDirEdges S := hNotBdryEdge hab_dir hp_seg_ab
      obtain ⟨τ₂, hτ₂, he₂⟩ := (hDirEdgesIff (b, a)).mp hba_dir
      have hNorm₂ : ∃ d₂ : R3, τ₂ = (b, a, d₂) ∨ τ₂ = (a, d₂, b) ∨ τ₂ = (d₂, b, a) := by
        rcases he₂ with h0 | h1 | h2
        · rw [Prod.mk.injEq] at h0
          exact ⟨τ₂.2.2, Or.inl (by rcases τ₂ with ⟨u0, u1, u2⟩; dsimp only at h0 ⊢; rw [← h0.1, ← h0.2])⟩
        · rw [Prod.mk.injEq] at h1
          exact ⟨τ₂.1, Or.inr (Or.inr (by rcases τ₂ with ⟨u0, u1, u2⟩; dsimp only at h1 ⊢; rw [← h1.1, ← h1.2]))⟩
        · rw [Prod.mk.injEq] at h2
          exact ⟨τ₂.2.1, Or.inr (Or.inl (by rcases τ₂ with ⟨u0, u1, u2⟩; dsimp only at h2 ⊢; rw [← h2.1, ← h2.2]))⟩
      obtain ⟨d₂, hcyc₂⟩ := hNorm₂
      obtain ⟨hSet₂, hTri₂, hRel₂, hNorm_τ₂⟩ := hCyc3 b a d₂ τ₂ hcyc₂
      have hNC₂ : ¬ Collinear ℝ ({b, a, d₂} : Set R3) := by
        rw [← hSet₂]; exact hNonColl τ₂ hτ₂
      obtain ⟨_, had₂, hd₂b⟩ := hNonCollDistinct hNC₂

      have hτ₁_ne_τ₂ : τ₁ ≠ τ₂ := by
        intro hEq
        rw [← hEq] at he₂
        rcases hcyc₁ with rfl | rfl | rfl <;>
          simp only [Prod.mk.injEq] at he₂ <;>
          rcases he₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hab h1.symm
        · exact hd₁a h2.symm
        · exact hbd₁ h1
        · exact hd₁a h2.symm
        · exact hbd₁ h1
        · exact hab h1.symm
        · exact hbd₁ h1
        · exact hab h1.symm
        · exact hd₁a h2.symm

      have hd₁_ne_d₂ : d₁ ≠ d₂ := by
        intro hEq
        subst hEq
        apply hτ₁_ne_τ₂
        apply hNoPillow hτ₁ hτ₂
        rw [hSet₁, hSet₂]
        ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor <;> (rintro (rfl | rfl | rfl) <;> simp)

      have hHingeInter : annTriSet (a, b, d₁) ∩ annTriSet (b, a, d₂) = segment ℝ a b := by
        rw [← hTri₁, ← hTri₂, hConform τ₁ hτ₁ τ₂ hτ₂, hSet₁, hSet₂]
        have hSetInter : ({a, b, d₁} : Set R3) ∩ {b, a, d₂} = {a, b} := by
          ext w
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hR⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · rcases hR with h | h | h
              · exact False.elim (hbd₁ h.symm)
              · exact False.elim (hd₁a h)
              · exact False.elim (hd₁_ne_d₂ h)
          · rintro (rfl | rfl) <;> simp
        rw [hSetInter, convexHull_pair]

      have hp_τ₂ : p ∈ annTriSet τ₂ := by
        rw [hTri₂]
        have hseg_ba : p ∈ segment ℝ b a := by rwa [segment_symm]
        rw [← convexHull_pair] at hseg_ba
        exact convexHull_mono (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> simp) hseg_ba

      have hEdgeInc : ∀ τ ∈ S, p ∈ annTriSet τ ↔ τ = τ₁ ∨ τ = τ₂ := by
        intro τ hτ
        constructor
        · intro hp_τ
          have hp_inter : p ∈ convexHull ℝ (({a, b, d₁} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2}) := by
            rw [← hSet₁, ← hConform τ₁ hτ₁ τ hτ]
            exact ⟨hp_τ₁, hp_τ⟩
          have ha_in : a ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
            by_contra hn
            have hSub : ({a, b, d₁} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2} ⊆ {b, d₁} := by
              intro w hw
              rcases hw.1 with rfl | hrest
              · exact False.elim (hn hw.2)
              · exact hrest
            have hp_seg : p ∈ segment ℝ b d₁ := by
              rw [← convexHull_pair]; exact convexHull_mono hSub hp_inter
            rcases hp_seg with ⟨α, β, _, _, hαβ, hEq⟩
            have hEq' : (1 - θ) • a + θ • b + (0 : ℝ) • d₁ = (0 : ℝ) • a + α • b + β • d₁ := by
              simp only [zero_smul, add_zero, zero_add]
              rw [← hp_eq1, hEq]
            have h0 := (hBaryUniq hNC₁ (1 - θ) θ 0 0 α β hEq' (by ring) (by linarith)).1
            linarith
          have hb_in : b ∈ ({τ.1, τ.2.1, τ.2.2} : Set R3) := by
            by_contra hn
            have hSub : ({a, b, d₁} : Set R3) ∩ {τ.1, τ.2.1, τ.2.2} ⊆ {a, d₁} := by
              intro w hw
              simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
              rcases hw.1 with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact False.elim (hn hw.2)
              · exact Or.inr rfl
            have hp_seg : p ∈ segment ℝ a d₁ := by
              rw [← convexHull_pair]; exact convexHull_mono hSub hp_inter
            rcases hp_seg with ⟨α, β, _, _, hαβ, hEq⟩
            have hEq' : (1 - θ) • a + θ • b + (0 : ℝ) • d₁ = α • a + (0 : ℝ) • b + β • d₁ := by
              rw [zero_smul, add_zero, zero_smul, add_zero, ← hp_eq1, hEq]
            have h0 := (hBaryUniq hNC₁ (1 - θ) θ 0 α 0 β hEq' (by ring) (by linarith)).2.1
            linarith
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_in hb_in
          have hDirCases :
              ((a, b) = (τ.1, τ.2.1) ∨ (a, b) = (τ.2.1, τ.2.2) ∨ (a, b) = (τ.2.2, τ.1)) ∨
              ((b, a) = (τ.1, τ.2.1) ∨ (b, a) = (τ.2.1, τ.2.2) ∨ (b, a) = (τ.2.2, τ.1)) := by
            rcases ha_in with ha | ha | ha <;> rcases hb_in with hb | hb | hb
            · exact False.elim (hab (ha.trans hb.symm))
            · exact Or.inl (Or.inl (Prod.ext ha hb))
            · exact Or.inr (Or.inr (Or.inr (Prod.ext hb ha)))
            · exact Or.inr (Or.inl (Prod.ext hb ha))
            · exact False.elim (hab (ha.trans hb.symm))
            · exact Or.inl (Or.inr (Or.inl (Prod.ext ha hb)))
            · exact Or.inl (Or.inr (Or.inr (Prod.ext ha hb)))
            · exact Or.inr (Or.inr (Or.inl (Prod.ext hb ha)))
            · exact False.elim (hab (ha.trans hb.symm))
          have he₁_ab : (a, b) = (τ₁.1, τ₁.2.1) ∨ (a, b) = (τ₁.2.1, τ₁.2.2) ∨ (a, b) = (τ₁.2.2, τ₁.1) := by
            rcases hcyc₁ with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
          rcases hDirCases with hab_τ | hba_τ
          · exact Or.inl (hTriUniq hτ hτ₁ hab_τ he₁_ab)
          · exact Or.inr (hTriUniq hτ hτ₂ hba_τ he₂)
        · rintro (rfl | rfl)
          · exact hp_τ₁
          · exact hp_τ₂

      obtain ⟨hNorm0, hNorm1, hNC_0, hNC_1, hRel_0, hRel_1, hUnion1, hSpoke01, hBase0, hBase1⟩ :=
        hEdgeSplit hNC₁ hθ_pos hθ_lt1 hp_eq1
      obtain ⟨hNorm2_raw, hNorm3_raw, hNC_2, hNC_3, hRel_2, hRel_3, hUnion2, hSpoke23, hBase2, hBase3⟩ :=
        hEdgeSplit hNC₂ h1θ_pos h1θ_lt1 hp_eq2

      have hNorm2 : csus_tsl_triNormal σ_ori (p, a, d₂) = θ • csus_tsl_triNormal σ_ori τ₂ := by
        have hsub : 1 - (1 - θ) = θ := by ring
        rw [hsub] at hNorm2_raw
        rw [hNorm2_raw, hNorm_τ₂]
      have hNorm3 : csus_tsl_triNormal σ_ori (p, d₂, b) = (1 - θ) • csus_tsl_triNormal σ_ori τ₂ := by
        rw [hNorm3_raw, hNorm_τ₂]
      rw [← hNorm_τ₁] at hNorm0 hNorm1
      rw [← hRel₁] at hRel_0 hRel_1
      rw [← hRel₂] at hRel_2 hRel_3

      have hSegPaPb : segment ℝ p a ∩ segment ℝ p b = {p} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨α₀, α₁, hα₀, hα₁, hα_s, hy_pa⟩, ⟨β₀, β₁, hβ₀, hβ₁, hβ_s, hy_pb⟩⟩
          have hEq_base :
              (α₀ * (1 - θ) + α₁) • a + (α₀ * θ) • b + (0 : ℝ) • d₁ =
              (β₀ * (1 - θ)) • a + (β₀ * θ + β₁) • b + (0 : ℝ) • d₁ := by
            have h1 : y = (α₀ * (1 - θ) + α₁) • a + (α₀ * θ) • b + (0 : ℝ) • d₁ := by
              rw [zero_smul, add_zero, ← hy_pa, hp_eq1]
              ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            have h2 : y = (β₀ * (1 - θ)) • a + (β₀ * θ + β₁) • b + (0 : ℝ) • d₁ := by
              rw [zero_smul, add_zero, ← hy_pb, hp_eq1]
              ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            exact h1.symm.trans h2
          obtain ⟨hc0, hc1, _⟩ := hBaryUniq hNC₁
            (α₀ * (1 - θ) + α₁) (α₀ * θ) 0
            (β₀ * (1 - θ)) (β₀ * θ + β₁) 0
            hEq_base (by linarith) (by linarith)
          have hα₁_0 : α₁ = 0 := by nlinarith
          have hα₀_1 : α₀ = 1 := by linarith
          rw [← hy_pa, hα₀_1, hα₁_0, one_smul, zero_smul, add_zero]
        · intro hy
          rw [hy]
          exact ⟨left_mem_segment ℝ p a, left_mem_segment ℝ p b⟩

      let U : List R3 := [b, d₁, a, d₂]
      have hu1_4 : U.getD (1 % U.length) 0 = d₁ := by simp [U, List.getD]
      have hu2_4 : U.getD ((1 + 1) % U.length) 0 = a := by simp [U, List.getD]
      have hu3_4 : U.getD (3 % U.length) 0 = d₂ := by simp [U, List.getD]
      have hu4_4 : U.getD ((3 + 1) % U.length) 0 = b := by simp [U, List.getD]
      have hu5_4 : U.getD ((3 + 2) % U.length) 0 = d₁ := by simp [U, List.getD]
      refine ⟨U, by simp [U], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hbd₁, hab.symm, hd₂b.symm⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hd₁a, hd₁_ne_d₂⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact had₂
      · simp only [U, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨hp_ne_b, ?_, hp_ne_a, ?_⟩
        · intro hpd₁
          have hEq' : (1 - θ) • a + θ • b + (0 : ℝ) • d₁ =
              (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • d₁ := by
            simp only [zero_smul, add_zero, zero_add, one_smul]
            rw [← hp_eq1, hpd₁]
          have h01 := (hBaryUniq hNC₁ (1 - θ) θ 0 0 0 1 hEq' (by ring) (by norm_num)).2.2
          norm_num at h01
        · intro hpd₂
          have hEq' : θ • b + (1 - θ) • a + (0 : ℝ) • d₂ =
              (0 : ℝ) • b + (0 : ℝ) • a + (1 : ℝ) • d₂ := by
            simp only [zero_smul, add_zero, zero_add, one_smul]
            rw [add_comm (θ • b), ← hp_eq1, hpd₂]
          have h01 := (hBaryUniq hNC₂ θ (1 - θ) 0 0 0 1 hEq' (by ring) (by norm_num)).2.2
          norm_num at h01
      · intro i hi
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [U] at hi; omega
        rcases hi4 with rfl | rfl | rfl | rfl
        · simpa [U, List.getD] using hNC_0
        · simpa [U, List.getD] using hNC_1
        · simpa [U, List.getD] using hNC_2
        · simpa [U, List.getD] using hNC_3
      · intro i hi
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [U] at hi; omega
        rcases hi4 with rfl | rfl | rfl | rfl
        · simpa [U, List.getD] using hSpoke01
        · change annTriSet (p, d₁, a) ∩ annTriSet (p, a, d₂) = segment ℝ p a
          ext y
          simp only [Set.mem_inter_iff]
          constructor
          · rintro ⟨hy1, hy2⟩
            have hy_ab : y ∈ segment ℝ a b := by
              rw [← hHingeInter]
              exact ⟨by rw [hUnion1]; exact Or.inr hy1, by rw [hUnion2]; exact Or.inl hy2⟩
            have hm : y ∈ annTriSet (p, d₁, a) ∩ segment ℝ a b := ⟨hy1, hy_ab⟩
            rwa [hBase1] at hm
          · intro hy_seg
            rw [← convexHull_pair] at hy_seg
            exact ⟨convexHull_mono (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> simp) hy_seg,
              convexHull_mono (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> simp) hy_seg⟩
        · simpa [U, List.getD] using hSpoke23
        · change annTriSet (p, U.getD (3 % U.length) 0, U.getD ((3 + 1) % U.length) 0) ∩
              annTriSet (p, U.getD ((3 + 1) % U.length) 0, U.getD ((3 + 2) % U.length) 0) =
              segment ℝ p (U.getD ((3 + 1) % U.length) 0)
          rw [hu3_4, hu4_4, hu5_4]
          ext y
          simp only [Set.mem_inter_iff]
          constructor
          · rintro ⟨hy3, hy0⟩
            have hy_ab : y ∈ segment ℝ a b := by
              rw [← hHingeInter]
              exact ⟨by rw [hUnion1]; exact Or.inl hy0, by rw [hUnion2]; exact Or.inr hy3⟩
            have hm : y ∈ annTriSet (p, b, d₁) ∩ segment ℝ a b := ⟨hy0, hy_ab⟩
            rwa [hBase0] at hm
          · intro hy_seg
            rw [← convexHull_pair] at hy_seg
            exact ⟨convexHull_mono (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> simp) hy_seg,
              convexHull_mono (by intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl <;> simp) hy_seg⟩
      · intro i hi j hj hij hi1j hj1i
        have hPairs : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
          simp only [U, List.length_cons, List.length_nil] at hi hj hi1j hj1i
          omega
        have h02 : annTriSet (p, b, d₁) ∩ annTriSet (p, a, d₂) = {p} := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hy0, hy2⟩
            have hy_ab : y ∈ segment ℝ a b := by
              rw [← hHingeInter]
              exact ⟨by rw [hUnion1]; exact Or.inl hy0, by rw [hUnion2]; exact Or.inl hy2⟩
            have hy_ba : y ∈ segment ℝ b a := by rwa [segment_symm]
            have hy_pb : y ∈ segment ℝ p b := by rw [← hBase0]; exact ⟨hy0, hy_ab⟩
            have hy_pa : y ∈ segment ℝ p a := by rw [← hBase2]; exact ⟨hy2, hy_ba⟩
            have hm : y ∈ segment ℝ p a ∩ segment ℝ p b := ⟨hy_pa, hy_pb⟩
            rwa [hSegPaPb, Set.mem_singleton_iff] at hm
          · intro hy
            rw [hy]
            exact ⟨subset_convexHull ℝ _ (Set.mem_insert p _),
              subset_convexHull ℝ _ (Set.mem_insert p _)⟩
        have h13 : annTriSet (p, d₁, a) ∩ annTriSet (p, d₂, b) = {p} := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hy1, hy3⟩
            have hy_ab : y ∈ segment ℝ a b := by
              rw [← hHingeInter]
              exact ⟨by rw [hUnion1]; exact Or.inr hy1, by rw [hUnion2]; exact Or.inr hy3⟩
            have hy_ba : y ∈ segment ℝ b a := by rwa [segment_symm]
            have hy_pa : y ∈ segment ℝ p a := by rw [← hBase1]; exact ⟨hy1, hy_ab⟩
            have hy_pb : y ∈ segment ℝ p b := by rw [← hBase3]; exact ⟨hy3, hy_ba⟩
            have hm : y ∈ segment ℝ p a ∩ segment ℝ p b := ⟨hy_pa, hy_pb⟩
            rwa [hSegPaPb, Set.mem_singleton_iff] at hm
          · intro hy
            rw [hy]
            exact ⟨subset_convexHull ℝ _ (Set.mem_insert p _),
              subset_convexHull ℝ _ (Set.mem_insert p _)⟩
        rcases hPairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [U, List.getD] using h02
        · change annTriSet (p, a, d₂) ∩ annTriSet (p, b, d₁) = {p}
          rw [Set.inter_comm]; exact h02
        · simpa [U, List.getD] using h13
        · change annTriSet (p, U.getD (3 % U.length) 0, U.getD ((3 + 1) % U.length) 0) ∩
              annTriSet (p, U.getD (1 % U.length) 0, U.getD ((1 + 1) % U.length) 0) = {p}
          rw [hu3_4, hu4_4, hu1_4, hu2_4, Set.inter_comm]
          exact h13
      · ext y
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨τ, hτ, hp_τ, hy_τ⟩
          rcases (hEdgeInc τ hτ).mp hp_τ with rfl | rfl
          · rw [hTri₁, hUnion1] at hy_τ
            rcases hy_τ with hy0 | hy1
            · exact ⟨0, by simp [U], by simpa [U, List.getD] using hy0⟩
            · exact ⟨1, by simp [U], by simpa [U, List.getD] using hy1⟩
          · rw [hTri₂, hUnion2] at hy_τ
            rcases hy_τ with hy2 | hy3
            · exact ⟨2, by simp [U], by simpa [U, List.getD] using hy2⟩
            · exact ⟨3, by simp [U], by simpa [U, List.getD] using hy3⟩
        · rintro ⟨i, hi, hy_i⟩
          have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [U] at hi; omega
          rcases hi4 with rfl | rfl | rfl | rfl
          · change y ∈ annTriSet (p, b, d₁) at hy_i
            exact ⟨τ₁, hτ₁, hp_τ₁, by rw [hTri₁, hUnion1]; exact Or.inl hy_i⟩
          · change y ∈ annTriSet (p, d₁, a) at hy_i
            exact ⟨τ₁, hτ₁, hp_τ₁, by rw [hTri₁, hUnion1]; exact Or.inr hy_i⟩
          · change y ∈ annTriSet (p, a, d₂) at hy_i
            exact ⟨τ₂, hτ₂, hp_τ₂, by rw [hTri₂, hUnion2]; exact Or.inl hy_i⟩
          · rw [hu3_4, hu4_4] at hy_i
            exact ⟨τ₂, hτ₂, hp_τ₂, by rw [hTri₂, hUnion2]; exact Or.inr hy_i⟩
      · intro i hi
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [U] at hi; omega
        rcases hi4 with rfl | rfl | rfl | rfl
        · exact ⟨τ₁, hτ₁, 1 - θ, hp_τ₁, h1θ_pos, by simpa [U, List.getD] using hRel_0,
            by simpa [U, List.getD] using hNorm0⟩
        · exact ⟨τ₁, hτ₁, θ, hp_τ₁, hθ_pos, by simpa [U, List.getD] using hRel_1,
            by simpa [U, List.getD] using hNorm1⟩
        · exact ⟨τ₂, hτ₂, θ, hp_τ₂, hθ_pos, by simpa [U, List.getD] using hRel_2,
            by simpa [U, List.getD] using hNorm2⟩
        · exact ⟨τ₂, hτ₂, 1 - θ, hp_τ₂, h1θ_pos, by simpa [U, List.getD] using hRel_3,
            by simpa [U, List.getD] using hNorm3⟩
      · intro τ hτ hp_τ
        rcases (hEdgeInc τ hτ).mp hp_τ with rfl | rfl
        · exact ⟨0, by simp [U], 1 - θ, h1θ_pos, by simpa [U, List.getD] using hRel_0,
            by simpa [U, List.getD] using hNorm0⟩
        · exact ⟨2, by simp [U], θ, hθ_pos, by simpa [U, List.getD] using hRel_2,
            by simpa [U, List.getD] using hNorm2⟩


theorem csus_tsl_conical_star_octant_link_loop : ∀ (p : R3) (U : List R3) (O_amb : Set R3) (S_nonInc : List AnnTri3),
      3 ≤ U.length →
      U.Nodup →
      p ∉ U →
      (let u := fun k : ℕ => U.getD (k % U.length) 0
       (∀ i < U.length, ¬ Collinear ℝ ({p, u i, u (i + 1)} : Set R3)) ∧
       (∀ i < U.length, annTriSet (p, u i, u (i + 1)) ∩ annTriSet (p, u (i + 1), u (i + 2)) =
         segment ℝ p (u (i + 1))) ∧
       (∀ i < U.length, ∀ j < U.length, i ≠ j → (i + 1) % U.length ≠ j → (j + 1) % U.length ≠ i →
         annTriSet (p, u i, u (i + 1)) ∩ annTriSet (p, u j, u (j + 1)) = {p})) →
      IsOpen O_amb →
      p ∈ O_amb →
      (∀ τ ∈ S_nonInc, p ∉ annTriSet τ) →
      ∃ (ρ : ℝ) (V_γ : List R3),
        0 < ρ ∧
        {y : R3 | y - p ∈ closedCube3 ρ} ⊆ O_amb ∧
        (∀ τ ∈ S_nonInc, Disjoint {y : R3 | y - p ∈ closedCube3 ρ} (annTriSet τ)) ∧
        SegmentSimple V_γ ∧
        plEdgeUnion V_γ ⊆ plCubeBdry 1 ∧
        ({y : R3 | y - p ∈ closedCube3 ρ} ∩
          {y : R3 | ∃ i < U.length,
            y ∈ annTriSet (p, U.getD (i % U.length) 0, U.getD ((i + 1) % U.length) 0)} =
          {y : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, y = p + (s * ρ) • q}) :=
by
  intro p U O_amb S_nonInc hL3 _hNodupU _hp_not_U hFan hOpen_O hp_O hNonInc
  rcases hFan with ⟨hFanCol_raw, hFanAdj_raw, hFanDisj_raw⟩
  let L : ℕ := U.length
  have hL_pos : 0 < L := by omega
  let u : ℕ → R3 := fun k => U.getD (k % L) 0
  have hFanCol : ∀ i < L, ¬ Collinear ℝ ({p, u i, u (i + 1)} : Set R3) := hFanCol_raw
  have hFanAdj : ∀ i < L,
      annTriSet (p, u i, u (i + 1)) ∩ annTriSet (p, u (i + 1), u (i + 2)) =
        segment ℝ p (u (i + 1)) := hFanAdj_raw
  have hFanDisj : ∀ i < L, ∀ j < L, i ≠ j → (i + 1) % L ≠ j → (j + 1) % L ≠ i →
      annTriSet (p, u i, u (i + 1)) ∩ annTriSet (p, u j, u (j + 1)) = {p} := hFanDisj_raw

  
  have hgetD_eq : ∀ (k : ℕ) (hk : k < L), U.getD k 0 = U[k]'hk := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  have hu_lt : ∀ (k : ℕ) (hk : k < L), u k = U[k]'hk := by
    intro k hk
    dsimp only [u]
    rw [Nat.mod_eq_of_lt hk]
    exact hgetD_eq k hk
  have hu_mod : ∀ k : ℕ, u k = U[k % L]'(Nat.mod_lt k hL_pos) := by
    intro k
    dsimp only [u]
    exact hgetD_eq (k % L) (Nat.mod_lt k hL_pos)

  have hTriNe : ∀ {A B : R3}, ¬ Collinear ℝ ({p, A, B} : Set R3) → A ≠ B := by
    intro A B hNC hEq
    apply hNC
    subst hEq
    have hSet : ({p, A, A} : Set R3) = {p, A} := by ext x; simp
    rw [hSet]
    exact collinear_pair ℝ p A

  have hNotApexLine : ∀ {A B : R3} (r : ℝ),
      ¬ Collinear ℝ ({p, A, B} : Set R3) → p - A ≠ r • (B - A) := by
    intro A B r hNC hRel
    apply hNC
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨A, B - A, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | hxB
    · exact ⟨r, by simp only [vadd_eq_add]; rw [← hRel, sub_add_cancel]⟩
    · exact ⟨0, by simp⟩
    · rw [Set.mem_singleton_iff] at hxB
      subst hxB
      exact ⟨1, by simp⟩

  have hApexNotSeg : ∀ {A B : R3},
      ¬ Collinear ℝ ({p, A, B} : Set R3) → p ∉ segment ℝ A B := by
    rintro A B hNC ⟨a, b, _, _, hab, hEq⟩
    apply hNotApexLine b hNC
    calc p - A = (a • A + b • B) - (a + b) • A := by rw [hEq, hab, one_smul]
      _ = b • (B - A) := by rw [add_smul, smul_sub]; abel

  have hSpokeR : ∀ {A B : R3},
      ¬ Collinear ℝ ({p, A, B} : Set R3) →
      segment ℝ A B ∩ segment ℝ p B ⊆ {B} := by
    rintro A B hNC z ⟨⟨a, b, _, _, hab, hzAB⟩, ⟨c, d, _, _, hcd, hzpB⟩⟩
    rw [Set.mem_singleton_iff]
    by_cases hc : c = 0
    · have hd : d = 1 := by linarith
      rw [← hzpB, hc, hd, zero_smul, one_smul, zero_add]
    · exfalso
      have hNC' : ¬ Collinear ℝ ({p, B, A} : Set R3) := by
        have hSet : ({p, B, A} : Set R3) = {p, A, B} := by ext x; simp; tauto
        rwa [hSet]
      apply hNotApexLine (c⁻¹ * a) hNC'
      have hz1 : z - B = a • (A - B) := by
        calc z - B = (a • A + b • B) - (a + b) • B := by rw [hzAB, hab, one_smul]
          _ = a • (A - B) := by rw [add_smul, smul_sub]; abel
      have hz2 : c • (p - B) = z - B := by
        calc c • (p - B) = (c • p + d • B) - (c + d) • B := by rw [add_smul, smul_sub]; abel
          _ = z - B := by rw [hzpB, hcd, one_smul]
      calc p - B = c⁻¹ • (c • (p - B)) := by rw [inv_smul_smul₀ hc]
        _ = c⁻¹ • (a • (A - B)) := by rw [hz2, hz1]
        _ = (c⁻¹ * a) • (A - B) := by rw [smul_smul]

  have hSpokeL : ∀ {A B : R3},
      ¬ Collinear ℝ ({p, A, B} : Set R3) →
      segment ℝ A B ∩ segment ℝ p A ⊆ {A} := by
    intro A B hNC
    have hNC' : ¬ Collinear ℝ ({p, B, A} : Set R3) := by
      have hSet : ({p, B, A} : Set R3) = {p, A, B} := by ext x; simp; tauto
      rwa [hSet]
    rw [segment_symm ℝ A B]
    exact hSpokeR hNC'

  have hRaySingle : ∀ {A B w₁ w₂ : R3} {t : ℝ},
      ¬ Collinear ℝ ({p, A, B} : Set R3) →
      w₁ ∈ segment ℝ A B →
      w₂ ∈ segment ℝ A B →
      w₂ - p = t • (w₁ - p) →
      w₂ = w₁ := by
    rintro A B w₁ w₂ t hNC ⟨a₁, b₁, _, _, hab₁, hw₁⟩ ⟨a₂, b₂, _, _, hab₂, hw₂⟩ hRel
    by_cases ht : t = 1
    · rw [ht, one_smul] at hRel
      exact sub_left_inj.mp hRel
    · exfalso
      have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
      have hw₁A : w₁ - A = b₁ • (B - A) := by
        calc w₁ - A = (a₁ • A + b₁ • B) - (a₁ + b₁) • A := by rw [hw₁, hab₁, one_smul]
          _ = b₁ • (B - A) := by rw [add_smul, smul_sub]; abel
      have hw₂A : w₂ - A = b₂ • (B - A) := by
        calc w₂ - A = (a₂ • A + b₂ • B) - (a₂ + b₂) • A := by rw [hw₂, hab₂, one_smul]
          _ = b₂ • (B - A) := by rw [add_smul, smul_sub]; abel
      have hLin : (1 - t) • (p - A) = (b₂ - t * b₁) • (B - A) := by
        calc (1 - t) • (p - A)
            = (w₂ - A) - t • (w₁ - A) - ((w₂ - p) - t • (w₁ - p)) := by
              rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
              abel
          _ = b₂ • (B - A) - t • (b₁ • (B - A)) - 0 := by rw [hw₁A, hw₂A, hRel, sub_self]
          _ = (b₂ - t * b₁) • (B - A) := by rw [sub_zero, smul_smul, sub_smul]
      apply hNotApexLine ((1 - t)⁻¹ * (b₂ - t * b₁)) hNC
      calc p - A = (1 - t)⁻¹ • ((1 - t) • (p - A)) := by rw [inv_smul_smul₀ h1t]
        _ = (1 - t)⁻¹ • ((b₂ - t * b₁) • (B - A)) := by rw [hLin]
        _ = ((1 - t)⁻¹ * (b₂ - t * b₁)) • (B - A) := by rw [smul_smul]

  have hp_not_rim : p ∉ plEdgeUnion U := by
    rw [plEdgeUnion, Set.mem_iUnion]
    rintro ⟨i, hp_seg⟩
    rw [← hu_lt i.val i.isLt, ← hu_mod (i.val + 1)] at hp_seg
    exact hApexNotSeg (hFanCol i.val i.isLt) hp_seg

  have hSegSubTri : ∀ i < L, segment ℝ (u i) (u (i + 1)) ⊆ annTriSet (p, u i, u (i + 1)) := by
    intro i _
    exact segment_subset_convexHull (by simp) (by simp)

  have hSimpU : SegmentSimple U := by
    refine ⟨hL3, ?_, ?_, ?_⟩
    · intro i
      rw [← hu_lt i.val i.isLt, ← hu_mod (i.val + 1)]
      exact hTriNe (hFanCol i.val i.isLt)
    · intro i z hz
      rw [← hu_lt i.val i.isLt, ← hu_mod (i.val + 1), ← hu_mod (i.val + 2)] at hz
      rw [← hu_mod (i.val + 1)]
      have hz_tri : z ∈ annTriSet (p, u i.val, u (i.val + 1)) ∩
          annTriSet (p, u (i.val + 1), u (i.val + 2)) :=
        ⟨hSegSubTri i.val i.isLt hz.1,
         segment_subset_convexHull (by simp) (by simp) hz.2⟩
      rw [hFanAdj i.val i.isLt] at hz_tri
      exact hSpokeR (hFanCol i.val i.isLt) ⟨hz.1, hz_tri⟩
    · intro i j hij hij1 hj1i
      rw [Set.disjoint_left]
      intro z hzi hzj
      rw [← hu_lt i.val i.isLt, ← hu_mod (i.val + 1)] at hzi
      rw [← hu_lt j.val j.isLt, ← hu_mod (j.val + 1)] at hzj
      have hz_inter : z ∈ annTriSet (p, u i.val, u (i.val + 1)) ∩
          annTriSet (p, u j.val, u (j.val + 1)) :=
        ⟨hSegSubTri i.val i.isLt hzi, hSegSubTri j.val j.isLt hzj⟩
      rw [hFanDisj i.val i.isLt j.val j.isLt hij hij1 hj1i, Set.mem_singleton_iff] at hz_inter
      subst hz_inter
      exact hApexNotSeg (hFanCol i.val i.isLt) hzi

  have hStar_join :
      {y : R3 | ∃ i < L, y ∈ annTriSet (p, u i, u (i + 1))} =
      {y : R3 | ∃ z ∈ plEdgeUnion U, y ∈ segment ℝ p z} := by
    ext y
    simp only [Set.mem_ofPred_eq, plEdgeUnion, Set.mem_iUnion, annTriSet]
    constructor
    · rintro ⟨i, hi, hy⟩
      rw [← convexJoin_singleton_segment p (u i) (u (i + 1)), mem_convexJoin] at hy
      rcases hy with ⟨x, hx, z, hz, hyz⟩
      rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨z, ⟨⟨i, hi⟩, ?_⟩, hyz⟩
      rwa [← hu_lt i hi, ← hu_mod (i + 1)]
    · rintro ⟨z, ⟨i, hz⟩, hyz⟩
      refine ⟨i.val, i.isLt, ?_⟩
      rw [← convexJoin_singleton_segment p (u i.val) (u (i.val + 1)), mem_convexJoin]
      refine ⟨p, Set.mem_singleton p, z, ?_, hyz⟩
      rwa [hu_lt i.val i.isLt, hu_mod (i.val + 1)]

  let lam : R3 → ℝ := fun z => max (|z 0 - p 0|) (max (|z 1 - p 1|) (|z 2 - p 2|))
  let π_1 : R3 → R3 := fun z => (lam z)⁻¹ • (z - p)

  have hCoord_le_lam : ∀ (z : R3) (j : Fin 3), |z j - p j| ≤ lam z := by
    intro z j
    dsimp only [lam]
    fin_cases j
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)

  have hLam_pos_of_ne : ∀ {z : R3}, z ≠ p → 0 < lam z := by
    intro z hne
    have hnonneg : 0 ≤ lam z := le_trans (abs_nonneg _) (hCoord_le_lam z 0)
    rcases lt_or_eq_of_le hnonneg with hpos | hzero
    · exact hpos
    · exfalso
      apply hne
      ext j
      have hj : |z j - p j| ≤ 0 := by linarith [hCoord_le_lam z j]
      have hj0 : z j - p j = 0 := abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))
      linarith

  have hLam_pos_rim : ∀ {z : R3}, z ∈ plEdgeUnion U → 0 < lam z := by
    intro z hz
    exact hLam_pos_of_ne (fun hEq => hp_not_rim (hEq ▸ hz))

  have hRayGlobal : ∀ {w₁ w₂ : R3} {t : ℝ},
      w₁ ∈ plEdgeUnion U → w₂ ∈ plEdgeUnion U →
      0 ≤ t → t ≤ 1 → w₂ = (1 - t) • p + t • w₁ → w₂ = w₁ := by
    intro w₁ w₂ t hw₁ hw₂ ht0 ht1 hw₂_eq
    have hw₂_rel : w₂ - p = t • (w₁ - p) := by
      rw [hw₂_eq, sub_smul, one_smul, smul_sub]
      abel
    rw [plEdgeUnion, Set.mem_iUnion] at hw₁ hw₂
    rcases hw₁ with ⟨i, hw₁_seg⟩
    rcases hw₂ with ⟨j, hw₂_seg⟩
    rw [← hu_lt i.val i.isLt, ← hu_mod (i.val + 1)] at hw₁_seg
    rw [← hu_lt j.val j.isLt, ← hu_mod (j.val + 1)] at hw₂_seg
    have hp_tri_i : p ∈ annTriSet (p, u i.val, u (i.val + 1)) :=
      subset_convexHull ℝ _ (by simp)
    have hw₁_tri_i : w₁ ∈ annTriSet (p, u i.val, u (i.val + 1)) :=
      hSegSubTri i.val i.isLt hw₁_seg
    have hw₂_tri_i : w₂ ∈ annTriSet (p, u i.val, u (i.val + 1)) := by
      rw [hw₂_eq]
      exact (convex_convexHull ℝ _) hp_tri_i hw₁_tri_i (by linarith) ht0 (by ring)
    have hw₂_tri_j : w₂ ∈ annTriSet (p, u j.val, u (j.val + 1)) :=
      hSegSubTri j.val j.isLt hw₂_seg
    by_cases hij : i.val = j.val
    · rw [← hij] at hw₂_seg
      exact hRaySingle (hFanCol i.val i.isLt) hw₁_seg hw₂_seg hw₂_rel
    · by_cases hij1 : (i.val + 1) % L = j.val
      · have huj : u j.val = u (i.val + 1) := by
          dsimp only [u]
          rw [← hij1, Nat.mod_mod]
        have huj1 : u (j.val + 1) = u (i.val + 2) := by
          dsimp only [u]
          rw [← hij1, Nat.mod_add_mod]
        have hw₂_inter : w₂ ∈ annTriSet (p, u i.val, u (i.val + 1)) ∩
            annTriSet (p, u (i.val + 1), u (i.val + 2)) :=
          ⟨hw₂_tri_i, by rwa [huj, huj1] at hw₂_tri_j⟩
        rw [hFanAdj i.val i.isLt, ← huj] at hw₂_inter
        have hw₂_pin : w₂ = u j.val :=
          Set.mem_singleton_iff.mp (hSpokeL (hFanCol j.val j.isLt) ⟨hw₂_seg, hw₂_inter⟩)
        have hw₂_seg_i : w₂ ∈ segment ℝ (u i.val) (u (i.val + 1)) := by
          rw [hw₂_pin, huj]
          exact right_mem_segment ℝ _ _
        exact hRaySingle (hFanCol i.val i.isLt) hw₁_seg hw₂_seg_i hw₂_rel
      · by_cases hj1i : (j.val + 1) % L = i.val
        · have hui : u i.val = u (j.val + 1) := by
            dsimp only [u]
            rw [← hj1i, Nat.mod_mod]
          have hui1 : u (i.val + 1) = u (j.val + 2) := by
            dsimp only [u]
            rw [← hj1i, Nat.mod_add_mod]
          have hw₂_inter : w₂ ∈ annTriSet (p, u j.val, u (j.val + 1)) ∩
              annTriSet (p, u (j.val + 1), u (j.val + 2)) :=
            ⟨hw₂_tri_j, by rwa [hui, hui1] at hw₂_tri_i⟩
          rw [hFanAdj j.val j.isLt] at hw₂_inter
          have hw₂_pin : w₂ = u (j.val + 1) :=
            Set.mem_singleton_iff.mp (hSpokeR (hFanCol j.val j.isLt) ⟨hw₂_seg, hw₂_inter⟩)
          have hw₂_seg_i : w₂ ∈ segment ℝ (u i.val) (u (i.val + 1)) := by
            rw [hw₂_pin, ← hui]
            exact left_mem_segment ℝ _ _
          exact hRaySingle (hFanCol i.val i.isLt) hw₁_seg hw₂_seg_i hw₂_rel
        · exfalso
          have hw₂_inter : w₂ ∈ annTriSet (p, u i.val, u (i.val + 1)) ∩
              annTriSet (p, u j.val, u (j.val + 1)) := ⟨hw₂_tri_i, hw₂_tri_j⟩
          rw [hFanDisj i.val i.isLt j.val j.isLt hij hij1 hj1i, Set.mem_singleton_iff] at hw₂_inter
          subst hw₂_inter
          exact hApexNotSeg (hFanCol j.val j.isLt) hw₂_seg

  have hInj_le : ∀ {w₁ w₂ : R3}, w₁ ∈ plEdgeUnion U → w₂ ∈ plEdgeUnion U →
      lam w₂ ≤ lam w₁ → π_1 w₁ = π_1 w₂ → w₂ = w₁ := by
    intro w₁ w₂ hw₁ hw₂ hle hEq
    have hl₁ : 0 < lam w₁ := hLam_pos_rim hw₁
    have hl₂ : 0 < lam w₂ := hLam_pos_rim hw₂
    let t : ℝ := lam w₂ / lam w₁
    have ht0 : 0 ≤ t := div_nonneg (le_of_lt hl₂) (le_of_lt hl₁)
    have ht1 : t ≤ 1 := (div_le_one hl₁).mpr hle
    refine hRayGlobal hw₁ hw₂ ht0 ht1 ?_
    calc w₂ = p + (w₂ - p) := (add_sub_cancel p w₂).symm
      _ = p + lam w₂ • π_1 w₂ := by
          dsimp only [π_1]
          rw [smul_inv_smul₀ (ne_of_gt hl₂)]
      _ = p + lam w₂ • π_1 w₁ := by rw [hEq]
      _ = p + t • (w₁ - p) := by
          dsimp only [π_1, t]
          rw [div_eq_mul_inv, mul_smul]
      _ = (1 - t) • p + t • w₁ := by
          rw [sub_smul, one_smul, smul_sub]
          abel

  have hInj_π : Set.InjOn π_1 (plEdgeUnion U) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rcases le_total (lam w₂) (lam w₁) with hle | hle
    · exact (hInj_le hw₁ hw₂ hle hEq).symm
    · exact hInj_le hw₂ hw₁ hle hEq.symm

  
  let C_avoid : Set R3 := {y : R3 | ∃ τ ∈ S_nonInc, y ∈ annTriSet τ}
  have hClosed_avoid : IsClosed C_avoid := by
    have hAux : ∀ L_tri : List AnnTri3, IsClosed {y : R3 | ∃ τ ∈ L_tri, y ∈ annTriSet τ} := by
      intro L_tri
      induction L_tri with
      | nil =>
        have hEmp : {y : R3 | ∃ τ ∈ ([] : List AnnTri3), y ∈ annTriSet τ} = ∅ := by
          ext y; simp
        rw [hEmp]
        exact isClosed_empty
      | cons hd tl ih =>
        have hUn : {y : R3 | ∃ τ ∈ hd :: tl, y ∈ annTriSet τ} =
            annTriSet hd ∪ {y : R3 | ∃ τ ∈ tl, y ∈ annTriSet τ} := by
          ext y; simp [List.mem_cons]
        rw [hUn]
        have hFin : ({hd.1, hd.2.1, hd.2.2} : Set R3).Finite := by simp
        exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed.union ih
    exact hAux S_nonInc

  have hp_not_avoid : p ∉ C_avoid := by
    rintro ⟨τ, hτ, hpτ⟩
    exact hNonInc τ hτ hpτ

  obtain ⟨r_open, hr_open, hBall_open⟩ :=
    Metric.isOpen_iff.mp (hOpen_O.sdiff hClosed_avoid) p ⟨hp_O, hp_not_avoid⟩

  have hCompact_rim : IsCompact (plEdgeUnion U) := by
    refine isCompact_iUnion fun i => ?_
    rw [← convexHull_pair]
    exact Set.Finite.isCompact_convexHull ℝ (by simp)

  have hNonempty_rim : (plEdgeUnion U).Nonempty := by
    let i₀ : Fin L := ⟨0, hL_pos⟩
    refine ⟨U[0]'hL_pos, Set.mem_iUnion.mpr ⟨i₀, ?_⟩⟩
    exact left_mem_segment ℝ _ _

  have hCont_coord : ∀ j : Fin 3, Continuous (fun z : R3 => z j) :=
    fun j => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
  have hCont_lam : Continuous lam := by
    dsimp only [lam]
    exact ((hCont_coord 0).sub continuous_const).abs.max
      (((hCont_coord 1).sub continuous_const).abs.max
        ((hCont_coord 2).sub continuous_const).abs)

  obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
    hCompact_rim.exists_isMinOn hNonempty_rim hCont_lam.continuousOn
  have hz_min' : ∀ z ∈ plEdgeUnion U, lam z_min ≤ lam z := isMinOn_iff.mp hz_min
  let m_rim : ℝ := lam z_min
  have hm_rim_pos : 0 < m_rim := hLam_pos_rim hz_min_mem

  let ρ : ℝ := min (r_open / 4) (m_rim / 2)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_le_open : ρ ≤ r_open / 4 := min_le_left _ _
  have hClear : ∀ z ∈ plEdgeUnion U, 2 * ρ ≤ lam z := by
    intro z hz
    have h1 : 2 * ρ ≤ m_rim := by
      have h2 : ρ ≤ m_rim / 2 := min_le_right _ _
      linarith
    exact le_trans h1 (hz_min' z hz)

  have hCube_in_ball : ∀ {y : R3}, y - p ∈ closedCube3 ρ → y ∈ Metric.ball p r_open := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ∀ j : Fin 3, |(y - p) j| ^ 2 ≤ ρ ^ 2 := by
      intro j
      have hj : |(y - p) j| ≤ ρ := hy j
      have h0 : 0 ≤ |(y - p) j| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖y - p‖ ^ 2 = ∑ j : Fin 3, ‖(y - p).ofLp j‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y - p)
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖(y - p).ofLp 0‖ ^ 2 = |(y - p) 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖(y - p).ofLp 1‖ ^ 2 = |(y - p) 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖(y - p).ofLp 2‖ ^ 2 = |(y - p) 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnn : 0 ≤ ‖y - p‖ := norm_nonneg _
    have hlt2ρ : ‖y - p‖ < 2 * ρ := by nlinarith
    linarith

  have hCube_sub_Oamb : {y : R3 | y - p ∈ closedCube3 ρ} ⊆ O_amb :=
    fun _ hy => (hBall_open (hCube_in_ball hy)).1

  have hCube_disj : ∀ τ ∈ S_nonInc,
      Disjoint {y : R3 | y - p ∈ closedCube3 ρ} (annTriSet τ) := by
    intro τ hτ
    rw [Set.disjoint_left]
    intro y hy hyτ
    exact (hBall_open (hCube_in_ball hy)).2 ⟨τ, hτ, hyτ⟩

  
  let e_vec : Fin 3 → R3 := fun j => EuclideanSpace.single j (1 : ℝ)
  let octPlane : Fin 3 → Fin 3 → ℝ → ℝ → R3 × ℝ := fun m j σ τ =>
    let w := τ • e_vec j - σ • e_vec m
    (w, inner ℝ w p)
  let octPlanes : List (R3 × ℝ) :=
    (List.finRange 3).flatMap (fun m =>
      (List.finRange 3).flatMap (fun j =>
        ([1, -1] : List ℝ).flatMap (fun σ =>
          ([1, -1] : List ℝ).map (fun τ => octPlane m j σ τ))))

  have hOctPlane_mem : ∀ (m j : Fin 3) (σ τ : ℝ),
      (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → octPlane m j σ τ ∈ octPlanes := by
    intro m j σ τ hσ hτ
    dsimp only [octPlanes]
    rw [List.mem_flatMap]
    refine ⟨m, List.mem_finRange m, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨σ, by simp [hσ], ?_⟩
    rw [List.mem_map]
    exact ⟨τ, by simp [hτ], rfl⟩

  have hOctPlane_le : ∀ (m j : Fin 3) (σ τ : ℝ) (z : R3),
      inner ℝ (octPlane m j σ τ).1 z ≤ (octPlane m j σ τ).2 ↔
        τ * (z j - p j) ≤ σ * (z m - p m) := by
    intro m j σ τ z
    dsimp only [octPlane, e_vec]
    simp only [inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_trivial, one_mul]
    constructor <;> intro h <;> linarith

  let subPt : R3 → R3 → ℕ → R3 := fun X Y r =>
    let u_r := (((cutParamFinset octPlanes X Y).sort (· ≤ ·)) ++ [1]).getD r 0
    (1 - u_r) • X + u_r • Y

  have hSubdivEdge : ∀ (X Y : R3), X ≠ Y →
      let E := subdivEdge octPlanes X Y
      let d := E.length
      let P := subPt X Y
      1 ≤ d ∧
      P 0 = X ∧
      P d = Y ∧
      (∀ (r : ℕ) (hr : r < d), E[r]'hr = P r) ∧
      (∀ r < d, P r ≠ P (r + 1)) ∧
      (∀ r < d, ∀ h ∈ octPlanes, ¬ strictSplitsSeg h (P r) (P (r + 1))) ∧
      (∀ r < d, segment ℝ (P r) (P (r + 1)) ⊆ segment ℝ X Y) ∧
      (∀ z ∈ segment ℝ X Y, ∃ r < d, z ∈ segment ℝ (P r) (P (r + 1))) ∧
      (∀ r < d, X ∈ segment ℝ (P r) (P (r + 1)) → r = 0) ∧
      (∀ r < d, Y ∈ segment ℝ (P r) (P (r + 1)) → r + 1 = d) ∧
      (∀ r₁ < d, ∀ r₂ < d, ∀ z : R3,
        z ∈ segment ℝ (P r₁) (P (r₁ + 1)) →
        z ∈ segment ℝ (P r₂) (P (r₂ + 1)) →
        r₁ = r₂ ∨ (r₁ + 1 = r₂ ∧ z = P r₂) ∨ (r₂ + 1 = r₁ ∧ z = P r₁)) := by
    intro X Y hXY
    let S : Finset ℝ := cutParamFinset octPlanes X Y
    let ts : List ℝ := S.sort (· ≤ ·)
    let ts_ext : List ℝ := ts ++ [1]
    let linePt : ℝ → R3 := fun t => (1 - t) • X + t • Y
    let E : List R3 := subdivEdge octPlanes X Y
    let d : ℕ := E.length
    have hd_ts : ts.length = d := by
      dsimp only [d, E, subdivEdge, ts, S]
      rw [List.length_map]
    have hts_ext_len : ts_ext.length = d + 1 := by
      dsimp only [ts_ext]
      rw [List.length_append, List.length_singleton, hd_ts]

    have hLineInj : Function.Injective linePt := by
      intro u₁ u₂ hEq
      have hSub : (u₁ - u₂) • (Y - X) = 0 := by
        have hId : (u₁ - u₂) • (Y - X) = linePt u₁ - linePt u₂ := by
          ext j
          dsimp only [linePt]
          simp
          ring
        rw [hId, sub_eq_zero.mpr hEq]
      rcases smul_eq_zero.mp hSub with hu | hYX
      · exact sub_eq_zero.mp hu
      · exact False.elim (hXY (sub_eq_zero.mp hYX).symm)

    have hLineCombo : ∀ α β a b : ℝ, α + β = 1 →
        α • linePt a + β • linePt b = linePt (α * a + β * b) := by
      intro α β a b hab
      have hα_eq : α = 1 - β := by linarith
      rw [hα_eq]
      ext j
      dsimp only [linePt]
      simp
      ring

    have hSegLine : ∀ {a b : ℝ}, a < b →
        segment ℝ (linePt a) (linePt b) = linePt '' Set.Icc a b := by
      intro a b hab
      ext z
      constructor
      · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
        refine ⟨α * a + β * b, ⟨?_, ?_⟩, (hLineCombo α β a b hαβ).symm⟩
        · calc a = (α + β) * a := by rw [hαβ, one_mul]
            _ = α * a + β * a := by ring
            _ ≤ α * a + β * b := add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_lt hab) hβ)
        · calc α * a + β * b
            ≤ α * b + β * b := add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hab) hα) le_rfl
            _ = (α + β) * b := by ring
            _ = b := by rw [hαβ, one_mul]
      · rintro ⟨u_val, ⟨hau, hub⟩, rfl⟩
        have hba : 0 < b - a := sub_pos.mpr hab
        let β : ℝ := (u_val - a) / (b - a)
        let α : ℝ := 1 - β
        have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hau) (le_of_lt hba)
        have hα : 0 ≤ α := by
          dsimp only [α, β]
          have hle1 : (u_val - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hub a)
          linarith
        have hComb_u : α * a + β * b = u_val := by
          dsimp only [α, β]
          have hmul : ((u_val - a) / (b - a)) * (b - a) = u_val - a :=
            div_mul_cancel₀ (u_val - a) (ne_of_gt hba)
          linear_combination hmul
        refine ⟨α, β, hα, hβ, sub_add_cancel 1 β, ?_⟩
        rw [hLineCombo α β a b (sub_add_cancel 1 β), hComb_u]

    have hSegXY : segment ℝ X Y = linePt '' Set.Icc 0 1 := by
      have h0 : linePt 0 = X := by dsimp only [linePt]; simp
      have h1 : linePt 1 = Y := by dsimp only [linePt]; simp
      rw [← h0, ← h1]
      exact hSegLine zero_lt_one

    have hS_bounds : ∀ t ∈ S, 0 ≤ t ∧ t < 1 := by
      intro t ht
      dsimp only [S, cutParamFinset] at ht
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at ht
      rcases ht with rfl | ⟨h, ⟨_, hSplit⟩, rfl⟩
      · exact ⟨le_rfl, zero_lt_one⟩
      · rcases hSplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨le_of_lt (div_pos (by linarith) (by linarith)),
            (div_lt_one (by linarith)).mpr (by linarith)⟩
        · have hEq : (h.2 - inner ℝ h.1 X) / (inner ℝ h.1 Y - inner ℝ h.1 X) =
              (inner ℝ h.1 X - h.2) / (inner ℝ h.1 X - inner ℝ h.1 Y) := by
            have hn : h.2 - inner ℝ h.1 X = -(inner ℝ h.1 X - h.2) := by ring
            have hd' : inner ℝ h.1 Y - inner ℝ h.1 X = -(inner ℝ h.1 X - inner ℝ h.1 Y) := by ring
            rw [hn, hd', neg_div_neg_eq]
          rw [hEq]
          exact ⟨le_of_lt (div_pos (by linarith) (by linarith)),
            (div_lt_one (by linarith)).mpr (by linarith)⟩

    have hPair_ts : ts.Pairwise (· < ·) := by
      have hle : ts.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
      have hne : ts.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp (S.sort_nodup (· ≤ ·))
      exact (List.pairwise_and_iff.mpr ⟨hle, hne⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)

    have hPair_ext : ts_ext.Pairwise (· < ·) := by
      dsimp only [ts_ext]
      rw [List.pairwise_append]
      refine ⟨hPair_ts, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact (hS_bounds a ((S.mem_sort (· ≤ ·)).mp ha)).2

    have hStrictMono_ext : ∀ (i j : ℕ) (hi : i < ts_ext.length) (hj : j < ts_ext.length),
        i < j → ts_ext[i]'hi < ts_ext[j]'hj := by
      intro i j hi hj hij
      exact (List.pairwise_iff_getElem.mp hPair_ext) i j hi hj hij

    have h0_mem_ts : (0 : ℝ) ∈ ts :=
      (S.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 0 _)
    obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := List.mem_iff_getElem.mp h0_mem_ts
    have hd_ge1 : 1 ≤ d := by omega

    have hts0 : ts[0]'(by omega) = 0 := by
      by_cases hk0 : k₀ = 0
      · subst hk0; exact hk₀_eq
      · exfalso
        have hpos_k : 0 < k₀ := Nat.pos_of_ne_zero hk0
        have hlt : ts_ext[0]'(by omega) < ts_ext[k₀]'(by omega) :=
          hStrictMono_ext 0 k₀ (by omega) (by omega) hpos_k
        have heq0 : ts_ext[0]'(by omega) = ts[0]'(by omega) :=
          List.getElem_append_left (by omega)
        have heqk : ts_ext[k₀]'(by omega) = ts[k₀]'hk₀_lt :=
          List.getElem_append_left hk₀_lt
        have h0_lt_ts : 0 < ts.length := by omega
        have h0_mem_S : ts[0]'h0_lt_ts ∈ S :=
          (S.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_lt_ts)
        have h0_nonneg : (0 : ℝ) ≤ ts[0]'h0_lt_ts := (hS_bounds _ h0_mem_S).1
        rw [heq0, heqk, hk₀_eq] at hlt
        linarith

    let tVal : ℕ → ℝ := fun r => ts_ext.getD r 0
    have htVal_eq : ∀ (r : ℕ) (hr : r < d + 1),
        tVal r = ts_ext[r]'(by rw [hts_ext_len]; exact hr) := by
      intro r hr
      dsimp only [tVal]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hts_ext_len]; exact hr)]
      rfl

    have htVal_mono : ∀ {i j : ℕ}, i < j → j ≤ d → tVal i < tVal j := by
      intro i j hij hjd
      rw [htVal_eq i (by omega), htVal_eq j (by omega)]
      exact hStrictMono_ext i j (by omega) (by omega) hij

    have htVal_le : ∀ {i j : ℕ}, i ≤ j → j ≤ d → tVal i ≤ tVal j := by
      intro i j hij hjd
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (htVal_mono hlt hjd)

    have htVal_0 : tVal 0 = 0 := by
      rw [htVal_eq 0 (by omega)]
      dsimp only [ts_ext]
      rw [List.getElem_append_left (by omega)]
      exact hts0

    have htVal_d : tVal d = 1 := by
      rw [htVal_eq d (by omega)]
      dsimp only [ts_ext]
      rw [List.getElem_append_right (by omega)]
      simp [hd_ts]

    have hP_eq : ∀ r : ℕ, subPt X Y r = linePt (tVal r) := fun _ => rfl

    have hP0 : subPt X Y 0 = X := by
      rw [hP_eq, htVal_0]
      dsimp only [linePt]
      simp

    have hPd : subPt X Y d = Y := by
      rw [hP_eq, htVal_d]
      dsimp only [linePt]
      simp

    have hE_get : ∀ (r : ℕ) (hr : r < d), E[r]'hr = subPt X Y r := by
      intro r hr
      have h1 : E[r]'hr = linePt (ts[r]'(by rw [hd_ts]; exact hr)) := List.getElem_map _
      rw [h1, hP_eq, htVal_eq r (by omega)]
      congr 1
      exact (List.getElem_append_left (by rw [hd_ts]; exact hr)).symm

    have hP_ne : ∀ r < d, subPt X Y r ≠ subPt X Y (r + 1) := by
      intro r hr hEq
      have htEq : tVal r = tVal (r + 1) := hLineInj hEq
      have hlt : tVal r < tVal (r + 1) := htVal_mono (Nat.lt_succ_self r) (by omega)
      linarith

    have hUnsplit : ∀ r < d, ∀ h ∈ octPlanes,
        ¬ strictSplitsSeg h (subPt X Y r) (subPt X Y (r + 1)) := by
      intro r hr h hh_mem hSplit_sub
      rw [hP_eq r, hP_eq (r + 1)] at hSplit_sub
      let a := tVal r
      let b := tVal (r + 1)
      have ha0 : 0 ≤ a := by rw [← htVal_0]; exact htVal_le (Nat.zero_le r) (by omega)
      have hab : a < b := htVal_mono (Nat.lt_succ_self r) (by omega)
      have hb1 : b ≤ 1 := by rw [← htVal_d]; exact htVal_le (by omega) le_rfl
      let ψ0 : ℝ := inner ℝ h.1 X - h.2
      let ψ1 : ℝ := inner ℝ h.1 Y - h.2
      have hψ_eval : ∀ t : ℝ, inner ℝ h.1 (linePt t) - h.2 = (1 - t) * ψ0 + t * ψ1 := by
        intro t
        dsimp only [linePt, ψ0, ψ1]
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        ring
      have hSplit_ψ :
          ((1 - a) * ψ0 + a * ψ1 < 0 ∧ 0 < (1 - b) * ψ0 + b * ψ1) ∨
          ((1 - b) * ψ0 + b * ψ1 < 0 ∧ 0 < (1 - a) * ψ0 + a * ψ1) := by
        rcases hSplit_sub with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          exact ⟨by linarith [hψ_eval a], by linarith [hψ_eval b]⟩
        · right
          exact ⟨by linarith [hψ_eval b], by linarith [hψ_eval a]⟩
      have hSplit_XY : strictSplitsSeg h X Y := by
        unfold strictSplitsSeg
        by_contra hNot
        have hSame : (0 ≤ ψ0 ∧ 0 ≤ ψ1) ∨ (ψ0 ≤ 0 ∧ ψ1 ≤ 0) := by
          dsimp only [ψ0, ψ1]
          rcases lt_trichotomy (inner ℝ h.1 X) h.2 with hxlt | hxeq | hxgt <;>
            rcases lt_trichotomy (inner ℝ h.1 Y) h.2 with hylt | hyeq | hygt
          · right; exact ⟨by linarith, by linarith⟩
          · right; exact ⟨by linarith, by linarith⟩
          · exact False.elim (hNot (Or.inl ⟨hxlt, hygt⟩))
          · right; exact ⟨by linarith, by linarith⟩
          · left; exact ⟨by linarith, by linarith⟩
          · left; exact ⟨by linarith, by linarith⟩
          · exact False.elim (hNot (Or.inr ⟨hylt, hxgt⟩))
          · left; exact ⟨by linarith, by linarith⟩
          · left; exact ⟨by linarith, by linarith⟩
        rcases hSame with ⟨h0p, h1p⟩ | ⟨h0n, h1n⟩ <;> rcases hSplit_ψ with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;>
          nlinarith
      have hΔ_ne : ψ1 - ψ0 ≠ 0 := by
        rcases hSplit_XY with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp only [ψ0, ψ1] <;> intro heq <;> linarith
      let t_star : ℝ := (h.2 - inner ℝ h.1 X) / (inner ℝ h.1 Y - inner ℝ h.1 X)
      have ht_star_mem : t_star ∈ S := by
        dsimp only [S, cutParamFinset]
        rw [Finset.mem_insert]
        right
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨h, List.mem_filter.mpr ⟨hh_mem, decide_eq_true hSplit_XY⟩, rfl⟩
      have ht_star_ts : t_star ∈ ts := (S.mem_sort (· ≤ ·)).mpr ht_star_mem
      obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp ht_star_ts
      have htVal_m : tVal m = t_star := by
        rw [htVal_eq m (by omega)]
        dsimp only [ts_ext]
        rw [List.getElem_append_left hm_lt]
        exact hm_eq
      have hFactor : ∀ t : ℝ, (1 - t) * ψ0 + t * ψ1 = (t - t_star) * (ψ1 - ψ0) := by
        intro t
        have ht_eq : t_star * (ψ1 - ψ0) = -ψ0 := by
          dsimp only [t_star, ψ0, ψ1]
          have hden : inner ℝ h.1 Y - inner ℝ h.1 X = (inner ℝ h.1 Y - h.2) - (inner ℝ h.1 X - h.2) := by ring
          rw [hden]
          have hmul := div_mul_cancel₀ (h.2 - inner ℝ h.1 X) hΔ_ne
          linarith
        calc (1 - t) * ψ0 + t * ψ1
            = t * (ψ1 - ψ0) - (-ψ0) := by ring
          _ = t * (ψ1 - ψ0) - t_star * (ψ1 - ψ0) := by rw [ht_eq]
          _ = (t - t_star) * (ψ1 - ψ0) := by ring
      rw [hFactor a, hFactor b] at hSplit_ψ
      have hBetween : a < t_star ∧ t_star < b := by
        rcases lt_trichotomy (ψ1 - ψ0) 0 with hneg | hzero | hpos
        · rcases hSplit_ψ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exfalso; nlinarith
          · exact ⟨by nlinarith, by nlinarith⟩
        · exact False.elim (hΔ_ne hzero)
        · rcases hSplit_ψ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by nlinarith, by nlinarith⟩
          · exfalso; nlinarith
      rw [← htVal_m] at hBetween
      rcases le_or_gt m r with hmr | hrm
      · have hle : tVal m ≤ a := htVal_le hmr (by omega)
        linarith
      · have hle : b ≤ tVal m := htVal_le hrm (by omega)
        linarith

    have hSubSeg : ∀ r < d, segment ℝ (subPt X Y r) (subPt X Y (r + 1)) ⊆ segment ℝ X Y := by
      intro r hr
      rw [hP_eq r, hP_eq (r + 1), hSegLine (htVal_mono (Nat.lt_succ_self r) (by omega)), hSegXY]
      refine Set.image_mono ?_
      intro u_val hu_val
      exact ⟨le_trans (by rw [← htVal_0]; exact htVal_le (Nat.zero_le r) (by omega)) hu_val.1,
        le_trans hu_val.2 (by rw [← htVal_d]; exact htVal_le (by omega) le_rfl)⟩

    have hCoverSeg : ∀ z ∈ segment ℝ X Y,
        ∃ r < d, z ∈ segment ℝ (subPt X Y r) (subPt X Y (r + 1)) := by
      have hCoverIcc : ∀ k : ℕ, 1 ≤ k → k ≤ d →
          ∀ u_val ∈ Set.Icc (0 : ℝ) (tVal k),
            ∃ r < k, u_val ∈ Set.Icc (tVal r) (tVal (r + 1)) := by
        intro k hk1
        induction k with
        | zero => omega
        | succ m ih =>
          intro hm1 u_val hu_val
          by_cases hm0 : m = 0
          · subst hm0
            refine ⟨0, by omega, ?_⟩
            rwa [htVal_0]
          · by_cases hum : u_val ≤ tVal m
            · obtain ⟨r, hr_lt, hr_mem⟩ := ih (by omega) (by omega) u_val ⟨hu_val.1, hum⟩
              exact ⟨r, by omega, hr_mem⟩
            · exact ⟨m, by omega, ⟨le_of_not_ge hum, hu_val.2⟩⟩
      intro z hz
      rw [hSegXY] at hz
      rcases hz with ⟨u_val, hu_val, rfl⟩
      rw [← htVal_d] at hu_val
      obtain ⟨r, hr_lt, hr_mem⟩ := hCoverIcc d hd_ge1 le_rfl u_val hu_val
      refine ⟨r, hr_lt, ?_⟩
      rw [hP_eq r, hP_eq (r + 1), hSegLine (htVal_mono (Nat.lt_succ_self r) (by omega))]
      exact Set.mem_image_of_mem _ hr_mem

    have hPinX : ∀ r < d, X ∈ segment ℝ (subPt X Y r) (subPt X Y (r + 1)) → r = 0 := by
      intro r hr hX_mem
      rw [hP_eq r, hP_eq (r + 1), hSegLine (htVal_mono (Nat.lt_succ_self r) (by omega)),
        ← hP0, hP_eq 0] at hX_mem
      rcases hX_mem with ⟨u_val, hu_val, hu_eq⟩
      have hu0 : u_val = tVal 0 := hLineInj hu_eq
      rw [hu0] at hu_val
      by_contra hr0
      have hlt : tVal 0 < tVal r := htVal_mono (Nat.pos_of_ne_zero hr0) (by omega)
      linarith [hu_val.1]

    have hPinY : ∀ r < d, Y ∈ segment ℝ (subPt X Y r) (subPt X Y (r + 1)) → r + 1 = d := by
      intro r hr hY_mem
      rw [hP_eq r, hP_eq (r + 1), hSegLine (htVal_mono (Nat.lt_succ_self r) (by omega)),
        ← hPd, hP_eq d] at hY_mem
      rcases hY_mem with ⟨u_val, hu_val, hu_eq⟩
      have hud : u_val = tVal d := hLineInj hu_eq
      rw [hud] at hu_val
      by_contra hrd
      have hlt : tVal (r + 1) < tVal d := htVal_mono (by omega) le_rfl
      linarith [hu_val.2]

    have hSubTri : ∀ r₁ < d, ∀ r₂ < d, ∀ z : R3,
        z ∈ segment ℝ (subPt X Y r₁) (subPt X Y (r₁ + 1)) →
        z ∈ segment ℝ (subPt X Y r₂) (subPt X Y (r₂ + 1)) →
        r₁ = r₂ ∨ (r₁ + 1 = r₂ ∧ z = subPt X Y r₂) ∨ (r₂ + 1 = r₁ ∧ z = subPt X Y r₁) := by
      intro r₁ hr₁ r₂ hr₂ z hz₁ hz₂
      rw [hP_eq r₁, hP_eq (r₁ + 1), hSegLine (htVal_mono (Nat.lt_succ_self r₁) (by omega))] at hz₁
      rw [hP_eq r₂, hP_eq (r₂ + 1), hSegLine (htVal_mono (Nat.lt_succ_self r₂) (by omega))] at hz₂
      rcases hz₁ with ⟨u₁, hu₁, rfl⟩
      rcases hz₂ with ⟨u₂, hu₂, hEq⟩
      have hu_eq : u₁ = u₂ := hLineInj hEq.symm
      subst hu_eq
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt2
        · right; left
          refine ⟨heq, ?_⟩
          rw [hP_eq r₂]
          congr 1
          have h1 : u₁ ≤ tVal r₂ := by rw [← heq]; exact hu₁.2
          linarith [hu₂.1]
        · exfalso
          have hsep : tVal (r₁ + 1) < tVal r₂ := htVal_mono hlt2 (by omega)
          linarith [hu₁.2, hu₂.1]
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt2
        · right; right
          refine ⟨heq, ?_⟩
          rw [hP_eq r₁]
          congr 1
          have h1 : u₁ ≤ tVal r₁ := by rw [← heq]; exact hu₂.2
          linarith [hu₁.1]
        · exfalso
          have hsep : tVal (r₂ + 1) < tVal r₁ := htVal_mono hlt2 (by omega)
          linarith [hu₂.2, hu₁.1]

    exact ⟨hd_ge1, hP0, hPd, hE_get, hP_ne, hUnsplit, hSubSeg, hCoverSeg, hPinX, hPinY, hSubTri⟩

  
  let B : Fin L → List R3 := fun i =>
    subdivEdge octPlanes (U[i.val]'i.isLt) (U[(i.val + 1) % L]'(Nat.mod_lt _ hL_pos))
  let P_blk : Fin L → ℕ → R3 := fun i =>
    subPt (U[i.val]'i.isLt) (U[(i.val + 1) % L]'(Nat.mod_lt _ hL_pos))
  let Ls : List (List R3) := (List.finRange L).map B
  let W : List R3 := Ls.flatten
  let M : ℕ := W.length
  let off : ℕ → ℕ := fun m => ((Ls.take m).map List.length).sum

  have hLs_len : Ls.length = L := by simp [Ls]
  have hLs_get : ∀ (m : ℕ) (hm : m < L), Ls[m]'(by rw [hLs_len]; exact hm) = B ⟨m, hm⟩ := by
    intro m hm
    dsimp only [Ls]
    rw [List.getElem_map, List.getElem_finRange]
    rfl

  have hB_pos : ∀ i : Fin L, 1 ≤ (B i).length :=
    fun i => (hSubdivEdge _ _ (hSimpU.2.1 i)).1

  have hoff_zero : off 0 = 0 := by simp [off]
  have hoff_succ : ∀ i : Fin L,
      off (i.val + 1) = off i.val + (B i).length := by
    intro i
    dsimp only [off]
    rw [List.take_succ_eq_append_getElem (by rw [hLs_len]; exact i.isLt),
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hLs_get i.val i.isLt]

  have hoff_L : off L = M := by
    have htake : Ls.take L = Ls := List.take_of_length_le (by rw [hLs_len])
    dsimp only [off, M, W]
    rw [htake, List.length_flatten]

  have hoff_ge : ∀ m ≤ L, m ≤ off m := by
    intro m
    induction m with
    | zero => intro _; omega
    | succ k ih =>
      intro hk1
      have hk : k < L := by omega
      let ik : Fin L := ⟨k, hk⟩
      have h1 := ih (le_of_lt hk)
      have h2 : off (k + 1) = off k + (B ik).length := hoff_succ ik
      have h3 := hB_pos ik
      omega

  have hM3 : 3 ≤ M := by
    have h := hoff_ge L le_rfl
    rw [hoff_L] at h
    omega
  have hM_pos : 0 < M := by omega

  have hoff_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → m₂ ≤ L → off m₁ ≤ off m₂ := by
    intro m₁ m₂ h12 h2L
    induction m₂ with
    | zero =>
      have hm1 : m₁ = 0 := by omega
      subst hm1
      exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le h12 with rfl | hlt
      · exact le_rfl
      · have hk : k < L := by omega
        let ik : Fin L := ⟨k, hk⟩
        have hle := ih (Nat.lt_succ_iff.mp hlt) (le_of_lt hk)
        have hsucc : off (k + 1) = off k + (B ik).length := hoff_succ ik
        omega

  have hIdx_lt : ∀ (i : Fin L) {r : ℕ}, r < (B i).length → off i.val + r < M := by
    intro i r hr
    have h1 : off i.val + r < off (i.val + 1) := by
      rw [hoff_succ i]
      exact Nat.add_lt_add_left hr _
    have h2 : off (i.val + 1) ≤ M := by
      rw [← hoff_L]
      exact hoff_mono i.isLt le_rfl
    exact lt_of_lt_of_le h1 h2

  have hFlatGet : ∀ (i : Fin L) (r : ℕ) (hr : r < (B i).length),
      W[off i.val + r]'(hIdx_lt i hr) = P_blk i r := by
    intro i r hr
    have hi_Ls : i.val < Ls.length := by rw [hLs_len]; exact i.isLt
    have hLs_split : Ls = Ls.take i.val ++ (Ls[i.val]'hi_Ls :: Ls.drop (i.val + 1)) := by
      rw [← List.drop_eq_getElem_cons hi_Ls, List.take_append_drop]
    have hW_split : W = ((Ls.take i.val).flatten ++ Ls[i.val]'hi_Ls) ++
        (Ls.drop (i.val + 1)).flatten := by
      dsimp only [W]
      conv_lhs => rw [hLs_split]
      simp only [List.flatten_append, List.flatten_cons, ← List.append_assoc]
    have hpre_len : (Ls.take i.val).flatten.length = off i.val := List.length_flatten
    have hmid_len : (Ls[i.val]'hi_Ls).length = (B i).length := by rw [hLs_get i.val i.isLt]
    have hW_elem : W[off i.val + r]'(hIdx_lt i hr) =
        (((Ls.take i.val).flatten ++ Ls[i.val]'hi_Ls) ++
          (Ls.drop (i.val + 1)).flatten)[off i.val + r]'(by rw [← hW_split]; exact hIdx_lt i hr) := by
      congr 1
    rw [hW_elem,
      List.getElem_append_left (by rw [List.length_append, hpre_len, hmid_len]; omega),
      List.getElem_append_right (by rw [hpre_len]; omega)]
    have hsub : off i.val + r - (Ls.take i.val).flatten.length = r := by rw [hpre_len]; omega
    have hBi_eq : (Ls[i.val]'hi_Ls)[off i.val + r - (Ls.take i.val).flatten.length]'(by
        rw [hmid_len, hsub]; exact hr) = (B i)[r]'hr := by
      congr 1
      exact hLs_get i.val i.isLt
    rw [hBi_eq]
    exact (hSubdivEdge _ _ (hSimpU.2.1 i)).2.2.2.1 r hr

  have hIdx_surj : ∀ k < M, ∃ (i : Fin L) (r : ℕ), r < (B i).length ∧ k = off i.val + r := by
    have hAux : ∀ m ≤ L, ∀ k < off m,
        ∃ (i : Fin L) (r : ℕ), i.val < m ∧ r < (B i).length ∧ k = off i.val + r := by
      intro m
      induction m with
      | zero =>
        intro _ k hk
        rw [hoff_zero] at hk
        omega
      | succ m' ih =>
        intro hm' k hk
        have hm'_lt : m' < L := by omega
        let im : Fin L := ⟨m', hm'_lt⟩
        have hsucc : off (m' + 1) = off m' + (B im).length := hoff_succ im
        rw [hsucc] at hk
        by_cases hlt : k < off m'
        · obtain ⟨i, r, hi_m, hr, hk_eq⟩ := ih (le_of_lt hm'_lt) k hlt
          exact ⟨i, r, by omega, hr, hk_eq⟩
        · refine ⟨im, k - off m', ?_, ?_, ?_⟩
          · dsimp only [im]; omega
          · omega
          · dsimp only [im]; omega
    intro k hk
    rw [← hoff_L] at hk
    obtain ⟨i, r, _, hr, hk_eq⟩ := hAux L le_rfl k hk
    exact ⟨i, r, hr, hk_eq⟩

  have hIdx_inj : ∀ {i₁ i₂ : Fin L} {r₁ r₂ : ℕ},
      r₁ < (B i₁).length → r₂ < (B i₂).length →
      off i₁.val + r₁ = off i₂.val + r₂ → i₁ = i₂ ∧ r₁ = r₂ := by
    intro i₁ i₂ r₁ r₂ hr₁ hr₂ hEq
    rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
    · exfalso
      have h1 : off (i₁.val + 1) ≤ off i₂.val := hoff_mono hlt (le_of_lt i₂.isLt)
      have h2 := hoff_succ i₁
      omega
    · have hi : i₁ = i₂ := Fin.ext heq
      subst hi
      exact ⟨rfl, by omega⟩
    · exfalso
      have h1 : off (i₂.val + 1) ≤ off i₁.val := hoff_mono hgt (le_of_lt i₁.isLt)
      have h2 := hoff_succ i₂
      omega

  have hSuccIdx : ∀ (i : Fin L) (r : ℕ) (hr : r < (B i).length),
      ((r + 1 < (B i).length ∧ (off i.val + r + 1) % M = off i.val + (r + 1)) ∨
       (r + 1 = (B i).length ∧ (off i.val + r + 1) % M = off ((i.val + 1) % L))) ∧
      W[(off i.val + r + 1) % M]'(Nat.mod_lt _ hM_pos) = P_blk i (r + 1) := by
    intro i r hr
    by_cases hr1 : r + 1 < (B i).length
    · have hltM : off i.val + (r + 1) < M := hIdx_lt i hr1
      have hmod : (off i.val + r + 1) % M = off i.val + (r + 1) := by
        rw [show off i.val + r + 1 = off i.val + (r + 1) by omega]
        exact Nat.mod_eq_of_lt hltM
      refine ⟨Or.inl ⟨hr1, hmod⟩, ?_⟩
      have hget := hFlatGet i (r + 1) hr1
      simpa only [hmod] using hget
    · have hr1_eq : r + 1 = (B i).length := by omega
      have hsum : off i.val + r + 1 = off (i.val + 1) := by
        rw [hoff_succ i]
        omega
      let i' : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hL_pos⟩
      have hmod : (off i.val + r + 1) % M = off i'.val := by
        rw [hsum]
        by_cases hi1 : i.val + 1 < L
        · have hi'_eq : i'.val = i.val + 1 := Nat.mod_eq_of_lt hi1
          have hltM : off (i.val + 1) < M := by
            let inext : Fin L := ⟨i.val + 1, hi1⟩
            have h1 : off (i.val + 1) + 1 ≤ off (i.val + 2) := by
              have hs : off (i.val + 2) = off (i.val + 1) + (B inext).length := hoff_succ inext
              have hp := hB_pos inext
              omega
            have h2 : off (i.val + 2) ≤ M := by
              rw [← hoff_L]
              exact hoff_mono hi1 le_rfl
            omega
          rw [hi'_eq, Nat.mod_eq_of_lt hltM]
        · have hi1_eq : i.val + 1 = L := by omega
          have hi'_eq : i'.val = 0 := by dsimp only [i']; rw [hi1_eq, Nat.mod_self]
          rw [hi1_eq, hoff_L, Nat.mod_self, hi'_eq, hoff_zero]
      refine ⟨Or.inr ⟨hr1_eq, hmod⟩, ?_⟩
      have h0_lt : 0 < (B i').length := hB_pos i'
      have hget := hFlatGet i' 0 h0_lt
      have hmod0 : (off i.val + r + 1) % M = off i'.val + 0 := by omega
      have hW_eq : W[(off i.val + r + 1) % M]'(Nat.mod_lt _ hM_pos) = P_blk i' 0 := by
        simpa only [hmod0] using hget
      rw [hW_eq]
      have hP0_i' : P_blk i' 0 = U[i'.val]'i'.isLt :=
        (hSubdivEdge _ _ (hSimpU.2.1 i')).2.1
      have hPd_i : P_blk i ((B i).length) = U[(i.val + 1) % L]'(Nat.mod_lt _ hL_pos) :=
        (hSubdivEdge _ _ (hSimpU.2.1 i)).2.2.1
      rw [hr1_eq, hP0_i', hPd_i]

  have hEdgeW_eq_U : plEdgeUnion W = plEdgeUnion U := by
    ext z
    simp only [plEdgeUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hz⟩
      obtain ⟨i, r, hr, hk_eq⟩ := hIdx_surj k.val k.isLt
      have hW0 : W[k.val]'k.isLt = P_blk i r := by
        simpa only [hk_eq] using hFlatGet i r hr
      have hW1 : W[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos) = P_blk i (r + 1) := by
        simpa only [hk_eq] using (hSuccIdx i r hr).2
      rw [hW0, hW1] at hz
      exact ⟨i, (hSubdivEdge _ _ (hSimpU.2.1 i)).2.2.2.2.2.2.1 r hr hz⟩
    · rintro ⟨i, hz⟩
      obtain ⟨r, hr, hz_sub⟩ := (hSubdivEdge _ _ (hSimpU.2.1 i)).2.2.2.2.2.2.2.1 z hz
      let k : Fin M := ⟨off i.val + r, hIdx_lt i hr⟩
      refine ⟨k, ?_⟩
      have hW0 : W[k.val]'k.isLt = P_blk i r := hFlatGet i r hr
      have hW1 : W[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos) = P_blk i (r + 1) :=
        (hSuccIdx i r hr).2
      rwa [hW0, hW1]

  have hUnsplitW : ∀ k : Fin M, ∀ h ∈ octPlanes,
      ¬ strictSplitsSeg h (W[k.val]'k.isLt) (W[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
    intro k h hh
    obtain ⟨i, r, hr, hk_eq⟩ := hIdx_surj k.val k.isLt
    have hW0 : W[k.val]'k.isLt = P_blk i r := by
      simpa only [hk_eq] using hFlatGet i r hr
    have hW1 : W[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos) = P_blk i (r + 1) := by
      simpa only [hk_eq] using (hSuccIdx i r hr).2
    rw [hW0, hW1]
    exact (hSubdivEdge _ _ (hSimpU.2.1 i)).2.2.2.2.2.1 r hr h hh

  have hEdgeTriW : ∀ (k₁ k₂ : Fin M) (z : R3),
      z ∈ segment ℝ (W[k₁.val]'k₁.isLt) (W[(k₁.val + 1) % M]'(Nat.mod_lt _ hM_pos)) →
      z ∈ segment ℝ (W[k₂.val]'k₂.isLt) (W[(k₂.val + 1) % M]'(Nat.mod_lt _ hM_pos)) →
      k₁.val = k₂.val ∨
      ((k₁.val + 1) % M = k₂.val ∧ z = W[k₂.val]'k₂.isLt) ∨
      ((k₂.val + 1) % M = k₁.val ∧ z = W[k₁.val]'k₁.isLt) := by
    intro k₁ k₂ z hz₁ hz₂
    obtain ⟨i₁, r₁, hr₁, hk₁_eq⟩ := hIdx_surj k₁.val k₁.isLt
    obtain ⟨i₂, r₂, hr₂, hk₂_eq⟩ := hIdx_surj k₂.val k₂.isLt
    have hW10 : W[k₁.val]'k₁.isLt = P_blk i₁ r₁ := by
      simpa only [hk₁_eq] using hFlatGet i₁ r₁ hr₁
    have hW11 : W[(k₁.val + 1) % M]'(Nat.mod_lt _ hM_pos) = P_blk i₁ (r₁ + 1) := by
      simpa only [hk₁_eq] using (hSuccIdx i₁ r₁ hr₁).2
    have hW20 : W[k₂.val]'k₂.isLt = P_blk i₂ r₂ := by
      simpa only [hk₂_eq] using hFlatGet i₂ r₂ hr₂
    have hW21 : W[(k₂.val + 1) % M]'(Nat.mod_lt _ hM_pos) = P_blk i₂ (r₂ + 1) := by
      simpa only [hk₂_eq] using (hSuccIdx i₂ r₂ hr₂).2
    rw [hW10, hW11] at hz₁
    rw [hW20, hW21] at hz₂
    have hzU₁ := (hSubdivEdge _ _ (hSimpU.2.1 i₁)).2.2.2.2.2.2.1 r₁ hr₁ hz₁
    have hzU₂ := (hSubdivEdge _ _ (hSimpU.2.1 i₂)).2.2.2.2.2.2.1 r₂ hr₂ hz₂
    by_cases hi12 : i₁ = i₂
    · subst hi12
      rcases (hSubdivEdge _ _ (hSimpU.2.1 i₁)).2.2.2.2.2.2.2.2.2.2 r₁ hr₁ r₂ hr₂ z hz₁ hz₂ with
          rfl | ⟨hr12, hz_eq⟩ | ⟨hr21, hz_eq⟩
      · left; omega
      · right; left
        rcases (hSuccIdx i₁ r₁ hr₁).1 with ⟨_, hmod⟩ | ⟨hr_end, _⟩
        · exact ⟨by rw [hk₁_eq, hmod, hr12, ← hk₂_eq], by rw [hW20, hz_eq]⟩
        · omega
      · right; right
        rcases (hSuccIdx i₁ r₂ hr₂).1 with ⟨_, hmod⟩ | ⟨hr_end, _⟩
        · exact ⟨by rw [hk₂_eq, hmod, hr21, ← hk₁_eq], by rw [hW10, hz_eq]⟩
        · omega
    · have hi12_val : i₁.val ≠ i₂.val := fun h => hi12 (Fin.ext h)
      by_cases hij1 : (i₁.val + 1) % L = i₂.val
      · right; left
        have hzU₂' : z ∈ segment ℝ (U[(i₁.val + 1) % L]'(Nat.mod_lt _ hL_pos))
            (U[(i₁.val + 2) % L]'(Nat.mod_lt _ hL_pos)) := by
          have hmod2 : (i₂.val + 1) % L = (i₁.val + 2) % L := by
            rw [← hij1, Nat.mod_add_mod]
          have h1 : U[(i₁.val + 1) % L]'(Nat.mod_lt _ hL_pos) = U[i₂.val]'i₂.isLt := by
            congr 1
          have h2 : U[(i₁.val + 2) % L]'(Nat.mod_lt _ hL_pos) =
              U[(i₂.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) := by
            congr 1
            exact hmod2.symm
          rw [h1, h2]
          exact hzU₂
        have hz_pin : z = U[(i₁.val + 1) % L]'(Nat.mod_lt _ hL_pos) :=
          Set.mem_singleton_iff.mp (hSimpU.2.2.1 i₁ ⟨hzU₁, hzU₂'⟩)
        have hr₁_end : r₁ + 1 = (B i₁).length :=
          (hSubdivEdge _ _ (hSimpU.2.1 i₁)).2.2.2.2.2.2.2.2.2.1 r₁ hr₁
            ((congrArg (· ∈ segment ℝ (P_blk i₁ r₁) (P_blk i₁ (r₁ + 1))) hz_pin).mp hz₁)
        have hz_pin2 : z = U[i₂.val]'i₂.isLt := by
          rw [hz_pin]; congr 1
        have hr₂_zero : r₂ = 0 :=
          (hSubdivEdge _ _ (hSimpU.2.1 i₂)).2.2.2.2.2.2.2.2.1 r₂ hr₂
            ((congrArg (· ∈ segment ℝ (P_blk i₂ r₂) (P_blk i₂ (r₂ + 1))) hz_pin2).mp hz₂)
        rcases (hSuccIdx i₁ r₁ hr₁).1 with ⟨hr_lt, _⟩ | ⟨_, hmod⟩
        · omega
        · refine ⟨?_, ?_⟩
          · rw [hk₁_eq, hmod, hij1, hk₂_eq, hr₂_zero, add_zero]
          · have hP0 : P_blk i₂ 0 = U[i₂.val]'i₂.isLt :=
              (hSubdivEdge _ _ (hSimpU.2.1 i₂)).2.1
            rw [hW20, hr₂_zero, hP0, hz_pin2]
      · by_cases hj1i : (i₂.val + 1) % L = i₁.val
        · right; right
          have hzU₁' : z ∈ segment ℝ (U[(i₂.val + 1) % L]'(Nat.mod_lt _ hL_pos))
              (U[(i₂.val + 2) % L]'(Nat.mod_lt _ hL_pos)) := by
            have hmod2 : (i₁.val + 1) % L = (i₂.val + 2) % L := by
              rw [← hj1i, Nat.mod_add_mod]
            have h1 : U[(i₂.val + 1) % L]'(Nat.mod_lt _ hL_pos) = U[i₁.val]'i₁.isLt := by
              congr 1
            have h2 : U[(i₂.val + 2) % L]'(Nat.mod_lt _ hL_pos) =
                U[(i₁.val + 1) % U.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) := by
              congr 1
              exact hmod2.symm
            rw [h1, h2]
            exact hzU₁
          have hz_pin : z = U[(i₂.val + 1) % L]'(Nat.mod_lt _ hL_pos) :=
            Set.mem_singleton_iff.mp (hSimpU.2.2.1 i₂ ⟨hzU₂, hzU₁'⟩)
          have hr₂_end : r₂ + 1 = (B i₂).length :=
            (hSubdivEdge _ _ (hSimpU.2.1 i₂)).2.2.2.2.2.2.2.2.2.1 r₂ hr₂
              ((congrArg (· ∈ segment ℝ (P_blk i₂ r₂) (P_blk i₂ (r₂ + 1))) hz_pin).mp hz₂)
          have hz_pin1 : z = U[i₁.val]'i₁.isLt := by
            rw [hz_pin]; congr 1
          have hr₁_zero : r₁ = 0 :=
            (hSubdivEdge _ _ (hSimpU.2.1 i₁)).2.2.2.2.2.2.2.2.1 r₁ hr₁
              ((congrArg (· ∈ segment ℝ (P_blk i₁ r₁) (P_blk i₁ (r₁ + 1))) hz_pin1).mp hz₁)
          rcases (hSuccIdx i₂ r₂ hr₂).1 with ⟨hr_lt, _⟩ | ⟨_, hmod⟩
          · omega
          · refine ⟨?_, ?_⟩
            · rw [hk₂_eq, hmod, hj1i, hk₁_eq, hr₁_zero, add_zero]
            · have hP0 : P_blk i₁ 0 = U[i₁.val]'i₁.isLt :=
                (hSubdivEdge _ _ (hSimpU.2.1 i₁)).2.1
              rw [hW10, hr₁_zero, hP0, hz_pin1]
        · exact False.elim (Set.disjoint_left.mp
            (hSimpU.2.2.2 i₁ i₂ hi12_val hij1 hj1i) hzU₁ hzU₂)

  have hSimpW : SegmentSimple W := by
    refine ⟨hM3, ?_, ?_, ?_⟩
    · intro k
      obtain ⟨i, r, hr, hk_eq⟩ := hIdx_surj k.val k.isLt
      have hW0 : W[k.val]'k.isLt = P_blk i r := by
        simpa only [hk_eq] using hFlatGet i r hr
      have hW1 : W[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos) = P_blk i (r + 1) := by
        simpa only [hk_eq] using (hSuccIdx i r hr).2
      rw [hW0, hW1]
      exact (hSubdivEdge _ _ (hSimpU.2.1 i)).2.2.2.2.1 r hr
    · intro k z hz
      let k' : Fin M := ⟨(k.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      have hz2' : z ∈ segment ℝ (W[k'.val]'k'.isLt)
          (W[(k'.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
        have hmod2 : (k'.val + 1) % M = (k.val + 2) % M := by
          dsimp only [k']
          rw [Nat.mod_add_mod]
        have hEqW : W[(k'.val + 1) % M]'(Nat.mod_lt _ hM_pos) =
            W[(k.val + 2) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
          congr 1
        rw [hEqW]
        exact hz.2
      have hk_ne_k' : k.val ≠ k'.val := by
        dsimp only [k']
        by_cases hlt : k.val + 1 < M
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have heq : k.val + 1 = M := by
            have := k.isLt
            dsimp only [M] at hlt ⊢
            omega
          rw [heq, Nat.mod_self]; omega
      have hk'_succ_ne : (k'.val + 1) % M ≠ k.val := by
        dsimp only [k']
        rw [Nat.mod_add_mod]
        by_cases hlt2 : k.val + 2 < M
        · rw [Nat.mod_eq_of_lt hlt2]; omega
        · by_cases heq2 : k.val + 2 = M
          · rw [heq2, Nat.mod_self]; omega
          · have heq1 : k.val + 1 = M := by omega
            have hM1 : (k.val + 2) % M = 1 % M := by
              rw [show k.val + 2 = M + 1 by omega, Nat.add_mod_left]
            rw [hM1, Nat.mod_eq_of_lt (by omega)]
            omega
      rcases hEdgeTriW k k' z hz.1 hz2' with heq | ⟨_, hz_eq⟩ | ⟨heq2, _⟩
      · exact False.elim (hk_ne_k' heq)
      · exact Set.mem_singleton_iff.mpr hz_eq
      · exact False.elim (hk'_succ_ne heq2)
    · intro k₁ k₂ hk12 hk12_succ hk21_succ
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      rcases hEdgeTriW k₁ k₂ z hz₁ hz₂ with heq | ⟨heq, _⟩ | ⟨heq, _⟩
      · exact hk12 heq
      · exact hk12_succ heq
      · exact hk21_succ heq

  
  have hMidUnsplit : ∀ {h : R3 × ℝ} {Z₀ Z₁ : R3},
      ¬ strictSplitsSeg h Z₀ Z₁ →
      inner ℝ h.1 ((1 / 2 : ℝ) • Z₀ + (1 / 2 : ℝ) • Z₁) ≤ h.2 →
      ∀ z ∈ segment ℝ Z₀ Z₁, inner ℝ h.1 z ≤ h.2 := by
    intro h Z₀ Z₁ hNoSplit hMid
    rw [inner_add_right, inner_smul_right, inner_smul_right] at hMid
    have hZ0 : inner ℝ h.1 Z₀ ≤ h.2 := by
      by_contra hgt
      have hgt' : h.2 < inner ℝ h.1 Z₀ := not_le.mp hgt
      have hlt' : inner ℝ h.1 Z₁ < h.2 := by linarith
      exact hNoSplit (Or.inr ⟨hlt', hgt'⟩)
    have hZ1 : inner ℝ h.1 Z₁ ≤ h.2 := by
      by_contra hgt
      have hgt' : h.2 < inner ℝ h.1 Z₁ := not_le.mp hgt
      have hlt' : inner ℝ h.1 Z₀ < h.2 := by linarith
      exact hNoSplit (Or.inl ⟨hlt', hgt'⟩)
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ h.1 Z₀ + b * inner ℝ h.1 Z₁
        ≤ a * h.2 + b * h.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hZ0 ha) (mul_le_mul_of_nonneg_left hZ1 hb)
      _ = (a + b) * h.2 := by ring
      _ = h.2 := by rw [hab, one_mul]

  have hPi_bdry : ∀ z ∈ plEdgeUnion U, π_1 z ∈ plCubeBdry 1 := by
    intro z hz
    have hl : 0 < lam z := hLam_pos_rim hz
    refine ⟨?_, ?_⟩
    · intro j
      dsimp only [π_1]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hl)]
      rw [inv_mul_le_iff₀ hl, mul_one]
      exact hCoord_le_lam z j
    · intro hOpen
      have hMax : lam z = |z 0 - p 0| ∨ lam z = |z 1 - p 1| ∨ lam z = |z 2 - p 2| := by
        dsimp only [lam]
        rcases max_choice (|z 0 - p 0|) (max (|z 1 - p 1|) (|z 2 - p 2|)) with h0 | h12
        · exact Or.inl h0
        · rcases max_choice (|z 1 - p 1|) (|z 2 - p 2|) with h1 | h2
          · exact Or.inr (Or.inl (h12.trans h1))
          · exact Or.inr (Or.inr (h12.trans h2))
      rcases hMax with h0 | h1 | h2
      · have hlt := hOpen 0
        dsimp only [π_1] at hlt
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hl), ← h0, inv_mul_cancel₀ (ne_of_gt hl)] at hlt
        linarith
      · have hlt := hOpen 1
        dsimp only [π_1] at hlt
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hl), ← h1, inv_mul_cancel₀ (ne_of_gt hl)] at hlt
        linarith
      · have hlt := hOpen 2
        dsimp only [π_1] at hlt
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hl), ← h2, inv_mul_cancel₀ (ne_of_gt hl)] at hlt
        linarith

  have hSubEdge_π : ∀ k : Fin M,
      let Z₀ := W[k.val]'k.isLt
      let Z₁ := W[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)
      π_1 '' segment ℝ Z₀ Z₁ = segment ℝ (π_1 Z₀) (π_1 Z₁) := by
    intro k
    let Z₀ := W[k.val]'k.isLt
    let Z₁ := W[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)
    have hSeg_in_U : segment ℝ Z₀ Z₁ ⊆ plEdgeUnion U := by
      rw [← hEdgeW_eq_U, plEdgeUnion]
      intro z hz
      exact Set.mem_iUnion.mpr ⟨k, hz⟩
    let mid : R3 := (1 / 2 : ℝ) • Z₀ + (1 / 2 : ℝ) • Z₁
    have hmid_seg : mid ∈ segment ℝ Z₀ Z₁ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    let d0 : ℝ := |mid 0 - p 0|
    let d1 : ℝ := |mid 1 - p 1|
    let d2 : ℝ := |mid 2 - p 2|
    let m : Fin 3 := if d1 ≤ d0 ∧ d2 ≤ d0 then 0 else if d2 ≤ d1 then 1 else 2
    have hm_dom : ∀ j : Fin 3, |mid j - p j| ≤ |mid m - p m| := by
      intro j
      change |mid j - p j| ≤ |mid (if d1 ≤ d0 ∧ d2 ≤ d0 then 0 else if d2 ≤ d1 then 1 else 2) -
        p (if d1 ≤ d0 ∧ d2 ≤ d0 then 0 else if d2 ≤ d1 then 1 else 2)|
      by_cases h10 : d1 ≤ d0 ∧ d2 ≤ d0
      · simp only [h10, ↓reduceIte]
        fin_cases j
        · exact le_rfl
        · exact h10.1
        · exact h10.2
      · simp only [h10]
        by_cases h21 : d2 ≤ d1
        · simp only [h21, ↓reduceIte]
          have hd01 : d0 ≤ d1 := by
            by_contra hlt
            exact h10 ⟨by linarith, by linarith⟩
          fin_cases j
          · exact hd01
          · exact le_rfl
          · exact h21
        · simp only [h21]
          have hd12 : d1 ≤ d2 := by linarith
          have hd02 : d0 ≤ d2 := by
            by_contra hlt
            exact h10 ⟨by linarith, by linarith⟩
          fin_cases j
          · exact hd02
          · exact hd12
          · exact le_rfl
    let σ : ℝ := if 0 ≤ mid m - p m then 1 else -1
    have hσ_cases : σ = 1 ∨ σ = -1 := by
      dsimp only [σ]
      split_ifs with hsign
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hσ_mid : σ * (mid m - p m) = |mid m - p m| := by
      dsimp only [σ]
      split_ifs with hsign
      · rw [one_mul, abs_of_nonneg hsign]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hsign)]
    have hDomSeg : ∀ z ∈ segment ℝ Z₀ Z₁, ∀ j : Fin 3, |z j - p j| ≤ σ * (z m - p m) := by
      intro z hz j
      have hPos : 1 * (z j - p j) ≤ σ * (z m - p m) := by
        rw [← hOctPlane_le m j σ 1 z]
        refine hMidUnsplit (hUnsplitW k _ (hOctPlane_mem m j σ 1 hσ_cases (Or.inl rfl))) ?_ z hz
        rw [hOctPlane_le, one_mul, hσ_mid]
        exact le_trans (le_abs_self _) (hm_dom j)
      have hNeg : (-1) * (z j - p j) ≤ σ * (z m - p m) := by
        rw [← hOctPlane_le m j σ (-1) z]
        refine hMidUnsplit (hUnsplitW k _ (hOctPlane_mem m j σ (-1) hσ_cases (Or.inr rfl))) ?_ z hz
        rw [hOctPlane_le, neg_one_mul, hσ_mid]
        exact le_trans (neg_le_abs _) (hm_dom j)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hLamSeg : ∀ z ∈ segment ℝ Z₀ Z₁, lam z = σ * (z m - p m) := by
      intro z hz
      refine le_antisymm ?_ ?_
      · dsimp only [lam]
        exact max_le (hDomSeg z hz 0) (max_le (hDomSeg z hz 1) (hDomSeg z hz 2))
      · refine le_trans ?_ (hCoord_le_lam z m)
        rcases hσ_cases with hσ1 | hσ1 <;> rw [hσ1]
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
    let l₀ : ℝ := lam Z₀
    let l₁ : ℝ := lam Z₁
    have hZ0_seg : Z₀ ∈ segment ℝ Z₀ Z₁ := left_mem_segment ℝ _ _
    have hZ1_seg : Z₁ ∈ segment ℝ Z₀ Z₁ := right_mem_segment ℝ _ _
    have hl₀_pos : 0 < l₀ := hLam_pos_rim (hSeg_in_U hZ0_seg)
    have hl₁_pos : 0 < l₁ := hLam_pos_rim (hSeg_in_U hZ1_seg)
    have hLamCombo : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        lam (a • Z₀ + b • Z₁) = a * l₀ + b * l₁ := by
      intro a b ha hb hab
      have hz_seg : a • Z₀ + b • Z₁ ∈ segment ℝ Z₀ Z₁ := ⟨a, b, ha, hb, hab, rfl⟩
      rw [hLamSeg _ hz_seg]
      dsimp only [l₀, l₁]
      rw [hLamSeg Z₀ hZ0_seg, hLamSeg Z₁ hZ1_seg]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      ring
    have hSubCombo : ∀ {a b : ℝ}, a + b = 1 →
        (a • Z₀ + b • Z₁) - p = a • (Z₀ - p) + b • (Z₁ - p) := by
      intro a b hab
      calc (a • Z₀ + b • Z₁) - p
          = (a • Z₀ + b • Z₁) - (a + b) • p := by rw [hab, one_smul]
        _ = a • (Z₀ - p) + b • (Z₁ - p) := by rw [add_smul, smul_sub, smul_sub]; abel
    ext q
    constructor
    · rintro ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      let D : ℝ := a * l₀ + b * l₁
      have hD_pos : 0 < D := by
        dsimp only [D]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          rw [hb1]
          linarith
        · have h1 : 0 < a * l₀ := mul_pos ha_pos hl₀_pos
          have h2 : 0 ≤ b * l₁ := mul_nonneg hb (le_of_lt hl₁_pos)
          linarith
      let θ₀ : ℝ := (a * l₀) / D
      let θ₁ : ℝ := (b * l₁) / D
      have hθ₀ : 0 ≤ θ₀ := div_nonneg (mul_nonneg ha (le_of_lt hl₀_pos)) (le_of_lt hD_pos)
      have hθ₁ : 0 ≤ θ₁ := div_nonneg (mul_nonneg hb (le_of_lt hl₁_pos)) (le_of_lt hD_pos)
      have hθ_sum : θ₀ + θ₁ = 1 := by
        dsimp only [θ₀, θ₁, D]
        rw [← add_div, div_self (ne_of_gt hD_pos)]
      refine ⟨θ₀, θ₁, hθ₀, hθ₁, hθ_sum, ?_⟩
      have hsc₀ : θ₀ * l₀⁻¹ = D⁻¹ * a := by
        dsimp only [θ₀]
        field_simp [ne_of_gt hl₀_pos, ne_of_gt hD_pos]
      have hsc₁ : θ₁ * l₁⁻¹ = D⁻¹ * b := by
        dsimp only [θ₁]
        field_simp [ne_of_gt hl₁_pos, ne_of_gt hD_pos]
      change θ₀ • (l₀⁻¹ • (Z₀ - p)) + θ₁ • (l₁⁻¹ • (Z₁ - p)) =
        (lam (a • Z₀ + b • Z₁))⁻¹ • ((a • Z₀ + b • Z₁) - p)
      rw [hLamCombo ha hb hab, hSubCombo hab, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        hsc₀, hsc₁]
    · rintro ⟨θ₀, θ₁, hθ₀, hθ₁, hθ_sum, rfl⟩
      let E_den : ℝ := θ₀ * l₁ + θ₁ * l₀
      have hE_pos : 0 < E_den := by
        dsimp only [E_den]
        rcases eq_or_lt_of_le hθ₀ with rfl | hθ₀_pos
        · have hθ₁1 : θ₁ = 1 := by linarith
          rw [hθ₁1]
          linarith
        · have h1 : 0 < θ₀ * l₁ := mul_pos hθ₀_pos hl₁_pos
          have h2 : 0 ≤ θ₁ * l₀ := mul_nonneg hθ₁ (le_of_lt hl₀_pos)
          linarith
      let a : ℝ := (θ₀ * l₁) / E_den
      let b : ℝ := (θ₁ * l₀) / E_den
      have ha : 0 ≤ a := div_nonneg (mul_nonneg hθ₀ (le_of_lt hl₁_pos)) (le_of_lt hE_pos)
      have hb : 0 ≤ b := div_nonneg (mul_nonneg hθ₁ (le_of_lt hl₀_pos)) (le_of_lt hE_pos)
      have hab : a + b = 1 := by
        dsimp only [a, b, E_den]
        rw [← add_div, div_self (ne_of_gt hE_pos)]
      refine ⟨a • Z₀ + b • Z₁, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
      have hD_eq : a * l₀ + b * l₁ = (l₀ * l₁) / E_den := by
        dsimp only [a, b]
        calc ((θ₀ * l₁) / E_den) * l₀ + ((θ₁ * l₀) / E_den) * l₁
            = ((θ₀ + θ₁) * (l₀ * l₁)) / E_den := by ring
          _ = (l₀ * l₁) / E_den := by rw [hθ_sum, one_mul]
      have hsc₀ : (a * l₀ + b * l₁)⁻¹ * a = θ₀ * l₀⁻¹ := by
        rw [hD_eq]
        dsimp only [a]
        field_simp [ne_of_gt hl₀_pos, ne_of_gt hl₁_pos, ne_of_gt hE_pos]
      have hsc₁ : (a * l₀ + b * l₁)⁻¹ * b = θ₁ * l₁⁻¹ := by
        rw [hD_eq]
        dsimp only [b]
        field_simp [ne_of_gt hl₀_pos, ne_of_gt hl₁_pos, ne_of_gt hE_pos]
      change (lam (a • Z₀ + b • Z₁))⁻¹ • ((a • Z₀ + b • Z₁) - p) =
        θ₀ • (l₀⁻¹ • (Z₀ - p)) + θ₁ • (l₁⁻¹ • (Z₁ - p))
      rw [hLamCombo ha hb hab, hSubCombo hab, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        hsc₀, hsc₁]

  let V_γ : List R3 := W.map π_1
  have hLen_γ : V_γ.length = M := List.length_map _

  have hGet_γ : ∀ (n : ℕ) (hn : n < M),
      V_γ[n]'(by rw [hLen_γ]; exact hn) = π_1 (W[n]'hn) := by
    intro n _
    exact List.getElem_map _

  have hEdge_γ_n : ∀ (n : ℕ) (hn : n < M),
      segment ℝ (V_γ[n]'(by rw [hLen_γ]; exact hn))
          (V_γ[(n + 1) % V_γ.length]'(Nat.mod_lt _ (by rw [hLen_γ]; exact hM_pos))) =
        π_1 '' segment ℝ (W[n]'hn) (W[(n + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
    intro n hn
    have h0 : V_γ[n]'(by rw [hLen_γ]; exact hn) = π_1 (W[n]'hn) := hGet_γ n hn
    have hmod : (n + 1) % V_γ.length = (n + 1) % M :=
      congrArg (fun d => (n + 1) % d) hLen_γ
    have h1 : V_γ[(n + 1) % V_γ.length]'(Nat.mod_lt _ (by rw [hLen_γ]; exact hM_pos)) =
        π_1 (W[(n + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
      have hg := hGet_γ ((n + 1) % M) (Nat.mod_lt _ hM_pos)
      rw [← hg]
      congr 1
    rw [h0, h1, ← hSubEdge_π ⟨n, hn⟩]

  have hEdge_γ : plEdgeUnion V_γ = π_1 '' plEdgeUnion U := by
    rw [← hEdgeW_eq_U]
    ext q
    simp only [plEdgeUnion, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨i, hq⟩
      have hi_M : i.val < M := by rw [← hLen_γ]; exact i.isLt
      rw [hEdge_γ_n i.val hi_M] at hq
      rcases hq with ⟨z, hz, rfl⟩
      exact ⟨z, ⟨⟨i.val, hi_M⟩, hz⟩, rfl⟩
    · rintro ⟨z, ⟨k, hz⟩, rfl⟩
      let i : Fin V_γ.length := ⟨k.val, by rw [hLen_γ]; exact k.isLt⟩
      refine ⟨i, ?_⟩
      rw [hEdge_γ_n k.val k.isLt]
      exact Set.mem_image_of_mem _ hz

  have hBdry_γ : plEdgeUnion V_γ ⊆ plCubeBdry 1 := by
    rw [hEdge_γ]
    rintro _ ⟨z, hz, rfl⟩
    exact hPi_bdry z hz

  have hInj_π_W : Set.InjOn π_1 (plEdgeUnion W) := by
    rwa [hEdgeW_eq_U]

  have hVert_in_W : ∀ k : Fin M, W[k.val]'k.isLt ∈ plEdgeUnion W := by
    intro k
    rw [plEdgeUnion]
    exact Set.mem_iUnion.mpr ⟨k, left_mem_segment ℝ _ _⟩

  have hEdge_sub_W : ∀ k : Fin M,
      segment ℝ (W[k.val]'k.isLt) (W[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)) ⊆ plEdgeUnion W := by
    intro k z hz
    rw [plEdgeUnion]
    exact Set.mem_iUnion.mpr ⟨k, hz⟩

  have hSimp_γ : SegmentSimple V_γ := by
    refine ⟨by rw [hLen_γ]; exact hM3, ?_, ?_, ?_⟩
    · intro i
      have hi_M : i.val < M := by rw [← hLen_γ]; exact i.isLt
      let k : Fin M := ⟨i.val, hi_M⟩
      let k' : Fin M := ⟨(i.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      have h0 : V_γ[i.val]'i.isLt = π_1 (W[k.val]'k.isLt) := hGet_γ i.val hi_M
      have hmod : (i.val + 1) % V_γ.length = k'.val :=
        congrArg (fun d => (i.val + 1) % d) hLen_γ
      have h1 : V_γ[(i.val + 1) % V_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          π_1 (W[k'.val]'k'.isLt) := by
        rw [← hGet_γ k'.val k'.isLt]
        congr 1
      rw [h0, h1]
      intro hEq
      exact hSimpW.2.1 k (hInj_π_W (hVert_in_W k) (hVert_in_W k') hEq)
    · intro i q hq
      have hi_M : i.val < M := by rw [← hLen_γ]; exact i.isLt
      let k : Fin M := ⟨i.val, hi_M⟩
      let k' : Fin M := ⟨(i.val + 1) % M, Nat.mod_lt _ hM_pos⟩
      have hmod1 : (i.val + 1) % V_γ.length = k'.val :=
        congrArg (fun d => (i.val + 1) % d) hLen_γ
      have hmod2 : (i.val + 2) % V_γ.length = (k'.val + 1) % V_γ.length := by
        calc (i.val + 2) % V_γ.length
            = ((i.val + 1) % V_γ.length + 1) % V_γ.length := by rw [Nat.mod_add_mod]
          _ = (k'.val + 1) % V_γ.length := by rw [hmod1]
      have hq1 : q ∈ π_1 '' segment ℝ (W[k.val]'k.isLt) (W[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
        have h := hq.1
        rwa [hEdge_γ_n i.val hi_M] at h
      have hq2 : q ∈ π_1 '' segment ℝ (W[k'.val]'k'.isLt) (W[(k'.val + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
        have hq2' : q ∈ segment ℝ (V_γ[k'.val]'(by rw [hLen_γ]; exact k'.isLt))
            (V_γ[(k'.val + 1) % V_γ.length]'(Nat.mod_lt _ (by rw [hLen_γ]; exact hM_pos))) := by
          have heq_a : V_γ[k'.val]'(by rw [hLen_γ]; exact k'.isLt) =
              V_γ[(i.val + 1) % V_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
            congr 1
            exact hmod1.symm
          have heq_b : V_γ[(k'.val + 1) % V_γ.length]'(Nat.mod_lt _ (by rw [hLen_γ]; exact hM_pos)) =
              V_γ[(i.val + 2) % V_γ.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) := by
            congr 1
            exact hmod2.symm
          rw [heq_a, heq_b]
          exact hq.2
        rwa [hEdge_γ_n k'.val k'.isLt] at hq2'
      rcases hq1 with ⟨z₁, hz₁, rfl⟩
      rcases hq2 with ⟨z₂, hz₂, hEq⟩
      have hz_eq : z₁ = z₂ := hInj_π_W (hEdge_sub_W k hz₁) (hEdge_sub_W k' hz₂) hEq.symm
      subst hz_eq
      have hz₂' : z₁ ∈ segment ℝ (W[(k.val + 1) % M]'(Nat.mod_lt _ hM_pos))
          (W[(k.val + 2) % M]'(Nat.mod_lt _ hM_pos)) := by
        have hmod_k2 : (k'.val + 1) % M = (k.val + 2) % M := by
          dsimp only [k', k]
          rw [Nat.mod_add_mod]
        have heq_w : W[(k.val + 2) % M]'(Nat.mod_lt _ hM_pos) =
            W[(k'.val + 1) % M]'(Nat.mod_lt _ hM_pos) := by
          congr 1
          exact hmod_k2.symm
        rw [heq_w]
        exact hz₂
      have hz_pin : z₁ = W[k'.val]'k'.isLt :=
        Set.mem_singleton_iff.mp (hSimpW.2.2.1 k ⟨hz₁, hz₂'⟩)
      rw [Set.mem_singleton_iff, hz_pin, ← hGet_γ k'.val k'.isLt]
      congr 1
      exact hmod1.symm
    · intro i j hij hij1 hj1i
      have hi_M : i.val < M := by rw [← hLen_γ]; exact i.isLt
      have hj_M : j.val < M := by rw [← hLen_γ]; exact j.isLt
      let k₁ : Fin M := ⟨i.val, hi_M⟩
      let k₂ : Fin M := ⟨j.val, hj_M⟩
      rw [Set.disjoint_left]
      intro q hq₁ hq₂
      rw [hEdge_γ_n i.val hi_M] at hq₁
      rw [hEdge_γ_n j.val hj_M] at hq₂
      rcases hq₁ with ⟨z₁, hz₁, rfl⟩
      rcases hq₂ with ⟨z₂, hz₂, hEq⟩
      have hz_eq : z₁ = z₂ := hInj_π_W (hEdge_sub_W k₁ hz₁) (hEdge_sub_W k₂ hz₂) hEq.symm
      subst hz_eq
      have hk12 : k₁.val ≠ k₂.val := hij
      have hk12_s : (k₁.val + 1) % M ≠ k₂.val := by
        intro h
        exact hij1 ((congrArg (fun d => (i.val + 1) % d) hLen_γ).trans h)
      have hk21_s : (k₂.val + 1) % M ≠ k₁.val := by
        intro h
        exact hj1i ((congrArg (fun d => (j.val + 1) % d) hLen_γ).trans h)
      exact Set.disjoint_left.mp (hSimpW.2.2.2 k₁ k₂ hk12 hk12_s hk21_s) hz₁ hz₂

  
  have hConeSlice :
      {y : R3 | y - p ∈ closedCube3 ρ} ∩
        {y : R3 | ∃ i < U.length,
          y ∈ annTriSet (p, U.getD (i % U.length) 0, U.getD ((i + 1) % U.length) 0)} =
      {y : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, y = p + (s * ρ) • q} := by
    change {y : R3 | y - p ∈ closedCube3 ρ} ∩
        {y : R3 | ∃ i < L, y ∈ annTriSet (p, u i, u (i + 1))} =
      {y : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, y = p + (s * ρ) • q}
    rw [hStar_join]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hy_cube, z, hz_rim, ⟨a, b, _, hb, hab, hy_eq⟩⟩
      have hy_sub : y - p = b • (z - p) := by
        calc y - p = (a • p + b • z) - (a + b) • p := by rw [hy_eq, hab, one_smul]
          _ = b • (z - p) := by rw [add_smul, smul_sub]; abel
      have hb_coord : ∀ j : Fin 3, b * |z j - p j| ≤ ρ := by
        intro j
        have hj : |(y - p) j| ≤ ρ := hy_cube j
        rw [hy_sub] at hj
        simpa only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg hb] using hj
      have hb_lam : b * lam z ≤ ρ := by
        have hMax : lam z = |z 0 - p 0| ∨ lam z = |z 1 - p 1| ∨ lam z = |z 2 - p 2| := by
          dsimp only [lam]
          rcases max_choice (|z 0 - p 0|) (max (|z 1 - p 1|) (|z 2 - p 2|)) with h0 | h12
          · exact Or.inl h0
          · rcases max_choice (|z 1 - p 1|) (|z 2 - p 2|) with h1 | h2
            · exact Or.inr (Or.inl (h12.trans h1))
            · exact Or.inr (Or.inr (h12.trans h2))
        rcases hMax with h0 | h1 | h2
        · rw [h0]; exact hb_coord 0
        · rw [h1]; exact hb_coord 1
        · rw [h2]; exact hb_coord 2
      have hl_pos : 0 < lam z := hLam_pos_rim hz_rim
      let s : ℝ := (b * lam z) / ρ
      have hs0 : 0 ≤ s := div_nonneg (mul_nonneg hb (le_of_lt hl_pos)) (le_of_lt hρ_pos)
      have hs1 : s ≤ 1 := (div_le_one hρ_pos).mpr hb_lam
      have hq_mem : π_1 z ∈ plEdgeUnion V_γ := by
        rw [hEdge_γ]
        exact Set.mem_image_of_mem _ hz_rim
      refine ⟨s, ⟨hs0, hs1⟩, π_1 z, hq_mem, ?_⟩
      have hsρ : s * ρ = b * lam z := div_mul_cancel₀ (b * lam z) (ne_of_gt hρ_pos)
      dsimp only [π_1]
      rw [hsρ, smul_smul, mul_inv_cancel_right₀ (ne_of_gt hl_pos), ← hy_sub, add_sub_cancel]
    · rintro ⟨s, ⟨hs0, hs1⟩, q, hq_mem, rfl⟩
      have hq_cube : q ∈ closedCube3 1 := (hBdry_γ hq_mem).1
      have hsρ_nn : 0 ≤ s * ρ := mul_nonneg hs0 (le_of_lt hρ_pos)
      have hsρ_le : s * ρ ≤ ρ := by nlinarith
      refine ⟨?_, ?_⟩
      · intro j
        rw [add_sub_cancel_left]
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hsρ_nn]
        calc (s * ρ) * |q j| ≤ (s * ρ) * 1 :=
              mul_le_mul_of_nonneg_left (hq_cube j) hsρ_nn
          _ = s * ρ := mul_one _
          _ ≤ ρ := hsρ_le
      · rw [hEdge_γ] at hq_mem
        rcases hq_mem with ⟨z, hz_rim, rfl⟩
        have h2ρ_le : 2 * ρ ≤ lam z := hClear z hz_rim
        have hl_pos : 0 < lam z := by linarith
        let b : ℝ := (s * ρ) / lam z
        let a : ℝ := 1 - b
        have hb0 : 0 ≤ b := div_nonneg hsρ_nn (le_of_lt hl_pos)
        have hb1 : b ≤ 1 := (div_le_one hl_pos).mpr (by linarith)
        have ha0 : 0 ≤ a := sub_nonneg.mpr hb1
        refine ⟨z, hz_rim, ⟨a, b, ha0, hb0, sub_add_cancel 1 b, ?_⟩⟩
        ext j
        dsimp only [a, b, π_1]
        simp [div_eq_mul_inv]
        ring

  exact ⟨ρ, V_γ, hρ_pos, hCube_sub_Oamb, hCube_disj, hSimp_γ, hBdry_γ, hConeSlice⟩


theorem csus_tsl_cube_cone_chambers_and_halfball : ∀ (p : R3) (ρ ε_p : ℝ) (F_core : Set R3) (V_γ : List R3) (α_hat α_hat_inv : R3 → R3),
      0 < ρ →
      (ε_p = 1 ∨ ε_p = -1) →
      ({y : R3 | y - p ∈ closedCube3 ρ} ∩ F_core =
        {y : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, y = p + (s * ρ) • q}) →
      IsPLHomeoOn (closedCube3 1) (closedCube3 1) α_hat α_hat_inv →
      α_hat '' openCube3 1 = openCube3 1 →
      α_hat '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} =
        {z : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, z = s • q} →
      (let V_p : Set R3 := {y : R3 | y - p ∈ openCube3 ρ}
       let U_pos : Set R3 := {y : R3 | y ∈ V_p ∧ 0 < ε_p * (α_hat_inv (ρ⁻¹ • (y - p))) 1}
       let U_neg : Set R3 := {y : R3 | y ∈ V_p ∧ ε_p * (α_hat_inv (ρ⁻¹ • (y - p))) 1 < 0}
       IsOpen V_p ∧ p ∈ V_p ∧ Convex ℝ V_p ∧
       IsOpen U_pos ∧ IsOpen U_neg ∧ Disjoint U_pos U_neg ∧
       U_pos ⊆ V_p ∧ U_neg ⊆ V_p ∧
       V_p \ F_core = U_pos ∪ U_neg ∧
       (∃ (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
         y_pos ∈ U_pos ∧ ContinuousOn H_pos (Set.Icc (0 : ℝ) 1 ×ˢ U_pos) ∧
         (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_pos, H_pos (s, y) ∈ U_pos) ∧
         (∀ y ∈ U_pos, H_pos (0, y) = y ∧ H_pos (1, y) = y_pos) ∧
         y_neg ∈ U_neg ∧ ContinuousOn H_neg (Set.Icc (0 : ℝ) 1 ×ˢ U_neg) ∧
         (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_neg, H_neg (s, y) ∈ U_neg) ∧
         (∀ y ∈ U_neg, H_neg (0, y) = y ∧ H_neg (1, y) = y_neg)) ∧
       (∀ q ∈ V_p ∩ F_core, ∀ ν : R3, ν ≠ 0 → ∀ r_q : ℝ, 0 < r_q →
         Metric.ball q r_q ⊆ V_p →
         Metric.ball q r_q ∩ F_core = {y : R3 | y ∈ Metric.ball q r_q ∧ inner ℝ ν (y - q) = 0} →
         (((∀ y ∈ Metric.ball q r_q, 0 < inner ℝ ν (y - q) → y ∈ U_pos) ∧
           (∀ y ∈ Metric.ball q r_q, inner ℝ ν (y - q) < 0 → y ∈ U_neg)) ∨
          ((∀ y ∈ Metric.ball q r_q, 0 < inner ℝ ν (y - q) → y ∈ U_neg) ∧
           (∀ y ∈ Metric.ball q r_q, inner ℝ ν (y - q) < 0 → y ∈ U_pos))))) :=
by
  intro p ρ ε_p F_core V_γ α_hat α_hat_inv hρ_pos hε_p hCone_F hHomeo hαOpen hαEq
  dsimp only
  let V_p : Set R3 := {y : R3 | y - p ∈ openCube3 ρ}
  let U_pos : Set R3 := {y : R3 | y ∈ V_p ∧ 0 < ε_p * (α_hat_inv (ρ⁻¹ • (y - p))) 1}
  let U_neg : Set R3 := {y : R3 | y ∈ V_p ∧ ε_p * (α_hat_inv (ρ⁻¹ • (y - p))) 1 < 0}
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hρ_inv_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ_pos
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hOpen_sub_cl : ∀ {B : ℝ}, openCube3 B ⊆ closedCube3 B :=
    fun hx i => le_of_lt (hx i)
  have hmkR3 : ∀ a b c : ℝ,
      (BraidClosure.mkR3 a b c) 0 = a ∧
      (BraidClosure.mkR3 a b c) 1 = b ∧
      (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c
    simp [BraidClosure.mkR3]
  
  have hOpen_Vp : IsOpen V_p := by
    have hEq : V_p = ⋂ i : Fin 3, {y : R3 | |(y - p) i| < ρ} := by
      ext y
      simp [V_p, openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (((hCont_coord i).comp (continuous_id.sub continuous_const)).abs) continuous_const
  have hp_Vp : p ∈ V_p := by
    intro i
    simp [sub_self, hρ_pos]
  have hConv_open : ∀ {B : ℝ}, 0 < B → Convex ℝ (openCube3 B) := by
    intro B _hB x hx y hy a b ha hb hab i
    have hcoord : (a • x + b • y) i = a * x i + b * y i := by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hcoord]
    have htri : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
      calc |a * x i + b * y i|
          ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = |a| * |x i| + |b| * |y i| := by rw [abs_mul, abs_mul]
        _ = a * |x i| + b * |y i| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith [hy i]
    · have h1 : a * |x i| < a * B := mul_lt_mul_of_pos_left (hx i) ha_pos
      have h2 : b * |y i| ≤ b * B := mul_le_mul_of_nonneg_left (le_of_lt (hy i)) hb
      have h3 : a * B + b * B = B := by
        calc a * B + b * B = (a + b) * B := by ring
          _ = B := by rw [hab, one_mul]
      linarith
  have hConv_open1 : Convex ℝ (openCube3 1) := hConv_open zero_lt_one
  have hAffine_sub : ∀ (x y z : R3) (a b : ℝ), a + b = 1 →
      (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
    intro x y z a b hab
    calc (a • x + b • y) - z
        = (a • x + b • y) - (1 : ℝ) • z := by rw [one_smul]
      _ = (a • x + b • y) - (a + b) • z := by rw [hab]
      _ = (a • x + b • y) - (a • z + b • z) := by rw [add_smul]
      _ = a • (x - z) + b • (y - z) := by rw [smul_sub, smul_sub]; abel
  have hConv_Vp : Convex ℝ V_p := by
    intro x hx y hy a b ha hb hab
    change (a • x + b • y) - p ∈ openCube3 ρ
    rw [hAffine_sub x y p a b hab]
    exact hConv_open hρ_pos hx hy ha hb hab
  let g : R3 → R3 := fun y => ρ⁻¹ • (y - p)
  let h : R3 → R3 := fun z => p + ρ • z
  have hCont_g : Continuous g :=
    ((continuous_id'.sub (continuous_const : Continuous (fun _ : R3 => p))).const_smul ρ⁻¹)
  have hMaps_g_open : ∀ {y : R3}, y ∈ V_p → g y ∈ openCube3 1 := by
    intro y hy i
    have hcoord : |(g y) i| = ρ⁻¹ * |(y - p) i| := by
      simp [g, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ_inv_pos]
    rw [hcoord]
    calc ρ⁻¹ * |(y - p) i|
        < ρ⁻¹ * ρ := mul_lt_mul_of_pos_left (hy i) hρ_inv_pos
      _ = 1 := inv_mul_cancel₀ hρ_ne
  have hMaps_h_Vp : ∀ {z : R3}, z ∈ openCube3 1 → h z ∈ V_p := by
    intro z hz i
    change |((p + ρ • z) - p) i| < ρ
    rw [add_sub_cancel_left]
    have hcoord : |(ρ • z) i| = ρ * |z i| := by
      simp [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ_pos]
    rw [hcoord]
    calc ρ * |z i| < ρ * 1 := mul_lt_mul_of_pos_left (hz i) hρ_pos
      _ = ρ := mul_one ρ
  have hg_h : ∀ z : R3, g (h z) = z := by
    intro z
    dsimp only [g, h]
    rw [add_sub_cancel_left, inv_smul_smul₀ hρ_ne]
  have hh_g : ∀ y : R3, h (g y) = y := by
    intro y
    dsimp only [g, h]
    rw [smul_inv_smul₀ hρ_ne, add_sub_cancel]
  
  rcases hHomeo with ⟨⟨hCont_α, _⟩, ⟨hCont_αinv, _⟩, _hMaps_α_cl, hMaps_αinv_cl, hLeft_α, hRight_α⟩
  have hα_open : ∀ {x : R3}, x ∈ openCube3 1 → α_hat x ∈ openCube3 1 := by
    intro x hx
    rw [← hαOpen]
    exact Set.mem_image_of_mem α_hat hx
  have hαinv_open : ∀ {z : R3}, z ∈ openCube3 1 → α_hat_inv z ∈ openCube3 1 := by
    intro z hz
    have hz' : z ∈ α_hat '' openCube3 1 := by rwa [hαOpen]
    rcases hz' with ⟨x, hx_open, rfl⟩
    rw [hLeft_α x (hOpen_sub_cl hx_open)]
    exact hx_open
  have hEqSlice_iff : ∀ {z : R3}, z ∈ closedCube3 1 →
      (z ∈ α_hat '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} ↔ (α_hat_inv z) 1 = 0) := by
    intro z hz
    constructor
    · rintro ⟨x, ⟨hx_cl, hx1⟩, rfl⟩
      rw [hLeft_α x hx_cl]
      exact hx1
    · intro hz1
      exact ⟨α_hat_inv z, ⟨hMaps_αinv_cl hz, hz1⟩, hRight_α z hz⟩
  have hF_iff : ∀ y ∈ V_p, y ∈ F_core ↔ (α_hat_inv (g y)) 1 = 0 := by
    intro y hy
    have hy_cl : y - p ∈ closedCube3 ρ := hOpen_sub_cl hy
    have hgy_cl : g y ∈ closedCube3 1 := hOpen_sub_cl (hMaps_g_open hy)
    constructor
    · intro hyF
      have hy_inter : y ∈ {w : R3 | w - p ∈ closedCube3 ρ} ∩ F_core := ⟨hy_cl, hyF⟩
      rw [hCone_F] at hy_inter
      rcases hy_inter with ⟨s, hs, q, hq, hy_eq⟩
      have hy_h : y = h (s • q) := by
        dsimp only [h]
        rw [hy_eq, mul_comm s ρ, mul_smul]
      have hgy_sq : g y = s • q := by
        rw [hy_h, hg_h]
      have hgy_cone : g y ∈ {z : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, z = s • q} :=
        ⟨s, hs, q, hq, hgy_sq⟩
      rw [← hαEq] at hgy_cone
      exact (hEqSlice_iff hgy_cl).mp hgy_cone
    · intro h0
      have hgy_cone : g y ∈ α_hat '' {x : R3 | x ∈ closedCube3 1 ∧ x 1 = 0} :=
        (hEqSlice_iff hgy_cl).mpr h0
      rw [hαEq] at hgy_cone
      rcases hgy_cone with ⟨s, hs, q, hq, hgy_sq⟩
      have hy_eq : y = p + (s * ρ) • q := by
        calc y = h (g y) := (hh_g y).symm
          _ = p + ρ • (s • q) := by dsimp only [h]; rw [hgy_sq]
          _ = p + (s * ρ) • q := by rw [← mul_smul, mul_comm ρ s]
      have hy_inter : y ∈ {w : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, w = p + (s * ρ) • q} :=
        ⟨s, hs, q, hq, hy_eq⟩
      rw [← hCone_F] at hy_inter
      exact hy_inter.2
  
  let U_of : ℝ → Set R3 := fun σ => {y : R3 | y ∈ V_p ∧ 0 < σ * (α_hat_inv (g y)) 1}
  have hCont_inv_g : ContinuousOn (fun y : R3 => α_hat_inv (g y)) V_p :=
    hCont_αinv.comp hCont_g.continuousOn (fun _ hy => hOpen_sub_cl (hMaps_g_open hy))
  have hOpen_Uof : ∀ σ : ℝ, IsOpen (U_of σ) := by
    intro σ
    let ϕ_σ : R3 → ℝ := fun y => σ * (α_hat_inv (g y)) 1
    have hCont_ϕ : ContinuousOn ϕ_σ V_p :=
      (continuousOn_const : ContinuousOn (fun _ : R3 => σ) V_p).mul
        ((hCont_coord 1).comp_continuousOn hCont_inv_g)
    have hEq : U_of σ = V_p ∩ ϕ_σ ⁻¹' Set.Ioi (0 : ℝ) := rfl
    rw [hEq]
    exact hCont_ϕ.isOpen_inter_preimage hOpen_Vp isOpen_Ioi
  have hUpos_eq : U_pos = U_of ε_p := rfl
  have hUneg_eq : U_neg = U_of (-ε_p) := by
    ext y
    simp only [U_neg, U_of, g, Set.mem_ofPred_eq, neg_mul, Left.neg_pos_iff]
  have hOpen_Upos : IsOpen U_pos := hOpen_Uof ε_p
  have hOpen_Uneg : IsOpen U_neg := by
    rw [hUneg_eq]
    exact hOpen_Uof (-ε_p)
  have hUpos_sub : U_pos ⊆ V_p := fun _ hy => hy.1
  have hUneg_sub : U_neg ⊆ V_p := fun _ hy => hy.1
  have hDisj_U : Disjoint U_pos U_neg := by
    rw [Set.disjoint_left]
    intro y hp hn
    linarith [hp.2, hn.2]
  have hε_ne : ε_p ≠ 0 := by
    rcases hε_p with rfl | rfl <;> norm_num
  have hVp_diff : V_p \ F_core = U_pos ∪ U_neg := by
    ext y
    constructor
    · rintro ⟨hy_Vp, hy_nF⟩
      have h1_ne : (α_hat_inv (g y)) 1 ≠ 0 :=
        fun h0 => hy_nF ((hF_iff y hy_Vp).mpr h0)
      have hprod_ne : ε_p * (α_hat_inv (g y)) 1 ≠ 0 := mul_ne_zero hε_ne h1_ne
      rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
      · exact Or.inr ⟨hy_Vp, hlt⟩
      · exact Or.inl ⟨hy_Vp, hgt⟩
    · intro hy_union
      rcases hy_union with ⟨hy_Vp, hgt⟩ | ⟨hy_Vp, hlt⟩
      · refine ⟨hy_Vp, fun hyF => ?_⟩
        have h0 : (α_hat_inv (g y)) 1 = 0 := (hF_iff y hy_Vp).mp hyF
        change 0 < ε_p * (α_hat_inv (g y)) 1 at hgt
        rw [h0, mul_zero] at hgt
        exact lt_irrefl 0 hgt
      · refine ⟨hy_Vp, fun hyF => ?_⟩
        have h0 : (α_hat_inv (g y)) 1 = 0 := (hF_iff y hy_Vp).mp hyF
        change ε_p * (α_hat_inv (g y)) 1 < 0 at hlt
        rw [h0, mul_zero] at hlt
        exact lt_irrefl 0 hlt
  
  have hContract : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∃ (y_σ : R3) (H_σ : ℝ × R3 → R3),
        y_σ ∈ U_of σ ∧
        ContinuousOn H_σ (Set.Icc (0 : ℝ) 1 ×ˢ U_of σ) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_of σ, H_σ (s, y) ∈ U_of σ) ∧
        (∀ y ∈ U_of σ, H_σ (0, y) = y ∧ H_σ (1, y) = y_σ) := by
    intro σ hσ
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let x_σ : R3 := BraidClosure.mkR3 0 ((1 / 2 : ℝ) * σ) 0
    have hx_σ_coords := hmkR3 0 ((1 / 2 : ℝ) * σ) 0
    have hx_σ_open : x_σ ∈ openCube3 1 := by
      intro i
      fin_cases i
      · change |x_σ 0| < 1
        rw [hx_σ_coords.1]; norm_num
      · change |x_σ 1| < 1
        rw [hx_σ_coords.2.1, abs_mul, hσ_abs]; norm_num
      · change |x_σ 2| < 1
        rw [hx_σ_coords.2.2]; norm_num
    have hσ_x1 : σ * x_σ 1 = 1 / 2 := by
      rw [hx_σ_coords.2.1]
      calc σ * (1 / 2 * σ) = (1 / 2) * (σ * σ) := by ring
        _ = 1 / 2 := by rw [hσ_sq, mul_one]
    let y_σ : R3 := h (α_hat x_σ)
    have hy_σ_mem : y_σ ∈ U_of σ := by
      have hα_x : α_hat x_σ ∈ openCube3 1 := hα_open hx_σ_open
      have hy_Vp : y_σ ∈ V_p := hMaps_h_Vp hα_x
      refine ⟨hy_Vp, ?_⟩
      have hinv_eq : α_hat_inv (g y_σ) = x_σ := by
        dsimp only [y_σ]
        rw [hg_h, hLeft_α x_σ (hOpen_sub_cl hx_σ_open)]
      rw [hinv_eq, hσ_x1]
      norm_num
    let Φ_seg : ℝ × R3 → R3 := fun w => (1 - w.1) • α_hat_inv (g w.2) + w.1 • x_σ
    let H_σ : ℝ × R3 → R3 := fun w => h (α_hat (Φ_seg w))
    have hSeg_open : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_of σ, Φ_seg (s, y) ∈ openCube3 1 := by
      intro s hs y hy
      have hs0 : 0 ≤ s := hs.1
      have h1s : 0 ≤ 1 - s := by linarith [hs.2]
      have hx_open : α_hat_inv (g y) ∈ openCube3 1 := hαinv_open (hMaps_g_open hy.1)
      exact hConv_open1 hx_open hx_σ_open h1s hs0 (by ring)
    have hSeg_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_of σ, 0 < σ * (Φ_seg (s, y)) 1 := by
      intro s hs y hy
      have hs0 : 0 ≤ s := hs.1
      have hs1 : s ≤ 1 := hs.2
      have hy_pos : 0 < σ * (α_hat_inv (g y)) 1 := hy.2
      have hcoord : (Φ_seg (s, y)) 1 = (1 - s) * (α_hat_inv (g y)) 1 + s * x_σ 1 := by
        simp [Φ_seg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hcalc : σ * (Φ_seg (s, y)) 1 = (1 - s) * (σ * (α_hat_inv (g y)) 1) + (1 / 2) * s := by
        calc σ * (Φ_seg (s, y)) 1
            = (1 - s) * (σ * (α_hat_inv (g y)) 1) + s * (σ * x_σ 1) := by rw [hcoord]; ring
          _ = (1 - s) * (σ * (α_hat_inv (g y)) 1) + (1 / 2) * s := by rw [hσ_x1]; ring
      rw [hcalc]
      rcases eq_or_lt_of_le hs1 with rfl | hslt
      · norm_num
      · have h1s_pos : 0 < 1 - s := by linarith
        nlinarith [mul_pos h1s_pos hy_pos]
    have hMaps_H : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U_of σ, H_σ (s, y) ∈ U_of σ := by
      intro s hs y hy
      have hx_s : Φ_seg (s, y) ∈ openCube3 1 := hSeg_open s hs y hy
      have hα_s : α_hat (Φ_seg (s, y)) ∈ openCube3 1 := hα_open hx_s
      refine ⟨hMaps_h_Vp hα_s, ?_⟩
      dsimp only [H_σ]
      rw [hg_h, hLeft_α (Φ_seg (s, y)) (hOpen_sub_cl hx_s)]
      exact hSeg_pos s hs y hy
    let Ω : Set (ℝ × R3) := Set.Icc (0 : ℝ) 1 ×ˢ U_of σ
    have hCont_inv_snd : ContinuousOn (fun w : ℝ × R3 => α_hat_inv (g w.2)) Ω :=
      hCont_αinv.comp (hCont_g.comp continuous_snd).continuousOn
        (fun w hw => hOpen_sub_cl (hMaps_g_open hw.2.1))
    have hCont_Φ : ContinuousOn Φ_seg Ω :=
      ((((continuousOn_const : ContinuousOn (fun _ : ℝ × R3 => (1 : ℝ)) Ω).sub
        continuous_fst.continuousOn).smul hCont_inv_snd).add
        (continuous_fst.continuousOn.smul
          (continuousOn_const : ContinuousOn (fun _ : ℝ × R3 => x_σ) Ω)))
    have hCont_αΦ : ContinuousOn (fun w : ℝ × R3 => α_hat (Φ_seg w)) Ω :=
      hCont_α.comp hCont_Φ (fun w hw => hOpen_sub_cl (hSeg_open w.1 hw.1 w.2 hw.2))
    have hCont_H : ContinuousOn H_σ Ω :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ × R3 => p) Ω).add
        ((continuousOn_const : ContinuousOn (fun _ : ℝ × R3 => ρ) Ω).smul hCont_αΦ)
    have hEnds_H : ∀ y ∈ U_of σ, H_σ (0, y) = y ∧ H_σ (1, y) = y_σ := by
      intro y hy
      constructor
      · have hΦ0 : Φ_seg (0, y) = α_hat_inv (g y) := by
          simp [Φ_seg]
        dsimp only [H_σ]
        rw [hΦ0, hRight_α (g y) (hOpen_sub_cl (hMaps_g_open hy.1)), hh_g]
      · have hΦ1 : Φ_seg (1, y) = x_σ := by
          simp [Φ_seg]
        dsimp only [H_σ, y_σ]
        rw [hΦ1]
    exact ⟨y_σ, H_σ, hy_σ_mem, hCont_H, hMaps_H, hEnds_H⟩
  have hneg_ε : -ε_p = 1 ∨ -ε_p = -1 := by
    rcases hε_p with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by norm_num)
  obtain ⟨y_pos, H_pos, hy_pos, hCont_Hpos, hMaps_Hpos, hEnds_Hpos⟩ := hContract ε_p hε_p
  obtain ⟨y_neg, H_neg, hy_neg', hCont_Hneg', hMaps_Hneg', hEnds_Hneg'⟩ := hContract (-ε_p) hneg_ε
  rw [← hUneg_eq] at hy_neg' hCont_Hneg' hMaps_Hneg' hEnds_Hneg'
  
  have hHitBall : ∀ q ∈ V_p ∩ F_core, ∀ r_q : ℝ, 0 < r_q → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∃ w ∈ Metric.ball q r_q, w ∈ U_of σ := by
    rintro q ⟨hq_Vp, hq_F⟩ r_q hr_q σ hσ
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let x_q : R3 := α_hat_inv (g q)
    have hgq_open : g q ∈ openCube3 1 := hMaps_g_open hq_Vp
    have hx_q_open : x_q ∈ openCube3 1 := hαinv_open hgq_open
    have hx_q1 : x_q 1 = 0 := (hF_iff q hq_Vp).mp hq_F
    have hh_α_xq : h (α_hat x_q) = q := by
      dsimp only [x_q]
      rw [hRight_α (g q) (hOpen_sub_cl hgq_open), hh_g]
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    have he₁ : e₁ 0 = 0 ∧ e₁ 1 = 1 ∧ e₁ 2 = 0 := hmkR3 0 1 0
    let ξ : ℝ → R3 := fun t => x_q + (t * σ) • e₁
    let Γ : ℝ → R3 := fun t => h (α_hat (ξ t))
    have hξ_open : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ξ t ∈ openCube3 1 := by
      intro t ht i
      have ht0 : 0 ≤ t := ht.1
      have ht_half : t ≤ 1 / 2 := ht.2
      fin_cases i
      · change |(ξ t) 0| < 1
        have hc : (ξ t) 0 = x_q 0 := by
          simp [ξ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₁.1]
        rw [hc]
        exact hx_q_open 0
      · change |(ξ t) 1| < 1
        have hc : (ξ t) 1 = t * σ := by
          simp [ξ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₁.2.1, hx_q1]
        rw [hc, abs_mul, abs_of_nonneg ht0, hσ_abs]
        linarith
      · change |(ξ t) 2| < 1
        have hc : (ξ t) 2 = x_q 2 := by
          simp [ξ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₁.2.2]
        rw [hc]
        exact hx_q_open 2
    have hCont_ξ : Continuous ξ :=
      (continuous_const : Continuous (fun _ : ℝ => x_q)).add
        ((continuous_id'.mul (continuous_const : Continuous (fun _ : ℝ => σ))).smul
          (continuous_const : Continuous (fun _ : ℝ => e₁)))
    have hCont_αξ : ContinuousOn (fun t : ℝ => α_hat (ξ t)) (Set.Icc (0 : ℝ) (1 / 2)) :=
      hCont_α.comp hCont_ξ.continuousOn (fun t ht => hOpen_sub_cl (hξ_open t ht))
    have hCont_Γ : ContinuousOn Γ (Set.Icc (0 : ℝ) (1 / 2)) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ => p) _).add
        ((continuousOn_const : ContinuousOn (fun _ : ℝ => ρ) _).smul hCont_αξ)
    have hΓ0 : Γ 0 = q := by
      have hξ0 : ξ 0 = x_q := by simp [ξ]
      dsimp only [Γ]
      rw [hξ0, hh_α_xq]
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.continuousOn_iff.mp hCont_Γ 0 ⟨le_rfl, by norm_num⟩ r_q hr_q
    let t₀ : ℝ := min (δ / 2) (1 / 2)
    have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by norm_num)
    have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_of_lt ht₀_pos, min_le_right _ _⟩
    have ht₀_dist : dist t₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      have hle : t₀ ≤ δ / 2 := min_le_left _ _
      linarith
    have hΓ_ball : Γ t₀ ∈ Metric.ball q r_q := by
      rw [Metric.mem_ball, ← hΓ0]
      exact hδ_ball t₀ ht₀_Icc ht₀_dist
    have hΓ_Uof : Γ t₀ ∈ U_of σ := by
      have hξ_t₀ : ξ t₀ ∈ openCube3 1 := hξ_open t₀ ht₀_Icc
      refine ⟨hMaps_h_Vp (hα_open hξ_t₀), ?_⟩
      dsimp only [Γ]
      rw [hg_h, hLeft_α (ξ t₀) (hOpen_sub_cl hξ_t₀)]
      have hc1 : (ξ t₀) 1 = t₀ * σ := by
        simp [ξ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₁.2.1, hx_q1]
      rw [hc1]
      have hprod : σ * (t₀ * σ) = t₀ := by
        calc σ * (t₀ * σ) = t₀ * (σ * σ) := by ring
          _ = t₀ := by rw [hσ_sq, mul_one]
      rw [hprod]
      exact ht₀_pos
    exact ⟨Γ t₀, hΓ_ball, hΓ_Uof⟩
  
  refine ⟨hOpen_Vp, hp_Vp, hConv_Vp, hOpen_Upos, hOpen_Uneg, hDisj_U, hUpos_sub, hUneg_sub,
    hVp_diff, ⟨y_pos, y_neg, H_pos, H_neg, hy_pos, hCont_Hpos, hMaps_Hpos, hEnds_Hpos,
      hy_neg', hCont_Hneg', hMaps_Hneg', hEnds_Hneg'⟩, ?_⟩
  intro q hq ν hν r_q hr_q hBall_sub hBall_F
  let B_pos : Set R3 := {y : R3 | y ∈ Metric.ball q r_q ∧ 0 < inner ℝ ν (y - q)}
  let B_neg : Set R3 := {y : R3 | y ∈ Metric.ball q r_q ∧ inner ℝ ν (y - q) < 0}
  have hConv_Hpos : Convex ℝ {y : R3 | 0 < inner ℝ ν (y - q)} := by
    intro x hx y hy a b ha hb hab
    change 0 < inner ℝ ν ((a • x + b • y) - q)
    rw [hAffine_sub x y q a b hab, inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : 0 < inner ℝ ν (x - q) := hx
    have hy' : 0 < inner ℝ ν (y - q) := hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · nlinarith [mul_pos ha_pos hx']
  have hConv_Hneg : Convex ℝ {y : R3 | inner ℝ ν (y - q) < 0} := by
    intro x hx y hy a b ha hb hab
    change inner ℝ ν ((a • x + b • y) - q) < 0
    rw [hAffine_sub x y q a b hab, inner_add_right, inner_smul_right, inner_smul_right]
    have hx' : inner ℝ ν (x - q) < 0 := hx
    have hy' : inner ℝ ν (y - q) < 0 := hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      linarith
    · nlinarith [mul_neg_of_pos_of_neg ha_pos hx']
  have hPre_Bp : IsPreconnected B_pos := ((convex_ball q r_q).inter hConv_Hpos).isPreconnected
  have hPre_Bn : IsPreconnected B_neg := ((convex_ball q r_q).inter hConv_Hneg).isPreconnected
  have hν_norm : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  have hν_sq : 0 < inner ℝ ν ν := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  let t_star : ℝ := r_q / (2 * (‖ν‖ + 1))
  have ht_pos : 0 < t_star := by
    dsimp only [t_star]
    positivity
  have ht_norm_lt : t_star * ‖ν‖ < r_q := by
    have htD : t_star * (2 * (‖ν‖ + 1)) = r_q :=
      div_mul_cancel₀ r_q (by positivity)
    nlinarith
  let y_bp : R3 := q + t_star • ν
  let y_bn : R3 := q - t_star • ν
  have hy_bp : y_bp ∈ B_pos := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [y_bp]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      exact ht_norm_lt
    · dsimp only [y_bp]
      rw [add_sub_cancel_left, inner_smul_right]
      exact mul_pos ht_pos hν_sq
  have hy_bn : y_bn ∈ B_neg := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [y_bn]
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      exact ht_norm_lt
    · dsimp only [y_bn]
      rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right]
      linarith [mul_pos ht_pos hν_sq]
  have hBall_diff : Metric.ball q r_q \ F_core = B_pos ∪ B_neg := by
    ext y
    constructor
    · rintro ⟨hy_b, hy_nF⟩
      have hne : inner ℝ ν (y - q) ≠ 0 := by
        intro h0
        have hy_inter : y ∈ {z : R3 | z ∈ Metric.ball q r_q ∧ inner ℝ ν (z - q) = 0} := ⟨hy_b, h0⟩
        rw [← hBall_F] at hy_inter
        exact hy_nF hy_inter.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hy_b, hlt⟩
      · exact Or.inl ⟨hy_b, hgt⟩
    · intro hy_u
      rcases hy_u with ⟨hy_b, hgt⟩ | ⟨hy_b, hlt⟩
      · refine ⟨hy_b, fun hyF => ?_⟩
        have hy_inter : y ∈ Metric.ball q r_q ∩ F_core := ⟨hy_b, hyF⟩
        rw [hBall_F] at hy_inter
        linarith [hy_inter.2]
      · refine ⟨hy_b, fun hyF => ?_⟩
        have hy_inter : y ∈ Metric.ball q r_q ∩ F_core := ⟨hy_b, hyF⟩
        rw [hBall_F] at hy_inter
        linarith [hy_inter.2]
  have hUnion_sub : B_pos ∪ B_neg ⊆ U_pos ∪ U_neg := by
    rw [← hBall_diff, ← hVp_diff]
    exact fun y hy => ⟨hBall_sub hy.1, hy.2⟩
  have hBp_sub : B_pos ⊆ U_pos ∪ U_neg := fun _ hy => hUnion_sub (Or.inl hy)
  have hBn_sub : B_neg ⊆ U_pos ∪ U_neg := fun _ hy => hUnion_sub (Or.inr hy)
  have hBp_cases : B_pos ⊆ U_pos ∨ B_pos ⊆ U_neg := by
    rcases hBp_sub hy_bp with hy_u | hy_u
    · exact Or.inl (hPre_Bp.subset_left_of_subset_union hOpen_Upos hOpen_Uneg hDisj_U hBp_sub
        ⟨y_bp, hy_bp, hy_u⟩)
    · exact Or.inr (hPre_Bp.subset_right_of_subset_union hOpen_Upos hOpen_Uneg hDisj_U hBp_sub
        ⟨y_bp, hy_bp, hy_u⟩)
  have hBn_cases : B_neg ⊆ U_pos ∨ B_neg ⊆ U_neg := by
    rcases hBn_sub hy_bn with hy_u | hy_u
    · exact Or.inl (hPre_Bn.subset_left_of_subset_union hOpen_Upos hOpen_Uneg hDisj_U hBn_sub
        ⟨y_bn, hy_bn, hy_u⟩)
    · exact Or.inr (hPre_Bn.subset_right_of_subset_union hOpen_Upos hOpen_Uneg hDisj_U hBn_sub
        ⟨y_bn, hy_bn, hy_u⟩)
  obtain ⟨w_pos, hw_pos_b, hw_pos_U⟩ := hHitBall q hq r_q hr_q ε_p hε_p
  obtain ⟨w_neg, hw_neg_b, hw_neg_U⟩ := hHitBall q hq r_q hr_q (-ε_p) hneg_ε
  rw [← hUneg_eq] at hw_neg_U
  have hw_pos_union : w_pos ∈ B_pos ∪ B_neg := by
    rw [← hBall_diff]
    have hw_diff : w_pos ∈ V_p \ F_core := by
      rw [hVp_diff]
      exact Or.inl hw_pos_U
    exact ⟨hw_pos_b, hw_diff.2⟩
  have hw_neg_union : w_neg ∈ B_pos ∪ B_neg := by
    rw [← hBall_diff]
    have hw_diff : w_neg ∈ V_p \ F_core := by
      rw [hVp_diff]
      exact Or.inr hw_neg_U
    exact ⟨hw_neg_b, hw_diff.2⟩
  rcases hBp_cases with hBp_p | hBp_n <;> rcases hBn_cases with hBn_p | hBn_n
  · exfalso
    have hw_in_pos : w_neg ∈ U_pos := Set.union_subset hBp_p hBn_p hw_neg_union
    exact Set.disjoint_left.mp hDisj_U hw_in_pos hw_neg_U
  · exact Or.inl ⟨fun y hy hp => hBp_p ⟨hy, hp⟩, fun y hy hn => hBn_n ⟨hy, hn⟩⟩
  · exact Or.inr ⟨fun y hy hp => hBp_n ⟨hy, hp⟩, fun y hy hn => hBn_p ⟨hy, hn⟩⟩
  · exfalso
    have hw_in_neg : w_pos ∈ U_neg := Set.union_subset hBp_n hBn_n hw_pos_union
    exact Set.disjoint_left.mp hDisj_U hw_pos_U hw_in_neg


theorem csus_tsl_dihedral_ray_wedge_bridge : ∀ (σ_ori : ℝ) (p u_prev u_mid u_next z_star : R3) (r_z : ℝ),
      (σ_ori = 1 ∨ σ_ori = -1) →
      ¬ Collinear ℝ ({p, u_prev, u_mid} : Set R3) →
      ¬ Collinear ℝ ({p, u_mid, u_next} : Set R3) →
      annTriSet (p, u_prev, u_mid) ∩ annTriSet (p, u_mid, u_next) ⊆ segment ℝ p u_mid →
      z_star ∈ openSegment ℝ p u_mid →
      0 < r_z →
      ∃ (q_prev q_next : R3),
        q_prev ∈ Metric.ball z_star (r_z / 2) ∩ csus_tsl_triRelInt (p, u_prev, u_mid) ∧
        q_next ∈ Metric.ball z_star (r_z / 2) ∩ csus_tsl_triRelInt (p, u_mid, u_next) ∧
        ∀ (δ_prev δ_next : ℝ), 0 < δ_prev → 0 < δ_next →
          ∃ s_prev ∈ Set.Ioo (0 : ℝ) δ_prev,
          ∃ s_next ∈ Set.Ioo (0 : ℝ) δ_next,
          ∃ P_wedge : Set R3,
            IsPreconnected P_wedge ∧
            P_wedge ⊆ Metric.ball z_star r_z ∧
            q_prev + s_prev • csus_tsl_triNormal σ_ori (p, u_prev, u_mid) ∈ P_wedge ∧
            q_next + s_next • csus_tsl_triNormal σ_ori (p, u_mid, u_next) ∈ P_wedge ∧
            Disjoint P_wedge (annTriSet (p, u_prev, u_mid)) ∧
            Disjoint P_wedge (annTriSet (p, u_mid, u_next)) :=
by
  intro σ_ori p u_prev u_mid u_next z_star r_z hσ_ori hCol_prev hCol_next hInter hz_star hr_z
  have hσ_sq : σ_ori * σ_ori = 1 := by
    rcases hσ_ori with rfl | rfl <;> norm_num
  have hInner_eq : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring
  have hNormSq_eq : ∀ u : R3, ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    intro u
    rw [← real_inner_self_eq_norm_sq u, hInner_eq]
    ring
  have hCross_orth_left : ∀ x y : R3, inner ℝ (crossR3 x y) x = 0 := by
    intro x y
    rw [hInner_eq]
    simp [crossR3, BraidClosure.mkR3]
    ring
  have hCross_orth_right : ∀ x y : R3, inner ℝ (crossR3 x y) y = 0 := by
    intro x y
    rw [hInner_eq]
    simp [crossR3, BraidClosure.mkR3]
    ring
  have hCross_antisymm : ∀ x y : R3, crossR3 y x = -crossR3 x y := by
    intro x y
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hCross_norm_sq : ∀ x y : R3, ‖crossR3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y) ^ 2 := by
    intro x y
    rw [hNormSq_eq, hNormSq_eq, hNormSq_eq, hInner_eq]
    simp [crossR3, BraidClosure.mkR3]
    ring
  have hCross_double_right : ∀ x y : R3,
      crossR3 (crossR3 x y) y = (inner ℝ x y) • y - (‖y‖ ^ 2) • x := by
    intro x y
    rw [hInner_eq, hNormSq_eq]
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hBinetCauchy : ∀ x y z : R3,
      (‖crossR3 x y‖ ^ 2) • z =
        (‖y‖ ^ 2 * inner ℝ x z - inner ℝ x y * inner ℝ y z) • x +
        (‖x‖ ^ 2 * inner ℝ y z - inner ℝ x y * inner ℝ x z) • y +
        (inner ℝ (crossR3 x y) z) • crossR3 x y := by
    intro x y z
    rw [hNormSq_eq (crossR3 x y), hNormSq_eq x, hNormSq_eq y,
      hInner_eq x z, hInner_eq x y, hInner_eq y z, hInner_eq (crossR3 x y) z]
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hCross_smul : ∀ (c₁ c₂ : ℝ) (x y : R3),
      crossR3 (c₁ • x) (c₂ • y) = (c₁ * c₂) • crossR3 x y := by
    intro c₁ c₂ x y
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hCross_smul_left : ∀ (c : ℝ) (x y : R3),
      crossR3 (c • x) y = c • crossR3 x y := by
    intro c x y
    simpa using hCross_smul c 1 x y
  have hCross_add_left : ∀ x₁ x₂ y : R3,
      crossR3 (x₁ + x₂) y = crossR3 x₁ y + crossR3 x₂ y := by
    intro x₁ x₂ y
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hCross_sub_self : ∀ (c : ℝ) (x y : R3),
      crossR3 (x - c • y) y = crossR3 x y := by
    intro c x y
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  have hCombo3 : ∀ (p₀ p₁ p₂ : R3) (w₀ w₁ w₂ : ℝ),
      0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • p₀ + w₁ • p₁ + w₂ • p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) := by
    intro p₀ p₁ p₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    let s₁₂ : ℝ := w₁ + w₂
    have hs₁₂_pos : 0 < s₁₂ := by dsimp [s₁₂]; linarith
    have hs₁₂_ne : s₁₂ ≠ 0 := ne_of_gt hs₁₂_pos
    have hp₀ : p₀ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
      subset_convexHull ℝ _ (by simp)
    have hp₁ : p₁ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
      subset_convexHull ℝ _ (by simp)
    have hp₂ : p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
      subset_convexHull ℝ _ (by simp)
    have hq₁₂ : (w₁ / s₁₂) • p₁ + (w₂ / s₁₂) • p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set R3) := by
      refine (convex_convexHull ℝ ({p₀, p₁, p₂} : Set R3)) hp₁ hp₂
        (div_nonneg (le_of_lt hw₁) (le_of_lt hs₁₂_pos))
        (div_nonneg (le_of_lt hw₂) (le_of_lt hs₁₂_pos)) ?_
      dsimp [s₁₂]
      rw [← add_div, div_self hs₁₂_ne]
    have hmem : w₀ • p₀ + s₁₂ • ((w₁ / s₁₂) • p₁ + (w₂ / s₁₂) • p₂) ∈
        convexHull ℝ ({p₀, p₁, p₂} : Set R3) :=
      (convex_convexHull ℝ ({p₀, p₁, p₂} : Set R3)) hp₀ hq₁₂
        (le_of_lt hw₀) (le_of_lt hs₁₂_pos) (by dsimp [s₁₂]; linarith)
    have heq : w₀ • p₀ + s₁₂ • ((w₁ / s₁₂) • p₁ + (w₂ / s₁₂) • p₂) =
        w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs₁₂_ne, mul_div_cancel₀ _ hs₁₂_ne,
        add_assoc]
    rwa [← heq]

  have hNotSegOfPosBary : ∀ (x₀ x₁ x₂ : R3) (c₀ c₁ c₂ : ℝ),
      ¬ Collinear ℝ ({x₀, x₁, x₂} : Set R3) →
      c₀ + c₁ + c₂ = 1 →
      c₂ ≠ 0 →
      c₀ • x₀ + c₁ • x₁ + c₂ • x₂ ∉ segment ℝ x₀ x₁ := by
    intro x₀ x₁ x₂ c₀ c₁ c₂ hCol hc_sum hc₂_ne hSeg
    rcases hSeg with ⟨a, b, _, _, hab_sum, hab_eq⟩
    have h1 : (a • x₀ + b • x₁) - x₀ = b • (x₁ - x₀) := by
      calc (a • x₀ + b • x₁) - x₀
          = (a • x₀ + b • x₁) - (a + b) • x₀ := by rw [hab_sum, one_smul]
        _ = b • (x₁ - x₀) := by module
    have h2 : (c₀ • x₀ + c₁ • x₁ + c₂ • x₂) - x₀ = c₁ • (x₁ - x₀) + c₂ • (x₂ - x₀) := by
      calc (c₀ • x₀ + c₁ • x₁ + c₂ • x₂) - x₀
          = (c₀ • x₀ + c₁ • x₁ + c₂ • x₂) - (c₀ + c₁ + c₂) • x₀ := by rw [hc_sum, one_smul]
        _ = c₁ • (x₁ - x₀) + c₂ • (x₂ - x₀) := by module
    have h3 : c₂ • (x₂ - x₀) = (b - c₁) • (x₁ - x₀) := by
      have heq : b • (x₁ - x₀) = c₁ • (x₁ - x₀) + c₂ • (x₂ - x₀) := by
        rw [← h1, ← h2, hab_eq]
      calc c₂ • (x₂ - x₀)
          = (c₁ • (x₁ - x₀) + c₂ • (x₂ - x₀)) - c₁ • (x₁ - x₀) := by abel
        _ = b • (x₁ - x₀) - c₁ • (x₁ - x₀) := by rw [← heq]
        _ = (b - c₁) • (x₁ - x₀) := by rw [sub_smul]
    have hx₂ : x₂ = (c₂⁻¹ * (b - c₁)) • (x₁ - x₀) + x₀ := by
      have h4 : x₂ - x₀ = (c₂⁻¹ * (b - c₁)) • (x₁ - x₀) := by
        calc x₂ - x₀ = c₂⁻¹ • (c₂ • (x₂ - x₀)) := by rw [inv_smul_smul₀ hc₂_ne]
          _ = c₂⁻¹ • ((b - c₁) • (x₁ - x₀)) := by rw [h3]
          _ = (c₂⁻¹ * (b - c₁)) • (x₁ - x₀) := by rw [smul_smul]
      rw [← h4, sub_add_cancel]
    apply hCol
    rw [collinear_iff_of_mem (Set.mem_insert x₀ _)]
    refine ⟨x₁ - x₀, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | hx2
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · rw [Set.mem_singleton_iff] at hx2
      subst hx2
      exact ⟨c₂⁻¹ * (b - c₁), by simp [vadd_eq_add, hx₂]⟩

  have hMemTriRelInt : ∀ (p₀ p₁ p₂ : R3) (w₀ w₁ w₂ : ℝ),
      ¬ Collinear ℝ ({p₀, p₁, p₂} : Set R3) →
      0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • p₀ + w₁ • p₁ + w₂ • p₂ ∈ csus_tsl_triRelInt (p₀, p₁, p₂) := by
    intro p₀ p₁ p₂ w₀ w₁ w₂ hCol hw₀ hw₁ hw₂ hsum
    have hCol120 : ¬ Collinear ℝ ({p₁, p₂, p₀} : Set R3) := by
      have hSet : ({p₁, p₂, p₀} : Set R3) = {p₀, p₁, p₂} := by ext x; simp; tauto
      rwa [hSet]
    have hCol201 : ¬ Collinear ℝ ({p₂, p₀, p₁} : Set R3) := by
      have hSet : ({p₂, p₀, p₁} : Set R3) = {p₀, p₁, p₂} := by ext x; simp; tauto
      rwa [hSet]
    refine ⟨hCombo3 p₀ p₁ p₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum,
      hNotSegOfPosBary p₀ p₁ p₂ w₀ w₁ w₂ hCol hsum (ne_of_gt hw₂), ?_, ?_⟩
    · have heq : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = w₁ • p₁ + w₂ • p₂ + w₀ • p₀ := by abel
      rw [heq]
      exact hNotSegOfPosBary p₁ p₂ p₀ w₁ w₂ w₀ hCol120 (by linarith) (ne_of_gt hw₀)
    · have heq : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = w₂ • p₂ + w₀ • p₀ + w₁ • p₁ := by abel
      rw [heq]
      exact hNotSegOfPosBary p₂ p₀ p₁ w₂ w₀ w₁ hCol201 (by linarith) (ne_of_gt hw₁)

  rcases hz_star with ⟨a₀, b₀, ha₀_pos, hb₀_pos, hab₀_sum, hz_eq⟩
  obtain ⟨e, he_def⟩ : ∃ x : R3, x = u_mid - p := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁_def⟩ : ∃ x : R3, x = u_next - p := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂_def⟩ : ∃ x : R3, x = u_prev - p := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁_def⟩ : ∃ x : R3, x = (‖e‖ ^ 2) • a₁ - (inner ℝ a₁ e) • e := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂_def⟩ : ∃ x : R3, x = (‖e‖ ^ 2) • a₂ - (inner ℝ a₂ e) • e := ⟨_, rfl⟩

  have hz_sub_p : z_star - p = b₀ • e := by
    rw [← hz_eq, he_def]
    calc (a₀ • p + b₀ • u_mid) - p
        = (a₀ • p + b₀ • u_mid) - (a₀ + b₀) • p := by rw [hab₀_sum, one_smul]
      _ = b₀ • (u_mid - p) := by module

  have he_ne : e ≠ 0 := by
    intro he0
    have hu_eq : u_mid = p := sub_eq_zero.mp (he_def.symm.trans he0)
    apply hCol_next
    have hSet : ({p, u_mid, u_next} : Set R3) = {p, u_next} := by
      ext x; simp [hu_eq]
    rw [hSet]
    exact collinear_pair ℝ p u_next
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he_ne
  have he_norm_ne : ‖e‖ ≠ 0 := ne_of_gt he_pos
  have he_sq_pos : 0 < ‖e‖ ^ 2 := sq_pos_of_pos he_pos
  have he_sq_ne : ‖e‖ ^ 2 ≠ 0 := ne_of_gt he_sq_pos

  have hv₁_orth_e : inner ℝ v₁ e = 0 := by
    rw [hv₁_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  have hv₂_orth_e : inner ℝ v₂ e = 0 := by
    rw [hv₂_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring

  have hv₁_ne : v₁ ≠ 0 := by
    intro hv0
    have h1 : (‖e‖ ^ 2) • a₁ = (inner ℝ a₁ e) • e :=
      sub_eq_zero.mp (hv₁_def.symm.trans hv0)
    have h2 : a₁ = (inner ℝ a₁ e / ‖e‖ ^ 2) • e := by
      calc a₁ = (‖e‖ ^ 2)⁻¹ • ((‖e‖ ^ 2) • a₁) := by rw [inv_smul_smul₀ he_sq_ne]
        _ = (‖e‖ ^ 2)⁻¹ • ((inner ℝ a₁ e) • e) := by rw [h1]
        _ = (inner ℝ a₁ e / ‖e‖ ^ 2) • e := by rw [smul_smul, div_eq_inv_mul]
    have hu_next_eq : u_next = (inner ℝ a₁ e / ‖e‖ ^ 2) • e + p := by
      rw [← h2, ha₁_def, sub_add_cancel]
    have hu_mid_eq : u_mid = (1 : ℝ) • e + p := by
      rw [one_smul, he_def, sub_add_cancel]
    apply hCol_next
    rw [collinear_iff_of_mem (Set.mem_insert p _)]
    refine ⟨e, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | hx2
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [vadd_eq_add, hu_mid_eq]⟩
    · rw [Set.mem_singleton_iff] at hx2
      subst hx2
      exact ⟨inner ℝ a₁ e / ‖e‖ ^ 2, by simp [vadd_eq_add, hu_next_eq]⟩

  have hv₂_ne : v₂ ≠ 0 := by
    intro hv0
    have h1 : (‖e‖ ^ 2) • a₂ = (inner ℝ a₂ e) • e :=
      sub_eq_zero.mp (hv₂_def.symm.trans hv0)
    have h2 : a₂ = (inner ℝ a₂ e / ‖e‖ ^ 2) • e := by
      calc a₂ = (‖e‖ ^ 2)⁻¹ • ((‖e‖ ^ 2) • a₂) := by rw [inv_smul_smul₀ he_sq_ne]
        _ = (‖e‖ ^ 2)⁻¹ • ((inner ℝ a₂ e) • e) := by rw [h1]
        _ = (inner ℝ a₂ e / ‖e‖ ^ 2) • e := by rw [smul_smul, div_eq_inv_mul]
    have hu_prev_eq : u_prev = (inner ℝ a₂ e / ‖e‖ ^ 2) • e + p := by
      rw [← h2, ha₂_def, sub_add_cancel]
    have hu_mid_eq : u_mid = (1 : ℝ) • e + p := by
      rw [one_smul, he_def, sub_add_cancel]
    apply hCol_prev
    rw [collinear_iff_of_mem (Set.mem_insert p _)]
    refine ⟨e, ?_⟩
    intro x hx
    rcases hx with rfl | rfl | hx2
    · exact ⟨0, by simp⟩
    · exact ⟨inner ℝ a₂ e / ‖e‖ ^ 2, by simp [vadd_eq_add, hu_prev_eq]⟩
    · rw [Set.mem_singleton_iff] at hx2
      subst hx2
      exact ⟨1, by simp [vadd_eq_add, hu_mid_eq]⟩

  have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne
  have hv₁_norm_ne : ‖v₁‖ ≠ 0 := ne_of_gt hv₁_pos
  have hv₂_pos : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂_ne
  have hv₂_norm_ne : ‖v₂‖ ≠ 0 := ne_of_gt hv₂_pos

  let M₁ : ℝ := |inner ℝ a₁ e - ‖e‖ ^ 2| + |inner ℝ a₁ e| + 1
  let M₂ : ℝ := |inner ℝ a₂ e - ‖e‖ ^ 2| + |inner ℝ a₂ e| + 1
  have hM₁_pos : 0 < M₁ := by
    dsimp [M₁]; linarith [abs_nonneg (inner ℝ a₁ e - ‖e‖ ^ 2), abs_nonneg (inner ℝ a₁ e)]
  have hM₂_pos : 0 < M₂ := by
    dsimp [M₂]; linarith [abs_nonneg (inner ℝ a₂ e - ‖e‖ ^ 2), abs_nonneg (inner ℝ a₂ e)]

  have hu_mid_eq : u_mid = e + p := by rw [he_def, sub_add_cancel]
  have hu_next_eq : u_next = a₁ + p := by rw [ha₁_def, sub_add_cancel]
  have hu_prev_eq : u_prev = a₂ + p := by rw [ha₂_def, sub_add_cancel]

  have hStep_next : ∀ τ : ℝ, 0 < τ → τ ≤ min a₀ b₀ / (2 * M₁) →
      z_star + τ • v₁ ∈ csus_tsl_triRelInt (p, u_mid, u_next) := by
    intro τ hτ_pos hτ_le
    have hτM : τ * M₁ ≤ min a₀ b₀ / 2 := by
      have h1 : τ * (2 * M₁) ≤ min a₀ b₀ := (le_div_iff₀ (by positivity)).mp hτ_le
      linarith
    have hw₀ : 0 < a₀ + τ * (inner ℝ a₁ e - ‖e‖ ^ 2) := by
      have hbd : -M₁ < inner ℝ a₁ e - ‖e‖ ^ 2 := by
        dsimp [M₁]
        linarith [neg_abs_le (inner ℝ a₁ e - ‖e‖ ^ 2), abs_nonneg (inner ℝ a₁ e)]
      have hmul : τ * (-M₁) < τ * (inner ℝ a₁ e - ‖e‖ ^ 2) :=
        mul_lt_mul_of_pos_left hbd hτ_pos
      linarith [min_le_left a₀ b₀]
    have hw₁ : 0 < b₀ - τ * inner ℝ a₁ e := by
      have hbd : inner ℝ a₁ e < M₁ := by
        dsimp [M₁]
        linarith [le_abs_self (inner ℝ a₁ e), abs_nonneg (inner ℝ a₁ e - ‖e‖ ^ 2)]
      have hmul : τ * inner ℝ a₁ e < τ * M₁ :=
        mul_lt_mul_of_pos_left hbd hτ_pos
      linarith [min_le_right a₀ b₀]
    have hw₂ : 0 < τ * ‖e‖ ^ 2 := mul_pos hτ_pos he_sq_pos
    have hEq : z_star + τ • v₁ =
        (a₀ + τ * (inner ℝ a₁ e - ‖e‖ ^ 2)) • p +
        (b₀ - τ * inner ℝ a₁ e) • u_mid +
        (τ * ‖e‖ ^ 2) • u_next := by
      rw [← hz_eq, hv₁_def, hu_mid_eq, hu_next_eq]
      module
    rw [hEq]
    exact hMemTriRelInt p u_mid u_next _ _ _ hCol_next hw₀ hw₁ hw₂ (by linarith)

  have hStep_prev : ∀ τ : ℝ, 0 < τ → τ ≤ min a₀ b₀ / (2 * M₂) →
      z_star + τ • v₂ ∈ csus_tsl_triRelInt (p, u_prev, u_mid) := by
    intro τ hτ_pos hτ_le
    have hτM : τ * M₂ ≤ min a₀ b₀ / 2 := by
      have h1 : τ * (2 * M₂) ≤ min a₀ b₀ := (le_div_iff₀ (by positivity)).mp hτ_le
      linarith
    have hw₀ : 0 < a₀ + τ * (inner ℝ a₂ e - ‖e‖ ^ 2) := by
      have hbd : -M₂ < inner ℝ a₂ e - ‖e‖ ^ 2 := by
        dsimp [M₂]
        linarith [neg_abs_le (inner ℝ a₂ e - ‖e‖ ^ 2), abs_nonneg (inner ℝ a₂ e)]
      have hmul : τ * (-M₂) < τ * (inner ℝ a₂ e - ‖e‖ ^ 2) :=
        mul_lt_mul_of_pos_left hbd hτ_pos
      linarith [min_le_left a₀ b₀]
    have hw₁ : 0 < τ * ‖e‖ ^ 2 := mul_pos hτ_pos he_sq_pos
    have hw₂ : 0 < b₀ - τ * inner ℝ a₂ e := by
      have hbd : inner ℝ a₂ e < M₂ := by
        dsimp [M₂]
        linarith [le_abs_self (inner ℝ a₂ e), abs_nonneg (inner ℝ a₂ e - ‖e‖ ^ 2)]
      have hmul : τ * inner ℝ a₂ e < τ * M₂ :=
        mul_lt_mul_of_pos_left hbd hτ_pos
      linarith [min_le_right a₀ b₀]
    have hEq : z_star + τ • v₂ =
        (a₀ + τ * (inner ℝ a₂ e - ‖e‖ ^ 2)) • p +
        (τ * ‖e‖ ^ 2) • u_prev +
        (b₀ - τ * inner ℝ a₂ e) • u_mid := by
      rw [← hz_eq, hv₂_def, hu_mid_eq, hu_prev_eq]
      module
    rw [hEq]
    exact hMemTriRelInt p u_prev u_mid _ _ _ hCol_prev hw₀ hw₁ hw₂ (by linarith)

  obtain ⟨e_hat, he_hat_def⟩ : ∃ x : R3, x = ‖e‖⁻¹ • e := ⟨_, rfl⟩
  obtain ⟨u_hat₁, hu_hat₁_def⟩ : ∃ x : R3, x = ‖v₁‖⁻¹ • v₁ := ⟨_, rfl⟩
  obtain ⟨u_hat₂, hu_hat₂_def⟩ : ∃ x : R3, x = σ_ori • crossR3 u_hat₁ e_hat := ⟨_, rfl⟩
  obtain ⟨r_hat₂, hr_hat₂_def⟩ : ∃ x : R3, x = ‖v₂‖⁻¹ • v₂ := ⟨_, rfl⟩

  have he_recover : e = ‖e‖ • e_hat := by
    rw [he_hat_def, smul_smul, mul_inv_cancel₀ he_norm_ne, one_smul]
  have hv₁_recover : v₁ = ‖v₁‖ • u_hat₁ := by
    rw [hu_hat₁_def, smul_smul, mul_inv_cancel₀ hv₁_norm_ne, one_smul]
  have hv₂_recover : v₂ = ‖v₂‖ • r_hat₂ := by
    rw [hr_hat₂_def, smul_smul, mul_inv_cancel₀ hv₂_norm_ne, one_smul]

  have he_hat_norm : ‖e_hat‖ = 1 := by
    rw [he_hat_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt he_pos)),
      inv_mul_cancel₀ he_norm_ne]
  have hu_hat₁_norm : ‖u_hat₁‖ = 1 := by
    rw [hu_hat₁_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv₁_pos)),
      inv_mul_cancel₀ hv₁_norm_ne]
  have hr_hat₂_norm : ‖r_hat₂‖ = 1 := by
    rw [hr_hat₂_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv₂_pos)),
      inv_mul_cancel₀ hv₂_norm_ne]

  have he_hat_self : inner ℝ e_hat e_hat = 1 := by
    rw [real_inner_self_eq_norm_sq, he_hat_norm]; norm_num
  have hu_hat₁_self : inner ℝ u_hat₁ u_hat₁ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu_hat₁_norm]; norm_num
  have hr_hat₂_self : inner ℝ r_hat₂ r_hat₂ = 1 := by
    rw [real_inner_self_eq_norm_sq, hr_hat₂_norm]; norm_num

  have hu₁_orth_e : inner ℝ u_hat₁ e_hat = 0 := by
    rw [hu_hat₁_def, he_hat_def, real_inner_smul_left, real_inner_smul_right, hv₁_orth_e]
    ring
  have hr₂_orth_e : inner ℝ r_hat₂ e_hat = 0 := by
    rw [hr_hat₂_def, he_hat_def, real_inner_smul_left, real_inner_smul_right, hv₂_orth_e]
    ring
  have he_orth_r₂ : inner ℝ e_hat r_hat₂ = 0 := by
    rw [real_inner_comm, hr₂_orth_e]

  have hCross_u₁e_sq : ‖crossR3 u_hat₁ e_hat‖ ^ 2 = 1 := by
    rw [hCross_norm_sq, hu_hat₁_norm, he_hat_norm, hu₁_orth_e]
    norm_num
  have hu₂_orth_u₁ : inner ℝ u_hat₂ u_hat₁ = 0 := by
    rw [hu_hat₂_def, real_inner_smul_left, hCross_orth_left, mul_zero]
  have hu₁_orth_u₂ : inner ℝ u_hat₁ u_hat₂ = 0 := by
    rw [real_inner_comm, hu₂_orth_u₁]
  have hu₂_orth_e : inner ℝ u_hat₂ e_hat = 0 := by
    rw [hu_hat₂_def, real_inner_smul_left, hCross_orth_right, mul_zero]
  have hu_hat₂_self : inner ℝ u_hat₂ u_hat₂ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu_hat₂_def, norm_smul, mul_pow, hCross_u₁e_sq, mul_one]
    rcases hσ_ori with rfl | rfl <;> norm_num
  have hCross_u₁e_eq : crossR3 u_hat₁ e_hat = σ_ori • u_hat₂ := by
    rw [hu_hat₂_def, smul_smul, hσ_sq, one_smul]

  obtain ⟨α, hα_def⟩ : ∃ x : ℝ, x = inner ℝ u_hat₁ r_hat₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ_def⟩ : ∃ x : ℝ, x = inner ℝ u_hat₂ r_hat₂ := ⟨_, rfl⟩

  have hr_hat₂_eq : r_hat₂ = α • u_hat₁ + β • u_hat₂ := by
    have hBC := hBinetCauchy u_hat₁ e_hat r_hat₂
    rw [hCross_u₁e_sq, one_smul, he_hat_norm, hu_hat₁_norm, hu₁_orth_e, he_orth_r₂,
      ← hα_def, hCross_u₁e_eq, real_inner_smul_left, ← hβ_def, smul_smul] at hBC
    calc r_hat₂
        = (1 ^ 2 * α - 0 * 0) • u_hat₁ + (1 ^ 2 * 0 - 0 * α) • e_hat +
            (σ_ori * β * σ_ori) • u_hat₂ := hBC
      _ = α • u_hat₁ + ((σ_ori * σ_ori) * β) • u_hat₂ := by module
      _ = α • u_hat₁ + β • u_hat₂ := by rw [hσ_sq, one_mul]

  have hv₂_expand : v₂ = ‖v₂‖ • (α • u_hat₁ + β • u_hat₂) := by
    rw [← hr_hat₂_eq]
    exact hv₂_recover

  have hUnit_ab : α ^ 2 + β ^ 2 = 1 := by
    have h1 : inner ℝ r_hat₂ r_hat₂ = α ^ 2 + β ^ 2 := by
      rw [hr_hat₂_eq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        hu_hat₁_self, hu_hat₂_self, hu₁_orth_u₂, hu₂_orth_u₁]
      ring
    linarith [hr_hat₂_self]

  have hα_le_one : α ≤ 1 := by nlinarith [sq_nonneg α, sq_nonneg β]
  have hβ_sq_le_one : β ^ 2 ≤ 1 := by nlinarith [sq_nonneg α, sq_nonneg β]

  have hNotOneZero : ¬ (α = 1 ∧ β = 0) := by
    rintro ⟨hα1, hβ0⟩
    have hr_eq_u₁ : r_hat₂ = u_hat₁ := by
      rw [hr_hat₂_eq, hα1, hβ0, one_smul, zero_smul, add_zero]
    let lam : ℝ := ‖v₂‖ / ‖v₁‖
    have hlam_pos : 0 < lam := div_pos hv₂_pos hv₁_pos
    have hv₂_lam : v₂ = lam • v₁ := by
      calc v₂ = ‖v₂‖ • r_hat₂ := hv₂_recover
        _ = ‖v₂‖ • u_hat₁ := by rw [hr_eq_u₁]
        _ = lam • v₁ := by
            rw [hu_hat₁_def, smul_smul]
            dsimp [lam]
            rw [div_eq_mul_inv]
    let B₁ : ℝ := min a₀ b₀ / (2 * M₁)
    let B₂ : ℝ := min a₀ b₀ / (2 * M₂)
    have hB₁_pos : 0 < B₁ := by dsimp [B₁]; positivity
    have hB₂_pos : 0 < B₂ := by dsimp [B₂]; positivity
    let τ₀ : ℝ := min B₂ (B₁ / lam)
    have hτ₀_pos : 0 < τ₀ := lt_min hB₂_pos (div_pos hB₁_pos hlam_pos)
    let w₀ : R3 := z_star + τ₀ • v₂
    have hw_prev : w₀ ∈ csus_tsl_triRelInt (p, u_prev, u_mid) :=
      hStep_prev τ₀ hτ₀_pos (min_le_left _ _)
    have hw_eq : w₀ = z_star + (τ₀ * lam) • v₁ := by
      dsimp [w₀]
      rw [hv₂_lam, smul_smul]
    have hτlam_le : τ₀ * lam ≤ B₁ := by
      calc τ₀ * lam ≤ (B₁ / lam) * lam :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlam_pos)
        _ = B₁ := div_mul_cancel₀ B₁ (ne_of_gt hlam_pos)
    have hw_next : w₀ ∈ csus_tsl_triRelInt (p, u_mid, u_next) := by
      rw [hw_eq]
      exact hStep_next (τ₀ * lam) (mul_pos hτ₀_pos hlam_pos) hτlam_le
    have hw_seg : w₀ ∈ segment ℝ p u_mid := hInter ⟨hw_prev.1, hw_next.1⟩
    rw [segment_symm ℝ p u_mid] at hw_seg
    exact hw_prev.2.2.2 hw_seg

  obtain ⟨κ₁, hκ₁_def⟩ : ∃ x : ℝ, x = ‖v₁‖ / ‖e‖ := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂_def⟩ : ∃ x : ℝ, x = ‖v₂‖ / ‖e‖ := ⟨_, rfl⟩
  have hκ₁_pos : 0 < κ₁ := by rw [hκ₁_def]; exact div_pos hv₁_pos he_pos
  have hκ₂_pos : 0 < κ₂ := by rw [hκ₂_def]; exact div_pos hv₂_pos he_pos

  let n₁ : R3 := csus_tsl_triNormal σ_ori (p, u_mid, u_next)
  let n₂ : R3 := csus_tsl_triNormal σ_ori (p, u_prev, u_mid)

  have hn₁_eq : n₁ = κ₁ • u_hat₂ := by
    have hn₁_raw : n₁ = σ_ori • crossR3 a₁ e := by
      dsimp [n₁, csus_tsl_triNormal]
      rw [← ha₁_def, ← he_def]
    have h1 : σ_ori • crossR3 v₁ e = (‖e‖ ^ 2) • n₁ := by
      rw [hv₁_def, hCross_sub_self, hCross_smul_left, hn₁_raw, smul_comm]
    have h2 : σ_ori • crossR3 v₁ e = (‖v₁‖ * ‖e‖) • u_hat₂ := by
      calc σ_ori • crossR3 v₁ e
          = σ_ori • crossR3 (‖v₁‖ • u_hat₁) (‖e‖ • e_hat) := by
              rw [← hv₁_recover, ← he_recover]
        _ = (‖v₁‖ * ‖e‖) • u_hat₂ := by rw [hCross_smul, smul_comm, ← hu_hat₂_def]
    have h3 : (‖e‖ ^ 2) • n₁ = (‖v₁‖ * ‖e‖) • u_hat₂ := h1.symm.trans h2
    calc n₁ = (‖e‖ ^ 2)⁻¹ • ((‖e‖ ^ 2) • n₁) := by rw [inv_smul_smul₀ he_sq_ne]
      _ = ((‖e‖ ^ 2)⁻¹ * (‖v₁‖ * ‖e‖)) • u_hat₂ := by rw [h3, smul_smul]
      _ = κ₁ • u_hat₂ := by
          congr 1
          rw [hκ₁_def]
          field_simp [he_norm_ne]

  have hn₂_eq : n₂ = κ₂ • (β • u_hat₁ - α • u_hat₂) := by
    have hn₂_raw : n₂ = -(σ_ori • crossR3 a₂ e) := by
      dsimp [n₂, csus_tsl_triNormal]
      rw [← he_def, ← ha₂_def, hCross_antisymm a₂ e, smul_neg]
    have h1 : σ_ori • crossR3 v₂ e = -((‖e‖ ^ 2) • n₂) := by
      rw [hv₂_def, hCross_sub_self, hCross_smul_left, hn₂_raw, smul_neg, neg_neg, smul_comm]
    have hCross_u₂e : σ_ori • crossR3 u_hat₂ e_hat = -u_hat₁ := by
      rw [hu_hat₂_def, hCross_smul_left, smul_smul, hσ_sq, one_smul,
        hCross_double_right, hu₁_orth_e, he_hat_norm]
      module
    have hv₂' : v₂ = (‖v₂‖ * α) • u_hat₁ + (‖v₂‖ * β) • u_hat₂ := by
      calc v₂ = ‖v₂‖ • (α • u_hat₁ + β • u_hat₂) := hv₂_expand
        _ = (‖v₂‖ * α) • u_hat₁ + (‖v₂‖ * β) • u_hat₂ := by module
    have h2 : σ_ori • crossR3 v₂ e = (‖v₂‖ * ‖e‖) • (α • u_hat₂ - β • u_hat₁) := by
      calc σ_ori • crossR3 v₂ e
          = σ_ori • crossR3 ((‖v₂‖ * α) • u_hat₁ + (‖v₂‖ * β) • u_hat₂) (‖e‖ • e_hat) := by
              rw [← hv₂', ← he_recover]
        _ = (‖v₂‖ * ‖e‖) • (α • u_hat₂ - β • u_hat₁) := by
              rw [hCross_add_left, hCross_smul, hCross_smul, smul_add,
                smul_comm σ_ori, ← hu_hat₂_def, smul_comm σ_ori, hCross_u₂e]
              module
    have h3 : (‖e‖ ^ 2) • n₂ = (‖v₂‖ * ‖e‖) • (β • u_hat₁ - α • u_hat₂) := by
      have hneg : -((‖e‖ ^ 2) • n₂) = (‖v₂‖ * ‖e‖) • (α • u_hat₂ - β • u_hat₁) :=
        h1.symm.trans h2
      calc (‖e‖ ^ 2) • n₂ = -(-((‖e‖ ^ 2) • n₂)) := by abel
        _ = -((‖v₂‖ * ‖e‖) • (α • u_hat₂ - β • u_hat₁)) := by rw [hneg]
        _ = (‖v₂‖ * ‖e‖) • (β • u_hat₁ - α • u_hat₂) := by module
    calc n₂ = (‖e‖ ^ 2)⁻¹ • ((‖e‖ ^ 2) • n₂) := by rw [inv_smul_smul₀ he_sq_ne]
      _ = ((‖e‖ ^ 2)⁻¹ * (‖v₂‖ * ‖e‖)) • (β • u_hat₁ - α • u_hat₂) := by rw [h3, smul_smul]
      _ = κ₂ • (β • u_hat₁ - α • u_hat₂) := by
          congr 1
          rw [hκ₂_def]
          field_simp [he_norm_ne]

  let Φ : ℝ → ℝ → R3 := fun x y => z_star + x • u_hat₁ + y • u_hat₂

  have hPhi_norm_sq : ∀ x y : ℝ, ‖Φ x y - z_star‖ ^ 2 = x ^ 2 + y ^ 2 := by
    intro x y
    have hsub : Φ x y - z_star = x • u_hat₁ + y • u_hat₂ := by dsimp [Φ]; abel
    rw [hsub, ← real_inner_self_eq_norm_sq,
      inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      hu_hat₁_self, hu_hat₂_self, hu₁_orth_u₂, hu₂_orth_u₁]
    ring

  have hPhi_ball : ∀ x y : ℝ, x ^ 2 + y ^ 2 < r_z ^ 2 → Φ x y ∈ Metric.ball z_star r_z := by
    intro x y hlt
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖Φ x y - z_star‖ ^ 2 < r_z ^ 2 := by rwa [hPhi_norm_sq]
    have hnn : 0 ≤ ‖Φ x y - z_star‖ := norm_nonneg _
    by_contra hge
    have hle : r_z ≤ ‖Φ x y - z_star‖ := not_lt.mp hge
    nlinarith

  have hPhi_seg : ∀ (x₁ y₁ x₂ y₂ : ℝ) (q : R3),
      q ∈ segment ℝ (Φ x₁ y₁) (Φ x₂ y₂) →
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
        q = Φ (a * x₁ + b * x₂) (a * y₁ + b * y₂) := by
    intro x₁ y₁ x₂ y₂ q hq
    rcases hq with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    dsimp [Φ]
    calc a • (z_star + x₁ • u_hat₁ + y₁ • u_hat₂) + b • (z_star + x₂ • u_hat₁ + y₂ • u_hat₂)
        = (a + b) • z_star + (a * x₁ + b * x₂) • u_hat₁ + (a * y₁ + b * y₂) • u_hat₂ := by module
      _ = z_star + (a * x₁ + b * x₂) • u_hat₁ + (a * y₁ + b * y₂) • u_hat₂ := by
          rw [hab, one_smul]

  have hPhi_sub_p : ∀ x y : ℝ,
      Φ x y - p = (b₀ * ‖e‖) • e_hat + x • u_hat₁ + y • u_hat₂ := by
    intro x y
    calc Φ x y - p = (z_star - p) + (Φ x y - z_star) := by abel
      _ = b₀ • e + (x • u_hat₁ + y • u_hat₂) := by
            rw [hz_sub_p]; dsimp [Φ]; abel
      _ = b₀ • (‖e‖ • e_hat) + (x • u_hat₁ + y • u_hat₂) := by rw [← he_recover]
      _ = (b₀ * ‖e‖) • e_hat + x • u_hat₁ + y • u_hat₂ := by module

  have hConvPlaneHalf : ∀ w w' : R3,
      Convex ℝ {q : R3 | 0 ≤ inner ℝ w (q - p) ∧ inner ℝ w' (q - p) = 0} := by
    intro w w' q₁ hq₁ q₂ hq₂ c₁ c₂ hc₁ hc₂ hsum
    have hlin : (c₁ • q₁ + c₂ • q₂) - p = c₁ • (q₁ - p) + c₂ • (q₂ - p) := by
      calc (c₁ • q₁ + c₂ • q₂) - p
          = (c₁ • q₁ + c₂ • q₂) - (c₁ + c₂) • p := by rw [hsum, one_smul]
        _ = c₁ • (q₁ - p) + c₂ • (q₂ - p) := by module
    refine ⟨?_, ?_⟩
    · rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact add_nonneg (mul_nonneg hc₁ hq₁.1) (mul_nonneg hc₂ hq₂.1)
    · rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right, hq₁.2, hq₂.2]
      ring

  have hHit_next : ∀ x y : ℝ, Φ x y ∈ annTriSet (p, u_mid, u_next) → 0 ≤ x ∧ y = 0 := by
    let H_next : Set R3 := {q : R3 | 0 ≤ inner ℝ u_hat₁ (q - p) ∧ inner ℝ u_hat₂ (q - p) = 0}
    have ha₁_rel : (‖e‖ ^ 2) • a₁ = ‖v₁‖ • u_hat₁ + (inner ℝ a₁ e * ‖e‖) • e_hat := by
      calc (‖e‖ ^ 2) • a₁ = v₁ + (inner ℝ a₁ e) • e := by rw [hv₁_def]; abel
        _ = ‖v₁‖ • u_hat₁ + (inner ℝ a₁ e) • (‖e‖ • e_hat) :=
              congrArg₂ (· + ·) hv₁_recover (congrArg (inner ℝ a₁ e • ·) he_recover)
        _ = ‖v₁‖ • u_hat₁ + (inner ℝ a₁ e * ‖e‖) • e_hat := by rw [smul_smul]
    have hSub : ({p, u_mid, u_next} : Set R3) ⊆ H_next := by
      intro q hq
      rcases hq with hqp | hqm | hqn
      · rw [hqp]; simp [H_next]
      · rw [hqm]
        refine ⟨?_, ?_⟩
        · rw [← he_def, he_recover, real_inner_smul_right, hu₁_orth_e, mul_zero]
        · rw [← he_def, he_recover, real_inner_smul_right, hu₂_orth_e, mul_zero]
      · rw [Set.mem_singleton_iff] at hqn
        rw [hqn]
        have hin1 : ‖e‖ ^ 2 * inner ℝ u_hat₁ a₁ = ‖v₁‖ := by
          calc ‖e‖ ^ 2 * inner ℝ u_hat₁ a₁
              = inner ℝ u_hat₁ ((‖e‖ ^ 2) • a₁) := by rw [real_inner_smul_right]
            _ = inner ℝ u_hat₁ (‖v₁‖ • u_hat₁ + (inner ℝ a₁ e * ‖e‖) • e_hat) := by rw [ha₁_rel]
            _ = ‖v₁‖ := by
                rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
                  hu_hat₁_self, hu₁_orth_e]
                ring
        have hin2 : ‖e‖ ^ 2 * inner ℝ u_hat₂ a₁ = 0 := by
          calc ‖e‖ ^ 2 * inner ℝ u_hat₂ a₁
              = inner ℝ u_hat₂ ((‖e‖ ^ 2) • a₁) := by rw [real_inner_smul_right]
            _ = inner ℝ u_hat₂ (‖v₁‖ • u_hat₁ + (inner ℝ a₁ e * ‖e‖) • e_hat) := by rw [ha₁_rel]
            _ = 0 := by
                rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
                  hu₂_orth_u₁, hu₂_orth_e]
                ring
        refine ⟨?_, ?_⟩
        · rw [← ha₁_def]
          nlinarith [hv₁_pos, he_sq_pos]
        · rw [← ha₁_def]
          exact (mul_eq_zero.mp hin2).resolve_left he_sq_ne
    have hTriSub : annTriSet (p, u_mid, u_next) ⊆ H_next :=
      convexHull_min hSub (hConvPlaneHalf u_hat₁ u_hat₂)
    intro x y hmem
    obtain ⟨hx_in, hy_in⟩ := hTriSub hmem
    have hx_eval : inner ℝ u_hat₁ (Φ x y - p) = x := by
      rw [hPhi_sub_p, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        hu₁_orth_e, hu_hat₁_self, hu₁_orth_u₂]
      ring
    have hy_eval : inner ℝ u_hat₂ (Φ x y - p) = y := by
      rw [hPhi_sub_p, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        hu₂_orth_e, hu₂_orth_u₁, hu_hat₂_self]
      ring
    exact ⟨by rwa [hx_eval] at hx_in, by rwa [hy_eval] at hy_in⟩

  have hHit_prev : ∀ x y : ℝ, Φ x y ∈ annTriSet (p, u_prev, u_mid) →
      ∃ t : ℝ, 0 ≤ t ∧ x = t * α ∧ y = t * β := by
    let n_perp : R3 := β • u_hat₁ - α • u_hat₂
    let H_prev : Set R3 := {q : R3 | 0 ≤ inner ℝ r_hat₂ (q - p) ∧ inner ℝ n_perp (q - p) = 0}
    have hn_perp_e : inner ℝ n_perp e_hat = 0 := by
      dsimp [n_perp]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hu₁_orth_e, hu₂_orth_e]
      ring
    have hn_perp_r₂ : inner ℝ n_perp r_hat₂ = 0 := by
      dsimp [n_perp]
      rw [hr_hat₂_eq, inner_sub_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        hu_hat₁_self, hu_hat₂_self, hu₁_orth_u₂, hu₂_orth_u₁]
      ring
    have ha₂_rel : (‖e‖ ^ 2) • a₂ = ‖v₂‖ • r_hat₂ + (inner ℝ a₂ e * ‖e‖) • e_hat := by
      calc (‖e‖ ^ 2) • a₂ = v₂ + (inner ℝ a₂ e) • e := by rw [hv₂_def]; abel
        _ = ‖v₂‖ • r_hat₂ + (inner ℝ a₂ e) • (‖e‖ • e_hat) :=
              congrArg₂ (· + ·) hv₂_recover (congrArg (inner ℝ a₂ e • ·) he_recover)
        _ = ‖v₂‖ • r_hat₂ + (inner ℝ a₂ e * ‖e‖) • e_hat := by rw [smul_smul]
    have hSub : ({p, u_prev, u_mid} : Set R3) ⊆ H_prev := by
      intro q hq
      rcases hq with hqp | hqprev | hqmid
      · rw [hqp]; simp [H_prev]
      · rw [hqprev]
        have hin1 : ‖e‖ ^ 2 * inner ℝ r_hat₂ a₂ = ‖v₂‖ := by
          calc ‖e‖ ^ 2 * inner ℝ r_hat₂ a₂
              = inner ℝ r_hat₂ ((‖e‖ ^ 2) • a₂) := by rw [real_inner_smul_right]
            _ = inner ℝ r_hat₂ (‖v₂‖ • r_hat₂ + (inner ℝ a₂ e * ‖e‖) • e_hat) := by rw [ha₂_rel]
            _ = ‖v₂‖ := by
                rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
                  hr_hat₂_self, hr₂_orth_e]
                ring
        have hin2 : ‖e‖ ^ 2 * inner ℝ n_perp a₂ = 0 := by
          calc ‖e‖ ^ 2 * inner ℝ n_perp a₂
              = inner ℝ n_perp ((‖e‖ ^ 2) • a₂) := by rw [real_inner_smul_right]
            _ = inner ℝ n_perp (‖v₂‖ • r_hat₂ + (inner ℝ a₂ e * ‖e‖) • e_hat) := by rw [ha₂_rel]
            _ = 0 := by
                rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
                  hn_perp_r₂, hn_perp_e]
                ring
        refine ⟨?_, ?_⟩
        · rw [← ha₂_def]
          nlinarith [hv₂_pos, he_sq_pos]
        · rw [← ha₂_def]
          exact (mul_eq_zero.mp hin2).resolve_left he_sq_ne
      · rw [Set.mem_singleton_iff] at hqmid
        rw [hqmid]
        refine ⟨?_, ?_⟩
        · rw [← he_def, he_recover, real_inner_smul_right, hr₂_orth_e, mul_zero]
        · rw [← he_def, he_recover, real_inner_smul_right, hn_perp_e, mul_zero]
    have hTriSub : annTriSet (p, u_prev, u_mid) ⊆ H_prev :=
      convexHull_min hSub (hConvPlaneHalf r_hat₂ n_perp)
    intro x y hmem
    obtain ⟨hr_in, hn_in⟩ := hTriSub hmem
    have hr_eval : inner ℝ r_hat₂ (Φ x y - p) = α * x + β * y := by
      rw [hr_hat₂_eq, hPhi_sub_p]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hu₁_orth_e, hu₂_orth_e, hu_hat₁_self, hu_hat₂_self, hu₁_orth_u₂, hu₂_orth_u₁]
      ring
    have hn_eval : inner ℝ n_perp (Φ x y - p) = β * x - α * y := by
      dsimp [n_perp]
      rw [hPhi_sub_p]
      simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hu₁_orth_e, hu₂_orth_e, hu_hat₁_self, hu_hat₂_self, hu₁_orth_u₂, hu₂_orth_u₁]
      ring
    rw [hr_eval] at hr_in
    rw [hn_eval] at hn_in
    refine ⟨α * x + β * y, hr_in, ?_, ?_⟩
    · calc x = (α * x + β * y) * α - ((α ^ 2 + β ^ 2 - 1) * x - β * (β * x - α * y)) := by ring
        _ = (α * x + β * y) * α - ((1 - 1) * x - β * 0) := by rw [hUnit_ab, hn_in]
        _ = (α * x + β * y) * α := by ring
    · calc y = (α * x + β * y) * β - ((α ^ 2 + β ^ 2 - 1) * y + α * (β * x - α * y)) := by ring
        _ = (α * x + β * y) * β - ((1 - 1) * y + α * 0) := by rw [hUnit_ab, hn_in]
        _ = (α * x + β * y) * β := by ring

  have hAvoid_y_pos_le : ∀ x y : ℝ, β ≤ 0 → 0 < y →
      Φ x y ∉ annTriSet (p, u_prev, u_mid) ∧ Φ x y ∉ annTriSet (p, u_mid, u_next) := by
    intro x y hβ_le hy_pos
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨t, ht_nn, _, hy_eq⟩ := hHit_prev x y hmem
      have htβ : t * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nn hβ_le
      linarith
    · intro hmem
      obtain ⟨_, hy0⟩ := hHit_next x y hmem
      linarith

  have hAvoid_both : ∀ x y : ℝ, 0 < y → α * y - β * x < 0 →
      Φ x y ∉ annTriSet (p, u_prev, u_mid) ∧ Φ x y ∉ annTriSet (p, u_mid, u_next) := by
    intro x y hy_pos hline
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨t, _, hx_eq, hy_eq⟩ := hHit_prev x y hmem
      rw [hx_eq, hy_eq] at hline
      linarith [show α * (t * β) - β * (t * α) = 0 by ring]
    · intro hmem
      obtain ⟨_, hy0⟩ := hHit_next x y hmem
      linarith

  have hAvoid_line_neg : ∀ x y : ℝ, β < 0 → α * y - β * x < 0 →
      Φ x y ∉ annTriSet (p, u_prev, u_mid) ∧ Φ x y ∉ annTriSet (p, u_mid, u_next) := by
    intro x y hβ_neg hline
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨t, _, hx_eq, hy_eq⟩ := hHit_prev x y hmem
      rw [hx_eq, hy_eq] at hline
      linarith [show α * (t * β) - β * (t * α) = 0 by ring]
    · intro hmem
      obtain ⟨hx_nn, hy0⟩ := hHit_next x y hmem
      rw [hy0] at hline
      have hprod : β * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hβ_neg) hx_nn
      linarith

  obtain ⟨τ₁, hτ₁_def⟩ : ∃ x : ℝ,
      x = (1 / 2 : ℝ) * min (min a₀ b₀ / (2 * M₁)) (r_z / (4 * ‖v₁‖)) := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂_def⟩ : ∃ x : ℝ,
      x = (1 / 2 : ℝ) * min (min a₀ b₀ / (2 * M₂)) (r_z / (4 * ‖v₂‖)) := ⟨_, rfl⟩
  obtain ⟨q_next, hq_next_def⟩ : ∃ x : R3, x = z_star + τ₁ • v₁ := ⟨_, rfl⟩
  obtain ⟨q_prev, hq_prev_def⟩ : ∃ x : R3, x = z_star + τ₂ • v₂ := ⟨_, rfl⟩
  obtain ⟨ε₁, hε₁_def⟩ : ∃ x : ℝ, x = τ₁ * ‖v₁‖ := ⟨_, rfl⟩
  obtain ⟨ε₂, hε₂_def⟩ : ∃ x : ℝ, x = τ₂ * ‖v₂‖ := ⟨_, rfl⟩

  have hτ₁_pos : 0 < τ₁ := by
    rw [hτ₁_def]; positivity
  have hτ₂_pos : 0 < τ₂ := by
    rw [hτ₂_def]; positivity
  have hτ₁_bary : τ₁ ≤ min a₀ b₀ / (2 * M₁) := by
    rw [hτ₁_def]
    have h1 : min (min a₀ b₀ / (2 * M₁)) (r_z / (4 * ‖v₁‖)) ≤ min a₀ b₀ / (2 * M₁) :=
      min_le_left _ _
    have h2 : 0 < min a₀ b₀ / (2 * M₁) := by positivity
    linarith
  have hτ₂_bary : τ₂ ≤ min a₀ b₀ / (2 * M₂) := by
    rw [hτ₂_def]
    have h1 : min (min a₀ b₀ / (2 * M₂)) (r_z / (4 * ‖v₂‖)) ≤ min a₀ b₀ / (2 * M₂) :=
      min_le_left _ _
    have h2 : 0 < min a₀ b₀ / (2 * M₂) := by positivity
    linarith

  have hε₁_pos : 0 < ε₁ := by rw [hε₁_def]; exact mul_pos hτ₁_pos hv₁_pos
  have hε₂_pos : 0 < ε₂ := by rw [hε₂_def]; exact mul_pos hτ₂_pos hv₂_pos
  have hε₁_le : ε₁ ≤ r_z / 8 := by
    rw [hε₁_def]
    have hle : τ₁ ≤ (1 / 2 : ℝ) * (r_z / (4 * ‖v₁‖)) := by
      rw [hτ₁_def]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    calc τ₁ * ‖v₁‖ ≤ ((1 / 2 : ℝ) * (r_z / (4 * ‖v₁‖))) * ‖v₁‖ :=
          mul_le_mul_of_nonneg_right hle (le_of_lt hv₁_pos)
      _ = r_z / 8 := by field_simp [hv₁_norm_ne]; ring
  have hε₂_le : ε₂ ≤ r_z / 8 := by
    rw [hε₂_def]
    have hle : τ₂ ≤ (1 / 2 : ℝ) * (r_z / (4 * ‖v₂‖)) := by
      rw [hτ₂_def]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    calc τ₂ * ‖v₂‖ ≤ ((1 / 2 : ℝ) * (r_z / (4 * ‖v₂‖))) * ‖v₂‖ :=
          mul_le_mul_of_nonneg_right hle (le_of_lt hv₂_pos)
      _ = r_z / 8 := by field_simp [hv₂_norm_ne]; ring

  have hq_prev_ball : q_prev ∈ Metric.ball z_star (r_z / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, hq_prev_def, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg (le_of_lt hτ₂_pos), ← hε₂_def]
    linarith
  have hq_next_ball : q_next ∈ Metric.ball z_star (r_z / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, hq_next_def, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg (le_of_lt hτ₁_pos), ← hε₁_def]
    linarith
  have hq_prev_rel : q_prev ∈ csus_tsl_triRelInt (p, u_prev, u_mid) := by
    rw [hq_prev_def]
    exact hStep_prev τ₂ hτ₂_pos hτ₂_bary
  have hq_next_rel : q_next ∈ csus_tsl_triRelInt (p, u_mid, u_next) := by
    rw [hq_next_def]
    exact hStep_next τ₁ hτ₁_pos hτ₁_bary

  refine ⟨q_prev, q_next, ⟨hq_prev_ball, hq_prev_rel⟩, ⟨hq_next_ball, hq_next_rel⟩, ?_⟩
  intro δ_prev δ_next hδ_prev hδ_next

  have hShift_next : ∀ s_next : ℝ,
      q_next + s_next • csus_tsl_triNormal σ_ori (p, u_mid, u_next) =
        Φ ε₁ (s_next * κ₁) := by
    intro s_next
    change q_next + s_next • n₁ = Φ ε₁ (s_next * κ₁)
    rw [hq_next_def, hv₁_recover, hn₁_eq]
    dsimp [Φ]
    rw [hε₁_def]
    module

  have hShift_prev : ∀ s_prev : ℝ,
      q_prev + s_prev • csus_tsl_triNormal σ_ori (p, u_prev, u_mid) =
        Φ (ε₂ * α + (s_prev * κ₂) * β) (ε₂ * β - (s_prev * κ₂) * α) := by
    intro s_prev
    change q_prev + s_prev • n₂ = Φ (ε₂ * α + (s_prev * κ₂) * β) (ε₂ * β - (s_prev * κ₂) * α)
    rw [hq_prev_def, hv₂_expand, hn₂_eq]
    dsimp [Φ]
    rw [hε₂_def]
    module

  have hEnd1_ball : ∀ s₁ : ℝ, 0 < s₁ → s₁ < r_z / 4 → Φ ε₁ s₁ ∈ Metric.ball z_star r_z := by
    intro s₁ hs₁_pos hs₁_lt
    apply hPhi_ball
    nlinarith [hε₁_pos, hε₁_le]

  have hEnd2_ball : ∀ s₂ : ℝ, 0 < s₂ → s₂ < r_z / 4 →
      Φ (ε₂ * α + s₂ * β) (ε₂ * β - s₂ * α) ∈ Metric.ball z_star r_z := by
    intro s₂ hs₂_pos hs₂_lt
    apply hPhi_ball
    have hid : (ε₂ * α + s₂ * β) ^ 2 + (ε₂ * β - s₂ * α) ^ 2 =
        (α ^ 2 + β ^ 2) * (ε₂ ^ 2 + s₂ ^ 2) := by ring
    rw [hid, hUnit_ab, one_mul]
    nlinarith [hε₂_pos, hε₂_le]

  have hConv_pos : ∀ {a b c₁ c₂ : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      0 < c₁ → 0 < c₂ → 0 < a * c₁ + b * c₂ := by
    intro a b c₁ c₂ ha hb hab hc₁ hc₂
    have hm_pos : 0 < min c₁ c₂ := lt_min hc₁ hc₂
    have hle : min c₁ c₂ ≤ a * c₁ + b * c₂ := by
      calc min c₁ c₂ = (a + b) * min c₁ c₂ := by rw [hab, one_mul]
        _ = a * min c₁ c₂ + b * min c₁ c₂ := by ring
        _ ≤ a * c₁ + b * c₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
    exact lt_of_lt_of_le hm_pos hle

  have hConv_neg : ∀ {a b c₁ c₂ : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      c₁ < 0 → c₂ < 0 → a * c₁ + b * c₂ < 0 := by
    intro a b c₁ c₂ ha hb hab hc₁ hc₂
    have hm_neg : max c₁ c₂ < 0 := max_lt hc₁ hc₂
    have hle : a * c₁ + b * c₂ ≤ max c₁ c₂ := by
      calc a * c₁ + b * c₂
          ≤ a * max c₁ c₂ + b * max c₁ c₂ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ = (a + b) * max c₁ c₂ := by ring
        _ = max c₁ c₂ := by rw [hab, one_mul]
    exact lt_of_le_of_lt hle hm_neg

  rcases lt_trichotomy β 0 with hβ_neg | hβ_zero | hβ_pos
  · let s_prev : ℝ := (1 / 2 : ℝ) * min δ_prev (r_z / (4 * κ₂))
    let s_next : ℝ := (1 / 2 : ℝ) * min δ_next (r_z / (4 * κ₁))
    have hs_prev_pos : 0 < s_prev := by dsimp [s_prev]; positivity
    have hs_next_pos : 0 < s_next := by dsimp [s_next]; positivity
    have hs_prev_lt : s_prev < δ_prev := by
      dsimp [s_prev]
      linarith [min_le_left δ_prev (r_z / (4 * κ₂))]
    have hs_next_lt : s_next < δ_next := by
      dsimp [s_next]
      linarith [min_le_left δ_next (r_z / (4 * κ₁))]
    let s₁ : ℝ := s_next * κ₁
    let s₂ : ℝ := s_prev * κ₂
    have hs₁_pos : 0 < s₁ := mul_pos hs_next_pos hκ₁_pos
    have hs₂_pos : 0 < s₂ := mul_pos hs_prev_pos hκ₂_pos
    have hs₁_lt : s₁ < r_z / 4 := by
      dsimp [s₁, s_next]
      have hle : min δ_next (r_z / (4 * κ₁)) * κ₁ ≤ (r_z / (4 * κ₁)) * κ₁ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hκ₁_pos)
      have heq : (r_z / (4 * κ₁)) * κ₁ = r_z / 4 := by
        field_simp [ne_of_gt hκ₁_pos]
      linarith
    have hs₂_lt : s₂ < r_z / 4 := by
      dsimp [s₂, s_prev]
      have hle : min δ_prev (r_z / (4 * κ₂)) * κ₂ ≤ (r_z / (4 * κ₂)) * κ₂ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hκ₂_pos)
      have heq : (r_z / (4 * κ₂)) * κ₂ = r_z / 4 := by
        field_simp [ne_of_gt hκ₂_pos]
      linarith
    let δ_br : ℝ := r_z / 4
    have hδ_br_pos : 0 < δ_br := by dsimp [δ_br]; positivity
    let x_br : ℝ := -δ_br
    let y_br : ℝ := (-β / 2) * δ_br
    have hy_br_pos : 0 < y_br := mul_pos (by linarith) hδ_br_pos
    let x₂ : ℝ := ε₂ * α + s₂ * β
    let y₂ : ℝ := ε₂ * β - s₂ * α
    let q₁ : R3 := Φ ε₁ s₁
    let q_br : R3 := Φ x_br y_br
    let q₂ : R3 := Φ x₂ y₂
    let P_wedge : Set R3 := segment ℝ q₁ q_br ∪ segment ℝ q_br q₂
    have hq₁_ball : q₁ ∈ Metric.ball z_star r_z := hEnd1_ball s₁ hs₁_pos hs₁_lt
    have hq₂_ball : q₂ ∈ Metric.ball z_star r_z := hEnd2_ball s₂ hs₂_pos hs₂_lt
    have hq_br_ball : q_br ∈ Metric.ball z_star r_z := by
      apply hPhi_ball
      dsimp [x_br, y_br, δ_br]
      nlinarith [hβ_sq_le_one, hr_z]
    have hP_pre : IsPreconnected P_wedge :=
      (convex_segment q₁ q_br).isPreconnected.union q_br
        (right_mem_segment ℝ q₁ q_br) (left_mem_segment ℝ q_br q₂)
        (convex_segment q_br q₂).isPreconnected
    have hP_ball : P_wedge ⊆ Metric.ball z_star r_z :=
      Set.union_subset
        ((convex_ball z_star r_z).segment_subset hq₁_ball hq_br_ball)
        ((convex_ball z_star r_z).segment_subset hq_br_ball hq₂_ball)
    have hP_avoid : ∀ q ∈ P_wedge,
        q ∉ annTriSet (p, u_prev, u_mid) ∧ q ∉ annTriSet (p, u_mid, u_next) := by
      rintro q (hq_leg1 | hq_leg2)
      · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hPhi_seg ε₁ s₁ x_br y_br q hq_leg1
        exact hAvoid_y_pos_le _ _ (le_of_lt hβ_neg) (hConv_pos ha hb hab hs₁_pos hy_br_pos)
      · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hPhi_seg x_br y_br x₂ y₂ q hq_leg2
        have hbr_neg : α * y_br - β * x_br < 0 := by
          have hid : α * y_br - β * x_br = (β * δ_br) * (1 - α / 2) := by
            dsimp [x_br, y_br]; ring
          rw [hid]
          exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hβ_neg hδ_br_pos)
            (by linarith [hα_le_one])
        have h2_neg : α * y₂ - β * x₂ < 0 := by
          have hid : α * y₂ - β * x₂ = -(α ^ 2 + β ^ 2) * s₂ := by
            dsimp [x₂, y₂]; ring
          rw [hid, hUnit_ab]
          linarith
        have hθ_neg : α * (a * y_br + b * y₂) - β * (a * x_br + b * x₂) < 0 := by
          have hid : α * (a * y_br + b * y₂) - β * (a * x_br + b * x₂) =
              a * (α * y_br - β * x_br) + b * (α * y₂ - β * x₂) := by ring
          rw [hid]
          exact hConv_neg ha hb hab hbr_neg h2_neg
        exact hAvoid_line_neg _ _ hβ_neg hθ_neg
    refine ⟨s_prev, ⟨hs_prev_pos, hs_prev_lt⟩, s_next, ⟨hs_next_pos, hs_next_lt⟩, P_wedge,
      hP_pre, hP_ball, ?_, ?_, ?_, ?_⟩
    · rw [hShift_prev]
      exact Or.inr (right_mem_segment ℝ q_br q₂)
    · rw [hShift_next]
      exact Or.inl (left_mem_segment ℝ q₁ q_br)
    · exact Set.disjoint_left.mpr fun q hq => (hP_avoid q hq).1
    · exact Set.disjoint_left.mpr fun q hq => (hP_avoid q hq).2

  · have hα_neg1 : α = -1 := by
      have hsq1 : α ^ 2 = 1 := by linarith [hUnit_ab, show β ^ 2 = 0 by rw [hβ_zero]; norm_num]
      rcases sq_eq_one_iff.mp hsq1 with hα1 | hαn1
      · exact False.elim (hNotOneZero ⟨hα1, hβ_zero⟩)
      · exact hαn1
    let s_prev : ℝ := (1 / 2 : ℝ) * min δ_prev (r_z / (4 * κ₂))
    let s_next : ℝ := (1 / 2 : ℝ) * min δ_next (r_z / (4 * κ₁))
    have hs_prev_pos : 0 < s_prev := by dsimp [s_prev]; positivity
    have hs_next_pos : 0 < s_next := by dsimp [s_next]; positivity
    have hs_prev_lt : s_prev < δ_prev := by
      dsimp [s_prev]; linarith [min_le_left δ_prev (r_z / (4 * κ₂))]
    have hs_next_lt : s_next < δ_next := by
      dsimp [s_next]; linarith [min_le_left δ_next (r_z / (4 * κ₁))]
    let s₁ : ℝ := s_next * κ₁
    let s₂ : ℝ := s_prev * κ₂
    have hs₁_pos : 0 < s₁ := mul_pos hs_next_pos hκ₁_pos
    have hs₂_pos : 0 < s₂ := mul_pos hs_prev_pos hκ₂_pos
    have hs₁_lt : s₁ < r_z / 4 := by
      dsimp [s₁, s_next]
      have hle : min δ_next (r_z / (4 * κ₁)) * κ₁ ≤ (r_z / (4 * κ₁)) * κ₁ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hκ₁_pos)
      have heq : (r_z / (4 * κ₁)) * κ₁ = r_z / 4 := by field_simp [ne_of_gt hκ₁_pos]
      linarith
    have hs₂_lt : s₂ < r_z / 4 := by
      dsimp [s₂, s_prev]
      have hle : min δ_prev (r_z / (4 * κ₂)) * κ₂ ≤ (r_z / (4 * κ₂)) * κ₂ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hκ₂_pos)
      have heq : (r_z / (4 * κ₂)) * κ₂ = r_z / 4 := by field_simp [ne_of_gt hκ₂_pos]
      linarith
    let x₂ : ℝ := ε₂ * α + s₂ * β
    let y₂ : ℝ := ε₂ * β - s₂ * α
    have hy₂_pos : 0 < y₂ := by
      dsimp [y₂]; rw [hβ_zero, hα_neg1]; linarith
    let q₁ : R3 := Φ ε₁ s₁
    let q₂ : R3 := Φ x₂ y₂
    let P_wedge : Set R3 := segment ℝ q₁ q₂
    have hq₁_ball : q₁ ∈ Metric.ball z_star r_z := hEnd1_ball s₁ hs₁_pos hs₁_lt
    have hq₂_ball : q₂ ∈ Metric.ball z_star r_z := hEnd2_ball s₂ hs₂_pos hs₂_lt
    have hP_avoid : ∀ q ∈ P_wedge,
        q ∉ annTriSet (p, u_prev, u_mid) ∧ q ∉ annTriSet (p, u_mid, u_next) := by
      intro q hq
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hPhi_seg ε₁ s₁ x₂ y₂ q hq
      exact hAvoid_y_pos_le _ _ (le_of_eq hβ_zero) (hConv_pos ha hb hab hs₁_pos hy₂_pos)
    refine ⟨s_prev, ⟨hs_prev_pos, hs_prev_lt⟩, s_next, ⟨hs_next_pos, hs_next_lt⟩, P_wedge,
      (convex_segment q₁ q₂).isPreconnected,
      (convex_ball z_star r_z).segment_subset hq₁_ball hq₂_ball, ?_, ?_, ?_, ?_⟩
    · rw [hShift_prev]; exact right_mem_segment ℝ q₁ q₂
    · rw [hShift_next]; exact left_mem_segment ℝ q₁ q₂
    · exact Set.disjoint_left.mpr fun q hq => (hP_avoid q hq).1
    · exact Set.disjoint_left.mpr fun q hq => (hP_avoid q hq).2

  · let s_prev : ℝ := (1 / 2 : ℝ) * min δ_prev (min (r_z / (4 * κ₂)) ((β * ε₂) / (2 * κ₂)))
    let s_next : ℝ := (1 / 2 : ℝ) * min δ_next (min (r_z / (4 * κ₁)) ((β * ε₁) / (2 * κ₁)))
    have hs_prev_pos : 0 < s_prev := by dsimp [s_prev]; positivity
    have hs_next_pos : 0 < s_next := by dsimp [s_next]; positivity
    have hs_prev_lt : s_prev < δ_prev := by
      dsimp [s_prev]
      linarith [min_le_left δ_prev (min (r_z / (4 * κ₂)) ((β * ε₂) / (2 * κ₂)))]
    have hs_next_lt : s_next < δ_next := by
      dsimp [s_next]
      linarith [min_le_left δ_next (min (r_z / (4 * κ₁)) ((β * ε₁) / (2 * κ₁)))]
    let s₁ : ℝ := s_next * κ₁
    let s₂ : ℝ := s_prev * κ₂
    have hs₁_pos : 0 < s₁ := mul_pos hs_next_pos hκ₁_pos
    have hs₂_pos : 0 < s₂ := mul_pos hs_prev_pos hκ₂_pos
    have hs₁_lt_r : s₁ < r_z / 4 := by
      dsimp [s₁, s_next]
      have hm : min δ_next (min (r_z / (4 * κ₁)) ((β * ε₁) / (2 * κ₁))) ≤ r_z / (4 * κ₁) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hle : min δ_next (min (r_z / (4 * κ₁)) ((β * ε₁) / (2 * κ₁))) * κ₁ ≤
          (r_z / (4 * κ₁)) * κ₁ :=
        mul_le_mul_of_nonneg_right hm (le_of_lt hκ₁_pos)
      have heq : (r_z / (4 * κ₁)) * κ₁ = r_z / 4 := by field_simp [ne_of_gt hκ₁_pos]
      linarith
    have hs₂_lt_r : s₂ < r_z / 4 := by
      dsimp [s₂, s_prev]
      have hm : min δ_prev (min (r_z / (4 * κ₂)) ((β * ε₂) / (2 * κ₂))) ≤ r_z / (4 * κ₂) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hle : min δ_prev (min (r_z / (4 * κ₂)) ((β * ε₂) / (2 * κ₂))) * κ₂ ≤
          (r_z / (4 * κ₂)) * κ₂ :=
        mul_le_mul_of_nonneg_right hm (le_of_lt hκ₂_pos)
      have heq : (r_z / (4 * κ₂)) * κ₂ = r_z / 4 := by field_simp [ne_of_gt hκ₂_pos]
      linarith
    have hs₁_lt_β : s₁ < (β * ε₁) / 2 := by
      dsimp [s₁, s_next]
      have hm : min δ_next (min (r_z / (4 * κ₁)) ((β * ε₁) / (2 * κ₁))) ≤
          (β * ε₁) / (2 * κ₁) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hle : min δ_next (min (r_z / (4 * κ₁)) ((β * ε₁) / (2 * κ₁))) * κ₁ ≤
          ((β * ε₁) / (2 * κ₁)) * κ₁ :=
        mul_le_mul_of_nonneg_right hm (le_of_lt hκ₁_pos)
      have heq : ((β * ε₁) / (2 * κ₁)) * κ₁ = (β * ε₁) / 2 := by field_simp [ne_of_gt hκ₁_pos]
      have hpos_rhs : 0 < (β * ε₁) / 2 := by positivity
      linarith
    have hs₂_lt_β : s₂ < (β * ε₂) / 2 := by
      dsimp [s₂, s_prev]
      have hm : min δ_prev (min (r_z / (4 * κ₂)) ((β * ε₂) / (2 * κ₂))) ≤
          (β * ε₂) / (2 * κ₂) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hle : min δ_prev (min (r_z / (4 * κ₂)) ((β * ε₂) / (2 * κ₂))) * κ₂ ≤
          ((β * ε₂) / (2 * κ₂)) * κ₂ :=
        mul_le_mul_of_nonneg_right hm (le_of_lt hκ₂_pos)
      have heq : ((β * ε₂) / (2 * κ₂)) * κ₂ = (β * ε₂) / 2 := by field_simp [ne_of_gt hκ₂_pos]
      have hpos_rhs : 0 < (β * ε₂) / 2 := by positivity
      linarith
    let x₂ : ℝ := ε₂ * α + s₂ * β
    let y₂ : ℝ := ε₂ * β - s₂ * α
    have hy₂_pos : 0 < y₂ := by
      have h1 : s₂ * α ≤ s₂ := by nlinarith [hs₂_pos, hα_le_one]
      have h2 : 0 < β * ε₂ := mul_pos hβ_pos hε₂_pos
      dsimp [y₂]
      linarith
    have hline1_neg : α * s₁ - β * ε₁ < 0 := by
      have h1 : α * s₁ ≤ s₁ := by nlinarith [hs₁_pos, hα_le_one]
      have h2 : 0 < β * ε₁ := mul_pos hβ_pos hε₁_pos
      linarith
    have hline2_neg : α * y₂ - β * x₂ < 0 := by
      have hid : α * y₂ - β * x₂ = -(α ^ 2 + β ^ 2) * s₂ := by
        dsimp [x₂, y₂]; ring
      rw [hid, hUnit_ab]
      linarith
    let q₁ : R3 := Φ ε₁ s₁
    let q₂ : R3 := Φ x₂ y₂
    let P_wedge : Set R3 := segment ℝ q₁ q₂
    have hq₁_ball : q₁ ∈ Metric.ball z_star r_z := hEnd1_ball s₁ hs₁_pos hs₁_lt_r
    have hq₂_ball : q₂ ∈ Metric.ball z_star r_z := hEnd2_ball s₂ hs₂_pos hs₂_lt_r
    have hP_avoid : ∀ q ∈ P_wedge,
        q ∉ annTriSet (p, u_prev, u_mid) ∧ q ∉ annTriSet (p, u_mid, u_next) := by
      intro q hq
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hPhi_seg ε₁ s₁ x₂ y₂ q hq
      have hy_θ : 0 < a * s₁ + b * y₂ := hConv_pos ha hb hab hs₁_pos hy₂_pos
      have hl_θ : α * (a * s₁ + b * y₂) - β * (a * ε₁ + b * x₂) < 0 := by
        have hid : α * (a * s₁ + b * y₂) - β * (a * ε₁ + b * x₂) =
            a * (α * s₁ - β * ε₁) + b * (α * y₂ - β * x₂) := by ring
        rw [hid]
        exact hConv_neg ha hb hab hline1_neg hline2_neg
      exact hAvoid_both _ _ hy_θ hl_θ
    refine ⟨s_prev, ⟨hs_prev_pos, hs_prev_lt⟩, s_next, ⟨hs_next_pos, hs_next_lt⟩, P_wedge,
      (convex_segment q₁ q₂).isPreconnected,
      (convex_ball z_star r_z).segment_subset hq₁_ball hq₂_ball, ?_, ?_, ?_, ?_⟩
    · rw [hShift_prev]; exact right_mem_segment ℝ q₁ q₂
    · rw [hShift_next]; exact left_mem_segment ℝ q₁ q₂
    · exact Set.disjoint_left.mpr fun q hq => (hP_avoid q hq).1
    · exact Set.disjoint_left.mpr fun q hq => (hP_avoid q hq).2


theorem csus_tsl_interior_cyclic_cone_and_wedge_charts : PAOpenAndSubPartitionProp →
    PAOrientedToolkitProp →
    csus_CubeConeChartProp →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3),
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      ({y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂} ⊆
        compCoreShell V_out O_sub Φ_col r₁ r₂) →
      ∀ p ∈ {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂},
        r₁ < plTorusDist (Φ_col p) →
        plTorusDist (Φ_col p) < r₂ →
        ∀ ε : ℝ, 0 < ε →
          ∃ (ρ : ℝ) (V_γ : List R3) (α_hat α_hat_inv : R3 → R3) (ε_p : ℝ)
            (V_p U_pos U_neg : Set R3) (y_pos y_neg : R3) (H_pos H_neg : ℝ × R3 → R3),
            csus_tsl_IsInteriorConeChart (compCoreShell V_out O_sub Φ_col r₁ r₂)
              {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
              σ_ori Φ_col r₁ r₂ K_fcore p ε
              ρ V_γ α_hat α_hat_inv ε_p V_p U_pos U_neg y_pos y_neg H_pos H_neg :=
by
  classical
  intro _hPAOpen _hTK hCone
    V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
    cells_βin cells_βout K K_fcore
    hσ_ori _hOri_βout _hInj_βout _hMaps_βout _hOri_βin _hInj_βin _hMaps_βin
    _hPA_Φcol _hMaps_Φcol hInv_βout hInv_βin
    hc hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hTrim hF_sub_W p hp hr₁_p hp_r₂ ε hε

  let W_core : Set R3 := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core : Set R3 :=
    {y : R3 | y ∈ annSurfCarrier K ∧ r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}

  obtain ⟨_, _, _, _, hInt_W, _, _, _, _, _, _, _, _, hOri_Kf, hCarr_Kf, hBdry_Kf, _, _⟩ :=
    id hTrim
  have hCarr_Kf' : annSurfCarrier K_fcore = F_core := hCarr_Kf

  have hp_W : p ∈ W_core := hF_sub_W hp
  have hp_intW : p ∈ interior W_core := by
    rw [hInt_W]
    exact ⟨hp_W.1, hr₁_p, hp_r₂⟩

  let O_amb : Set R3 := interior W_core ∩ Metric.ball p ε
  have hOpen_Oamb : IsOpen O_amb := isOpen_interior.inter Metric.isOpen_ball
  have hp_Oamb : p ∈ O_amb := ⟨hp_intW, Metric.mem_ball_self hε⟩

  have hp_Kf : p ∈ annSurfCarrier K_fcore := by
    rw [hCarr_Kf]
    exact hp

  have hFrameDist : ∀ {w : R3} {r : ℝ},
      w ∈ planarFrameBdry c r → r < 1 / 2 → plTorusDist w = r := by
    intro w r hw hr_hi
    have hw_max : max (|w 0 - 2|) (|w 2|) = r := hw.1
    have hw_c : w 1 = c := hw.2
    have hw0_diff : |w 0 - 2| ≤ r := by
      rw [← hw_max]
      exact le_max_left _ _
    have hw0_lo : 2 - r ≤ w 0 := by linarith [(abs_le.mp hw0_diff).1]
    have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩
    have hw0_abs : |w 0| = w 0 := abs_of_pos (by linarith)
    have hw1_le_w0 : |w 1| ≤ |w 0| := by
      rw [hw_c, hw0_abs]
      linarith
    unfold plTorusDist
    rw [max_eq_left hw1_le_w0, hw0_abs, hw_max]

  have hp_not_bdry : p ∉ annBdryCarrier K_fcore := by
    intro hpb
    rw [hBdry_Kf] at hpb
    rcases hpb with ⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩
    · have hv_dist : plTorusDist v = r₁ := hFrameDist hv (by linarith)
      have hv_sh : v ∈ plTorusShell (1 / 4) (5 / 16) := ⟨by linarith, by linarith⟩
      have h_eq : plTorusDist (Φ_col (β_in v)) = r₁ := by
        rw [hInv_βin v hv_sh, hv_dist]
      linarith
    · have hu_dist : plTorusDist u = r₂ := hFrameDist hu (by linarith)
      have hu_sh : u ∈ plTorusShell (7 / 16) (1 / 2) := ⟨by linarith, by linarith⟩
      have h_eq : plTorusDist (Φ_col (β_out u)) = r₂ := by
        rw [hInv_βout u hu_sh, hu_dist]
      linarith

  obtain ⟨hTriConvNorm, hTriIso, U, hL3, hUNodup, hp_not_U,
      hFanCol, hFanAdj, hFanDisj, hStarEq, hFanToSurf, hSurfToFan⟩ :=
    csus_tsl_oriented_surf_conical_star_and_relint K_fcore σ_ori p
      hOri_Kf hσ_ori hp_Kf hp_not_bdry

  let L : ℕ := U.length
  let u : ℕ → R3 := fun k => U.getD (k % L) 0
  have hFanCol' : ∀ i < L, ¬ Collinear ℝ ({p, u i, u (i + 1)} : Set R3) := hFanCol
  have hFanAdj' : ∀ i < L,
      annTriSet (p, u i, u (i + 1)) ∩ annTriSet (p, u (i + 1), u (i + 2)) =
        segment ℝ p (u (i + 1)) := hFanAdj
  have hFanDisj' : ∀ i < L, ∀ j < L, i ≠ j → (i + 1) % L ≠ j → (j + 1) % L ≠ i →
      annTriSet (p, u i, u (i + 1)) ∩ annTriSet (p, u j, u (j + 1)) = {p} := hFanDisj

  let S_nonInc : List AnnTri3 := K_fcore.filter (fun τ => decide (p ∉ annTriSet τ))
  have hNonInc : ∀ τ ∈ S_nonInc, p ∉ annTriSet τ := by
    intro τ hτ
    exact of_decide_eq_true (List.mem_filter.mp hτ).2

  obtain ⟨ρ, V_γ, hρ_pos, hCube_sub_Oamb, hCube_disj_nonInc, hSimp_γ, hBdry_γ, hCone_star⟩ :=
    csus_tsl_conical_star_octant_link_loop p U O_amb S_nonInc hL3 hUNodup hp_not_U
      ⟨hFanCol, hFanAdj, hFanDisj⟩ hOpen_Oamb hp_Oamb hNonInc

  have hCube_star_eq :
      {y : R3 | y - p ∈ closedCube3 ρ} ∩ F_core =
        {y : R3 | y - p ∈ closedCube3 ρ} ∩
          {y : R3 | ∃ i < L, y ∈ annTriSet (p, u i, u (i + 1))} := by
    change {y : R3 | y - p ∈ closedCube3 ρ} ∩ F_core =
      {y : R3 | y - p ∈ closedCube3 ρ} ∩
        {y : R3 | ∃ i < U.length,
          y ∈ annTriSet (p, (fun k => U.getD (k % U.length) 0) i,
            (fun k => U.getD (k % U.length) 0) (i + 1))}
    rw [← hStarEq, ← hCarr_Kf']
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, annSurfCarrier]
    constructor
    · rintro ⟨hy_cube, τ, hτ, hy_τ⟩
      refine ⟨hy_cube, τ, hτ, ?_, hy_τ⟩
      by_contra hp_nτ
      have hτ_filt : τ ∈ S_nonInc := List.mem_filter.mpr ⟨hτ, decide_eq_true hp_nτ⟩
      exact Set.disjoint_left.mp (hCube_disj_nonInc τ hτ_filt) hy_cube hy_τ
    · rintro ⟨hy_cube, τ, hτ, _, hy_τ⟩
      exact ⟨hy_cube, τ, hτ, hy_τ⟩

  have hCone_Fcore :
      {y : R3 | y - p ∈ closedCube3 ρ} ∩ F_core =
        {y : R3 | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ plEdgeUnion V_γ, y = p + (s * ρ) • q} :=
    hCube_star_eq.trans hCone_star

  obtain ⟨α_hat, α_hat_inv, hHomeo, hα0, hαOpen, hαEq⟩ :=
    hCone V_γ hSimp_γ hBdry_γ

  let V_p : Set R3 := {y : R3 | y - p ∈ openCube3 ρ}
  let W_pos : Set R3 := {y : R3 | y ∈ V_p ∧ 0 < (1 : ℝ) * (α_hat_inv (ρ⁻¹ • (y - p))) 1}
  let W_neg : Set R3 := {y : R3 | y ∈ V_p ∧ (1 : ℝ) * (α_hat_inv (ρ⁻¹ • (y - p))) 1 < 0}

  obtain ⟨hOpen_Vp, hp_Vp, hConv_Vp, hOpen_Wpos, hOpen_Wneg, hDisj_W,
      _hWpos_sub, _hWneg_sub, hVp_diff1, _, hDichot1⟩ :=
    csus_tsl_cube_cone_chambers_and_halfball p ρ 1 F_core V_γ α_hat α_hat_inv
      hρ_pos (Or.inl rfl) hCone_Fcore hHomeo hαOpen hαEq

  have hOpen_sub_closed : ∀ {y : R3}, y ∈ V_p → y - p ∈ closedCube3 ρ :=
    fun hy i => le_of_lt (hy i)

  have hVp_sub_Oamb : V_p ⊆ O_amb :=
    fun _ hy => hCube_sub_Oamb (hOpen_sub_closed hy)

  have hTriOrtho : ∀ (τ : AnnTri3), ∀ w ∈ annTriSet τ,
      inner ℝ (csus_tsl_triNormal σ_ori τ) (w - τ.1) = 0 := by
    intro τ
    have hCross_u : ∀ a b : R3, inner ℝ (crossR3 a b) a = 0 := by
      intro a b
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [crossR3, BraidClosure.mkR3]
      ring
    have hCross_v : ∀ a b : R3, inner ℝ (crossR3 a b) b = 0 := by
      intro a b
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [crossR3, BraidClosure.mkR3]
      ring
    let H : Set R3 := {w : R3 | inner ℝ (csus_tsl_triNormal σ_ori τ) (w - τ.1) = 0}
    have hSub : ({τ.1, τ.2.1, τ.2.2} : Set R3) ⊆ H := by
      intro x hx
      change inner ℝ (σ_ori • crossR3 (τ.2.2 - τ.1) (τ.2.1 - τ.1)) (x - τ.1) = 0
      rw [inner_smul_left]
      rcases hx with rfl | rfl | hx2
      · simp
      · simp [hCross_v]
      · rw [Set.mem_singleton_iff] at hx2
        subst hx2
        simp [hCross_u]
    have hConv_H : Convex ℝ H := by
      intro x hx y hy a b _ _ hab
      change inner ℝ (csus_tsl_triNormal σ_ori τ) ((a • x + b • y) - τ.1) = 0
      have h_lin : (a • x + b • y) - τ.1 = a • (x - τ.1) + b • (y - τ.1) := by
        calc (a • x + b • y) - τ.1
            = (a • x + b • y) - (a + b) • τ.1 := by rw [hab, one_smul]
          _ = a • (x - τ.1) + b • (y - τ.1) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [h_lin, inner_add_right, inner_smul_right, inner_smul_right,
        show inner ℝ (csus_tsl_triNormal σ_ori τ) (x - τ.1) = 0 from hx,
        show inner ℝ (csus_tsl_triNormal σ_ori τ) (y - τ.1) = 0 from hy]
      ring
    exact convexHull_min hSub hConv_H

  let HasNormalSign : AnnTri3 → ℝ → Prop := fun τ η =>
    ∀ q ∈ V_p ∩ csus_tsl_triRelInt τ,
      ∃ δ_q : ℝ, 0 < δ_q ∧ ∀ s ∈ Set.Ioo (0 : ℝ) δ_q,
        q + s • csus_tsl_triNormal σ_ori τ ∈ (if η = 1 then W_pos else W_neg) ∧
        q - s • csus_tsl_triNormal σ_ori τ ∈ (if η = 1 then W_neg else W_pos)

  have hSignExcl : ∀ (Δ : AnnTri3), (V_p ∩ csus_tsl_triRelInt Δ).Nonempty →
      HasNormalSign Δ 1 → HasNormalSign Δ (-1) → False := by
    rintro Δ ⟨q₀, hq₀⟩ hPos hNeg
    obtain ⟨δ₁, hδ₁, h1⟩ := hPos q₀ hq₀
    obtain ⟨δ₂, hδ₂, h2⟩ := hNeg q₀ hq₀
    let s₀ : ℝ := min δ₁ δ₂ / 2
    have hs₁ : s₀ ∈ Set.Ioo (0 : ℝ) δ₁ :=
      ⟨by positivity, by dsimp only [s₀]; linarith [min_le_left δ₁ δ₂]⟩
    have hs₂ : s₀ ∈ Set.Ioo (0 : ℝ) δ₂ :=
      ⟨by positivity, by dsimp only [s₀]; linarith [min_le_right δ₁ δ₂]⟩
    have hm1 := (h1 s₀ hs₁).1
    have hm2 := (h2 s₀ hs₂).1
    simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hm1 hm2
    exact Set.disjoint_left.mp hDisj_W hm1 hm2

  have hSignTransfer : ∀ {Δ τ : AnnTri3} {κ η : ℝ},
      0 < κ →
      csus_tsl_triRelInt Δ ⊆ csus_tsl_triRelInt τ →
      csus_tsl_triNormal σ_ori Δ = κ • csus_tsl_triNormal σ_ori τ →
      HasNormalSign τ η →
      HasNormalSign Δ η := by
    intro Δ τ κ η hκ hSub hNorm hSign q hq
    obtain ⟨δ_τ, hδ_τ, hδ_prop⟩ := hSign q ⟨hq.1, hSub hq.2⟩
    refine ⟨δ_τ / κ, div_pos hδ_τ hκ, ?_⟩
    intro s hs
    have hs' : s * κ ∈ Set.Ioo (0 : ℝ) δ_τ :=
      ⟨mul_pos hs.1 hκ, (lt_div_iff₀ hκ).mp hs.2⟩
    rw [hNorm, smul_smul]
    exact hδ_prop (s * κ) hs'

  have hTriSignConst : ∀ τ ∈ K_fcore, HasNormalSign τ 1 ∨ HasNormalSign τ (-1) := by
    intro τ hτ
    let ν := csus_tsl_triNormal σ_ori τ
    have hConv_rel : Convex ℝ (csus_tsl_triRelInt τ) := (hTriConvNorm τ hτ).1
    have hν_ne : ν ≠ 0 := (hTriConvNorm τ hτ).2
    have hν_norm_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν_ne
    have hν_sq_pos : 0 < inner ℝ ν ν := by
      rw [real_inner_self_eq_norm_sq]
      positivity
    let C_τ : Set R3 := V_p ∩ csus_tsl_triRelInt τ
    have hPre_C : IsPreconnected C_τ := (hConv_Vp.inter hConv_rel).isPreconnected
    let G_pos : Set R3 :=
      {z : R3 | ∃ q ∈ C_τ, ∃ r_q : ℝ, 0 < r_q ∧ z ∈ Metric.ball q (r_q / 4) ∧
        (∀ y ∈ Metric.ball q r_q, 0 < inner ℝ ν (y - q) → y ∈ W_pos) ∧
        (∀ y ∈ Metric.ball q r_q, inner ℝ ν (y - q) < 0 → y ∈ W_neg)}
    let G_neg : Set R3 :=
      {z : R3 | ∃ q ∈ C_τ, ∃ r_q : ℝ, 0 < r_q ∧ z ∈ Metric.ball q (r_q / 4) ∧
        (∀ y ∈ Metric.ball q r_q, 0 < inner ℝ ν (y - q) → y ∈ W_neg) ∧
        (∀ y ∈ Metric.ball q r_q, inner ℝ ν (y - q) < 0 → y ∈ W_pos)}
    have hOpen_Gp : IsOpen G_pos := by
      rw [Metric.isOpen_iff]
      rintro z ⟨q, hq, r_q, hr_q, hz, h1, h2⟩
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
      exact ⟨δ, hδ, fun z' hz' => ⟨q, hq, r_q, hr_q, hsub hz', h1, h2⟩⟩
    have hOpen_Gn : IsOpen G_neg := by
      rw [Metric.isOpen_iff]
      rintro z ⟨q, hq, r_q, hr_q, hz, h1, h2⟩
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
      exact ⟨δ, hδ, fun z' hz' => ⟨q, hq, r_q, hr_q, hsub hz', h1, h2⟩⟩
    have hCover_C : C_τ ⊆ G_pos ∪ G_neg := by
      intro q hq
      obtain ⟨r_vp, hr_vp, hsub_vp⟩ := Metric.isOpen_iff.mp hOpen_Vp q hq.1
      obtain ⟨r_iso, hr_iso, hiso⟩ := hTriIso τ hτ q hq.2
      let r_q : ℝ := min r_vp r_iso
      have hr_q : 0 < r_q := lt_min hr_vp hr_iso
      have hsub_q : Metric.ball q r_q ⊆ V_p :=
        (Metric.ball_subset_ball (min_le_left _ _)).trans hsub_vp
      have hiso_q : Metric.ball q r_q ∩ F_core =
          {y : R3 | y ∈ Metric.ball q r_q ∧ inner ℝ ν (y - q) = 0} := by
        rw [← hCarr_Kf']
        ext y
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hy_b, hy_S⟩
          have hy_iso : y ∈ Metric.ball q r_iso ∩ annSurfCarrier K_fcore :=
            ⟨Metric.ball_subset_ball (min_le_right _ _) hy_b, hy_S⟩
          rw [hiso] at hy_iso
          exact ⟨hy_b, hy_iso.2⟩
        · rintro ⟨hy_b, hy_0⟩
          have hy_iso : y ∈ {z : R3 | z ∈ Metric.ball q r_iso ∧ inner ℝ ν (z - q) = 0} :=
            ⟨Metric.ball_subset_ball (min_le_right _ _) hy_b, hy_0⟩
          rw [← hiso] at hy_iso
          exact ⟨hy_b, hy_iso.2⟩
      have hq_F : q ∈ V_p ∩ F_core := by
        refine ⟨hq.1, ?_⟩
        rw [← hCarr_Kf']
        exact ⟨τ, hτ, hq.2.1⟩
      rcases hDichot1 q hq_F ν hν_ne r_q hr_q hsub_q hiso_q with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨q, hq, r_q, hr_q, Metric.mem_ball_self (by positivity), h1, h2⟩
      · exact Or.inr ⟨q, hq, r_q, hr_q, Metric.mem_ball_self (by positivity), h1, h2⟩
    have hOrthoPair : ∀ q₁ ∈ C_τ, ∀ q₂ ∈ C_τ, inner ℝ ν (q₂ - q₁) = 0 := by
      intro q₁ hq₁ q₂ hq₂
      have h1 := hTriOrtho τ q₁ hq₁.2.1
      have h2 := hTriOrtho τ q₂ hq₂.2.1
      have hsub : q₂ - q₁ = (q₂ - τ.1) - (q₁ - τ.1) := by abel
      rw [hsub, inner_sub_right, h2, h1, sub_zero]
    have hDisj_G : Disjoint G_pos G_neg := by
      rw [Set.disjoint_left]
      rintro z ⟨q₁, hq₁, r₁_q, hr₁_q, hz₁, h1_pos, _⟩ ⟨q₂, hq₂, r₂_q, hr₂_q, hz₂, h2_neg, _⟩
      have hd₁ : dist z q₁ < r₁_q / 4 := hz₁
      have hd₂ : dist z q₂ < r₂_q / 4 := hz₂
      have hd₁₂ : dist q₁ q₂ < r₁_q / 4 + r₂_q / 4 := by
        calc dist q₁ q₂ ≤ dist q₁ z + dist z q₂ := dist_triangle q₁ z q₂
          _ = dist z q₁ + dist z q₂ := by rw [dist_comm q₁ z]
          _ < r₁_q / 4 + r₂_q / 4 := add_lt_add hd₁ hd₂
      by_cases hle : r₂_q ≤ r₁_q
      · let s_star : ℝ := r₂_q / (2 * (‖ν‖ + 1))
        have hs_pos : 0 < s_star := by positivity
        let y_star : R3 := q₂ + s_star • ν
        have hdist_y2 : dist y_star q₂ < r₂_q / 2 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          dsimp only [s_star]
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hy_b2 : y_star ∈ Metric.ball q₂ r₂_q :=
          Metric.mem_ball.mpr (by linarith)
        have hy_b1 : y_star ∈ Metric.ball q₁ r₁_q := by
          rw [Metric.mem_ball]
          calc dist y_star q₁ ≤ dist y_star q₂ + dist q₂ q₁ := dist_triangle y_star q₂ q₁
            _ = dist y_star q₂ + dist q₁ q₂ := by rw [dist_comm q₂ q₁]
            _ < r₂_q / 2 + (r₁_q / 4 + r₂_q / 4) := add_lt_add hdist_y2 hd₁₂
            _ ≤ r₁_q := by linarith
        have hin_2 : 0 < inner ℝ ν (y_star - q₂) := by
          dsimp only [y_star]
          rw [add_sub_cancel_left, inner_smul_right]
          exact mul_pos hs_pos hν_sq_pos
        have hin_1 : 0 < inner ℝ ν (y_star - q₁) := by
          have hsplit : y_star - q₁ = (y_star - q₂) + (q₂ - q₁) := by abel
          rw [hsplit, inner_add_right, hOrthoPair q₁ hq₁ q₂ hq₂, add_zero]
          exact hin_2
        exact Set.disjoint_left.mp hDisj_W (h1_pos y_star hy_b1 hin_1) (h2_neg y_star hy_b2 hin_2)
      · have hlt : r₁_q < r₂_q := not_le.mp hle
        let s_star : ℝ := r₁_q / (2 * (‖ν‖ + 1))
        have hs_pos : 0 < s_star := by positivity
        let y_star : R3 := q₁ + s_star • ν
        have hdist_y1 : dist y_star q₁ < r₁_q / 2 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
          dsimp only [s_star]
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have hy_b1 : y_star ∈ Metric.ball q₁ r₁_q :=
          Metric.mem_ball.mpr (by linarith)
        have hy_b2 : y_star ∈ Metric.ball q₂ r₂_q := by
          rw [Metric.mem_ball]
          calc dist y_star q₂ ≤ dist y_star q₁ + dist q₁ q₂ := dist_triangle y_star q₁ q₂
            _ < r₁_q / 2 + (r₁_q / 4 + r₂_q / 4) := add_lt_add hdist_y1 hd₁₂
            _ ≤ r₂_q := by linarith
        have hin_1 : 0 < inner ℝ ν (y_star - q₁) := by
          dsimp only [y_star]
          rw [add_sub_cancel_left, inner_smul_right]
          exact mul_pos hs_pos hν_sq_pos
        have hin_2 : 0 < inner ℝ ν (y_star - q₂) := by
          have hsplit : y_star - q₂ = (y_star - q₁) + (q₁ - q₂) := by abel
          rw [hsplit, inner_add_right, hOrthoPair q₂ hq₂ q₁ hq₁, add_zero]
          exact hin_1
        exact Set.disjoint_left.mp hDisj_W (h1_pos y_star hy_b1 hin_1) (h2_neg y_star hy_b2 hin_2)
    have hExtractPos : C_τ ⊆ G_pos → HasNormalSign τ 1 := by
      intro hSub q hq
      obtain ⟨q', hq', r_q, hr_q, hq_b, h1, h2⟩ := hSub hq
      let δ_q : ℝ := r_q / (2 * (‖ν‖ + 1))
      refine ⟨δ_q, by positivity, ?_⟩
      intro s hs
      simp only [↓reduceIte]
      have hs_norm : s * ‖ν‖ < r_q / 2 := by
        calc s * ‖ν‖ < δ_q * ‖ν‖ := mul_lt_mul_of_pos_right hs.2 hν_norm_pos
          _ = r_q * ‖ν‖ / (2 * (‖ν‖ + 1)) := by dsimp only [δ_q]; ring
          _ < r_q / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
      have hb_pos : q + s • ν ∈ Metric.ball q' r_q := by
        rw [Metric.mem_ball]
        calc dist (q + s • ν) q' ≤ dist (q + s • ν) q + dist q q' := dist_triangle _ _ _
          _ = s * ‖ν‖ + dist q q' := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hs.1)]
          _ < r_q / 2 + r_q / 4 := add_lt_add hs_norm hq_b
          _ < r_q := by linarith
      have hb_neg : q - s • ν ∈ Metric.ball q' r_q := by
        rw [Metric.mem_ball]
        calc dist (q - s • ν) q' ≤ dist (q - s • ν) q + dist q q' := dist_triangle _ _ _
          _ = s * ‖ν‖ + dist q q' := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg (le_of_lt hs.1)]
          _ < r_q / 2 + r_q / 4 := add_lt_add hs_norm hq_b
          _ < r_q := by linarith
      have hin_pos : 0 < inner ℝ ν ((q + s • ν) - q') := by
        have hsp : (q + s • ν) - q' = s • ν + (q - q') := by abel
        rw [hsp, inner_add_right, inner_smul_right, hOrthoPair q' hq' q hq, add_zero]
        exact mul_pos hs.1 hν_sq_pos
      have hin_neg : inner ℝ ν ((q - s • ν) - q') < 0 := by
        have hsp : (q - s • ν) - q' = -(s • ν) + (q - q') := by abel
        rw [hsp, inner_add_right, inner_neg_right, inner_smul_right,
          hOrthoPair q' hq' q hq, add_zero, neg_lt_zero]
        exact mul_pos hs.1 hν_sq_pos
      exact ⟨h1 _ hb_pos hin_pos, h2 _ hb_neg hin_neg⟩
    have hExtractNeg : C_τ ⊆ G_neg → HasNormalSign τ (-1) := by
      intro hSub q hq
      obtain ⟨q', hq', r_q, hr_q, hq_b, h1, h2⟩ := hSub hq
      let δ_q : ℝ := r_q / (2 * (‖ν‖ + 1))
      refine ⟨δ_q, by positivity, ?_⟩
      intro s hs
      simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      have hs_norm : s * ‖ν‖ < r_q / 2 := by
        calc s * ‖ν‖ < δ_q * ‖ν‖ := mul_lt_mul_of_pos_right hs.2 hν_norm_pos
          _ = r_q * ‖ν‖ / (2 * (‖ν‖ + 1)) := by dsimp only [δ_q]; ring
          _ < r_q / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
      have hb_pos : q + s • ν ∈ Metric.ball q' r_q := by
        rw [Metric.mem_ball]
        calc dist (q + s • ν) q' ≤ dist (q + s • ν) q + dist q q' := dist_triangle _ _ _
          _ = s * ‖ν‖ + dist q q' := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hs.1)]
          _ < r_q / 2 + r_q / 4 := add_lt_add hs_norm hq_b
          _ < r_q := by linarith
      have hb_neg : q - s • ν ∈ Metric.ball q' r_q := by
        rw [Metric.mem_ball]
        calc dist (q - s • ν) q' ≤ dist (q - s • ν) q + dist q q' := dist_triangle _ _ _
          _ = s * ‖ν‖ + dist q q' := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg (le_of_lt hs.1)]
          _ < r_q / 2 + r_q / 4 := add_lt_add hs_norm hq_b
          _ < r_q := by linarith
      have hin_pos : 0 < inner ℝ ν ((q + s • ν) - q') := by
        have hsp : (q + s • ν) - q' = s • ν + (q - q') := by abel
        rw [hsp, inner_add_right, inner_smul_right, hOrthoPair q' hq' q hq, add_zero]
        exact mul_pos hs.1 hν_sq_pos
      have hin_neg : inner ℝ ν ((q - s • ν) - q') < 0 := by
        have hsp : (q - s • ν) - q' = -(s • ν) + (q - q') := by abel
        rw [hsp, inner_add_right, inner_neg_right, inner_smul_right,
          hOrthoPair q' hq' q hq, add_zero, neg_lt_zero]
        exact mul_pos hs.1 hν_sq_pos
      exact ⟨h1 _ hb_pos hin_pos, h2 _ hb_neg hin_neg⟩
    by_cases hC_ne : C_τ.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hC_ne
      rcases hCover_C hq₀ with hq₀_p | hq₀_n
      · exact Or.inl (hExtractPos (hPre_C.subset_left_of_subset_union
          hOpen_Gp hOpen_Gn hDisj_G hCover_C ⟨q₀, hq₀, hq₀_p⟩))
      · exact Or.inr (hExtractNeg (hPre_C.subset_right_of_subset_union
          hOpen_Gp hOpen_Gn hDisj_G hCover_C ⟨q₀, hq₀, hq₀_n⟩))
    · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
      left
      intro q hq
      change q ∈ C_τ at hq
      rw [hC_ne] at hq
      exact False.elim hq

  have hFanHasSign : ∀ i < L, ∃ η : ℝ, (η = 1 ∨ η = -1) ∧
      HasNormalSign (p, u i, u (i + 1)) η := by
    intro i hi
    obtain ⟨τ, hτ, κ, _, hκ, hSub, hNorm⟩ := hFanToSurf i hi
    rcases hTriSignConst τ hτ with h1 | h2
    · exact ⟨1, Or.inl rfl, hSignTransfer hκ hSub hNorm h1⟩
    · exact ⟨-1, Or.inr rfl, hSignTransfer hκ hSub hNorm h2⟩

  have hAdjStep : ∀ i < L,
      let i' := (i + 1) % L
      (V_p ∩ csus_tsl_triRelInt (p, u i, u (i + 1))).Nonempty ∧
      ∀ {η₁ η₂ : ℝ}, (η₁ = 1 ∨ η₁ = -1) → (η₂ = 1 ∨ η₂ = -1) →
        HasNormalSign (p, u i, u (i + 1)) η₁ →
        HasNormalSign (p, u i', u (i' + 1)) η₂ →
        η₁ = η₂ := by
    intro i hi
    have hL_pos : 0 < L := by omega
    let i' : ℕ := (i + 1) % L
    have hi' : i' < L := Nat.mod_lt _ hL_pos
    have hu_i' : u i' = u (i + 1) := by
      dsimp only [u, i']
      rw [Nat.mod_mod]
    have hu_i'1 : u (i' + 1) = u (i + 2) := by
      dsimp only [u, i']
      rw [Nat.mod_add_mod]
    have hCol_next : ¬ Collinear ℝ ({p, u (i + 1), u (i + 2)} : Set R3) := by
      rw [← hu_i', ← hu_i'1]
      exact hFanCol' i' hi'
    have hu1_ne_p : u (i + 1) ≠ p := by
      intro hEq
      apply hFanCol' i hi
      rw [hEq]
      have hSet : ({p, u i, p} : Set R3) = {p, u i} := by
        ext x; simp [or_comm]
      rw [hSet]
      exact collinear_pair ℝ p (u i)
    let t₀ : ℝ := min (1 / 2) (ρ / (2 * (‖u (i + 1) - p‖ + 1)))
    have ht₀_pos : 0 < t₀ := by positivity
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let z_star : R3 := (1 - t₀) • p + t₀ • u (i + 1)
    have hz_seg : z_star ∈ openSegment ℝ p (u (i + 1)) :=
      ⟨1 - t₀, t₀, by linarith, ht₀_pos, by ring, rfl⟩
    have hz_sub_p : z_star - p = t₀ • (u (i + 1) - p) := by
      dsimp only [z_star]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hz_ne_p : z_star ≠ p := by
      intro hEq
      have h0 : t₀ • (u (i + 1) - p) = 0 := by rw [← hz_sub_p, hEq, sub_self]
      rcases smul_eq_zero.mp h0 with ht0 | hsub0
      · linarith
      · exact hu1_ne_p (sub_eq_zero.mp hsub0)
    have hz_Vp : z_star ∈ V_p := by
      intro k
      have hcoord : |(z_star - p) k| ≤ ‖z_star - p‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (z_star - p) k
      have hnorm : ‖z_star - p‖ < ρ := by
        rw [hz_sub_p, norm_smul, Real.norm_of_nonneg (le_of_lt ht₀_pos)]
        have hle : t₀ * ‖u (i + 1) - p‖ ≤
            (ρ / (2 * (‖u (i + 1) - p‖ + 1))) * ‖u (i + 1) - p‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        have hlt : (ρ / (2 * (‖u (i + 1) - p‖ + 1))) * ‖u (i + 1) - p‖ < ρ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          have hnn : 0 ≤ ‖u (i + 1) - p‖ := norm_nonneg _
          nlinarith
        exact lt_of_le_of_lt hle hlt
      exact lt_of_le_of_lt hcoord hnorm
    have hz_in_Δi : z_star ∈ annTriSet (p, u i, u (i + 1)) := by
      have hseg_sub : segment ℝ p (u (i + 1)) ⊆ annTriSet (p, u i, u (i + 1)) := by
        rw [← convexHull_pair]
        exact convexHull_mono (by intro x hx; rcases hx with rfl | hx <;> simp_all)
      exact hseg_sub (openSegment_subset_segment ℝ p (u (i + 1)) hz_seg)
    let J_avoid : Finset ℕ := (Finset.range L).filter (fun j => j ≠ i ∧ j ≠ i')
    let Avoid_set : Set R3 := ⋃ j ∈ J_avoid, annTriSet (p, u j, u (j + 1))
    have hClosed_Avoid : IsClosed Avoid_set := by
      refine isClosed_biUnion_finset ?_
      intro j _
      have hFin : ({p, u j, u (j + 1)} : Set R3).Finite := by simp
      exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed
    have hz_not_Avoid : z_star ∉ Avoid_set := by
      intro hzA
      rw [Set.mem_iUnion₂] at hzA
      rcases hzA with ⟨j, hj_mem, hz_j⟩
      have hj_lt : j < L := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
      obtain ⟨hj_ne_i, hj_ne_i'⟩ := (Finset.mem_filter.mp hj_mem).2
      by_cases hj1_i : (j + 1) % L = i
      · have hu_j1 : u (j + 1) = u i := by
          dsimp only [u]
          rw [hj1_i, Nat.mod_eq_of_lt hi]
        have hu_j2 : u (j + 2) = u (i + 1) := by
          dsimp only [u]
          have hmod : (j + 2) % L = (i + 1) % L := by
            calc (j + 2) % L = ((j + 1) % L + 1) % L := by rw [Nat.mod_add_mod]
              _ = (i + 1) % L := by rw [hj1_i]
          rw [hmod]
        have hInter := hFanAdj' j hj_lt
        rw [hu_j1, hu_j2] at hInter
        have hz_ui : z_star ∈ segment ℝ p (u i) := by
          have hz_j' : z_star ∈ annTriSet (p, u j, u i) := by rwa [← hu_j1]
          have hm : z_star ∈ annTriSet (p, u j, u i) ∩ annTriSet (p, u i, u (i + 1)) :=
            ⟨hz_j', hz_in_Δi⟩
          rwa [hInter] at hm
        rcases hz_ui with ⟨a, b, _, _, hab, hab_eq⟩
        have hz_sub_ui : z_star - p = b • (u i - p) := by
          rw [← hab_eq]
          calc (a • p + b • u i) - p
              = (a • p + b • u i) - (a + b) • p := by rw [hab, one_smul]
            _ = b • (u i - p) := by rw [add_smul, smul_sub]; abel
        have hrel : u (i + 1) - p = (b / t₀) • (u i - p) := by
          have heq : t₀ • (u (i + 1) - p) = b • (u i - p) := hz_sub_p.symm.trans hz_sub_ui
          calc u (i + 1) - p = t₀⁻¹ • (t₀ • (u (i + 1) - p)) := by
                rw [inv_smul_smul₀ (ne_of_gt ht₀_pos)]
            _ = t₀⁻¹ • (b • (u i - p)) := by rw [heq]
            _ = (b / t₀) • (u i - p) := by rw [smul_smul, div_eq_inv_mul]
        apply hFanCol' i hi
        rw [collinear_iff_of_mem (Set.mem_insert p _)]
        refine ⟨u i - p, ?_⟩
        intro x hx
        rcases hx with rfl | rfl | hx2
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp [vadd_eq_add]⟩
        · rw [Set.mem_singleton_iff] at hx2
          subst hx2
          refine ⟨b / t₀, ?_⟩
          simp only [vadd_eq_add]
          rw [← hrel, sub_add_cancel]
      · have hInter := hFanDisj' i hi j hj_lt hj_ne_i.symm hj_ne_i'.symm hj1_i
        have hm : z_star ∈ ({p} : Set R3) := by
          rw [← hInter]
          exact ⟨hz_in_Δi, hz_j⟩
        exact hz_ne_p (Set.mem_singleton_iff.mp hm)
    obtain ⟨r_z, hr_z, hBall_z⟩ :=
      Metric.isOpen_iff.mp (hOpen_Vp.sdiff hClosed_Avoid) z_star ⟨hz_Vp, hz_not_Avoid⟩
    obtain ⟨q_prev, q_next, hq_prev, hq_next, hBridge⟩ :=
      csus_tsl_dihedral_ray_wedge_bridge σ_ori p (u i) (u (i + 1)) (u (i + 2)) z_star r_z
        hσ_ori (hFanCol' i hi) hCol_next (le_of_eq (hFanAdj' i hi)) hz_seg hr_z
    have hSub_half : Metric.ball z_star (r_z / 2) ⊆ V_p :=
      (Metric.ball_subset_ball (by linarith)).trans (fun y hy => (hBall_z hy).1)
    have hq_prev_C : q_prev ∈ V_p ∩ csus_tsl_triRelInt (p, u i, u (i + 1)) :=
      ⟨hSub_half hq_prev.1, hq_prev.2⟩
    have hq_next_C : q_next ∈ V_p ∩ csus_tsl_triRelInt (p, u i', u (i' + 1)) := by
      rw [hu_i', hu_i'1]
      exact ⟨hSub_half hq_next.1, hq_next.2⟩
    refine ⟨⟨q_prev, hq_prev_C⟩, ?_⟩
    intro η₁ η₂ hη₁ hη₂ hSign₁ hSign₂
    obtain ⟨δ_prev, hδ_prev, hPrevProp⟩ := hSign₁ q_prev hq_prev_C
    obtain ⟨δ_next, hδ_next, hNextProp⟩ := hSign₂ q_next hq_next_C
    obtain ⟨s_prev, hs_prev, s_next, hs_next, P_wedge, hPre_P, hP_ball,
        hy_prev_P, hy_next_P, hDisj_P1, hDisj_P2⟩ :=
      hBridge δ_prev δ_next hδ_prev hδ_next
    have hP_sub_W : P_wedge ⊆ W_pos ∪ W_neg := by
      rw [← hVp_diff1]
      intro y hy
      have hy_b : y ∈ Metric.ball z_star r_z := hP_ball hy
      have hy_Vp : y ∈ V_p := (hBall_z hy_b).1
      have hy_nA : y ∉ Avoid_set := (hBall_z hy_b).2
      refine ⟨hy_Vp, ?_⟩
      intro hy_F
      have hy_star : y ∈ {z : R3 | z - p ∈ closedCube3 ρ} ∩ F_core :=
        ⟨hOpen_sub_closed hy_Vp, hy_F⟩
      rw [hCube_star_eq] at hy_star
      rcases hy_star.2 with ⟨j, hj, hy_j⟩
      by_cases hji : j = i
      · subst hji
        exact Set.disjoint_left.mp hDisj_P1 hy hy_j
      · by_cases hji' : j = i'
        · subst hji'
          rw [hu_i', hu_i'1] at hy_j
          exact Set.disjoint_left.mp hDisj_P2 hy hy_j
        · apply hy_nA
          rw [Set.mem_iUnion₂]
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hji, hji'⟩, hy_j⟩
    have hy_prev_W := (hPrevProp s_prev hs_prev).1
    have hy_next_W := (hNextProp s_next hs_next).1
    rw [hu_i', hu_i'1] at hy_next_W
    rcases hη₁ with rfl | rfl <;> rcases hη₂ with rfl | rfl
    · rfl
    · exfalso
      simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hy_prev_W hy_next_W
      have hSubP : P_wedge ⊆ W_pos :=
        hPre_P.subset_left_of_subset_union hOpen_Wpos hOpen_Wneg hDisj_W hP_sub_W
          ⟨_, hy_prev_P, hy_prev_W⟩
      exact Set.disjoint_left.mp hDisj_W (hSubP hy_next_P) hy_next_W
    · exfalso
      simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hy_prev_W hy_next_W
      have hSubP : P_wedge ⊆ W_pos :=
        hPre_P.subset_left_of_subset_union hOpen_Wpos hOpen_Wneg hDisj_W hP_sub_W
          ⟨_, hy_next_P, hy_next_W⟩
      exact Set.disjoint_left.mp hDisj_W (hSubP hy_prev_P) hy_prev_W
    · rfl

  obtain ⟨ε_p, hε_p, hSign0⟩ := hFanHasSign 0 (by omega)

  have hAllFanSign : ∀ i < L, HasNormalSign (p, u i, u (i + 1)) ε_p := by
    intro i
    induction i with
    | zero =>
      intro _
      exact hSign0
    | succ k ih =>
      intro hk1
      have hk : k < L := Nat.lt_of_succ_lt hk1
      have hSign_k : HasNormalSign (p, u k, u (k + 1)) ε_p := ih hk
      obtain ⟨η_next, hη_next, hSign_next⟩ := hFanHasSign (k + 1) hk1
      have hmod : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt hk1
      have hSign_mod : HasNormalSign (p, u ((k + 1) % L), u ((k + 1) % L + 1)) η_next := by
        rwa [hmod]
      have hEq : ε_p = η_next :=
        (hAdjStep k hk).2 hε_p hη_next hSign_k hSign_mod
      rwa [hEq]

  have hAllSurfSign : ∀ τ ∈ K_fcore, HasNormalSign τ ε_p := by
    intro τ hτ
    by_cases hC_ne : (V_p ∩ csus_tsl_triRelInt τ).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hC_ne
      have hp_τ : p ∈ annTriSet τ := by
        by_contra hp_nτ
        have hτ_filt : τ ∈ S_nonInc := List.mem_filter.mpr ⟨hτ, decide_eq_true hp_nτ⟩
        exact Set.disjoint_left.mp (hCube_disj_nonInc τ hτ_filt)
          (hOpen_sub_closed hq₀.1) hq₀.2.1
      obtain ⟨i, hi, κ, hκ, hSub, hNorm⟩ := hSurfToFan τ hτ hp_τ
      have hΔ_ne : (V_p ∩ csus_tsl_triRelInt (p, u i, u (i + 1))).Nonempty :=
        (hAdjStep i hi).1
      have hΔ_ε : HasNormalSign (p, u i, u (i + 1)) ε_p := hAllFanSign i hi
      rcases hTriSignConst τ hτ with hτ1 | hτ2
      · have hΔ_1 : HasNormalSign (p, u i, u (i + 1)) 1 :=
          hSignTransfer hκ hSub hNorm hτ1
        rcases hε_p with rfl | rfl
        · exact hτ1
        · exact False.elim (hSignExcl _ hΔ_ne hΔ_1 hΔ_ε)
      · have hΔ_neg1 : HasNormalSign (p, u i, u (i + 1)) (-1) :=
          hSignTransfer hκ hSub hNorm hτ2
        rcases hε_p with rfl | rfl
        · exact False.elim (hSignExcl _ hΔ_ne hΔ_ε hΔ_neg1)
        · exact hτ2
    · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
      intro q hq
      rw [hC_ne] at hq
      exact False.elim hq

  let U_pos : Set R3 := {y : R3 | y ∈ V_p ∧ 0 < ε_p * (α_hat_inv (ρ⁻¹ • (y - p))) 1}
  let U_neg : Set R3 := {y : R3 | y ∈ V_p ∧ ε_p * (α_hat_inv (ρ⁻¹ • (y - p))) 1 < 0}

  obtain ⟨_, _, _, hOpen_Upos, hOpen_Uneg, hDisj_U, hUpos_sub, hUneg_sub, hVp_diff_ε,
      ⟨y_pos, y_neg, H_pos, H_neg, hy_pos, hCont_Hpos, hMaps_Hpos, hEnds_Hpos,
        hy_neg, hCont_Hneg, hMaps_Hneg, hEnds_Hneg⟩, _⟩ :=
    csus_tsl_cube_cone_chambers_and_halfball p ρ ε_p F_core V_γ α_hat α_hat_inv
      hρ_pos hε_p hCone_Fcore hHomeo hαOpen hαEq

  have hUpos_eq : U_pos = if ε_p = 1 then W_pos else W_neg := by
    rcases hε_p with rfl | rfl
    · simp only [↓reduceIte]
      rfl
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      ext y
      simp only [U_pos, W_neg, Set.mem_ofPred_eq]
      exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

  have hUneg_eq : U_neg = if ε_p = 1 then W_neg else W_pos := by
    rcases hε_p with rfl | rfl
    · simp only [↓reduceIte]
      rfl
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      ext y
      simp only [U_neg, W_pos, Set.mem_ofPred_eq]
      exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

  have hVp_sub_Wcore : V_p ⊆ W_core :=
    fun _ hy => interior_subset (hVp_sub_Oamb hy).1

  have hVp_sub_ball : V_p ⊆ Metric.ball p ε :=
    fun _ hy => (hVp_sub_Oamb hy).2

  have hW_inter_Upos : U_pos = W_core ∩ U_pos :=
    (Set.inter_eq_right.mpr (hUpos_sub.trans hVp_sub_Wcore)).symm

  have hW_inter_Uneg : U_neg = W_core ∩ U_neg :=
    (Set.inter_eq_right.mpr (hUneg_sub.trans hVp_sub_Wcore)).symm

  have hVp_sdiff_eq : V_p ∩ (W_core \ F_core) = U_pos ∪ U_neg := by
    have hEq : V_p ∩ (W_core \ F_core) = V_p \ F_core := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hVp_sub_Wcore h.1, h.2⟩⟩
    exact hEq.trans hVp_diff_ε

  refine ⟨ρ, V_γ, α_hat, α_hat_inv, ε_p, V_p, U_pos, U_neg, y_pos, y_neg, H_pos, H_neg,
    hρ_pos, hCube_sub_Oamb, rfl, hSimp_γ, hBdry_γ, hCone_Fcore,
    hHomeo, hα0, hαOpen, hαEq, hε_p, rfl, rfl,
    hOpen_Vp, hp_Vp, hVp_sub_ball,
    hOpen_Upos, hOpen_Uneg, hDisj_U, hUpos_sub, hUneg_sub,
    hW_inter_Upos, hW_inter_Uneg, hDisj_U, hVp_sdiff_eq,
    hy_pos, hCont_Hpos, hMaps_Hpos, hEnds_Hpos,
    hy_neg, hCont_Hneg, hMaps_Hneg, hEnds_Hneg, ?_⟩

  intro τ hτ q hq _ _
  obtain ⟨δ_q, hδ_q, hδ_prop⟩ := hAllSurfSign τ hτ q hq
  refine ⟨δ_q, hδ_q, ?_⟩
  intro s hs
  rw [hUpos_eq, hUneg_eq]
  exact hδ_prop s hs

