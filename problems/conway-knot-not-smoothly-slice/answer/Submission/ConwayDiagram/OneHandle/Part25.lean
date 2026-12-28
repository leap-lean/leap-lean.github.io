import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part83
import Submission.ConwayDiagram.SharedPL.Part91

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem oriented_tri_surf_cube_bdry_charts (hWind : WindingEngineSpec)
    (hSqSep : ∀ P_2D : List (ℝ × ℝ), IsSimplePoly2D P_2D →
      (∀ p ∈ P_2D, |p.1| < 3 ∧ |p.2| < 3) →
      ∃ (D_int : Set (ℝ × ℝ)) (Ψ_2D : ℝ × ℝ → ℝ × ℝ) (goodCells : List BdryChartCell2D),
        polyEdgeSet2D P_2D ⊆ D_int ∧
        D_int ⊆ {p : ℝ × ℝ | |p.1| < 3 ∧ |p.2| < 3} ∧
        IsPreconnected (D_int \ polyEdgeSet2D P_2D) ∧
        (D_int \ polyEdgeSet2D P_2D).Nonempty ∧
        IsPreconnected (closedSquare2 3 \ D_int) ∧
        (-3, -3) ∈ closedSquare2 3 \ D_int ∧
        ContinuousOn Ψ_2D (closedSquare2 3) ∧
        Set.BijOn Ψ_2D (closedSquare2 3) (closedSquare2 3) ∧
        Ψ_2D '' closedSquare2 (3 / 2) = D_int ∧
        (∀ p ∈ closedSquare2 3, (|p.1| = 3 ∨ |p.2| = 3) → Ψ_2D p = p) ∧
        (∀ c ∈ goodCells,
          (interior (bdryChartHalfPlaneSet c.halfPlanes)).Nonempty ∧
          0 < bdryChartCellDet c ∧
          ∀ p ∈ bdryChartHalfPlaneSet c.halfPlanes, Ψ_2D p = bdryChartCellEval c p) ∧
        (∀ i j : Fin goodCells.length, i ≠ j →
          Disjoint (interior (bdryChartHalfPlaneSet goodCells[i].halfPlanes))
            (interior (bdryChartHalfPlaneSet goodCells[j].halfPlanes))) ∧
        (⋃ c ∈ goodCells, bdryChartHalfPlaneSet c.halfPlanes) = closedSquare2 3)
    (M O_sup : Set R3) (cells_M : List PolyCell3) (K : List AnnTri3)
    (hComp_M : IsCompact M)
    (hOpen_Osup : IsOpen O_sup)
    (hPart_M : IsPolyCellPartition M cells_M)
    (hK_ne : K ≠ [])
    (hOri_K : IsOrientedTriSurf2 K)
    (hBdry_eq : O_sup ∩ (M \ interior M) = O_sup ∩ annSurfCarrier K)
    (hDisj_bdryK : Disjoint O_sup (annBdryCarrier K)) :
    HasSmallCubeBdryChartsOn M O_sup (O_sup ∩ (M \ interior M)) :=
by
  classical
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCube_iff : ∀ (R : ℝ) (z : R3), z ∈ closedCube3 R ↔ bdryCubeNorm z ≤ R := by
    intro R z
    constructor
    · intro hz
      exact max_le (max_le (hz 0) (hz 1)) (hz 2)
    · intro h i
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h)
      · exact le_trans (le_max_right _ _) h
  have hOpenCube_iff : ∀ (R : ℝ) (z : R3), z ∈ openCube3 R ↔ bdryCubeNorm z < R := by
    intro R z
    constructor
    · intro hz
      exact max_lt (max_lt (hz 0) (hz 1)) (hz 2)
    · intro h i
      fin_cases i
      · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h
      · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h
      · exact lt_of_le_of_lt (le_max_right _ _) h
  have hBdryCube_iff : ∀ (R : ℝ) (z : R3), z ∈ plCubeBdry R ↔ bdryCubeNorm z = R := by
    intro R z
    rw [plCubeBdry, Set.mem_sdiff, hCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
  have hNorm_nonneg : ∀ z : R3, 0 ≤ bdryCubeNorm z :=
    fun z => le_trans (abs_nonneg (z 2)) (le_max_right _ _)
  have hNorm_eq_zero_iff : ∀ z : R3, bdryCubeNorm z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have hle : z ∈ closedCube3 0 := (hCube_iff 0 z).mpr (le_of_eq h)
      ext i
      exact abs_nonpos_iff.mp (hle i)
    · rintro rfl
      simp [bdryCubeNorm]
  have hNorm_smul : ∀ (r : ℝ), 0 ≤ r → ∀ z : R3,
      bdryCubeNorm (r • z) = r * bdryCubeNorm z := by
    intro r hr z
    have hcoord : ∀ i : Fin 3, |(r • z) i| = r * |z i| := by
      intro i
      change |r * z i| = r * |z i|
      rw [abs_mul, abs_of_nonneg hr]
    dsimp only [bdryCubeNorm]
    rw [hcoord 0, hcoord 1, hcoord 2,
      ← mul_max_of_nonneg (|z 0|) (|z 1|) hr,
      ← mul_max_of_nonneg (max (|z 0|) (|z 1|)) (|z 2|) hr]

  
  intro y₀ hy₀ R₀ hR₀
  have hy₀_Osup : y₀ ∈ O_sup := hy₀.1
  have hy₀_bdry : y₀ ∈ M \ interior M := hy₀.2
  have hy₀_M : y₀ ∈ M := hy₀.2.1
  have hy₀_surf : y₀ ∈ annSurfCarrier K := by
    have hmem := hy₀
    rw [hBdry_eq] at hmem
    exact hmem.2
  have hy₀_not_bdry : y₀ ∉ annBdryCarrier K :=
    Set.disjoint_left.mp hDisj_bdryK hy₀_Osup

  
  have hStep4 :
      ∃ (V : List R3) (δ_fan : ℝ),
        3 ≤ V.length ∧
        0 < δ_fan ∧
        (∀ j : Fin V.length, ∀ a b : ℝ,
          a • (V[j.val]'j.isLt) +
            b • (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) = 0 →
          a = 0 ∧ b = 0) ∧
        (∀ i j : Fin V.length,
          ∀ α_i β_i α_j β_j : ℝ,
            0 ≤ α_i → 0 ≤ β_i → 0 ≤ α_j → 0 ≤ β_j →
            let w := α_i • (V[i.val]'i.isLt) +
                     β_i • (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
            w = α_j • (V[j.val]'j.isLt) +
                β_j • (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) →
            (((i.val + 1) % V.length = j.val → ∃ t : ℝ, 0 ≤ t ∧ w = t • (V[j.val]'j.isLt)) ∧
             (i.val ≠ j.val → (i.val + 1) % V.length ≠ j.val → (j.val + 1) % V.length ≠ i.val →
               w = 0))) ∧
        (∀ y : R3, bdryCubeNorm (y - y₀) ≤ δ_fan →
          (y ∈ annSurfCarrier K ↔
            ∃ (j : Fin V.length) (α β : ℝ),
              0 ≤ α ∧ 0 ≤ β ∧
              y - y₀ =
                α • (V[j.val]'j.isLt) +
                β • (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))) := by
    clear hWind hSqSep M O_sup cells_M hComp_M hOpen_Osup hPart_M hK_ne hBdry_eq hDisj_bdryK
      R₀ hR₀ hy₀ hy₀_Osup hy₀_bdry hy₀_M hCube_iff hOpenCube_iff hBdryCube_iff
    obtain ⟨hK_nodup, hDir_nodup, hNonCol, hInter, hFan⟩ := hOri_K
    have hCont_cubeNorm : Continuous bdryCubeNorm :=
      (((hCont_coord 0).abs.max (hCont_coord 1).abs).max (hCont_coord 2).abs)
    have hNorm_smul_s4 : ∀ (r : ℝ) (z : R3), 0 ≤ r → bdryCubeNorm (r • z) = r * bdryCubeNorm z :=
      fun r z hr => hNorm_smul r hr z

    
    have hSetPerm3 : ∀ a b c : R3,
        ({b, c, a} : Set R3) = {a, b, c} ∧
        ({c, a, b} : Set R3) = {a, b, c} ∧
        ({b, a, c} : Set R3) = {a, b, c} ∧
        ({a, c, b} : Set R3) = {a, b, c} ∧
        ({c, b, a} : Set R3) = {a, b, c} := by
      intro a b c
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

    have hNonCol_iff : ∀ a b c : R3,
        ¬ Collinear ℝ ({a, b, c} : Set R3) ↔
          (∀ r s : ℝ, r • (b - a) + s • (c - a) = 0 → r = 0 ∧ s = 0) := by
      intro a b c
      have hp₀ : a ∈ ({a, b, c} : Set R3) := by simp
      constructor
      · intro h r s hrs
        by_contra hne
        apply h
        rw [collinear_iff_of_mem hp₀]
        by_cases hr : r = 0
        · have hs : s ≠ 0 := fun hs0 => hne ⟨hr, hs0⟩
          rw [hr, zero_smul, zero_add] at hrs
          have hca : c = a := sub_eq_zero.mp ((smul_eq_zero.mp hrs).resolve_left hs)
          refine ⟨b - a, fun x hx => ?_⟩
          rcases Set.mem_insert_iff.mp hx with hxa | hx1
          · exact ⟨0, by rw [hxa]; simp⟩
          · rcases Set.mem_insert_iff.mp hx1 with hxb | hxc
            · exact ⟨1, by rw [hxb]; simp [vadd_eq_add]⟩
            · exact ⟨0, by rw [Set.mem_singleton_iff.mp hxc, hca]; simp⟩
        · refine ⟨c - a, fun x hx => ?_⟩
          rcases Set.mem_insert_iff.mp hx with hxa | hx1
          · exact ⟨0, by rw [hxa]; simp⟩
          · rcases Set.mem_insert_iff.mp hx1 with hxb | hxc
            · refine ⟨-(r⁻¹ * s), ?_⟩
              have hba : r • (b - a) = (-s) • (c - a) := by
                rw [eq_neg_of_add_eq_zero_left hrs, neg_smul]
              have hba' : b - a = r⁻¹ • ((-s) • (c - a)) := by
                rw [← hba, inv_smul_smul₀ hr]
              rw [smul_smul] at hba'
              have hmul : (-(r⁻¹ * s)) • (c - a) = b - a := by
                rw [hba']; congr 1; ring
              rw [hxb]; simp [vadd_eq_add, hmul]
            · exact ⟨1, by rw [Set.mem_singleton_iff.mp hxc]; simp [vadd_eq_add]⟩
      · intro h hcol
        rw [collinear_iff_of_mem hp₀] at hcol
        obtain ⟨v, hv⟩ := hcol
        obtain ⟨tb, htb⟩ := hv b (by simp)
        obtain ⟨tc, htc⟩ := hv c (by simp)
        have hba : b - a = tb • v := by simp [vadd_eq_add] at htb; rw [htb]; abel
        have hca : c - a = tc • v := by simp [vadd_eq_add] at htc; rw [htc]; abel
        have h0 : tc • (b - a) + (-tb) • (c - a) = 0 := by
          rw [hba, hca, smul_smul, smul_smul, ← add_smul]
          rw [show tc * tb + -tb * tc = 0 by ring, zero_smul]
        obtain ⟨_, hntb⟩ := h tc (-tb) h0
        have htb0 : tb = 0 := by linarith
        rw [htb0, zero_smul] at hba
        have h10 := (h 1 0 (by rw [hba]; simp)).1
        norm_num at h10

    have hNonCol_dist : ∀ a b c : R3,
        ¬ Collinear ℝ ({a, b, c} : Set R3) → a ≠ b ∧ b ≠ c ∧ c ≠ a := by
      intro a b c hnc
      have hli := (hNonCol_iff a b c).mp hnc
      refine ⟨?_, ?_, ?_⟩
      · intro hab; subst hab
        exact one_ne_zero (hli 1 0 (by simp)).1
      · intro hbc; subst hbc
        exact one_ne_zero (hli 1 (-1) (by ext i; simp)).1
      · intro hca; subst hca
        exact one_ne_zero (hli 0 1 (by simp)).2

    
    have hHull2_iff : ∀ a b x : R3,
        x ∈ convexHull ℝ ({a, b} : Set R3) ↔
          ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ x = u • a + v • b := by
      intro a b x
      rw [convexHull_pair, segment_eq_image]
      constructor
      · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        exact ⟨1 - θ, θ, by linarith, hθ0, by ring, rfl⟩
      · rintro ⟨u, v, hu, hv, huv, rfl⟩
        refine ⟨v, ⟨hv, by linarith⟩, ?_⟩
        dsimp only
        rw [show 1 - v = u by linarith]

    have hHull3_iff : ∀ a b c x : R3,
        x ∈ convexHull ℝ ({a, b, c} : Set R3) ↔
          ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            x = w₀ • a + w₁ • b + w₂ • c := by
      intro a b c x
      constructor
      · intro hx
        let H : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
          w₀ + w₁ + w₂ = 1 ∧ z = w₀ • a + w₁ • b + w₂ • c}
        have hSub : ({a, b, c} : Set R3) ⊆ H := by
          intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hz1
          · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
          · rcases Set.mem_insert_iff.mp hz1 with rfl | hzc
            · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
            · rw [Set.mem_singleton_iff.mp hzc]
              exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
        have hConvH : Convex ℝ H := by
          rintro y₁ ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hus, rfl⟩
                 y₂ ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvs, rfl⟩ α β hα hβ hαβ
          refine ⟨α * u₀ + β * v₀, α * u₁ + β * v₁, α * u₂ + β * v₂,
            by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        exact convexHull_min hSub hConvH hx
      · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
        have ha : a ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hb : b ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hc : c ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hConv := convex_convexHull ℝ ({a, b, c} : Set R3)
        by_cases hw12 : w₁ + w₂ = 0
        · have hw1_0 : w₁ = 0 := by linarith
          have hw2_0 : w₂ = 0 := by linarith
          have hw0_1 : w₀ = 1 := by linarith
          rw [hw0_1, hw1_0, hw2_0]; simpa using ha
        · have hw12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hw12)
          let q : R3 := (w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c
          have hq : q ∈ convexHull ℝ ({a, b, c} : Set R3) :=
            hConv hb hc (div_nonneg hw₁ (le_of_lt hw12_pos)) (div_nonneg hw₂ (le_of_lt hw12_pos))
              (by rw [← add_div, div_self hw12])
          have hEq : w₀ • a + w₁ • b + w₂ • c = w₀ • a + (w₁ + w₂) • q := by
            dsimp only [q]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw12, mul_div_cancel₀ _ hw12, add_assoc]
          rw [hEq]
          exact hConv ha hq hw₀ (le_of_lt hw12_pos) (by linarith)

    have hBaryUniq : ∀ a b c : R3, ¬ Collinear ℝ ({a, b, c} : Set R3) →
        ∀ u₀ u₁ u₂ w₀ w₁ w₂ : ℝ, u₀ + u₁ + u₂ = 1 → w₀ + w₁ + w₂ = 1 →
          u₀ • a + u₁ • b + u₂ • c = w₀ • a + w₁ • b + w₂ • c →
          u₀ = w₀ ∧ u₁ = w₁ ∧ u₂ = w₂ := by
      intro a b c hnc u₀ u₁ u₂ w₀ w₁ w₂ hus hws hEq
      have hli := (hNonCol_iff a b c).mp hnc
      have hu0 : u₀ = 1 - u₁ - u₂ := by linarith
      have hw0 : w₀ = 1 - w₁ - w₂ := by linarith
      have hdiff : (u₁ - w₁) • (b - a) + (u₂ - w₂) • (c - a) = 0 := by
        ext i
        have hi := congrArg (fun v : R3 => v i) hEq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
        rw [hu0, hw0] at hi
        linear_combination hi
      obtain ⟨h1, h2⟩ := hli (u₁ - w₁) (u₂ - w₂) hdiff
      exact ⟨by linarith, by linarith, by linarith⟩

    have hBarySupp : ∀ (a b c x : R3) (S : Set R3),
        ¬ Collinear ℝ ({a, b, c} : Set R3) →
        S ⊆ ({a, b, c} : Set R3) →
        ∀ w₀ w₁ w₂ : ℝ, w₀ + w₁ + w₂ = 1 →
          x = w₀ • a + w₁ • b + w₂ • c →
          x ∈ convexHull ℝ S →
          (w₀ ≠ 0 → a ∈ S) ∧ (w₁ ≠ 0 → b ∈ S) ∧ (w₂ ≠ 0 → c ∈ S) := by
      intro a b c x S hnc hSubS w₀ w₁ w₂ hws hx_eq hx_mem
      let C_S : Set R3 := {y : R3 | ∃ u₀ u₁ u₂ : ℝ, 0 ≤ u₀ ∧ 0 ≤ u₁ ∧ 0 ≤ u₂ ∧
        u₀ + u₁ + u₂ = 1 ∧ (u₀ ≠ 0 → a ∈ S) ∧ (u₁ ≠ 0 → b ∈ S) ∧ (u₂ ≠ 0 → c ∈ S) ∧
        y = u₀ • a + u₁ • b + u₂ • c}
      have hSub : S ⊆ C_S := by
        intro p hp
        rcases Set.mem_insert_iff.mp (hSubS hp) with rfl | hp1
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring,
            fun _ => hp, fun h => absurd rfl h, fun h => absurd rfl h, by simp⟩
        · rcases Set.mem_insert_iff.mp hp1 with rfl | hp2
          · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring,
              fun h => absurd rfl h, fun _ => hp, fun h => absurd rfl h, by simp⟩
          · rw [Set.mem_singleton_iff.mp hp2] at hp ⊢
            exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring,
              fun h => absurd rfl h, fun h => absurd rfl h, fun _ => hp, by simp⟩
      have hConvCS : Convex ℝ C_S := by
        rintro y₁ ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hus, h0u, h1u, h2u, rfl⟩
               y₂ ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hvs, h0v, h1v, h2v, rfl⟩ α β hα hβ hαβ
        refine ⟨α * u₀ + β * v₀, α * u₁ + β * v₁, α * u₂ + β * v₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
        · intro hne
          by_cases hu : u₀ = 0
          · exact h0v (fun hv => hne (by rw [hu, hv]; ring))
          · exact h0u hu
        · intro hne
          by_cases hu : u₁ = 0
          · exact h1v (fun hv => hne (by rw [hu, hv]; ring))
          · exact h1u hu
        · intro hne
          by_cases hu : u₂ = 0
          · exact h2v (fun hv => hne (by rw [hu, hv]; ring))
          · exact h2u hu
        · ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      obtain ⟨u₀, u₁, u₂, _, _, _, hus, h0u, h1u, h2u, hu_eq⟩ := convexHull_min hSub hConvCS hx_mem
      obtain ⟨rfl, rfl, rfl⟩ := hBaryUniq a b c hnc u₀ u₁ u₂ w₀ w₁ w₂ hus hws (hu_eq.symm.trans hx_eq)
      exact ⟨h0u, h1u, h2u⟩

    
    let triEdges : AnnTri3 → List (R3 × R3) := fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

    have hDirUniq : ∀ t₁ ∈ K, ∀ t₂ ∈ K, ∀ e : R3 × R3,
        e ∈ triEdges t₁ → e ∈ triEdges t₂ → t₁ = t₂ := by
      have hGen : ∀ (L : List AnnTri3), L.Nodup → (L.flatMap triEdges).Nodup →
          ∀ t₁ ∈ L, ∀ t₂ ∈ L, ∀ e : R3 × R3, e ∈ triEdges t₁ → e ∈ triEdges t₂ → t₁ = t₂ := by
        intro L hnd hnd_f
        induction L with
        | nil => intro t₁ ht₁; simp at ht₁
        | cons hd tl ih =>
          rcases List.nodup_cons.mp hnd with ⟨_, hnd_tl⟩
          rw [List.flatMap_cons, List.nodup_append] at hnd_f
          obtain ⟨_, hnd_ft, hdisj⟩ := hnd_f
          intro t₁ ht₁ t₂ ht₂ e he₁ he₂
          rcases List.mem_cons.mp ht₁ with rfl | hm₁ <;> rcases List.mem_cons.mp ht₂ with rfl | hm₂
          · rfl
          · exfalso; exact hdisj e he₁ e (List.mem_flatMap.mpr ⟨t₂, hm₂, he₂⟩) rfl
          · exfalso; exact hdisj e he₂ e (List.mem_flatMap.mpr ⟨t₁, hm₁, he₁⟩) rfl
          · exact ih hnd_tl hnd_ft t₁ hm₁ t₂ hm₂ e he₁ he₂
      exact hGen K hK_nodup hDir_nodup

    have hLink_iff : ∀ v u w : R3,
        (u, w) ∈ annLinkArrows K v ↔ ∃ t ∈ K, t = (v, u, w) ∨ t = (w, v, u) ∨ t = (u, w, v) := by
      intro v u w
      unfold annLinkArrows
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨⟨p₀, p₁, p₂⟩, ht, hopt⟩
        dsimp only at hopt
        simp only [decide_eq_true_eq] at hopt
        split_ifs at hopt with h1 h2 h3
        · injection hopt with hpair
          rcases Prod.mk.inj hpair with ⟨hp1, hp2⟩
          exact ⟨(p₀, p₁, p₂), ht, Or.inl (by rw [h1, hp1, hp2])⟩
        · injection hopt with hpair
          rcases Prod.mk.inj hpair with ⟨hp2, hp0⟩
          exact ⟨(p₀, p₁, p₂), ht, Or.inr (Or.inl (by rw [h2, hp2, hp0]))⟩
        · injection hopt with hpair
          rcases Prod.mk.inj hpair with ⟨hp0, hp1⟩
          exact ⟨(p₀, p₁, p₂), ht, Or.inr (Or.inr (by rw [h3, hp0, hp1]))⟩
      · rintro ⟨t, ht, hcases⟩
        obtain ⟨hd12, hd23, hd31⟩ := hNonCol_dist t.1 t.2.1 t.2.2 (hNonCol t ht)
        refine ⟨t, ht, ?_⟩
        rcases hcases with rfl | rfl | rfl
        · simp
        · dsimp only at hd12 hd23 hd31 ⊢
          simp [hd12.symm]
        · dsimp only at hd12 hd23 hd31 ⊢
          simp [hd31, hd23.symm]

    have hVert_of_mem_tri : ∀ t ∈ K, t.1 ∈ annSurfVerts K ∧ t.2.1 ∈ annSurfVerts K ∧ t.2.2 ∈ annSurfVerts K := by
      intro t ht
      unfold annSurfVerts
      refine ⟨@List.mem_dedup R3 (Classical.decEq R3) _ _ |>.mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
        @List.mem_dedup R3 (Classical.decEq R3) _ _ |>.mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩),
        @List.mem_dedup R3 (Classical.decEq R3) _ _ |>.mpr (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)⟩

    have hDir_iff_link : ∀ a b : R3,
        ((a, b) ∈ annDirEdges K ↔ ∃ c : R3, (b, c) ∈ annLinkArrows K a) ∧
        ((a, b) ∈ annDirEdges K ↔ ∃ c : R3, (c, a) ∈ annLinkArrows K b) := by
      intro a b
      refine ⟨?_, ?_⟩
      · constructor
        · intro hmem
          rcases List.mem_flatMap.mp hmem with ⟨⟨p₀, p₁, p₂⟩, ht, h3⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨p₂, (hLink_iff a b p₂).mpr ⟨(a, b, p₂), ht, Or.inl rfl⟩⟩
          · exact ⟨p₀, (hLink_iff a b p₀).mpr ⟨(p₀, a, b), ht, Or.inr (Or.inl rfl)⟩⟩
          · exact ⟨p₁, (hLink_iff a b p₁).mpr ⟨(b, p₁, a), ht, Or.inr (Or.inr rfl)⟩⟩
        · rintro ⟨c, hlk⟩
          rcases (hLink_iff a b c).mp hlk with ⟨t, ht, rfl | rfl | rfl⟩ <;>
            exact List.mem_flatMap.mpr ⟨_, ht, by simp⟩
      · constructor
        · intro hmem
          rcases List.mem_flatMap.mp hmem with ⟨⟨p₀, p₁, p₂⟩, ht, h3⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨p₂, (hLink_iff b p₂ a).mpr ⟨(a, b, p₂), ht, Or.inr (Or.inl rfl)⟩⟩
          · exact ⟨p₀, (hLink_iff b p₀ a).mpr ⟨(p₀, a, b), ht, Or.inr (Or.inr rfl)⟩⟩
          · exact ⟨p₁, (hLink_iff b p₁ a).mpr ⟨(b, p₁, a), ht, Or.inl rfl⟩⟩
        · rintro ⟨c, hlk⟩
          rcases (hLink_iff b c a).mp hlk with ⟨t, ht, rfl | rfl | rfl⟩ <;>
            exact List.mem_flatMap.mpr ⟨_, ht, by simp⟩

    have hNoOppArrows : ∀ a b c : R3,
        (b, c) ∈ annLinkArrows K a → (c, b) ∉ annLinkArrows K a := by
      intro a b c hbc hcb
      have ha_vert : a ∈ annSurfVerts K := by
        rcases (hLink_iff a b c).mp hbc with ⟨t, ht, rfl | rfl | rfl⟩
        · exact (hVert_of_mem_tri _ ht).1
        · exact (hVert_of_mem_tri _ ht).2.1
        · exact (hVert_of_mem_tri _ ht).2.2
      obtain ⟨us, hus_nd, _, hcases⟩ := hFan a ha_vert
      rcases hcases with ⟨hlen3, hperm⟩ | ⟨hlen2, hperm⟩
      · have hbc' := hperm.mem_iff.mp hbc
        have hcb' := hperm.mem_iff.mp hcb
        rcases List.mem_map.mp hbc' with ⟨i, _, hi_eq⟩
        rcases List.mem_map.mp hcb' with ⟨j, _, hj_eq⟩
        rcases Prod.mk.inj hi_eq with ⟨hib, hic⟩
        rcases Prod.mk.inj hj_eq with ⟨hjc, hjb⟩
        have h1 : (i.val + 1) % us.length = j.val :=
          (List.Nodup.getElem_inj_iff hus_nd).mp (hic.trans hjc.symm)
        have h2 : (j.val + 1) % us.length = i.val :=
          (List.Nodup.getElem_inj_iff hus_nd).mp (hjb.trans hib.symm)
        have hi_lt := i.isLt
        have hj_lt := j.isLt
        by_cases hi1 : i.val + 1 < us.length <;> by_cases hj1 : j.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hi1] at h1
          rw [Nat.mod_eq_of_lt hj1] at h2
          omega
        · rw [Nat.mod_eq_of_lt hi1] at h1
          have hj_end : j.val + 1 = us.length := by omega
          rw [hj_end, Nat.mod_self] at h2
          omega
        · have hi_end : i.val + 1 = us.length := by omega
          rw [hi_end, Nat.mod_self] at h1
          rw [Nat.mod_eq_of_lt hj1] at h2
          omega
        · have hi_end : i.val + 1 = us.length := by omega
          have hj_end : j.val + 1 = us.length := by omega
          rw [hi_end, Nat.mod_self] at h1
          omega
      · have hbc' := hperm.mem_iff.mp hbc
        have hcb' := hperm.mem_iff.mp hcb
        rcases List.mem_map.mp hbc' with ⟨i, _, hi_eq⟩
        rcases List.mem_map.mp hcb' with ⟨j, _, hj_eq⟩
        rcases Prod.mk.inj hi_eq with ⟨hib, hic⟩
        rcases Prod.mk.inj hj_eq with ⟨hjc, hjb⟩
        have h1 : i.val + 1 = j.val :=
          (List.Nodup.getElem_inj_iff hus_nd).mp (hic.trans hjc.symm)
        have h2 : j.val + 1 = i.val :=
          (List.Nodup.getElem_inj_iff hus_nd).mp (hjb.trans hib.symm)
        omega

    
    obtain ⟨us, hus_len3, hus_nd, hP1, hP2, hP3⟩ :
        ∃ us : List R3,
          3 ≤ us.length ∧
          us.Nodup ∧
          (∀ j : Fin us.length,
            ¬ Collinear ℝ ({y₀, us[j.val]'j.isLt,
              us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))} : Set R3)) ∧
          (∀ i j : Fin us.length,
            let S_i : Set R3 := {y₀, us[i.val]'i.isLt,
              us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))}
            let S_j : Set R3 := {y₀, us[j.val]'j.isLt,
              us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))}
            convexHull ℝ S_i ∩ convexHull ℝ S_j = convexHull ℝ (S_i ∩ S_j)) ∧
          (∀ y : R3,
            (∃ t ∈ K, y₀ ∈ annTriSet t ∧ y ∈ annTriSet t) ↔
            (∃ j : Fin us.length,
              y ∈ convexHull ℝ ({y₀, us[j.val]'j.isLt,
                us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))} : Set R3))) := by
      by_cases hVert : y₀ ∈ annSurfVerts K
      · 
        have hex_star : ∃ t_star ∈ K, y₀ ∈ ({t_star.1, t_star.2.1, t_star.2.2} : Set R3) := by
          unfold annSurfVerts at hVert
          have hVert' := @List.mem_dedup R3 (Classical.decEq R3) _ _ |>.mp hVert
          rcases List.mem_flatMap.mp hVert' with ⟨t, ht, hmem⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          exact ⟨t, ht, by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem⟩
        obtain ⟨t_star, ht_star, hy₀_tstar_v⟩ := hex_star
        have hy₀_tstar_hull : y₀ ∈ annTriSet t_star :=
          subset_convexHull ℝ _ hy₀_tstar_v
        have hInc_is_vert : ∀ t ∈ K, y₀ ∈ annTriSet t → y₀ ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
          intro t ht hy₀_t
          have h_in_inter : y₀ ∈ convexHull ℝ (({t_star.1, t_star.2.1, t_star.2.2} : Set R3) ∩
              {t.1, t.2.1, t.2.2}) := by
            rw [← hInter t_star ht_star t ht]
            exact ⟨hy₀_tstar_hull, hy₀_t⟩
          have hSubL : ({t_star.1, t_star.2.1, t_star.2.2} : Set R3) ∩ {t.1, t.2.1, t.2.2} ⊆
              {t_star.1, t_star.2.1, t_star.2.2} := Set.inter_subset_left
          rcases Set.mem_insert_iff.mp hy₀_tstar_v with h1 | h23
          · have hs := hBarySupp t_star.1 t_star.2.1 t_star.2.2 y₀ _ (hNonCol t_star ht_star) hSubL
              1 0 0 (by ring) (by simp [h1]) h_in_inter
            exact h1 ▸ (hs.1 one_ne_zero).2
          · rcases Set.mem_insert_iff.mp h23 with h2 | h3
            · have hs := hBarySupp t_star.1 t_star.2.1 t_star.2.2 y₀ _ (hNonCol t_star ht_star) hSubL
                0 1 0 (by ring) (by simp [h2]) h_in_inter
              exact h2 ▸ (hs.2.1 one_ne_zero).2
            · have h3' := Set.mem_singleton_iff.mp h3
              have hs := hBarySupp t_star.1 t_star.2.1 t_star.2.2 y₀ _ (hNonCol t_star ht_star) hSubL
                0 0 1 (by ring) (by simp [h3']) h_in_inter
              exact h3' ▸ (hs.2.2 one_ne_zero).2

        obtain ⟨us, hus_nd, hy₀_not_us, hFan_or⟩ := hFan y₀ hVert
        have hClosedFan : 3 ≤ us.length ∧
            (annLinkArrows K y₀).Perm ((List.finRange us.length).map fun i =>
              (us[i.val]'i.isLt,
               us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
          rcases hFan_or with hclosed | ⟨hlen2, hperm_open⟩
          · exact hclosed
          · exfalso
            let idx0 : Fin (us.length - 1) := ⟨0, by omega⟩
            have h0_lk : (us[0]'(by omega), us[1]'(by omega)) ∈ annLinkArrows K y₀ :=
              hperm_open.mem_iff.mpr (List.mem_map.mpr ⟨idx0, List.mem_finRange idx0, rfl⟩)
            have hdir_fwd : (y₀, us[0]'(by omega)) ∈ annDirEdges K :=
              (hDir_iff_link y₀ (us[0]'(by omega))).1.mpr ⟨us[1]'(by omega), h0_lk⟩
            have hdir_rev_not : (us[0]'(by omega), y₀) ∉ annDirEdges K := by
              intro hrev
              obtain ⟨u_prev, hprev_lk⟩ := (hDir_iff_link (us[0]'(by omega)) y₀).2.mp hrev
              rcases List.mem_map.mp (hperm_open.mem_iff.mp hprev_lk) with ⟨k, _, hk_eq⟩
              have hk_val : k.val + 1 = 0 :=
                (List.Nodup.getElem_inj_iff hus_nd).mp (Prod.mk.inj hk_eq).2
              omega
            have hbdry_edge : (y₀, us[0]'(by omega)) ∈ annBdryEdges K :=
              List.mem_filter.mpr ⟨hdir_fwd, @decide_eq_true _ (Classical.propDecidable _) hdir_rev_not⟩
            exact hy₀_not_bdry ⟨(y₀, us[0]'(by omega)), hbdry_edge, left_mem_segment ℝ _ _⟩

        obtain ⟨hus_len3, hperm_cyc⟩ := hClosedFan
        have hex_tj : ∀ j : Fin us.length, ∃ t_j ∈ K,
            ({t_j.1, t_j.2.1, t_j.2.2} : Set R3) =
              {y₀, us[j.val]'j.isLt,
                us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))} := by
          intro j
          have hlk : (us[j.val]'j.isLt,
              us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ∈
              annLinkArrows K y₀ :=
            hperm_cyc.mem_iff.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
          rcases (hLink_iff y₀ _ _).mp hlk with ⟨t, ht, rfl | rfl | rfl⟩
          · exact ⟨_, ht, rfl⟩
          · exact ⟨_, ht, (hSetPerm3 y₀ _ _).2.1⟩
          · exact ⟨_, ht, (hSetPerm3 y₀ _ _).1⟩

        refine ⟨us, hus_len3, hus_nd, ?_, ?_, ?_⟩
        · intro j
          obtain ⟨t_j, ht_j, hSetEq⟩ := hex_tj j
          rw [← hSetEq]
          exact hNonCol t_j ht_j
        · intro i j
          obtain ⟨t_i, ht_i, hSet_i⟩ := hex_tj i
          obtain ⟨t_j, ht_j, hSet_j⟩ := hex_tj j
          change convexHull ℝ _ ∩ convexHull ℝ _ = convexHull ℝ (_ ∩ _)
          rw [← hSet_i, ← hSet_j]
          exact hInter t_i ht_i t_j ht_j
        · intro y
          constructor
          · rintro ⟨t, ht, hy₀_t, hy_t⟩
            have hy₀_v := hInc_is_vert t ht hy₀_t
            have hex_uw : ∃ u w : R3, (u, w) ∈ annLinkArrows K y₀ ∧
                ({t.1, t.2.1, t.2.2} : Set R3) = {y₀, u, w} := by
              rcases t with ⟨p₀, p₁, p₂⟩
              dsimp only at hy₀_v ⊢
              rcases Set.mem_insert_iff.mp hy₀_v with h1 | h23
              · rw [← h1] at ht ⊢
                exact ⟨p₁, p₂, (hLink_iff y₀ p₁ p₂).mpr ⟨(y₀, p₁, p₂), ht, Or.inl rfl⟩, rfl⟩
              · rcases Set.mem_insert_iff.mp h23 with h2 | h3
                · rw [← h2] at ht ⊢
                  exact ⟨p₂, p₀, (hLink_iff y₀ p₂ p₀).mpr ⟨(p₀, y₀, p₂), ht, Or.inr (Or.inl rfl)⟩,
                    (hSetPerm3 y₀ p₂ p₀).2.1⟩
                · rw [← Set.mem_singleton_iff.mp h3] at ht ⊢
                  exact ⟨p₀, p₁, (hLink_iff y₀ p₀ p₁).mpr ⟨(p₀, p₁, y₀), ht, Or.inr (Or.inr rfl)⟩,
                    (hSetPerm3 y₀ p₀ p₁).1⟩
            obtain ⟨u, w, hlk, hSetEq⟩ := hex_uw
            rcases List.mem_map.mp (hperm_cyc.mem_iff.mp hlk) with ⟨j, _, hj_eq⟩
            rcases Prod.mk.inj hj_eq with ⟨hju, hjw⟩
            refine ⟨j, ?_⟩
            unfold annTriSet at hy_t
            rw [hSetEq, ← hju, ← hjw] at hy_t
            exact hy_t
          · rintro ⟨j, hy_j⟩
            obtain ⟨t_j, ht_j, hSet_j⟩ := hex_tj j
            refine ⟨t_j, ht_j, ?_, ?_⟩
            · unfold annTriSet; rw [hSet_j]; exact subset_convexHull ℝ _ (by simp)
            · unfold annTriSet; rwa [hSet_j]

      · 
        obtain ⟨t₀, ht₀, hy₀_t₀⟩ := hy₀_surf
        obtain ⟨lam0, lam1, lam2, hlam0, hlam1, hlam2, hlam_sum, hy₀_bary⟩ :=
          (hHull3_iff t₀.1 t₀.2.1 t₀.2.2 y₀).mp hy₀_t₀
        have hVerts_t₀ := hVert_of_mem_tri t₀ ht₀
        have hNotTwoZero : ¬ (lam1 = 0 ∧ lam2 = 0) ∧ ¬ (lam0 = 0 ∧ lam2 = 0) ∧ ¬ (lam0 = 0 ∧ lam1 = 0) := by
          refine ⟨?_, ?_, ?_⟩
          · rintro ⟨rfl, rfl⟩
            have : lam0 = 1 := by linarith
            rw [this] at hy₀_bary; simp at hy₀_bary
            exact hVert (hy₀_bary ▸ hVerts_t₀.1)
          · rintro ⟨rfl, rfl⟩
            have : lam1 = 1 := by linarith
            rw [this] at hy₀_bary; simp at hy₀_bary
            exact hVert (hy₀_bary ▸ hVerts_t₀.2.1)
          · rintro ⟨rfl, rfl⟩
            have : lam2 = 1 := by linarith
            rw [this] at hy₀_bary; simp at hy₀_bary
            exact hVert (hy₀_bary ▸ hVerts_t₀.2.2)

        by_cases hAllPos : 0 < lam0 ∧ 0 < lam1 ∧ 0 < lam2
        · 
          rcases hAllPos with ⟨hlam0_pos, hlam1_pos, hlam2_pos⟩
          let a := t₀.1
          let b := t₀.2.1
          let c := t₀.2.2
          have hnc_abc : ¬ Collinear ℝ ({a, b, c} : Set R3) := hNonCol t₀ ht₀
          obtain ⟨hab, hbc, hca⟩ := hNonCol_dist a b c hnc_abc
          have hy₀_ne_abc : y₀ ≠ a ∧ y₀ ≠ b ∧ y₀ ≠ c :=
            ⟨fun h => hVert (h ▸ hVerts_t₀.1),
             fun h => hVert (h ▸ hVerts_t₀.2.1),
             fun h => hVert (h ▸ hVerts_t₀.2.2)⟩

          have hUniqTriC : ∀ t' ∈ K, y₀ ∈ annTriSet t' → t' = t₀ := by
            intro t' ht' hy₀_t'
            have h_in_inter : y₀ ∈ convexHull ℝ (({a, b, c} : Set R3) ∩ {t'.1, t'.2.1, t'.2.2}) := by
              rw [← hInter t₀ ht₀ t' ht']
              exact ⟨hy₀_t₀, hy₀_t'⟩
            obtain ⟨ha_in, hb_in, hc_in⟩ := hBarySupp a b c y₀ _ hnc_abc Set.inter_subset_left
              lam0 lam1 lam2 hlam_sum hy₀_bary h_in_inter
            have ha' : a ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := (ha_in hlam0_pos.ne').2
            have hb' : b ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := (hb_in hlam1_pos.ne').2
            have hc' : c ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := (hc_in hlam2_pos.ne').2
            have h_bc_lk : (b, c) ∈ annLinkArrows K a :=
              (hLink_iff a b c).mpr ⟨t₀, ht₀, Or.inl rfl⟩
            rcases t' with ⟨x₀, x₁, x₂⟩
            dsimp only at ha' hb' hc'
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb' hc'
            rcases ha' with hax | hax | hax <;>
              rcases hb' with hbx | hbx | hbx <;>
              rcases hc' with hcx | hcx | hcx
            · exact absurd (hax.trans hbx.symm) hab
            · exact absurd (hax.trans hbx.symm) hab
            · exact absurd (hax.trans hbx.symm) hab
            · exact absurd (hcx.trans hax.symm) hca
            · exact absurd (hbx.trans hcx.symm) hbc
            · rw [← hax, ← hbx, ← hcx]
            · exact absurd (hcx.trans hax.symm) hca
            · exfalso
              rw [← hax, ← hbx, ← hcx] at ht'
              exact hNoOppArrows a b c h_bc_lk
                ((hLink_iff a c b).mpr ⟨(a, c, b), ht', Or.inl rfl⟩)
            · exact absurd (hbx.trans hcx.symm) hbc
            · exact absurd (hbx.trans hcx.symm) hbc
            · exact absurd (hcx.trans hax.symm) hca
            · exfalso
              rw [← hax, ← hbx, ← hcx] at ht'
              exact hNoOppArrows a b c h_bc_lk
                ((hLink_iff a c b).mpr ⟨(b, a, c), ht', Or.inr (Or.inl rfl)⟩)
            · exact absurd (hax.trans hbx.symm) hab
            · exact absurd (hax.trans hbx.symm) hab
            · exact absurd (hax.trans hbx.symm) hab
            · rw [← hax, ← hbx, ← hcx] at ht' ⊢
              exact hDirUniq (c, a, b) ht' t₀ ht₀ (a, b) (by simp [triEdges]) (by simp [triEdges, a, b])
            · exact absurd (hcx.trans hax.symm) hca
            · exact absurd (hbx.trans hcx.symm) hbc
            · exact absurd (hbx.trans hcx.symm) hbc
            · rw [← hax, ← hbx, ← hcx] at ht' ⊢
              exact hDirUniq (b, c, a) ht' t₀ ht₀ (a, b) (by simp [triEdges]) (by simp [triEdges, a, b])
            · exact absurd (hcx.trans hax.symm) hca
            · exfalso
              rw [← hax, ← hbx, ← hcx] at ht'
              exact hNoOppArrows a b c h_bc_lk
                ((hLink_iff a c b).mpr ⟨(c, b, a), ht', Or.inr (Or.inr rfl)⟩)
            · exact absurd (hbx.trans hcx.symm) hbc
            · exact absurd (hcx.trans hax.symm) hca
            · exact absurd (hax.trans hbx.symm) hab
            · exact absurd (hax.trans hbx.symm) hab
            · exact absurd (hax.trans hbx.symm) hab

          have hSubTriC : ∀ (p q r_opp : R3) (μ_p μ_q μ_r : ℝ),
              0 < μ_p → 0 < μ_q → 0 < μ_r → μ_p + μ_q + μ_r = 1 →
              y₀ = μ_p • p + μ_q • q + μ_r • r_opp →
              ¬ Collinear ℝ ({r_opp, p, q} : Set R3) →
              ¬ Collinear ℝ ({y₀, p, q} : Set R3) ∧
              (∀ x : R3, x ∈ convexHull ℝ ({y₀, p, q} : Set R3) ↔
                ∃ w_p w_q w_r : ℝ, 0 ≤ w_p ∧ 0 ≤ w_q ∧ 0 ≤ w_r ∧ w_p + w_q + w_r = 1 ∧
                  x = w_p • p + w_q • q + w_r • r_opp ∧
                  w_r * μ_p ≤ w_p * μ_r ∧ w_r * μ_q ≤ w_q * μ_r) := by
            intro p q r_opp μ_p μ_q μ_r hμp hμq hμr hμs hy₀_eq hnc_rpq
            have hli := (hNonCol_iff r_opp p q).mp hnc_rpq
            refine ⟨?_, ?_⟩
            · rw [hNonCol_iff]
              intro u v huv
              have hμr_eq : μ_r = 1 - μ_p - μ_q := by linarith
              have hcomb : (u * (1 - μ_p) - v * μ_p) • (p - r_opp) +
                  (-u * μ_q + v * (1 - μ_q)) • (q - r_opp) = 0 := by
                ext k
                have hk := congrArg (fun z : R3 => z k) huv
                have hyk := congrArg (fun z : R3 => z k) hy₀_eq
                simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hk hyk ⊢
                rw [hyk, hμr_eq] at hk
                linear_combination hk
              obtain ⟨h1, h2⟩ := hli _ _ hcomb
              exact ⟨by nlinarith, by nlinarith⟩
            · intro x
              rw [hHull3_iff]
              constructor
              · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
                refine ⟨α₀ * μ_p + α₁, α₀ * μ_q + α₂, α₀ * μ_r,
                  by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_,
                  by nlinarith, by nlinarith⟩
                rw [hy₀_eq]
                ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
              · rintro ⟨w_p, w_q, w_r, hwp, hwq, hwr, hws, rfl, hle_p, hle_q⟩
                let α₀ : ℝ := w_r / μ_r
                have hα₀_nn : 0 ≤ α₀ := div_nonneg hwr (le_of_lt hμr)
                have hα₀_r : α₀ * μ_r = w_r := div_mul_cancel₀ w_r hμr.ne'
                have hα₁_nn : 0 ≤ w_p - α₀ * μ_p := by
                  have : (w_r / μ_r) * μ_p ≤ w_p := by
                    rw [mul_comm, ← mul_div_assoc]
                    exact (div_le_iff₀ hμr).mpr (by linarith)
                  dsimp only [α₀]; linarith
                have hα₂_nn : 0 ≤ w_q - α₀ * μ_q := by
                  have : (w_r / μ_r) * μ_q ≤ w_q := by
                    rw [mul_comm, ← mul_div_assoc]
                    exact (div_le_iff₀ hμr).mpr (by linarith)
                  dsimp only [α₀]; linarith
                refine ⟨α₀, w_p - α₀ * μ_p, w_q - α₀ * μ_q, hα₀_nn, hα₁_nn, hα₂_nn,
                  by linear_combination hws - α₀ * hμs + hα₀_r, ?_⟩
                rw [hy₀_eq]
                ext k
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                rw [← hα₀_r]
                ring

          have hSubInterC : ∀ (p q r_opp : R3) (μ_p μ_q μ_r : ℝ),
              0 < μ_p → 0 < μ_q → 0 < μ_r → μ_p + μ_q + μ_r = 1 →
              y₀ = μ_p • p + μ_q • q + μ_r • r_opp →
              ¬ Collinear ℝ ({p, q, r_opp} : Set R3) →
              y₀ ≠ p →
              let S₁ : Set R3 := {y₀, p, q}
              let S₂ : Set R3 := {y₀, q, r_opp}
              convexHull ℝ S₁ ∩ convexHull ℝ S₂ = convexHull ℝ (S₁ ∩ S₂) := by
            intro p q r_opp μ_p μ_q μ_r hμp hμq hμr hμs hy₀_eq hnc_pqr hy₀_nep S₁ S₂
            obtain ⟨hpq, _, hrp⟩ := hNonCol_dist p q r_opp hnc_pqr
            have hnc_rpq : ¬ Collinear ℝ ({r_opp, p, q} : Set R3) := by
              rwa [(hSetPerm3 p q r_opp).2.1]
            have hy₀_eq2 : y₀ = μ_q • q + μ_r • r_opp + μ_p • p := by
              rw [hy₀_eq]; abel
            have hChar1 := (hSubTriC p q r_opp μ_p μ_q μ_r hμp hμq hμr hμs hy₀_eq hnc_rpq).2
            have hChar2 := (hSubTriC q r_opp p μ_q μ_r μ_p hμq hμr hμp (by linarith) hy₀_eq2 hnc_pqr).2
            have hInterSet : S₁ ∩ S₂ = ({y₀, q} : Set R3) := by
              ext z
              simp only [S₁, S₂, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | rfl | rfl, h2⟩
                · exact Or.inl rfl
                · rcases h2 with hpy | hpq' | hpr
                  · exact absurd hpy.symm hy₀_nep
                  · exact absurd hpq' hpq
                  · exact absurd hpr hrp.symm
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, Or.inl rfl⟩
                · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
            apply Set.Subset.antisymm
            · rintro x ⟨hx1, hx2⟩
              rw [hInterSet, hHull2_iff]
              obtain ⟨w_p, w_q, w_r, hwp, hwq, hwr, hws, hx_eq1, hle1_p, hle1_q⟩ := (hChar1 x).mp hx1
              obtain ⟨u_q, u_r, u_p, _, _, _, hus, hx_eq2, _, hle2_r⟩ := (hChar2 x).mp hx2
              have hx_eq2' : x = u_p • p + u_q • q + u_r • r_opp := by rw [hx_eq2]; abel
              obtain ⟨rfl, rfl, rfl⟩ := hBaryUniq p q r_opp hnc_pqr w_p w_q w_r u_p u_q u_r
                hws (by linarith) (hx_eq1.symm.trans hx_eq2')
              have heq_pr : w_r * μ_p = w_p * μ_r := le_antisymm hle1_p hle2_r
              let θ : ℝ := w_r / μ_r
              have hθ0 : 0 ≤ θ := div_nonneg hwr (le_of_lt hμr)
              have hwr_eq : w_r = θ * μ_r := (div_mul_cancel₀ w_r hμr.ne').symm
              have hwp_eq : w_p = θ * μ_p := by
                apply mul_right_cancel₀ hμr.ne'
                calc w_p * μ_r = w_r * μ_p := heq_pr.symm
                  _ = (θ * μ_p) * μ_r := by rw [hwr_eq]; ring
              have hwq_ge : θ * μ_q ≤ w_q := by
                apply le_of_mul_le_mul_right _ hμr
                calc (θ * μ_q) * μ_r = (θ * μ_r) * μ_q := by ring
                  _ = w_r * μ_q := by rw [← hwr_eq]
                  _ ≤ w_q * μ_r := hle1_q
              have hθ1 : θ ≤ 1 := by
                have : θ * (μ_p + μ_q + μ_r) ≤ w_p + w_q + w_r := by linarith
                rwa [hμs, mul_one, hws] at this
              have hwq_eq : w_q = θ * μ_q + (1 - θ) := by nlinarith
              refine ⟨θ, 1 - θ, hθ0, by linarith, by ring, ?_⟩
              rw [hx_eq1, hy₀_eq, hwp_eq, hwq_eq, hwr_eq]
              ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
                (convexHull_mono Set.inter_subset_right)

          let us : List R3 := [a, b, c]
          have hus_len : us.length = 3 := rfl
          have hus_nd : us.Nodup := by
            simp [us, hab, hbc, hca.symm]
          have hus0 : ∀ {h1 h2}, ({y₀, us[0]'h1, us[(0 + 1) % us.length]'h2} : Set R3) = {y₀, a, b} :=
            fun {_ _} => rfl
          have hus1 : ∀ {h1 h2}, ({y₀, us[1]'h1, us[(1 + 1) % us.length]'h2} : Set R3) = {y₀, b, c} :=
            fun {_ _} => rfl
          have hus2 : ∀ {h1 h2}, ({y₀, us[2]'h1, us[(2 + 1) % us.length]'h2} : Set R3) = {y₀, c, a} := by
            intros; simp only [hus_len, Nat.mod_self]; rfl
          have hnc_bca : ¬ Collinear ℝ ({b, c, a} : Set R3) := by rwa [(hSetPerm3 a b c).1]
          have hnc_cab : ¬ Collinear ℝ ({c, a, b} : Set R3) := by rwa [(hSetPerm3 a b c).2.1]
          have hnc0 := (hSubTriC a b c lam0 lam1 lam2 hlam0_pos hlam1_pos hlam2_pos hlam_sum hy₀_bary hnc_cab).1
          have hnc1 := (hSubTriC b c a lam1 lam2 lam0 hlam1_pos hlam2_pos hlam0_pos (by linarith)
            (by rw [hy₀_bary]; abel) hnc_abc).1
          have hnc2 := (hSubTriC c a b lam2 lam0 lam1 hlam2_pos hlam0_pos hlam1_pos (by linarith)
            (by rw [hy₀_bary]; abel) hnc_bca).1
          refine ⟨us, by rw [hus_len], hus_nd, ?_, ?_, ?_⟩
          · intro j
            rcases j with ⟨m, hm⟩
            have hm3 : m < 3 := hus_len ▸ hm
            interval_cases m <;> dsimp only <;> simp only [hus0, hus1, hus2]
            · exact hnc0
            · exact hnc1
            · exact hnc2
          · intro i j
            rcases i with ⟨mi, hmi⟩
            rcases j with ⟨mj, hmj⟩
            have hmi3 : mi < 3 := hus_len ▸ hmi
            have hmj3 : mj < 3 := hus_len ▸ hmj
            interval_cases mi <;> interval_cases mj <;> dsimp only <;> simp only [hus0, hus1, hus2]
            · simp
            · exact hSubInterC a b c lam0 lam1 lam2 hlam0_pos hlam1_pos hlam2_pos hlam_sum hy₀_bary hnc_abc hy₀_ne_abc.1
            · rw [Set.inter_comm (convexHull ℝ _), Set.inter_comm ({y₀, _, _} : Set R3)]
              exact hSubInterC c a b lam2 lam0 lam1 hlam2_pos hlam0_pos hlam1_pos (by linarith)
                (by rw [hy₀_bary]; abel) hnc_cab hy₀_ne_abc.2.2
            · rw [Set.inter_comm (convexHull ℝ _), Set.inter_comm ({y₀, _, _} : Set R3)]
              exact hSubInterC a b c lam0 lam1 lam2 hlam0_pos hlam1_pos hlam2_pos hlam_sum hy₀_bary hnc_abc hy₀_ne_abc.1
            · simp
            · exact hSubInterC b c a lam1 lam2 lam0 hlam1_pos hlam2_pos hlam0_pos (by linarith)
                (by rw [hy₀_bary]; abel) hnc_bca hy₀_ne_abc.2.1
            · exact hSubInterC c a b lam2 lam0 lam1 hlam2_pos hlam0_pos hlam1_pos (by linarith)
                (by rw [hy₀_bary]; abel) hnc_cab hy₀_ne_abc.2.2
            · rw [Set.inter_comm (convexHull ℝ _), Set.inter_comm ({y₀, _, _} : Set R3)]
              exact hSubInterC b c a lam1 lam2 lam0 hlam1_pos hlam2_pos hlam0_pos (by linarith)
                (by rw [hy₀_bary]; abel) hnc_bca hy₀_ne_abc.2.1
            · simp
          · intro y
            have hChar0 := (hSubTriC a b c lam0 lam1 lam2 hlam0_pos hlam1_pos hlam2_pos hlam_sum hy₀_bary hnc_cab).2 y
            have hChar1 := (hSubTriC b c a lam1 lam2 lam0 hlam1_pos hlam2_pos hlam0_pos (by linarith)
              (by rw [hy₀_bary]; abel) hnc_abc).2 y
            have hChar2 := (hSubTriC c a b lam2 lam0 lam1 hlam2_pos hlam0_pos hlam1_pos (by linarith)
              (by rw [hy₀_bary]; abel) hnc_bca).2 y
            constructor
            · rintro ⟨t, ht, hy₀_t, hy_t⟩
              have ht_eq := hUniqTriC t ht hy₀_t
              subst ht_eq
              obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hws, hy_eq⟩ := (hHull3_iff a b c y).mp hy_t
              rcases le_total (w₂ / lam2) (w₀ / lam0) with h20 | h02
              · rcases le_total (w₂ / lam2) (w₁ / lam1) with h21 | h12
                · refine ⟨⟨0, by rw [hus_len]; decide⟩, ?_⟩
                  dsimp only; rw [hus0, hChar0]
                  exact ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hws, hy_eq,
                    (div_le_div_iff₀ hlam2_pos hlam0_pos).mp h20,
                    (div_le_div_iff₀ hlam2_pos hlam1_pos).mp h21⟩
                · refine ⟨⟨2, by rw [hus_len]; decide⟩, ?_⟩
                  dsimp only; rw [hus2, hChar2]
                  exact ⟨w₂, w₀, w₁, hw₂, hw₀, hw₁, by linarith, by rw [hy_eq]; abel,
                    (div_le_div_iff₀ hlam1_pos hlam2_pos).mp h12,
                    (div_le_div_iff₀ hlam1_pos hlam0_pos).mp (le_trans h12 h20)⟩
              · rcases le_total (w₀ / lam0) (w₁ / lam1) with h01 | h10
                · refine ⟨⟨1, by rw [hus_len]; decide⟩, ?_⟩
                  dsimp only; rw [hus1, hChar1]
                  exact ⟨w₁, w₂, w₀, hw₁, hw₂, hw₀, by linarith, by rw [hy_eq]; abel,
                    (div_le_div_iff₀ hlam0_pos hlam1_pos).mp h01,
                    (div_le_div_iff₀ hlam0_pos hlam2_pos).mp h02⟩
                · refine ⟨⟨2, by rw [hus_len]; decide⟩, ?_⟩
                  dsimp only; rw [hus2, hChar2]
                  exact ⟨w₂, w₀, w₁, hw₂, hw₀, hw₁, by linarith, by rw [hy_eq]; abel,
                    (div_le_div_iff₀ hlam1_pos hlam2_pos).mp (le_trans h10 h02),
                    (div_le_div_iff₀ hlam1_pos hlam0_pos).mp h10⟩
            · rintro ⟨j, hy_j⟩
              refine ⟨t₀, ht₀, hy₀_t₀, ?_⟩
              unfold annTriSet
              change y ∈ convexHull ℝ ({a, b, c} : Set R3)
              have ha_in : a ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
              have hb_in : b ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
              have hc_in : c ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
              rcases j with ⟨m, hm⟩
              have hm3 : m < 3 := hus_len ▸ hm
              interval_cases m <;> dsimp only at hy_j <;> simp only [hus0, hus1, hus2] at hy_j <;> (
                refine convexHull_min ?_ (convex_convexHull ℝ _) hy_j
                intro z hz
                rcases Set.mem_insert_iff.mp hz with rfl | hz1
                · exact hy₀_t₀
                · rcases Set.mem_insert_iff.mp hz1 with rfl | hz2
                  · first | exact ha_in | exact hb_in | exact hc_in
                  · rw [Set.mem_singleton_iff.mp hz2]
                    first | exact ha_in | exact hb_in | exact hc_in)
        · 
          have hex_edge0 : ∃ (a b c₁ : R3) (α : ℝ),
              0 < α ∧ α < 1 ∧
              y₀ = (1 - α) • a + α • b ∧
              (a, b) ∈ triEdges t₀ ∧
              (b, c₁) ∈ annLinkArrows K a ∧
              ({t₀.1, t₀.2.1, t₀.2.2} : Set R3) = {a, b, c₁} := by
            rcases eq_or_lt_of_le hlam2 with h2_0 | h2_pos
            · subst h2_0
              have h0_pos : 0 < lam0 := lt_of_le_of_ne hlam0 (Ne.symm fun h => hNotTwoZero.2.1 ⟨h, rfl⟩)
              have h1_pos : 0 < lam1 := lt_of_le_of_ne hlam1 (Ne.symm fun h => hNotTwoZero.1 ⟨h, rfl⟩)
              refine ⟨t₀.1, t₀.2.1, t₀.2.2, lam1, h1_pos, by linarith, ?_, by simp [triEdges],
                (hLink_iff _ _ _).mpr ⟨t₀, ht₀, Or.inl rfl⟩, rfl⟩
              rw [hy₀_bary, show 1 - lam1 = lam0 by linarith]; simp
            · rcases eq_or_lt_of_le hlam0 with h0_0 | h0_pos
              · subst h0_0
                have h1_pos : 0 < lam1 := lt_of_le_of_ne hlam1 (Ne.symm fun h => hNotTwoZero.2.2 ⟨rfl, h⟩)
                refine ⟨t₀.2.1, t₀.2.2, t₀.1, lam2, h2_pos, by linarith, ?_, by simp [triEdges],
                  (hLink_iff _ _ _).mpr ⟨t₀, ht₀, Or.inr (Or.inl rfl)⟩, (hSetPerm3 _ _ _).2.1⟩
                rw [hy₀_bary, show 1 - lam2 = lam1 by linarith]; simp
              · have h1_0 : lam1 = 0 :=
                  le_antisymm (not_lt.mp fun h1_pos => hAllPos ⟨h0_pos, h1_pos, h2_pos⟩) hlam1
                subst h1_0
                refine ⟨t₀.2.2, t₀.1, t₀.2.1, lam0, h0_pos, by linarith, ?_, by simp [triEdges],
                  (hLink_iff _ _ _).mpr ⟨t₀, ht₀, Or.inr (Or.inr rfl)⟩, (hSetPerm3 _ _ _).1⟩
                rw [hy₀_bary, show 1 - lam0 = lam2 by linarith]; simp; abel
          obtain ⟨a, b, c₁, α, hα_pos, hα_lt1, hy₀_ab, hab_e0, hbc₁_lk, hSet_t₀⟩ := hex_edge0

          have hab_dir : (a, b) ∈ annDirEdges K := List.mem_flatMap.mpr ⟨t₀, ht₀, hab_e0⟩
          have hy₀_seg : y₀ ∈ segment ℝ a b := by
            rw [segment_eq_image]
            exact ⟨α, ⟨le_of_lt hα_pos, le_of_lt hα_lt1⟩, hy₀_ab.symm⟩
          have hba_dir : (b, a) ∈ annDirEdges K := by
            by_contra hnot
            have hbdry : (a, b) ∈ annBdryEdges K :=
              List.mem_filter.mpr ⟨hab_dir, @decide_eq_true _ (Classical.propDecidable _) hnot⟩
            exact hy₀_not_bdry ⟨(a, b), hbdry, hy₀_seg⟩
          obtain ⟨t₂, ht₂, hba_e2⟩ := List.mem_flatMap.mp hba_dir
          have hex_c₂ : ∃ c₂ : R3,
              (c₂, b) ∈ annLinkArrows K a ∧
              ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) = {b, a, c₂} := by
            rcases t₂ with ⟨q₀, q₁, q₂⟩
            dsimp only at hba_e2 ⊢
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hba_e2
            rcases hba_e2 with ⟨hq0, hq1⟩ | ⟨hq1, hq2⟩ | ⟨hq2, hq0⟩
            · rw [← hq0, ← hq1] at ht₂ ⊢
              exact ⟨q₂, (hLink_iff a q₂ b).mpr ⟨(b, a, q₂), ht₂, Or.inr (Or.inl rfl)⟩, rfl⟩
            · rw [← hq1, ← hq2] at ht₂ ⊢
              exact ⟨q₀, (hLink_iff a q₀ b).mpr ⟨(q₀, b, a), ht₂, Or.inr (Or.inr rfl)⟩,
                (hSetPerm3 b a q₀).2.1⟩
            · rw [← hq2, ← hq0] at ht₂ ⊢
              exact ⟨q₁, (hLink_iff a q₁ b).mpr ⟨(a, q₁, b), ht₂, Or.inl rfl⟩,
                (hSetPerm3 b a q₁).1⟩
          obtain ⟨c₂, hc₂b_lk, hSet_t₂⟩ := hex_c₂
          have hc₁_ne_c₂ : c₁ ≠ c₂ := fun heq => hNoOppArrows a b c₁ hbc₁_lk (heq ▸ hc₂b_lk)

          have hnc_abc₁ : ¬ Collinear ℝ ({a, b, c₁} : Set R3) := by
            rw [← hSet_t₀]; exact hNonCol t₀ ht₀
          have hnc_bac₂ : ¬ Collinear ℝ ({b, a, c₂} : Set R3) := by
            rw [← hSet_t₂]; exact hNonCol t₂ ht₂
          obtain ⟨hab, hbc₁, hc₁a⟩ := hNonCol_dist a b c₁ hnc_abc₁
          obtain ⟨_, hac₂, hc₂b⟩ := hNonCol_dist b a c₂ hnc_bac₂
          have hy₀_not_4 : y₀ ≠ a ∧ y₀ ≠ b ∧ y₀ ≠ c₁ ∧ y₀ ≠ c₂ := by
            have hv0 := hVert_of_mem_tri t₀ ht₀
            have hv2 := hVert_of_mem_tri t₂ ht₂
            have hSub0 : ({a, b, c₁} : Set R3) ⊆ {x | x ∈ annSurfVerts K} := by
              rw [← hSet_t₀]
              intro z hz
              rcases Set.mem_insert_iff.mp hz with rfl | hz1
              · exact hv0.1
              · rcases Set.mem_insert_iff.mp hz1 with rfl | hz2
                · exact hv0.2.1
                · rw [Set.mem_singleton_iff.mp hz2]; exact hv0.2.2
            have hSub2 : ({b, a, c₂} : Set R3) ⊆ {x | x ∈ annSurfVerts K} := by
              rw [← hSet_t₂]
              intro z hz
              rcases Set.mem_insert_iff.mp hz with rfl | hz1
              · exact hv2.1
              · rcases Set.mem_insert_iff.mp hz1 with rfl | hz2
                · exact hv2.2.1
                · rw [Set.mem_singleton_iff.mp hz2]; exact hv2.2.2
            exact ⟨fun h => hVert (hSub0 (by simp [h])),
                   fun h => hVert (hSub0 (by simp [h])),
                   fun h => hVert (hSub0 (by simp [h])),
                   fun h => hVert (hSub2 (by simp [h]))⟩

          have hTwoTrisB : ∀ t' ∈ K, y₀ ∈ annTriSet t' → t' = t₀ ∨ t' = t₂ := by
            intro t' ht' hy₀_t'
            have h_in_inter : y₀ ∈ convexHull ℝ (({a, b, c₁} : Set R3) ∩ {t'.1, t'.2.1, t'.2.2}) := by
              rw [← hSet_t₀, ← hInter t₀ ht₀ t' ht']
              exact ⟨hy₀_t₀, hy₀_t'⟩
            obtain ⟨ha_in, hb_in, _⟩ := hBarySupp a b c₁ y₀ _ hnc_abc₁ Set.inter_subset_left
              (1 - α) α 0 (by ring) (by rw [hy₀_ab]; simp) h_in_inter
            have ha' : a ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := (ha_in (by linarith)).2
            have hb' : b ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := (hb_in hα_pos.ne').2
            rcases t' with ⟨x₀, x₁, x₂⟩
            dsimp only at ha' hb'
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb'
            rcases ha' with hax | hax | hax <;> rcases hb' with hbx | hbx | hbx
            · exact absurd (hax.trans hbx.symm) hab
            · rw [← hax, ← hbx] at ht' ⊢
              exact Or.inl (hDirUniq (a, b, x₂) ht' t₀ ht₀ (a, b) (by simp [triEdges]) hab_e0)
            · rw [← hax, ← hbx] at ht' ⊢
              exact Or.inr (hDirUniq (a, x₁, b) ht' t₂ ht₂ (b, a) (by simp [triEdges]) hba_e2)
            · rw [← hax, ← hbx] at ht' ⊢
              exact Or.inr (hDirUniq (b, a, x₂) ht' t₂ ht₂ (b, a) (by simp [triEdges]) hba_e2)
            · exact absurd (hax.trans hbx.symm) hab
            · rw [← hax, ← hbx] at ht' ⊢
              exact Or.inl (hDirUniq (x₀, a, b) ht' t₀ ht₀ (a, b) (by simp [triEdges]) hab_e0)
            · rw [← hax, ← hbx] at ht' ⊢
              exact Or.inl (hDirUniq (b, x₁, a) ht' t₀ ht₀ (a, b) (by simp [triEdges]) hab_e0)
            · rw [← hax, ← hbx] at ht' ⊢
              exact Or.inr (hDirUniq (x₀, b, a) ht' t₂ ht₂ (b, a) (by simp [triEdges]) hba_e2)
            · exact absurd (hax.trans hbx.symm) hab

          have hHalfTriB : ∀ (u v c : R3) (θ : ℝ),
              0 < θ → θ < 1 →
              y₀ = (1 - θ) • u + θ • v →
              ¬ Collinear ℝ ({u, v, c} : Set R3) →
              ¬ Collinear ℝ ({y₀, v, c} : Set R3) ∧
              ¬ Collinear ℝ ({y₀, c, u} : Set R3) ∧
              convexHull ℝ ({u, v, c} : Set R3) =
                convexHull ℝ ({y₀, v, c} : Set R3) ∪ convexHull ℝ ({y₀, c, u} : Set R3) ∧
              convexHull ℝ ({y₀, v, c} : Set R3) ∩ convexHull ℝ ({y₀, c, u} : Set R3) =
                convexHull ℝ ({y₀, c} : Set R3) ∧
              convexHull ℝ ({y₀, v, c} : Set R3) ∩ convexHull ℝ ({u, v} : Set R3) =
                convexHull ℝ ({y₀, v} : Set R3) ∧
              convexHull ℝ ({y₀, c, u} : Set R3) ∩ convexHull ℝ ({u, v} : Set R3) =
                convexHull ℝ ({y₀, u} : Set R3) := by
            intro u v c θ hθ0 hθ1 hy₀_uv hnc_uvc
            have hli := (hNonCol_iff u v c).mp hnc_uvc
            have hy₀_in_uv : y₀ ∈ convexHull ℝ ({u, v} : Set R3) := by
              rw [hHull2_iff]
              exact ⟨1 - θ, θ, by linarith, le_of_lt hθ0, by ring, hy₀_uv⟩
            have hy₀_in_uvc : y₀ ∈ convexHull ℝ ({u, v, c} : Set R3) :=
              convexHull_mono (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
                hy₀_in_uv
            have hu_in : u ∈ convexHull ℝ ({u, v, c} : Set R3) := subset_convexHull ℝ _ (by simp)
            have hv_in : v ∈ convexHull ℝ ({u, v, c} : Set R3) := subset_convexHull ℝ _ (by simp)
            have hc_in : c ∈ convexHull ℝ ({u, v, c} : Set R3) := subset_convexHull ℝ _ (by simp)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hNonCol_iff]
              intro r s hrs
              have hcomb : (r * (1 - θ) - s * θ) • (v - u) + s • (c - u) = 0 := by
                ext k
                have hk := congrArg (fun z : R3 => z k) hrs
                have hyk := congrArg (fun z : R3 => z k) hy₀_uv
                simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hk hyk ⊢
                rw [hyk] at hk
                linear_combination hk
              obtain ⟨h1, h2⟩ := hli _ _ hcomb
              exact ⟨by nlinarith, h2⟩
            · rw [hNonCol_iff]
              intro r s hrs
              have hcomb : (-r * θ - s * θ) • (v - u) + r • (c - u) = 0 := by
                ext k
                have hk := congrArg (fun z : R3 => z k) hrs
                have hyk := congrArg (fun z : R3 => z k) hy₀_uv
                simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hk hyk ⊢
                rw [hyk] at hk
                linear_combination hk
              obtain ⟨h1, h2⟩ := hli _ _ hcomb
              exact ⟨h2, by nlinarith⟩
            · apply Set.Subset.antisymm
              · intro x hx
                obtain ⟨w_u, w_v, w_c, hwu, hwv, hwc, hws, hx_eq⟩ := (hHull3_iff u v c x).mp hx
                have h1θ_pos : 0 < 1 - θ := by linarith
                rcases le_total (w_u / (1 - θ)) (w_v / θ) with hle | hge
                · left
                  rw [hHull3_iff]
                  let β₀ : ℝ := w_u / (1 - θ)
                  have hβ₀_u : β₀ * (1 - θ) = w_u := div_mul_cancel₀ w_u h1θ_pos.ne'
                  have hβ₁_nn : 0 ≤ w_v - β₀ * θ := by
                    have : β₀ * θ ≤ w_v := (le_div_iff₀ hθ0).mp hle
                    linarith
                  refine ⟨β₀, w_v - β₀ * θ, w_c, div_nonneg hwu (le_of_lt h1θ_pos), hβ₁_nn, hwc,
                    by linarith, ?_⟩
                  rw [hx_eq, hy₀_uv]
                  ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  rw [← hβ₀_u]; ring
                · right
                  rw [hHull3_iff]
                  let γ₀ : ℝ := w_v / θ
                  have hγ₀_v : γ₀ * θ = w_v := div_mul_cancel₀ w_v hθ0.ne'
                  have hγ₂_nn : 0 ≤ w_u - γ₀ * (1 - θ) := by
                    have : γ₀ * (1 - θ) ≤ w_u := (le_div_iff₀ h1θ_pos).mp hge
                    linarith
                  refine ⟨γ₀, w_c, w_u - γ₀ * (1 - θ), div_nonneg hwv (le_of_lt hθ0), hwc, hγ₂_nn,
                    by linarith, ?_⟩
                  rw [hx_eq, hy₀_uv]
                  ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                  rw [← hγ₀_v]; ring
              · rintro x (hx1 | hx2)
                · refine convexHull_min ?_ (convex_convexHull ℝ _) hx1
                  intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hzv1
                  · exact hy₀_in_uvc
                  · rcases Set.mem_insert_iff.mp hzv1 with rfl | hzc
                    · exact hv_in
                    · rw [Set.mem_singleton_iff.mp hzc]; exact hc_in
                · refine convexHull_min ?_ (convex_convexHull ℝ _) hx2
                  intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hzc1
                  · exact hy₀_in_uvc
                  · rcases Set.mem_insert_iff.mp hzc1 with rfl | hzu
                    · exact hc_in
                    · rw [Set.mem_singleton_iff.mp hzu]; exact hu_in
            · apply Set.Subset.antisymm
              · rintro x ⟨hx1, hx2⟩
                obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, hx_b⟩ := (hHull3_iff y₀ v c x).mp hx1
                obtain ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγs, hx_g⟩ := (hHull3_iff y₀ c u x).mp hx2
                have hEq_uvc : (β₀ * (1 - θ)) • u + (β₀ * θ + β₁) • v + β₂ • c =
                    (γ₀ * (1 - θ) + γ₂) • u + (γ₀ * θ) • v + γ₁ • c := by
                  have hb' : x = (β₀ * (1 - θ)) • u + (β₀ * θ + β₁) • v + β₂ • c := by
                    rw [hx_b, hy₀_uv]; ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                  have hg' : x = (γ₀ * (1 - θ) + γ₂) • u + (γ₀ * θ) • v + γ₁ • c := by
                    rw [hx_g, hy₀_uv]; ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                  exact hb'.symm.trans hg'
                obtain ⟨heq_u, heq_v, heq_c⟩ := hBaryUniq u v c hnc_uvc
                  (β₀ * (1 - θ)) (β₀ * θ + β₁) β₂ (γ₀ * (1 - θ) + γ₂) (γ₀ * θ) γ₁
                  (by linear_combination hβs) (by linear_combination hγs) hEq_uvc
                have hβ₁_0 : β₁ = 0 := by nlinarith
                rw [hHull2_iff]
                refine ⟨β₀, β₂, hβ₀, hβ₂, by linarith, ?_⟩
                rw [hx_b, hβ₁_0]; simp
              · exact Set.subset_inter
                  (convexHull_mono (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto))
                  (convexHull_mono (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto))
            · apply Set.Subset.antisymm
              · rintro x ⟨hx1, hx2⟩
                obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, hx_b⟩ := (hHull3_iff y₀ v c x).mp hx1
                obtain ⟨w_u, w_v, hwu, hwv, hws, hx_uv⟩ := (hHull2_iff u v x).mp hx2
                have hEq_uvc : (β₀ * (1 - θ)) • u + (β₀ * θ + β₁) • v + β₂ • c =
                    w_u • u + w_v • v + (0 : ℝ) • c := by
                  have hb' : x = (β₀ * (1 - θ)) • u + (β₀ * θ + β₁) • v + β₂ • c := by
                    rw [hx_b, hy₀_uv]; ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                  rw [← hb', hx_uv]; simp
                obtain ⟨_, _, hβ₂_0⟩ := hBaryUniq u v c hnc_uvc
                  (β₀ * (1 - θ)) (β₀ * θ + β₁) β₂ w_u w_v 0
                  (by linear_combination hβs) (by linear_combination hws) hEq_uvc
                rw [hHull2_iff]
                refine ⟨β₀, β₁, hβ₀, hβ₁, by linarith, ?_⟩
                rw [hx_b, hβ₂_0]; simp
              · refine Set.subset_inter
                  (convexHull_mono (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)) ?_
                refine convexHull_min ?_ (convex_convexHull ℝ _)
                intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hzv
                · exact hy₀_in_uv
                · rw [Set.mem_singleton_iff.mp hzv]; exact subset_convexHull ℝ _ (by simp)
            · apply Set.Subset.antisymm
              · rintro x ⟨hx1, hx2⟩
                obtain ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγs, hx_g⟩ := (hHull3_iff y₀ c u x).mp hx1
                obtain ⟨w_u, w_v, hwu, hwv, hws, hx_uv⟩ := (hHull2_iff u v x).mp hx2
                have hEq_uvc : (γ₀ * (1 - θ) + γ₂) • u + (γ₀ * θ) • v + γ₁ • c =
                    w_u • u + w_v • v + (0 : ℝ) • c := by
                  have hg' : x = (γ₀ * (1 - θ) + γ₂) • u + (γ₀ * θ) • v + γ₁ • c := by
                    rw [hx_g, hy₀_uv]; ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                  rw [← hg', hx_uv]; simp
                obtain ⟨_, _, hγ₁_0⟩ := hBaryUniq u v c hnc_uvc
                  (γ₀ * (1 - θ) + γ₂) (γ₀ * θ) γ₁ w_u w_v 0
                  (by linear_combination hγs) (by linear_combination hws) hEq_uvc
                rw [hHull2_iff]
                refine ⟨γ₀, γ₂, hγ₀, hγ₂, by linarith, ?_⟩
                rw [hx_g, hγ₁_0]; simp
              · refine Set.subset_inter
                  (convexHull_mono (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)) ?_
                refine convexHull_min ?_ (convex_convexHull ℝ _)
                intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hzu
                · exact hy₀_in_uv
                · rw [Set.mem_singleton_iff.mp hzu]; exact subset_convexHull ℝ _ (by simp)

          have hSegOppB : convexHull ℝ ({y₀, b} : Set R3) ∩ convexHull ℝ ({y₀, a} : Set R3) =
              convexHull ℝ ({y₀} : Set R3) := by
            rw [convexHull_singleton]
            apply Set.Subset.antisymm
            · rintro x ⟨hxb, hxa⟩
              obtain ⟨u₁, u₂, hu₁, hu₂, hus, hx_b⟩ := (hHull2_iff y₀ b x).mp hxb
              obtain ⟨v₁, v₂, hv₁, hv₂, hvs, hx_a⟩ := (hHull2_iff y₀ a x).mp hxa
              have hEq : (u₁ * (1 - α)) • a + (u₁ * α + u₂) • b + (0 : ℝ) • c₁ =
                  (v₁ * (1 - α) + v₂) • a + (v₁ * α) • b + (0 : ℝ) • c₁ := by
                have hb' : x = (u₁ * (1 - α)) • a + (u₁ * α + u₂) • b + (0 : ℝ) • c₁ := by
                  rw [hx_b, hy₀_ab]; ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                have ha' : x = (v₁ * (1 - α) + v₂) • a + (v₁ * α) • b + (0 : ℝ) • c₁ := by
                  rw [hx_a, hy₀_ab]; ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
                exact hb'.symm.trans ha'
              obtain ⟨heq_a, heq_b, _⟩ := hBaryUniq a b c₁ hnc_abc₁
                (u₁ * (1 - α)) (u₁ * α + u₂) 0 (v₁ * (1 - α) + v₂) (v₁ * α) 0
                (by linear_combination hus) (by linear_combination hvs) hEq
              have hu₂_0 : u₂ = 0 := by nlinarith
              have hu₁_1 : u₁ = 1 := by linarith
              rw [Set.mem_singleton_iff, hx_b, hu₁_1, hu₂_0]; simp
            · intro x hx
              rw [Set.mem_singleton_iff.mp hx]
              exact ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩

          obtain ⟨hnc_F0, hnc_F1, hUnion_t₀, hInter_01, hInter_0_ab, hInter_1_ab⟩ :=
            hHalfTriB a b c₁ α hα_pos hα_lt1 hy₀_ab hnc_abc₁
          have hy₀_ba : y₀ = (1 - (1 - α)) • b + (1 - α) • a := by
            rw [hy₀_ab]; ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          obtain ⟨hnc_F2, hnc_F3, hUnion_t₂, hInter_23, hInter_2_ba, hInter_3_ba⟩ :=
            hHalfTriB b a c₂ (1 - α) (by linarith) (by linarith) hy₀_ba hnc_bac₂

          have hTri0_eq : annTriSet t₀ = convexHull ℝ ({a, b, c₁} : Set R3) := by
            unfold annTriSet; rw [hSet_t₀]
          have hTri2_eq : annTriSet t₂ = convexHull ℝ ({b, a, c₂} : Set R3) := by
            unfold annTriSet; rw [hSet_t₂]
          have hPair_ba : ({b, a} : Set R3) = {a, b} := Set.pair_comm b a
          have hInter_t₀_t₂ : annTriSet t₀ ∩ annTriSet t₂ = convexHull ℝ ({a, b} : Set R3) := by
            rw [hInter t₀ ht₀ t₂ ht₂, hSet_t₀, hSet_t₂]
            congr 1
            ext z
            simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | rfl | rfl, h2⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · rcases h2 with h1 | h2' | h3
                · exact absurd h1.symm hbc₁
                · exact absurd h2' hc₁a
                · exact absurd h3 hc₁_ne_c₂
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
              · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩

          have hCrossHelper : ∀ {A B : Set R3},
              A ⊆ annTriSet t₀ → B ⊆ annTriSet t₂ →
              A ∩ B = (A ∩ convexHull ℝ ({a, b} : Set R3)) ∩ (B ∩ convexHull ℝ ({b, a} : Set R3)) := by
            intro A B hA hB
            rw [hPair_ba, ← hInter_t₀_t₂]
            ext x
            simp only [Set.mem_inter_iff]
            exact ⟨fun ⟨hxA, hxB⟩ => ⟨⟨hxA, hA hxA, hB hxB⟩, ⟨hxB, hA hxA, hB hxB⟩⟩,
              fun ⟨⟨hxA, _⟩, ⟨hxB, _⟩⟩ => ⟨hxA, hxB⟩⟩

          have hSub_F0 : convexHull ℝ ({y₀, b, c₁} : Set R3) ⊆ annTriSet t₀ := by
            rw [hTri0_eq, hUnion_t₀]; exact Set.subset_union_left
          have hSub_F1 : convexHull ℝ ({y₀, c₁, a} : Set R3) ⊆ annTriSet t₀ := by
            rw [hTri0_eq, hUnion_t₀]; exact Set.subset_union_right
          have hSub_F2 : convexHull ℝ ({y₀, a, c₂} : Set R3) ⊆ annTriSet t₂ := by
            rw [hTri2_eq, hUnion_t₂]; exact Set.subset_union_left
          have hSub_F3 : convexHull ℝ ({y₀, c₂, b} : Set R3) ⊆ annTriSet t₂ := by
            rw [hTri2_eq, hUnion_t₂]; exact Set.subset_union_right

          let us : List R3 := [b, c₁, a, c₂]
          have hus_len : us.length = 4 := rfl
          have hus_nd : us.Nodup := by
            simp [us, hbc₁, hab.symm, hc₂b.symm, hc₁a, hc₁_ne_c₂, hac₂]
          have hus0 : ∀ {h1 h2}, ({y₀, us[0]'h1, us[(0 + 1) % us.length]'h2} : Set R3) = {y₀, b, c₁} :=
            fun {_ _} => rfl
          have hus1 : ∀ {h1 h2}, ({y₀, us[1]'h1, us[(1 + 1) % us.length]'h2} : Set R3) = {y₀, c₁, a} :=
            fun {_ _} => rfl
          have hus2 : ∀ {h1 h2}, ({y₀, us[2]'h1, us[(2 + 1) % us.length]'h2} : Set R3) = {y₀, a, c₂} :=
            fun {_ _} => rfl
          have hus3 : ∀ {h1 h2}, ({y₀, us[3]'h1, us[(3 + 1) % us.length]'h2} : Set R3) = {y₀, c₂, b} := by
            intros; simp only [hus_len, Nat.mod_self]; rfl

          refine ⟨us, by rw [hus_len]; decide, hus_nd, ?_, ?_, ?_⟩
          · intro j
            rcases j with ⟨m, hm⟩
            have hm4 : m < 4 := hus_len ▸ hm
            interval_cases m <;> dsimp only <;> simp only [hus0, hus1, hus2, hus3]
            · exact hnc_F0
            · exact hnc_F1
            · exact hnc_F2
            · exact hnc_F3
          · clear hHalfTriB hTwoTrisB hDirUniq hLink_iff hVert_of_mem_tri hDir_iff_link
              hNoOppArrows hBaryUniq hBarySupp hHull2_iff hHull3_iff hNonCol_iff hNonCol_dist
              hNonCol hInter hFan
            intro i j
            rcases i with ⟨mi, hmi⟩
            rcases j with ⟨mj, hmj⟩
            have hmi4 : mi < 4 := hus_len ▸ hmi
            have hmj4 : mj < 4 := hus_len ▸ hmj
            interval_cases mi <;> interval_cases mj <;> dsimp only <;> simp only [hus0, hus1, hus2, hus3]
            · simp
            · rw [hInter_01]; congr 1; symm
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | rfl | rfl, h2⟩
                · exact Or.inl rfl
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.2.1
                  · exact absurd h hbc₁
                  · exact absurd h.symm hab
                · exact Or.inr rfl
              · rintro (rfl | rfl) <;> simp
            · rw [hCrossHelper hSub_F0 hSub_F2, hInter_0_ab, hInter_2_ba, hSegOppB]; congr 1; symm
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | rfl | rfl, h2⟩
                · rfl
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.2.1
                  · exact absurd h.symm hab
                  · exact absurd h.symm hc₂b
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.2.2.1
                  · exact absurd h hc₁a
                  · exact absurd h hc₁_ne_c₂
              · rintro rfl; simp
            · rw [hCrossHelper hSub_F0 hSub_F3, hInter_0_ab, hInter_3_ba, Set.inter_self]; congr 1; symm
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | rfl | rfl, h2⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.2.2.1
                  · exact absurd h hc₁_ne_c₂
                  · exact absurd h.symm hbc₁
              · rintro (rfl | rfl) <;> simp
            · rw [Set.inter_comm (convexHull ℝ _), hInter_01]; congr 1; symm
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨h1, rfl | rfl | rfl⟩
                · exact Or.inl rfl
                · rcases h1 with h | h | h
                  · exact absurd h.symm hy₀_not_4.2.1
                  · exact absurd h hbc₁
                  · exact absurd h.symm hab
                · exact Or.inr rfl
              · rintro (rfl | rfl) <;> simp
            · simp
            · rw [hCrossHelper hSub_F1 hSub_F2, hInter_1_ab, hInter_2_ba, Set.inter_self]; congr 1; symm
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | rfl | rfl, h2⟩
                · exact Or.inl rfl
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.2.2.1
                  · exact absurd h hc₁a
                  · exact absurd h hc₁_ne_c₂
                · exact Or.inr rfl
              · rintro (rfl | rfl) <;> simp
            · rw [hCrossHelper hSub_F1 hSub_F3, hInter_1_ab, hInter_3_ba, Set.inter_comm, hSegOppB]; congr 1; symm
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | rfl | rfl, h2⟩
                · rfl
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.2.2.1
                  · exact absurd h hc₁_ne_c₂
                  · exact absurd h.symm hbc₁
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.1
                  · exact absurd h hac₂
                  · exact absurd h hab
              · rintro rfl; simp
            · rw [Set.inter_comm (convexHull ℝ _), hCrossHelper hSub_F0 hSub_F2, hInter_0_ab, hInter_2_ba, hSegOppB]
              congr 1; symm
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨h2, rfl | rfl | rfl⟩
                · rfl
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.2.1
                  · exact absurd h.symm hab
                  · exact absurd h.symm hc₂b
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.2.2.1
                  · exact absurd h hc₁a
                  · exact absurd h hc₁_ne_c₂
              · rintro rfl; simp
            · rw [Set.inter_comm (convexHull ℝ _), hCrossHelper hSub_F1 hSub_F2, hInter_1_ab, hInter_2_ba, Set.inter_self]
              congr 1; symm
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨h2, rfl | rfl | rfl⟩
                · exact Or.inl rfl
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.2.2.1
                  · exact absurd h hc₁a
                  · exact absurd h hc₁_ne_c₂
                · exact Or.inr rfl
              · rintro (rfl | rfl) <;> simp
            · simp
            · rw [hInter_23]; congr 1; symm
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | rfl | rfl, h2⟩
                · exact Or.inl rfl
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.1
                  · exact absurd h hac₂
                  · exact absurd h hab
                · exact Or.inr rfl
              · rintro (rfl | rfl) <;> simp
            · rw [Set.inter_comm (convexHull ℝ _), hCrossHelper hSub_F0 hSub_F3, hInter_0_ab, hInter_3_ba, Set.inter_self]
              congr 1; symm
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨h2, rfl | rfl | rfl⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.2.2.1
                  · exact absurd h hc₁_ne_c₂
                  · exact absurd h.symm hbc₁
              · rintro (rfl | rfl) <;> simp
            · rw [Set.inter_comm (convexHull ℝ _), hCrossHelper hSub_F1 hSub_F3, hInter_1_ab, hInter_3_ba, Set.inter_comm, hSegOppB]
              congr 1; symm
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨h2, rfl | rfl | rfl⟩
                · rfl
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.2.2.1
                  · exact absurd h hc₁_ne_c₂
                  · exact absurd h.symm hbc₁
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.1
                  · exact absurd h hac₂
                  · exact absurd h hab
              · rintro rfl; simp
            · rw [Set.inter_comm (convexHull ℝ _), hInter_23]; congr 1; symm
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨h2, rfl | rfl | rfl⟩
                · exact Or.inl rfl
                · rcases h2 with h | h | h
                  · exact absurd h.symm hy₀_not_4.1
                  · exact absurd h hac₂
                  · exact absurd h hab
                · exact Or.inr rfl
              · rintro (rfl | rfl) <;> simp
            · simp
          · intro y
            have hy₀_t₂ : y₀ ∈ annTriSet t₂ :=
              hSub_F2 (subset_convexHull ℝ _ (by simp))
            constructor
            · rintro ⟨t, ht, hy₀_t, hy_t⟩
              rcases hTwoTrisB t ht hy₀_t with rfl | rfl
              · rw [hTri0_eq, hUnion_t₀] at hy_t
                rcases hy_t with hy0 | hy1
                · refine ⟨⟨0, by rw [hus_len]; decide⟩, ?_⟩
                  dsimp only; rw [hus0]; exact hy0
                · refine ⟨⟨1, by rw [hus_len]; decide⟩, ?_⟩
                  dsimp only; rw [hus1]; exact hy1
              · rw [hTri2_eq, hUnion_t₂] at hy_t
                rcases hy_t with hy2 | hy3
                · refine ⟨⟨2, by rw [hus_len]; decide⟩, ?_⟩
                  dsimp only; rw [hus2]; exact hy2
                · refine ⟨⟨3, by rw [hus_len]; decide⟩, ?_⟩
                  dsimp only; rw [hus3]; exact hy3
            · rintro ⟨j, hy_j⟩
              rcases j with ⟨m, hm⟩
              have hm4 : m < 4 := hus_len ▸ hm
              interval_cases m <;> dsimp only at hy_j <;> simp only [hus0, hus1, hus2, hus3] at hy_j
              · exact ⟨t₀, ht₀, hy₀_t₀, hSub_F0 hy_j⟩
              · exact ⟨t₀, ht₀, hy₀_t₀, hSub_F1 hy_j⟩
              · exact ⟨t₂, ht₂, hy₀_t₂, hSub_F2 hy_j⟩
              · exact ⟨t₂, ht₂, hy₀_t₂, hSub_F3 hy_j⟩

    
    have hy₀_ne_us : ∀ j : Fin us.length, y₀ ≠ us[j.val]'j.isLt :=
      fun j => (hNonCol_dist _ _ _ (hP1 j)).1
    let V : List R3 := us.map (fun u => u - y₀)
    have hV_len : V.length = us.length := List.length_map _
    have hV_get : ∀ (m : ℕ) (hmV : m < V.length) (hmU : m < us.length),
        V[m]'hmV = us[m]'hmU - y₀ := by
      intro m _ _; simp [V]

    have hLinInd : ∀ j : Fin V.length, ∀ a b : ℝ,
        a • (V[j.val]'j.isLt) +
          b • (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) = 0 →
        a = 0 ∧ b = 0 := by
      intro j a b hab
      let jU : Fin us.length := ⟨j.val, hV_len ▸ j.isLt⟩
      have hmod_eq : (j.val + 1) % V.length = (jU.val + 1) % us.length := by simp [jU, hV_len]
      have h1 : V[j.val]'j.isLt = us[jU.val]'jU.isLt - y₀ := hV_get j.val j.isLt jU.isLt
      have h2 : V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
          us[(jU.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jU.isLt)) - y₀ := by
        simp only [V, List.getElem_map, hmod_eq]
      rw [h1, h2] at hab
      exact (hNonCol_iff _ _ _).mp (hP1 jU) a b hab

    have hSectorInter : ∀ i j : Fin V.length,
        ∀ α_i β_i α_j β_j : ℝ,
          0 ≤ α_i → 0 ≤ β_i → 0 ≤ α_j → 0 ≤ β_j →
          let w := α_i • (V[i.val]'i.isLt) +
                   β_i • (V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
          w = α_j • (V[j.val]'j.isLt) +
              β_j • (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) →
          (((i.val + 1) % V.length = j.val → ∃ t : ℝ, 0 ≤ t ∧ w = t • (V[j.val]'j.isLt)) ∧
           (i.val ≠ j.val → (i.val + 1) % V.length ≠ j.val → (j.val + 1) % V.length ≠ i.val →
             w = 0)) := by
      intro i j α_i β_i α_j β_j hαi hβi hαj hβj w hw_eq
      let iU : Fin us.length := ⟨i.val, hV_len ▸ i.isLt⟩
      let jU : Fin us.length := ⟨j.val, hV_len ▸ j.isLt⟩
      let S : ℝ := 1 + α_i + β_i + α_j + β_j
      have hS_pos : 0 < S := by dsimp only [S]; linarith
      let z : R3 := y₀ + S⁻¹ • w
      let S_i : Set R3 := {y₀, us[iU.val]'iU.isLt,
        us[(iU.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iU.isLt))}
      let S_j : Set R3 := {y₀, us[jU.val]'jU.isLt,
        us[(jU.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jU.isLt))}
      have hz_Si : z ∈ convexHull ℝ S_i := by
        rw [hHull3_iff]
        refine ⟨1 - S⁻¹ * α_i - S⁻¹ * β_i, S⁻¹ * α_i, S⁻¹ * β_i, ?_,
          mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) hαi,
          mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) hβi, by ring, ?_⟩
        · have hsum_le : (α_i + β_i) ≤ S := by dsimp only [S]; linarith
          have : S⁻¹ * (α_i + β_i) ≤ S⁻¹ * S :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hS_pos))
          rw [inv_mul_cancel₀ hS_pos.ne'] at this
          linarith
        · dsimp only [z, w]
          have hv1 : V[i.val]'i.isLt = us[iU.val]'iU.isLt - y₀ := by simp [V, iU]
          have hv2 : V[(i.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              us[(iU.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iU.isLt)) - y₀ := by
            simp [V, iU, hV_len]
          rw [hv1, hv2]
          ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hz_Sj : z ∈ convexHull ℝ S_j := by
        rw [hHull3_iff]
        refine ⟨1 - S⁻¹ * α_j - S⁻¹ * β_j, S⁻¹ * α_j, S⁻¹ * β_j, ?_,
          mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) hαj,
          mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) hβj, by ring, ?_⟩
        · have hsum_le : (α_j + β_j) ≤ S := by dsimp only [S]; linarith
          have : S⁻¹ * (α_j + β_j) ≤ S⁻¹ * S :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hS_pos))
          rw [inv_mul_cancel₀ hS_pos.ne'] at this
          linarith
        · dsimp only [z]
          rw [hw_eq]
          have hv1 : V[j.val]'j.isLt = us[jU.val]'jU.isLt - y₀ := by simp [V, jU]
          have hv2 : V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
              us[(jU.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jU.isLt)) - y₀ := by
            simp [V, jU, hV_len]
          rw [hv1, hv2]
          ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hz_inter : z ∈ convexHull ℝ (S_i ∩ S_j) := by
        rw [← hP2 iU jU]
        exact ⟨hz_Si, hz_Sj⟩
      refine ⟨?_, ?_⟩
      · intro hadj
        have hadjU : (iU.val + 1) % us.length = jU.val := by simpa [iU, jU, hV_len] using hadj
        have hij_ne : iU.val ≠ jU.val := by
          intro heq; rw [heq] at hadjU
          by_cases hlt : jU.val + 1 < us.length
          · rw [Nat.mod_eq_of_lt hlt] at hadjU; omega
          · have : jU.val + 1 = us.length := by have := jU.isLt; omega
            rw [this, Nat.mod_self] at hadjU; omega
        have hji1_ne : (jU.val + 1) % us.length ≠ iU.val := by
          intro heq
          have hi_lt := iU.isLt; have hj_lt := jU.isLt
          by_cases hi1 : iU.val + 1 < us.length <;> by_cases hj1 : jU.val + 1 < us.length
          · rw [Nat.mod_eq_of_lt hi1] at hadjU; rw [Nat.mod_eq_of_lt hj1] at heq; omega
          · rw [Nat.mod_eq_of_lt hi1] at hadjU
            have hje : jU.val + 1 = us.length := by omega
            rw [hje, Nat.mod_self] at heq; omega
          · have hie : iU.val + 1 = us.length := by omega
            rw [hie, Nat.mod_self] at hadjU
            rw [Nat.mod_eq_of_lt hj1] at heq; omega
          · have hie : iU.val + 1 = us.length := by omega
            rw [hie, Nat.mod_self] at hadjU; omega
        have hSetAdj : S_i ∩ S_j = ({y₀, us[jU.val]'jU.isLt} : Set R3) := by
          ext q
          simp only [S_i, S_j, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | hq_i1, h2⟩
            · exact Or.inl rfl
            · rcases h2 with hqy | hqj | hqj1
              · exact absurd hqy.symm (hy₀_ne_us iU)
              · exact absurd ((List.Nodup.getElem_inj_iff hus_nd).mp hqj) hij_ne
              · exact absurd ((List.Nodup.getElem_inj_iff hus_nd).mp hqj1.symm) hji1_ne
            · rw [hq_i1]
              exact Or.inr (by simp [hadjU])
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr (Or.inr (by simp [hadjU])), Or.inr (Or.inl rfl)⟩
        rw [hSetAdj, hHull2_iff] at hz_inter
        obtain ⟨u₁, u₂, _, hu₂, hus, hz_eq⟩ := hz_inter
        refine ⟨S * u₂, mul_nonneg (le_of_lt hS_pos) hu₂, ?_⟩
        have hu1_eq : u₁ = 1 - u₂ := by linarith
        have hSw : S⁻¹ • w = u₂ • (V[j.val]'j.isLt) := by
          have hvj : V[j.val]'j.isLt = us[jU.val]'jU.isLt - y₀ := by simp [V, jU]
          rw [hvj]
          ext m
          have hm := congrArg (fun v : R3 => v m) hz_eq
          dsimp only [z] at hm
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
          rw [hu1_eq] at hm
          linear_combination hm
        calc w = S • (S⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]
          _ = (S * u₂) • (V[j.val]'j.isLt) := by rw [hSw, smul_smul]
      · intro hij hij1 hji1
        have hijU : iU.val ≠ jU.val := hij
        have hij1U : (iU.val + 1) % us.length ≠ jU.val := by simpa [iU, jU, hV_len] using hij1
        have hji1U : (jU.val + 1) % us.length ≠ iU.val := by simpa [iU, jU, hV_len] using hji1
        have hij11U : (iU.val + 1) % us.length ≠ (jU.val + 1) % us.length := by
          intro heq
          have hi_lt := iU.isLt; have hj_lt := jU.isLt
          by_cases hi1 : iU.val + 1 < us.length <;> by_cases hj1 : jU.val + 1 < us.length
          · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at heq; exact hijU (by omega)
          · rw [Nat.mod_eq_of_lt hi1, show jU.val + 1 = us.length by omega, Nat.mod_self] at heq; omega
          · rw [show iU.val + 1 = us.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hj1] at heq; omega
          · exact hijU (by omega)
        have hSetDisj : S_i ∩ S_j = ({y₀} : Set R3) := by
          ext q
          simp only [S_i, S_j, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, h2⟩
            · rfl
            · rcases h2 with hqy | hqj | hqj1
              · exact absurd hqy.symm (hy₀_ne_us iU)
              · exact absurd ((List.Nodup.getElem_inj_iff hus_nd).mp hqj) hijU
              · exact absurd ((List.Nodup.getElem_inj_iff hus_nd).mp hqj1.symm) hji1U
            · rcases h2 with hqy | hqj | hqj1
              · exact absurd hqy.symm (hy₀_ne_us ⟨(iU.val + 1) % us.length, Nat.mod_lt _ (Nat.zero_lt_of_lt iU.isLt)⟩)
              · exact absurd ((List.Nodup.getElem_inj_iff hus_nd).mp hqj) hij1U
              · exact absurd ((List.Nodup.getElem_inj_iff hus_nd).mp hqj1) hij11U
          · rintro rfl; simp
        rw [hSetDisj, convexHull_singleton, Set.mem_singleton_iff] at hz_inter
        have hSw0 : S⁻¹ • w = 0 := by
          ext m
          have hm := congrArg (fun v : R3 => v m) hz_inter
          dsimp only [z] at hm
          simp only [PiLp.add_apply, PiLp.zero_apply] at hm ⊢
          linarith
        calc w = S • (S⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]
          _ = 0 := by rw [hSw0, smul_zero]

    have hDistPosOfHull3 : ∀ (a b c : R3), y₀ ∉ convexHull ℝ ({a, b, c} : Set R3) →
        ∃ d : ℝ, 0 < d ∧ ∀ q ∈ convexHull ℝ ({a, b, c} : Set R3), d ≤ bdryCubeNorm (q - y₀) := by
      intro a b c hy₀_not
      let Δ₂ : Set (ℝ × ℝ × ℝ) :=
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) ∩
          {w | w.1 + w.2.1 + w.2.2 = 1}
      have hCompΔ : IsCompact Δ₂ :=
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
          (isClosed_eq ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
            (continuous_snd.comp continuous_snd)) continuous_const)
      let Φ : ℝ × ℝ × ℝ → R3 := fun w => w.1 • a + w.2.1 • b + w.2.2 • c
      have hContΦ : Continuous Φ :=
        ((continuous_fst.smul continuous_const).add
          ((continuous_fst.comp continuous_snd).smul continuous_const)).add
          ((continuous_snd.comp continuous_snd).smul continuous_const)
      have hImgΔ : Φ '' Δ₂ = convexHull ℝ ({a, b, c} : Set R3) := by
        ext q
        rw [hHull3_iff]
        constructor
        · rintro ⟨⟨w₀, w₁, w₂⟩, ⟨⟨hw₀, hw₁, hw₂⟩, hsum⟩, rfl⟩
          exact ⟨w₀, w₁, w₂, hw₀.1, hw₁.1, hw₂.1, hsum, rfl⟩
        · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
          exact ⟨(w₀, w₁, w₂),
            ⟨⟨⟨hw₀, by linarith⟩, ⟨hw₁, by linarith⟩, ⟨hw₂, by linarith⟩⟩, hsum⟩, rfl⟩
      have hComp : IsCompact (convexHull ℝ ({a, b, c} : Set R3)) := by
        rw [← hImgΔ]; exact hCompΔ.image hContΦ
      have hNe : (convexHull ℝ ({a, b, c} : Set R3)).Nonempty :=
        ⟨a, subset_convexHull ℝ _ (by simp)⟩
      have hCont_f : Continuous (fun q : R3 => bdryCubeNorm (q - y₀)) :=
        hCont_cubeNorm.comp (continuous_id.sub continuous_const)
      obtain ⟨q_min, hq_min, hMin⟩ := hComp.exists_isMinOn hNe hCont_f.continuousOn
      have hpos : 0 < bdryCubeNorm (q_min - y₀) := by
        refine lt_of_le_of_ne (hNorm_nonneg _) (Ne.symm fun hz => ?_)
        have hq_eq : q_min = y₀ := sub_eq_zero.mp ((hNorm_eq_zero_iff _).mp hz)
        exact hy₀_not (hq_eq ▸ hq_min)
      exact ⟨bdryCubeNorm (q_min - y₀), hpos, isMinOn_iff.mp hMin⟩

    have hTriClear : ∀ t : AnnTri3, ∃ d : ℝ, 0 < d ∧
        (y₀ ∉ annTriSet t → ∀ q ∈ annTriSet t, d ≤ bdryCubeNorm (q - y₀)) := by
      intro t
      by_cases hy : y₀ ∈ annTriSet t
      · exact ⟨1, zero_lt_one, fun h => absurd hy h⟩
      · obtain ⟨d, hd, hle⟩ := hDistPosOfHull3 t.1 t.2.1 t.2.2 hy
        exact ⟨d, hd, fun _ => hle⟩
    choose d_tri hd_tri_props using hTriClear

    have hOppClear : ∀ j : Fin us.length, ∃ d : ℝ, 0 < d ∧
        ∀ q ∈ convexHull ℝ ({us[j.val]'j.isLt,
          us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))} : Set R3),
          d ≤ bdryCubeNorm (q - y₀) := by
      intro j
      let u_j : R3 := us[j.val]'j.isLt
      let w_j : R3 := us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
      have hSet23 : ({u_j, w_j} : Set R3) = {u_j, w_j, w_j} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hy₀_not_Ej : y₀ ∉ convexHull ℝ ({u_j, w_j, w_j} : Set R3) := by
        rw [← hSet23]
        intro hy_in
        obtain ⟨u₁, u₂, _, _, hus_sum, hy_eq⟩ := (hHull2_iff _ _ y₀).mp hy_in
        have hu1_eq : u₁ = 1 - u₂ := by linarith
        have hcomb : u₁ • (u_j - y₀) + u₂ • (w_j - y₀) = 0 := by
          ext m
          have hm := congrArg (fun v : R3 => v m) hy_eq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hm ⊢
          rw [hu1_eq] at hm ⊢
          linear_combination -hm
        obtain ⟨hu1_0, hu2_0⟩ := (hNonCol_iff _ _ _).mp (hP1 j) u₁ u₂ hcomb
        linarith
      obtain ⟨d, hd, hle⟩ := hDistPosOfHull3 u_j w_j w_j hy₀_not_Ej
      exact ⟨d, hd, by rwa [← hSet23] at hle⟩
    choose d_opp hd_opp_props using hOppClear

    have hFoldPos : ∀ {α : Type} (L : List α) (f : α → ℝ),
        (∀ x ∈ L, 0 < f x) →
        0 < L.foldr (fun x acc => min (f x) acc) 1 ∧
        ∀ x ∈ L, L.foldr (fun x acc => min (f x) acc) 1 ≤ f x := by
      intro α L f hf
      induction L with
      | nil => exact ⟨zero_lt_one, by simp⟩
      | cons a as ih =>
        obtain ⟨hpos_as, hle_as⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
        refine ⟨lt_min (hf a List.mem_cons_self) hpos_as, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (hle_as x hmem)

    let m_tri : ℝ := K.foldr (fun t acc => min (d_tri t) acc) 1
    let m_opp : ℝ := (List.finRange us.length).foldr (fun j acc => min (d_opp j) acc) 1
    obtain ⟨hm_tri_pos, hm_tri_le⟩ := hFoldPos K d_tri (fun t _ => (hd_tri_props t).1)
    obtain ⟨hm_opp_pos, hm_opp_le⟩ := hFoldPos (List.finRange us.length) d_opp
      (fun j _ => (hd_opp_props j).1)
    let m_all : ℝ := min m_tri m_opp
    have hm_all_pos : 0 < m_all := lt_min hm_tri_pos hm_opp_pos
    let δ_fan : ℝ := m_all / 2
    have hδ_fan_pos : 0 < δ_fan := by dsimp only [δ_fan]; linarith

    refine ⟨V, δ_fan, by rw [hV_len]; exact hus_len3, hδ_fan_pos, hLinInd, hSectorInter, ?_⟩
    intro y hy_norm
    constructor
    · rintro ⟨t, ht, hy_t⟩
      have hy₀_t : y₀ ∈ annTriSet t := by
        by_contra hnot
        have hd1 : m_all ≤ d_tri t := le_trans (min_le_left _ _) (hm_tri_le t ht)
        have hd2 : d_tri t ≤ bdryCubeNorm (y - y₀) := (hd_tri_props t).2 hnot y hy_t
        dsimp only [δ_fan] at hy_norm
        linarith
      obtain ⟨jU, hy_j⟩ := (hP3 y).mp ⟨t, ht, hy₀_t, hy_t⟩
      obtain ⟨w₀, α, β, _, hα, hβ, hws, hy_eq⟩ := (hHull3_iff _ _ _ y).mp hy_j
      let jV : Fin V.length := ⟨jU.val, hV_len.symm ▸ jU.isLt⟩
      have hw₀_eq : w₀ = 1 - α - β := by linarith
      refine ⟨jV, α, β, hα, hβ, ?_⟩
      have hv1 : V[jV.val]'jV.isLt = us[jU.val]'jU.isLt - y₀ := by simp [V, jV]
      have hv2 : V[(jV.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jV.isLt)) =
          us[(jU.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jU.isLt)) - y₀ := by
        simp [V, jV, hV_len]
      rw [hv1, hv2, hy_eq, hw₀_eq]
      ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · rintro ⟨jV, α, β, hα, hβ, hy_cone⟩
      let jU : Fin us.length := ⟨jV.val, hV_len ▸ jV.isLt⟩
      have hv1 : V[jV.val]'jV.isLt = us[jU.val]'jU.isLt - y₀ := by simp [V, jU]
      have hv2 : V[(jV.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jV.isLt)) =
          us[(jU.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jU.isLt)) - y₀ := by
        simp [V, jU, hV_len]
      rw [hv1, hv2] at hy_cone
      have hαβ_le1 : α + β ≤ 1 := by
        by_contra hgt1_not
        have hgt1 : 1 < α + β := lt_of_not_ge hgt1_not
        have hαβ_pos : 0 < α + β := by linarith
        let q : R3 := (α / (α + β)) • (us[jU.val]'jU.isLt) +
          (β / (α + β)) • (us[(jU.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jU.isLt)))
        have hq_Ej : q ∈ convexHull ℝ ({us[jU.val]'jU.isLt,
            us[(jU.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jU.isLt))} : Set R3) := by
          rw [hHull2_iff]
          exact ⟨α / (α + β), β / (α + β), div_nonneg hα (le_of_lt hαβ_pos),
            div_nonneg hβ (le_of_lt hαβ_pos), by rw [← add_div, div_self hαβ_pos.ne'], rfl⟩
        have hq_sub : q - y₀ = (α + β)⁻¹ • (y - y₀) := by
          rw [hy_cone]
          dsimp only [q]
          have h1 : α * (α + β)⁻¹ + β * (α + β)⁻¹ = 1 := by
            rw [← add_mul, mul_inv_cancel₀ hαβ_pos.ne']
          ext m
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]
          linear_combination (y₀ m) * h1
        have hd1 : m_all ≤ d_opp jU :=
          le_trans (min_le_right _ _) (hm_opp_le jU (List.mem_finRange jU))
        have hd2 : d_opp jU ≤ bdryCubeNorm (q - y₀) := (hd_opp_props jU).2 q hq_Ej
        rw [hq_sub, hNorm_smul_s4 _ _ (inv_nonneg.mpr (le_of_lt hαβ_pos))] at hd2
        have hinv_lt1 : (α + β)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hgt1)
        have hprod_le : (α + β)⁻¹ * bdryCubeNorm (y - y₀) ≤ 1 * δ_fan :=
          mul_le_mul hinv_lt1 hy_norm (hNorm_nonneg _) zero_le_one
        dsimp only [δ_fan] at hprod_le
        linarith
      have hy_Fj : y ∈ convexHull ℝ ({y₀, us[jU.val]'jU.isLt,
          us[(jU.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt jU.isLt))} : Set R3) := by
        rw [hHull3_iff]
        refine ⟨1 - α - β, α, β, by linarith, hα, hβ, by ring, ?_⟩
        ext m
        have hm := congrArg (fun v : R3 => v m) hy_cone
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢
        linear_combination hm
      obtain ⟨t, ht, _, hy_t⟩ := (hP3 y).mpr ⟨jU, hy_Fj⟩
      exact ⟨t, ht, hy_t⟩

  obtain ⟨V, δ_fan, hLen_V, hδ_fan_pos, hLinInd_V, hSectorInter_V, hSurfCone_V⟩ := hStep4
  
  have hStep5 :
      ∃ L_verts : List R3,
        bdryIsFaceSimpleLoop3D L_verts ∧
        bdryLoopSet3D L_verts =
          {q : R3 | q ∈ plCubeBdry 1 ∧
            ∃ (j : Fin V.length) (α β : ℝ),
              0 ≤ α ∧ 0 ≤ β ∧
              q = α • (V[j.val]'j.isLt) +
                  β • (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))} := by
    have hLen := hLen_V
    have hLinInd := hLinInd_V
    have hSectorInter := hSectorInter_V
    clear hWind hSqSep M O_sup cells_M K hComp_M hOpen_Osup hPart_M hK_ne hOri_K hBdry_eq
      hDisj_bdryK y₀ hy₀ R₀ hR₀ hy₀_Osup hy₀_bdry hy₀_M hy₀_surf hy₀_not_bdry
      δ_fan hδ_fan_pos hSurfCone_V hCont_coord hLen_V hLinInd_V hSectorInter_V
    have hCoord_le_norm : ∀ (z : R3) (i : Fin 3), |z i| ≤ bdryCubeNorm z := by
      intro z i
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    have hNorm_smul : ∀ (r : ℝ) (z : R3), bdryCubeNorm (r • z) = |r| * bdryCubeNorm z := by
      intro r z
      have hcoord : ∀ i : Fin 3, |(r • z) i| = |r| * |z i| := fun i => abs_mul r (z i)
      dsimp only [bdryCubeNorm]
      rw [hcoord 0, hcoord 1, hcoord 2,
        ← mul_max_of_nonneg (|z 0|) (|z 1|) (abs_nonneg r),
        ← mul_max_of_nonneg (max (|z 0|) (|z 1|)) (|z 2|) (abs_nonneg r)]
    have hConvPos : ∀ {t a b : ℝ}, 0 ≤ t → t ≤ 1 → 0 < a → 0 < b → 0 < (1 - t) * a + t * b := by
      intro t a b ht0 _ ha hb
      rcases eq_or_lt_of_le ht0 with rfl | hpos
      · linarith
      · have h1 : 0 ≤ (1 - t) * a := mul_nonneg (by linarith) (le_of_lt ha)
        have h2 : 0 < t * b := mul_pos hpos hb
        linarith

    
    let K_len : ℕ := V.length
    have hK_ge3 : 3 ≤ K_len := hLen
    have hK_pos : 0 < K_len := by omega

    let β_V : ℝ → R3 := fun s =>
      if (K_len : ℝ) ≤ s then V[0]'hK_pos
      else
        let m : ℕ := (Int.floor s).toNat
        let θ : ℝ := s - (m : ℝ)
        if hm : m < K_len then
          (1 - θ) • (V[m]'hm) + θ • (V[(m + 1) % K_len]'(Nat.mod_lt _ hK_pos))
        else V[0]'hK_pos

    have hβV_seg : ∀ (m : Fin K_len) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
        β_V ((m.val : ℝ) + θ) =
          (1 - θ) • (V[m.val]'m.isLt) + θ • (V[(m.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)) := by
      intro m θ ⟨hθ0, hθ1⟩
      rcases lt_or_eq_of_le hθ1 with hθ_lt1 | rfl
      · have hm_lt_r : (m.val : ℝ) + 1 ≤ (K_len : ℝ) := by exact_mod_cast m.isLt
        have hs_lt : (m.val : ℝ) + θ < (K_len : ℝ) := by linarith
        have hfl : Int.floor ((m.val : ℝ) + θ) = (m.val : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hnat : (Int.floor ((m.val : ℝ) + θ)).toNat = m.val := by rw [hfl]; omega
        dsimp only [β_V]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs_lt))]
        simp only [hnat, add_sub_cancel_left, m.isLt, ↓reduceDIte]
      · by_cases hm1 : m.val + 1 < K_len
        · have hs_lt : (m.val : ℝ) + 1 < (K_len : ℝ) := by
            have : ((m.val + 1 : ℕ) : ℝ) < (K_len : ℝ) := by exact_mod_cast hm1
            push_cast at this; exact this
          have hfl : Int.floor ((m.val : ℝ) + 1) = ((m.val + 1 : ℕ) : ℤ) :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          have hnat : (Int.floor ((m.val : ℝ) + 1)).toNat = m.val + 1 := by rw [hfl]; omega
          dsimp only [β_V]
          rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs_lt))]
          simp only [hnat, hm1, ↓reduceDIte]
          have hθ_z : (m.val : ℝ) + 1 - ((m.val + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
          have hmod : (m.val + 1) % K_len = m.val + 1 := Nat.mod_eq_of_lt hm1
          rw [hθ_z]
          simp [hmod]
        · have hm_end : m.val + 1 = K_len := by omega
          have hs_eq : (m.val : ℝ) + 1 = (K_len : ℝ) := by
            have : ((m.val + 1 : ℕ) : ℝ) = (K_len : ℝ) := by exact_mod_cast hm_end
            push_cast at this; exact this
          dsimp only [β_V]
          rw [ite_eq_left_iff.mpr (fun h => absurd (le_of_eq hs_eq.symm) h)]
          simp [hm_end]

    have hβV_0 : β_V 0 = V[0]'hK_pos := by
      have := hβV_seg ⟨0, hK_pos⟩ 0 ⟨le_rfl, zero_le_one⟩
      simpa using this
    have hβV_K : β_V (K_len : ℝ) = β_V 0 := by
      rw [hβV_0]
      dsimp only [β_V]
      exact ite_eq_left_iff.mpr (fun h => absurd le_rfl h)

    have hDecompIco : ∀ s ∈ Set.Ico (0 : ℝ) (K_len : ℝ),
        ∃ (m : Fin K_len) (θ : ℝ), θ ∈ Set.Ico (0 : ℝ) 1 ∧ s = (m.val : ℝ) + θ := by
      intro s ⟨hs0, hsK⟩
      let z : ℤ := Int.floor s
      have hz0 : 0 ≤ z := Int.floor_nonneg.mpr hs0
      have hzK : z < (K_len : ℤ) := Int.floor_lt.mpr hsK
      let m_nat : ℕ := z.toNat
      have hm_z : (m_nat : ℤ) = z := Int.toNat_of_nonneg hz0
      have hm_lt : m_nat < K_len := by omega
      have hm_r : (m_nat : ℝ) = (z : ℝ) := by exact_mod_cast hm_z
      refine ⟨⟨m_nat, hm_lt⟩, s - (m_nat : ℝ), ⟨?_, ?_⟩, by ring⟩
      · rw [hm_r]; linarith [Int.floor_le s]
      · rw [hm_r]; linarith [Int.lt_floor_add_one s]

    have hNormβ_pos : ∀ s ∈ Set.Icc (0 : ℝ) (K_len : ℝ), 0 < bdryCubeNorm (β_V s) := by
      intro s ⟨hs0, hsK⟩
      refine lt_of_le_of_ne (hNorm_nonneg _) (Ne.symm fun hz => ?_)
      have hβ0 : β_V s = 0 := (hNorm_eq_zero_iff _).mp hz
      rcases lt_or_eq_of_le hsK with hs_lt | rfl
      · obtain ⟨m, θ, ⟨hθ0, hθ1⟩, rfl⟩ := hDecompIco s ⟨hs0, hs_lt⟩
        rw [hβV_seg m θ ⟨hθ0, le_of_lt hθ1⟩] at hβ0
        obtain ⟨h1, _⟩ := hLinInd m (1 - θ) θ hβ0
        linarith
      · rw [hβV_K, hβV_0] at hβ0
        have h10 : (1 : ℝ) • (V[0]'hK_pos) + (0 : ℝ) • (V[(0 + 1) % K_len]'(Nat.mod_lt _ hK_pos)) = 0 := by
          simp [hβ0]
        exact one_ne_zero (hLinInd ⟨0, hK_pos⟩ 1 0 h10).1

    obtain ⟨ψ, hψ_def⟩ : ∃ ψ : ℝ → R3, ∀ s, ψ s = (bdryCubeNorm (β_V s))⁻¹ • β_V s :=
      ⟨fun s => (bdryCubeNorm (β_V s))⁻¹ • β_V s, fun _ => rfl⟩
    have hψ_K : ψ (K_len : ℝ) = ψ 0 := by rw [hψ_def, hψ_def, hβV_K]
    have hψ_bdry : ∀ s ∈ Set.Icc (0 : ℝ) (K_len : ℝ), ψ s ∈ plCubeBdry 1 := by
      intro s hs
      have hr := hNormβ_pos s hs
      rw [hBdryCube_iff, hψ_def, hNorm_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']

    have hψ_inj : Set.InjOn ψ (Set.Ico (0 : ℝ) (K_len : ℝ)) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      have hs₁_c : s₁ ∈ Set.Icc (0 : ℝ) (K_len : ℝ) := ⟨hs₁.1, le_of_lt hs₁.2⟩
      have hs₂_c : s₂ ∈ Set.Icc (0 : ℝ) (K_len : ℝ) := ⟨hs₂.1, le_of_lt hs₂.2⟩
      have hr₁_pos : 0 < bdryCubeNorm (β_V s₁) := hNormβ_pos s₁ hs₁_c
      have hr₂_pos : 0 < bdryCubeNorm (β_V s₂) := hNormβ_pos s₂ hs₂_c
      obtain ⟨i, θ₁, ⟨hθ₁_0, hθ₁_1⟩, hs₁_eq⟩ := hDecompIco s₁ hs₁
      obtain ⟨j, θ₂, ⟨hθ₂_0, hθ₂_1⟩, hs₂_eq⟩ := hDecompIco s₂ hs₂
      let r₁ : ℝ := bdryCubeNorm (β_V s₁)
      let r₂ : ℝ := bdryCubeNorm (β_V s₂)
      let α_i : ℝ := (1 - θ₁) / r₁
      let β_i : ℝ := θ₁ / r₁
      let α_j : ℝ := (1 - θ₂) / r₂
      let β_j : ℝ := θ₂ / r₂
      have hαi_nn : 0 ≤ α_i := div_nonneg (by linarith) (le_of_lt hr₁_pos)
      have hβi_nn : 0 ≤ β_i := div_nonneg hθ₁_0 (le_of_lt hr₁_pos)
      have hαj_nn : 0 ≤ α_j := div_nonneg (by linarith) (le_of_lt hr₂_pos)
      have hβj_nn : 0 ≤ β_j := div_nonneg hθ₂_0 (le_of_lt hr₂_pos)
      have hψ1_exp : ψ s₁ = α_i • (V[i.val]'i.isLt) +
          β_i • (V[(i.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)) := by
        have hβ1 : β_V s₁ = (1 - θ₁) • (V[i.val]'i.isLt) +
            θ₁ • (V[(i.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)) := by
          rw [hs₁_eq]; exact hβV_seg i θ₁ ⟨hθ₁_0, le_of_lt hθ₁_1⟩
        rw [hψ_def]
        change r₁⁻¹ • β_V s₁ = α_i • (V[i.val]'i.isLt) +
          β_i • (V[(i.val + 1) % K_len]'(Nat.mod_lt _ hK_pos))
        rw [hβ1, smul_add, smul_smul, smul_smul]
        dsimp only [α_i, β_i]
        congr 2 <;> ring
      have hψ2_exp : ψ s₂ = α_j • (V[j.val]'j.isLt) +
          β_j • (V[(j.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)) := by
        have hβ2 : β_V s₂ = (1 - θ₂) • (V[j.val]'j.isLt) +
            θ₂ • (V[(j.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)) := by
          rw [hs₂_eq]; exact hβV_seg j θ₂ ⟨hθ₂_0, le_of_lt hθ₂_1⟩
        rw [hψ_def]
        change r₂⁻¹ • β_V s₂ = α_j • (V[j.val]'j.isLt) +
          β_j • (V[(j.val + 1) % K_len]'(Nat.mod_lt _ hK_pos))
        rw [hβ2, smul_add, smul_smul, smul_smul]
        dsimp only [α_j, β_j]
        congr 2 <;> ring
      have hw_eq : α_i • (V[i.val]'i.isLt) +
            β_i • (V[(i.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)) =
          α_j • (V[j.val]'j.isLt) +
            β_j • (V[(j.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)) := by
        rw [← hψ1_exp, ← hψ2_exp, hEq]
      by_cases hij : i = j
      · subst hij
        have hdiff : (α_i - α_j) • (V[i.val]'i.isLt) +
            (β_i - β_j) • (V[(i.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)) = 0 := by
          ext m
          have hm := congrArg (fun v : R3 => v m) hw_eq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hm ⊢
          linarith
        obtain ⟨hd1, hd2⟩ := hLinInd i (α_i - α_j) (β_i - β_j) hdiff
        have hα_eq : α_i = α_j := by linarith
        have hβ_eq : β_i = β_j := by linarith
        have hsum_i : α_i + β_i = r₁⁻¹ := by
          dsimp only [α_i, β_i]; rw [← add_div, sub_add_cancel, one_div]
        have hsum_j : α_j + β_j = r₂⁻¹ := by
          dsimp only [α_j, β_j]; rw [← add_div, sub_add_cancel, one_div]
        have hr_eq : r₁ = r₂ := by
          apply inv_inj.mp
          rw [← hsum_i, ← hsum_j, hα_eq, hβ_eq]
        have hθ_eq : θ₁ = θ₂ := by
          have : θ₁ / r₂ = θ₂ / r₂ := by dsimp only [β_i, β_j] at hβ_eq; rwa [hr_eq] at hβ_eq
          exact (div_left_inj' hr₂_pos.ne').mp this
        rw [hs₁_eq, hs₂_eq, hθ_eq]
      · have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
        by_cases hij1 : (i.val + 1) % K_len = j.val
        · exfalso
          obtain ⟨t, _, ht_eq⟩ := (hSectorInter i j α_i β_i α_j β_j hαi_nn hβi_nn hαj_nn hβj_nn hw_eq).1 hij1
          have hdiff : α_i • (V[i.val]'i.isLt) +
              (β_i - t) • (V[(i.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)) = 0 := by
            have hj_get : V[j.val]'j.isLt = V[(i.val + 1) % K_len]'(Nat.mod_lt _ hK_pos) := by
              simp [hij1]
            rw [hj_get] at ht_eq
            ext m
            have hm := congrArg (fun v : R3 => v m) ht_eq
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hm ⊢
            linarith
          have hαi_0 : α_i = 0 := (hLinInd i α_i (β_i - t) hdiff).1
          have hαi_pos : 0 < α_i := div_pos (by linarith) hr₁_pos
          linarith
        · by_cases hji1 : (j.val + 1) % K_len = i.val
          · exfalso
            obtain ⟨t, _, ht_eq⟩ := (hSectorInter j i α_j β_j α_i β_i hαj_nn hβj_nn hαi_nn hβi_nn hw_eq.symm).1 hji1
            have hdiff : α_j • (V[j.val]'j.isLt) +
                (β_j - t) • (V[(j.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)) = 0 := by
              have hi_get : V[i.val]'i.isLt = V[(j.val + 1) % K_len]'(Nat.mod_lt _ hK_pos) := by
                simp [hji1]
              rw [hi_get] at ht_eq
              ext m
              have hm := congrArg (fun v : R3 => v m) ht_eq
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hm ⊢
              linarith
            have hαj_0 : α_j = 0 := (hLinInd j α_j (β_j - t) hdiff).1
            have hαj_pos : 0 < α_j := div_pos (by linarith) hr₂_pos
            linarith
          · exfalso
            have hw0 := (hSectorInter i j α_i β_i α_j β_j hαi_nn hβi_nn hαj_nn hβj_nn hw_eq).2 hij_val hij1 hji1
            rw [← hψ1_exp] at hw0
            have hnorm1 : bdryCubeNorm (ψ s₁) = 1 := (hBdryCube_iff 1 _).mp (hψ_bdry s₁ hs₁_c)
            rw [hw0, (hNorm_eq_zero_iff 0).mpr rfl] at hnorm1
            norm_num at hnorm1

    have hψ_eq : ∀ s ∈ Set.Icc (0 : ℝ) (K_len : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) (K_len : ℝ),
        ψ s = ψ t ↔ s = t ∨ (s = 0 ∧ t = (K_len : ℝ)) ∨ (s = (K_len : ℝ) ∧ t = 0) := by
      intro s hs t ht
      have hK_r_pos : (0 : ℝ) < (K_len : ℝ) := Nat.cast_pos.mpr hK_pos
      constructor
      · intro h
        by_cases hsK : s = (K_len : ℝ)
        · subst hsK
          by_cases htK : t = (K_len : ℝ)
          · exact Or.inl htK.symm
          · rw [hψ_K] at h
            have ht0 : 0 = t := hψ_inj ⟨le_rfl, hK_r_pos⟩ ⟨ht.1, lt_of_le_of_ne ht.2 htK⟩ h
            exact Or.inr (Or.inr ⟨rfl, ht0.symm⟩)
        · by_cases htK : t = (K_len : ℝ)
          · subst htK; rw [hψ_K] at h
            have hs0 : s = 0 := hψ_inj ⟨hs.1, lt_of_le_of_ne hs.2 hsK⟩ ⟨le_rfl, hK_r_pos⟩ h
            exact Or.inr (Or.inl ⟨hs0, rfl⟩)
          · exact Or.inl (hψ_inj ⟨hs.1, lt_of_le_of_ne hs.2 hsK⟩ ⟨ht.1, lt_of_le_of_ne ht.2 htK⟩ h)
      · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact hψ_K.symm
        · exact hψ_K

    have hψ_img : ψ '' Set.Icc (0 : ℝ) (K_len : ℝ) =
        {q : R3 | q ∈ plCubeBdry 1 ∧
          ∃ (j : Fin V.length) (α β : ℝ),
            0 ≤ α ∧ 0 ≤ β ∧
            q = α • (V[j.val]'j.isLt) +
                β • (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))} := by
      ext q
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨hψ_bdry s hs, ?_⟩
        by_cases hsK : s = (K_len : ℝ)
        · subst hsK
          rw [hψ_K]
          have hr0 := hNormβ_pos 0 ⟨le_rfl, Nat.cast_nonneg K_len⟩
          refine ⟨⟨0, hK_pos⟩, (bdryCubeNorm (β_V 0))⁻¹, 0, inv_nonneg.mpr (le_of_lt hr0), le_rfl, ?_⟩
          rw [hψ_def, hβV_0]; simp
        · obtain ⟨j, θ, ⟨hθ0, hθ1⟩, hs_eq⟩ := hDecompIco s ⟨hs.1, lt_of_le_of_ne hs.2 hsK⟩
          let r_s : ℝ := bdryCubeNorm (β_V s)
          have hrs_pos : 0 < r_s := hNormβ_pos s hs
          refine ⟨j, r_s⁻¹ * (1 - θ), r_s⁻¹ * θ,
            mul_nonneg (inv_nonneg.mpr (le_of_lt hrs_pos)) (by linarith),
            mul_nonneg (inv_nonneg.mpr (le_of_lt hrs_pos)) hθ0, ?_⟩
          have hβs : β_V s = (1 - θ) • (V[j.val]'j.isLt) +
              θ • (V[(j.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)) := by
            rw [hs_eq]; exact hβV_seg j θ ⟨hθ0, le_of_lt hθ1⟩
          rw [hψ_def]
          change r_s⁻¹ • β_V s = (r_s⁻¹ * (1 - θ)) • (V[j.val]'j.isLt) +
              (r_s⁻¹ * θ) • (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
          rw [hβs, smul_add, smul_smul, smul_smul]
      · rintro ⟨hq_bdry, j, α, β, hα, hβ, hq_eq⟩
        have hq_norm1 : bdryCubeNorm q = 1 := (hBdryCube_iff 1 q).mp hq_bdry
        have hαβ_pos : 0 < α + β := by
          by_contra hle
          have hα0 : α = 0 := by linarith
          have hβ0 : β = 0 := by linarith
          rw [hα0, hβ0] at hq_eq; simp at hq_eq
          rw [hq_eq, (hNorm_eq_zero_iff 0).mpr rfl] at hq_norm1
          norm_num at hq_norm1
        let θ : ℝ := β / (α + β)
        have hθ0 : 0 ≤ θ := div_nonneg hβ (le_of_lt hαβ_pos)
        have hθ1 : θ ≤ 1 := (div_le_one hαβ_pos).mpr (by linarith)
        have h1θ : 1 - θ = α / (α + β) := by
          dsimp only [θ]; rw [sub_div' hαβ_pos.ne']; ring_nf
        let s : ℝ := (j.val : ℝ) + θ
        have hs_icc : s ∈ Set.Icc (0 : ℝ) (K_len : ℝ) := by
          have hj_le : (j.val : ℝ) + 1 ≤ (K_len : ℝ) := by exact_mod_cast j.isLt
          dsimp only [s]
          exact ⟨add_nonneg (Nat.cast_nonneg j.val) hθ0, by linarith⟩
        have hβs : β_V s = (α + β)⁻¹ • q := by
          dsimp only [s]
          rw [hβV_seg j θ ⟨hθ0, hθ1⟩, h1θ, hq_eq, smul_add, smul_smul, smul_smul]
          congr 2 <;> ring
        have hnorm_βs : bdryCubeNorm (β_V s) = (α + β)⁻¹ := by
          rw [hβs, hNorm_smul, abs_of_pos (inv_pos.mpr hαβ_pos), hq_norm1, mul_one]
        refine ⟨s, hs_icc, ?_⟩
        rw [hψ_def, hnorm_βs, hβs, inv_inv, smul_smul, mul_inv_cancel₀ hαβ_pos.ne', one_smul]

    
    let evalOct : Fin 9 → R3 → ℝ := fun r z =>
      if r.val = 0 then z 0
      else if r.val = 1 then z 1
      else if r.val = 2 then z 2
      else if r.val = 3 then z 0 - z 1
      else if r.val = 4 then z 0 + z 1
      else if r.val = 5 then z 0 - z 2
      else if r.val = 6 then z 0 + z 2
      else if r.val = 7 then z 1 - z 2
      else z 1 + z 2
    have hEvalOct_lin : ∀ (r : Fin 9) (v₀ v₁ : R3) (θ : ℝ),
        evalOct r ((1 - θ) • v₀ + θ • v₁) = (1 - θ) * evalOct r v₀ + θ * evalOct r v₁ := by
      intro r v₀ v₁ θ
      have h0 : ((1 - θ) • v₀ + θ • v₁) 0 = (1 - θ) * v₀ 0 + θ * v₁ 0 := by simp
      have h1 : ((1 - θ) • v₀ + θ • v₁) 1 = (1 - θ) * v₀ 1 + θ * v₁ 1 := by simp
      have h2 : ((1 - θ) • v₀ + θ • v₁) 2 = (1 - θ) * v₀ 2 + θ * v₁ 2 := by simp
      dsimp only [evalOct]
      split_ifs <;> linarith
    have hEvalOct_dom : ∀ (z_m z : R3) (k : Fin 3) (σ : ℝ),
        (σ = 1 ∨ σ = -1) →
        (∀ r : Fin 9,
          (evalOct r z_m ≤ 0 → evalOct r z ≤ 0) ∧
          (0 ≤ evalOct r z_m → 0 ≤ evalOct r z)) →
        (∀ j : Fin 3, |z_m j| ≤ σ * z_m k) →
        ∀ j : Fin 3, |z j| ≤ σ * z k := by
      clear V hLen hLinInd hSectorInter hCoord_le_norm hCube_iff hOpenCube_iff hBdryCube_iff
        hNorm_nonneg hNorm_eq_zero_iff hNorm_smul hConvPos K_len hK_ge3 hK_pos
        β_V hβV_seg hβV_0 hβV_K hDecompIco hNormβ_pos ψ hψ_def hψ_K hψ_bdry hψ_inj hψ_eq hψ_img
        hEvalOct_lin
      intro z_m z k σ hσ hSign hMid
      have hs0 : (z_m 0 ≤ 0 → z 0 ≤ 0) ∧ (0 ≤ z_m 0 → 0 ≤ z 0) := hSign ⟨0, by decide⟩
      have hs1 : (z_m 1 ≤ 0 → z 1 ≤ 0) ∧ (0 ≤ z_m 1 → 0 ≤ z 1) := hSign ⟨1, by decide⟩
      have hs2 : (z_m 2 ≤ 0 → z 2 ≤ 0) ∧ (0 ≤ z_m 2 → 0 ≤ z 2) := hSign ⟨2, by decide⟩
      have hs3 : (z_m 0 - z_m 1 ≤ 0 → z 0 - z 1 ≤ 0) ∧ (0 ≤ z_m 0 - z_m 1 → 0 ≤ z 0 - z 1) := hSign ⟨3, by decide⟩
      have hs4 : (z_m 0 + z_m 1 ≤ 0 → z 0 + z 1 ≤ 0) ∧ (0 ≤ z_m 0 + z_m 1 → 0 ≤ z 0 + z 1) := hSign ⟨4, by decide⟩
      have hs5 : (z_m 0 - z_m 2 ≤ 0 → z 0 - z 2 ≤ 0) ∧ (0 ≤ z_m 0 - z_m 2 → 0 ≤ z 0 - z 2) := hSign ⟨5, by decide⟩
      have hs6 : (z_m 0 + z_m 2 ≤ 0 → z 0 + z 2 ≤ 0) ∧ (0 ≤ z_m 0 + z_m 2 → 0 ≤ z 0 + z 2) := hSign ⟨6, by decide⟩
      have hs7 : (z_m 1 - z_m 2 ≤ 0 → z 1 - z 2 ≤ 0) ∧ (0 ≤ z_m 1 - z_m 2 → 0 ≤ z 1 - z 2) := hSign ⟨7, by decide⟩
      have hs8 : (z_m 1 + z_m 2 ≤ 0 → z 1 + z 2 ≤ 0) ∧ (0 ≤ z_m 1 + z_m 2 → 0 ≤ z 1 + z 2) := hSign ⟨8, by decide⟩
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk_cases with rfl | rfl | rfl <;> rcases hσ with rfl | rfl
      · have hm0 := abs_le.mp (hMid 0); have hm1 := abs_le.mp (hMid 1); have hm2 := abs_le.mp (hMid 2)
        have a0 : 0 ≤ z 0 := hs0.2 (by linarith)
        have a3 : 0 ≤ z 0 - z 1 := hs3.2 (by linarith)
        have a4 : 0 ≤ z 0 + z 1 := hs4.2 (by linarith)
        have a5 : 0 ≤ z 0 - z 2 := hs5.2 (by linarith)
        have a6 : 0 ≤ z 0 + z 2 := hs6.2 (by linarith)
        change ∀ j : Fin 3, |z j| ≤ 1 * z 0
        intro j; fin_cases j <;> [change |z 0| ≤ _; change |z 1| ≤ _; change |z 2| ≤ _] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hm0 := abs_le.mp (hMid 0); have hm1 := abs_le.mp (hMid 1); have hm2 := abs_le.mp (hMid 2)
        have a0 : z 0 ≤ 0 := hs0.1 (by linarith)
        have a3 : z 0 - z 1 ≤ 0 := hs3.1 (by linarith)
        have a4 : z 0 + z 1 ≤ 0 := hs4.1 (by linarith)
        have a5 : z 0 - z 2 ≤ 0 := hs5.1 (by linarith)
        have a6 : z 0 + z 2 ≤ 0 := hs6.1 (by linarith)
        change ∀ j : Fin 3, |z j| ≤ -1 * z 0
        intro j; fin_cases j <;> [change |z 0| ≤ _; change |z 1| ≤ _; change |z 2| ≤ _] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hm0 := abs_le.mp (hMid 0); have hm1 := abs_le.mp (hMid 1); have hm2 := abs_le.mp (hMid 2)
        have a1 : 0 ≤ z 1 := hs1.2 (by linarith)
        have a3 : z 0 - z 1 ≤ 0 := hs3.1 (by linarith)
        have a4 : 0 ≤ z 0 + z 1 := hs4.2 (by linarith)
        have a7 : 0 ≤ z 1 - z 2 := hs7.2 (by linarith)
        have a8 : 0 ≤ z 1 + z 2 := hs8.2 (by linarith)
        change ∀ j : Fin 3, |z j| ≤ 1 * z 1
        intro j; fin_cases j <;> [change |z 0| ≤ _; change |z 1| ≤ _; change |z 2| ≤ _] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hm0 := abs_le.mp (hMid 0); have hm1 := abs_le.mp (hMid 1); have hm2 := abs_le.mp (hMid 2)
        have a1 : z 1 ≤ 0 := hs1.1 (by linarith)
        have a3 : 0 ≤ z 0 - z 1 := hs3.2 (by linarith)
        have a4 : z 0 + z 1 ≤ 0 := hs4.1 (by linarith)
        have a7 : z 1 - z 2 ≤ 0 := hs7.1 (by linarith)
        have a8 : z 1 + z 2 ≤ 0 := hs8.1 (by linarith)
        change ∀ j : Fin 3, |z j| ≤ -1 * z 1
        intro j; fin_cases j <;> [change |z 0| ≤ _; change |z 1| ≤ _; change |z 2| ≤ _] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hm0 := abs_le.mp (hMid 0); have hm1 := abs_le.mp (hMid 1); have hm2 := abs_le.mp (hMid 2)
        have a2 : 0 ≤ z 2 := hs2.2 (by linarith)
        have a5 : z 0 - z 2 ≤ 0 := hs5.1 (by linarith)
        have a6 : 0 ≤ z 0 + z 2 := hs6.2 (by linarith)
        have a7 : z 1 - z 2 ≤ 0 := hs7.1 (by linarith)
        have a8 : 0 ≤ z 1 + z 2 := hs8.2 (by linarith)
        change ∀ j : Fin 3, |z j| ≤ 1 * z 2
        intro j; fin_cases j <;> [change |z 0| ≤ _; change |z 1| ≤ _; change |z 2| ≤ _] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hm0 := abs_le.mp (hMid 0); have hm1 := abs_le.mp (hMid 1); have hm2 := abs_le.mp (hMid 2)
        have a2 : z 2 ≤ 0 := hs2.1 (by linarith)
        have a5 : 0 ≤ z 0 - z 2 := hs5.2 (by linarith)
        have a6 : z 0 + z 2 ≤ 0 := hs6.1 (by linarith)
        have a7 : 0 ≤ z 1 - z 2 := hs7.2 (by linarith)
        have a8 : z 1 + z 2 ≤ 0 := hs8.1 (by linarith)
        change ∀ j : Fin 3, |z j| ≤ -1 * z 2
        intro j; fin_cases j <;> [change |z 0| ≤ _; change |z 1| ≤ _; change |z 2| ≤ _] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

    have hRootFreeSign : ∀ (v₀ v₁ θ_a θ_b : ℝ),
        0 ≤ θ_a → θ_a < θ_b → θ_b ≤ 1 →
        (v₁ ≠ v₀ → 0 < -v₀ / (v₁ - v₀) → -v₀ / (v₁ - v₀) < 1 →
          ¬ (θ_a < -v₀ / (v₁ - v₀) ∧ -v₀ / (v₁ - v₀) < θ_b)) →
        (1 - (θ_a + θ_b) / 2) * v₀ + ((θ_a + θ_b) / 2) * v₁ ≤ 0 →
        ∀ θ ∈ Set.Icc θ_a θ_b, (1 - θ) * v₀ + θ * v₁ ≤ 0 := by
      intro v₀ v₁ θ_a θ_b hθa0 hθab hθb1 hno_root hmid θ ⟨hθlo, hθhi⟩
      by_cases hveq : v₁ = v₀
      · rw [hveq] at hmid ⊢; linarith
      · let d : ℝ := v₁ - v₀
        have hd : d ≠ 0 := sub_ne_zero.mpr hveq
        let r : ℝ := -v₀ / d
        have hrd : r * d = -v₀ := div_mul_cancel₀ (-v₀) hd
        let θ_m : ℝ := (θ_a + θ_b) / 2
        let fm : ℝ := v₀ + θ_m * d
        have hmid' : fm ≤ 0 := by dsimp only [fm, θ_m, d]; linarith
        have hm_ne0 : fm ≠ 0 := by
          intro hz
          have hr_eq : -v₀ / (v₁ - v₀) = θ_m := by
            apply mul_right_cancel₀ hd
            change r * d = θ_m * d
            rw [hrd]; dsimp only [fm] at hz; linarith
          exact hno_root hveq (by rw [hr_eq]; dsimp only [θ_m]; linarith)
            (by rw [hr_eq]; dsimp only [θ_m]; linarith)
            ⟨by rw [hr_eq]; dsimp only [θ_m]; linarith,
             by rw [hr_eq]; dsimp only [θ_m]; linarith⟩
        have hm_neg : fm < 0 := lt_of_le_of_ne hmid' hm_ne0
        by_contra hpos_not
        let ft : ℝ := v₀ + θ * d
        have hft_pos : 0 < ft := by dsimp only [ft, d]; linarith
        have hrel : (ft - fm) * r = ft * θ_m - fm * θ := by
          apply mul_right_cancel₀ hd
          calc ((ft - fm) * r) * d = (ft - fm) * (r * d) := by ring
            _ = (ft - fm) * (-v₀) := by rw [hrd]
            _ = (ft * θ_m - fm * θ) * d := by dsimp only [ft, fm]; ring
        have hden_pos : 0 < ft - fm := by linarith
        have hr_gt_a : θ_a < r := by
          have : (ft - fm) * θ_a < (ft - fm) * r := by
            rw [hrel]; dsimp only [θ_m]; nlinarith [hft_pos, hm_neg, hθab, hθlo, hθhi]
          exact lt_of_mul_lt_mul_left this (le_of_lt hden_pos)
        have hr_lt_b : r < θ_b := by
          have : (ft - fm) * r < (ft - fm) * θ_b := by
            rw [hrel]; dsimp only [θ_m]; nlinarith [hft_pos, hm_neg, hθab, hθlo, hθhi]
          exact lt_of_mul_lt_mul_left this (le_of_lt hden_pos)
        exact hno_root hveq (by change 0 < r; linarith) (by change r < 1; linarith) ⟨hr_gt_a, hr_lt_b⟩

    let addRoot : ℕ → ℝ → ℝ → List ℝ := fun m v₀ v₁ =>
      if v₁ ≠ v₀ ∧ 0 < -v₀ / (v₁ - v₀) ∧ -v₀ / (v₁ - v₀) < 1 then
        [(m : ℝ) + (-v₀ / (v₁ - v₀))]
      else []
    have hAddRoot_sub : ∀ (m : ℕ), m < K_len → ∀ v₀ v₁ : ℝ, ∀ x ∈ addRoot m v₀ v₁,
        x ∈ Set.Icc (0 : ℝ) (K_len : ℝ) := by
      intro m hm v₀ v₁ x hx
      have hm_le : (m : ℝ) + 1 ≤ (K_len : ℝ) := by exact_mod_cast hm
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      dsimp only [addRoot] at hx
      split_ifs at hx with hc
      · simp only [List.mem_singleton] at hx
        rw [hx]
        exact ⟨by linarith [hc.2.1], by linarith [hc.2.2]⟩
      · simp at hx
    have hAddRoot_mem : ∀ (m : ℕ) (v₀ v₁ : ℝ),
        v₁ ≠ v₀ → 0 < -v₀ / (v₁ - v₀) → -v₀ / (v₁ - v₀) < 1 →
        (m : ℝ) + (-v₀ / (v₁ - v₀)) ∈ addRoot m v₀ v₁ := by
      intro m v₀ v₁ hne h0 h1
      dsimp only [addRoot]
      split_ifs with hc
      · exact List.mem_singleton.mpr rfl
      · exact False.elim (hc ⟨hne, h0, h1⟩)

    let rawPts : List ℝ :=
      ((List.range (K_len + 1)).map (fun k : ℕ => (k : ℝ))) ++
      (List.finRange K_len).flatMap (fun m =>
        let w0 := V[m.val]'m.isLt
        let w1 := V[(m.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)
        (List.finRange 9).flatMap (fun r =>
          addRoot m.val (evalOct r w0) (evalOct r w1)))
    let S : Finset ℝ := rawPts.toFinset

    have hS_int : ∀ (k : ℕ), k ≤ K_len → (k : ℝ) ∈ S := by
      intro k hk
      rw [List.mem_toFinset]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
    have hS_bounds : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) (K_len : ℝ) := by
      intro x hx
      rw [List.mem_toFinset] at hx
      rcases List.mem_append.mp hx with hint | hroots
      · rcases List.mem_map.mp hint with ⟨k, hk, rfl⟩
        have hk_le : k ≤ K_len := by have := List.mem_range.mp hk; omega
        exact ⟨Nat.cast_nonneg k, by exact_mod_cast hk_le⟩
      · rcases List.mem_flatMap.mp hroots with ⟨m, _, hm_mem⟩
        rcases List.mem_flatMap.mp hm_mem with ⟨r, _, hr_root⟩
        exact hAddRoot_sub m.val m.isLt _ _ x hr_root
    have hS_oct : ∀ (m : Fin K_len) (r : Fin 9),
        let v₀ := evalOct r (V[m.val]'m.isLt)
        let v₁ := evalOct r (V[(m.val + 1) % K_len]'(Nat.mod_lt _ hK_pos))
        v₁ ≠ v₀ → 0 < -v₀ / (v₁ - v₀) → -v₀ / (v₁ - v₀) < 1 →
        (m.val : ℝ) + (-v₀ / (v₁ - v₀)) ∈ S := by
      intro m r v₀ v₁ hne h0 h1
      rw [List.mem_toFinset]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, List.mem_finRange m, ?_⟩)
      exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r, hAddRoot_mem m.val v₀ v₁ hne h0 h1⟩

    
    obtain ⟨ts, N, hts_len4, hN_ge3, hts_len_N, hts_lt, hts_le_idx, hts_bounds,
        hts_0_eq, hts_N_eq, hts_1_le, hts_N1_ge2, hts_no_between⟩ :
        ∃ (ts : List ℝ) (N : ℕ),
          4 ≤ ts.length ∧
          3 ≤ N ∧
          ts.length = N + 1 ∧
          (∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length), i < j → ts[i]'hi < ts[j]'hj) ∧
          (∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length), i ≤ j → ts[i]'hi ≤ ts[j]'hj) ∧
          (∀ (k : ℕ) (hk : k < ts.length), ts[k]'hk ∈ Set.Icc (0 : ℝ) (K_len : ℝ)) ∧
          (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
          (∀ hN : N < ts.length, ts[N]'hN = (K_len : ℝ)) ∧
          (∀ h1 : 1 < ts.length, ts[1]'h1 ≤ 1) ∧
          (∀ hN1 : N - 1 < ts.length, 2 ≤ ts[N - 1]'hN1) ∧
          (∀ (i : ℕ) (hi1 : i + 1 < ts.length) (x : ℝ),
            x ∈ S → ¬ (ts[i]'(Nat.lt_of_succ_lt hi1) < x ∧ x < ts[i + 1]'hi1)) := by
      let ts : List ℝ := S.sort (· ≤ ·)
      have hts_mem : ∀ x : ℝ, x ∈ ts ↔ x ∈ S := fun x => Finset.mem_sort (· ≤ ·)
      have hts_le : List.Pairwise (· ≤ ·) ts := Finset.pairwise_sort S (· ≤ ·)
      have hts_ne : List.Pairwise (· ≠ ·) ts :=
        List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≤ ·))
      have hts_lt : ∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length),
          i < j → ts[i]'hi < ts[j]'hj :=
        fun i j hi hj hij =>
          lt_of_le_of_ne ((List.pairwise_iff_getElem.mp hts_le) i j hi hj hij)
            ((List.pairwise_iff_getElem.mp hts_ne) i j hi hj hij)
      have hts_le_idx : ∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length),
          i ≤ j → ts[i]'hi ≤ ts[j]'hj := by
        intro i j hi hj hij
        rcases lt_or_eq_of_le hij with hlt | rfl
        · exact le_of_lt (hts_lt i j hi hj hlt)
        · exact le_rfl
      have hts_bounds : ∀ (k : ℕ) (hk : k < ts.length), ts[k]'hk ∈ Set.Icc (0 : ℝ) (K_len : ℝ) :=
        fun k hk => hS_bounds _ ((hts_mem _).mp (List.getElem_mem hk))
      obtain ⟨idx0, hidx0_lt, hidx0_eq⟩ :=
        List.mem_iff_getElem.mp ((hts_mem 0).mpr (by simpa using hS_int 0 (by omega)))
      obtain ⟨idx1, hidx1_lt, hidx1_eq⟩ :=
        List.mem_iff_getElem.mp ((hts_mem 1).mpr (by simpa using hS_int 1 (by omega)))
      obtain ⟨idx2, hidx2_lt, hidx2_eq⟩ :=
        List.mem_iff_getElem.mp ((hts_mem 2).mpr (by simpa using hS_int 2 (by omega)))
      obtain ⟨idxK, hidxK_lt, hidxK_eq⟩ :=
        List.mem_iff_getElem.mp ((hts_mem (K_len : ℝ)).mpr (hS_int K_len le_rfl))
      have hK_ge3_r : (3 : ℝ) ≤ (K_len : ℝ) := by exact_mod_cast hK_ge3
      have h01 : idx0 < idx1 := by
        by_contra h; have := hts_le_idx idx1 idx0 hidx1_lt hidx0_lt (by omega); linarith
      have h12 : idx1 < idx2 := by
        by_contra h; have := hts_le_idx idx2 idx1 hidx2_lt hidx1_lt (by omega); linarith
      have h2K : idx2 < idxK := by
        by_contra h; have := hts_le_idx idxK idx2 hidxK_lt hidx2_lt (by omega); linarith
      have hts_len4 : 4 ≤ ts.length := by omega
      let N : ℕ := ts.length - 1
      have hN_ge3 : 3 ≤ N := by dsimp only [N]; omega
      have hts_len_N : ts.length = N + 1 := by dsimp only [N]; omega
      have h0_eq : ∀ h0 : 0 < ts.length, ts[0]'h0 = 0 := by
        intro h0
        linarith [(hts_bounds 0 h0).1, hts_le_idx 0 idx0 h0 hidx0_lt (by omega)]
      have hN_eq : ∀ hN : N < ts.length, ts[N]'hN = (K_len : ℝ) := by
        intro hN
        linarith [(hts_bounds N hN).2, hts_le_idx idxK N hidxK_lt hN (by omega)]
      have h1_le : ∀ h1 : 1 < ts.length, ts[1]'h1 ≤ 1 := by
        intro h1
        have hp1 : 1 ≤ idx1 := by
          by_contra h; have hz : idx1 = 0 := by omega
          subst hz; linarith [h0_eq hidx1_lt, hidx1_eq]
        linarith [hts_le_idx 1 idx1 h1 hidx1_lt hp1, hidx1_eq]
      have hN1_ge2 : ∀ hN1 : N - 1 < ts.length, 2 ≤ ts[N - 1]'hN1 := by
        intro hN1
        have hp2 : idx2 ≤ N - 1 := by
          by_contra h; have heq : idx2 = N := by omega
          subst heq; linarith [hN_eq hidx2_lt, hidx2_eq]
        linarith [hts_le_idx idx2 (N - 1) hidx2_lt hN1 hp2, hidx2_eq]
      have hts_no_between : ∀ (i : ℕ) (hi1 : i + 1 < ts.length) (x : ℝ),
          x ∈ S → ¬ (ts[i]'(Nat.lt_of_succ_lt hi1) < x ∧ x < ts[i + 1]'hi1) := by
        intro i hi1 x hxS ⟨hlo, hhi⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp ((hts_mem x).mpr hxS)
        rcases lt_trichotomy p i with hpi | rfl | hip
        · linarith [hts_lt p i hp (Nat.lt_of_succ_lt hi1) hpi]
        · linarith
        · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hip) with hp1 | hp1
          · linarith [hts_lt (i + 1) p hi1 hp hp1]
          · subst hp1; linarith
      exact ⟨ts, N, hts_len4, hN_ge3, hts_len_N, hts_lt, hts_le_idx, hts_bounds,
        h0_eq, hN_eq, h1_le, hN1_ge2, hts_no_between⟩

    
    obtain ⟨L_verts, hL_len, hL_get, hL_next⟩ :
        ∃ (L_verts : List R3) (_hL_len : L_verts.length = N),
          (∀ i : Fin N, L_verts[i.val]'(by omega) = ψ (ts[i.val]'(by omega))) ∧
          (∀ i : Fin N,
            L_verts[(i.val + 1) % L_verts.length]'(Nat.mod_lt _ (by omega)) =
              ψ (ts[i.val + 1]'(by omega))) := by
      let L_v : List R3 := List.ofFn (fun i : Fin N => ψ (ts[i.val]'(by omega)))
      have hlen : L_v.length = N := List.length_ofFn
      have hget : ∀ i : Fin N, L_v[i.val]'(by rw [hlen]; exact i.isLt) = ψ (ts[i.val]'(by omega)) := by
        intro i; simp [L_v]
      refine ⟨L_v, hlen, hget, ?_⟩
      intro i
      by_cases hlast : i.val + 1 < N
      · have hmod : (i.val + 1) % L_v.length = i.val + 1 := by
          rw [hlen]; exact Nat.mod_eq_of_lt hlast
        have hg := hget ⟨i.val + 1, hlast⟩
        simpa only [hmod] using hg
      · have heqN : i.val + 1 = N := by omega
        have hmod : (i.val + 1) % L_v.length = 0 := by rw [hlen, heqN, Nat.mod_self]
        have hg0 := hget ⟨0, by omega⟩
        simp only [hmod]
        rw [hg0]
        simp only [heqN, hts_0_eq (by omega), hts_N_eq (by omega), hψ_K]

    have hSeg_prop : ∀ i : Fin N,
        let a_i := ts[i.val]'(by omega)
        let b_i := ts[i.val + 1]'(by omega)
        let u_lo := L_verts[i.val]'(by rw [hL_len]; exact i.isLt)
        let u_hi := L_verts[(i.val + 1) % L_verts.length]'(Nat.mod_lt _ (by rw [hL_len]; omega))
        segment ℝ u_lo u_hi = ψ '' Set.Icc a_i b_i ∧
        ∃ (k : Fin 3) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
          ∀ q ∈ segment ℝ u_lo u_hi, q ∈ closedCube3 1 ∧ q k = σ := by
      intro i
      have hi1 : i.val + 1 < ts.length := by omega
      let a_i : ℝ := ts[i.val]'(by omega)
      let b_i : ℝ := ts[i.val + 1]'hi1
      have hab_lt : a_i < b_i := hts_lt i.val (i.val + 1) (by omega) hi1 (by omega)
      have ha_0 : 0 ≤ a_i := (hts_bounds i.val (by omega)).1
      have hb_K : b_i ≤ (K_len : ℝ) := (hts_bounds (i.val + 1) hi1).2
      have ha_ltK : a_i < (K_len : ℝ) := lt_of_lt_of_le hab_lt hb_K
      obtain ⟨m, θ_a0, ⟨hθa_0, hθa_lt1⟩, hai_decomp⟩ := hDecompIco a_i ⟨ha_0, ha_ltK⟩
      have hma : (m.val : ℝ) ≤ a_i := by linarith
      have ham1 : a_i < (m.val : ℝ) + 1 := by linarith
      have hbm : b_i ≤ (m.val : ℝ) + 1 := by
        by_contra hb_gt
        have hm1_S : ((m.val + 1 : ℕ) : ℝ) ∈ S := hS_int (m.val + 1) (by omega)
        have hm1_eq : ((m.val + 1 : ℕ) : ℝ) = (m.val : ℝ) + 1 := by push_cast; ring
        exact hts_no_between i.val hi1 ((m.val + 1 : ℕ) : ℝ) hm1_S
          ⟨by rw [hm1_eq]; exact ham1, by rw [hm1_eq]; linarith⟩
      let θ_a : ℝ := a_i - (m.val : ℝ)
      let θ_b : ℝ := b_i - (m.val : ℝ)
      have hθa0 : 0 ≤ θ_a := by dsimp only [θ_a]; linarith
      have hθab : θ_a < θ_b := by dsimp only [θ_a, θ_b]; linarith
      have hθb1 : θ_b ≤ 1 := by dsimp only [θ_b]; linarith
      let s_mid : ℝ := (a_i + b_i) / 2
      let θ_mid : ℝ := (θ_a + θ_b) / 2
      have hsmid_eq : s_mid = (m.val : ℝ) + θ_mid := by dsimp only [s_mid, θ_mid, θ_a, θ_b]; ring
      let w_m0 : R3 := V[m.val]'m.isLt
      let w_m1 : R3 := V[(m.val + 1) % K_len]'(Nat.mod_lt _ hK_pos)
      have hβ_lin_θ : ∀ θ ∈ Set.Icc θ_a θ_b,
          β_V ((m.val : ℝ) + θ) = (1 - θ) • w_m0 + θ • w_m1 :=
        fun θ hθ => hβV_seg m θ ⟨le_trans hθa0 hθ.1, le_trans hθ.2 hθb1⟩

      let z_mid : R3 := β_V s_mid
      have hex_dom_mid : ∃ (k : Fin 3) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
          ∀ j : Fin 3, |z_mid j| ≤ σ * z_mid k := by
        have hmax_achieve : ∃ k : Fin 3, bdryCubeNorm z_mid = |z_mid k| := by
          dsimp only [bdryCubeNorm]
          rcases max_choice (max (|z_mid 0|) (|z_mid 1|)) (|z_mid 2|) with h01 | h2
          · rw [h01]
            rcases max_choice (|z_mid 0|) (|z_mid 1|) with h0 | h1
            · exact ⟨0, h0⟩
            · exact ⟨1, h1⟩
          · exact ⟨2, h2⟩
        obtain ⟨k, hk⟩ := hmax_achieve
        by_cases hzk : 0 ≤ z_mid k
        · refine ⟨k, 1, Or.inl rfl, fun j => ?_⟩
          rw [one_mul, ← abs_of_nonneg hzk, ← hk]; exact hCoord_le_norm z_mid j
        · refine ⟨k, -1, Or.inr rfl, fun j => ?_⟩
          rw [neg_one_mul, ← abs_of_neg (lt_of_not_ge hzk), ← hk]; exact hCoord_le_norm z_mid j
      obtain ⟨k_i, σ_i, hσ_i, hDom_mid⟩ := hex_dom_mid

      have hOct_sign : ∀ θ ∈ Set.Icc θ_a θ_b, ∀ r : Fin 9,
          (evalOct r z_mid ≤ 0 → evalOct r (β_V ((m.val : ℝ) + θ)) ≤ 0) ∧
          (0 ≤ evalOct r z_mid → 0 ≤ evalOct r (β_V ((m.val : ℝ) + θ))) := by
        intro θ hθ r
        let v₀ : ℝ := evalOct r w_m0
        let v₁ : ℝ := evalOct r w_m1
        have hmid_mem : θ_mid ∈ Set.Icc θ_a θ_b := by dsimp only [θ_mid]; exact ⟨by linarith, by linarith⟩
        have h_ev_mid : evalOct r z_mid = (1 - θ_mid) * v₀ + θ_mid * v₁ := by
          dsimp only [z_mid]; rw [hsmid_eq, hβ_lin_θ θ_mid hmid_mem, hEvalOct_lin]
        have h_ev_θ : evalOct r (β_V ((m.val : ℝ) + θ)) = (1 - θ) * v₀ + θ * v₁ := by
          rw [hβ_lin_θ θ hθ, hEvalOct_lin]
        have hno_r : v₁ ≠ v₀ → 0 < -v₀ / (v₁ - v₀) → -v₀ / (v₁ - v₀) < 1 →
            ¬ (θ_a < -v₀ / (v₁ - v₀) ∧ -v₀ / (v₁ - v₀) < θ_b) := by
          intro hne h0 h1 ⟨hlo, hhi⟩
          have hmemS := hS_oct m r hne h0 h1
          exact hts_no_between i.val hi1 ((m.val : ℝ) + (-v₀ / (v₁ - v₀))) hmemS
            ⟨by dsimp only [θ_a] at hlo; linarith, by dsimp only [θ_b] at hhi; linarith⟩
        refine ⟨?_, ?_⟩
        · intro hm_le
          rw [h_ev_θ]
          rw [h_ev_mid] at hm_le
          exact hRootFreeSign v₀ v₁ θ_a θ_b hθa0 hθab hθb1 hno_r hm_le θ hθ
        · intro hm_ge
          have hno_neg : (-v₁) ≠ (-v₀) → 0 < -(-v₀) / ((-v₁) - (-v₀)) → -(-v₀) / ((-v₁) - (-v₀)) < 1 →
              ¬ (θ_a < -(-v₀) / ((-v₁) - (-v₀)) ∧ -(-v₀) / ((-v₁) - (-v₀)) < θ_b) := by
            have hdiv_eq : -(-v₀) / ((-v₁) - (-v₀)) = -v₀ / (v₁ - v₀) := by
              rw [neg_neg, show (-v₁) - (-v₀) = -(v₁ - v₀) by ring, div_neg, neg_div]
            rw [hdiv_eq]
            intro hne' h0 h1
            exact hno_r (fun h => hne' (neg_inj.mpr h)) h0 h1
          have hm_neg_le : (1 - θ_mid) * (-v₀) + θ_mid * (-v₁) ≤ 0 := by linarith [h_ev_mid]
          have hres := hRootFreeSign (-v₀) (-v₁) θ_a θ_b hθa0 hθab hθb1 hno_neg hm_neg_le θ hθ
          linarith [h_ev_θ]

      have hDom_all : ∀ θ ∈ Set.Icc θ_a θ_b,
          bdryCubeNorm (β_V ((m.val : ℝ) + θ)) = σ_i * (β_V ((m.val : ℝ) + θ)) k_i := by
        intro θ hθ
        let z := β_V ((m.val : ℝ) + θ)
        have hdom_j : ∀ j : Fin 3, |z j| ≤ σ_i * z k_i :=
          hEvalOct_dom z_mid z k_i σ_i hσ_i (hOct_sign θ hθ) hDom_mid
        have hle1 : bdryCubeNorm z ≤ σ_i * z k_i :=
          max_le (max_le (hdom_j 0) (hdom_j 1)) (hdom_j 2)
        have hle2 : σ_i * z k_i ≤ bdryCubeNorm z := by
          have habs : σ_i * z k_i ≤ |z k_i| := by
            rcases hσ_i with rfl | rfl
            · rw [one_mul]; exact le_abs_self _
            · rw [neg_one_mul]; exact neg_le_abs _
          exact le_trans habs (hCoord_le_norm z k_i)
        exact le_antisymm hle1 hle2

      let v_a : R3 := β_V a_i
      let v_b : R3 := β_V b_i
      have hai_eq : a_i = (m.val : ℝ) + θ_a := by dsimp only [θ_a]; ring
      have hbi_eq : b_i = (m.val : ℝ) + θ_b := by dsimp only [θ_b]; ring
      have hva_lin : v_a = (1 - θ_a) • w_m0 + θ_a • w_m1 := by
        dsimp only [v_a]; rw [hai_eq]; exact hβ_lin_θ θ_a ⟨le_rfl, le_of_lt hθab⟩
      have hvb_lin : v_b = (1 - θ_b) • w_m0 + θ_b • w_m1 := by
        dsimp only [v_b]; rw [hbi_eq]; exact hβ_lin_θ θ_b ⟨le_of_lt hθab, le_rfl⟩
      have hβ_tau : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          β_V ((1 - τ) * a_i + τ * b_i) = (1 - τ) • v_a + τ • v_b := by
        intro τ ⟨hτ0, hτ1⟩
        let θ_τ : ℝ := (1 - τ) * θ_a + τ * θ_b
        have hθτ_mem : θ_τ ∈ Set.Icc θ_a θ_b := ⟨by dsimp only [θ_τ]; nlinarith, by dsimp only [θ_τ]; nlinarith⟩
        have hs_eq : (1 - τ) * a_i + τ * b_i = (m.val : ℝ) + θ_τ := by
          dsimp only [θ_τ, θ_a, θ_b]; ring
        rw [hs_eq, hβ_lin_θ θ_τ hθτ_mem, hva_lin, hvb_lin]
        ext j; dsimp only [θ_τ]; simp; ring
      let r_a : ℝ := bdryCubeNorm v_a
      let r_b : ℝ := bdryCubeNorm v_b
      have hra_pos : 0 < r_a := hNormβ_pos a_i ⟨ha_0, le_of_lt ha_ltK⟩
      have hrb_pos : 0 < r_b := hNormβ_pos b_i ⟨by linarith, hb_K⟩
      have hra_dom : r_a = σ_i * v_a k_i := by
        dsimp only [r_a, v_a]; rw [hai_eq]; exact hDom_all θ_a ⟨le_rfl, le_of_lt hθab⟩
      have hrb_dom : r_b = σ_i * v_b k_i := by
        dsimp only [r_b, v_b]; rw [hbi_eq]; exact hDom_all θ_b ⟨le_of_lt hθab, le_rfl⟩
      have hNorm_tau : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          bdryCubeNorm (β_V ((1 - τ) * a_i + τ * b_i)) = (1 - τ) * r_a + τ * r_b := by
        intro τ ⟨hτ0, hτ1⟩
        let θ_τ : ℝ := (1 - τ) * θ_a + τ * θ_b
        have hθτ_mem : θ_τ ∈ Set.Icc θ_a θ_b := ⟨by dsimp only [θ_τ]; nlinarith, by dsimp only [θ_τ]; nlinarith⟩
        have hs_eq : (1 - τ) * a_i + τ * b_i = (m.val : ℝ) + θ_τ := by dsimp only [θ_τ, θ_a, θ_b]; ring
        have hdom := hDom_all θ_τ hθτ_mem
        rw [← hs_eq, hβ_tau τ ⟨hτ0, hτ1⟩] at hdom
        rw [hβ_tau τ ⟨hτ0, hτ1⟩, hdom]
        change σ_i * (((1 - τ) • v_a + τ • v_b) k_i) = (1 - τ) * r_a + τ * r_b
        rw [hra_dom, hrb_dom]; simp; ring
      have hψ_tau : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          let D := (1 - τ) * r_a + τ * r_b
          let μ := (τ * r_b) / D
          ψ ((1 - τ) * a_i + τ * b_i) = (1 - μ) • ψ a_i + μ • ψ b_i := by
        intro τ hτ D μ
        have hD_pos : 0 < D := hConvPos hτ.1 hτ.2 hra_pos hrb_pos
        have hva_ψ : v_a = r_a • ψ a_i := by
          rw [hψ_def]; dsimp only [v_a, r_a]; rw [smul_smul, mul_inv_cancel₀ hra_pos.ne', one_smul]
        have hvb_ψ : v_b = r_b • ψ b_i := by
          rw [hψ_def]; dsimp only [v_b, r_b]; rw [smul_smul, mul_inv_cancel₀ hrb_pos.ne', one_smul]
        have h1μ : 1 - μ = ((1 - τ) * r_a) / D := by
          refine (eq_div_iff hD_pos.ne').mpr ?_
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hD_pos.ne']
          dsimp only [D]; ring
        rw [hψ_def ((1 - τ) * a_i + τ * b_i), hNorm_tau τ hτ, hβ_tau τ hτ, hva_ψ, hvb_ψ, h1μ]
        change D⁻¹ • ((1 - τ) • (r_a • ψ a_i) + τ • (r_b • ψ b_i)) =
          (((1 - τ) * r_a) / D) • ψ a_i + ((τ * r_b) / D) • ψ b_i
        ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring
      have hSeg_eq : segment ℝ (ψ a_i) (ψ b_i) = ψ '' Set.Icc a_i b_i := by
        rw [segment_eq_image]
        ext q
        constructor
        · rintro ⟨μ, ⟨hμ0, hμ1⟩, rfl⟩
          let D' : ℝ := (1 - μ) * r_b + μ * r_a
          have hD'_pos : 0 < D' := hConvPos hμ0 hμ1 hrb_pos hra_pos
          let τ : ℝ := (μ * r_a) / D'
          have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨div_nonneg (mul_nonneg hμ0 (le_of_lt hra_pos)) (le_of_lt hD'_pos), ?_⟩
            rw [div_le_one hD'_pos]; dsimp only [D']; nlinarith [hμ0, hμ1, hrb_pos]
          let s_τ : ℝ := (1 - τ) * a_i + τ * b_i
          have hsτ_mem : s_τ ∈ Set.Icc a_i b_i :=
            ⟨by dsimp only [s_τ]; nlinarith [hτ_mem.1, hτ_mem.2, hab_lt],
             by dsimp only [s_τ]; nlinarith [hτ_mem.1, hτ_mem.2, hab_lt]⟩
          refine ⟨s_τ, hsτ_mem, ?_⟩
          have hψ_eq_μ := hψ_tau τ hτ_mem
          have hμ_inv : (τ * r_b) / ((1 - τ) * r_a + τ * r_b) = μ := by
            have hDτ_pos : 0 < (1 - τ) * r_a + τ * r_b := hConvPos hτ_mem.1 hτ_mem.2 hra_pos hrb_pos
            refine (div_eq_iff hDτ_pos.ne').mpr ?_
            apply mul_right_cancel₀ hD'_pos.ne'
            have hτD' : τ * D' = μ * r_a := div_mul_cancel₀ (μ * r_a) hD'_pos.ne'
            calc (τ * r_b) * D' = (τ * D') * r_b := by ring
              _ = (μ * r_a) * r_b := by rw [hτD']
              _ = μ * ((D' - μ * r_a) * r_a + (μ * r_a) * r_b) := by dsimp only [D']; ring
              _ = μ * ((D' - τ * D') * r_a + (τ * D') * r_b) := by rw [hτD']
              _ = (μ * ((1 - τ) * r_a + τ * r_b)) * D' := by ring
          dsimp only [s_τ]; rw [hψ_eq_μ, hμ_inv]
        · rintro ⟨s, ⟨hsa, hsb⟩, rfl⟩
          let τ : ℝ := (s - a_i) / (b_i - a_i)
          have hba_pos : 0 < b_i - a_i := sub_pos.mpr hab_lt
          have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) (le_of_lt hba_pos), (div_le_one hba_pos).mpr (by linarith)⟩
          have hs_eq : (1 - τ) * a_i + τ * b_i = s := by
            apply mul_right_cancel₀ hba_pos.ne'
            have hτba : τ * (b_i - a_i) = s - a_i := div_mul_cancel₀ (s - a_i) hba_pos.ne'
            calc ((1 - τ) * a_i + τ * b_i) * (b_i - a_i)
                = a_i * (b_i - a_i) + (τ * (b_i - a_i)) * (b_i - a_i) := by ring
              _ = a_i * (b_i - a_i) + (s - a_i) * (b_i - a_i) := by rw [hτba]
              _ = s * (b_i - a_i) := by ring
          let D : ℝ := (1 - τ) * r_a + τ * r_b
          have hD_pos : 0 < D := hConvPos hτ_mem.1 hτ_mem.2 hra_pos hrb_pos
          let μ : ℝ := (τ * r_b) / D
          have hμ_mem : μ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (mul_nonneg hτ_mem.1 (le_of_lt hrb_pos)) (le_of_lt hD_pos),
             (div_le_one hD_pos).mpr (by dsimp only [D]; nlinarith [hτ_mem.2, hra_pos])⟩
          refine ⟨μ, hμ_mem, ?_⟩
          rw [← hs_eq, hψ_tau τ hτ_mem]

      change segment ℝ (L_verts[i.val]'(by omega))
          (L_verts[(i.val + 1) % L_verts.length]'(Nat.mod_lt _ (by omega))) =
            ψ '' Set.Icc a_i b_i ∧ _
      rw [hL_get i, hL_next i]
      refine ⟨hSeg_eq, k_i, σ_i, hσ_i, ?_⟩
      intro q hq
      rw [hSeg_eq] at hq
      rcases hq with ⟨s, ⟨hsa, hsb⟩, rfl⟩
      have hs_icc : s ∈ Set.Icc (0 : ℝ) (K_len : ℝ) := ⟨le_trans ha_0 hsa, le_trans hsb hb_K⟩
      have hFs_pos : 0 < bdryCubeNorm (β_V s) := hNormβ_pos s hs_icc
      refine ⟨?_, ?_⟩
      · rw [hCube_iff, hψ_def, hNorm_smul, abs_of_pos (inv_pos.mpr hFs_pos), inv_mul_cancel₀ hFs_pos.ne']
      · let θ_s : ℝ := s - (m.val : ℝ)
        have hθs_mem : θ_s ∈ Set.Icc θ_a θ_b := ⟨by dsimp only [θ_s, θ_a]; linarith, by dsimp only [θ_s, θ_b]; linarith⟩
        have hs_m : s = (m.val : ℝ) + θ_s := by dsimp only [θ_s]; ring
        have hdom_s := hDom_all θ_s hθs_mem
        rw [← hs_m] at hdom_s
        have hσ_sq : σ_i * σ_i = 1 := by rcases hσ_i with rfl | rfl <;> norm_num
        rw [hψ_def]
        change (bdryCubeNorm (β_V s))⁻¹ * (β_V s) k_i = σ_i
        have hfk : (β_V s) k_i = σ_i * bdryCubeNorm (β_V s) := by
          rw [hdom_s]
          calc (β_V s) k_i = (σ_i * σ_i) * (β_V s) k_i := by rw [hσ_sq, one_mul]
            _ = σ_i * (σ_i * (β_V s) k_i) := by ring
        rw [hfk]
        calc (bdryCubeNorm (β_V s))⁻¹ * (σ_i * bdryCubeNorm (β_V s))
            = σ_i * ((bdryCubeNorm (β_V s))⁻¹ * bdryCubeNorm (β_V s)) := by ring
          _ = σ_i := by rw [inv_mul_cancel₀ hFs_pos.ne', mul_one]

    
    clear β_V hβV_seg hβV_0 hβV_K hDecompIco hNormβ_pos hψ_def hψ_bdry hψ_inj
      evalOct hEvalOct_lin hEvalOct_dom hRootFreeSign addRoot hAddRoot_sub hAddRoot_mem
      rawPts S hS_int hS_bounds hS_oct hts_no_between
    have hSubIcc : ∀ i : Fin N,
        Set.Icc (ts[i.val]'(by omega)) (ts[i.val + 1]'(by omega)) ⊆ Set.Icc (0 : ℝ) (K_len : ℝ) := by
      intro i s ⟨hsa, hsb⟩
      exact ⟨le_trans (hts_bounds i.val (by omega)).1 hsa,
        le_trans hsb (hts_bounds (i.val + 1) (by omega)).2⟩
    subst N
    refine ⟨L_verts, ⟨hN_ge3, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      change L_verts[i.val]'i.isLt ≠
        L_verts[(i.val + 1) % L_verts.length]'(Nat.mod_lt _ (by omega))
      rw [hL_get i, hL_next i]
      intro hEq
      have ha_mem := hSubIcc i ⟨le_rfl, le_of_lt (hts_lt i.val (i.val + 1) (by omega) (by omega) (by omega))⟩
      have hb_mem := hSubIcc i ⟨le_of_lt (hts_lt i.val (i.val + 1) (by omega) (by omega) (by omega)), le_rfl⟩
      rcases (hψ_eq _ ha_mem _ hb_mem).mp hEq with heq | ⟨ha0, hbK⟩ | ⟨haK, _⟩
      · linarith [hts_lt i.val (i.val + 1) (by omega) (by omega) (by omega)]
      · have hi0 : i.val = 0 := by
          by_contra hne0
          have := hts_lt 0 i.val (by omega) (by omega) (by omega)
          linarith [hts_0_eq (by omega)]
        have hb_eq1 : ts[i.val + 1]'(by omega) = ts[1]'(by omega) := by simp [hi0]
        have hK_ge3_r : (3 : ℝ) ≤ (K_len : ℝ) := by exact_mod_cast hK_ge3
        linarith [hts_1_le (by omega)]
      · linarith [hb_mem.2, hts_lt i.val (i.val + 1) (by omega) (by omega) (by omega)]
    · intro i
      let j' : Fin L_verts.length := ⟨(i.val + 1) % L_verts.length, Nat.mod_lt _ (by omega)⟩
      have hj1_val : (i.val + 2) % L_verts.length = (j'.val + 1) % L_verts.length := by
        dsimp only [j']
        change ((i.val + 1) + 1) % L_verts.length = ((i.val + 1) % L_verts.length + 1) % L_verts.length
        rw [Nat.add_mod (i.val + 1) 1, Nat.add_mod ((i.val + 1) % L_verts.length) 1, Nat.mod_mod]
      intro q ⟨hq1, hq2⟩
      have hseg1 := (hSeg_prop i).1
      have hseg2 := (hSeg_prop j').1
      have hq1' : q ∈ ψ '' Set.Icc (ts[i.val]'(by omega)) (ts[i.val + 1]'(by omega)) := by
        rwa [← hseg1]
      have hq2' : q ∈ ψ '' Set.Icc (ts[j'.val]'(by omega)) (ts[j'.val + 1]'(by omega)) := by
        rw [← hseg2]
        have heq_s :
            segment ℝ (L_verts[(i.val + 1) % L_verts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
              (L_verts[(i.val + 2) % L_verts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (L_verts[j'.val]'j'.isLt)
              (L_verts[(j'.val + 1) % L_verts.length]'(Nat.mod_lt _ (by omega))) := by
          simp only [hj1_val]; rfl
        rwa [← heq_s]
      rcases hq1' with ⟨s, hs, rfl⟩
      rcases hq2' with ⟨t, ht, hts_ψ⟩
      rw [Set.mem_singleton_iff]
      have htarget : L_verts[(i.val + 1) % L_verts.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          ψ (ts[j'.val]'(by omega)) := hL_get j'
      rw [htarget]
      by_cases hlast : i.val + 1 < L_verts.length
      · have hj_eq : j'.val = i.val + 1 := Nat.mod_eq_of_lt hlast
        rcases (hψ_eq t (hSubIcc j' ht) s (hSubIcc i hs)).mp hts_ψ with rfl | ⟨ht0, _⟩ | ⟨htK, hs0⟩
        · have hts_eq : ts[j'.val]'(by omega) = ts[i.val + 1]'(by omega) := by simp only [hj_eq]
          exact congrArg ψ (by linarith [hs.2, ht.1, hts_eq])
        · exfalso
          have : ts[1]'(by omega) ≤ ts[j'.val]'(by omega) := hts_le_idx 1 j'.val (by omega) (by omega) (by omega)
          linarith [hts_lt 0 1 (by omega) (by omega) (by omega), hts_0_eq (by omega), ht.1]
        · exfalso
          have h1 : i.val = 0 := by
            by_contra hne0
            linarith [hts_lt 0 i.val (by omega) (by omega) (by omega), hts_0_eq (by omega), hs.1]
          have h2 : j'.val + 1 = L_verts.length := by
            by_contra hneN
            linarith [hts_lt (j'.val + 1) L_verts.length (by omega) (by omega) (by omega), hts_N_eq (by omega), ht.2]
          omega
      · have hi_last : i.val = L_verts.length - 1 := by omega
        have hj0 : j'.val = 0 := by
          dsimp only [j']
          rw [show i.val + 1 = L_verts.length by omega, Nat.mod_self]
        have hs_ge2 : 2 ≤ s := by
          have : ts[L_verts.length - 1]'(by omega) ≤ s := by simpa only [hi_last] using hs.1
          linarith [hts_N1_ge2 (by omega)]
        have ht_le1 : t ≤ 1 := by
          have : t ≤ ts[1]'(by omega) := by simpa only [hj0] using ht.2
          linarith [hts_1_le (by omega)]
        have hK_ge3_r : (3 : ℝ) ≤ (K_len : ℝ) := by exact_mod_cast hK_ge3
        rcases (hψ_eq t (hSubIcc j' ht) s (hSubIcc i hs)).mp hts_ψ with rfl | ⟨ht0, hsK⟩ | ⟨htK, _⟩
        · linarith
        · simp only [hj0, hts_0_eq (by omega)]; rw [hsK, hψ_K]
        · linarith
    · intro i j hij hij1 hji1
      rw [Set.disjoint_left]
      intro q hq1 hq2
      rw [(hSeg_prop i).1] at hq1
      rw [(hSeg_prop j).1] at hq2
      rcases hq1 with ⟨s, hs, rfl⟩
      rcases hq2 with ⟨t, ht, hts_ψ⟩
      rcases (hψ_eq t (hSubIcc j ht) s (hSubIcc i hs)).mp hts_ψ with rfl | ⟨ht0, hsK⟩ | ⟨htK, hs0⟩
      · rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hij_lt : i.val + 1 < j.val := by
            have hmod : (i.val + 1) % L_verts.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod] at hij1; omega
          linarith [hts_lt (i.val + 1) j.val (by omega) (by omega) hij_lt, hs.2, ht.1]
        · have hji_lt : j.val + 1 < i.val := by
            have hmod : (j.val + 1) % L_verts.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod] at hji1; omega
          linarith [hts_lt (j.val + 1) i.val (by omega) (by omega) hji_lt, ht.2, hs.1]
      · have hj0 : j.val = 0 := by
          by_contra hne0
          linarith [hts_lt 0 j.val (by omega) (by omega) (by omega), hts_0_eq (by omega), ht.1]
        have hiN : i.val + 1 = L_verts.length := by
          by_contra hneN
          linarith [hts_lt (i.val + 1) L_verts.length (by omega) (by omega) (by omega), hts_N_eq (by omega), hs.2]
        exact hij1 (by rw [hiN, Nat.mod_self, hj0])
      · have hi0 : i.val = 0 := by
          by_contra hne0
          linarith [hts_lt 0 i.val (by omega) (by omega) (by omega), hts_0_eq (by omega), hs.1]
        have hjN : j.val + 1 = L_verts.length := by
          by_contra hneN
          linarith [hts_lt (j.val + 1) L_verts.length (by omega) (by omega) (by omega), hts_N_eq (by omega), ht.2]
        exact hji1 (by rw [hjN, Nat.mod_self, hi0])
    · intro i
      exact (hSeg_prop i).2
    · rw [← hψ_img]
      ext q
      simp only [bdryLoopSet3D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hqi⟩
        rw [(hSeg_prop i).1] at hqi
        exact Set.image_mono (hSubIcc i) hqi
      · rintro ⟨s, ⟨hs0, hsK⟩, rfl⟩
        by_cases hs_eqK : s = (K_len : ℝ)
        · let i' : Fin L_verts.length := ⟨L_verts.length - 1, by omega⟩
          refine ⟨i', ?_⟩
          change ψ s ∈ segment ℝ (L_verts[i'.val]'i'.isLt)
            (L_verts[(i'.val + 1) % L_verts.length]'(Nat.mod_lt _ (by omega)))
          rw [(hSeg_prop i').1]
          refine ⟨(K_len : ℝ), ⟨?_, ?_⟩, by rw [hs_eqK]⟩
          · exact (hts_bounds (L_verts.length - 1) (by omega)).2
          · have hidx_eq : i'.val + 1 = L_verts.length := by dsimp only [i']; omega
            simp only [hidx_eq, hts_N_eq (by omega), le_rfl]
        · have hs_ltK : s < (K_len : ℝ) := lt_of_le_of_ne hsK hs_eqK
          have hex_i : ∃ (k : ℕ) (hk : k < L_verts.length),
              ts[k]'(by omega) ≤ s ∧ s < ts[k + 1]'(by omega) := by
            by_contra hall
            have h_ind : ∀ k : ℕ, (hk : k ≤ L_verts.length) → ts[k]'(by omega) ≤ s := by
              intro k hk
              induction k with
              | zero => rw [hts_0_eq (by omega)]; exact hs0
              | succ k ih =>
                by_contra hlt
                exact hall ⟨k, by omega, ih (by omega), lt_of_not_ge hlt⟩
            have hN_le := h_ind L_verts.length le_rfl
            linarith [hts_N_eq (by omega)]
          obtain ⟨k, hkN, hk_lo, hk_hi⟩ := hex_i
          let i' : Fin L_verts.length := ⟨k, hkN⟩
          refine ⟨i', ?_⟩
          change ψ s ∈ segment ℝ (L_verts[i'.val]'i'.isLt)
            (L_verts[(i'.val + 1) % L_verts.length]'(Nat.mod_lt _ (by omega)))
          rw [(hSeg_prop i').1]
          exact ⟨s, ⟨hk_lo, le_of_lt hk_hi⟩, rfl⟩

  obtain ⟨L_verts, hLoopSimp, hLoopCone⟩ := hStep5
  
  let R_cap : ℝ := min R₀ δ_fan
  have hR_cap : 0 < R_cap := lt_min hR₀ hδ_fan_pos
  have hStep6 :
      ∃ (ρ : ℝ) (q_int : R3) (k_pole : Fin 3) (σ_pole c₀ c₁ r_p : ℝ),
        0 < ρ ∧ ρ < R_cap ∧
        {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ} ⊆ O_sup ∧
        (∀ z ∈ closedCube3 1, z ≠ 0 →
          (y₀ + ρ • z ∈ M ↔ y₀ + ρ • ((bdryCubeNorm z)⁻¹ • z) ∈ M)) ∧
        q_int ∈ plCubeBdry 1 ∧
        y₀ + ρ • q_int ∈ interior M ∧
        (σ_pole = 1 ∨ σ_pole = -1) ∧
        0 < r_p ∧ |c₀| + r_p < 1 ∧ |c₁| + r_p < 1 ∧
        (∀ q ∈ bdryPoleSquare k_pole σ_pole c₀ c₁ r_p, y₀ + ρ • q ∉ M) := by
    clear hWind hSqSep K hK_ne hOri_K hBdry_eq hDisj_bdryK hR₀ hy₀ hy₀_surf hy₀_not_bdry
      V hLen_V hδ_fan_pos hLinInd_V hSectorInter_V hSurfCone_V
      L_verts hLoopSimp hLoopCone
    have hCoord_le_norm : ∀ (z : R3) (i : Fin 3), |z i| ≤ bdryCubeNorm z := by
      intro z i
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    have hNorm_smul : ∀ (r : ℝ) (z : R3), bdryCubeNorm (r • z) = |r| * bdryCubeNorm z := by
      intro r z
      have hcoord : ∀ i : Fin 3, |(r • z) i| = |r| * |z i| := fun i => abs_mul r (z i)
      dsimp only [bdryCubeNorm]
      rw [hcoord 0, hcoord 1, hcoord 2,
        ← mul_max_of_nonneg (|z 0|) (|z 1|) (abs_nonneg r),
        ← mul_max_of_nonneg (max (|z 0|) (|z 1|)) (|z 2|) (abs_nonneg r)]
    have hL2_le_two_norm : ∀ w : R3, ‖w‖ ≤ 2 * bdryCubeNorm w := by
      intro w
      have hb0 : 0 ≤ bdryCubeNorm w := hNorm_nonneg w
      have hc0 : |w 0| ≤ bdryCubeNorm w := hCoord_le_norm w 0
      have hc1 : |w 1| ≤ bdryCubeNorm w := hCoord_le_norm w 1
      have hc2 : |w 2| ≤ bdryCubeNorm w := hCoord_le_norm w 2
      have hsq0 : |w 0| ^ 2 ≤ (bdryCubeNorm w) ^ 2 := by nlinarith [abs_nonneg (w 0)]
      have hsq1 : |w 1| ^ 2 ≤ (bdryCubeNorm w) ^ 2 := by nlinarith [abs_nonneg (w 1)]
      have hsq2 : |w 2| ^ 2 ≤ (bdryCubeNorm w) ^ 2 := by nlinarith [abs_nonneg (w 2)]
      have hnorm_sq : ‖w‖ ^ 2 = ∑ i : Fin 3, ‖w.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) w
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖w.ofLp 0‖ ^ 2 = |w 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖w.ofLp 1‖ ^ 2 = |w 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖w.ofLp 2‖ ^ 2 = |w 2| ^ 2 := by simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg w]
    have hConv_cell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
      intro H x hx y hy a b ha hb hab p hp
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
              (mul_le_mul_of_nonneg_left (hy p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]

    obtain ⟨gapRadius, hGap_pos, hGap_le_init, hGap_lt_pres, hGap_gt_pres⟩ :
        ∃ gapRadius : R3 → List (R3 × ℝ) → ℝ → ℝ,
          (∀ x₀ L init, 0 < init → 0 < gapRadius x₀ L init) ∧
          (∀ x₀ L init, gapRadius x₀ L init ≤ init) ∧
          (∀ x₀ L init, 0 < init → ∀ p ∈ L, ∀ w : R3,
            bdryCubeNorm w < gapRadius x₀ L init →
            inner ℝ p.1 x₀ < p.2 → inner ℝ p.1 (x₀ + w) < p.2) ∧
          (∀ x₀ L init, 0 < init → ∀ p ∈ L, ∀ w : R3,
            bdryCubeNorm w < gapRadius x₀ L init →
            p.2 < inner ℝ p.1 x₀ → p.2 < inner ℝ p.1 (x₀ + w)) := by
      let step : R3 → R3 × ℝ → ℝ → ℝ := fun x₀ p acc =>
        if inner ℝ p.1 x₀ = p.2 then acc
        else min acc (|inner ℝ p.1 x₀ - p.2| / (2 * (2 * ‖p.1‖ + 1)))
      let gr : R3 → List (R3 × ℝ) → ℝ → ℝ := fun x₀ L init => L.foldr (step x₀) init
      have hPos : ∀ x₀ L init, 0 < init → 0 < gr x₀ L init := by
        intro x₀ L init hinit
        induction L with
        | nil => exact hinit
        | cons p ps ih =>
          dsimp only [gr, List.foldr, step]
          split_ifs with heq
          · exact ih
          · refine lt_min ih (div_pos (abs_pos.mpr (sub_ne_zero.mpr heq)) ?_)
            linarith [norm_nonneg p.1]
      have hLeInit : ∀ x₀ L init, gr x₀ L init ≤ init := by
        intro x₀ L init
        induction L with
        | nil => exact le_rfl
        | cons p ps ih =>
          dsimp only [gr, List.foldr, step]
          split_ifs
          · exact ih
          · exact le_trans (min_le_left _ _) ih
      have hBound : ∀ x₀ L init p, p ∈ L → inner ℝ p.1 x₀ ≠ p.2 →
          gr x₀ L init ≤ |inner ℝ p.1 x₀ - p.2| / (2 * (2 * ‖p.1‖ + 1)) := by
        intro x₀ L init p hp hne
        induction L with
        | nil => simp at hp
        | cons q qs ih =>
          rcases List.mem_cons.mp hp with rfl | hmem
          · dsimp only [gr, List.foldr, step]
            simp only [hne, ↓reduceIte]
            exact min_le_right _ _
          · have hstep_le : step x₀ q (gr x₀ qs init) ≤ gr x₀ qs init := by
              dsimp only [step]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
            exact le_trans hstep_le (ih hmem)
      have hInnerLip : ∀ (n w : R3), |inner ℝ n w| ≤ (2 * ‖n‖ + 1) * bdryCubeNorm w := by
        intro n w
        calc |inner ℝ n w| ≤ ‖n‖ * ‖w‖ := abs_real_inner_le_norm n w
          _ ≤ ‖n‖ * (2 * bdryCubeNorm w) :=
            mul_le_mul_of_nonneg_left (hL2_le_two_norm w) (norm_nonneg n)
          _ ≤ (2 * ‖n‖ + 1) * bdryCubeNorm w := by nlinarith [hNorm_nonneg w, norm_nonneg n]
      refine ⟨gr, hPos, hLeInit, ?_, ?_⟩
      · intro x₀ L init _ p hp w hw hlt
        have hden : 0 < 2 * (2 * ‖p.1‖ + 1) := by linarith [norm_nonneg p.1]
        have hw_lt := lt_of_lt_of_le hw (hBound x₀ L init p hp (ne_of_lt hlt))
        have hmul : bdryCubeNorm w * (2 * (2 * ‖p.1‖ + 1)) < |inner ℝ p.1 x₀ - p.2| :=
          (lt_div_iff₀ hden).mp hw_lt
        rw [abs_of_neg (by linarith)] at hmul
        rw [inner_add_right]
        linarith [(abs_le.mp (hInnerLip p.1 w)).2]
      · intro x₀ L init _ p hp w hw hgt
        have hden : 0 < 2 * (2 * ‖p.1‖ + 1) := by linarith [norm_nonneg p.1]
        have hw_lt := lt_of_lt_of_le hw (hBound x₀ L init p hp (ne_of_gt hgt))
        have hmul : bdryCubeNorm w * (2 * (2 * ‖p.1‖ + 1)) < |inner ℝ p.1 x₀ - p.2| :=
          (lt_div_iff₀ hden).mp hw_lt
        rw [abs_of_pos (by linarith)] at hmul
        rw [inner_add_right]
        linarith [(abs_le.mp (hInnerLip p.1 w)).1]

    obtain ⟨ε_sup, hε_sup, hBall_sup⟩ := Metric.isOpen_iff.mp hOpen_Osup y₀ hy₀_Osup
    let r_sup : ℝ := ε_sup / 3
    have hr_sup_pos : 0 < r_sup := by dsimp only [r_sup]; linarith

    have hy₀_not_int : y₀ ∉ interior M := hy₀_bdry.2
    have hy₀_part : y₀ ∈ {x : R3 | ∃ H ∈ cells_M, x ∈ polyCellSet H} := by
      rwa [← hPart_M.2.2]
    obtain ⟨H_int, hH_int, hy₀_Hint⟩ := hy₀_part
    obtain ⟨p_int, hp_int⟩ := hPart_M.1 H_int hH_int
    have hSub_Hint : polyCellSet H_int ⊆ M := by
      intro x hx; rw [hPart_M.2.2]; exact ⟨H_int, hH_int, hx⟩
    have hp_int_M : p_int ∈ interior M := interior_mono hSub_Hint hp_int
    have hp_ne : p_int - y₀ ≠ 0 := by
      intro h0
      have heq : p_int = y₀ := sub_eq_zero.mp h0
      exact hy₀_not_int (heq ▸ hp_int_M)
    let d_int : ℝ := bdryCubeNorm (p_int - y₀)
    have hd_int_pos : 0 < d_int :=
      lt_of_le_of_ne (hNorm_nonneg _) (Ne.symm (fun h0 => hp_ne ((hNorm_eq_zero_iff _).mp h0)))
    let q_int : R3 := d_int⁻¹ • (p_int - y₀)
    have hq_int_bdry : q_int ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff, hNorm_smul, abs_of_pos (inv_pos.mpr hd_int_pos)]
      exact inv_mul_cancel₀ hd_int_pos.ne'

    let r_cone : ℝ := gapRadius y₀ cells_M.flatten d_int
    have hr_cone_pos : 0 < r_cone := hGap_pos y₀ cells_M.flatten d_int hd_int_pos
    have hr_cone_le : r_cone ≤ d_int := hGap_le_init y₀ cells_M.flatten d_int

    have hCell_char : ∀ H ∈ cells_M, ∀ w : R3, bdryCubeNorm w < r_cone →
        (y₀ + w ∈ polyCellSet H ↔
          (y₀ ∈ polyCellSet H ∧ ∀ p ∈ H, inner ℝ p.1 y₀ = p.2 → inner ℝ p.1 w ≤ 0)) := by
      intro H hH w hw
      constructor
      · intro hmem
        refine ⟨?_, ?_⟩
        · intro p hp
          have hp_flat : p ∈ cells_M.flatten := List.mem_flatten.mpr ⟨H, hH, hp⟩
          by_contra hgt
          have hgt' := hGap_gt_pres y₀ cells_M.flatten d_int hd_int_pos p hp_flat w hw (lt_of_not_ge hgt)
          linarith [hmem p hp]
        · intro p hp heq
          have hle := hmem p hp
          rw [inner_add_right, heq] at hle
          linarith
      · rintro ⟨hy₀H, hAct⟩ p hp
        have hp_flat : p ∈ cells_M.flatten := List.mem_flatten.mpr ⟨H, hH, hp⟩
        rcases lt_or_eq_of_le (hy₀H p hp) with hlt | heq
        · exact le_of_lt (hGap_lt_pres y₀ cells_M.flatten d_int hd_int_pos p hp_flat w hw hlt)
        · rw [inner_add_right, heq]
          linarith [hAct p hp heq]

    let r_min : ℝ := min (min R_cap r_sup) r_cone
    have hr_min_pos : 0 < r_min := lt_min (lt_min hR_cap hr_sup_pos) hr_cone_pos
    let ρ : ℝ := r_min / 2
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
    have hρ_lt_min : ρ < r_min := by dsimp only [ρ]; linarith
    have hρ_lt_cap : ρ < R_cap := lt_of_lt_of_le hρ_lt_min (le_trans (min_le_left _ _) (min_le_left _ _))
    have hρ_le_sup : ρ ≤ r_sup := le_of_lt (lt_of_lt_of_le hρ_lt_min (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hρ_lt_cone : ρ < r_cone := lt_of_lt_of_le hρ_lt_min (min_le_right _ _)

    have hU_sub_Osup : {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ} ⊆ O_sup := by
      intro y hy
      apply hBall_sup
      rw [Metric.mem_ball, dist_eq_norm]
      have hbn : bdryCubeNorm (y - y₀) ≤ ρ := max_le (max_le (hy 0) (hy 1)) (hy 2)
      have hnorm := hL2_le_two_norm (y - y₀)
      dsimp only [r_sup] at hρ_le_sup
      linarith

    have hq_int_M : y₀ + ρ • q_int ∈ interior M := by
      have hθ_pos : 0 < ρ / d_int := div_pos hρ_pos hd_int_pos
      have hθ_le1 : ρ / d_int ≤ 1 := (div_le_one hd_int_pos).mpr (le_of_lt (lt_of_lt_of_le hρ_lt_cone hr_cone_le))
      have hEq_pt : y₀ + ρ • q_int = y₀ + (ρ / d_int) • (p_int - y₀) := by
        dsimp only [q_int]; rw [smul_smul, div_eq_mul_inv]
      rw [hEq_pt]
      exact interior_mono hSub_Hint
        ((hConv_cell H_int).add_smul_sub_mem_interior hy₀_Hint hp_int ⟨hθ_pos, hθ_le1⟩)

    have hCone_M : ∀ z ∈ closedCube3 1, z ≠ 0 →
        (y₀ + ρ • z ∈ M ↔ y₀ + ρ • ((bdryCubeNorm z)⁻¹ • z) ∈ M) := by
      intro z hz hz_ne
      let s : ℝ := bdryCubeNorm z
      have hs_pos : 0 < s :=
        lt_of_le_of_ne (hNorm_nonneg z) (Ne.symm (fun h0 => hz_ne ((hNorm_eq_zero_iff z).mp h0)))
      have hs_le1 : s ≤ 1 := (hCube_iff 1 z).mp hz
      have hw1_lt : bdryCubeNorm (ρ • z) < r_cone := by
        rw [hNorm_smul, abs_of_pos hρ_pos]
        calc ρ * s ≤ ρ * 1 := mul_le_mul_of_nonneg_left hs_le1 (le_of_lt hρ_pos)
          _ < r_cone := by linarith
      have hw2_lt : bdryCubeNorm (ρ • (s⁻¹ • z)) < r_cone := by
        rw [smul_smul, hNorm_smul, abs_of_pos (mul_pos hρ_pos (inv_pos.mpr hs_pos))]
        change (ρ * s⁻¹) * s < r_cone
        rw [mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]
        exact hρ_lt_cone
      have hCell_eq : ∀ H ∈ cells_M,
          y₀ + ρ • z ∈ polyCellSet H ↔ y₀ + ρ • (s⁻¹ • z) ∈ polyCellSet H := by
        intro H hH
        rw [hCell_char H hH _ hw1_lt, hCell_char H hH _ hw2_lt]
        refine and_congr_right fun _ => forall₂_congr fun p _ => imp_congr_right fun _ => ?_
        rw [smul_smul, real_inner_smul_right, real_inner_smul_right]
        have hc1 : 0 < ρ := hρ_pos
        have hc2 : 0 < ρ * s⁻¹ := mul_pos hρ_pos (inv_pos.mpr hs_pos)
        exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc2) (nonpos_of_mul_nonpos_right h hc1),
          fun h => mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc1) (nonpos_of_mul_nonpos_right h hc2)⟩
      rw [hPart_M.2.2]
      exact ⟨fun ⟨H, hH, hmem⟩ => ⟨H, hH, (hCell_eq H hH).mp hmem⟩,
        fun ⟨H, hH, hmem⟩ => ⟨H, hH, (hCell_eq H hH).mpr hmem⟩⟩

    have hex_qext : ∃ q_ext ∈ plCubeBdry 1, y₀ + ρ • q_ext ∉ M := by
      by_contra hAllNot
      have hAllNot' : ∀ q ∈ plCubeBdry 1, y₀ + ρ • q ∈ M :=
        fun q hq => Classical.not_not.mp (fun h => hAllNot ⟨q, hq, h⟩)
      let V_ρ : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ}
      have hOpen_Vρ : IsOpen V_ρ := by
        have hEq : V_ρ = ⋂ i : Fin 3, {y : R3 | |y i - y₀ i| < ρ} := by ext y; simp [V_ρ]
        rw [hEq]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt ((hCont_coord i).sub continuous_const).abs continuous_const
      have hy₀_Vρ : y₀ ∈ V_ρ := by
        intro i; simp [hρ_pos]
      have hSub_Vρ_M : V_ρ ⊆ M := by
        intro y hy
        by_cases hy_eq : y = y₀
        · exact hy_eq ▸ hy₀_M
        · let z : R3 := ρ⁻¹ • (y - y₀)
          have hz_ne : z ≠ 0 := by
            intro hz0
            have : y - y₀ = 0 := (smul_eq_zero.mp hz0).resolve_left (inv_ne_zero hρ_pos.ne')
            exact hy_eq (sub_eq_zero.mp this)
          have hz_cube : z ∈ closedCube3 1 := by
            intro i
            change |ρ⁻¹ * (y i - y₀ i)| ≤ 1
            rw [abs_mul, abs_of_pos (inv_pos.mpr hρ_pos)]
            exact (inv_mul_le_iff₀ hρ_pos).mpr (by linarith [hy i])
          let s : ℝ := bdryCubeNorm z
          have hs_pos : 0 < s :=
            lt_of_le_of_ne (hNorm_nonneg z) (Ne.symm (fun h0 => hz_ne ((hNorm_eq_zero_iff z).mp h0)))
          have hunit_bdry : s⁻¹ • z ∈ plCubeBdry 1 := by
            rw [hBdryCube_iff, hNorm_smul, abs_of_pos (inv_pos.mpr hs_pos)]
            exact inv_mul_cancel₀ hs_pos.ne'
          have hy_z : y₀ + ρ • z = y := by
            dsimp only [z]
            rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, add_sub_cancel]
          rw [← hy_z]
          exact (hCone_M z hz_cube hz_ne).mpr (hAllNot' _ hunit_bdry)
      exact hy₀_not_int (interior_maximal hSub_Vρ_M hOpen_Vρ hy₀_Vρ)

    obtain ⟨q_ext, hq_ext_bdry, hq_ext_not_M⟩ := hex_qext
    have hOpen_extM : IsOpen {q : R3 | y₀ + ρ • q ∉ M} :=
      hComp_M.isClosed.isOpen_compl.preimage
        ((continuous_const (y := y₀)).add ((continuous_const (y := ρ)).smul continuous_id))
    obtain ⟨ε_M, hε_M_pos, hBall_M⟩ := Metric.isOpen_iff.mp hOpen_extM q_ext hq_ext_not_M
    let η_p : ℝ := min (1 / 2) (ε_M / 3)
    have hη_p_pos : 0 < η_p := lt_min (by norm_num) (by linarith)
    have hη_p_le12 : η_p ≤ 1 / 2 := min_le_left _ _
    have hη_p_le_ε : η_p ≤ ε_M / 3 := min_le_right _ _
    have hex_kpole : ∃ k_pole : Fin 3, |q_ext k_pole| = 1 := by
      have h1 : bdryCubeNorm q_ext = 1 := (hBdryCube_iff 1 q_ext).mp hq_ext_bdry
      dsimp only [bdryCubeNorm] at h1
      rcases max_choice (max (|q_ext 0|) (|q_ext 1|)) (|q_ext 2|) with h01 | h2
      · rw [h01] at h1
        rcases max_choice (|q_ext 0|) (|q_ext 1|) with h0 | h1'
        · exact ⟨0, h0.symm.trans h1⟩
        · exact ⟨1, h1'.symm.trans h1⟩
      · exact ⟨2, h2.symm.trans h1⟩
    obtain ⟨k_pole, hkpole_abs⟩ := hex_kpole
    let σ_pole : ℝ := q_ext k_pole
    have hσ_pole : σ_pole = 1 ∨ σ_pole = -1 := eq_or_eq_neg_of_abs_eq hkpole_abs
    let scale_p : ℝ := 1 - η_p / 2
    have hscale_pos : 0 < scale_p := by dsimp only [scale_p]; linarith
    let q_pole : R3 :=
      WithLp.toLp 2 (fun i : Fin 3 => if i = k_pole then σ_pole else scale_p * q_ext i)
    let c₀ : ℝ := (bdryFaceProj k_pole q_pole).1
    let c₁ : ℝ := (bdryFaceProj k_pole q_pole).2
    let r_p : ℝ := η_p / 4
    have hr_p_pos : 0 < r_p := by dsimp only [r_p]; linarith
    have hq_ext_le1 : ∀ i : Fin 3, |q_ext i| ≤ 1 := hq_ext_bdry.1
    have hbound_scale : ∀ j : Fin 3, |scale_p * q_ext j| + r_p < 1 := by
      intro j
      rw [abs_mul, abs_of_pos hscale_pos]
      have hj := hq_ext_le1 j
      dsimp only [scale_p, r_p]
      nlinarith
    have hc₀_lt1 : |c₀| + r_p < 1 := by
      fin_cases k_pole
      · have hc : c₀ = scale_p * q_ext 1 := by dsimp only [c₀, bdryFaceProj, q_pole]; simp
        rw [hc]; exact hbound_scale 1
      · have hc : c₀ = scale_p * q_ext 0 := by dsimp only [c₀, bdryFaceProj, q_pole]; simp
        rw [hc]; exact hbound_scale 0
      · have hc : c₀ = scale_p * q_ext 0 := by dsimp only [c₀, bdryFaceProj, q_pole]; simp
        rw [hc]; exact hbound_scale 0
    have hc₁_lt1 : |c₁| + r_p < 1 := by
      fin_cases k_pole
      · have hc : c₁ = scale_p * q_ext 2 := by dsimp only [c₁, bdryFaceProj, q_pole]; simp
        rw [hc]; exact hbound_scale 2
      · have hc : c₁ = scale_p * q_ext 2 := by dsimp only [c₁, bdryFaceProj, q_pole]; simp
        rw [hc]; exact hbound_scale 2
      · have hc : c₁ = scale_p * q_ext 1 := by dsimp only [c₁, bdryFaceProj, q_pole]; simp
        rw [hc]; exact hbound_scale 1
    have hPole_disj : ∀ q ∈ bdryPoleSquare k_pole σ_pole c₀ c₁ r_p, y₀ + ρ • q ∉ M := by
      intro q ⟨_, hqk, hproj1, hproj2⟩
      apply hBall_M
      rw [Metric.mem_ball, dist_eq_norm]
      have hshr : ∀ j : Fin 3, |q j - scale_p * q_ext j| ≤ r_p → |q j - q_ext j| ≤ (3 / 4) * η_p := by
        intro j hj
        have htri : |q j - q_ext j| ≤ |q j - scale_p * q_ext j| + |(scale_p - 1) * q_ext j| := by
          have heq : (q j - scale_p * q_ext j) + (scale_p - 1) * q_ext j = q j - q_ext j := by ring
          simpa only [heq] using abs_add_le (q j - scale_p * q_ext j) ((scale_p - 1) * q_ext j)
        have h2 : |(scale_p - 1) * q_ext j| ≤ (η_p / 2) * 1 := by
          rw [abs_mul]
          have : |scale_p - 1| = η_p / 2 := by
            rw [show scale_p - 1 = -(η_p / 2) by dsimp only [scale_p]; ring, abs_neg,
              abs_of_pos (by linarith)]
          rw [this]
          exact mul_le_mul_of_nonneg_left (hq_ext_le1 j) (by linarith)
        dsimp only [r_p] at hj
        linarith
      have hcoord_diff : ∀ i : Fin 3, |q i - q_ext i| ≤ (3 / 4) * η_p := by
        intro i
        fin_cases k_pole
        · dsimp only [bdryFaceProj, c₀, c₁, q_pole] at hproj1 hproj2
          simp at hproj1 hproj2
          have hqk' : q 0 = q_ext 0 := hqk
          fin_cases i
          · change |q 0 - q_ext 0| ≤ _; rw [hqk', sub_self, abs_zero]; linarith
          · exact hshr 1 hproj1
          · exact hshr 2 hproj2
        · dsimp only [bdryFaceProj, c₀, c₁, q_pole] at hproj1 hproj2
          simp at hproj1 hproj2
          have hqk' : q 1 = q_ext 1 := hqk
          fin_cases i
          · exact hshr 0 hproj1
          · change |q 1 - q_ext 1| ≤ _; rw [hqk', sub_self, abs_zero]; linarith
          · exact hshr 2 hproj2
        · dsimp only [bdryFaceProj, c₀, c₁, q_pole] at hproj1 hproj2
          simp at hproj1 hproj2
          have hqk' : q 2 = q_ext 2 := hqk
          fin_cases i
          · exact hshr 0 hproj1
          · exact hshr 1 hproj2
          · change |q 2 - q_ext 2| ≤ _; rw [hqk', sub_self, abs_zero]; linarith
      have hbn : bdryCubeNorm (q - q_ext) ≤ (3 / 4) * η_p :=
        max_le (max_le (hcoord_diff 0) (hcoord_diff 1)) (hcoord_diff 2)
      have hnorm := hL2_le_two_norm (q - q_ext)
      linarith

    exact ⟨ρ, q_int, k_pole, σ_pole, c₀, c₁, r_p,
      hρ_pos, hρ_lt_cap, hU_sub_Osup, hCone_M, hq_int_bdry, hq_int_M,
      hσ_pole, hr_p_pos, hc₀_lt1, hc₁_lt1, hPole_disj⟩

  obtain ⟨ρ, q_int, k_pole, σ_pole, c₀, c₁, r_p,
    hρ_pos, hρ_lt_cap, hU_sub_Osup, hCone_M, hq_int_bdry, hq_int_M,
    hσ_pole, hr_p, hc₀, hc₁, hPoleDisjM⟩ := hStep6

  
  have hLiftTop_coords : ∀ p : ℝ × ℝ,
      (bdryLiftTop3 p) 0 = p.1 ∧ (bdryLiftTop3 p) 1 = p.2 ∧ (bdryLiftTop3 p) 2 = 3 := by
    intro p
    simp [bdryLiftTop3, BraidClosure.mkR3]
  have hLiftTop_inj : Function.Injective bdryLiftTop3 := by
    intro p₁ p₂ hEq
    have h0 : (bdryLiftTop3 p₁) 0 = (bdryLiftTop3 p₂) 0 := congrArg (fun v : R3 => v 0) hEq
    have h1 : (bdryLiftTop3 p₁) 1 = (bdryLiftTop3 p₂) 1 := congrArg (fun v : R3 => v 1) hEq
    rw [(hLiftTop_coords p₁).1, (hLiftTop_coords p₂).1] at h0
    rw [(hLiftTop_coords p₁).2.1, (hLiftTop_coords p₂).2.1] at h1
    exact Prod.ext h0 h1
  have hLiftTop_bdry : ∀ p ∈ closedSquare2 3, bdryLiftTop3 p ∈ plCubeBdry 3 := by
    intro p hp
    rw [hBdryCube_iff]
    dsimp only [bdryCubeNorm]
    rw [(hLiftTop_coords p).1, (hLiftTop_coords p).2.1, (hLiftTop_coords p).2.2]
    have h3 : |(3 : ℝ)| = 3 := by norm_num
    rw [h3]
    exact max_eq_right (max_le hp.1 hp.2)
  have hCont_lift : Continuous bdryLiftTop3 := by
    change Continuous (fun p : ℝ × ℝ =>
      WithLp.toLp 2 (fun i : Fin 3 =>
        if i.val = 0 then p.1 else if i.val = 1 then p.2 else (3 : ℝ)))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [continuous_fst, continuous_snd, continuous_const]
  have hComp_Cube1 : IsCompact (closedCube3 1) := by
    have hClosed : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq0 : |x 0| ^ 2 ≤ 1 := by nlinarith [hx 0, abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ 1 := by nlinarith [hx 1, abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 ≤ 1 := by nlinarith [hx 2, abs_nonneg (x 2)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]

  have hPAComp := piecewise_affine_and_global_pl_homeo_comp.1
  have hCollarInv := farkas_pa_extension_and_collar_inverse.1
  obtain ⟨hUnfold, hTopCone⟩ := punctured_cube_unfolding_and_top_cone
  obtain ⟨Υ_std, Υ_std_inv, hPL_std, hNorm_std, hRay_std, _, _, hHemi_std_raw, _⟩ :=
    hUnfold 2 (-1) 0 0 (1 / 2) (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num)
  have hHemi_std : ∀ x ∈ plCubeBdry 1,
      0 ≤ x 2 ↔ ∃ p ∈ closedSquare2 (3 / 2), Υ_std x = bdryLiftTop3 p :=
    hHemi_std_raw ⟨rfl, rfl, rfl, rfl, rfl⟩

  have hρ_lt : ρ < R₀ := lt_of_lt_of_le hρ_lt_cap (min_le_left _ _)
  have hρ_le_δ : ρ ≤ δ_fan := le_of_lt (lt_of_lt_of_le hρ_lt_cap (min_le_right _ _))

  have hLoopEq : bdryLoopSet3D L_verts =
      {q : R3 | q ∈ plCubeBdry 1 ∧ y₀ + ρ • q ∈ M \ interior M} := by
    rw [hLoopCone]
    ext q
    change (_ ∧ _) ↔ (_ ∧ _)
    refine and_congr_right fun hq_bdry => ?_
    have hq_norm1 : bdryCubeNorm q = 1 := (hBdryCube_iff 1 q).mp hq_bdry
    have hy_sub : (y₀ + ρ • q) - y₀ = ρ • q := add_sub_cancel_left y₀ (ρ • q)
    have hy_Osup : y₀ + ρ • q ∈ O_sup := by
      apply hU_sub_Osup
      intro i
      change |(y₀ i + ρ * q i) - y₀ i| ≤ ρ
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ_pos]
      exact mul_le_of_le_one_right (le_of_lt hρ_pos) (hq_bdry.1 i)
    have hy_norm_δ : bdryCubeNorm ((y₀ + ρ • q) - y₀) ≤ δ_fan := by
      rw [hy_sub, hNorm_smul ρ (le_of_lt hρ_pos) q, hq_norm1, mul_one]
      exact hρ_le_δ
    have hBdry_iff_surf : y₀ + ρ • q ∈ M \ interior M ↔ y₀ + ρ • q ∈ annSurfCarrier K := by
      constructor
      · intro hbdry
        have hmem : y₀ + ρ • q ∈ O_sup ∩ (M \ interior M) := ⟨hy_Osup, hbdry⟩
        rw [hBdry_eq] at hmem
        exact hmem.2
      · intro hsurf
        have hmem : y₀ + ρ • q ∈ O_sup ∩ annSurfCarrier K := ⟨hy_Osup, hsurf⟩
        rw [← hBdry_eq] at hmem
        exact hmem.2
    rw [hBdry_iff_surf, hSurfCone_V (y₀ + ρ • q) hy_norm_δ, hy_sub]
    constructor
    · rintro ⟨j, α, β, hα, hβ, hq_eq⟩
      refine ⟨j, ρ * α, ρ * β, mul_nonneg (le_of_lt hρ_pos) hα,
        mul_nonneg (le_of_lt hρ_pos) hβ, ?_⟩
      rw [hq_eq, smul_add, smul_smul, smul_smul]
    · rintro ⟨j, α', β', hα', hβ', hρq_eq⟩
      refine ⟨j, ρ⁻¹ * α', ρ⁻¹ * β',
        mul_nonneg (le_of_lt (inv_pos.mpr hρ_pos)) hα',
        mul_nonneg (le_of_lt (inv_pos.mpr hρ_pos)) hβ', ?_⟩
      calc q = ρ⁻¹ • (ρ • q) := by rw [smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
        _ = (ρ⁻¹ * α') • (V[j.val]'j.isLt) +
            (ρ⁻¹ * β') • (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
          rw [hρq_eq, smul_add, smul_smul, smul_smul]

  obtain ⟨Υ_pole, Υ_pole_inv, hPL_pole, hNorm_pole, hRay_pole,
      hPunc_pole, ⟨q_rim, hq_rim_mem, hq_rim_img⟩, _, hUnfoldLoop⟩ :=
    hUnfold k_pole σ_pole c₀ c₁ r_p hσ_pole hr_p hc₀ hc₁

  have hDisjLoopPole :
      Disjoint (bdryLoopSet3D L_verts) (bdryPoleSquare k_pole σ_pole c₀ c₁ r_p) := by
    rw [Set.disjoint_left]
    intro q hqL hqP
    rw [hLoopEq] at hqL
    exact hPoleDisjM q hqP hqL.2.1

  obtain ⟨P_2D, hSimp_P2D, hInSq_P2D, hImgL⟩ :=
    hUnfoldLoop L_verts hLoopSimp hDisjLoopPole

  obtain ⟨D_int, Ψ_2D, goodCells,
      hEdgeSubD, hDSubOpen, hPreconnInt, _, hPreconnExt, hCornerExt,
      hCont_Ψ2D, hBij_Ψ2D, hImgSq_Ψ2D, hIdBdry_Ψ2D,
      hGoodProps, hGoodDisj, hGoodCov⟩ :=
    hSqSep P_2D hSimp_P2D hInSq_P2D

  obtain ⟨Ψ_hat, hPA_hat, hInj_hat, hImg_hat, hNorm_hat, hRay_hat, hLift_hat, hLow_hat⟩ :=
    hTopCone Ψ_2D goodCells hCont_Ψ2D hBij_Ψ2D hIdBdry_Ψ2D hGoodProps hGoodDisj hGoodCov

  have hDSubSq3 : D_int ⊆ closedSquare2 3 :=
    fun _ hp => ⟨le_of_lt (hDSubOpen hp).1, le_of_lt (hDSubOpen hp).2⟩

  
  let clampSq3 : ℝ × ℝ → ℝ × ℝ :=
    fun p => (max (-3) (min 3 p.1), max (-3) (min 3 p.2))
  have hCont_clamp : Continuous clampSq3 :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hMaps_clamp : ∀ p : ℝ × ℝ, clampSq3 p ∈ closedSquare2 3 := by
    intro p
    refine ⟨abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hId_clamp : ∀ p ∈ closedSquare2 3, clampSq3 p = p := by
    intro p hp
    rcases abs_le.mp hp.1 with ⟨h1a, h1b⟩
    rcases abs_le.mp hp.2 with ⟨h2a, h2b⟩
    dsimp only [clampSq3]
    exact Prod.ext (by rw [min_eq_right h1b, max_eq_right h1a])
      (by rw [min_eq_right h2b, max_eq_right h2a])

  let F_top_glob : ℝ × ℝ → R3 := fun p => Υ_pole_inv (bdryLiftTop3 (clampSq3 p))
  have hCont_Fglob : Continuous F_top_glob := by
    change Continuous (Υ_pole_inv ∘ (bdryLiftTop3 ∘ clampSq3))
    exact hPL_pole.2.1.1.comp_continuous (hCont_lift.comp hCont_clamp)
      (fun p => (hLiftTop_bdry _ (hMaps_clamp p)).1)
  let G_glob : ℝ × ℝ → R3 := fun p => y₀ + ρ • F_top_glob p
  have hCont_Gglob : Continuous G_glob :=
    (continuous_const (y := y₀)).add ((continuous_const (y := ρ)).smul hCont_Fglob)

  have hFglob_sq : ∀ p ∈ closedSquare2 3,
      F_top_glob p = Υ_pole_inv (bdryLiftTop3 p) ∧
      F_top_glob p ∈ plCubeBdry 1 ∧
      Υ_pole (F_top_glob p) = bdryLiftTop3 p := by
    intro p hp
    have hEq : F_top_glob p = Υ_pole_inv (bdryLiftTop3 p) := by
      dsimp only [F_top_glob]
      rw [hId_clamp p hp]
    have hLift3 : bdryLiftTop3 p ∈ plCubeBdry 3 := hLiftTop_bdry p hp
    have hMem1 : Υ_pole_inv (bdryLiftTop3 p) ∈ closedCube3 1 := hPL_pole.2.2.2.1 hLift3.1
    have hRight : Υ_pole (Υ_pole_inv (bdryLiftTop3 p)) = bdryLiftTop3 p :=
      hPL_pole.2.2.2.2.2 _ hLift3.1
    have hBdry1 : Υ_pole_inv (bdryLiftTop3 p) ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff]
      have hN := hNorm_pole _ hMem1
      rw [hRight, (hBdryCube_iff 3 _).mp hLift3] at hN
      linarith
    rw [hEq]
    exact ⟨rfl, hBdry1, hRight⟩

  have hEdge_iff_bdryM : ∀ p ∈ closedSquare2 3,
      p ∈ polyEdgeSet2D P_2D ↔ G_glob p ∈ M \ interior M := by
    intro p hp
    obtain ⟨_, hFb, hΥF⟩ := hFglob_sq p hp
    have hLoopMem : F_top_glob p ∈ bdryLoopSet3D L_verts ↔ p ∈ polyEdgeSet2D P_2D := by
      constructor
      · intro hFL
        have hImgMem : bdryLiftTop3 p ∈ Υ_pole '' bdryLoopSet3D L_verts :=
          ⟨F_top_glob p, hFL, hΥF⟩
        rw [hImgL] at hImgMem
        rcases hImgMem with ⟨p', hp', hp'_eq⟩
        rwa [← hLiftTop_inj hp'_eq]
      · intro hp_edge
        have hImgMem : bdryLiftTop3 p ∈ bdryLiftTop3 '' polyEdgeSet2D P_2D :=
          Set.mem_image_of_mem _ hp_edge
        rw [← hImgL] at hImgMem
        rcases hImgMem with ⟨q, hqL, hq_eq⟩
        have hq1 : q ∈ closedCube3 1 := by
          have hqL' := hqL
          rw [hLoopEq] at hqL'
          exact hqL'.1.1
        have hFq : F_top_glob p = q := by
          calc F_top_glob p = Υ_pole_inv (Υ_pole (F_top_glob p)) :=
                (hPL_pole.2.2.2.2.1 _ hFb.1).symm
            _ = Υ_pole_inv (Υ_pole q) := by rw [hΥF, hq_eq]
            _ = q := hPL_pole.2.2.2.2.1 q hq1
        rwa [hFq]
    rw [← hLoopMem, hLoopEq]
    exact ⟨fun h => h.2, fun h => ⟨hFb, h⟩⟩

  let U_pos : Set (ℝ × ℝ) := G_glob ⁻¹' interior M
  let U_neg : Set (ℝ × ℝ) := G_glob ⁻¹' (Mᶜ)
  have hOpen_Upos : IsOpen U_pos := isOpen_interior.preimage hCont_Gglob
  have hOpen_Uneg : IsOpen U_neg := hComp_M.isClosed.isOpen_compl.preimage hCont_Gglob
  have hDisj_U : Disjoint U_pos U_neg :=
    Set.disjoint_left.mpr (fun _ hp_pos hp_neg => hp_neg (interior_subset hp_pos))
  have hSubUnion : closedSquare2 3 \ polyEdgeSet2D P_2D ⊆ U_pos ∪ U_neg := by
    rintro p ⟨hp_sq, hp_not_edge⟩
    have hNotFr : G_glob p ∉ M \ interior M :=
      fun hFr => hp_not_edge ((hEdge_iff_bdryM p hp_sq).mpr hFr)
    by_cases hM : G_glob p ∈ M
    · left
      change G_glob p ∈ interior M
      by_contra hNotInt
      exact hNotFr ⟨hM, hNotInt⟩
    · exact Or.inr hM

  have hExt_sub_Uneg : closedSquare2 3 \ D_int ⊆ U_neg := by
    have hSubExt : closedSquare2 3 \ D_int ⊆ U_pos ∪ U_neg :=
      fun p ⟨hp_sq, hp_not_D⟩ => hSubUnion ⟨hp_sq, fun he => hp_not_D (hEdgeSubD he)⟩
    have hCornerSq : ((-3 : ℝ), (-3 : ℝ)) ∈ closedSquare2 3 :=
      ⟨by norm_num, by norm_num⟩
    have hF_corner : F_top_glob (-3, -3) = q_rim := by
      rw [(hFglob_sq (-3, -3) hCornerSq).1, ← hq_rim_img]
      exact hPL_pole.2.2.2.2.1 q_rim hq_rim_mem.1.1.1
    have hCornerNeg : ((-3 : ℝ), (-3 : ℝ)) ∈ U_neg := by
      change y₀ + ρ • F_top_glob (-3, -3) ∉ M
      rw [hF_corner]
      exact hPoleDisjM q_rim hq_rim_mem.1
    exact hPreconnExt.subset_right_of_subset_union hOpen_Upos hOpen_Uneg hDisj_U
      hSubExt ⟨(-3, -3), hCornerExt, hCornerNeg⟩

  have hInt_sub_Upos : D_int \ polyEdgeSet2D P_2D ⊆ U_pos := by
    have hSubInt : D_int \ polyEdgeSet2D P_2D ⊆ U_pos ∪ U_neg :=
      fun p ⟨hp_D, hp_ne⟩ => hSubUnion ⟨hDSubSq3 hp_D, hp_ne⟩
    have hq_int_not_open : q_int ∉ bdryOpenPoleSquare k_pole σ_pole c₀ c₁ r_p := by
      intro hq_open
      have hq_pole : q_int ∈ bdryPoleSquare k_pole σ_pole c₀ c₁ r_p :=
        ⟨hq_open.1, hq_open.2.1, le_of_lt hq_open.2.2.1, le_of_lt hq_open.2.2.2⟩
      exact hPoleDisjM q_int hq_pole (interior_subset hq_int_M)
    obtain ⟨p_int, hp_int_sq, hp_int_eq⟩ := (hPunc_pole q_int hq_int_bdry).mp hq_int_not_open
    have hF_pint : F_top_glob p_int = q_int := by
      rw [(hFglob_sq p_int hp_int_sq).1, ← hp_int_eq]
      exact hPL_pole.2.2.2.2.1 q_int hq_int_bdry.1
    have hp_int_pos : p_int ∈ U_pos := by
      change y₀ + ρ • F_top_glob p_int ∈ interior M
      rwa [hF_pint]
    have hp_int_not_edge : p_int ∉ polyEdgeSet2D P_2D := by
      intro he
      have hFr := (hEdge_iff_bdryM p_int hp_int_sq).mp he
      exact hFr.2 hp_int_pos
    have hp_int_D : p_int ∈ D_int := by
      by_contra hNotD
      exact Set.disjoint_left.mp hDisj_U hp_int_pos (hExt_sub_Uneg ⟨hp_int_sq, hNotD⟩)
    exact hPreconnInt.subset_left_of_subset_union hOpen_Upos hOpen_Uneg hDisj_U
      hSubInt ⟨p_int, ⟨hp_int_D, hp_int_not_edge⟩, hp_int_pos⟩

  have hBdryM_iff : ∀ q ∈ plCubeBdry 1,
      y₀ + ρ • q ∈ M ↔ ∃ p ∈ D_int, Υ_pole q = bdryLiftTop3 p := by
    intro q hq
    constructor
    · intro hqM
      have hq_not_open : q ∉ bdryOpenPoleSquare k_pole σ_pole c₀ c₁ r_p := by
        intro hq_open
        exact hPoleDisjM q
          ⟨hq_open.1, hq_open.2.1, le_of_lt hq_open.2.2.1, le_of_lt hq_open.2.2.2⟩ hqM
      obtain ⟨p, hp_sq, hp_eq⟩ := (hPunc_pole q hq).mp hq_not_open
      have hFq : F_top_glob p = q := by
        rw [(hFglob_sq p hp_sq).1, ← hp_eq]
        exact hPL_pole.2.2.2.2.1 q hq.1
      have hp_D : p ∈ D_int := by
        by_contra hNotD
        have hNeg : y₀ + ρ • F_top_glob p ∉ M := hExt_sub_Uneg ⟨hp_sq, hNotD⟩
        rw [hFq] at hNeg
        exact hNeg hqM
      exact ⟨p, hp_D, hp_eq⟩
    · rintro ⟨p, hp_D, hp_eq⟩
      have hp_sq : p ∈ closedSquare2 3 := hDSubSq3 hp_D
      have hFq : F_top_glob p = q := by
        rw [(hFglob_sq p hp_sq).1, ← hp_eq]
        exact hPL_pole.2.2.2.2.1 q hq.1
      rw [← hFq]
      by_cases he : p ∈ polyEdgeSet2D P_2D
      · exact ((hEdge_iff_bdryM p hp_sq).mp he).1
      · exact interior_subset (hInt_sub_Upos ⟨hp_D, he⟩)

  
  let α_hat : R3 → R3 := fun x => Υ_pole_inv (Ψ_hat (Υ_std x))
  let A_ρ : R3 → R3 := fun z => y₀ + ρ • z
  let φ : R3 → R3 := A_ρ ∘ α_hat
  let U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ}

  have hInj_std : Set.InjOn Υ_std (closedCube3 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = Υ_std_inv (Υ_std x₁) := (hPL_std.2.2.2.2.1 x₁ hx₁).symm
      _ = Υ_std_inv (Υ_std x₂) := by rw [hEq]
      _ = x₂ := hPL_std.2.2.2.2.1 x₂ hx₂
  have hInj_pole_inv : Set.InjOn Υ_pole_inv (closedCube3 3) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    calc w₁ = Υ_pole (Υ_pole_inv w₁) := (hPL_pole.2.2.2.2.2 w₁ hw₁).symm
      _ = Υ_pole (Υ_pole_inv w₂) := by rw [hEq]
      _ = w₂ := hPL_pole.2.2.2.2.2 w₂ hw₂

  have hMaps_hat : Set.MapsTo Ψ_hat (closedCube3 3) (closedCube3 3) := by
    intro w hw
    rw [← hImg_hat]
    exact Set.mem_image_of_mem _ hw
  have hMaps_2 : Set.MapsTo (Ψ_hat ∘ Υ_std) (closedCube3 1) (closedCube3 3) :=
    hMaps_hat.comp hPL_std.2.2.1
  have hInj_2 : Set.InjOn (Ψ_hat ∘ Υ_std) (closedCube3 1) :=
    hInj_hat.comp hInj_std hPL_std.2.2.1
  have hMaps_α : Set.MapsTo α_hat (closedCube3 1) (closedCube3 1) :=
    hPL_pole.2.2.2.1.comp hMaps_2
  have hInj_α : Set.InjOn α_hat (closedCube3 1) :=
    hInj_pole_inv.comp hInj_2 hMaps_2

  have hPA_Aρ : IsPiecewiseAffineMapOn (closedCube3 1) A_ρ := by
    obtain ⟨cells_1, hPart_1, _⟩ := hPL_std.1.2
    let A_aff : R3 →ᵃ[ℝ] R3 :=
      (ρ • LinearMap.id (R := ℝ) (M := R3)).toAffineMap + AffineMap.const ℝ R3 y₀
    refine ⟨((continuous_const (y := y₀)).add ((continuous_const (y := ρ)).smul continuous_id)).continuousOn,
      cells_1, hPart_1, ?_⟩
    intro H _
    refine ⟨A_aff, ?_⟩
    intro z _
    change y₀ + ρ • z = ρ • z + y₀
    exact add_comm _ _

  have hPA_2 : IsPiecewiseAffineMapOn (closedCube3 1) (Ψ_hat ∘ Υ_std) :=
    hPAComp (closedCube3 1) (closedCube3 3) Υ_std Ψ_hat
      hPL_std.1 hInj_std hPL_std.2.2.1 hPA_hat
  have hPA_α : IsPiecewiseAffineMapOn (closedCube3 1) α_hat :=
    hPAComp (closedCube3 1) (closedCube3 3) (Ψ_hat ∘ Υ_std) Υ_pole_inv
      hPA_2 hInj_2 hMaps_2 hPL_pole.2.1
  have hPA_φ : IsPiecewiseAffineMapOn (closedCube3 1) φ :=
    hPAComp (closedCube3 1) (closedCube3 1) α_hat A_ρ
      hPA_α hInj_α hMaps_α hPA_Aρ

  have hInj_φ : Set.InjOn φ (closedCube3 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hsmul : ρ • α_hat x₁ = ρ • α_hat x₂ := add_left_cancel hEq
    have hα_eq : α_hat x₁ = α_hat x₂ := (smul_right_inj hρ_pos.ne').mp hsmul
    exact hInj_α hx₁ hx₂ hα_eq

  have hImg_α : α_hat '' closedCube3 1 = closedCube3 1 := by
    refine Set.Subset.antisymm (Set.mapsTo_iff_image_subset.mp hMaps_α) ?_
    intro z hz
    have hΥz : Υ_pole z ∈ closedCube3 3 := hPL_pole.2.2.1 hz
    rw [← hImg_hat] at hΥz
    rcases hΥz with ⟨w, hw, hw_eq⟩
    refine ⟨Υ_std_inv w, hPL_std.2.2.2.1 hw, ?_⟩
    dsimp only [α_hat]
    rw [hPL_std.2.2.2.2.2 w hw, hw_eq, hPL_pole.2.2.2.2.1 z hz]

  have hImg_φ : φ '' closedCube3 1 = U := by
    dsimp only [φ]
    rw [Set.image_comp, hImg_α]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      intro i
      change |(y₀ i + ρ * z i) - y₀ i| ≤ ρ
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ_pos]
      exact mul_le_of_le_one_right (le_of_lt hρ_pos) (hz i)
    · intro hy
      let z : R3 := ρ⁻¹ • (y - y₀)
      have hz : z ∈ closedCube3 1 := by
        intro i
        change |ρ⁻¹ * (y i - y₀ i)| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hρ_pos)]
        exact (inv_mul_le_iff₀ hρ_pos).mpr (by linarith [hy i])
      refine ⟨z, hz, ?_⟩
      dsimp only [A_ρ, z]
      rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, add_sub_cancel]

  obtain ⟨φ_inv, hPA_φinv_raw, hLeft_φ, hRight_φ_raw⟩ :=
    hCollarInv (closedCube3 1) φ hComp_Cube1 hPA_φ hInj_φ
  have hPA_φinv : IsPiecewiseAffineMapOn U φ_inv := by
    rwa [hImg_φ] at hPA_φinv_raw
  have hRight_φ : ∀ y ∈ U, φ (φ_inv y) = y := by
    rwa [hImg_φ] at hRight_φ_raw
  have hMaps_φ : Set.MapsTo φ (closedCube3 1) U := by
    intro x hx
    rw [← hImg_φ]
    exact Set.mem_image_of_mem φ hx
  have hMaps_φinv : Set.MapsTo φ_inv U (closedCube3 1) := by
    intro y hy
    rw [← hImg_φ] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [hLeft_φ x hx]
    exact hx
  have hPL_φ : IsPLHomeoOn (closedCube3 1) U φ φ_inv :=
    ⟨hPA_φ, hPA_φinv, hMaps_φ, hMaps_φinv, hLeft_φ, hRight_φ⟩

  have hNorm_α : ∀ x ∈ closedCube3 1, bdryCubeNorm (α_hat x) = bdryCubeNorm x := by
    intro x hx
    have h1 := hNorm_pole (α_hat x) (hMaps_α hx)
    have h2 : Υ_pole (α_hat x) = Ψ_hat (Υ_std x) :=
      hPL_pole.2.2.2.2.2 _ (hMaps_2 hx)
    rw [h2, hNorm_hat _ (hPL_std.2.2.1 hx), hNorm_std x hx] at h1
    linarith

  have hα0 : α_hat 0 = 0 := by
    have h0_mem : (0 : R3) ∈ closedCube3 1 := fun _ => by simp
    have hN0 : bdryCubeNorm (α_hat 0) = 0 := by
      rw [hNorm_α 0 h0_mem, (hNorm_eq_zero_iff 0).mpr rfl]
    exact (hNorm_eq_zero_iff _).mp hN0

  have hφ0 : φ 0 = y₀ := by
    change y₀ + ρ • α_hat 0 = y₀
    rw [hα0, smul_zero, add_zero]

  have hImg_open_α : α_hat '' openCube3 1 = openCube3 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_closed : x ∈ closedCube3 1 := fun i => le_of_lt (hx i)
      rw [hOpenCube_iff, hNorm_α x hx_closed]
      exact (hOpenCube_iff 1 x).mp hx
    · intro hz
      have hz_closed : z ∈ closedCube3 1 := fun i => le_of_lt (hz i)
      rw [← hImg_α] at hz_closed
      rcases hz_closed with ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rw [hOpenCube_iff, ← hNorm_α x hx]
      exact (hOpenCube_iff 1 (α_hat x)).mp hz

  have hφ_open : φ '' openCube3 1 = {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ} := by
    dsimp only [φ]
    rw [Set.image_comp, hImg_open_α]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      intro i
      change |(y₀ i + ρ * z i) - y₀ i| < ρ
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ_pos]
      exact mul_lt_of_lt_one_right hρ_pos (hz i)
    · intro hy
      let z : R3 := ρ⁻¹ • (y - y₀)
      have hz : z ∈ openCube3 1 := by
        intro i
        change |ρ⁻¹ * (y i - y₀ i)| < 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hρ_pos)]
        exact (inv_mul_lt_iff₀ hρ_pos).mpr (by linarith [hy i])
      refine ⟨z, hz, ?_⟩
      dsimp only [A_ρ, z]
      rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul, add_sub_cancel]

  have hΥ_α : ∀ x ∈ closedCube3 1, Υ_pole (α_hat x) = Ψ_hat (Υ_std x) :=
    fun x hx => hPL_pole.2.2.2.2.2 (Ψ_hat (Υ_std x)) (hMaps_2 hx)

  have hRay_α : ∀ x' ∈ plCubeBdry 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      α_hat (r • x') = r • α_hat x' := by
    intro x' hx' r hr
    have hαx'_bdry : α_hat x' ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff, hNorm_α x' hx'.1]
      exact (hBdryCube_iff 1 x').mp hx'
    have hrα_mem : r • α_hat x' ∈ closedCube3 1 := by
      rw [hCube_iff, hNorm_smul r hr.1, (hBdryCube_iff 1 _).mp hαx'_bdry, mul_one]
      exact hr.2
    have hΥx'_bdry3 : Υ_std x' ∈ plCubeBdry 3 := by
      rw [hBdryCube_iff, hNorm_std x' hx'.1, (hBdryCube_iff 1 x').mp hx', mul_one]
    have hEqPole : Υ_pole (r • α_hat x') = Ψ_hat (Υ_std (r • x')) := by
      calc Υ_pole (r • α_hat x')
          = r • Υ_pole (α_hat x') := hRay_pole (α_hat x') hαx'_bdry r hr
        _ = r • Ψ_hat (Υ_std x') := by rw [hΥ_α x' hx'.1]
        _ = Ψ_hat (r • Υ_std x') := (hRay_hat (Υ_std x') hΥx'_bdry3 r hr).symm
        _ = Ψ_hat (Υ_std (r • x')) := by rw [hRay_std x' hx' r hr]
    calc α_hat (r • x')
        = Υ_pole_inv (Ψ_hat (Υ_std (r • x'))) := rfl
      _ = Υ_pole_inv (Υ_pole (r • α_hat x')) := by rw [← hEqPole]
      _ = r • α_hat x' := hPL_pole.2.2.2.2.1 _ hrα_mem

  have hBdryHemi : ∀ x' ∈ plCubeBdry 1, y₀ + ρ • α_hat x' ∈ M ↔ 0 ≤ x' 2 := by
    intro x' hx'
    have hαx'_bdry : α_hat x' ∈ plCubeBdry 1 := by
      rw [hBdryCube_iff, hNorm_α x' hx'.1]
      exact (hBdryCube_iff 1 x').mp hx'
    rw [hBdryM_iff (α_hat x') hαx'_bdry, hΥ_α x' hx'.1]
    constructor
    · rintro ⟨p, hp_D, hΨeq⟩
      let z : R3 := Υ_std x'
      have hz_bdry3 : z ∈ plCubeBdry 3 := by
        rw [hBdryCube_iff, hNorm_std x' hx'.1, (hBdryCube_iff 1 x').mp hx', mul_one]
      have hz2_eq : z 2 = 3 := by
        have hz2_le : z 2 ≤ 3 := (abs_le.mp (hz_bdry3.1 2)).2
        rcases lt_or_eq_of_le hz2_le with hlt | heq
        · exfalso
          have hFix : Ψ_hat z = z := hLow_hat z hz_bdry3 hlt
          have hEq2 : (Ψ_hat z) 2 = (bdryLiftTop3 p) 2 := congrArg (fun v : R3 => v 2) hΨeq
          rw [hFix, (hLiftTop_coords p).2.2] at hEq2
          linarith
        · exact heq
      let p₀ : ℝ × ℝ := (z 0, z 1)
      have hp₀_sq3 : p₀ ∈ closedSquare2 3 := ⟨hz_bdry3.1 0, hz_bdry3.1 1⟩
      have hz_lift : z = bdryLiftTop3 p₀ := by
        ext i
        fin_cases i
        · exact (hLiftTop_coords p₀).1.symm
        · exact (hLiftTop_coords p₀).2.1.symm
        · exact hz2_eq.trans (hLiftTop_coords p₀).2.2.symm
      have hΨp₀ : Ψ_2D p₀ = p := by
        apply hLiftTop_inj
        rw [← hLift_hat p₀ hp₀_sq3, ← hz_lift]
        exact hΨeq
      have hp₀_in_img : Ψ_2D p₀ ∈ Ψ_2D '' closedSquare2 (3 / 2) := by
        rw [hImgSq_Ψ2D, hΨp₀]
        exact hp_D
      rcases hp₀_in_img with ⟨p₁, hp₁_32, hp₁_eq⟩
      have hp₁_sq3 : p₁ ∈ closedSquare2 3 :=
        ⟨le_trans hp₁_32.1 (by norm_num), le_trans hp₁_32.2 (by norm_num)⟩
      have hp₀_eq_p₁ : p₀ = p₁ := hBij_Ψ2D.injOn hp₀_sq3 hp₁_sq3 hp₁_eq.symm
      rw [hHemi_std x' hx']
      exact ⟨p₀, hp₀_eq_p₁ ▸ hp₁_32, hz_lift⟩
    · intro hx'2
      obtain ⟨p₀, hp₀_32, hz_eq⟩ := (hHemi_std x' hx').mp hx'2
      have hp₀_sq3 : p₀ ∈ closedSquare2 3 :=
        ⟨le_trans hp₀_32.1 (by norm_num), le_trans hp₀_32.2 (by norm_num)⟩
      refine ⟨Ψ_2D p₀, ?_, ?_⟩
      · rw [← hImgSq_Ψ2D]
        exact Set.mem_image_of_mem _ hp₀_32
      · rw [hz_eq, hLift_hat p₀ hp₀_sq3]

  have hCubeM_iff : ∀ x ∈ closedCube3 1, φ x ∈ M ↔ 0 ≤ x 2 := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [hφ0]
      exact ⟨fun _ => by simp, fun _ => hy₀_M⟩
    · let r : ℝ := bdryCubeNorm x
      have hr_pos : 0 < r :=
        lt_of_le_of_ne (hNorm_nonneg x)
          (Ne.symm (fun hr0 => hx0 ((hNorm_eq_zero_iff x).mp hr0)))
      have hr_le : r ≤ 1 := (hCube_iff 1 x).mp hx
      let x' : R3 := r⁻¹ • x
      have hx'_bdry : x' ∈ plCubeBdry 1 := by
        rw [hBdryCube_iff, hNorm_smul r⁻¹ (le_of_lt (inv_pos.mpr hr_pos))]
        exact inv_mul_cancel₀ hr_pos.ne'
      have hrx' : r • x' = x := by
        dsimp only [x']
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      have hα_ray : α_hat x = r • α_hat x' := by
        conv_lhs => rw [← hrx']
        exact hRay_α x' hx'_bdry r ⟨le_of_lt hr_pos, hr_le⟩
      have hαx'_norm : bdryCubeNorm (α_hat x') = 1 := by
        rw [hNorm_α x' hx'_bdry.1]
        exact (hBdryCube_iff 1 x').mp hx'_bdry
      have hrα_norm : bdryCubeNorm (r • α_hat x') = r := by
        rw [hNorm_smul r (le_of_lt hr_pos), hαx'_norm, mul_one]
      have hrα_mem : r • α_hat x' ∈ closedCube3 1 := by
        rw [hCube_iff, hrα_norm]
        exact hr_le
      have hrα_ne : r • α_hat x' ≠ 0 := by
        intro h0
        have hN0 : bdryCubeNorm (r • α_hat x') = 0 := (hNorm_eq_zero_iff _).mpr h0
        rw [hrα_norm] at hN0
        exact hr_pos.ne' hN0
      have hrα_unit : (bdryCubeNorm (r • α_hat x'))⁻¹ • (r • α_hat x') = α_hat x' := by
        rw [hrα_norm, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
      change y₀ + ρ • α_hat x ∈ M ↔ 0 ≤ x 2
      rw [hα_ray, hCone_M (r • α_hat x') hrα_mem hrα_ne, hrα_unit, hBdryHemi x' hx'_bdry]
      change 0 ≤ r⁻¹ * x 2 ↔ 0 ≤ x 2
      exact mul_nonneg_iff_of_pos_left (inv_pos.mpr hr_pos)

  have hInter_M : U ∩ M = φ '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} := by
    ext y
    constructor
    · rintro ⟨hyU, hyM⟩
      rw [← hImg_φ] at hyU
      rcases hyU with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, (hCubeM_iff x hx).mp hyM⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩
      exact ⟨hMaps_φ hx, (hCubeM_iff x hx).mpr hx2⟩

  exact ⟨ρ, φ, φ_inv, hρ_pos, hρ_lt, hU_sub_Osup, hPL_φ, hφ0, hφ_open, hInter_M⟩


theorem lattice_pa4_comp_farkas_and_proj3 (hFarkas : ∀ (K : Set R3) (F : R3 → R3),
      IsCompact K → K.Nonempty → IsPiecewiseAffineMapOn K F →
      ∃ (cells_b : List PolyCell3) (M : ℝ) (w : Fin 3 → PolyCell3 → R3)
        (c : Fin 3 → PolyCell3 → ℝ),
        cells_b ≠ [] ∧ 0 ≤ M ∧
        K = {x : R3 | ∃ H ∈ cells_b, x ∈ polyCellSet H} ∧
        ∀ i : Fin 3, ∀ y ∈ K,
          (∀ H ∈ cells_b, F y i ≤ inner ℝ (w i H) y + c i H + M * cellDist H y) ∧
          (∃ H₀ ∈ cells_b, cellDist H₀ y = 0 ∧ F y i = inner ℝ (w i H₀) y + c i H₀))
    (hGPA_aff : ∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c))
    (hGPA_smul : ∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x))
    (hGPA_bin : ∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) ∧
      IsGlobalPA (fun x => f x - g x) ∧
      IsGlobalPA (fun x => max (f x) (g x)) ∧
      IsGlobalPA (fun x => min (f x) (g x)))
    (hGPA_vec : ∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x))) :
    (∀ g : R3 × ℝ → ℝ, IsLatticePA4 g → Continuous g) ∧
    (∀ (F : R3 × ℝ → R3 × ℝ) (g : R3 × ℝ → ℝ),
      IsLatticePA4Vec F → IsLatticePA4 g → IsLatticePA4 (fun q => g (F q))) ∧
    (∀ (K : Set R3) (F : R3 → R3),
      IsCompact K → K.Nonempty → IsPiecewiseAffineMapOn K F →
      ∃ F_ext : R3 → R3,
        Set.EqOn F_ext F K ∧
        ∀ i : Fin 3, IsLatticePA4 (fun q => F_ext q.1 i)) ∧
    (∀ (X : Set R3) (cells_X : List PolyCell3) (G : R3 × ℝ → R3 × ℝ),
      IsPolyCellPartition X cells_X →
      IsLatticePA4Vec G →
      IsPiecewiseAffineMapOn X (fun x => (G (x, 0)).1)) :=
by
  have hMkR3_eq : ∀ u : R3, BraidClosure.mkR3 (u 0) (u 1) (u 2) = u := by
    intro u
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hMkR3_i : ∀ (f : Fin 3 → ℝ) (i : Fin 3),
      BraidClosure.mkR3 (f 0) (f 1) (f 2) i = f i := by
    intro f i
    fin_cases i <;> simp [BraidClosure.mkR3]
  have hCont : ∀ g : R3 × ℝ → ℝ, IsLatticePA4 g → Continuous g := by
    intro g hg
    induction hg with
    | aff w a c =>
      have h1 : Continuous (fun q : R3 × ℝ => inner ℝ w q.1) :=
        Continuous.inner (continuous_const : Continuous fun _ : R3 × ℝ => w) continuous_fst
      have h2 : Continuous (fun q : R3 × ℝ => a * q.2) :=
        continuous_const.mul continuous_snd
      exact (h1.add h2).add continuous_const
    | smul r _ ih => exact continuous_const.mul ih
    | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
    | sub _ _ ih₁ ih₂ => exact ih₁.sub ih₂
    | max _ _ ih₁ ih₂ => exact ih₁.max ih₂
    | min _ _ ih₁ ih₂ => exact ih₁.min ih₂
  have hComp : ∀ (F : R3 × ℝ → R3 × ℝ) (g : R3 × ℝ → ℝ),
      IsLatticePA4Vec F → IsLatticePA4 g → IsLatticePA4 (fun q => g (F q)) := by
    intro F g hF hg
    induction hg with
    | aff w a c =>
      have hEq : (fun q : R3 × ℝ => inner ℝ w (F q).1 + a * (F q).2 + c) =
          (fun q : R3 × ℝ =>
            (((w 0 * (F q).1 0 + w 1 * (F q).1 1) + w 2 * (F q).1 2) + a * (F q).2) +
              (inner ℝ (0 : R3) q.1 + 0 * q.2 + c)) := by
        funext q
        rw [PiLp.inner_apply, Fin.sum_univ_three, inner_zero_left]
        simp
        ring
      rw [hEq]
      exact IsLatticePA4.add
        (IsLatticePA4.add
          (IsLatticePA4.add
            (IsLatticePA4.add
              (IsLatticePA4.smul (w 0) (hF.1 0))
              (IsLatticePA4.smul (w 1) (hF.1 1)))
            (IsLatticePA4.smul (w 2) (hF.1 2)))
          (IsLatticePA4.smul a hF.2))
        (IsLatticePA4.aff 0 0 c)
    | smul r _ ih => exact IsLatticePA4.smul r ih
    | add _ _ ih₁ ih₂ => exact IsLatticePA4.add ih₁ ih₂
    | sub _ _ ih₁ ih₂ => exact IsLatticePA4.sub ih₁ ih₂
    | max _ _ ih₁ ih₂ => exact IsLatticePA4.max ih₁ ih₂
    | min _ _ ih₁ ih₂ => exact IsLatticePA4.min ih₁ ih₂
  have hPA4_cellDist : ∀ H : PolyCell3, IsLatticePA4 (fun q : R3 × ℝ => cellDist H q.1) := by
    intro H
    induction H with
    | nil =>
      have hEq : (fun q : R3 × ℝ => cellDist [] q.1) =
          (fun q : R3 × ℝ => inner ℝ (0 : R3) q.1 + 0 * q.2 + 0) := by
        funext q
        simp [cellDist]
      rw [hEq]
      exact IsLatticePA4.aff 0 0 0
    | cons p H' ih =>
      have hAff : IsLatticePA4 (fun q : R3 × ℝ => inner ℝ p.1 q.1 - p.2) := by
        have hEq : (fun q : R3 × ℝ => inner ℝ p.1 q.1 - p.2) =
            (fun q : R3 × ℝ => inner ℝ p.1 q.1 + 0 * q.2 + (-p.2)) := by
          funext q
          ring
        rw [hEq]
        exact IsLatticePA4.aff p.1 0 (-p.2)
      exact IsLatticePA4.max hAff ih
  have hLift : ∀ (K : Set R3) (F : R3 → R3),
      IsCompact K → K.Nonempty → IsPiecewiseAffineMapOn K F →
      ∃ F_ext : R3 → R3,
        Set.EqOn F_ext F K ∧
        ∀ i : Fin 3, IsLatticePA4 (fun q => F_ext q.1 i) := by
    intro K F hComp hNe hPA
    obtain ⟨cells_b, M, w, c, hNe_cells, _, _, hEnv⟩ := hFarkas K F hComp hNe hPA
    obtain ⟨H_hd, H_tl, rfl⟩ := List.exists_cons_of_ne_nil hNe_cells
    let term : Fin 3 → PolyCell3 → R3 → ℝ :=
      fun i H y => inner ℝ (w i H) y + c i H + M * cellDist H y
    have hPA4_term : ∀ (i : Fin 3) (H : PolyCell3),
        IsLatticePA4 (fun q : R3 × ℝ => term i H q.1) := by
      intro i H
      have hEq : (fun q : R3 × ℝ => term i H q.1) =
          (fun q : R3 × ℝ =>
            (inner ℝ (w i H) q.1 + 0 * q.2 + c i H) + M * cellDist H q.1) := by
        funext q
        dsimp only [term]
        ring
      rw [hEq]
      exact IsLatticePA4.add
        (IsLatticePA4.aff (w i H) 0 (c i H))
        (IsLatticePA4.smul M (hPA4_cellDist H))
    let foldMin : Fin 3 → List PolyCell3 → R3 → ℝ :=
      fun i L y => L.foldr (fun H acc => min (term i H y) acc) (term i H_hd y)
    have hPA4_fold : ∀ (i : Fin 3) (L : List PolyCell3),
        IsLatticePA4 (fun q : R3 × ℝ => foldMin i L q.1) := by
      intro i L
      induction L with
      | nil => exact hPA4_term i H_hd
      | cons H₁ L' ih => exact IsLatticePA4.min (hPA4_term i H₁) ih
    have hFold_ge : ∀ (i : Fin 3) (y : R3) (v : ℝ) (L : List PolyCell3),
        (∀ H ∈ H_hd :: L, v ≤ term i H y) → v ≤ foldMin i L y := by
      intro i y v L
      induction L with
      | nil =>
        intro hb
        exact hb H_hd List.mem_cons_self
      | cons H₁ L' ih =>
        intro hb
        refine le_min (hb H₁ (List.mem_cons_of_mem H_hd List.mem_cons_self)) (ih ?_)
        intro H hH
        rcases List.mem_cons.mp hH with hEqH | hL'
        · rw [hEqH]; exact hb H_hd List.mem_cons_self
        · exact hb H (List.mem_cons_of_mem H_hd (List.mem_cons_of_mem H₁ hL'))
    have hFold_le : ∀ (i : Fin 3) (y : R3) (L : List PolyCell3) (H₀ : PolyCell3),
        H₀ ∈ H_hd :: L → foldMin i L y ≤ term i H₀ y := by
      intro i y L
      induction L with
      | nil =>
        intro H₀ hH₀
        rcases List.mem_cons.mp hH₀ with hEqH | hNil
        · rw [hEqH]
          exact le_rfl
        · cases hNil
      | cons H₁ L' ih =>
        intro H₀ hH₀
        rcases List.mem_cons.mp hH₀ with hEqH | hRest
        · rw [hEqH]; exact le_trans (min_le_right _ _) (ih H_hd List.mem_cons_self)
        · rcases List.mem_cons.mp hRest with hEq1 | hL'
          · rw [hEq1]; exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (ih H₀ (List.mem_cons_of_mem H_hd hL'))
    let F_ext : R3 → R3 := fun y =>
      BraidClosure.mkR3 (foldMin 0 H_tl y) (foldMin 1 H_tl y) (foldMin 2 H_tl y)
    refine ⟨F_ext, ?_, ?_⟩
    · intro y hy
      have hCoordEq : ∀ i : Fin 3, foldMin i H_tl y = F y i := by
        intro i
        obtain ⟨hLow, H₀, hH₀_mem, hDist0, hVal0⟩ := hEnv i y hy
        have hGe : F y i ≤ foldMin i H_tl y := hFold_ge i y (F y i) H_tl hLow
        have hTerm0 : term i H₀ y = F y i := by
          dsimp only [term]
          rw [hDist0, mul_zero, add_zero, hVal0]
        have hLe : foldMin i H_tl y ≤ F y i := by
          rw [← hTerm0]
          exact hFold_le i y H_tl H₀ hH₀_mem
        exact le_antisymm hLe hGe
      dsimp only [F_ext]
      rw [hCoordEq 0, hCoordEq 1, hCoordEq 2]
      exact hMkR3_eq (F y)
    · intro i
      have hEq : (fun q : R3 × ℝ => F_ext q.1 i) = (fun q => foldMin i H_tl q.1) := by
        funext q
        exact hMkR3_i (fun j => foldMin j H_tl q.1) i
      rw [hEq]
      exact hPA4_fold i H_tl
  have hSlice : ∀ g : R3 × ℝ → ℝ, IsLatticePA4 g → IsGlobalPA (fun x : R3 => g (x, 0)) := by
    intro g hg
    induction hg with
    | aff w a c =>
      have hEq : (fun x : R3 => inner ℝ w (x, (0 : ℝ)).1 + a * (x, (0 : ℝ)).2 + c) =
          (fun x : R3 => inner ℝ w x + c) := by
        funext x
        simp
      rw [hEq]
      exact hGPA_aff w c
    | smul r _ ih => exact hGPA_smul r _ ih
    | add _ _ ih₁ ih₂ => exact (hGPA_bin _ _ ih₁ ih₂).1
    | sub _ _ ih₁ ih₂ => exact (hGPA_bin _ _ ih₁ ih₂).2.1
    | max _ _ ih₁ ih₂ => exact (hGPA_bin _ _ ih₁ ih₂).2.2.1
    | min _ _ ih₁ ih₂ => exact (hGPA_bin _ _ ih₁ ih₂).2.2.2
  have hProj : ∀ (X : Set R3) (cells_X : List PolyCell3) (G : R3 × ℝ → R3 × ℝ),
      IsPolyCellPartition X cells_X →
      IsLatticePA4Vec G →
      IsPiecewiseAffineMapOn X (fun x => (G (x, 0)).1) := by
    intro X cells_X G hPart hG
    have hPA_mk : IsPiecewiseAffineMapOn X
        (fun x : R3 => BraidClosure.mkR3 ((G (x, 0)).1 0) ((G (x, 0)).1 1) ((G (x, 0)).1 2)) :=
      hGPA_vec X cells_X
        (fun x => (G (x, 0)).1 0)
        (fun x => (G (x, 0)).1 1)
        (fun x => (G (x, 0)).1 2)
        hPart
        (hSlice (fun q => (G q).1 0) (hG.1 0))
        (hSlice (fun q => (G q).1 1) (hG.1 1))
        (hSlice (fun q => (G q).1 2) (hG.1 2))
    have hEq : (fun x : R3 =>
        BraidClosure.mkR3 ((G (x, 0)).1 0) ((G (x, 0)).1 1) ((G (x, 0)).1 2)) =
        (fun x : R3 => (G (x, 0)).1) := by
      funext x
      exact hMkR3_eq (G (x, 0)).1
    rwa [hEq] at hPA_mk
  exact ⟨hCont, hComp, hLift, hProj⟩


theorem sq_tube_tri_surf_proj_shell_pa (hGPA_aff : ∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c))
    (hGPA_smul : ∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x))
    (hGPA_bin : ∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) ∧
      IsGlobalPA (fun x => f x - g x) ∧
      IsGlobalPA (fun x => max (f x) (g x)) ∧
      IsGlobalPA (fun x => min (f x) (g x)))
    (hGPA_vec : ∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)))
    (c₁ c_cut r₀ ε σ : ℝ) (p : ℝ × ℝ)
    (domTris : List AnnTri3) (f_A : R3 → R3)
    (hccut_pos : 0 < c_cut)
    (hccut_le : c_cut ≤ c₁)
    (hr₀_pos : 0 < r₀)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ r₀ / 4)
    (hσ : σ = 1 ∨ σ = -1)
    (hPA_f : IsPAOnTriSurf domTris (sqTubeDom c₁ p r₀) f_A) :
    let S_mid : Set R3 := sqTubeHalfShellDom c_cut p r₀ ε σ
    IsCompact S_mid ∧
    S_mid.Nonempty ∧
    (∃ cells_mid : List PolyCell3, IsPolyCellPartition S_mid cells_mid) ∧
    IsPiecewiseAffineMapOn S_mid (fun x => f_A (annSqTubeProj p r₀ x)) :=
by
  classical
  let S_mid : Set R3 := sqTubeHalfShellDom c_cut p r₀ ε σ

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B _ hle
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i; have hi := hle i; have h0 : 0 ≤ |u i| := abs_nonneg _; nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith

  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let B₀ : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B₀)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x B₀ (le_max_right B 0) (fun i => le_trans (hx i) (le_max_left B 0))
  have hClosedBox : ∀ a b : R3, IsClosed (closedBox3 a b) := by
    intro a b
    have hEq : closedBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i ≤ x i} ∩ {x : R3 | x i ≤ b i}) := by
      ext x; simp [closedBox3]
    rw [hEq]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (hCont_coord i)).inter
        (isClosed_le (hCont_coord i) continuous_const)
  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, ({x : R3 | a i < x i} ∩ {x : R3 | x i < b i}) := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)
  have hCompactBox : ∀ a b : R3, IsCompact (closedBox3 a b) := by
    intro a b
    let B : ℝ := max (max (|a 0|) (|b 0|)) (max (max (|a 1|) (|b 1|)) (max (|a 2|) (|b 2|)))
    refine IsCompact.of_isClosed_subset (hCompactCube B) (hClosedBox a b) ?_
    intro x hx i
    have hxi := hx i
    have ha_le : |a i| ≤ B := by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hb_le : |b i| ≤ B := by
      fin_cases i
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha_le).1], by linarith [(abs_le.mp hb_le).2]⟩
  have hBoxCellSet : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, closedBox3, Set.mem_ofPred_eq]
    have hInner : ∀ (d₀ d₁ d₂ : ℝ),
        inner ℝ (BraidClosure.mkR3 d₀ d₁ d₂) x = d₀ * x 0 + d₁ * x 1 + d₂ * x 2 := by
      intro d₀ d₁ d₂
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change x 0 * d₀ + x 1 * d₁ + x 2 * d₂ = d₀ * x 0 + d₁ * x 1 + d₂ * x 2
      ring
    simp only [hInner]
    constructor
    · rintro ⟨h0b, h0a, h1b, h1a, h2b, h2a⟩ i
      fin_cases i <;> dsimp <;> constructor <;> linarith
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hIntBox : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      interior (closedBox3 a b) = openBox3 a b ∧ (openBox3 a b).Nonempty := by
    intro a b hab
    refine ⟨?_, ?_⟩
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        intro i
        let v : R3 := WithLp.toLp 2 (fun j : Fin 3 => if j = i then δ / 4 else 0)
        have hv_norm : ‖v‖ < δ := by
          have hv_le : ‖v‖ ≤ 2 * (δ / 4) := by
            refine hNorm_le_two_sup v (δ / 4) (by linarith) (fun j => ?_)
            change |if j = i then δ / 4 else 0| ≤ δ / 4
            split_ifs
            · rw [abs_of_pos (by linarith)]
            · rw [abs_zero]; linarith
          linarith
        have h_plus : x + v ∈ closedBox3 a b :=
          interior_subset (hBall (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
        have h_minus : x - v ∈ closedBox3 a b :=
          interior_subset (hBall (by
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
        have hvi : v i = δ / 4 := by change (if i = i then δ / 4 else 0) = δ / 4; simp
        have h1 : a i ≤ (x - v) i := (h_minus i).1
        have h2 : (x + v) i ≤ b i := (h_plus i).2
        change a i ≤ x i - v i at h1; change x i + v i ≤ b i at h2
        rw [hvi] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · exact interior_maximal (fun x hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩) (hOpenBox a b)
    · refine ⟨(1 / 2 : ℝ) • (a + b), fun i => ?_⟩
      have hi := hab i
      change a i < (1 / 2 : ℝ) * (a i + b i) ∧ (1 / 2 : ℝ) * (a i + b i) < b i
      exact ⟨by linarith, by linarith⟩

  have hFrameSlab : ∀ (a₀ b₀ : ℝ) (q : ℝ × ℝ) (r₁ r₂ : ℝ),
      a₀ < b₀ → 0 < r₁ → r₁ < r₂ →
      let S := {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧
        r₁ ≤ max (|x 1 - q.1|) (|x 2 - q.2|) ∧
        max (|x 1 - q.1|) (|x 2 - q.2|) ≤ r₂}
      IsCompact S ∧ ∃ cells : List PolyCell3, IsPolyCellPartition S cells := by
    intro a₀ b₀ q r₁ r₂ _ _ _
    let loF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 a₀ (q.1 + r₁) (q.2 - r₂)
      | 1 => BraidClosure.mkR3 a₀ (q.1 - r₂) (q.2 - r₂)
      | 2 => BraidClosure.mkR3 a₀ (q.1 - r₁) (q.2 + r₁)
      | _ => BraidClosure.mkR3 a₀ (q.1 - r₁) (q.2 - r₂)
    let hiF : Fin 4 → R3 := fun k =>
      match k.val with
      | 0 => BraidClosure.mkR3 b₀ (q.1 + r₂) (q.2 + r₂)
      | 1 => BraidClosure.mkR3 b₀ (q.1 - r₁) (q.2 + r₂)
      | 2 => BraidClosure.mkR3 b₀ (q.1 + r₁) (q.2 + r₂)
      | _ => BraidClosure.mkR3 b₀ (q.1 + r₁) (q.2 - r₁)
    let L4 : List (Fin 4) := List.finRange 4
    have hNd : L4.Nodup := List.nodup_finRange 4
    have hLt : ∀ k ∈ L4, ∀ i : Fin 3, loF k i < hiF k i := by
      intro k _ i
      fin_cases k <;> fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> linarith
    have hDisj : ∀ k₁ ∈ L4, ∀ k₂ ∈ L4, k₁ ≠ k₂ →
        Disjoint (openBox3 (loF k₁) (hiF k₁)) (openBox3 (loF k₂) (hiF k₂)) := by
      intro k₁ _ k₂ _ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hx1_1 := hx₁ 1; have hx1_2 := hx₁ 2; have hx2_1 := hx₂ 1; have hx2_2 := hx₂ 2
      fin_cases k₁ <;> fin_cases k₂ <;>
        simp [loF, hiF, BraidClosure.mkR3] at hne hx1_1 hx1_2 hx2_1 hx2_2 <;> linarith
    have hCompUnion : IsCompact {x : R3 | ∃ k ∈ L4, x ∈ closedBox3 (loF k) (hiF k)} := by
      have hInd : ∀ L : List (Fin 4),
          IsCompact {x : R3 | ∃ k ∈ L, x ∈ closedBox3 (loF k) (hiF k)} := by
        intro L
        induction L with
        | nil =>
          have hEq0 : {x : R3 | ∃ k ∈ ([] : List (Fin 4)), x ∈ closedBox3 (loF k) (hiF k)} = ∅ := by
            ext x; simp
          rw [hEq0]; exact isCompact_empty
        | cons a as ih =>
          have hEqC : {x : R3 | ∃ k ∈ a :: as, x ∈ closedBox3 (loF k) (hiF k)} =
              closedBox3 (loF a) (hiF a) ∪ {x : R3 | ∃ k ∈ as, x ∈ closedBox3 (loF k) (hiF k)} := by
            ext x; simp [List.mem_cons, or_and_right, exists_or]
          rw [hEqC]
          exact (hCompactBox (loF a) (hiF a)).union ih
      exact hInd L4
    have hPartUnion : IsPolyCellPartition {x : R3 | ∃ k ∈ L4, x ∈ closedBox3 (loF k) (hiF k)}
        (L4.map (fun k => boxPolyCell (loF k) (hiF k))) := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_map.mp hH with ⟨k, hk, rfl⟩
        rw [hBoxCellSet]
        obtain ⟨hIntEq, hNe⟩ := hIntBox (loF k) (hiF k) (hLt k hk)
        rwa [hIntEq]
      · intro i j hij
        have hiL : i.val < L4.length := by simpa using i.isLt
        have hjL : j.val < L4.length := by simpa using j.isLt
        change Disjoint
          (interior (polyCellSet ((L4.map (fun k => boxPolyCell (loF k) (hiF k)))[i.val]'i.isLt)))
          (interior (polyCellSet ((L4.map (fun k => boxPolyCell (loF k) (hiF k)))[j.val]'j.isLt)))
        rw [List.getElem_map, List.getElem_map, hBoxCellSet, hBoxCellSet]
        rw [(hIntBox _ _ (hLt _ (List.getElem_mem hiL))).1,
            (hIntBox _ _ (hLt _ (List.getElem_mem hjL))).1]
        refine hDisj _ (List.getElem_mem hiL) _ (List.getElem_mem hjL) ?_
        intro hEq
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hNd).mp hEq))
      · ext x
        simp only [List.mem_map]
        constructor
        · rintro ⟨k, hk, hx⟩
          exact ⟨boxPolyCell (loF k) (hiF k), ⟨k, hk, rfl⟩, by rwa [hBoxCellSet]⟩
        · rintro ⟨H, ⟨k, hk, rfl⟩, hx⟩
          exact ⟨k, hk, by rwa [← hBoxCellSet]⟩
    have hSetEq : {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧
        r₁ ≤ max (|x 1 - q.1|) (|x 2 - q.2|) ∧
        max (|x 1 - q.1|) (|x 2 - q.2|) ≤ r₂} =
        {x : R3 | ∃ k ∈ L4, x ∈ closedBox3 (loF k) (hiF k)} := by
      ext x
      simp only [L4, List.mem_finRange, true_and]
      constructor
      · rintro ⟨hx0a, hx0b, hM_lo, hM_hi⟩
        have hx1_abs : |x 1 - q.1| ≤ r₂ := le_trans (le_max_left _ _) hM_hi
        have hx2_abs : |x 2 - q.2| ≤ r₂ := le_trans (le_max_right _ _) hM_hi
        rcases abs_le.mp hx1_abs with ⟨hx1_lo, hx1_hi⟩
        rcases abs_le.mp hx2_abs with ⟨hx2_lo, hx2_hi⟩
        by_cases hE : q.1 + r₁ ≤ x 1
        · refine ⟨⟨0, by decide⟩, fun i => ?_⟩
          fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
        · by_cases hW : x 1 ≤ q.1 - r₁
          · refine ⟨⟨1, by decide⟩, fun i => ?_⟩
            fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
          · have hx2_big : r₁ ≤ |x 2 - q.2| := by
              rcases le_max_iff.mp hM_lo with h1 | h2
              · have : |x 1 - q.1| < r₁ := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
              · exact h2
            rcases le_abs.mp hx2_big with hN | hS
            · refine ⟨⟨2, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
            · refine ⟨⟨3, by decide⟩, fun i => ?_⟩
              fin_cases i <;> simp [loF, hiF, BraidClosure.mkR3] <;> exact ⟨by linarith, by linarith⟩
      · rintro ⟨k, hk⟩
        have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
        fin_cases k <;> simp [loF, hiF, BraidClosure.mkR3] at h0 h1 h2
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ x 1 - q.1) (le_trans (le_abs_self _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ -(x 1 - q.1)) (le_trans (neg_le_abs _) (le_max_left _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ x 2 - q.2) (le_trans (le_abs_self _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h0.1, h0.2,
            le_trans (by linarith : r₁ ≤ -(x 2 - q.2)) (le_trans (neg_le_abs _) (le_max_right _ _)),
            max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
    rw [hSetEq]
    exact ⟨hCompUnion, _, hPartUnion⟩

  have hCompPart_Smid : IsCompact S_mid ∧ ∃ cells_mid : List PolyCell3,
      IsPolyCellPartition S_mid cells_mid := by
    rcases hσ with rfl | rfl
    · have hEq : S_mid = {x : R3 | -c_cut ≤ x 0 ∧ x 0 ≤ c_cut ∧
          r₀ ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀ + ε} := by
        ext x
        simp only [S_mid, sqTubeHalfShellDom, one_mul, Set.mem_ofPred_eq, abs_le]
        exact ⟨fun ⟨⟨h0a, h0b⟩, hlo, hhi⟩ => ⟨h0a, h0b, by linarith, by linarith⟩,
          fun ⟨h0a, h0b, hlo, hhi⟩ => ⟨⟨h0a, h0b⟩, by linarith, by linarith⟩⟩
      rw [hEq]
      exact hFrameSlab (-c_cut) c_cut p r₀ (r₀ + ε) (by linarith) hr₀_pos (by linarith)
    · have hEq : S_mid = {x : R3 | -c_cut ≤ x 0 ∧ x 0 ≤ c_cut ∧
          r₀ - ε ≤ max (|x 1 - p.1|) (|x 2 - p.2|) ∧
          max (|x 1 - p.1|) (|x 2 - p.2|) ≤ r₀} := by
        ext x
        simp only [S_mid, sqTubeHalfShellDom, Set.mem_ofPred_eq, abs_le]
        exact ⟨fun ⟨⟨h0a, h0b⟩, hlo, hhi⟩ => ⟨h0a, h0b, by linarith, by linarith⟩,
          fun ⟨h0a, h0b, hlo, hhi⟩ => ⟨⟨h0a, h0b⟩, by linarith, by linarith⟩⟩
      rw [hEq]
      exact hFrameSlab (-c_cut) c_cut p (r₀ - ε) r₀ (by linarith) (by linarith) (by linarith)
  obtain ⟨hComp_Smid, cells_mid, hPart_Smid⟩ := hCompPart_Smid

  have hNe_Smid : S_mid.Nonempty := by
    refine ⟨BraidClosure.mkR3 0 (p.1 + r₀) p.2, ?_, ?_, ?_⟩
    · change |(0 : ℝ)| ≤ c_cut
      rw [abs_zero]; exact le_of_lt hccut_pos
    · change 0 ≤ σ * (max (|p.1 + r₀ - p.1|) (|p.2 - p.2|) - r₀)
      rw [add_sub_cancel_left, sub_self, abs_zero, abs_of_pos hr₀_pos,
          max_eq_left (le_of_lt hr₀_pos), sub_self, mul_zero]
    · change σ * (max (|p.1 + r₀ - p.1|) (|p.2 - p.2|) - r₀) ≤ ε
      rw [add_sub_cancel_left, sub_self, abs_zero, abs_of_pos hr₀_pos,
          max_eq_left (le_of_lt hr₀_pos), sub_self, mul_zero]
      exact le_of_lt hε_pos

  have hPA_proj : IsPiecewiseAffineMapOn S_mid (annSqTubeProj p r₀) := by
    have hGPA_const : ∀ c : ℝ, IsGlobalPA (fun _ => c) := by
      intro c
      have hEq : (fun _ : R3 => c) = (fun x : R3 => inner ℝ (0 : R3) x + c) := by
        funext x; simp
      rw [hEq]; exact hGPA_aff 0 c
    have hGPA_coord : ∀ i : Fin 3, IsGlobalPA (fun x : R3 => x i) := by
      intro i
      let e_i : R3 := BraidClosure.mkR3
        (if i.val = 0 then 1 else 0) (if i.val = 1 then 1 else 0) (if i.val = 2 then 1 else 0)
      have hEq : (fun x : R3 => x i) = (fun x : R3 => inner ℝ e_i x + 0) := by
        funext x
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        fin_cases i <;> simp [e_i, BraidClosure.mkR3]
      rw [hEq]; exact hGPA_aff e_i 0
    have hGPA_neg : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => -f x) :=
      fun {f} hf => by simpa only [neg_one_mul] using hGPA_smul (-1) f hf
    have hGPA_add : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
        IsGlobalPA (fun x => f x + g x) := fun hf hg => (hGPA_bin _ _ hf hg).1
    have hGPA_sub : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
        IsGlobalPA (fun x => f x - g x) := fun hf hg => (hGPA_bin _ _ hf hg).2.1
    have hGPA_max : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
        IsGlobalPA (fun x => max (f x) (g x)) := fun hf hg => (hGPA_bin _ _ hf hg).2.2.1
    have hGPA_min : ∀ {f g : R3 → ℝ}, IsGlobalPA f → IsGlobalPA g →
        IsGlobalPA (fun x => min (f x) (g x)) := fun hf hg => (hGPA_bin _ _ hf hg).2.2.2
    have hGPA_abs : ∀ {f : R3 → ℝ}, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
      intro f hf
      have hEq : (fun x : R3 => |f x|) = (fun x : R3 => max (f x) (-f x)) :=
        funext fun _ => abs_eq_max_neg
      rw [hEq]; exact hGPA_max hf (hGPA_neg hf)
    have hGPA_flarePos : ∀ {M_fn Mp_fn g : R3 → ℝ},
        IsGlobalPA M_fn → IsGlobalPA Mp_fn → IsGlobalPA g →
        IsGlobalPA (fun x => annSqFlarePos (M_fn x) (Mp_fn x) (g x)) := by
      intro M_fn Mp_fn g hM hMp hg
      unfold annSqFlarePos
      exact hGPA_max (hGPA_smul (1 / 2) _ hg)
        (hGPA_min (hGPA_smul 2 _ hg) (hGPA_sub (hGPA_add hg hMp) hM))
    have hGPA_flareCoord : ∀ {M_fn Mp_fn t_fn : R3 → ℝ},
        IsGlobalPA M_fn → IsGlobalPA Mp_fn → IsGlobalPA t_fn →
        IsGlobalPA (fun x => annSqFlareCoord (M_fn x) (Mp_fn x) (t_fn x)) := by
      intro M_fn Mp_fn t_fn hM hMp ht
      unfold annSqFlareCoord
      exact hGPA_sub
        (hGPA_flarePos hM hMp (hGPA_max (hGPA_const 0) ht))
        (hGPA_flarePos hM hMp (hGPA_max (hGPA_const 0) (hGPA_neg ht)))
    let d₁_fn : R3 → ℝ := fun x => x 1 - p.1
    let d₂_fn : R3 → ℝ := fun x => x 2 - p.2
    have hGPA_d₁ : IsGlobalPA d₁_fn := hGPA_sub (hGPA_coord 1) (hGPA_const p.1)
    have hGPA_d₂ : IsGlobalPA d₂_fn := hGPA_sub (hGPA_coord 2) (hGPA_const p.2)
    let M_fn : R3 → ℝ := fun x => max (|d₁_fn x|) (|d₂_fn x|)
    have hGPA_M : IsGlobalPA M_fn := hGPA_max (hGPA_abs hGPA_d₁) (hGPA_abs hGPA_d₂)
    exact hGPA_vec S_mid cells_mid
      (fun x => x 0)
      (fun x => p.1 + annSqFlareCoord (M_fn x) r₀ (d₁_fn x))
      (fun x => p.2 + annSqFlareCoord (M_fn x) r₀ (d₂_fn x))
      hPart_Smid
      (hGPA_coord 0)
      (hGPA_add (hGPA_const p.1) (hGPA_flareCoord hGPA_M (hGPA_const r₀) hGPA_d₁))
      (hGPA_add (hGPA_const p.2) (hGPA_flareCoord hGPA_M (hGPA_const r₀) hGPA_d₂))

  have hMaps_proj : Set.MapsTo (annSqTubeProj p r₀) S_mid (sqTubeDom c₁ p r₀) := by
    have hPos_nn : ∀ M₀ Mp t : ℝ, 0 ≤ t → 0 ≤ annSqFlarePos M₀ Mp t := by
      intro M₀ Mp t ht
      unfold annSqFlarePos
      exact le_trans (by linarith) (le_max_left _ _)
    have hPos_zero : ∀ M₀ Mp : ℝ, annSqFlarePos M₀ Mp 0 = 0 := by
      intro M₀ Mp
      unfold annSqFlarePos
      have hm : min ((2 : ℝ) * 0) (0 + Mp - M₀) ≤ 0 := le_trans (min_le_left _ _) (by norm_num)
      simpa only [mul_zero] using max_eq_left hm
    have hCoord_abs : ∀ M₀ Mp t : ℝ, |annSqFlareCoord M₀ Mp t| = annSqFlarePos M₀ Mp (|t|) := by
      intro M₀ Mp t
      rcases le_total 0 t with ht | ht
      · have hnn := hPos_nn M₀ Mp t ht
        have heq : annSqFlareCoord M₀ Mp t = annSqFlarePos M₀ Mp t := by
          unfold annSqFlareCoord
          rw [max_eq_right ht, max_eq_left (by linarith : -t ≤ 0), hPos_zero, sub_zero]
        rw [heq, abs_of_nonneg ht, abs_of_nonneg hnn]
      · have hnn := hPos_nn M₀ Mp (-t) (by linarith)
        have heq : annSqFlareCoord M₀ Mp t = -annSqFlarePos M₀ Mp (-t) := by
          unfold annSqFlareCoord
          rw [max_eq_left ht, max_eq_right (by linarith : 0 ≤ -t), hPos_zero, zero_sub]
        rw [heq, abs_neg, abs_of_nonpos ht, abs_of_nonneg hnn]
    intro x ⟨hx0, hlo, hhi⟩
    set M₀ := max (|x 1 - p.1|) (|x 2 - p.2|)
    have hM₀_bounds : r₀ - ε ≤ M₀ ∧ M₀ ≤ r₀ + ε := by
      rcases hσ with rfl | rfl
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hMp_lo : (1 / 2 : ℝ) * M₀ ≤ r₀ := by linarith [hM₀_bounds.2]
    have hMp_hi : r₀ ≤ 2 * M₀ := by linarith [hM₀_bounds.1]
    refine ⟨?_, ?_⟩
    · change |x 0| ≤ c₁
      exact le_trans hx0 hccut_le
    · unfold annSqTubeProj
      rw [hMkR3_1, hMkR3_2, add_sub_cancel_left, add_sub_cancel_left]
      change max (|annSqFlareCoord M₀ r₀ (x 1 - p.1)|)
        (|annSqFlareCoord M₀ r₀ (x 2 - p.2)|) = r₀
      rw [hCoord_abs, hCoord_abs]
      have hMono : ∀ a b : ℝ, a ≤ b → annSqFlarePos M₀ r₀ a ≤ annSqFlarePos M₀ r₀ b := by
        intro a b hab
        unfold annSqFlarePos
        exact max_le_max (by linarith) (min_le_min (by linarith) (by linarith))
      have hAtM : annSqFlarePos M₀ r₀ M₀ = r₀ := by
        unfold annSqFlarePos
        have hsub : M₀ + r₀ - M₀ = r₀ := by ring
        rw [hsub, min_eq_right hMp_hi, max_eq_right hMp_lo]
      rcases le_total (|x 1 - p.1|) (|x 2 - p.2|) with h12 | h21
      · have hM2 : |x 2 - p.2| = M₀ := by dsimp [M₀]; rw [max_eq_right h12]
        rw [max_eq_right (hMono _ _ h12), hM2, hAtM]
      · have hM1 : |x 1 - p.1| = M₀ := by dsimp [M₀]; rw [max_eq_left h21]
        rw [max_eq_left (hMono _ _ h21), hM1, hAtM]

  
  
  
  have hConvCell : ∀ K : PolyCell3, Convex ℝ (polyCellSet K) := by
    intro K x hx y hy α β hα hβ hαβ q hq
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc α * inner ℝ q.1 x + β * inner ℝ q.1 y
        ≤ α * q.2 + β * q.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx q hq) hα)
            (mul_le_mul_of_nonneg_left (hy q hq) hβ)
      _ = (α + β) * q.2 := by ring
      _ = q.2 := by rw [hαβ, one_mul]

  have hTriPolyCell : ∀ d : AnnTri3,
      ¬ Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) →
      ∃ H_d : PolyCell3, polyCellSet H_d = annTriSet d := by
    intro d hNonCol
    let a : R3 := d.1
    let b : R3 := d.2.1
    let c : R3 := d.2.2
    let u : R3 := b - a
    let v : R3 := c - a
    let n : R3 := crossR3 u v
    let D : ℝ := inner ℝ n n
    have hn_ne : n ≠ 0 := by
      intro hn0
      have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := by
        simpa [n, crossR3, BraidClosure.mkR3] using congrArg (fun z : R3 => z 0) hn0
      have hc1 : u 2 * v 0 - u 0 * v 2 = 0 := by
        simpa [n, crossR3, BraidClosure.mkR3] using congrArg (fun z : R3 => z 1) hn0
      have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := by
        simpa [n, crossR3, BraidClosure.mkR3] using congrArg (fun z : R3 => z 2) hn0
      by_cases hu_all : ∀ k : Fin 3, u k = 0
      · have hba : b = a := by
          ext k
          exact sub_eq_zero.mp (hu_all k)
        have hSet : ({d.1, d.2.1, d.2.2} : Set R3) = {a, c} := by
          change ({a, b, c} : Set R3) = {a, c}
          rw [hba, Set.insert_idem]
        exact hNonCol (hSet ▸ collinear_pair ℝ a c)
      · push_neg at hu_all
        obtain ⟨k, huk⟩ := hu_all
        let t : ℝ := v k / u k
        have hv_eq : ∀ j : Fin 3, v j = t * u j := by
          intro j
          have hprod : u k * v j = u j * v k := by
            fin_cases k <;> fin_cases j <;> dsimp <;> linarith
          dsimp only [t]
          rw [div_mul_eq_mul_div, mul_comm (v k) (u j), ← hprod, mul_div_cancel_left₀ _ huk]
        apply hNonCol
        change Collinear ℝ ({a, b, c} : Set R3)
        rw [collinear_iff_of_mem (Set.mem_insert a _)]
        refine ⟨u, ?_⟩
        intro x hx
        rcases hx with rfl | rfl | hxc
        · exact ⟨0, by simp⟩
        · refine ⟨1, ?_⟩
          simp [u]
        · rcases Set.mem_singleton_iff.mp hxc with rfl
          refine ⟨t, ?_⟩
          ext j
          have hj := hv_eq j
          change c j = t * u j + a j
          change c j - a j = t * u j at hj
          linarith
    have hD_pos : 0 < D :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hn_ne))
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hInner3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
      intro x y
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      change y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = x 0 * y 0 + x 1 * y 1 + x 2 * y 2
      ring
    have hD_exp : D = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
      dsimp only [D]
      rw [hInner3]
      ring
    let e_ab : R3 := crossR3 (b - a) n
    let e_bc : R3 := crossR3 (c - b) n
    let e_ca : R3 := crossR3 (a - c) n
    let H_d : PolyCell3 :=
      [(n, inner ℝ n a), (-n, inner ℝ (-n) a),
       (e_ab, inner ℝ e_ab a), (e_bc, inner ℝ e_bc b), (e_ca, inner ℝ e_ca c)]
    refine ⟨H_d, ?_⟩
    have hn0 : n 0 = u 1 * v 2 - u 2 * v 1 := rfl
    have hn1 : n 1 = u 2 * v 0 - u 0 * v 2 := rfl
    have hn2 : n 2 = u 0 * v 1 - u 1 * v 0 := rfl
    have heab0 : e_ab 0 = u 1 * n 2 - u 2 * n 1 := rfl
    have heab1 : e_ab 1 = u 2 * n 0 - u 0 * n 2 := rfl
    have heab2 : e_ab 2 = u 0 * n 1 - u 1 * n 0 := rfl
    have hebc0 : e_bc 0 = (c 1 - b 1) * n 2 - (c 2 - b 2) * n 1 := rfl
    have hebc1 : e_bc 1 = (c 2 - b 2) * n 0 - (c 0 - b 0) * n 2 := rfl
    have hebc2 : e_bc 2 = (c 0 - b 0) * n 1 - (c 1 - b 1) * n 0 := rfl
    have heca0 : e_ca 0 = (-v 1) * n 2 - (-v 2) * n 1 := by
      change (a 1 - c 1) * n 2 - (a 2 - c 2) * n 1 = _; dsimp [v]; ring
    have heca1 : e_ca 1 = (-v 2) * n 0 - (-v 0) * n 2 := by
      change (a 2 - c 2) * n 0 - (a 0 - c 0) * n 2 = _; dsimp [v]; ring
    have heca2 : e_ca 2 = (-v 0) * n 1 - (-v 1) * n 0 := by
      change (a 0 - c 0) * n 1 - (a 1 - c 1) * n 0 = _; dsimp [v]; ring
    apply Set.Subset.antisymm
    · intro y hy
      simp only [polyCellSet, H_d, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, inner_neg_left] at hy
      rcases hy with ⟨hyn_le, hyn_ge, hy_ab, hy_bc, hy_ca⟩
      let z : R3 := y - a
      have hyn_eq : inner ℝ n z = 0 := by
        dsimp only [z]; rw [inner_sub_right]; linarith
      have h_ab_nn : 0 ≤ -inner ℝ e_ab z := by dsimp only [z]; rw [inner_sub_right]; linarith
      have h_bc_nn : 0 ≤ -inner ℝ e_bc (y - b) := by rw [inner_sub_right]; linarith
      have h_ca_nn : 0 ≤ -inner ℝ e_ca (y - c) := by rw [inner_sub_right]; linarith
      let α : ℝ := (-inner ℝ e_bc (y - b)) / D
      let β : ℝ := (-inner ℝ e_ca (y - c)) / D
      let γ : ℝ := (-inner ℝ e_ab z) / D
      have hα0 : 0 ≤ α := div_nonneg h_bc_nn (le_of_lt hD_pos)
      have hβ0 : 0 ≤ β := div_nonneg h_ca_nn (le_of_lt hD_pos)
      have hγ0 : 0 ≤ γ := div_nonneg h_ab_nn (le_of_lt hD_pos)
      have heca_yc : inner ℝ e_ca (y - c) = inner ℝ e_ca z := by
        have hsub : y - c = z - v := by
          ext i; change y i - c i = (y i - a i) - (c i - a i); ring
        have hperp : inner ℝ e_ca v = 0 := by
          rw [hInner3, heca0, heca1, heca2]; ring
        rw [hsub, inner_sub_right, hperp, sub_zero]
      have hebc_yb : -inner ℝ e_bc (y - b) = D - (-inner ℝ e_ca z) - (-inner ℝ e_ab z) := by
        rw [hInner3 e_bc (y - b), hInner3 e_ca z, hInner3 e_ab z, hD_exp]
        have hyb0 : (y - b) 0 = z 0 - u 0 := by change y 0 - b 0 = (y 0 - a 0) - (b 0 - a 0); ring
        have hyb1 : (y - b) 1 = z 1 - u 1 := by change y 1 - b 1 = (y 1 - a 1) - (b 1 - a 1); ring
        have hyb2 : (y - b) 2 = z 2 - u 2 := by change y 2 - b 2 = (y 2 - a 2) - (b 2 - a 2); ring
        have hcb0 : c 0 - b 0 = v 0 - u 0 := by change c 0 - b 0 = (c 0 - a 0) - (b 0 - a 0); ring
        have hcb1 : c 1 - b 1 = v 1 - u 1 := by change c 1 - b 1 = (c 1 - a 1) - (b 1 - a 1); ring
        have hcb2 : c 2 - b 2 = v 2 - u 2 := by change c 2 - b 2 = (c 2 - a 2) - (b 2 - a 2); ring
        rw [hyb0, hyb1, hyb2, hebc0, hebc1, hebc2, hcb0, hcb1, hcb2,
            heca0, heca1, heca2, heab0, heab1, heab2, hn0, hn1, hn2]
        ring
      have hSum : α + β + γ = 1 := by
        dsimp only [α, β, γ]
        rw [heca_yc, hebc_yb, ← add_div, ← add_div]
        have htop : D - -inner ℝ e_ca z - -inner ℝ e_ab z + -inner ℝ e_ca z + -inner ℝ e_ab z = D := by
          ring
        rw [htop, div_self hD_ne]
      have hLagrange : ∀ i : Fin 3,
          (-inner ℝ e_ca z) * u i + (-inner ℝ e_ab z) * v i + inner ℝ n z * n i = D * z i := by
        intro i
        rw [hInner3 e_ca z, hInner3 e_ab z, hInner3 n z, hD_exp,
            heca0, heca1, heca2, heab0, heab1, heab2]
        fin_cases i
        · change -(((-v 1) * n 2 - (-v 2) * n 1) * z 0 + ((-v 2) * n 0 - (-v 0) * n 2) * z 1 +
              ((-v 0) * n 1 - (-v 1) * n 0) * z 2) * u 0 +
            -((u 1 * n 2 - u 2 * n 1) * z 0 + (u 2 * n 0 - u 0 * n 2) * z 1 +
              (u 0 * n 1 - u 1 * n 0) * z 2) * v 0 +
            (n 0 * z 0 + n 1 * z 1 + n 2 * z 2) * n 0 = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * z 0
          rw [hn0, hn1, hn2]; ring
        · change -(((-v 1) * n 2 - (-v 2) * n 1) * z 0 + ((-v 2) * n 0 - (-v 0) * n 2) * z 1 +
              ((-v 0) * n 1 - (-v 1) * n 0) * z 2) * u 1 +
            -((u 1 * n 2 - u 2 * n 1) * z 0 + (u 2 * n 0 - u 0 * n 2) * z 1 +
              (u 0 * n 1 - u 1 * n 0) * z 2) * v 1 +
            (n 0 * z 0 + n 1 * z 1 + n 2 * z 2) * n 1 = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * z 1
          rw [hn0, hn1, hn2]; ring
        · change -(((-v 1) * n 2 - (-v 2) * n 1) * z 0 + ((-v 2) * n 0 - (-v 0) * n 2) * z 1 +
              ((-v 0) * n 1 - (-v 1) * n 0) * z 2) * u 2 +
            -((u 1 * n 2 - u 2 * n 1) * z 0 + (u 2 * n 0 - u 0 * n 2) * z 1 +
              (u 0 * n 1 - u 1 * n 0) * z 2) * v 2 +
            (n 0 * z 0 + n 1 * z 1 + n 2 * z 2) * n 2 = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * z 2
          rw [hn0, hn1, hn2]; ring
      have hy_comb : α • a + β • b + γ • c = y := by
        ext i
        have hi := hLagrange i
        rw [hyn_eq, zero_mul, add_zero] at hi
        have hbi : b i = a i + u i := by change b i = a i + (b i - a i); ring
        have hci : c i = a i + v i := by change c i = a i + (c i - a i); ring
        have hyi : y i = a i + z i := by change y i = a i + (y i - a i); ring
        change α * a i + β * b i + γ * c i = y i
        rw [hbi, hci, hyi]
        have hlin : α * a i + β * (a i + u i) + γ * (a i + v i) =
            (α + β + γ) * a i + (β * u i + γ * v i) := by ring
        rw [hlin, hSum, one_mul]
        have hβγ : β * u i + γ * v i = z i := by
          dsimp only [β, γ]
          rw [heca_yc]
          calc (-inner ℝ e_ca z / D) * u i + (-inner ℝ e_ab z / D) * v i
              = ((-inner ℝ e_ca z) * u i + (-inner ℝ e_ab z) * v i) / D := by ring
            _ = (D * z i) / D := by rw [hi]
            _ = z i := mul_div_cancel_left₀ (z i) hD_ne
        rw [hβγ]
      rw [← hy_comb]
      have hMem := (convex_convexHull ℝ ({a, b, c} : Set R3)).sum_mem
        (t := (Finset.univ : Finset (Fin 3)))
        (w := ![α, β, γ]) (z := ![a, b, c])
        (by intro i _; fin_cases i <;> assumption)
        (by rw [Fin.sum_univ_three]; exact hSum)
        (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
      rw [Fin.sum_univ_three] at hMem
      exact hMem
    · refine convexHull_min ?_ (hConvCell H_d)
      intro vtx hvtx
      simp only [polyCellSet, H_d, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq, inner_neg_left]
      have h_nu : inner ℝ n u = 0 := by rw [hInner3, hn0, hn1, hn2]; ring
      have h_nv : inner ℝ n v = 0 := by rw [hInner3, hn0, hn1, hn2]; ring
      have h_nb : inner ℝ n b = inner ℝ n a := by
        have : inner ℝ n (b - a) = 0 := h_nu
        rw [inner_sub_right] at this; linarith
      have h_nc : inner ℝ n c = inner ℝ n a := by
        have : inner ℝ n (c - a) = 0 := h_nv
        rw [inner_sub_right] at this; linarith
      have h_eab_u : inner ℝ e_ab u = 0 := by rw [hInner3, heab0, heab1, heab2]; ring
      have h_eab_v : inner ℝ e_ab v = -D := by
        rw [hInner3, hD_exp, heab0, heab1, heab2, hn0, hn1, hn2]; ring
      have h_eab_b : inner ℝ e_ab b = inner ℝ e_ab a := by
        have : inner ℝ e_ab (b - a) = 0 := h_eab_u
        rw [inner_sub_right] at this; linarith
      have h_eab_c : inner ℝ e_ab c = inner ℝ e_ab a - D := by
        have : inner ℝ e_ab (c - a) = -D := h_eab_v
        rw [inner_sub_right] at this; linarith
      have h_ebc_cb : inner ℝ e_bc (c - b) = 0 := by
        rw [hInner3, hebc0, hebc1, hebc2]
        change ((c 1 - b 1) * n 2 - (c 2 - b 2) * n 1) * (c 0 - b 0) +
          ((c 2 - b 2) * n 0 - (c 0 - b 0) * n 2) * (c 1 - b 1) +
          ((c 0 - b 0) * n 1 - (c 1 - b 1) * n 0) * (c 2 - b 2) = 0
        ring
      have h_ebc_ab : inner ℝ e_bc (a - b) = -D := by
        have hab0 : (a - b) 0 = -u 0 := by change a 0 - b 0 = -(b 0 - a 0); ring
        have hab1 : (a - b) 1 = -u 1 := by change a 1 - b 1 = -(b 1 - a 1); ring
        have hab2 : (a - b) 2 = -u 2 := by change a 2 - b 2 = -(b 2 - a 2); ring
        have hcb0 : c 0 - b 0 = v 0 - u 0 := by change c 0 - b 0 = (c 0 - a 0) - (b 0 - a 0); ring
        have hcb1 : c 1 - b 1 = v 1 - u 1 := by change c 1 - b 1 = (c 1 - a 1) - (b 1 - a 1); ring
        have hcb2 : c 2 - b 2 = v 2 - u 2 := by change c 2 - b 2 = (c 2 - a 2) - (b 2 - a 2); ring
        rw [hInner3, hD_exp, hab0, hab1, hab2, hebc0, hebc1, hebc2, hcb0, hcb1, hcb2, hn0, hn1, hn2]
        ring
      have h_ebc_c : inner ℝ e_bc c = inner ℝ e_bc b := by
        have := h_ebc_cb; rw [inner_sub_right] at this; linarith
      have h_ebc_a : inner ℝ e_bc a = inner ℝ e_bc b - D := by
        have := h_ebc_ab; rw [inner_sub_right] at this; linarith
      have h_eca_v : inner ℝ e_ca v = 0 := by rw [hInner3, heca0, heca1, heca2]; ring
      have h_eca_bc : inner ℝ e_ca (b - c) = -D := by
        have hbc0 : (b - c) 0 = u 0 - v 0 := by change b 0 - c 0 = (b 0 - a 0) - (c 0 - a 0); ring
        have hbc1 : (b - c) 1 = u 1 - v 1 := by change b 1 - c 1 = (b 1 - a 1) - (c 1 - a 1); ring
        have hbc2 : (b - c) 2 = u 2 - v 2 := by change b 2 - c 2 = (b 2 - a 2) - (c 2 - a 2); ring
        rw [hInner3, hD_exp, hbc0, hbc1, hbc2, heca0, heca1, heca2, hn0, hn1, hn2]; ring
      have h_eca_a : inner ℝ e_ca a = inner ℝ e_ca c := by
        have : inner ℝ e_ca (c - a) = 0 := h_eca_v
        rw [inner_sub_right] at this; linarith
      have h_eca_b : inner ℝ e_ca b = inner ℝ e_ca c - D := by
        have := h_eca_bc; rw [inner_sub_right] at this; linarith
      change vtx ∈ ({a, b, c} : Set R3) at hvtx
      rcases hvtx with rfl | rfl | hvtx_c
      · exact ⟨le_rfl, le_rfl, le_rfl, by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith, by linarith, le_rfl, by linarith⟩
      · rcases Set.mem_singleton_iff.mp hvtx_c with rfl
        exact ⟨by linarith, by linarith, by linarith, by linarith, le_rfl⟩

  
  
  
  obtain ⟨hOri_dom, hCarrier_eq, hCont_fA, hTri_aff⟩ := hPA_f
  have hNonCol_dom : ∀ d ∈ domTris, ¬ Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) :=
    hOri_dom.2.2.1

  have hBuildCover : ∀ L : List AnnTri3,
      (∀ d ∈ L, ¬ Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3)) →
      (∀ d ∈ L, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn f_A B (annTriSet d)) →
      ∃ cover : List PolyCell3,
        annSurfCarrier L ⊆ {y : R3 | ∃ C ∈ cover, y ∈ polyCellSet C} ∧
        (∀ C ∈ cover, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn f_A B (polyCellSet C)) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      refine ⟨[], ?_, ?_⟩
      · rintro y ⟨d, hd, _⟩; cases hd
      · intro C hC; cases hC
    | cons d ds ih =>
      intro hNC hAff
      obtain ⟨H_d, hEq_Hd⟩ := hTriPolyCell d (hNC d List.mem_cons_self)
      obtain ⟨B_d, hEq_Bd⟩ := hAff d List.mem_cons_self
      obtain ⟨cover_ds, hCov_ds, hAff_ds⟩ := ih
        (fun d' hd' => hNC d' (List.mem_cons_of_mem d hd'))
        (fun d' hd' => hAff d' (List.mem_cons_of_mem d hd'))
      refine ⟨H_d :: cover_ds, ?_, ?_⟩
      · rintro y ⟨t, ht, hyt⟩
        rcases List.mem_cons.mp ht with rfl | ht_ds
        · exact ⟨H_d, List.mem_cons_self, hEq_Hd.symm ▸ hyt⟩
        · obtain ⟨C, hC, hyC⟩ := hCov_ds ⟨t, ht_ds, hyt⟩
          exact ⟨C, List.mem_cons_of_mem H_d hC, hyC⟩
      · intro C hC
        rcases List.mem_cons.mp hC with rfl | hC_ds
        · exact ⟨B_d, hEq_Hd.symm ▸ hEq_Bd⟩
        · exact hAff_ds C hC_ds

  obtain ⟨cover, hCov_raw, hAff_cover⟩ := hBuildCover domTris hNonCol_dom hTri_aff
  have hCov_dom : sqTubeDom c₁ p r₀ ⊆ {y : R3 | ∃ C ∈ cover, y ∈ polyCellSet C} :=
    hCarrier_eq ▸ hCov_raw

  have hCont_inner : ∀ w : R3, Continuous (fun x : R3 => inner ℝ w x) :=
    fun w => continuous_const.inner continuous_id
  have hSignLeFromInt : ∀ (K : PolyCell3) (w : R3) (c : ℝ),
      (interior (polyCellSet K)).Nonempty →
      (∀ z ∈ interior (polyCellSet K), inner ℝ w z ≤ c) →
      ∀ x ∈ polyCellSet K, inner ℝ w x ≤ c := by
    intro K w c hNe hInt
    have hClosed : IsClosed {x : R3 | inner ℝ w x ≤ c} :=
      isClosed_le (hCont_inner w) continuous_const
    have hClosSub : closure (interior (polyCellSet K)) ⊆ {x : R3 | inner ℝ w x ≤ c} :=
      closure_minimal hInt hClosed
    rw [(hConvCell K).closure_interior_eq_closure_of_nonempty_interior hNe] at hClosSub
    exact fun x hx => hClosSub (subset_closure hx)
  have hSignGeFromInt : ∀ (K : PolyCell3) (w : R3) (c : ℝ),
      (interior (polyCellSet K)).Nonempty →
      (∀ z ∈ interior (polyCellSet K), c ≤ inner ℝ w z) →
      ∀ x ∈ polyCellSet K, c ≤ inner ℝ w x := by
    intro K w c hNe hInt x hx
    have hle := hSignLeFromInt K (-w) (-c) hNe
      (fun z hz => by rw [inner_neg_left]; linarith [hInt z hz]) x hx
    rw [inner_neg_left] at hle
    linarith

  let splitCellOne : (R3 × ℝ) → PolyCell3 → List PolyCell3 := fun q K =>
    if (∃ z₁ ∈ interior (polyCellSet K), inner ℝ q.1 z₁ < q.2) ∧
       (∃ z₂ ∈ interior (polyCellSet K), q.2 < inner ℝ q.1 z₂)
    then [q :: K, (-q.1, -q.2) :: K]
    else [K]
  let IsCellFam : List PolyCell3 → Prop := fun L =>
    (∀ H ∈ L, (interior (polyCellSet H)).Nonempty) ∧
    (∀ i j : Fin L.length, i ≠ j →
      Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])))

  have hSplitOneProps : ∀ (q : R3 × ℝ) (K : PolyCell3),
      (interior (polyCellSet K)).Nonempty →
      IsCellFam (splitCellOne q K) ∧
      polyCellSet K = {x : R3 | ∃ K' ∈ splitCellOne q K, x ∈ polyCellSet K'} ∧
      (∀ K' ∈ splitCellOne q K, polyCellSet K' ⊆ polyCellSet K) ∧
      (∀ K' ∈ splitCellOne q K,
        (∀ x ∈ polyCellSet K', inner ℝ q.1 x ≤ q.2) ∨
        (∀ x ∈ polyCellSet K', q.2 ≤ inner ℝ q.1 x)) := by
    intro q K hNe
    dsimp only [splitCellOne]
    split_ifs with hSplit
    · rcases hSplit with ⟨⟨z₁, hz₁_int, hz₁_lt⟩, ⟨z₂, hz₂_int, hz₂_gt⟩⟩
      have hq_ne : q.1 ≠ 0 := by
        intro hq0
        rw [hq0, inner_zero_left] at hz₁_lt hz₂_gt
        linarith
      have hq_norm_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq_ne
      have hq_inner_pos : 0 < inner ℝ q.1 q.1 :=
        lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hq_ne))
      have hInt1 : (interior (polyCellSet (q :: K))).Nonempty := by
        have hOpen1 : IsOpen (interior (polyCellSet K) ∩ {x : R3 | inner ℝ q.1 x < q.2}) :=
          isOpen_interior.inter (isOpen_lt (hCont_inner q.1) continuous_const)
        have hMem1 : z₁ ∈ interior (polyCellSet K) ∩ {x : R3 | inner ℝ q.1 x < q.2} :=
          ⟨hz₁_int, hz₁_lt⟩
        refine ⟨z₁, interior_maximal ?_ hOpen1 hMem1⟩
        intro x ⟨hxK, hxq⟩ r hr
        rcases List.mem_cons.mp hr with rfl | hrK
        · exact le_of_lt hxq
        · exact interior_subset hxK r hrK
      have hInt2 : (interior (polyCellSet ((-q.1, -q.2) :: K))).Nonempty := by
        have hOpen2 : IsOpen (interior (polyCellSet K) ∩ {x : R3 | q.2 < inner ℝ q.1 x}) :=
          isOpen_interior.inter (isOpen_lt continuous_const (hCont_inner q.1))
        have hMem2 : z₂ ∈ interior (polyCellSet K) ∩ {x : R3 | q.2 < inner ℝ q.1 x} :=
          ⟨hz₂_int, hz₂_gt⟩
        refine ⟨z₂, interior_maximal ?_ hOpen2 hMem2⟩
        intro x ⟨hxK, hxq⟩ r hr
        rcases List.mem_cons.mp hr with rfl | hrK
        · change q.2 < inner ℝ q.1 x at hxq
          change inner ℝ (-q.1) x ≤ -q.2
          rw [inner_neg_left]; linarith
        · exact interior_subset hxK r hrK
      have hDisj12 : Disjoint (interior (polyCellSet (q :: K)))
          (interior (polyCellSet ((-q.1, -q.2) :: K))) := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        obtain ⟨δ, hδ_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior y hy1
        have hy_ge : q.2 ≤ inner ℝ q.1 y := by
          have hneg := interior_subset hy2 (-q.1, -q.2) List.mem_cons_self
          rw [inner_neg_left] at hneg
          linarith
        let t_step : ℝ := δ / (2 * ‖q.1‖)
        have ht_pos : 0 < t_step := div_pos hδ_pos (by linarith)
        let y' : R3 := y + t_step • q.1
        have hy'_ball : y' ∈ Metric.ball y δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt ht_pos)]
          dsimp only [t_step]
          have hq_ne_norm : ‖q.1‖ ≠ 0 := ne_of_gt hq_norm_pos
          calc (δ / (2 * ‖q.1‖)) * ‖q.1‖ = δ / 2 := by field_simp [hq_ne_norm]
            _ < δ := by linarith
        have hy'_le : inner ℝ q.1 y' ≤ q.2 :=
          interior_subset (hBall hy'_ball) q List.mem_cons_self
        have hy'_gt : q.2 < inner ℝ q.1 y' := by
          dsimp only [y']
          rw [inner_add_right, inner_smul_right]
          nlinarith
        linarith
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro K' hK'
        rcases List.mem_cons.mp hK' with rfl | hK'2
        · exact hInt1
        · rcases List.mem_singleton.mp hK'2 with rfl
          exact hInt2
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hDisj12
        · exact hDisj12.symm
        · exact absurd rfl hij
      · ext x
        simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq]
        constructor
        · intro hxK
          rcases le_total (inner ℝ q.1 x) q.2 with hle | hge
          · refine ⟨q :: K, Or.inl rfl, fun r hr => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hrK
            · exact hle
            · exact hxK r hrK
          · refine ⟨(-q.1, -q.2) :: K, Or.inr rfl, fun r hr => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hrK
            · rw [inner_neg_left]; linarith
            · exact hxK r hrK
        · rintro ⟨K', rfl | rfl, hxK'⟩ <;>
            exact fun r hr => hxK' r (List.mem_cons_of_mem _ hr)
      · intro K' hK' x hx r hr
        rcases List.mem_cons.mp hK' with rfl | hK'2
        · exact hx r (List.mem_cons_of_mem _ hr)
        · rcases List.mem_singleton.mp hK'2 with rfl
          exact hx r (List.mem_cons_of_mem _ hr)
      · intro K' hK'
        rcases List.mem_cons.mp hK' with rfl | hK'2
        · exact Or.inl (fun x hx => hx q List.mem_cons_self)
        · rcases List.mem_singleton.mp hK'2 with rfl
          refine Or.inr (fun x hx => ?_)
          have hneg := hx (-q.1, -q.2) List.mem_cons_self
          rw [inner_neg_left] at hneg
          linarith
    · refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro K' hK'
        rw [List.mem_singleton.mp hK']
        exact hNe
      · intro i j hij
        fin_cases i; fin_cases j
        exact absurd rfl hij
      · ext x; simp
      · intro K' hK'
        rw [List.mem_singleton.mp hK']
      · intro K' hK'
        rw [List.mem_singleton.mp hK']
        rcases not_and_or.mp hSplit with hNoLt | hNoGt
        · push_neg at hNoLt
          exact Or.inr (hSignGeFromInt K q.1 q.2 hNe hNoLt)
        · push_neg at hNoGt
          exact Or.inl (hSignLeFromInt K q.1 q.2 hNe hNoGt)

  let splitListOne : (R3 × ℝ) → List PolyCell3 → List PolyCell3 :=
    fun q L => L.foldr (fun K acc => splitCellOne q K ++ acc) []
  have hSplitListProps : ∀ (q : R3 × ℝ) (L : List PolyCell3),
      IsCellFam L →
      IsCellFam (splitListOne q L) ∧
      {x : R3 | ∃ K ∈ splitListOne q L, x ∈ polyCellSet K} =
        {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} ∧
      (∀ K ∈ splitListOne q L, ∃ H ∈ L, polyCellSet K ⊆ polyCellSet H) ∧
      (∀ K ∈ splitListOne q L,
        (∀ x ∈ polyCellSet K, inner ℝ q.1 x ≤ q.2) ∨
        (∀ x ∈ polyCellSet K, q.2 ≤ inner ℝ q.1 x)) := by
    intro q L
    induction L with
    | nil =>
      intro _
      change IsCellFam [] ∧
        {x : R3 | ∃ K ∈ ([] : List PolyCell3), x ∈ polyCellSet K} =
          {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} ∧
        (∀ K ∈ ([] : List PolyCell3), ∃ H ∈ ([] : List PolyCell3), polyCellSet K ⊆ polyCellSet H) ∧
        (∀ K ∈ ([] : List PolyCell3),
          (∀ x ∈ polyCellSet K, inner ℝ q.1 x ≤ q.2) ∨
          (∀ x ∈ polyCellSet K, q.2 ≤ inner ℝ q.1 x))
      refine ⟨⟨?_, ?_⟩, rfl, ?_, ?_⟩
      · intro _ h; cases h
      · intro i; exact Fin.elim0 i
      · intro _ h; cases h
      · intro _ h; cases h
    | cons H Hs ih =>
      intro hFam
      have hNe_H : (interior (polyCellSet H)).Nonempty := hFam.1 H List.mem_cons_self
      have hFam_Hs : IsCellFam Hs := ⟨
        fun H' hH' => hFam.1 H' (List.mem_cons_of_mem H hH'),
        fun i j hij => by
          have h := hFam.2 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
            ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
            (fun heq => hij (Fin.ext (Nat.succ.inj (Fin.mk.inj heq))))
          simpa using h⟩
      obtain ⟨hFam1, hEq1, hSub1, hSign1⟩ := hSplitOneProps q H hNe_H
      obtain ⟨hFam2, hEq2, hSub2, hSign2⟩ := ih hFam_Hs
      let L₁ := splitCellOne q H
      let L₂ := splitListOne q Hs
      change IsCellFam (L₁ ++ L₂) ∧
        {x : R3 | ∃ K ∈ L₁ ++ L₂, x ∈ polyCellSet K} =
          {x : R3 | ∃ H' ∈ H :: Hs, x ∈ polyCellSet H'} ∧
        (∀ K ∈ L₁ ++ L₂, ∃ H' ∈ H :: Hs, polyCellSet K ⊆ polyCellSet H') ∧
        (∀ K ∈ L₁ ++ L₂,
          (∀ x ∈ polyCellSet K, inner ℝ q.1 x ≤ q.2) ∨
          (∀ x ∈ polyCellSet K, q.2 ≤ inner ℝ q.1 x))
      have hCrossDisj : ∀ K₁ ∈ L₁, ∀ K₂ ∈ L₂,
          Disjoint (interior (polyCellSet K₁)) (interior (polyCellSet K₂)) := by
        intro K₁ hK₁ K₂ hK₂
        obtain ⟨H', hH'_mem, hSub_K₂⟩ := hSub2 K₂ hK₂
        obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hH'_mem
        have hDisj_HH' : Disjoint (interior (polyCellSet H))
            (interior (polyCellSet (Hs[idx]'hidx_lt))) := by
          have h := hFam.2 ⟨0, Nat.zero_lt_succ _⟩ ⟨idx + 1, Nat.succ_lt_succ hidx_lt⟩
            (by intro heq; exact Nat.succ_ne_zero idx (Fin.mk.inj heq).symm)
          simpa using h
        exact hDisj_HH'.mono (interior_mono (hSub1 K₁ hK₁)) (interior_mono hSub_K₂)
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro K hK
        rcases List.mem_append.mp hK with h1 | h2
        · exact hFam1.1 K h1
        · exact hFam2.1 K h2
      · intro i j hij
        by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_left hj]
          exact hFam1.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
          exact hCrossDisj _ (List.getElem_mem _) _ (List.getElem_mem _)
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
          exact (hCrossDisj _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          have hi2 : i.val - L₁.length < L₂.length := by
            have := i.isLt; simp only [List.length_append] at this; omega
          have hj2 : j.val - L₁.length < L₂.length := by
            have := j.isLt; simp only [List.length_append] at this; omega
          rw [List.getElem_append_right (Nat.le_of_not_lt hi),
              List.getElem_append_right (Nat.le_of_not_lt hj)]
          refine hFam2.2 ⟨i.val - L₁.length, hi2⟩ ⟨j.val - L₁.length, hj2⟩ ?_
          intro h
          have hval : i.val - L₁.length = j.val - L₁.length := Fin.mk.inj h
          exact hij (Fin.ext (by omega))
      · ext x
        simp only [List.mem_append, List.mem_cons, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨K, hK₁ | hK₂, hxK⟩
          · refine ⟨H, Or.inl rfl, ?_⟩
            rw [hEq1]; exact ⟨K, hK₁, hxK⟩
          · have hx2 : x ∈ {z : R3 | ∃ K' ∈ L₂, z ∈ polyCellSet K'} := ⟨K, hK₂, hxK⟩
            rw [hEq2] at hx2
            rcases hx2 with ⟨H', hH', hxH'⟩
            exact ⟨H', Or.inr hH', hxH'⟩
        · rintro ⟨H', rfl | hH', hxH'⟩
          · rw [hEq1] at hxH'
            rcases hxH' with ⟨K, hK₁, hxK⟩
            exact ⟨K, Or.inl hK₁, hxK⟩
          · have hx2 : x ∈ {z : R3 | ∃ H'' ∈ Hs, z ∈ polyCellSet H''} := ⟨H', hH', hxH'⟩
            rw [← hEq2] at hx2
            rcases hx2 with ⟨K, hK₂, hxK⟩
            exact ⟨K, Or.inr hK₂, hxK⟩
      · intro K hK
        rcases List.mem_append.mp hK with h1 | h2
        · exact ⟨H, List.mem_cons_self, hSub1 K h1⟩
        · obtain ⟨H', hH', hSub⟩ := hSub2 K h2
          exact ⟨H', List.mem_cons_of_mem H hH', hSub⟩
      · intro K hK
        rcases List.mem_append.mp hK with h1 | h2
        · exact hSign1 K h1
        · exact hSign2 K h2

  let refineCells : List (R3 × ℝ) → List PolyCell3 → List PolyCell3 :=
    fun planes L => planes.foldr splitListOne L
  have hRefineProps : ∀ (planes : List (R3 × ℝ)) (L : List PolyCell3),
      IsPolyCellPartition S_mid L →
      IsPolyCellPartition S_mid (refineCells planes L) ∧
      (∀ K ∈ refineCells planes L, ∃ H ∈ L, polyCellSet K ⊆ polyCellSet H) ∧
      (∀ K ∈ refineCells planes L, ∀ q ∈ planes,
        (∀ x ∈ polyCellSet K, inner ℝ q.1 x ≤ q.2) ∨
        (∀ x ∈ polyCellSet K, q.2 ≤ inner ℝ q.1 x)) := by
    intro planes L hPartL
    induction planes with
    | nil =>
      exact ⟨hPartL, fun K hK => ⟨K, hK, Set.Subset.rfl⟩, fun _ _ _ hq => nomatch hq⟩
    | cons q qs ih =>
      obtain ⟨hPart_qs, hSub_qs, hSign_qs⟩ := ih
      obtain ⟨hFam_q, hEq_q, hSub_q, hSign_q⟩ :=
        hSplitListProps q (refineCells qs L) ⟨hPart_qs.1, hPart_qs.2.1⟩
      refine ⟨⟨hFam_q.1, hFam_q.2, hPart_qs.2.2.trans hEq_q.symm⟩, ?_, ?_⟩
      · intro K hK
        obtain ⟨K₀, hK₀, hSub₀⟩ := hSub_q K hK
        obtain ⟨H, hH, hSubH⟩ := hSub_qs K₀ hK₀
        exact ⟨H, hH, hSub₀.trans hSubH⟩
      · intro K hK r hr
        rcases List.mem_cons.mp hr with rfl | hr_qs
        · exact hSign_q K hK
        · obtain ⟨K₀, hK₀, hSub₀⟩ := hSub_q K hK
          rcases hSign_qs K₀ hK₀ r hr_qs with hle | hge
          · exact Or.inl (fun x hx => hle x (hSub₀ hx))
          · exact Or.inr (fun x hx => hge x (hSub₀ hx))

  have hPullbackInner : ∀ (A : R3 →ᵃ[ℝ] R3) (q : R3 × ℝ) (x : R3),
      inner ℝ (pullbackPlane3 A q).1 x - (pullbackPlane3 A q).2 =
        inner ℝ q.1 (A x) - q.2 := by
    intro A q x
    have hAx : A x = A.linear x + A 0 := by
      calc A x = A (x +ᵥ (0 : R3)) := by rw [vadd_eq_add, add_zero]
        _ = A.linear x +ᵥ A 0 := AffineMap.map_vadd A 0 x
        _ = A.linear x + A 0 := vadd_eq_add _ _
    dsimp only [pullbackPlane3]
    rw [LinearMap.adjoint_inner_left, hAx, inner_add_right]
    ring

  obtain ⟨hCont_proj, cells_g, hPart_g, hAff_g⟩ := hPA_proj
  have hCont_comp : ContinuousOn (fun x => f_A (annSqTubeProj p r₀ x)) S_mid :=
    hCont_fA.comp hCont_proj hMaps_proj
  let A_of : ∀ H ∈ cells_g, R3 →ᵃ[ℝ] R3 := fun H hH => Classical.choose (hAff_g H hH)
  have hEq_A_of : ∀ H (hH : H ∈ cells_g),
      Set.EqOn (annSqTubeProj p r₀) (A_of H hH) (polyCellSet H) :=
    fun H hH => Classical.choose_spec (hAff_g H hH)
  let allPlanes : List (R3 × ℝ) :=
    cells_g.attach.flatMap (fun ⟨H, hH⟩ =>
      cover.flatMap (fun C => C.map (pullbackPlane3 (A_of H hH))))
  let cells_ref : List PolyCell3 := refineCells allPlanes cells_g
  obtain ⟨hPart_ref, hSub_ref, hSign_ref⟩ := hRefineProps allPlanes cells_g hPart_g

  have hPA_comp : IsPiecewiseAffineMapOn S_mid (fun x => f_A (annSqTubeProj p r₀ x)) := by
    refine ⟨hCont_comp, cells_ref, hPart_ref, ?_⟩
    intro K hK
    obtain ⟨H, hH_mem, hSub_KH⟩ := hSub_ref K hK
    let A_H : R3 →ᵃ[ℝ] R3 := A_of H hH_mem
    have hEq_AH : Set.EqOn (annSqTubeProj p r₀) A_H (polyCellSet H) := hEq_A_of H hH_mem
    have hSub_HS : polyCellSet H ⊆ S_mid := fun x hx => by
      rw [hPart_g.2.2]; exact ⟨H, hH_mem, hx⟩
    let S : Set R3 := A_H '' polyCellSet K
    have hConv_S : Convex ℝ S := (hConvCell K).affine_image A_H
    obtain ⟨z₀, hz₀_int⟩ := hPart_ref.1 K hK
    have hz₀_K : z₀ ∈ polyCellSet K := interior_subset hz₀_int
    have hSub_S_dom : S ⊆ sqTubeDom c₁ p r₀ := by
      rintro y ⟨x, hxK, rfl⟩
      have hxH : x ∈ polyCellSet H := hSub_KH hxK
      rw [← hEq_AH hxH]
      exact hMaps_proj (hSub_HS hxH)
    rcases hCov_dom (hSub_S_dom ⟨z₀, hz₀_K, rfl⟩) with ⟨C_wit, hC_wit_mem, _⟩
    have hm_pos : 0 < cover.length := List.length_pos_of_mem hC_wit_mem
    have hSign_S : ∀ C ∈ cover, ∀ q ∈ C,
        (∀ y ∈ S, inner ℝ q.1 y ≤ q.2) ∨ (∀ y ∈ S, q.2 ≤ inner ℝ q.1 y) := by
      intro C hC q hq
      have hq_mem : pullbackPlane3 A_H q ∈ allPlanes := by
        simp only [allPlanes, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists,
          List.mem_map]
        exact ⟨H, hH_mem, C, hC, q, hq, rfl⟩
      rcases hSign_ref K hK (pullbackPlane3 A_H q) hq_mem with hle | hge
      · left
        rintro y ⟨x, hxK, rfl⟩
        have hx_le := hle x hxK
        have hId := hPullbackInner A_H q x
        linarith
      · right
        rintro y ⟨x, hxK, rfl⟩
        have hx_ge := hge x hxK
        have hId := hPullbackInner A_H q x
        linarith
    have hEx_C0 : ∃ C₀ ∈ cover, S ⊆ polyCellSet C₀ := by
      by_contra hNo
      push_neg at hNo
      let m : ℕ := cover.length
      have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hm_rne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos
      have hBad : ∀ i : Fin m, ∃ y ∈ S, ∃ q ∈ cover[i.val]'i.isLt, q.2 < inner ℝ q.1 y := by
        intro i
        have hNotSub : ¬ (S ⊆ polyCellSet (cover[i.val]'i.isLt)) :=
          hNo (cover[i.val]'i.isLt) (List.getElem_mem i.isLt)
        rw [Set.not_subset] at hNotSub
        rcases hNotSub with ⟨y, hyS, hyNot⟩
        simp only [polyCellSet, Set.mem_ofPred_eq, not_forall, not_le] at hyNot
        rcases hyNot with ⟨q, hqC, hq_gt⟩
        exact ⟨y, hyS, q, hqC, hq_gt⟩
      let q_pt : Fin m → R3 := fun i => Classical.choose (hBad i)
      have hq_S : ∀ i : Fin m, q_pt i ∈ S := fun i => (Classical.choose_spec (hBad i)).1
      let p_pl : Fin m → R3 × ℝ := fun i =>
        Classical.choose (Classical.choose_spec (hBad i)).2
      have hp_mem : ∀ i : Fin m, p_pl i ∈ cover[i.val]'i.isLt :=
        fun i => (Classical.choose_spec (Classical.choose_spec (hBad i)).2).1
      have hp_gt : ∀ i : Fin m, (p_pl i).2 < inner ℝ (p_pl i).1 (q_pt i) :=
        fun i => (Classical.choose_spec (Classical.choose_spec (hBad i)).2).2
      have hp_ge_all : ∀ j : Fin m, ∀ y ∈ S, (p_pl j).2 ≤ inner ℝ (p_pl j).1 y := by
        intro j
        rcases hSign_S (cover[j.val]'j.isLt) (List.getElem_mem j.isLt) (p_pl j) (hp_mem j) with
          hle | hge
        · exfalso
          linarith [hle (q_pt j) (hq_S j), hp_gt j]
        · exact hge
      let q_bar : R3 := ∑ i : Fin m, (m : ℝ)⁻¹ • q_pt i
      have hSum_inv : (∑ _i : Fin m, (m : ℝ)⁻¹) = 1 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm_rne]
      have hq_bar_S : q_bar ∈ S :=
        hConv_S.sum_mem (fun _ _ => inv_nonneg.mpr (le_of_lt hm_rpos)) hSum_inv
          (fun i _ => hq_S i)
      rcases hCov_dom (hSub_S_dom hq_bar_S) with ⟨C_hit, hChit_mem, hq_bar_in⟩
      obtain ⟨j_val, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hChit_mem
      let j : Fin m := ⟨j_val, hj_lt⟩
      have hBar_le : inner ℝ (p_pl j).1 q_bar ≤ (p_pl j).2 :=
        hq_bar_in (p_pl j) (hp_mem j)
      have hBar_gt : (p_pl j).2 < inner ℝ (p_pl j).1 q_bar := by
        dsimp only [q_bar]
        rw [inner_sum]
        have hlt_sum :
            ∑ _i : Fin m, (m : ℝ)⁻¹ * (p_pl j).2 <
              ∑ i : Fin m, inner ℝ (p_pl j).1 ((m : ℝ)⁻¹ • q_pt i) := by
          refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ j, ?_⟩
          · intro i _
            rw [inner_smul_right]
            exact mul_le_mul_of_nonneg_left (hp_ge_all j (q_pt i) (hq_S i))
              (inv_nonneg.mpr (le_of_lt hm_rpos))
          · rw [inner_smul_right]
            exact mul_lt_mul_of_pos_left (hp_gt j) (inv_pos.mpr hm_rpos)
        have hConstSum : (∑ _i : Fin m, (m : ℝ)⁻¹ * (p_pl j).2) = (p_pl j).2 := by
          rw [← Finset.sum_mul, hSum_inv, one_mul]
        linarith
      linarith
    obtain ⟨C₀, hC₀_mem, hS_sub_C₀⟩ := hEx_C0
    obtain ⟨B₀, hEq_B₀⟩ := hAff_cover C₀ hC₀_mem
    refine ⟨B₀.comp A_H, ?_⟩
    intro x hxK
    have hxH : x ∈ polyCellSet H := hSub_KH hxK
    have hgx_eq : annSqTubeProj p r₀ x = A_H x := hEq_AH hxH
    have hAH_in_C₀ : A_H x ∈ polyCellSet C₀ := hS_sub_C₀ ⟨x, hxK, rfl⟩
    change f_A (annSqTubeProj p r₀ x) = B₀ (A_H x)
    rw [hgx_eq]
    exact hEq_B₀ hAH_in_C₀

  exact ⟨hComp_Smid, hNe_Smid, ⟨cells_mid, hPart_Smid⟩, hPA_comp⟩


theorem annulus_mid_band_4d_chart_cover (hFarkas : ∀ (K : Set R3) (F : R3 → R3),
      IsCompact K → K.Nonempty → IsPiecewiseAffineMapOn K F →
      ∃ (cells_b : List PolyCell3) (M : ℝ) (w : Fin 3 → PolyCell3 → R3)
        (c : Fin 3 → PolyCell3 → ℝ),
        cells_b ≠ [] ∧ 0 ≤ M ∧
        K = {x : R3 | ∃ H ∈ cells_b, x ∈ polyCellSet H} ∧
        ∀ i : Fin 3, ∀ y ∈ K,
          (∀ H ∈ cells_b, F y i ≤ inner ℝ (w i H) y + c i H + M * cellDist H y) ∧
          (∃ H₀ ∈ cells_b, cellDist H₀ y = 0 ∧ F y i = inner ℝ (w i H₀) y + c i H₀))
    (M O_sup T K_mid : Set R3)
    (hComp_M : IsCompact M)
    (hOpen_Osup : IsOpen O_sup)
    (hComp_T : IsCompact T)
    (hComp_Kmid : IsCompact K_mid)
    (hSub_Kmid : K_mid ⊆ O_sup ∩ T)
    (hT_bdry : T ⊆ M \ interior M)
    (hOsup_bdry : O_sup ∩ (M \ interior M) ⊆ T)
    (hCharts : HasSmallCubeBdryChartsOn M O_sup (O_sup ∩ (M \ interior M))) :
    ∃ charts : List AnnBdryChart4D,
      (∀ ch ∈ charts, ValidAnnBdryChart4D M O_sup T ch) ∧
      (∀ b ∈ K_mid, ∃ ch ∈ charts, ch.hat b = 1 / 2) :=
by
  classical
  have _ : IsCompact M ∧ IsOpen O_sup ∧ IsCompact T := ⟨hComp_M, hOpen_Osup, hComp_T⟩
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hNorm_le_two_sup : ∀ (u : R3) (B : ℝ), 0 ≤ B → (∀ i : Fin 3, |u i| ≤ B) → ‖u‖ ≤ 2 * B := by
    intro u B hB0 hu
    have hsq : ∀ i : Fin 3, |u i| ^ 2 ≤ B ^ 2 := by
      intro i
      have hi : |u i| ≤ B := hu i
      have h0 : 0 ≤ |u i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖u‖ ^ 2 = ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖u.ofLp 0‖ ^ 2 = |u 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖u.ofLp 1‖ ^ 2 = |u 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖u.ofLp 2‖ ^ 2 = |u 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith
  have hOpenCube : ∀ R : ℝ, IsOpen (openCube3 R) := by
    intro R
    have hEq : openCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| < R} := by
      ext x
      simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ R : ℝ, IsClosed (closedCube3 R) := by
    intro R
    have hEq : closedCube3 R = ⋂ i : Fin 3, {x : R3 | |x i| ≤ R} := by
      ext x
      simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompCube : ∀ R : ℝ, IsCompact (closedCube3 R) := by
    intro R
    let B₀ : ℝ := max R 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * B₀)) (hClosedCube R) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm_le_two_sup x B₀ (le_max_right R 0) fun i => le_trans (hx i) (le_max_left R 0)
  have hOpenBoxAt : ∀ (y₀ : R3) (ρ : ℝ), IsOpen {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ} := by
    intro y₀ ρ
    have hEq : {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ} =
        ⋂ i : Fin 3, {y : R3 | |y i - y₀ i| < ρ} := by
      ext y
      simp
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (((hCont_coord i).sub continuous_const).abs) continuous_const
  have hCompBoxAt : ∀ (y₀ : R3) (ρ : ℝ), IsCompact {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ} := by
    intro y₀ ρ
    have hClosed : IsClosed {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ} := by
      have hEq : {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ} =
          ⋂ i : Fin 3, {y : R3 | |y i - y₀ i| ≤ ρ} := by
        ext y
        simp
      rw [hEq]
      exact isClosed_iInter fun i =>
        isClosed_le (((hCont_coord i).sub continuous_const).abs) continuous_const
    let B_U : ℝ := max (|y₀ 0|) (max (|y₀ 1|) (|y₀ 2|)) + max ρ 0
    refine IsCompact.of_isClosed_subset (hCompCube B_U) hClosed ?_
    intro y hy i
    rcases abs_le.mp (hy i) with ⟨h1a, h1b⟩
    rcases abs_le.mp (le_rfl : |y₀ i| ≤ |y₀ i|) with ⟨h2a, h2b⟩
    have hr : ρ ≤ max ρ 0 := le_max_left ρ 0
    have hy0i : |y₀ i| ≤ max (|y₀ 0|) (max (|y₀ 1|) (|y₀ 2|)) := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    exact abs_le.mpr ⟨by dsimp only [B_U]; linarith, by dsimp only [B_U]; linarith⟩
  have hPA4_const : ∀ c : ℝ, IsLatticePA4 (fun _ => c) := by
    intro c
    have hEq : (fun _ : R3 × ℝ => c) = (fun q : R3 × ℝ => inner ℝ (0 : R3) q.1 + 0 * q.2 + c) := by
      funext q
      simp
    rw [hEq]
    exact IsLatticePA4.aff 0 0 c
  have hPA4_coord3 : ∀ i : Fin 3, IsLatticePA4 (fun q : R3 × ℝ => q.1 i) := by
    intro i
    let e : R3 := BraidClosure.mkR3
      (if i.val = 0 then 1 else 0)
      (if i.val = 1 then 1 else 0)
      (if i.val = 2 then 1 else 0)
    have hEq : (fun q : R3 × ℝ => q.1 i) = (fun q : R3 × ℝ => inner ℝ e q.1 + 0 * q.2 + 0) := by
      funext q
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [e, BraidClosure.mkR3]
    rw [hEq]
    exact IsLatticePA4.aff e 0 0
  have hPA4_neg : ∀ {f : R3 × ℝ → ℝ}, IsLatticePA4 f → IsLatticePA4 (fun q => -f q) := by
    intro f hf
    have hEq : (fun q : R3 × ℝ => -f q) = (fun q : R3 × ℝ => (-1 : ℝ) * f q) := by
      funext q
      ring
    rw [hEq]
    exact IsLatticePA4.smul (-1) hf
  have hPA4_abs : ∀ {f : R3 × ℝ → ℝ}, IsLatticePA4 f → IsLatticePA4 (fun q => |f q|) := by
    intro f hf
    have hEq : (fun q : R3 × ℝ => |f q|) = (fun q : R3 × ℝ => max (f q) (-f q)) := by
      funext q
      exact abs_eq_max_neg
    rw [hEq]
    exact IsLatticePA4.max hf (hPA4_neg hf)
  have hPA4_cellDist : ∀ H : PolyCell3, IsLatticePA4 (fun q : R3 × ℝ => cellDist H q.1) := by
    intro H
    induction H with
    | nil =>
        exact hPA4_const 0
    | cons p tl ih =>
        have hHead : IsLatticePA4 (fun q : R3 × ℝ => inner ℝ p.1 q.1 - p.2) := by
          have hEq : (fun q : R3 × ℝ => inner ℝ p.1 q.1 - p.2) =
              (fun q : R3 × ℝ => inner ℝ p.1 q.1 + 0 * q.2 + (-p.2)) := by
            funext q
            ring
          rw [hEq]
          exact IsLatticePA4.aff p.1 0 (-p.2)
        exact IsLatticePA4.max hHead ih
  have hLiftPA3 : ∀ (K : Set R3) (F : R3 → R3),
      IsCompact K → K.Nonempty → IsPiecewiseAffineMapOn K F →
      ∃ F_ext : R3 → R3,
        Set.EqOn F_ext F K ∧
        (∀ i : Fin 3, IsLatticePA4 (fun q : R3 × ℝ => F_ext q.1 i)) := by
    intro K F hComp hNe hPA
    obtain ⟨cells_b, M_lip, w, c, hCells_ne, _, _, hEnv⟩ := hFarkas K F hComp hNe hPA
    obtain ⟨H_hd, H_tl, hCells_eq⟩ := List.exists_cons_of_ne_nil hCells_ne
    let term : Fin 3 → PolyCell3 → R3 → ℝ :=
      fun i H y => inner ℝ (w i H) y + c i H + M_lip * cellDist H y
    let f_coord : Fin 3 → R3 → ℝ :=
      fun i y => H_tl.foldr (fun H acc => min (term i H y) acc) (term i H_hd y)
    let F_ext : R3 → R3 :=
      fun y => BraidClosure.mkR3 (f_coord 0 y) (f_coord 1 y) (f_coord 2 y)
    have hTerm_PA4 : ∀ (i : Fin 3) (H : PolyCell3),
        IsLatticePA4 (fun q : R3 × ℝ => term i H q.1) := by
      intro i H
      have hAff : IsLatticePA4 (fun q : R3 × ℝ => inner ℝ (w i H) q.1 + c i H) := by
        have hEq : (fun q : R3 × ℝ => inner ℝ (w i H) q.1 + c i H) =
            (fun q : R3 × ℝ => inner ℝ (w i H) q.1 + 0 * q.2 + c i H) := by
          funext q
          ring
        rw [hEq]
        exact IsLatticePA4.aff (w i H) 0 (c i H)
      exact IsLatticePA4.add hAff (IsLatticePA4.smul M_lip (hPA4_cellDist H))
    have hFold_PA4 : ∀ (i : Fin 3) (L : List PolyCell3),
        IsLatticePA4 (fun q : R3 × ℝ =>
          L.foldr (fun H acc => min (term i H q.1) acc) (term i H_hd q.1)) := by
      intro i L
      induction L with
      | nil => exact hTerm_PA4 i H_hd
      | cons H tl ih => exact IsLatticePA4.min (hTerm_PA4 i H) ih
    have hFold_lb : ∀ (g : PolyCell3 → ℝ) (v : ℝ) (L : List PolyCell3),
        (∀ H ∈ H_hd :: L, v ≤ g H) →
        v ≤ L.foldr (fun H acc => min (g H) acc) (g H_hd) := by
      intro g v L
      induction L with
      | nil =>
          intro hAll
          exact hAll H_hd (List.mem_cons.mpr (Or.inl rfl))
      | cons H₁ tl ih =>
          intro hAll
          refine le_min (hAll H₁ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))) (ih ?_)
          intro H hH
          rcases List.mem_cons.mp hH with rfl | hH_tl
          · exact hAll H (List.mem_cons.mpr (Or.inl rfl))
          · exact hAll H (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hH_tl))))
    have hFold_ub : ∀ (g : PolyCell3 → ℝ) (L : List PolyCell3) (H₀ : PolyCell3),
        H₀ ∈ H_hd :: L →
        L.foldr (fun H acc => min (g H) acc) (g H_hd) ≤ g H₀ := by
      intro g L
      induction L with
      | nil =>
          intro H₀ hH₀
          rcases List.mem_singleton.mp hH₀ with rfl
          exact le_rfl
      | cons H₁ tl ih =>
          intro H₀ hH₀
          rcases List.mem_cons.mp hH₀ with rfl | hH₀_rest
          · exact le_trans (min_le_right _ _) (ih H₀ (List.mem_cons.mpr (Or.inl rfl)))
          · rcases List.mem_cons.mp hH₀_rest with rfl | hH₀_tl
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (ih H₀ (List.mem_cons.mpr (Or.inr hH₀_tl)))
    refine ⟨F_ext, ?_, ?_⟩
    · intro y hy
      have hCoord_eq : ∀ i : Fin 3, f_coord i y = F y i := by
        intro i
        obtain ⟨hAll, ⟨H₀, hH₀_mem, hDist₀, hVal₀⟩⟩ := hEnv i y hy
        rw [hCells_eq] at hAll hH₀_mem
        have hlb : F y i ≤ f_coord i y := hFold_lb (fun H => term i H y) (F y i) H_tl hAll
        have hub : f_coord i y ≤ term i H₀ y := hFold_ub (fun H => term i H y) H_tl H₀ hH₀_mem
        have hTerm₀ : term i H₀ y = F y i := by
          dsimp only [term]
          rw [hDist₀, hVal₀]
          ring
        linarith
      ext i
      fin_cases i
      · simpa [F_ext, BraidClosure.mkR3] using hCoord_eq 0
      · simpa [F_ext, BraidClosure.mkR3] using hCoord_eq 1
      · simpa [F_ext, BraidClosure.mkR3] using hCoord_eq 2
    · intro i
      have hEq : (fun q : R3 × ℝ => F_ext q.1 i) = (fun q : R3 × ℝ => f_coord i q.1) := by
        funext q
        fin_cases i <;> simp [F_ext, BraidClosure.mkR3]
      rw [hEq]
      exact hFold_PA4 i H_tl
  have hPA_congr : ∀ {X : Set R3} {F F' : R3 → R3},
      IsPiecewiseAffineMapOn X F → Set.EqOn F' F X → IsPiecewiseAffineMapOn X F' := by
    intro X F F' hPA hEq
    refine ⟨hPA.1.congr hEq, ?_⟩
    obtain ⟨cells, hPart, hAff⟩ := hPA.2
    refine ⟨cells, hPart, fun H hH => ?_⟩
    obtain ⟨A, hA⟩ := hAff H hH
    refine ⟨A, fun x hx => ?_⟩
    have hxX : x ∈ X := by
      rw [hPart.2.2]
      exact ⟨H, hH, hx⟩
    exact (hEq hxX).trans (hA hx)
  have hPL_congr : ∀ {X Y : Set R3} {F G F' G' : R3 → R3},
      IsPLHomeoOn X Y F G → Set.EqOn F' F X → Set.EqOn G' G Y → IsPLHomeoOn X Y F' G' := by
    intro X Y F G F' G' hPL hEqF hEqG
    refine ⟨hPA_congr hPL.1 hEqF, hPA_congr hPL.2.1 hEqG, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hEqF hx]
      exact hPL.2.2.1 hx
    · intro y hy
      rw [hEqG hy]
      exact hPL.2.2.2.1 hy
    · intro x hx
      rw [hEqF hx, hEqG (hPL.2.2.1 hx)]
      exact hPL.2.2.2.2.1 x hx
    · intro y hy
      rw [hEqG hy, hEqF (hPL.2.2.2.1 hy)]
      exact hPL.2.2.2.2.2 y hy
  have hPointChart : ∀ p : K_mid,
      ∃ (ch : AnnBdryChart4D) (W₀ : Set R3),
        ValidAnnBdryChart4D M O_sup T ch ∧
        IsOpen W₀ ∧
        p.1 ∈ W₀ ∧
        (∀ y ∈ W₀, ch.hat y = 1 / 2) := by
    intro p
    let y₀ : R3 := p.1
    have hy₀_OT : y₀ ∈ O_sup ∩ T := hSub_Kmid p.2
    have hy₀_bdry : y₀ ∈ M \ interior M := hT_bdry hy₀_OT.2
    obtain ⟨ρ, φ, φ_inv, hρ_pos, _, hU_sub_Osup, hPL_φ, hφ0, hφ_open, hUM_eq⟩ :=
      hCharts y₀ ⟨hy₀_OT.1, hy₀_bdry⟩ 1 zero_lt_one
    let U : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| ≤ ρ}
    let V : Set R3 := {y : R3 | ∀ i : Fin 3, |y i - y₀ i| < ρ}
    have h0_in_cl1 : (0 : R3) ∈ closedCube3 1 := by
      intro i; simp
    have hy₀_in_V : y₀ ∈ V := by
      intro i; simp [hρ_pos]
    have hVU : V ⊆ U := fun y hy i => le_of_lt (hy i)
    obtain ⟨φ_ext, hEq_φ, hPA4_φ⟩ :=
      hLiftPA3 (closedCube3 1) φ (hCompCube 1) ⟨0, h0_in_cl1⟩ hPL_φ.1
    obtain ⟨φ_inv_ext, hEq_φinv, hPA4_φinv⟩ :=
      hLiftPA3 U φ_inv (hCompBoxAt y₀ ρ) ⟨y₀, hVU hy₀_in_V⟩ hPL_φ.2.1
    have hPL_ext : IsPLHomeoOn (closedCube3 1) U φ_ext φ_inv_ext :=
      hPL_congr hPL_φ hEq_φ hEq_φinv
    have hφ_ext0 : φ_ext 0 = y₀ := (hEq_φ h0_in_cl1).trans hφ0
    have hOpenSubCl1 : openCube3 1 ⊆ closedCube3 1 := fun x hx i => le_of_lt (hx i)
    have hφ_ext_open : φ_ext '' openCube3 1 = V :=
      ((hEq_φ.mono hOpenSubCl1).image_eq).trans hφ_open
    have hHalfSubCl1 : {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} ⊆ closedCube3 1 :=
      fun x hx => hx.1
    have hUM_ext_eq : U ∩ M = φ_ext '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} :=
      hUM_eq.trans ((hEq_φ.mono hHalfSubCl1).image_eq.symm)
    have hInj_φext : Set.InjOn φ_ext (closedCube3 1) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      calc x₁ = φ_inv_ext (φ_ext x₁) := (hPL_ext.2.2.2.2.1 x₁ hx₁).symm
        _ = φ_inv_ext (φ_ext x₂) := by rw [hEq]
        _ = x₂ := hPL_ext.2.2.2.2.1 x₂ hx₂
    have hC7 : ∀ x ∈ openCube3 1, 0 < x 2 → φ_ext x ∈ interior M := by
      let V_pos : Set R3 := V ∩ (fun y : R3 => φ_inv_ext y 2) ⁻¹' Set.Ioi (0 : ℝ)
      have hCont_inv2 : ContinuousOn (fun y : R3 => φ_inv_ext y 2) V :=
        (hCont_coord 2).comp_continuousOn (hPL_ext.2.1.1.mono hVU)
      have hOpen_Vpos : IsOpen V_pos :=
        hCont_inv2.isOpen_inter_preimage (hOpenBoxAt y₀ ρ) isOpen_Ioi
      have hSub_Vpos_M : V_pos ⊆ M := by
        intro y hy
        have hyU : y ∈ U := hVU hy.1
        have hx'_cl : φ_inv_ext y ∈ closedCube3 1 := hPL_ext.2.2.2.1 hyU
        have hx'_2 : 0 ≤ φ_inv_ext y 2 := le_of_lt hy.2
        have hy_img : y ∈ φ_ext '' {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2} :=
          ⟨φ_inv_ext y, ⟨hx'_cl, hx'_2⟩, hPL_ext.2.2.2.2.2 y hyU⟩
        rw [← hUM_ext_eq] at hy_img
        exact hy_img.2
      have hVpos_intM : V_pos ⊆ interior M := interior_maximal hSub_Vpos_M hOpen_Vpos
      intro x hx hx2
      have hxV : φ_ext x ∈ V := by
        rw [← hφ_ext_open]
        exact Set.mem_image_of_mem _ hx
      have hx_inv : φ_inv_ext (φ_ext x) = x := hPL_ext.2.2.2.2.1 x (hOpenSubCl1 hx)
      exact hVpos_intM ⟨hxV, by show 0 < φ_inv_ext (φ_ext x) 2; rw [hx_inv]; exact hx2⟩
    have hC8 : ∀ x ∈ closedCube3 1, x 2 = 0 → φ_ext x ∈ T := by
      intro x hx hx2
      have hx_UM : φ_ext x ∈ U ∩ M := by
        rw [hUM_ext_eq]
        exact ⟨x, ⟨hx, le_of_eq hx2.symm⟩, rfl⟩
      have hx_Osup : φ_ext x ∈ O_sup := hU_sub_Osup hx_UM.1
      have hx_not_int : φ_ext x ∉ interior M := by
        intro hInt
        obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior (φ_ext x) hInt
        obtain ⟨δ, hδ_pos, hCont_at⟩ := Metric.continuousOn_iff.mp hPL_ext.1.1 x hx ε hε_pos
        let s₀ : ℝ := min (δ / 4) (1 / 2)
        have hs₀_pos : 0 < s₀ := lt_min (by linarith) (by norm_num)
        have hs₀_le_d4 : s₀ ≤ δ / 4 := min_le_left _ _
        have hs₀_le_half : s₀ ≤ 1 / 2 := min_le_right _ _
        let x' : R3 := BraidClosure.mkR3 (x 0) (x 1) (-s₀)
        have hx'_cl : x' ∈ closedCube3 1 := by
          intro i
          fin_cases i
          · simpa [x', BraidClosure.mkR3] using hx 0
          · simpa [x', BraidClosure.mkR3] using hx 1
          · simp only [x', BraidClosure.mkR3]
            norm_num
            rw [abs_of_pos hs₀_pos]
            linarith
        have hdist_lt : dist x' x < δ := by
          rw [dist_eq_norm]
          have hsup : ∀ i : Fin 3, |(x' - x) i| ≤ s₀ := by
            intro i
            fin_cases i
            · simp [x', BraidClosure.mkR3]; linarith
            · simp [x', BraidClosure.mkR3]; linarith
            · simp [x', BraidClosure.mkR3, hx2, abs_of_pos hs₀_pos]
          have hle2 : ‖x' - x‖ ≤ 2 * s₀ := hNorm_le_two_sup (x' - x) s₀ (le_of_lt hs₀_pos) hsup
          linarith
        have hφx'_ball : φ_ext x' ∈ Metric.ball (φ_ext x) ε := hCont_at x' hx'_cl hdist_lt
        have hφx'_M : φ_ext x' ∈ M := interior_subset (hBall hφx'_ball)
        have hφx'_U : φ_ext x' ∈ U := hPL_ext.2.2.1 hx'_cl
        have hφx'_UM : φ_ext x' ∈ φ_ext '' {w : R3 | w ∈ closedCube3 1 ∧ 0 ≤ w 2} := by
          rw [← hUM_ext_eq]
          exact ⟨hφx'_U, hφx'_M⟩
        rcases hφx'_UM with ⟨w, ⟨hw_cl, hw2⟩, hw_eq⟩
        have hwx' : w = x' := hInj_φext hw_cl hx'_cl hw_eq
        have hx'2 : x' 2 = -s₀ := by simp [x', BraidClosure.mkR3]
        rw [hwx', hx'2] at hw2
        linarith
      exact hOsup_bdry ⟨hx_Osup, hx_UM.2, hx_not_int⟩
    let supDist : R3 → ℝ :=
      fun y => max (|y 0 - y₀ 0|) (max (|y 1 - y₀ 1|) (|y 2 - y₀ 2|))
    have hCont_supDist : Continuous supDist :=
      (((hCont_coord 0).sub continuous_const).abs).max
        ((((hCont_coord 1).sub continuous_const).abs).max
          (((hCont_coord 2).sub continuous_const).abs))
    have hMemV_iff : ∀ y : R3, y ∈ V ↔ supDist y < ρ := by
      intro y
      dsimp only [V, supDist]
      simp only [Set.mem_ofPred_eq, max_lt_iff]
      constructor
      · intro hy
        exact ⟨hy 0, hy 1, hy 2⟩
      · rintro ⟨h0, h1, h2⟩ i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
    let K₁ : Set R3 := φ_ext '' closedCube3 (3 / 4)
    have hSub_34_open1 : closedCube3 (3 / 4) ⊆ openCube3 1 :=
      fun x hx i => lt_of_le_of_lt (hx i) (by norm_num)
    have hSub_34_cl1 : closedCube3 (3 / 4) ⊆ closedCube3 1 :=
      hSub_34_open1.trans hOpenSubCl1
    have hComp_K₁ : IsCompact K₁ :=
      (hCompCube (3 / 4)).image_of_continuousOn (hPL_ext.1.1.mono hSub_34_cl1)
    have h0_in_cl34 : (0 : R3) ∈ closedCube3 (3 / 4) := by
      intro i; simp; norm_num
    have hNe_K₁ : K₁.Nonempty := ⟨φ_ext 0, Set.mem_image_of_mem _ h0_in_cl34⟩
    have hK₁_sub_V : K₁ ⊆ V := by
      rw [← hφ_ext_open]
      exact Set.image_mono hSub_34_open1
    obtain ⟨y_max, hy_max_mem, hMax_K₁⟩ :=
      hComp_K₁.exists_isMaxOn hNe_K₁ hCont_supDist.continuousOn
    have hMax_K₁' : ∀ y ∈ K₁, supDist y ≤ supDist y_max := isMaxOn_iff.mp hMax_K₁
    let m : ℝ := supDist y_max
    have hm_lt_ρ : m < ρ := (hMemV_iff y_max).mp (hK₁_sub_V hy_max_mem)
    have hρm_pos : 0 < ρ - m := by linarith
    have hρm_inv_pos : 0 < (ρ - m)⁻¹ := inv_pos.mpr hρm_pos
    let τ : R3 → ℝ := fun y => max (0 : ℝ) ((ρ - m)⁻¹ * (ρ - supDist y))
    let normInf3 : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
    let h_hat : R3 → ℝ :=
      fun x => max (0 : ℝ) (min (1 / 2 : ℝ) ((2 : ℝ) * ((3 / 4 : ℝ) - normInf3 x)))
    let hat : R3 → ℝ := fun y => min ((1 / 2 : ℝ) * τ y) (h_hat (φ_inv_ext y))
    have hPA4_supDist : IsLatticePA4 (fun q : R3 × ℝ => supDist q.1) :=
      IsLatticePA4.max
        (hPA4_abs (IsLatticePA4.sub (hPA4_coord3 0) (hPA4_const (y₀ 0))))
        (IsLatticePA4.max
          (hPA4_abs (IsLatticePA4.sub (hPA4_coord3 1) (hPA4_const (y₀ 1))))
          (hPA4_abs (IsLatticePA4.sub (hPA4_coord3 2) (hPA4_const (y₀ 2)))))
    have hPA4_τ : IsLatticePA4 (fun q : R3 × ℝ => τ q.1) :=
      IsLatticePA4.max (hPA4_const 0)
        (IsLatticePA4.smul (ρ - m)⁻¹ (IsLatticePA4.sub (hPA4_const ρ) hPA4_supDist))
    have hPA4_normInf_inv : IsLatticePA4 (fun q : R3 × ℝ => normInf3 (φ_inv_ext q.1)) :=
      IsLatticePA4.max (hPA4_abs (hPA4_φinv 0))
        (IsLatticePA4.max (hPA4_abs (hPA4_φinv 1)) (hPA4_abs (hPA4_φinv 2)))
    have hPA4_hhat_inv : IsLatticePA4 (fun q : R3 × ℝ => h_hat (φ_inv_ext q.1)) :=
      IsLatticePA4.max (hPA4_const 0)
        (IsLatticePA4.min (hPA4_const (1 / 2))
          (IsLatticePA4.smul 2 (IsLatticePA4.sub (hPA4_const (3 / 4)) hPA4_normInf_inv)))
    have hPA4_hat : IsLatticePA4 (fun q : R3 × ℝ => hat q.1) :=
      IsLatticePA4.min (IsLatticePA4.smul (1 / 2) hPA4_τ) hPA4_hhat_inv
    have hC12 : ∀ y : R3, 0 ≤ hat y ∧ hat y ≤ 1 / 2 := by
      intro y
      have hτ_nonneg : 0 ≤ τ y := le_max_left 0 _
      have hh_nonneg : 0 ≤ h_hat (φ_inv_ext y) := le_max_left 0 _
      have hh_le_half : h_hat (φ_inv_ext y) ≤ 1 / 2 :=
        max_le (by norm_num) (min_le_left _ _)
      exact ⟨le_min (mul_nonneg (by norm_num) hτ_nonneg) hh_nonneg,
        le_trans (min_le_right _ _) hh_le_half⟩
    have hC13 : ∀ y : R3, y ∉ V → hat y = 0 := by
      intro y hy_notV
      have hρ_le : ρ ≤ supDist y := not_lt.mp (fun hlt => hy_notV ((hMemV_iff y).mpr hlt))
      have hprod_nonpos : (ρ - m)⁻¹ * (ρ - supDist y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hρm_inv_pos) (by linarith)
      have hτ_zero : τ y = 0 := le_antisymm (max_le le_rfl hprod_nonpos) (le_max_left 0 _)
      have hle_zero : hat y ≤ 0 := by
        calc hat y ≤ (1 / 2 : ℝ) * τ y := min_le_left _ _
          _ = 0 := by rw [hτ_zero]; ring
      exact le_antisymm hle_zero (hC12 y).1
    have hC14 : ∀ b ∈ T, 0 < hat b →
        b ∈ V ∧ max (|φ_inv_ext b 0|) (|φ_inv_ext b 1|) < 3 / 4 ∧ φ_inv_ext b 2 = 0 := by
      intro b hbT hpos
      have hbV : b ∈ V := by
        by_contra hb_notV
        have hz : hat b = 0 := hC13 b hb_notV
        linarith
      have hb_bdry : b ∈ M \ interior M := hT_bdry hbT
      have hb_open_img : b ∈ φ_ext '' openCube3 1 := by rwa [hφ_ext_open]
      rcases hb_open_img with ⟨x₀, hx₀_open, hx₀_eq⟩
      have hx_eq : φ_inv_ext b = x₀ := by
        rw [← hx₀_eq]
        exact hPL_ext.2.2.2.2.1 x₀ (hOpenSubCl1 hx₀_open)
      have hb_UM : b ∈ φ_ext '' {w : R3 | w ∈ closedCube3 1 ∧ 0 ≤ w 2} := by
        rw [← hUM_ext_eq]
        exact ⟨hVU hbV, hb_bdry.1⟩
      rcases hb_UM with ⟨w, ⟨hw_cl, hw2⟩, hw_eq⟩
      have hx₀w : x₀ = w := hInj_φext (hOpenSubCl1 hx₀_open) hw_cl (hx₀_eq.trans hw_eq.symm)
      have hx₀2_nonneg : 0 ≤ x₀ 2 := by rwa [hx₀w]
      have hx₀2_not_pos : ¬ (0 < x₀ 2) := by
        intro hx₀2_pos
        have hb_int : b ∈ interior M := by
          rw [← hx₀_eq]
          exact hC7 x₀ hx₀_open hx₀2_pos
        exact hb_bdry.2 hb_int
      have hx₀2_zero : x₀ 2 = 0 := le_antisymm (not_lt.mp hx₀2_not_pos) hx₀2_nonneg
      have hpos_hhat : 0 < h_hat (φ_inv_ext b) := lt_of_lt_of_le hpos (min_le_right _ _)
      have hnorm_lt : normInf3 (φ_inv_ext b) < 3 / 4 := by
        by_contra hge
        have hle : 3 / 4 ≤ normInf3 (φ_inv_ext b) := not_lt.mp hge
        have h1 : (2 : ℝ) * ((3 / 4 : ℝ) - normInf3 (φ_inv_ext b)) ≤ 0 := by linarith
        have h2 : min (1 / 2 : ℝ) ((2 : ℝ) * ((3 / 4 : ℝ) - normInf3 (φ_inv_ext b))) ≤ 0 :=
          le_trans (min_le_right _ _) h1
        have h3 : h_hat (φ_inv_ext b) ≤ 0 := max_le le_rfl h2
        linarith
      have hmax01_le : max (|φ_inv_ext b 0|) (|φ_inv_ext b 1|) ≤ normInf3 (φ_inv_ext b) :=
        max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact ⟨hbV, lt_of_le_of_lt hmax01_le hnorm_lt, by rw [hx_eq, hx₀2_zero]⟩
    let W₀ : Set R3 := V ∩ φ_inv_ext ⁻¹' openCube3 (1 / 2)
    have hOpen_W₀ : IsOpen W₀ :=
      (hPL_ext.2.1.1.mono hVU).isOpen_inter_preimage (hOpenBoxAt y₀ ρ) (hOpenCube (1 / 2))
    have hy₀_in_W₀ : y₀ ∈ W₀ := by
      refine ⟨hy₀_in_V, ?_⟩
      change φ_inv_ext y₀ ∈ openCube3 (1 / 2)
      have hinv_y₀ : φ_inv_ext y₀ = 0 := by
        rw [← hφ_ext0]
        exact hPL_ext.2.2.2.2.1 0 h0_in_cl1
      rw [hinv_y₀]
      intro i
      simp
    have hHat_W₀ : ∀ y ∈ W₀, hat y = 1 / 2 := by
      intro y hy
      have hyU : y ∈ U := hVU hy.1
      have hx_open12 : φ_inv_ext y ∈ openCube3 (1 / 2) := hy.2
      have hx_cl34 : φ_inv_ext y ∈ closedCube3 (3 / 4) :=
        fun i => le_trans (le_of_lt (hx_open12 i)) (by norm_num)
      have hy_K₁ : y ∈ K₁ :=
        ⟨φ_inv_ext y, hx_cl34, hPL_ext.2.2.2.2.2 y hyU⟩
      have hsup_le_m : supDist y ≤ m := hMax_K₁' y hy_K₁
      have h1_le_τ : 1 ≤ τ y := by
        have hsub : ρ - m ≤ ρ - supDist y := by linarith
        have hmul : 1 ≤ (ρ - m)⁻¹ * (ρ - supDist y) := by
          calc (1 : ℝ) = (ρ - m)⁻¹ * (ρ - m) := (inv_mul_cancel₀ (ne_of_gt hρm_pos)).symm
            _ ≤ (ρ - m)⁻¹ * (ρ - supDist y) :=
              mul_le_mul_of_nonneg_left hsub (le_of_lt hρm_inv_pos)
        exact le_trans hmul (le_max_right 0 _)
      have hhalf_le_left : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * τ y := by linarith
      have hnorm_lt_half : normInf3 (φ_inv_ext y) < 1 / 2 :=
        max_lt (hx_open12 0) (max_lt (hx_open12 1) (hx_open12 2))
      have hhalf_le_slope : (1 / 2 : ℝ) ≤ (2 : ℝ) * ((3 / 4 : ℝ) - normInf3 (φ_inv_ext y)) := by
        linarith
      have hh_eq : h_hat (φ_inv_ext y) = 1 / 2 := by
        dsimp only [h_hat]
        rw [min_eq_left hhalf_le_slope, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      dsimp only [hat]
      rw [hh_eq]
      exact min_eq_right hhalf_le_left
    let ch : AnnBdryChart4D := {
      y₀ := y₀
      ρ := ρ
      φ_ext := φ_ext
      φ_inv_ext := φ_inv_ext
      hat := hat
    }
    exact ⟨ch, W₀,
      ⟨hρ_pos, hU_sub_Osup, hPL_ext, hφ_ext0, hφ_ext_open, hUM_ext_eq,
       hC7, hC8, hPA4_φ, hPA4_φinv, hPA4_hat, hC12, hC13, hC14⟩,
      hOpen_W₀, hy₀_in_W₀, hHat_W₀⟩
  let ch_fn : K_mid → AnnBdryChart4D := fun p => Classical.choose (hPointChart p)
  let W_fn : K_mid → Set R3 := fun p => Classical.choose (Classical.choose_spec (hPointChart p))
  have hSpec : ∀ p : K_mid,
      ValidAnnBdryChart4D M O_sup T (ch_fn p) ∧
      IsOpen (W_fn p) ∧
      p.1 ∈ W_fn p ∧
      (∀ y ∈ W_fn p, (ch_fn p).hat y = 1 / 2) :=
    fun p => Classical.choose_spec (Classical.choose_spec (hPointChart p))
  have hCover_Kmid : K_mid ⊆ ⋃ p : K_mid, W_fn p := by
    intro b hb
    exact Set.mem_iUnion.mpr ⟨⟨b, hb⟩, (hSpec ⟨b, hb⟩).2.2.1⟩
  obtain ⟨t, ht_sub⟩ := hComp_Kmid.elim_finite_subcover W_fn (fun p => (hSpec p).2.1) hCover_Kmid
  refine ⟨t.toList.map ch_fn, ?_, ?_⟩
  · intro ch hch
    rcases List.mem_map.mp hch with ⟨p, _, rfl⟩
    exact (hSpec p).1
  · intro b hb
    have hb_union : b ∈ ⋃ p ∈ t, W_fn p := ht_sub hb
    simp only [Set.mem_iUnion] at hb_union
    rcases hb_union with ⟨p, hp_t, hb_W⟩
    exact ⟨ch_fn p, List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp_t, rfl⟩,
      (hSpec p).2.2.2 b hb_W⟩

