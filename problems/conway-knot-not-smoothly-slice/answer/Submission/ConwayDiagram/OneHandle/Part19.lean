import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.OneHandle.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem slit_bary_subdiv_bdry_sep_and_chi (K : List AnnTri3) (hNe : K ≠ []) (hOri : IsOrientedTriSurf2 K) :
    let K₁ := barySubdivSurf K
    IsBdrySeparatedSurf K₁ ∧
    annSurfCarrier K₁ = annSurfCarrier K ∧
    annBdryCarrier K₁ = annBdryCarrier K ∧
    annNegTwoChi K₁ = annNegTwoChi K ∧
    (∀ e' ∈ annBdryEdges K₁,
      ∃ e ∈ annBdryEdges K,
        ∃ α₁ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ ∈ Set.Icc (0 : ℝ) 1,
          e'.1 = (1 - α₁) • e.1 + α₁ • e.2 ∧
          e'.2 = (1 - α₂) • e.1 + α₂ • e.2 ∧
          segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2) :=
by
  let K₁ : List AnnTri3 := barySubdivSurf K
  change IsBdrySeparatedSurf K₁ ∧
    annSurfCarrier K₁ = annSurfCarrier K ∧
    annBdryCarrier K₁ = annBdryCarrier K ∧
    annNegTwoChi K₁ = annNegTwoChi K ∧
    (∀ e' ∈ annBdryEdges K₁,
      ∃ e ∈ annBdryEdges K,
        ∃ α₁ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ ∈ Set.Icc (0 : ℝ) 1,
          e'.1 = (1 - α₁) • e.1 + α₁ • e.2 ∧
          e'.2 = (1 - α₂) • e.1 + α₂ • e.2 ∧
          segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2)

  let edgeMid : R3 → R3 → R3 := fun u w => (1 / 2 : ℝ) • (u + w)
  let triBary : R3 → R3 → R3 → R3 := fun a b c => (1 / 3 : ℝ) • (a + b + c)
  let triCentroid : AnnTri3 → R3 := fun t => triBary t.1 t.2.1 t.2.2
  let triVertSet : AnnTri3 → Set R3 := fun t => {t.1, t.2.1, t.2.2}
  let triEdges : AnnTri3 → List (R3 × R3) := fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

  have hEdgeMidSymm : ∀ u w : R3, edgeMid u w = edgeMid w u := by
    intro u w; dsimp only [edgeMid]; rw [add_comm]

  have hEdgeMidCancelL : ∀ u w₁ w₂ : R3, edgeMid u w₁ = edgeMid u w₂ → w₁ = w₂ := by
    intro u w₁ w₂ h
    have hdiff : w₁ - w₂ = (2 : ℝ) • (edgeMid u w₁ - edgeMid u w₂) := by
      dsimp only [edgeMid]; module
    rw [h, sub_self, smul_zero] at hdiff
    exact sub_eq_zero.mp hdiff

  have hEdgeMidCancelR : ∀ u₁ u₂ w : R3, edgeMid u₁ w = edgeMid u₂ w → u₁ = u₂ := by
    intro u₁ u₂ w h
    rw [hEdgeMidSymm u₁ w, hEdgeMidSymm u₂ w] at h
    exact hEdgeMidCancelL w u₁ u₂ h

  have hMem2 : ∀ {x a b : R3}, x ∈ ({a, b} : Set R3) ↔ x = a ∨ x = b := by
    intro x a b; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

  have hMem3 : ∀ {x a b c : R3}, x ∈ ({a, b, c} : Set R3) ↔ x = a ∨ x = b ∨ x = c := by
    intro x a b c; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

  have hThreeSubEq : ∀ {a b c x y z : R3}, a ≠ b → b ≠ c → c ≠ a →
      a ∈ ({x, y, z} : Set R3) → b ∈ ({x, y, z} : Set R3) → c ∈ ({x, y, z} : Set R3) →
      ({a, b, c} : Set R3) = {x, y, z} := by
    intro a b c x y z hab hbc hca ha hb hc
    rw [hMem3] at ha hb hc
    ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases ha with ha1 | ha2 | ha3 <;> rcases hb with hb1 | hb2 | hb3 <;>
      rcases hc with hc1 | hc2 | hc3
    all_goals
      try (exfalso; exact hab (ha1.trans hb1.symm))
      try (exfalso; exact hab (ha2.trans hb2.symm))
      try (exfalso; exact hab (ha3.trans hb3.symm))
      try (exfalso; exact hbc (hb1.trans hc1.symm))
      try (exfalso; exact hbc (hb2.trans hc2.symm))
      try (exfalso; exact hbc (hb3.trans hc3.symm))
      try (exfalso; exact hca (hc1.trans ha1.symm))
      try (exfalso; exact hca (hc2.trans ha2.symm))
      try (exfalso; exact hca (hc3.trans ha3.symm))
    · rw [ha1, hb2, hc3]
    · rw [ha1, hb3, hc2]; tauto
    · rw [ha2, hb1, hc3]; tauto
    · rw [ha2, hb3, hc1]; tauto
    · rw [ha3, hb1, hc2]; tauto
    · rw [ha3, hb2, hc1]; tauto

  have hMidInHull : ∀ {s : Set R3} {u w : R3},
      u ∈ convexHull ℝ s → w ∈ convexHull ℝ s → edgeMid u w ∈ convexHull ℝ s := by
    intro s u w hu hw
    have h := (convex_convexHull ℝ s) hu hw
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hEq : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • w = edgeMid u w := by
      dsimp only [edgeMid]; module
    rwa [hEq] at h

  
  
  
  have hHull3 : ∀ (a b c y : R3),
      y ∈ convexHull ℝ ({a, b, c} : Set R3) ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          y = w₀ • a + w₁ • b + w₂ • c := by
    intro a b c y
    constructor
    · intro hy
      let C : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧ z = w₀ • a + w₁ • b + w₂ • c}
      have hSub : ({a, b, c} : Set R3) ⊆ C := by
        intro z hz
        rcases hMem3.mp hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
      have hConv : Convex ℝ C := by
        rintro z₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, rfl⟩
          z₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        module
      exact convexHull_min hSub hConv hy
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
      have ha : a ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hb : b ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hc : c ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hConv := convex_convexHull ℝ ({a, b, c} : Set R3)
      rcases eq_or_lt_of_le (add_nonneg hw₁ hw₂) with hzero | hpos
      · have hw₁0 : w₁ = 0 := by linarith
        have hw₂0 : w₂ = 0 := by linarith
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0]; simpa using ha
      · have hne : w₁ + w₂ ≠ 0 := ne_of_gt hpos
        let q : R3 := (w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c
        have hq : q ∈ convexHull ℝ ({a, b, c} : Set R3) :=
          hConv hb hc (div_nonneg hw₁ (le_of_lt hpos)) (div_nonneg hw₂ (le_of_lt hpos))
            (by rw [← add_div, div_self hne])
        have hEq : w₀ • a + (w₁ + w₂) • q = w₀ • a + w₁ • b + w₂ • c := by
          dsimp only [q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne,
            add_assoc]
        rw [← hEq]
        exact hConv ha hq hw₀ (le_of_lt hpos) (by linarith)

  have hAffineUniq : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      ∀ {α₀ α₁ α₂ β₀ β₁ β₂ : ℝ},
        α₀ + α₁ + α₂ = 1 → β₀ + β₁ + β₂ = 1 →
        α₀ • a + α₁ • b + α₂ • c = β₀ • a + β₁ • b + β₂ • c →
        α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
    intro a b c hNC α₀ α₁ α₂ β₀ β₁ β₂ hα hβ hEq
    have hRel : (α₁ - β₁) • (b - a) + (α₂ - β₂) • (c - a) = 0 := by
      have hα0 : α₀ = 1 - α₁ - α₂ := by linarith
      have hβ0 : β₀ = 1 - β₁ - β₂ := by linarith
      have hsub : (α₀ • a + α₁ • b + α₂ • c) - (β₀ • a + β₁ • b + β₂ • c) = 0 :=
        sub_eq_zero.mpr hEq
      rw [hα0, hβ0] at hsub
      calc (α₁ - β₁) • (b - a) + (α₂ - β₂) • (c - a)
          = ((1 - α₁ - α₂) • a + α₁ • b + α₂ • c) - ((1 - β₁ - β₂) • a + β₁ • b + β₂ • c) := by
            module
        _ = 0 := hsub
    have h1 : α₁ = β₁ := by
      by_contra hne1
      have hd1 : α₁ - β₁ ≠ 0 := sub_ne_zero.mpr hne1
      apply hNC
      rw [collinear_iff_of_mem (Set.mem_insert a ({b, c} : Set R3))]
      refine ⟨c - a, fun p hp => ?_⟩
      rcases hMem3.mp hp with hp_eq | hp_eq | hp_eq <;> rw [hp_eq]
      · exact ⟨0, by simp⟩
      · refine ⟨-(α₂ - β₂) / (α₁ - β₁), ?_⟩
        have hb_eq : b - a = (-(α₂ - β₂) / (α₁ - β₁)) • (c - a) := by
          have hmul : (α₁ - β₁)⁻¹ • ((α₁ - β₁) • (b - a) + (α₂ - β₂) • (c - a)) = 0 := by
            rw [hRel, smul_zero]
          rw [smul_add, smul_smul, inv_mul_cancel₀ hd1, one_smul, smul_smul] at hmul
          have h2 := eq_neg_of_add_eq_zero_left hmul
          have hs : -((α₂ - β₂) * (α₁ - β₁)⁻¹) = -(α₂ - β₂) / (α₁ - β₁) := by ring
          rwa [← neg_smul, mul_comm (α₁ - β₁)⁻¹, hs] at h2
        change b = (-(α₂ - β₂) / (α₁ - β₁)) • (c - a) + a
        rw [← hb_eq, sub_add_cancel]
      · exact ⟨1, by change c = (1 : ℝ) • (c - a) + a; simp⟩
    have h2 : α₂ = β₂ := by
      by_contra hne2
      have hd2 : α₂ - β₂ ≠ 0 := sub_ne_zero.mpr hne2
      rw [h1, sub_self, zero_smul, zero_add] at hRel
      rcases smul_eq_zero.mp hRel with h0 | hca
      · exact hd2 h0
      · have hca_eq : c = a := sub_eq_zero.mp hca
        apply hNC
        have hSet : ({a, b, c} : Set R3) = {a, b} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hca_eq]; tauto
        rw [hSet]
        exact collinear_pair ℝ a b
    exact ⟨by linarith, h1, h2⟩

  have hTriVertsNe : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      a ≠ b ∧ b ≠ c ∧ c ≠ a := by
    intro a b c hNC
    refine ⟨?_, ?_, ?_⟩
    · intro hab; apply hNC
      have hS : ({a, b, c} : Set R3) = {a, c} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hab]; tauto
      rw [hS]; exact collinear_pair ℝ a c
    · intro hbc; apply hNC
      have hS : ({a, b, c} : Set R3) = {a, b} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hbc]; tauto
      rw [hS]; exact collinear_pair ℝ a b
    · intro hca; apply hNC
      have hS : ({a, b, c} : Set R3) = {a, b} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hca]; tauto
      rw [hS]; exact collinear_pair ℝ a b

  have hSubHullIff : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      ∀ (S : Set R3) {w₀ w₁ w₂ : ℝ},
        0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        (w₀ • a + w₁ • b + w₂ • c ∈ convexHull ℝ (({a, b, c} : Set R3) ∩ S) ↔
          (0 < w₀ → a ∈ S) ∧ (0 < w₁ → b ∈ S) ∧ (0 < w₂ → c ∈ S)) := by
    intro a b c hNC S w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    constructor
    · intro hy
      let P : Set R3 := {z : R3 | ∃ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        (0 < α₀ → a ∈ S) ∧ (0 < α₁ → b ∈ S) ∧ (0 < α₂ → c ∈ S) ∧
        z = α₀ • a + α₁ • b + α₂ • c}
      have hSub : ({a, b, c} : Set R3) ∩ S ⊆ P := by
        rintro z ⟨hz_abc, hzS⟩
        rcases hMem3.mp hz_abc with hz_eq | hz_eq | hz_eq <;> subst hz_eq
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring,
            fun _ => hzS, fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring,
            fun h => absurd h (lt_irrefl 0), fun _ => hzS, fun h => absurd h (lt_irrefl 0), by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring,
            fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun _ => hzS, by simp⟩
      have hConv : Convex ℝ P := by
        rintro z₁ ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hsum_a, hSa, hSb, hSc, rfl⟩
          z₂ ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hsum_b, hSa', hSb', hSc', rfl⟩ u v hu hv huv
        refine ⟨u * a₀ + v * b₀, u * a₁ + v * b₁, u * a₂ + v * b₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, by module⟩
        · intro hpos
          by_cases ha_pos : 0 < a₀
          · exact hSa ha_pos
          · exact hSa' (by nlinarith)
        · intro hpos
          by_cases ha_pos : 0 < a₁
          · exact hSb ha_pos
          · exact hSb' (by nlinarith)
        · intro hpos
          by_cases ha_pos : 0 < a₂
          · exact hSc ha_pos
          · exact hSc' (by nlinarith)
      obtain ⟨α₀, α₁, α₂, _, _, _, hsum_α, h0, h1, h2, hEq⟩ := convexHull_min hSub hConv hy
      obtain ⟨rfl, rfl, rfl⟩ := hAffineUniq hNC hsum hsum_α hEq
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩
      have hEx : ∃ q₀ : R3, q₀ ∈ ({a, b, c} : Set R3) ∩ S := by
        by_cases hp0 : 0 < w₀
        · exact ⟨a, by simp, h0 hp0⟩
        · by_cases hp1 : 0 < w₁
          · exact ⟨b, by simp, h1 hp1⟩
          · have hp2 : 0 < w₂ := by linarith
            exact ⟨c, by simp, h2 hp2⟩
      obtain ⟨q₀, hq₀⟩ := hEx
      let a' : R3 := if 0 < w₀ then a else q₀
      let b' : R3 := if 0 < w₁ then b else q₀
      let c' : R3 := if 0 < w₂ then c else q₀
      have ha' : a' ∈ ({a, b, c} : Set R3) ∩ S := by
        dsimp only [a']; split_ifs with hp; exact ⟨by simp, h0 hp⟩; exact hq₀
      have hb' : b' ∈ ({a, b, c} : Set R3) ∩ S := by
        dsimp only [b']; split_ifs with hp; exact ⟨by simp, h1 hp⟩; exact hq₀
      have hc' : c' ∈ ({a, b, c} : Set R3) ∩ S := by
        dsimp only [c']; split_ifs with hp; exact ⟨by simp, h2 hp⟩; exact hq₀
      have hEqA : w₀ • a' = w₀ • a := by
        dsimp only [a']; split_ifs with hp
        · rfl
        · have hw₀0 : w₀ = 0 := by linarith
          simp [hw₀0]
      have hEqB : w₁ • b' = w₁ • b := by
        dsimp only [b']; split_ifs with hp
        · rfl
        · have hw₁0 : w₁ = 0 := by linarith
          simp [hw₁0]
      have hEqC : w₂ • c' = w₂ • c := by
        dsimp only [c']; split_ifs with hp
        · rfl
        · have hw₂0 : w₂ = 0 := by linarith
          simp [hw₂0]
      rw [← hEqA, ← hEqB, ← hEqC]
      refine convexHull_mono (fun x hx => ?_)
        ((hHull3 a' b' c' _).mpr ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩)
      rcases hMem3.mp hx with hx_eq | hx_eq | hx_eq <;> rw [hx_eq] <;> assumption

  have hSubHullInter : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      ∀ (S₁ S₂ : Set R3),
        convexHull ℝ (({a, b, c} : Set R3) ∩ S₁) ∩
          convexHull ℝ (({a, b, c} : Set R3) ∩ S₂) =
        convexHull ℝ (({a, b, c} : Set R3) ∩ (S₁ ∩ S₂)) := by
    intro a b c hNC S₁ S₂
    apply Set.Subset.antisymm
    · rintro y ⟨hy₁, hy₂⟩
      have hy_abc : y ∈ convexHull ℝ ({a, b, c} : Set R3) :=
        convexHull_mono Set.inter_subset_left hy₁
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ := (hHull3 a b c y).mp hy_abc
      rw [hSubHullIff hNC S₁ hw₀ hw₁ hw₂ hsum] at hy₁
      rw [hSubHullIff hNC S₂ hw₀ hw₁ hw₂ hsum] at hy₂
      rw [hSubHullIff hNC (S₁ ∩ S₂) hw₀ hw₁ hw₂ hsum]
      exact ⟨fun h => ⟨hy₁.1 h, hy₂.1 h⟩,
             fun h => ⟨hy₁.2.1 h, hy₂.2.1 h⟩,
             fun h => ⟨hy₁.2.2 h, hy₂.2.2 h⟩⟩
    · exact Set.subset_inter
        (convexHull_mono (fun _ hx => ⟨hx.1, hx.2.1⟩))
        (convexHull_mono (fun _ hx => ⟨hx.1, hx.2.2⟩))

  have hSubTriExposedInter : ∀ {a b c q₀ q₁ q₂ : R3},
      ¬ Collinear ℝ ({a, b, c} : Set R3) →
      q₀ ∈ convexHull ℝ ({a, b, c} : Set R3) →
      q₁ ∈ convexHull ℝ ({a, b, c} : Set R3) →
      q₂ ∈ convexHull ℝ ({a, b, c} : Set R3) →
      ∀ (S : Set R3),
        convexHull ℝ ({q₀, q₁, q₂} : Set R3) ∩ convexHull ℝ (({a, b, c} : Set R3) ∩ S) =
          convexHull ℝ (({q₀, q₁, q₂} : Set R3) ∩ convexHull ℝ (({a, b, c} : Set R3) ∩ S)) := by
    intro a b c q₀ q₁ q₂ hNC hq₀ hq₁ hq₂ S
    let H : Set R3 := convexHull ℝ (({a, b, c} : Set R3) ∩ S)
    apply Set.Subset.antisymm
    · rintro z ⟨hz_q, hz_H⟩
      obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hsum_u, rfl⟩ := (hHull3 a b c q₀).mp hq₀
      obtain ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hsum_v, rfl⟩ := (hHull3 a b c q₁).mp hq₁
      obtain ⟨r₀, r₁, r₂, hr₀, hr₁, hr₂, hsum_r, rfl⟩ := (hHull3 a b c q₂).mp hq₂
      obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum_α, rfl⟩ := (hHull3 _ _ _ z).mp hz_q
      let W₀ : ℝ := α₀ * u₀ + α₁ * v₀ + α₂ * r₀
      let W₁ : ℝ := α₀ * u₁ + α₁ * v₁ + α₂ * r₁
      let W₂ : ℝ := α₀ * u₂ + α₁ * v₂ + α₂ * r₂
      have hW_eq : α₀ • (u₀ • a + u₁ • b + u₂ • c) + α₁ • (v₀ • a + v₁ • b + v₂ • c) +
          α₂ • (r₀ • a + r₁ • b + r₂ • c) = W₀ • a + W₁ • b + W₂ • c := by
        dsimp only [W₀, W₁, W₂]; module
      have hW0 : 0 ≤ W₀ := by dsimp only [W₀]; nlinarith
      have hW1 : 0 ≤ W₁ := by dsimp only [W₁]; nlinarith
      have hW2 : 0 ≤ W₂ := by dsimp only [W₂]; nlinarith
      have hW_sum : W₀ + W₁ + W₂ = 1 := by dsimp only [W₀, W₁, W₂]; nlinarith
      rw [hW_eq] at hz_H
      have hSupp := (hSubHullIff hNC S hW0 hW1 hW2 hW_sum).mp hz_H
      have hq₀_in : 0 < α₀ → u₀ • a + u₁ • b + u₂ • c ∈ H := fun hp =>
        (hSubHullIff hNC S hu₀ hu₁ hu₂ hsum_u).mpr
          ⟨fun h => hSupp.1 (by dsimp only [W₀]; nlinarith),
           fun h => hSupp.2.1 (by dsimp only [W₁]; nlinarith),
           fun h => hSupp.2.2 (by dsimp only [W₂]; nlinarith)⟩
      have hq₁_in : 0 < α₁ → v₀ • a + v₁ • b + v₂ • c ∈ H := fun hp =>
        (hSubHullIff hNC S hv₀ hv₁ hv₂ hsum_v).mpr
          ⟨fun h => hSupp.1 (by dsimp only [W₀]; nlinarith),
           fun h => hSupp.2.1 (by dsimp only [W₁]; nlinarith),
           fun h => hSupp.2.2 (by dsimp only [W₂]; nlinarith)⟩
      have hq₂_in : 0 < α₂ → r₀ • a + r₁ • b + r₂ • c ∈ H := fun hp =>
        (hSubHullIff hNC S hr₀ hr₁ hr₂ hsum_r).mpr
          ⟨fun h => hSupp.1 (by dsimp only [W₀]; nlinarith),
           fun h => hSupp.2.1 (by dsimp only [W₁]; nlinarith),
           fun h => hSupp.2.2 (by dsimp only [W₂]; nlinarith)⟩
      let Q₀ := u₀ • a + u₁ • b + u₂ • c
      let Q₁ := v₀ • a + v₁ • b + v₂ • c
      let Q₂ := r₀ • a + r₁ • b + r₂ • c
      change α₀ • Q₀ + α₁ • Q₁ + α₂ • Q₂ ∈ convexHull ℝ (({Q₀, Q₁, Q₂} : Set R3) ∩ H)
      have hEx : ∃ p₀ : R3, p₀ ∈ ({Q₀, Q₁, Q₂} : Set R3) ∩ H := by
        by_cases hp0 : 0 < α₀
        · exact ⟨Q₀, by simp, hq₀_in hp0⟩
        · by_cases hp1 : 0 < α₁
          · exact ⟨Q₁, by simp, hq₁_in hp1⟩
          · have hp2 : 0 < α₂ := by linarith
            exact ⟨Q₂, by simp, hq₂_in hp2⟩
      obtain ⟨p₀, hp₀⟩ := hEx
      let p₀' := if 0 < α₀ then Q₀ else p₀
      let p₁' := if 0 < α₁ then Q₁ else p₀
      let p₂' := if 0 < α₂ then Q₂ else p₀
      have hp₀'_in : p₀' ∈ ({Q₀, Q₁, Q₂} : Set R3) ∩ H := by
        dsimp only [p₀']; split_ifs with hp; exact ⟨by simp, hq₀_in hp⟩; exact hp₀
      have hp₁'_in : p₁' ∈ ({Q₀, Q₁, Q₂} : Set R3) ∩ H := by
        dsimp only [p₁']; split_ifs with hp; exact ⟨by simp, hq₁_in hp⟩; exact hp₀
      have hp₂'_in : p₂' ∈ ({Q₀, Q₁, Q₂} : Set R3) ∩ H := by
        dsimp only [p₂']; split_ifs with hp; exact ⟨by simp, hq₂_in hp⟩; exact hp₀
      have hE0 : α₀ • p₀' = α₀ • Q₀ := by
        dsimp only [p₀']; split_ifs with hp; rfl; simp [show α₀ = 0 by linarith]
      have hE1 : α₁ • p₁' = α₁ • Q₁ := by
        dsimp only [p₁']; split_ifs with hp; rfl; simp [show α₁ = 0 by linarith]
      have hE2 : α₂ • p₂' = α₂ • Q₂ := by
        dsimp only [p₂']; split_ifs with hp; rfl; simp [show α₂ = 0 by linarith]
      rw [← hE0, ← hE1, ← hE2]
      refine convexHull_mono (fun x hx => ?_)
        ((hHull3 p₀' p₁' p₂' _).mpr ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum_α, rfl⟩)
      rcases hMem3.mp hx with hx_eq | hx_eq | hx_eq <;> rw [hx_eq] <;> assumption
    · exact Set.subset_inter
        (convexHull_mono Set.inter_subset_left)
        (convexHull_min Set.inter_subset_right (convex_convexHull ℝ _))

  
  
  
  have hMemVerts : ∀ (L : List AnnTri3) (v : R3),
      v ∈ annSurfVerts L ↔ ∃ t ∈ L, v ∈ triVertSet t := by
    let _ : DecidableEq R3 := Classical.decEq R3
    intro L v
    dsimp only [annSurfVerts, triVertSet]
    rw [List.mem_dedup, List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]

  have hVertsNodup : ∀ (L : List AnnTri3), (annSurfVerts L).Nodup := by
    let _ : DecidableEq R3 := Classical.decEq R3
    intro L; dsimp only [annSurfVerts]; exact List.nodup_dedup _

  have hMemDirEdges : ∀ (L : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges L ↔ ∃ t ∈ L, e ∈ triEdges t := by
    intro L e; dsimp only [annDirEdges, triEdges]; exact List.mem_flatMap

  have hDirEdgeEndpoints : ∀ {e : R3 × R3}, e ∈ annDirEdges K →
      ∃ t ∈ K, e ∈ triEdges t ∧ e.1 ∈ triVertSet t ∧ e.2 ∈ triVertSet t ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨t, ht, het⟩ := (hMemDirEdges K e).mp he
    have hne := hTriVertsNe (hOri.2.2.1 t ht)
    refine ⟨t, ht, het, ?_⟩
    dsimp only [triEdges, triVertSet] at het ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at het
    rcases het with rfl | rfl | rfl
    · exact ⟨by simp, by simp, hne.1⟩
    · exact ⟨by simp, by simp, hne.2.1⟩
    · exact ⟨by simp, by simp, hne.2.2⟩

  have hOldInTriIff : ∀ {t₀ t' : AnnTri3} {v : R3},
      t₀ ∈ K → v ∈ triVertSet t₀ → t' ∈ K → (v ∈ annTriSet t' ↔ v ∈ triVertSet t') := by
    intro t₀ t' v ht₀ hv₀ ht'
    constructor
    · intro hv'
      have hInter : v ∈ annTriSet t₀ ∩ annTriSet t' :=
        ⟨subset_convexHull ℝ (triVertSet t₀) hv₀, hv'⟩
      rw [hOri.2.2.2.1 t₀ ht₀ t' ht'] at hInter
      have hNC₀ := hOri.2.2.1 t₀ ht₀
      rcases hMem3.mp hv₀ with hv_eq | hv_eq | hv_eq <;> rw [hv_eq] at hInter ⊢
      · have hI1 : (1 : ℝ) • t₀.1 + (0 : ℝ) • t₀.2.1 + (0 : ℝ) • t₀.2.2 ∈
            convexHull ℝ (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ triVertSet t') := by
          simpa only [one_smul, zero_smul, add_zero] using hInter
        exact ((hSubHullIff hNC₀ (triVertSet t') zero_le_one le_rfl le_rfl (by ring)).mp hI1).1 zero_lt_one
      · have hI2 : (0 : ℝ) • t₀.1 + (1 : ℝ) • t₀.2.1 + (0 : ℝ) • t₀.2.2 ∈
            convexHull ℝ (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ triVertSet t') := by
          simpa only [one_smul, zero_smul, zero_add, add_zero] using hInter
        exact ((hSubHullIff hNC₀ (triVertSet t') le_rfl zero_le_one le_rfl (by ring)).mp hI2).2.1 zero_lt_one
      · have hI3 : (0 : ℝ) • t₀.1 + (0 : ℝ) • t₀.2.1 + (1 : ℝ) • t₀.2.2 ∈
            convexHull ℝ (({t₀.1, t₀.2.1, t₀.2.2} : Set R3) ∩ triVertSet t') := by
          simpa only [one_smul, zero_smul, zero_add] using hInter
        exact ((hSubHullIff hNC₀ (triVertSet t') le_rfl le_rfl zero_le_one (by ring)).mp hI3).2.2 zero_lt_one
    · exact fun hv => subset_convexHull ℝ (triVertSet t') hv

  have hMidWeightsOnTri : ∀ {t : AnnTri3} {u w : R3},
      t ∈ K → u ∈ triVertSet t → w ∈ triVertSet t → u ≠ w →
      (edgeMid u w = (1 / 2 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1 + (0 : ℝ) • t.2.2 ∧
        ((u = t.1 ∧ w = t.2.1) ∨ (u = t.2.1 ∧ w = t.1))) ∨
      (edgeMid u w = (0 : ℝ) • t.1 + (1 / 2 : ℝ) • t.2.1 + (1 / 2 : ℝ) • t.2.2 ∧
        ((u = t.2.1 ∧ w = t.2.2) ∨ (u = t.2.2 ∧ w = t.2.1))) ∨
      (edgeMid u w = (1 / 2 : ℝ) • t.1 + (0 : ℝ) • t.2.1 + (1 / 2 : ℝ) • t.2.2 ∧
        ((u = t.1 ∧ w = t.2.2) ∨ (u = t.2.2 ∧ w = t.1))) := by
    intro t u w _ hu hw huw
    rcases hMem3.mp hu with hu_eq | hu_eq | hu_eq <;>
      rcases hMem3.mp hw with hw_eq | hw_eq | hw_eq <;>
      rw [hu_eq, hw_eq] at huw ⊢
    · exact absurd rfl huw
    · left; refine ⟨by dsimp only [edgeMid]; module, Or.inl ⟨rfl, rfl⟩⟩
    · right; right; refine ⟨by dsimp only [edgeMid]; module, Or.inl ⟨rfl, rfl⟩⟩
    · left; refine ⟨by dsimp only [edgeMid]; module, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl huw
    · right; left; refine ⟨by dsimp only [edgeMid]; module, Or.inl ⟨rfl, rfl⟩⟩
    · right; right; refine ⟨by dsimp only [edgeMid]; module, Or.inr ⟨rfl, rfl⟩⟩
    · right; left; refine ⟨by dsimp only [edgeMid]; module, Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl huw

  have hMidInTriIff : ∀ {t₀ t' : AnnTri3} {u w : R3},
      t₀ ∈ K → u ∈ triVertSet t₀ → w ∈ triVertSet t₀ → u ≠ w → t' ∈ K →
      (edgeMid u w ∈ annTriSet t' ↔ u ∈ triVertSet t' ∧ w ∈ triVertSet t') := by
    intro t₀ t' u w ht₀ hu₀ hw₀ huw ht'
    constructor
    · intro hm'
      have hm₀ : edgeMid u w ∈ annTriSet t₀ :=
        hMidInHull (subset_convexHull ℝ _ hu₀) (subset_convexHull ℝ _ hw₀)
      have hInter : edgeMid u w ∈ annTriSet t₀ ∩ annTriSet t' := ⟨hm₀, hm'⟩
      rw [hOri.2.2.2.1 t₀ ht₀ t' ht'] at hInter
      have hNC₀ := hOri.2.2.1 t₀ ht₀
      rcases hMidWeightsOnTri ht₀ hu₀ hw₀ huw with ⟨hE, hPair⟩ | ⟨hE, hPair⟩ | ⟨hE, hPair⟩
      · rw [hE] at hInter
        have hS := (hSubHullIff hNC₀ (triVertSet t') (by norm_num) (by norm_num) le_rfl (by norm_num)).mp hInter
        rcases hPair with ⟨hu_e, hw_e⟩ | ⟨hu_e, hw_e⟩ <;> rw [hu_e, hw_e]
        · exact ⟨hS.1 (by norm_num), hS.2.1 (by norm_num)⟩
        · exact ⟨hS.2.1 (by norm_num), hS.1 (by norm_num)⟩
      · rw [hE] at hInter
        have hS := (hSubHullIff hNC₀ (triVertSet t') le_rfl (by norm_num) (by norm_num) (by norm_num)).mp hInter
        rcases hPair with ⟨hu_e, hw_e⟩ | ⟨hu_e, hw_e⟩ <;> rw [hu_e, hw_e]
        · exact ⟨hS.2.1 (by norm_num), hS.2.2 (by norm_num)⟩
        · exact ⟨hS.2.2 (by norm_num), hS.2.1 (by norm_num)⟩
      · rw [hE] at hInter
        have hS := (hSubHullIff hNC₀ (triVertSet t') (by norm_num) le_rfl (by norm_num) (by norm_num)).mp hInter
        rcases hPair with ⟨hu_e, hw_e⟩ | ⟨hu_e, hw_e⟩ <;> rw [hu_e, hw_e]
        · exact ⟨hS.1 (by norm_num), hS.2.2 (by norm_num)⟩
        · exact ⟨hS.2.2 (by norm_num), hS.1 (by norm_num)⟩
    · rintro ⟨hu', hw'⟩
      exact hMidInHull (subset_convexHull ℝ _ hu') (subset_convexHull ℝ _ hw')

  have hCentInTri : ∀ {t : AnnTri3}, triCentroid t ∈ annTriSet t := by
    intro t
    refine (hHull3 t.1 t.2.1 t.2.2 (triCentroid t)).mpr
      ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    dsimp only [triCentroid, triBary]; module

  have hCentInTriIff : ∀ {t t' : AnnTri3},
      t ∈ K → t' ∈ K → (triCentroid t ∈ annTriSet t' ↔ triVertSet t = triVertSet t') := by
    intro t t' ht ht'
    constructor
    · intro hg'
      have hInter : triCentroid t ∈ annTriSet t ∩ annTriSet t' := ⟨hCentInTri, hg'⟩
      rw [hOri.2.2.2.1 t ht t' ht'] at hInter
      have hNC := hOri.2.2.1 t ht
      have hE : triCentroid t = (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 := by
        dsimp only [triCentroid, triBary]; module
      rw [hE] at hInter
      have hS := (hSubHullIff hNC (triVertSet t') (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hInter
      obtain ⟨hne12, hne23, hne31⟩ := hTriVertsNe hNC
      exact hThreeSubEq hne12 hne23 hne31 (hS.1 (by norm_num)) (hS.2.1 (by norm_num)) (hS.2.2 (by norm_num))
    · intro hEq
      change triCentroid t ∈ convexHull ℝ (triVertSet t')
      rw [← hEq]; exact hCentInTri

  
  have hD1 : ∀ {v : R3} {e : R3 × R3},
      v ∈ annSurfVerts K → e ∈ annDirEdges K → v ≠ edgeMid e.1 e.2 := by
    intro v e hv he hEq
    obtain ⟨t₀, ht₀, hv₀⟩ := (hMemVerts K v).mp hv
    obtain ⟨t₁, ht₁, _, he1, he2, hne⟩ := hDirEdgeEndpoints he
    have hm_in : edgeMid e.1 e.2 ∈ annTriSet t₁ :=
      (hMidInTriIff ht₁ he1 he2 hne ht₁).mpr ⟨he1, he2⟩
    rw [← hEq] at hm_in
    have hv₁ : v ∈ triVertSet t₁ := (hOldInTriIff ht₀ hv₀ ht₁).mp hm_in
    have hNC₁ := hOri.2.2.1 t₁ ht₁
    have hv_w : (v = (1 : ℝ) • t₁.1 + (0 : ℝ) • t₁.2.1 + (0 : ℝ) • t₁.2.2) ∨
        (v = (0 : ℝ) • t₁.1 + (1 : ℝ) • t₁.2.1 + (0 : ℝ) • t₁.2.2) ∨
        (v = (0 : ℝ) • t₁.1 + (0 : ℝ) • t₁.2.1 + (1 : ℝ) • t₁.2.2) := by
      rcases hMem3.mp hv₁ with hv_eq | hv_eq | hv_eq <;> rw [hv_eq]
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (by simp))
    rcases hMidWeightsOnTri ht₁ he1 he2 hne with ⟨hm_w, _⟩ | ⟨hm_w, _⟩ | ⟨hm_w, _⟩ <;>
      rcases hv_w with hv_e | hv_e | hv_e
    all_goals
      have hU := hAffineUniq hNC₁ (by norm_num) (by norm_num) (hv_e.symm.trans (hEq.trans hm_w))
      linarith [hU.1, hU.2.1, hU.2.2]

  
  have hD2 : ∀ {t : AnnTri3} {v : R3},
      t ∈ K → v ∈ annSurfVerts K → triCentroid t ≠ v := by
    intro t v ht hv hEq
    obtain ⟨t₀, ht₀, hv₀⟩ := (hMemVerts K v).mp hv
    have hv_t : v ∈ triVertSet t := (hOldInTriIff ht₀ hv₀ ht).mp (hEq ▸ hCentInTri)
    have hNC := hOri.2.2.1 t ht
    have hg_w : triCentroid t = (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 := by
      dsimp only [triCentroid, triBary]; module
    rcases hMem3.mp hv_t with hv_eq | hv_eq | hv_eq <;> rw [hv_eq] at hEq
    · have hv_w : t.1 = (1 : ℝ) • t.1 + (0 : ℝ) • t.2.1 + (0 : ℝ) • t.2.2 := by simp
      have hU := hAffineUniq hNC (by norm_num) (by norm_num) (hg_w.symm.trans (hEq.trans hv_w))
      linarith [hU.1]
    · have hv_w : t.2.1 = (0 : ℝ) • t.1 + (1 : ℝ) • t.2.1 + (0 : ℝ) • t.2.2 := by simp
      have hU := hAffineUniq hNC (by norm_num) (by norm_num) (hg_w.symm.trans (hEq.trans hv_w))
      linarith [hU.2.1]
    · have hv_w : t.2.2 = (0 : ℝ) • t.1 + (0 : ℝ) • t.2.1 + (1 : ℝ) • t.2.2 := by simp
      have hU := hAffineUniq hNC (by norm_num) (by norm_num) (hg_w.symm.trans (hEq.trans hv_w))
      linarith [hU.2.2]

  
  have hD3 : ∀ {t : AnnTri3} {e : R3 × R3},
      t ∈ K → e ∈ annDirEdges K → triCentroid t ≠ edgeMid e.1 e.2 := by
    intro t e ht he hEq
    obtain ⟨t₁, ht₁, _, he1, he2, hne⟩ := hDirEdgeEndpoints he
    obtain ⟨he1_t, he2_t⟩ := (hMidInTriIff ht₁ he1 he2 hne ht).mp (hEq ▸ hCentInTri)
    have hNC := hOri.2.2.1 t ht
    have hg_w : triCentroid t = (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 := by
      dsimp only [triCentroid, triBary]; module
    rcases hMidWeightsOnTri ht he1_t he2_t hne with ⟨hm_w, _⟩ | ⟨hm_w, _⟩ | ⟨hm_w, _⟩
    all_goals
      have hU := hAffineUniq hNC (by norm_num) (by norm_num) (hg_w.symm.trans (hEq.trans hm_w))
      linarith [hU.1, hU.2.1, hU.2.2]

  
  have hMidPairRigidity : ∀ {e₁ e₂ : R3 × R3},
      e₁ ∈ annDirEdges K → e₂ ∈ annDirEdges K →
      edgeMid e₁.1 e₁.2 = edgeMid e₂.1 e₂.2 →
      e₁ = e₂ ∨ e₁ = (e₂.2, e₂.1) := by
    intro e₁ e₂ he₁ he₂ hEq
    obtain ⟨t₁, ht₁, _, h1a, h1b, hne₁⟩ := hDirEdgeEndpoints he₁
    obtain ⟨t₂, ht₂, _, h2a, h2b, hne₂⟩ := hDirEdgeEndpoints he₂
    have hm₁_in : edgeMid e₁.1 e₁.2 ∈ annTriSet t₁ :=
      (hMidInTriIff ht₁ h1a h1b hne₁ ht₁).mpr ⟨h1a, h1b⟩
    obtain ⟨h2a_t1, h2b_t1⟩ := (hMidInTriIff ht₂ h2a h2b hne₂ ht₁).mp (hEq ▸ hm₁_in)
    have hNC₁ := hOri.2.2.1 t₁ ht₁
    rcases hMidWeightsOnTri ht₁ h1a h1b hne₁ with ⟨hm₁_w, hP₁⟩ | ⟨hm₁_w, hP₁⟩ | ⟨hm₁_w, hP₁⟩ <;>
      rcases hMidWeightsOnTri ht₁ h2a_t1 h2b_t1 hne₂ with ⟨hm₂_w, hP₂⟩ | ⟨hm₂_w, hP₂⟩ | ⟨hm₂_w, hP₂⟩
    all_goals
      have hU := hAffineUniq hNC₁ (by norm_num) (by norm_num) (hm₁_w.symm.trans (hEq.trans hm₂_w))
      first
      | linarith [hU.1, hU.2.1, hU.2.2]
      | (rcases hP₁ with ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ <;> rcases hP₂ with ⟨h2x, h2y⟩ | ⟨h2x, h2y⟩
         · exact Or.inl (Prod.ext (h1x.trans h2x.symm) (h1y.trans h2y.symm))
         · exact Or.inr (Prod.ext (h1x.trans h2y.symm) (h1y.trans h2x.symm))
         · exact Or.inr (Prod.ext (h1x.trans h2y.symm) (h1y.trans h2x.symm))
         · exact Or.inl (Prod.ext (h1x.trans h2x.symm) (h1y.trans h2y.symm)))

  
  have hUniqueTriOfDirEdge : ∀ {t₁ t₂ : AnnTri3} {e : R3 × R3},
      t₁ ∈ K → t₂ ∈ K → e ∈ triEdges t₁ → e ∈ triEdges t₂ → t₁ = t₂ := by
    have hAux : ∀ (L : List AnnTri3), L.Nodup → (annDirEdges L).Nodup →
        ∀ {t₁ t₂ : AnnTri3} {e : R3 × R3},
          t₁ ∈ L → t₂ ∈ L → e ∈ triEdges t₁ → e ∈ triEdges t₂ → t₁ = t₂ := by
      intro L hNdL hNdE
      induction L with
      | nil => intro _ _ _ h; cases h
      | cons t ts ih =>
        rw [List.nodup_cons] at hNdL
        dsimp only [annDirEdges] at hNdE
        rw [List.flatMap_cons, List.nodup_append] at hNdE
        intro t₁ t₂ e ht₁ ht₂ he₁ he₂
        rcases List.mem_cons.mp ht₁ with rfl | ht₁_ts <;>
          rcases List.mem_cons.mp ht₂ with rfl | ht₂_ts
        · rfl
        · exfalso
          exact hNdE.2.2 e he₁ e ((hMemDirEdges ts e).mpr ⟨t₂, ht₂_ts, he₂⟩) rfl
        · exfalso
          exact hNdE.2.2 e he₂ e ((hMemDirEdges ts e).mpr ⟨t₁, ht₁_ts, he₁⟩) rfl
        · exact ih hNdL.2 hNdE.2.1 ht₁_ts ht₂_ts he₁ he₂
    intro t₁ t₂ e
    exact hAux K hOri.1 hOri.2.1

  
  have hNoPillows : ∀ {t₁ t₂ : AnnTri3},
      t₁ ∈ K → t₂ ∈ K → triVertSet t₁ = triVertSet t₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ hVeq
    obtain ⟨a, b, c⟩ := t₁
    obtain ⟨x, y, z⟩ := t₂
    obtain ⟨hab, hbc, hca⟩ := hTriVertsNe (hOri.2.2.1 (a, b, c) ht₁)
    obtain ⟨hxy, hyz, hzx⟩ := hTriVertsNe (hOri.2.2.1 (x, y, z) ht₂)
    have hx_in : x ∈ ({a, b, c} : Set R3) := by
      change x ∈ triVertSet (a, b, c); rw [hVeq]; exact Set.mem_insert x _
    have hy_in : y ∈ ({a, b, c} : Set R3) := by
      change y ∈ triVertSet (a, b, c); rw [hVeq]; simp [triVertSet]
    have hz_in : z ∈ ({a, b, c} : Set R3) := by
      change z ∈ triVertSet (a, b, c); rw [hVeq]; simp [triVertSet]
    have hOddContra : ((x = a ∧ y = c ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a) ∨
        (x = b ∧ y = a ∧ z = c)) → False := by
      intro hOdd
      have ha_vert : a ∈ annSurfVerts K :=
        (hMemVerts K a).mpr ⟨(a, b, c), ht₁, Set.mem_insert a _⟩
      have hbc_link : (b, c) ∈ annLinkArrows K a := by
        dsimp only [annLinkArrows]
        refine List.mem_filterMap.mpr ⟨(a, b, c), ht₁, ?_⟩
        simp
      have hcb_link : (c, b) ∈ annLinkArrows K a := by
        dsimp only [annLinkArrows]
        refine List.mem_filterMap.mpr ⟨(x, y, z), ht₂, ?_⟩
        rcases hOdd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp
        · simp [hca.symm, hab]
        · simp [hab]
      obtain ⟨us, hus_nd, _, hFan⟩ := hOri.2.2.2.2 a ha_vert
      rcases hFan with ⟨hk3, hPerm⟩ | ⟨hk2, hPerm⟩
      · have hbc_m := hPerm.mem_iff.mp hbc_link
        have hcb_m := hPerm.mem_iff.mp hcb_link
        rw [List.mem_map] at hbc_m hcb_m
        obtain ⟨i, _, hi_eq⟩ := hbc_m
        obtain ⟨j, _, hj_eq⟩ := hcb_m
        obtain ⟨hi1, hi2⟩ := Prod.mk.inj hi_eq
        obtain ⟨hj1, hj2⟩ := Prod.mk.inj hj_eq
        have hij1 : i.val = (j.val + 1) % us.length :=
          (hus_nd.getElem_inj_iff).mp (hi1.trans hj2.symm)
        have hij2 : j.val = (i.val + 1) % us.length :=
          (hus_nd.getElem_inj_iff).mp (hj1.trans hi2.symm)
        have hi_lt := i.isLt
        have hj_lt := j.isLt
        by_cases hi_end : i.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hi_end] at hij2
          by_cases hj_end : j.val + 1 < us.length
          · rw [Nat.mod_eq_of_lt hj_end] at hij1; omega
          · have hj_eq_len : j.val + 1 = us.length := by omega
            rw [hj_eq_len, Nat.mod_self] at hij1; omega
        · have hi_eq_len : i.val + 1 = us.length := by omega
          rw [hi_eq_len, Nat.mod_self] at hij2
          have hj_end : j.val + 1 < us.length := by omega
          rw [Nat.mod_eq_of_lt hj_end] at hij1; omega
      · have hbc_m := hPerm.mem_iff.mp hbc_link
        have hcb_m := hPerm.mem_iff.mp hcb_link
        rw [List.mem_map] at hbc_m hcb_m
        obtain ⟨i, _, hi_eq⟩ := hbc_m
        obtain ⟨j, _, hj_eq⟩ := hcb_m
        obtain ⟨hi1, hi2⟩ := Prod.mk.inj hi_eq
        obtain ⟨hj1, hj2⟩ := Prod.mk.inj hj_eq
        have hij1 : i.val = j.val + 1 := (hus_nd.getElem_inj_iff).mp (hi1.trans hj2.symm)
        have hij2 : j.val = i.val + 1 := (hus_nd.getElem_inj_iff).mp (hj1.trans hi2.symm)
        omega
    rcases hMem3.mp hx_in with hx_e | hx_e | hx_e <;>
      rcases hMem3.mp hy_in with hy_e | hy_e | hy_e <;>
      rcases hMem3.mp hz_in with hz_e | hz_e | hz_e <;>
      rw [hx_e, hy_e, hz_e] at ht₂ hxy hyz hzx hOddContra ⊢
    all_goals
      try (exfalso; exact hxy rfl)
      try (exfalso; exact hyz rfl)
      try (exfalso; exact hzx rfl)
    · exfalso; exact hOddContra (Or.inl ⟨rfl, rfl, rfl⟩)
    · exfalso; exact hOddContra (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · exact hUniqueTriOfDirEdge (e := (a, b)) ht₁ ht₂ (by simp [triEdges]) (by simp [triEdges])
    · exact hUniqueTriOfDirEdge (e := (a, b)) ht₁ ht₂ (by simp [triEdges]) (by simp [triEdges])
    · exfalso; exact hOddContra (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

  
  have hCentInj : ∀ {t₁ t₂ : AnnTri3},
      t₁ ∈ K → t₂ ∈ K → triCentroid t₁ = triCentroid t₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ hEq
    have hg_in : triCentroid t₁ ∈ annTriSet t₂ := hEq ▸ hCentInTri
    exact hNoPillows ht₁ ht₂ ((hCentInTriIff ht₁ ht₂).mp hg_in)

  
  
  
  have hSectorNC : ∀ {u v w : R3}, ¬ Collinear ℝ ({u, v, w} : Set R3) →
      ¬ Collinear ℝ ({triBary u v w, u, edgeMid u v} : Set R3) := by
    intro u v w hNC hCol
    apply hNC
    rw [collinear_iff_of_mem (Set.mem_insert u ({v, w} : Set R3))]
    rw [collinear_iff_of_mem (by simp : u ∈ ({triBary u v w, u, edgeMid u v} : Set R3))] at hCol
    obtain ⟨d, hd⟩ := hCol
    obtain ⟨r_g, hrg⟩ := hd (triBary u v w) (by simp)
    obtain ⟨r_m, hrm⟩ := hd (edgeMid u v) (by simp)
    change triBary u v w = r_g • d + u at hrg
    change edgeMid u v = r_m • d + u at hrm
    refine ⟨d, fun p hp => ?_⟩
    rcases hMem3.mp hp with hp_e | hp_e | hp_e <;> rw [hp_e]
    · exact ⟨0, by simp⟩
    · refine ⟨2 * r_m, ?_⟩
      change v = (2 * r_m) • d + u
      calc v = (2 : ℝ) • edgeMid u v - u := by dsimp only [edgeMid]; module
        _ = (2 : ℝ) • (r_m • d + u) - u := by rw [hrm]
        _ = (2 * r_m) • d + u := by module
    · refine ⟨3 * r_g - 2 * r_m, ?_⟩
      change w = (3 * r_g - 2 * r_m) • d + u
      calc w = (3 : ℝ) • triBary u v w - (2 : ℝ) • edgeMid u v := by
            dsimp only [triBary, edgeMid]; module
        _ = (3 : ℝ) • (r_g • d + u) - (2 : ℝ) • (r_m • d + u) := by rw [hrg, hrm]
        _ = (3 * r_g - 2 * r_m) • d + u := by module

  have hSectorIff : ∀ {u v w : R3}, ¬ Collinear ℝ ({u, v, w} : Set R3) →
      ∀ {lu lv lw : ℝ}, 0 ≤ lu → 0 ≤ lv → 0 ≤ lw → lu + lv + lw = 1 →
      (lu • u + lv • v + lw • w ∈ convexHull ℝ ({triBary u v w, u, edgeMid u v} : Set R3) ↔
        lw ≤ lv ∧ lv ≤ lu) := by
    intro u v w hNC lu lv lw hlu hlv hlw hsum
    constructor
    · intro hy
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum_α, hEq⟩ := (hHull3 _ _ _ _).mp hy
      have hExpand : α • triBary u v w + β • u + γ • edgeMid u v =
          (α / 3 + β + γ / 2) • u + (α / 3 + γ / 2) • v + (α / 3) • w := by
        dsimp only [triBary, edgeMid]; module
      rw [hExpand] at hEq
      have hU := hAffineUniq hNC hsum (by linarith) hEq
      exact ⟨by linarith [hU.2.1, hU.2.2], by linarith [hU.1, hU.2.1]⟩
    · rintro ⟨hlwv, hlvlu⟩
      refine (hHull3 _ _ _ _).mpr
        ⟨3 * lw, lu - lv, 2 * (lv - lw), by linarith, by linarith, by linarith, by linarith, ?_⟩
      dsimp only [triBary, edgeMid]; module

  have hPermNC : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      ¬ Collinear ℝ ({b, a, c} : Set R3) ∧
      ¬ Collinear ℝ ({b, c, a} : Set R3) ∧
      ¬ Collinear ℝ ({c, b, a} : Set R3) ∧
      ¬ Collinear ℝ ({c, a, b} : Set R3) ∧
      ¬ Collinear ℝ ({a, c, b} : Set R3) := by
    intro a b c hNC
    have h1 : ({b, a, c} : Set R3) = {a, b, c} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h2 : ({b, c, a} : Set R3) = {a, b, c} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h3 : ({c, b, a} : Set R3) = {a, b, c} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h4 : ({c, a, b} : Set R3) = {a, b, c} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h5 : ({a, c, b} : Set R3) = {a, b, c} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact ⟨by rwa [h1], by rwa [h2], by rwa [h3], by rwa [h4], by rwa [h5]⟩

  have hSubTriVertInParent : ∀ {t τ : AnnTri3}, τ ∈ barySubdivTri t →
      τ.1 ∈ annTriSet t ∧ τ.2.1 ∈ annTriSet t ∧ τ.2.2 ∈ annTriSet t ∧
      annTriSet τ ⊆ annTriSet t := by
    intro t τ hτ
    obtain ⟨a, b, c⟩ := t
    have ha : a ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
    have hg : triBary a b c ∈ annTriSet (a, b, c) := hCentInTri
    have hmab : edgeMid a b ∈ annTriSet (a, b, c) := hMidInHull ha hb
    have hmbc : edgeMid b c ∈ annTriSet (a, b, c) := hMidInHull hb hc
    have hmca : edgeMid c a ∈ annTriSet (a, b, c) := hMidInHull hc ha
    have hVerts : τ.1 ∈ annTriSet (a, b, c) ∧ τ.2.1 ∈ annTriSet (a, b, c) ∧
        τ.2.2 ∈ annTriSet (a, b, c) := by
      dsimp only [barySubdivTri] at hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hg, ha, hmab⟩
      · exact ⟨hg, hmab, hb⟩
      · exact ⟨hg, hb, hmbc⟩
      · exact ⟨hg, hmbc, hc⟩
      · exact ⟨hg, hc, hmca⟩
      · exact ⟨hg, hmca, ha⟩
    refine ⟨hVerts.1, hVerts.2.1, hVerts.2.2, convexHull_min (fun x hx => ?_) (convex_convexHull ℝ _)⟩
    rcases hMem3.mp hx with hx_e | hx_e | hx_e <;> rw [hx_e]
    · exact hVerts.1
    · exact hVerts.2.1
    · exact hVerts.2.2

  
  have hK1_ne : K₁ ≠ [] := by
    intro hEmpty
    cases hK : K with
    | nil => exact hNe hK
    | cons t ts =>
      dsimp only [K₁, barySubdivSurf] at hEmpty
      rw [hK, List.flatMap_cons, List.append_eq_nil_iff] at hEmpty
      have h6 : (barySubdivTri t).length = 6 := rfl
      rw [hEmpty.1] at h6
      exact absurd h6 (by decide)

  
  have hCarEq : annSurfCarrier K₁ = annSurfCarrier K := by
    apply Set.Subset.antisymm
    · rintro y ⟨τ, hτK1, hyτ⟩
      dsimp only [K₁, barySubdivSurf] at hτK1
      obtain ⟨t, htK, hτt⟩ := List.mem_flatMap.mp hτK1
      exact ⟨t, htK, (hSubTriVertInParent hτt).2.2.2 hyτ⟩
    · rintro y ⟨t, htK, hyt⟩
      obtain ⟨a, b, c⟩ := t
      have hNC := hOri.2.2.1 (a, b, c) htK
      obtain ⟨hNC_bac, hNC_bca, hNC_cba, hNC_cab, hNC_acb⟩ := hPermNC hNC
      obtain ⟨wa, wb, wc, hwa, hwb, hwc, hsum, rfl⟩ := (hHull3 a b c y).mp hyt
      have hMemSub : ∀ τ ∈ barySubdivTri (a, b, c), τ ∈ K₁ :=
        fun τ hτ => List.mem_flatMap.mpr ⟨(a, b, c), htK, hτ⟩
      have hBaryEq1 : triBary b a c = triBary a b c := by dsimp only [triBary]; module
      have hBaryEq2 : triBary b c a = triBary a b c := by dsimp only [triBary]; module
      have hBaryEq3 : triBary c b a = triBary a b c := by dsimp only [triBary]; module
      have hBaryEq4 : triBary c a b = triBary a b c := by dsimp only [triBary]; module
      have hBaryEq5 : triBary a c b = triBary a b c := by dsimp only [triBary]; module
      rcases le_or_gt wa wb with hwab | hwba <;>
        rcases le_or_gt wb wc with hwbc | hwcb <;>
        rcases le_or_gt wa wc with hwac | hwca
      · 
        refine ⟨(triBary a b c, edgeMid b c, c),
          hMemSub _ (by dsimp only [barySubdivTri, triBary, edgeMid]; simp), ?_⟩
        have hSet : ({triBary a b c, edgeMid b c, c} : Set R3) =
            {triBary c b a, c, edgeMid c b} := by
          rw [hBaryEq3, hEdgeMidSymm c b]
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        change wa • a + wb • b + wc • c ∈ convexHull ℝ ({triBary a b c, edgeMid b c, c} : Set R3)
        rw [hSet, show wa • a + wb • b + wc • c = wc • c + wb • b + wa • a by module]
        exact (hSectorIff hNC_cba hwc hwb hwa (by linarith)).mpr ⟨hwab, hwbc⟩
      · exfalso; linarith
      · 
        refine ⟨(triBary a b c, b, edgeMid b c),
          hMemSub _ (by dsimp only [barySubdivTri, triBary, edgeMid]; simp), ?_⟩
        change wa • a + wb • b + wc • c ∈ convexHull ℝ ({triBary a b c, b, edgeMid b c} : Set R3)
        rw [← hBaryEq2, show wa • a + wb • b + wc • c = wb • b + wc • c + wa • a by module]
        exact (hSectorIff hNC_bca hwb hwc hwa (by linarith)).mpr ⟨hwac, le_of_lt hwcb⟩
      · 
        refine ⟨(triBary a b c, edgeMid a b, b),
          hMemSub _ (by dsimp only [barySubdivTri, triBary, edgeMid]; simp), ?_⟩
        have hSet : ({triBary a b c, edgeMid a b, b} : Set R3) =
            {triBary b a c, b, edgeMid b a} := by
          rw [hBaryEq1, hEdgeMidSymm b a]
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        change wa • a + wb • b + wc • c ∈ convexHull ℝ ({triBary a b c, edgeMid a b, b} : Set R3)
        rw [hSet, show wa • a + wb • b + wc • c = wb • b + wa • a + wc • c by module]
        exact (hSectorIff hNC_bac hwb hwa hwc (by linarith)).mpr ⟨le_of_lt hwca, hwab⟩
      · 
        refine ⟨(triBary a b c, c, edgeMid c a),
          hMemSub _ (by dsimp only [barySubdivTri, triBary, edgeMid]; simp), ?_⟩
        change wa • a + wb • b + wc • c ∈ convexHull ℝ ({triBary a b c, c, edgeMid c a} : Set R3)
        rw [← hBaryEq4, show wa • a + wb • b + wc • c = wc • c + wa • a + wb • b by module]
        exact (hSectorIff hNC_cab hwc hwa hwb (by linarith)).mpr ⟨le_of_lt hwba, hwac⟩
      · 
        refine ⟨(triBary a b c, edgeMid c a, a),
          hMemSub _ (by dsimp only [barySubdivTri, triBary, edgeMid]; simp), ?_⟩
        have hSet : ({triBary a b c, edgeMid c a, a} : Set R3) =
            {triBary a c b, a, edgeMid a c} := by
          rw [hBaryEq5, hEdgeMidSymm a c]
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        change wa • a + wb • b + wc • c ∈ convexHull ℝ ({triBary a b c, edgeMid c a, a} : Set R3)
        rw [hSet, show wa • a + wb • b + wc • c = wa • a + wc • c + wb • b by module]
        exact (hSectorIff hNC_acb hwa hwc hwb (by linarith)).mpr ⟨hwbc, le_of_lt hwca⟩
      · exfalso; linarith
      · 
        refine ⟨(triBary a b c, a, edgeMid a b),
          hMemSub _ (by dsimp only [barySubdivTri, triBary, edgeMid]; simp), ?_⟩
        exact (hSectorIff hNC hwa hwb hwc hsum).mpr ⟨le_of_lt hwcb, le_of_lt hwba⟩

  
  have hK1_NC : ∀ τ ∈ K₁, ¬ Collinear ℝ (triVertSet τ) := by
    intro τ hτ
    dsimp only [K₁, barySubdivSurf] at hτ
    obtain ⟨⟨a, b, c⟩, htK, hτt⟩ := List.mem_flatMap.mp hτ
    have hNC := hOri.2.2.1 (a, b, c) htK
    obtain ⟨hNC_bac, hNC_bca, hNC_cba, hNC_cab, hNC_acb⟩ := hPermNC hNC
    have hB1 : triBary b a c = triBary a b c := by dsimp only [triBary]; module
    have hB2 : triBary b c a = triBary a b c := by dsimp only [triBary]; module
    have hB3 : triBary c b a = triBary a b c := by dsimp only [triBary]; module
    have hB4 : triBary c a b = triBary a b c := by dsimp only [triBary]; module
    have hB5 : triBary a c b = triBary a b c := by dsimp only [triBary]; module
    dsimp only [barySubdivTri] at hτt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτt
    rcases hτt with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hSectorNC hNC
    · have hS : triVertSet (triBary a b c, edgeMid a b, b) =
          {triBary b a c, b, edgeMid b a} := by
        rw [hB1, hEdgeMidSymm b a]
        ext x; simp only [triVertSet, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hS]; exact hSectorNC hNC_bac
    · have hS : triVertSet (triBary a b c, b, edgeMid b c) =
          {triBary b c a, b, edgeMid b c} := by rw [hB2]
      rw [hS]; exact hSectorNC hNC_bca
    · have hS : triVertSet (triBary a b c, edgeMid b c, c) =
          {triBary c b a, c, edgeMid c b} := by
        rw [hB3, hEdgeMidSymm c b]
        ext x; simp only [triVertSet, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hS]; exact hSectorNC hNC_cba
    · have hS : triVertSet (triBary a b c, c, edgeMid c a) =
          {triBary c a b, c, edgeMid c a} := by rw [hB4]
      rw [hS]; exact hSectorNC hNC_cab
    · have hS : triVertSet (triBary a b c, edgeMid c a, a) =
          {triBary a c b, a, edgeMid a c} := by
        rw [hB5, hEdgeMidSymm a c]
        ext x; simp only [triVertSet, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hS]; exact hSectorNC hNC_acb

  
  have hSevenNe : ∀ {u v w : R3}, ¬ Collinear ℝ ({u, v, w} : Set R3) →
      let g := triBary u v w
      let muv := edgeMid u v
      let mvw := edgeMid v w
      let mwu := edgeMid w u
      (u ≠ v ∧ v ≠ w ∧ w ≠ u) ∧
      (g ≠ u ∧ g ≠ v ∧ g ≠ w) ∧
      (g ≠ muv ∧ g ≠ mvw ∧ g ≠ mwu) ∧
      (u ≠ muv ∧ u ≠ mvw ∧ u ≠ mwu ∧
       v ≠ muv ∧ v ≠ mvw ∧ v ≠ mwu ∧
       w ≠ muv ∧ w ≠ mvw ∧ w ≠ mwu) ∧
      (muv ≠ mvw ∧ mvw ≠ mwu ∧ mwu ≠ muv) := by
    intro u v w hNC g muv mvw mwu
    obtain ⟨huv, hvw, hwu⟩ := hTriVertsNe hNC
    have hg_e : g = (1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w := by
      dsimp only [g, triBary]; module
    have hu_e : u = (1 : ℝ) • u + (0 : ℝ) • v + (0 : ℝ) • w := by simp
    have hv_e : v = (0 : ℝ) • u + (1 : ℝ) • v + (0 : ℝ) • w := by simp
    have hw_e : w = (0 : ℝ) • u + (0 : ℝ) • v + (1 : ℝ) • w := by simp
    have hmuv_e : muv = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v + (0 : ℝ) • w := by
      dsimp only [muv, edgeMid]; module
    have hmvw_e : mvw = (0 : ℝ) • u + (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w := by
      dsimp only [mvw, edgeMid]; module
    have hmwu_e : mwu = (1 / 2 : ℝ) • u + (0 : ℝ) • v + (1 / 2 : ℝ) • w := by
      dsimp only [mwu, edgeMid]; module
    have hUniqW : ∀ {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ},
        a₀ • u + a₁ • v + a₂ • w = b₀ • u + b₁ • v + b₂ • w →
        a₀ + a₁ + a₂ = 1 → b₀ + b₁ + b₂ = 1 →
        a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ :=
      fun hEqW h1 h2 => hAffineUniq hNC h1 h2 hEqW
    refine ⟨⟨huv, hvw, hwu⟩,
      ⟨fun h => by linarith [(hUniqW (hg_e.symm.trans (h.trans hu_e)) (by norm_num) (by norm_num)).1],
       fun h => by linarith [(hUniqW (hg_e.symm.trans (h.trans hv_e)) (by norm_num) (by norm_num)).2.1],
       fun h => by linarith [(hUniqW (hg_e.symm.trans (h.trans hw_e)) (by norm_num) (by norm_num)).2.2]⟩,
      ⟨fun h => by linarith [(hUniqW (hg_e.symm.trans (h.trans hmuv_e)) (by norm_num) (by norm_num)).1],
       fun h => by linarith [(hUniqW (hg_e.symm.trans (h.trans hmvw_e)) (by norm_num) (by norm_num)).1],
       fun h => by linarith [(hUniqW (hg_e.symm.trans (h.trans hmwu_e)) (by norm_num) (by norm_num)).2.1]⟩,
      ⟨fun h => by linarith [(hUniqW (hu_e.symm.trans (h.trans hmuv_e)) (by norm_num) (by norm_num)).1],
       fun h => by linarith [(hUniqW (hu_e.symm.trans (h.trans hmvw_e)) (by norm_num) (by norm_num)).1],
       fun h => by linarith [(hUniqW (hu_e.symm.trans (h.trans hmwu_e)) (by norm_num) (by norm_num)).1],
       fun h => by linarith [(hUniqW (hv_e.symm.trans (h.trans hmuv_e)) (by norm_num) (by norm_num)).2.1],
       fun h => by linarith [(hUniqW (hv_e.symm.trans (h.trans hmvw_e)) (by norm_num) (by norm_num)).2.1],
       fun h => by linarith [(hUniqW (hv_e.symm.trans (h.trans hmwu_e)) (by norm_num) (by norm_num)).2.1],
       fun h => by linarith [(hUniqW (hw_e.symm.trans (h.trans hmuv_e)) (by norm_num) (by norm_num)).2.2],
       fun h => by linarith [(hUniqW (hw_e.symm.trans (h.trans hmvw_e)) (by norm_num) (by norm_num)).2.2],
       fun h => by linarith [(hUniqW (hw_e.symm.trans (h.trans hmwu_e)) (by norm_num) (by norm_num)).2.2]⟩,
      ⟨fun h => by linarith [(hUniqW (hmuv_e.symm.trans (h.trans hmvw_e)) (by norm_num) (by norm_num)).1],
       fun h => by linarith [(hUniqW (hmvw_e.symm.trans (h.trans hmwu_e)) (by norm_num) (by norm_num)).1],
       fun h => by linarith [(hUniqW (hmwu_e.symm.trans (h.trans hmuv_e)) (by norm_num) (by norm_num)).2.1]⟩⟩

  have hSevenListNd : ∀ {a b c : R3}, ¬ Collinear ℝ ({a, b, c} : Set R3) →
      ([triBary a b c, a, edgeMid a b, b, edgeMid b c, c, edgeMid c a] : List R3).Nodup := by
    intro a b c hNC
    obtain ⟨⟨hab, hbc, hca⟩, ⟨hga, hgb, hgc⟩, ⟨hgm1, hgm2, hgm3⟩,
      ⟨ham1, ham2, ham3, hbm1, hbm2, hbm3, hcm1, hcm2, hcm3⟩,
      ⟨hm12, hm23, hm31⟩⟩ := hSevenNe hNC
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨hga, hgm1, hgb, hgm2, hgc, hgm3⟩,
      ⟨ham1, hab, ham2, hca.symm, ham3⟩,
      ⟨hbm1.symm, hm12, hcm1.symm, hm31.symm⟩,
      ⟨hbm2, hbc, hbm3⟩,
      ⟨hcm2.symm, hm23⟩,
      hcm3, ⟨not_false, trivial⟩⟩

  
  have hK1_Nodup : K₁.Nodup := by
    have hSubNd : ∀ t ∈ K, (barySubdivTri t).Nodup := by
      intro ⟨a, b, c⟩ ht
      let L7 : List R3 := [triBary a b c, a, edgeMid a b, b, edgeMid b c, c, edgeMid c a]
      have hL7_nd : L7.Nodup := hSevenListNd (hOri.2.2.1 (a, b, c) ht)
      let v7 : Fin 7 → R3 := fun i => L7[i.val]'(by exact i.isLt)
      have hv7_inj : Function.Injective v7 := fun i j hij =>
        Fin.ext ((hL7_nd.getElem_inj_iff).mp hij)
      have hTriInj : Function.Injective (fun q : Fin 7 × Fin 7 × Fin 7 =>
          (v7 q.1, v7 q.2.1, v7 q.2.2)) := by
        intro q₁ q₂ hEq
        obtain ⟨h1, h23⟩ := Prod.mk.inj hEq
        obtain ⟨h2, h3⟩ := Prod.mk.inj h23
        exact Prod.ext (hv7_inj h1) (Prod.ext (hv7_inj h2) (hv7_inj h3))
      let idxTris : List (Fin 7 × Fin 7 × Fin 7) :=
        [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 1)]
      have hIdxNd : idxTris.Nodup := by decide
      have hEqMap : barySubdivTri (a, b, c) =
          idxTris.map (fun q => (v7 q.1, v7 q.2.1, v7 q.2.2)) := rfl
      rw [hEqMap]
      exact hIdxNd.map hTriInj
    have hCentroidOfSub : ∀ {t τ : AnnTri3}, τ ∈ barySubdivTri t → τ.1 = triCentroid t := by
      intro ⟨a, b, c⟩ τ hτ
      dsimp only [barySubdivTri] at hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hAux : ∀ (L : List AnnTri3), L.Nodup → (∀ t ∈ L, t ∈ K) →
        (L.flatMap barySubdivTri).Nodup := by
      intro L hNdL hSubK
      induction L with
      | nil => simp
      | cons t ts ih =>
        rw [List.nodup_cons] at hNdL
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hSubNd t (hSubK t List.mem_cons_self),
          ih hNdL.2 (fun t' ht' => hSubK t' (List.mem_cons_of_mem _ ht')), ?_⟩
        intro τ₁ hτ₁ τ₂ hτ₂ hEq
        obtain ⟨t₂, ht₂_ts, hτ₂_t₂⟩ := List.mem_flatMap.mp hτ₂
        have hg_eq : triCentroid t = triCentroid t₂ := by
          rw [← hCentroidOfSub hτ₁, hEq, hCentroidOfSub hτ₂_t₂]
        have ht_eq := hCentInj (hSubK t List.mem_cons_self)
          (hSubK t₂ (List.mem_cons_of_mem _ ht₂_ts)) hg_eq
        exact hNdL.1 (ht_eq ▸ ht₂_ts)
    exact hAux K hOri.1 (fun _ h => h)

  
  have hK1_EdgesNodup : (annDirEdges K₁).Nodup := by
    have hSingleEdgesNd : ∀ t ∈ K, (annDirEdges (barySubdivTri t)).Nodup := by
      intro ⟨a, b, c⟩ ht
      let L7 : List R3 := [triBary a b c, a, edgeMid a b, b, edgeMid b c, c, edgeMid c a]
      have hL7_nd : L7.Nodup := hSevenListNd (hOri.2.2.1 (a, b, c) ht)
      let v7 : Fin 7 → R3 := fun i => L7[i.val]'(by exact i.isLt)
      have hv7_inj : Function.Injective v7 := fun i j hij =>
        Fin.ext ((hL7_nd.getElem_inj_iff).mp hij)
      have hPairInj : Function.Injective (fun e : Fin 7 × Fin 7 => (v7 e.1, v7 e.2)) := by
        intro e₁ e₂ hEq
        obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
        exact Prod.ext (hv7_inj h1) (hv7_inj h2)
      let idxEdges : List (Fin 7 × Fin 7) :=
        [(0, 1), (1, 2), (2, 0), (0, 2), (2, 3), (3, 0),
         (0, 3), (3, 4), (4, 0), (0, 4), (4, 5), (5, 0),
         (0, 5), (5, 6), (6, 0), (0, 6), (6, 1), (1, 0)]
      have hIdxNd : idxEdges.Nodup := by decide
      have hEqMap : annDirEdges (barySubdivTri (a, b, c)) =
          idxEdges.map (fun e => (v7 e.1, v7 e.2)) := rfl
      rw [hEqMap]
      exact hIdxNd.map hPairInj
    have hEdgeClass : ∀ {t : AnnTri3} {e' : R3 × R3},
        t ∈ K → e' ∈ annDirEdges (barySubdivTri t) →
        (e'.1 = triCentroid t ∨ e'.2 = triCentroid t) ∨
        (∃ e ∈ triEdges t, e' = (e.1, edgeMid e.1 e.2) ∨ e' = (edgeMid e.1 e.2, e.2)) := by
      intro ⟨a, b, c⟩ e' _ he'
      dsimp only [annDirEdges, barySubdivTri, triCentroid, triEdges] at he' ⊢
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he' ⊢
      rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨(a, b), Or.inl rfl, Or.inl rfl⟩
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨(a, b), Or.inl rfl, Or.inr rfl⟩
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨(b, c), Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨(b, c), Or.inr (Or.inl rfl), Or.inr rfl⟩
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨(c, a), Or.inr (Or.inr rfl), Or.inl rfl⟩
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨(c, a), Or.inr (Or.inr rfl), Or.inr rfl⟩
      · exact Or.inl (Or.inr rfl)
    have hEdgeEndpointNotCent : ∀ {t₁ t₂ : AnnTri3} {e₂ : R3 × R3},
        t₁ ∈ K → t₂ ∈ K → e₂ ∈ triEdges t₂ →
        triCentroid t₁ ≠ e₂.1 ∧ triCentroid t₁ ≠ e₂.2 ∧ triCentroid t₁ ≠ edgeMid e₂.1 e₂.2 := by
      intro t₁ t₂ e₂ ht₁ ht₂ he₂
      have he₂K : e₂ ∈ annDirEdges K := (hMemDirEdges K e₂).mpr ⟨t₂, ht₂, he₂⟩
      obtain ⟨_, _, _, hv1, hv2, _⟩ := hDirEdgeEndpoints he₂K
      have h1 : e₂.1 ∈ annSurfVerts K := by
        obtain ⟨t', ht', _, h1', _, _⟩ := hDirEdgeEndpoints he₂K
        exact (hMemVerts K e₂.1).mpr ⟨t', ht', h1'⟩
      have h2 : e₂.2 ∈ annSurfVerts K := by
        obtain ⟨t', ht', _, _, h2', _⟩ := hDirEdgeEndpoints he₂K
        exact (hMemVerts K e₂.2).mpr ⟨t', ht', h2'⟩
      exact ⟨hD2 ht₁ h1, hD2 ht₁ h2, hD3 ht₁ he₂K⟩
    have hSameParentOfEdge : ∀ {t₁ t₂ : AnnTri3} {e' : R3 × R3},
        t₁ ∈ K → t₂ ∈ K → e' ∈ annDirEdges (barySubdivTri t₁) →
        e' ∈ annDirEdges (barySubdivTri t₂) → t₁ = t₂ := by
      intro t₁ t₂ e' ht₁ ht₂ he₁ he₂
      rcases hEdgeClass ht₁ he₁ with hSp₁ | ⟨e₁, he₁_t, hHalf₁⟩ <;>
        rcases hEdgeClass ht₂ he₂ with hSp₂ | ⟨e₂, he₂_t, hHalf₂⟩
      · rcases hSp₁ with h1 | h1 <;> rcases hSp₂ with h2 | h2
        · exact hCentInj ht₁ ht₂ (h1.symm.trans h2)
        · exfalso
          obtain ⟨a₁, b₁, c₁⟩ := t₁
          obtain ⟨_, ⟨hga, hgb, hgc⟩, ⟨hgm1, hgm2, hgm3⟩, _, _⟩ := hSevenNe (hOri.2.2.1 _ ht₁)
          have he₁_snd : e'.2 ∈ ([a₁, b₁, c₁, edgeMid a₁ b₁, edgeMid b₁ c₁, edgeMid c₁ a₁] : List R3) := by
            dsimp only [annDirEdges, barySubdivTri] at he₁
            simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at he₁
            rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals
              try simp only [edgeMid, List.mem_cons, true_or, or_true]
              try (exfalso; exact hga h1.symm)
              try (exfalso; exact hgb h1.symm)
              try (exfalso; exact hgc h1.symm)
              try (exfalso; exact hgm1 h1.symm)
              try (exfalso; exact hgm2 h1.symm)
              try (exfalso; exact hgm3 h1.symm)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁_snd
          rcases he₁_snd with hs | hs | hs | hs | hs | hs
          · exact hD2 ht₂ ((hMemVerts K a₁).mpr ⟨(a₁, b₁, c₁), ht₁, by simp [triVertSet]⟩) (h2.symm.trans hs)
          · exact hD2 ht₂ ((hMemVerts K b₁).mpr ⟨(a₁, b₁, c₁), ht₁, by simp [triVertSet]⟩) (h2.symm.trans hs)
          · exact hD2 ht₂ ((hMemVerts K c₁).mpr ⟨(a₁, b₁, c₁), ht₁, by simp [triVertSet]⟩) (h2.symm.trans hs)
          · exact hD3 ht₂ ((hMemDirEdges K (a₁, b₁)).mpr ⟨(a₁, b₁, c₁), ht₁, by simp [triEdges]⟩) (h2.symm.trans hs)
          · exact hD3 ht₂ ((hMemDirEdges K (b₁, c₁)).mpr ⟨(a₁, b₁, c₁), ht₁, by simp [triEdges]⟩) (h2.symm.trans hs)
          · exact hD3 ht₂ ((hMemDirEdges K (c₁, a₁)).mpr ⟨(a₁, b₁, c₁), ht₁, by simp [triEdges]⟩) (h2.symm.trans hs)
        · exfalso
          obtain ⟨a₂, b₂, c₂⟩ := t₂
          obtain ⟨_, ⟨hga, hgb, hgc⟩, ⟨hgm1, hgm2, hgm3⟩, _, _⟩ := hSevenNe (hOri.2.2.1 _ ht₂)
          have he₂_snd : e'.2 ∈ ([a₂, b₂, c₂, edgeMid a₂ b₂, edgeMid b₂ c₂, edgeMid c₂ a₂] : List R3) := by
            dsimp only [annDirEdges, barySubdivTri] at he₂
            simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at he₂
            rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals
              try simp only [edgeMid, List.mem_cons, true_or, or_true]
              try (exfalso; exact hga h2.symm)
              try (exfalso; exact hgb h2.symm)
              try (exfalso; exact hgc h2.symm)
              try (exfalso; exact hgm1 h2.symm)
              try (exfalso; exact hgm2 h2.symm)
              try (exfalso; exact hgm3 h2.symm)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he₂_snd
          rcases he₂_snd with hs | hs | hs | hs | hs | hs
          · exact hD2 ht₁ ((hMemVerts K a₂).mpr ⟨(a₂, b₂, c₂), ht₂, by simp [triVertSet]⟩) (h1.symm.trans hs)
          · exact hD2 ht₁ ((hMemVerts K b₂).mpr ⟨(a₂, b₂, c₂), ht₂, by simp [triVertSet]⟩) (h1.symm.trans hs)
          · exact hD2 ht₁ ((hMemVerts K c₂).mpr ⟨(a₂, b₂, c₂), ht₂, by simp [triVertSet]⟩) (h1.symm.trans hs)
          · exact hD3 ht₁ ((hMemDirEdges K (a₂, b₂)).mpr ⟨(a₂, b₂, c₂), ht₂, by simp [triEdges]⟩) (h1.symm.trans hs)
          · exact hD3 ht₁ ((hMemDirEdges K (b₂, c₂)).mpr ⟨(a₂, b₂, c₂), ht₂, by simp [triEdges]⟩) (h1.symm.trans hs)
          · exact hD3 ht₁ ((hMemDirEdges K (c₂, a₂)).mpr ⟨(a₂, b₂, c₂), ht₂, by simp [triEdges]⟩) (h1.symm.trans hs)
        · exact hCentInj ht₁ ht₂ (h1.symm.trans h2)
      · exfalso
        have hNE := hEdgeEndpointNotCent ht₁ ht₂ he₂_t
        rcases hSp₁ with h1 | h1 <;> rcases hHalf₂ with rfl | rfl
        · exact hNE.1 h1.symm
        · exact hNE.2.2 h1.symm
        · exact hNE.2.2 h1.symm
        · exact hNE.2.1 h1.symm
      · exfalso
        have hNE := hEdgeEndpointNotCent ht₂ ht₁ he₁_t
        rcases hSp₂ with h2 | h2 <;> rcases hHalf₁ with rfl | rfl
        · exact hNE.1 h2.symm
        · exact hNE.2.2 h2.symm
        · exact hNE.2.2 h2.symm
        · exact hNE.2.1 h2.symm
      · have he₁K : e₁ ∈ annDirEdges K := (hMemDirEdges K e₁).mpr ⟨t₁, ht₁, he₁_t⟩
        have he₂K : e₂ ∈ annDirEdges K := (hMemDirEdges K e₂).mpr ⟨t₂, ht₂, he₂_t⟩
        rcases hHalf₁ with h1 | h1 <;> rcases hHalf₂ with h2 | h2
        · obtain ⟨hu, hm⟩ := Prod.mk.inj (h1.symm.trans h2)
          rw [hu] at hm
          have hw := hEdgeMidCancelL e₂.1 e₁.2 e₂.2 hm
          have he_eq : e₁ = e₂ := Prod.ext hu hw
          exact hUniqueTriOfDirEdge ht₁ ht₂ he₁_t (he_eq ▸ he₂_t)
        · exfalso
          obtain ⟨hu, _⟩ := Prod.mk.inj (h1.symm.trans h2)
          obtain ⟨t', ht', _, hv1, _, _⟩ := hDirEdgeEndpoints he₁K
          exact hD1 ((hMemVerts K e₁.1).mpr ⟨t', ht', hv1⟩) he₂K hu
        · exfalso
          obtain ⟨hu, _⟩ := Prod.mk.inj (h1.symm.trans h2)
          obtain ⟨t', ht', _, hv1, _, _⟩ := hDirEdgeEndpoints he₂K
          exact hD1 ((hMemVerts K e₂.1).mpr ⟨t', ht', hv1⟩) he₁K hu.symm
        · obtain ⟨hm, hw⟩ := Prod.mk.inj (h1.symm.trans h2)
          rw [hw] at hm
          have hu := hEdgeMidCancelR e₁.1 e₂.1 e₂.2 hm
          have he_eq : e₁ = e₂ := Prod.ext hu hw
          exact hUniqueTriOfDirEdge ht₁ ht₂ he₁_t (he_eq ▸ he₂_t)
    have hFlatEq : annDirEdges K₁ = K.flatMap (fun t => annDirEdges (barySubdivTri t)) := by
      dsimp only [annDirEdges, K₁, barySubdivSurf]
      rw [List.flatMap_assoc]
    rw [hFlatEq]
    have hAux : ∀ (L : List AnnTri3), L.Nodup → (∀ t ∈ L, t ∈ K) →
        (L.flatMap (fun t => annDirEdges (barySubdivTri t))).Nodup := by
      intro L hNdL hSubK
      induction L with
      | nil => simp
      | cons t ts ih =>
        rw [List.nodup_cons] at hNdL
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hSingleEdgesNd t (hSubK t List.mem_cons_self),
          ih hNdL.2 (fun t' ht' => hSubK t' (List.mem_cons_of_mem _ ht')), ?_⟩
        intro e₁ he₁ e₂ he₂ hEq
        obtain ⟨t₂, ht₂_ts, he₂_t₂⟩ := List.mem_flatMap.mp he₂
        have ht_eq := hSameParentOfEdge (hSubK t List.mem_cons_self)
          (hSubK t₂ (List.mem_cons_of_mem _ ht₂_ts)) he₁ (hEq ▸ he₂_t₂)
        exact hNdL.1 (ht_eq ▸ ht₂_ts)
    exact hAux K hOri.1 (fun _ h => h)

  
  have hIntraSectorInter : ∀ {u v w : R3}, ¬ Collinear ℝ ({u, v, w} : Set R3) →
      let g := triBary u v w
      let S_uvw : Set R3 := {g, u, edgeMid u v}
      (convexHull ℝ S_uvw ∩ convexHull ℝ S_uvw = convexHull ℝ (S_uvw ∩ S_uvw)) ∧
      (convexHull ℝ S_uvw ∩ convexHull ℝ ({g, u, edgeMid u w} : Set R3) =
        convexHull ℝ (S_uvw ∩ {g, u, edgeMid u w})) ∧
      (convexHull ℝ S_uvw ∩ convexHull ℝ ({g, v, edgeMid v u} : Set R3) =
        convexHull ℝ (S_uvw ∩ {g, v, edgeMid v u})) ∧
      (convexHull ℝ S_uvw ∩ convexHull ℝ ({g, v, edgeMid v w} : Set R3) =
        convexHull ℝ (S_uvw ∩ {g, v, edgeMid v w})) ∧
      (convexHull ℝ S_uvw ∩ convexHull ℝ ({g, w, edgeMid w u} : Set R3) =
        convexHull ℝ (S_uvw ∩ {g, w, edgeMid w u})) ∧
      (convexHull ℝ S_uvw ∩ convexHull ℝ ({g, w, edgeMid w v} : Set R3) =
        convexHull ℝ (S_uvw ∩ {g, w, edgeMid w v})) := by
    intro u v w hNC g S_uvw
    obtain ⟨hNC_vuw, hNC_vwu, hNC_wvu, hNC_wuv, hNC_uwv⟩ := hPermNC hNC
    obtain ⟨⟨huv, hvw, hwu⟩, ⟨hgu, hgv, hgw⟩, ⟨hgm1, hgm2, hgm3⟩,
      ⟨hum1, hum2, hum3, hvm1, hvm2, hvm3, hwm1, hwm2, hwm3⟩,
      ⟨hm12, hm23, hm31⟩⟩ := hSevenNe hNC
    have hB_vuw : triBary v u w = g := by dsimp only [g, triBary]; module
    have hB_vwu : triBary v w u = g := by dsimp only [g, triBary]; module
    have hB_wvu : triBary w v u = g := by dsimp only [g, triBary]; module
    have hB_wuv : triBary w u v = g := by dsimp only [g, triBary]; module
    have hB_uwv : triBary u w v = g := by dsimp only [g, triBary]; module
    have hInParent : convexHull ℝ S_uvw ⊆ convexHull ℝ ({u, v, w} : Set R3) := by
      have hSub := (hSubTriVertInParent (t := (u, v, w)) (τ := (g, u, edgeMid u v))
        (by dsimp only [barySubdivTri, g, triBary, edgeMid]; simp)).2.2.2
      exact hSub
    have hSup : ∀ (T : Set R3), convexHull ℝ (S_uvw ∩ T) ⊆ convexHull ℝ S_uvw ∩ convexHull ℝ T :=
      fun T z hz => ⟨convexHull_mono Set.inter_subset_left hz, convexHull_mono Set.inter_subset_right hz⟩
    refine ⟨by simp only [Set.inter_self], ?_, ?_, ?_, ?_, ?_⟩
    · 
      apply Set.Subset.antisymm _ (hSup _)
      rintro y ⟨hy1, hy2⟩
      obtain ⟨lu, lv, lw, hlu, hlv, hlw, hsum, rfl⟩ := (hHull3 u v w y).mp (hInParent hy1)
      obtain ⟨hlwv, hlvlu⟩ := (hSectorIff hNC hlu hlv hlw hsum).mp hy1
      have hy2' : lu • u + lw • w + lv • v ∈ convexHull ℝ ({triBary u w v, u, edgeMid u w} : Set R3) := by
        rw [hB_uwv, hEdgeMidSymm u w, hEdgeMidSymm w u, show lu • u + lw • w + lv • v = lu • u + lv • v + lw • w by module]
        exact hy2
      obtain ⟨hlvw, _⟩ := (hSectorIff hNC_uwv hlu hlw hlv (by linarith)).mp hy2'
      have hlvw_eq : lv = lw := le_antisymm hlvw hlwv
      have hInterSet : ({g, u} : Set R3) ⊆ S_uvw ∩ {g, u, edgeMid u w} := by
        intro x hx; rcases hMem2.mp hx with h | h <;> rw [h] <;> simp [S_uvw]
      refine convexHull_mono hInterSet ?_
      rw [convexHull_pair, segment_eq_image₂]
      refine ⟨(3 * lw, lu - lw), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
      dsimp only [g, triBary]; rw [hlvw_eq]; module
    · 
      apply Set.Subset.antisymm _ (hSup _)
      rintro y ⟨hy1, hy2⟩
      obtain ⟨lu, lv, lw, hlu, hlv, hlw, hsum, rfl⟩ := (hHull3 u v w y).mp (hInParent hy1)
      obtain ⟨hlwv, hlvlu⟩ := (hSectorIff hNC hlu hlv hlw hsum).mp hy1
      have hy2' : lv • v + lu • u + lw • w ∈ convexHull ℝ ({triBary v u w, v, edgeMid v u} : Set R3) := by
        rw [hB_vuw, show lv • v + lu • u + lw • w = lu • u + lv • v + lw • w by module]; exact hy2
      obtain ⟨_, hlulv⟩ := (hSectorIff hNC_vuw hlv hlu hlw (by linarith)).mp hy2'
      have hlulv_eq : lu = lv := le_antisymm hlulv hlvlu
      have hInterSet : ({g, edgeMid u v} : Set R3) ⊆ S_uvw ∩ {g, v, edgeMid v u} := by
        intro x hx; rcases hMem2.mp hx with h | h <;> rw [h]
        · simp [S_uvw]
        · simp [S_uvw, hEdgeMidSymm v u]
      refine convexHull_mono hInterSet ?_
      rw [convexHull_pair, segment_eq_image₂]
      refine ⟨(3 * lw, 2 * (lv - lw)), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
      dsimp only [g, triBary, edgeMid]; rw [hlulv_eq]; module
    · 
      apply Set.Subset.antisymm _ (hSup _)
      rintro y ⟨hy1, hy2⟩
      obtain ⟨lu, lv, lw, hlu, hlv, hlw, hsum, rfl⟩ := (hHull3 u v w y).mp (hInParent hy1)
      obtain ⟨hlwv, hlvlu⟩ := (hSectorIff hNC hlu hlv hlw hsum).mp hy1
      have hy2' : lv • v + lw • w + lu • u ∈ convexHull ℝ ({triBary v w u, v, edgeMid v w} : Set R3) := by
        rw [hB_vwu, show lv • v + lw • w + lu • u = lu • u + lv • v + lw • w by module]; exact hy2
      obtain ⟨hlulw, _⟩ := (hSectorIff hNC_vwu hlv hlw hlu (by linarith)).mp hy2'
      have heq1 : lu = 1 / 3 := by linarith
      have heq2 : lv = 1 / 3 := by linarith
      have heq3 : lw = 1 / 3 := by linarith
      have hg_mem : g ∈ S_uvw ∩ {g, v, edgeMid v w} := by simp [S_uvw]
      rw [heq1, heq2, heq3]
      have hEqG : (1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w = g := by
        dsimp only [g, triBary]; module
      rw [hEqG]; exact subset_convexHull ℝ _ hg_mem
    · 
      apply Set.Subset.antisymm _ (hSup _)
      rintro y ⟨hy1, hy2⟩
      obtain ⟨lu, lv, lw, hlu, hlv, hlw, hsum, rfl⟩ := (hHull3 u v w y).mp (hInParent hy1)
      obtain ⟨hlwv, hlvlu⟩ := (hSectorIff hNC hlu hlv hlw hsum).mp hy1
      have hy2' : lw • w + lu • u + lv • v ∈ convexHull ℝ ({triBary w u v, w, edgeMid w u} : Set R3) := by
        rw [hB_wuv, show lw • w + lu • u + lv • v = lu • u + lv • v + lw • w by module]; exact hy2
      obtain ⟨_, hlulw⟩ := (hSectorIff hNC_wuv hlw hlu hlv (by linarith)).mp hy2'
      have heq1 : lu = 1 / 3 := by linarith
      have heq2 : lv = 1 / 3 := by linarith
      have heq3 : lw = 1 / 3 := by linarith
      have hg_mem : g ∈ S_uvw ∩ {g, w, edgeMid w u} := by simp [S_uvw]
      rw [heq1, heq2, heq3]
      have hEqG : (1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w = g := by
        dsimp only [g, triBary]; module
      rw [hEqG]; exact subset_convexHull ℝ _ hg_mem
    · 
      apply Set.Subset.antisymm _ (hSup _)
      rintro y ⟨hy1, hy2⟩
      obtain ⟨lu, lv, lw, hlu, hlv, hlw, hsum, rfl⟩ := (hHull3 u v w y).mp (hInParent hy1)
      obtain ⟨hlwv, hlvlu⟩ := (hSectorIff hNC hlu hlv hlw hsum).mp hy1
      have hy2' : lw • w + lv • v + lu • u ∈ convexHull ℝ ({triBary w v u, w, edgeMid w v} : Set R3) := by
        rw [hB_wvu, show lw • w + lv • v + lu • u = lu • u + lv • v + lw • w by module]; exact hy2
      obtain ⟨hlulv, hlv_lw⟩ := (hSectorIff hNC_wvu hlw hlv hlu (by linarith)).mp hy2'
      have heq1 : lu = 1 / 3 := by linarith
      have heq2 : lv = 1 / 3 := by linarith
      have heq3 : lw = 1 / 3 := by linarith
      have hg_mem : g ∈ S_uvw ∩ {g, w, edgeMid w v} := by simp [S_uvw]
      rw [heq1, heq2, heq3]
      have hEqG : (1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w = g := by
        dsimp only [g, triBary]; module
      rw [hEqG]; exact subset_convexHull ℝ _ hg_mem

  
  have hHalfSegsInter : ∀ {p q : R3}, p ≠ q →
      convexHull ℝ ({p, edgeMid p q} : Set R3) ∩ convexHull ℝ ({q, edgeMid p q} : Set R3) =
        {edgeMid p q} := by
    intro p q hpq
    apply Set.Subset.antisymm
    · rintro z ⟨hz1, hz2⟩
      rw [convexHull_pair, segment_eq_image₂] at hz1 hz2
      obtain ⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁, hsum₁⟩, rfl⟩ := hz1
      obtain ⟨⟨a₂, b₂⟩, ⟨ha₂, hb₂, hsum₂⟩, hEq⟩ := hz2
      have hDiff : (a₁ + a₂) • (p - q) = 0 := by
        have hb₁' : b₁ = 1 - a₁ := by linarith
        have hb₂' : b₂ = 1 - a₂ := by linarith
        have hSub : (a₂ • q + b₂ • edgeMid p q) - (a₁ • p + b₁ • edgeMid p q) = 0 :=
          sub_eq_zero.mpr hEq
        rw [hb₁', hb₂'] at hSub
        calc (a₁ + a₂) • (p - q)
            = (-2 : ℝ) • ((a₂ • q + (1 - a₂) • edgeMid p q) -
                (a₁ • p + (1 - a₁) • edgeMid p q)) := by
              dsimp only [edgeMid]; module
          _ = 0 := by rw [hSub, smul_zero]
      rcases smul_eq_zero.mp hDiff with hsum0 | hpq0
      · have ha₁0 : a₁ = 0 := by linarith
        have hb₁1 : b₁ = 1 := by linarith
        rw [ha₁0, hb₁1]; simp
      · exact absurd (sub_eq_zero.mp hpq0) hpq
    · rintro z rfl
      exact ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp)⟩

  have hPairSubsetsInter : ∀ {x y : R3}, x ≠ y → ∀ (A B : Set R3),
      A ⊆ ({x, y} : Set R3) → B ⊆ ({x, y} : Set R3) →
      convexHull ℝ A ∩ convexHull ℝ B = convexHull ℝ (A ∩ B) := by
    intro x y hxy A B hA hB
    have hCase : ∀ S : Set R3, S ⊆ ({x, y} : Set R3) →
        S = ∅ ∨ S = {x} ∨ S = {y} ∨ S = {x, y} := by
      intro S hS
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · right; right; right
        exact Set.Subset.antisymm hS (fun z hz => by
          rcases hMem2.mp hz with h | h <;> rw [h] <;> assumption)
      · right; left
        exact Set.Subset.antisymm (fun z hz => by
          rcases hMem2.mp (hS hz) with h | h; exact h; exact absurd (h ▸ hz) hy) (by simp [hx])
      · right; right; left
        exact Set.Subset.antisymm (fun z hz => by
          rcases hMem2.mp (hS hz) with h | h; exact absurd (h ▸ hz) hx; exact h) (by simp [hy])
      · left
        exact Set.eq_empty_of_forall_notMem (fun z hz => by
          rcases hMem2.mp (hS hz) with h | h; exact hx (h ▸ hz); exact hy (h ▸ hz))
    rcases hCase A hA with rfl | rfl | rfl | rfl <;>
      rcases hCase B hB with rfl | rfl | rfl | rfl
    all_goals
      try simp only [Set.empty_inter, Set.inter_empty, Set.inter_self,
        convexHull_empty, convexHull_singleton]
    · have hEmpty : ({x} : Set R3) ∩ {y} = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, h⟩; exact hxy h
      rw [hEmpty, convexHull_empty]
    · have hSub : ({x} : Set R3) ⊆ convexHull ℝ ({x, y} : Set R3) :=
        fun z hz => subset_convexHull ℝ _ (by simp [Set.mem_singleton_iff.mp hz])
      have hI : ({x} : Set R3) ∩ {x, y} = {x} := by ext z; simp
      rw [hI, convexHull_singleton, Set.inter_eq_self_of_subset_left hSub]
    · have hEmpty : ({y} : Set R3) ∩ {x} = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, h⟩; exact hxy h.symm
      rw [hEmpty, convexHull_empty]
    · have hSub : ({y} : Set R3) ⊆ convexHull ℝ ({x, y} : Set R3) :=
        fun z hz => subset_convexHull ℝ _ (by simp [Set.mem_singleton_iff.mp hz])
      have hI : ({y} : Set R3) ∩ {x, y} = {y} := by ext z; simp
      rw [hI, convexHull_singleton, Set.inter_eq_self_of_subset_left hSub]
    · have hSub : ({x} : Set R3) ⊆ convexHull ℝ ({x, y} : Set R3) :=
        fun z hz => subset_convexHull ℝ _ (by simp [Set.mem_singleton_iff.mp hz])
      have hI : ({x, y} : Set R3) ∩ {x} = {x} := by ext z; simp
      rw [hI, convexHull_singleton, Set.inter_eq_self_of_subset_right hSub]
    · have hSub : ({y} : Set R3) ⊆ convexHull ℝ ({x, y} : Set R3) :=
        fun z hz => subset_convexHull ℝ _ (by simp [Set.mem_singleton_iff.mp hz])
      have hI : ({x, y} : Set R3) ∩ {y} = {y} := by ext z; simp
      rw [hI, convexHull_singleton, Set.inter_eq_self_of_subset_right hSub]

  
  have hK1_Inter : ∀ τ₁ ∈ K₁, ∀ τ₂ ∈ K₁,
      annTriSet τ₁ ∩ annTriSet τ₂ = convexHull ℝ (triVertSet τ₁ ∩ triVertSet τ₂) := by
    have hSubTriAsOrdEdge : ∀ {a b c : R3} {τ : AnnTri3},
        τ ∈ barySubdivTri (a, b, c) →
        ∃ u v w : R3,
          ({u, v, w} : Set R3) = {a, b, c} ∧
          triBary u v w = triBary a b c ∧
          triVertSet τ = {triBary a b c, u, edgeMid u v} := by
      intro a b c τ hτ
      dsimp only [barySubdivTri] at hτ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨a, b, c, rfl, rfl, rfl⟩
      · refine ⟨b, a, c,
          by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
          by dsimp only [triBary]; module, ?_⟩
        rw [hEdgeMidSymm b a]
        ext x; simp only [triVertSet, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · exact ⟨b, c, a,
          by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
          by dsimp only [triBary]; module, rfl⟩
      · refine ⟨c, b, a,
          by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
          by dsimp only [triBary]; module, ?_⟩
        rw [hEdgeMidSymm c b]
        ext x; simp only [triVertSet, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · exact ⟨c, a, b,
          by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
          by dsimp only [triBary]; module, rfl⟩
      · refine ⟨a, c, b,
          by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
          by dsimp only [triBary]; module, ?_⟩
        rw [hEdgeMidSymm a c]
        ext x; simp only [triVertSet, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    intro τ₁ hτ₁ τ₂ hτ₂
    dsimp only [K₁, barySubdivSurf] at hτ₁ hτ₂
    obtain ⟨t₁, ht₁, hτ₁_t⟩ := List.mem_flatMap.mp hτ₁
    obtain ⟨t₂, ht₂, hτ₂_t⟩ := List.mem_flatMap.mp hτ₂
    by_cases ht_eq : t₁ = t₂
    · 
      subst ht_eq
      obtain ⟨a, b, c⟩ := t₁
      have hNC := hOri.2.2.1 (a, b, c) ht₁
      obtain ⟨u, v, w, hSet₁, hB₁, hV₁⟩ := hSubTriAsOrdEdge hτ₁_t
      obtain ⟨x, y, z, hSet₂, _, hV₂⟩ := hSubTriAsOrdEdge hτ₂_t
      have hNC_uvw : ¬ Collinear ℝ ({u, v, w} : Set R3) := hSet₁.symm ▸ hNC
      have hNC_xyz : ¬ Collinear ℝ ({x, y, z} : Set R3) := hSet₂.symm ▸ hNC
      have hxy : x ≠ y := (hTriVertsNe hNC_xyz).1
      have hx_in : x ∈ ({u, v, w} : Set R3) := by
        rw [hSet₁, ← hSet₂]; exact Set.mem_insert x _
      have hy_in : y ∈ ({u, v, w} : Set R3) := by
        rw [hSet₁, ← hSet₂]; simp
      have hIntra := hIntraSectorInter hNC_uvw
      change convexHull ℝ (triVertSet τ₁) ∩ convexHull ℝ (triVertSet τ₂) =
        convexHull ℝ (triVertSet τ₁ ∩ triVertSet τ₂)
      rw [hV₁, hV₂, ← hB₁]
      rcases hMem3.mp hx_in with hx_e | hx_e | hx_e <;>
        rcases hMem3.mp hy_in with hy_e | hy_e | hy_e <;>
        rw [hx_e, hy_e] at hxy ⊢
      · exact absurd rfl hxy
      · exact hIntra.1
      · exact hIntra.2.1
      · exact hIntra.2.2.1
      · exact absurd rfl hxy
      · exact hIntra.2.2.2.1
      · exact hIntra.2.2.2.2.1
      · exact hIntra.2.2.2.2.2
      · exact absurd rfl hxy
    · 
      have hNC₁ := hOri.2.2.1 t₁ ht₁
      have hNC₂ := hOri.2.2.1 t₂ ht₂
      obtain ⟨hτ₁_0, hτ₁_1, hτ₁_2, hτ₁_sub⟩ := hSubTriVertInParent hτ₁_t
      obtain ⟨hτ₂_0, hτ₂_1, hτ₂_2, hτ₂_sub⟩ := hSubTriVertInParent hτ₂_t
      let I : Set R3 := convexHull ℝ (triVertSet t₁ ∩ triVertSet t₂)
      have hParentInter : annTriSet t₁ ∩ annTriSet t₂ = I := hOri.2.2.2.1 t₁ ht₁ t₂ ht₂
      have hSplit : annTriSet τ₁ ∩ annTriSet τ₂ = (annTriSet τ₁ ∩ I) ∩ (annTriSet τ₂ ∩ I) := by
        apply Set.Subset.antisymm
        · rintro z ⟨hz1, hz2⟩
          have hzI : z ∈ I := hParentInter ▸ ⟨hτ₁_sub hz1, hτ₂_sub hz2⟩
          exact ⟨⟨hz1, hzI⟩, ⟨hz2, hzI⟩⟩
        · rintro z ⟨⟨hz1, _⟩, ⟨hz2, _⟩⟩
          exact ⟨hz1, hz2⟩
      have hExp₁ : annTriSet τ₁ ∩ I = convexHull ℝ (triVertSet τ₁ ∩ I) :=
        hSubTriExposedInter hNC₁ hτ₁_0 hτ₁_1 hτ₁_2 (triVertSet t₂)
      have hISymm : I = convexHull ℝ (triVertSet t₂ ∩ triVertSet t₁) := by
        dsimp only [I]; rw [Set.inter_comm]
      have hExp₂ : annTriSet τ₂ ∩ I = convexHull ℝ (triVertSet τ₂ ∩ I) := by
        rw [hISymm]
        exact hSubTriExposedInter hNC₂ hτ₂_0 hτ₂_1 hτ₂_2 (triVertSet t₁)
      have hVertInterEq : (triVertSet τ₁ ∩ I) ∩ (triVertSet τ₂ ∩ I) =
          triVertSet τ₁ ∩ triVertSet τ₂ := by
        apply Set.Subset.antisymm
        · rintro z ⟨⟨hz1, _⟩, ⟨hz2, _⟩⟩; exact ⟨hz1, hz2⟩
        · rintro z ⟨hz1, hz2⟩
          have hzI : z ∈ I := hParentInter ▸
            ⟨hτ₁_sub (subset_convexHull ℝ _ hz1), hτ₂_sub (subset_convexHull ℝ _ hz2)⟩
          exact ⟨⟨hz1, hzI⟩, ⟨hz2, hzI⟩⟩
      rw [hSplit, hExp₁, hExp₂, ← hVertInterEq]
      
      have hNotAll : ¬ (triVertSet t₁ ⊆ triVertSet t₂) := by
        intro hSub12
        obtain ⟨hne12, hne23, hne31⟩ := hTriVertsNe hNC₁
        have hEqV : triVertSet t₁ = triVertSet t₂ :=
          hThreeSubEq hne12 hne23 hne31
            (hSub12 (by simp [triVertSet]))
            (hSub12 (by simp [triVertSet]))
            (hSub12 (by simp [triVertSet]))
        exact ht_eq (hNoPillows ht₁ ht₂ hEqV)
      have hInterSizeLe2 : triVertSet t₁ ∩ triVertSet t₂ = ∅ ∨
          (∃ p : R3, triVertSet t₁ ∩ triVertSet t₂ = {p}) ∨
          (∃ p q : R3, p ≠ q ∧ triVertSet t₁ ∩ triVertSet t₂ = {p, q}) := by
        obtain ⟨a, b, c⟩ := t₁
        obtain ⟨hab, hbc, hca⟩ := hTriVertsNe hNC₁
        by_cases ha : a ∈ triVertSet t₂ <;>
          by_cases hb : b ∈ triVertSet t₂ <;>
          by_cases hc : c ∈ triVertSet t₂
        · exfalso; apply hNotAll
          intro x hx; rcases hMem3.mp hx with h | h | h <;> rw [h] <;> assumption
        · right; right; refine ⟨a, b, hab, ?_⟩
          ext x; simp only [triVertSet, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hx2⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hx2 hc
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, ha⟩
            · exact ⟨Or.inr (Or.inl rfl), hb⟩
        · right; right; refine ⟨c, a, hca, ?_⟩
          ext x; simp only [triVertSet, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hx2⟩
            · exact Or.inr rfl
            · exact absurd hx2 hb
            · exact Or.inl rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr rfl), hc⟩
            · exact ⟨Or.inl rfl, ha⟩
        · right; left; refine ⟨a, ?_⟩
          ext x; simp only [triVertSet, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hx2⟩
            · rfl
            · exact absurd hx2 hb
            · exact absurd hx2 hc
          · rintro rfl; exact ⟨Or.inl rfl, ha⟩
        · right; right; refine ⟨b, c, hbc, ?_⟩
          ext x; simp only [triVertSet, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hx2⟩
            · exact absurd hx2 ha
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hb⟩
            · exact ⟨Or.inr (Or.inr rfl), hc⟩
        · right; left; refine ⟨b, ?_⟩
          ext x; simp only [triVertSet, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hx2⟩
            · exact absurd hx2 ha
            · rfl
            · exact absurd hx2 hc
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hb⟩
        · right; left; refine ⟨c, ?_⟩
          ext x; simp only [triVertSet, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hx2⟩
            · exact absurd hx2 ha
            · exact absurd hx2 hb
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hc⟩
        · left
          ext x; simp only [triVertSet, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨rfl | rfl | rfl, hx2⟩
          · exact ha hx2
          · exact hb hx2
          · exact hc hx2
      rcases hInterSizeLe2 with hEmpty | ⟨p, hSingle⟩ | ⟨p, q, hpq, hPair⟩
      · have hIEmpty : I = ∅ := by dsimp only [I]; rw [hEmpty, convexHull_empty]
        simp [hIEmpty, convexHull_empty]
      · have hISingle : I = {p} := by dsimp only [I]; rw [hSingle, convexHull_singleton]
        rw [hISingle]
        let A₁ := triVertSet τ₁ ∩ {p}
        let A₂ := triVertSet τ₂ ∩ {p}
        have hSubA₁ : A₁ = ∅ ∨ A₁ = {p} := Set.subset_singleton_iff_eq.mp Set.inter_subset_right
        have hSubA₂ : A₂ = ∅ ∨ A₂ = {p} := Set.subset_singleton_iff_eq.mp Set.inter_subset_right
        change convexHull ℝ A₁ ∩ convexHull ℝ A₂ = convexHull ℝ (A₁ ∩ A₂)
        rcases hSubA₁ with h1 | h1 <;> rcases hSubA₂ with h2 | h2 <;>
          rw [h1, h2] <;> simp [convexHull_empty, convexHull_singleton]
      · 
        have hIPair : I = convexHull ℝ ({p, q} : Set R3) := by dsimp only [I]; rw [hPair]
        have hp_in1 : p ∈ triVertSet t₁ := by
          have hp_m : p ∈ triVertSet t₁ ∩ triVertSet t₂ := by rw [hPair]; simp
          exact hp_m.1
        have hq_in1 : q ∈ triVertSet t₁ := by
          have hq_m : q ∈ triVertSet t₁ ∩ triVertSet t₂ := by rw [hPair]; simp
          exact hq_m.1
        have hp_in2 : p ∈ triVertSet t₂ := by
          have hp_m : p ∈ triVertSet t₁ ∩ triVertSet t₂ := by rw [hPair]; simp
          exact hp_m.2
        have hq_in2 : q ∈ triVertSet t₂ := by
          have hq_m : q ∈ triVertSet t₁ ∩ triVertSet t₂ := by rw [hPair]; simp
          exact hq_m.2
        
        
        have hSubHalf : ∀ {t τ : AnnTri3}, t ∈ K → p ∈ triVertSet t → q ∈ triVertSet t →
            τ ∈ barySubdivTri t →
            triVertSet τ ∩ convexHull ℝ ({p, q} : Set R3) ⊆ {p, edgeMid p q} ∨
            triVertSet τ ∩ convexHull ℝ ({p, q} : Set R3) ⊆ {q, edgeMid p q} := by
          intro t τ ht hp_t hq_t hτ_sub
          have hNC_t := hOri.2.2.1 t ht
          have hEqHull : convexHull ℝ ({p, q} : Set R3) =
              convexHull ℝ (triVertSet t ∩ ({p, q} : Set R3)) := by
            have hInterPQ : triVertSet t ∩ ({p, q} : Set R3) = {p, q} :=
              Set.inter_eq_self_of_subset_right (fun x hx => by
                rcases hMem2.mp hx with h | h <;> rw [h] <;> assumption)
            rw [hInterPQ]
          obtain ⟨u, v, w, hSet_t, hB_t, hV_τ⟩ := hSubTriAsOrdEdge (a := t.1) (b := t.2.1) (c := t.2.2) hτ_sub
          have hNC_u : ¬ Collinear ℝ ({u, v, w} : Set R3) := hSet_t.symm ▸ hNC_t
          obtain ⟨huv, hvw, hwu⟩ := hTriVertsNe hNC_u
          have hg_not_in : triBary t.1 t.2.1 t.2.2 ∉ convexHull ℝ ({p, q} : Set R3) := by
            intro hg_in
            rw [hEqHull, ← hB_t] at hg_in
            dsimp only [triVertSet] at hg_in
            rw [← hSet_t] at hg_in
            have hg_e : triBary u v w = (1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w := by
              dsimp only [triBary]; module
            rw [hg_e] at hg_in
            have hS := (hSubHullIff hNC_u ({p, q} : Set R3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hg_in
            have hu_pq := hMem2.mp (hS.1 (by norm_num))
            have hv_pq := hMem2.mp (hS.2.1 (by norm_num))
            have hw_pq := hMem2.mp (hS.2.2 (by norm_num))
            rcases hu_pq with h1 | h1 <;> rcases hv_pq with h2 | h2 <;> rcases hw_pq with h3 | h3
            all_goals
              try exact huv (h1.trans h2.symm)
              try exact hvw (h2.trans h3.symm)
              try exact hwu (h3.trans h1.symm)
          have hmuv_iff : edgeMid u v ∈ convexHull ℝ ({p, q} : Set R3) → edgeMid u v = edgeMid p q := by
            intro hm_in
            rw [hEqHull] at hm_in
            dsimp only [triVertSet] at hm_in
            rw [← hSet_t] at hm_in
            have hm_e : edgeMid u v = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v + (0 : ℝ) • w := by
              dsimp only [edgeMid]; module
            rw [hm_e] at hm_in
            have hS := (hSubHullIff hNC_u ({p, q} : Set R3) (by norm_num) (by norm_num) le_rfl (by norm_num)).mp hm_in
            rcases hMem2.mp (hS.1 (by norm_num)) with h1 | h1 <;>
              rcases hMem2.mp (hS.2.1 (by norm_num)) with h2 | h2
            · exact absurd (h1.trans h2.symm) huv
            · rw [h1, h2]
            · rw [h1, h2]; exact hEdgeMidSymm q p
            · exact absurd (h1.trans h2.symm) huv
          have hu_iff : u ∈ convexHull ℝ ({p, q} : Set R3) → u = p ∨ u = q := by
            intro hu_in
            rw [hEqHull] at hu_in
            dsimp only [triVertSet] at hu_in
            rw [← hSet_t] at hu_in
            have hu_in' : (1 : ℝ) • u + (0 : ℝ) • v + (0 : ℝ) • w ∈
                convexHull ℝ (({u, v, w} : Set R3) ∩ {p, q}) := by
              simpa using hu_in
            exact hMem2.mp (((hSubHullIff hNC_u ({p, q} : Set R3) zero_le_one le_rfl le_rfl (by norm_num)).mp hu_in').1 zero_lt_one)
          by_cases hu_in : u ∈ convexHull ℝ ({p, q} : Set R3)
          · rcases hu_iff hu_in with hu_eq | hu_eq
            · left
              rintro z ⟨hzV, hzH⟩
              rw [hV_τ] at hzV
              rcases hMem3.mp hzV with hz_e | hz_e | hz_e <;> rw [hz_e] at hzH ⊢
              · exact absurd hzH hg_not_in
              · rw [hu_eq]; simp
              · simp [hmuv_iff hzH]
            · right
              rintro z ⟨hzV, hzH⟩
              rw [hV_τ] at hzV
              rcases hMem3.mp hzV with hz_e | hz_e | hz_e <;> rw [hz_e] at hzH ⊢
              · exact absurd hzH hg_not_in
              · rw [hu_eq]; simp
              · simp [hmuv_iff hzH]
          · left
            rintro z ⟨hzV, hzH⟩
            rw [hV_τ] at hzV
            rcases hMem3.mp hzV with hz_e | hz_e | hz_e <;> rw [hz_e] at hzH ⊢
            · exact absurd hzH hg_not_in
            · exact absurd hzH hu_in
            · simp [hmuv_iff hzH]
        rw [hIPair]
        let m := edgeMid p q
        let A₁ := triVertSet τ₁ ∩ convexHull ℝ ({p, q} : Set R3)
        let A₂ := triVertSet τ₂ ∩ convexHull ℝ ({p, q} : Set R3)
        change convexHull ℝ A₁ ∩ convexHull ℝ A₂ = convexHull ℝ (A₁ ∩ A₂)
        have hpm_ne : p ≠ m := by
          intro hEq
          have h : edgeMid p q = edgeMid p p := by
            calc edgeMid p q = p := hEq.symm
              _ = edgeMid p p := by dsimp only [edgeMid]; module
          exact hpq (hEdgeMidCancelL p q p h).symm
        have hqm_ne : q ≠ m := by
          intro hEq
          have h : edgeMid p q = edgeMid q q := by
            calc edgeMid p q = q := hEq.symm
              _ = edgeMid q q := by dsimp only [edgeMid]; module
          exact hpq (hEdgeMidCancelR p q q h)
        have hOppositeSubsets : ∀ {X Y : Set R3},
            X ⊆ ({p, m} : Set R3) → Y ⊆ ({q, m} : Set R3) →
            convexHull ℝ X ∩ convexHull ℝ Y = convexHull ℝ (X ∩ Y) := by
          intro X Y hX hY
          have hSubM : convexHull ℝ X ∩ convexHull ℝ Y ⊆ {m} := by
            calc convexHull ℝ X ∩ convexHull ℝ Y
                ⊆ convexHull ℝ ({p, m} : Set R3) ∩ convexHull ℝ ({q, m} : Set R3) :=
                  fun z ⟨hz1, hz2⟩ => ⟨convexHull_mono hX hz1, convexHull_mono hY hz2⟩
              _ = {m} := hHalfSegsInter hpq
          have hXY_sub : X ∩ Y ⊆ {m} := by
            rintro z ⟨hzX, hzY⟩
            rcases hMem2.mp (hX hzX) with h1 | h1 <;> rcases hMem2.mp (hY hzY) with h2 | h2
            · exact absurd (h1.symm.trans h2) hpq
            · exact h2
            · exact h1
            · exact h1
          by_cases hmXY : m ∈ X ∩ Y
          · have hXY_eq : X ∩ Y = {m} :=
              Set.Subset.antisymm hXY_sub (Set.singleton_subset_iff.mpr hmXY)
            rw [hXY_eq, convexHull_singleton]
            refine Set.Subset.antisymm hSubM (fun z hz => ?_)
            rw [Set.mem_singleton_iff.mp hz]
            exact ⟨subset_convexHull ℝ _ hmXY.1, subset_convexHull ℝ _ hmXY.2⟩
          · have hXY_empty : X ∩ Y = ∅ := Set.eq_empty_of_forall_notMem (fun z hz =>
              hmXY ((Set.mem_singleton_iff.mp (hXY_sub hz)) ▸ hz))
            rw [hXY_empty, convexHull_empty]
            refine Set.eq_empty_of_forall_notMem (fun z hz => ?_)
            have hzm : z = m := Set.mem_singleton_iff.mp (hSubM hz)
            rw [hzm] at hz
            by_cases hmX : m ∈ X
            · have hmY_not : m ∉ Y := fun hmY => hmXY ⟨hmX, hmY⟩
              have hY_sub_q : Y ⊆ {q} := fun w hw => by
                rcases hMem2.mp (hY hw) with h | h; exact h; exact absurd (h ▸ hw) hmY_not
              have hm_in_q : m ∈ convexHull ℝ ({q} : Set R3) := convexHull_mono hY_sub_q hz.2
              rw [convexHull_singleton] at hm_in_q
              exact hqm_ne hm_in_q.symm
            · have hX_sub_p : X ⊆ {p} := fun w hw => by
                rcases hMem2.mp (hX hw) with h | h; exact h; exact absurd (h ▸ hw) hmX
              have hm_in_p : m ∈ convexHull ℝ ({p} : Set R3) := convexHull_mono hX_sub_p hz.1
              rw [convexHull_singleton] at hm_in_p
              exact hpm_ne hm_in_p.symm
        rcases hSubHalf ht₁ hp_in1 hq_in1 hτ₁_t with hA₁_p | hA₁_q <;>
          rcases hSubHalf ht₂ hp_in2 hq_in2 hτ₂_t with hA₂_p | hA₂_q
        · exact hPairSubsetsInter hpm_ne A₁ A₂ hA₁_p hA₂_p
        · exact hOppositeSubsets hA₁_p hA₂_q
        · rw [Set.inter_comm (convexHull ℝ A₁), Set.inter_comm A₁]
          exact hOppositeSubsets hA₂_p hA₁_q
        · exact hPairSubsetsInter hqm_ne A₁ A₂ hA₁_q hA₂_q

  
  
  
  have hLinkFlatMap : ∀ (v : R3),
      annLinkArrows K₁ v = K.flatMap (fun t => annLinkArrows (barySubdivTri t) v) := by
    intro v
    dsimp only [annLinkArrows, K₁, barySubdivSurf]
    exact List.filterMap_flatMap

  have hBarySubdivCycPerm : ∀ (a b c : R3),
      (barySubdivTri (b, c, a)).Perm (barySubdivTri (a, b, c)) := by
    intro a b c
    have hB : (1 / 3 : ℝ) • (b + c + a) = (1 / 3 : ℝ) • (a + b + c) := by module
    dsimp only [barySubdivTri]
    rw [hB]
    let g := (1 / 3 : ℝ) • (a + b + c)
    let mab := (1 / 2 : ℝ) • (a + b)
    let mbc := (1 / 2 : ℝ) • (b + c)
    let mca := (1 / 2 : ℝ) • (c + a)
    change ([(g, b, mbc), (g, mbc, c), (g, c, mca), (g, mca, a)] ++
        [(g, a, mab), (g, mab, b)]).Perm
      ([(g, a, mab), (g, mab, b)] ++
        [(g, b, mbc), (g, mbc, c), (g, c, mca), (g, mca, a)])
    exact List.perm_append_comm

  have hLinkSubCycPerm : ∀ (a b c v : R3),
      (annLinkArrows (barySubdivTri (b, c, a)) v).Perm
        (annLinkArrows (barySubdivTri (a, b, c)) v) := by
    intro a b c v
    dsimp only [annLinkArrows]
    exact List.Perm.filterMap _ (hBarySubdivCycPerm a b c)

  have hSubLinkEmpty : ∀ {t : AnnTri3} {v : R3},
      v ≠ triCentroid t →
      v ≠ t.1 → v ≠ t.2.1 → v ≠ t.2.2 →
      v ≠ edgeMid t.1 t.2.1 → v ≠ edgeMid t.2.1 t.2.2 → v ≠ edgeMid t.2.2 t.1 →
      annLinkArrows (barySubdivTri t) v = [] := by
    intro ⟨a, b, c⟩ v hg ha hb hc hm12 hm23 hm31
    dsimp only [annLinkArrows, barySubdivTri, triCentroid, triBary, edgeMid] at *
    simp only [List.filterMap_cons, List.filterMap_nil,
      hg, ha, hb, hc, hm12, hm23, hm31, decide_false, Bool.false_eq_true, ↓reduceIte]

  have hFlatMapSingle : ∀ {α β : Type} {L : List α} {x₀ : α} (F : α → List β),
      L.Nodup → x₀ ∈ L → (∀ x ∈ L, x ≠ x₀ → F x = []) → L.flatMap F = F x₀ := by
    intro α β L x₀ F hNd hx₀ hZero
    induction L with
    | nil => cases hx₀
    | cons a as ih =>
      rw [List.nodup_cons] at hNd
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp hx₀ with rfl | hx₀_as
      · have hTailEmpty : as.flatMap F = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro x hx
          exact hZero x (List.mem_cons_of_mem _ hx) (fun hEq => hNd.1 (hEq ▸ hx))
        rw [hTailEmpty, List.append_nil]
      · have ha0 : F a = [] := hZero a List.mem_cons_self (fun hEq => hNd.1 (hEq ▸ hx₀_as))
        rw [ha0, List.nil_append]
        exact ih hNd.2 hx₀_as (fun x hx hne => hZero x (List.mem_cons_of_mem _ hx) hne)

  have hFlatMapPair : ∀ {α β : Type} {L : List α} {x₁ x₂ : α} (F : α → List β),
      L.Nodup → x₁ ∈ L → x₂ ∈ L → x₁ ≠ x₂ →
      (∀ x ∈ L, x ≠ x₁ → x ≠ x₂ → F x = []) →
      (L.flatMap F).Perm (F x₁ ++ F x₂) := by
    intro α β L x₁ x₂ F hNd hx₁ hx₂ hne12 hZero
    induction L with
    | nil => cases hx₁
    | cons a as ih =>
      rw [List.nodup_cons] at hNd
      rw [List.flatMap_cons]
      by_cases ha1 : a = x₁
      · subst ha1
        have hx₂_as : x₂ ∈ as := by
          rcases List.mem_cons.mp hx₂ with rfl | h; exact absurd rfl hne12; exact h
        have hRest : as.flatMap F = F x₂ :=
          hFlatMapSingle F hNd.2 hx₂_as (fun x hx hne2 =>
            hZero x (List.mem_cons_of_mem _ hx) (fun h1 => hNd.1 (h1 ▸ hx)) hne2)
        rw [hRest]
      · by_cases ha2 : a = x₂
        · subst ha2
          have hx₁_as : x₁ ∈ as := by
            rcases List.mem_cons.mp hx₁ with rfl | h; exact absurd rfl hne12.symm; exact h
          have hRest : as.flatMap F = F x₁ :=
            hFlatMapSingle F hNd.2 hx₁_as (fun x hx hne1 =>
              hZero x (List.mem_cons_of_mem _ hx) hne1 (fun h2 => hNd.1 (h2 ▸ hx)))
          rw [hRest]
          exact List.perm_append_comm
        · have hx₁_as : x₁ ∈ as := by
            rcases List.mem_cons.mp hx₁ with rfl | h; exact absurd rfl ha1; exact h
          have hx₂_as : x₂ ∈ as := by
            rcases List.mem_cons.mp hx₂ with rfl | h; exact absurd rfl ha2; exact h
          rw [hZero a List.mem_cons_self ha1 ha2, List.nil_append]
          exact ih hNd.2 hx₁_as hx₂_as
            (fun x hx h1 h2 => hZero x (List.mem_cons_of_mem _ hx) h1 h2)

  have hRangeDoubledFlatMap : ∀ {β : Type} (n : ℕ) (G : ℕ → β),
      (List.range n).flatMap (fun i => [G (2 * i), G (2 * i + 1)]) =
        (List.range (2 * n)).map G := by
    intro β n G
    induction n with
    | zero => rfl
    | succ m ih =>
      have hR2 : List.range (2 * (m + 1)) = List.range (2 * m) ++ [2 * m, 2 * m + 1] := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.range_succ, List.range_succ,
          List.append_assoc]; rfl
      rw [List.range_succ, List.flatMap_append, ih, hR2, List.map_append]; rfl

  have hFinRangeMapEqRange : ∀ {β : Type} (n : ℕ) (G : ℕ → β),
      (List.finRange n).map (fun i : Fin n => G i.val) = (List.range n).map G := by
    intro β n G
    refine List.ext_getElem (by simp) (fun m hm1 hm2 => ?_)
    simp

  have hK1_Fans : ∀ v ∈ annSurfVerts K₁, IsValidVertexFan (annLinkArrows K₁ v) v := by
    intro v hvK1
    obtain ⟨τ₀, hτ₀_K1, hv_τ₀⟩ := (hMemVerts K₁ v).mp hvK1
    dsimp only [K₁, barySubdivSurf] at hτ₀_K1
    obtain ⟨t₀, ht₀_K, hτ₀_t₀⟩ := List.mem_flatMap.mp hτ₀_K1
    
    have hv_class : (∃ t ∈ K, v = triCentroid t) ∨
        (∃ e ∈ annDirEdges K, v = edgeMid e.1 e.2) ∨
        v ∈ annSurfVerts K := by
      obtain ⟨a₀, b₀, c₀⟩ := t₀
      dsimp only [barySubdivTri] at hτ₀_t₀
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ₀_t₀
      rcases hτ₀_t₀ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hMem3.mp hv_τ₀ with hv_eq | hv_eq | hv_eq <;> rw [hv_eq]
      · exact Or.inl ⟨(a₀, b₀, c₀), ht₀_K, rfl⟩
      · exact Or.inr (Or.inr ((hMemVerts K a₀).mpr ⟨(a₀, b₀, c₀), ht₀_K, by simp [triVertSet]⟩))
      · exact Or.inr (Or.inl ⟨(a₀, b₀), (hMemDirEdges K _).mpr ⟨(a₀, b₀, c₀), ht₀_K, by simp [triEdges]⟩, rfl⟩)
      · exact Or.inl ⟨(a₀, b₀, c₀), ht₀_K, rfl⟩
      · exact Or.inr (Or.inl ⟨(a₀, b₀), (hMemDirEdges K _).mpr ⟨(a₀, b₀, c₀), ht₀_K, by simp [triEdges]⟩, rfl⟩)
      · exact Or.inr (Or.inr ((hMemVerts K b₀).mpr ⟨(a₀, b₀, c₀), ht₀_K, by simp [triVertSet]⟩))
      · exact Or.inl ⟨(a₀, b₀, c₀), ht₀_K, rfl⟩
      · exact Or.inr (Or.inr ((hMemVerts K b₀).mpr ⟨(a₀, b₀, c₀), ht₀_K, by simp [triVertSet]⟩))
      · exact Or.inr (Or.inl ⟨(b₀, c₀), (hMemDirEdges K _).mpr ⟨(a₀, b₀, c₀), ht₀_K, by simp [triEdges]⟩, rfl⟩)
      · exact Or.inl ⟨(a₀, b₀, c₀), ht₀_K, rfl⟩
      · exact Or.inr (Or.inl ⟨(b₀, c₀), (hMemDirEdges K _).mpr ⟨(a₀, b₀, c₀), ht₀_K, by simp [triEdges]⟩, rfl⟩)
      · exact Or.inr (Or.inr ((hMemVerts K c₀).mpr ⟨(a₀, b₀, c₀), ht₀_K, by simp [triVertSet]⟩))
      · exact Or.inl ⟨(a₀, b₀, c₀), ht₀_K, rfl⟩
      · exact Or.inr (Or.inr ((hMemVerts K c₀).mpr ⟨(a₀, b₀, c₀), ht₀_K, by simp [triVertSet]⟩))
      · exact Or.inr (Or.inl ⟨(c₀, a₀), (hMemDirEdges K _).mpr ⟨(a₀, b₀, c₀), ht₀_K, by simp [triEdges]⟩, rfl⟩)
      · exact Or.inl ⟨(a₀, b₀, c₀), ht₀_K, rfl⟩
      · exact Or.inr (Or.inl ⟨(c₀, a₀), (hMemDirEdges K _).mpr ⟨(a₀, b₀, c₀), ht₀_K, by simp [triEdges]⟩, rfl⟩)
      · exact Or.inr (Or.inr ((hMemVerts K a₀).mpr ⟨(a₀, b₀, c₀), ht₀_K, by simp [triVertSet]⟩))
    rcases hv_class with ⟨t, htK, rfl⟩ | ⟨⟨p, q⟩, hpqK, rfl⟩ | hvOld
    · 
      have hOnlyT : annLinkArrows K₁ (triCentroid t) =
          annLinkArrows (barySubdivTri t) (triCentroid t) := by
        rw [hLinkFlatMap]
        refine hFlatMapSingle _ hOri.1 htK (fun t' ht' hne => ?_)
        apply hSubLinkEmpty
        · exact fun h => hne (hCentInj htK ht' h).symm
        · exact hD2 htK ((hMemVerts K t'.1).mpr ⟨t', ht', by simp [triVertSet]⟩)
        · exact hD2 htK ((hMemVerts K t'.2.1).mpr ⟨t', ht', by simp [triVertSet]⟩)
        · exact hD2 htK ((hMemVerts K t'.2.2).mpr ⟨t', ht', by simp [triVertSet]⟩)
        · exact hD3 htK ((hMemDirEdges K (t'.1, t'.2.1)).mpr ⟨t', ht', by simp [triEdges]⟩)
        · exact hD3 htK ((hMemDirEdges K (t'.2.1, t'.2.2)).mpr ⟨t', ht', by simp [triEdges]⟩)
        · exact hD3 htK ((hMemDirEdges K (t'.2.2, t'.1)).mpr ⟨t', ht', by simp [triEdges]⟩)
      obtain ⟨a, b, c⟩ := t
      have hL7_nd := hSevenListNd (hOri.2.2.1 (a, b, c) htK)
      let g := triCentroid (a, b, c)
      let mab := edgeMid a b
      let mbc := edgeMid b c
      let mca := edgeMid c a
      have hEvalLink : annLinkArrows (barySubdivTri (a, b, c)) g =
          [(a, mab), (mab, b), (b, mbc), (mbc, c), (c, mca), (mca, a)] := by
        dsimp only [annLinkArrows, barySubdivTri, g, triCentroid, triBary, mab, mbc, mca, edgeMid]
        simp only [List.filterMap_cons, List.filterMap_nil, decide_true, ↓reduceIte]
      rw [hOnlyT, hEvalLink]
      let us : List R3 := [a, mab, b, mbc, c, mca]
      refine ⟨us, (List.nodup_cons.mp hL7_nd).2, (List.nodup_cons.mp hL7_nd).1,
        Or.inl ⟨by simp [us], ?_⟩⟩
      apply List.Perm.of_eq
      have hFin6 : List.finRange 6 =
          [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
           ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := by decide
      change [(a, mab), (mab, b), (b, mbc), (mbc, c), (c, mca), (mca, a)] =
        (List.finRange 6).map (fun i : Fin 6 =>
          (us[i.val]'(by simp [us]), us[(i.val + 1) % 6]'(Nat.mod_lt _ (by decide))))
      rw [hFin6]
      simp [us]
    · 
      have hSingleMidLink : ∀ {t' : AnnTri3} {u w : R3},
          t' ∈ K → (u, w) ∈ triEdges t' →
          (annLinkArrows (barySubdivTri t') (edgeMid u w)).Perm
            [(w, triCentroid t'), (triCentroid t', u)] := by
        have hBase : ∀ {u w r : R3}, ¬ Collinear ℝ ({u, w, r} : Set R3) →
            (annLinkArrows (barySubdivTri (u, w, r)) (edgeMid u w)).Perm
              [(w, triBary u w r), (triBary u w r, u)] := by
          intro u w r hNC_uwr
          obtain ⟨_, _, ⟨hgm1, _, _⟩,
            ⟨hum1, _, _, hwm1, _, _, hrm1, _, _⟩,
            ⟨hm12, _, hm31⟩⟩ := hSevenNe hNC_uwr
          have hEval : annLinkArrows (barySubdivTri (u, w, r)) (edgeMid u w) =
              [(triBary u w r, u), (w, triBary u w r)] := by
            dsimp only [annLinkArrows, barySubdivTri, triBary, edgeMid] at *
            simp only [List.filterMap_cons, List.filterMap_nil,
              hgm1.symm, hum1.symm, hwm1.symm, hrm1.symm, hm12, hm31.symm,
              decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
          rw [hEval]
          exact List.Perm.swap _ _ []
        intro ⟨a, b, c⟩ u w ht' huw
        have hNC := hOri.2.2.1 (a, b, c) ht'
        obtain ⟨_, hNC_bca, _, hNC_cab, _⟩ := hPermNC hNC
        dsimp only [triEdges] at huw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at huw
        rcases huw with h1 | h2 | h3
        · obtain ⟨hu_e, hw_e⟩ := Prod.mk.inj h1; rw [hu_e, hw_e]
          exact hBase hNC
        · obtain ⟨hu_e, hw_e⟩ := Prod.mk.inj h2; rw [hu_e, hw_e]
          have hB : triBary b c a = triCentroid (a, b, c) := by
            dsimp only [triBary, triCentroid]; module
          rw [← hB]
          exact (hLinkSubCycPerm a b c (edgeMid b c)).symm.trans (hBase hNC_bca)
        · obtain ⟨hu_e, hw_e⟩ := Prod.mk.inj h3; rw [hu_e, hw_e]
          have hB : triBary c a b = triCentroid (a, b, c) := by
            dsimp only [triBary, triCentroid]; module
          rw [← hB]
          exact (hLinkSubCycPerm a b c (edgeMid c a)).symm.trans
            ((hLinkSubCycPerm b c a (edgeMid c a)).symm.trans (hBase hNC_cab))
      have hMidOtherTriEmpty : ∀ {t' : AnnTri3},
          t' ∈ K → (p, q) ∉ triEdges t' → (q, p) ∉ triEdges t' →
          annLinkArrows (barySubdivTri t') (edgeMid p q) = [] := by
        intro t' ht' hpq_not hqp_not
        apply hSubLinkEmpty
        · exact (hD3 ht' hpqK).symm
        · exact fun h => hD1 ((hMemVerts K t'.1).mpr ⟨t', ht', by simp [triVertSet]⟩) hpqK h.symm
        · exact fun h => hD1 ((hMemVerts K t'.2.1).mpr ⟨t', ht', by simp [triVertSet]⟩) hpqK h.symm
        · exact fun h => hD1 ((hMemVerts K t'.2.2).mpr ⟨t', ht', by simp [triVertSet]⟩) hpqK h.symm
        · intro hEq
          have he'K : (t'.1, t'.2.1) ∈ annDirEdges K :=
            (hMemDirEdges K _).mpr ⟨t', ht', by simp [triEdges]⟩
          rcases hMidPairRigidity hpqK he'K hEq with h1 | h2
          · exact hpq_not (h1 ▸ by simp [triEdges])
          · have hqp_eq : (q, p) = (t'.1, t'.2.1) :=
              Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1
            exact hqp_not (hqp_eq ▸ by simp [triEdges])
        · intro hEq
          have he'K : (t'.2.1, t'.2.2) ∈ annDirEdges K :=
            (hMemDirEdges K _).mpr ⟨t', ht', by simp [triEdges]⟩
          rcases hMidPairRigidity hpqK he'K hEq with h1 | h2
          · exact hpq_not (h1 ▸ by simp [triEdges])
          · have hqp_eq : (q, p) = (t'.2.1, t'.2.2) :=
              Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1
            exact hqp_not (hqp_eq ▸ by simp [triEdges])
        · intro hEq
          have he'K : (t'.2.2, t'.1) ∈ annDirEdges K :=
            (hMemDirEdges K _).mpr ⟨t', ht', by simp [triEdges]⟩
          rcases hMidPairRigidity hpqK he'K hEq with h1 | h2
          · exact hpq_not (h1 ▸ by simp [triEdges])
          · have hqp_eq : (q, p) = (t'.2.2, t'.1) :=
              Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1
            exact hqp_not (hqp_eq ▸ by simp [triEdges])
      obtain ⟨t_pos, ht_pos, hpq_tpos, hp_in_pos, hq_in_pos, hpq_ne⟩ := hDirEdgeEndpoints hpqK
      have hp_vert : p ∈ annSurfVerts K := (hMemVerts K p).mpr ⟨t_pos, ht_pos, hp_in_pos⟩
      have hq_vert : q ∈ annSurfVerts K := (hMemVerts K q).mpr ⟨t_pos, ht_pos, hq_in_pos⟩
      by_cases hqpK : (q, p) ∈ annDirEdges K
      · 
        obtain ⟨t_neg, ht_neg, hqp_tneg, _, _, _⟩ := hDirEdgeEndpoints hqpK
        have ht_ne : t_pos ≠ t_neg := by
          intro hEq; subst hEq
          obtain ⟨hab, hbc, hca⟩ := hTriVertsNe (hOri.2.2.1 t_pos ht_pos)
          dsimp only [triEdges] at hpq_tpos hqp_tneg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq_tpos hqp_tneg
          rcases hpq_tpos with h1 | h1 | h1 <;> rcases hqp_tneg with h2 | h2 | h2
          all_goals
            obtain ⟨hp1, hq1⟩ := Prod.mk.inj h1
            obtain ⟨hq2, hp2⟩ := Prod.mk.inj h2
            have hpp := hp1.symm.trans hp2
            have hqq := hq1.symm.trans hq2
            try exact hab hpp
            try exact hab hpp.symm
            try exact hab hqq
            try exact hab hqq.symm
            try exact hbc hpp
            try exact hbc hpp.symm
            try exact hbc hqq
            try exact hbc hqq.symm
            try exact hca hpp
            try exact hca hpp.symm
            try exact hca hqq
            try exact hca hqq.symm
        have hPermAll : (annLinkArrows K₁ (edgeMid p q)).Perm
            ([(q, triCentroid t_pos), (triCentroid t_pos, p)] ++
             [(p, triCentroid t_neg), (triCentroid t_neg, q)]) := by
          rw [hLinkFlatMap]
          refine (hFlatMapPair _ hOri.1 ht_pos ht_neg ht_ne (fun t' ht' hne1 hne2 => ?_)).trans ?_
          · exact hMidOtherTriEmpty ht'
              (fun hpq' => hne1 (hUniqueTriOfDirEdge ht' ht_pos hpq' hpq_tpos))
              (fun hqp' => hne2 (hUniqueTriOfDirEdge ht' ht_neg hqp' hqp_tneg))
          · refine List.Perm.append (hSingleMidLink ht_pos hpq_tpos) ?_
            rw [hEdgeMidSymm p q]
            exact hSingleMidLink ht_neg hqp_tneg
        let g_pos := triCentroid t_pos
        let g_neg := triCentroid t_neg
        have hg_ne : g_pos ≠ g_neg := fun h => ht_ne (hCentInj ht_pos ht_neg h)
        let us : List R3 := [q, g_pos, p, g_neg]
        refine ⟨us, ?_, ?_, Or.inl ⟨by simp [us], ?_⟩⟩
        · dsimp only [us, g_pos, g_neg] at hg_ne ⊢
          simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
            or_false, and_true,
            hpq_ne.symm, hg_ne,
            (hD2 ht_pos hq_vert).symm, (hD2 ht_neg hq_vert).symm,
            hD2 ht_pos hp_vert, (hD2 ht_neg hp_vert).symm, not_false_eq_true]
        · dsimp only [us, g_pos, g_neg]
          simp only [List.mem_cons, List.not_mem_nil, or_false,
            (hD1 hq_vert hpqK).symm, (hD3 ht_pos hpqK).symm,
            (hD1 hp_vert hpqK).symm, (hD3 ht_neg hpqK).symm, not_false_eq_true]
        · have hFin4 : List.finRange 4 =
              [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
          change (annLinkArrows K₁ (edgeMid p q)).Perm ((List.finRange 4).map _)
          refine hPermAll.trans (List.Perm.of_eq ?_)
          rw [hFin4]
          simp [us, g_pos, g_neg]
      · 
        have hOnlyPos : annLinkArrows K₁ (edgeMid p q) =
            annLinkArrows (barySubdivTri t_pos) (edgeMid p q) := by
          rw [hLinkFlatMap]
          refine hFlatMapSingle _ hOri.1 ht_pos (fun t' ht' hne => ?_)
          exact hMidOtherTriEmpty ht'
            (fun hpq' => hne (hUniqueTriOfDirEdge ht' ht_pos hpq' hpq_tpos))
            (fun hqp' => hqpK ((hMemDirEdges K (q, p)).mpr ⟨t', ht', hqp'⟩))
        let g_pos := triCentroid t_pos
        let us : List R3 := [q, g_pos, p]
        refine ⟨us, ?_, ?_, Or.inr ⟨by simp [us], ?_⟩⟩
        · dsimp only [us, g_pos]
          simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
            or_false, and_true,
            hpq_ne.symm, (hD2 ht_pos hq_vert).symm, hD2 ht_pos hp_vert, not_false_eq_true]
        · dsimp only [us, g_pos]
          simp only [List.mem_cons, List.not_mem_nil, or_false,
            (hD1 hq_vert hpqK).symm, (hD3 ht_pos hpqK).symm, (hD1 hp_vert hpqK).symm,
            not_false_eq_true]
        · have hFin2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by decide
          change (annLinkArrows K₁ (edgeMid p q)).Perm ((List.finRange 2).map _)
          rw [hOnlyPos]
          refine (hSingleMidLink ht_pos hpq_tpos).trans (List.Perm.of_eq ?_)
          rw [hFin2]
          simp [us, g_pos]
    · 
      let expandOldArrow : R3 × R3 → List (R3 × R3) := fun e =>
        [(edgeMid v e.1, triBary v e.1 e.2), (triBary v e.1 e.2, edgeMid v e.2)]
      have hSingleOldLink : ∀ t ∈ K,
          (annLinkArrows (barySubdivTri t) v).Perm
            ((annLinkArrows [t] v).flatMap expandOldArrow) := by
        have hBaseOld : ∀ {x y : R3}, ¬ Collinear ℝ ({v, x, y} : Set R3) →
            annLinkArrows (barySubdivTri (v, x, y)) v = expandOldArrow (x, y) := by
          intro x y hNC_vxy
          obtain ⟨⟨hvx, _, hyv⟩, ⟨hgv, _, _⟩, _,
            ⟨hvm1, hvm2, hvm3, _, _, _, _, _, _⟩, _⟩ := hSevenNe hNC_vxy
          dsimp only [annLinkArrows, barySubdivTri, expandOldArrow, triBary, edgeMid] at *
          simp only [List.filterMap_cons, List.filterMap_nil,
            hgv.symm, hvx, hyv.symm, hvm1, hvm2, hvm3,
            decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
          rw [add_comm y v]
        intro ⟨a, b, c⟩ ht
        have hNC := hOri.2.2.1 (a, b, c) ht
        obtain ⟨hab, hbc, hca⟩ := hTriVertsNe hNC
        obtain ⟨_, hNC_bca, _, hNC_cab, _⟩ := hPermNC hNC
        by_cases hva : v = a
        · subst hva
          have hRhs : (annLinkArrows [(v, b, c)] v).flatMap expandOldArrow = expandOldArrow (b, c) := by
            dsimp only [annLinkArrows]; simp
          rw [hRhs, hBaseOld hNC]
        · by_cases hvb : v = b
          · subst hvb
            have hRhs : (annLinkArrows [(a, v, c)] v).flatMap expandOldArrow = expandOldArrow (c, a) := by
              dsimp only [annLinkArrows]; simp [hva]
            rw [hRhs]
            exact (hLinkSubCycPerm a v c v).symm.trans (by rw [hBaseOld hNC_bca])
          · by_cases hvc : v = c
            · subst hvc
              have hRhs : (annLinkArrows [(a, b, v)] v).flatMap expandOldArrow = expandOldArrow (a, b) := by
                dsimp only [annLinkArrows]; simp [hva, hvb]
              rw [hRhs]
              exact (hLinkSubCycPerm a b v v).symm.trans
                ((hLinkSubCycPerm b v a v).symm.trans (by rw [hBaseOld hNC_cab]))
            · have hRhs : annLinkArrows [(a, b, c)] v = [] := by
                dsimp only [annLinkArrows]; simp [hva, hvb, hvc]
              have hLhs : annLinkArrows (barySubdivTri (a, b, c)) v = [] := by
                apply hSubLinkEmpty
                · exact (hD2 ht hvOld).symm
                · exact hva
                · exact hvb
                · exact hvc
                · exact hD1 hvOld ((hMemDirEdges K (a, b)).mpr ⟨(a, b, c), ht, by simp [triEdges]⟩)
                · exact hD1 hvOld ((hMemDirEdges K (b, c)).mpr ⟨(a, b, c), ht, by simp [triEdges]⟩)
                · exact hD1 hvOld ((hMemDirEdges K (c, a)).mpr ⟨(a, b, c), ht, by simp [triEdges]⟩)
              rw [hLhs, hRhs]; rfl
      have hGlobalOldLink : (annLinkArrows K₁ v).Perm
          ((annLinkArrows K v).flatMap expandOldArrow) := by
        rw [hLinkFlatMap]
        have hFlatFilter : (annLinkArrows K v).flatMap expandOldArrow =
            K.flatMap (fun t => (annLinkArrows [t] v).flatMap expandOldArrow) := by
          have hAux : ∀ (L : List AnnTri3),
              (annLinkArrows L v).flatMap expandOldArrow =
                L.flatMap (fun t => (annLinkArrows [t] v).flatMap expandOldArrow) := by
            intro L
            induction L with
            | nil => rfl
            | cons t ts ih =>
              have hCons : annLinkArrows (t :: ts) v = annLinkArrows [t] v ++ annLinkArrows ts v := by
                dsimp only [annLinkArrows]
                rw [show (t :: ts : List AnnTri3) = [t] ++ ts from rfl, List.filterMap_append]
              rw [hCons, List.flatMap_append, List.flatMap_cons, ih]
          exact hAux K
        rw [hFlatFilter]
        exact List.Perm.flatMap_left K hSingleOldLink
      
      have hArrowProps : ∀ {x y : R3}, (x, y) ∈ annLinkArrows K v →
          ∃ t ∈ K,
            (v, x) ∈ annDirEdges K ∧ (y, v) ∈ annDirEdges K ∧
            triBary v x y = triCentroid t ∧
            annLinkArrows [t] v = [(x, y)] := by
        intro x y hxy
        dsimp only [annLinkArrows] at hxy
        obtain ⟨⟨a, b, c⟩, ht, hOpt⟩ := List.mem_filterMap.mp hxy
        by_cases hva : v = a
        · subst hva
          simp only [decide_true, ↓reduceIte, Option.some.injEq] at hOpt
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hOpt.symm
          exact ⟨(v, x, y), ht,
            (hMemDirEdges K _).mpr ⟨(v, x, y), ht, by simp [triEdges]⟩,
            (hMemDirEdges K _).mpr ⟨(v, x, y), ht, by simp [triEdges]⟩,
            rfl, by dsimp only [annLinkArrows]; simp⟩
        · by_cases hvb : v = b
          · subst hvb
            simp only [hva, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
              Option.some.injEq] at hOpt
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hOpt.symm
            refine ⟨(y, v, x), ht,
              (hMemDirEdges K _).mpr ⟨(y, v, x), ht, by simp [triEdges]⟩,
              (hMemDirEdges K _).mpr ⟨(y, v, x), ht, by simp [triEdges]⟩,
              by dsimp only [triBary, triCentroid]; module,
              by dsimp only [annLinkArrows]; simp [hva]⟩
          · by_cases hvc : v = c
            · subst hvc
              simp only [hva, hvb, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
                Option.some.injEq] at hOpt
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hOpt.symm
              refine ⟨(x, y, v), ht,
                (hMemDirEdges K _).mpr ⟨(x, y, v), ht, by simp [triEdges]⟩,
                (hMemDirEdges K _).mpr ⟨(x, y, v), ht, by simp [triEdges]⟩,
                by dsimp only [triBary, triCentroid]; module,
                by dsimp only [annLinkArrows]; simp [hva, hvb]⟩
            · simp [hva, hvb, hvc] at hOpt
      have hArrowBaryInj : ∀ {x₁ y₁ x₂ y₂ : R3},
          (x₁, y₁) ∈ annLinkArrows K v → (x₂, y₂) ∈ annLinkArrows K v →
          triBary v x₁ y₁ = triBary v x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
        intro x₁ y₁ x₂ y₂ h1 h2 hEqB
        obtain ⟨t₁, ht₁, _, _, hB₁, hL₁⟩ := hArrowProps h1
        obtain ⟨t₂, ht₂, _, _, hB₂, hL₂⟩ := hArrowProps h2
        have ht_eq : t₁ = t₂ := hCentInj ht₁ ht₂ (hB₁.symm.trans (hEqB.trans hB₂))
        subst ht_eq
        have hListEq : ([(x₁, y₁)] : List (R3 × R3)) = [(x₂, y₂)] := hL₁.symm.trans hL₂
        exact Prod.mk.inj (List.singleton_inj.mp hListEq)
      have hPermFlatMap : ∀ {α β : Type} {l₁ l₂ : List α} (f : α → List β),
          l₁.Perm l₂ → (l₁.flatMap f).Perm (l₂.flatMap f) := by
        intro α β l₁ l₂ f hP
        induction hP with
        | nil => rfl
        | cons x _ ih =>
          simp only [List.flatMap_cons]
          exact List.Perm.append (List.Perm.refl (f x)) ih
        | swap x y l =>
          simp only [List.flatMap_cons, ← List.append_assoc]
          exact List.Perm.append List.perm_append_comm (List.Perm.refl _)
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      have hNodupMapRange : ∀ (N : ℕ) (f : ℕ → R3),
          (∀ m₁ < N, ∀ m₂ < N, f m₁ = f m₂ → m₁ = m₂) →
          ((List.range N).map f).Nodup := by
        intro N f hInj
        induction N with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨ih (fun m₁ hm₁ m₂ hm₂ hEq => hInj m₁ (by omega) m₂ (by omega) hEq),
            List.nodup_singleton _, ?_⟩
          intro a ha b hb hEq
          rw [List.mem_map] at ha
          obtain ⟨m₁, hm₁_r, rfl⟩ := ha
          have hm₁ : m₁ < m := List.mem_range.mp hm₁_r
          rw [List.mem_singleton] at hb; subst hb
          have := hInj m₁ (by omega) m (by omega) hEq
          omega
      obtain ⟨us, hus_nd, hv_not_us, hFan⟩ := hOri.2.2.2.2 v hvOld
      let k := us.length
      rcases hFan with ⟨hk3, hPermK⟩ | ⟨hk2, hPermK⟩
      · 
        have hk_pos : 0 < k := by omega
        let nodeCyc : ℕ → R3 := fun m =>
          if m % 2 = 0 then
            edgeMid v (us[(m / 2) % k]'(Nat.mod_lt _ hk_pos))
          else
            triBary v (us[(m / 2) % k]'(Nat.mod_lt _ hk_pos))
              (us[((m / 2) % k + 1) % k]'(Nat.mod_lt _ hk_pos))
        let us' : List R3 := (List.range (2 * k)).map nodeCyc
        have hus'_len : us'.length = 2 * k := by simp [us']
        have hArrowAt : ∀ (i : ℕ) (hi : i < k),
            (us[i]'hi, us[(i + 1) % k]'(Nat.mod_lt _ hk_pos)) ∈ annLinkArrows K v := by
          intro i hi
          refine hPermK.mem_iff.mpr ?_
          rw [List.mem_map]
          exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
        refine ⟨us', ?_, ?_, Or.inl ⟨by omega, ?_⟩⟩
        · 
          refine hNodupMapRange (2 * k) nodeCyc (fun m₁ hm₁ m₂ hm₂ hNodeEq => ?_)
          have hd1 : m₁ / 2 < k := by omega
          have hd2 : m₂ / 2 < k := by omega
          dsimp only [nodeCyc] at hNodeEq
          simp only [Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hNodeEq
          by_cases hp1 : m₁ % 2 = 0 <;> by_cases hp2 : m₂ % 2 = 0
          · simp only [hp1, hp2, ↓reduceIte] at hNodeEq
            have hu_eq := hEdgeMidCancelL v _ _ hNodeEq
            have hidx := (hus_nd.getElem_inj_iff).mp hu_eq
            omega
          · simp only [hp1, hp2, ↓reduceIte] at hNodeEq
            obtain ⟨t₂, ht₂, _, _, hB₂, _⟩ := hArrowProps (hArrowAt (m₂ / 2) hd2)
            obtain ⟨_, _, hvx₁, _, _, _⟩ := hArrowProps (hArrowAt (m₁ / 2) hd1)
            exact absurd (hNodeEq.trans hB₂).symm (hD3 ht₂ hvx₁)
          · simp only [hp1, hp2, ↓reduceIte] at hNodeEq
            obtain ⟨t₁, ht₁, _, _, hB₁, _⟩ := hArrowProps (hArrowAt (m₁ / 2) hd1)
            obtain ⟨_, _, hvx₂, _, _, _⟩ := hArrowProps (hArrowAt (m₂ / 2) hd2)
            exact absurd (hB₁.symm.trans hNodeEq) (hD3 ht₁ hvx₂)
          · simp only [hp1, hp2, ↓reduceIte] at hNodeEq
            obtain ⟨hu_eq, _⟩ := hArrowBaryInj (hArrowAt (m₁ / 2) hd1) (hArrowAt (m₂ / 2) hd2) hNodeEq
            have hidx := (hus_nd.getElem_inj_iff).mp hu_eq
            omega
        · 
          intro hv_in
          rw [List.mem_map] at hv_in
          obtain ⟨m, hm_r, hm_eq⟩ := hv_in
          have hm : m < 2 * k := List.mem_range.mp hm_r
          have hd : m / 2 < k := by omega
          dsimp only [nodeCyc] at hm_eq
          simp only [Nat.mod_eq_of_lt hd] at hm_eq
          obtain ⟨t_m, ht_m, hvx, _, hB_m, _⟩ := hArrowProps (hArrowAt (m / 2) hd)
          split_ifs at hm_eq with hp
          · exact hD1 hvOld hvx hm_eq.symm
          · exact hD2 ht_m hvOld (hB_m.symm.trans hm_eq)
        · 
          refine hGlobalOldLink.trans ((hPermFlatMap expandOldArrow hPermK).trans ?_)
          have hEqLists :
              (((List.finRange us.length).map fun i =>
                  (us[i.val]'i.isLt,
                   us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).flatMap
                expandOldArrow) =
              (List.finRange us'.length).map fun j =>
                (us'[j.val]'j.isLt,
                 us'[(j.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
            let G : ℕ → R3 × R3 := fun m => (nodeCyc m, nodeCyc (m + 1))
            have hLhsEq :
                (((List.finRange k).map fun i =>
                    (us[i.val]'i.isLt,
                     us[(i.val + 1) % k]'(Nat.mod_lt _ hk_pos))).flatMap expandOldArrow) =
                (List.range (2 * k)).map G := by
              rw [← hRangeDoubledFlatMap k G]
              have hMapRange : ((List.finRange k).map fun i : Fin k =>
                  (us[i.val]'i.isLt, us[(i.val + 1) % k]'(Nat.mod_lt _ hk_pos))) =
                  (List.range k).map (fun i =>
                    (us[i % k]'(Nat.mod_lt _ hk_pos),
                     us[(i % k + 1) % k]'(Nat.mod_lt _ hk_pos))) := by
                refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
                have hik : i < k := by simpa using hi1
                simp [Nat.mod_eq_of_lt hik]
              have hFunEq : (fun i : ℕ => expandOldArrow
                  (us[i % k]'(Nat.mod_lt _ hk_pos),
                   us[(i % k + 1) % k]'(Nat.mod_lt _ hk_pos))) =
                  (fun i : ℕ => [G (2 * i), G (2 * i + 1)]) := by
                funext i
                have h2i_div : (2 * i) / 2 = i := by omega
                have h2i1_div : (2 * i + 1) / 2 = i := by omega
                have h2i2_div : (2 * i + 2) / 2 = i + 1 := by omega
                have h2i_mod : (2 * i) % 2 = 0 := by omega
                have h2i1_mod : (2 * i + 1) % 2 = 1 := by omega
                have h2i2_mod : (2 * i + 2) % 2 = 0 := by omega
                have hmod_add : (i % k + 1) % k = (i + 1) % k := Nat.mod_add_mod i k 1
                dsimp only [expandOldArrow, G, nodeCyc]
                simp only [h2i_div, h2i1_div, h2i2_div, h2i_mod, h2i1_mod, h2i2_mod,
                  ↓reduceIte, one_ne_zero, hmod_add]
              rw [hMapRange, List.flatMap_map, hFunEq]
            have hRhsEq :
                ((List.finRange us'.length).map fun j =>
                  (us'[j.val]'j.isLt,
                   us'[(j.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) =
                (List.range (2 * k)).map G := by
              refine List.ext_getElem (by simp [hus'_len]) (fun m hm1 hm2 => ?_)
              have hm : m < 2 * k := by simpa using hm2
              have hStepMod : nodeCyc ((m + 1) % (2 * k)) = nodeCyc (m + 1) := by
                by_cases hlt : m + 1 < 2 * k
                · rw [Nat.mod_eq_of_lt hlt]
                · have heq : m + 1 = 2 * k := by omega
                  rw [heq, Nat.mod_self]
                  have hdiv : (2 * k) / 2 = k := by omega
                  have hmod : (2 * k) % 2 = 0 := by omega
                  dsimp only [nodeCyc]
                  simp [hdiv, hmod]
              simp [us', G, hus'_len, hStepMod]
            change (((List.finRange k).map _).flatMap expandOldArrow) = _
            rw [hLhsEq, hRhsEq]
          rw [hEqLists]
      · 
        let nodeLin : ℕ → R3 := fun m =>
          if m % 2 = 0 then
            edgeMid v (us[min (m / 2) (k - 1)]'(by omega))
          else
            triBary v (us[min (m / 2) (k - 2)]'(by omega))
              (us[min (m / 2) (k - 2) + 1]'(by omega))
        let us' : List R3 := (List.range (2 * k - 1)).map nodeLin
        have hus'_len : us'.length = 2 * k - 1 := by simp [us']
        have hArrowLinAt : ∀ (i : ℕ) (hi : i < k - 1),
            (us[i]'(by omega), us[i + 1]'(by omega)) ∈ annLinkArrows K v := by
          intro i hi
          refine hPermK.mem_iff.mpr ?_
          rw [List.mem_map]
          exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
        refine ⟨us', ?_, ?_, Or.inr ⟨by omega, ?_⟩⟩
        · 
          refine hNodupMapRange (2 * k - 1) nodeLin (fun m₁ hm₁ m₂ hm₂ hNodeEq => ?_)
          dsimp only [nodeLin] at hNodeEq
          by_cases hp1 : m₁ % 2 = 0 <;> by_cases hp2 : m₂ % 2 = 0
          · have hmin1 : min (m₁ / 2) (k - 1) = m₁ / 2 := Nat.min_eq_left (by omega)
            have hmin2 : min (m₂ / 2) (k - 1) = m₂ / 2 := Nat.min_eq_left (by omega)
            simp only [hp1, hp2, ↓reduceIte, hmin1, hmin2] at hNodeEq
            have hu_eq := hEdgeMidCancelL v _ _ hNodeEq
            have hidx := (hus_nd.getElem_inj_iff).mp hu_eq
            omega
          · have hmin1 : min (m₁ / 2) (k - 1) = m₁ / 2 := Nat.min_eq_left (by omega)
            have hmin2 : min (m₂ / 2) (k - 2) = m₂ / 2 := Nat.min_eq_left (by omega)
            simp only [hp1, hp2, ↓reduceIte, hmin1, hmin2] at hNodeEq
            have hd2 : m₂ / 2 < k - 1 := by omega
            obtain ⟨t₂, ht₂, _, _, hB₂, _⟩ := hArrowProps (hArrowLinAt (m₂ / 2) hd2)
            have hvx₁ : (v, us[m₁ / 2]'(by omega)) ∈ annDirEdges K ∨
                (us[m₁ / 2]'(by omega), v) ∈ annDirEdges K := by
              by_cases hlast : m₁ / 2 < k - 1
              · obtain ⟨_, _, hvx, _, _, _⟩ := hArrowProps (hArrowLinAt (m₁ / 2) hlast)
                exact Or.inl hvx
              · have hm_eq : m₁ / 2 = k - 1 := by omega
                obtain ⟨_, _, _, hyv, _, _⟩ := hArrowProps (hArrowLinAt (k - 2) (by omega))
                have hidx_eq : k - 2 + 1 = m₁ / 2 := by omega
                exact Or.inr (by simpa [hidx_eq] using hyv)
            rcases hvx₁ with hvx | hyv
            · exact absurd (hNodeEq.trans hB₂).symm (hD3 ht₂ hvx)
            · rw [hEdgeMidSymm] at hNodeEq
              exact absurd (hNodeEq.trans hB₂).symm (hD3 ht₂ hyv)
          · have hmin1 : min (m₁ / 2) (k - 2) = m₁ / 2 := Nat.min_eq_left (by omega)
            have hmin2 : min (m₂ / 2) (k - 1) = m₂ / 2 := Nat.min_eq_left (by omega)
            simp only [hp1, hp2, ↓reduceIte, hmin1, hmin2] at hNodeEq
            have hd1 : m₁ / 2 < k - 1 := by omega
            obtain ⟨t₁, ht₁, _, _, hB₁, _⟩ := hArrowProps (hArrowLinAt (m₁ / 2) hd1)
            have hvx₂ : (v, us[m₂ / 2]'(by omega)) ∈ annDirEdges K ∨
                (us[m₂ / 2]'(by omega), v) ∈ annDirEdges K := by
              by_cases hlast : m₂ / 2 < k - 1
              · obtain ⟨_, _, hvx, _, _, _⟩ := hArrowProps (hArrowLinAt (m₂ / 2) hlast)
                exact Or.inl hvx
              · have hm_eq : m₂ / 2 = k - 1 := by omega
                obtain ⟨_, _, _, hyv, _, _⟩ := hArrowProps (hArrowLinAt (k - 2) (by omega))
                have hidx_eq : k - 2 + 1 = m₂ / 2 := by omega
                exact Or.inr (by simpa [hidx_eq] using hyv)
            rcases hvx₂ with hvx | hyv
            · exact absurd (hB₁.symm.trans hNodeEq) (hD3 ht₁ hvx)
            · rw [hEdgeMidSymm v] at hNodeEq
              exact absurd (hB₁.symm.trans hNodeEq) (hD3 ht₁ hyv)
          · have hmin1 : min (m₁ / 2) (k - 2) = m₁ / 2 := Nat.min_eq_left (by omega)
            have hmin2 : min (m₂ / 2) (k - 2) = m₂ / 2 := Nat.min_eq_left (by omega)
            simp only [hp1, hp2, ↓reduceIte, hmin1, hmin2] at hNodeEq
            obtain ⟨hu_eq, _⟩ := hArrowBaryInj
              (hArrowLinAt (m₁ / 2) (by omega)) (hArrowLinAt (m₂ / 2) (by omega)) hNodeEq
            have hidx := (hus_nd.getElem_inj_iff).mp hu_eq
            omega
        · 
          intro hv_in
          rw [List.mem_map] at hv_in
          obtain ⟨m, hm_r, hm_eq⟩ := hv_in
          have hm : m < 2 * k - 1 := List.mem_range.mp hm_r
          dsimp only [nodeLin] at hm_eq
          split_ifs at hm_eq with hp
          · have hmin : min (m / 2) (k - 1) = m / 2 := Nat.min_eq_left (by omega)
            simp only [hmin] at hm_eq
            by_cases hlast : m / 2 < k - 1
            · obtain ⟨_, _, hvx, _, _, _⟩ := hArrowProps (hArrowLinAt (m / 2) hlast)
              exact hD1 hvOld hvx hm_eq.symm
            · obtain ⟨_, _, _, hyv, _, _⟩ := hArrowProps (hArrowLinAt (k - 2) (by omega))
              have hidx_eq : k - 2 + 1 = m / 2 := by omega
              have hyv' : (us[m / 2]'(by omega), v) ∈ annDirEdges K := by simpa [hidx_eq] using hyv
              rw [hEdgeMidSymm] at hm_eq
              exact hD1 hvOld hyv' hm_eq.symm
          · have hmin : min (m / 2) (k - 2) = m / 2 := Nat.min_eq_left (by omega)
            simp only [hmin] at hm_eq
            obtain ⟨t_m, ht_m, _, _, hB_m, _⟩ := hArrowProps (hArrowLinAt (m / 2) (by omega))
            exact hD2 ht_m hvOld (hB_m.symm.trans hm_eq)
        · 
          refine hGlobalOldLink.trans ((hPermFlatMap expandOldArrow hPermK).trans ?_)
          have hEqLists :
              (((List.finRange (us.length - 1)).map fun i =>
                  (us[i.val]'(by omega), us[i.val + 1]'(by omega))).flatMap expandOldArrow) =
              (List.finRange (us'.length - 1)).map fun j =>
                (us'[j.val]'(by omega), us'[j.val + 1]'(by omega)) := by
            let G : ℕ → R3 × R3 := fun m => (nodeLin m, nodeLin (m + 1))
            have hLhsEq :
                (((List.finRange (k - 1)).map fun i =>
                    (us[i.val]'(by omega), us[i.val + 1]'(by omega))).flatMap expandOldArrow) =
                (List.range (2 * (k - 1))).map G := by
              rw [← hRangeDoubledFlatMap (k - 1) G]
              have hMapRange : ((List.finRange (k - 1)).map fun i : Fin (k - 1) =>
                  (us[i.val]'(by omega), us[i.val + 1]'(by omega))) =
                  (List.range (k - 1)).map (fun i =>
                    (us[min i (k - 2)]'(by omega), us[min i (k - 2) + 1]'(by omega))) := by
                refine List.ext_getElem (by simp) (fun i hi1 hi2 => ?_)
                have hik : i < k - 1 := by simpa using hi1
                have hmin : min i (k - 2) = i := Nat.min_eq_left (by omega)
                simp [hmin]
              have hFlatCongr : ∀ (l : List ℕ) (f₁ f₂ : ℕ → List (R3 × R3)),
                  (∀ x ∈ l, f₁ x = f₂ x) → l.flatMap f₁ = l.flatMap f₂ := by
                intro l f₁ f₂ hEqF
                induction l with
                | nil => rfl
                | cons a as ih =>
                  simp only [List.flatMap_cons]
                  rw [hEqF a List.mem_cons_self,
                    ih (fun x hx => hEqF x (List.mem_cons_of_mem _ hx))]
              rw [hMapRange, List.flatMap_map]
              refine hFlatCongr (List.range (k - 1)) _ _ (fun i hi_r => ?_)
              have hik : i < k - 1 := List.mem_range.mp hi_r
              have hmin0 : min i (k - 2) = i := Nat.min_eq_left (by omega)
              have hmin1 : min i (k - 1) = i := Nat.min_eq_left (by omega)
              have hmin2 : min (i + 1) (k - 1) = i + 1 := Nat.min_eq_left (by omega)
              have h2i_div : (2 * i) / 2 = i := by omega
              have h2i1_div : (2 * i + 1) / 2 = i := by omega
              have h2i2_div : (2 * i + 2) / 2 = i + 1 := by omega
              have h2i_mod : (2 * i) % 2 = 0 := by omega
              have h2i1_mod : (2 * i + 1) % 2 = 1 := by omega
              have h2i2_mod : (2 * i + 2) % 2 = 0 := by omega
              dsimp only [Function.comp_apply, expandOldArrow, G, nodeLin]
              simp only [h2i_div, h2i1_div, h2i2_div, h2i_mod, h2i1_mod, h2i2_mod,
                ↓reduceIte, one_ne_zero, hmin0, hmin1, hmin2]
            have hRhsEq :
                ((List.finRange (us'.length - 1)).map fun j =>
                  (us'[j.val]'(by omega), us'[j.val + 1]'(by omega))) =
                (List.range (2 * (k - 1))).map G := by
              have hlen_sub : us'.length - 1 = 2 * (k - 1) := by omega
              refine List.ext_getElem (by simp [hlen_sub]) (fun m hm1 hm2 => ?_)
              have hm : m < 2 * (k - 1) := by simpa using hm2
              simp [us', G]
            change (((List.finRange (k - 1)).map _).flatMap expandOldArrow) = _
            rw [hLhsEq, hRhsEq]
          rw [hEqLists]

  have hK1_Ori : IsOrientedTriSurf2 K₁ :=
    ⟨hK1_Nodup, hK1_EdgesNodup, hK1_NC, hK1_Inter, hK1_Fans⟩

  
  
  
  let splitMidEdge : R3 × R3 → List (R3 × R3) := fun e =>
    [(e.1, edgeMid e.1 e.2), (edgeMid e.1 e.2, e.2)]
  let p₁ : R3 × R3 → Bool := fun e' =>
    @decide ((e'.2, e'.1) ∉ annDirEdges K₁) (Classical.propDecidable _)
  let p₀ : R3 × R3 → Bool := fun e =>
    @decide ((e.2, e.1) ∉ annDirEdges K) (Classical.propDecidable _)

  have hSubDirEdgesInK1 : ∀ {t : AnnTri3} {e' : R3 × R3},
      t ∈ K → e' ∈ annDirEdges (barySubdivTri t) → e' ∈ annDirEdges K₁ := by
    intro t e' ht he'
    obtain ⟨τ, hτ, he'τ⟩ := (hMemDirEdges (barySubdivTri t) e').mp he'
    exact (hMemDirEdges K₁ e').mpr ⟨τ, List.mem_flatMap.mpr ⟨t, ht, hτ⟩, he'τ⟩

  have hHalfRevIff : ∀ {u w : R3}, (u, w) ∈ annDirEdges K →
      ((edgeMid u w, u) ∈ annDirEdges K₁ ↔ (w, u) ∈ annDirEdges K) ∧
      ((w, edgeMid u w) ∈ annDirEdges K₁ ↔ (w, u) ∈ annDirEdges K) := by
    intro u w huw
    have hHalfClass : ∀ {t' : AnnTri3} {e' : R3 × R3},
        t' ∈ K → e' ∈ annDirEdges (barySubdivTri t') →
        e'.1 ≠ triCentroid t' → e'.2 ≠ triCentroid t' →
        ∃ d ∈ triEdges t', e' = (d.1, edgeMid d.1 d.2) ∨ e' = (edgeMid d.1 d.2, d.2) := by
      intro ⟨a', b', c'⟩ e' _ he' h1 h2
      dsimp only [annDirEdges, barySubdivTri, triCentroid, triEdges] at he' h1 h2 ⊢
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he' ⊢
      rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        try (exfalso; exact h1 rfl)
        try (exfalso; exact h2 rfl)
      · exact ⟨(a', b'), Or.inl rfl, Or.inl rfl⟩
      · exact ⟨(a', b'), Or.inl rfl, Or.inr rfl⟩
      · exact ⟨(b', c'), Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨(b', c'), Or.inr (Or.inl rfl), Or.inr rfl⟩
      · exact ⟨(c', a'), Or.inr (Or.inr rfl), Or.inl rfl⟩
      · exact ⟨(c', a'), Or.inr (Or.inr rfl), Or.inr rfl⟩
    obtain ⟨t₀, ht₀, _, hu_t₀, hw_t₀, _⟩ := hDirEdgeEndpoints huw
    have hu_vert : u ∈ annSurfVerts K := (hMemVerts K u).mpr ⟨t₀, ht₀, hu_t₀⟩
    have hw_vert : w ∈ annSurfVerts K := (hMemVerts K w).mpr ⟨t₀, ht₀, hw_t₀⟩
    constructor
    · constructor
      · intro hRev
        obtain ⟨τ, hτK1, heτ⟩ := (hMemDirEdges K₁ _).mp hRev
        dsimp only [K₁, barySubdivSurf] at hτK1
        obtain ⟨t', ht', hτt'⟩ := List.mem_flatMap.mp hτK1
        have he_sub : (edgeMid u w, u) ∈ annDirEdges (barySubdivTri t') :=
          (hMemDirEdges _ _).mpr ⟨τ, hτt', heτ⟩
        obtain ⟨d, hd_t', hd_eq⟩ := hHalfClass ht' he_sub
          (hD3 ht' huw).symm (hD2 ht' hu_vert).symm
        have hdK : d ∈ annDirEdges K := (hMemDirEdges K d).mpr ⟨t', ht', hd_t'⟩
        rcases hd_eq with h1 | h2
        · exfalso
          obtain ⟨hm, _⟩ := Prod.mk.inj h1
          obtain ⟨td, htd, _, hd1, _, _⟩ := hDirEdgeEndpoints hdK
          exact hD1 ((hMemVerts K d.1).mpr ⟨td, htd, hd1⟩) huw hm.symm
        · obtain ⟨hm, hu_eq⟩ := Prod.mk.inj h2
          rw [hEdgeMidSymm u w, hu_eq] at hm
          have hw_eq := hEdgeMidCancelR w d.1 d.2 hm
          have hd_eq' : d = (w, u) := Prod.ext hw_eq.symm hu_eq.symm
          exact hd_eq' ▸ hdK
      · intro hwu
        obtain ⟨t', ht', hwu_t'⟩ := (hMemDirEdges K (w, u)).mp hwu
        apply hSubDirEdgesInK1 ht'
        obtain ⟨a', b', c'⟩ := t'
        dsimp only [triEdges] at hwu_t'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu_t'
        rw [hEdgeMidSymm u w]
        rcases hwu_t' with h1 | h2 | h3
        · obtain ⟨hw_e, hu_e⟩ := Prod.mk.inj h1; rw [hw_e, hu_e]
          simp only [annDirEdges, barySubdivTri, edgeMid, List.flatMap_cons,
            List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]
        · obtain ⟨hw_e, hu_e⟩ := Prod.mk.inj h2; rw [hw_e, hu_e]
          simp only [annDirEdges, barySubdivTri, edgeMid, List.flatMap_cons,
            List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]
        · obtain ⟨hw_e, hu_e⟩ := Prod.mk.inj h3; rw [hw_e, hu_e]
          simp only [annDirEdges, barySubdivTri, edgeMid, List.flatMap_cons,
            List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]
    · constructor
      · intro hRev
        obtain ⟨τ, hτK1, heτ⟩ := (hMemDirEdges K₁ _).mp hRev
        dsimp only [K₁, barySubdivSurf] at hτK1
        obtain ⟨t', ht', hτt'⟩ := List.mem_flatMap.mp hτK1
        have he_sub : (w, edgeMid u w) ∈ annDirEdges (barySubdivTri t') :=
          (hMemDirEdges _ _).mpr ⟨τ, hτt', heτ⟩
        obtain ⟨d, hd_t', hd_eq⟩ := hHalfClass ht' he_sub
          (hD2 ht' hw_vert).symm (hD3 ht' huw).symm
        have hdK : d ∈ annDirEdges K := (hMemDirEdges K d).mpr ⟨t', ht', hd_t'⟩
        rcases hd_eq with h1 | h2
        · obtain ⟨hw_eq, hm⟩ := Prod.mk.inj h1
          rw [hEdgeMidSymm u w, hw_eq] at hm
          have hu_eq := hEdgeMidCancelL d.1 u d.2 hm
          have hd_eq' : d = (w, u) := Prod.ext hw_eq.symm hu_eq.symm
          exact hd_eq' ▸ hdK
        · exfalso
          obtain ⟨_, hm⟩ := Prod.mk.inj h2
          obtain ⟨td, htd, _, _, hd2, _⟩ := hDirEdgeEndpoints hdK
          exact hD1 ((hMemVerts K d.2).mpr ⟨td, htd, hd2⟩) huw hm.symm
      · intro hwu
        obtain ⟨t', ht', hwu_t'⟩ := (hMemDirEdges K (w, u)).mp hwu
        apply hSubDirEdgesInK1 ht'
        obtain ⟨a', b', c'⟩ := t'
        dsimp only [triEdges] at hwu_t'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hwu_t'
        rw [hEdgeMidSymm u w]
        rcases hwu_t' with h1 | h2 | h3
        · obtain ⟨hw_e, hu_e⟩ := Prod.mk.inj h1; rw [hw_e, hu_e]
          simp only [annDirEdges, barySubdivTri, edgeMid, List.flatMap_cons,
            List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]
        · obtain ⟨hw_e, hu_e⟩ := Prod.mk.inj h2; rw [hw_e, hu_e]
          simp only [annDirEdges, barySubdivTri, edgeMid, List.flatMap_cons,
            List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]
        · obtain ⟨hw_e, hu_e⟩ := Prod.mk.inj h3; rw [hw_e, hu_e]
          simp only [annDirEdges, barySubdivTri, edgeMid, List.flatMap_cons,
            List.cons_append, List.nil_append, List.mem_cons, true_or, or_true]

  
  have hBdryEdgesEq : annBdryEdges K₁ = (annBdryEdges K).flatMap splitMidEdge := by
    have hSingleTriFilter : ∀ t ∈ K,
        (annDirEdges (barySubdivTri t)).filter p₁ =
          ((triEdges t).filter p₀).flatMap splitMidEdge := by
      intro ⟨a, b, c⟩ ht
      let g := triBary a b c
      let mab := edgeMid a b
      let mbc := edgeMid b c
      let mca := edgeMid c a
      have hSubMem : ∀ e' ∈ annDirEdges (barySubdivTri (a, b, c)), e' ∈ annDirEdges K₁ :=
        fun _ he' => hSubDirEdgesInK1 ht he'
      have hp1_false : ∀ x y : R3, (y, x) ∈ annDirEdges (barySubdivTri (a, b, c)) →
          p₁ (x, y) = false := by
        intro x y hyx
        dsimp only [p₁]
        exact @decide_eq_false _ (Classical.propDecidable _) (fun hNot => hNot (hSubMem (y, x) hyx))
      have hs1 : p₁ (g, a) = false := hp1_false g a (by simp only [annDirEdges, barySubdivTri, g, triBary, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
      have hs2 : p₁ (mab, g) = false := hp1_false mab g (by simp only [annDirEdges, barySubdivTri, g, mab, triBary, edgeMid, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
      have hs3 : p₁ (g, mab) = false := hp1_false g mab (by simp only [annDirEdges, barySubdivTri, g, mab, triBary, edgeMid, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
      have hs4 : p₁ (b, g) = false := hp1_false b g (by simp only [annDirEdges, barySubdivTri, g, triBary, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
      have hs5 : p₁ (g, b) = false := hp1_false g b (by simp only [annDirEdges, barySubdivTri, g, triBary, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
      have hs6 : p₁ (mbc, g) = false := hp1_false mbc g (by simp only [annDirEdges, barySubdivTri, g, mbc, triBary, edgeMid, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
      have hs7 : p₁ (g, mbc) = false := hp1_false g mbc (by simp only [annDirEdges, barySubdivTri, g, mbc, triBary, edgeMid, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
      have hs8 : p₁ (c, g) = false := hp1_false c g (by simp only [annDirEdges, barySubdivTri, g, triBary, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
      have hs9 : p₁ (g, c) = false := hp1_false g c (by simp only [annDirEdges, barySubdivTri, g, triBary, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
      have hs10 : p₁ (mca, g) = false := hp1_false mca g (by simp only [annDirEdges, barySubdivTri, g, mca, triBary, edgeMid, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
      have hs11 : p₁ (g, mca) = false := hp1_false g mca (by simp only [annDirEdges, barySubdivTri, g, mca, triBary, edgeMid, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, true_or, or_true])
      have hs12 : p₁ (a, g) = false := hp1_false a g (by simp only [annDirEdges, barySubdivTri, g, triBary, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, true_or])
      have habK : (a, b) ∈ annDirEdges K := (hMemDirEdges K _).mpr ⟨(a, b, c), ht, by simp [triEdges]⟩
      have hbcK : (b, c) ∈ annDirEdges K := (hMemDirEdges K _).mpr ⟨(a, b, c), ht, by simp [triEdges]⟩
      have hcaK : (c, a) ∈ annDirEdges K := (hMemDirEdges K _).mpr ⟨(a, b, c), ht, by simp [triEdges]⟩
      have hPredEq : ∀ {u w : R3}, (u, w) ∈ annDirEdges K →
          p₁ (u, edgeMid u w) = p₀ (u, w) ∧ p₁ (edgeMid u w, w) = p₀ (u, w) := by
        intro u w huw
        obtain ⟨hR1, hR2⟩ := hHalfRevIff huw
        dsimp only [p₁, p₀]
        exact ⟨decide_eq_decide.mpr (not_congr hR1), decide_eq_decide.mpr (not_congr hR2)⟩
      obtain ⟨hab1, hab2⟩ := hPredEq habK
      obtain ⟨hbc1, hbc2⟩ := hPredEq hbcK
      obtain ⟨hca1, hca2⟩ := hPredEq hcaK
      change ([(g, a), (a, mab), (mab, g), (g, mab), (mab, b), (b, g),
               (g, b), (b, mbc), (mbc, g), (g, mbc), (mbc, c), (c, g),
               (g, c), (c, mca), (mca, g), (g, mca), (mca, a), (a, g)].filter p₁) =
        (([(a, b), (b, c), (c, a)].filter p₀).flatMap splitMidEdge)
      dsimp only [mab, mbc, mca] at hs2 hs3 hs6 hs7 hs10 hs11 ⊢
      simp only [List.filter_cons, List.filter_nil,
        hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12,
        Bool.false_eq_true, ↓reduceIte, hab1, hab2, hbc1, hbc2, hca1, hca2]
      cases p₀ (a, b) <;> cases p₀ (b, c) <;> cases p₀ (c, a) <;> rfl
    have hAux : ∀ (L : List AnnTri3), (∀ t ∈ L, t ∈ K) →
        (annDirEdges (L.flatMap barySubdivTri)).filter p₁ =
          ((annDirEdges L).filter p₀).flatMap splitMidEdge := by
      intro L hSub
      induction L with
      | nil => rfl
      | cons t ts ih =>
        have hDirAppend : annDirEdges ((t :: ts).flatMap barySubdivTri) =
            annDirEdges (barySubdivTri t) ++ annDirEdges (ts.flatMap barySubdivTri) := by
          dsimp only [annDirEdges]; rw [List.flatMap_cons, List.flatMap_append]
        have hDirCons : annDirEdges (t :: ts) = triEdges t ++ annDirEdges ts := by
          dsimp only [annDirEdges, triEdges]; rw [List.flatMap_cons]
        rw [hDirAppend, List.filter_append, hSingleTriFilter t (hSub t List.mem_cons_self),
          ih (fun t' ht' => hSub t' (List.mem_cons_of_mem _ ht')),
          hDirCons, List.filter_append, List.flatMap_append]
    exact hAux K (fun _ h => h)

  
  have hSubseg : ∀ e' ∈ annBdryEdges K₁,
      ∃ e ∈ annBdryEdges K,
        ∃ α₁ ∈ Set.Icc (0 : ℝ) 1, ∃ α₂ ∈ Set.Icc (0 : ℝ) 1,
          e'.1 = (1 - α₁) • e.1 + α₁ • e.2 ∧
          e'.2 = (1 - α₂) • e.1 + α₂ • e.2 ∧
          segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2 := by
    intro e' he'
    rw [hBdryEdgesEq, List.mem_flatMap] at he'
    obtain ⟨e, he, he'_split⟩ := he'
    have hm_seg : edgeMid e.1 e.2 ∈ segment ℝ e.1 e.2 := by
      rw [segment_eq_image₂]
      refine ⟨(1 / 2, 1 / 2), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
      dsimp only [edgeMid]; module
    dsimp only [splitMidEdge] at he'_split
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'_split
    rcases he'_split with rfl | rfl
    · refine ⟨e, he, 0, ⟨le_rfl, zero_le_one⟩, 1 / 2, ⟨by norm_num, by norm_num⟩,
        by simp, by dsimp only [edgeMid]; module,
        (convex_segment e.1 e.2).segment_subset (left_mem_segment ℝ e.1 e.2) hm_seg⟩
    · refine ⟨e, he, 1 / 2, ⟨by norm_num, by norm_num⟩, 1, ⟨zero_le_one, le_rfl⟩,
        by dsimp only [edgeMid]; module, by simp,
        (convex_segment e.1 e.2).segment_subset hm_seg (right_mem_segment ℝ e.1 e.2)⟩

  
  have hBdryCarEq : annBdryCarrier K₁ = annBdryCarrier K := by
    apply Set.Subset.antisymm
    · rintro y ⟨e', he', hy⟩
      obtain ⟨e, he, _, _, _, _, _, _, hSub⟩ := hSubseg e' he'
      exact ⟨e, he, hSub hy⟩
    · rintro y ⟨e, he, hy⟩
      rw [segment_eq_image₂] at hy
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hsum⟩, rfl⟩ := hy
      rcases le_total b (1 / 2) with hb_lo | hb_hi
      · refine ⟨(e.1, edgeMid e.1 e.2), ?_, ?_⟩
        · rw [hBdryEdgesEq, List.mem_flatMap]
          exact ⟨e, he, by simp [splitMidEdge]⟩
        · rw [segment_eq_image₂]
          refine ⟨(1 - 2 * b, 2 * b), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
          have ha' : a = 1 - b := by linarith
          rw [ha']; dsimp only [edgeMid]; module
      · refine ⟨(edgeMid e.1 e.2, e.2), ?_, ?_⟩
        · rw [hBdryEdgesEq, List.mem_flatMap]
          exact ⟨e, he, by simp [splitMidEdge]⟩
        · rw [segment_eq_image₂]
          refine ⟨(2 * a, 2 * b - 1), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
          have ha' : a = 1 - b := by linarith
          rw [ha']; dsimp only [edgeMid]; module

  
  have hBdrySep : IsBdrySeparatedSurf K₁ := by
    have hTriInterBdrySeg : ∀ {t : AnnTri3} {e : R3 × R3},
        t ∈ K → e ∈ annBdryEdges K →
        annTriSet t ∩ segment ℝ e.1 e.2 = convexHull ℝ (triVertSet t ∩ ({e.1, e.2} : Set R3)) := by
      intro t e ht he
      have he_dir : e ∈ annDirEdges K := List.mem_of_mem_filter he
      obtain ⟨t_e, ht_e, _, he1_te, he2_te, _⟩ := hDirEdgeEndpoints he_dir
      have hNC_e := hOri.2.2.1 t_e ht_e
      have hSegSub : segment ℝ e.1 e.2 ⊆ annTriSet t_e :=
        (convex_convexHull ℝ (triVertSet t_e)).segment_subset
          (subset_convexHull ℝ _ he1_te) (subset_convexHull ℝ _ he2_te)
      have hSegEq : segment ℝ e.1 e.2 = convexHull ℝ (triVertSet t_e ∩ ({e.1, e.2} : Set R3)) := by
        rw [← convexHull_pair]
        congr 1
        exact (Set.inter_eq_self_of_subset_right (fun x hx => by
          rcases hMem2.mp hx with h | h <;> rw [h] <;> assumption)).symm
      have hSplit : annTriSet t ∩ segment ℝ e.1 e.2 =
          (annTriSet t_e ∩ annTriSet t) ∩ segment ℝ e.1 e.2 := by
        ext z; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hSegSub h2, h1⟩, h2⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
      rw [hSplit, hOri.2.2.2.1 t_e ht_e t ht, hSegEq, hSubHullInter hNC_e]
      congr 1
      ext z; constructor
      · rintro ⟨_, hzt, hze⟩; exact ⟨hzt, hze⟩
      · rintro ⟨hzt, hze⟩
        exact ⟨by rcases hMem2.mp hze with h | h <;> rw [h] <;> assumption, hzt, hze⟩
    have hCentNotBdry : ∀ {t : AnnTri3}, t ∈ K → triCentroid t ∉ annBdryCarrier K := by
      intro t ht ⟨e, he, hg_seg⟩
      have hNC := hOri.2.2.1 t ht
      obtain ⟨h12, h23, h31⟩ := hTriVertsNe hNC
      have hg_inter : triCentroid t ∈ annTriSet t ∩ segment ℝ e.1 e.2 := ⟨hCentInTri, hg_seg⟩
      rw [hTriInterBdrySeg ht he] at hg_inter
      have hg_e : triCentroid t = (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 := by
        dsimp only [triCentroid, triBary]; module
      rw [hg_e] at hg_inter
      have hS := (hSubHullIff hNC ({e.1, e.2} : Set R3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hg_inter
      have h1 := hMem2.mp (hS.1 (by norm_num))
      have h2 := hMem2.mp (hS.2.1 (by norm_num))
      have h3 := hMem2.mp (hS.2.2 (by norm_num))
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;> rcases h3 with h3a | h3b
      all_goals
        try exact h12 (h1a.trans h2a.symm)
        try exact h12 (h1b.trans h2b.symm)
        try exact h23 (h2a.trans h3a.symm)
        try exact h23 (h2b.trans h3b.symm)
        try exact h31 (h3a.trans h1a.symm)
        try exact h31 (h3b.trans h1b.symm)
    have hMidBdryIff : ∀ {u w : R3}, (u, w) ∈ annDirEdges K →
        (edgeMid u w ∈ annBdryCarrier K ↔ (u, w) ∈ annBdryEdges K) := by
      intro u w huw
      constructor
      · rintro ⟨e, he, hm_seg⟩
        obtain ⟨t₀, ht₀, _, hu_t₀, hw_t₀, huw_ne⟩ := hDirEdgeEndpoints huw
        dsimp only at hu_t₀ hw_t₀ huw_ne
        have hNC₀ := hOri.2.2.1 t₀ ht₀
        have hm_t₀ : edgeMid u w ∈ annTriSet t₀ :=
          (hMidInTriIff ht₀ hu_t₀ hw_t₀ huw_ne ht₀).mpr ⟨hu_t₀, hw_t₀⟩
        have hm_inter : edgeMid u w ∈ annTriSet t₀ ∩ segment ℝ e.1 e.2 := ⟨hm_t₀, hm_seg⟩
        rw [hTriInterBdrySeg ht₀ he] at hm_inter
        have hu_e : u ∈ ({e.1, e.2} : Set R3) ∧ w ∈ ({e.1, e.2} : Set R3) := by
          rcases hMidWeightsOnTri ht₀ hu_t₀ hw_t₀ huw_ne with
            ⟨hE, hP⟩ | ⟨hE, hP⟩ | ⟨hE, hP⟩
          · rw [hE] at hm_inter
            have hS := (hSubHullIff hNC₀ ({e.1, e.2} : Set R3) (by norm_num) (by norm_num) le_rfl (by norm_num)).mp hm_inter
            rcases hP with ⟨hu_eq, hw_eq⟩ | ⟨hu_eq, hw_eq⟩ <;> rw [hu_eq, hw_eq]
            · exact ⟨hS.1 (by norm_num), hS.2.1 (by norm_num)⟩
            · exact ⟨hS.2.1 (by norm_num), hS.1 (by norm_num)⟩
          · rw [hE] at hm_inter
            have hS := (hSubHullIff hNC₀ ({e.1, e.2} : Set R3) le_rfl (by norm_num) (by norm_num) (by norm_num)).mp hm_inter
            rcases hP with ⟨hu_eq, hw_eq⟩ | ⟨hu_eq, hw_eq⟩ <;> rw [hu_eq, hw_eq]
            · exact ⟨hS.2.1 (by norm_num), hS.2.2 (by norm_num)⟩
            · exact ⟨hS.2.2 (by norm_num), hS.2.1 (by norm_num)⟩
          · rw [hE] at hm_inter
            have hS := (hSubHullIff hNC₀ ({e.1, e.2} : Set R3) (by norm_num) le_rfl (by norm_num) (by norm_num)).mp hm_inter
            rcases hP with ⟨hu_eq, hw_eq⟩ | ⟨hu_eq, hw_eq⟩ <;> rw [hu_eq, hw_eq]
            · exact ⟨hS.1 (by norm_num), hS.2.2 (by norm_num)⟩
            · exact ⟨hS.2.2 (by norm_num), hS.1 (by norm_num)⟩
        rcases hMem2.mp hu_e.1 with h1 | h1 <;> rcases hMem2.mp hu_e.2 with h2 | h2
        · exact absurd (h1.trans h2.symm) huw_ne
        · rw [h1, h2]; exact he
        · exfalso
          have he_rev_not : (e.2, e.1) ∉ annDirEdges K := by
            dsimp only [annBdryEdges] at he
            exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp he).2
          rw [← h1, ← h2] at he_rev_not
          exact he_rev_not huw
        · exact absurd (h1.trans h2.symm) huw_ne
      · intro huw_bdry
        rw [← hBdryCarEq]
        refine ⟨(u, edgeMid u w), ?_, right_mem_segment ℝ _ _⟩
        rw [hBdryEdgesEq, List.mem_flatMap]
        exact ⟨(u, w), huw_bdry, by simp [splitMidEdge]⟩
    refine ⟨hK1_ne, hK1_Ori, fun τ hτ => ?_⟩
    dsimp only [K₁, barySubdivSurf] at hτ
    obtain ⟨t, ht, hτ_t⟩ := List.mem_flatMap.mp hτ
    have hNC_t := hOri.2.2.1 t ht
    obtain ⟨hτ0_t, hτ1_t, hτ2_t, hτ_sub_t⟩ := hSubTriVertInParent hτ_t
    have hSubShape : τ.1 = triCentroid t ∧
        ∃ u w : R3, (u, w) ∈ triEdges t ∧
          ((τ.2.1 = u ∧ τ.2.2 = edgeMid u w) ∨ (τ.2.1 = edgeMid u w ∧ τ.2.2 = w)) := by
      obtain ⟨a, b, c⟩ := t
      dsimp only [barySubdivTri, triCentroid, triEdges] at hτ_t ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ_t ⊢
      rcases hτ_t with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, a, b, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨rfl, a, b, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨rfl, b, c, Or.inr (Or.inl rfl), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨rfl, b, c, Or.inr (Or.inl rfl), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨rfl, c, a, Or.inr (Or.inr rfl), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨rfl, c, a, Or.inr (Or.inr rfl), Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨hτ1_cent, u, w, huw_t, hRimPair⟩ := hSubShape
    have huw_K : (u, w) ∈ annDirEdges K := (hMemDirEdges K _).mpr ⟨t, ht, huw_t⟩
    have hApexNotBdry : τ.1 ∉ annBdryCarrier K₁ := by
      rw [hτ1_cent, hBdryCarEq]
      exact hCentNotBdry ht
    have hEdgeBdryIff : (τ.2.1, τ.2.2) ∈ annBdryEdges K₁ ↔
        τ.2.1 ∈ annBdryCarrier K₁ ∧ τ.2.2 ∈ annBdryCarrier K₁ := by
      constructor
      · intro hEdge
        exact ⟨⟨(τ.2.1, τ.2.2), hEdge, left_mem_segment ℝ _ _⟩,
               ⟨(τ.2.1, τ.2.2), hEdge, right_mem_segment ℝ _ _⟩⟩
      · rintro ⟨h1_bdry, h2_bdry⟩
        have hm_bdry : edgeMid u w ∈ annBdryCarrier K := by
          rw [← hBdryCarEq]
          rcases hRimPair with ⟨_, h2eq⟩ | ⟨h1eq, _⟩
          · exact h2eq ▸ h2_bdry
          · exact h1eq ▸ h1_bdry
        have huw_bdry : (u, w) ∈ annBdryEdges K := (hMidBdryIff huw_K).mp hm_bdry
        rw [hBdryEdgesEq, List.mem_flatMap]
        refine ⟨(u, w), huw_bdry, ?_⟩
        rcases hRimPair with ⟨h1eq, h2eq⟩ | ⟨h1eq, h2eq⟩
        · rw [h1eq, h2eq]; simp [splitMidEdge]
        · rw [h1eq, h2eq]; simp [splitMidEdge]
    have hInterHull : annTriSet τ ∩ annBdryCarrier K₁ =
        convexHull ℝ (({τ.2.1, τ.2.2} : Set R3) ∩ annBdryCarrier K₁) := by
      apply Set.Subset.antisymm
      · rintro z ⟨hz_τ, hz_bdry⟩
        rw [hBdryCarEq] at hz_bdry
        obtain ⟨e, he, hz_seg⟩ := hz_bdry
        have hz_t_seg : z ∈ annTriSet t ∩ segment ℝ e.1 e.2 := ⟨hτ_sub_t hz_τ, hz_seg⟩
        rw [hTriInterBdrySeg ht he] at hz_t_seg
        have hz_exp : z ∈ annTriSet τ ∩ convexHull ℝ (triVertSet t ∩ ({e.1, e.2} : Set R3)) :=
          ⟨hz_τ, hz_t_seg⟩
        rw [annTriSet, hSubTriExposedInter hNC_t hτ0_t hτ1_t hτ2_t ({e.1, e.2} : Set R3)] at hz_exp
        refine convexHull_mono (fun q hq => ?_) hz_exp
        obtain ⟨hq_V, hq_H⟩ := hq
        have hq_bdry : q ∈ annBdryCarrier K₁ := by
          rw [hBdryCarEq]
          rw [← hTriInterBdrySeg ht he] at hq_H
          exact ⟨e, he, hq_H.2⟩
        rcases hMem3.mp hq_V with hq_e | hq_e | hq_e <;> rw [hq_e] at hq_bdry ⊢
        · exact absurd hq_bdry hApexNotBdry
        · exact ⟨by simp, hq_bdry⟩
        · exact ⟨by simp, hq_bdry⟩
      · intro z hz
        refine ⟨convexHull_mono (fun q hq => ?_) hz, ?_⟩
        · rcases hMem2.mp hq.1 with h | h <;> rw [h] <;> simp
        · by_cases h1 : τ.2.1 ∈ annBdryCarrier K₁ <;> by_cases h2 : τ.2.2 ∈ annBdryCarrier K₁
          · have hEdge : (τ.2.1, τ.2.2) ∈ annBdryEdges K₁ := hEdgeBdryIff.mpr ⟨h1, h2⟩
            have hSeg : z ∈ segment ℝ τ.2.1 τ.2.2 := by
              rw [← convexHull_pair]
              exact convexHull_mono Set.inter_subset_left hz
            exact ⟨(τ.2.1, τ.2.2), hEdge, hSeg⟩
          · have hSetEq : ({τ.2.1, τ.2.2} : Set R3) ∩ annBdryCarrier K₁ = {τ.2.1} := by
              ext q; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              exact ⟨fun ⟨hq12, hqb⟩ => by rcases hq12 with rfl | rfl; rfl; exact absurd hqb h2,
                fun hq => by rw [hq]; exact ⟨Or.inl rfl, h1⟩⟩
            rw [hSetEq, convexHull_singleton] at hz
            exact hz ▸ h1
          · have hSetEq : ({τ.2.1, τ.2.2} : Set R3) ∩ annBdryCarrier K₁ = {τ.2.2} := by
              ext q; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              exact ⟨fun ⟨hq12, hqb⟩ => by rcases hq12 with rfl | rfl; exact absurd hqb h1; rfl,
                fun hq => by rw [hq]; exact ⟨Or.inr rfl, h2⟩⟩
            rw [hSetEq, convexHull_singleton] at hz
            exact hz ▸ h2
          · have hSetEq : ({τ.2.1, τ.2.2} : Set R3) ∩ annBdryCarrier K₁ = ∅ := by
              ext q; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_empty_iff_false, iff_false]
              rintro ⟨rfl | rfl, hqb⟩
              · exact h1 hqb
              · exact h2 hqb
            rw [hSetEq, convexHull_empty] at hz
            exact False.elim hz
    exact ⟨hApexNotBdry, hInterHull, hEdgeBdryIff⟩

  
  
  
  have hTriLen : K₁.length = 6 * K.length := by
    have hAux : ∀ L : List AnnTri3, (L.flatMap barySubdivTri).length = 6 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons t ts ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        have h6 : (barySubdivTri t).length = 6 := rfl
        rw [h6]; omega
    exact hAux K

  have hBdryLen : (annBdryEdges K₁).length = 2 * (annBdryEdges K).length := by
    rw [hBdryEdgesEq]
    have hAux : ∀ L : List (R3 × R3), (L.flatMap splitMidEdge).length = 2 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons e es ih =>
        have h2 : (splitMidEdge e).length = 2 := rfl
        rw [List.flatMap_cons, List.length_append, h2, ih, List.length_cons]
        omega
    exact hAux (annBdryEdges K)

  have hDirEdgesLen : (annDirEdges K).length = 3 * K.length := by
    have hAux : ∀ L : List AnnTri3, (annDirEdges L).length = 3 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons t ts ih =>
        dsimp only [annDirEdges] at ih ⊢
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        change 3 + 3 * ts.length = 3 * (ts.length + 1)
        omega
    exact hAux K

  have hDoubleVertLen :
      2 * (annSurfVerts K₁).length =
        2 * (annSurfVerts K).length + 5 * K.length + (annBdryEdges K).length := by
    let _ : DecidableEq R3 := Classical.decEq R3
    let _ : DecidableEq (R3 × R3) := Classical.decEq (R3 × R3)
    let _ : DecidableEq AnnTri3 := Classical.decEq AnnTri3
    let V₁_fs : Finset R3 := (annSurfVerts K₁).toFinset
    let V_old : Finset R3 := (annSurfVerts K).toFinset
    let D : Finset (R3 × R3) := (annDirEdges K).toFinset
    let μ : R3 × R3 → R3 := fun e => edgeMid e.1 e.2
    let V_mid : Finset R3 := D.image μ
    let V_cent : Finset R3 := K.toFinset.image triCentroid
    have hCardV1 : V₁_fs.card = (annSurfVerts K₁).length :=
      List.toFinset_card_of_nodup (hVertsNodup K₁)
    have hCardOld : V_old.card = (annSurfVerts K).length :=
      List.toFinset_card_of_nodup (hVertsNodup K)
    have hCardCent : V_cent.card = K.length := by
      dsimp only [V_cent]
      rw [Finset.card_image_of_injOn (fun t₁ ht₁ t₂ ht₂ hEq =>
        hCentInj (List.mem_toFinset.mp ht₁) (List.mem_toFinset.mp ht₂) hEq)]
      exact List.toFinset_card_of_nodup hOri.1
    have hCardD : D.card = 3 * K.length := by
      dsimp only [D]
      rw [List.toFinset_card_of_nodup hOri.2.1]
      exact hDirEdgesLen
    have hPartitionEq : V₁_fs = (V_old ∪ V_mid) ∪ V_cent := by
      ext x
      simp only [V₁_fs, V_old, V_mid, V_cent, D, μ,
        Finset.mem_union, Finset.mem_image, List.mem_toFinset, hMemVerts]
      constructor
      · rintro ⟨τ, hτK1, hx_τ⟩
        dsimp only [K₁, barySubdivSurf] at hτK1
        obtain ⟨⟨a, b, c⟩, htK, hτt⟩ := List.mem_flatMap.mp hτK1
        dsimp only [barySubdivTri] at hτt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτt
        rcases hτt with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rcases hMem3.mp hx_τ with hx_e | hx_e | hx_e <;> rw [hx_e])
        · exact Or.inr ⟨(a, b, c), htK, rfl⟩
        · exact Or.inl (Or.inl ⟨(a, b, c), htK, by simp [triVertSet]⟩)
        · exact Or.inl (Or.inr ⟨(a, b), (hMemDirEdges K _).mpr ⟨(a, b, c), htK, by simp [triEdges]⟩, rfl⟩)
        · exact Or.inr ⟨(a, b, c), htK, rfl⟩
        · exact Or.inl (Or.inr ⟨(a, b), (hMemDirEdges K _).mpr ⟨(a, b, c), htK, by simp [triEdges]⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨(a, b, c), htK, by simp [triVertSet]⟩)
        · exact Or.inr ⟨(a, b, c), htK, rfl⟩
        · exact Or.inl (Or.inl ⟨(a, b, c), htK, by simp [triVertSet]⟩)
        · exact Or.inl (Or.inr ⟨(b, c), (hMemDirEdges K _).mpr ⟨(a, b, c), htK, by simp [triEdges]⟩, rfl⟩)
        · exact Or.inr ⟨(a, b, c), htK, rfl⟩
        · exact Or.inl (Or.inr ⟨(b, c), (hMemDirEdges K _).mpr ⟨(a, b, c), htK, by simp [triEdges]⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨(a, b, c), htK, by simp [triVertSet]⟩)
        · exact Or.inr ⟨(a, b, c), htK, rfl⟩
        · exact Or.inl (Or.inl ⟨(a, b, c), htK, by simp [triVertSet]⟩)
        · exact Or.inl (Or.inr ⟨(c, a), (hMemDirEdges K _).mpr ⟨(a, b, c), htK, by simp [triEdges]⟩, rfl⟩)
        · exact Or.inr ⟨(a, b, c), htK, rfl⟩
        · exact Or.inl (Or.inr ⟨(c, a), (hMemDirEdges K _).mpr ⟨(a, b, c), htK, by simp [triEdges]⟩, rfl⟩)
        · exact Or.inl (Or.inl ⟨(a, b, c), htK, by simp [triVertSet]⟩)
      · rintro ((⟨⟨a, b, c⟩, htK, hx_t⟩ | ⟨e, heK, rfl⟩) | ⟨⟨a, b, c⟩, htK, rfl⟩)
        · rcases hMem3.mp hx_t with hx_e | hx_e | hx_e <;> rw [hx_e]
          · exact ⟨(triBary a b c, a, edgeMid a b),
              List.mem_flatMap.mpr ⟨(a, b, c), htK, by dsimp only [barySubdivTri, triBary, edgeMid]; simp⟩,
              by simp [triVertSet]⟩
          · exact ⟨(triBary a b c, b, edgeMid b c),
              List.mem_flatMap.mpr ⟨(a, b, c), htK, by dsimp only [barySubdivTri, triBary, edgeMid]; simp⟩,
              by simp [triVertSet]⟩
          · exact ⟨(triBary a b c, c, edgeMid c a),
              List.mem_flatMap.mpr ⟨(a, b, c), htK, by dsimp only [barySubdivTri, triBary, edgeMid]; simp⟩,
              by simp [triVertSet]⟩
        · obtain ⟨⟨a, b, c⟩, htK, het⟩ := (hMemDirEdges K e).mp heK
          dsimp only [triEdges] at het
          simp only [List.mem_cons, List.not_mem_nil, or_false] at het
          rcases het with he_eq | he_eq | he_eq <;> rw [he_eq]
          · exact ⟨(triBary a b c, a, edgeMid a b),
              List.mem_flatMap.mpr ⟨(a, b, c), htK, by dsimp only [barySubdivTri, triBary, edgeMid]; simp⟩,
              by simp [triVertSet]⟩
          · exact ⟨(triBary a b c, b, edgeMid b c),
              List.mem_flatMap.mpr ⟨(a, b, c), htK, by dsimp only [barySubdivTri, triBary, edgeMid]; simp⟩,
              by simp [triVertSet]⟩
          · exact ⟨(triBary a b c, c, edgeMid c a),
              List.mem_flatMap.mpr ⟨(a, b, c), htK, by dsimp only [barySubdivTri, triBary, edgeMid]; simp⟩,
              by simp [triVertSet]⟩
        · exact ⟨(triBary a b c, a, edgeMid a b),
            List.mem_flatMap.mpr ⟨(a, b, c), htK, by dsimp only [barySubdivTri, triBary, edgeMid]; simp⟩,
            by simp [triVertSet, triCentroid]⟩
    have hDisj_om : Disjoint V_old V_mid := by
      rw [Finset.disjoint_left]
      intro x hx_old hx_mid
      rw [List.mem_toFinset] at hx_old
      obtain ⟨e, heD, rfl⟩ := Finset.mem_image.mp hx_mid
      exact hD1 hx_old (List.mem_toFinset.mp heD) rfl
    have hDisj_oc : Disjoint V_old V_cent := by
      rw [Finset.disjoint_left]
      intro x hx_old hx_cent
      rw [List.mem_toFinset] at hx_old
      obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hx_cent
      exact hD2 (List.mem_toFinset.mp htF) hx_old rfl
    have hDisj_mc : Disjoint V_mid V_cent := by
      rw [Finset.disjoint_left]
      intro x hx_mid hx_cent
      obtain ⟨e, heD, rfl⟩ := Finset.mem_image.mp hx_mid
      obtain ⟨t, htF, hEq⟩ := Finset.mem_image.mp hx_cent
      exact hD3 (List.mem_toFinset.mp htF) (List.mem_toFinset.mp heD) hEq
    have hCardSum : (annSurfVerts K₁).length = V_old.card + V_mid.card + V_cent.card := by
      rw [← hCardV1, hPartitionEq,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDisj_oc, hDisj_mc⟩),
        Finset.card_union_of_disjoint hDisj_om]
    
    let w : R3 × R3 → ℕ := fun e => if (e.2, e.1) ∈ D then 1 else 2
    have hFib := Finset.sum_fiberwise_of_maps_to
      (s := D) (t := V_mid) (g := μ) (fun e he => Finset.mem_image_of_mem μ he) w
    have hEachFiber : ∀ m ∈ V_mid, (∑ e ∈ D with μ e = m, w e) = 2 := by
      intro m hm
      obtain ⟨e₀, he₀D, rfl⟩ := Finset.mem_image.mp hm
      have he₀K : e₀ ∈ annDirEdges K := List.mem_toFinset.mp he₀D
      obtain ⟨_, _, _, _, _, he₀_ne⟩ := hDirEdgeEndpoints he₀K
      have hNeRev : e₀ ≠ (e₀.2, e₀.1) := fun h => he₀_ne (Prod.mk.inj h).1
      have hFibIff : ∀ e ∈ D, μ e = μ e₀ ↔ e = e₀ ∨ e = (e₀.2, e₀.1) := by
        intro e heD
        constructor
        · intro hμ
          exact hMidPairRigidity (List.mem_toFinset.mp heD) he₀K hμ
        · rintro (rfl | rfl)
          · rfl
          · exact hEdgeMidSymm e₀.2 e₀.1
      by_cases hRev : (e₀.2, e₀.1) ∈ D
      · have hFilterPair : D.filter (fun e => μ e = μ e₀) = {e₀, (e₀.2, e₀.1)} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨heD, hμ⟩ => (hFibIff e heD).mp hμ,
            fun hOr => by
              rcases hOr with rfl | rfl
              · exact ⟨he₀D, rfl⟩
              · exact ⟨hRev, hEdgeMidSymm e₀.2 e₀.1⟩⟩
        rw [hFilterPair, Finset.sum_pair hNeRev]
        simp only [w, hRev, he₀D, ↓reduceIte]
      · have hFilterSingle : D.filter (fun e => μ e = μ e₀) = {e₀} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨heD, hμ⟩ => by
              rcases (hFibIff e heD).mp hμ with rfl | rfl
              · rfl
              · exact absurd heD hRev,
            fun hEq => by rw [hEq]; exact ⟨he₀D, rfl⟩⟩
        rw [hFilterSingle, Finset.sum_singleton]
        simp only [w, hRev, ↓reduceIte]
    have hLhsVal : (∑ m ∈ V_mid, ∑ e ∈ D with μ e = m, w e) = 2 * V_mid.card := by
      rw [Finset.sum_congr rfl hEachFiber, Finset.sum_const, smul_eq_mul, mul_comm]
    let D_int : Finset (R3 × R3) := D.filter (fun e => (e.2, e.1) ∈ D)
    let D_bdry : Finset (R3 × R3) := D.filter (fun e => (e.2, e.1) ∉ D)
    have hSplitSum : (∑ e ∈ D_int, w e) + (∑ e ∈ D_bdry, w e) = ∑ e ∈ D, w e :=
      Finset.sum_filter_add_sum_filter_not D (fun e => (e.2, e.1) ∈ D) w
    have hSplitCard : D_int.card + D_bdry.card = D.card :=
      Finset.card_filter_add_card_filter_not (s := D) (fun e => (e.2, e.1) ∈ D)
    have hSumInt : (∑ e ∈ D_int, w e) = D_int.card := by
      have h1 : ∀ e ∈ D_int, w e = 1 := fun e he => by
        have hIn := (Finset.mem_filter.mp he).2
        simp only [w, hIn, ↓reduceIte]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hSumBdry : (∑ e ∈ D_bdry, w e) = 2 * D_bdry.card := by
      have h2 : ∀ e ∈ D_bdry, w e = 2 := fun e he => by
        have hNotIn := (Finset.mem_filter.mp he).2
        simp only [w, hNotIn, ↓reduceIte]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hDBdryEq : D_bdry = (annBdryEdges K).toFinset := by
      ext e
      simp only [D_bdry, D, annBdryEdges, Finset.mem_filter, List.mem_toFinset,
        List.mem_filter, decide_eq_true_eq]
    have hCardDBdry : D_bdry.card = (annBdryEdges K).length := by
      rw [hDBdryEq]
      exact List.toFinset_card_of_nodup (hOri.2.1.filter _)
    rw [hLhsVal, ← hSplitSum, hSumInt, hSumBdry] at hFib
    omega

  have hChiEq : annNegTwoChi K₁ = annNegTwoChi K := by
    dsimp only [annNegTwoChi]
    omega

  exact ⟨hBdrySep, hCarEq, hBdryCarEq, hChiEq, hSubseg⟩


theorem slit_square_seam_pair_gluing (h_tilde h_tilde_inv : R3 → R3) (p : ℝ × ℝ) (σ s_seam r_seam : ℝ)
    (B_in B_out : Set R3) (L_in L_out : List AnnTri3)
    (hCont_ht : Continuous h_tilde)
    (hLeft_ht : ∀ x : R3, h_tilde_inv (h_tilde x) = x)
    (hσ : σ = 1 ∨ σ = -1)
    (hr_seam : 0 < r_seam)
    (hCl_in : IsClosed B_in)
    (hCl_out : IsClosed B_out)
    (hDisj_in : Disjoint (h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_seam}) B_in)
    (hDisj_out : Disjoint (h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_seam}) B_out)
    (hSep_in : IsBdrySeparatedSurf L_in)
    (hConn_in : IsPreconnected (annSurfCarrier L_in))
    (hBdry_in : annBdryCarrier L_in =
      (h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_seam}) ∪ B_in)
    (hSep_out : IsBdrySeparatedSurf L_out)
    (hConn_out : IsPreconnected (annSurfCarrier L_out))
    (hBdry_out : annBdryCarrier L_out =
      (h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_seam}) ∪ B_out)
    (hSub_in : annSurfCarrier L_in ⊆ h_tilde '' {x : R3 | σ * x 0 ≤ σ * s_seam})
    (hSeam_in : ∀ z ∈ annSurfCarrier L_in,
      h_tilde_inv z 0 = s_seam ↔
        z ∈ h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_seam})
    (hSub_out : annSurfCarrier L_out ⊆ h_tilde '' {x : R3 | σ * s_seam ≤ σ * x 0})
    (hSeam_out : ∀ z ∈ annSurfCarrier L_out,
      h_tilde_inv z 0 = s_seam ↔
        z ∈ h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_seam})
    (hAff_in : ∀ e ∈ annBdryEdges L_in,
      e.1 ∈ h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_seam} →
      HasSquareEdgeAffSide h_tilde_inv p r_seam e)
    (hAff_out : ∀ e ∈ annBdryEdges L_out,
      e.1 ∈ h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_seam} →
      HasSquareEdgeAffSide h_tilde_inv p r_seam e) :
    let S_seam : Set R3 :=
      h_tilde '' {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_seam}
    ∃ (V_seam : List R3) (L_out' : List AnnTri3),
      let L_in' := slitFanSeamSurf S_seam V_seam L_in
      (∀ v ∈ V_seam, v ∈ S_seam) ∧
      IsBdrySeparatedSurf L_in' ∧
      annSurfCarrier L_in' = annSurfCarrier L_in ∧
      annBdryCarrier L_in' = S_seam ∪ B_in ∧
      annNegTwoChi L_in' = annNegTwoChi L_in ∧
      (∀ e' ∈ annBdryEdges L_in', e'.1 ∈ B_in → e' ∈ annBdryEdges L_in) ∧
      IsBdrySeparatedSurf L_out' ∧
      IsPreconnected (annSurfCarrier L_out') ∧
      annSurfCarrier L_out' = annSurfCarrier L_out ∧
      annBdryCarrier L_out' = S_seam ∪ B_out ∧
      annNegTwoChi L_out' = annNegTwoChi L_out ∧
      IsBdrySeparatedSurf (L_in' ++ L_out') ∧
      IsPreconnected (annSurfCarrier (L_in' ++ L_out')) ∧
      annSurfCarrier (L_in' ++ L_out') = annSurfCarrier L_in ∪ annSurfCarrier L_out ∧
      annBdryCarrier (L_in' ++ L_out') = B_in ∪ B_out ∧
      annNegTwoChi (L_in' ++ L_out') = annNegTwoChi L_in + annNegTwoChi L_out ∧
      (∀ e' ∈ annBdryEdges (L_in' ++ L_out'),
        (e' ∈ annBdryEdges L_in ∧ e'.1 ∈ B_in) ∨
        ((e' ∈ annBdryEdges L_out ∨ (e'.2, e'.1) ∈ annBdryEdges L_out) ∧ e'.1 ∈ B_out)) ∧
      (∀ (L_sub : List AnnTri3) (B_sub : Set R3),
        IsClosed B_sub →
        Disjoint S_seam B_sub →
        IsBdrySeparatedSurf L_sub →
        annBdryCarrier L_sub = S_seam ∪ B_sub →
        (∀ v ∈ annSurfVerts L_sub, v ∈ S_seam → v ∈ annSurfVerts L_in) →
        (∀ e ∈ annBdryEdges L_sub, e.1 ∈ S_seam → HasSquareEdgeAffSide h_tilde_inv p r_seam e) →
        let L_sub' := slitFanSeamSurf S_seam V_seam L_sub
        IsBdrySeparatedSurf L_sub' ∧
        annSurfCarrier L_sub' = annSurfCarrier L_sub ∧
        annBdryCarrier L_sub' = S_seam ∪ B_sub ∧
        annNegTwoChi L_sub' = annNegTwoChi L_sub) :=
by
  classical
  
  let Q_seam : Set R3 := {x : R3 | x 0 = s_seam ∧ max (|x 1 - p.1|) (|x 2 - p.2|) = r_seam}
  let S_seam : Set R3 := h_tilde '' Q_seam
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M)) (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hBM
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hClosed_S : IsClosed S_seam := by
    have hCont_mp : Continuous (fun x : R3 => max (|x 1 - p.1|) (|x 2 - p.2|)) :=
      ((hCont_coord 1).sub continuous_const).abs.max (((hCont_coord 2).sub continuous_const).abs)
    have hCl_dom : IsClosed Q_seam :=
      (isClosed_eq (hCont_coord 0) continuous_const).inter (isClosed_eq hCont_mp continuous_const)
    let B_sr : ℝ := |s_seam| + |p.1| + |p.2| + |r_seam|
    have hComp_dom : IsCompact Q_seam := by
      refine IsCompact.of_isClosed_subset (hCompactCube B_sr) hCl_dom ?_
      intro x ⟨hx0, hxm⟩ i
      have hr_le : r_seam ≤ |r_seam| := le_abs_self r_seam
      have h1 : |x 1 - p.1| ≤ |r_seam| := le_trans (by rw [← hxm]; exact le_max_left _ _) hr_le
      have h2 : |x 2 - p.2| ≤ |r_seam| := le_trans (by rw [← hxm]; exact le_max_right _ _) hr_le
      have htri1 : |x 1| ≤ |x 1 - p.1| + |p.1| := by
        calc |x 1| = |(x 1 - p.1) + p.1| := by ring_nf
          _ ≤ |x 1 - p.1| + |p.1| := abs_add_le _ _
      have htri2 : |x 2| ≤ |x 2 - p.2| + |p.2| := by
        calc |x 2| = |(x 2 - p.2) + p.2| := by ring_nf
          _ ≤ |x 2 - p.2| + |p.2| := abs_add_le _ _
      fin_cases i
      · change |x 0| ≤ B_sr
        rw [hx0]; dsimp [B_sr]; linarith [abs_nonneg p.1, abs_nonneg p.2, abs_nonneg r_seam]
      · change |x 1| ≤ B_sr
        dsimp [B_sr]; linarith [abs_nonneg s_seam, abs_nonneg p.2]
      · change |x 2| ≤ B_sr
        dsimp [B_sr]; linarith [abs_nonneg s_seam, abs_nonneg p.1]
    exact (hComp_dom.image hCont_ht).isClosed

  have hSegLeftOfDisjClosed : ∀ {A B : Set R3} {u w z₀ : R3},
      IsClosed A → IsClosed B → Disjoint A B →
      segment ℝ u w ⊆ A ∪ B →
      z₀ ∈ segment ℝ u w → z₀ ∈ A →
      segment ℝ u w ⊆ A := by
    intro A B u w z₀ hClA hClB hDisj hSub hz₀_seg hz₀_A y hy_seg
    by_contra hy_notA
    have hPre : IsPreconnected (segment ℝ u w) := (convex_segment u w).isPreconnected
    have hSubUV : segment ℝ u w ⊆ Bᶜ ∪ Aᶜ := by
      intro q _
      by_cases hqA : q ∈ A
      · exact Or.inl (Set.disjoint_left.mp hDisj hqA)
      · exact Or.inr hqA
    have hInterU : (segment ℝ u w ∩ Bᶜ).Nonempty :=
      ⟨z₀, hz₀_seg, Set.disjoint_left.mp hDisj hz₀_A⟩
    have hInterV : (segment ℝ u w ∩ Aᶜ).Nonempty := ⟨y, hy_seg, hy_notA⟩
    obtain ⟨q, hq_seg, hq_notB, hq_notA⟩ :=
      hPre Bᶜ Aᶜ hClB.isOpen_compl hClA.isOpen_compl hSubUV hInterU hInterV
    rcases hSub hq_seg with hqA | hqB
    · exact hq_notA hqA
    · exact hq_notB hqB

  have hAffSubseg : ∀ {e e' : R3 × R3} {α₁ α₂ : ℝ},
      HasSquareEdgeAffSide h_tilde_inv p r_seam e →
      α₁ ∈ Set.Icc (0 : ℝ) 1 → α₂ ∈ Set.Icc (0 : ℝ) 1 →
      e'.1 = (1 - α₁) • e.1 + α₁ • e.2 →
      e'.2 = (1 - α₂) • e.1 + α₂ • e.2 →
      segment ℝ e'.1 e'.2 ⊆ segment ℝ e.1 e.2 →
      HasSquareEdgeAffSide h_tilde_inv p r_seam e' := by
    intro e e' α₁ α₂ ⟨hAff, hSide⟩ hα₁ hα₂ he1 he2 hSeg
    refine ⟨?_, ?_⟩
    · intro β hβ
      let γ : ℝ := (1 - β) * α₁ + β * α₂
      have hγ : γ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · exact add_nonneg (mul_nonneg (by linarith [hβ.2]) hα₁.1) (mul_nonneg hβ.1 hα₂.1)
        · calc (1 - β) * α₁ + β * α₂
              ≤ (1 - β) * 1 + β * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left hα₁.2 (by linarith [hβ.2]))
                  (mul_le_mul_of_nonneg_left hα₂.2 hβ.1)
            _ = 1 := by ring
      have hComb1 : (1 - β) • e'.1 + β • e'.2 = (1 - γ) • e.1 + γ • e.2 := by
        rw [he1, he2]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, γ]
        ring
      rw [hComb1, hAff γ hγ, he1, hAff α₁ hα₁, he2, hAff α₂ hα₂]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, γ]
      ring
    · rcases hSide with hE | hW | hN | hS
      · exact Or.inl (fun z hz => hE z (hSeg hz))
      · exact Or.inr (Or.inl (fun z hz => hW z (hSeg hz)))
      · exact Or.inr (Or.inr (Or.inl (fun z hz => hN z (hSeg hz))))
      · exact Or.inr (Or.inr (Or.inr (fun z hz => hS z (hSeg hz))))

  have hCorner_in_S : ∀ j : Fin 4, h_tilde (sleeveCornerRing p s_seam r_seam j) ∈ S_seam := by
    intro j
    refine ⟨sleeveCornerRing p s_seam r_seam j, ?_, rfl⟩
    fin_cases j <;>
    · simp only [Q_seam, Set.mem_ofPred_eq, sleeveCornerRing, BraidClosure.mkR3]
      refine ⟨by simp, ?_⟩
      simp [abs_of_pos hr_seam]

  let V_corners : List R3 :=
    (List.finRange 4).map (fun j => h_tilde (sleeveCornerRing p s_seam r_seam j))
  let V_seam_raw : List R3 :=
    V_corners ++
    ((annSurfVerts L_in ++ annSurfVerts L_out).filter fun v =>
      @decide (v ∈ S_seam) (Classical.propDecidable _))
  let V_seam : List R3 := V_seam_raw.dedup
  have hNodup_V : V_seam.Nodup := List.nodup_dedup V_seam_raw
  have hSub_V : ∀ v ∈ V_seam, v ∈ S_seam := by
    intro v hv
    rcases List.mem_append.mp (List.mem_dedup.mp hv) with hvc | hvf
    · rcases List.mem_map.mp hvc with ⟨j, _, rfl⟩
      exact hCorner_in_S j
    · exact of_decide_eq_true (List.mem_filter.mp hvf).2
  have hCorners_V : ∀ j : Fin 4, h_tilde (sleeveCornerRing p s_seam r_seam j) ∈ V_seam := by
    intro j
    exact List.mem_dedup.mpr
      (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
  have hIn_in_V : ∀ v ∈ annSurfVerts L_in, v ∈ S_seam → v ∈ V_seam := by
    intro v hv hS
    refine List.mem_dedup.mpr (List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩))
    · exact List.mem_append_left _ hv
    · exact decide_eq_true hS
  have hOut_in_V : ∀ v ∈ annSurfVerts L_out, v ∈ S_seam → v ∈ V_seam := by
    intro v hv hS
    refine List.mem_dedup.mpr (List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩))
    · exact List.mem_append_right _ hv
    · exact decide_eq_true hS

  
  have hSurfVerts_nodup : ∀ K : List AnnTri3, (annSurfVerts K).Nodup := by
    intro K
    dsimp only [annSurfVerts]
    exact @List.nodup_dedup R3 (Classical.decEq R3) _
  have hTriVerts_in_surfVerts : ∀ (K : List AnnTri3) (t : AnnTri3), t ∈ K →
      t.1 ∈ annSurfVerts K ∧ t.2.1 ∈ annSurfVerts K ∧ t.2.2 ∈ annSurfVerts K := by
    intro K t ht
    simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr (Or.inl rfl)⟩, ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
  have hSurfVerts_sub_carrier : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K → v ∈ annSurfCarrier K := by
    intro K v hv
    simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with ⟨t, ht, hv_t⟩
    refine ⟨t, ht, subset_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3) ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact hv_t
  have hDirEdge_verts : ∀ (K : List AnnTri3) (e : R3 × R3),
      e ∈ annDirEdges K → e.1 ∈ annSurfVerts K ∧ e.2 ∈ annSurfVerts K := by
    intro K e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, he_t⟩
    have ⟨h1, h2, h3⟩ := hTriVerts_in_surfVerts K t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
    rcases he_t with rfl | rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h3⟩
    · exact ⟨h3, h1⟩
  have hTriVerts_dist : ∀ t : AnnTri3,
      ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
    intro t hNC
    refine ⟨?_, ?_, ?_⟩
    · intro hEq
      apply hNC
      refine (collinear_pair ℝ t.1 t.2.2).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl hEq.symm
      · exact Or.inr rfl
    · intro hEq
      apply hNC
      refine (collinear_pair ℝ t.1 t.2.1).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr hEq.symm
    · intro hEq
      apply hNC
      refine (collinear_pair ℝ t.1 t.2.1).subset ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl hEq.symm

  
  let adjFan : R3 → List R3 → List AnnTri3 := fun g P =>
    (P.zip (P.drop 1)).map (fun e => (g, e.1, e.2))
  have hFinRangeEqAdjFan : ∀ (g : R3) (P : List R3),
      ((List.finRange (P.length - 1)).map fun k =>
        (g,
         P[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
         P[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))) = adjFan g P := by
    intro g P
    induction P with
    | nil => rfl
    | cons a tail ih =>
      cases tail with
      | nil => rfl
      | cons b rest =>
        change ((List.finRange (rest.length + 1)).map fun k =>
          (g,
           (a :: b :: rest)[k.val]'(Nat.lt_succ_of_lt k.isLt),
           (a :: b :: rest)[k.val + 1]'(Nat.succ_lt_succ k.isLt))) =
          adjFan g (a :: b :: rest)
        rw [List.finRange_succ, List.map_cons, List.map_map]
        change (g, a, b) ::
          List.map
            (fun k : Fin ((b :: rest).length - 1) =>
              (g,
               (b :: rest)[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
               (b :: rest)[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
            (List.finRange ((b :: rest).length - 1)) =
          (g, a, b) :: adjFan g (b :: rest)
        rw [ih]

  have hFoldFlatMap : ∀ (S : Set R3) (qs : List R3) (xs : List AnnTri3)
      (f : AnnTri3 → List AnnTri3),
      qs.foldl (fun acc q => sgInsertSeamPt S q acc) (xs.flatMap f) =
        xs.flatMap (fun τ => qs.foldl (fun ts q => sgInsertSeamPt S q ts) (f τ)) := by
    intro S qs xs
    induction qs with
    | nil => intro f; rfl
    | cons q qs ih =>
      intro f
      simp only [List.foldl_cons]
      have hAssoc : sgInsertSeamPt S q (xs.flatMap f) =
          xs.flatMap (fun τ => sgInsertSeamPt S q (f τ)) := by
        unfold sgInsertSeamPt
        exact List.flatMap_assoc
      rw [hAssoc]
      exact ih (fun τ => sgInsertSeamPt S q (f τ))

  have hFlatMapPure : ∀ (xs : List AnnTri3), xs.flatMap (fun τ => [τ]) = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons, List.singleton_append, ih]

  have hSlitTriEqSg : ∀ (S : Set R3) (Vs : List R3) (g u w : R3),
      Vs.Nodup → (∀ v ∈ Vs, v ∈ S) →
      ((u ∈ S ∧ w ∈ S) → u ≠ w ∧ u ∈ Vs ∧ w ∈ Vs) →
      slitFanTri S Vs (g, u, w) = sgFanSeamByPts S Vs [(g, u, w)] := by
    intro S Vs g u w hNodup_Vs hSub_Vs hOnSeam
    by_cases hUW : u ∈ S ∧ w ∈ S
    · obtain ⟨huw_ne, hu_Vs, hw_Vs⟩ := hOnSeam hUW
      obtain ⟨hu_S, hw_S⟩ := hUW
      let f_uw : R3 → ℝ := fun x => inner ℝ (x - u) (w - u)
      let D : ℝ := inner ℝ (w - u) (w - u)
      have hD_pos : 0 < D := real_inner_self_pos.mpr (sub_ne_zero.mpr (Ne.symm huw_ne))
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      have hSegParam : ∀ x ∈ segment ℝ u w,
          x = (1 - f_uw x / D) • u + (f_uw x / D) • w ∧ 0 ≤ f_uw x ∧ f_uw x ≤ D := by
        intro x hx
        rw [segment_eq_image ℝ u w] at hx
        rcases hx with ⟨α, ⟨hα0, hα1⟩, rfl⟩
        have hSub : ((1 - α) • u + α • w) - u = α • (w - u) := by
          ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hf_eq : f_uw ((1 - α) • u + α • w) = α * D := by
          dsimp only [f_uw, D]
          rw [hSub, real_inner_smul_left]
        rw [hf_eq, mul_div_cancel_right₀ α hD_ne]
        exact ⟨rfl, mul_nonneg hα0 (le_of_lt hD_pos), by nlinarith⟩
      have hf_inj : ∀ x ∈ segment ℝ u w, ∀ y ∈ segment ℝ u w, f_uw x = f_uw y → x = y := by
        intro x hx y hy hEq
        rw [(hSegParam x hx).1, (hSegParam y hy).1, hEq]
      have hf_u : f_uw u = 0 := by simp [f_uw]
      have hf_w : f_uw w = D := rfl
      have hOpenSegIff : ∀ a ∈ segment ℝ u w, ∀ b ∈ segment ℝ u w, f_uw a < f_uw b →
          ∀ q : R3, q ∈ openSegment ℝ a b ↔
            (q ∈ segment ℝ u w ∧ f_uw a < f_uw q ∧ f_uw q < f_uw b) := by
        intro a ha b hb hab q
        constructor
        · intro hq_open
          have hq_seg : q ∈ segment ℝ u w :=
            ((convex_segment u w).segment_subset ha hb) (openSegment_subset_segment ℝ a b hq_open)
          rw [openSegment_eq_image ℝ a b] at hq_open
          rcases hq_open with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          have hSub : ((1 - t) • a + t • b) - u = (1 - t) • (a - u) + t • (b - u) := by
            ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hf_comb : f_uw ((1 - t) • a + t • b) = (1 - t) * f_uw a + t * f_uw b := by
            dsimp only [f_uw]
            rw [hSub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          refine ⟨hq_seg, ?_, ?_⟩ <;> (rw [hf_comb]; nlinarith)
        · rintro ⟨hq_seg, hlt1, hlt2⟩
          rw [openSegment_eq_image ℝ a b]
          let α_a : ℝ := f_uw a / D
          let α_b : ℝ := f_uw b / D
          let α_q : ℝ := f_uw q / D
          have hα_lt1 : α_a < α_q := div_lt_div_of_pos_right hlt1 hD_pos
          have hα_lt2 : α_q < α_b := div_lt_div_of_pos_right hlt2 hD_pos
          let t : ℝ := (α_q - α_a) / (α_b - α_a)
          have ht0 : 0 < t := div_pos (by linarith) (by linarith)
          have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have ht_eq : (1 - t) * α_a + t * α_b = α_q := by
            dsimp only [t]
            have hne : α_b - α_a ≠ 0 := by linarith
            field_simp
            ring
          refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
          rw [(hSegParam a ha).1, (hSegParam b hb).1]
          conv_rhs => rw [(hSegParam q hq_seg).1]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc (1 - t) * ((1 - α_a) * u i + α_a * w i) + t * ((1 - α_b) * u i + α_b * w i)
              = (1 - ((1 - t) * α_a + t * α_b)) * u i +
                  ((1 - t) * α_a + t * α_b) * w i := by ring
            _ = (1 - α_q) * u i + α_q * w i := by rw [ht_eq]

      have hNoHit : ∀ (P : List R3) (q : R3),
          (∀ x ∈ P, x ∈ S ∧ x ∈ segment ℝ u w) →
          List.Pairwise (fun x y => f_uw x < f_uw y) P →
          (q ∉ segment ℝ u w ∨ ∀ x ∈ P, f_uw q ≤ f_uw x) →
          sgInsertSeamPt S q (adjFan g P) = adjFan g P := by
        intro P q
        induction P with
        | nil => intros; rfl
        | cons a tail ih =>
          cases tail with
          | nil => intros; rfl
          | cons b rest =>
            intro hMemP hPairP hOut
            have ha : a ∈ S ∧ a ∈ segment ℝ u w := hMemP a List.mem_cons_self
            have hb : b ∈ S ∧ b ∈ segment ℝ u w :=
              hMemP b (List.mem_cons_of_mem a List.mem_cons_self)
            rw [List.pairwise_cons] at hPairP
            have hab : f_uw a < f_uw b := hPairP.1 b List.mem_cons_self
            have hNotOpen : ¬ (a ∈ S ∧ b ∈ S ∧ q ∈ openSegment ℝ a b) := by
              rintro ⟨_, _, hq_open⟩
              obtain ⟨hq_seg, hqa, _⟩ := (hOpenSegIff a ha.2 b hb.2 hab q).mp hq_open
              rcases hOut with hnot | hle_all
              · exact hnot hq_seg
              · linarith [hle_all a List.mem_cons_self]
            have hDecF : @decide (a ∈ S ∧ b ∈ S ∧ q ∈ openSegment ℝ a b)
                (Classical.propDecidable _) = false :=
              @decide_eq_false _ (Classical.propDecidable _) hNotOpen
            have hTailMem : ∀ x ∈ b :: rest, x ∈ S ∧ x ∈ segment ℝ u w :=
              fun x hx => hMemP x (List.mem_cons_of_mem a hx)
            have hTailOut : q ∉ segment ℝ u w ∨ ∀ x ∈ b :: rest, f_uw q ≤ f_uw x := by
              rcases hOut with hnot | hle_all
              · exact Or.inl hnot
              · exact Or.inr (fun x hx => hle_all x (List.mem_cons_of_mem a hx))
            have hRec := ih hTailMem hPairP.2 hTailOut
            change sgInsertSeamPt S q ((g, a, b) :: adjFan g (b :: rest)) =
              (g, a, b) :: adjFan g (b :: rest)
            unfold sgInsertSeamPt at hRec ⊢
            simp only [List.flatMap_cons, hDecF]
            exact congrArg ((g, a, b) :: ·) hRec

      have hInsInSeg : ∀ (P : List R3) (q : R3),
          q ∈ S → q ∈ segment ℝ u w →
          2 ≤ P.length →
          P.getLast? = some w →
          (∀ x ∈ P, x ∈ S ∧ x ∈ segment ℝ u w) →
          List.Pairwise (fun x y => f_uw x < f_uw y) P →
          (∀ a, P.head? = some a → f_uw a ≤ f_uw q) →
          ∃ P' : List R3,
            sgInsertSeamPt S q (adjFan g P) = adjFan g P' ∧
            2 ≤ P'.length ∧
            P'.head? = P.head? ∧
            P'.getLast? = some w ∧
            (∀ x : R3, x ∈ P' ↔ x = q ∨ x ∈ P) ∧
            (∀ x ∈ P', x ∈ S ∧ x ∈ segment ℝ u w) ∧
            List.Pairwise (fun x y => f_uw x < f_uw y) P' := by
        intro P q hq_S hq_seg
        induction P with
        | nil => intro h2; simp at h2
        | cons a tail ih =>
          cases tail with
          | nil => intro h2; simp at h2
          | cons b rest =>
            intro _ hLast hMemP hPairP hHeadLe
            have ha : a ∈ S ∧ a ∈ segment ℝ u w := hMemP a List.mem_cons_self
            have hb : b ∈ S ∧ b ∈ segment ℝ u w :=
              hMemP b (List.mem_cons_of_mem a List.mem_cons_self)
            have ha_le_q : f_uw a ≤ f_uw q := hHeadLe a rfl
            have hPair_cons := List.pairwise_cons.mp hPairP
            have hab : f_uw a < f_uw b := hPair_cons.1 b List.mem_cons_self
            rcases eq_or_lt_of_le ha_le_q with hEq_aq | hLt_aq
            · have hqa_eq : q = a := hf_inj q hq_seg a ha.2 hEq_aq.symm
              have hAllGe : ∀ x ∈ a :: b :: rest, f_uw q ≤ f_uw x := by
                intro x hx
                rw [List.mem_cons] at hx
                rcases hx with rfl | hx_tail
                · linarith
                · rw [← hEq_aq]
                  exact le_of_lt (hPair_cons.1 x hx_tail)
              refine ⟨a :: b :: rest, hNoHit (a :: b :: rest) q hMemP hPairP (Or.inr hAllGe),
                by simp, rfl, hLast, ?_, hMemP, hPairP⟩
              intro x
              constructor
              · intro hx; exact Or.inr hx
              · rintro (rfl | hx)
                · rw [hqa_eq]; exact List.mem_cons_self
                · exact hx
            · rcases lt_or_ge (f_uw q) (f_uw b) with hLt_qb | hGe_qb
              · have hq_open : q ∈ openSegment ℝ a b :=
                  (hOpenSegIff a ha.2 b hb.2 hab q).mpr ⟨hq_seg, hLt_aq, hLt_qb⟩
                have hDecT : @decide (a ∈ S ∧ b ∈ S ∧ q ∈ openSegment ℝ a b)
                    (Classical.propDecidable _) = true :=
                  @decide_eq_true _ (Classical.propDecidable _) ⟨ha.1, hb.1, hq_open⟩
                have hTailMem : ∀ x ∈ b :: rest, x ∈ S ∧ x ∈ segment ℝ u w :=
                  fun x hx => hMemP x (List.mem_cons_of_mem a hx)
                have hPair_tail := List.pairwise_cons.mp hPair_cons.2
                have hTailGe : ∀ x ∈ b :: rest, f_uw q ≤ f_uw x := by
                  intro x hx
                  rw [List.mem_cons] at hx
                  rcases hx with rfl | hx_r
                  · exact le_of_lt hLt_qb
                  · exact le_of_lt (lt_trans hLt_qb (hPair_tail.1 x hx_r))
                have hTailNoHit := hNoHit (b :: rest) q hTailMem hPair_cons.2 (Or.inr hTailGe)
                have hStepEq : sgInsertSeamPt S q (adjFan g (a :: b :: rest)) =
                    adjFan g (a :: q :: b :: rest) := by
                  change sgInsertSeamPt S q ((g, a, b) :: adjFan g (b :: rest)) =
                    (g, a, q) :: (g, q, b) :: adjFan g (b :: rest)
                  unfold sgInsertSeamPt at hTailNoHit ⊢
                  simp only [List.flatMap_cons, hDecT, ↓reduceIte]
                  exact congrArg (fun l => (g, a, q) :: (g, q, b) :: l) hTailNoHit
                refine ⟨a :: q :: b :: rest, hStepEq, by simp, rfl, hLast, ?_, ?_, ?_⟩
                · intro x; simp [or_left_comm]
                · intro x hx
                  rw [List.mem_cons] at hx
                  rcases hx with rfl | hx1
                  · exact ha
                  · rw [List.mem_cons] at hx1
                    rcases hx1 with rfl | hx_t
                    · exact ⟨hq_S, hq_seg⟩
                    · exact hTailMem x hx_t
                · rw [List.pairwise_cons, List.pairwise_cons]
                  refine ⟨?_, ?_, hPair_cons.2⟩
                  · intro y hy
                    rw [List.mem_cons] at hy
                    rcases hy with rfl | hy_t
                    · exact hLt_aq
                    · exact hPair_cons.1 y hy_t
                  · intro y hy
                    rw [List.mem_cons] at hy
                    rcases hy with rfl | hy_r
                    · exact hLt_qb
                    · exact lt_trans hLt_qb (hPair_tail.1 y hy_r)
              · cases rest with
                | nil =>
                  have hbw : b = w := by
                    simpa using hLast
                  have hq_le_D : f_uw q ≤ D := (hSegParam q hq_seg).2.2
                  have hf_qb : f_uw q = f_uw b := by
                    rw [hbw, hf_w] at hGe_qb ⊢
                    linarith
                  have hqb_eq : q = b := hf_inj q hq_seg b hb.2 hf_qb
                  have hNotOpen : ¬ (a ∈ S ∧ b ∈ S ∧ q ∈ openSegment ℝ a b) := by
                    rintro ⟨_, _, hq_open⟩
                    obtain ⟨_, _, hlt2⟩ := (hOpenSegIff a ha.2 b hb.2 hab q).mp hq_open
                    linarith
                  have hDecF : @decide (a ∈ S ∧ b ∈ S ∧ q ∈ openSegment ℝ a b)
                      (Classical.propDecidable _) = false :=
                    @decide_eq_false _ (Classical.propDecidable _) hNotOpen
                  have hStepEq : sgInsertSeamPt S q (adjFan g [a, b]) = adjFan g [a, b] := by
                    change sgInsertSeamPt S q [(g, a, b)] = [(g, a, b)]
                    unfold sgInsertSeamPt
                    simp only [List.flatMap_cons, List.flatMap_nil]
                    rw [hDecF]
                    rfl
                  refine ⟨[a, b], hStepEq, by simp, rfl, hLast, ?_, hMemP, hPairP⟩
                  intro x
                  constructor
                  · intro hx; exact Or.inr hx
                  · rintro (rfl | hx)
                    · rw [hqb_eq]; exact List.mem_cons_of_mem a List.mem_cons_self
                    · exact hx
                | cons c rest' =>
                  have hTailMem : ∀ x ∈ b :: c :: rest', x ∈ S ∧ x ∈ segment ℝ u w :=
                    fun x hx => hMemP x (List.mem_cons_of_mem a hx)
                  have hLastTail : (b :: c :: rest').getLast? = some w := hLast
                  have hHeadTail : ∀ x, (b :: c :: rest').head? = some x → f_uw x ≤ f_uw q := by
                    intro x hx; simp at hx; rw [← hx]; exact hGe_qb
                  obtain ⟨P_tail, hEq_tail, hLen_tail, hHead_Pt, hLast_Pt, hMem_Pt, hIn_Pt, hPair_Pt⟩ :=
                    ih (by simp) hLastTail hTailMem hPair_cons.2 hHeadTail
                  cases P_tail with
                  | nil => simp at hLen_tail
                  | cons b' tail' =>
                    have hb'_eq : b' = b := by simpa using hHead_Pt
                    rw [hb'_eq] at hEq_tail hLast_Pt hMem_Pt hIn_Pt hPair_Pt
                    have hNotOpen : ¬ (a ∈ S ∧ b ∈ S ∧ q ∈ openSegment ℝ a b) := by
                      rintro ⟨_, _, hq_open⟩
                      obtain ⟨_, _, hlt2⟩ := (hOpenSegIff a ha.2 b hb.2 hab q).mp hq_open
                      linarith
                    have hDecF : @decide (a ∈ S ∧ b ∈ S ∧ q ∈ openSegment ℝ a b)
                        (Classical.propDecidable _) = false :=
                      @decide_eq_false _ (Classical.propDecidable _) hNotOpen
                    have hStepEq : sgInsertSeamPt S q (adjFan g (a :: b :: c :: rest')) =
                        adjFan g (a :: b :: tail') := by
                      change sgInsertSeamPt S q ((g, a, b) :: adjFan g (b :: c :: rest')) =
                        (g, a, b) :: adjFan g (b :: tail')
                      unfold sgInsertSeamPt at hEq_tail ⊢
                      simp only [List.flatMap_cons]
                      rw [hDecF]
                      exact congrArg ((g, a, b) :: ·) hEq_tail
                    refine ⟨a :: b :: tail', hStepEq, by simp, rfl, hLast_Pt, ?_, ?_, ?_⟩
                    · intro x
                      rw [List.mem_cons, hMem_Pt x]
                      simp only [List.mem_cons]
                      exact or_left_comm
                    · intro x hx
                      rw [List.mem_cons] at hx
                      rcases hx with rfl | hx_t
                      · exact ha
                      · exact hIn_Pt x hx_t
                    · rw [List.pairwise_cons]
                      refine ⟨?_, hPair_Pt⟩
                      intro y hy
                      rcases (hMem_Pt y).mp hy with rfl | hy_old
                      · exact hLt_aq
                      · exact hPair_cons.1 y hy_old

      have hFoldChain : ∀ (qs : List R3) (P : List R3),
          (∀ q ∈ qs, q ∈ S) →
          2 ≤ P.length →
          P.head? = some u →
          P.getLast? = some w →
          (∀ x ∈ P, x ∈ S ∧ x ∈ segment ℝ u w) →
          List.Pairwise (fun x y => f_uw x < f_uw y) P →
          ∃ P_end : List R3,
            qs.foldl (fun ts q => sgInsertSeamPt S q ts) (adjFan g P) = adjFan g P_end ∧
            (∀ x : R3, x ∈ P_end ↔ (x ∈ qs ∧ x ∈ segment ℝ u w) ∨ x ∈ P) ∧
            (∀ x ∈ P_end, x ∈ S ∧ x ∈ segment ℝ u w) ∧
            List.Pairwise (fun x y => f_uw x < f_uw y) P_end := by
        intro qs
        induction qs with
        | nil =>
          intro P _ _ _ _ hInP hPairP
          refine ⟨P, rfl, ?_, hInP, hPairP⟩
          intro x; simp
        | cons q qs ih =>
          intro P hqs_S h2 hHead hLast hInP hPairP
          have hq_S : q ∈ S := hqs_S q List.mem_cons_self
          have hqs_rest : ∀ q' ∈ qs, q' ∈ S := fun q' hq' => hqs_S q' (List.mem_cons_of_mem q hq')
          by_cases hq_seg : q ∈ segment ℝ u w
          · have hHeadLe : ∀ a, P.head? = some a → f_uw a ≤ f_uw q := by
              intro a ha
              have ha_eq : a = u := by rw [hHead] at ha; exact Option.some.inj ha.symm
              rw [ha_eq, hf_u]
              exact (hSegParam q hq_seg).2.1
            obtain ⟨P₁, hStep₁, h2₁, hHead₁, hLast₁, hMem₁, hIn₁, hPair₁⟩ :=
              hInsInSeg P q hq_S hq_seg h2 hLast hInP hPairP hHeadLe
            obtain ⟨P_end, hFold_end, hMem_end, hIn_end, hPair_end⟩ :=
              ih P₁ hqs_rest h2₁ (hHead₁.trans hHead) hLast₁ hIn₁ hPair₁
            refine ⟨P_end, ?_, ?_, hIn_end, hPair_end⟩
            · simp only [List.foldl_cons, hStep₁, hFold_end]
            · intro x
              rw [hMem_end x, hMem₁ x]
              simp only [List.mem_cons]
              constructor
              · rintro (⟨hx_qs, hx_seg⟩ | rfl | hx_P)
                · exact Or.inl ⟨Or.inr hx_qs, hx_seg⟩
                · exact Or.inl ⟨Or.inl rfl, hq_seg⟩
                · exact Or.inr hx_P
              · rintro (⟨rfl | hx_qs, hx_seg⟩ | hx_P)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl ⟨hx_qs, hx_seg⟩
                · exact Or.inr (Or.inr hx_P)
          · have hStep₁ := hNoHit P q hInP hPairP (Or.inl hq_seg)
            obtain ⟨P_end, hFold_end, hMem_end, hIn_end, hPair_end⟩ :=
              ih P hqs_rest h2 hHead hLast hInP hPairP
            refine ⟨P_end, ?_, ?_, hIn_end, hPair_end⟩
            · simp only [List.foldl_cons, hStep₁, hFold_end]
            · intro x
              rw [hMem_end x]
              simp only [List.mem_cons]
              constructor
              · rintro (⟨hx_qs, hx_seg⟩ | hx_P)
                · exact Or.inl ⟨Or.inr hx_qs, hx_seg⟩
                · exact Or.inr hx_P
              · rintro (⟨h_xq | hx_qs, hx_seg⟩ | hx_P)
                · exact False.elim (hq_seg (h_xq ▸ hx_seg))
                · exact Or.inl ⟨hx_qs, hx_seg⟩
                · exact Or.inr hx_P

      have hIn0 : ∀ x ∈ ([u, w] : List R3), x ∈ S ∧ x ∈ segment ℝ u w := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hxu | hxw
        · rw [hxu]; exact ⟨hu_S, left_mem_segment ℝ u w⟩
        · rw [hxw]; exact ⟨hw_S, right_mem_segment ℝ u w⟩
      have hPair0 : List.Pairwise (fun x y => f_uw x < f_uw y) [u, w] := by
        simp [hf_u, hf_w, hD_pos]
      obtain ⟨P_end, hFold_eq, hMem_end, hIn_end, hPair_end⟩ :=
        hFoldChain Vs [u, w] hSub_Vs (by simp) rfl rfl hIn0 hPair0

      have hPend_nodup : P_end.Nodup :=
        hPair_end.imp (fun hlt hEq => by rw [hEq] at hlt; exact lt_irrefl _ hlt)
      have hPend_le : List.Pairwise (fun x y => f_uw x ≤ f_uw y) P_end :=
        hPair_end.imp le_of_lt
      have hPend_iff : ∀ x : R3, x ∈ P_end ↔ x ∈ Vs ∧ x ∈ segment ℝ u w := by
        intro x
        rw [hMem_end x]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro (h | hxu | hxw)
          · exact h
          · rw [hxu]; exact ⟨hu_Vs, left_mem_segment ℝ u w⟩
          · rw [hxw]; exact ⟨hw_Vs, right_mem_segment ℝ u w⟩
        · exact Or.inl

      let le_b : R3 → R3 → Bool := fun a b =>
        @decide (f_uw a ≤ f_uw b) (Classical.propDecidable _)
      let pts : List R3 :=
        (Vs.filter fun v => @decide (v ∈ segment ℝ u w) (Classical.propDecidable _)).mergeSort le_b
      have hPts_perm_filt : pts.Perm
          (Vs.filter fun v => @decide (v ∈ segment ℝ u w) (Classical.propDecidable _)) :=
        List.mergeSort_perm _ _
      have hPts_nodup : pts.Nodup :=
        hPts_perm_filt.nodup_iff.mpr (hNodup_Vs.filter _)
      have hPts_iff : ∀ x : R3, x ∈ pts ↔ x ∈ Vs ∧ x ∈ segment ℝ u w := by
        intro x
        rw [hPts_perm_filt.mem_iff, List.mem_filter]
        exact ⟨fun ⟨hx, hd⟩ => ⟨hx, of_decide_eq_true hd⟩,
               fun ⟨hx, hs⟩ => ⟨hx, decide_eq_true hs⟩⟩
      have hPts_perm_Pend : pts.Perm P_end := by
        rw [List.perm_ext_iff_of_nodup hPts_nodup hPend_nodup]
        intro x
        rw [hPts_iff x, hPend_iff x]
      have hTrans_b : ∀ a b c : R3, le_b a b = true → le_b b c = true → le_b a c = true := by
        intro a b c hab hbc
        exact @decide_eq_true _ (Classical.propDecidable _)
          (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
      have hTotal_b : ∀ a b : R3, (le_b a b || le_b b a) = true := by
        intro a b
        rcases le_total (f_uw a) (f_uw b) with h | h
        · have hd : le_b a b = true := @decide_eq_true _ (Classical.propDecidable _) h
          simp [hd]
        · have hd : le_b b a = true := @decide_eq_true _ (Classical.propDecidable _) h
          simp [hd]
      have hPts_le : List.Pairwise (fun x y => f_uw x ≤ f_uw y) pts :=
        (List.pairwise_mergeSort hTrans_b hTotal_b _).imp (fun h => of_decide_eq_true h)
      have hPts_eq_Pend : pts = P_end := by
        refine List.Perm.eq_of_pairwise ?_ hPts_le hPend_le hPts_perm_Pend
        intro a b ha hb hab hba
        exact hf_inj a ((hPts_iff a).mp ha).2 b ((hPend_iff b).mp hb).2 (le_antisymm hab hba)

      have hDecUW : @decide (u ∈ S ∧ w ∈ S) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) ⟨hu_S, hw_S⟩
      unfold slitFanTri sgFanSeamByPts
      simp only [hDecUW, ↓reduceIte]
      change ((List.finRange (pts.length - 1)).map fun k =>
          (g,
           pts[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)),
           pts[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))) =
        Vs.foldl (fun acc q => sgInsertSeamPt S q acc) [(g, u, w)]
      rw [hFinRangeEqAdjFan g pts, hPts_eq_Pend]
      exact hFold_eq.symm
    · have hDecUW : @decide (u ∈ S ∧ w ∈ S) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hUW
      have hFoldId : ∀ qs : List R3,
          qs.foldl (fun acc q => sgInsertSeamPt S q acc) [(g, u, w)] = [(g, u, w)] := by
        intro qs
        induction qs with
        | nil => rfl
        | cons q qs ih =>
          have hNot : ¬ (u ∈ S ∧ w ∈ S ∧ q ∈ openSegment ℝ u w) :=
            fun ⟨hu, hw, _⟩ => hUW ⟨hu, hw⟩
          have hDecF : @decide (u ∈ S ∧ w ∈ S ∧ q ∈ openSegment ℝ u w)
              (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) hNot
          have hStep : sgInsertSeamPt S q [(g, u, w)] = [(g, u, w)] := by
            unfold sgInsertSeamPt
            simp only [List.flatMap_cons, List.flatMap_nil]
            rw [hDecF]
            rfl
          simp only [List.foldl_cons, hStep, ih]
      unfold slitFanTri sgFanSeamByPts
      rw [hDecUW]
      exact (hFoldId Vs).symm

  have hSlitEqSg : ∀ (S : Set R3) (Vs : List R3) (L : List AnnTri3),
      Vs.Nodup → (∀ v ∈ Vs, v ∈ S) →
      (∀ τ ∈ L, ¬ Collinear ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)) →
      (∀ v ∈ annSurfVerts L, v ∈ S → v ∈ Vs) →
      slitFanSeamSurf S Vs L = sgFanSeamByPts S Vs L := by
    intro S Vs L hNodup_Vs hSub_Vs hNC hVerts_Vs
    unfold slitFanSeamSurf sgFanSeamByPts
    conv_rhs => rw [← hFlatMapPure L, hFoldFlatMap S Vs L (fun τ => [τ])]
    refine List.flatMap_congr fun τ hτ => ?_
    rcases τ with ⟨g, u, w⟩
    refine hSlitTriEqSg S Vs g u w hNodup_Vs hSub_Vs ?_
    rintro ⟨hu_S, hw_S⟩
    have ⟨_, huw_ne, _⟩ := hTriVerts_dist (g, u, w) (hNC (g, u, w) hτ)
    have ⟨_, hu_V, hw_V⟩ := hTriVerts_in_surfVerts L (g, u, w) hτ
    exact ⟨huw_ne, hVerts_Vs u hu_V hu_S, hVerts_Vs w hw_V hw_S⟩

  
  have hUniqueOwnerOfFlatMapNodup : ∀ {α β : Type} (f : α → List β) (xs : List α),
      xs.Nodup → (xs.flatMap f).Nodup →
      ∀ a ∈ xs, ∀ b ∈ xs, ∀ e : β, e ∈ f a → e ∈ f b → a = b := by
    intro α β f xs hxs hflat
    induction xs with
    | nil => intro a ha; cases ha
    | cons x xs ih =>
      rw [List.nodup_cons] at hxs
      rw [List.flatMap_cons, List.nodup_append] at hflat
      intro a ha b hb e hea heb
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact False.elim ((hflat.2.2 e hea e (List.mem_flatMap.mpr ⟨b, hb, heb⟩)) rfl)
      · exact False.elim ((hflat.2.2 e heb e (List.mem_flatMap.mpr ⟨a, ha, hea⟩)) rfl)
      · exact ih hxs.2 hflat.2.1 a ha b hb e hea heb

  have hSgInsertOneChi : ∀ (S B : Set R3) (q : R3) (K : List AnnTri3),
      IsClosed S → IsClosed B → Disjoint S B →
      IsBdrySeparatedSurf K → annBdryCarrier K = S ∪ B → q ∈ S →
      annNegTwoChi (sgInsertSeamPt S q K) = annNegTwoChi K := by
    intro S B q K hClS hClB hDisjSB hSepK hBdryK hq_S
    obtain ⟨hSepK₁, _, _, _, _, _⟩ :=
      seam_glue_insert_pts_bdry_sep_refinement S B [q] K hClS hClB hDisjSB hSepK hBdryK
        (fun v hv => by simp at hv; rwa [hv])
    change IsBdrySeparatedSurf (sgInsertSeamPt S q K) at hSepK₁
    obtain ⟨hK_ne, ⟨hK_nodup, hDir_nodup, hNonColl, hConf, _⟩, hSep_clauses⟩ := hSepK
    have hRigidity : ∀ τ ∈ K, τ.2.1 ∈ S → τ.2.2 ∈ S → q ∈ openSegment ℝ τ.2.1 τ.2.2 →
        ∀ t₂ ∈ K, q ∈ annTriSet t₂ → t₂ = τ := by
      intro τ hτ hu_S hw_S hq_open t₂ ht₂ hq_t2
      rcases τ with ⟨g, u, w⟩
      change q ∈ openSegment ℝ u w at hq_open
      have hu_bdry : u ∈ annBdryCarrier K := by rw [hBdryK]; exact Or.inl hu_S
      have hw_bdry : w ∈ annBdryCarrier K := by rw [hBdryK]; exact Or.inl hw_S
      have huw_bdry : (u, w) ∈ annBdryEdges K :=
        (hSep_clauses (g, u, w) hτ).2.2.mpr ⟨hu_bdry, hw_bdry⟩
      have hwu_not_dir : (w, u) ∉ annDirEdges K :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp huw_bdry).2
      have hq_seg : q ∈ segment ℝ u w := openSegment_subset_segment ℝ u w hq_open
      have hq_τ : q ∈ annTriSet (g, u, w) :=
        ((convex_convexHull ℝ ({g, u, w} : Set R3)).segment_subset
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))) hq_seg
      have hq_inter : q ∈ convexHull ℝ (({g, u, w} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
        rw [← hConf (g, u, w) hτ t₂ ht₂]
        exact ⟨hq_τ, hq_t2⟩
      have hq_open_img : q ∈ (fun θ : ℝ => (1 - θ) • u + θ • w) '' Set.Ioo (0 : ℝ) 1 := by
        rwa [← openSegment_eq_image ℝ u w]
      rcases hq_open_img with ⟨α, ⟨hα0, hα1⟩, hq_eq⟩
      have hu_in_t2 : u ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
        by_contra hu_not
        have hSub : ({g, u, w} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆ segment ℝ g w := by
          intro z ⟨hz1, hz2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
          rcases hz1 with rfl | rfl | rfl
          · exact left_mem_segment ℝ z w
          · exact False.elim (hu_not hz2)
          · exact right_mem_segment ℝ g z
        have hq_gw : q ∈ segment ℝ g w :=
          convexHull_min hSub (convex_segment g w) hq_inter
        rw [segment_eq_image ℝ g w] at hq_gw
        rcases hq_gw with ⟨β, _, hq_gw_eq⟩
        apply hNonColl (g, u, w) hτ
        rw [collinear_iff_of_mem (show w ∈ ({g, u, w} : Set R3) by simp)]
        refine ⟨g - w, ?_⟩
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
        · refine ⟨(1 - β) / (1 - α), ?_⟩
          rw [vadd_eq_add]
          have hne : 1 - α ≠ 0 := by linarith
          ext i
          have hi1 := congrArg (fun x : R3 => x i) hq_eq
          have hi2 := congrArg (fun x : R3 => x i) hq_gw_eq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
          field_simp
          linarith
        · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
      have hw_in_t2 : w ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
        by_contra hw_not
        have hSub : ({g, u, w} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆ segment ℝ g u := by
          intro z ⟨hz1, hz2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
          rcases hz1 with rfl | rfl | rfl
          · exact left_mem_segment ℝ z u
          · exact right_mem_segment ℝ g z
          · exact False.elim (hw_not hz2)
        have hq_gu : q ∈ segment ℝ g u :=
          convexHull_min hSub (convex_segment g u) hq_inter
        rw [segment_eq_image ℝ g u] at hq_gu
        rcases hq_gu with ⟨β, _, hq_gu_eq⟩
        apply hNonColl (g, u, w) hτ
        rw [collinear_iff_of_mem (show u ∈ ({g, u, w} : Set R3) by simp)]
        refine ⟨g - u, ?_⟩
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
        · exact ⟨0, by rw [vadd_eq_add, zero_smul, zero_add]⟩
        · refine ⟨(1 - β) / α, ?_⟩
          rw [vadd_eq_add]
          have hne : α ≠ 0 := by linarith
          ext i
          have hi1 := congrArg (fun x : R3 => x i) hq_eq
          have hi2 := congrArg (fun x : R3 => x i) hq_gu_eq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
          field_simp
          linarith
      have ht2_1_not : t₂.1 ∉ annBdryCarrier K := (hSep_clauses t₂ ht₂).1
      have hu_ne_t21 : u ≠ t₂.1 := fun hEq => ht2_1_not (hEq ▸ hu_bdry)
      have hw_ne_t21 : w ≠ t₂.1 := fun hEq => ht2_1_not (hEq ▸ hw_bdry)
      have ⟨_, huw_ne, _⟩ := hTriVerts_dist (g, u, w) (hNonColl (g, u, w) hτ)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_in_t2 hw_in_t2
      have hu_23 : u = t₂.2.1 ∨ u = t₂.2.2 := hu_in_t2.resolve_left hu_ne_t21
      have hw_23 : w = t₂.2.1 ∨ w = t₂.2.2 := hw_in_t2.resolve_left hw_ne_t21
      have ht2_23_eq : t₂.2.1 = u ∧ t₂.2.2 = w := by
        rcases hu_23 with hu2 | hu3 <;> rcases hw_23 with hw2 | hw3
        · exact False.elim (huw_ne (hu2.trans hw2.symm))
        · exact ⟨hu2.symm, hw3.symm⟩
        · exfalso
          apply hwu_not_dir
          refine List.mem_flatMap.mpr ⟨t₂, ht₂, ?_⟩
          simp [hw2, hu3]
        · exact False.elim (huw_ne (hu3.trans hw3.symm))
      exact hUniqueOwnerOfFlatMapNodup
        (fun t : AnnTri3 => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]) K
        hK_nodup hDir_nodup t₂ ht₂ (g, u, w) hτ (u, w)
        (by simp [ht2_23_eq.1, ht2_23_eq.2]) (by simp)

    have hNotVertOfHit : ∀ τ ∈ K, τ.2.1 ∈ S → τ.2.2 ∈ S →
        q ∈ openSegment ℝ τ.2.1 τ.2.2 → q ∉ annSurfVerts K := by
      intro τ hτ hu_S hw_S hq_open hq_V
      simp only [annSurfVerts, List.mem_dedup, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at hq_V
      rcases hq_V with ⟨t₂, ht₂, hq_t2v⟩
      have hq_t2 : q ∈ annTriSet t₂ := by
        refine subset_convexHull ℝ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact hq_t2v
      have ht2_eq := hRigidity τ hτ hu_S hw_S hq_open t₂ ht₂ hq_t2
      rw [ht2_eq] at hq_t2v
      rw [openSegment_eq_image ℝ τ.2.1 τ.2.2] at hq_open
      rcases hq_open with ⟨α, ⟨hα0, hα1⟩, hq_eq⟩
      have ⟨_, huw_ne, _⟩ := hTriVerts_dist τ (hNonColl τ hτ)
      rcases hq_t2v with hq_g | hq_u | hq_w
      · exact (hSep_clauses τ hτ).1 (by rw [← hq_g, hBdryK]; exact Or.inl hq_S)
      · apply huw_ne
        have h0 : α • (τ.2.2 - τ.2.1) = 0 := by
          ext i
          have hi := congrArg (fun x : R3 => x i) (hq_eq.trans hq_u)
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
            smul_eq_mul] at hi ⊢
          linarith
        exact (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (ne_of_gt hα0))).symm
      · apply huw_ne
        have h0 : (1 - α) • (τ.2.1 - τ.2.2) = 0 := by
          ext i
          have hi := congrArg (fun x : R3 => x i) (hq_eq.trans hq_w)
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
            smul_eq_mul] at hi ⊢
          linarith
        exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by linarith))

    by_cases hq_V : q ∈ annSurfVerts K
    · have hId : sgInsertSeamPt S q K = K := by
        have hNo : ∀ τ ∈ K, ¬ (τ.2.1 ∈ S ∧ τ.2.2 ∈ S ∧ q ∈ openSegment ℝ τ.2.1 τ.2.2) :=
          fun τ hτ ⟨hu, hw, hqo⟩ => hNotVertOfHit τ hτ hu hw hqo hq_V
        unfold sgInsertSeamPt
        have hCongr : K.flatMap (fun τ =>
            if @decide (τ.2.1 ∈ S ∧ τ.2.2 ∈ S ∧ q ∈ openSegment ℝ τ.2.1 τ.2.2)
                (Classical.propDecidable _) then
              [(τ.1, τ.2.1, q), (τ.1, q, τ.2.2)]
            else [τ]) = K.flatMap (fun τ => [τ]) := by
          refine List.flatMap_congr fun τ hτ => ?_
          have hd : @decide (τ.2.1 ∈ S ∧ τ.2.2 ∈ S ∧ q ∈ openSegment ℝ τ.2.1 τ.2.2)
              (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) (hNo τ hτ)
          rw [hd]; rfl
        rw [hCongr, hFlatMapPure K]
      rw [hId]
    · have hq_bdry : q ∈ annBdryCarrier K := by rw [hBdryK]; exact Or.inl hq_S
      rcases hq_bdry with ⟨e₀, he₀_bdry, hq_seg⟩
      have he₀_dir : e₀ ∈ annDirEdges K := (List.mem_filter.mp he₀_bdry).1
      rcases List.mem_flatMap.mp he₀_dir with ⟨τ₀, hτ₀, he₀_in_τ₀⟩
      rcases τ₀ with ⟨g₀, u₀, w₀⟩
      have hg₀_not_bdry : g₀ ∉ annBdryCarrier K := (hSep_clauses (g₀, u₀, w₀) hτ₀).1
      have he₀_1_bdry : e₀.1 ∈ annBdryCarrier K := ⟨e₀, he₀_bdry, left_mem_segment ℝ e₀.1 e₀.2⟩
      have he₀_2_bdry : e₀.2 ∈ annBdryCarrier K := ⟨e₀, he₀_bdry, right_mem_segment ℝ e₀.1 e₀.2⟩
      have he₀_eq : e₀ = (u₀, w₀) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he₀_in_τ₀
        rcases he₀_in_τ₀ with rfl | rfl | rfl
        · exact False.elim (hg₀_not_bdry he₀_1_bdry)
        · rfl
        · exact False.elim (hg₀_not_bdry he₀_2_bdry)
      rw [he₀_eq] at he₀_bdry hq_seg
      have hSeg_sub_S : segment ℝ u₀ w₀ ⊆ S := by
        refine hSegLeftOfDisjClosed hClS hClB hDisjSB ?_ hq_seg hq_S
        rw [← hBdryK]
        exact fun z hz => ⟨(u₀, w₀), he₀_bdry, hz⟩
      have hu₀_S : u₀ ∈ S := hSeg_sub_S (left_mem_segment ℝ u₀ w₀)
      have hw₀_S : w₀ ∈ S := hSeg_sub_S (right_mem_segment ℝ u₀ w₀)
      have ⟨hg₀_V, hu₀_V, hw₀_V⟩ := hTriVerts_in_surfVerts K (g₀, u₀, w₀) hτ₀
      have hq_ne_g₀ : q ≠ g₀ := fun h => hq_V (h ▸ hg₀_V)
      have hq_ne_u₀ : q ≠ u₀ := fun h => hq_V (h ▸ hu₀_V)
      have hq_ne_w₀ : q ≠ w₀ := fun h => hq_V (h ▸ hw₀_V)
      have hq_open : q ∈ openSegment ℝ u₀ w₀ := by
        change q ∈ segment ℝ u₀ w₀ at hq_seg
        rw [segment_eq_image ℝ u₀ w₀] at hq_seg
        rcases hq_seg with ⟨α, ⟨hα0, hα1⟩, hq_eq⟩
        rw [openSegment_eq_image ℝ u₀ w₀]
        have hα_ne0 : α ≠ 0 := by
          intro h0; subst h0; simp at hq_eq; exact hq_ne_u₀ hq_eq.symm
        have hα_ne1 : α ≠ 1 := by
          intro h1; subst h1; simp at hq_eq; exact hq_ne_w₀ hq_eq.symm
        exact ⟨α, ⟨lt_of_le_of_ne hα0 hα_ne0.symm, lt_of_le_of_ne hα1 hα_ne1⟩, hq_eq⟩

      obtain ⟨A, C, hK_split⟩ := List.append_of_mem hτ₀
      have hNodup_AC := hK_split ▸ hK_nodup
      rw [List.nodup_append, List.nodup_cons] at hNodup_AC
      have hτ₀_not_C : (g₀, u₀, w₀) ∉ C := hNodup_AC.2.1.1
      have hτ₀_not_A : (g₀, u₀, w₀) ∉ A :=
        fun hA => (hNodup_AC.2.2 (g₀, u₀, w₀) hA (g₀, u₀, w₀) List.mem_cons_self) rfl
      have hSubNoHit : ∀ xs : List AnnTri3,
          (∀ t ∈ xs, t ∈ K ∧ t ≠ (g₀, u₀, w₀)) →
          sgInsertSeamPt S q xs = xs := by
        intro xs hxs
        unfold sgInsertSeamPt
        have hCongr : xs.flatMap (fun τ =>
            if @decide (τ.2.1 ∈ S ∧ τ.2.2 ∈ S ∧ q ∈ openSegment ℝ τ.2.1 τ.2.2)
                (Classical.propDecidable _) then
              [(τ.1, τ.2.1, q), (τ.1, q, τ.2.2)]
            else [τ]) = xs.flatMap (fun τ => [τ]) := by
          refine List.flatMap_congr fun τ hτ_xs => ?_
          obtain ⟨hτ_K, hτ_ne⟩ := hxs τ hτ_xs
          have hNot : ¬ (τ.2.1 ∈ S ∧ τ.2.2 ∈ S ∧ q ∈ openSegment ℝ τ.2.1 τ.2.2) := by
            rintro ⟨hu, hw, hqo⟩
            have hq_τ : q ∈ annTriSet τ :=
              ((convex_convexHull ℝ ({τ.1, τ.2.1, τ.2.2} : Set R3)).segment_subset
                (subset_convexHull ℝ _ (by simp))
                (subset_convexHull ℝ _ (by simp)))
                (openSegment_subset_segment ℝ τ.2.1 τ.2.2 hqo)
            exact hτ_ne (hRigidity (g₀, u₀, w₀) hτ₀ hu₀_S hw₀_S hq_open τ hτ_K hq_τ)
          have hd : @decide (τ.2.1 ∈ S ∧ τ.2.2 ∈ S ∧ q ∈ openSegment ℝ τ.2.1 τ.2.2)
              (Classical.propDecidable _) = false :=
            @decide_eq_false _ (Classical.propDecidable _) hNot
          rw [hd]; rfl
        rw [hCongr, hFlatMapPure xs]

      let K₁ := sgInsertSeamPt S q K
      have hK₁_split : K₁ = A ++ [(g₀, u₀, q), (g₀, q, w₀)] ++ C := by
        have hDecT : @decide (u₀ ∈ S ∧ w₀ ∈ S ∧ q ∈ openSegment ℝ u₀ w₀)
            (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) ⟨hu₀_S, hw₀_S, hq_open⟩
        have hA_id : sgInsertSeamPt S q A = A := by
          refine hSubNoHit A fun t ht => ⟨?_, fun hEq => hτ₀_not_A (hEq ▸ ht)⟩
          rw [hK_split]; exact List.mem_append_left _ ht
        have hC_id : sgInsertSeamPt S q C = C := by
          refine hSubNoHit C fun t ht => ⟨?_, fun hEq => hτ₀_not_C (hEq ▸ ht)⟩
          rw [hK_split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)
        dsimp only [K₁]
        rw [hK_split]
        unfold sgInsertSeamPt at hA_id hC_id ⊢
        rw [List.flatMap_append, List.flatMap_cons, hA_id, hC_id]
        simp [hDecT, List.append_assoc]

      have hLen_T : K₁.length = K.length + 1 := by
        rw [hK₁_split, hK_split]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega

      have hVerts_perm : (annSurfVerts K₁).Perm (q :: annSurfVerts K) := by
        refine (List.perm_ext_iff_of_nodup (hSurfVerts_nodup K₁)
          (List.nodup_cons.mpr ⟨hq_V, hSurfVerts_nodup K⟩)).mpr ?_
        intro v
        rw [hK₁_split, hK_split]
        simp only [annSurfVerts, List.mem_dedup, List.mem_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.mem_append, List.not_mem_nil, or_false]
        constructor
        · rintro ((hvA | (h1 | h2 | h3) | (h4 | h5 | h6)) | hvC)
          · exact Or.inr (Or.inl hvA)
          · exact Or.inr (Or.inr (Or.inl (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h2))))
          · exact Or.inl h3
          · exact Or.inr (Or.inr (Or.inl (Or.inl h4)))
          · exact Or.inl h5
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h6))))
          · exact Or.inr (Or.inr (Or.inr hvC))
        · rintro (hqv | hvA | (hg | hu | hw) | hvC)
          · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr hqv))))
          · exact Or.inl (Or.inl hvA)
          · exact Or.inl (Or.inr (Or.inl (Or.inl hg)))
          · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl hu))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hw))))
          · exact Or.inr hvC
      have hLen_V : (annSurfVerts K₁).length = (annSurfVerts K).length + 1 := by
        simpa using hVerts_perm.length_eq

      have ⟨hg₀u₀_ne, hu₀w₀_ne, hg₀w₀_ne⟩ :=
        hTriVerts_dist (g₀, u₀, w₀) (hNonColl (g₀, u₀, w₀) hτ₀)
      have hDir_K_eq : annDirEdges K =
          annDirEdges A ++ ((g₀, u₀) :: (u₀, w₀) :: (w₀, g₀) :: annDirEdges C) := by
        rw [hK_split]
        simp only [annDirEdges, List.flatMap_append, List.flatMap_cons,
          List.cons_append, List.nil_append]
      have hDir_K₁_eq : annDirEdges K₁ =
          annDirEdges A ++
            ((g₀, u₀) :: (u₀, q) :: (q, g₀) :: (g₀, q) :: (q, w₀) :: (w₀, g₀) :: annDirEdges C) := by
        rw [hK₁_split]
        simp only [annDirEdges, List.flatMap_append, List.flatMap_cons,
          List.append_assoc, List.cons_append, List.nil_append]
      have hDir_nodup_split := hDir_K_eq ▸ hDir_nodup
      rw [List.nodup_append, List.nodup_cons, List.nodup_cons] at hDir_nodup_split
      have hu₀w₀_not_C : (u₀, w₀) ∉ annDirEdges C :=
        fun hC => hDir_nodup_split.2.1.2.1 (List.mem_cons_of_mem _ hC)
      have hu₀w₀_not_A : (u₀, w₀) ∉ annDirEdges A :=
        fun hA => (hDir_nodup_split.2.2 (u₀, w₀) hA (u₀, w₀) (by simp)) rfl
      have hw₀u₀_not_K : (w₀, u₀) ∉ annDirEdges K :=
        @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp he₀_bdry).2
      have hNotQ_of_dirK : ∀ e ∈ annDirEdges K, e.1 ≠ q ∧ e.2 ≠ q := by
        intro e he
        obtain ⟨he1, he2⟩ := hDirEdge_verts K e he
        exact ⟨fun h => hq_V (h ▸ he1), fun h => hq_V (h ▸ he2)⟩

      have hDir_K₁_iff : ∀ e : R3 × R3,
          e ∈ annDirEdges K₁ ↔
            e = (u₀, q) ∨ e = (q, g₀) ∨ e = (g₀, q) ∨ e = (q, w₀) ∨
              (e ∈ annDirEdges K ∧ e ≠ (u₀, w₀)) := by
        intro e
        rw [hDir_K₁_eq, hDir_K_eq]
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (heA | rfl | rfl | rfl | rfl | rfl | rfl | heC)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl heA, fun h => hu₀w₀_not_A (h ▸ heA)⟩)))
          · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), ?_⟩)))
            intro h; exact hg₀u₀_ne (Prod.mk.inj h).1
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩)))
            intro h; exact hu₀w₀_ne.symm (Prod.mk.inj h).1
          · exact Or.inr (Or.inr (Or.inr (Or.inr
              ⟨Or.inr (Or.inr (Or.inr (Or.inr heC))), fun h => hu₀w₀_not_C (h ▸ heC)⟩)))
        · rintro (rfl | rfl | rfl | rfl | ⟨heK, hne⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · rcases heK with heA | rfl | rfl | rfl | heC
            · exact Or.inl heA
            · exact Or.inr (Or.inl rfl)
            · exact False.elim (hne rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr heC))))))

      have hqu₀_not_K₁ : (q, u₀) ∉ annDirEdges K₁ := by
        rw [hDir_K₁_iff]
        rintro (h | h | h | h | ⟨heK, _⟩)
        · exact hq_ne_u₀ (Prod.mk.inj h).1
        · exact hg₀u₀_ne.symm (Prod.mk.inj h).2
        · exact hq_ne_g₀ (Prod.mk.inj h).1
        · exact hu₀w₀_ne (Prod.mk.inj h).2
        · exact (hNotQ_of_dirK (q, u₀) heK).1 rfl
      have hw₀q_not_K₁ : (w₀, q) ∉ annDirEdges K₁ := by
        rw [hDir_K₁_iff]
        rintro (h | h | h | h | ⟨heK, _⟩)
        · exact hu₀w₀_ne.symm (Prod.mk.inj h).1
        · exact hq_ne_w₀.symm (Prod.mk.inj h).1
        · exact hg₀w₀_ne.symm (Prod.mk.inj h).1
        · exact hq_ne_w₀.symm (Prod.mk.inj h).1
        · exact (hNotQ_of_dirK (w₀, q) heK).2 rfl
      have hu₀w₀_not_K₁ : (u₀, w₀) ∉ annDirEdges K₁ := by
        rw [hDir_K₁_iff]
        rintro (h | h | h | h | ⟨_, hne⟩)
        · exact hq_ne_w₀.symm (Prod.mk.inj h).2
        · exact hq_ne_u₀.symm (Prod.mk.inj h).1
        · exact hg₀u₀_ne.symm (Prod.mk.inj h).1
        · exact hq_ne_u₀.symm (Prod.mk.inj h).1
        · exact hne rfl

      have hBdry_K₁_iff : ∀ e : R3 × R3,
          e ∈ annBdryEdges K₁ ↔
            e = (u₀, q) ∨ e = (q, w₀) ∨ (e ∈ annBdryEdges K ∧ e ≠ (u₀, w₀)) := by
        intro e
        simp only [annBdryEdges, List.mem_filter]
        constructor
        · rintro ⟨he_dir1, hrev_dec⟩
          have hrev_not1 : (e.2, e.1) ∉ annDirEdges K₁ :=
            @of_decide_eq_true _ (Classical.propDecidable _) hrev_dec
          rcases (hDir_K₁_iff e).mp he_dir1 with rfl | rfl | rfl | rfl | ⟨heK, hne⟩
          · exact Or.inl rfl
          · exact False.elim (hrev_not1 ((hDir_K₁_iff (g₀, q)).mpr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact False.elim (hrev_not1 ((hDir_K₁_iff (q, g₀)).mpr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inl rfl)
          · refine Or.inr (Or.inr ⟨⟨heK, ?_⟩, hne⟩)
            refine @decide_eq_true _ (Classical.propDecidable _) (fun hrevK => hrev_not1 ?_)
            refine (hDir_K₁_iff (e.2, e.1)).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hrevK, ?_⟩))))
            intro hEq
            apply hw₀u₀_not_K
            have he_wu : e = (w₀, u₀) :=
              Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1
            rwa [← he_wu]
        · rintro (rfl | rfl | ⟨⟨heK, hrev_dec⟩, hne⟩)
          · exact ⟨(hDir_K₁_iff (u₀, q)).mpr (Or.inl rfl),
              @decide_eq_true _ (Classical.propDecidable _) hqu₀_not_K₁⟩
          · exact ⟨(hDir_K₁_iff (q, w₀)).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
              @decide_eq_true _ (Classical.propDecidable _) hw₀q_not_K₁⟩
          · have hrev_notK : (e.2, e.1) ∉ annDirEdges K :=
              @of_decide_eq_true _ (Classical.propDecidable _) hrev_dec
            have ⟨he1_nq, he2_nq⟩ := hNotQ_of_dirK e heK
            refine ⟨(hDir_K₁_iff e).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨heK, hne⟩)))),
              @decide_eq_true _ (Classical.propDecidable _) ?_⟩
            rw [hDir_K₁_iff]
            rintro (h | h | h | h | ⟨hrevK, _⟩)
            · exact he1_nq (Prod.mk.inj h).2
            · exact he2_nq (Prod.mk.inj h).1
            · exact he1_nq (Prod.mk.inj h).2
            · exact he2_nq (Prod.mk.inj h).1
            · exact hrev_notK hrevK

      have hBdry_nodup₁ : (annBdryEdges K₁).Nodup := hSepK₁.2.1.2.1.filter _
      have hBdry_nodup₀ : (annBdryEdges K).Nodup := hDir_nodup.filter _
      have hu₀w₀_not_bdry₁ : (u₀, w₀) ∉ annBdryEdges K₁ :=
        fun h => hu₀w₀_not_K₁ (List.mem_filter.mp h).1
      have hu₀q_not_bdry₀ : (u₀, q) ∉ annBdryEdges K :=
        fun h => (hNotQ_of_dirK (u₀, q) (List.mem_filter.mp h).1).2 rfl
      have hqw₀_not_bdry₀ : (q, w₀) ∉ annBdryEdges K :=
        fun h => (hNotQ_of_dirK (q, w₀) (List.mem_filter.mp h).1).1 rfl
      have hu₀q_ne_qw₀ : (u₀, q) ≠ (q, w₀) := fun h => hq_ne_u₀.symm (Prod.mk.inj h).1
      have hBdry_perm : ((u₀, w₀) :: annBdryEdges K₁).Perm
          ((u₀, q) :: (q, w₀) :: annBdryEdges K) := by
        refine (List.perm_ext_iff_of_nodup
          (List.nodup_cons.mpr ⟨hu₀w₀_not_bdry₁, hBdry_nodup₁⟩)
          (List.nodup_cons.mpr ⟨by simp [hu₀q_ne_qw₀, hu₀q_not_bdry₀],
            List.nodup_cons.mpr ⟨hqw₀_not_bdry₀, hBdry_nodup₀⟩⟩)).mpr ?_
        intro e
        simp only [List.mem_cons, hBdry_K₁_iff]
        constructor
        · rintro (rfl | rfl | rfl | ⟨he, _⟩)
          · exact Or.inr (Or.inr he₀_bdry)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr he)
        · rintro (rfl | rfl | he)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · by_cases hEq : e = (u₀, w₀)
            · exact Or.inl hEq
            · exact Or.inr (Or.inr (Or.inr ⟨he, hEq⟩))
      have hLen_B : (annBdryEdges K₁).length = (annBdryEdges K).length + 1 := by
        have hlen := hBdry_perm.length_eq
        simp only [List.length_cons] at hlen
        omega

      unfold annNegTwoChi
      rw [hLen_T, hLen_B, hLen_V]
      push_cast
      ring

  have hSgInsertChi : ∀ (S B : Set R3) (V_pool : List R3) (L : List AnnTri3),
      IsClosed S → IsClosed B → Disjoint S B →
      IsBdrySeparatedSurf L → annBdryCarrier L = S ∪ B → (∀ v ∈ V_pool, v ∈ S) →
      annNegTwoChi (sgFanSeamByPts S V_pool L) = annNegTwoChi L := by
    intro S B V_pool
    induction V_pool with
    | nil => intros; rfl
    | cons q qs ih =>
      intro L hClS hClB hDisjSB hSepL hBdryL hPool
      have hq_S : q ∈ S := hPool q List.mem_cons_self
      have hqs_S : ∀ v ∈ qs, v ∈ S := fun v hv => hPool v (List.mem_cons_of_mem q hv)
      have hChi1 := hSgInsertOneChi S B q L hClS hClB hDisjSB hSepL hBdryL hq_S
      obtain ⟨hSep1, _, hBdry1, _, _, _⟩ :=
        seam_glue_insert_pts_bdry_sep_refinement S B [q] L hClS hClB hDisjSB hSepL hBdryL
          (fun v hv => by simp at hv; rwa [hv])
      change IsBdrySeparatedSurf (sgInsertSeamPt S q L) at hSep1
      change annBdryCarrier (sgInsertSeamPt S q L) = annBdryCarrier L at hBdry1
      unfold sgFanSeamByPts at ih ⊢
      simp only [List.foldl_cons]
      exact (ih (sgInsertSeamPt S q L) hClS hClB hDisjSB hSep1 (hBdry1.trans hBdryL) hqs_S).trans
        hChi1

  
  have hSwapMapInvol : ∀ l : List (R3 × R3), (l.map Prod.swap).map Prod.swap = l := by
    intro l
    rw [List.map_map]
    have hId : (Prod.swap ∘ Prod.swap : R3 × R3 → R3 × R3) = id := by
      funext x; exact Prod.swap_swap x
    rw [hId, List.map_id]

  have hCycleRevSwap : ∀ (us : List R3), 3 ≤ us.length → us.Nodup →
      ((sgCycleDirEdges us).map Prod.swap).Perm (sgCycleDirEdges us.reverse) := by
    intro us h3 hus_nodup
    let n : ℕ := us.length
    have hlen_rev : us.reverse.length = n := List.length_reverse
    unfold sgCycleDirEdges
    rw [List.map_map]
    let C_lhs := (List.finRange n).map (fun i : Fin n =>
      (us[(i.val + 1) % n]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)),
       us[i.val]'i.isLt))
    let C_rhs := (List.finRange us.reverse.length).map (fun j : Fin us.reverse.length =>
      (us.reverse[j.val]'j.isLt,
       us.reverse[(j.val + 1) % us.reverse.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))))
    change C_lhs.Perm C_rhs
    have hNodup_lhs : C_lhs.Nodup := by
      refine (List.nodup_finRange n).map ?_
      intro i₁ i₂ hEq
      have h2eq : us[i₁.val]'i₁.isLt = us[i₂.val]'i₂.isLt := congrArg Prod.snd hEq
      exact Fin.ext ((hus_nodup.getElem_inj_iff).mp h2eq)
    have hNodup_rhs : C_rhs.Nodup := by
      refine (List.nodup_finRange us.reverse.length).map ?_
      intro j₁ j₂ hEq
      have h1eq : us.reverse[j₁.val]'j₁.isLt = us.reverse[j₂.val]'j₂.isLt :=
        congrArg Prod.fst hEq
      exact Fin.ext (((List.nodup_reverse.mpr hus_nodup).getElem_inj_iff).mp h1eq)
    rw [List.perm_ext_iff_of_nodup hNodup_lhs hNodup_rhs]
    intro a
    simp only [C_lhs, C_rhs, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i.val < us.length := i.isLt
      by_cases hi1 : i.val + 1 < us.length
      · have hj_lt : us.length - 2 - i.val < us.reverse.length := by rw [hlen_rev]; omega
        refine ⟨⟨us.length - 2 - i.val, hj_lt⟩, ?_⟩
        have hmod_i : (i.val + 1) % us.length = i.val + 1 := Nat.mod_eq_of_lt hi1
        have hmod_j : (us.length - 2 - i.val + 1) % us.reverse.length =
            us.length - 2 - i.val + 1 :=
          Nat.mod_eq_of_lt (by rw [hlen_rev]; omega)
        simp only [Prod.mk.injEq]
        constructor
        · rw [List.getElem_reverse hj_lt]
          congr 1
          rw [hmod_i]
          omega
        · have hjp : (us.length - 2 - i.val + 1) % us.reverse.length < us.reverse.length :=
            Nat.mod_lt _ (by rw [hlen_rev]; omega)
          rw [List.getElem_reverse hjp]
          congr 1
          rw [hmod_j]
          omega
      · have hj_lt : us.length - 1 < us.reverse.length := by rw [hlen_rev]; omega
        refine ⟨⟨us.length - 1, hj_lt⟩, ?_⟩
        have hmod_i : (i.val + 1) % us.length = 0 := by
          have h1 : i.val + 1 = us.length := by omega
          rw [h1, Nat.mod_self]
        have hmod_j : (us.length - 1 + 1) % us.reverse.length = 0 := by
          have h1 : us.length - 1 + 1 = us.reverse.length := by rw [hlen_rev]; omega
          rw [h1, Nat.mod_self]
        simp only [Prod.mk.injEq]
        constructor
        · rw [List.getElem_reverse hj_lt]
          congr 1
          rw [hmod_i]
          omega
        · have hjp : (us.length - 1 + 1) % us.reverse.length < us.reverse.length :=
            Nat.mod_lt _ (by rw [hlen_rev]; omega)
          rw [List.getElem_reverse hjp]
          congr 1
          rw [hmod_j]
          omega
    · rintro ⟨j, rfl⟩
      have hlen_rev_eq : us.reverse.length = us.length := List.length_reverse
      have hj : j.val < us.length := by have := j.isLt; omega
      by_cases hj1 : j.val + 1 < us.length
      · have hi_lt : us.length - 2 - j.val < us.length := by omega
        refine ⟨⟨us.length - 2 - j.val, hi_lt⟩, ?_⟩
        have hmod_i : (us.length - 2 - j.val + 1) % us.length = us.length - 2 - j.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hmod_j : (j.val + 1) % us.reverse.length = j.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        simp only [Prod.mk.injEq]
        constructor
        · rw [List.getElem_reverse j.isLt]
          congr 1
          rw [hmod_i]
          omega
        · have hjp : (j.val + 1) % us.reverse.length < us.reverse.length :=
            Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
          rw [List.getElem_reverse hjp]
          congr 1
          rw [hmod_j]
          omega
      · have hi_lt : us.length - 1 < us.length := by omega
        refine ⟨⟨us.length - 1, hi_lt⟩, ?_⟩
        have hmod_i : (us.length - 1 + 1) % us.length = 0 := by
          have h1 : us.length - 1 + 1 = us.length := by omega
          rw [h1, Nat.mod_self]
        have hmod_j : (j.val + 1) % us.reverse.length = 0 := by
          have h1 : j.val + 1 = us.reverse.length := by omega
          rw [h1, Nat.mod_self]
        simp only [Prod.mk.injEq]
        constructor
        · rw [List.getElem_reverse j.isLt]
          congr 1
          rw [hmod_i]
          omega
        · have hjp : (j.val + 1) % us.reverse.length < us.reverse.length :=
            Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)
          rw [List.getElem_reverse hjp]
          congr 1
          rw [hmod_j]
          omega

  let ρ_tri : AnnTri3 → AnnTri3 := fun t => (t.1, t.2.2, t.2.1)
  let sgRevSurf : List AnnTri3 → List AnnTri3 := fun K => K.map ρ_tri
  have hρ_invol : Function.LeftInverse ρ_tri ρ_tri := fun _ => rfl
  have hρ_inj : Function.Injective ρ_tri := hρ_invol.injective
  have hρ_vertSet : ∀ t : AnnTri3,
      ({(ρ_tri t).1, (ρ_tri t).2.1, (ρ_tri t).2.2} : Set R3) = {t.1, t.2.1, t.2.2} := by
    intro t; dsimp only [ρ_tri]; rw [Set.pair_comm t.2.2 t.2.1]
  have hρ_triSet : ∀ t : AnnTri3, annTriSet (ρ_tri t) = annTriSet t := by
    intro t; unfold annTriSet; rw [hρ_vertSet t]
  have hRev_dirPerm : ∀ K : List AnnTri3,
      (annDirEdges (sgRevSurf K)).Perm ((annDirEdges K).map Prod.swap) := by
    intro K
    induction K with
    | nil => simp [sgRevSurf, annDirEdges]
    | cons t ts ih =>
      simp only [sgRevSurf, List.map_cons, annDirEdges, List.flatMap_cons, List.map_append]
      refine List.Perm.append ?_ ih
      simpa [ρ_tri, Prod.swap] using List.reverse_perm [(t.2.1, t.1), (t.2.2, t.2.1), (t.1, t.2.2)]
  have hRev_linkMap : ∀ (K : List AnnTri3) (v : R3),
      (∀ t ∈ K, t.2.1 ≠ t.2.2) →
      annLinkArrows (sgRevSurf K) v = (annLinkArrows K v).map Prod.swap := by
    intro K v hNe
    let f_lk : AnnTri3 → Option (R3 × R3) := fun t =>
      if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
      else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
      else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
      else none
    change (K.map ρ_tri).filterMap f_lk = (K.filterMap f_lk).map Prod.swap
    induction K with
    | nil => rfl
    | cons t ts ih =>
      have ht_ne : t.2.1 ≠ t.2.2 := hNe t List.mem_cons_self
      have hts_ne : ∀ t' ∈ ts, t'.2.1 ≠ t'.2.2 :=
        fun t' ht' => hNe t' (List.mem_cons_of_mem t ht')
      have hHead : f_lk (ρ_tri t) = (f_lk t).map Prod.swap := by
        dsimp only [f_lk, ρ_tri]
        by_cases hv1 : v = t.1
        · rw [@decide_eq_true _ (Classical.propDecidable _) hv1]; rfl
        · rw [@decide_eq_false _ (Classical.propDecidable _) hv1]
          by_cases hv2 : v = t.2.1
          · have hv3 : v ≠ t.2.2 := by rw [hv2]; exact ht_ne
            rw [@decide_eq_true _ (Classical.propDecidable _) hv2,
                @decide_eq_false _ (Classical.propDecidable _) hv3]; rfl
          · rw [@decide_eq_false _ (Classical.propDecidable _) hv2]
            by_cases hv3 : v = t.2.2
            · rw [@decide_eq_true _ (Classical.propDecidable _) hv3]; rfl
            · rw [@decide_eq_false _ (Classical.propDecidable _) hv3]; rfl
      simp only [List.map_cons, List.filterMap_cons, hHead]
      cases f_lk t with
      | none => exact ih hts_ne
      | some e => exact congrArg (e.swap :: ·) (ih hts_ne)

  have hRevSurf_invariants : ∀ K : List AnnTri3, IsBdrySeparatedSurf K →
      IsBdrySeparatedSurf (sgRevSurf K) ∧
      annSurfCarrier (sgRevSurf K) = annSurfCarrier K ∧
      annBdryCarrier (sgRevSurf K) = annBdryCarrier K ∧
      annNegTwoChi (sgRevSurf K) = annNegTwoChi K ∧
      (∀ v : R3, v ∈ annSurfVerts (sgRevSurf K) ↔ v ∈ annSurfVerts K) ∧
      (annBdryEdges (sgRevSurf K)).Perm ((annBdryEdges K).map Prod.swap) := by
    intro K ⟨hK_ne, ⟨hK_nodup, hDir_nodup, hNonColl, hConf, hFan⟩, hSep_K⟩
    have hNe_rev : sgRevSurf K ≠ [] := by
      cases K with
      | nil => exact False.elim (hK_ne rfl)
      | cons _ _ => intro h; cases h
    have hNodup_rev : (sgRevSurf K).Nodup := hK_nodup.map hρ_inj
    have hCar_rev : annSurfCarrier (sgRevSurf K) = annSurfCarrier K := by
      ext y
      simp only [annSurfCarrier, sgRevSurf, List.mem_map]
      exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hy⟩ => ⟨t, ht, by rwa [hρ_triSet t] at hy⟩,
             fun ⟨t, ht, hy⟩ => ⟨ρ_tri t, ⟨t, ht, rfl⟩, by rwa [hρ_triSet t]⟩⟩
    have hVerts_rev : ∀ v : R3, v ∈ annSurfVerts (sgRevSurf K) ↔ v ∈ annSurfVerts K := by
      intro v
      simp only [annSurfVerts, sgRevSurf, ρ_tri, List.mem_dedup, List.mem_flatMap, List.mem_map,
        List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hv⟩ =>
               ⟨t, ht, hv.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))⟩,
             fun ⟨t, ht, hv⟩ =>
               ⟨(t.1, t.2.2, t.2.1), ⟨t, ht, rfl⟩,
                 hv.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))⟩⟩
    have hPerm_dir := hRev_dirPerm K
    have hDir_nodup_rev : (annDirEdges (sgRevSurf K)).Nodup :=
      hPerm_dir.nodup_iff.mpr (hDir_nodup.map Prod.swap_injective)
    have hDir_mem_rev : ∀ e : R3 × R3,
        e ∈ annDirEdges (sgRevSurf K) ↔ (e.2, e.1) ∈ annDirEdges K := by
      intro e
      rw [hPerm_dir.mem_iff, List.mem_map]
      constructor
      · rintro ⟨e₀, he₀, hEq⟩
        have hEq' : (e.2, e.1) = e₀ := by
          calc (e.2, e.1) = e.swap := rfl
            _ = e₀.swap.swap := by rw [← hEq]
            _ = e₀ := Prod.swap_swap e₀
        rwa [hEq']
      · intro he; exact ⟨(e.2, e.1), he, rfl⟩
    have hPerm_bdry : (annBdryEdges (sgRevSurf K)).Perm ((annBdryEdges K).map Prod.swap) := by
      let p_rev : R3 × R3 → Bool := fun e =>
        @decide ((e.2, e.1) ∉ annDirEdges (sgRevSurf K)) (Classical.propDecidable _)
      let p_K : R3 × R3 → Bool := fun e =>
        @decide ((e.2, e.1) ∉ annDirEdges K) (Classical.propDecidable _)
      have h1 : (annBdryEdges (sgRevSurf K)).Perm
          (((annDirEdges K).map Prod.swap).filter p_rev) :=
        hPerm_dir.filter p_rev
      have h2 : ((annDirEdges K).map Prod.swap).filter p_rev =
          ((annDirEdges K).filter (p_rev ∘ Prod.swap)).map Prod.swap :=
        List.filter_map
      have h3 : (p_rev ∘ Prod.swap) = p_K := by
        funext e
        simp only [Function.comp_apply, p_rev, p_K, Prod.fst_swap, Prod.snd_swap, Prod.mk.eta,
          decide_eq_decide]
        exact not_congr (hDir_mem_rev e)
      rw [h2, h3] at h1
      exact h1
    have hBdry_mem_rev : ∀ e : R3 × R3,
        e ∈ annBdryEdges (sgRevSurf K) ↔ (e.2, e.1) ∈ annBdryEdges K := by
      intro e
      rw [hPerm_bdry.mem_iff, List.mem_map]
      constructor
      · rintro ⟨e₀, he₀, hEq⟩
        have hEq' : (e.2, e.1) = e₀ := by
          calc (e.2, e.1) = e.swap := rfl
            _ = e₀.swap.swap := by rw [← hEq]
            _ = e₀ := Prod.swap_swap e₀
        rwa [hEq']
      · intro he; exact ⟨(e.2, e.1), he, rfl⟩
    have hBdryCar_rev : annBdryCarrier (sgRevSurf K) = annBdryCarrier K := by
      ext y
      simp only [annBdryCarrier]
      exact ⟨fun ⟨e, he, hy⟩ =>
               ⟨(e.2, e.1), (hBdry_mem_rev e).mp he, by rwa [segment_symm ℝ e.2 e.1]⟩,
             fun ⟨e, he, hy⟩ =>
               ⟨(e.2, e.1), (hBdry_mem_rev (e.2, e.1)).mpr he, by rwa [segment_symm ℝ e.2 e.1]⟩⟩
    have hNe23 : ∀ t ∈ K, t.2.1 ≠ t.2.2 :=
      fun t ht => (hTriVerts_dist t (hNonColl t ht)).2.1
    have hNonColl_rev : ∀ t' ∈ sgRevSurf K, ¬ Collinear ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
      intro t' ht'
      rcases List.mem_map.mp ht' with ⟨t, ht, rfl⟩
      rw [hρ_vertSet t]
      exact hNonColl t ht
    have hConf_rev : ∀ t₁' ∈ sgRevSurf K, ∀ t₂' ∈ sgRevSurf K,
        annTriSet t₁' ∩ annTriSet t₂' =
          convexHull ℝ (({t₁'.1, t₁'.2.1, t₁'.2.2} : Set R3) ∩
            ({t₂'.1, t₂'.2.1, t₂'.2.2} : Set R3)) := by
      intro t₁' ht₁' t₂' ht₂'
      rcases List.mem_map.mp ht₁' with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp ht₂' with ⟨t₂, ht₂, rfl⟩
      rw [hρ_triSet t₁, hρ_triSet t₂, hρ_vertSet t₁, hρ_vertSet t₂]
      exact hConf t₁ ht₁ t₂ ht₂
    have hFan_rev : ∀ v ∈ annSurfVerts (sgRevSurf K),
        IsValidVertexFan (annLinkArrows (sgRevSurf K) v) v := by
      intro v hv_rev
      obtain ⟨us, hus_nodup, hv_not_us, hBranch⟩ := hFan v ((hVerts_rev v).mp hv_rev)
      rw [hRev_linkMap K v hNe23]
      refine ⟨us.reverse, List.nodup_reverse.mpr hus_nodup,
        fun hmem => hv_not_us (List.mem_reverse.mp hmem), ?_⟩
      let n : ℕ := us.length
      have hlen_rev : us.reverse.length = n := List.length_reverse
      rcases hBranch with ⟨h3, hPerm_cyc⟩ | ⟨h2, hPerm_lin⟩
      · left
        exact ⟨by rw [hlen_rev]; exact h3,
          (hPerm_cyc.map Prod.swap).trans (hCycleRevSwap us h3 hus_nodup)⟩
      · right
        refine ⟨by rw [hlen_rev]; exact h2, ?_⟩
        refine (hPerm_lin.map Prod.swap).trans ?_
        rw [List.map_map]
        let L_lhs := (List.finRange (n - 1)).map (fun i : Fin (n - 1) =>
          (us[i.val + 1]'(by omega), us[i.val]'(by omega)))
        let L_rhs := (List.finRange (us.reverse.length - 1)).map
          (fun j : Fin (us.reverse.length - 1) =>
            (us.reverse[j.val]'(by omega), us.reverse[j.val + 1]'(by omega)))
        change L_lhs.Perm L_rhs
        have hNodup_lhs : L_lhs.Nodup := by
          refine (List.nodup_finRange (n - 1)).map ?_
          intro i₁ i₂ hEq
          exact Fin.ext ((hus_nodup.getElem_inj_iff).mp (congrArg Prod.snd hEq))
        have hNodup_rhs : L_rhs.Nodup := by
          refine (List.nodup_finRange (us.reverse.length - 1)).map ?_
          intro j₁ j₂ hEq
          exact Fin.ext (((List.nodup_reverse.mpr hus_nodup).getElem_inj_iff).mp
            (congrArg Prod.fst hEq))
        rw [List.perm_ext_iff_of_nodup hNodup_lhs hNodup_rhs]
        intro a
        simp only [L_lhs, L_rhs, List.mem_map, List.mem_finRange, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          let j_val : ℕ := n - 2 - i.val
          have hj_lt : j_val < us.reverse.length - 1 := by rw [hlen_rev]; omega
          refine ⟨⟨j_val, hj_lt⟩, ?_⟩
          have hj0 : j_val < us.reverse.length := by rw [hlen_rev]; omega
          have hj1 : j_val + 1 < us.reverse.length := by rw [hlen_rev]; omega
          simp only [Prod.mk.injEq]
          exact ⟨by rw [List.getElem_reverse hj0]; congr 1; omega,
                 by rw [List.getElem_reverse hj1]; congr 1; omega⟩
        · rintro ⟨j, rfl⟩
          let i_val : ℕ := n - 2 - j.val
          have hi_lt : i_val < n - 1 := by have := j.isLt; omega
          refine ⟨⟨i_val, hi_lt⟩, ?_⟩
          have hj0 : j.val < us.reverse.length := by have := j.isLt; omega
          have hj1 : j.val + 1 < us.reverse.length := by have := j.isLt; omega
          simp only [Prod.mk.injEq]
          exact ⟨by rw [List.getElem_reverse hj0]; congr 1; omega,
                 by rw [List.getElem_reverse hj1]; congr 1; omega⟩
    have hOri_rev : IsOrientedTriSurf2 (sgRevSurf K) :=
      ⟨hNodup_rev, hDir_nodup_rev, hNonColl_rev, hConf_rev, hFan_rev⟩
    have hSep_rev : IsBdrySeparatedSurf (sgRevSurf K) := by
      refine ⟨hNe_rev, hOri_rev, ?_⟩
      intro τ' hτ'
      rcases List.mem_map.mp hτ' with ⟨τ, hτ, rfl⟩
      obtain ⟨hτ1, hτ_inter, hτ_iff⟩ := hSep_K τ hτ
      dsimp only [ρ_tri]
      rw [hBdryCar_rev, hρ_triSet (τ.1, τ.2.1, τ.2.2), Set.pair_comm τ.2.2 τ.2.1,
          hBdry_mem_rev (τ.2.2, τ.2.1)]
      exact ⟨hτ1, hτ_inter, hτ_iff.trans and_comm⟩
    have hChi_rev : annNegTwoChi (sgRevSurf K) = annNegTwoChi K := by
      have hLen_T : (sgRevSurf K).length = K.length := List.length_map _
      have hLen_B : (annBdryEdges (sgRevSurf K)).length = (annBdryEdges K).length := by
        rw [hPerm_bdry.length_eq, List.length_map]
      have hPerm_V : (annSurfVerts (sgRevSurf K)).Perm (annSurfVerts K) := by
        rw [List.perm_ext_iff_of_nodup (hSurfVerts_nodup _) (hSurfVerts_nodup _)]
        exact hVerts_rev
      unfold annNegTwoChi
      rw [hLen_T, hLen_B, hPerm_V.length_eq]
    exact ⟨hSep_rev, hCar_rev, hBdryCar_rev, hChi_rev, hVerts_rev, hPerm_bdry⟩

  
  have hFilterPartitionLen : ∀ (p_b : R3 × R3 → Bool) (xs : List (R3 × R3)),
      xs.length = (xs.filter p_b).length + (xs.filter (fun x => !p_b x)).length := by
    intro p_b xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases hp : p_b x <;> simp [hp] <;> omega

  
  let L_in' := slitFanSeamSurf S_seam V_seam L_in
  have hLin'_eq_sg : L_in' = sgFanSeamByPts S_seam V_seam L_in :=
    hSlitEqSg S_seam V_seam L_in hNodup_V hSub_V hSep_in.2.1.2.2.1 hIn_in_V
  obtain ⟨hSep_in_sg, hCar_in_sg, hBdry_in_sg, hVerts_in_sg, hBEdges_in_sg, hSEdges_in_sg⟩ :=
    seam_glue_insert_pts_bdry_sep_refinement S_seam B_in V_seam L_in
      hClosed_S hCl_in hDisj_in hSep_in hBdry_in hSub_V
  have hSep_in' : IsBdrySeparatedSurf L_in' := hLin'_eq_sg.symm ▸ hSep_in_sg
  have hCar_in' : annSurfCarrier L_in' = annSurfCarrier L_in := hLin'_eq_sg.symm ▸ hCar_in_sg
  have hBdry_in' : annBdryCarrier L_in' = S_seam ∪ B_in :=
    (hLin'_eq_sg.symm ▸ hBdry_in_sg).trans hBdry_in
  have hChi_in' : annNegTwoChi L_in' = annNegTwoChi L_in := by
    rw [hLin'_eq_sg]
    exact hSgInsertChi S_seam B_in V_seam L_in hClosed_S hCl_in hDisj_in hSep_in hBdry_in hSub_V
  have hBEdges_in' : ∀ e' : R3 × R3,
      (e' ∈ annBdryEdges L_in' ∧ e'.1 ∈ B_in) ↔ (e' ∈ annBdryEdges L_in ∧ e'.1 ∈ B_in) :=
    hLin'_eq_sg.symm ▸ hBEdges_in_sg
  have hVerts_in' : ∀ v : R3, (v ∈ annSurfVerts L_in' ∧ v ∈ S_seam) ↔ v ∈ V_seam := by
    intro v
    rw [hLin'_eq_sg, hVerts_in_sg v]
    exact ⟨fun h => h.elim id (fun ⟨hv, hS⟩ => hIn_in_V v hv hS), Or.inl⟩
  have hAff_in' : ∀ e' ∈ annBdryEdges L_in', e'.1 ∈ S_seam →
      HasSquareEdgeAffSide h_tilde_inv p r_seam e' := by
    intro e' he' he'1
    rw [hLin'_eq_sg] at he'
    obtain ⟨e, he, he1_S, α₁, hα₁, α₂, hα₂, he'1_eq, he'2_eq, hSeg⟩ :=
      hSEdges_in_sg e' he' he'1
    exact hAffSubseg (hAff_in e he he1_S) hα₁ hα₂ he'1_eq he'2_eq hSeg

  let L_out_f := sgFanSeamByPts S_seam V_seam L_out
  obtain ⟨hSep_out_f, hCar_out_f, hBdry_out_f_raw, hVerts_out_f_raw, hBEdges_out_f, hSEdges_out_f⟩ :=
    seam_glue_insert_pts_bdry_sep_refinement S_seam B_out V_seam L_out
      hClosed_S hCl_out hDisj_out hSep_out hBdry_out hSub_V
  have hBdry_out_f : annBdryCarrier L_out_f = S_seam ∪ B_out := hBdry_out_f_raw.trans hBdry_out
  have hChi_out_f : annNegTwoChi L_out_f = annNegTwoChi L_out :=
    hSgInsertChi S_seam B_out V_seam L_out hClosed_S hCl_out hDisj_out hSep_out hBdry_out hSub_V
  have hVerts_out_f : ∀ v : R3, (v ∈ annSurfVerts L_out_f ∧ v ∈ S_seam) ↔ v ∈ V_seam := by
    intro v
    rw [hVerts_out_f_raw v]
    exact ⟨fun h => h.elim id (fun ⟨hv, hS⟩ => hOut_in_V v hv hS), Or.inl⟩
  have hAff_out_f : ∀ e' ∈ annBdryEdges L_out_f, e'.1 ∈ S_seam →
      HasSquareEdgeAffSide h_tilde_inv p r_seam e' := by
    intro e' he' he'1
    obtain ⟨e, he, he1_S, α₁, hα₁, α₂, hα₂, he'1_eq, he'2_eq, hSeg⟩ :=
      hSEdges_out_f e' he' he'1
    exact hAffSubseg (hAff_out e he he1_S) hα₁ hα₂ he'1_eq he'2_eq hSeg

  let C₀ := sgOrderSeamVerts h_tilde_inv p r_seam V_seam
  let pred_S : R3 × R3 → Bool := fun e => @decide (e.1 ∈ S_seam) (Classical.propDecidable _)
  obtain ⟨hLen_C₀, hNodup_C₀, hMem_C₀, hDich_in'⟩ :=
    seam_glue_square_perim_cycle_and_dichotomy h_tilde h_tilde_inv p s_seam r_seam
      B_in V_seam L_in' hCont_ht hLeft_ht hr_seam hCl_in hDisj_in
      hNodup_V hSub_V hCorners_V hSep_in' hBdry_in' hVerts_in' hAff_in'
  obtain ⟨_, _, _, hDich_out_f⟩ :=
    seam_glue_square_perim_cycle_and_dichotomy h_tilde h_tilde_inv p s_seam r_seam
      B_out V_seam L_out_f hCont_ht hLeft_ht hr_seam hCl_out hDisj_out
      hNodup_V hSub_V hCorners_V hSep_out_f hBdry_out_f hVerts_out_f hAff_out_f

  have hRev_seamFilter_out :
      ((annBdryEdges (sgRevSurf L_out_f)).filter pred_S).Perm
        (((annBdryEdges L_out_f).filter pred_S).map Prod.swap) := by
    obtain ⟨_, _, _, _, _, hPerm_b⟩ := hRevSurf_invariants L_out_f hSep_out_f
    have h1 := hPerm_b.filter pred_S
    rw [List.filter_map] at h1
    have hCongr : (annBdryEdges L_out_f).filter (pred_S ∘ Prod.swap) =
        (annBdryEdges L_out_f).filter pred_S := by
      refine List.filter_congr fun e he => ?_
      have he_seg : segment ℝ e.1 e.2 ⊆ S_seam ∪ B_out := by
        rw [← hBdry_out_f]
        exact fun z hz => ⟨e, he, hz⟩
      simp only [Function.comp_apply, pred_S, Prod.fst_swap, decide_eq_decide]
      exact ⟨fun he2 => hSegLeftOfDisjClosed hClosed_S hCl_out hDisj_out he_seg
               (right_mem_segment ℝ e.1 e.2) he2 (left_mem_segment ℝ e.1 e.2),
             fun he1 => hSegLeftOfDisjClosed hClosed_S hCl_out hDisj_out he_seg
               (left_mem_segment ℝ e.1 e.2) he1 (right_mem_segment ℝ e.1 e.2)⟩
    rwa [hCongr] at h1

  have hRevOut_prov : ∀ e' ∈ annBdryEdges (sgRevSurf L_out_f), e'.1 ∈ B_out →
      e' ∈ annBdryEdges L_out ∨ (e'.2, e'.1) ∈ annBdryEdges L_out := by
    obtain ⟨_, _, _, _, _, hPerm_r⟩ := hRevSurf_invariants L_out_f hSep_out_f
    intro e' he' he'B
    rcases List.mem_map.mp (hPerm_r.mem_iff.mp he') with ⟨e₀, he₀, hEq⟩
    have he₀_eq : e₀ = (e'.2, e'.1) := by
      calc e₀ = e₀.swap.swap := (Prod.swap_swap e₀).symm
        _ = e'.swap := by rw [hEq]
        _ = (e'.2, e'.1) := rfl
    rw [he₀_eq] at he₀
    have he_seg : segment ℝ e'.2 e'.1 ⊆ B_out ∪ S_seam := by
      rw [Set.union_comm, ← hBdry_out_f]
      exact fun z hz => ⟨(e'.2, e'.1), he₀, hz⟩
    have he'2_B : e'.2 ∈ B_out :=
      hSegLeftOfDisjClosed hCl_out hClosed_S hDisj_out.symm he_seg
        (right_mem_segment ℝ e'.2 e'.1) he'B (left_mem_segment ℝ e'.2 e'.1)
    exact Or.inr (((hBEdges_out_f (e'.2, e'.1)).mp ⟨he₀, he'2_B⟩).1)

  
  have hAlignedPair : ∃ (C_aligned : List R3) (L_out' : List AnnTri3),
      4 ≤ C_aligned.length ∧
      C_aligned.Nodup ∧
      (∀ v : R3, v ∈ C_aligned ↔ v ∈ V_seam) ∧
      ((annBdryEdges L_in').filter pred_S).Perm (sgCycleDirEdges C_aligned) ∧
      IsBdrySeparatedSurf L_out' ∧
      annSurfCarrier L_out' = annSurfCarrier L_out ∧
      annBdryCarrier L_out' = S_seam ∪ B_out ∧
      annNegTwoChi L_out' = annNegTwoChi L_out ∧
      (∀ v ∈ annSurfVerts L_out', v ∈ S_seam → v ∈ C_aligned) ∧
      ((annBdryEdges L_out').filter pred_S).Perm ((sgCycleDirEdges C_aligned).map Prod.swap) ∧
      (∀ e' ∈ annBdryEdges L_out', e'.1 ∈ B_out →
        e' ∈ annBdryEdges L_out ∨ (e'.2, e'.1) ∈ annBdryEdges L_out) := by
    obtain ⟨hSep_r, hCar_r, hBdry_r, hChi_r, hVerts_r, _⟩ :=
      hRevSurf_invariants L_out_f hSep_out_f
    rcases hDich_in' with hIn_fwd | hIn_bwd
    · rcases hDich_out_f with hOut_fwd | hOut_bwd
      · refine ⟨C₀, sgRevSurf L_out_f, hLen_C₀, hNodup_C₀, hMem_C₀, hIn_fwd,
          hSep_r, hCar_r.trans hCar_out_f, hBdry_r.trans hBdry_out_f, hChi_r.trans hChi_out_f,
          fun v hv hS => (hMem_C₀ v).mpr ((hVerts_out_f v).mp ⟨(hVerts_r v).mp hv, hS⟩),
          hRev_seamFilter_out.trans (hOut_fwd.map Prod.swap),
          hRevOut_prov⟩
      · refine ⟨C₀, L_out_f, hLen_C₀, hNodup_C₀, hMem_C₀, hIn_fwd,
          hSep_out_f, hCar_out_f, hBdry_out_f, hChi_out_f,
          fun v hv hS => (hMem_C₀ v).mpr ((hVerts_out_f v).mp ⟨hv, hS⟩),
          hOut_bwd,
          fun e' he' he'B => Or.inl (((hBEdges_out_f e').mp ⟨he', he'B⟩).1)⟩
    · have hSwapC₀ : ((sgCycleDirEdges C₀).map Prod.swap).Perm (sgCycleDirEdges C₀.reverse) :=
        hCycleRevSwap C₀ (Nat.le_trans (by decide : 3 ≤ 4) hLen_C₀) hNodup_C₀
      have hC₀_to_revSwap : (sgCycleDirEdges C₀).Perm
          ((sgCycleDirEdges C₀.reverse).map Prod.swap) := by
        have h := hSwapC₀.map Prod.swap
        rwa [hSwapMapInvol] at h
      have hMem_Crev : ∀ v : R3, v ∈ C₀.reverse ↔ v ∈ V_seam :=
        fun v => List.mem_reverse.trans (hMem_C₀ v)
      rcases hDich_out_f with hOut_fwd | hOut_bwd
      · refine ⟨C₀.reverse, L_out_f, by rw [List.length_reverse]; exact hLen_C₀,
          List.nodup_reverse.mpr hNodup_C₀, hMem_Crev, hIn_bwd.trans hSwapC₀,
          hSep_out_f, hCar_out_f, hBdry_out_f, hChi_out_f,
          fun v hv hS => (hMem_Crev v).mpr ((hVerts_out_f v).mp ⟨hv, hS⟩),
          hOut_fwd.trans hC₀_to_revSwap,
          fun e' he' he'B => Or.inl (((hBEdges_out_f e').mp ⟨he', he'B⟩).1)⟩
      · have hRevOut_fwd : ((annBdryEdges (sgRevSurf L_out_f)).filter pred_S).Perm
            (sgCycleDirEdges C₀) := by
          have h := hOut_bwd.map Prod.swap
          rw [hSwapMapInvol] at h
          exact hRev_seamFilter_out.trans h
        refine ⟨C₀.reverse, sgRevSurf L_out_f, by rw [List.length_reverse]; exact hLen_C₀,
          List.nodup_reverse.mpr hNodup_C₀, hMem_Crev, hIn_bwd.trans hSwapC₀,
          hSep_r, hCar_r.trans hCar_out_f, hBdry_r.trans hBdry_out_f, hChi_r.trans hChi_out_f,
          fun v hv hS => (hMem_Crev v).mpr ((hVerts_out_f v).mp ⟨(hVerts_r v).mp hv, hS⟩),
          hRevOut_fwd.trans hC₀_to_revSwap,
          hRevOut_prov⟩

  obtain ⟨C_aligned, L_out', hLen_Ca, hNodup_Ca, hMem_Ca, hCyc_in',
    hSep_out', hCar_out', hBdry_out', hChi_out', hVerts_out', hCyc_out', hProv_out'⟩ :=
    hAlignedPair

  have hConn_in' : IsPreconnected (annSurfCarrier L_in') := by rwa [hCar_in']
  have hConn_out' : IsPreconnected (annSurfCarrier L_out') := by rwa [hCar_out']
  have hSub_Ca : ∀ q ∈ C_aligned, q ∈ S_seam := fun q hq => hSub_V q ((hMem_Ca q).mp hq)
  have hVerts_in'_Ca : ∀ v ∈ annSurfVerts L_in', v ∈ S_seam → v ∈ C_aligned :=
    fun v hv hS => (hMem_Ca v).mpr ((hVerts_in' v).mp ⟨hv, hS⟩)

  
  let φ : R3 → ℝ := fun z => σ * (h_tilde_inv z 0 - s_seam)
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hPhi_in' : ∀ z ∈ annSurfCarrier L_in', φ z ≤ 0 ∧ (φ z = 0 ↔ z ∈ S_seam) := by
    intro z hz
    rw [hCar_in'] at hz
    refine ⟨?_, ?_⟩
    · rcases hSub_in hz with ⟨x, hx_le, rfl⟩
      change σ * x 0 ≤ σ * s_seam at hx_le
      dsimp only [φ]
      rw [hLeft_ht]
      linarith
    · dsimp only [φ]
      rw [mul_eq_zero, or_iff_right hσ_ne, sub_eq_zero]
      exact hSeam_in z hz
  have hPhi_out' : ∀ z ∈ annSurfCarrier L_out', 0 ≤ φ z ∧ (φ z = 0 ↔ z ∈ S_seam) := by
    intro z hz
    rw [hCar_out'] at hz
    refine ⟨?_, ?_⟩
    · rcases hSub_out hz with ⟨x, hx_ge, rfl⟩
      change σ * s_seam ≤ σ * x 0 at hx_ge
      dsimp only [φ]
      rw [hLeft_ht]
      linarith
    · dsimp only [φ]
      rw [mul_eq_zero, or_iff_right hσ_ne, sub_eq_zero]
      exact hSeam_out z hz

  obtain ⟨hSep_glue, hConn_glue, hCar_glue, hBdry_glue, hEdges_glue⟩ :=
    seam_glue_matched_cycle_amalgamation φ S_seam B_in B_out C_aligned L_in' L_out'
      hClosed_S hCl_in hCl_out hDisj_in hDisj_out
      hLen_Ca hNodup_Ca hSub_Ca
      hSep_in' hConn_in' hBdry_in' hVerts_in'_Ca
      hSep_out' hConn_out' hBdry_out' hVerts_out'
      hPhi_in' hPhi_out' hCyc_in' hCyc_out'

  
  have hChi_glue : annNegTwoChi (L_in' ++ L_out') = annNegTwoChi L_in' + annNegTwoChi L_out' := by
    let M : ℕ := C_aligned.length
    have hLen_cyc : (sgCycleDirEdges C_aligned).length = M := by
      unfold sgCycleDirEdges; simp [M]
    let B_rem₁ := (annBdryEdges L_in').filter (fun e => !pred_S e)
    let B_rem₂ := (annBdryEdges L_out').filter (fun e => !pred_S e)
    have hLen_B1 : (annBdryEdges L_in').length = M + B_rem₁.length := by
      rw [hFilterPartitionLen pred_S (annBdryEdges L_in'), hCyc_in'.length_eq, hLen_cyc]
    have hLen_B2 : (annBdryEdges L_out').length = M + B_rem₂.length := by
      rw [hFilterPartitionLen pred_S (annBdryEdges L_out'), hCyc_out'.length_eq,
          List.length_map, hLen_cyc]
    have hPhi_neg_of_Brem1 : ∀ e ∈ B_rem₁, φ e.1 < 0 := by
      intro e he
      obtain ⟨he_bdry, hnot_dec⟩ := List.mem_filter.mp he
      have he1_not_S : e.1 ∉ S_seam := by
        simpa [pred_S] using hnot_dec
      have he1_car : e.1 ∈ annSurfCarrier L_in' :=
        hSurfVerts_sub_carrier L_in' e.1
          (hDirEdge_verts L_in' e (List.mem_filter.mp he_bdry).1).1
      obtain ⟨hle, hiff⟩ := hPhi_in' e.1 he1_car
      exact lt_of_le_of_ne hle (fun h0 => he1_not_S (hiff.mp h0))
    have hPhi_pos_of_Brem2 : ∀ e ∈ B_rem₂, 0 < φ e.1 := by
      intro e he
      obtain ⟨he_bdry, hnot_dec⟩ := List.mem_filter.mp he
      have he1_not_S : e.1 ∉ S_seam := by
        simpa [pred_S] using hnot_dec
      have he1_car : e.1 ∈ annSurfCarrier L_out' :=
        hSurfVerts_sub_carrier L_out' e.1
          (hDirEdge_verts L_out' e (List.mem_filter.mp he_bdry).1).1
      obtain ⟨hge, hiff⟩ := hPhi_out' e.1 he1_car
      exact lt_of_le_of_ne hge (fun h0 => he1_not_S (hiff.mp h0.symm))
    have hNodup_Brem : (B_rem₁ ++ B_rem₂).Nodup := by
      rw [List.nodup_append]
      refine ⟨(hSep_in'.2.1.2.1.filter _).filter _, (hSep_out'.2.1.2.1.filter _).filter _, ?_⟩
      intro e₁ he₁ e₂ he₂ hEq
      rw [← hEq] at he₂
      linarith [hPhi_neg_of_Brem1 e₁ he₁, hPhi_pos_of_Brem2 e₁ he₂]
    have hPerm_B_glue : (annBdryEdges (L_in' ++ L_out')).Perm (B_rem₁ ++ B_rem₂) := by
      refine (List.perm_ext_iff_of_nodup (hSep_glue.2.1.2.1.filter _) hNodup_Brem).mpr ?_
      intro e
      rw [List.mem_append]
      constructor
      · intro he_g
        rcases hEdges_glue e he_g with ⟨he1, he1_Bin⟩ | ⟨he2, he1_Bout⟩
        · left
          refine List.mem_filter.mpr ⟨he1, ?_⟩
          have hnotS : e.1 ∉ S_seam := fun hS => Set.disjoint_left.mp hDisj_in hS he1_Bin
          simpa [pred_S] using hnotS
        · right
          refine List.mem_filter.mpr ⟨he2, ?_⟩
          have hnotS : e.1 ∉ S_seam := fun hS => Set.disjoint_left.mp hDisj_out hS he1_Bout
          simpa [pred_S] using hnotS
      · rintro (he1 | he2)
        · have hneg := hPhi_neg_of_Brem1 e he1
          obtain ⟨he_bdry1, _⟩ := List.mem_filter.mp he1
          obtain ⟨he_dir1, hrev_dec1⟩ := List.mem_filter.mp he_bdry1
          have hrev_not1 : (e.2, e.1) ∉ annDirEdges L_in' :=
            @of_decide_eq_true _ (Classical.propDecidable _) hrev_dec1
          have hrev_not2 : (e.2, e.1) ∉ annDirEdges L_out' := by
            intro hrev2
            have he1_car2 : e.1 ∈ annSurfCarrier L_out' :=
              hSurfVerts_sub_carrier L_out' e.1 (hDirEdge_verts L_out' (e.2, e.1) hrev2).2
            linarith [(hPhi_out' e.1 he1_car2).1]
          refine List.mem_filter.mpr ⟨?_, @decide_eq_true _ (Classical.propDecidable _) ?_⟩
          · unfold annDirEdges at he_dir1 ⊢
            rw [List.flatMap_append]
            exact List.mem_append_left _ he_dir1
          · unfold annDirEdges
            rw [List.flatMap_append, List.mem_append]
            rintro (h1 | h2)
            · exact hrev_not1 h1
            · exact hrev_not2 h2
        · have hpos := hPhi_pos_of_Brem2 e he2
          obtain ⟨he_bdry2, _⟩ := List.mem_filter.mp he2
          obtain ⟨he_dir2, hrev_dec2⟩ := List.mem_filter.mp he_bdry2
          have hrev_not2 : (e.2, e.1) ∉ annDirEdges L_out' :=
            @of_decide_eq_true _ (Classical.propDecidable _) hrev_dec2
          have hrev_not1 : (e.2, e.1) ∉ annDirEdges L_in' := by
            intro hrev1
            have he1_car1 : e.1 ∈ annSurfCarrier L_in' :=
              hSurfVerts_sub_carrier L_in' e.1 (hDirEdge_verts L_in' (e.2, e.1) hrev1).2
            linarith [(hPhi_in' e.1 he1_car1).1]
          refine List.mem_filter.mpr ⟨?_, @decide_eq_true _ (Classical.propDecidable _) ?_⟩
          · unfold annDirEdges at he_dir2 ⊢
            rw [List.flatMap_append]
            exact List.mem_append_right _ he_dir2
          · unfold annDirEdges
            rw [List.flatMap_append, List.mem_append]
            rintro (h1 | h2)
            · exact hrev_not1 h1
            · exact hrev_not2 h2
    have hLen_B_glue : (annBdryEdges (L_in' ++ L_out')).length = B_rem₁.length + B_rem₂.length := by
      rw [hPerm_B_glue.length_eq, List.length_append]

    let V₁ : Finset R3 := (annSurfVerts L_in').toFinset
    let V₂ : Finset R3 := (annSurfVerts L_out').toFinset
    let V_g : Finset R3 := (annSurfVerts (L_in' ++ L_out')).toFinset
    let C_set : Finset R3 := C_aligned.toFinset
    have hCard_V1 : V₁.card = (annSurfVerts L_in').length :=
      List.toFinset_card_of_nodup (hSurfVerts_nodup L_in')
    have hCard_V2 : V₂.card = (annSurfVerts L_out').length :=
      List.toFinset_card_of_nodup (hSurfVerts_nodup L_out')
    have hCard_Vg : V_g.card = (annSurfVerts (L_in' ++ L_out')).length :=
      List.toFinset_card_of_nodup (hSurfVerts_nodup (L_in' ++ L_out'))
    have hCard_C : C_set.card = M := List.toFinset_card_of_nodup hNodup_Ca
    have hVg_union : V_g = V₁ ∪ V₂ := by
      ext v
      simp only [V_g, V₁, V₂, Finset.mem_union, List.mem_toFinset, annSurfVerts,
        List.mem_dedup, List.flatMap_append, List.mem_append]
    have hV_inter : V₁ ∩ V₂ = C_set := by
      ext v
      simp only [V₁, V₂, C_set, Finset.mem_inter, List.mem_toFinset]
      constructor
      · rintro ⟨hv1, hv2⟩
        have h1 := hPhi_in' v (hSurfVerts_sub_carrier L_in' v hv1)
        have h2 := hPhi_out' v (hSurfVerts_sub_carrier L_out' v hv2)
        have hv_S : v ∈ S_seam := h1.2.mp (le_antisymm h1.1 h2.1)
        exact hVerts_in'_Ca v hv1 hv_S
      · intro hvC
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hvC
        have hr_pos : 0 < C_aligned.length := by omega
        let e_r : R3 × R3 :=
          (C_aligned[r]'hr, C_aligned[(r + 1) % C_aligned.length]'(Nat.mod_lt _ hr_pos))
        have her_cyc : e_r ∈ sgCycleDirEdges C_aligned := by
          unfold sgCycleDirEdges
          exact List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_finRange _, rfl⟩
        have her_in1 : e_r ∈ annBdryEdges L_in' :=
          (List.mem_filter.mp (hCyc_in'.symm.mem_iff.mp her_cyc)).1
        have her_in2 : e_r.swap ∈ annBdryEdges L_out' :=
          (List.mem_filter.mp (hCyc_out'.symm.mem_iff.mp (List.mem_map_of_mem her_cyc))).1
        exact ⟨(hDirEdge_verts L_in' e_r (List.mem_filter.mp her_in1).1).1,
               (hDirEdge_verts L_out' e_r.swap (List.mem_filter.mp her_in2).1).2⟩
    have hVerts_sum : (annSurfVerts (L_in' ++ L_out')).length + M =
        (annSurfVerts L_in').length + (annSurfVerts L_out').length := by
      have hCardEq := Finset.card_union_add_card_inter V₁ V₂
      rw [← hVg_union, hV_inter, hCard_Vg, hCard_C, hCard_V1, hCard_V2] at hCardEq
      exact hCardEq

    have hLen_T_glue : (L_in' ++ L_out').length = L_in'.length + L_out'.length :=
      List.length_append
    unfold annNegTwoChi
    rw [hLen_T_glue, hLen_B_glue, hLen_B1, hLen_B2]
    omega

  
  refine ⟨V_seam, L_out', ?_⟩
  dsimp only
  refine ⟨hSub_V, hSep_in', hCar_in', hBdry_in', hChi_in',
    fun e' he' he'B => ((hBEdges_in' e').mp ⟨he', he'B⟩).1,
    hSep_out', hConn_out', hCar_out', hBdry_out', hChi_out',
    hSep_glue, hConn_glue, ?_, hBdry_glue, ?_, ?_, ?_⟩
  · rw [hCar_glue, hCar_in', hCar_out']
  · rw [hChi_glue, hChi_in', hChi_out']
  · intro e' he'
    rcases hEdges_glue e' he' with ⟨he'1, he'Bin⟩ | ⟨he'2, he'Bout⟩
    · exact Or.inl ⟨((hBEdges_in' e').mp ⟨he'1, he'Bin⟩).1, he'Bin⟩
    · exact Or.inr ⟨hProv_out' e' he'2 he'Bout, he'Bout⟩
  · intro L_sub B_sub hCl_sub hDisj_sub hSep_sub hBdry_sub hVerts_sub _
    have hSub_in_V : ∀ v ∈ annSurfVerts L_sub, v ∈ S_seam → v ∈ V_seam :=
      fun v hv hS => hIn_in_V v (hVerts_sub v hv hS) hS
    have hSub_eq_sg : slitFanSeamSurf S_seam V_seam L_sub = sgFanSeamByPts S_seam V_seam L_sub :=
      hSlitEqSg S_seam V_seam L_sub hNodup_V hSub_V hSep_sub.2.1.2.2.1 hSub_in_V
    obtain ⟨hSep_sub_sg, hCar_sub_sg, hBdry_sub_sg, _, _, _⟩ :=
      seam_glue_insert_pts_bdry_sep_refinement S_seam B_sub V_seam L_sub
        hClosed_S hCl_sub hDisj_sub hSep_sub hBdry_sub hSub_V
    have hChi_sub_sg : annNegTwoChi (sgFanSeamByPts S_seam V_seam L_sub) = annNegTwoChi L_sub :=
      hSgInsertChi S_seam B_sub V_seam L_sub hClosed_S hCl_sub hDisj_sub hSep_sub hBdry_sub hSub_V
    rw [hSub_eq_sg]
    exact ⟨hSep_sub_sg, hCar_sub_sg, hBdry_sub_sg.trans hBdry_sub, hChi_sub_sg⟩

