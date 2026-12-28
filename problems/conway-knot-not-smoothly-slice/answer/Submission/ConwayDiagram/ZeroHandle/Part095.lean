import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1c_periodic_dual_star_fans_and_gauge : ∀ {N₂ : ℕ} (tris₂ : List (CombTri N₂))
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ × ℤ),
      IsFC1TPeriodicSqGeom tris₂ pFund sh₁ sh₂ →
      ∃ (usOf : Fin N₂ → List (Fin N₂))
        (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ × ℤ),
        IsFC1CPeriodicDualStarSys tris₂ pFund sh₁ sh₂ usOf shOf :=
by
  classical
  intro N₂ tris₂ pFund sh₁ sh₂ hPerGeom
  have hOri : IsClosedOriSurf2 N₂ tris₂ := hPerGeom.1
  have hTrisDist : ∀ t ∈ tris₂, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := hOri.2.2.2.1
  have hLinkEx := hOri.2.2.2.2.2.2.1
  have hpFundInj : Function.Injective pFund := hPerGeom.2.2.1
  have hpFundBox := hPerGeom.2.2.2.1
  have hTriGeom := hPerGeom.2.2.2.2.1
  have hTriConf := hPerGeom.2.2.2.2.2.1
  have hTriCover := hPerGeom.2.2.2.2.2.2

  
  have hAddZ2_zero : ∀ p : ℝ × ℝ, fc1tAddZ2 p (0, 0) = p := by
    intro p; ext <;> simp [fc1tAddZ2]
  have hAddZ2_add : ∀ (p : ℝ × ℝ) (a b : ℤ × ℤ),
      fc1tAddZ2 (fc1tAddZ2 p a) b = fc1tAddZ2 p (a.1 + b.1, a.2 + b.2) := by
    intro p a b; ext <;> simp [fc1tAddZ2] <;> ring
  have hAddZ2_sub_cancel : ∀ (p : ℝ × ℝ) (m : ℤ × ℤ),
      fc1tAddZ2 (fc1tAddZ2 p m) (-m.1, -m.2) = p := by
    intro p m; ext <;> simp [fc1tAddZ2]
  have hAddZ2_neg_cancel : ∀ (p : ℝ × ℝ) (m : ℤ × ℤ),
      fc1tAddZ2 (fc1tAddZ2 p (-m.1, -m.2)) m = p := by
    intro p m; ext <;> simp [fc1tAddZ2]
  have hAddZ2_combo : ∀ (A B C : ℝ × ℝ) (α₀ α₁ α₂ : ℝ) (m : ℤ × ℤ),
      α₀ + α₁ + α₂ = 1 →
      fc1tAddZ2 (α₀ • A + α₁ • B + α₂ • C) m =
        α₀ • fc1tAddZ2 A m + α₁ • fc1tAddZ2 B m + α₂ • fc1tAddZ2 C m := by
    intro A B C α₀ α₁ α₂ m hsum
    have hα₀ : α₀ = 1 - α₁ - α₂ := by linarith
    subst hα₀
    ext <;> simp [fc1tAddZ2] <;> ring

  have hTriHullBary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (q : ℝ × ℝ),
      q ∈ triHull2D T ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          q = α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2 := by
    intro T q
    constructor
    · intro hq
      let S_b : Set (ℝ × ℝ) := {x | ∃ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        x = α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2}
      have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ S_b := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S_b := by
        rintro x ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
               y ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, rfl⟩ a b ha hb hab
        refine ⟨a * α₀ + b * β₀, a * α₁ + b * β₁, a * α₂ + b * β₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
      have hConv := convex_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))
      have hA : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inl rfl)
      have hB : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      have hC : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
      rcases eq_or_lt_of_le (add_nonneg hα₁ hα₂) with hzero | hpos
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        subst h0; subst h1; subst h2
        simpa using hA
      · let s := α₁ + α₂
        have hs : 0 < s := hpos
        let w := (α₁ / s) • T.2.1 + (α₂ / s) • T.2.2
        have hw : w ∈ triHull2D T :=
          hConv hB hC (div_nonneg hα₁ (le_of_lt hs)) (div_nonneg hα₂ (le_of_lt hs))
            (by dsimp [s]; field_simp [ne_of_gt hs])
        have hcomb : α₀ • T.1 + s • w ∈ triHull2D T :=
          hConv hA hw hα₀ (le_of_lt hs) (by dsimp [s]; linarith)
        have heq : α₀ • T.1 + α₁ • T.2.1 + α₂ • T.2.2 = α₀ • T.1 + s • w := by
          dsimp [w]
          ext <;> simp <;> field_simp [ne_of_gt hs] <;> ring
        rwa [heq]

  let baryB : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun A B C x => det2D (x - A) (C - A) / det2D (B - A) (C - A)
  let baryC : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun A B C x => det2D (B - A) (x - A) / det2D (B - A) (C - A)
  let baryA : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun A B C x => 1 - baryB A B C x - baryC A B C x

  have hBaryProps : ∀ (A B C : ℝ × ℝ), det2D (B - A) (C - A) ≠ 0 →
      (A ≠ B ∧ B ≠ C ∧ C ≠ A) ∧
      (∀ x : ℝ × ℝ, baryA A B C x • A + baryB A B C x • B + baryC A B C x • C = x) ∧
      (∀ (α β γ : ℝ), α + β + γ = 1 →
        let x := α • A + β • B + γ • C
        baryA A B C x = α ∧ baryB A B C x = β ∧ baryC A B C x = γ) ∧
      (∀ x : ℝ × ℝ,
        det2D (B - C) (x - A) / det2D (B - A) (C - A) = baryB A B C x + baryC A B C x) ∧
      (∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
        baryA A B C (a • x + b • y) = a * baryA A B C x + b * baryA A B C y ∧
        baryB A B C (a • x + b • y) = a * baryB A B C x + b * baryB A B C y ∧
        baryC A B C (a • x + b • y) = a * baryC A B C x + b * baryC A B C y) := by
    intro A B C hD
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rintro rfl; apply hD; simp [det2D]
    · rintro rfl; apply hD; simp [det2D]; ring
    · rintro rfl; apply hD; simp [det2D]
    · intro x
      dsimp only [baryA, baryB, baryC]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hD] <;> simp [det2D] <;> ring
    · intro α β γ hsum
      have hα : α = 1 - β - γ := by linarith
      subst hα
      have hB_eq : baryB A B C ((1 - β - γ) • A + β • B + γ • C) = β := by
        dsimp only [baryB]
        have hnum : det2D (((1 - β - γ) • A + β • B + γ • C) - A) (C - A) =
            β * det2D (B - A) (C - A) := by simp [det2D]; ring
        rw [hnum, mul_div_cancel_right₀ β hD]
      have hC_eq : baryC A B C ((1 - β - γ) • A + β • B + γ • C) = γ := by
        dsimp only [baryC]
        have hnum : det2D (B - A) (((1 - β - γ) • A + β • B + γ • C) - A) =
            γ * det2D (B - A) (C - A) := by simp [det2D]; ring
        rw [hnum, mul_div_cancel_right₀ γ hD]
      exact ⟨by dsimp only [baryA]; rw [hB_eq, hC_eq], hB_eq, hC_eq⟩
    · intro x
      dsimp only [baryB, baryC]
      rw [← add_div]
      congr 1
      simp [det2D]; ring
    · intro x y a b hab
      have hb : b = 1 - a := by linarith
      subst hb
      refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [baryA, baryB, baryC, det2D]; simp; ring)

  have hAffZeroOnHull : ∀ (f : (ℝ × ℝ) → ℝ) (S : Set (ℝ × ℝ)),
      (∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 → f (a • x + b • y) = a * f x + b * f y) →
      (∀ z ∈ S, f z = 0) →
      ∀ q ∈ convexHull ℝ S, f q = 0 := by
    intro f S hAff hZero
    have hConv : Convex ℝ {x : ℝ × ℝ | f x = 0} := by
      intro x hx y hy a b _ _ hab
      change f (a • x + b • y) = 0
      rw [hAff x y a b hab, hx, hy]; ring
    exact fun q hq => convexHull_min hZero hConv hq

  have hAffEqOnHull : ∀ (f g : (ℝ × ℝ) → ℝ) (S : Set (ℝ × ℝ)),
      (∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 → f (a • x + b • y) = a * f x + b * f y) →
      (∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 → g (a • x + b • y) = a * g x + b * g y) →
      (∀ z ∈ S, f z = g z) →
      ∀ q ∈ convexHull ℝ S, f q = g q := by
    intro f g S hAff_f hAff_g hEq
    have hConv : Convex ℝ {x : ℝ × ℝ | f x = g x} := by
      intro x hx y hy a b _ _ hab
      change f (a • x + b • y) = g (a • x + b • y)
      rw [hAff_f x y a b hab, hAff_g x y a b hab, hx, hy]
    exact fun q hq => convexHull_min hEq hConv hq

  
  have hLiftInj : ∀ u₁ u₂ : Fin N₂, ∀ m₁ m₂ : ℤ × ℤ,
      fc1tAddZ2 (pFund u₁) m₁ = fc1tAddZ2 (pFund u₂) m₂ → u₁ = u₂ ∧ m₁ = m₂ := by
    intro u₁ u₂ m₁ m₂ hEq
    have hEq1 : (pFund u₁).1 + (m₁.1 : ℝ) = (pFund u₂).1 + (m₂.1 : ℝ) :=
      congrArg Prod.fst hEq
    have hEq2 : (pFund u₁).2 + (m₁.2 : ℝ) = (pFund u₂).2 + (m₂.2 : ℝ) :=
      congrArg Prod.snd hEq
    obtain ⟨hb1_1a, hb1_1b, hb1_2a, hb1_2b⟩ := hpFundBox u₁
    obtain ⟨hb2_1a, hb2_1b, hb2_2a, hb2_2b⟩ := hpFundBox u₂
    have hm1_cast : ((m₂.1 - m₁.1 : ℤ) : ℝ) = (pFund u₁).1 - (pFund u₂).1 := by
      push_cast; linarith
    have hm2_cast : ((m₂.2 - m₁.2 : ℤ) : ℝ) = (pFund u₁).2 - (pFund u₂).2 := by
      push_cast; linarith
    have hlo1 : (-1 : ℝ) < ((m₂.1 - m₁.1 : ℤ) : ℝ) := by linarith
    have hhi1 : ((m₂.1 - m₁.1 : ℤ) : ℝ) < (1 : ℝ) := by linarith
    have hlo2 : (-1 : ℝ) < ((m₂.2 - m₁.2 : ℤ) : ℝ) := by linarith
    have hhi2 : ((m₂.2 - m₁.2 : ℤ) : ℝ) < (1 : ℝ) := by linarith
    have hz1a : (-1 : ℤ) < m₂.1 - m₁.1 := by exact_mod_cast hlo1
    have hz1b : m₂.1 - m₁.1 < (1 : ℤ) := by exact_mod_cast hhi1
    have hz2a : (-1 : ℤ) < m₂.2 - m₁.2 := by exact_mod_cast hlo2
    have hz2b : m₂.2 - m₁.2 < (1 : ℤ) := by exact_mod_cast hhi2
    have hm_eq : m₁ = m₂ := by ext <;> omega
    subst hm_eq
    have hp_eq : pFund u₁ = pFund u₂ := by ext <;> linarith
    exact ⟨hpFundInj hp_eq, rfl⟩

  have hNearShiftUniq : ∀ (u v : Fin N₂) (δ δ' : ℤ × ℤ),
      |(fc1tAddZ2 (pFund v) δ - pFund u).1| < 1 / 3 →
      |(fc1tAddZ2 (pFund v) δ - pFund u).2| < 1 / 3 →
      |(fc1tAddZ2 (pFund v) δ' - pFund u).1| < 1 / 3 →
      |(fc1tAddZ2 (pFund v) δ' - pFund u).2| < 1 / 3 →
      δ = δ' := by
    intro u v δ δ' h1 h2 h3 h4
    rcases abs_lt.mp h1 with ⟨h1a, h1b⟩
    rcases abs_lt.mp h2 with ⟨h2a, h2b⟩
    rcases abs_lt.mp h3 with ⟨h3a, h3b⟩
    rcases abs_lt.mp h4 with ⟨h4a, h4b⟩
    have hc1 : ((δ.1 - δ'.1 : ℤ) : ℝ) =
        (fc1tAddZ2 (pFund v) δ - pFund u).1 - (fc1tAddZ2 (pFund v) δ' - pFund u).1 := by
      push_cast; simp [fc1tAddZ2]
    have hc2 : ((δ.2 - δ'.2 : ℤ) : ℝ) =
        (fc1tAddZ2 (pFund v) δ - pFund u).2 - (fc1tAddZ2 (pFund v) δ' - pFund u).2 := by
      push_cast; simp [fc1tAddZ2]
    have hlo1 : (-1 : ℝ) < ((δ.1 - δ'.1 : ℤ) : ℝ) := by linarith
    have hhi1 : ((δ.1 - δ'.1 : ℤ) : ℝ) < (1 : ℝ) := by linarith
    have hlo2 : (-1 : ℝ) < ((δ.2 - δ'.2 : ℤ) : ℝ) := by linarith
    have hhi2 : ((δ.2 - δ'.2 : ℤ) : ℝ) < (1 : ℝ) := by linarith
    have hz1a : (-1 : ℤ) < δ.1 - δ'.1 := by exact_mod_cast hlo1
    have hz1b : δ.1 - δ'.1 < (1 : ℤ) := by exact_mod_cast hhi1
    have hz2a : (-1 : ℤ) < δ.2 - δ'.2 := by exact_mod_cast hlo2
    have hz2b : δ.2 - δ'.2 < (1 : ℤ) := by exact_mod_cast hhi2
    ext <;> omega

  have hCycNorm : ∀ (τ : CombTri N₂), τ ∈ tris₂ →
      ∀ (μ : ℤ × ℤ) (u v w : Fin N₂) (m : ℤ × ℤ) (A B C : ℝ × ℝ),
      let T := fc1tLiftTri2D pFund sh₁ sh₂ τ μ
      ((u = τ.1 ∧ v = τ.2.1 ∧ w = τ.2.2 ∧ m = μ ∧ A = T.1 ∧ B = T.2.1 ∧ C = T.2.2) ∨
       (u = τ.2.1 ∧ v = τ.2.2 ∧ w = τ.1 ∧
          m = ((sh₁ τ).1 + μ.1, (sh₁ τ).2 + μ.2) ∧ A = T.2.1 ∧ B = T.2.2 ∧ C = T.1) ∨
       (u = τ.2.2 ∧ v = τ.1 ∧ w = τ.2.1 ∧
          m = ((sh₂ τ).1 + μ.1, (sh₂ τ).2 + μ.2) ∧ A = T.2.2 ∧ B = T.1 ∧ C = T.2.1)) →
      (u, v, w) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] ∧
      (v, w) ∈ combLinkArrows tris₂ u ∧
      fc1tAddZ2 A (-m.1, -m.2) = pFund u ∧
      ∃ δ_B δ_C : ℤ × ℤ,
        let B' := fc1tAddZ2 B (-m.1, -m.2)
        let C' := fc1tAddZ2 C (-m.1, -m.2)
        B' = fc1tAddZ2 (pFund v) δ_B ∧
        C' = fc1tAddZ2 (pFund w) δ_C ∧
        0 < det2D (B' - pFund u) (C' - pFund u) ∧
        |(B' - pFund u).1| < 1 / 3 ∧ |(B' - pFund u).2| < 1 / 3 ∧
        |(C' - pFund u).1| < 1 / 3 ∧ |(C' - pFund u).2| < 1 / 3 ∧
        tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ (μ.1 - m.1, μ.2 - m.2)) =
          {pFund u, B', C'} := by
    intro τ hτ μ u v w m A B C T hcases
    obtain ⟨hd12, hd23, hd31⟩ := hTrisDist τ hτ
    obtain ⟨hb12_1, hb12_2, hb13_1, hb13_2, hb23_1, hb23_2, hdet0⟩ := hTriGeom τ hτ
    let T₀ := fc1tLiftTri2D pFund sh₁ sh₂ τ (0, 0)
    rcases hcases with ⟨rfl, rfl, rfl, hm, hA, hB, hC⟩ |
                       ⟨rfl, rfl, rfl, hm, hA, hB, hC⟩ |
                       ⟨rfl, rfl, rfl, hm, hA, hB, hC⟩
    · rw [hm, hA, hB, hC]
      refine ⟨by simp, ?_, hAddZ2_sub_cancel _ _, ⟨sh₁ τ, sh₂ τ, ?_⟩⟩
      · unfold combLinkArrows; rw [List.mem_filterMap]; exact ⟨τ, hτ, by simp⟩
      · dsimp only
        have hB' : fc1tAddZ2 T.2.1 (-μ.1, -μ.2) = T₀.2.1 := by
          ext <;> simp [T, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> ring
        have hC' : fc1tAddZ2 T.2.2 (-μ.1, -μ.2) = T₀.2.2 := by
          ext <;> simp [T, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> ring
        have hp0 : pFund τ.1 = T₀.1 := (hAddZ2_zero _).symm
        have hμ0 : (μ.1 - μ.1, μ.2 - μ.2) = ((0 : ℤ), (0 : ℤ)) := by ext <;> omega
        refine ⟨by ext <;> simp [T, fc1tLiftTri2D, fc1tAddZ2] <;> ring,
                by ext <;> simp [T, fc1tLiftTri2D, fc1tAddZ2] <;> ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hB', hC', hp0]; exact hdet0
        · rw [hB', hp0]; exact hb12_1
        · rw [hB', hp0]; exact hb12_2
        · rw [hC', hp0]; exact hb13_1
        · rw [hC', hp0]; exact hb13_2
        · rw [hB', hC', hp0, hμ0]; rfl
    · rw [hm, hA, hB, hC]
      refine ⟨by simp, ?_, ?_, ⟨((sh₂ τ).1 - (sh₁ τ).1, (sh₂ τ).2 - (sh₁ τ).2),
                                 (-(sh₁ τ).1, -(sh₁ τ).2), ?_⟩⟩
      · unfold combLinkArrows; rw [List.mem_filterMap]; exact ⟨τ, hτ, by simp [hd12.symm]⟩
      · ext <;> simp [T, fc1tLiftTri2D, fc1tAddZ2] <;> ring
      · dsimp only
        let B' := fc1tAddZ2 T.2.2 (-((sh₁ τ).1 + μ.1), -((sh₁ τ).2 + μ.2))
        let C' := fc1tAddZ2 T.1 (-((sh₁ τ).1 + μ.1), -((sh₁ τ).2 + μ.2))
        have hB_diff : B' - pFund τ.2.1 = T₀.2.2 - T₀.2.1 := by
          ext <;> simp [B', T, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> ring
        have hC_diff : C' - pFund τ.2.1 = -(T₀.2.1 - T₀.1) := by
          ext <;> simp [C', T, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> ring
        have hdet_eq : det2D (B' - pFund τ.2.1) (C' - pFund τ.2.1) =
            det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := by
          rw [hB_diff, hC_diff]; simp [det2D]; ring
        let T_sh := fc1tLiftTri2D pFund sh₁ sh₂ τ (μ.1 - ((sh₁ τ).1 + μ.1), μ.2 - ((sh₁ τ).2 + μ.2))
        have hT1 : T_sh.1 = C' := by ext <;> simp [T_sh, C', T, fc1tLiftTri2D, fc1tAddZ2]
        have hT2 : T_sh.2.1 = pFund τ.2.1 := by ext <;> simp [T_sh, fc1tLiftTri2D, fc1tAddZ2]
        have hT3 : T_sh.2.2 = B' := by ext <;> simp [T_sh, B', T, fc1tLiftTri2D, fc1tAddZ2] <;> ring
        refine ⟨by ext <;> simp [T, fc1tLiftTri2D, fc1tAddZ2] <;> ring,
                by ext <;> simp [T, fc1tLiftTri2D, fc1tAddZ2],
                by rw [hdet_eq]; exact hdet0,
                by rw [hB_diff]; exact hb23_1,
                by rw [hB_diff]; exact hb23_2,
                by rw [hC_diff]; simp only [Prod.fst_neg, abs_neg]; exact hb12_1,
                by rw [hC_diff]; simp only [Prod.snd_neg, abs_neg]; exact hb12_2, ?_⟩
        change ({T_sh.1, T_sh.2.1, T_sh.2.2} : Set (ℝ × ℝ)) = {pFund τ.2.1, B', C'}
        rw [hT1, hT2, hT3]
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [hm, hA, hB, hC]
      refine ⟨by simp, ?_, ?_, ⟨(-(sh₂ τ).1, -(sh₂ τ).2),
                                 ((sh₁ τ).1 - (sh₂ τ).1, (sh₁ τ).2 - (sh₂ τ).2), ?_⟩⟩
      · unfold combLinkArrows; rw [List.mem_filterMap]; exact ⟨τ, hτ, by simp [hd31, hd23.symm]⟩
      · ext <;> simp [T, fc1tLiftTri2D, fc1tAddZ2] <;> ring
      · dsimp only
        let B' := fc1tAddZ2 T.1 (-((sh₂ τ).1 + μ.1), -((sh₂ τ).2 + μ.2))
        let C' := fc1tAddZ2 T.2.1 (-((sh₂ τ).1 + μ.1), -((sh₂ τ).2 + μ.2))
        have hB_diff : B' - pFund τ.2.2 = -(T₀.2.2 - T₀.1) := by
          ext <;> simp [B', T, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> ring
        have hC_diff : C' - pFund τ.2.2 = -(T₀.2.2 - T₀.2.1) := by
          ext <;> simp [C', T, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> ring
        have hdet_eq : det2D (B' - pFund τ.2.2) (C' - pFund τ.2.2) =
            det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := by
          rw [hB_diff, hC_diff]; simp [det2D]; ring
        let T_sh := fc1tLiftTri2D pFund sh₁ sh₂ τ (μ.1 - ((sh₂ τ).1 + μ.1), μ.2 - ((sh₂ τ).2 + μ.2))
        have hT1 : T_sh.1 = B' := by ext <;> simp [T_sh, B', T, fc1tLiftTri2D, fc1tAddZ2]
        have hT2 : T_sh.2.1 = C' := by ext <;> simp [T_sh, C', T, fc1tLiftTri2D, fc1tAddZ2] <;> ring
        have hT3 : T_sh.2.2 = pFund τ.2.2 := by ext <;> simp [T_sh, fc1tLiftTri2D, fc1tAddZ2]
        refine ⟨by ext <;> simp [T, fc1tLiftTri2D, fc1tAddZ2],
                by ext <;> simp [T, fc1tLiftTri2D, fc1tAddZ2] <;> ring,
                by rw [hdet_eq]; exact hdet0,
                by rw [hB_diff]; simp only [Prod.fst_neg, abs_neg]; exact hb13_1,
                by rw [hB_diff]; simp only [Prod.snd_neg, abs_neg]; exact hb13_2,
                by rw [hC_diff]; simp only [Prod.fst_neg, abs_neg]; exact hb23_1,
                by rw [hC_diff]; simp only [Prod.snd_neg, abs_neg]; exact hb23_2, ?_⟩
        change ({T_sh.1, T_sh.2.1, T_sh.2.2} : Set (ℝ × ℝ)) = {pFund τ.2.2, B', C'}
        rw [hT1, hT2, hT3]
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

  have hArrowLift : ∀ (u v w : Fin N₂), (v, w) ∈ combLinkArrows tris₂ u →
      ∃ δ_B : ℤ × ℤ, ∃ δ_C : ℤ × ℤ, ∃ τ ∈ tris₂, ∃ m₀ : ℤ × ℤ,
        let B' := fc1tAddZ2 (pFund v) δ_B
        let C' := fc1tAddZ2 (pFund w) δ_C
        (u, v, w) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] ∧
        0 < det2D (B' - pFund u) (C' - pFund u) ∧
        |(B' - pFund u).1| < 1 / 3 ∧ |(B' - pFund u).2| < 1 / 3 ∧
        |(C' - pFund u).1| < 1 / 3 ∧ |(C' - pFund u).2| < 1 / 3 ∧
        tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ m₀) = {pFund u, B', C'} := by
    intro u v w hmem
    unfold combLinkArrows at hmem
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨τ, hτ, hopt⟩
    let T₀ := fc1tLiftTri2D pFund sh₁ sh₂ τ (0, 0)
    by_cases h1 : u = τ.1
    · rw [h1] at hopt
      simp only [↓reduceIte, Option.some.injEq] at hopt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hopt.symm
      obtain ⟨hcyc, _, _, δ_B, δ_C, hB, hC, hdet, hb1, hb2, hc1, hc2, hverts⟩ :=
        hCycNorm τ hτ (0, 0) u τ.2.1 τ.2.2 (0, 0) T₀.1 T₀.2.1 T₀.2.2
          (Or.inl ⟨h1, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      rw [hB] at hdet hb1 hb2 hverts
      rw [hC] at hdet hc1 hc2 hverts
      exact ⟨δ_B, δ_C, τ, hτ, (0, 0), hcyc, hdet, hb1, hb2, hc1, hc2, hverts⟩
    · by_cases h2 : u = τ.2.1
      · have h1' : τ.2.1 ≠ τ.1 := h2 ▸ h1
        rw [h2] at hopt
        simp only [h1', ↓reduceIte, Option.some.injEq] at hopt
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hopt.symm
        obtain ⟨hcyc, _, _, δ_B, δ_C, hB, hC, hdet, hb1, hb2, hc1, hc2, hverts⟩ :=
          hCycNorm τ hτ (0, 0) u τ.2.2 τ.1 ((sh₁ τ).1 + 0, (sh₁ τ).2 + 0) T₀.2.1 T₀.2.2 T₀.1
            (Or.inr (Or.inl ⟨h2, rfl, rfl, rfl, rfl, rfl, rfl⟩))
        rw [hB] at hdet hb1 hb2 hverts
        rw [hC] at hdet hc1 hc2 hverts
        exact ⟨δ_B, δ_C, τ, hτ, _, hcyc, hdet, hb1, hb2, hc1, hc2, hverts⟩
      · by_cases h3 : u = τ.2.2
        · have h1' : τ.2.2 ≠ τ.1 := h3 ▸ h1
          have h2' : τ.2.2 ≠ τ.2.1 := h3 ▸ h2
          rw [h3] at hopt
          simp only [h1', h2', ↓reduceIte, Option.some.injEq] at hopt
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hopt.symm
          obtain ⟨hcyc, _, _, δ_B, δ_C, hB, hC, hdet, hb1, hb2, hc1, hc2, hverts⟩ :=
            hCycNorm τ hτ (0, 0) u τ.1 τ.2.1 ((sh₂ τ).1 + 0, (sh₂ τ).2 + 0) T₀.2.2 T₀.1 T₀.2.1
              (Or.inr (Or.inr ⟨h3, rfl, rfl, rfl, rfl, rfl, rfl⟩))
          rw [hB] at hdet hb1 hb2 hverts
          rw [hC] at hdet hc1 hc2 hverts
          exact ⟨δ_B, δ_C, τ, hτ, _, hcyc, hdet, hb1, hb2, hc1, hc2, hverts⟩
        · simp [h1, h2, h3] at hopt

  let usOf : Fin N₂ → List (Fin N₂) := fun u => Classical.choose (hLinkEx u)
  have husSpec : ∀ u : Fin N₂,
      let us := usOf u
      us.Nodup ∧ u ∉ us ∧ 3 ≤ us.length ∧
      (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) :=
    fun u => Classical.choose_spec (hLinkEx u)

  have hFanArrowMem : ∀ (u : Fin N₂) (i : Fin (usOf u).length),
      ((usOf u)[i.val]'i.isLt,
       (usOf u)[(i.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
        combLinkArrows tris₂ u := by
    intro u i
    rw [(husSpec u).2.2.2.mem_iff]
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

  let shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ × ℤ := fun u i =>
    Classical.choose (hArrowLift u ((usOf u)[i.val]'i.isLt)
      ((usOf u)[(i.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      (hFanArrowMem u i))

  have hshSpec : ∀ (u : Fin N₂) (i : Fin (usOf u).length),
      let v := (usOf u)[i.val]'i.isLt
      let w := (usOf u)[(i.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      ∃ δ_C : ℤ × ℤ, ∃ τ ∈ tris₂, ∃ m₀ : ℤ × ℤ,
        let B' := fc1tAddZ2 (pFund v) (shOf u i)
        let C' := fc1tAddZ2 (pFund w) δ_C
        (u, v, w) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] ∧
        0 < det2D (B' - pFund u) (C' - pFund u) ∧
        |(B' - pFund u).1| < 1 / 3 ∧ |(B' - pFund u).2| < 1 / 3 ∧
        |(C' - pFund u).1| < 1 / 3 ∧ |(C' - pFund u).2| < 1 / 3 ∧
        tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ m₀) = {pFund u, B', C'} :=
    fun u i => Classical.choose_spec (hArrowLift u _ _ (hFanArrowMem u i))

  let QOf : Fin N₂ → List (ℝ × ℝ) := fun u =>
    List.ofFn (fun i : Fin (usOf u).length =>
      fc1tAddZ2 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))

  have hBaseWedge : ∀ (u : Fin N₂) (i : Fin (usOf u).length)
      (hiQ : i.val < (QOf u).length)
      (hjQ : (i.val + 1) % (usOf u).length < (QOf u).length),
      let B := (QOf u)[i.val]'hiQ
      let C := (QOf u)[(i.val + 1) % (usOf u).length]'hjQ
      0 < det2D (B - pFund u) (C - pFund u) ∧
      |(B - pFund u).1| < 1 / 3 ∧ |(B - pFund u).2| < 1 / 3 ∧
      |(C - pFund u).1| < 1 / 3 ∧ |(C - pFund u).2| < 1 / 3 ∧
      ∃ τ ∈ tris₂, ∃ m : ℤ × ℤ,
        ((u, (usOf u)[i.val]'i.isLt,
          (usOf u)[(i.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)]) ∧
        tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ m) = {pFund u, B, C} := by
    intro u i hiQ hjQ
    let next_i : Fin (usOf u).length :=
      ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    obtain ⟨δ_C, τ, hτ, m₀, hcyc, hdet, hb1, hb2, hc1, hc2, hverts⟩ := hshSpec u i
    obtain ⟨_, _, _, _, _, _, hb1_next, hb2_next, _, _, _⟩ := hshSpec u next_i
    have hδ_eq : δ_C = shOf u next_i :=
      hNearShiftUniq u ((usOf u)[next_i.val]'next_i.isLt) δ_C (shOf u next_i)
        hc1 hc2 hb1_next hb2_next
    have hBi : (QOf u)[i.val]'hiQ = fc1tAddZ2 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i) := by
      simp [QOf]
    have hCi : (QOf u)[(i.val + 1) % (usOf u).length]'hjQ =
        fc1tAddZ2 (pFund ((usOf u)[next_i.val]'next_i.isLt)) (shOf u next_i) := by
      simp [QOf, next_i]
    rw [hδ_eq] at hdet hc1 hc2 hverts
    rw [← hBi] at hdet hb1 hb2 hverts
    rw [← hCi] at hdet hc1 hc2 hverts
    exact ⟨hdet, hb1, hb2, hc1, hc2, τ, hτ, m₀, hcyc, hverts⟩

  have hShiftInv : ∀ (u : Fin N₂) (i : Fin (usOf u).length),
      let v := (usOf u)[i.val]'i.isLt
      ∃ j : Fin (usOf v).length,
        (usOf v)[j.val]'j.isLt = u ∧
        shOf v j = (-(shOf u i).1, -(shOf u i).2) := by
    intro u i
    let v := (usOf u)[i.val]'i.isLt
    let next_i : Fin (usOf u).length :=
      ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let w := (usOf u)[next_i.val]'next_i.isLt
    obtain ⟨_, τ, hτ, _, hcyc, _, hb1, hb2, _, _, _⟩ := hshSpec u i
    obtain ⟨hd12, hd23, hd31⟩ := hTrisDist τ hτ
    have hwu_arrow : (w, u) ∈ combLinkArrows tris₂ v := by
      unfold combLinkArrows
      rw [List.mem_filterMap]
      refine ⟨τ, hτ, ?_⟩
      change (u, v, w) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] at hcyc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc
      rcases hcyc with h | h | h
      · injection h with hu hvw; injection hvw with hv hw
        rw [hv, hw, hu]; simp [hd12.symm]
      · injection h with hu hvw; injection hvw with hv hw
        rw [hv, hw, hu]; simp [hd31, hd23.symm]
      · injection h with hu hvw; injection hvw with hv hw
        rw [hv, hw, hu]; simp
    rw [(husSpec v).2.2.2.mem_iff, List.mem_map] at hwu_arrow
    rcases hwu_arrow with ⟨j₀, _, hj₀_eq⟩
    let j : Fin (usOf v).length :=
      ⟨(j₀.val + 1) % (usOf v).length, Nat.mod_lt _ (Nat.zero_lt_of_lt j₀.isLt)⟩
    have hj_u : (usOf v)[j.val]'j.isLt = u := congrArg Prod.snd hj₀_eq
    obtain ⟨_, _, _, _, _, _, hbj1, hbj2, _, _, _⟩ := hshSpec v j
    rw [hj_u] at hbj1 hbj2
    have hneg_diff : fc1tAddZ2 (pFund u) (-(shOf u i).1, -(shOf u i).2) - pFund v =
        -(fc1tAddZ2 (pFund v) (shOf u i) - pFund u) := by
      ext <;> simp [fc1tAddZ2] <;> ring
    have hn1 : |(fc1tAddZ2 (pFund u) (-(shOf u i).1, -(shOf u i).2) - pFund v).1| < 1 / 3 := by
      rw [hneg_diff]; simp only [Prod.fst_neg, abs_neg]; exact hb1
    have hn2 : |(fc1tAddZ2 (pFund u) (-(shOf u i).1, -(shOf u i).2) - pFund v).2| < 1 / 3 := by
      rw [hneg_diff]; simp only [Prod.snd_neg, abs_neg]; exact hb2
    exact ⟨j, hj_u, hNearShiftUniq v u (shOf v j) (-(shOf u i).1, -(shOf u i).2) hbj1 hbj2 hn1 hn2⟩

  
  have hAltFlatGet : ∀ {α : Type} (M : List (α × α)),
      ((M.flatMap (fun p => [p.1, p.2])).length = 2 * M.length) ∧
      (∀ r : ℕ, ∀ hr : r < M.length,
        ∀ h0 : 2 * r < (M.flatMap (fun p => [p.1, p.2])).length,
        ∀ h1 : 2 * r + 1 < (M.flatMap (fun p => [p.1, p.2])).length,
          (M.flatMap (fun p => [p.1, p.2]))[2 * r]'h0 = (M[r]'hr).1 ∧
          (M.flatMap (fun p => [p.1, p.2]))[2 * r + 1]'h1 = (M[r]'hr).2) := by
    intro α M
    induction M with
    | nil => exact ⟨by simp, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    | cons hd tl ih =>
      obtain ⟨hlen, hget⟩ := ih
      refine ⟨by simp [List.flatMap_cons, hlen]; omega, fun r hr h0 h1 => ?_⟩
      cases r with
      | zero => simp [List.flatMap_cons]
      | succ r' =>
        have hr' : r' < tl.length := Nat.lt_of_succ_lt_succ hr
        have hpair := hget r' hr' (by omega) (by omega)
        have heq0 : (hd.1 :: hd.2 :: tl.flatMap (fun p => [p.1, p.2]))[2 * r' + 2]'(by
            have : 2 * r' + 2 = 2 * (r' + 1) := by omega
            simpa [this] using h0) =
            (tl.flatMap (fun p => [p.1, p.2]))[2 * r']'(by omega) := rfl
        have heq1 : (hd.1 :: hd.2 :: tl.flatMap (fun p => [p.1, p.2]))[(2 * r' + 1) + 2]'(by
            have : (2 * r' + 1) + 2 = 2 * (r' + 1) + 1 := by omega
            simpa [this] using h1) =
            (tl.flatMap (fun p => [p.1, p.2]))[2 * r' + 1]'(by omega) := rfl
        exact ⟨by have hidx : 2 * (r' + 1) = 2 * r' + 2 := by omega
                  simpa [List.flatMap_cons, hidx] using heq0.trans hpair.1,
               by have hidx : 2 * (r' + 1) + 1 = (2 * r' + 1) + 2 := by omega
                  simpa [List.flatMap_cons, hidx] using heq1.trans hpair.2⟩

  have hAdjDisj : ∀ (P M₁ C₀ M₂ : ℝ × ℝ),
      0 < det2D (M₁ - P) (C₀ - P) →
      0 < det2D (C₀ - P) (M₂ - P) →
      Disjoint (interior (triHull2D (P, M₁, C₀))) (interior (triHull2D (P, C₀, M₂))) := by
    intro P M₁ C₀ M₂ hd1 hd2
    rw [Set.disjoint_left]
    intro x hx1 hx2
    let φ : (ℝ × ℝ) → ℝ := fun q => det2D (C₀ - P) (q - P)
    have hSub1 : triHull2D (P, M₁, C₀) ⊆ {q | φ q ≤ 0} := by
      refine convexHull_min ?_ ?_
      · rintro q (hq | hq | hq)
        · rw [hq]; change det2D (C₀ - P) (P - P) ≤ 0; simp [det2D]
        · rw [hq]; change det2D (C₀ - P) (M₁ - P) ≤ 0
          have hanti : det2D (C₀ - P) (M₁ - P) = -det2D (M₁ - P) (C₀ - P) := by simp [det2D]; ring
          linarith
        · rw [hq]; change det2D (C₀ - P) (C₀ - P) ≤ 0
          have hz : det2D (C₀ - P) (C₀ - P) = 0 := by dsimp [det2D]; ring
          linarith
      · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        have hlin : φ (a • q₁ + b • q₂) = a * φ q₁ + b * φ q₂ := by
          have hb' : b = 1 - a := by linarith
          subst hb'; dsimp [φ, det2D]; ring
        change φ (a • q₁ + b • q₂) ≤ 0
        rw [hlin]; nlinarith [show φ q₁ ≤ 0 from hq₁, show φ q₂ ≤ 0 from hq₂]
    have hSub2 : triHull2D (P, C₀, M₂) ⊆ {q | 0 ≤ φ q} := by
      refine convexHull_min ?_ ?_
      · rintro q (hq | hq | hq)
        · rw [hq]; change 0 ≤ det2D (C₀ - P) (P - P); simp [det2D]
        · rw [hq]; change 0 ≤ det2D (C₀ - P) (C₀ - P)
          have hz : det2D (C₀ - P) (C₀ - P) = 0 := by dsimp [det2D]; ring
          linarith
        · rw [hq]; change 0 ≤ det2D (C₀ - P) (M₂ - P); exact le_of_lt hd2
      · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        have hlin : φ (a • q₁ + b • q₂) = a * φ q₁ + b * φ q₂ := by
          have hb' : b = 1 - a := by linarith
          subst hb'; dsimp [φ, det2D]; ring
        change 0 ≤ φ (a • q₁ + b • q₂)
        rw [hlin]; nlinarith [show 0 ≤ φ q₁ from hq₁, show 0 ≤ φ q₂ from hq₂]
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_interior) x ⟨hx1, hx2⟩
    have hZeroOnBall : ∀ y ∈ Metric.ball x ε, φ y = 0 := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := hball hy
      exact le_antisymm (hSub1 (interior_subset hy1)) (hSub2 (interior_subset hy2))
    have hφx : φ x = 0 := hZeroOnBall x (Metric.mem_ball_self hε)
    let d := C₀ - P
    have hd_sq : 0 < d.1 ^ 2 + d.2 ^ 2 := by
      by_contra hle
      rw [not_lt] at hle
      have hd1_0 : d.1 = 0 := by nlinarith
      have hd2_0 : d.2 = 0 := by nlinarith
      have hd2_zero : det2D (C₀ - P) (M₂ - P) = 0 := by
        change d.1 * (M₂ - P).2 - d.2 * (M₂ - P).1 = 0
        rw [hd1_0, hd2_0]; ring
      linarith
    let v_perp : ℝ × ℝ := (-d.2, d.1)
    let t : ℝ := (ε / 2) / (‖v_perp‖ + 1)
    have ht : 0 < t := div_pos (half_pos hε) (by linarith [norm_nonneg v_perp])
    have hmem_t : x + t • v_perp ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt ht)]
      have hmul : t * (‖v_perp‖ + 1) = ε / 2 :=
        div_mul_cancel₀ _ (by linarith [norm_nonneg v_perp])
      linarith [norm_nonneg v_perp]
    have hφ_xt : φ (x + t • v_perp) = 0 := hZeroOnBall _ hmem_t
    have hφ_calc : φ (x + t • v_perp) = φ x + t * (d.1 ^ 2 + d.2 ^ 2) := by
      dsimp [φ, d, v_perp, det2D]; ring
    rw [hφ_calc, hφx, zero_add] at hφ_xt
    nlinarith

  let inCone : (ℝ × ℝ) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → Prop :=
    fun p₀ S q => 0 ≤ det2D (q - p₀) (S.2.2 - p₀) ∧ 0 ≤ det2D (S.2.1 - p₀) (q - p₀)
  let secLin : (ℝ × ℝ) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → ℝ :=
    fun p₀ S q => det2D (S.2.1 - S.2.2) (q - p₀) / det2D (S.2.1 - p₀) (S.2.2 - p₀)

  have hGaugeAuxEval : ∀ (p₀ q : ℝ × ℝ) (v : ℝ)
      (M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∃ S₀ ∈ M, inCone p₀ S₀ q) →
      (∀ S ∈ M, inCone p₀ S q → secLin p₀ S q = v) →
      fc1cDualGaugeAux p₀ q M = v := by
    intro p₀ q v M
    induction M with
    | nil =>
      rintro ⟨_, hmem, _⟩
      cases hmem
    | cons S₁ tl ih =>
      rcases tl with _ | ⟨S₂, rest⟩
      · rintro ⟨S₀, hmem, hcone⟩ hAgree
        simp only [List.mem_singleton] at hmem
        subst hmem
        simpa [fc1cDualGaugeAux, secLin] using hAgree S₀ (List.mem_singleton_self _) hcone
      · rintro ⟨S₀, hmem, hcone⟩ hAgree
        change (letI := Classical.propDecidable;
          if inCone p₀ S₁ q then secLin p₀ S₁ q else fc1cDualGaugeAux p₀ q (S₂ :: rest)) = v
        by_cases h1 : inCone p₀ S₁ q
        · simp only [h1, ↓reduceIte]
          exact hAgree S₁ (List.mem_cons_self) h1
        · simp only [h1, ↓reduceIte]
          have hS₀_tl : S₀ ∈ S₂ :: rest := by
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact absurd hcone h1
            · exact htl
          exact ih ⟨S₀, hS₀_tl, hcone⟩ (fun S hS => hAgree S (List.mem_cons_of_mem _ hS))

  have hSecGauge : ∀ u : Fin N₂,
      let p₀ := pFund u
      let Q := QOf u
      (∀ S ∈ fc1cDualSectors p₀ Q, 0 < det2D (S.2.1 - p₀) (S.2.2 - p₀)) ∧
      (∀ a b : Fin (fc1cDualSectors p₀ Q).length, a ≠ b →
        Disjoint (interior (triHull2D ((fc1cDualSectors p₀ Q)[a.val]'a.isLt)))
                 (interior (triHull2D ((fc1cDualSectors p₀ Q)[b.val]'b.isLt)))) ∧
      Continuous (fc1cDualGauge p₀ Q) ∧
      (∀ S ∈ fc1cDualSectors p₀ Q, ∀ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        fc1cDualGauge p₀ Q (α₀ • p₀ + α₁ • S.2.1 + α₂ • S.2.2) = α₁ + α₂) ∧
      (∀ q : ℝ × ℝ, q ∈ fc1cDualStarSet p₀ Q ↔
        (0 ≤ fc1cDualGauge p₀ Q q ∧ fc1cDualGauge p₀ Q q ≤ 1)) ∧
      (∀ q ∈ fc1cDualStarSet p₀ Q,
        (q ∈ fc1cDualRimSet p₀ Q ↔ fc1cDualGauge p₀ Q q = 1) ∧
        |(q - p₀).1| < 2 / 9 ∧ |(q - p₀).2| < 2 / 9) ∧
      (∀ q : ℝ × ℝ, ∃ S ∈ fc1cDualSectors p₀ Q,
        inCone p₀ S q ∧ fc1cDualGauge p₀ Q q = secLin p₀ S q) ∧
      (∀ S ∈ fc1cDualSectors p₀ Q, ∀ q : ℝ × ℝ,
        inCone p₀ S q → fc1cDualGauge p₀ Q q = secLin p₀ S q) := by
    intro u
    let p₀ := pFund u
    let us := usOf u
    let Q := QOf u
    let L := fc1cDualSectors p₀ Q
    have hk_us : 3 ≤ us.length := (husSpec u).2.2.1
    have hus_nd : us.Nodup := (husSpec u).1
    have hu_not : u ∉ us := (husSpec u).2.1
    have hQ_len : Q.length = us.length := List.length_ofFn
    have hk_Q : 3 ≤ Q.length := hQ_len ▸ hk_us

    have hWedgeQ : ∀ (i : ℕ) (hi : i < Q.length),
        let B := Q[i]'hi
        let C := Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega))
        0 < det2D (B - p₀) (C - p₀) ∧
        |(B - p₀).1| < 1 / 3 ∧ |(B - p₀).2| < 1 / 3 ∧
        |(C - p₀).1| < 1 / 3 ∧ |(C - p₀).2| < 1 / 3 ∧
        ∃ τ ∈ tris₂, ∃ m : ℤ × ℤ,
          ((u, us[i]'(hQ_len ▸ hi),
            us[(i + 1) % Q.length]'(hQ_len ▸ Nat.mod_lt _ (by omega))) ∈
            [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)]) ∧
          tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ m) = {p₀, B, C} := by
      intro i hi
      have hi_us : i < us.length := hQ_len ▸ hi
      have hmod_eq : (i + 1) % us.length = (i + 1) % Q.length := by rw [hQ_len]
      have hjQ : (i + 1) % us.length < Q.length := by rw [hmod_eq]; exact Nat.mod_lt _ (by omega)
      obtain ⟨hdet, hb1, hb2, hc1, hc2, τ, hτ, m, hcyc, hverts⟩ :=
        hBaseWedge u ⟨i, hi_us⟩ hi hjQ
      have hC_eq : (QOf u)[(i + 1) % (usOf u).length]'hjQ =
          Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega)) := by
        dsimp only [Q, us] at hmod_eq ⊢
        congr 1
      have hw_eq : (usOf u)[(i + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi_us)) =
          us[(i + 1) % Q.length]'(hQ_len ▸ Nat.mod_lt _ (by omega)) := by
        dsimp only [Q, us] at hmod_eq ⊢
        congr 1
      dsimp only [Q, p₀, us] at hC_eq hw_eq ⊢
      rw [hC_eq] at hdet hc1 hc2 hverts
      rw [hw_eq] at hcyc
      exact ⟨hdet, hb1, hb2, hc1, hc2, τ, hτ, m, hcyc, hverts⟩

    
    let pairs := (List.finRange Q.length).map (fun i =>
      let B := Q[i.val]'i.isLt
      let C := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let m₁ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
      let c  := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m₂ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C
      ((p₀, m₁, c), (p₀, c, m₂)))
    have hL_eq_flat : L = pairs.flatMap (fun p => [p.1, p.2]) := by
      simp [L, fc1cDualSectors, pairs, List.flatMap_map]
    obtain ⟨hflen, hfget⟩ := hAltFlatGet pairs
    have hpairs_len : pairs.length = Q.length := by simp [pairs]
    have hL_len : L.length = 2 * Q.length := by rw [hL_eq_flat, hflen, hpairs_len]

    have hL_idx : ∀ (i : ℕ) (hi : i < Q.length),
        let B := Q[i]'hi
        let C := Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega))
        let m₁ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        let c  := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m₂ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C
        L[2 * i]'(by omega) = (p₀, m₁, c) ∧
        L[2 * i + 1]'(by omega) = (p₀, c, m₂) := by
      intro i hi B C m₁ c m₂
      have hp_eq : pairs[i]'(by omega) = ((p₀, m₁, c), (p₀, c, m₂)) := by simp [pairs, B, C, m₁, c, m₂]
      have hg := hfget i (by omega) (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · have h0 : L[2 * i]'(by omega) = (pairs.flatMap (fun p => [p.1, p.2]))[2 * i]'(by omega) := by
          simp only [hL_eq_flat]
        rw [h0, hg.1, hp_eq]
      · have h1 : L[2 * i + 1]'(by omega) = (pairs.flatMap (fun p => [p.1, p.2]))[2 * i + 1]'(by omega) := by
          simp only [hL_eq_flat]
        rw [h1, hg.2, hp_eq]

    have hSecSlot : ∀ a : Fin L.length,
        let i := a.val / 2
        have hi : i < Q.length := by omega
        let B := Q[i]'hi
        let C := Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega))
        let m₁ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        let c  := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m₂ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C
        ((a.val = 2 * i ∧ L[a.val]'a.isLt = (p₀, m₁, c)) ∨
         (a.val = 2 * i + 1 ∧ L[a.val]'a.isLt = (p₀, c, m₂))) ∧
        (L[a.val]'a.isLt).1 = p₀ ∧
        0 < det2D ((L[a.val]'a.isLt).2.1 - p₀) ((L[a.val]'a.isLt).2.2 - p₀) := by
      intro a i hi B C m₁ c m₂
      obtain ⟨heven, hodd⟩ := hL_idx i hi
      have hdet_BC : 0 < det2D (B - p₀) (C - p₀) := (hWedgeQ i hi).1
      have hdet_ev : det2D (m₁ - p₀) (c - p₀) = (1 / 6 : ℝ) * det2D (B - p₀) (C - p₀) := by
        dsimp [m₁, c, det2D]; ring
      have hdet_od : det2D (c - p₀) (m₂ - p₀) = (1 / 6 : ℝ) * det2D (B - p₀) (C - p₀) := by
        dsimp [c, m₂, det2D]; ring
      rcases Nat.mod_two_eq_zero_or_one a.val with hmod | hmod
      · have ha_eq : a.val = 2 * i := by omega
        have hLa : L[a.val]'a.isLt = (p₀, m₁, c) := by simp only [ha_eq]; exact heven
        exact ⟨Or.inl ⟨ha_eq, hLa⟩, by rw [hLa], by rw [hLa, hdet_ev]; linarith⟩
      · have ha_eq : a.val = 2 * i + 1 := by omega
        have hLa : L[a.val]'a.isLt = (p₀, c, m₂) := by simp only [ha_eq]; exact hodd
        exact ⟨Or.inr ⟨ha_eq, hLa⟩, by rw [hLa], by rw [hLa, hdet_od]; linarith⟩

    
    have hSecMemProps : ∀ S ∈ L,
        S.1 = p₀ ∧ 0 < det2D (S.2.1 - p₀) (S.2.2 - p₀) := by
      intro S hS
      rw [List.mem_iff_getElem] at hS
      rcases hS with ⟨idx, hidx, rfl⟩
      exact ⟨(hSecSlot ⟨idx, hidx⟩).2.1, (hSecSlot ⟨idx, hidx⟩).2.2⟩

    
    have hSecSubWedge : ∀ a : Fin L.length,
        let i := a.val / 2
        have hi : i < Q.length := by omega
        triHull2D (L[a.val]'a.isLt) ⊆
          triHull2D (p₀, Q[i]'hi, Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
      intro a i hi
      let B := Q[i]'hi
      let C := Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega))
      have hP_in : p₀ ∈ triHull2D (p₀, B, C) := subset_convexHull ℝ _ (Or.inl rfl)
      have hm1_in : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B ∈ triHull2D (p₀, B, C) :=
        (hTriHullBary (p₀, B, C) _).mpr
          ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hc_in : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C ∈ triHull2D (p₀, B, C) :=
        (hTriHullBary (p₀, B, C) _).mpr
          ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
      have hm2_in : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C ∈ triHull2D (p₀, B, C) :=
        (hTriHullBary (p₀, B, C) _).mpr
          ⟨1 / 2, 0, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      rcases (hSecSlot a).1 with ⟨_, hLa⟩ | ⟨_, hLa⟩
      · rw [hLa]
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro x (hx | hx | hx)
        · rw [hx]; exact hP_in
        · rw [hx]; exact hm1_in
        · rw [hx]; exact hc_in
      · rw [hLa]
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro x (hx | hx | hx)
        · rw [hx]; exact hP_in
        · rw [hx]; exact hc_in
        · rw [hx]; exact hm2_in

    
    have hSecDisj : ∀ a b : Fin L.length, a ≠ b →
        Disjoint (interior (triHull2D (L[a.val]'a.isLt)))
                 (interior (triHull2D (L[b.val]'b.isLt))) := by
      intro a b hab
      by_cases hdiv : a.val / 2 = b.val / 2
      · let i := a.val / 2
        have hi : i < Q.length := by omega
        let B := Q[i]'hi
        let C := Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega))
        let m₁ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
        let c  := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m₂ := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C
        have hdet_BC : 0 < det2D (B - p₀) (C - p₀) := (hWedgeQ i hi).1
        have hd1 : 0 < det2D (m₁ - p₀) (c - p₀) := by
          have : det2D (m₁ - p₀) (c - p₀) = (1 / 6 : ℝ) * det2D (B - p₀) (C - p₀) := by
            dsimp [m₁, c, det2D]; ring
          linarith
        have hd2 : 0 < det2D (c - p₀) (m₂ - p₀) := by
          have : det2D (c - p₀) (m₂ - p₀) = (1 / 6 : ℝ) * det2D (B - p₀) (C - p₀) := by
            dsimp [c, m₂, det2D]; ring
          linarith
        have ha_slot := (hSecSlot a).1
        have hb_slot := (hSecSlot b).1
        simp only [← hdiv] at hb_slot
        rcases ha_slot with ⟨ha_eq, hLa⟩ | ⟨ha_eq, hLa⟩ <;>
          rcases hb_slot with ⟨hb_eq, hLb⟩ | ⟨hb_eq, hLb⟩
        · exact absurd (Fin.ext (ha_eq.trans hb_eq.symm)) hab
        · rw [hLa, hLb]; exact hAdjDisj p₀ m₁ c m₂ hd1 hd2
        · rw [hLa, hLb]; exact (hAdjDisj p₀ m₁ c m₂ hd1 hd2).symm
        · exact absurd (Fin.ext (ha_eq.trans hb_eq.symm)) hab
      · let ia := a.val / 2
        let ib := b.val / 2
        have hia_Q : ia < Q.length := by omega
        have hib_Q : ib < Q.length := by omega
        have hia_us : ia < us.length := hQ_len ▸ hia_Q
        have hib_us : ib < us.length := hQ_len ▸ hib_Q
        obtain ⟨_, _, _, _, _, τ_a, hτ_a, m_a, hcyc_a, hverts_a⟩ := hWedgeQ ia hia_Q
        obtain ⟨_, _, _, _, _, τ_b, hτ_b, m_b, hcyc_b, hverts_b⟩ := hWedgeQ ib hib_Q
        have hτ_ne : τ_a ≠ τ_b := by
          rintro rfl
          obtain ⟨hd12, hd23, hd31⟩ := hTrisDist τ_a hτ_a
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc_a hcyc_b
          have hus_eq : us[ia]'hia_us = us[ib]'hib_us := by
            rcases hcyc_a with ha | ha | ha <;> rcases hcyc_b with hb | hb | hb <;>
              (injection ha with hua ha'; injection ha' with hva _;
               injection hb with hub hb'; injection hb' with hvb _)
            · exact hva.trans hvb.symm
            · exact absurd (hua.symm.trans hub) hd12
            · exact absurd (hub.symm.trans hua) hd31
            · exact absurd (hub.symm.trans hua) hd12
            · exact hva.trans hvb.symm
            · exact absurd (hua.symm.trans hub) hd23
            · exact absurd (hua.symm.trans hub) hd31
            · exact absurd (hub.symm.trans hua) hd23
            · exact hva.trans hvb.symm
          exact hdiv ((List.Nodup.getElem_inj_iff hus_nd).mp hus_eq)
        have hpm_ne : (τ_a, m_a) ≠ (τ_b, m_b) := fun h => hτ_ne (congrArg Prod.fst h)
        have hDisjT := (hTriConf τ_a hτ_a m_a τ_b hτ_b m_b).1 hpm_ne
        have hHull_a : triHull2D (p₀, Q[ia]'hia_Q, Q[(ia + 1) % Q.length]'(Nat.mod_lt _ (by omega))) =
            triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ_a m_a) := by
          change convexHull ℝ _ = convexHull ℝ (tri2Verts _)
          rw [hverts_a]
        have hHull_b : triHull2D (p₀, Q[ib]'hib_Q, Q[(ib + 1) % Q.length]'(Nat.mod_lt _ (by omega))) =
            triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ_b m_b) := by
          change convexHull ℝ _ = convexHull ℝ (tri2Verts _)
          rw [hverts_b]
        exact Disjoint.mono
          (interior_mono (hHull_a ▸ hSecSubWedge a))
          (interior_mono (hHull_b ▸ hSecSubWedge b))
          hDisjT

    
    have hQ_inj : ∀ (r s : ℕ) (hr : r < Q.length) (hs : s < Q.length),
        Q[r]'hr = Q[s]'hs → r = s := by
      intro r s hr hs hEq
      have hr_u : r < us.length := hQ_len ▸ hr
      have hs_u : s < us.length := hQ_len ▸ hs
      have hQr : Q[r]'hr = fc1tAddZ2 (pFund (us[r]'hr_u)) (shOf u ⟨r, hr_u⟩) := by simp [Q, QOf, us]
      have hQs : Q[s]'hs = fc1tAddZ2 (pFund (us[s]'hs_u)) (shOf u ⟨s, hs_u⟩) := by simp [Q, QOf, us]
      rw [hQr, hQs] at hEq
      exact (List.Nodup.getElem_inj_iff hus_nd).mp (hLiftInj _ _ _ _ hEq).1

    have hp0_ne_Q : ∀ (r : ℕ) (hr : r < Q.length), p₀ ≠ Q[r]'hr := by
      intro r hr hEq
      have hr_u : r < us.length := hQ_len ▸ hr
      have hQr : Q[r]'hr = fc1tAddZ2 (pFund (us[r]'hr_u)) (shOf u ⟨r, hr_u⟩) := by simp [Q, QOf, us]
      have hp0_z : p₀ = fc1tAddZ2 (pFund u) (0, 0) := (hAddZ2_zero _).symm
      rw [hp0_z, hQr] at hEq
      have hu_eq := (hLiftInj _ _ _ _ hEq).1
      exact hu_not (hu_eq ▸ List.getElem_mem _)

    
    have hSecAgree : ∀ S₁ ∈ L, ∀ S₂ ∈ L, ∀ q : ℝ × ℝ,
        inCone p₀ S₁ q → inCone p₀ S₂ q → secLin p₀ S₁ q = secLin p₀ S₂ q := by
      intro S₁ hS₁ S₂ hS₂ q hc₁ hc₂
      rw [List.mem_iff_getElem] at hS₁ hS₂
      rcases hS₁ with ⟨idx_a, hidx_a, rfl⟩
      rcases hS₂ with ⟨idx_b, hidx_b, rfl⟩
      let a : Fin L.length := ⟨idx_a, hidx_a⟩
      let b : Fin L.length := ⟨idx_b, hidx_b⟩
      have hNonneg : ∀ r : Fin L.length, inCone p₀ (L[r.val]'r.isLt) q →
          0 ≤ secLin p₀ (L[r.val]'r.isLt) q := by
        intro r hcr
        obtain ⟨hS1_p0, hDS⟩ := hSecMemProps _ (List.getElem_mem r.isLt)
        have hcr_eq := (hBaryProps p₀ (L[r.val]'r.isLt).2.1 (L[r.val]'r.isLt).2.2 (ne_of_gt hDS)).2.2.2.1 q
        change 0 ≤ det2D _ _ / det2D _ _
        rw [hcr_eq]
        exact add_nonneg (div_nonneg hcr.1 (le_of_lt hDS)) (div_nonneg hcr.2 (le_of_lt hDS))
      let R : ℝ := secLin p₀ (L[a.val]'a.isLt) q + secLin p₀ (L[b.val]'b.isLt) q + 1
      have hR_pos : 0 < R := by
        have h1 := hNonneg a hc₁
        have h2 := hNonneg b hc₂
        dsimp [R]; linarith
      let q' : ℝ × ℝ := p₀ + R⁻¹ • (q - p₀)
      have hScaleSec : ∀ r : Fin L.length,
          secLin p₀ (L[r.val]'r.isLt) q' = R⁻¹ * secLin p₀ (L[r.val]'r.isLt) q := by
        intro r
        dsimp [secLin, q', det2D]
        simp; ring
      have hWedgeFormula : ∀ r : Fin L.length,
          inCone p₀ (L[r.val]'r.isLt) q →
          secLin p₀ (L[r.val]'r.isLt) q' ≤ 1 →
          let ir := r.val / 2
          have hir : ir < Q.length := by omega
          let B_r := Q[ir]'hir
          let C_r := Q[(ir + 1) % Q.length]'(Nat.mod_lt _ (by omega))
          q' ∈ triHull2D (p₀, B_r, C_r) ∧
          secLin p₀ (L[r.val]'r.isLt) q' =
            baryB p₀ B_r C_r q' + baryC p₀ B_r C_r q' +
            max (baryB p₀ B_r C_r q') (baryC p₀ B_r C_r q') := by
        intro r hcr hle1 ir hir B_r C_r
        let S_r := L[r.val]'r.isLt
        obtain ⟨hSr_p0, hDS⟩ := hSecMemProps S_r (List.getElem_mem r.isLt)
        obtain ⟨_, hRecon, _, hNumEq, _⟩ := hBaryProps p₀ S_r.2.1 S_r.2.2 (ne_of_gt hDS)
        have hβ1 : 0 ≤ baryB p₀ S_r.2.1 S_r.2.2 q' := by
          dsimp [baryB, q']
          have hsub : p₀ + R⁻¹ • (q - p₀) - p₀ = R⁻¹ • (q - p₀) := add_sub_cancel_left _ _
          rw [hsub]
          have hdet_sm : det2D (R⁻¹ • (q - p₀)) (S_r.2.2 - p₀) = R⁻¹ * det2D (q - p₀) (S_r.2.2 - p₀) := by
            simp [det2D]; ring
          rw [hdet_sm]
          exact div_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hR_pos)) hcr.1) (le_of_lt hDS)
        have hβ2 : 0 ≤ baryC p₀ S_r.2.1 S_r.2.2 q' := by
          dsimp [baryC, q']
          have hsub : p₀ + R⁻¹ • (q - p₀) - p₀ = R⁻¹ • (q - p₀) := add_sub_cancel_left _ _
          rw [hsub]
          have hdet_sm : det2D (S_r.2.1 - p₀) (R⁻¹ • (q - p₀)) = R⁻¹ * det2D (S_r.2.1 - p₀) (q - p₀) := by
            simp [det2D]; ring
          rw [hdet_sm]
          exact div_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hR_pos)) hcr.2) (le_of_lt hDS)
        have hsec_sum : secLin p₀ S_r q' = baryB p₀ S_r.2.1 S_r.2.2 q' + baryC p₀ S_r.2.1 S_r.2.2 q' :=
          hNumEq q'
        have hβ0 : 0 ≤ baryA p₀ S_r.2.1 S_r.2.2 q' := by
          dsimp only [baryA]; linarith [hsec_sum]
        have hq'_Sr : q' ∈ triHull2D S_r := by
          rw [hTriHullBary]
          refine ⟨baryA p₀ S_r.2.1 S_r.2.2 q', baryB p₀ S_r.2.1 S_r.2.2 q', baryC p₀ S_r.2.1 S_r.2.2 q',
            hβ0, hβ1, hβ2, by dsimp [baryA]; ring, ?_⟩
          rw [hSr_p0]; exact (hRecon q').symm
        have hq'_wedge : q' ∈ triHull2D (p₀, B_r, C_r) := hSecSubWedge r hq'_Sr
        have hdet_BC : 0 < det2D (B_r - p₀) (C_r - p₀) := (hWedgeQ ir hir).1
        have hExactBC := (hBaryProps p₀ B_r C_r (ne_of_gt hdet_BC)).2.2.1
        let β₀ := baryA p₀ S_r.2.1 S_r.2.2 q'
        let β₁ := baryB p₀ S_r.2.1 S_r.2.2 q'
        let β₂ := baryC p₀ S_r.2.1 S_r.2.2 q'
        have hq'_eq : q' = β₀ • p₀ + β₁ • S_r.2.1 + β₂ • S_r.2.2 := (hRecon q').symm
        have hβ_sum1 : β₀ + β₁ + β₂ = 1 := by dsimp [β₀, β₁, β₂, baryA]; ring
        refine ⟨hq'_wedge, ?_⟩
        rcases (hSecSlot r).1 with ⟨_, hLr⟩ | ⟨_, hLr⟩
        · have hq'_BC : q' = (β₀ + β₁ / 2 + β₂ / 3) • p₀ + (β₁ / 2 + β₂ / 3) • B_r + (β₂ / 3) • C_r := by
            rw [hq'_eq]
            have h1 : S_r.2.1 = (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B_r := by simp [S_r, hLr, B_r, ir]
            have h2 : S_r.2.2 = (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B_r + (1 / 3 : ℝ) • C_r := by
              simp [S_r, hLr, B_r, C_r, ir]
            rw [h1, h2]; ext <;> simp <;> ring
          obtain ⟨_, hbB, hbC⟩ := hExactBC (β₀ + β₁ / 2 + β₂ / 3) (β₁ / 2 + β₂ / 3) (β₂ / 3) (by linarith)
          rw [← hq'_BC] at hbB hbC
          have hmax : max (baryB p₀ B_r C_r q') (baryC p₀ B_r C_r q') = β₁ / 2 + β₂ / 3 := by
            rw [hbB, hbC]; exact max_eq_left (by linarith)
          rw [hsec_sum, hmax, hbB, hbC]
          dsimp [β₁, β₂]; ring
        · have hq'_BC : q' = (β₀ + β₁ / 3 + β₂ / 2) • p₀ + (β₁ / 3) • B_r + (β₁ / 3 + β₂ / 2) • C_r := by
            rw [hq'_eq]
            have h1 : S_r.2.1 = (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B_r + (1 / 3 : ℝ) • C_r := by
              simp [S_r, hLr, B_r, C_r, ir]
            have h2 : S_r.2.2 = (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C_r := by simp [S_r, hLr, C_r, ir]
            rw [h1, h2]; ext <;> simp <;> ring
          obtain ⟨_, hbB, hbC⟩ := hExactBC (β₀ + β₁ / 3 + β₂ / 2) (β₁ / 3) (β₁ / 3 + β₂ / 2) (by linarith)
          rw [← hq'_BC] at hbB hbC
          have hmax : max (baryB p₀ B_r C_r q') (baryC p₀ B_r C_r q') = β₁ / 3 + β₂ / 2 := by
            rw [hbB, hbC]; exact max_eq_right (by linarith)
          rw [hsec_sum, hmax, hbB, hbC]
          dsimp [β₁, β₂]; ring

      have hle_a : secLin p₀ (L[a.val]'a.isLt) q' ≤ 1 := by
        rw [hScaleSec a, inv_mul_le_iff₀ hR_pos]
        dsimp [R]; linarith [hNonneg b hc₂]
      have hle_b : secLin p₀ (L[b.val]'b.isLt) q' ≤ 1 := by
        rw [hScaleSec b, inv_mul_le_iff₀ hR_pos]
        dsimp [R]; linarith [hNonneg a hc₁]
      obtain ⟨hq'_wa, hfa⟩ := hWedgeFormula a hc₁ hle_a
      obtain ⟨hq'_wb, hfb⟩ := hWedgeFormula b hc₂ hle_b
      let ia := a.val / 2
      let ib := b.val / 2
      have hia : ia < Q.length := by omega
      have hib : ib < Q.length := by omega
      have hq'_eq_sec : secLin p₀ (L[a.val]'a.isLt) q' = secLin p₀ (L[b.val]'b.isLt) q' := by
        by_cases hij : ia = ib
        · have hij' : a.val / 2 = b.val / 2 := hij
          simp only [hij'] at hfa
          exact hfa.trans hfb.symm
        · let B_a := Q[ia]'hia
          let C_a := Q[(ia + 1) % Q.length]'(Nat.mod_lt _ (by omega))
          let B_b := Q[ib]'hib
          let C_b := Q[(ib + 1) % Q.length]'(Nat.mod_lt _ (by omega))
          obtain ⟨hdet_a, _, _, _, _, τ_a, hτ_a, m_a, _, hverts_a'⟩ := hWedgeQ ia hia
          obtain ⟨hdet_b, _, _, _, _, τ_b, hτ_b, m_b, _, hverts_b'⟩ := hWedgeQ ib hib
          have hq'_Ta : q' ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ_a m_a) := by
            change q' ∈ convexHull ℝ (tri2Verts _); rwa [hverts_a']
          have hq'_Tb : q' ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ_b m_b) := by
            change q' ∈ convexHull ℝ (tri2Verts _); rwa [hverts_b']
          have hq'_inter : q' ∈ convexHull ℝ (({p₀, B_a, C_a} : Set (ℝ × ℝ)) ∩ {p₀, B_b, C_b}) := by
            rw [← hverts_a', ← hverts_b', ← (hTriConf τ_a hτ_a m_a τ_b hτ_b m_b).2]
            exact ⟨hq'_Ta, hq'_Tb⟩
          have hdet_a' : det2D (B_a - p₀) (C_a - p₀) ≠ 0 := ne_of_gt hdet_a
          have hdet_b' : det2D (B_b - p₀) (C_b - p₀) ≠ 0 := ne_of_gt hdet_b
          obtain ⟨⟨_, hBaCa, _⟩, _, hex_a, _, haff_a⟩ := hBaryProps p₀ B_a C_a hdet_a'
          obtain ⟨⟨_, hBbCb, _⟩, _, hex_b, _, haff_b⟩ := hBaryProps p₀ B_b C_b hdet_b'
          have hv_a0 := hex_a 1 0 0 (by norm_num); simp only [one_smul, zero_smul, add_zero] at hv_a0
          have hv_a1 := hex_a 0 1 0 (by norm_num); simp only [one_smul, zero_smul, zero_add, add_zero] at hv_a1
          have hv_a2 := hex_a 0 0 1 (by norm_num); simp only [one_smul, zero_smul, zero_add] at hv_a2
          have hv_b0 := hex_b 1 0 0 (by norm_num); simp only [one_smul, zero_smul, add_zero] at hv_b0
          have hv_b1 := hex_b 0 1 0 (by norm_num); simp only [one_smul, zero_smul, zero_add, add_zero] at hv_b1
          have hv_b2 := hex_b 0 0 1 (by norm_num); simp only [one_smul, zero_smul, zero_add] at hv_b2
          have hBa_ne_Bb : B_a ≠ B_b := fun h => hij (hQ_inj ia ib hia hib h)
          have hCa_ne_Cb : C_a ≠ C_b := by
            intro h
            have hmod_eq : (ia + 1) % Q.length = (ib + 1) % Q.length :=
              hQ_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
            by_cases ha_last : ia + 1 = Q.length <;> by_cases hb_last : ib + 1 = Q.length
            · omega
            · rw [ha_last, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
            · rw [hb_last, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
          have hNotBoth : ¬ (B_a = C_b ∧ C_a = B_b) := by
            rintro ⟨h1, h2⟩
            have hi1 := hQ_inj ia ((ib + 1) % Q.length) hia (Nat.mod_lt _ (by omega)) h1
            have hi2 := hQ_inj ((ia + 1) % Q.length) ib (Nat.mod_lt _ (by omega)) hib h2
            by_cases ha_last : ia + 1 = Q.length <;> by_cases hb_last : ib + 1 = Q.length
            · omega
            · rw [ha_last, Nat.mod_self] at hi2
              rw [← hi2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hi1
              omega
            · rw [hb_last, Nat.mod_self] at hi1
              rw [hi1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hi2
              omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hi1 hi2; omega
          have hp0_Ba := hp0_ne_Q ia hia
          have hp0_Ca := hp0_ne_Q ((ia + 1) % Q.length) (Nat.mod_lt _ (by omega))
          have hp0_Bb := hp0_ne_Q ib hib
          have hp0_Cb := hp0_ne_Q ((ib + 1) % Q.length) (Nat.mod_lt _ (by omega))
          rw [hfa, hfb]
          change baryB p₀ B_a C_a q' + baryC p₀ B_a C_a q' + max (baryB p₀ B_a C_a q') (baryC p₀ B_a C_a q') =
                 baryB p₀ B_b C_b q' + baryC p₀ B_b C_b q' + max (baryB p₀ B_b C_b q') (baryC p₀ B_b C_b q')
          by_cases hBC : B_a = C_b
          · have hCB : C_a ≠ B_b := fun h => hNotBoth ⟨hBC, h⟩
            have hCa_zero : baryC p₀ B_a C_a q' = 0 := by
              refine hAffZeroOnHull (baryC p₀ B_a C_a) _
                (fun x y c d hcd => (haff_a x y c d hcd).2.2) ?_ q' hq'_inter
              rintro z ⟨hz | hz | hz, hzb⟩
              · rw [hz]; exact hv_a0.2.2
              · rw [hz]; exact hv_a1.2.2
              · rw [hz] at hzb
                rcases hzb with h | h | h
                · exact absurd h.symm hp0_Ca
                · exact absurd h hCB
                · exact absurd h hCa_ne_Cb
            have hBb_zero : baryB p₀ B_b C_b q' = 0 := by
              refine hAffZeroOnHull (baryB p₀ B_b C_b) _
                (fun x y c d hcd => (haff_b x y c d hcd).2.1) ?_ q' hq'_inter
              rintro z ⟨hza, hz | hz | hz⟩
              · rw [hz]; exact hv_b0.2.1
              · rw [hz] at hza
                rcases hza with h | h | h
                · exact absurd h.symm hp0_Bb
                · exact absurd h.symm hBa_ne_Bb
                · exact absurd h.symm hCB
              · rw [hz]; exact hv_b2.2.1
            have hEq_BC : baryB p₀ B_a C_a q' = baryC p₀ B_b C_b q' := by
              refine hAffEqOnHull (baryB p₀ B_a C_a) (baryC p₀ B_b C_b) _
                (fun x y c d hcd => (haff_a x y c d hcd).2.1)
                (fun x y c d hcd => (haff_b x y c d hcd).2.2) ?_ q' hq'_inter
              rintro z ⟨hz | hz | hz, hzb⟩
              · rw [hz, hv_a0.2.1, hv_b0.2.2]
              · rw [hz, hv_a1.2.1, hBC, hv_b2.2.2]
              · rw [hz] at hzb
                rcases hzb with h | h | h
                · exact absurd h.symm hp0_Ca
                · exact absurd h hCB
                · exact absurd h hCa_ne_Cb
            rw [hCa_zero, hBb_zero, hEq_BC, max_comm]; ring
          · by_cases hCB : C_a = B_b
            · have hBa_zero : baryB p₀ B_a C_a q' = 0 := by
                refine hAffZeroOnHull (baryB p₀ B_a C_a) _
                  (fun x y c d hcd => (haff_a x y c d hcd).2.1) ?_ q' hq'_inter
                rintro z ⟨hz | hz | hz, hzb⟩
                · rw [hz]; exact hv_a0.2.1
                · rw [hz] at hzb
                  rcases hzb with h | h | h
                  · exact absurd h.symm hp0_Ba
                  · exact absurd h hBa_ne_Bb
                  · exact absurd h hBC
                · rw [hz]; exact hv_a2.2.1
              have hCb_zero : baryC p₀ B_b C_b q' = 0 := by
                refine hAffZeroOnHull (baryC p₀ B_b C_b) _
                  (fun x y c d hcd => (haff_b x y c d hcd).2.2) ?_ q' hq'_inter
                rintro z ⟨hza, hz | hz | hz⟩
                · rw [hz]; exact hv_b0.2.2
                · rw [hz]; exact hv_b1.2.2
                · rw [hz] at hza
                  rcases hza with h | h | h
                  · exact absurd h.symm hp0_Cb
                  · exact absurd h.symm hBC
                  · exact absurd h.symm hCa_ne_Cb
              have hEq_CB : baryC p₀ B_a C_a q' = baryB p₀ B_b C_b q' := by
                refine hAffEqOnHull (baryC p₀ B_a C_a) (baryB p₀ B_b C_b) _
                  (fun x y c d hcd => (haff_a x y c d hcd).2.2)
                  (fun x y c d hcd => (haff_b x y c d hcd).2.1) ?_ q' hq'_inter
                rintro z ⟨hz | hz | hz, hzb⟩
                · rw [hz, hv_a0.2.2, hv_b0.2.1]
                · rw [hz] at hzb
                  rcases hzb with h | h | h
                  · exact absurd h.symm hp0_Ba
                  · exact absurd h hBa_ne_Bb
                  · exact absurd h hBC
                · rw [hz, hv_a2.2.2, hCB, hv_b1.2.1]
              rw [hBa_zero, hCb_zero, hEq_CB, max_comm]; ring
            · have hS_sub_p0 : (({p₀, B_a, C_a} : Set (ℝ × ℝ)) ∩ {p₀, B_b, C_b}) ⊆ {p₀} := by
                rintro z ⟨hz | hz | hz, hzb⟩
                · exact hz
                · rw [hz] at hzb
                  rcases hzb with h | h | h
                  · exact absurd h.symm hp0_Ba
                  · exact absurd h hBa_ne_Bb
                  · exact absurd h hBC
                · rw [hz] at hzb
                  rcases hzb with h | h | h
                  · exact absurd h.symm hp0_Ca
                  · exact absurd h hCB
                  · exact absurd h hCa_ne_Cb
              have hBa_0 : baryB p₀ B_a C_a q' = 0 :=
                hAffZeroOnHull _ _ (fun x y c d hcd => (haff_a x y c d hcd).2.1)
                  (fun z hz => by rw [Set.mem_singleton_iff.mp (hS_sub_p0 hz)]; exact hv_a0.2.1) q' hq'_inter
              have hCa_0 : baryC p₀ B_a C_a q' = 0 :=
                hAffZeroOnHull _ _ (fun x y c d hcd => (haff_a x y c d hcd).2.2)
                  (fun z hz => by rw [Set.mem_singleton_iff.mp (hS_sub_p0 hz)]; exact hv_a0.2.2) q' hq'_inter
              have hBb_0 : baryB p₀ B_b C_b q' = 0 :=
                hAffZeroOnHull _ _ (fun x y c d hcd => (haff_b x y c d hcd).2.1)
                  (fun z hz => by rw [Set.mem_singleton_iff.mp (hS_sub_p0 hz)]; exact hv_b0.2.1) q' hq'_inter
              have hCb_0 : baryC p₀ B_b C_b q' = 0 :=
                hAffZeroOnHull _ _ (fun x y c d hcd => (haff_b x y c d hcd).2.2)
                  (fun z hz => by rw [Set.mem_singleton_iff.mp (hS_sub_p0 hz)]; exact hv_b0.2.2) q' hq'_inter
              rw [hBa_0, hCa_0, hBb_0, hCb_0]
      rw [hScaleSec a, hScaleSec b] at hq'_eq_sec
      exact mul_left_cancel₀ (inv_ne_zero (ne_of_gt hR_pos)) hq'_eq_sec

    have hGaugeOnCone : ∀ S ∈ L, ∀ q : ℝ × ℝ,
        inCone p₀ S q → fc1cDualGauge p₀ Q q = secLin p₀ S q := by
      intro S hS q hcone
      exact hGaugeAuxEval p₀ q (secLin p₀ S q) L ⟨S, hS, hcone⟩
        (fun S' hS' hc' => hSecAgree S' hS' S hS q hc' hcone)

    
    have hConeCover : ∀ q : ℝ × ℝ, ∃ S ∈ L, inCone p₀ S q := by
      let grid9 : List (ℤ × ℤ) :=
        [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (0, 1), (1, -1), (1, 0), (1, 1)]
      let allGridTris : List (CombTri N₂ × (ℤ × ℤ)) :=
        tris₂.flatMap (fun τ => grid9.map (fun m => (τ, m)))
      let awaySets : List (CombTri N₂ × (ℤ × ℤ)) → Set (ℝ × ℝ) := fun M =>
        M.foldr (fun pm acc =>
          let T := fc1tLiftTri2D pFund sh₁ sh₂ pm.1 pm.2
          (if p₀ ∈ tri2Verts T then ∅ else triHull2D T) ∪ acc) ∅
      let K_away := awaySets allGridTris
      have hClosedHull : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D T) := by
        intro T
        let φ : ℝ × ℝ → ℝ × ℝ :=
          fun st => (1 - st.1) • T.1 + (st.1 * (1 - st.2)) • T.2.1 + (st.1 * st.2) • T.2.2
        have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
        have hEqImg : triHull2D T = φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
          ext x
          rw [hTriHullBary, Set.mem_image]
          constructor
          · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
            by_cases hs : α₁ + α₂ = 0
            · have h1 : α₁ = 0 := by linarith
              have h2 : α₂ = 0 := by linarith
              have h0 : α₀ = 1 := by linarith
              refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
              subst h0; subst h1; subst h2
              simp [φ]
            · have hs_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm hs)
              have ht1 : α₂ / (α₁ + α₂) ≤ 1 := by
                have hdiff : 1 - α₂ / (α₁ + α₂) = α₁ / (α₁ + α₂) := by
                  field_simp [ne_of_gt hs_pos]; ring
                have hnn : 0 ≤ 1 - α₂ / (α₁ + α₂) := by
                  rw [hdiff]; exact div_nonneg hα₁ (le_of_lt hs_pos)
                linarith
              refine ⟨(α₁ + α₂, α₂ / (α₁ + α₂)),
                ⟨⟨by linarith, by linarith⟩, ⟨div_nonneg hα₂ (le_of_lt hs_pos), ht1⟩⟩, ?_⟩
              have h0 : α₀ = 1 - (α₁ + α₂) := by linarith
              subst h0
              dsimp [φ]
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
                field_simp [ne_of_gt hs_pos] <;> ring
          · rintro ⟨⟨s, t⟩, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩
            exact ⟨1 - s, s * (1 - t), s * t, by linarith,
              mul_nonneg hs0 (by linarith), mul_nonneg hs0 ht0, by ring, rfl⟩
        rw [hEqImg]
        exact ((isCompact_Icc.prod isCompact_Icc).image hφ_cont).isClosed
      have hAwayClosed : ∀ M : List (CombTri N₂ × (ℤ × ℤ)), IsClosed (awaySets M) := by
        intro M
        induction M with
        | nil => exact isClosed_empty
        | cons hd tl ih =>
          dsimp [awaySets]
          split_ifs
          · exact isClosed_empty.union ih
          · exact (hClosedHull _).union ih
      have hMemAwayIff : ∀ (M : List (CombTri N₂ × (ℤ × ℤ))) (x : ℝ × ℝ),
          x ∈ awaySets M ↔ ∃ pm ∈ M,
            p₀ ∉ tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ pm.1 pm.2) ∧
            x ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ pm.1 pm.2) := by
        intro M x
        induction M with
        | nil => simp [awaySets]
        | cons hd tl ih =>
          dsimp [awaySets]
          rw [Set.mem_union, ih]
          constructor
          · rintro (hhd | ⟨pm, hpm, hnot, hx⟩)
            · by_cases hp : p₀ ∈ tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ hd.1 hd.2)
              · simp [hp] at hhd
              · simp [hp] at hhd
                exact ⟨hd, List.mem_cons_self, hp, hhd⟩
            · exact ⟨pm, List.mem_cons_of_mem _ hpm, hnot, hx⟩
          · rintro ⟨pm, hpm, hnot, hx⟩
            rcases List.mem_cons.mp hpm with rfl | htl
            · left; simp [hnot, hx]
            · exact Or.inr ⟨pm, htl, hnot, hx⟩
      have hp0_not_away : p₀ ∉ K_away := by
        intro hp_in
        rw [hMemAwayIff] at hp_in
        rcases hp_in with ⟨⟨τ, m⟩, hpm_mem, hp_not_v, hp_hull⟩
        have hτ : τ ∈ tris₂ := by
          rw [List.mem_flatMap] at hpm_mem
          rcases hpm_mem with ⟨τ', hτ', hmap⟩
          rw [List.mem_map] at hmap
          rcases hmap with ⟨_, _, heq⟩
          have hτ_eq : τ' = τ := congrArg Prod.fst heq
          exact hτ_eq ▸ hτ'
        have h0_Q : 0 < Q.length := by omega
        obtain ⟨hdet0, _, _, _, _, τ₀, hτ₀, m₀, _, hverts0⟩ := hWedgeQ 0 h0_Q
        let B₀ := Q[0]'h0_Q
        let C₀ := Q[(0 + 1) % Q.length]'(Nat.mod_lt _ h0_Q)
        have hp_T0 : p₀ ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ₀ m₀) := by
          change p₀ ∈ convexHull ℝ (tri2Verts _)
          rw [hverts0]
          exact subset_convexHull ℝ _ (Or.inl rfl)
        have hp_inter : p₀ ∈ convexHull ℝ
            (tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ₀ m₀) ∩
             tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ m)) := by
          rw [← (hTriConf τ₀ hτ₀ m₀ τ hτ m).2]
          exact ⟨hp_T0, hp_hull⟩
        rw [hverts0] at hp_inter
        obtain ⟨_, _, hex0, _, haff0⟩ := hBaryProps p₀ B₀ C₀ (ne_of_gt hdet0)
        have hv0 := hex0 1 0 0 (by norm_num); simp only [one_smul, zero_smul, add_zero] at hv0
        have hv1 := hex0 0 1 0 (by norm_num); simp only [one_smul, zero_smul, zero_add, add_zero] at hv1
        have hv2 := hex0 0 0 1 (by norm_num); simp only [one_smul, zero_smul, zero_add] at hv2
        have hZero := hAffZeroOnHull (baryA p₀ B₀ C₀) _
          (fun x y a b hab => (haff0 x y a b hab).1)
          (fun z hz => by
            rcases hz with ⟨hza, hzb⟩
            rcases hza with hz0 | hz0 | hz0
            · rw [hz0] at hzb; exact absurd hzb hp_not_v
            · rw [hz0]; exact hv1.1
            · rw [hz0]; exact hv2.1)
          p₀ hp_inter
        linarith [hv0.1]
      obtain ⟨ε₀, hε₀, hball₀⟩ :=
        Metric.isOpen_iff.mp (hAwayClosed allGridTris).isOpen_compl p₀ hp0_not_away
      let ε : ℝ := min (ε₀ / 2) (1 / 6)
      have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
      have hBallInCone : ∀ x ∈ Metric.ball p₀ ε, ∃ S ∈ L, inCone p₀ S x := by
        intro x hx_ball
        have hx_dist : dist x p₀ < ε := hx_ball
        have hx_ε0 : x ∈ Metric.ball p₀ ε₀ :=
          lt_of_lt_of_le hx_dist (le_trans (min_le_left _ _) (by linarith))
        have hx_not_away : x ∉ K_away := hball₀ hx_ε0
        have hx_16 : dist x p₀ < 1 / 6 := lt_of_lt_of_le hx_dist (min_le_right _ _)
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hx_16
        have hx1_lt : |x.1 - p₀.1| < 1 / 6 := lt_of_le_of_lt (le_max_left _ _) hx_16
        have hx2_lt : |x.2 - p₀.2| < 1 / 6 := lt_of_le_of_lt (le_max_right _ _) hx_16
        obtain ⟨τ, hτ, m, hx_T⟩ := hTriCover x
        let T := fc1tLiftTri2D pFund sh₁ sh₂ τ m
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, hx_bary⟩ := (hTriHullBary T x).mp hx_T
        obtain ⟨hb12_1, hb12_2, hb13_1, hb13_2, _, _, _⟩ := hTriGeom τ hτ
        let T₀ := fc1tLiftTri2D pFund sh₁ sh₂ τ (0, 0)
        have hd12 : T.2.1 - T.1 = T₀.2.1 - T₀.1 := by
          ext <;> simp [T, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> ring
        have hd13 : T.2.2 - T.1 = T₀.2.2 - T₀.1 := by
          ext <;> simp [T, T₀, fc1tLiftTri2D, fc1tAddZ2] <;> ring
        have hxT1_eq : x - T.1 = α₁ • (T₀.2.1 - T₀.1) + α₂ • (T₀.2.2 - T₀.1) := by
          rw [← hd12, ← hd13, hx_bary]
          have h0 : α₀ = 1 - α₁ - α₂ := by linarith
          subst h0; ext <;> simp <;> ring
        rcases abs_lt.mp hb12_1 with ⟨d12_1a, d12_1b⟩
        rcases abs_lt.mp hb12_2 with ⟨d12_2a, d12_2b⟩
        rcases abs_lt.mp hb13_1 with ⟨d13_1a, d13_1b⟩
        rcases abs_lt.mp hb13_2 with ⟨d13_2a, d13_2b⟩
        rcases abs_lt.mp hx1_lt with ⟨hx1a, hx1b⟩
        rcases abs_lt.mp hx2_lt with ⟨hx2a, hx2b⟩
        obtain ⟨hp_u1a, hp_u1b, hp_u2a, hp_u2b⟩ := hpFundBox u
        obtain ⟨hp_t1a, hp_t1b, hp_t2a, hp_t2b⟩ := hpFundBox τ.1
        have hxT1_1a : -(1 / 3 : ℝ) ≤ (x - T.1).1 := by
          rw [hxT1_eq]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
        have hxT1_1b : (x - T.1).1 ≤ 1 / 3 := by
          rw [hxT1_eq]; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith
        have hxT1_2a : -(1 / 3 : ℝ) ≤ (x - T.1).2 := by
          rw [hxT1_eq]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
        have hxT1_2b : (x - T.1).2 ≤ 1 / 3 := by
          rw [hxT1_eq]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
        have hm1_eq : (m.1 : ℝ) = (x.1 - p₀.1) - (x - T.1).1 - ((pFund τ.1).1 - p₀.1) := by
          dsimp [T, fc1tLiftTri2D, fc1tAddZ2]; ring
        have hm2_eq : (m.2 : ℝ) = (x.2 - p₀.2) - (x - T.1).2 - ((pFund τ.1).2 - p₀.2) := by
          dsimp [T, fc1tLiftTri2D, fc1tAddZ2]; ring
        have hm1_lo : (-2 : ℤ) < m.1 := by
          have : (-2 : ℝ) < (m.1 : ℝ) := by linarith
          exact_mod_cast this
        have hm1_hi : m.1 < (2 : ℤ) := by
          have : (m.1 : ℝ) < (2 : ℝ) := by linarith
          exact_mod_cast this
        have hm2_lo : (-2 : ℤ) < m.2 := by
          have : (-2 : ℝ) < (m.2 : ℝ) := by linarith
          exact_mod_cast this
        have hm2_hi : m.2 < (2 : ℤ) := by
          have : (m.2 : ℝ) < (2 : ℝ) := by linarith
          exact_mod_cast this
        have hm_grid : m ∈ grid9 := by
          rcases m with ⟨mx, my⟩
          dsimp at hm1_lo hm1_hi hm2_lo hm2_hi
          have hmx : mx = -1 ∨ mx = 0 ∨ mx = 1 := by omega
          have hmy : my = -1 ∨ my = 0 ∨ my = 1 := by omega
          rcases hmx with rfl | rfl | rfl <;> rcases hmy with rfl | rfl | rfl <;> simp [grid9]
        have hpm_all : (τ, m) ∈ allGridTris :=
          List.mem_flatMap.mpr ⟨τ, hτ, List.mem_map.mpr ⟨m, hm_grid, rfl⟩⟩
        have hp0_in_T : p₀ ∈ tri2Verts T := by
          by_contra hp_not
          exact hx_not_away ((hMemAwayIff allGridTris x).mpr ⟨(τ, m), hpm_all, hp_not, hx_T⟩)
        have hex_wedge : ∃ (v w : Fin N₂) (B' C' : ℝ × ℝ) (δ_B δ_C : ℤ × ℤ),
            (v, w) ∈ combLinkArrows tris₂ u ∧
            B' = fc1tAddZ2 (pFund v) δ_B ∧
            C' = fc1tAddZ2 (pFund w) δ_C ∧
            |(B' - p₀).1| < 1 / 3 ∧ |(B' - p₀).2| < 1 / 3 ∧
            |(C' - p₀).1| < 1 / 3 ∧ |(C' - p₀).2| < 1 / 3 ∧
            tri2Verts T = {p₀, B', C'} := by
          have hp0_z : p₀ = fc1tAddZ2 (pFund u) (0, 0) := (hAddZ2_zero _).symm
          rcases hp0_in_T with hp1 | hp2 | hp3
          · obtain ⟨hu_eq, hm_eq⟩ := hLiftInj u τ.1 (0, 0) m (hp0_z.symm.trans hp1)
            obtain ⟨_, harrow, _, δ_B, δ_C, hB, hC, _, hb1, hb2, hc1, hc2, hverts⟩ :=
              hCycNorm τ hτ m u τ.2.1 τ.2.2 m T.1 T.2.1 T.2.2
                (Or.inl ⟨hu_eq, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            have hm_diff : (m.1 - m.1, m.2 - m.2) = m := by
              rw [← hm_eq]; rfl
            rw [hm_diff] at hverts
            exact ⟨τ.2.1, τ.2.2, _, _, δ_B, δ_C, harrow, hB, hC, hb1, hb2, hc1, hc2, hverts⟩
          · obtain ⟨hu_eq, hm_eq⟩ := hLiftInj u τ.2.1 (0, 0) ((sh₁ τ).1 + m.1, (sh₁ τ).2 + m.2)
              (hp0_z.symm.trans hp2)
            obtain ⟨_, harrow, _, δ_B, δ_C, hB, hC, _, hb1, hb2, hc1, hc2, hverts⟩ :=
              hCycNorm τ hτ m u τ.2.2 τ.1 ((sh₁ τ).1 + m.1, (sh₁ τ).2 + m.2) T.2.1 T.2.2 T.1
                (Or.inr (Or.inl ⟨hu_eq, rfl, rfl, rfl, rfl, rfl, rfl⟩))
            have hm1 : (sh₁ τ).1 + m.1 = 0 := (congrArg Prod.fst hm_eq).symm
            have hm2 : (sh₁ τ).2 + m.2 = 0 := (congrArg Prod.snd hm_eq).symm
            have hm_diff : (m.1 - ((sh₁ τ).1 + m.1), m.2 - ((sh₁ τ).2 + m.2)) = m := by
              ext <;> simp [hm1, hm2]
            rw [hm_diff] at hverts
            exact ⟨τ.2.2, τ.1, _, _, δ_B, δ_C, harrow, hB, hC, hb1, hb2, hc1, hc2, hverts⟩
          · obtain ⟨hu_eq, hm_eq⟩ := hLiftInj u τ.2.2 (0, 0) ((sh₂ τ).1 + m.1, (sh₂ τ).2 + m.2)
              (hp0_z.symm.trans hp3)
            obtain ⟨_, harrow, _, δ_B, δ_C, hB, hC, _, hb1, hb2, hc1, hc2, hverts⟩ :=
              hCycNorm τ hτ m u τ.1 τ.2.1 ((sh₂ τ).1 + m.1, (sh₂ τ).2 + m.2) T.2.2 T.1 T.2.1
                (Or.inr (Or.inr ⟨hu_eq, rfl, rfl, rfl, rfl, rfl, rfl⟩))
            have hm1 : (sh₂ τ).1 + m.1 = 0 := (congrArg Prod.fst hm_eq).symm
            have hm2 : (sh₂ τ).2 + m.2 = 0 := (congrArg Prod.snd hm_eq).symm
            have hm_diff : (m.1 - ((sh₂ τ).1 + m.1), m.2 - ((sh₂ τ).2 + m.2)) = m := by
              ext <;> simp [hm1, hm2]
            rw [hm_diff] at hverts
            exact ⟨τ.1, τ.2.1, _, _, δ_B, δ_C, harrow, hB, hC, hb1, hb2, hc1, hc2, hverts⟩
        rcases hex_wedge with ⟨v, w, B', C', δ_B, δ_C, harrow, hB', hC', hb1, hb2, hc1, hc2, hverts⟩
        rw [(husSpec u).2.2.2.mem_iff, List.mem_map] at harrow
        rcases harrow with ⟨i, _, hi_vw⟩
        have hv_eq : us[i.val]'i.isLt = v := congrArg Prod.fst hi_vw
        let next_i : Fin us.length := ⟨(i.val + 1) % us.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        have hw_eq : us[next_i.val]'next_i.isLt = w := congrArg Prod.snd hi_vw
        have hi_Q : i.val < Q.length := hQ_len.symm ▸ i.isLt
        have hni_Q : next_i.val < Q.length := hQ_len.symm ▸ next_i.isLt
        obtain ⟨hdet_i, hbi1, hbi2, hci1, hci2, _⟩ := hBaseWedge u i hi_Q hni_Q
        have hQi : Q[i.val]'hi_Q = fc1tAddZ2 (pFund v) (shOf u i) := by
          simp [Q, QOf, us, ← hv_eq]
        have hQni : Q[next_i.val]'hni_Q = fc1tAddZ2 (pFund w) (shOf u next_i) := by
          simp [Q, QOf, us, ← hw_eq]
        rw [hQi] at hbi1 hbi2
        rw [hQni] at hci1 hci2
        rw [hB'] at hb1 hb2
        rw [hC'] at hc1 hc2
        have hδB_eq : δ_B = shOf u i := hNearShiftUniq u v δ_B (shOf u i) hb1 hb2 hbi1 hbi2
        have hδC_eq : δ_C = shOf u next_i := hNearShiftUniq u w δ_C (shOf u next_i) hc1 hc2 hci1 hci2
        have hB'_eq : B' = Q[i.val]'hi_Q := by rw [hB', hQi, hδB_eq]
        have hC'_eq : C' = Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega)) := by
          have hmod : (i.val + 1) % Q.length = next_i.val := by simp [next_i, hQ_len]
          rw [hC', hδC_eq, ← hQni]; congr 1; exact hmod.symm
        have hx_wedge : x ∈ triHull2D (p₀, Q[i.val]'hi_Q, Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
          have hEqHull : triHull2D T = triHull2D (p₀, Q[i.val]'hi_Q, Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
            change convexHull ℝ (tri2Verts T) = convexHull ℝ _
            rw [hverts, hB'_eq, hC'_eq]
          rwa [← hEqHull]
        obtain ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγ_sum, hx_lam⟩ := (hTriHullBary _ x).mp hx_wedge
        let B_i := Q[i.val]'hi_Q
        let C_i := Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (by omega))
        have hdet_BC : 0 < det2D (B_i - p₀) (C_i - p₀) := by
          have hmod : (i.val + 1) % Q.length = next_i.val := by simp [next_i, hQ_len]
          simpa only [B_i, C_i, p₀, hmod] using hdet_i
        obtain ⟨heven, hodd⟩ := hL_idx i.val hi_Q
        rcases le_total γ₂ γ₁ with hle | hle
        · refine ⟨L[2 * i.val]'(by omega), List.getElem_mem _, ?_⟩
          rw [heven]
          dsimp [inCone]
          have h1 : det2D (x - p₀) (((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B_i + (1 / 3 : ℝ) • C_i) - p₀) =
              ((γ₁ - γ₂) / 3) * det2D (B_i - p₀) (C_i - p₀) := by
            rw [hx_lam]
            have h0 : γ₀ = 1 - γ₁ - γ₂ := by linarith
            subst h0; simp [det2D]; ring
          have h2 : det2D (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B_i) - p₀) (x - p₀) =
              (γ₂ / 2) * det2D (B_i - p₀) (C_i - p₀) := by
            rw [hx_lam]
            have h0 : γ₀ = 1 - γ₁ - γ₂ := by linarith
            subst h0; simp [det2D]; ring
          rw [h1, h2]
          exact ⟨by nlinarith, by nlinarith⟩
        · refine ⟨L[2 * i.val + 1]'(by omega), List.getElem_mem _, ?_⟩
          rw [hodd]
          dsimp [inCone]
          have h1 : det2D (x - p₀) (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C_i) - p₀) =
              (γ₁ / 2) * det2D (B_i - p₀) (C_i - p₀) := by
            rw [hx_lam]
            have h0 : γ₀ = 1 - γ₁ - γ₂ := by linarith
            subst h0; simp [det2D]; ring
          have h2 : det2D (((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B_i + (1 / 3 : ℝ) • C_i) - p₀) (x - p₀) =
              ((γ₂ - γ₁) / 3) * det2D (B_i - p₀) (C_i - p₀) := by
            rw [hx_lam]
            have h0 : γ₀ = 1 - γ₁ - γ₂ := by linarith
            subst h0; simp [det2D]; ring
          rw [h1, h2]
          exact ⟨by nlinarith, by nlinarith⟩

      intro q
      let t : ℝ := (ε / 2) / (‖q - p₀‖ + 1)
      have ht : 0 < t := div_pos (half_pos hε_pos) (by linarith [norm_nonneg (q - p₀)])
      let x : ℝ × ℝ := p₀ + t • (q - p₀)
      have hx_ball : x ∈ Metric.ball p₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht)]
        have hmul : t * (‖q - p₀‖ + 1) = ε / 2 :=
          div_mul_cancel₀ _ (by linarith [norm_nonneg (q - p₀)])
        linarith [norm_nonneg (q - p₀)]
      obtain ⟨S, hS, hx_cone⟩ := hBallInCone x hx_ball
      refine ⟨S, hS, ?_⟩
      have h1 : det2D (x - p₀) (S.2.2 - p₀) = t * det2D (q - p₀) (S.2.2 - p₀) := by
        dsimp [x, det2D]; simp; ring
      have h2 : det2D (S.2.1 - p₀) (x - p₀) = t * det2D (S.2.1 - p₀) (q - p₀) := by
        dsimp [x, det2D]; simp; ring
      rcases hx_cone with ⟨hc1, hc2⟩
      rw [h1] at hc1; rw [h2] at hc2
      exact ⟨nonneg_of_mul_nonneg_right hc1 ht, nonneg_of_mul_nonneg_right hc2 ht⟩

    
    have hContGauge : Continuous (fc1cDualGauge p₀ Q) := by
      have hClosedCone : ∀ S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed {q | inCone p₀ S q} := by
        intro S
        have hc1 : Continuous (fun q : ℝ × ℝ => det2D (q - p₀) (S.2.2 - p₀)) := by
          unfold det2D; fun_prop
        have hc2 : Continuous (fun q : ℝ × ℝ => det2D (S.2.1 - p₀) (q - p₀)) := by
          unfold det2D; fun_prop
        exact (isClosed_le continuous_const hc1).inter (isClosed_le continuous_const hc2)
      have hContSecLin : ∀ S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), Continuous (secLin p₀ S) := by
        intro S
        unfold secLin det2D; fun_prop
      have hInd : ∀ M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
          (∀ S ∈ M, S ∈ L) →
          let U := M.foldr (fun S acc => {q | inCone p₀ S q} ∪ acc) ∅
          IsClosed U ∧ ContinuousOn (fc1cDualGauge p₀ Q) U := by
        intro M
        induction M with
        | nil =>
          intro _
          exact ⟨isClosed_empty, continuousOn_empty _⟩
        | cons S tl ih =>
          intro hSub
          obtain ⟨hcl_tl, hcont_tl⟩ := ih (fun S' hS' => hSub S' (List.mem_cons_of_mem _ hS'))
          have hS_L : S ∈ L := hSub S (List.mem_cons_self)
          have hEqOn : Set.EqOn (fc1cDualGauge p₀ Q) (secLin p₀ S) {q | inCone p₀ S q} :=
            fun q hq => hGaugeOnCone S hS_L q hq
          have hcont_S : ContinuousOn (fc1cDualGauge p₀ Q) {q | inCone p₀ S q} :=
            (hContSecLin S).continuousOn.congr hEqOn
          exact ⟨(hClosedCone S).union hcl_tl,
            ContinuousOn.union_of_isClosed hcont_S hcont_tl (hClosedCone S) hcl_tl⟩
      have hMemFoldr : ∀ (M : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
          (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (q : ℝ × ℝ),
          S ∈ M → inCone p₀ S q →
          q ∈ M.foldr (fun S' acc => {x | inCone p₀ S' x} ∪ acc) ∅ := by
        intro M S q hSM hcone
        induction M with
        | nil => cases hSM
        | cons hd tl ih =>
          rcases List.mem_cons.mp hSM with rfl | htl
          · exact Or.inl hcone
          · exact Or.inr (ih htl)
      have hUnivEq : L.foldr (fun S acc => {q | inCone p₀ S q} ∪ acc) ∅ = Set.univ := by
        ext q
        simp only [Set.mem_univ, iff_true]
        obtain ⟨S, hS, hcone⟩ := hConeCover q
        exact hMemFoldr L S q hS hcone
      have hContUniv := (hInd L (fun _ h => h)).2
      rw [hUnivEq] at hContUniv
      exact continuousOn_univ.mp hContUniv

    
    have hBaryEval : ∀ S ∈ L, ∀ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        fc1cDualGauge p₀ Q (α₀ • p₀ + α₁ • S.2.1 + α₂ • S.2.2) = α₁ + α₂ := by
      intro S hS α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
      obtain ⟨_, hDS⟩ := hSecMemProps S hS
      obtain ⟨_, _, hex, hnum, _⟩ := hBaryProps p₀ S.2.1 S.2.2 (ne_of_gt hDS)
      let q := α₀ • p₀ + α₁ • S.2.1 + α₂ • S.2.2
      obtain ⟨_, hbB, hbC⟩ := hex α₀ α₁ α₂ hsum
      have hcone : inCone p₀ S q := by
        have h1 : det2D (q - p₀) (S.2.2 - p₀) = α₁ * det2D (S.2.1 - p₀) (S.2.2 - p₀) := by
          have := hbB; dsimp [baryB] at this
          exact (div_eq_iff (ne_of_gt hDS)).mp this
        have h2 : det2D (S.2.1 - p₀) (q - p₀) = α₂ * det2D (S.2.1 - p₀) (S.2.2 - p₀) := by
          have := hbC; dsimp [baryC] at this
          exact (div_eq_iff (ne_of_gt hDS)).mp this
        exact ⟨by rw [h1]; exact mul_nonneg hα₁ (le_of_lt hDS),
               by rw [h2]; exact mul_nonneg hα₂ (le_of_lt hDS)⟩
      rw [hGaugeOnCone S hS q hcone]
      dsimp [secLin]
      rw [hnum q, hbB, hbC]

    
    have hStarChar : ∀ q : ℝ × ℝ, q ∈ fc1cDualStarSet p₀ Q ↔
        (0 ≤ fc1cDualGauge p₀ Q q ∧ fc1cDualGauge p₀ Q q ≤ 1) := by
      intro q
      constructor
      · intro hq
        unfold fc1cDualStarSet at hq
        rw [Set.mem_iUnion₂] at hq
        rcases hq with ⟨S, hS, hq_hull⟩
        obtain ⟨hS1_p0, _⟩ := hSecMemProps S hS
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩ := (hTriHullBary S q).mp hq_hull
        rw [hS1_p0, hBaryEval S hS α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum]
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hge0, hle1⟩
        obtain ⟨S, hS, hcone⟩ := hConeCover q
        obtain ⟨hS1_p0, hDS⟩ := hSecMemProps S hS
        obtain ⟨_, hRecon, _, hnum, _⟩ := hBaryProps p₀ S.2.1 S.2.2 (ne_of_gt hDS)
        have hval : secLin p₀ S q = fc1cDualGauge p₀ Q q := (hGaugeOnCone S hS q hcone).symm
        have hβ1 : 0 ≤ baryB p₀ S.2.1 S.2.2 q := div_nonneg hcone.1 (le_of_lt hDS)
        have hβ2 : 0 ≤ baryC p₀ S.2.1 S.2.2 q := div_nonneg hcone.2 (le_of_lt hDS)
        have hβ_sum : baryB p₀ S.2.1 S.2.2 q + baryC p₀ S.2.1 S.2.2 q = fc1cDualGauge p₀ Q q := by
          rw [← hnum q]; exact hval
        have hβ0 : 0 ≤ baryA p₀ S.2.1 S.2.2 q := by dsimp [baryA]; linarith
        unfold fc1cDualStarSet
        refine Set.mem_biUnion hS ((hTriHullBary S q).mpr
          ⟨baryA p₀ S.2.1 S.2.2 q, baryB p₀ S.2.1 S.2.2 q, baryC p₀ S.2.1 S.2.2 q,
           hβ0, hβ1, hβ2, by dsimp [baryA]; ring, ?_⟩)
        rw [hS1_p0]; exact (hRecon q).symm

    
    have hRimAndBound : ∀ q ∈ fc1cDualStarSet p₀ Q,
        (q ∈ fc1cDualRimSet p₀ Q ↔ fc1cDualGauge p₀ Q q = 1) ∧
        |(q - p₀).1| < 2 / 9 ∧ |(q - p₀).2| < 2 / 9 := by
      intro q hq_star
      refine ⟨?_, ?_⟩
      · constructor
        · intro hq_rim
          unfold fc1cDualRimSet at hq_rim
          rw [Set.mem_iUnion₂] at hq_rim
          rcases hq_rim with ⟨S, hS, hseg⟩
          rw [segment_eq_image] at hseg
          rcases hseg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
          have hq_eq : (1 - t) • S.2.1 + t • S.2.2 =
              (0 : ℝ) • p₀ + (1 - t) • S.2.1 + t • S.2.2 := by simp
          dsimp only
          rw [hq_eq, hBaryEval S hS 0 (1 - t) t (by norm_num) (by linarith) ht0 (by ring)]
          ring
        · intro hrho1
          unfold fc1cDualStarSet at hq_star
          rw [Set.mem_iUnion₂] at hq_star
          rcases hq_star with ⟨S, hS, hq_hull⟩
          obtain ⟨hS1_p0, _⟩ := hSecMemProps S hS
          obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩ := (hTriHullBary S q).mp hq_hull
          rw [hS1_p0] at hrho1 ⊢
          have hev := hBaryEval S hS α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
          have hα0_zero : α₀ = 0 := by linarith
          have hα1_eq : α₁ = 1 - α₂ := by linarith
          subst hα0_zero; subst hα1_eq
          unfold fc1cDualRimSet
          refine Set.mem_biUnion hS ?_
          rw [segment_eq_image]
          exact ⟨α₂, ⟨hα₂, by linarith⟩, by simp⟩
      · unfold fc1cDualStarSet at hq_star
        rw [Set.mem_iUnion₂] at hq_star
        rcases hq_star with ⟨S, hS, hq_hull⟩
        rw [List.mem_iff_getElem] at hS
        rcases hS with ⟨idx, hidx, rfl⟩
        let a : Fin L.length := ⟨idx, hidx⟩
        let i := a.val / 2
        have hi : i < Q.length := by omega
        let B := Q[i]'hi
        let C := Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega))
        obtain ⟨_, hb1', hb2', hc1', hc2', _⟩ := hWedgeQ i hi
        rcases abs_lt.mp hb1' with ⟨hb1a, hb1b⟩
        rcases abs_lt.mp hb2' with ⟨hb2a, hb2b⟩
        rcases abs_lt.mp hc1' with ⟨hc1a, hc1b⟩
        rcases abs_lt.mp hc2' with ⟨hc2a, hc2b⟩
        let Box29 : Set (ℝ × ℝ) := {x | |(x - p₀).1| < 2 / 9 ∧ |(x - p₀).2| < 2 / 9}
        have hConvBox : Convex ℝ Box29 := by
          intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ α β hα hβ hαβ
          rcases abs_lt.mp hx1 with ⟨hx1a, hx1b⟩
          rcases abs_lt.mp hx2 with ⟨hx2a, hx2b⟩
          rcases abs_lt.mp hy1 with ⟨hy1a, hy1b⟩
          rcases abs_lt.mp hy2 with ⟨hy2a, hy2b⟩
          have hd : (α • x + β • y) - p₀ = α • (x - p₀) + β • (y - p₀) := by
            have hβ' : β = 1 - α := by linarith
            subst hβ'; ext <;> simp <;> ring
          refine ⟨?_, ?_⟩
          · rw [hd, abs_lt]
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            rcases eq_or_lt_of_le hα with rfl | hα_pos
            · have : β = 1 := by linarith
              subst this; exact ⟨by linarith, by linarith⟩
            · exact ⟨by nlinarith, by nlinarith⟩
          · rw [hd, abs_lt]
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            rcases eq_or_lt_of_le hα with rfl | hα_pos
            · have : β = 1 := by linarith
              subst this; exact ⟨by linarith, by linarith⟩
            · exact ⟨by nlinarith, by nlinarith⟩
        have hp_box : p₀ ∈ Box29 := ⟨by simp, by simp⟩
        have hm1_box : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B ∈ Box29 := by
          refine ⟨abs_lt.mpr ?_, abs_lt.mpr ?_⟩
          · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            exact ⟨by linarith [show (B - p₀).1 = B.1 - p₀.1 from rfl],
                   by linarith [show (B - p₀).1 = B.1 - p₀.1 from rfl]⟩
          · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            exact ⟨by linarith [show (B - p₀).2 = B.2 - p₀.2 from rfl],
                   by linarith [show (B - p₀).2 = B.2 - p₀.2 from rfl]⟩
        have hm2_box : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C ∈ Box29 := by
          refine ⟨abs_lt.mpr ?_, abs_lt.mpr ?_⟩
          · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            exact ⟨by linarith [show (C - p₀).1 = C.1 - p₀.1 from rfl],
                   by linarith [show (C - p₀).1 = C.1 - p₀.1 from rfl]⟩
          · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            exact ⟨by linarith [show (C - p₀).2 = C.2 - p₀.2 from rfl],
                   by linarith [show (C - p₀).2 = C.2 - p₀.2 from rfl]⟩
        have hc_box : (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C ∈ Box29 := by
          refine ⟨abs_lt.mpr ?_, abs_lt.mpr ?_⟩
          · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            exact ⟨by linarith [show (B - p₀).1 = B.1 - p₀.1 from rfl,
                                show (C - p₀).1 = C.1 - p₀.1 from rfl],
                   by linarith [show (B - p₀).1 = B.1 - p₀.1 from rfl,
                                show (C - p₀).1 = C.1 - p₀.1 from rfl]⟩
          · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            exact ⟨by linarith [show (B - p₀).2 = B.2 - p₀.2 from rfl,
                                show (C - p₀).2 = C.2 - p₀.2 from rfl],
                   by linarith [show (B - p₀).2 = B.2 - p₀.2 from rfl,
                                show (C - p₀).2 = C.2 - p₀.2 from rfl]⟩
        rcases (hSecSlot a).1 with ⟨_, hLa⟩ | ⟨_, hLa⟩
        · rw [hLa] at hq_hull
          refine convexHull_min ?_ hConvBox hq_hull
          rintro x (hx | hx | hx)
          · rw [hx]; exact hp_box
          · rw [hx]; exact hm1_box
          · rw [hx]; exact hc_box
        · rw [hLa] at hq_hull
          refine convexHull_min ?_ hConvBox hq_hull
          rintro x (hx | hx | hx)
          · rw [hx]; exact hp_box
          · rw [hx]; exact hc_box
          · rw [hx]; exact hm2_box

    exact ⟨fun S hS => (hSecMemProps S hS).2, hSecDisj, hContGauge, hBaryEval,
           hStarChar, hRimAndBound,
           fun q => let ⟨S, hS, hc⟩ := hConeCover q; ⟨S, hS, hc, hGaugeOnCone S hS q hc⟩,
           hGaugeOnCone⟩

  
  have hGlobalCover : ∀ q : ℝ × ℝ, ∃ u : Fin N₂, ∃ m : ℤ × ℤ,
      fc1tAddZ2 q (-m.1, -m.2) ∈ fc1cDualStarSet (pFund u) (QOf u) := by
    intro q
    obtain ⟨τ, hτ, μ, hq_T⟩ := hTriCover q
    let T := fc1tLiftTri2D pFund sh₁ sh₂ τ μ
    obtain ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγ_sum, hq_eq⟩ := (hTriHullBary T q).mp hq_T
    have hSlotStar : ∀ (u v w : Fin N₂) (m : ℤ × ℤ) (A B C : ℝ × ℝ) (a b c : ℝ),
        0 ≤ a → 0 ≤ b → 0 ≤ c → b ≤ a → c ≤ a → a + b + c = 1 →
        q = a • A + b • B + c • C →
        ((u = τ.1 ∧ v = τ.2.1 ∧ w = τ.2.2 ∧ m = μ ∧ A = T.1 ∧ B = T.2.1 ∧ C = T.2.2) ∨
         (u = τ.2.1 ∧ v = τ.2.2 ∧ w = τ.1 ∧
            m = ((sh₁ τ).1 + μ.1, (sh₁ τ).2 + μ.2) ∧ A = T.2.1 ∧ B = T.2.2 ∧ C = T.1) ∨
         (u = τ.2.2 ∧ v = τ.1 ∧ w = τ.2.1 ∧
            m = ((sh₂ τ).1 + μ.1, (sh₂ τ).2 + μ.2) ∧ A = T.2.2 ∧ B = T.1 ∧ C = T.2.1)) →
        fc1tAddZ2 q (-m.1, -m.2) ∈ fc1cDualStarSet (pFund u) (QOf u) := by
      intro u v w m A B C a b c ha hb hc hba hca habc hq_abc hslot
      obtain ⟨_, harrow, hA', δ_B, δ_C, hB', hC', _, hb1, hb2, hc1, hc2, _⟩ :=
        hCycNorm τ hτ μ u v w m A B C hslot
      rw [(husSpec u).2.2.2.mem_iff, List.mem_map] at harrow
      rcases harrow with ⟨i, _, hi_vw⟩
      have hv_eq : (usOf u)[i.val]'i.isLt = v := congrArg Prod.fst hi_vw
      let next_i : Fin (usOf u).length :=
        ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      have hw_eq : (usOf u)[next_i.val]'next_i.isLt = w := congrArg Prod.snd hi_vw
      have hi_Q : i.val < (QOf u).length := (List.length_ofFn).symm ▸ i.isLt
      have hni_Q : next_i.val < (QOf u).length := (List.length_ofFn).symm ▸ next_i.isLt
      obtain ⟨_, hbi1, hbi2, hci1, hci2, _⟩ := hBaseWedge u i hi_Q hni_Q
      have hQi : (QOf u)[i.val]'hi_Q = fc1tAddZ2 (pFund v) (shOf u i) := by
        simp [QOf, ← hv_eq]
      have hQni : (QOf u)[next_i.val]'hni_Q = fc1tAddZ2 (pFund w) (shOf u next_i) := by
        simp [QOf, ← hw_eq]
      rw [hQi] at hbi1 hbi2
      rw [hQni] at hci1 hci2
      rw [hB'] at hb1 hb2
      rw [hC'] at hc1 hc2
      have hδB_eq : δ_B = shOf u i := hNearShiftUniq u v δ_B (shOf u i) hb1 hb2 hbi1 hbi2
      have hδC_eq : δ_C = shOf u next_i := hNearShiftUniq u w δ_C (shOf u next_i) hc1 hc2 hci1 hci2
      have hB_Qi : fc1tAddZ2 B (-m.1, -m.2) = (QOf u)[i.val]'hi_Q := by rw [hB', hQi, hδB_eq]
      have hC_Qni : fc1tAddZ2 C (-m.1, -m.2) =
          (QOf u)[(i.val + 1) % (QOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi_Q)) := by
        have hmod : (i.val + 1) % (QOf u).length = next_i.val := by simp [next_i, QOf]
        rw [hC', hδC_eq, ← hQni]; congr 1; exact hmod.symm
      have hq'_eq : fc1tAddZ2 q (-m.1, -m.2) =
          a • pFund u + b • ((QOf u)[i.val]'hi_Q) +
          c • ((QOf u)[(i.val + 1) % (QOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi_Q))) := by
        rw [hq_abc, hAddZ2_combo A B C a b c (-m.1, -m.2) habc, hA', hB_Qi, hC_Qni]
      let p₀ := pFund u
      let B₀ := (QOf u)[i.val]'hi_Q
      let C₀ := (QOf u)[(i.val + 1) % (QOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi_Q))
      rcases le_total c b with hcb | hbc
      · let S_ev := (p₀, (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B₀,
          (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B₀ + (1 / 3 : ℝ) • C₀)
        have hS_mem : S_ev ∈ fc1cDualSectors p₀ (QOf u) := by
          unfold fc1cDualSectors
          exact List.mem_flatMap.mpr ⟨⟨i.val, hi_Q⟩, List.mem_finRange _, List.mem_cons_self⟩
        refine Set.mem_biUnion hS_mem ((hTriHullBary S_ev _).mpr
          ⟨a - b, 2 * (b - c), 3 * c, by linarith, by linarith, by linarith, by linarith, ?_⟩)
        rw [hq'_eq]; dsimp [S_ev, p₀, B₀, C₀]; ext <;> simp <;> ring
      · let S_od := (p₀, (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B₀ + (1 / 3 : ℝ) • C₀,
          (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C₀)
        have hS_mem : S_od ∈ fc1cDualSectors p₀ (QOf u) := by
          unfold fc1cDualSectors
          exact List.mem_flatMap.mpr ⟨⟨i.val, hi_Q⟩, List.mem_finRange _,
            List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
        refine Set.mem_biUnion hS_mem ((hTriHullBary S_od _).mpr
          ⟨a - c, 3 * b, 2 * (c - b), by linarith, by linarith, by linarith, by linarith, ?_⟩)
        rw [hq'_eq]; dsimp [S_od, p₀, B₀, C₀]; ext <;> simp <;> ring

    rcases le_total γ₁ γ₀ with h10 | h01
    · rcases le_total γ₂ γ₀ with h20 | h02
      · exact ⟨τ.1, μ, hSlotStar τ.1 τ.2.1 τ.2.2 μ T.1 T.2.1 T.2.2 γ₀ γ₁ γ₂
          hγ₀ hγ₁ hγ₂ h10 h20 hγ_sum hq_eq (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩
      · exact ⟨τ.2.2, ((sh₂ τ).1 + μ.1, (sh₂ τ).2 + μ.2),
          hSlotStar τ.2.2 τ.1 τ.2.1 _ T.2.2 T.1 T.2.1 γ₂ γ₀ γ₁
            hγ₂ hγ₀ hγ₁ h02 (le_trans h10 h02) (by linarith)
            (by rw [hq_eq]; ext <;> simp <;> ring)
            (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))⟩
    · rcases le_total γ₂ γ₁ with h21 | h12
      · exact ⟨τ.2.1, ((sh₁ τ).1 + μ.1, (sh₁ τ).2 + μ.2),
          hSlotStar τ.2.1 τ.2.2 τ.1 _ T.2.1 T.2.2 T.1 γ₁ γ₂ γ₀
            hγ₁ hγ₂ hγ₀ h21 h01 (by linarith)
            (by rw [hq_eq]; ext <;> simp <;> ring)
            (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))⟩
      · exact ⟨τ.2.2, ((sh₂ τ).1 + μ.1, (sh₂ τ).2 + μ.2),
          hSlotStar τ.2.2 τ.1 τ.2.1 _ T.2.2 T.1 T.2.1 γ₂ γ₀ γ₁
            hγ₂ hγ₀ hγ₁ (le_trans h01 h12) h12 (by linarith)
            (by rw [hq_eq]; ext <;> simp <;> ring)
            (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))⟩

  
  have hGrid9Cover : ∀ q : ℝ × ℝ, |q.1| ≤ 1 / 2 → |q.2| ≤ 1 / 2 →
      ∃ u : Fin N₂, ∃ m ∈ ([(-1 : ℤ), 0, 1] : List ℤ), ∃ n ∈ ([(-1 : ℤ), 0, 1] : List ℤ),
        fc1tAddZ2 q (-m, -n) ∈ fc1cDualStarSet (pFund u) (QOf u) := by
    intro q hq1 hq2
    obtain ⟨u, ⟨mx, my⟩, hq'⟩ := hGlobalCover q
    obtain ⟨_, hd1, hd2⟩ := (hSecGauge u).2.2.2.2.2.1 _ hq'
    obtain ⟨hp1a, hp1b, hp2a, hp2b⟩ := hpFundBox u
    rcases abs_le.mp hq1 with ⟨hq1a, hq1b⟩
    rcases abs_le.mp hq2 with ⟨hq2a, hq2b⟩
    rcases abs_lt.mp hd1 with ⟨hd1a, hd1b⟩
    rcases abs_lt.mp hd2 with ⟨hd2a, hd2b⟩
    have hmx_eq : (mx : ℝ) = q.1 - (pFund u).1 - (fc1tAddZ2 q (-mx, -my) - pFund u).1 := by
      dsimp [fc1tAddZ2]; push_cast; ring
    have hmy_eq : (my : ℝ) = q.2 - (pFund u).2 - (fc1tAddZ2 q (-mx, -my) - pFund u).2 := by
      dsimp [fc1tAddZ2]; push_cast; ring
    have hmx_lo : (-2 : ℤ) < mx := by
      have : (-2 : ℝ) < (mx : ℝ) := by linarith
      exact_mod_cast this
    have hmx_hi : mx < (2 : ℤ) := by
      have : (mx : ℝ) < (2 : ℝ) := by linarith
      exact_mod_cast this
    have hmy_lo : (-2 : ℤ) < my := by
      have : (-2 : ℝ) < (my : ℝ) := by linarith
      exact_mod_cast this
    have hmy_hi : my < (2 : ℤ) := by
      have : (my : ℝ) < (2 : ℝ) := by linarith
      exact_mod_cast this
    have hmx_mem : mx ∈ ([(-1 : ℤ), 0, 1] : List ℤ) := by
      have : mx = -1 ∨ mx = 0 ∨ mx = 1 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    have hmy_mem : my ∈ ([(-1 : ℤ), 0, 1] : List ℤ) := by
      have : my = -1 ∨ my = 0 ∨ my = 1 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    exact ⟨u, mx, hmx_mem, my, hmy_mem, hq'⟩

  
  have hStarPtUnpack : ∀ (u : Fin N₂) (m : ℤ × ℤ) (q : ℝ × ℝ),
      let q₀ := fc1tAddZ2 q (-m.1, -m.2)
      q₀ ∈ fc1cDualStarSet (pFund u) (QOf u) →
      ∃ (idx : Fin (usOf u).length) (τ : CombTri N₂) (μ : ℤ × ℤ) (γ₀ γ_B γ_C : ℝ),
        τ ∈ tris₂ ∧
        0 ≤ γ₀ ∧ 0 ≤ γ_B ∧ 0 ≤ γ_C ∧
        γ_B ≤ γ₀ ∧ γ_C ≤ γ₀ ∧
        γ₀ + γ_B + γ_C = 1 ∧
        let next_idx : Fin (usOf u).length :=
          ⟨(idx.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)⟩
        let B₀ := (QOf u)[idx.val]'(by simp [QOf])
        let C₀ := (QOf u)[next_idx.val]'(by simp [QOf])
        let P_A := fc1tAddZ2 (pFund u) m
        let P_B := fc1tAddZ2 B₀ m
        let P_C := fc1tAddZ2 C₀ m
        q₀ = γ₀ • pFund u + γ_B • B₀ + γ_C • C₀ ∧
        q = γ₀ • P_A + γ_B • P_B + γ_C • P_C ∧
        0 < det2D (P_B - P_A) (P_C - P_A) ∧
        tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ μ) = {P_A, P_B, P_C} := by
    intro u m q q₀ hq₀
    unfold fc1cDualStarSet at hq₀
    rw [Set.mem_iUnion₂] at hq₀
    rcases hq₀ with ⟨S, hS, hq₀_hull⟩
    unfold fc1cDualSectors at hS
    rw [List.mem_flatMap] at hS
    rcases hS with ⟨iQ, _, hS_pair⟩
    have hQ_len : (QOf u).length = (usOf u).length := List.length_ofFn
    let idx : Fin (usOf u).length := ⟨iQ.val, hQ_len ▸ iQ.isLt⟩
    let next_idx : Fin (usOf u).length :=
      ⟨(idx.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)⟩
    have hiQ_lt : idx.val < (QOf u).length := iQ.isLt
    have hniQ_lt : next_idx.val < (QOf u).length := hQ_len.symm ▸ next_idx.isLt
    obtain ⟨hdet0, _, _, _, _, τ, hτ, μ₀, _, hverts0⟩ := hBaseWedge u idx hiQ_lt hniQ_lt
    let B₀ := (QOf u)[idx.val]'hiQ_lt
    let C₀ := (QOf u)[next_idx.val]'hniQ_lt
    have hC0_eq : (QOf u)[(iQ.val + 1) % (QOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) = C₀ := by
      congr 1; simp [idx, next_idx, hQ_len]
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, hq₀_S⟩ := (hTriHullBary S q₀).mp hq₀_hull
    let P_A := fc1tAddZ2 (pFund u) m
    let P_B := fc1tAddZ2 B₀ m
    let P_C := fc1tAddZ2 C₀ m
    have hdet_P : 0 < det2D (P_B - P_A) (P_C - P_A) := by
      have hdB : P_B - P_A = B₀ - pFund u := by ext <;> simp [P_B, P_A, fc1tAddZ2]
      have hdC : P_C - P_A = C₀ - pFund u := by ext <;> simp [P_C, P_A, fc1tAddZ2]
      rw [hdB, hdC]; exact hdet0
    let μ : ℤ × ℤ := (μ₀.1 + m.1, μ₀.2 + m.2)
    have hverts_shift : tri2Verts (fc1tLiftTri2D pFund sh₁ sh₂ τ μ) = {P_A, P_B, P_C} := by
      let T₀ := fc1tLiftTri2D pFund sh₁ sh₂ τ μ₀
      let T₁ := fc1tLiftTri2D pFund sh₁ sh₂ τ μ
      have hT1 : T₁.1 = fc1tAddZ2 T₀.1 m := by ext <;> simp [T₁, T₀, μ, fc1tLiftTri2D, fc1tAddZ2] <;> ring
      have hT2 : T₁.2.1 = fc1tAddZ2 T₀.2.1 m := by ext <;> simp [T₁, T₀, μ, fc1tLiftTri2D, fc1tAddZ2] <;> ring
      have hT3 : T₁.2.2 = fc1tAddZ2 T₀.2.2 m := by ext <;> simp [T₁, T₀, μ, fc1tLiftTri2D, fc1tAddZ2] <;> ring
      have himg : (fun z => fc1tAddZ2 z m) '' tri2Verts T₀ = {P_A, P_B, P_C} := by
        rw [hverts0]
        simp [Set.image_insert_eq, Set.image_singleton, P_A, P_B, P_C, B₀, C₀, next_idx]
      have himg2 : (fun z => fc1tAddZ2 z m) '' tri2Verts T₀ = tri2Verts T₁ := by
        change (fun z => fc1tAddZ2 z m) '' {T₀.1, T₀.2.1, T₀.2.2} = {T₁.1, T₁.2.1, T₁.2.2}
        simp [Set.image_insert_eq, Set.image_singleton, hT1, hT2, hT3]
      exact himg2.symm.trans himg
    have hq_from_q0 : ∀ (l0 lB lC : ℝ), l0 + lB + lC = 1 →
        q₀ = l0 • pFund u + lB • B₀ + lC • C₀ →
        q = l0 • P_A + lB • P_B + lC • P_C := by
      intro l0 lB lC hls hq0_eq
      calc q = fc1tAddZ2 q₀ m := (hAddZ2_neg_cancel q m).symm
        _ = fc1tAddZ2 (l0 • pFund u + lB • B₀ + lC • C₀) m := by rw [hq0_eq]
        _ = l0 • P_A + lB • P_B + lC • P_C := hAddZ2_combo _ _ _ l0 lB lC m hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS_pair
    rcases hS_pair with rfl | rfl
    · let l0 := α₀ + α₁ / 2 + α₂ / 3
      let lB := α₁ / 2 + α₂ / 3
      let lC := α₂ / 3
      have hq0_eq : q₀ = l0 • pFund u + lB • B₀ + lC • C₀ := by
        rw [hq₀_S]; dsimp [l0, lB, lC, B₀]; rw [hC0_eq]; ext <;> simp <;> ring
      exact ⟨idx, τ, μ, l0, lB, lC, hτ,
        by dsimp [l0]; linarith, by dsimp [lB]; linarith, by dsimp [lC]; linarith,
        by dsimp [l0, lB]; linarith, by dsimp [l0, lC]; linarith,
        by dsimp [l0, lB, lC]; linarith,
        hq0_eq, hq_from_q0 l0 lB lC (by dsimp [l0, lB, lC]; linarith) hq0_eq,
        hdet_P, hverts_shift⟩
    · let l0 := α₀ + α₁ / 3 + α₂ / 2
      let lB := α₁ / 3
      let lC := α₁ / 3 + α₂ / 2
      have hq0_eq : q₀ = l0 • pFund u + lB • B₀ + lC • C₀ := by
        rw [hq₀_S]; dsimp [l0, lB, lC, B₀]; rw [hC0_eq]; ext <;> simp <;> ring
      exact ⟨idx, τ, μ, l0, lB, lC, hτ,
        by dsimp [l0]; linarith, by dsimp [lB]; linarith, by dsimp [lC]; linarith,
        by dsimp [l0, lB]; linarith, by dsimp [l0, lC]; linarith,
        by dsimp [l0, lB, lC]; linarith,
        hq0_eq, hq_from_q0 l0 lB lC (by dsimp [l0, lB, lC]; linarith) hq0_eq,
        hdet_P, hverts_shift⟩

  
  have hWallInter : ∀ (u₁ u₂ : Fin N₂) (m₁ m₂ : ℤ × ℤ), (u₁, m₁) ≠ (u₂, m₂) →
      ∀ q : ℝ × ℝ,
        fc1tAddZ2 q (-m₁.1, -m₁.2) ∈ fc1cDualStarSet (pFund u₁) (QOf u₁) →
        fc1tAddZ2 q (-m₂.1, -m₂.2) ∈ fc1cDualStarSet (pFund u₂) (QOf u₂) →
        ∃ i : Fin (usOf u₁).length,
          (usOf u₁)[i.val]'i.isLt = u₂ ∧
          m₂ = ((m₁.1 + (shOf u₁ i).1), (m₁.2 + (shOf u₁ i).2)) ∧
          fc1tAddZ2 q (-m₁.1, -m₁.2) ∈
            fc1cDualWallArc (pFund u₁) (QOf u₁) ⟨i.val, by simp [QOf]⟩ := by
    intro u₁ u₂ m₁ m₂ hne q hq₁ hq₂
    obtain ⟨idx₁, τ₁, μ₁, γ₀, γ_B, γ_C, hτ₁, hγ₀, hγ_B, hγ_C, hγ_B_le, hγ_C_le, hγ_sum,
            hq₁_eq, hq_P1, hdet₁, hverts₁⟩ := hStarPtUnpack u₁ m₁ q hq₁
    obtain ⟨idx₂, τ₂, μ₂, ν₀, ν_B, ν_C, hτ₂, hν₀, hν_B, hν_C, hν_B_le, hν_C_le, hν_sum,
            _, hq_P2, hdet₂, hverts₂⟩ := hStarPtUnpack u₂ m₂ q hq₂
    let k₁ := (usOf u₁).length
    have hk₁ : 3 ≤ k₁ := (husSpec u₁).2.2.1
    have hQ₁_len : (QOf u₁).length = k₁ := List.length_ofFn
    let next₁ : Fin k₁ := ⟨(idx₁.val + 1) % k₁, Nat.mod_lt _ (Nat.zero_lt_of_lt idx₁.isLt)⟩
    let B₁₀ := (QOf u₁)[idx₁.val]'(by simp [QOf])
    let C₁₀ := (QOf u₁)[next₁.val]'(by simp [QOf]; exact next₁.isLt)
    let P_A₁ := fc1tAddZ2 (pFund u₁) m₁
    let P_B₁ := fc1tAddZ2 B₁₀ m₁
    let P_C₁ := fc1tAddZ2 C₁₀ m₁
    let next₂ : Fin (usOf u₂).length :=
      ⟨(idx₂.val + 1) % (usOf u₂).length, Nat.mod_lt _ (Nat.zero_lt_of_lt idx₂.isLt)⟩
    let B₂₀ := (QOf u₂)[idx₂.val]'(by simp [QOf])
    let C₂₀ := (QOf u₂)[next₂.val]'(by simp [QOf])
    let P_A₂ := fc1tAddZ2 (pFund u₂) m₂
    let P_B₂ := fc1tAddZ2 B₂₀ m₂
    let P_C₂ := fc1tAddZ2 C₂₀ m₂

    have hq_T1 : q ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ₁ μ₁) := by
      change q ∈ convexHull ℝ (tri2Verts _)
      rw [hverts₁]
      exact (hTriHullBary (P_A₁, P_B₁, P_C₁) q).mpr ⟨γ₀, γ_B, γ_C, hγ₀, hγ_B, hγ_C, hγ_sum, hq_P1⟩
    have hq_T2 : q ∈ triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ₂ μ₂) := by
      change q ∈ convexHull ℝ (tri2Verts _)
      rw [hverts₂]
      exact (hTriHullBary (P_A₂, P_B₂, P_C₂) q).mpr ⟨ν₀, ν_B, ν_C, hν₀, hν_B, hν_C, hν_sum, hq_P2⟩
    let S_inter : Set (ℝ × ℝ) := ({P_A₁, P_B₁, P_C₁} : Set (ℝ × ℝ)) ∩ {P_A₂, P_B₂, P_C₂}
    have hq_inter : q ∈ convexHull ℝ S_inter := by
      dsimp only [S_inter]
      rw [← hverts₁, ← hverts₂, ← (hTriConf τ₁ hτ₁ μ₁ τ₂ hτ₂ μ₂).2]
      exact ⟨hq_T1, hq_T2⟩

    obtain ⟨⟨hAB1, hBC1, hCA1⟩, _, hex1, _, haff1⟩ := hBaryProps P_A₁ P_B₁ P_C₁ (ne_of_gt hdet₁)
    obtain ⟨⟨hAB2, hBC2, hCA2⟩, _, hex2, _, haff2⟩ := hBaryProps P_A₂ P_B₂ P_C₂ (ne_of_gt hdet₂)
    obtain ⟨hb1_qA, hb1_qB, hb1_qC⟩ := hex1 γ₀ γ_B γ_C hγ_sum
    rw [← hq_P1] at hb1_qA hb1_qB hb1_qC
    obtain ⟨hb2_qA, hb2_qB, hb2_qC⟩ := hex2 ν₀ ν_B ν_C hν_sum
    rw [← hq_P2] at hb2_qA hb2_qB hb2_qC
    have hv1_0 := hex1 1 0 0 (by norm_num); simp only [one_smul, zero_smul, add_zero] at hv1_0
    have hv1_1 := hex1 0 1 0 (by norm_num); simp only [one_smul, zero_smul, zero_add, add_zero] at hv1_1
    have hv1_2 := hex1 0 0 1 (by norm_num); simp only [one_smul, zero_smul, zero_add] at hv1_2
    have hv2_0 := hex2 1 0 0 (by norm_num); simp only [one_smul, zero_smul, add_zero] at hv2_0
    have hv2_1 := hex2 0 1 0 (by norm_num); simp only [one_smul, zero_smul, zero_add, add_zero] at hv2_1
    have hv2_2 := hex2 0 0 1 (by norm_num); simp only [one_smul, zero_smul, zero_add] at hv2_2

    have hPA1_in : P_A₁ ∈ S_inter := by
      by_contra hnot
      have h0 : baryA P_A₁ P_B₁ P_C₁ q = 0 :=
        hAffZeroOnHull _ S_inter (fun x y a b hab => (haff1 x y a b hab).1)
          (fun z hz => by
            rcases hz.1 with hz1 | hz1 | hz1
            · rw [hz1] at hz; exact absurd hz hnot
            · rw [hz1]; exact hv1_1.1
            · rw [hz1]; exact hv1_2.1)
          q hq_inter
      rw [hb1_qA] at h0
      linarith
    have hPA2_in : P_A₂ ∈ S_inter := by
      by_contra hnot
      have h0 : baryA P_A₂ P_B₂ P_C₂ q = 0 :=
        hAffZeroOnHull _ S_inter (fun x y a b hab => (haff2 x y a b hab).1)
          (fun z hz => by
            rcases hz.2 with hz2 | hz2 | hz2
            · rw [hz2] at hz; exact absurd hz hnot
            · rw [hz2]; exact hv2_1.1
            · rw [hz2]; exact hv2_2.1)
          q hq_inter
      rw [hb2_qA] at h0
      linarith

    have hPA_ne : P_A₁ ≠ P_A₂ := by
      intro hEq
      obtain ⟨hu, hm⟩ := hLiftInj u₁ u₂ m₁ m₂ hEq
      exact hne (Prod.ext hu hm)

    have hγ0_le_ν0 : γ₀ ≤ ν₀ := by
      rcases hPA1_in.2 with h | h | h
      · exact absurd h hPA_ne
      · have hEq : baryA P_A₁ P_B₁ P_C₁ q = baryB P_A₂ P_B₂ P_C₂ q :=
          hAffEqOnHull _ _ S_inter
            (fun x y a b hab => (haff1 x y a b hab).1)
            (fun x y a b hab => (haff2 x y a b hab).2.1)
            (fun z ⟨hz1, hz2⟩ => by
              rcases hz1 with hz | hz | hz
              · rw [hz, hv1_0.1, h, hv2_1.2.1]
              · rw [hz, hv1_1.1]
                rw [hz] at hz2
                rcases hz2 with h' | h' | h'
                · rw [h', hv2_0.2.1]
                · exact absurd (h.trans h'.symm) hAB1
                · rw [h', hv2_2.2.1]
              · rw [hz, hv1_2.1]
                rw [hz] at hz2
                rcases hz2 with h' | h' | h'
                · rw [h', hv2_0.2.1]
                · exact absurd (h'.trans h.symm) hCA1
                · rw [h', hv2_2.2.1])
            q hq_inter
        rw [hb1_qA, hb2_qB] at hEq
        linarith
      · have hEq : baryA P_A₁ P_B₁ P_C₁ q = baryC P_A₂ P_B₂ P_C₂ q :=
          hAffEqOnHull _ _ S_inter
            (fun x y a b hab => (haff1 x y a b hab).1)
            (fun x y a b hab => (haff2 x y a b hab).2.2)
            (fun z ⟨hz1, hz2⟩ => by
              rcases hz1 with hz | hz | hz
              · rw [hz, hv1_0.1, h, hv2_2.2.2]
              · rw [hz, hv1_1.1]
                rw [hz] at hz2
                rcases hz2 with h' | h' | h'
                · rw [h', hv2_0.2.2]
                · rw [h', hv2_1.2.2]
                · exact absurd (h.trans h'.symm) hAB1
              · rw [hz, hv1_2.1]
                rw [hz] at hz2
                rcases hz2 with h' | h' | h'
                · rw [h', hv2_0.2.2]
                · rw [h', hv2_1.2.2]
                · exact absurd (h'.trans h.symm) hCA1)
            q hq_inter
        rw [hb1_qA, hb2_qC] at hEq
        linarith

    rcases hPA2_in.1 with hA2 | hA2 | hA2
    · exact absurd hA2.symm hPA_ne
    · 
      have hEq : baryA P_A₂ P_B₂ P_C₂ q = baryB P_A₁ P_B₁ P_C₁ q :=
        hAffEqOnHull _ _ S_inter
          (fun x y a b hab => (haff2 x y a b hab).1)
          (fun x y a b hab => (haff1 x y a b hab).2.1)
          (fun z ⟨hz1, hz2⟩ => by
            rcases hz2 with hz | hz | hz
            · rw [hz, hv2_0.1, hA2, hv1_1.2.1]
            · rw [hz, hv2_1.1]
              rw [hz] at hz1
              rcases hz1 with h' | h' | h'
              · rw [h', hv1_0.2.1]
              · exact absurd (hA2.trans h'.symm) hAB2
              · rw [h', hv1_2.2.1]
            · rw [hz, hv2_2.1]
              rw [hz] at hz1
              rcases hz1 with h' | h' | h'
              · rw [h', hv1_0.2.1]
              · exact absurd (h'.trans hA2.symm) hCA2
              · rw [h', hv1_2.2.1])
          q hq_inter
      rw [hb2_qA, hb1_qB] at hEq
      have hγB_eq_γ0 : γ_B = γ₀ := by linarith
      have hPB1_def : P_B₁ = fc1tAddZ2 (pFund ((usOf u₁)[idx₁.val]'idx₁.isLt))
          ((shOf u₁ idx₁).1 + m₁.1, (shOf u₁ idx₁).2 + m₁.2) := by
        dsimp [P_B₁, B₁₀, QOf]; rw [List.getElem_ofFn, hAddZ2_add]
      obtain ⟨hu2_eq, hm2_eq⟩ := hLiftInj u₂ ((usOf u₁)[idx₁.val]'idx₁.isLt) m₂ _
        (hA2.trans hPB1_def)
      refine ⟨idx₁, hu2_eq.symm, by rw [hm2_eq]; ext <;> omega, ?_⟩
      right
      have hnext_eq : (idx₁.val + 1) % (QOf u₁).length = next₁.val := by simp [next₁, hQ₁_len]
      change fc1tAddZ2 q (-m₁.1, -m₁.2) ∈ segment ℝ
        ((1 / 2 : ℝ) • pFund u₁ + (1 / 2 : ℝ) • B₁₀)
        ((1 / 3 : ℝ) • pFund u₁ + (1 / 3 : ℝ) • B₁₀ +
          (1 / 3 : ℝ) • ((QOf u₁)[(idx₁.val + 1) % (QOf u₁).length]'(Nat.mod_lt _ (by simp [QOf]; omega))))
      have hC_idx : (QOf u₁)[(idx₁.val + 1) % (QOf u₁).length]'(Nat.mod_lt _ (by simp [QOf]; omega)) = C₁₀ := by
        congr 1
      rw [hC_idx, segment_eq_image]
      refine ⟨3 * γ_C, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hq₁_eq, hγB_eq_γ0]
      have hγ0_val : γ₀ = (1 - γ_C) / 2 := by linarith
      rw [hγ0_val]; ext <;> simp <;> ring
    · 
      have hEq : baryA P_A₂ P_B₂ P_C₂ q = baryC P_A₁ P_B₁ P_C₁ q :=
        hAffEqOnHull _ _ S_inter
          (fun x y a b hab => (haff2 x y a b hab).1)
          (fun x y a b hab => (haff1 x y a b hab).2.2)
          (fun z ⟨hz1, hz2⟩ => by
            rcases hz2 with hz | hz | hz
            · rw [hz, hv2_0.1, hA2, hv1_2.2.2]
            · rw [hz, hv2_1.1]
              rw [hz] at hz1
              rcases hz1 with h' | h' | h'
              · rw [h', hv1_0.2.2]
              · rw [h', hv1_1.2.2]
              · exact absurd (hA2.trans h'.symm) hAB2
            · rw [hz, hv2_2.1]
              rw [hz] at hz1
              rcases hz1 with h' | h' | h'
              · rw [h', hv1_0.2.2]
              · rw [h', hv1_1.2.2]
              · exact absurd (h'.trans hA2.symm) hCA2)
          q hq_inter
      rw [hb2_qA, hb1_qC] at hEq
      have hγC_eq_γ0 : γ_C = γ₀ := by linarith
      have hPC1_def : P_C₁ = fc1tAddZ2 (pFund ((usOf u₁)[next₁.val]'next₁.isLt))
          ((shOf u₁ next₁).1 + m₁.1, (shOf u₁ next₁).2 + m₁.2) := by
        dsimp [P_C₁, C₁₀, QOf]; rw [List.getElem_ofFn, hAddZ2_add]
      obtain ⟨hu2_eq, hm2_eq⟩ := hLiftInj u₂ ((usOf u₁)[next₁.val]'next₁.isLt) m₂ _
        (hA2.trans hPC1_def)
      refine ⟨next₁, hu2_eq.symm, by rw [hm2_eq]; ext <;> omega, ?_⟩
      left
      have hprev_eq : (next₁.val + (QOf u₁).length - 1) % (QOf u₁).length = idx₁.val := by
        rw [hQ₁_len]
        dsimp [next₁]
        by_cases hlast : idx₁.val + 1 = k₁
        · rw [hlast, Nat.mod_self, Nat.zero_add]
          have : k₁ - 1 < k₁ := by omega
          rw [Nat.mod_eq_of_lt this]; omega
        · have hlt : idx₁.val + 1 < k₁ := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have hadd : idx₁.val + 1 + k₁ - 1 = idx₁.val + k₁ := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt idx₁.isLt]
      change fc1tAddZ2 q (-m₁.1, -m₁.2) ∈ segment ℝ
        ((1 / 3 : ℝ) • pFund u₁ +
          (1 / 3 : ℝ) • ((QOf u₁)[(next₁.val + (QOf u₁).length - 1) % (QOf u₁).length]'(Nat.mod_lt _ (by simp [QOf]; omega))) +
          (1 / 3 : ℝ) • C₁₀)
        ((1 / 2 : ℝ) • pFund u₁ + (1 / 2 : ℝ) • C₁₀)
      have hA_idx : (QOf u₁)[(next₁.val + (QOf u₁).length - 1) % (QOf u₁).length]'(Nat.mod_lt _ (by simp [QOf]; omega)) = B₁₀ := by
        congr 1
      rw [hA_idx, segment_symm, segment_eq_image]
      refine ⟨3 * γ_B, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hq₁_eq, hγC_eq_γ0]
      have hγ0_val : γ₀ = (1 - γ_B) / 2 := by linarith
      rw [hγ0_val]; ext <;> simp <;> ring

  
  have hWallSubRim : ∀ (u : Fin N₂) (i : Fin (QOf u).length),
      fc1cDualWallArc (pFund u) (QOf u) i ⊆ fc1cDualRimSet (pFund u) (QOf u) := by
    intro u i q hq
    have hk : 3 ≤ (QOf u).length := by rw [List.length_ofFn]; exact (husSpec u).2.2.1
    let prev := (i.val + (QOf u).length - 1) % (QOf u).length
    have hprev_lt : prev < (QOf u).length := Nat.mod_lt _ (by omega)
    have hprev_succ : (prev + 1) % (QOf u).length = i.val := by
      dsimp [prev]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hadd : i.val + (QOf u).length - 1 + 1 = i.val + (QOf u).length := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rcases hq with hsegR | hsegL
    · let S_R := (pFund u,
        (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • ((QOf u)[prev]'hprev_lt) +
          (1 / 3 : ℝ) • ((QOf u)[(prev + 1) % (QOf u).length]'(Nat.mod_lt _ (by omega))),
        (1 / 2 : ℝ) • pFund u +
          (1 / 2 : ℝ) • ((QOf u)[(prev + 1) % (QOf u).length]'(Nat.mod_lt _ (by omega))))
      have hSR_mem : S_R ∈ fc1cDualSectors (pFund u) (QOf u) := by
        unfold fc1cDualSectors
        exact List.mem_flatMap.mpr ⟨⟨prev, hprev_lt⟩, List.mem_finRange _,
          List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
      have hB_eq : (QOf u)[(prev + 1) % (QOf u).length]'(Nat.mod_lt _ (by omega)) =
          (QOf u)[i.val]'i.isLt := by congr 1
      refine Set.mem_biUnion hSR_mem ?_
      simpa [S_R, hB_eq] using hsegR
    · let S_L := (pFund u,
        (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • ((QOf u)[i.val]'i.isLt),
        (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • ((QOf u)[i.val]'i.isLt) +
          (1 / 3 : ℝ) • ((QOf u)[(i.val + 1) % (QOf u).length]'(Nat.mod_lt _ (by omega))))
      have hSL_mem : S_L ∈ fc1cDualSectors (pFund u) (QOf u) := by
        unfold fc1cDualSectors
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_cons_self⟩
      exact Set.mem_biUnion hSL_mem hsegL

  have hStarDisj : ∀ (u₁ u₂ : Fin N₂) (m₁ m₂ : ℤ × ℤ), (u₁, m₁) ≠ (u₂, m₂) →
      Disjoint
        (interior ((fun q => fc1tAddZ2 q m₁) '' fc1cDualStarSet (pFund u₁) (QOf u₁)))
        (interior ((fun q => fc1tAddZ2 q m₂) '' fc1cDualStarSet (pFund u₂) (QOf u₂))) := by
    intro u₁ u₂ m₁ m₂ hne
    rw [Set.disjoint_left]
    intro q hq1_int hq2_int
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_interior) q ⟨hq1_int, hq2_int⟩
    have hMemShift : ∀ (u : Fin N₂) (m : ℤ × ℤ) (x : ℝ × ℝ),
        x ∈ (fun z => fc1tAddZ2 z m) '' fc1cDualStarSet (pFund u) (QOf u) →
        fc1tAddZ2 x (-m.1, -m.2) ∈ fc1cDualStarSet (pFund u) (QOf u) := by
      rintro u m x ⟨z, hz, rfl⟩
      rwa [hAddZ2_sub_cancel]
    have hq_ball : q ∈ Metric.ball q ε := Metric.mem_ball_self hε
    have hq1_star : fc1tAddZ2 q (-m₁.1, -m₁.2) ∈ fc1cDualStarSet (pFund u₁) (QOf u₁) :=
      hMemShift u₁ m₁ q (interior_subset (hball hq_ball).1)
    have hq2_star : fc1tAddZ2 q (-m₂.1, -m₂.2) ∈ fc1cDualStarSet (pFund u₂) (QOf u₂) :=
      hMemShift u₂ m₂ q (interior_subset (hball hq_ball).2)
    obtain ⟨i, _, _, hq1_arc⟩ := hWallInter u₁ u₂ m₁ m₂ hne q hq1_star hq2_star
    let p₁ := pFund u₁
    let Q₁ := QOf u₁
    let q₁ := fc1tAddZ2 q (-m₁.1, -m₁.2)
    have hq1_rim : q₁ ∈ fc1cDualRimSet p₁ Q₁ := hWallSubRim u₁ _ hq1_arc
    have hrho_q1 : fc1cDualGauge p₁ Q₁ q₁ = 1 :=
      ((hSecGauge u₁).2.2.2.2.2.1 q₁ hq1_star).1.mp hq1_rim
    obtain ⟨S, hS, hc_q1, hsec_q1⟩ := (hSecGauge u₁).2.2.2.2.2.2.1 q₁
    have hsec_1 : secLin p₁ S q₁ = 1 := hsec_q1.symm.trans hrho_q1
    let v := q₁ - p₁
    let t : ℝ := (ε / 2) / (‖v‖ + 1)
    have ht : 0 < t := div_pos (half_pos hε) (by linarith [norm_nonneg v])
    let x := q + t • v
    have hx_ball : x ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt ht)]
      have hmul : t * (‖v‖ + 1) = ε / 2 := div_mul_cancel₀ _ (by linarith [norm_nonneg v])
      linarith [norm_nonneg v]
    have hx1_star : fc1tAddZ2 x (-m₁.1, -m₁.2) ∈ fc1cDualStarSet p₁ Q₁ :=
      hMemShift u₁ m₁ x (interior_subset (hball hx_ball).1)
    have hrho_x1_le : fc1cDualGauge p₁ Q₁ (fc1tAddZ2 x (-m₁.1, -m₁.2)) ≤ 1 :=
      ((hSecGauge u₁).2.2.2.2.1 _).mp hx1_star |>.2
    have hx1_diff : fc1tAddZ2 x (-m₁.1, -m₁.2) - p₁ = (1 + t) • (q₁ - p₁) := by
      dsimp [x, v, q₁]; ext <;> simp [fc1tAddZ2] <;> ring
    have h1t_pos : 0 < 1 + t := by linarith
    have hc_x1 : inCone p₁ S (fc1tAddZ2 x (-m₁.1, -m₁.2)) := by
      dsimp [inCone]
      rw [hx1_diff]
      have hd1 : det2D ((1 + t) • (q₁ - p₁)) (S.2.2 - p₁) = (1 + t) * det2D (q₁ - p₁) (S.2.2 - p₁) := by
        simp [det2D]; ring
      have hd2 : det2D (S.2.1 - p₁) ((1 + t) • (q₁ - p₁)) = (1 + t) * det2D (S.2.1 - p₁) (q₁ - p₁) := by
        simp [det2D]; ring
      rw [hd1, hd2]
      exact ⟨mul_nonneg (le_of_lt h1t_pos) hc_q1.1, mul_nonneg (le_of_lt h1t_pos) hc_q1.2⟩
    have hrho_x1_eq : fc1cDualGauge p₁ Q₁ (fc1tAddZ2 x (-m₁.1, -m₁.2)) = 1 + t := by
      rw [(hSecGauge u₁).2.2.2.2.2.2.2 S hS _ hc_x1]
      have hscale : secLin p₁ S (fc1tAddZ2 x (-m₁.1, -m₁.2)) = (1 + t) * secLin p₁ S q₁ := by
        dsimp only [secLin]
        rw [hx1_diff]
        simp [det2D]; ring
      rw [hscale, hsec_1, mul_one]
    linarith

  
  refine ⟨usOf, shOf, hLiftInj, ?_, hGlobalCover, hGrid9Cover, fun u₁ u₂ m₁ m₂ hne =>
    ⟨hStarDisj u₁ u₂ m₁ m₂ hne, hWallInter u₁ u₂ m₁ m₂ hne⟩⟩
  intro u
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6, _, _⟩ := hSecGauge u
  refine ⟨(husSpec u).2.2.1, (husSpec u).1, (husSpec u).2.1, List.length_ofFn,
    (husSpec u).2.2.2, ?_, hShiftInv u, hS1, hS2, hS3, hS4, hS5, hS6⟩
  intro i hiQ hjQ
  obtain ⟨hdet, hb1, hb2, _, _, hex⟩ := hBaseWedge u i hiQ hjQ
  exact ⟨hdet, hb1, hb2, hex⟩


theorem fc1c_common_tri_refinement_2d (tris₁ tris₂ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (h₁ : IsSquareTri2 tris₁)
    (h₂ : IsSquareTri2 tris₂) :
    let refTris := tris₁.flatMap (fun T => tris₂.flatMap (fun U => clipTriPair2D T U))
    IsSquareTri2 refTris ∧
    (∀ τ ∈ refTris,
      (∃ T ∈ tris₁, triHull2D τ ⊆ triHull2D T) ∧
      (∃ U ∈ tris₂, triHull2D τ ⊆ triHull2D U)) :=
by
  intro refTris
  
  have hBaryIff : ∀ (X Y Z p : ℝ × ℝ),
      p ∈ triHull2D (X, Y, Z) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
          α₀ + α₁ + α₂ = 1 ∧ p = α₀ • X + α₁ • Y + α₂ • Z := by
    intro X Y Z p
    constructor
    · intro hp
      let M : Set (ℝ × ℝ) := {q | ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
        α₀ + α₁ + α₂ = 1 ∧ q = α₀ • X + α₁ • Y + α₂ • Z}
      have hSub : ({X, Y, Z} : Set (ℝ × ℝ)) ⊆ M := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ M := by
        rintro x ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
          y ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, rfl⟩ a b ha hb hab
        refine ⟨a * α₀ + b * β₀, a * α₁ + b * β₁, a * α₂ + b * β₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hSub hConv hp
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
      have hConv : Convex ℝ (triHull2D (X, Y, Z)) := convex_convexHull ℝ _
      have hX : X ∈ triHull2D (X, Y, Z) := subset_convexHull ℝ _ (by simp)
      have hY : Y ∈ triHull2D (X, Y, Z) := subset_convexHull ℝ _ (by simp)
      have hZ : Z ∈ triHull2D (X, Y, Z) := subset_convexHull ℝ _ (by simp)
      by_cases hs : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        subst h1; subst h2; subst h0
        simpa using hX
      · have hs_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm hs)
        let s : ℝ := α₁ + α₂
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        have hW : (α₁ / s) • Y + (α₂ / s) • Z ∈ triHull2D (X, Y, Z) :=
          hConv hY hZ (div_nonneg hα₁ (le_of_lt hs_pos)) (div_nonneg hα₂ (le_of_lt hs_pos))
            (by dsimp [s]; rw [← add_div, div_self hs_ne])
        have hP : α₀ • X + s • ((α₁ / s) • Y + (α₂ / s) • Z) ∈ triHull2D (X, Y, Z) :=
          hConv hX hW hα₀ (le_of_lt hs_pos) (by dsimp [s]; linarith)
        have hEq : α₀ • X + s • ((α₁ / s) • Y + (α₂ / s) • Z) =
            α₀ • X + α₁ • Y + α₂ • Z := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne,
            ← add_assoc]
        rwa [hEq] at hP

  
  have hConvHalf : ∀ (n : ℝ × ℝ) (c : ℝ), Convex ℝ {p : ℝ × ℝ | c ≤ dot2D n p} := by
    intro n c x hx y hy a b ha hb hab
    change c ≤ dot2D n (a • x + b • y)
    have hx' : c ≤ dot2D n x := hx
    have hy' : c ≤ dot2D n y := hy
    have hlin : dot2D n (a • x + b • y) = a * dot2D n x + b * dot2D n y := by
      simp [dot2D]; ring
    rw [hlin]
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := by ring
      _ ≤ a * dot2D n x + b * dot2D n y :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)

  have hContDot : ∀ n : ℝ × ℝ, Continuous (fun p : ℝ × ℝ => dot2D n p) := by
    intro n
    change Continuous (fun p : ℝ × ℝ => n.1 * p.1 + n.2 * p.2)
    exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

  
  have hStrictOfIntHalfPlane : ∀ {n : ℝ × ℝ} {c : ℝ} {S : Set (ℝ × ℝ)},
      n ≠ (0, 0) → (∀ x ∈ S, c ≤ dot2D n x) → ∀ p ∈ interior S, c < dot2D n p := by
    intro n c S hn hS p hp
    have hn_or : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
      by_contra h
      exact hn (Prod.ext (by by_contra h1; exact h (Or.inl h1))
                         (by by_contra h2; exact h (Or.inr h2)))
    have hAbsPos : 0 < |n.1| + |n.2| := by
      rcases hn_or with h1 | h2
      · linarith [abs_pos.mpr h1, abs_nonneg n.2]
      · linarith [abs_nonneg n.1, abs_pos.mpr h2]
    have hSqPos : 0 < n.1 ^ 2 + n.2 ^ 2 := by
      rcases hn_or with h1 | h2
      · linarith [sq_pos_of_ne_zero h1, sq_nonneg n.2]
      · linarith [sq_nonneg n.1, sq_pos_of_ne_zero h2]
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hBall⟩ := hp
    let δ : ℝ := ε / (2 * (|n.1| + |n.2|))
    have hδ_pos : 0 < δ := div_pos hε (by linarith)
    have hδ_mul : δ * (|n.1| + |n.2|) = ε / 2 := by
      dsimp only [δ]
      have hne : |n.1| + |n.2| ≠ 0 := ne_of_gt hAbsPos
      field_simp [hne]
    let q : ℝ × ℝ := (p.1 - δ * n.1, p.2 - δ * n.2)
    have hq_ball : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hd1 : |q.1 - p.1| = δ * |n.1| := by
        dsimp only [q]
        rw [show p.1 - δ * n.1 - p.1 = -(δ * n.1) by ring, abs_neg, abs_mul,
          abs_of_pos hδ_pos]
      have hd2 : |q.2 - p.2| = δ * |n.2| := by
        dsimp only [q]
        rw [show p.2 - δ * n.2 - p.2 = -(δ * n.2) by ring, abs_neg, abs_mul,
          abs_of_pos hδ_pos]
      rw [hd1, hd2]
      refine max_lt ?_ ?_
      · have hle : δ * |n.1| ≤ δ * (|n.1| + |n.2|) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg n.2]) (le_of_lt hδ_pos)
        linarith
      · have hle : δ * |n.2| ≤ δ * (|n.1| + |n.2|) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg n.1]) (le_of_lt hδ_pos)
        linarith
    have hcq : c ≤ dot2D n q := hS q (hBall hq_ball)
    have hdot_eq : dot2D n q = dot2D n p - δ * (n.1 ^ 2 + n.2 ^ 2) := by
      dsimp only [q, dot2D]; ring
    have hprod_pos : 0 < δ * (n.1 ^ 2 + n.2 ^ 2) := mul_pos hδ_pos hSqPos
    linarith

  
  have hTriHalfPlane : ∀ (A B D : ℝ × ℝ),
      0 < det2D (B - A) (D - A) →
      let n₁ : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
      let n₂ : ℝ × ℝ := (-(D.2 - B.2), D.1 - B.1)
      let n₃ : ℝ × ℝ := (-(A.2 - D.2), A.1 - D.1)
      n₁ ≠ (0, 0) ∧ n₂ ≠ (0, 0) ∧ n₃ ≠ (0, 0) ∧
      (∀ p : ℝ × ℝ, p ∈ triHull2D (A, B, D) ↔
        dot2D n₁ A ≤ dot2D n₁ p ∧ dot2D n₂ B ≤ dot2D n₂ p ∧ dot2D n₃ D ≤ dot2D n₃ p) ∧
      (∀ p : ℝ × ℝ, p ∈ interior (triHull2D (A, B, D)) ↔
        dot2D n₁ A < dot2D n₁ p ∧ dot2D n₂ B < dot2D n₂ p ∧ dot2D n₃ D < dot2D n₃ p) := by
    intro A B D hΔ n₁ n₂ n₃
    have hΔ_raw : 0 < (B.1 - A.1) * (D.2 - A.2) - (B.2 - A.2) * (D.1 - A.1) := by
      simpa [det2D] using hΔ
    have hn₁ : n₁ ≠ (0, 0) := by
      intro hEq
      have h1 : -(B.2 - A.2) = 0 := congrArg Prod.fst hEq
      have h2 : B.1 - A.1 = 0 := congrArg Prod.snd hEq
      have hb2 : B.2 - A.2 = 0 := by linarith
      rw [h2, hb2] at hΔ_raw
      linarith
    have hn₂ : n₂ ≠ (0, 0) := by
      intro hEq
      have h1 : -(D.2 - B.2) = 0 := congrArg Prod.fst hEq
      have h2 : D.1 - B.1 = 0 := congrArg Prod.snd hEq
      have hd1 : D.1 = B.1 := by linarith
      have hd2 : D.2 = B.2 := by linarith
      rw [hd1, hd2] at hΔ_raw
      linarith
    have hn₃ : n₃ ≠ (0, 0) := by
      intro hEq
      have h1 : -(A.2 - D.2) = 0 := congrArg Prod.fst hEq
      have h2 : A.1 - D.1 = 0 := congrArg Prod.snd hEq
      have ha1 : D.1 - A.1 = 0 := by linarith
      have ha2 : D.2 - A.2 = 0 := by linarith
      rw [ha1, ha2] at hΔ_raw
      linarith
    have hClosed : ∀ p : ℝ × ℝ, p ∈ triHull2D (A, B, D) ↔
        dot2D n₁ A ≤ dot2D n₁ p ∧ dot2D n₂ B ≤ dot2D n₂ p ∧ dot2D n₃ D ≤ dot2D n₃ p := by
      intro p
      constructor
      · intro hp
        let H : Set (ℝ × ℝ) := {q | dot2D n₁ A ≤ dot2D n₁ q} ∩
          ({q | dot2D n₂ B ≤ dot2D n₂ q} ∩ {q | dot2D n₃ D ≤ dot2D n₃ q})
        have hConvH : Convex ℝ H :=
          (hConvHalf n₁ (dot2D n₁ A)).inter
            ((hConvHalf n₂ (dot2D n₂ B)).inter (hConvHalf n₃ (dot2D n₃ D)))
        have hSubH : ({A, B, D} : Set (ℝ × ℝ)) ⊆ H := by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          show dot2D n₁ A ≤ dot2D n₁ q ∧ dot2D n₂ B ≤ dot2D n₂ q ∧ dot2D n₃ D ≤ dot2D n₃ q
          rcases hq with hq | hq | hq
          · rw [hq]
            refine ⟨le_rfl, ?_, ?_⟩
            · have heq : dot2D n₂ A - dot2D n₂ B = det2D (B - A) (D - A) := by
                dsimp [n₂, dot2D, det2D]; ring
              linarith
            · have heq : dot2D n₃ A - dot2D n₃ D = 0 := by dsimp [n₃, dot2D]; ring
              linarith
          · rw [hq]
            refine ⟨?_, le_rfl, ?_⟩
            · have heq : dot2D n₁ B - dot2D n₁ A = 0 := by dsimp [n₁, dot2D]; ring
              linarith
            · have heq : dot2D n₃ B - dot2D n₃ D = det2D (B - A) (D - A) := by
                dsimp [n₃, dot2D, det2D]; ring
              linarith
          · rw [hq]
            refine ⟨?_, ?_, le_rfl⟩
            · have heq : dot2D n₁ D - dot2D n₁ A = det2D (B - A) (D - A) := by
                dsimp [n₁, dot2D, det2D]; ring
              linarith
            · have heq : dot2D n₂ D - dot2D n₂ B = 0 := by dsimp [n₂, dot2D]; ring
              linarith
        have hpH : p ∈ H := convexHull_min hSubH hConvH hp
        exact ⟨hpH.1, hpH.2.1, hpH.2.2⟩
      · rintro ⟨h1, h2, h3⟩
        let Δ₀ : ℝ := det2D (B - A) (D - A)
        have hΔ_ne : Δ₀ ≠ 0 := ne_of_gt hΔ
        let w₀ : ℝ := (dot2D n₂ p - dot2D n₂ B) / Δ₀
        let w₁ : ℝ := (dot2D n₃ p - dot2D n₃ D) / Δ₀
        let w₂ : ℝ := (dot2D n₁ p - dot2D n₁ A) / Δ₀
        have hw₀ : 0 ≤ w₀ := div_nonneg (by linarith) (le_of_lt hΔ)
        have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) (le_of_lt hΔ)
        have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) (le_of_lt hΔ)
        have hw_sum : w₀ + w₁ + w₂ = 1 := by
          dsimp [w₀, w₁, w₂, Δ₀, n₁, n₂, n₃, dot2D, det2D]
          field_simp [hΔ_ne]
          ring
        have hw_pt : p = w₀ • A + w₁ • B + w₂ • D := by
          ext <;> dsimp [w₀, w₁, w₂, Δ₀, n₁, n₂, n₃, dot2D, det2D] <;>
            field_simp [hΔ_ne] <;> ring
        exact (hBaryIff A B D p).mpr ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hw_pt⟩
    refine ⟨hn₁, hn₂, hn₃, hClosed, ?_⟩
    intro p
    constructor
    · intro hp
      exact ⟨hStrictOfIntHalfPlane hn₁ (fun x hx => ((hClosed x).mp hx).1) p hp,
             hStrictOfIntHalfPlane hn₂ (fun x hx => ((hClosed x).mp hx).2.1) p hp,
             hStrictOfIntHalfPlane hn₃ (fun x hx => ((hClosed x).mp hx).2.2) p hp⟩
    · rintro ⟨h1, h2, h3⟩
      let O : Set (ℝ × ℝ) := {q | dot2D n₁ A < dot2D n₁ q} ∩
        ({q | dot2D n₂ B < dot2D n₂ q} ∩ {q | dot2D n₃ D < dot2D n₃ q})
      have hOpenO : IsOpen O :=
        (isOpen_lt continuous_const (hContDot n₁)).inter
          ((isOpen_lt continuous_const (hContDot n₂)).inter
            (isOpen_lt continuous_const (hContDot n₃)))
      have hSubO : O ⊆ triHull2D (A, B, D) := fun q hq =>
        (hClosed q).mpr ⟨le_of_lt hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2⟩
      exact interior_maximal hSubO hOpenO ⟨h1, h2, h3⟩

  
  have hRotDet : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      det2D ((rotTri2D T).2.1 - (rotTri2D T).1) ((rotTri2D T).2.2 - (rotTri2D T).1) =
        det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
    intro T; simp [rotTri2D, det2D]; ring

  have hRotHull : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      triHull2D (rotTri2D T) = triHull2D T := by
    intro T
    unfold triHull2D rotTri2D
    congr 1
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

  have hSubOne : ∀ (n : ℝ × ℝ) (c : ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (A B D : ℝ × ℝ),
      A ∈ triHull2D T → B ∈ triHull2D T → D ∈ triHull2D T →
      c ≤ dot2D n A → c ≤ dot2D n B → c ≤ dot2D n D →
      triHull2D (A, B, D) ⊆ triHull2D T ∧ ∀ p ∈ triHull2D (A, B, D), c ≤ dot2D n p := by
    intro n c T A B D hA hB hD hcA hcB hcD
    have hSetSub : ∀ {S : Set (ℝ × ℝ)}, A ∈ S → B ∈ S → D ∈ S → ({A, B, D} : Set (ℝ × ℝ)) ⊆ S := by
      intro S ha hb hd q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    exact ⟨convexHull_min (hSetSub hA hB hD) (convex_convexHull ℝ _),
           convexHull_min (hSetSub hcA hcB hcD) (hConvHalf n c)⟩

  have hEdgeCut : ∀ (n : ℝ × ℝ) (c : ℝ) (U V : ℝ × ℝ),
      let lu := dot2D n U - c
      let lv := dot2D n V - c
      ((0 < lu ∧ lv < 0) ∨ (lu < 0 ∧ 0 < lv)) →
      let t := lu / (lu - lv)
      let P := clipEdgeCut2D n c U V
      0 < t ∧ 0 < 1 - t ∧ (1 - t) * lu + t * lv = 0 ∧ dot2D n P = c ∧
      (∀ S : Set (ℝ × ℝ), Convex ℝ S → U ∈ S → V ∈ S → P ∈ S) := by
    intro n c U V lu lv hOpp t P
    have hne : lu - lv ≠ 0 := by
      rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have h1t_eq : 1 - t = (-lv) / (lu - lv) := by
      dsimp only [t]; field_simp [hne]; ring
    have ht_bounds : 0 < t ∧ 0 < 1 - t := by
      rcases hOpp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨div_pos h1 (by linarith), ?_⟩
        rw [h1t_eq]; exact div_pos (by linarith) (by linarith)
      · have ht_eq : t = (-lu) / (lv - lu) := by
          dsimp only [t]
          have hne2 : lv - lu ≠ 0 := by linarith
          field_simp [hne, hne2]; ring
        have h1t_eq2 : 1 - t = lv / (lv - lu) := by
          rw [h1t_eq]
          have hne2 : lv - lu ≠ 0 := by linarith
          field_simp [hne, hne2]; ring
        exact ⟨by rw [ht_eq]; exact div_pos (by linarith) (by linarith),
               by rw [h1t_eq2]; exact div_pos h2 (by linarith)⟩
    have hlin0 : (1 - t) * lu + t * lv = 0 := by
      dsimp only [t]; field_simp [hne]; ring
    have hdotP : dot2D n P = c := by
      have hp_def : P = (1 - t) • U + t • V := rfl
      have hp_exp : dot2D n P - c = (1 - t) * lu + t * lv := by
        rw [hp_def]; simp [lu, lv, dot2D]; ring
      linarith
    refine ⟨ht_bounds.1, ht_bounds.2, hlin0, hdotP, ?_⟩
    intro S hCS hU hV
    exact hCS hU hV (le_of_lt ht_bounds.2) (le_of_lt ht_bounds.1) (by ring)

  have hClipCanonical : ∀ (n : ℝ × ℝ) (c : ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      clipTriCanonical2D n c T = some L →
      (∀ τ ∈ L, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
      (∀ τ ∈ L, triHull2D τ ⊆ triHull2D T ∧ ∀ p ∈ triHull2D τ, c ≤ dot2D n p) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≠ j →
        Disjoint (interior (triHull2D (L[i]'hi))) (interior (triHull2D (L[j]'hj)))) ∧
      (∀ p ∈ triHull2D T, c ≤ dot2D n p → ∃ τ ∈ L, p ∈ triHull2D τ) := by
    rintro n c ⟨X, Y, Z⟩ L hD0 hCan
    dsimp only at hD0
    have hConvT : Convex ℝ (triHull2D (X, Y, Z)) := convex_convexHull ℝ _
    have hX_mem : X ∈ triHull2D (X, Y, Z) := subset_convexHull ℝ _ (by simp)
    have hY_mem : Y ∈ triHull2D (X, Y, Z) := subset_convexHull ℝ _ (by simp)
    have hZ_mem : Z ∈ triHull2D (X, Y, Z) := subset_convexHull ℝ _ (by simp)
    let lx : ℝ := dot2D n X - c
    let ly : ℝ := dot2D n Y - c
    let lz : ℝ := dot2D n Z - c
    have hLinEval : ∀ (α₀ α₁ α₂ : ℝ), α₀ + α₁ + α₂ = 1 →
        dot2D n (α₀ • X + α₁ • Y + α₂ • Z) - c = α₀ * lx + α₁ * ly + α₂ * lz := by
      intro α₀ α₁ α₂ hsum
      have hc : c = (α₀ + α₁ + α₂) * c := by rw [hsum, one_mul]
      simp only [lx, ly, lz, dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]
      linarith
    unfold clipTriCanonical2D at hCan
    simp only [decide_eq_true_eq] at hCan
    change (if lx = 0 ∧ 0 < ly ∧ lz < 0 then _
      else if lx = 0 ∧ ly < 0 ∧ 0 < lz then _
      else if 0 < lx ∧ ly < 0 ∧ lz < 0 then _
      else if lx < 0 ∧ 0 < ly ∧ 0 < lz then _ else none) = some L at hCan
    split_ifs at hCan with hB1 hB2 hB3 hB4
    · 
      obtain rfl : [(X, Y, clipEdgeCut2D n c Y Z)] = L := Option.some.inj hCan
      rcases hB1 with ⟨hlx0, hly_pos, hlz_neg⟩
      obtain ⟨ht_pos, h1t_pos, hcut_lin, hdotP, hP_conv⟩ :=
        hEdgeCut n c Y Z (Or.inl ⟨hly_pos, hlz_neg⟩)
      let t : ℝ := ly / (ly - lz)
      let P : ℝ × ℝ := clipEdgeCut2D n c Y Z
      have hP_def : P = (1 - t) • Y + t • Z := rfl
      have hDet1 : 0 < det2D (Y - X) (P - X) := by
        have heq : det2D (Y - X) (P - X) = t * det2D (Y - X) (Z - X) := by
          rw [hP_def]; simp [det2D]; ring
        rw [heq]; exact mul_pos ht_pos hD0
      have hSub1 := hSubOne n c (X, Y, Z) X Y P hX_mem hY_mem
        (hP_conv _ hConvT hY_mem hZ_mem) (by linarith) (by linarith) (by linarith)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ; exact hDet1
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ; exact hSub1
      · intro i j hi hj hij; simp at hi hj; omega
      · intro p hp hcp
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩ := (hBaryIff X Y Z p).mp hp
        have hlp : 0 ≤ α₁ * ly + α₂ * lz := by
          have := hLinEval α₀ α₁ α₂ hαs; rw [hlx0] at this; linarith
        let β₀ : ℝ := α₀
        let β₂ : ℝ := α₂ / t
        let β₁ : ℝ := 1 - β₀ - β₂
        have hβ₂_nonneg : 0 ≤ β₂ := div_nonneg hα₂ (le_of_lt ht_pos)
        have hβ₂t : β₂ * t = α₂ := div_mul_cancel₀ α₂ (ne_of_gt ht_pos)
        have hβ₁_ly : β₁ * ly = α₁ * ly + α₂ * lz := by
          have h1 : β₁ = α₁ + α₂ - β₂ := by dsimp [β₁, β₀]; linarith
          rw [h1]
          calc (α₁ + α₂ - β₂) * ly
              = α₁ * ly + (β₂ * t - β₂) * ly := by rw [hβ₂t]; ring
            _ = α₁ * ly - β₂ * ((1 - t) * ly) := by ring
            _ = α₁ * ly + β₂ * (t * lz) := by
                have : (1 - t) * ly = -(t * lz) := by linarith [hcut_lin]
                rw [this]; ring
            _ = α₁ * ly + α₂ * lz := by rw [← mul_assoc, hβ₂t]
        have hβ₁_nonneg : 0 ≤ β₁ := by nlinarith
        have hc1 : α₁ = β₁ + β₂ * (1 - t) := by dsimp [β₁, β₀]; linarith [hβ₂t, hαs]
        have hc2 : α₂ = β₂ * t := hβ₂t.symm
        refine ⟨(X, Y, P), by simp [P], (hBaryIff X Y P _).mpr ⟨β₀, β₁, β₂, hα₀, hβ₁_nonneg,
          hβ₂_nonneg, by dsimp [β₁]; ring, ?_⟩⟩
        rw [hP_def, hc1, hc2]
        ext <;> simp [β₀] <;> ring
    · 
      obtain rfl : [(X, clipEdgeCut2D n c Y Z, Z)] = L := Option.some.inj hCan
      rcases hB2 with ⟨hlx0, hly_neg, hlz_pos⟩
      obtain ⟨ht_pos, h1t_pos, hcut_lin, hdotP, hP_conv⟩ :=
        hEdgeCut n c Y Z (Or.inr ⟨hly_neg, hlz_pos⟩)
      let t : ℝ := ly / (ly - lz)
      let P : ℝ × ℝ := clipEdgeCut2D n c Y Z
      have hP_def : P = (1 - t) • Y + t • Z := rfl
      have hDet2 : 0 < det2D (P - X) (Z - X) := by
        have heq : det2D (P - X) (Z - X) = (1 - t) * det2D (Y - X) (Z - X) := by
          rw [hP_def]; simp [det2D]; ring
        rw [heq]; exact mul_pos h1t_pos hD0
      have hSub2 := hSubOne n c (X, Y, Z) X P Z hX_mem
        (hP_conv _ hConvT hY_mem hZ_mem) hZ_mem (by linarith) (by linarith) (by linarith)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ; exact hDet2
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ; exact hSub2
      · intro i j hi hj hij; simp at hi hj; omega
      · intro p hp hcp
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩ := (hBaryIff X Y Z p).mp hp
        have hlp : 0 ≤ α₁ * ly + α₂ * lz := by
          have := hLinEval α₀ α₁ α₂ hαs; rw [hlx0] at this; linarith
        let β₀ : ℝ := α₀
        let β₁ : ℝ := α₁ / (1 - t)
        let β₂ : ℝ := 1 - β₀ - β₁
        have hβ₁_nonneg : 0 ≤ β₁ := div_nonneg hα₁ (le_of_lt h1t_pos)
        have hβ₁t : β₁ * (1 - t) = α₁ := div_mul_cancel₀ α₁ (ne_of_gt h1t_pos)
        have hβ₂_lz : β₂ * lz = α₁ * ly + α₂ * lz := by
          have h1 : β₂ = α₁ + α₂ - β₁ := by dsimp [β₂, β₀]; linarith
          rw [h1]
          calc (α₁ + α₂ - β₁) * lz
              = (β₁ * (1 - t) - β₁) * lz + α₂ * lz := by rw [hβ₁t]; ring
            _ = -(β₁ * (t * lz)) + α₂ * lz := by ring
            _ = β₁ * ((1 - t) * ly) + α₂ * lz := by
                have : t * lz = -((1 - t) * ly) := by linarith [hcut_lin]
                rw [this]; ring
            _ = α₁ * ly + α₂ * lz := by rw [← mul_assoc, hβ₁t]
        have hβ₂_nonneg : 0 ≤ β₂ := by nlinarith
        have hc1 : α₁ = β₁ * (1 - t) := hβ₁t.symm
        have hc2 : α₂ = β₁ * t + β₂ := by dsimp [β₂, β₀]; linarith [hβ₁t, hαs]
        refine ⟨(X, P, Z), by simp [P], (hBaryIff X P Z _).mpr ⟨β₀, β₁, β₂, hα₀, hβ₁_nonneg,
          hβ₂_nonneg, by dsimp [β₂]; ring, ?_⟩⟩
        rw [hP_def, hc1, hc2]
        ext <;> simp [β₀] <;> ring
    · 
      obtain rfl : [(X, clipEdgeCut2D n c X Y, clipEdgeCut2D n c X Z)] = L := Option.some.inj hCan
      rcases hB3 with ⟨hlx_pos, hly_neg, hlz_neg⟩
      obtain ⟨ht1_pos, h1t1_pos, hcut1_lin, hdotP1, hP1_conv⟩ :=
        hEdgeCut n c X Y (Or.inl ⟨hlx_pos, hly_neg⟩)
      obtain ⟨ht2_pos, h1t2_pos, hcut2_lin, hdotP2, hP2_conv⟩ :=
        hEdgeCut n c X Z (Or.inl ⟨hlx_pos, hlz_neg⟩)
      let t1 : ℝ := lx / (lx - ly)
      let t2 : ℝ := lx / (lx - lz)
      let P1 : ℝ × ℝ := clipEdgeCut2D n c X Y
      let P2 : ℝ × ℝ := clipEdgeCut2D n c X Z
      have hP1_def : P1 = (1 - t1) • X + t1 • Y := rfl
      have hP2_def : P2 = (1 - t2) • X + t2 • Z := rfl
      have hDet3 : 0 < det2D (P1 - X) (P2 - X) := by
        have heq : det2D (P1 - X) (P2 - X) = t1 * t2 * det2D (Y - X) (Z - X) := by
          rw [hP1_def, hP2_def]; simp [det2D]; ring
        rw [heq]; exact mul_pos (mul_pos ht1_pos ht2_pos) hD0
      have hSub3 := hSubOne n c (X, Y, Z) X P1 P2 hX_mem
        (hP1_conv _ hConvT hX_mem hY_mem) (hP2_conv _ hConvT hX_mem hZ_mem)
        (by linarith) (by linarith) (by linarith)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ; exact hDet3
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ; exact hSub3
      · intro i j hi hj hij; simp at hi hj; omega
      · intro p hp hcp
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩ := (hBaryIff X Y Z p).mp hp
        have hlp : 0 ≤ α₀ * lx + α₁ * ly + α₂ * lz := by
          have := hLinEval α₀ α₁ α₂ hαs; linarith
        let β₁ : ℝ := α₁ / t1
        let β₂ : ℝ := α₂ / t2
        let β₀ : ℝ := 1 - β₁ - β₂
        have hβ₁_nonneg : 0 ≤ β₁ := div_nonneg hα₁ (le_of_lt ht1_pos)
        have hβ₂_nonneg : 0 ≤ β₂ := div_nonneg hα₂ (le_of_lt ht2_pos)
        have hβ₁t : β₁ * t1 = α₁ := div_mul_cancel₀ α₁ (ne_of_gt ht1_pos)
        have hβ₂t : β₂ * t2 = α₂ := div_mul_cancel₀ α₂ (ne_of_gt ht2_pos)
        have hβ₀_lx : β₀ * lx = α₀ * lx + α₁ * ly + α₂ * lz := by
          have h1 : β₀ = α₀ + α₁ + α₂ - β₁ - β₂ := by dsimp [β₀]; linarith
          rw [h1]
          have hc1 : (1 - t1) * lx = -(t1 * ly) := by linarith [hcut1_lin]
          have hc2 : (1 - t2) * lx = -(t2 * lz) := by linarith [hcut2_lin]
          calc (α₀ + α₁ + α₂ - β₁ - β₂) * lx
              = α₀ * lx + (β₁ * t1 - β₁) * lx + (β₂ * t2 - β₂) * lx := by
                  rw [hβ₁t, hβ₂t]; ring
            _ = α₀ * lx - β₁ * ((1 - t1) * lx) - β₂ * ((1 - t2) * lx) := by ring
            _ = α₀ * lx + β₁ * (t1 * ly) + β₂ * (t2 * lz) := by rw [hc1, hc2]; ring
            _ = α₀ * lx + α₁ * ly + α₂ * lz := by rw [← mul_assoc, ← mul_assoc, hβ₁t, hβ₂t]
        have hβ₀_nonneg : 0 ≤ β₀ := by nlinarith
        have hc0 : α₀ = β₀ + β₁ * (1 - t1) + β₂ * (1 - t2) := by
          dsimp [β₀]; linarith [hβ₁t, hβ₂t, hαs]
        have hc1 : α₁ = β₁ * t1 := hβ₁t.symm
        have hc2 : α₂ = β₂ * t2 := hβ₂t.symm
        refine ⟨(X, P1, P2), by simp [P1, P2], (hBaryIff X P1 P2 _).mpr ⟨β₀, β₁, β₂, hβ₀_nonneg,
          hβ₁_nonneg, hβ₂_nonneg, by dsimp [β₀]; ring, ?_⟩⟩
        rw [hP1_def, hP2_def, hc0, hc1, hc2]
        ext <;> simp <;> ring
    · 
      obtain rfl : [(clipEdgeCut2D n c X Y, Y, Z),
                    (clipEdgeCut2D n c X Y, Z, clipEdgeCut2D n c X Z)] = L := Option.some.inj hCan
      rcases hB4 with ⟨hlx_neg, hly_pos, hlz_pos⟩
      obtain ⟨ht1_pos, h1t1_pos, hcut1_lin, hdotP1, hP1_conv⟩ :=
        hEdgeCut n c X Y (Or.inr ⟨hlx_neg, hly_pos⟩)
      obtain ⟨ht2_pos, h1t2_pos, hcut2_lin, hdotP2, hP2_conv⟩ :=
        hEdgeCut n c X Z (Or.inr ⟨hlx_neg, hlz_pos⟩)
      let t1 : ℝ := lx / (lx - ly)
      let t2 : ℝ := lx / (lx - lz)
      let P1 : ℝ × ℝ := clipEdgeCut2D n c X Y
      let P2 : ℝ × ℝ := clipEdgeCut2D n c X Z
      have hP1_def : P1 = (1 - t1) • X + t1 • Y := rfl
      have hP2_def : P2 = (1 - t2) • X + t2 • Z := rfl
      have hDa : 0 < det2D (Y - P1) (Z - P1) := by
        have heq : det2D (Y - P1) (Z - P1) = (1 - t1) * det2D (Y - X) (Z - X) := by
          rw [hP1_def]; simp [det2D]; ring
        rw [heq]; exact mul_pos h1t1_pos hD0
      have hDb : 0 < det2D (Z - P1) (P2 - P1) := by
        have heq : det2D (Z - P1) (P2 - P1) = t1 * (1 - t2) * det2D (Y - X) (Z - X) := by
          rw [hP1_def, hP2_def]; simp [det2D]; ring
        rw [heq]; exact mul_pos (mul_pos ht1_pos h1t2_pos) hD0
      have hSub4a := hSubOne n c (X, Y, Z) P1 Y Z
        (hP1_conv _ hConvT hX_mem hY_mem) hY_mem hZ_mem
        (by linarith) (by linarith) (by linarith)
      have hSub4b := hSubOne n c (X, Y, Z) P1 Z P2
        (hP1_conv _ hConvT hX_mem hY_mem) hZ_mem (hP2_conv _ hConvT hX_mem hZ_mem)
        (by linarith) (by linarith) (by linarith)
      
      let n_diag : ℝ × ℝ := (-(Z.2 - P1.2), Z.1 - P1.1)
      let n_neg : ℝ × ℝ := (-n_diag.1, -n_diag.2)
      let c_diag : ℝ := dot2D n_diag P1
      have hn_diag : n_diag ≠ (0, 0) := by
        intro hEq
        have h1 : -(Z.2 - P1.2) = 0 := congrArg Prod.fst hEq
        have h2 : Z.1 - P1.1 = 0 := congrArg Prod.snd hEq
        have hDa_raw : 0 < (Y.1 - P1.1) * (Z.2 - P1.2) - (Y.2 - P1.2) * (Z.1 - P1.1) := by
          simpa [det2D] using hDa
        have hz2 : Z.2 - P1.2 = 0 := by linarith
        rw [hz2, h2] at hDa_raw
        linarith
      have hn_neg : n_neg ≠ (0, 0) := by
        intro hEq
        apply hn_diag
        ext
        · have := congrArg Prod.fst hEq; dsimp [n_neg] at this; linarith
        · have := congrArg Prod.snd hEq; dsimp [n_neg] at this; linarith
      have hDiag_a : ∀ q ∈ triHull2D (P1, Y, Z), -c_diag ≤ dot2D n_neg q := by
        refine convexHull_min ?_ (hConvHalf n_neg (-c_diag))
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        show -c_diag ≤ dot2D n_neg q
        rcases hq with hq | hq | hq
        · rw [hq]
          have : dot2D n_neg P1 = -c_diag := by dsimp [n_neg, c_diag, dot2D]; ring
          linarith
        · rw [hq]
          have : dot2D n_neg Y - (-c_diag) = det2D (Y - P1) (Z - P1) := by
            dsimp [n_neg, n_diag, c_diag, dot2D, det2D]; ring
          linarith
        · rw [hq]
          have : dot2D n_neg Z - (-c_diag) = 0 := by
            dsimp [n_neg, n_diag, c_diag, dot2D]; ring
          linarith
      have hDiag_b : ∀ q ∈ triHull2D (P1, Z, P2), c_diag ≤ dot2D n_diag q := by
        refine convexHull_min ?_ (hConvHalf n_diag c_diag)
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        show c_diag ≤ dot2D n_diag q
        rcases hq with hq | hq | hq
        · rw [hq]
        · rw [hq]
          have : dot2D n_diag Z - c_diag = 0 := by dsimp [n_diag, c_diag, dot2D]; ring
          linarith
        · rw [hq]
          have : dot2D n_diag P2 - c_diag = det2D (Z - P1) (P2 - P1) := by
            dsimp [n_diag, c_diag, dot2D, det2D]; ring
          linarith
      have hDisj_ab : Disjoint (interior (triHull2D (P1, Y, Z)))
          (interior (triHull2D (P1, Z, P2))) := by
        rw [Set.disjoint_left]
        intro p hpa hpb
        have h1 := hStrictOfIntHalfPlane hn_neg hDiag_a p hpa
        have h2 := hStrictOfIntHalfPlane hn_diag hDiag_b p hpb
        have hsum : dot2D n_neg p + dot2D n_diag p = 0 := by dsimp [n_neg, dot2D]; ring
        linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl
        · exact hDa
        · exact hDb
      · intro τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl
        · exact hSub4a
        · exact hSub4b
      · intro i j hi hj hij
        match i, j with
        | 0, 1 => exact hDisj_ab
        | 1, 0 => exact hDisj_ab.symm
        | 0, 0 => exact absurd rfl hij
        | 1, 1 => exact absurd rfl hij
        | k + 2, _ => simp at hi
        | _, k + 2 => simp at hj
      · intro p hp hcp
        obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩ := (hBaryIff X Y Z p).mp hp
        have hlp : 0 ≤ α₀ * lx + α₁ * ly + α₂ * lz := by
          have := hLinEval α₀ α₁ α₂ hαs; linarith
        by_cases h4a : 0 ≤ α₀ * lx + α₁ * ly
        · 
          let β₀ : ℝ := α₀ / (1 - t1)
          let β₂ : ℝ := α₂
          let β₁ : ℝ := 1 - β₀ - β₂
          have hβ₀_nonneg : 0 ≤ β₀ := div_nonneg hα₀ (le_of_lt h1t1_pos)
          have hβ₀t : β₀ * (1 - t1) = α₀ := div_mul_cancel₀ α₀ (ne_of_gt h1t1_pos)
          have hβ₁_ly : β₁ * ly = α₀ * lx + α₁ * ly := by
            have h1 : β₁ = α₀ + α₁ - β₀ := by dsimp [β₁, β₂]; linarith
            have hc1 : t1 * ly = -((1 - t1) * lx) := by linarith [hcut1_lin]
            rw [h1]
            calc (α₀ + α₁ - β₀) * ly
                = (β₀ * (1 - t1) - β₀) * ly + α₁ * ly := by rw [hβ₀t]; ring
              _ = -(β₀ * (t1 * ly)) + α₁ * ly := by ring
              _ = β₀ * ((1 - t1) * lx) + α₁ * ly := by rw [hc1]; ring
              _ = α₀ * lx + α₁ * ly := by rw [← mul_assoc, hβ₀t]
          have hβ₁_nonneg : 0 ≤ β₁ := by nlinarith
          have hc0 : α₀ = β₀ * (1 - t1) := hβ₀t.symm
          have hc1 : α₁ = β₀ * t1 + β₁ := by dsimp [β₁, β₂]; linarith [hβ₀t, hαs]
          refine ⟨(P1, Y, Z), by simp [P1], (hBaryIff P1 Y Z _).mpr ⟨β₀, β₁, β₂, hβ₀_nonneg,
            hβ₁_nonneg, hα₂, by dsimp [β₁]; ring, ?_⟩⟩
          rw [hP1_def, hc0, hc1]
          ext <;> simp [β₂] <;> ring
        · 
          have h4b : α₀ * lx + α₁ * ly < 0 := lt_of_not_ge h4a
          let γ₀ : ℝ := α₁ / t1
          let γ₂ : ℝ := (α₀ - γ₀ * (1 - t1)) / (1 - t2)
          let γ₁ : ℝ := 1 - γ₀ - γ₂
          have hγ₀_nonneg : 0 ≤ γ₀ := div_nonneg hα₁ (le_of_lt ht1_pos)
          have hγ₀t : γ₀ * t1 = α₁ := div_mul_cancel₀ α₁ (ne_of_gt ht1_pos)
          have hnum_lx : (α₀ - γ₀ * (1 - t1)) * lx = α₀ * lx + α₁ * ly := by
            have hc1 : (1 - t1) * lx = -(t1 * ly) := by linarith [hcut1_lin]
            calc (α₀ - γ₀ * (1 - t1)) * lx
                = α₀ * lx - γ₀ * ((1 - t1) * lx) := by ring
              _ = α₀ * lx + γ₀ * (t1 * ly) := by rw [hc1]; ring
              _ = α₀ * lx + α₁ * ly := by rw [← mul_assoc, hγ₀t]
          have hnum_pos : 0 < α₀ - γ₀ * (1 - t1) := by nlinarith
          have hγ₂_nonneg : 0 ≤ γ₂ := le_of_lt (div_pos hnum_pos h1t2_pos)
          have hγ₂t : γ₂ * (1 - t2) = α₀ - γ₀ * (1 - t1) :=
            div_mul_cancel₀ _ (ne_of_gt h1t2_pos)
          have hγ₁_eq : γ₁ = α₂ - γ₂ * t2 := by
            dsimp [γ₁]; linarith [hγ₀t, hγ₂t, hαs]
          have hγ₁_lz : γ₁ * lz = α₀ * lx + α₁ * ly + α₂ * lz := by
            have hc2 : t2 * lz = -((1 - t2) * lx) := by linarith [hcut2_lin]
            rw [hγ₁_eq]
            calc (α₂ - γ₂ * t2) * lz
                = α₂ * lz - γ₂ * (t2 * lz) := by ring
              _ = α₂ * lz + γ₂ * ((1 - t2) * lx) := by rw [hc2]; ring
              _ = α₂ * lz + (α₀ - γ₀ * (1 - t1)) * lx := by rw [← mul_assoc, hγ₂t]
              _ = α₀ * lx + α₁ * ly + α₂ * lz := by rw [hnum_lx]; ring
          have hγ₁_nonneg : 0 ≤ γ₁ := by nlinarith
          have hc0 : α₀ = γ₀ * (1 - t1) + γ₂ * (1 - t2) := by linarith [hγ₂t]
          have hc1 : α₁ = γ₀ * t1 := hγ₀t.symm
          have hc2 : α₂ = γ₁ + γ₂ * t2 := by linarith [hγ₁_eq]
          refine ⟨(P1, Z, P2), by simp [P1, P2], (hBaryIff P1 Z P2 _).mpr ⟨γ₀, γ₁, γ₂, hγ₀_nonneg,
            hγ₁_nonneg, hγ₂_nonneg, by dsimp [γ₁]; ring, ?_⟩⟩
          rw [hP1_def, hP2_def, hc0, hc1, hc2]
          ext <;> simp <;> ring

  have hCanNone : ∀ (n : ℝ × ℝ) (c : ℝ) (T' : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      clipTriCanonical2D n c T' = none →
      let lx' := dot2D n T'.1 - c
      let ly' := dot2D n T'.2.1 - c
      let lz' := dot2D n T'.2.2 - c
      ¬(lx' = 0 ∧ 0 < ly' ∧ lz' < 0) ∧
      ¬(lx' = 0 ∧ ly' < 0 ∧ 0 < lz') ∧
      ¬(0 < lx' ∧ ly' < 0 ∧ lz' < 0) ∧
      ¬(lx' < 0 ∧ 0 < ly' ∧ 0 < lz') := by
    intro n c T' hN
    unfold clipTriCanonical2D at hN
    simp only [decide_eq_true_eq] at hN
    split_ifs at hN with h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩

  have hClipHalf : ∀ (n : ℝ × ℝ) (c : ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      let L := clipTriHalfPlane2D n c T
      (∀ τ ∈ L, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
      (∀ τ ∈ L, triHull2D τ ⊆ triHull2D T ∧ ∀ p ∈ triHull2D τ, c ≤ dot2D n p) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≠ j →
        Disjoint (interior (triHull2D (L[i]'hi))) (interior (triHull2D (L[j]'hj)))) ∧
      (∀ p ∈ triHull2D T, c < dot2D n p → ∃ τ ∈ L, p ∈ triHull2D τ) := by
    intro n c T hT
    let lx : ℝ := dot2D n T.1 - c
    let ly : ℝ := dot2D n T.2.1 - c
    let lz : ℝ := dot2D n T.2.2 - c
    show (∀ τ ∈ clipTriHalfPlane2D n c T, _) ∧ _
    unfold clipTriHalfPlane2D
    simp only [decide_eq_true_eq]
    change (let L :=
      if 0 ≤ lx ∧ 0 ≤ ly ∧ 0 ≤ lz then [T]
      else if lx ≤ 0 ∧ ly ≤ 0 ∧ lz ≤ 0 then []
      else match clipTriCanonical2D n c T with
        | some L => L
        | none => match clipTriCanonical2D n c (rotTri2D T) with
          | some L => L
          | none => (clipTriCanonical2D n c (rotTri2D (rotTri2D T))).getD []
      (∀ τ ∈ L, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1)) ∧
      (∀ τ ∈ L, triHull2D τ ⊆ triHull2D T ∧ ∀ p ∈ triHull2D τ, c ≤ dot2D n p) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≠ j →
        Disjoint (interior (triHull2D (L[i]'hi))) (interior (triHull2D (L[j]'hj)))) ∧
      (∀ p ∈ triHull2D T, c < dot2D n p → ∃ τ ∈ L, p ∈ triHull2D τ))
    split_ifs with hAllGe hAllLe
    · 
      have hSubT := hSubOne n c T T.1 T.2.1 T.2.2
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp))
        (by linarith [hAllGe.1]) (by linarith [hAllGe.2.1]) (by linarith [hAllGe.2.2])
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ; exact hT
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ; exact hSubT
      · intro i j hi hj hij; simp at hi hj; omega
      · intro p hp _; exact ⟨T, by simp, hp⟩
    · 
      refine ⟨by simp, by simp, fun i j hi => by simp at hi, ?_⟩
      intro p hp hcp
      have hSubLe : ∀ q ∈ triHull2D T, -c ≤ dot2D (-n.1, -n.2) q := by
        refine convexHull_min ?_ (hConvHalf (-n.1, -n.2) (-c))
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · show -c ≤ -n.1 * T.1.1 + -n.2 * T.1.2
          have : dot2D n T.1 - c ≤ 0 := hAllLe.1; dsimp [dot2D] at this; linarith
        · show -c ≤ -n.1 * T.2.1.1 + -n.2 * T.2.1.2
          have : dot2D n T.2.1 - c ≤ 0 := hAllLe.2.1; dsimp [dot2D] at this; linarith
        · show -c ≤ -n.1 * T.2.2.1 + -n.2 * T.2.2.2
          have : dot2D n T.2.2 - c ≤ 0 := hAllLe.2.2; dsimp [dot2D] at this; linarith
      have hp_le := hSubLe p hp
      dsimp [dot2D] at hp_le hcp
      linarith
    · 
      cases hC0 : clipTriCanonical2D n c T with
      | some L =>
        obtain ⟨h1, h2, h3, h4⟩ := hClipCanonical n c T L hT hC0
        exact ⟨h1, h2, h3, fun p hp hcp => h4 p hp (le_of_lt hcp)⟩
      | none =>
        cases hC1 : clipTriCanonical2D n c (rotTri2D T) with
        | some L =>
          have hT1 : 0 < det2D ((rotTri2D T).2.1 - (rotTri2D T).1)
              ((rotTri2D T).2.2 - (rotTri2D T).1) := by
            rw [hRotDet]; exact hT
          obtain ⟨h1, h2, h3, h4⟩ := hClipCanonical n c (rotTri2D T) L hT1 hC1
          rw [hRotHull T] at h2 h4
          exact ⟨h1, h2, h3, fun p hp hcp => h4 p hp (le_of_lt hcp)⟩
        | none =>
          cases hC2 : clipTriCanonical2D n c (rotTri2D (rotTri2D T)) with
          | some L =>
            dsimp only [Option.getD]
            have hT2 : 0 < det2D ((rotTri2D (rotTri2D T)).2.1 - (rotTri2D (rotTri2D T)).1)
                ((rotTri2D (rotTri2D T)).2.2 - (rotTri2D (rotTri2D T)).1) := by
              rw [hRotDet, hRotDet]; exact hT
            obtain ⟨h1, h2, h3, h4⟩ :=
              hClipCanonical n c (rotTri2D (rotTri2D T)) L hT2 hC2
            rw [hRotHull (rotTri2D T), hRotHull T] at h2 h4
            exact ⟨h1, h2, h3, fun p hp hcp => h4 p hp (le_of_lt hcp)⟩
          | none =>
            exfalso
            obtain ⟨h0a, h0b, h0c, h0d⟩ := hCanNone n c T hC0
            obtain ⟨h1a, h1b, h1c, h1d⟩ := hCanNone n c (rotTri2D T) hC1
            obtain ⟨h2a, h2b, h2c, h2d⟩ := hCanNone n c (rotTri2D (rotTri2D T)) hC2
            change ¬(lx = 0 ∧ 0 < ly ∧ lz < 0) at h0a
            change ¬(lx = 0 ∧ ly < 0 ∧ 0 < lz) at h0b
            change ¬(0 < lx ∧ ly < 0 ∧ lz < 0) at h0c
            change ¬(lx < 0 ∧ 0 < ly ∧ 0 < lz) at h0d
            change ¬(ly = 0 ∧ 0 < lz ∧ lx < 0) at h1a
            change ¬(ly = 0 ∧ lz < 0 ∧ 0 < lx) at h1b
            change ¬(0 < ly ∧ lz < 0 ∧ lx < 0) at h1c
            change ¬(ly < 0 ∧ 0 < lz ∧ 0 < lx) at h1d
            change ¬(lz = 0 ∧ 0 < lx ∧ ly < 0) at h2a
            change ¬(lz = 0 ∧ lx < 0 ∧ 0 < ly) at h2b
            change ¬(0 < lz ∧ lx < 0 ∧ ly < 0) at h2c
            change ¬(lz < 0 ∧ 0 < lx ∧ 0 < ly) at h2d
            rcases lt_trichotomy lx 0 with hx | hx | hx <;>
              rcases lt_trichotomy ly 0 with hy | hy | hy <;>
              rcases lt_trichotomy lz 0 with hz | hz | hz
            · exact hAllLe ⟨le_of_lt hx, le_of_lt hy, le_of_lt hz⟩
            · exact hAllLe ⟨le_of_lt hx, le_of_lt hy, le_of_eq hz⟩
            · exact h2c ⟨hz, hx, hy⟩
            · exact hAllLe ⟨le_of_lt hx, le_of_eq hy, le_of_lt hz⟩
            · exact hAllLe ⟨le_of_lt hx, le_of_eq hy, le_of_eq hz⟩
            · exact h1a ⟨hy, hz, hx⟩
            · exact h1c ⟨hy, hz, hx⟩
            · exact h2b ⟨hz, hx, hy⟩
            · exact h0d ⟨hx, hy, hz⟩
            · exact hAllLe ⟨le_of_eq hx, le_of_lt hy, le_of_lt hz⟩
            · exact hAllLe ⟨le_of_eq hx, le_of_lt hy, le_of_eq hz⟩
            · exact h0b ⟨hx, hy, hz⟩
            · exact hAllLe ⟨le_of_eq hx, le_of_eq hy, le_of_lt hz⟩
            · exact hAllGe ⟨le_of_eq hx.symm, le_of_eq hy.symm, le_of_eq hz.symm⟩
            · exact hAllGe ⟨le_of_eq hx.symm, le_of_eq hy.symm, le_of_lt hz⟩
            · exact h0a ⟨hx, hy, hz⟩
            · exact hAllGe ⟨le_of_eq hx.symm, le_of_lt hy, le_of_eq hz.symm⟩
            · exact hAllGe ⟨le_of_eq hx.symm, le_of_lt hy, le_of_lt hz⟩
            · exact h0c ⟨hx, hy, hz⟩
            · exact h2a ⟨hz, hx, hy⟩
            · exact h1d ⟨hy, hz, hx⟩
            · exact h1b ⟨hy, hz, hx⟩
            · exact hAllGe ⟨le_of_lt hx, le_of_eq hy.symm, le_of_eq hz.symm⟩
            · exact hAllGe ⟨le_of_lt hx, le_of_eq hy.symm, le_of_lt hz⟩
            · exact h2d ⟨hz, hx, hy⟩
            · exact hAllGe ⟨le_of_lt hx, le_of_lt hy, le_of_eq hz.symm⟩
            · exact hAllGe ⟨le_of_lt hx, le_of_lt hy, le_of_lt hz⟩

  
  have hClosedSqCover : ∀ (lines : List ((ℝ × ℝ) × ℝ))
      (rTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      (∀ l ∈ lines, l.1 ≠ (0, 0)) →
      (∀ τ ∈ rTris, triHull2D τ ⊆ closedSquare2 1) →
      (∀ p ∈ closedSquare2 1, (∀ l ∈ lines, dot2D l.1 p ≠ l.2) →
        ∃ τ ∈ rTris, p ∈ triHull2D τ) →
      closedSquare2 1 = {p : ℝ × ℝ | ∃ τ ∈ rTris, p ∈ triHull2D τ} := by
    intro lines rTris hLines hSubSq hOff
    let F_ref : Set (ℝ × ℝ) := {p | ∃ τ ∈ rTris, p ∈ triHull2D τ}
    have hF_sub : F_ref ⊆ closedSquare2 1 := by
      rintro p ⟨τ, hτ, hp⟩
      exact hSubSq τ hτ hp
    have hClosedTri : ∀ τ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D τ) := by
      intro τ
      have hFin : ({τ.1, τ.2.1, τ.2.2} : Set (ℝ × ℝ)).Finite :=
        ((Set.finite_singleton τ.2.2).insert τ.2.1).insert τ.1
      exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed
    have hClosedF : IsClosed F_ref := by
      suffices ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
          IsClosed {p : ℝ × ℝ | ∃ τ ∈ L, p ∈ triHull2D τ} from this rTris
      intro L
      induction L with
      | nil =>
        have : {p : ℝ × ℝ | ∃ τ ∈ ([] : List _), p ∈ triHull2D τ} = ∅ := by
          ext p; simp
        rw [this]; exact isClosed_empty
      | cons hd tl ih =>
        have : {p : ℝ × ℝ | ∃ τ ∈ hd :: tl, p ∈ triHull2D τ} =
            triHull2D hd ∪ {p : ℝ × ℝ | ∃ τ ∈ tl, p ∈ triHull2D τ} := by
          ext p; simp
        rw [this]; exact (hClosedTri hd).union ih
    have hUnionEmptyInt : ∀ {A B : Set (ℝ × ℝ)},
        IsClosed A → IsClosed B → interior A = ∅ → interior B = ∅ →
        IsClosed (A ∪ B) ∧ interior (A ∪ B) = ∅ := by
      intro A B hCA hCB hIA hIB
      refine ⟨hCA.union hCB, ?_⟩
      have hDiffOpen : IsOpen (interior (A ∪ B) \ A) := isOpen_interior.sdiff hCA
      have hDiffSubB : interior (A ∪ B) \ A ⊆ B := by
        intro x hx
        rcases interior_subset hx.1 with hxA | hxB
        · exact absurd hxA hx.2
        · exact hxB
      have hDiffEmpty : interior (A ∪ B) \ A ⊆ ∅ := by
        rw [← hIB]; exact interior_maximal hDiffSubB hDiffOpen
      have hSubA : interior (A ∪ B) ⊆ A := by
        intro x hx
        by_contra hxA
        exact hDiffEmpty ⟨hx, hxA⟩
      have hSubIA : interior (A ∪ B) ⊆ ∅ := by
        rw [← hIA]; exact interior_maximal hSubA isOpen_interior
      exact Set.Subset.antisymm hSubIA (Set.empty_subset _)
    let B_lines : Set (ℝ × ℝ) := {p | ∃ l ∈ lines, dot2D l.1 p = l.2}
    have hBLines : IsClosed B_lines ∧ interior B_lines = ∅ := by
      suffices ∀ ls : List ((ℝ × ℝ) × ℝ), (∀ l ∈ ls, l.1 ≠ (0, 0)) →
          IsClosed {p : ℝ × ℝ | ∃ l ∈ ls, dot2D l.1 p = l.2} ∧
          interior {p : ℝ × ℝ | ∃ l ∈ ls, dot2D l.1 p = l.2} = ∅ from this lines hLines
      intro ls hls
      induction ls with
      | nil =>
        have hEq : {p : ℝ × ℝ | ∃ l ∈ ([] : List ((ℝ × ℝ) × ℝ)), dot2D l.1 p = l.2} = ∅ := by
          ext p; simp
        rw [hEq]; exact ⟨isClosed_empty, interior_empty⟩
      | cons l tl ih =>
        have hl_ne : l.1 ≠ (0, 0) := hls l (List.mem_cons_self ..)
        have htl : ∀ l' ∈ tl, l'.1 ≠ (0, 0) := fun l' hm =>
          hls l' (List.mem_cons_of_mem _ hm)
        obtain ⟨hCtl, hItl⟩ := ih htl
        let H_l : Set (ℝ × ℝ) := {p | dot2D l.1 p = l.2}
        have hCH : IsClosed H_l := isClosed_eq (hContDot l.1) continuous_const
        have hIH : interior H_l = ∅ := by
          ext p
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hp
          have hlt : l.2 < dot2D l.1 p :=
            hStrictOfIntHalfPlane hl_ne (fun x hx => le_of_eq (Eq.symm hx)) p hp
          have hpH : p ∈ H_l := interior_subset hp
          have heq : dot2D l.1 p = l.2 := hpH
          linarith
        have hSetEq : {p : ℝ × ℝ | ∃ l' ∈ l :: tl, dot2D l'.1 p = l'.2} =
            H_l ∪ {p : ℝ × ℝ | ∃ l' ∈ tl, dot2D l'.1 p = l'.2} := by
          ext p; simp [H_l]
        rw [hSetEq]
        exact hUnionEmptyInt hCH hCtl hIH hItl
    let O_sq : Set (ℝ × ℝ) := {p | |p.1| < 1 ∧ |p.2| < 1}
    have hOpenOsq : IsOpen O_sq :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    have hOsqSubF : O_sq ⊆ F_ref := by
      have hDiffOpen : IsOpen (O_sq \ F_ref) := hOpenOsq.sdiff hClosedF
      have hDiffSubB : O_sq \ F_ref ⊆ B_lines := by
        intro p ⟨hpO, hpNF⟩
        have hpSq : p ∈ closedSquare2 1 := ⟨le_of_lt hpO.1, le_of_lt hpO.2⟩
        by_contra hnb
        have hAvoid : ∀ l ∈ lines, dot2D l.1 p ≠ l.2 := by
          intro l hl hEq
          exact hnb ⟨l, hl, hEq⟩
        exact hpNF (hOff p hpSq hAvoid)
      have hDiffEmpty : O_sq \ F_ref ⊆ ∅ := by
        rw [← hBLines.2]
        exact interior_maximal hDiffSubB hDiffOpen
      intro p hpO
      by_contra hpNF
      exact hDiffEmpty ⟨hpO, hpNF⟩
    have hClosureSub : closure O_sq ⊆ F_ref :=
      (IsClosed.closure_subset_iff hClosedF).mpr hOsqSubF
    have hSqSubClosure : closedSquare2 1 ⊆ closure O_sq := by
      intro p hp
      rw [Metric.mem_closure_iff]
      intro ε hε
      let θ : ℝ := min (1 / 2) (ε / 4)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
      have hθ_le_half : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_le_eps : θ ≤ ε / 4 := min_le_right _ _
      have h1θ_pos : 0 < 1 - θ := by linarith
      let q : ℝ × ℝ := ((1 - θ) * p.1, (1 - θ) * p.2)
      refine ⟨q, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · show |(1 - θ) * p.1| < 1
          rw [abs_mul, abs_of_pos h1θ_pos]
          have : (1 - θ) * |p.1| ≤ (1 - θ) * 1 :=
            mul_le_mul_of_nonneg_left hp.1 (le_of_lt h1θ_pos)
          linarith
        · show |(1 - θ) * p.2| < 1
          rw [abs_mul, abs_of_pos h1θ_pos]
          have : (1 - θ) * |p.2| ≤ (1 - θ) * 1 :=
            mul_le_mul_of_nonneg_left hp.2 (le_of_lt h1θ_pos)
          linarith
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hd1 : |p.1 - q.1| = θ * |p.1| := by
          dsimp only [q]
          rw [show p.1 - (1 - θ) * p.1 = θ * p.1 by ring, abs_mul, abs_of_pos hθ_pos]
        have hd2 : |p.2 - q.2| = θ * |p.2| := by
          dsimp only [q]
          rw [show p.2 - (1 - θ) * p.2 = θ * p.2 by ring, abs_mul, abs_of_pos hθ_pos]
        rw [hd1, hd2]
        refine max_lt ?_ ?_
        · have : θ * |p.1| ≤ θ * 1 := mul_le_mul_of_nonneg_left hp.1 (le_of_lt hθ_pos)
          linarith
        · have : θ * |p.2| ≤ θ * 1 := mul_le_mul_of_nonneg_left hp.2 (le_of_lt hθ_pos)
          linarith
    exact Set.Subset.antisymm (Set.Subset.trans hSqSubClosure hClosureSub) hF_sub

  
  have hFlatMapDisj : ∀ {α β : Type} (xs : List α) (f : α → List β)
      (P : β → Set (ℝ × ℝ)) (Q : α → Set (ℝ × ℝ)),
      (∀ (a b : ℕ) (ha : a < xs.length) (hb : b < xs.length), a ≠ b →
        Disjoint (Q (xs[a]'ha)) (Q (xs[b]'hb))) →
      (∀ x ∈ xs, ∀ y ∈ f x, P y ⊆ Q x) →
      (∀ x ∈ xs, ∀ (u v : ℕ) (hu : u < (f x).length) (hv : v < (f x).length), u ≠ v →
        Disjoint (P ((f x)[u]'hu)) (P ((f x)[v]'hv))) →
      ∀ (i j : ℕ) (hi : i < (xs.flatMap f).length) (hj : j < (xs.flatMap f).length), i ≠ j →
        Disjoint (P ((xs.flatMap f)[i]'hi)) (P ((xs.flatMap f)[j]'hj)) := by
    intro α β xs f P Q
    induction xs with
    | nil =>
      intro _ _ _ i _ hi
      simp at hi
    | cons hd tl ih =>
      intro hQ hSub hP i j hi hj hij
      simp only [List.flatMap_cons] at hi hj ⊢
      let m := (f hd).length
      have hCross : ∀ (u : ℕ) (hu : u < m) (v : ℕ) (hv : v < (tl.flatMap f).length),
          Disjoint (P ((f hd)[u]'hu)) (P ((tl.flatMap f)[v]'hv)) := by
        intro u hu v hv
        have hy_mem : (tl.flatMap f)[v]'hv ∈ tl.flatMap f := List.getElem_mem hv
        obtain ⟨x, hx_tl, hy_fx⟩ := List.mem_flatMap.mp hy_mem
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx_tl
        have h0 : 0 < (hd :: tl).length := by simp
        have hk1 : k + 1 < (hd :: tl).length := by simp [hk]
        have hDisjQ : Disjoint (Q hd) (Q (tl[k]'hk)) :=
          hQ 0 (k + 1) h0 hk1 (by omega)
        exact Disjoint.mono
          (hSub hd (List.mem_cons_self ..) _ (List.getElem_mem hu))
          (hSub (tl[k]'hk) (List.mem_cons_of_mem hd hx_tl) _ hy_fx)
          hDisjQ
      by_cases hi_lt : i < m
      · by_cases hj_lt : j < m
        · rw [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt]
          exact hP hd (List.mem_cons_self ..) i j hi_lt hj_lt hij
        · have hj_ge : m ≤ j := Nat.le_of_not_lt hj_lt
          have hj_sub : j - m < (tl.flatMap f).length := by
            rw [List.length_append] at hj; dsimp [m]; omega
          rw [List.getElem_append_left hi_lt, List.getElem_append_right hj_ge]
          exact hCross i hi_lt (j - m) hj_sub
      · have hi_ge : m ≤ i := Nat.le_of_not_lt hi_lt
        have hi_sub : i - m < (tl.flatMap f).length := by
          rw [List.length_append] at hi; dsimp [m]; omega
        by_cases hj_lt : j < m
        · rw [List.getElem_append_right hi_ge, List.getElem_append_left hj_lt]
          exact (hCross j hj_lt (i - m) hi_sub).symm
        · have hj_ge : m ≤ j := Nat.le_of_not_lt hj_lt
          have hj_sub : j - m < (tl.flatMap f).length := by
            rw [List.length_append] at hj; dsimp [m]; omega
          rw [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge]
          refine ih ?_ (fun x hx => hSub x (List.mem_cons_of_mem _ hx))
            (fun x hx => hP x (List.mem_cons_of_mem _ hx))
            (i - m) (j - m) hi_sub hj_sub (by omega)
          intro a b ha hb hab
          exact hQ (a + 1) (b + 1) (by simp [ha]) (by simp [hb]) (by omega)

  
  have hClipPair : ∀ (T U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      let L := clipTriPair2D T U
      (∀ τ ∈ L, 0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) ∧
        triHull2D τ ⊆ triHull2D T ∧ triHull2D τ ⊆ triHull2D U) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≠ j →
        Disjoint (interior (triHull2D (L[i]'hi))) (interior (triHull2D (L[j]'hj)))) ∧
      (∀ p ∈ triHull2D T, p ∈ interior (triHull2D U) → ∃ τ ∈ L, p ∈ triHull2D τ) := by
    intro T U hT hU
    let A := U.1; let B := U.2.1; let D := U.2.2
    let n1 : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
    let n2 : ℝ × ℝ := (-(D.2 - B.2), D.1 - B.1)
    let n3 : ℝ × ℝ := (-(A.2 - D.2), A.1 - D.1)
    let L1 := clipTriHalfPlane2D n1 (dot2D n1 A) T
    let L2 := L1.flatMap (clipTriHalfPlane2D n2 (dot2D n2 B))
    let L3 := L2.flatMap (clipTriHalfPlane2D n3 (dot2D n3 D))
    change (∀ τ ∈ L3, _) ∧ (∀ (i j : ℕ) (hi : i < L3.length) (hj : j < L3.length), _) ∧
      (∀ p ∈ triHull2D T, p ∈ interior (triHull2D U) → ∃ τ ∈ L3, p ∈ triHull2D τ)
    obtain ⟨_, _, _, hU_closed, hU_open⟩ := hTriHalfPlane A B D hU
    obtain ⟨h1_det, h1_sub, h1_disj, h1_cov⟩ := hClipHalf n1 (dot2D n1 A) T hT
    have h2_props : ∀ τ₂ ∈ L2,
        0 < det2D (τ₂.2.1 - τ₂.1) (τ₂.2.2 - τ₂.1) ∧
        triHull2D τ₂ ⊆ triHull2D T ∧
        (∀ p ∈ triHull2D τ₂, dot2D n1 A ≤ dot2D n1 p ∧ dot2D n2 B ≤ dot2D n2 p) := by
      intro τ₂ hτ₂
      obtain ⟨τ₁, hτ₁, hτ₂_in⟩ := List.mem_flatMap.mp hτ₂
      obtain ⟨h2_det, h2_sub, _, _⟩ := hClipHalf n2 (dot2D n2 B) τ₁ (h1_det τ₁ hτ₁)
      exact ⟨h2_det τ₂ hτ₂_in,
             Set.Subset.trans (h2_sub τ₂ hτ₂_in).1 (h1_sub τ₁ hτ₁).1,
             fun p hp => ⟨(h1_sub τ₁ hτ₁).2 p ((h2_sub τ₂ hτ₂_in).1 hp),
                          (h2_sub τ₂ hτ₂_in).2 p hp⟩⟩
    have h2_disj : ∀ (i j : ℕ) (hi : i < L2.length) (hj : j < L2.length), i ≠ j →
        Disjoint (interior (triHull2D (L2[i]'hi))) (interior (triHull2D (L2[j]'hj))) := by
      refine hFlatMapDisj L1 (clipTriHalfPlane2D n2 (dot2D n2 B))
        (fun τ => interior (triHull2D τ)) (fun τ => interior (triHull2D τ))
        h1_disj ?_ ?_
      · intro τ₁ hτ₁ τ₂ hτ₂
        exact interior_mono ((hClipHalf n2 (dot2D n2 B) τ₁ (h1_det τ₁ hτ₁)).2.1 τ₂ hτ₂).1
      · intro τ₁ hτ₁
        exact (hClipHalf n2 (dot2D n2 B) τ₁ (h1_det τ₁ hτ₁)).2.2.1
    have h3_props : ∀ τ₃ ∈ L3,
        0 < det2D (τ₃.2.1 - τ₃.1) (τ₃.2.2 - τ₃.1) ∧
        triHull2D τ₃ ⊆ triHull2D T ∧
        triHull2D τ₃ ⊆ triHull2D U := by
      intro τ₃ hτ₃
      obtain ⟨τ₂, hτ₂, hτ₃_in⟩ := List.mem_flatMap.mp hτ₃
      obtain ⟨h2d, h2T, h2H⟩ := h2_props τ₂ hτ₂
      obtain ⟨h3_det, h3_sub, _, _⟩ := hClipHalf n3 (dot2D n3 D) τ₂ h2d
      refine ⟨h3_det τ₃ hτ₃_in,
              Set.Subset.trans (h3_sub τ₃ hτ₃_in).1 h2T, ?_⟩
      intro p hp
      have hp2 : p ∈ triHull2D τ₂ := (h3_sub τ₃ hτ₃_in).1 hp
      exact (hU_closed p).mpr ⟨(h2H p hp2).1, (h2H p hp2).2, (h3_sub τ₃ hτ₃_in).2 p hp⟩
    have h3_disj : ∀ (i j : ℕ) (hi : i < L3.length) (hj : j < L3.length), i ≠ j →
        Disjoint (interior (triHull2D (L3[i]'hi))) (interior (triHull2D (L3[j]'hj))) := by
      refine hFlatMapDisj L2 (clipTriHalfPlane2D n3 (dot2D n3 D))
        (fun τ => interior (triHull2D τ)) (fun τ => interior (triHull2D τ))
        h2_disj ?_ ?_
      · intro τ₂ hτ₂ τ₃ hτ₃
        exact interior_mono ((hClipHalf n3 (dot2D n3 D) τ₂ (h2_props τ₂ hτ₂).1).2.1 τ₃ hτ₃).1
      · intro τ₂ hτ₂
        exact (hClipHalf n3 (dot2D n3 D) τ₂ (h2_props τ₂ hτ₂).1).2.2.1
    refine ⟨h3_props, h3_disj, ?_⟩
    intro p hpT hpIntU
    obtain ⟨hc1, hc2, hc3⟩ := (hU_open p).mp hpIntU
    obtain ⟨τ₁, hτ₁, hp1⟩ := h1_cov p hpT hc1
    obtain ⟨τ₂, hτ₂_in, hp2⟩ :=
      (hClipHalf n2 (dot2D n2 B) τ₁ (h1_det τ₁ hτ₁)).2.2.2 p hp1 hc2
    have hτ₂ : τ₂ ∈ L2 := List.mem_flatMap.mpr ⟨τ₁, hτ₁, hτ₂_in⟩
    obtain ⟨τ₃, hτ₃_in, hp3⟩ :=
      (hClipHalf n3 (dot2D n3 D) τ₂ (h2_props τ₂ hτ₂).1).2.2.2 p hp2 hc3
    exact ⟨τ₃, List.mem_flatMap.mpr ⟨τ₂, hτ₂, hτ₃_in⟩, hp3⟩

  
  have hRefMem : ∀ τ ∈ refTris,
      0 < det2D (τ.2.1 - τ.1) (τ.2.2 - τ.1) ∧
      (∃ T ∈ tris₁, triHull2D τ ⊆ triHull2D T) ∧
      (∃ U ∈ tris₂, triHull2D τ ⊆ triHull2D U) := by
    intro τ hτ
    obtain ⟨T, hT, hτ_row⟩ := List.mem_flatMap.mp hτ
    obtain ⟨U, hU, hτ_pair⟩ := List.mem_flatMap.mp hτ_row
    obtain ⟨hP, _, _⟩ := hClipPair T U (h₁.1 T hT) (h₂.1 U hU)
    obtain ⟨hd, hsubT, hsubU⟩ := hP τ hτ_pair
    exact ⟨hd, ⟨T, hT, hsubT⟩, ⟨U, hU, hsubU⟩⟩

  let row : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
      List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun T => tris₂.flatMap (fun U => clipTriPair2D T U)

  have hRowDisj : ∀ T ∈ tris₁,
      ∀ (u v : ℕ) (hu : u < (row T).length) (hv : v < (row T).length), u ≠ v →
        Disjoint (interior (triHull2D ((row T)[u]'hu)))
                 (interior (triHull2D ((row T)[v]'hv))) := by
    intro T hT
    refine hFlatMapDisj tris₂ (fun U => clipTriPair2D T U)
      (fun τ => interior (triHull2D τ)) (fun U => interior (triHull2D U))
      (fun a b ha hb hab => h₂.2.1 ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Fin.val h)))
      ?_ ?_
    · intro U hU τ hτ
      exact interior_mono (((hClipPair T U (h₁.1 T hT) (h₂.1 U hU)).1 τ hτ).2.2)
    · intro U hU
      exact (hClipPair T U (h₁.1 T hT) (h₂.1 U hU)).2.1

  have hRefDisj : ∀ i j : Fin refTris.length, i ≠ j →
      Disjoint (interior (triHull2D refTris[i])) (interior (triHull2D refTris[j])) := by
    intro i j hij
    exact hFlatMapDisj tris₁ row
      (fun τ => interior (triHull2D τ)) (fun T => interior (triHull2D T))
      (fun a b ha hb hab => h₁.2.1 ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Fin.val h)))
      (fun T hT τ hτ => by
        obtain ⟨U, hU, hτ_pair⟩ := List.mem_flatMap.mp hτ
        exact interior_mono (((hClipPair T U (h₁.1 T hT) (h₂.1 U hU)).1 τ hτ_pair).2.1))
      hRowDisj
      i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h))

  let triLines : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × ℝ) := fun U =>
    let A := U.1; let B := U.2.1; let D := U.2.2
    let n1 : ℝ × ℝ := (-(B.2 - A.2), B.1 - A.1)
    let n2 : ℝ × ℝ := (-(D.2 - B.2), D.1 - B.1)
    let n3 : ℝ × ℝ := (-(A.2 - D.2), A.1 - D.1)
    [(n1, dot2D n1 A), (n2, dot2D n2 B), (n3, dot2D n3 D)]
  let lines := tris₂.flatMap triLines

  have hLinesNe : ∀ l ∈ lines, l.1 ≠ (0, 0) := by
    intro l hl
    obtain ⟨U, hU, hl_U⟩ := List.mem_flatMap.mp hl
    obtain ⟨hn1, hn2, hn3, _, _⟩ := hTriHalfPlane U.1 U.2.1 U.2.2 (h₂.1 U hU)
    simp only [triLines, List.mem_cons, List.not_mem_nil, or_false] at hl_U
    rcases hl_U with rfl | rfl | rfl
    · exact hn1
    · exact hn2
    · exact hn3

  have hRefSubSq : ∀ τ ∈ refTris, triHull2D τ ⊆ closedSquare2 1 := by
    intro τ hτ p hp
    obtain ⟨_, ⟨T, hT, hSubT⟩, _⟩ := hRefMem τ hτ
    rw [h₁.2.2]
    exact ⟨T, hT, hSubT hp⟩

  have hRefOffCover : ∀ p ∈ closedSquare2 1, (∀ l ∈ lines, dot2D l.1 p ≠ l.2) →
      ∃ τ ∈ refTris, p ∈ triHull2D τ := by
    intro p hpSq hAvoid
    have hp1 : p ∈ {q : ℝ × ℝ | ∃ T ∈ tris₁, q ∈ triHull2D T} := by
      rw [← h₁.2.2]; exact hpSq
    have hp2 : p ∈ {q : ℝ × ℝ | ∃ U ∈ tris₂, q ∈ triHull2D U} := by
      rw [← h₂.2.2]; exact hpSq
    obtain ⟨T, hT, hpT⟩ := hp1
    obtain ⟨U, hU, hpU⟩ := hp2
    obtain ⟨_, _, _, hU_closed, hU_open⟩ := hTriHalfPlane U.1 U.2.1 U.2.2 (h₂.1 U hU)
    obtain ⟨hc1, hc2, hc3⟩ := (hU_closed p).mp hpU
    let n1 : ℝ × ℝ := (-(U.2.1.2 - U.1.2), U.2.1.1 - U.1.1)
    let n2 : ℝ × ℝ := (-(U.2.2.2 - U.2.1.2), U.2.2.1 - U.2.1.1)
    let n3 : ℝ × ℝ := (-(U.1.2 - U.2.2.2), U.1.1 - U.2.2.1)
    have hne1 : dot2D n1 p ≠ dot2D n1 U.1 :=
      hAvoid (n1, dot2D n1 U.1) (List.mem_flatMap.mpr ⟨U, hU, by simp [triLines, n1]⟩)
    have hne2 : dot2D n2 p ≠ dot2D n2 U.2.1 :=
      hAvoid (n2, dot2D n2 U.2.1) (List.mem_flatMap.mpr ⟨U, hU, by simp [triLines, n2]⟩)
    have hne3 : dot2D n3 p ≠ dot2D n3 U.2.2 :=
      hAvoid (n3, dot2D n3 U.2.2) (List.mem_flatMap.mpr ⟨U, hU, by simp [triLines, n3]⟩)
    have hpIntU : p ∈ interior (triHull2D U) :=
      (hU_open p).mpr ⟨lt_of_le_of_ne hc1 hne1.symm,
                       lt_of_le_of_ne hc2 hne2.symm,
                       lt_of_le_of_ne hc3 hne3.symm⟩
    obtain ⟨τ, hτ_pair, hpτ⟩ :=
      (hClipPair T U (h₁.1 T hT) (h₂.1 U hU)).2.2 p hpT hpIntU
    refine ⟨τ, List.mem_flatMap.mpr ⟨T, hT, List.mem_flatMap.mpr ⟨U, hU, hτ_pair⟩⟩, hpτ⟩

  have hSqEq : closedSquare2 1 = {p : ℝ × ℝ | ∃ τ ∈ refTris, p ∈ triHull2D τ} :=
    hClosedSqCover lines refTris hLinesNe hRefSubSq hRefOffCover

  exact ⟨⟨fun τ hτ => (hRefMem τ hτ).1, hRefDisj, hSqEq⟩,
         fun τ hτ => (hRefMem τ hτ).2⟩


theorem fc1ls_dual_rim_subsector_fan (p₀ : ℝ × ℝ) (Q : List (ℝ × ℝ)) (mOf : Fin Q.length → ℕ)
    (hQ3 : 3 ≤ Q.length)
    (hmPos : ∀ i : Fin Q.length, 1 ≤ mOf i)
    (hDet : ∀ S ∈ fc1cDualSectors p₀ Q, 0 < det2D (S.2.1 - p₀) (S.2.2 - p₀))
    (hDisjInt : ∀ a b : Fin (fc1cDualSectors p₀ Q).length, a ≠ b →
      Disjoint (interior (triHull2D ((fc1cDualSectors p₀ Q)[a.val]'a.isLt)))
               (interior (triHull2D ((fc1cDualSectors p₀ Q)[b.val]'b.isLt))))
    (hInter : ∀ a b : Fin (fc1cDualSectors p₀ Q).length, a ≠ b →
      ∀ q ∈ triHull2D ((fc1cDualSectors p₀ Q)[a.val]'a.isLt) ∩
            triHull2D ((fc1cDualSectors p₀ Q)[b.val]'b.isLt),
        q = p₀ ∨
        ((a.val + 1) % (fc1cDualSectors p₀ Q).length = b.val ∧
          q ∈ segment ℝ p₀ ((fc1cDualSectors p₀ Q)[a.val]'a.isLt).2.2) ∨
        ((b.val + 1) % (fc1cDualSectors p₀ Q).length = a.val ∧
          q ∈ segment ℝ p₀ ((fc1cDualSectors p₀ Q)[b.val]'b.isLt).2.2))
    (hGauge : ∀ S ∈ fc1cDualSectors p₀ Q, ∀ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      fc1cDualGauge p₀ Q (α₀ • p₀ + α₁ • S.2.1 + α₂ • S.2.2) = α₁ + α₂) :
    let P_rim := fc1cwRimVerts2D p₀ Q mOf
    let M := P_rim.length
    let rimTri : Fin M → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun r =>
      (p₀, P_rim[r.val]'r.isLt, P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
    3 ≤ M ∧
    (∀ r : Fin M, 0 < det2D ((rimTri r).2.1 - p₀) ((rimTri r).2.2 - p₀)) ∧
    (∀ r : Fin M,
      (∃ S ∈ fc1cDualSectors p₀ Q, triHull2D (rimTri r) ⊆ triHull2D S) ∧
      (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        fc1cDualGauge p₀ Q (α₀ • p₀ + α₁ • (rimTri r).2.1 + α₂ • (rimTri r).2.2) = α₁ + α₂)) ∧
    fc1cDualStarSet p₀ Q = (⋃ r : Fin M, triHull2D (rimTri r)) ∧
    (∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      Disjoint (interior (triHull2D (rimTri r₁))) (interior (triHull2D (rimTri r₂)))) ∧
    (∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      ∀ q ∈ triHull2D (rimTri r₁) ∩ triHull2D (rimTri r₂),
        q = p₀ ∨
        ((r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ p₀ (P_rim[r₂.val]'r₂.isLt)) ∨
        ((r₂.val + 1) % M = r₁.val ∧ q ∈ segment ℝ p₀ (P_rim[r₁.val]'r₁.isLt))) :=
by
  intro P_rim M rimTri
  let _ := @hDisjInt
  
  let predMod : ℕ → ℕ → ℕ := fun N x => (x + N - 1) % N
  have hPredLt : ∀ (N : ℕ), 1 ≤ N → ∀ x : ℕ, predMod N x < N := by
    intro N hN x
    exact Nat.mod_lt _ (by omega)
  have hPredSucc : ∀ (N x : ℕ), 1 ≤ N → x < N → (predMod N x + 1) % N = x := by
    intro N x hN hx
    dsimp only [predMod]
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : 0 + N - 1 = N - 1 := by omega
      have h1 : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : N - 1 + 1 = N := by omega
      rw [h0, h1, h2, Nat.mod_self]
    · have h1 : x + N - 1 = (x - 1) + N := by omega
      have hm : (x - 1) % N = x - 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : x - 1 + 1 = x := by omega
      rw [h1, Nat.add_mod_right, hm, h2, Nat.mod_eq_of_lt hx]
  have hSuccPred : ∀ (N x : ℕ), 1 ≤ N → x < N → predMod N ((x + 1) % N) = x := by
    intro N x hN hx
    dsimp only [predMod]
    by_cases hx1 : x + 1 < N
    · rw [Nat.mod_eq_of_lt hx1]
      have h1 : x + 1 + N - 1 = x + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have h1 : x + 1 = N := by omega
      rw [h1, Nat.mod_self]
      have h2 : 0 + N - 1 = x := by omega
      rw [h2, Nat.mod_eq_of_lt hx]
  have hPredInj : ∀ (N x₁ x₂ : ℕ), 1 ≤ N → x₁ < N → x₂ < N →
      predMod N x₁ = predMod N x₂ → x₁ = x₂ := by
    intro N x₁ x₂ hN hx₁ hx₂ heq
    calc x₁ = (predMod N x₁ + 1) % N := (hPredSucc N x₁ hN hx₁).symm
      _ = (predMod N x₂ + 1) % N := by rw [heq]
      _ = x₂ := hPredSucc N x₂ hN hx₂
  have hPredStep : ∀ (N x : ℕ), 1 ≤ N → x < N →
      (predMod N x + 1) % N = predMod N ((x + 1) % N) := by
    intro N x hN hx
    rw [hPredSucc N x hN hx, hSuccPred N x hN hx]
  have hPredEven : ∀ (n i : ℕ), 1 ≤ n → i < n →
      predMod (2 * n) (2 * i) = 2 * predMod n i + 1 := by
    intro n i hn hi
    dsimp only [predMod]
    by_cases hi0 : i = 0
    · subst hi0
      have h0a : 2 * 0 + 2 * n - 1 = 2 * n - 1 := by omega
      have h0b : 0 + n - 1 = n - 1 := by omega
      have h1 : (2 * n - 1) % (2 * n) = 2 * n - 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h0a, h0b, h1, h2]; omega
    · have h1 : 2 * i + 2 * n - 1 = (2 * i - 1) + 2 * n := by omega
      have h2 : i + n - 1 = (i - 1) + n := by omega
      have hm1 : (2 * i - 1) % (2 * n) = 2 * i - 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (i - 1) % n = i - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.add_mod_right, hm1, h2, Nat.add_mod_right, hm2]
      omega
  have hPredOdd : ∀ (n i : ℕ), 1 ≤ n → i < n →
      predMod (2 * n) (2 * i + 1) = 2 * i := by
    intro n i hn hi
    dsimp only [predMod]
    have h1 : 2 * i + 1 + 2 * n - 1 = 2 * i + 2 * n := by omega
    have hm : (2 * i) % (2 * n) = 2 * i := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.add_mod_right, hm]

  have hOfGetElem? : ∀ {α : Type} {xs : List α} {i : ℕ} {v : α} (hi : i < xs.length),
      xs[i]? = some v → xs[i]'hi = v := by
    intro α xs i v hi h
    rw [List.getElem?_eq_getElem hi] at h
    exact Option.some.inj h
  have hFinRangeMapVal : ∀ n : ℕ, (List.finRange n).map Fin.val = List.range n := by
    intro n
    exact List.ext_getElem (by simp) (fun i h1 h2 => by simp)
  have hFinFlatMapEqRange : ∀ {β : Type} (n : ℕ) (g : Fin n → List β) (G : ℕ → List β),
      (∀ i : Fin n, g i = G i.val) →
      (List.finRange n).flatMap g = (List.range n).flatMap G := by
    intro β n g G hg
    have hcongr : g = fun i : Fin n => G i.val := funext hg
    rw [hcongr, ← List.flatMap_map Fin.val G (List.finRange n), hFinRangeMapVal n]
  have hRangePairFlatMap : ∀ {β : Type} (n : ℕ) (H : ℕ → List β),
      (List.range n).flatMap (fun i => H (2 * i) ++ H (2 * i + 1)) =
        (List.range (2 * n)).flatMap H := by
    intro β n H
    induction n with
    | zero => simp
    | succ m ih =>
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [List.range_succ, List.flatMap_append, ih, h2, List.range_succ, List.range_succ]
      simp [List.flatMap_append, List.append_assoc]

  let offF : ∀ {β : Type}, (ℕ → List β) → ℕ → ℕ :=
    fun F h => ((List.range h).map (fun j => (F j).length)).sum
  have hOffZero : ∀ {β : Type} (F : ℕ → List β), offF F 0 = 0 := fun _ => rfl
  have hOffSucc : ∀ {β : Type} (F : ℕ → List β) (h : ℕ),
      offF F (h + 1) = offF F h + (F h).length := by
    intro β F h
    dsimp only [offF]
    rw [List.range_succ, List.map_append, List.sum_append]
    simp
  have hOffMono : ∀ {β : Type} (F : ℕ → List β) {h₁ h₂ : ℕ},
      h₁ ≤ h₂ → offF F h₁ ≤ offF F h₂ := by
    intro β F h₁ h₂ hle
    induction h₂ with
    | zero =>
      have h0 : h₁ = 0 := by omega
      subst h0; exact le_rfl
    | succ m ih =>
      by_cases hm : h₁ ≤ m
      · exact le_trans (ih hm) (by rw [hOffSucc]; omega)
      · have heq : h₁ = m + 1 := by omega
        subst heq; exact le_rfl
  have hLenRangeFlatMap : ∀ {β : Type} (F : ℕ → List β) (n : ℕ),
      ((List.range n).flatMap F).length = offF F n := by
    intro β F n
    induction n with
    | zero => simp [offF]
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, hOffSucc]
      simp
  have hGetRangeFlatMap? : ∀ {β : Type} (F : ℕ → List β) (n h k : ℕ)
      (hh : h < n) (hk : k < (F h).length),
      ((List.range n).flatMap F)[offF F h + k]? = some ((F h)[k]'hk) := by
    intro β F n h k hh hk
    induction n with
    | zero => omega
    | succ m ih =>
      have happ : (List.range (m + 1)).flatMap F = (List.range m).flatMap F ++ F m := by
        rw [List.range_succ, List.flatMap_append]; simp
      rw [happ]
      have hlenL : ((List.range m).flatMap F).length = offF F m := hLenRangeFlatMap F m
      by_cases hlt : h < m
      · have hbdL : offF F h + k < ((List.range m).flatMap F).length := by
          rw [hlenL]
          have hmono := hOffMono F (show h + 1 ≤ m by omega)
          rw [hOffSucc] at hmono
          omega
        have hbdTot : offF F h + k < ((List.range m).flatMap F ++ F m).length := by
          rw [List.length_append]; omega
        rw [List.getElem?_eq_getElem hbdTot, List.getElem_append_left hbdL,
          ← List.getElem?_eq_getElem hbdL]
        exact ih hlt
      · have heq_hm : h = m := by omega
        subst heq_hm
        have hgeL : ((List.range h).flatMap F).length ≤ offF F h + k := by omega
        have hbdTot : offF F h + k < ((List.range h).flatMap F ++ F h).length := by
          rw [List.length_append, hlenL]; omega
        rw [List.getElem?_eq_getElem hbdTot, List.getElem_append_right hgeL]
        simp only [Option.some.injEq]
        congr 1
        omega
  have hExistsRangeFlatMap : ∀ {β : Type} (F : ℕ → List β) (n r : ℕ),
      r < offF F n → ∃ h k : ℕ, h < n ∧ k < (F h).length ∧ r = offF F h + k := by
    intro β F n r hr
    induction n with
    | zero =>
      rw [hOffZero] at hr; omega
    | succ m ih =>
      rw [hOffSucc] at hr
      by_cases hlt : r < offF F m
      · obtain ⟨h, k, hh, hk, hreq⟩ := ih hlt
        exact ⟨h, k, by omega, hk, hreq⟩
      · exact ⟨m, r - offF F m, by omega, by omega, by omega⟩
  have hUniqRangeFlatMap : ∀ {β : Type} (F : ℕ → List β) {h₁ k₁ h₂ k₂ : ℕ},
      k₁ < (F h₁).length → k₂ < (F h₂).length →
      offF F h₁ + k₁ = offF F h₂ + k₂ → h₁ = h₂ ∧ k₁ = k₂ := by
    intro β F h₁ k₁ h₂ k₂ hk₁ hk₂ heq
    have hnot12 : ¬ (h₁ < h₂) := by
      intro hlt
      have hmono := hOffMono F (show h₁ + 1 ≤ h₂ by omega)
      rw [hOffSucc] at hmono
      omega
    have hnot21 : ¬ (h₂ < h₁) := by
      intro hlt
      have hmono := hOffMono F (show h₂ + 1 ≤ h₁ by omega)
      rw [hOffSucc] at hmono
      omega
    have hh : h₁ = h₂ := by omega
    subst hh
    exact ⟨rfl, by omega⟩

  
  let K := Q.length
  have hK1 : 1 ≤ K := by omega
  have h2K1 : 1 ≤ 2 * K := by omega
  let S_list := fc1cDualSectors p₀ Q
  let mPt : ∀ (i : ℕ), i < K → ℝ × ℝ := fun i hi =>
    (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q[i]'hi)
  let cPt : ∀ (i : ℕ), i < K → ℝ × ℝ := fun i hi =>
    (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[i]'hi) +
      (1 / 3 : ℝ) • (Q[(i + 1) % K]'(Nat.mod_lt _ (by omega)))
  have hmPtCongr : ∀ {i₁ i₂ : ℕ} (h₁ : i₁ < K) (h₂ : i₂ < K),
      i₁ = i₂ → mPt i₁ h₁ = mPt i₂ h₂ := by
    intro i₁ i₂ h₁ h₂ h; subst h; rfl
  have hcPtCongr : ∀ {i₁ i₂ : ℕ} (h₁ : i₁ < K) (h₂ : i₂ < K),
      i₁ = i₂ → cPt i₁ h₁ = cPt i₂ h₂ := by
    intro i₁ i₂ h₁ h₂ h; subst h; rfl

  let secVal : ℕ → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := fun a =>
    if ha : a < 2 * K then
      let i := a / 2
      have hi : i < K := by omega
      if a % 2 = 0 then
        (p₀, mPt i hi, cPt i hi)
      else
        (p₀, cPt i hi, mPt ((i + 1) % K) (Nat.mod_lt _ (by omega)))
    else (p₀, p₀, p₀)
  let secOne : ℕ → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fun a => [secVal a]
  have hOffSecOne : ∀ a : ℕ, offF secOne a = a := by
    intro a
    induction a with
    | zero => rfl
    | succ m ih => rw [hOffSucc, ih]; rfl
  have hSecValEven : ∀ (i : ℕ) (hi : i < K),
      secVal (2 * i) = (p₀, mPt i hi, cPt i hi) := by
    intro i hi
    dsimp only [secVal]
    rw [dif_pos (by omega), if_pos (by omega)]
    rw [hmPtCongr _ hi (by omega), hcPtCongr _ hi (by omega)]
  have hSecValOdd : ∀ (i : ℕ) (hi : i < K),
      secVal (2 * i + 1) = (p₀, cPt i hi, mPt ((i + 1) % K) (Nat.mod_lt _ (by omega))) := by
    intro i hi
    have hdiv : (2 * i + 1) / 2 = i := by omega
    dsimp only [secVal]
    rw [dif_pos (by omega), if_neg (by omega)]
    rw [hcPtCongr _ hi hdiv,
      hmPtCongr _ (Nat.mod_lt (i + 1) (by omega)) (congrArg (fun x => (x + 1) % K) hdiv)]
  have hS_flat : S_list = (List.range (2 * K)).flatMap secOne := by
    dsimp only [S_list, fc1cDualSectors]
    rw [hFinFlatMapEqRange K _ (fun i => secOne (2 * i) ++ secOne (2 * i + 1))]
    · exact hRangePairFlatMap K secOne
    · intro i
      dsimp only [secOne]
      rw [hSecValEven i.val i.isLt, hSecValOdd i.val i.isLt]
      rfl
  have hS_len : S_list.length = 2 * K := by
    rw [hS_flat, hLenRangeFlatMap, hOffSecOne (2 * K)]
  have hS_getVal : ∀ (a : ℕ) (ha : a < 2 * K) (haS : a < S_list.length),
      S_list[a]'haS = secVal a := by
    intro a ha haS
    have hq := hGetRangeFlatMap? secOne (2 * K) a 0 ha (by simp [secOne])
    rw [hOffSecOne a, Nat.add_zero, ← hS_flat] at hq
    exact hOfGetElem? haS hq
  have hS_getEven : ∀ (i : ℕ) (hi : i < K) (h2i : 2 * i < S_list.length),
      S_list[2 * i]'h2i = (p₀, mPt i hi, cPt i hi) := by
    intro i hi h2i
    rw [hS_getVal (2 * i) (by omega) h2i, hSecValEven i hi]
  have hS_getOdd : ∀ (i : ℕ) (hi : i < K) (h2i1 : 2 * i + 1 < S_list.length),
      S_list[2 * i + 1]'h2i1 =
        (p₀, cPt i hi, mPt ((i + 1) % K) (Nat.mod_lt _ (by omega))) := by
    intro i hi h2i1
    rw [hS_getVal (2 * i + 1) (by omega) h2i1, hSecValOdd i hi]
  have hS_fst : ∀ (a : ℕ) (haS : a < S_list.length), (S_list[a]'haS).1 = p₀ := by
    intro a haS
    have ha : a < 2 * K := by omega
    rw [hS_getVal a ha haS]
    dsimp only [secVal]
    rw [dif_pos ha]
    split_ifs <;> rfl
  have hS_adj : ∀ (a : ℕ) (ha : a < 2 * K) (haS : a < S_list.length)
      (ha1S : (a + 1) % (2 * K) < S_list.length),
      (S_list[a]'haS).2.2 = (S_list[(a + 1) % (2 * K)]'ha1S).2.1 := by
    intro a ha haS ha1S
    let i := a / 2
    have hi : i < K := by omega
    by_cases hpar : a % 2 = 0
    · have ha_eq : a = 2 * i := by omega
      have hmod : (a + 1) % (2 * K) = 2 * i + 1 := by
        rw [ha_eq, Nat.mod_eq_of_lt (by omega)]
      have hL : S_list[a]'haS = S_list[2 * i]'(by omega) := by congr 1
      have hR : S_list[(a + 1) % (2 * K)]'ha1S = S_list[2 * i + 1]'(by omega) := by congr 1
      rw [hL, hR, hS_getEven i hi, hS_getOdd i hi]
    · have ha_eq : a = 2 * i + 1 := by omega
      have hL : S_list[a]'haS = S_list[2 * i + 1]'(by omega) := by congr 1
      rw [hL, hS_getOdd i hi]
      by_cases hi1 : i + 1 < K
      · have hmod2 : (a + 1) % (2 * K) = 2 * (i + 1) := by
          have hsum : a + 1 = 2 * (i + 1) := by omega
          rw [hsum, Nat.mod_eq_of_lt (by omega)]
        have hR : S_list[(a + 1) % (2 * K)]'ha1S = S_list[2 * (i + 1)]'(by omega) := by congr 1
        rw [hR, hS_getEven (i + 1) hi1]
        exact hmPtCongr _ _ (Nat.mod_eq_of_lt hi1)
      · have hi_eq : i + 1 = K := by omega
        have hmod2 : (a + 1) % (2 * K) = 2 * 0 := by
          have hsum : a + 1 = 2 * K := by omega
          rw [hsum, Nat.mod_self]
        have hR : S_list[(a + 1) % (2 * K)]'ha1S = S_list[2 * 0]'(by omega) := by congr 1
        rw [hR, hS_getEven 0 (by omega)]
        exact hmPtCongr _ _ (by rw [hi_eq, Nat.mod_self])

  let aIdx : ℕ → ℕ := fun h => predMod (2 * K) h
  have haIdx_lt : ∀ h : ℕ, aIdx h < 2 * K := fun h => hPredLt (2 * K) h2K1 h
  have haIdx_S : ∀ h : ℕ, aIdx h < S_list.length := by
    intro h; rw [hS_len]; exact haIdx_lt h
  let mHalf : ℕ → ℕ := fun h => if hh : h / 2 < K then mOf ⟨h / 2, hh⟩ else 0
  have hmHalf_pos : ∀ {h : ℕ}, h < 2 * K → 1 ≤ mHalf h := by
    intro h hh
    dsimp only [mHalf]
    rw [dif_pos (by omega)]
    exact hmPos ⟨h / 2, by omega⟩
  let rimBlk : ℕ → List (ℝ × ℝ) := fun h =>
    (List.finRange (mHalf h)).map (fun k =>
      let α : ℝ := (k.val : ℝ) / (mHalf h : ℝ)
      (1 - α) • (S_list[aIdx h]'(haIdx_S h)).2.1 + α • (S_list[aIdx h]'(haIdx_S h)).2.2)
  have hRimBlkLen : ∀ h : ℕ, (rimBlk h).length = mHalf h := by
    intro h; simp [rimBlk]
  have hFinRangeLerpEq : ∀ (m₁ m₂ : ℕ) (U₁ U₂ V₁ V₂ : ℝ × ℝ),
      m₁ = m₂ → U₁ = V₁ → U₂ = V₂ →
      (List.finRange m₁).map (fun k =>
        let α : ℝ := (k.val : ℝ) / (m₁ : ℝ)
        (1 - α) • U₁ + α • U₂) =
      (List.finRange m₂).map (fun r =>
        let α : ℝ := (r.val : ℝ) / (m₂ : ℝ)
        (1 - α) • V₁ + α • V₂) := by
    intro m₁ m₂ U₁ U₂ V₁ V₂ hm hU₁ hU₂
    subst hm hU₁ hU₂; rfl
  have hPrim_flat : P_rim = (List.range (2 * K)).flatMap rimBlk := by
    dsimp only [P_rim, fc1cwRimVerts2D]
    rw [hFinFlatMapEqRange K _ (fun h => rimBlk (2 * h) ++ rimBlk (2 * h + 1))]
    · exact hRangePairFlatMap K rimBlk
    · intro i
      have hm0 : mHalf (2 * i.val) = mOf i := by
        dsimp only [mHalf]
        rw [dif_pos (by omega)]
        exact congrArg mOf (Fin.ext (by dsimp; omega))
      have hm1 : mHalf (2 * i.val + 1) = mOf i := by
        dsimp only [mHalf]
        rw [dif_pos (by omega)]
        exact congrArg mOf (Fin.ext (by dsimp; omega))
      let prev := predMod K i.val
      have hprev : prev < K := hPredLt K hK1 i.val
      have hprev_succ : (prev + 1) % K = i.val := hPredSucc K i.val hK1 i.isLt
      have ha0_eq : aIdx (2 * i.val) = 2 * prev + 1 := hPredEven K i.val hK1 i.isLt
      have hS0_eq : S_list[aIdx (2 * i.val)]'(haIdx_S (2 * i.val)) =
          (p₀, cPt prev hprev, mPt ((prev + 1) % K) (Nat.mod_lt _ (by omega))) := by
        have hidx : S_list[aIdx (2 * i.val)]'(haIdx_S (2 * i.val)) =
            S_list[2 * prev + 1]'(by omega) := by congr 1
        rw [hidx, hS_getOdd prev hprev]
      have ha1_eq : aIdx (2 * i.val + 1) = 2 * i.val := hPredOdd K i.val hK1 i.isLt
      have hS1_eq : S_list[aIdx (2 * i.val + 1)]'(haIdx_S (2 * i.val + 1)) =
          (p₀, mPt i.val i.isLt, cPt i.val i.isLt) := by
        have hidx : S_list[aIdx (2 * i.val + 1)]'(haIdx_S (2 * i.val + 1)) =
            S_list[2 * i.val]'(by omega) := by congr 1
        rw [hidx, hS_getEven i.val i.isLt]
      have hblk0 : rimBlk (2 * i.val) =
          (List.finRange (mOf i)).map (fun r =>
            let α : ℝ := (r.val : ℝ) / (mOf i : ℝ)
            (1 - α) • ((1 / 3 : ℝ) • p₀ +
                (1 / 3 : ℝ) • (Q[(i.val + K - 1) % K]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) +
                (1 / 3 : ℝ) • (Q[i.val]'i.isLt)) +
              α • ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q[i.val]'i.isLt))) := by
        apply hFinRangeLerpEq (mHalf (2 * i.val)) (mOf i) _ _ _ _ hm0
        · rw [hS0_eq]
          dsimp only [cPt, prev, predMod]
          congr 2
          congr 1
        · rw [hS0_eq]
          exact hmPtCongr _ i.isLt hprev_succ
      have hblk1 : rimBlk (2 * i.val + 1) =
          (List.finRange (mOf i)).map (fun r =>
            let α : ℝ := (r.val : ℝ) / (mOf i : ℝ)
            (1 - α) • ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • (Q[i.val]'i.isLt)) +
              α • ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • (Q[i.val]'i.isLt) +
                (1 / 3 : ℝ) • (Q[(i.val + 1) % K]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) := by
        apply hFinRangeLerpEq (mHalf (2 * i.val + 1)) (mOf i) _ _ _ _ hm1
        · rw [hS1_eq]
        · rw [hS1_eq]
      rw [hblk0.symm, hblk1.symm]

  let off := offF rimBlk
  have hOffZero' : off 0 = 0 := rfl
  have hOffStep : ∀ h : ℕ, off (h + 1) = off h + mHalf h := by
    intro h; dsimp only [off]; rw [hOffSucc, hRimBlkLen]
  have hOffMono' : ∀ {h₁ h₂ : ℕ}, h₁ ≤ h₂ → off h₁ ≤ off h₂ :=
    fun hle => hOffMono rimBlk hle
  have hM_eq : M = off (2 * K) := by
    change P_rim.length = off (2 * K)
    rw [hPrim_flat, hLenRangeFlatMap]
  have hM3 : 3 ≤ M := by
    have h0 : 1 ≤ mHalf 0 := hmHalf_pos (by omega)
    have h1 : 1 ≤ mHalf 1 := hmHalf_pos (by omega)
    have h2 : 1 ≤ mHalf 2 := hmHalf_pos (by omega)
    have hoff3 : 3 ≤ off 3 := by
      calc 3 ≤ mHalf 0 + mHalf 1 + mHalf 2 := by omega
        _ = ((off 0 + mHalf 0) + mHalf 1) + mHalf 2 := by rw [hOffZero']; omega
        _ = off 3 := by rw [← hOffStep 0, ← hOffStep 1, ← hOffStep 2]
    have hmono : off 3 ≤ off (2 * K) := hOffMono' (by omega)
    omega

  have hPrimGet : ∀ (h k : ℕ) (hh : h < 2 * K) (hk : k < mHalf h) (hr : off h + k < M),
      P_rim[off h + k]'hr =
        (1 - (k : ℝ) / (mHalf h : ℝ)) • (S_list[aIdx h]'(haIdx_S h)).2.1 +
        ((k : ℝ) / (mHalf h : ℝ)) • (S_list[aIdx h]'(haIdx_S h)).2.2 := by
    intro h k hh hk hr
    have hk_len : k < (rimBlk h).length := by rw [hRimBlkLen]; exact hk
    have hq := hGetRangeFlatMap? rimBlk (2 * K) h k hh hk_len
    rw [← hPrim_flat] at hq
    rw [hOfGetElem? hr hq]
    simp [rimBlk]

  have hRimTriPts : ∀ (h k : ℕ) (hh : h < 2 * K) (hk : k < mHalf h) (r : Fin M),
      r.val = off h + k →
      let S := S_list[aIdx h]'(haIdx_S h)
      let s₀ : ℝ := (k : ℝ) / (mHalf h : ℝ)
      let s₁ : ℝ := ((k + 1 : ℕ) : ℝ) / (mHalf h : ℝ)
      (rimTri r).2.1 = (1 - s₀) • S.2.1 + s₀ • S.2.2 ∧
      (rimTri r).2.2 = (1 - s₁) • S.2.1 + s₁ • S.2.2 := by
    intro h k hh hk r hr_eq S s₀ s₁
    have hm1 : 1 ≤ mHalf h := hmHalf_pos hh
    have hm_ne0 : (mHalf h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbd0 : off h + k < M := hr_eq ▸ r.isLt
    have hP0 : (rimTri r).2.1 = (1 - s₀) • S.2.1 + s₀ • S.2.2 := by
      dsimp only [rimTri, s₀, S]
      have hidx : P_rim[r.val]'r.isLt = P_rim[off h + k]'hbd0 := by congr 1
      rw [hidx, hPrimGet h k hh hk hbd0]
    refine ⟨hP0, ?_⟩
    dsimp only [rimTri]
    by_cases hk1 : k + 1 < mHalf h
    · have hbd1 : off h + (k + 1) < M := by
        rw [hM_eq]
        have hmono := hOffMono' (show h + 1 ≤ 2 * K by omega)
        rw [hOffStep] at hmono
        omega
      have hmod : (r.val + 1) % M = off h + (k + 1) := by
        have hsum : r.val + 1 = off h + (k + 1) := by omega
        rw [hsum, Nat.mod_eq_of_lt hbd1]
      have hidx : P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
          P_rim[off h + (k + 1)]'hbd1 := by congr 1
      rw [hidx, hPrimGet h (k + 1) hh hk1 hbd1]
    · have hk_eq : k + 1 = mHalf h := by omega
      have hs₁_one : s₁ = 1 := by
        dsimp only [s₁]; rw [hk_eq, div_self hm_ne0]
      let h' := (h + 1) % (2 * K)
      have hh' : h' < 2 * K := Nat.mod_lt _ (by omega)
      have hm'_pos : 0 < mHalf h' := by have := hmHalf_pos hh'; omega
      have hbd_h' : off h' + 0 < M := by
        rw [hM_eq]
        have hmono := hOffMono' (show h' + 1 ≤ 2 * K by omega)
        rw [hOffStep] at hmono
        omega
      have hmod : (r.val + 1) % M = off h' + 0 := by
        have hsum : r.val + 1 = off (h + 1) := by
          have hs := hOffStep h; omega
        rw [hsum]
        by_cases hh1 : h + 1 < 2 * K
        · have hh'_eq : h' = h + 1 := Nat.mod_eq_of_lt hh1
          rw [← hh'_eq, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        · have hh1_eq : h + 1 = 2 * K := by omega
          have hh'_eq : h' = 0 := by dsimp only [h']; rw [hh1_eq, Nat.mod_self]
          rw [hh1_eq, ← hM_eq, Nat.mod_self, hh'_eq]
          rfl
      have hidx : P_rim[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) =
          P_rim[off h' + 0]'hbd_h' := by congr 1
      rw [hidx, hPrimGet h' 0 hh' hm'_pos hbd_h']
      simp only [Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul, add_zero,
        hs₁_one, sub_self, zero_add]
      have ha_step : aIdx h' = (aIdx h + 1) % (2 * K) := (hPredStep (2 * K) h h2K1 hh).symm
      have hS_next : S_list[aIdx h']'(haIdx_S h') =
          S_list[(aIdx h + 1) % (2 * K)]'(by rw [hS_len]; exact Nat.mod_lt _ (by omega)) := by
        congr 1
      rw [hS_next, ← hS_adj (aIdx h) (haIdx_lt h) (haIdx_S h)]

  
  have hBaryUniq2D : ∀ {A B C : ℝ × ℝ}, det2D (B - A) (C - A) ≠ 0 →
      ∀ {α₀ α₁ α₂ β₀ β₁ β₂ : ℝ}, α₀ + α₁ + α₂ = 1 → β₀ + β₁ + β₂ = 1 →
      α₀ • A + α₁ • B + α₂ • C = β₀ • A + β₁ • B + β₂ • C →
      α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
    intro A B C hD α₀ α₁ α₂ β₀ β₁ β₂ hα hβ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    dsimp [det2D] at hD
    have hc1 : (α₁ - β₁) * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = 0 := by
      linear_combination (C.2 - A.2) * h1 - (C.1 - A.1) * h2 -
        ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) * hα +
        ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) * hβ
    have hc2 : (α₂ - β₂) * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = 0 := by
      linear_combination -(B.2 - A.2) * h1 + (B.1 - A.1) * h2 +
        ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * hα -
        ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * hβ
    have hα₁ : α₁ = β₁ := sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right hD)
    have hα₂ : α₂ = β₂ := sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_right hD)
    exact ⟨by linarith, hα₁, hα₂⟩

  have hTriHullBary : ∀ (A B C q : ℝ × ℝ),
      q ∈ triHull2D (A, B, C) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          q = α₀ • A + α₁ • B + α₂ • C := by
    intro A B C q
    constructor
    · intro hq
      let BSet : Set (ℝ × ℝ) := {p | ∃ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ p = α₀ • A + α₁ • B + α₂ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ BSet := by
        rintro p (hp | hp | hp) <;> rw [hp]
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ BSet := by
        rintro p₁ ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
               p₂ ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, rfl⟩ a c ha hc hac
        refine ⟨a * α₀ + c * β₀, a * α₁ + c * β₁, a * α₂ + c * β₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
      have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        subst h0 h1 h2; simpa using hA
      · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let w : ℝ × ℝ := (α₁ / (α₁ + α₂)) • B + (α₂ / (α₁ + α₂)) • C
        have hw : w ∈ triHull2D (A, B, C) :=
          (convex_convexHull ℝ _) hB hC (div_nonneg hα₁ h12_pos.le)
            (div_nonneg hα₂ h12_pos.le) (by field_simp)
        have hcomb : α₀ • A + (α₁ + α₂) • w ∈ triHull2D (A, B, C) :=
          (convex_convexHull ℝ _) hA hw hα₀ h12_pos.le (by linarith)
        have heq : α₀ • A + α₁ • B + α₂ • C = α₀ • A + (α₁ + α₂) • w := by
          dsimp [w]; ext <;> simp <;> field_simp <;> ring
        rwa [heq]

  have hSegIff : ∀ (A B q : ℝ × ℝ),
      q ∈ segment ℝ A B ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ q = (1 - s) • A + s • B := by
    intro A B q
    constructor
    · rintro ⟨a, c, ha, hc, hac, rfl⟩
      refine ⟨c, hc, by linarith, ?_⟩
      have ha_eq : a = 1 - c := by linarith
      subst ha_eq; rfl
    · rintro ⟨s, hs0, hs1, rfl⟩
      exact ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩

  
  have hRimDecomp : ∀ r : Fin M, ∃ h k : ℕ, h < 2 * K ∧ k < mHalf h ∧ r.val = off h + k := by
    intro r
    have hr : r.val < off (2 * K) := hM_eq ▸ r.isLt
    obtain ⟨h, k, hh, hk, heq⟩ := hExistsRangeFlatMap rimBlk (2 * K) r.val hr
    rw [hRimBlkLen] at hk
    exact ⟨h, k, hh, hk, heq⟩

  have hSecHullEq : ∀ (a : ℕ) (haS : a < S_list.length),
      let S := S_list[a]'haS
      triHull2D S = triHull2D (p₀, S.2.1, S.2.2) := by
    intro a haS S
    show convexHull ℝ ({S.1, S.2.1, S.2.2} : Set (ℝ × ℝ)) =
      convexHull ℝ ({p₀, S.2.1, S.2.2} : Set (ℝ × ℝ))
    rw [hS_fst a haS]

  have hSubSecAt : ∀ (h k : ℕ) (hh : h < 2 * K) (hk : k < mHalf h) (r : Fin M),
      r.val = off h + k →
      triHull2D (rimTri r) ⊆ triHull2D (S_list[aIdx h]'(haIdx_S h)) := by
    intro h k hh hk r hr_eq
    let S := S_list[aIdx h]'(haIdx_S h)
    let s₀ : ℝ := (k : ℝ) / (mHalf h : ℝ)
    let s₁ : ℝ := ((k + 1 : ℕ) : ℝ) / (mHalf h : ℝ)
    have hm_pos : (0 : ℝ) < (mHalf h : ℝ) := Nat.cast_pos.mpr (by have := hmHalf_pos hh; omega)
    have hk_le : (k : ℝ) ≤ (mHalf h : ℝ) := Nat.cast_le.mpr (le_of_lt hk)
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (mHalf h : ℝ) := Nat.cast_le.mpr hk
    have hs₀_0 : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg k) hm_pos.le
    have hs₀_1 : s₀ ≤ 1 := (div_le_one hm_pos).mpr hk_le
    have hs₁_0 : 0 ≤ s₁ := div_nonneg (Nat.cast_nonneg _) hm_pos.le
    have hs₁_1 : s₁ ≤ 1 := (div_le_one hm_pos).mpr hk1_le
    obtain ⟨hP1, hP2⟩ := hRimTriPts h k hh hk r hr_eq
    rw [hSecHullEq (aIdx h) (haIdx_S h)]
    show convexHull ℝ ({(rimTri r).1, (rimTri r).2.1, (rimTri r).2.2} : Set (ℝ × ℝ)) ⊆
      triHull2D (p₀, S.2.1, S.2.2)
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x (hx | hx | hx) <;> rw [hx]
    · exact (hTriHullBary p₀ S.2.1 S.2.2 p₀).mpr
        ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · rw [hP1]
      exact (hTriHullBary p₀ S.2.1 S.2.2 _).mpr
        ⟨0, 1 - s₀, s₀, le_rfl, by linarith, hs₀_0, by ring, by dsimp only [S, s₀]; simp⟩
    · rw [hP2]
      exact (hTriHullBary p₀ S.2.1 S.2.2 _).mpr
        ⟨0, 1 - s₁, s₁, le_rfl, by linarith, hs₁_0, by ring, by dsimp only [S, s₁]; simp⟩

  have hDet_rim : ∀ r : Fin M, 0 < det2D ((rimTri r).2.1 - p₀) ((rimTri r).2.2 - p₀) := by
    intro r
    obtain ⟨h, k, hh, hk, hr_eq⟩ := hRimDecomp r
    let S := S_list[aIdx h]'(haIdx_S h)
    have hS_mem : S ∈ S_list := List.getElem_mem _
    have hΔS : 0 < det2D (S.2.1 - p₀) (S.2.2 - p₀) := hDet S hS_mem
    obtain ⟨hP1, hP2⟩ := hRimTriPts h k hh hk r hr_eq
    let s₀ : ℝ := (k : ℝ) / (mHalf h : ℝ)
    let s₁ : ℝ := ((k + 1 : ℕ) : ℝ) / (mHalf h : ℝ)
    have hm_pos : (0 : ℝ) < (mHalf h : ℝ) := Nat.cast_pos.mpr (by have := hmHalf_pos hh; omega)
    have hm_ne0 : (mHalf h : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hdiff_eq : s₁ - s₀ = 1 / (mHalf h : ℝ) := by
      dsimp only [s₀, s₁]; push_cast; field_simp; ring
    have hdiff_pos : 0 < s₁ - s₀ := by
      rw [hdiff_eq]; exact div_pos one_pos hm_pos
    have hdet_eq : det2D (((1 - s₀) • S.2.1 + s₀ • S.2.2) - p₀)
        (((1 - s₁) • S.2.1 + s₁ • S.2.2) - p₀) =
        (s₁ - s₀) * det2D (S.2.1 - p₀) (S.2.2 - p₀) := by
      dsimp [det2D]; ring
    rw [hP1, hP2]
    change 0 < det2D (((1 - s₀) • S.2.1 + s₀ • S.2.2) - p₀) (((1 - s₁) • S.2.1 + s₁ • S.2.2) - p₀)
    rw [hdet_eq]
    exact mul_pos hdiff_pos hΔS

  have hSecGauge_rim : ∀ r : Fin M,
      (∃ S ∈ fc1cDualSectors p₀ Q, triHull2D (rimTri r) ⊆ triHull2D S) ∧
      (∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        fc1cDualGauge p₀ Q (α₀ • p₀ + α₁ • (rimTri r).2.1 + α₂ • (rimTri r).2.2) = α₁ + α₂) := by
    intro r
    obtain ⟨h, k, hh, hk, hr_eq⟩ := hRimDecomp r
    let S := S_list[aIdx h]'(haIdx_S h)
    have hS_mem : S ∈ fc1cDualSectors p₀ Q := List.getElem_mem _
    refine ⟨⟨S, hS_mem, hSubSecAt h k hh hk r hr_eq⟩, ?_⟩
    intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hαs
    obtain ⟨hP1, hP2⟩ := hRimTriPts h k hh hk r hr_eq
    let s₀ : ℝ := (k : ℝ) / (mHalf h : ℝ)
    let s₁ : ℝ := ((k + 1 : ℕ) : ℝ) / (mHalf h : ℝ)
    have hm_pos : (0 : ℝ) < (mHalf h : ℝ) := Nat.cast_pos.mpr (by have := hmHalf_pos hh; omega)
    have hs₀_0 : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg k) hm_pos.le
    have hs₀_1 : s₀ ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr (le_of_lt hk))
    have hs₁_0 : 0 ≤ s₁ := div_nonneg (Nat.cast_nonneg _) hm_pos.le
    have hs₁_1 : s₁ ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk)
    let β₁ : ℝ := α₁ * (1 - s₀) + α₂ * (1 - s₁)
    let β₂ : ℝ := α₁ * s₀ + α₂ * s₁
    have hpt : α₀ • p₀ + α₁ • (rimTri r).2.1 + α₂ • (rimTri r).2.2 =
        α₀ • p₀ + β₁ • S.2.1 + β₂ • S.2.2 := by
      rw [hP1, hP2]
      change α₀ • p₀ + α₁ • ((1 - s₀) • S.2.1 + s₀ • S.2.2) +
          α₂ • ((1 - s₁) • S.2.1 + s₁ • S.2.2) =
        α₀ • p₀ + β₁ • S.2.1 + β₂ • S.2.2
      dsimp only [β₁, β₂]
      ext <;> simp <;> ring
    rw [hpt, hGauge S hS_mem α₀ β₁ β₂ hα₀ (by nlinarith) (by nlinarith)
      (by dsimp only [β₁, β₂]; linarith)]
    dsimp only [β₁, β₂]
    ring

  
  have hUnion_rim : fc1cDualStarSet p₀ Q = (⋃ r : Fin M, triHull2D (rimTri r)) := by
    apply Set.Subset.antisymm
    · intro q hq
      simp only [fc1cDualStarSet, Set.mem_iUnion, exists_prop] at hq
      obtain ⟨S₀, hS₀_mem, hqS₀⟩ := hq
      obtain ⟨a, ha_lt, rfl⟩ := List.mem_iff_getElem.mp hS₀_mem
      have ha2K : a < 2 * K := by
        change a < S_list.length at ha_lt
        omega
      let h := (a + 1) % (2 * K)
      have hh : h < 2 * K := Nat.mod_lt _ (by omega)
      have ha_eq : aIdx h = a := hSuccPred (2 * K) a h2K1 ha2K
      let S := S_list[aIdx h]'(haIdx_S h)
      have hS_eq : S_list[a]'ha_lt = S := by dsimp only [S]; congr 1; exact ha_eq.symm
      rw [hS_eq, hSecHullEq (aIdx h) (haIdx_S h)] at hqS₀
      obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, hq_eq⟩ := (hTriHullBary p₀ S.2.1 S.2.2 q).mp hqS₀
      let m := mHalf h
      have hm1 : 1 ≤ m := hmHalf_pos hh
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_ne0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      rw [Set.mem_iUnion]
      by_cases hβ12 : β₁ + β₂ = 0
      · have hβ₁0 : β₁ = 0 := by linarith
        have hβ₂0 : β₂ = 0 := by linarith
        have hβ₀1 : β₀ = 1 := by linarith
        have hr0_lt : off h + 0 < M := by
          rw [hM_eq]
          have hmono := hOffMono' (show h + 1 ≤ 2 * K by omega)
          rw [hOffStep] at hmono; omega
        let r₀ : Fin M := ⟨off h + 0, hr0_lt⟩
        refine ⟨r₀, (hTriHullBary p₀ (rimTri r₀).2.1 (rimTri r₀).2.2 q).mpr ?_⟩
        refine ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
        rw [hq_eq, hβ₀1, hβ₁0, hβ₂0]; simp
      · have hβ12_pos : 0 < β₁ + β₂ := lt_of_le_of_ne (by linarith) (Ne.symm hβ12)
        have hβ12_ne : β₁ + β₂ ≠ 0 := ne_of_gt hβ12_pos
        let σ : ℝ := β₂ / (β₁ + β₂)
        have hσ0 : 0 ≤ σ := div_nonneg hβ₂ hβ12_pos.le
        have hσ1 : σ ≤ 1 := (div_le_one hβ12_pos).mpr (by linarith)
        let u : ℝ := (m : ℝ) * σ
        have hu0 : 0 ≤ u := mul_nonneg hm_pos.le hσ0
        have hu_le_m : u ≤ (m : ℝ) := by
          calc u = (m : ℝ) * σ := rfl
            _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hσ1 hm_pos.le
            _ = (m : ℝ) := mul_one _
        let k : ℕ := min (m - 1) (Int.floor u).toNat
        have hk : k < m := by omega
        have hr_lt : off h + k < M := by
          rw [hM_eq]
          have hmono := hOffMono' (show h + 1 ≤ 2 * K by omega)
          rw [hOffStep] at hmono; omega
        let r : Fin M := ⟨off h + k, hr_lt⟩
        let lam : ℝ := u - (k : ℝ)
        have hfl_nonneg : 0 ≤ Int.floor u := Int.floor_nonneg.mpr hu0
        have htoNat_int : ((Int.floor u).toNat : ℤ) = Int.floor u :=
          Int.toNat_of_nonneg hfl_nonneg
        have hlam_Icc : 0 ≤ lam ∧ lam ≤ 1 := by
          by_cases hclamp : (Int.floor u).toNat ≤ m - 1
          · have hk_eq : k = (Int.floor u).toNat := Nat.min_eq_right hclamp
            have hk_int : (k : ℤ) = Int.floor u := by rw [hk_eq, htoNat_int]
            have hk_real : (k : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hk_int
            dsimp only [lam]
            rw [hk_real]
            exact ⟨by linarith [Int.floor_le u], by linarith [Int.lt_floor_add_one u]⟩
          · have hk_eq : k = m - 1 := Nat.min_eq_left (by omega)
            have hm_le_nat : m ≤ (Int.floor u).toNat := by omega
            have hm_le_fl : (m : ℤ) ≤ Int.floor u := by
              rw [← htoNat_int]; exact_mod_cast hm_le_nat
            have hm_le_fl_r : (m : ℝ) ≤ (Int.floor u : ℝ) := by exact_mod_cast hm_le_fl
            have hu_eq_m : u = (m : ℝ) := le_antisymm hu_le_m (le_trans hm_le_fl_r (Int.floor_le u))
            have hk_add : k + 1 = m := by omega
            have hk_add_r : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hk_add
            have hlam1 : lam = 1 := by dsimp only [lam]; linarith
            rw [hlam1]; exact ⟨by norm_num, by norm_num⟩
        let α₀ : ℝ := β₀
        let α₁ : ℝ := (β₁ + β₂) * (1 - lam)
        let α₂ : ℝ := (β₁ + β₂) * lam
        obtain ⟨hP1, hP2⟩ := hRimTriPts h k hh hk r rfl
        let s₀ : ℝ := (k : ℝ) / (m : ℝ)
        let s₁ : ℝ := ((k + 1 : ℕ) : ℝ) / (m : ℝ)
        have hlin2 : α₁ * s₀ + α₂ * s₁ = β₂ := by
          dsimp only [α₁, α₂, s₀, s₁, lam, u, σ]
          push_cast
          field_simp
          ring
        have hlin1 : α₁ * (1 - s₀) + α₂ * (1 - s₁) = β₁ := by
          have hsum12 : (α₁ * (1 - s₀) + α₂ * (1 - s₁)) + (α₁ * s₀ + α₂ * s₁) = β₁ + β₂ := by
            dsimp only [α₁, α₂]; ring
          linarith
        refine ⟨r, (hTriHullBary p₀ (rimTri r).2.1 (rimTri r).2.2 q).mpr ?_⟩
        refine ⟨α₀, α₁, α₂, hβ₀, mul_nonneg hβ12_pos.le (by linarith [hlam_Icc.2]),
          mul_nonneg hβ12_pos.le hlam_Icc.1, by dsimp only [α₀, α₁, α₂]; linarith, ?_⟩
        rw [hq_eq, hP1, hP2]
        change β₀ • p₀ + β₁ • S.2.1 + β₂ • S.2.2 =
          α₀ • p₀ + α₁ • ((1 - s₀) • S.2.1 + s₀ • S.2.2) +
            α₂ • ((1 - s₁) • S.2.1 + s₁ • S.2.2)
        rw [← hlin1, ← hlin2]
        dsimp only [α₀]
        ext <;> simp <;> ring
    · intro q hq
      rw [Set.mem_iUnion] at hq
      obtain ⟨r, hqr⟩ := hq
      obtain ⟨S, hS_mem, hSub⟩ := (hSecGauge_rim r).1
      simp only [fc1cDualStarSet, Set.mem_iUnion, exists_prop]
      exact ⟨S, hS_mem, hSub hqr⟩

  
  have hSameBlock : ∀ (h k₁ k₂ : ℕ) (hh : h < 2 * K) (hk12 : k₁ < k₂) (hk₂ : k₂ < mHalf h)
      (r₁ r₂ : Fin M) (q : ℝ × ℝ),
      r₁.val = off h + k₁ →
      r₂.val = off h + k₂ →
      q ≠ p₀ →
      q ∈ triHull2D (rimTri r₁) →
      q ∈ triHull2D (rimTri r₂) →
      (r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ p₀ (P_rim[r₂.val]'r₂.isLt) := by
    intro h k₁ k₂ hh hk12 hk₂ r₁ r₂ q hr₁_eq hr₂_eq hq_ne hq₁ hq₂
    have hk₁ : k₁ < mHalf h := Nat.lt_trans hk12 hk₂
    let m := mHalf h
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := hmHalf_pos hh; omega)
    have hm_ne0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    let S := S_list[aIdx h]'(haIdx_S h)
    have hΔS : det2D (S.2.1 - p₀) (S.2.2 - p₀) ≠ 0 :=
      ne_of_gt (hDet S (List.getElem_mem _))
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, hq_α⟩ :=
      (hTriHullBary p₀ (rimTri r₁).2.1 (rimTri r₁).2.2 q).mp hq₁
    obtain ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγs, hq_γ⟩ :=
      (hTriHullBary p₀ (rimTri r₂).2.1 (rimTri r₂).2.2 q).mp hq₂
    have hα12_pos : 0 < α₁ + α₂ := by
      by_contra hle
      have h1 : α₁ = 0 := by linarith
      have h2 : α₂ = 0 := by linarith
      have h0 : α₀ = 1 := by linarith
      apply hq_ne
      rw [hq_α, h0, h1, h2]; simp
    obtain ⟨hP1_1, hP1_2⟩ := hRimTriPts h k₁ hh hk₁ r₁ hr₁_eq
    obtain ⟨hP2_1, hP2_2⟩ := hRimTriPts h k₂ hh hk₂ r₂ hr₂_eq
    let s₀ : ℝ := (k₁ : ℝ) / (m : ℝ)
    let s₁ : ℝ := ((k₁ + 1 : ℕ) : ℝ) / (m : ℝ)
    let t₀ : ℝ := (k₂ : ℝ) / (m : ℝ)
    let t₁ : ℝ := ((k₂ + 1 : ℕ) : ℝ) / (m : ℝ)
    have hEqS :
        α₀ • p₀ + (α₁ * (1 - s₀) + α₂ * (1 - s₁)) • S.2.1 + (α₁ * s₀ + α₂ * s₁) • S.2.2 =
        γ₀ • p₀ + (γ₁ * (1 - t₀) + γ₂ * (1 - t₁)) • S.2.1 + (γ₁ * t₀ + γ₂ * t₁) • S.2.2 := by
      calc α₀ • p₀ + (α₁ * (1 - s₀) + α₂ * (1 - s₁)) • S.2.1 + (α₁ * s₀ + α₂ * s₁) • S.2.2
          = α₀ • p₀ + α₁ • ((1 - s₀) • S.2.1 + s₀ • S.2.2) +
              α₂ • ((1 - s₁) • S.2.1 + s₁ • S.2.2) := by ext <;> simp <;> ring
        _ = q := by rw [← hP1_1, ← hP1_2, ← hq_α]
        _ = γ₀ • p₀ + γ₁ • ((1 - t₀) • S.2.1 + t₀ • S.2.2) +
              γ₂ • ((1 - t₁) • S.2.1 + t₁ • S.2.2) := by rw [hq_γ, hP2_1, hP2_2]
        _ = γ₀ • p₀ + (γ₁ * (1 - t₀) + γ₂ * (1 - t₁)) • S.2.1 + (γ₁ * t₀ + γ₂ * t₁) • S.2.2 := by
            ext <;> simp <;> ring
    obtain ⟨h0_eq, _, h2_eq⟩ := hBaryUniq2D hΔS (by linarith) (by linarith) hEqS
    have hsum_eq : γ₁ + γ₂ = α₁ + α₂ := by linarith
    have hmul_m : (α₁ + α₂) * (k₁ : ℝ) + α₂ = (γ₁ + γ₂) * (k₂ : ℝ) + γ₂ := by
      have hm2 := congrArg (fun x => (m : ℝ) * x) h2_eq
      dsimp only [s₀, s₁, t₀, t₁] at hm2
      push_cast at hm2
      have hl : (m : ℝ) * (α₁ * ((k₁ : ℝ) / (m : ℝ)) + α₂ * (((k₁ : ℝ) + 1) / (m : ℝ))) =
          (α₁ + α₂) * (k₁ : ℝ) + α₂ := by field_simp; ring
      have hr : (m : ℝ) * (γ₁ * ((k₂ : ℝ) / (m : ℝ)) + γ₂ * (((k₂ : ℝ) + 1) / (m : ℝ))) =
          (γ₁ + γ₂) * (k₂ : ℝ) + γ₂ := by field_simp; ring
      linarith
    have hBedrock : (α₁ + α₂) * ((k₂ : ℝ) - (k₁ : ℝ)) = α₂ - γ₂ := by
      rw [hsum_eq] at hmul_m
      linarith
    have hk_succ : k₂ = k₁ + 1 := by
      by_contra hne_succ
      have hk_ge2 : k₁ + 2 ≤ k₂ := by omega
      have hk_ge2_r : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) := by exact_mod_cast hk_ge2
      nlinarith
    have hk_diff1 : (k₂ : ℝ) - (k₁ : ℝ) = 1 := by
      have hk_r : (k₂ : ℝ) = (k₁ : ℝ) + 1 := by exact_mod_cast hk_succ
      linarith
    rw [hk_diff1, mul_one] at hBedrock
    have hγ₂0 : γ₂ = 0 := by linarith
    have hmod_r : (r₁.val + 1) % M = r₂.val := by
      have hr_succ : r₁.val + 1 = r₂.val := by omega
      rw [hr_succ, Nat.mod_eq_of_lt r₂.isLt]
    refine ⟨hmod_r, (hSegIff p₀ (P_rim[r₂.val]'r₂.isLt) q).mpr ?_⟩
    refine ⟨γ₁, hγ₁, by linarith, ?_⟩
    have hγ₀_eq : γ₀ = 1 - γ₁ := by linarith
    rw [hq_γ, hγ₂0, hγ₀_eq]
    dsimp only [rimTri]
    simp

  have hDiffBlock : ∀ (h₁ k₁ h₂ k₂ : ℕ)
      (hh₁ : h₁ < 2 * K) (hk₁ : k₁ < mHalf h₁)
      (hh₂ : h₂ < 2 * K) (hk₂ : k₂ < mHalf h₂)
      (r₁ r₂ : Fin M) (q : ℝ × ℝ),
      r₁.val = off h₁ + k₁ →
      r₂.val = off h₂ + k₂ →
      q ≠ p₀ →
      q ∈ triHull2D (rimTri r₁) →
      q ∈ triHull2D (rimTri r₂) →
      (aIdx h₁ + 1) % S_list.length = aIdx h₂ →
      q ∈ segment ℝ p₀ (S_list[aIdx h₁]'(haIdx_S h₁)).2.2 →
      (r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ p₀ (P_rim[r₂.val]'r₂.isLt) := by
    intro h₁ k₁ h₂ k₂ hh₁ hk₁ hh₂ hk₂ r₁ r₂ q hr₁_eq hr₂_eq hq_ne hq₁ hq₂ hadj_a hseg
    have hadj_a2K : (aIdx h₁ + 1) % (2 * K) = aIdx h₂ := by rwa [hS_len] at hadj_a
    have hh_adj : (h₁ + 1) % (2 * K) = h₂ := by
      apply hPredInj (2 * K) _ _ h2K1 (Nat.mod_lt _ (by omega)) hh₂
      rw [← hPredStep (2 * K) h₁ h2K1 hh₁]
      exact hadj_a2K
    obtain ⟨s, hs0, hs1, hqs⟩ := (hSegIff p₀ _ q).mp hseg
    have hs_pos : 0 < s := by
      rcases lt_or_eq_of_le hs0 with hlt | rfl
      · exact hlt
      · exfalso; apply hq_ne; rw [hqs]; simp
    let S₁ := S_list[aIdx h₁]'(haIdx_S h₁)
    let S₂ := S_list[aIdx h₂]'(haIdx_S h₂)
    have hΔ₁ : det2D (S₁.2.1 - p₀) (S₁.2.2 - p₀) ≠ 0 := ne_of_gt (hDet S₁ (List.getElem_mem _))
    have hΔ₂ : det2D (S₂.2.1 - p₀) (S₂.2.2 - p₀) ≠ 0 := ne_of_gt (hDet S₂ (List.getElem_mem _))
    have hS12_adj : S₁.2.2 = S₂.2.1 := by
      have htmp := hS_adj (aIdx h₁) (haIdx_lt h₁) (haIdx_S h₁)
        (by rw [hS_len]; exact Nat.mod_lt _ (by omega))
      have hidx : S_list[(aIdx h₁ + 1) % (2 * K)]'(by rw [hS_len]; exact Nat.mod_lt _ (by omega)) =
          S₂ := by dsimp only [S₂]; congr 1
      rw [hidx] at htmp
      exact htmp
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, hq_α⟩ :=
      (hTriHullBary p₀ (rimTri r₁).2.1 (rimTri r₁).2.2 q).mp hq₁
    obtain ⟨hP1_1, hP1_2⟩ := hRimTriPts h₁ k₁ hh₁ hk₁ r₁ hr₁_eq
    let m₁ := mHalf h₁
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by have := hmHalf_pos hh₁; omega)
    have hm₁_ne0 : (m₁ : ℝ) ≠ 0 := ne_of_gt hm₁_pos
    let s₀ : ℝ := (k₁ : ℝ) / (m₁ : ℝ)
    let s₁ : ℝ := ((k₁ + 1 : ℕ) : ℝ) / (m₁ : ℝ)
    have hs₀_lt1 : s₀ < 1 := (div_lt_one hm₁_pos).mpr (Nat.cast_lt.mpr hk₁)
    have hs₁_0 : 0 ≤ s₁ := div_nonneg (Nat.cast_nonneg _) hm₁_pos.le
    have hs₁_le1 : s₁ ≤ 1 := (div_le_one hm₁_pos).mpr (Nat.cast_le.mpr hk₁)
    have hEqS₁ :
        α₀ • p₀ + (α₁ * (1 - s₀) + α₂ * (1 - s₁)) • S₁.2.1 + (α₁ * s₀ + α₂ * s₁) • S₁.2.2 =
        (1 - s) • p₀ + (0 : ℝ) • S₁.2.1 + s • S₁.2.2 := by
      calc α₀ • p₀ + (α₁ * (1 - s₀) + α₂ * (1 - s₁)) • S₁.2.1 + (α₁ * s₀ + α₂ * s₁) • S₁.2.2
          = α₀ • p₀ + α₁ • ((1 - s₀) • S₁.2.1 + s₀ • S₁.2.2) +
              α₂ • ((1 - s₁) • S₁.2.1 + s₁ • S₁.2.2) := by ext <;> simp <;> ring
        _ = q := by rw [← hP1_1, ← hP1_2, ← hq_α]
        _ = (1 - s) • p₀ + s • S₁.2.2 := hqs
        _ = (1 - s) • p₀ + (0 : ℝ) • S₁.2.1 + s • S₁.2.2 := by simp
    obtain ⟨_, hβ₁_zero, hβ₂_s⟩ := hBaryUniq2D hΔ₁ (by linarith) (by ring) hEqS₁
    have hα₁_zero : α₁ = 0 := by nlinarith
    have hα₂_pos : 0 < α₂ := by nlinarith
    have hs₁_eq1 : s₁ = 1 := by nlinarith
    have hk₁_end : k₁ + 1 = m₁ := by
      have hm := congrArg (fun x => (m₁ : ℝ) * x) hs₁_eq1
      dsimp only [s₁] at hm
      have hl : (m₁ : ℝ) * (((k₁ + 1 : ℕ) : ℝ) / (m₁ : ℝ)) = ((k₁ + 1 : ℕ) : ℝ) := by
        field_simp
      rw [hl, mul_one] at hm
      exact_mod_cast hm
    obtain ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγs, hq_γ⟩ :=
      (hTriHullBary p₀ (rimTri r₂).2.1 (rimTri r₂).2.2 q).mp hq₂
    obtain ⟨hP2_1, hP2_2⟩ := hRimTriPts h₂ k₂ hh₂ hk₂ r₂ hr₂_eq
    let m₂ := mHalf h₂
    have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by have := hmHalf_pos hh₂; omega)
    have hm₂_ne0 : (m₂ : ℝ) ≠ 0 := ne_of_gt hm₂_pos
    let t₀ : ℝ := (k₂ : ℝ) / (m₂ : ℝ)
    let t₁ : ℝ := ((k₂ + 1 : ℕ) : ℝ) / (m₂ : ℝ)
    have ht₀_0 : 0 ≤ t₀ := div_nonneg (Nat.cast_nonneg _) hm₂_pos.le
    have ht₀_le1 : t₀ ≤ 1 := (div_le_one hm₂_pos).mpr (Nat.cast_le.mpr (le_of_lt hk₂))
    have ht₁_pos : 0 < t₁ := div_pos (Nat.cast_pos.mpr (by omega)) hm₂_pos
    have hEqS₂ :
        γ₀ • p₀ + (γ₁ * (1 - t₀) + γ₂ * (1 - t₁)) • S₂.2.1 + (γ₁ * t₀ + γ₂ * t₁) • S₂.2.2 =
        (1 - s) • p₀ + s • S₂.2.1 + (0 : ℝ) • S₂.2.2 := by
      calc γ₀ • p₀ + (γ₁ * (1 - t₀) + γ₂ * (1 - t₁)) • S₂.2.1 + (γ₁ * t₀ + γ₂ * t₁) • S₂.2.2
          = γ₀ • p₀ + γ₁ • ((1 - t₀) • S₂.2.1 + t₀ • S₂.2.2) +
              γ₂ • ((1 - t₁) • S₂.2.1 + t₁ • S₂.2.2) := by ext <;> simp <;> ring
        _ = q := by rw [← hP2_1, ← hP2_2, ← hq_γ]
        _ = (1 - s) • p₀ + s • S₁.2.2 := hqs
        _ = (1 - s) • p₀ + s • S₂.2.1 + (0 : ℝ) • S₂.2.2 := by rw [hS12_adj]; simp
    obtain ⟨_, hδ₁_s, hδ₂_zero⟩ := hBaryUniq2D hΔ₂ (by linarith) (by ring) hEqS₂
    have hγ₂_zero : γ₂ = 0 := by nlinarith
    have hγ₁_pos : 0 < γ₁ := by nlinarith
    have ht₀_zero : t₀ = 0 := by nlinarith
    have hk₂_zero : k₂ = 0 := by
      have hm := congrArg (fun x => (m₂ : ℝ) * x) ht₀_zero
      dsimp only [t₀] at hm
      have hl : (m₂ : ℝ) * ((k₂ : ℝ) / (m₂ : ℝ)) = (k₂ : ℝ) := by field_simp
      rw [hl, mul_zero] at hm
      exact_mod_cast hm
    have hmod_r : (r₁.val + 1) % M = r₂.val := by
      have hr₁_step : r₁.val + 1 = off (h₁ + 1) := by
        have hs := hOffStep h₁; omega
      have hr₂_off : r₂.val = off h₂ := by omega
      rw [hr₁_step, hr₂_off]
      by_cases hh1 : h₁ + 1 < 2 * K
      · have hh₂_eq : h₂ = h₁ + 1 := by
          rw [← hh_adj, Nat.mod_eq_of_lt hh1]
        rw [← hh₂_eq, ← hr₂_off, Nat.mod_eq_of_lt r₂.isLt]
      · have hh1_eq : h₁ + 1 = 2 * K := by omega
        have hh₂_zero : h₂ = 0 := by
          rw [← hh_adj, hh1_eq, Nat.mod_self]
        rw [hh1_eq, ← hM_eq, Nat.mod_self, hh₂_zero, hOffZero']
    have hP_r2 : P_rim[r₂.val]'r₂.isLt = S₁.2.2 := by
      change (rimTri r₂).2.1 = S₁.2.2
      rw [hP2_1]
      change (1 - t₀) • S₂.2.1 + t₀ • S₂.2.2 = S₁.2.2
      rw [ht₀_zero, ← hS12_adj]
      simp
    rw [hP_r2]
    exact ⟨hmod_r, hseg⟩

  have hInter_rim : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      ∀ q ∈ triHull2D (rimTri r₁) ∩ triHull2D (rimTri r₂),
        q = p₀ ∨
        ((r₁.val + 1) % M = r₂.val ∧ q ∈ segment ℝ p₀ (P_rim[r₂.val]'r₂.isLt)) ∨
        ((r₂.val + 1) % M = r₁.val ∧ q ∈ segment ℝ p₀ (P_rim[r₁.val]'r₁.isLt)) := by
    intro r₁ r₂ hr_ne q ⟨hq₁, hq₂⟩
    by_cases hqp0 : q = p₀
    · exact Or.inl hqp0
    · have hr_val_ne : r₁.val ≠ r₂.val := fun h => hr_ne (Fin.ext h)
      obtain ⟨h₁, k₁, hh₁, hk₁, hr₁_eq⟩ := hRimDecomp r₁
      obtain ⟨h₂, k₂, hh₂, hk₂, hr₂_eq⟩ := hRimDecomp r₂
      by_cases hh_eq : h₁ = h₂
      · subst hh_eq
        have hk_ne : k₁ ≠ k₂ := by omega
        rcases lt_or_gt_of_ne hk_ne with hk12 | hk21
        · exact Or.inr (Or.inl (hSameBlock h₁ k₁ k₂ hh₁ hk12 hk₂ r₁ r₂ q hr₁_eq hr₂_eq hqp0 hq₁ hq₂))
        · exact Or.inr (Or.inr (hSameBlock h₁ k₂ k₁ hh₁ hk21 hk₁ r₂ r₁ q hr₂_eq hr₁_eq hqp0 hq₂ hq₁))
      · let a₁ : Fin S_list.length := ⟨aIdx h₁, haIdx_S h₁⟩
        let a₂ : Fin S_list.length := ⟨aIdx h₂, haIdx_S h₂⟩
        have ha_ne : a₁ ≠ a₂ := by
          intro heq
          exact hh_eq (hPredInj (2 * K) h₁ h₂ h2K1 hh₁ hh₂ (congrArg Fin.val heq))
        have hqS₁ : q ∈ triHull2D (S_list[a₁.val]'a₁.isLt) :=
          hSubSecAt h₁ k₁ hh₁ hk₁ r₁ hr₁_eq hq₁
        have hqS₂ : q ∈ triHull2D (S_list[a₂.val]'a₂.isLt) :=
          hSubSecAt h₂ k₂ hh₂ hk₂ r₂ hr₂_eq hq₂
        rcases hInter a₁ a₂ ha_ne q ⟨hqS₁, hqS₂⟩ with hq0 | ⟨hadj, hseg⟩ | ⟨hadj, hseg⟩
        · exact Or.inl hq0
        · exact Or.inr (Or.inl (hDiffBlock h₁ k₁ h₂ k₂ hh₁ hk₁ hh₂ hk₂ r₁ r₂ q
            hr₁_eq hr₂_eq hqp0 hq₁ hq₂ hadj hseg))
        · exact Or.inr (Or.inr (hDiffBlock h₂ k₂ h₁ k₁ hh₂ hk₂ hh₁ hk₁ r₂ r₁ q
            hr₂_eq hr₁_eq hqp0 hq₂ hq₁ hadj hseg))

  
  have hSegIntEmpty : ∀ (w q : ℝ × ℝ), q ∉ interior (segment ℝ p₀ w) := by
    intro w q hq_int
    have hq_seg : q ∈ segment ℝ p₀ w := interior_subset hq_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq_int
    obtain ⟨ε, hε, hball⟩ := hq_int
    have hDetSeg : ∀ z ∈ segment ℝ p₀ w, det2D (w - p₀) (z - p₀) = 0 := by
      intro z hz
      obtain ⟨s, _, _, rfl⟩ := (hSegIff p₀ w z).mp hz
      dsimp [det2D]; ring
    let z₁ : ℝ × ℝ := (q.1 + ε / 2, q.2)
    let z₂ : ℝ × ℝ := (q.1, q.2 + ε / 2)
    have hz₁_ball : z₁ ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      dsimp only [z₁]
      rw [Real.dist_eq, dist_self]
      have hsub : q.1 + ε / 2 - q.1 = ε / 2 := by ring
      rw [hsub, abs_of_pos (by linarith)]
      exact max_lt (by linarith) hε
    have hz₂_ball : z₂ ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      dsimp only [z₂]
      rw [dist_self, Real.dist_eq]
      have hsub : q.2 + ε / 2 - q.2 = ε / 2 := by ring
      rw [hsub, abs_of_pos (by linarith)]
      exact max_lt hε (by linarith)
    have hd0 := hDetSeg q hq_seg
    have hd1 := hDetSeg z₁ (hball hz₁_ball)
    have hd2 := hDetSeg z₂ (hball hz₂_ball)
    dsimp [det2D, z₁, z₂] at hd0 hd1 hd2
    have hw2 : w.2 = p₀.2 := by nlinarith
    have hw1 : w.1 = p₀.1 := by nlinarith
    have hw : w = p₀ := Prod.ext hw1 hw2
    have hz₁_seg : z₁ ∈ segment ℝ p₀ p₀ := hw ▸ hball hz₁_ball
    have hq_seg0 : q ∈ segment ℝ p₀ p₀ := hw ▸ hq_seg
    rw [segment_same] at hz₁_seg hq_seg0
    have hz₁_eq : z₁ = q := hz₁_seg.trans hq_seg0.symm
    have h1 := congrArg Prod.fst hz₁_eq
    dsimp only [z₁] at h1
    linarith

  have hDisj_rim : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      Disjoint (interior (triHull2D (rimTri r₁))) (interior (triHull2D (rimTri r₂))) := by
    intro r₁ r₂ hr_ne
    have hNotMutual : ¬ ((r₁.val + 1) % M = r₂.val ∧ (r₂.val + 1) % M = r₁.val) := by
      rintro ⟨h12, h21⟩
      by_cases c1 : r₁.val + 1 < M <;> by_cases c2 : r₂.val + 1 < M
      · rw [Nat.mod_eq_of_lt c1] at h12
        rw [Nat.mod_eq_of_lt c2] at h21
        omega
      · rw [Nat.mod_eq_of_lt c1] at h12
        have e2 : r₂.val + 1 = M := by omega
        rw [e2, Nat.mod_self] at h21
        omega
      · have e1 : r₁.val + 1 = M := by omega
        rw [e1, Nat.mod_self] at h12
        rw [Nat.mod_eq_of_lt c2] at h21
        omega
      · omega
    let w : ℝ × ℝ :=
      if (r₁.val + 1) % M = r₂.val then P_rim[r₂.val]'r₂.isLt
      else if (r₂.val + 1) % M = r₁.val then P_rim[r₁.val]'r₁.isLt
      else p₀
    have hSubSeg : triHull2D (rimTri r₁) ∩ triHull2D (rimTri r₂) ⊆ segment ℝ p₀ w := by
      intro q hq
      rcases hInter_rim r₁ r₂ hr_ne q hq with hq0 | ⟨h12, hseg⟩ | ⟨h21, hseg⟩
      · rw [hq0]
        exact left_mem_segment ℝ p₀ w
      · dsimp only [w]
        rw [if_pos h12]
        exact hseg
      · have hn12 : (r₁.val + 1) % M ≠ r₂.val := fun h12 => hNotMutual ⟨h12, h21⟩
        dsimp only [w]
        rw [if_neg hn12, if_pos h21]
        exact hseg
    rw [Set.disjoint_left]
    intro q hq1 hq2
    have hq_int : q ∈ interior (triHull2D (rimTri r₁) ∩ triHull2D (rimTri r₂)) := by
      rw [interior_inter]
      exact ⟨hq1, hq2⟩
    exact hSegIntEmpty w q (interior_mono hSubSeg hq_int)

  exact ⟨hM3, hDet_rim, hSecGauge_rim, hUnion_rim, hDisj_rim, hInter_rim⟩


theorem fc1ls_perim_strict_mono_and_cuts (N : ℕ) (cyc : List (Fin N))
    (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ : ℝ × ℝ → (Fin N → ℝ)) (θ : ℝ → ℝ)
    (hCyc3 : 3 ≤ cyc.length)
    (hNodup : cyc.Nodup)
    (hSqTris : IsSquareTri2 sqTris)
    (hInjΦ : Set.InjOn Φ (closedSquare2 1))
    (hContθ : ContinuousOn θ (Set.Icc (0 : ℝ) 1))
    (hθ0 : θ 0 = 0)
    (hθ1 : θ 1 = 1)
    (hθIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ t ∈ Set.Icc (0 : ℝ) 1)
    (hPerimΦ : ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ (sqPerimParam 1 (8 * t)) = polyCycleLoop cyc (θ t)) :
    let M := cyc.length
    StrictMonoOn θ (Set.Icc (0 : ℝ) 1) ∧
    (∀ r : Fin M, ∀ u ∈ Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val : ℝ) + 1) / (M : ℝ)),
      let γ : ℝ := (M : ℝ) * u - (r.val : ℝ)
      polyCycleLoop cyc u =
        (1 - γ) • (Pi.single (cyc[r.val]'r.isLt) (1 : ℝ) : Fin N → ℝ) +
        γ • (Pi.single (cyc[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) (1 : ℝ) : Fin N → ℝ)) ∧
    ∃ (M_sub : ℕ) (tCut : Fin (M_sub + 1) → ℝ),
      4 ≤ M_sub ∧
      tCut 0 = 0 ∧
      tCut (Fin.last M_sub) = 1 ∧
      StrictMono tCut ∧
      (∀ s : Fin 4, ∃ a b : Fin (M_sub + 1),
        a.val < b.val ∧ tCut a = (s.val : ℝ) / 4 ∧ tCut b = ((s.val : ℝ) + 1) / 4) ∧
      (∀ r : Fin M, ∃ a b : Fin (M_sub + 1),
        a.val < b.val ∧ θ (tCut a) = (r.val : ℝ) / (M : ℝ) ∧ θ (tCut b) = ((r.val : ℝ) + 1) / (M : ℝ)) ∧
      (∀ m : Fin M_sub,
        (∃ s : Fin 4, (s.val : ℝ) / 4 ≤ tCut m.castSucc ∧ tCut m.succ ≤ ((s.val : ℝ) + 1) / 4) ∧
        (∃ U ∈ sqTris,
          segment ℝ (sqPerimParam 1 (8 * tCut m.castSucc)) (sqPerimParam 1 (8 * tCut m.succ)) ⊆ triHull2D U) ∧
        (∃ r : Fin M,
          (r.val : ℝ) / (M : ℝ) ≤ θ (tCut m.castSucc) ∧ θ (tCut m.succ) ≤ ((r.val : ℝ) + 1) / (M : ℝ))) ∧
      (∀ r : Fin M, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        ∃ m : Fin M_sub,
          (r.val : ℝ) / (M : ℝ) ≤ θ (tCut m.castSucc) ∧
          θ (tCut m.succ) ≤ ((r.val : ℝ) + 1) / (M : ℝ) ∧
          θ (tCut m.castSucc) ≤ ((r.val : ℝ) + β) / (M : ℝ) ∧
          ((r.val : ℝ) + β) / (M : ℝ) ≤ θ (tCut m.succ)) :=
by
  intro M
  classical
  let _ := hNodup
  let _ := hθIcc
  have hM3 : 3 ≤ M := hCyc3
  have hM_pos : 0 < M := by omega
  have hM_ne : cyc.length ≠ 0 := by omega
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hMR_ne : (M : ℝ) ≠ 0 := ne_of_gt hMR_pos

  
  let sqSide : Fin 4 → ℝ → ℝ × ℝ := fun s t =>
    if s.val = 0 then (1, -1 + 8 * t)
    else if s.val = 1 then (3 - 8 * t, 1)
    else if s.val = 2 then (-1, 5 - 8 * t)
    else (-7 + 8 * t, -1)
  have hCont_sqSide : ∀ s : Fin 4, Continuous (sqSide s) := by
    intro s
    by_cases h0 : s.val = 0
    · simp only [sqSide, h0, ↓reduceIte]
      exact continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))
    · by_cases h1 : s.val = 1
      · simp only [sqSide, h1, ↓reduceIte]
        exact (continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const
      · by_cases h2 : s.val = 2
        · simp only [sqSide, h2, ↓reduceIte]
          exact continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id))
        · simp only [sqSide, h0, h1, h2, ↓reduceIte]
          exact (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const
  have hAff_sqSide : ∀ (s : Fin 4) (t₁ t₂ a b : ℝ), a + b = 1 →
      sqSide s (a * t₁ + b * t₂) = a • sqSide s t₁ + b • sqSide s t₂ := by
    intro s t₁ t₂ a b hab
    have ha : a = 1 - b := by linarith
    rw [ha]
    fin_cases s <;> ext <;>
      simp only [sqSide, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      norm_num <;> ring
  have hPerim_unfold : ∀ t : ℝ,
      sqPerimParam 1 (8 * t) =
        let u : ℝ := 8 * t - 8 * (Int.floor t : ℝ)
        if u < 2 then (1, -1 + u)
        else if u < 4 then (3 - u, 1)
        else if u < 6 then (-1, 5 - u)
        else (-7 + u, -1) := by
    intro t
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hdiv : (8 * t) / 8 = t := by ring
    unfold sqPerimParam
    simp only [hr, ↓reduceIte, mul_one, hdiv]
  have hPerim_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      sqPerimParam 1 (8 * t) =
        if 8 * t < 2 then (1, -1 + 8 * t)
        else if 8 * t < 4 then (3 - 8 * t, 1)
        else if 8 * t < 6 then (-1, 5 - 8 * t)
        else (-7 + 8 * t, -1) := by
    intro t ht
    rw [hPerim_unfold t]
    have hfl : Int.floor t = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨ht.1, ht.2⟩
    simp only [hfl, Int.cast_zero, mul_zero, sub_zero]
  have hPerim_one : sqPerimParam 1 (8 * 1) = (1, -1) := by
    rw [hPerim_unfold 1]
    norm_num
  have hPerim_eq_sqSide : ∀ (s : Fin 4) (t : ℝ),
      t ∈ Set.Icc ((s.val : ℝ) / 4) (((s.val : ℝ) + 1) / 4) →
      sqPerimParam 1 (8 * t) = sqSide s t := by
    intro s t ⟨hlo, hhi⟩
    fin_cases s <;> norm_num [sqSide] at hlo hhi ⊢
    · rw [hPerim_Ico t ⟨hlo, by linarith⟩]
      rcases lt_or_eq_of_le hhi with hlt | rfl
      · split_ifs <;> first | rfl | linarith
      · norm_num
    · rw [hPerim_Ico t ⟨by linarith, by linarith⟩]
      rcases lt_or_eq_of_le hhi with hlt | rfl
      · split_ifs <;> first | rfl | linarith
      · norm_num
    · rw [hPerim_Ico t ⟨by linarith, by linarith⟩]
      rcases lt_or_eq_of_le hhi with hlt | rfl
      · split_ifs <;> first | rfl | linarith
      · norm_num
    · rcases lt_or_eq_of_le hhi with hlt | rfl
      · rw [hPerim_Ico t ⟨by linarith, hlt⟩]
        split_ifs <;> first | rfl | linarith
      · rw [hPerim_one]; norm_num
  have hPerim_in_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * t) ∈ closedSquare2 1 := by
    intro t ⟨ht0, ht1⟩
    by_cases h1 : t ≤ 1 / 4
    · rw [hPerim_eq_sqSide ⟨0, by decide⟩ t ⟨by norm_num; exact ht0, by norm_num; exact h1⟩]
      dsimp only [sqSide, closedSquare2]
      norm_num
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · by_cases h2 : t ≤ 1 / 2
      · rw [hPerim_eq_sqSide ⟨1, by decide⟩ t ⟨by norm_num; linarith, by norm_num; exact h2⟩]
        dsimp only [sqSide, closedSquare2]
        norm_num
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · by_cases h3 : t ≤ 3 / 4
        · rw [hPerim_eq_sqSide ⟨2, by decide⟩ t ⟨by norm_num; linarith, by norm_num; exact h3⟩]
          dsimp only [sqSide, closedSquare2]
          norm_num
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · rw [hPerim_eq_sqSide ⟨3, by decide⟩ t ⟨by norm_num; linarith, by norm_num; exact ht1⟩]
          dsimp only [sqSide, closedSquare2]
          norm_num
          exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hInjPerim : Set.InjOn (fun t => sqPerimParam 1 (8 * t)) (Set.Ico (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    dsimp only at hEq
    rw [hPerim_Ico t₁ ht₁, hPerim_Ico t₂ ht₂] at hEq
    rcases ht₁ with ⟨ht1_0, ht1_1⟩
    rcases ht₂ with ⟨ht2_0, ht2_1⟩
    split_ifs at hEq <;> rcases Prod.mk.inj hEq with ⟨hx, hy⟩ <;> linarith

  
  have hPiSingleSum : ∀ (v₀ v₁ : Fin N) (α₀ α₁ : ℝ) (j : Fin N)
      (d₀ : Decidable (j = v₀)) (d₁ : Decidable (j = v₁)),
      (@ite ℝ (j = v₀) d₀ α₀ 0) + (@ite ℝ (j = v₁) d₁ α₁ 0) =
        ((α₀ • (Pi.single v₀ (1 : ℝ) : Fin N → ℝ)) +
         (α₁ • (Pi.single v₁ (1 : ℝ) : Fin N → ℝ))) j := by
    intro v₀ v₁ α₀ α₁ j d₀ d₁
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj0 : j = v₀ <;> by_cases hj1 : j = v₁
    · subst hj0; subst hj1; simp
    · subst hj0; simp [hj1]
    · subst hj1; simp [hj0]
    · simp [hj0, hj1]
  have hEvalLoopAt : ∀ (t : ℝ) (k₀ : ℕ) (hk₀ : k₀ < M),
      min (M - 1) (Int.floor ((M : ℝ) * (t - (Int.floor t : ℝ)))).toNat = k₀ →
      let s : ℝ := (M : ℝ) * (t - (Int.floor t : ℝ))
      let α : ℝ := s - (k₀ : ℝ)
      polyCycleLoop cyc t =
        (1 - α) • (Pi.single (cyc[k₀]'hk₀) (1 : ℝ) : Fin N → ℝ) +
        α • (Pi.single (cyc[(k₀ + 1) % M]'(Nat.mod_lt _ hM_pos)) (1 : ℝ) : Fin N → ℝ) := by
    intro t k₀ hk₀ hk_eq
    cases hk_eq
    ext j
    unfold polyCycleLoop
    simp only [hM_ne, ↓reduceDIte]
    exact hPiSingleSum _ _ _ _ j _ _
  have hLoop01 : polyCycleLoop cyc 0 = polyCycleLoop cyc 1 := by
    rw [hEvalLoopAt 0 0 hM_pos (by norm_num), hEvalLoopAt 1 0 hM_pos (by norm_num)]
    norm_num
  have hLoopSeg : ∀ r : Fin M, ∀ u ∈ Set.Icc ((r.val : ℝ) / (M : ℝ)) (((r.val : ℝ) + 1) / (M : ℝ)),
      let γ : ℝ := (M : ℝ) * u - (r.val : ℝ)
      polyCycleLoop cyc u =
        (1 - γ) • (Pi.single (cyc[r.val]'r.isLt) (1 : ℝ) : Fin N → ℝ) +
        γ • (Pi.single (cyc[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) (1 : ℝ) : Fin N → ℝ) := by
    intro r u ⟨hu_lo, hu_hi⟩ γ
    have hu_nonneg : 0 ≤ u := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hMR_pos)) hu_lo
    rcases lt_or_eq_of_le hu_hi with hu_lt | rfl
    · have hr1_le : (r.val : ℝ) + 1 ≤ (M : ℝ) := by
        exact_mod_cast (show r.val + 1 ≤ M from r.isLt)
      have hu_lt1 : u < 1 := by
        have hdiv1 : ((r.val : ℝ) + 1) / (M : ℝ) ≤ 1 := by
          have h := div_le_div_of_nonneg_right hr1_le (le_of_lt hMR_pos)
          rwa [div_self hMR_ne] at h
        exact lt_of_lt_of_le hu_lt hdiv1
      have hfl_u : Int.floor u = 0 := by
        rw [Int.floor_eq_iff]
        norm_num
        exact ⟨hu_nonneg, hu_lt1⟩
      have hs_lo : (r.val : ℝ) ≤ (M : ℝ) * u := by
        have h := mul_le_mul_of_nonneg_left hu_lo (le_of_lt hMR_pos)
        have hlhs : (M : ℝ) * ((r.val : ℝ) / (M : ℝ)) = (r.val : ℝ) := by field_simp
        linarith
      have hs_hi : (M : ℝ) * u < (r.val : ℝ) + 1 := by
        have h := mul_lt_mul_of_pos_left hu_lt hMR_pos
        have hrhs : (M : ℝ) * (((r.val : ℝ) + 1) / (M : ℝ)) = (r.val : ℝ) + 1 := by field_simp
        linarith
      have hfl_s : Int.floor ((M : ℝ) * (u - (Int.floor u : ℝ))) = (r.val : ℤ) := by
        rw [hfl_u, Int.cast_zero, sub_zero, Int.floor_eq_iff]
        exact ⟨by exact_mod_cast hs_lo, by exact_mod_cast hs_hi⟩
      have hk_eq : min (M - 1) (Int.floor ((M : ℝ) * (u - (Int.floor u : ℝ)))).toNat = r.val := by
        rw [hfl_s, Int.toNat_natCast]
        have : r.val ≤ M - 1 := by omega
        exact Nat.min_eq_right this
      rw [hEvalLoopAt u r.val r.isLt hk_eq]
      dsimp only [γ]
      rw [hfl_u, Int.cast_zero, sub_zero]
    · have hγ_one : γ = 1 := by
        dsimp only [γ]
        field_simp
        ring
      by_cases hr1 : r.val + 1 < M
      · have hu_lt1 : ((r.val : ℝ) + 1) / (M : ℝ) < 1 := by
          have hr1_real : (r.val : ℝ) + 1 < (M : ℝ) := by exact_mod_cast hr1
          have h := div_lt_div_of_pos_right hr1_real hMR_pos
          rwa [div_self hMR_ne] at h
        have hfl_u : Int.floor (((r.val : ℝ) + 1) / (M : ℝ)) = 0 := by
          rw [Int.floor_eq_iff]
          norm_num
          exact ⟨hu_nonneg, hu_lt1⟩
        have hs_eq : (M : ℝ) * ((((r.val : ℝ) + 1) / (M : ℝ)) -
            (Int.floor (((r.val : ℝ) + 1) / (M : ℝ)) : ℝ)) = (r.val : ℝ) + 1 := by
          rw [hfl_u, Int.cast_zero, sub_zero]
          field_simp
        have hfl_s : Int.floor ((M : ℝ) * ((((r.val : ℝ) + 1) / (M : ℝ)) -
            (Int.floor (((r.val : ℝ) + 1) / (M : ℝ)) : ℝ))) = (r.val + 1 : ℕ) := by
          rw [hs_eq, Int.floor_eq_iff]
          push_cast
          exact ⟨le_rfl, by linarith⟩
        have hk_eq : min (M - 1) (Int.floor ((M : ℝ) * ((((r.val : ℝ) + 1) / (M : ℝ)) -
            (Int.floor (((r.val : ℝ) + 1) / (M : ℝ)) : ℝ)))).toNat = r.val + 1 := by
          rw [hfl_s, Int.toNat_natCast]
          exact Nat.min_eq_right (by omega)
        rw [hEvalLoopAt _ (r.val + 1) hr1 hk_eq]
        rw [hs_eq, hγ_one]
        push_cast
        have hsub0 : (r.val : ℝ) + 1 - ((r.val : ℝ) + 1) = 0 := by ring
        rw [hsub0, sub_zero, sub_self]
        simp only [one_smul, zero_smul, add_zero, zero_add]
        have hidx : cyc[r.val + 1]'hr1 =
            cyc[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) := by
          congr 1
          exact (Nat.mod_eq_of_lt hr1).symm
        rw [hidx]
      · have hr1_eq : r.val + 1 = M := by omega
        have hu_one : ((r.val : ℝ) + 1) / (M : ℝ) = 1 := by
          have hrM : (r.val : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hr1_eq
          rw [hrM, div_self hMR_ne]
        rw [hu_one, hEvalLoopAt 1 0 hM_pos (by norm_num), hγ_one]
        norm_num
        have hidx : cyc[0]'hM_pos =
            cyc[(r.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)) := by
          congr 1
          rw [hr1_eq, Nat.mod_self]
        rw [hidx]

  
  have hθ_int : ∀ t : ℝ, 0 < t → t < 1 → θ t ≠ 0 ∧ θ t ≠ 1 := by
    intro t ht0 ht1
    have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨le_of_lt ht0, ht1⟩
    have h0_Ico : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    have hne_p : sqPerimParam 1 (8 * t) ≠ sqPerimParam 1 (8 * 0) :=
      fun heq => ne_of_gt ht0 (hInjPerim ht_Ico h0_Ico heq)
    have hne_Φ : Φ (sqPerimParam 1 (8 * t)) ≠ Φ (sqPerimParam 1 (8 * 0)) :=
      fun heq => hne_p (hInjΦ (hPerim_in_sq t ⟨le_of_lt ht0, le_of_lt ht1⟩)
        (hPerim_in_sq 0 ⟨le_rfl, zero_le_one⟩) heq)
    rw [hPerimΦ t ⟨le_of_lt ht0, le_of_lt ht1⟩, hPerimΦ 0 ⟨le_rfl, zero_le_one⟩, hθ0] at hne_Φ
    refine ⟨fun h0 => hne_Φ (by rw [h0]), fun h1 => hne_Φ (by rw [h1, hLoop01])⟩
  have hInjθ : Set.InjOn θ (Set.Icc (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    rcases eq_or_lt_of_le ht₁.1 with rfl | ht1_pos
    · rw [hθ0] at hEq
      rcases eq_or_lt_of_le ht₂.1 with rfl | ht2_pos
      · rfl
      · rcases lt_or_eq_of_le ht₂.2 with ht2_lt1 | rfl
        · exact absurd hEq.symm (hθ_int t₂ ht2_pos ht2_lt1).1
        · linarith [hθ1]
    · rcases lt_or_eq_of_le ht₁.2 with ht1_lt1 | rfl
      · obtain ⟨hne0, hne1⟩ := hθ_int t₁ ht1_pos ht1_lt1
        have ht2_ne0 : t₂ ≠ 0 := by intro rfl; exact hne0 (hEq.trans hθ0)
        have ht2_ne1 : t₂ ≠ 1 := by intro rfl; exact hne1 (hEq.trans hθ1)
        have ht2_lt1 : t₂ < 1 := lt_of_le_of_ne ht₂.2 ht2_ne1
        have hLoopEq : polyCycleLoop cyc (θ t₁) = polyCycleLoop cyc (θ t₂) :=
          congrArg (polyCycleLoop cyc) hEq
        rw [← hPerimΦ t₁ ht₁, ← hPerimΦ t₂ ht₂] at hLoopEq
        have hPerimEq : sqPerimParam 1 (8 * t₁) = sqPerimParam 1 (8 * t₂) :=
          hInjΦ (hPerim_in_sq t₁ ht₁) (hPerim_in_sq t₂ ht₂) hLoopEq
        exact hInjPerim ⟨ht₁.1, ht1_lt1⟩ ⟨ht₂.1, ht2_lt1⟩ hPerimEq
      · rw [hθ1] at hEq
        rcases lt_or_eq_of_le ht₂.2 with ht2_lt1 | rfl
        · rcases eq_or_lt_of_le ht₂.1 with rfl | ht2_pos
          · linarith [hθ0]
          · exact absurd hEq.symm (hθ_int t₂ ht2_pos ht2_lt1).2
        · rfl
  have hStrictθ : StrictMonoOn θ (Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by linarith [hθ0, hθ1]) hContθ hInjθ

  
  have hτ_ex : ∀ k : Fin (M + 1), ∃ t ∈ Set.Icc (0 : ℝ) 1, θ t = (k.val : ℝ) / (M : ℝ) := by
    intro k
    have hk_le : (k.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hmem : (k.val : ℝ) / (M : ℝ) ∈ Set.Icc (θ 0) (θ 1) := by
      rw [hθ0, hθ1]
      refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hMR_pos), ?_⟩
      have h := div_le_div_of_nonneg_right hk_le (le_of_lt hMR_pos)
      rwa [div_self hMR_ne] at h
    exact intermediate_value_Icc zero_le_one hContθ hmem
  let τ : Fin (M + 1) → ℝ := fun k => Classical.choose (hτ_ex k)
  have hτ_Icc : ∀ k : Fin (M + 1), τ k ∈ Set.Icc (0 : ℝ) 1 :=
    fun k => (Classical.choose_spec (hτ_ex k)).1
  have hτ_eq : ∀ k : Fin (M + 1), θ (τ k) = (k.val : ℝ) / (M : ℝ) :=
    fun k => (Classical.choose_spec (hτ_ex k)).2

  let I : Fin 4 → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Set ℝ := fun s U =>
    Set.Icc ((s.val : ℝ) / 4) (((s.val : ℝ) + 1) / 4) ∩ {t : ℝ | sqSide s t ∈ triHull2D U}
  have hCompI : ∀ (s : Fin 4) (U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)), IsCompact (I s U) := by
    intro s U
    have hFin : ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)).Finite := by simp
    have hCompHull : IsCompact (convexHull ℝ ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ))) :=
      Set.Finite.isCompact_convexHull ℝ hFin
    have hClosedHull : IsClosed (triHull2D U) := hCompHull.isClosed
    have hClosedPre : IsClosed {t : ℝ | sqSide s t ∈ triHull2D U} :=
      hClosedHull.preimage (hCont_sqSide s)
    exact isCompact_Icc.inter_right hClosedPre
  have hConvI : ∀ (s : Fin 4) (U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)), Convex ℝ (I s U) := by
    intro s U
    refine (convex_Icc _ _).inter ?_
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    change sqSide s (a * t₁ + b * t₂) ∈ triHull2D U
    rw [hAff_sqSide s t₁ t₂ a b hab]
    exact convex_convexHull ℝ ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ)) ht₁ ht₂ ha hb hab
  have hI_sub_Icc01 : ∀ s U, I s U ⊆ Set.Icc (0 : ℝ) 1 := by
    intro s U t ht
    have hs_lo : (0 : ℝ) ≤ (s.val : ℝ) / 4 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hs_hi : ((s.val : ℝ) + 1) / 4 ≤ 1 := by
      have hs4 : (s.val : ℝ) + 1 ≤ 4 := by exact_mod_cast (show s.val + 1 ≤ 4 from s.isLt)
      linarith
    exact ⟨le_trans hs_lo ht.1.1, le_trans ht.1.2 hs_hi⟩

  let L_qtr : List ℝ := [0, 1 / 4, 1 / 2, 3 / 4, 1]
  let L_tau : List ℝ := (List.finRange (M + 1)).map τ
  let L_tri : List ℝ := (List.finRange 4).flatMap (fun s =>
    sqTris.flatMap (fun U => if (I s U).Nonempty then [sInf (I s U), sSup (I s U)] else []))
  let C_cuts : Finset ℝ := (L_qtr ++ L_tau ++ L_tri).toFinset

  have hQtr_in_C : ∀ x ∈ L_qtr, x ∈ C_cuts := by
    intro x hx
    rw [List.mem_toFinset]
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  have hTau_in_C : ∀ k : Fin (M + 1), τ k ∈ C_cuts := by
    intro k
    rw [List.mem_toFinset]
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
  have hTri_in_C : ∀ (s : Fin 4) (U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      U ∈ sqTris → (I s U).Nonempty → sInf (I s U) ∈ C_cuts ∧ sSup (I s U) ∈ C_cuts := by
    intro s U hU hNe
    have hbase : ∀ x ∈ ([sInf (I s U), sSup (I s U)] : List ℝ), x ∈ C_cuts := by
      intro x hx
      rw [List.mem_toFinset]
      apply List.mem_append_right
      rw [List.mem_flatMap]
      refine ⟨s, List.mem_finRange s, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨U, hU, ?_⟩
      simp only [hNe, ↓reduceIte]
      exact hx
    exact ⟨hbase _ (by simp), hbase _ (by simp)⟩
  have hC_sub_Icc : ∀ c ∈ C_cuts, c ∈ Set.Icc (0 : ℝ) 1 := by
    intro c hc
    rw [List.mem_toFinset, List.mem_append, List.mem_append] at hc
    rcases hc with (hqtr | htau) | htri
    · simp only [L_qtr, List.mem_cons, List.not_mem_nil, or_false] at hqtr
      rcases hqtr with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    · simp only [L_tau, List.mem_map] at htau
      rcases htau with ⟨k, _, rfl⟩
      exact hτ_Icc k
    · simp only [L_tri, List.mem_flatMap] at htri
      rcases htri with ⟨s, _, U, _, hU⟩
      split_ifs at hU with hNe
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
        rcases hU with rfl | rfl
        · exact hI_sub_Icc01 s U ((hCompI s U).sInf_mem hNe)
        · exact hI_sub_Icc01 s U ((hCompI s U).sSup_mem hNe)
      · simp at hU

  have hNodup_qtr : L_qtr.Nodup := by
    simp [L_qtr]; norm_num
  have hSub_qtr : L_qtr.toFinset ⊆ C_cuts := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact hQtr_in_C x hx
  have hCard5 : 5 ≤ C_cuts.card := by
    have h1 : L_qtr.toFinset.card ≤ C_cuts.card := Finset.card_le_card hSub_qtr
    rw [List.toFinset_card_of_nodup hNodup_qtr] at h1
    simpa [L_qtr] using h1

  let ts : List ℝ := C_cuts.sort (· ≤ ·)
  have hts_len : ts.length = C_cuts.card := Finset.length_sort (· ≤ ·)
  have hts_ge5 : 5 ≤ ts.length := by omega
  let M_sub : ℕ := ts.length - 1
  have hMsub4 : 4 ≤ M_sub := by omega
  let tCut : Fin (M_sub + 1) → ℝ := fun i => ts[i.val]'(by omega)
  have hts_pw : ts.Pairwise (· ≤ ·) := Finset.pairwise_sort C_cuts (· ≤ ·)
  have hts_nd : ts.Nodup := Finset.sort_nodup C_cuts (· ≤ ·)
  have hStrictCut : StrictMono tCut := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    have hle : tCut i ≤ tCut j :=
      (List.pairwise_iff_getElem.mp hts_pw) i.val j.val (by omega) (by omega) hij_val
    have hne : tCut i ≠ tCut j := by
      intro heq
      have hinj := (hts_nd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp heq
      omega
    exact lt_of_le_of_ne hle hne
  have hMemCut : ∀ c : ℝ, c ∈ C_cuts ↔ ∃ i : Fin (M_sub + 1), tCut i = c := by
    intro c
    rw [← Finset.mem_sort (· ≤ ·)]
    change c ∈ ts ↔ _
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, by omega, rfl⟩
  have htCut_Icc : ∀ i : Fin (M_sub + 1), tCut i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i => hC_sub_Icc (tCut i) ((hMemCut (tCut i)).mpr ⟨i, rfl⟩)
  have htCut0 : tCut 0 = 0 := by
    obtain ⟨i₀, hi₀⟩ := (hMemCut 0).mp (hQtr_in_C 0 (by simp [L_qtr]))
    have hle : tCut 0 ≤ tCut i₀ := hStrictCut.monotone (Fin.zero_le i₀)
    linarith [(htCut_Icc 0).1, hi₀]
  have htCutLast : tCut (Fin.last M_sub) = 1 := by
    obtain ⟨i₁, hi₁⟩ := (hMemCut 1).mp (hQtr_in_C 1 (by simp [L_qtr]))
    have hle : tCut i₁ ≤ tCut (Fin.last M_sub) := hStrictCut.monotone (Fin.le_last i₁)
    linarith [(htCut_Icc (Fin.last M_sub)).2, hi₁]

  have hQtrEnds_in_C : ∀ s : Fin 4,
      ((s.val : ℝ) / 4) ∈ C_cuts ∧ (((s.val : ℝ) + 1) / 4) ∈ C_cuts := by
    intro s
    fin_cases s <;> constructor <;> apply hQtr_in_C <;> simp [L_qtr] <;> norm_num
  have hQtrHits : ∀ s : Fin 4, ∃ a b : Fin (M_sub + 1),
      a.val < b.val ∧ tCut a = (s.val : ℝ) / 4 ∧ tCut b = ((s.val : ℝ) + 1) / 4 := by
    intro s
    obtain ⟨h1, h2⟩ := hQtrEnds_in_C s
    obtain ⟨a, ha⟩ := (hMemCut _).mp h1
    obtain ⟨b, hb⟩ := (hMemCut _).mp h2
    have hab_lt : tCut a < tCut b := by linarith
    have hab : a < b := hStrictCut.lt_iff_lt.mp hab_lt
    exact ⟨a, b, hab, ha, hb⟩
  have hRimHits : ∀ r : Fin M, ∃ a b : Fin (M_sub + 1),
      a.val < b.val ∧ θ (tCut a) = (r.val : ℝ) / (M : ℝ) ∧
      θ (tCut b) = ((r.val : ℝ) + 1) / (M : ℝ) := by
    intro r
    let k₀ : Fin (M + 1) := ⟨r.val, by omega⟩
    let k₁ : Fin (M + 1) := ⟨r.val + 1, by omega⟩
    obtain ⟨a, ha⟩ := (hMemCut (τ k₀)).mp (hTau_in_C k₀)
    obtain ⟨b, hb⟩ := (hMemCut (τ k₁)).mp (hTau_in_C k₁)
    have hθa : θ (tCut a) = (r.val : ℝ) / (M : ℝ) := by
      rw [ha, hτ_eq k₀]
    have hθb : θ (tCut b) = ((r.val : ℝ) + 1) / (M : ℝ) := by
      rw [hb, hτ_eq k₁]
      dsimp only [k₁]
      push_cast
      rfl
    have hθ_lt : θ (tCut a) < θ (tCut b) := by
      rw [hθa, hθb]
      exact div_lt_div_of_pos_right (by linarith) hMR_pos
    have ht_lt : tCut a < tCut b :=
      (hStrictθ.lt_iff_lt (htCut_Icc a) (htCut_Icc b)).mp hθ_lt
    have hab : a < b := hStrictCut.lt_iff_lt.mp ht_lt
    exact ⟨a, b, hab, hθa, hθb⟩

  
  have hSubProps : ∀ m : Fin M_sub,
      (∃ s : Fin 4, (s.val : ℝ) / 4 ≤ tCut m.castSucc ∧ tCut m.succ ≤ ((s.val : ℝ) + 1) / 4) ∧
      (∃ U ∈ sqTris,
        segment ℝ (sqPerimParam 1 (8 * tCut m.castSucc)) (sqPerimParam 1 (8 * tCut m.succ)) ⊆
          triHull2D U) ∧
      (∃ r : Fin M,
        (r.val : ℝ) / (M : ℝ) ≤ θ (tCut m.castSucc) ∧
        θ (tCut m.succ) ≤ ((r.val : ℝ) + 1) / (M : ℝ)) := by
    intro m
    let t₀ : ℝ := tCut m.castSucc
    let t₁ : ℝ := tCut m.succ
    let t_mid : ℝ := (t₀ + t₁) / 2
    have hm_lt : m.castSucc < m.succ := Nat.lt_succ_self m.val
    have ht01 : t₀ < t₁ := hStrictCut hm_lt
    have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := htCut_Icc m.castSucc
    have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := htCut_Icc m.succ
    have htmid_0 : 0 < t_mid := by dsimp only [t_mid]; linarith [ht₀_Icc.1]
    have htmid_1 : t_mid < 1 := by dsimp only [t_mid]; linarith [ht₁_Icc.2]
    have htmid_Icc : t_mid ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt htmid_0, le_of_lt htmid_1⟩
    have hNoCut : ∀ c ∈ C_cuts, ¬ (t₀ < c ∧ c < t₁) := by
      rintro c hc ⟨hlo, hhi⟩
      obtain ⟨k, rfl⟩ := (hMemCut c).mp hc
      have hk_gt : m.castSucc < k := hStrictCut.lt_iff_lt.mp hlo
      have hk_lt : k < m.succ := hStrictCut.lt_iff_lt.mp hhi
      have h1 : m.val < k.val := hk_gt
      have h2 : k.val < m.val + 1 := hk_lt
      omega
    have hMidSub : ∀ a_c ∈ C_cuts, ∀ b_c ∈ C_cuts,
        a_c ≤ t_mid → t_mid ≤ b_c → a_c ≤ t₀ ∧ t₁ ≤ b_c := by
      intro a_c hac b_c hbc ha hb
      constructor
      · by_contra hna
        exact hNoCut a_c hac ⟨by linarith, by dsimp only [t_mid] at ha; linarith⟩
      · by_contra hnb
        exact hNoCut b_c hbc ⟨by dsimp only [t_mid] at hb; linarith, by linarith⟩
    have hExS : ∃ s : Fin 4,
        (s.val : ℝ) / 4 ≤ t_mid ∧ t_mid ≤ ((s.val : ℝ) + 1) / 4 := by
      by_cases h1 : t_mid ≤ 1 / 4
      · exact ⟨⟨0, by decide⟩, by norm_num; linarith, by norm_num; exact h1⟩
      · by_cases h2 : t_mid ≤ 1 / 2
        · exact ⟨⟨1, by decide⟩, by norm_num; linarith, by norm_num; exact h2⟩
        · by_cases h3 : t_mid ≤ 3 / 4
          · exact ⟨⟨2, by decide⟩, by norm_num; linarith, by norm_num; exact h3⟩
          · exact ⟨⟨3, by decide⟩, by norm_num; linarith, by norm_num; linarith⟩
    obtain ⟨s, hs_mid_lo, hs_mid_hi⟩ := hExS
    obtain ⟨hs_c1, hs_c2⟩ := hQtrEnds_in_C s
    obtain ⟨hs_t0, hs_t1⟩ := hMidSub _ hs_c1 _ hs_c2 hs_mid_lo hs_mid_hi
    have hSegSub : ∃ U ∈ sqTris,
        segment ℝ (sqPerimParam 1 (8 * t₀)) (sqPerimParam 1 (8 * t₁)) ⊆ triHull2D U := by
      have hp_in_sq : sqPerimParam 1 (8 * t_mid) ∈ closedSquare2 1 :=
        hPerim_in_sq t_mid htmid_Icc
      rw [hSqTris.2.2] at hp_in_sq
      obtain ⟨U, hU_mem, hU_hull⟩ := hp_in_sq
      rw [hPerim_eq_sqSide s t_mid ⟨hs_mid_lo, hs_mid_hi⟩] at hU_hull
      have htmid_I : t_mid ∈ I s U := ⟨⟨hs_mid_lo, hs_mid_hi⟩, hU_hull⟩
      have hNe : (I s U).Nonempty := ⟨t_mid, htmid_I⟩
      obtain ⟨hInf_C, hSup_C⟩ := hTri_in_C s U hU_mem hNe
      have hInf_le_mid : sInf (I s U) ≤ t_mid := csInf_le (hCompI s U).bddBelow htmid_I
      have hmid_le_Sup : t_mid ≤ sSup (I s U) := le_csSup (hCompI s U).bddAbove htmid_I
      obtain ⟨hInf_t0, ht1_Sup⟩ := hMidSub _ hInf_C _ hSup_C hInf_le_mid hmid_le_Sup
      have hIcc_sub : Set.Icc (sInf (I s U)) (sSup (I s U)) ⊆ I s U :=
        (hConvI s U).ordConnected.out ((hCompI s U).sInf_mem hNe) ((hCompI s U).sSup_mem hNe)
      have ht0_I : t₀ ∈ I s U := hIcc_sub ⟨hInf_t0, le_trans (le_of_lt ht01) ht1_Sup⟩
      have ht1_I : t₁ ∈ I s U := hIcc_sub ⟨le_trans hInf_t0 (le_of_lt ht01), ht1_Sup⟩
      have hp0_hull : sqPerimParam 1 (8 * t₀) ∈ triHull2D U := by
        rw [hPerim_eq_sqSide s t₀ ht0_I.1]
        exact ht0_I.2
      have hp1_hull : sqPerimParam 1 (8 * t₁) ∈ triHull2D U := by
        rw [hPerim_eq_sqSide s t₁ ht1_I.1]
        exact ht1_I.2
      exact ⟨U, hU_mem, (convex_convexHull ℝ ({U.1, U.2.1, U.2.2} : Set (ℝ × ℝ))).segment_subset
        hp0_hull hp1_hull⟩
    have hRimSub : ∃ r : Fin M,
        (r.val : ℝ) / (M : ℝ) ≤ θ t₀ ∧ θ t₁ ≤ ((r.val : ℝ) + 1) / (M : ℝ) := by
      have hθ_mid_pos : 0 < θ t_mid := by
        rw [← hθ0]
        exact hStrictθ ⟨le_rfl, zero_le_one⟩ htmid_Icc htmid_0
      have hθ_mid_lt1 : θ t_mid < 1 := by
        rw [← hθ1]
        exact hStrictθ htmid_Icc ⟨zero_le_one, le_rfl⟩ htmid_1
      let w_mid : ℝ := (M : ℝ) * θ t_mid
      have hw_nonneg : 0 ≤ w_mid := mul_nonneg (le_of_lt hMR_pos) (le_of_lt hθ_mid_pos)
      have hw_lt_M : w_mid < (M : ℝ) := by
        calc (M : ℝ) * θ t_mid < (M : ℝ) * 1 := mul_lt_mul_of_pos_left hθ_mid_lt1 hMR_pos
          _ = (M : ℝ) := mul_one _
      have hfl_nonneg : 0 ≤ Int.floor w_mid := Int.floor_nonneg.mpr hw_nonneg
      have hfl_lt_M : Int.floor w_mid < (M : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hw_lt_M)
      let r_nat : ℕ := (Int.floor w_mid).toNat
      have hr_int : (r_nat : ℤ) = Int.floor w_mid := Int.toNat_of_nonneg hfl_nonneg
      have hr_lt : r_nat < M := by omega
      let r : Fin M := ⟨r_nat, hr_lt⟩
      have hr_real : (r.val : ℝ) = (Int.floor w_mid : ℝ) := by
        dsimp only [r]
        exact_mod_cast hr_int
      have hw_lo : (r.val : ℝ) ≤ w_mid := by
        rw [hr_real]
        exact Int.floor_le w_mid
      have hw_hi : w_mid ≤ (r.val : ℝ) + 1 := by
        rw [hr_real]
        linarith [Int.lt_floor_add_one w_mid]
      have hθ_mid_lo : (r.val : ℝ) / (M : ℝ) ≤ θ t_mid := by
        have hdiv := div_le_div_of_nonneg_right hw_lo (le_of_lt hMR_pos)
        have hrhs : w_mid / (M : ℝ) = θ t_mid := by dsimp only [w_mid]; field_simp
        linarith
      have hθ_mid_hi : θ t_mid ≤ ((r.val : ℝ) + 1) / (M : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right hw_hi (le_of_lt hMR_pos)
        have hlhs : w_mid / (M : ℝ) = θ t_mid := by dsimp only [w_mid]; field_simp
        linarith
      let k₀ : Fin (M + 1) := ⟨r.val, by omega⟩
      let k₁ : Fin (M + 1) := ⟨r.val + 1, by omega⟩
      have hτ0_eq : θ (τ k₀) = (r.val : ℝ) / (M : ℝ) := hτ_eq k₀
      have hτ1_eq : θ (τ k₁) = ((r.val : ℝ) + 1) / (M : ℝ) := by
        rw [hτ_eq k₁]; dsimp only [k₁]; push_cast; rfl
      have hτ0_le_mid : τ k₀ ≤ t_mid := by
        rw [← hStrictθ.le_iff_le (hτ_Icc k₀) htmid_Icc, hτ0_eq]
        exact hθ_mid_lo
      have hmid_le_τ1 : t_mid ≤ τ k₁ := by
        rw [← hStrictθ.le_iff_le htmid_Icc (hτ_Icc k₁), hτ1_eq]
        exact hθ_mid_hi
      obtain ⟨hτ0_t0, ht1_τ1⟩ :=
        hMidSub (τ k₀) (hTau_in_C k₀) (τ k₁) (hTau_in_C k₁) hτ0_le_mid hmid_le_τ1
      have hθ_t0_lo : (r.val : ℝ) / (M : ℝ) ≤ θ t₀ := by
        rw [← hτ0_eq, hStrictθ.le_iff_le (hτ_Icc k₀) ht₀_Icc]
        exact hτ0_t0
      have hθ_t1_hi : θ t₁ ≤ ((r.val : ℝ) + 1) / (M : ℝ) := by
        rw [← hτ1_eq, hStrictθ.le_iff_le ht₁_Icc (hτ_Icc k₁)]
        exact ht1_τ1
      exact ⟨r, hθ_t0_lo, hθ_t1_hi⟩
    exact ⟨⟨s, hs_t0, hs_t1⟩, hSegSub, hRimSub⟩

  let y : Fin (M_sub + 1) → ℝ := fun i => θ (tCut i)
  have hy_mono : Monotone y := by
    intro i j hij
    dsimp only [y]
    rw [hStrictθ.le_iff_le (htCut_Icc i) (htCut_Icc j)]
    exact hStrictCut.monotone hij
  have hStepLookup : ∀ (k : ℕ) (a : Fin (M_sub + 1)) (u_star : ℝ)
      (hk : a.val + k + 1 ≤ M_sub),
      y a ≤ u_star →
      u_star ≤ y ⟨a.val + k + 1, by omega⟩ →
      ∃ m : Fin M_sub,
        a.val ≤ m.val ∧ m.val < a.val + k + 1 ∧
        y m.castSucc ≤ u_star ∧ u_star ≤ y m.succ := by
    intro k
    induction k with
    | zero =>
      intro a u_star hk hlo hhi
      let m : Fin M_sub := ⟨a.val, by omega⟩
      have hm_cs : m.castSucc = a := by ext; rfl
      have hm_s : m.succ = ⟨a.val + 0 + 1, by omega⟩ := by ext; simp [m]
      refine ⟨m, le_rfl, by dsimp [m]; omega, ?_, ?_⟩
      · rwa [hm_cs]
      · rwa [hm_s]
    | succ k ih =>
      intro a u_star hk hlo hhi
      let mid : Fin (M_sub + 1) := ⟨a.val + k + 1, by omega⟩
      rcases le_total u_star (y mid) with h_left | h_right
      · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := ih a u_star (by omega) hlo h_left
        exact ⟨m, hm1, by omega, hm3, hm4⟩
      · let m : Fin M_sub := ⟨a.val + k + 1, by omega⟩
        have hm_cs : m.castSucc = mid := by ext; rfl
        have hm_s : m.succ = ⟨a.val + (k + 1) + 1, by omega⟩ := by ext; dsimp [m]; omega
        refine ⟨m, by dsimp [m]; omega, by dsimp [m]; omega, ?_, ?_⟩
        · rwa [hm_cs]
        · rwa [hm_s]
  have hBetaLookup : ∀ r : Fin M, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ∃ m : Fin M_sub,
        (r.val : ℝ) / (M : ℝ) ≤ θ (tCut m.castSucc) ∧
        θ (tCut m.succ) ≤ ((r.val : ℝ) + 1) / (M : ℝ) ∧
        θ (tCut m.castSucc) ≤ ((r.val : ℝ) + β) / (M : ℝ) ∧
        ((r.val : ℝ) + β) / (M : ℝ) ≤ θ (tCut m.succ) := by
    intro r β ⟨hβ0, hβ1⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hRimHits r
    let u_star : ℝ := ((r.val : ℝ) + β) / (M : ℝ)
    let k₀ : ℕ := b.val - a.val - 1
    have hb_le : b.val ≤ M_sub := Nat.le_of_lt_succ b.isLt
    have hk₀ : a.val + k₀ + 1 ≤ M_sub := by omega
    have hb_eq : (⟨a.val + k₀ + 1, by omega⟩ : Fin (M_sub + 1)) = b := by
      ext; dsimp only; omega
    have hlo_u : y a ≤ u_star := by
      dsimp only [y, u_star]
      rw [ha]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hMR_pos)
    have hhi_u : u_star ≤ y ⟨a.val + k₀ + 1, by omega⟩ := by
      rw [hb_eq]
      dsimp only [y, u_star]
      rw [hb]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hMR_pos)
    obtain ⟨m, hma, hmb, hmlo, hmhi⟩ := hStepLookup k₀ a u_star hk₀ hlo_u hhi_u
    have ha_le_cs : a ≤ m.castSucc := hma
    have hs_le_b : m.succ ≤ b := by
      change m.val + 1 ≤ b.val
      omega
    refine ⟨m, ?_, ?_, hmlo, hmhi⟩
    · rw [← ha]; exact hy_mono ha_le_cs
    · rw [← hb]; exact hy_mono hs_le_b

  exact ⟨hStrictθ, hLoopSeg, M_sub, tCut, hMsub4, htCut0, htCutLast, hStrictCut,
    hQtrHits, hRimHits, hSubProps, hBetaLookup⟩

