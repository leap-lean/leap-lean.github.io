import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part106
import Submission.ConwayDiagram.ZeroHandle.Part153

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem torus3_bicollared_sphere_extended_schoenflies_cap : BrownSchoenflies3DProp →
    ∀ (f : R3 → Torus3),
      ContinuousOn f (closedCube3 (5 / 4) \ openCube3 (3 / 4)) →
      Set.InjOn f (closedCube3 (5 / 4) \ openCube3 (3 / 4)) →
      IsOpen (f '' (openCube3 (5 / 4) \ closedCube3 (3 / 4))) →
      ∃ (E_cap U_cap : Set R3) (r_cap : ℝ) (B_cap B_cap_inv : R3 → R3),
        (r_cap = 3 / 4 ∨ r_cap = 5 / 4) ∧
        IsCompact E_cap ∧
        IsOpen U_cap ∧
        IsOpen (torus3Proj '' U_cap) ∧
        Set.InjOn torus3Proj E_cap ∧
        ContinuousOn B_cap (closedCube3 1) ∧
        ContinuousOn B_cap_inv E_cap ∧
        Set.MapsTo B_cap (closedCube3 1) E_cap ∧
        Set.MapsTo B_cap_inv E_cap (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, B_cap_inv (B_cap x) = x) ∧
        (∀ y ∈ E_cap, B_cap (B_cap_inv y) = y) ∧
        B_cap '' openCube3 1 = U_cap ∧
        B_cap '' (closedCube3 1 \ openCube3 1) = E_cap \ U_cap ∧
        torus3Proj '' (E_cap \ U_cap) = f '' (closedCube3 r_cap \ openCube3 r_cap) ∧
        f '' (openCube3 (5 / 4) \ closedCube3 (3 / 4)) ⊆ torus3Proj '' U_cap :=
by
  classical
  intro hBrown f hCont_f hInj_f hOpen_f

  
  
  
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hc1 : IsCoveringMap q1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hCont_q1 : Continuous q1 := continuous_quot_mk
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]

  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] (g₀ g₁ g₂ : α → ℝ),
      Continuous g₀ → Continuous g₁ → Continuous g₂ →
      Continuous (fun u => BraidClosure.mkR3 (g₀ u) (g₁ u) (g₂ u)) := by
    intro α _ g₀ g₁ g₂ h0 h1 h2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa [BraidClosure.mkR3] using h0
    · simpa [BraidClosure.mkR3] using h1
    · simpa [BraidClosure.mkR3] using h2

  have hCont_of_univ : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
      {g : α → β}, ContinuousOn g Set.univ → Continuous g := by
    intro α β _ _ g hg
    rw [continuousOn_iff_continuous_domRestrict] at hg
    exact hg.comp (continuous_id.subtype_mk fun x => Set.mem_univ x)

  let supNorm3 : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
  have hCont_sup : Continuous supNorm3 :=
    (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
  have hSup_nonneg : ∀ x : R3, 0 ≤ supNorm3 x :=
    fun x => le_trans (abs_nonneg (x 0)) (le_max_left _ _)
  have hCoord_le_sup : ∀ (x : R3) (i : Fin 3), |x i| ≤ supNorm3 x := by
    intro x i
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)

  have hClosedCube_iff : ∀ (B : ℝ) (x : R3), x ∈ closedCube3 B ↔ supNorm3 x ≤ B := by
    intro B x
    constructor
    · intro hx
      exact max_le (hx 0) (max_le (hx 1) (hx 2))
    · intro h i
      exact le_trans (hCoord_le_sup x i) h

  have hOpenCube_iff : ∀ (B : ℝ) (x : R3), x ∈ openCube3 B ↔ supNorm3 x < B := by
    intro B x
    constructor
    · intro hx
      exact max_lt (hx 0) (max_lt (hx 1) (hx 2))
    · intro h i
      exact lt_of_le_of_lt (hCoord_le_sup x i) h

  have hSphere_iff : ∀ (B : ℝ) (x : R3),
      x ∈ closedCube3 B \ openCube3 B ↔ supNorm3 x = B := by
    intro B x
    rw [Set.mem_diff, hClosedCube_iff, hOpenCube_iff, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩

  have hSup_smul : ∀ (c : ℝ) (x : R3), 0 ≤ c → supNorm3 (c • x) = c * supNorm3 x := by
    intro c x hc
    dsimp only [supNorm3]
    have hsm : ∀ i : Fin 3, |(c • x) i| = c * |x i| := by
      intro i
      change |c * x i| = c * |x i|
      rw [abs_mul, abs_of_nonneg hc]
    rw [hsm 0, hsm 1, hsm 2, ← mul_max_of_nonneg _ _ hc, ← mul_max_of_nonneg _ _ hc]

  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = {x : R3 | supNorm3 x < B} := Set.ext (hOpenCube_iff B)
    rw [hEq]
    exact isOpen_lt hCont_sup continuous_const

  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = {x : R3 | supNorm3 x ≤ B} := Set.ext (hClosedCube_iff B)
    rw [hEq]
    exact isClosed_le hCont_sup continuous_const

  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M))
      (hClosedCube B) ?_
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
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hConvLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ c → a ≤ d →
      a ≤ α * c + β * d := by
    intro α β a c d hα hβ hαβ hc hd
    calc a = (α + β) * a := by rw [hαβ, one_mul]
      _ = α * a + β * a := by ring
      _ ≤ α * c + β * d :=
        add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)

  have hConvHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c ≤ b → d ≤ b →
      α * c + β * d ≤ b := by
    intro α β b c d hα hβ hαβ hc hd
    calc α * c + β * d
        ≤ α * b + β * b :=
          add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
      _ = (α + β) * b := by ring
      _ = b := by rw [hαβ, one_mul]

  have hBoxConv : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
      Convex ℝ {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
    intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
    rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
    rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
    exact ⟨hConvLo hα hβ hαβ hx0a hy0a, hConvHi hα hβ hαβ hx0b hy0b,
      hConvLo hα hβ hαβ hx1a hy1a, hConvHi hα hβ hαβ hx1b hy1b,
      hConvLo hα hβ hαβ hx2a hy2a, hConvHi hα hβ hαβ hx2b hy2b⟩

  let S_1 : Set R3 := closedCube3 1 \ openCube3 1
  have hPre_S1 : IsPreconnected S_1 := by
    let F_0p : Set R3 := {x | (1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1}
    let F_1p : Set R3 := {x | -(1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 ∧ 1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1}
    let F_2p : Set R3 := {x | -(1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 2 ∧ x 2 ≤ 1}
    let F_0m : Set R3 := {x | -(1 : ℝ) ≤ x 0 ∧ x 0 ≤ -1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1}
    let F_1m : Set R3 := {x | -(1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ -1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1}
    let F_2m : Set R3 := {x | -(1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ -1}
    have hP0p : IsPreconnected F_0p := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP1p : IsPreconnected F_1p := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP2p : IsPreconnected F_2p := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP0m : IsPreconnected F_0m := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP1m : IsPreconnected F_1m := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP2m : IsPreconnected F_2m := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPos12 : IsPreconnected (F_0p ∪ F_1p) := by
      refine hP0p.union (BraidClosure.mkR3 1 1 1) ?_ ?_ hP1p
      · simp [F_0p, BraidClosure.mkR3]
      · simp [F_1p, BraidClosure.mkR3]
    have hPos : IsPreconnected ((F_0p ∪ F_1p) ∪ F_2p) := by
      refine hPos12.union (BraidClosure.mkR3 1 1 1) ?_ ?_ hP2p
      · left; simp [F_0p, BraidClosure.mkR3]
      · simp [F_2p, BraidClosure.mkR3]
    have hNeg12 : IsPreconnected (F_0m ∪ F_1m) := by
      refine hP0m.union (BraidClosure.mkR3 (-1) (-1) (-1)) ?_ ?_ hP1m
      · simp [F_0m, BraidClosure.mkR3]
      · simp [F_1m, BraidClosure.mkR3]
    have hNeg : IsPreconnected ((F_0m ∪ F_1m) ∪ F_2m) := by
      refine hNeg12.union (BraidClosure.mkR3 (-1) (-1) (-1)) ?_ ?_ hP2m
      · left; simp [F_0m, BraidClosure.mkR3]
      · simp [F_2m, BraidClosure.mkR3]
    have hAll : IsPreconnected (((F_0p ∪ F_1p) ∪ F_2p) ∪ ((F_0m ∪ F_1m) ∪ F_2m)) := by
      refine hPos.union (BraidClosure.mkR3 1 (-1) 1) ?_ ?_ hNeg
      · left; left; simp [F_0p, BraidClosure.mkR3]
      · left; right; simp [F_1m, BraidClosure.mkR3]
    have hEqS1 : S_1 = (((F_0p ∪ F_1p) ∪ F_2p) ∪ ((F_0m ∪ F_1m) ∪ F_2m)) := by
      ext x
      rw [show x ∈ S_1 ↔ supNorm3 x = 1 from hSphere_iff 1 x]
      simp only [supNorm3, F_0p, F_1p, F_2p, F_0m, F_1m, F_2m, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · intro hx
        have h0_le : |x 0| ≤ 1 := by rw [← hx]; exact le_max_left _ _
        have h12_le : max (|x 1|) (|x 2|) ≤ 1 := by rw [← hx]; exact le_max_right _ _
        have h1_le : |x 1| ≤ 1 := le_trans (le_max_left _ _) h12_le
        have h2_le : |x 2| ≤ 1 := le_trans (le_max_right _ _) h12_le
        rcases abs_le.mp h0_le with ⟨h0a, h0b⟩
        rcases abs_le.mp h1_le with ⟨h1a, h1b⟩
        rcases abs_le.mp h2_le with ⟨h2a, h2b⟩
        have hge : 1 ≤ max (|x 0|) (max (|x 1|) (|x 2|)) := ge_of_eq hx
        rcases le_max_iff.mp hge with h0_big | h12_big
        · rcases le_abs.mp h0_big with hp | hm
          · left; left; left; exact ⟨hp, h0b, h1a, h1b, h2a, h2b⟩
          · right; left; left; exact ⟨h0a, by linarith, h1a, h1b, h2a, h2b⟩
        · rcases le_max_iff.mp h12_big with h1_big | h2_big
          · rcases le_abs.mp h1_big with hp | hm
            · left; left; right; exact ⟨h0a, h0b, hp, h1b, h2a, h2b⟩
            · right; left; right; exact ⟨h0a, h0b, h1a, by linarith, h2a, h2b⟩
          · rcases le_abs.mp h2_big with hp | hm
            · left; right; exact ⟨h0a, h0b, h1a, h1b, hp, h2b⟩
            · right; right; exact ⟨h0a, h0b, h1a, h1b, h2a, by linarith⟩
      · intro hx
        rcases hx with (((h | h) | h) | ((h | h) | h))
        · rcases h with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact le_antisymm
            (max_le (abs_le.mpr ⟨by linarith, h0b⟩)
              (max_le (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨h2a, h2b⟩)))
            (le_trans (by linarith [le_abs_self (x 0)]) (le_max_left _ _))
        · rcases h with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact le_antisymm
            (max_le (abs_le.mpr ⟨h0a, h0b⟩)
              (max_le (abs_le.mpr ⟨by linarith, h1b⟩) (abs_le.mpr ⟨h2a, h2b⟩)))
            (le_trans (by linarith [le_abs_self (x 1)])
              (le_trans (le_max_left _ _) (le_max_right _ _)))
        · rcases h with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact le_antisymm
            (max_le (abs_le.mpr ⟨h0a, h0b⟩)
              (max_le (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨by linarith, h2b⟩)))
            (le_trans (by linarith [le_abs_self (x 2)])
              (le_trans (le_max_right _ _) (le_max_right _ _)))
        · rcases h with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact le_antisymm
            (max_le (abs_le.mpr ⟨h0a, by linarith⟩)
              (max_le (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨h2a, h2b⟩)))
            (le_trans (by linarith [neg_le_abs (x 0)]) (le_max_left _ _))
        · rcases h with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact le_antisymm
            (max_le (abs_le.mpr ⟨h0a, h0b⟩)
              (max_le (abs_le.mpr ⟨h1a, by linarith⟩) (abs_le.mpr ⟨h2a, h2b⟩)))
            (le_trans (by linarith [neg_le_abs (x 1)])
              (le_trans (le_max_left _ _) (le_max_right _ _)))
        · rcases h with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          exact le_antisymm
            (max_le (abs_le.mpr ⟨h0a, h0b⟩)
              (max_le (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨h2a, by linarith⟩)))
            (le_trans (by linarith [neg_le_abs (x 2)])
              (le_trans (le_max_right _ _) (le_max_right _ _)))
    rw [hEqS1]
    exact hAll

  have hPre_shell : ∀ I : Set ℝ, I ⊆ Set.Ioi (0 : ℝ) → IsPreconnected I →
      IsPreconnected {x : R3 | supNorm3 x ∈ I} := by
    intro I hI_pos hPre_I
    have hEq_sh : {x : R3 | supNorm3 x ∈ I} =
        (fun p : R3 × ℝ => p.2 • p.1) '' (S_1 ×ˢ I) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_prod]
      constructor
      · intro hx
        have hr_pos : 0 < supNorm3 x := hI_pos hx
        have hr_ne : supNorm3 x ≠ 0 := ne_of_gt hr_pos
        refine ⟨((supNorm3 x)⁻¹ • x, supNorm3 x), ⟨?_, hx⟩, ?_⟩
        · change (supNorm3 x)⁻¹ • x ∈ closedCube3 1 \ openCube3 1
          rw [hSphere_iff, hSup_smul _ _ (inv_nonneg.mpr (le_of_lt hr_pos)),
            inv_mul_cancel₀ hr_ne]
        · dsimp only
          rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
      · rintro ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
        dsimp only
        have hr_pos : 0 < r := hI_pos hr
        have hu_eq : supNorm3 u = 1 := (hSphere_iff 1 u).mp hu
        rw [hSup_smul r u (le_of_lt hr_pos), hu_eq, mul_one]
        exact hr
    rw [hEq_sh]
    exact (hPre_S1.prod hPre_I).image _ (continuous_snd.smul continuous_fst).continuousOn

  let fin3ToProd3 : (Fin 3 → ℝ) ≃ₜ ℝ × ℝ × ℝ := {
    toFun := fun g => (g 0, g 1, g 2)
    invFun := fun p => ![p.1, p.2.1, p.2.2]
    left_inv := fun g => by
      ext i
      fin_cases i <;> rfl
    right_inv := fun ⟨a, b, c⟩ => rfl
    continuous_toFun :=
      (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
    continuous_invFun := continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd
  }

  have hTorus3Proj_eq : torus3Proj =
      (Prod.map q1 (Prod.map q1 q1)) ∘ fin3ToProd3 ∘
        (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)) := by
    funext x
    rfl

  have hOpenMap_q1 : IsOpenMap q1 := QuotientAddGroup.isOpenMap_coe
  have hOpenMap_torus3Proj : IsOpenMap torus3Proj := by
    rw [hTorus3Proj_eq]
    exact (hOpenMap_q1.prodMap (hOpenMap_q1.prodMap hOpenMap_q1)).comp
      (fin3ToProd3.isOpenMap.comp (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isOpenMap)

  have hCont_torus3Proj : Continuous torus3Proj :=
    (hCont_q1.comp (hCont_coord 0)).prodMk
      ((hCont_q1.comp (hCont_coord 1)).prodMk (hCont_q1.comp (hCont_coord 2)))

  have hProj_add : ∀ x y : R3, torus3Proj (x + y) = torus3Proj x + torus3Proj y :=
    fun x y => Prod.ext (QuotientAddGroup.mk_add _ (x 0) (y 0))
      (Prod.ext (QuotientAddGroup.mk_add _ (x 1) (y 1)) (QuotientAddGroup.mk_add _ (x 2) (y 2)))

  have hProj_sub : ∀ x y : R3, torus3Proj (x - y) = torus3Proj x - torus3Proj y :=
    fun x y => Prod.ext (QuotientAddGroup.mk_sub _ (x 0) (y 0))
      (Prod.ext (QuotientAddGroup.mk_sub _ (x 1) (y 1)) (QuotientAddGroup.mk_sub _ (x 2) (y 2)))

  have hq1_int : ∀ n : ℤ, q1 (n : ℝ) = 0 := by
    intro n
    rw [show (q1 : ℝ → AddCircle (1 : ℝ)) = QuotientAddGroup.mk from rfl,
      AddCircle.coe_eq_zero_iff (1 : ℝ)]
    exact ⟨n, by simp [zsmul_eq_mul]⟩

  have hq1_eq_zero : ∀ u : ℝ, q1 u = 0 → ∃ n : ℤ, u = (n : ℝ) := by
    intro u hu
    rcases (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hu with ⟨n, hn⟩
    exact ⟨n, by simpa [zsmul_eq_mul] using hn.symm⟩

  let shift : ℤ × ℤ × ℤ → R3 := fun k =>
    BraidClosure.mkR3 (k.1 : ℝ) (k.2.1 : ℝ) (k.2.2 : ℝ)

  have hProj_shift : ∀ k : ℤ × ℤ × ℤ, torus3Proj (shift k) = 0 := by
    intro k
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change q1 ((shift k) 0) = 0
      rw [hmk0]; exact hq1_int k.1
    · change q1 ((shift k) 1) = 0
      rw [hmk1]; exact hq1_int k.2.1
    · change q1 ((shift k) 2) = 0
      rw [hmk2]; exact hq1_int k.2.2

  have hProj_eq_zero_shift : ∀ z : R3, torus3Proj z = 0 → ∃ k : ℤ × ℤ × ℤ, z = shift k := by
    intro z hz
    have hz0 : q1 (z 0) = 0 := congrArg Prod.fst hz
    have hz1 : q1 (z 1) = 0 := congrArg (Prod.fst ∘ Prod.snd) hz
    have hz2 : q1 (z 2) = 0 := congrArg (Prod.snd ∘ Prod.snd) hz
    obtain ⟨n₀, hn₀⟩ := hq1_eq_zero (z 0) hz0
    obtain ⟨n₁, hn₁⟩ := hq1_eq_zero (z 1) hz1
    obtain ⟨n₂, hn₂⟩ := hq1_eq_zero (z 2) hz2
    refine ⟨(n₀, n₁, n₂), ?_⟩
    ext i
    fin_cases i
    · simpa [shift, BraidClosure.mkR3] using hn₀
    · simpa [shift, BraidClosure.mkR3] using hn₁
    · simpa [shift, BraidClosure.mkR3] using hn₂

  have hShift_eq_zero : ∀ k : ℤ × ℤ × ℤ, shift k = 0 ↔ k = (0, 0, 0) := by
    intro ⟨k₀, k₁, k₂⟩
    constructor
    · intro h
      have hk0 : (k₀ : ℝ) = 0 := by
        have h0 : (shift (k₀, k₁, k₂)) 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h
        simpa [shift, BraidClosure.mkR3] using h0
      have hk1 : (k₁ : ℝ) = 0 := by
        have h1 : (shift (k₀, k₁, k₂)) 1 = (0 : R3) 1 := congrArg (fun v : R3 => v 1) h
        simpa [shift, BraidClosure.mkR3] using h1
      have hk2 : (k₂ : ℝ) = 0 := by
        have h2 : (shift (k₀, k₁, k₂)) 2 = (0 : R3) 2 := congrArg (fun v : R3 => v 2) h
        simpa [shift, BraidClosure.mkR3] using h2
      have hk0' : k₀ = 0 := Int.cast_eq_zero.mp hk0
      have hk1' : k₁ = 0 := Int.cast_eq_zero.mp hk1
      have hk2' : k₂ = 0 := Int.cast_eq_zero.mp hk2
      subst hk0'; subst hk1'; subst hk2'
      rfl
    · intro h
      rw [h]
      ext i
      fin_cases i <;> simp [shift, BraidClosure.mkR3]

  
  
  
  let C_54 : Set R3 := closedCube3 (5 / 4) \ openCube3 (3 / 4)
  let O_54 : Set R3 := openCube3 (5 / 4) \ closedCube3 (3 / 4)

  have hC54_iff : ∀ x : R3, x ∈ C_54 ↔ 3 / 4 ≤ supNorm3 x ∧ supNorm3 x ≤ 5 / 4 := by
    intro x
    change x ∈ closedCube3 (5 / 4) \ openCube3 (3 / 4) ↔ _
    rw [Set.mem_diff, hClosedCube_iff, hOpenCube_iff, not_lt]
    exact and_comm

  have hO54_iff : ∀ x : R3, x ∈ O_54 ↔ 3 / 4 < supNorm3 x ∧ supNorm3 x < 5 / 4 := by
    intro x
    change x ∈ openCube3 (5 / 4) \ closedCube3 (3 / 4) ↔ _
    rw [Set.mem_diff, hOpenCube_iff, hClosedCube_iff, not_le]
    exact and_comm

  have hO54_sub_C54 : O_54 ⊆ C_54 := by
    intro x hx
    rw [hC54_iff]
    rcases (hO54_iff x).mp hx with ⟨hlo, hhi⟩
    exact ⟨le_of_lt hlo, le_of_lt hhi⟩

  have hComp_C54 : IsCompact C_54 :=
    (hCompactCube (5 / 4)).diff (hOpenCube (3 / 4))
  have hClosed_C54 : IsClosed C_54 := hComp_C54.isClosed

  let H_plus : Set R3 := {x : R3 | x ∈ C_54 ∧ 0 ≤ x 2}
  let H_minus : Set R3 := {x : R3 | x ∈ C_54 ∧ x 2 ≤ 0}
  have hClosed_Hplus : IsClosed H_plus :=
    hClosed_C54.inter (isClosed_le continuous_const (hCont_coord 2))
  have hClosed_Hminus : IsClosed H_minus :=
    hClosed_C54.inter (isClosed_le (hCont_coord 2) continuous_const)
  have hUnion_H : C_54 = H_plus ∪ H_minus := by
    ext x
    simp only [H_plus, H_minus, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hx
      rcases le_total 0 (x 2) with hpos | hneg
      · exact Or.inl ⟨hx, hpos⟩
      · exact Or.inr ⟨hx, hneg⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

  let p_plus : R3 := BraidClosure.mkR3 0 0 1
  have hp_plus_sup : supNorm3 p_plus = 1 := by
    dsimp [supNorm3, p_plus]
    rw [hmk0, hmk1, hmk2]
    norm_num
  have hp_plus_H : p_plus ∈ H_plus := by
    refine ⟨(hC54_iff p_plus).mpr ⟨by linarith [hp_plus_sup], by linarith [hp_plus_sup]⟩, ?_⟩
    dsimp [p_plus]; rw [hmk2]; norm_num

  let u_norm : R3 → R3 := fun x => (supNorm3 x)⁻¹ • x
  let w_plus : ℝ → R3 → R3 := fun t x => (1 - t) • p_plus + t • u_norm x
  let h_plus : ℝ → R3 → R3 := fun t x =>
    (((1 - t) + t * supNorm3 x) / supNorm3 (w_plus t x)) • w_plus t x

  have hw_plus_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ H_plus,
      1 / 2 ≤ supNorm3 (w_plus t x) := by
    rintro t ⟨ht0, ht1⟩ x ⟨hx_C, hx2⟩
    rcases (hC54_iff x).mp hx_C with ⟨hr_lo, _⟩
    have hr_pos : 0 < supNorm3 x := by linarith
    have hr_ne : supNorm3 x ≠ 0 := ne_of_gt hr_pos
    have hu_sup : supNorm3 (u_norm x) = 1 := by
      dsimp [u_norm]
      rw [hSup_smul _ _ (inv_nonneg.mpr (le_of_lt hr_pos)), inv_mul_cancel₀ hr_ne]
    have hu2_nonneg : 0 ≤ u_norm x 2 :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt hr_pos)) hx2
    by_cases ht_half : t ≤ 1 / 2
    · have hw2 : (w_plus t x) 2 = (1 - t) + t * (u_norm x 2) := by
        change (1 - t) * p_plus 2 + t * u_norm x 2 = _
        rw [hmk2]; ring
      have hw2_ge : 1 / 2 ≤ (w_plus t x) 2 := by
        rw [hw2]; nlinarith
      exact le_trans (le_trans hw2_ge (le_abs_self _)) (hCoord_le_sup (w_plus t x) 2)
    · push_neg at ht_half
      have hge1 : 1 ≤ max (|u_norm x 0|) (max (|u_norm x 1|) (|u_norm x 2|)) := ge_of_eq hu_sup
      rcases le_max_iff.mp hge1 with h0_big | h12_big
      · have h0_eq : |u_norm x 0| = 1 :=
          le_antisymm (le_trans (hCoord_le_sup (u_norm x) 0) (le_of_eq hu_sup)) h0_big
        have hw0 : |(w_plus t x) 0| = t := by
          change |(1 - t) * p_plus 0 + t * u_norm x 0| = t
          rw [hmk0, mul_zero, zero_add, abs_mul, abs_of_nonneg ht0, h0_eq, mul_one]
        exact le_trans (by linarith : (1 / 2 : ℝ) ≤ |(w_plus t x) 0|)
          (hCoord_le_sup (w_plus t x) 0)
      · rcases le_max_iff.mp h12_big with h1_big | h2_big
        · have h1_eq : |u_norm x 1| = 1 :=
            le_antisymm (le_trans (hCoord_le_sup (u_norm x) 1) (le_of_eq hu_sup)) h1_big
          have hw1 : |(w_plus t x) 1| = t := by
            change |(1 - t) * p_plus 1 + t * u_norm x 1| = t
            rw [hmk1, mul_zero, zero_add, abs_mul, abs_of_nonneg ht0, h1_eq, mul_one]
          exact le_trans (by linarith : (1 / 2 : ℝ) ≤ |(w_plus t x) 1|)
            (hCoord_le_sup (w_plus t x) 1)
        · have h2_eq : |u_norm x 2| = 1 :=
            le_antisymm (le_trans (hCoord_le_sup (u_norm x) 2) (le_of_eq hu_sup)) h2_big
          have hu2_eq : u_norm x 2 = 1 := by
            rwa [abs_of_nonneg hu2_nonneg] at h2_eq
          have hw2 : (w_plus t x) 2 = 1 := by
            change (1 - t) * p_plus 2 + t * u_norm x 2 = 1
            rw [hmk2, hu2_eq]; ring
          exact le_trans (by rw [hw2]; norm_num : (1 / 2 : ℝ) ≤ |(w_plus t x) 2|)
            (hCoord_le_sup (w_plus t x) 2)

  have hh_plus_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ H_plus, h_plus t x ∈ H_plus := by
    rintro t ⟨ht0, ht1⟩ x ⟨hx_C, hx2⟩
    have hw_ge : 1 / 2 ≤ supNorm3 (w_plus t x) := hw_plus_bound t ⟨ht0, ht1⟩ x ⟨hx_C, hx2⟩
    have hden_pos : 0 < supNorm3 (w_plus t x) := by linarith
    have hden_ne : supNorm3 (w_plus t x) ≠ 0 := ne_of_gt hden_pos
    rcases (hC54_iff x).mp hx_C with ⟨hr_lo, hr_hi⟩
    have hnum_lo : 3 / 4 ≤ (1 - t) + t * supNorm3 x := by nlinarith
    have hnum_hi : (1 - t) + t * supNorm3 x ≤ 5 / 4 := by nlinarith
    have hcoef_nonneg : 0 ≤ ((1 - t) + t * supNorm3 x) / supNorm3 (w_plus t x) :=
      div_nonneg (by linarith) (le_of_lt hden_pos)
    refine ⟨(hC54_iff _).mpr ?_, ?_⟩
    · dsimp [h_plus]
      rw [hSup_smul _ _ hcoef_nonneg, div_mul_cancel₀ _ hden_ne]
      exact ⟨hnum_lo, hnum_hi⟩
    · have hu2_nonneg : 0 ≤ u_norm x 2 :=
        mul_nonneg (inv_nonneg.mpr (by linarith)) hx2
      have hw2_nonneg : 0 ≤ (w_plus t x) 2 := by
        change 0 ≤ (1 - t) * p_plus 2 + t * u_norm x 2
        rw [hmk2]
        nlinarith
      exact mul_nonneg hcoef_nonneg hw2_nonneg

  have hh_plus_zero : ∀ x : R3, h_plus 0 x = p_plus := by
    intro x
    have hw0 : w_plus 0 x = p_plus := by
      dsimp [w_plus]; simp
    dsimp [h_plus]
    rw [hw0, hp_plus_sup]
    norm_num

  have hh_plus_one : ∀ x ∈ H_plus, h_plus 1 x = x := by
    rintro x ⟨hx_C, _⟩
    rcases (hC54_iff x).mp hx_C with ⟨hr_lo, _⟩
    have hr_pos : 0 < supNorm3 x := by linarith
    have hr_ne : supNorm3 x ≠ 0 := ne_of_gt hr_pos
    have hw1 : w_plus 1 x = (supNorm3 x)⁻¹ • x := by
      dsimp [w_plus, u_norm]; simp
    have hw1_sup : supNorm3 (w_plus 1 x) = 1 := by
      rw [hw1, hSup_smul _ _ (inv_nonneg.mpr (le_of_lt hr_pos)), inv_mul_cancel₀ hr_ne]
    dsimp [h_plus]
    rw [hw1_sup, hw1]
    have hnum1 : ((1 - (1 : ℝ)) + 1 * supNorm3 x) / 1 = supNorm3 x := by ring
    rw [hnum1, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]

  have hCont_hplus_sub : Continuous (fun p : ↥unitInterval × ↥H_plus =>
      h_plus (p.1 : ℝ) p.2.1) := by
    have hCont_t : Continuous (fun p : ↥unitInterval × ↥H_plus => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hCont_x : Continuous (fun p : ↥unitInterval × ↥H_plus => p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hSup_x_ne : ∀ p : ↥unitInterval × ↥H_plus, supNorm3 p.2.1 ≠ 0 := by
      intro p
      rcases (hC54_iff p.2.1).mp p.2.2.1 with ⟨hr_lo, _⟩
      linarith
    have hCont_u : Continuous (fun p : ↥unitInterval × ↥H_plus => u_norm p.2.1) :=
      ((hCont_sup.comp hCont_x).inv₀ hSup_x_ne).smul hCont_x
    have hCont_w : Continuous (fun p : ↥unitInterval × ↥H_plus => w_plus (p.1 : ℝ) p.2.1) :=
      ((continuous_const.sub hCont_t).smul continuous_const).add (hCont_t.smul hCont_u)
    have hSup_w_ne : ∀ p : ↥unitInterval × ↥H_plus, supNorm3 (w_plus (p.1 : ℝ) p.2.1) ≠ 0 := by
      intro p
      have hw_ge := hw_plus_bound (p.1 : ℝ) p.1.2 p.2.1 p.2.2
      linarith
    exact (((continuous_const.sub hCont_t).add
      (hCont_t.mul (hCont_sup.comp hCont_x))).div
      (hCont_sup.comp hCont_w) hSup_w_ne).smul hCont_w

  let R_Z : R3 → R3 := fun x => BraidClosure.mkR3 (x 0) (x 1) (-x 2)
  have hCont_RZ : Continuous R_Z :=
    hCont_mkR3 _ _ _ (hCont_coord 0) (hCont_coord 1) (hCont_coord 2).neg
  have hRZ_invol : ∀ x : R3, R_Z (R_Z x) = x := by
    intro x
    ext i
    fin_cases i <;> simp [R_Z, BraidClosure.mkR3]
  have hSup_RZ : ∀ x : R3, supNorm3 (R_Z x) = supNorm3 x := by
    intro x
    dsimp [supNorm3, R_Z]
    rw [hmk0, hmk1, hmk2, abs_neg]
  have hRZ_maps : ∀ x ∈ H_minus, R_Z x ∈ H_plus := by
    rintro x ⟨hx_C, hx2⟩
    refine ⟨(hC54_iff _).mpr ?_, ?_⟩
    · rw [hSup_RZ]
      exact (hC54_iff x).mp hx_C
    · dsimp [R_Z]; rw [hmk2]; linarith

  let p_minus : R3 := R_Z p_plus
  have hp_minus_H : p_minus ∈ H_minus := by
    refine ⟨(hC54_iff _).mpr ?_, ?_⟩
    · dsimp [p_minus]; rw [hSup_RZ, hp_plus_sup]; exact ⟨by norm_num, by norm_num⟩
    · dsimp [p_minus, R_Z, p_plus]; rw [hmk2, hmk2]; norm_num

  let h_minus : ℝ → R3 → R3 := fun t x => R_Z (h_plus t (R_Z x))
  have hh_minus_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ H_minus, h_minus t x ∈ H_minus := by
    intro t ht x hx
    obtain ⟨hC, hz⟩ := hh_plus_mem t ht (R_Z x) (hRZ_maps x hx)
    refine ⟨(hC54_iff _).mpr ?_, ?_⟩
    · dsimp [h_minus]; rw [hSup_RZ]; exact (hC54_iff _).mp hC
    · dsimp [h_minus, R_Z]; rw [hmk2]; linarith
  have hh_minus_zero : ∀ x : R3, h_minus 0 x = p_minus := by
    intro x; dsimp [h_minus, p_minus]; rw [hh_plus_zero]
  have hh_minus_one : ∀ x ∈ H_minus, h_minus 1 x = x := by
    intro x hx
    dsimp [h_minus]
    rw [hh_plus_one (R_Z x) (hRZ_maps x hx), hRZ_invol]
  have hCont_hminus_sub : Continuous (fun p : ↥unitInterval × ↥H_minus =>
      h_minus (p.1 : ℝ) p.2.1) := by
    have hMap : Continuous (fun p : ↥unitInterval × ↥H_minus =>
        (p.1, (⟨R_Z p.2.1, hRZ_maps p.2.1 p.2.2⟩ : ↥H_plus))) :=
      continuous_fst.prodMk ((hCont_RZ.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
    exact hCont_RZ.comp (hCont_hplus_sub.comp hMap)

  let projTorus : Fin 3 → Torus3 → AddCircle (1 : ℝ) := fun i p =>
    match i.val with
    | 0 => p.1
    | 1 => p.2.1
    | _ => p.2.2
  have hCont_projTorus : ∀ i : Fin 3, Continuous (projTorus i) := by
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd

  obtain ⟨zp0, hzp0⟩ := QuotientAddGroup.mk_surjective (f p_plus).1
  obtain ⟨zp1, hzp1⟩ := QuotientAddGroup.mk_surjective (f p_plus).2.1
  obtain ⟨zp2, hzp2⟩ := QuotientAddGroup.mk_surjective (f p_plus).2.2
  let z_plus : Fin 3 → ℝ := ![zp0, zp1, zp2]
  have hz_plus_proj : ∀ i : Fin 3, q1 (z_plus i) = projTorus i (f p_plus) := by
    intro i
    fin_cases i
    · exact hzp0
    · exact hzp1
    · exact hzp2

  obtain ⟨zm0, hzm0⟩ := QuotientAddGroup.mk_surjective (f p_minus).1
  obtain ⟨zm1, hzm1⟩ := QuotientAddGroup.mk_surjective (f p_minus).2.1
  obtain ⟨zm2, hzm2⟩ := QuotientAddGroup.mk_surjective (f p_minus).2.2
  let z_minus : Fin 3 → ℝ := ![zm0, zm1, zm2]
  have hz_minus_proj : ∀ i : Fin 3, q1 (z_minus i) = projTorus i (f p_minus) := by
    intro i
    fin_cases i
    · exact hzm0
    · exact hzm1
    · exact hzm2

  have hCont_fhplus : Continuous (fun p : ↥unitInterval × ↥H_plus =>
      f (h_plus (p.1 : ℝ) p.2.1)) :=
    hCont_of_univ
      (hCont_f.comp hCont_hplus_sub.continuousOn
        (fun p _ => (hh_plus_mem (p.1 : ℝ) p.1.2 p.2.1 p.2.2).1))

  let H_cov_plus : Fin 3 → C(↥unitInterval × ↥H_plus, AddCircle (1 : ℝ)) := fun i =>
    ⟨fun p => projTorus i (f (h_plus (p.1 : ℝ) p.2.1)), (hCont_projTorus i).comp hCont_fhplus⟩
  have hHcov_plus_zero : ∀ (i : Fin 3) (x : ↥H_plus),
      H_cov_plus i (0, x) = q1 (ContinuousMap.const ↥H_plus (z_plus i) x) := by
    intro i x
    change projTorus i (f (h_plus 0 x.1)) = q1 (z_plus i)
    rw [hh_plus_zero, hz_plus_proj i]

  let H_lift_plus : Fin 3 → C(↥unitInterval × ↥H_plus, ℝ) := fun i =>
    hc1.liftHomotopy (H_cov_plus i) (ContinuousMap.const ↥H_plus (z_plus i)) (hHcov_plus_zero i)

  let g_plus_sub : ↥H_plus → R3 := fun x =>
    BraidClosure.mkR3
      (H_lift_plus 0 (1, x))
      (H_lift_plus 1 (1, x))
      (H_lift_plus 2 (1, x))
  have hCont_gplus_sub : Continuous g_plus_sub :=
    hCont_mkR3 _ _ _
      ((H_lift_plus 0).continuous.comp (continuous_const.prodMk continuous_id))
      ((H_lift_plus 1).continuous.comp (continuous_const.prodMk continuous_id))
      ((H_lift_plus 2).continuous.comp (continuous_const.prodMk continuous_id))
  have hgplus_proj : ∀ x : ↥H_plus, torus3Proj (g_plus_sub x) = f x.1 := by
    intro x
    have hl0 := congr_fun (hc1.liftHomotopy_lifts (H_cov_plus 0) _ (hHcov_plus_zero 0)) (1, x)
    have hl1 := congr_fun (hc1.liftHomotopy_lifts (H_cov_plus 1) _ (hHcov_plus_zero 1)) (1, x)
    have hl2 := congr_fun (hc1.liftHomotopy_lifts (H_cov_plus 2) _ (hHcov_plus_zero 2)) (1, x)
    change (q1 ((g_plus_sub x) 0), q1 ((g_plus_sub x) 1), q1 ((g_plus_sub x) 2)) = f x.1
    dsimp only [g_plus_sub]
    rw [hmk0, hmk1, hmk2]
    change (q1 (H_lift_plus 0 (1, x)), q1 (H_lift_plus 1 (1, x)), q1 (H_lift_plus 2 (1, x))) = f x.1
    rw [show q1 (H_lift_plus 0 (1, x)) = H_cov_plus 0 (1, x) from hl0,
        show q1 (H_lift_plus 1 (1, x)) = H_cov_plus 1 (1, x) from hl1,
        show q1 (H_lift_plus 2 (1, x)) = H_cov_plus 2 (1, x) from hl2]
    change (projTorus 0 (f (h_plus 1 x.1)), projTorus 1 (f (h_plus 1 x.1)),
      projTorus 2 (f (h_plus 1 x.1))) = f x.1
    rw [hh_plus_one x.1 x.2]
    rcases f x.1 with ⟨a, b, c⟩
    rfl

  let e_plus : R3 → R3 := fun x => if hx : x ∈ H_plus then g_plus_sub ⟨x, hx⟩ else 0
  have hCont_eplus : ContinuousOn e_plus H_plus := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : H_plus.domRestrict e_plus = g_plus_sub := by
      funext ⟨x, hx⟩
      change (if hx' : x ∈ H_plus then g_plus_sub ⟨x, hx'⟩ else 0) = g_plus_sub ⟨x, hx⟩
      exact dif_pos hx
    rw [hEqDom]
    exact hCont_gplus_sub
  have heplus_proj : ∀ x ∈ H_plus, torus3Proj (e_plus x) = f x := by
    intro x hx
    dsimp [e_plus]
    rw [dif_pos hx]
    exact hgplus_proj ⟨x, hx⟩

  have hCont_fhminus : Continuous (fun p : ↥unitInterval × ↥H_minus =>
      f (h_minus (p.1 : ℝ) p.2.1)) :=
    hCont_of_univ
      (hCont_f.comp hCont_hminus_sub.continuousOn
        (fun p _ => (hh_minus_mem (p.1 : ℝ) p.1.2 p.2.1 p.2.2).1))

  let H_cov_minus : Fin 3 → C(↥unitInterval × ↥H_minus, AddCircle (1 : ℝ)) := fun i =>
    ⟨fun p => projTorus i (f (h_minus (p.1 : ℝ) p.2.1)), (hCont_projTorus i).comp hCont_fhminus⟩
  have hHcov_minus_zero : ∀ (i : Fin 3) (x : ↥H_minus),
      H_cov_minus i (0, x) = q1 (ContinuousMap.const ↥H_minus (z_minus i) x) := by
    intro i x
    change projTorus i (f (h_minus 0 x.1)) = q1 (z_minus i)
    rw [hh_minus_zero, hz_minus_proj i]

  let H_lift_minus : Fin 3 → C(↥unitInterval × ↥H_minus, ℝ) := fun i =>
    hc1.liftHomotopy (H_cov_minus i) (ContinuousMap.const ↥H_minus (z_minus i)) (hHcov_minus_zero i)

  let g_minus_sub : ↥H_minus → R3 := fun x =>
    BraidClosure.mkR3
      (H_lift_minus 0 (1, x))
      (H_lift_minus 1 (1, x))
      (H_lift_minus 2 (1, x))
  have hCont_gminus_sub : Continuous g_minus_sub :=
    hCont_mkR3 _ _ _
      ((H_lift_minus 0).continuous.comp (continuous_const.prodMk continuous_id))
      ((H_lift_minus 1).continuous.comp (continuous_const.prodMk continuous_id))
      ((H_lift_minus 2).continuous.comp (continuous_const.prodMk continuous_id))
  have hgminus_proj : ∀ x : ↥H_minus, torus3Proj (g_minus_sub x) = f x.1 := by
    intro x
    have hl0 := congr_fun (hc1.liftHomotopy_lifts (H_cov_minus 0) _ (hHcov_minus_zero 0)) (1, x)
    have hl1 := congr_fun (hc1.liftHomotopy_lifts (H_cov_minus 1) _ (hHcov_minus_zero 1)) (1, x)
    have hl2 := congr_fun (hc1.liftHomotopy_lifts (H_cov_minus 2) _ (hHcov_minus_zero 2)) (1, x)
    change (q1 ((g_minus_sub x) 0), q1 ((g_minus_sub x) 1), q1 ((g_minus_sub x) 2)) = f x.1
    dsimp only [g_minus_sub]
    rw [hmk0, hmk1, hmk2]
    change (q1 (H_lift_minus 0 (1, x)), q1 (H_lift_minus 1 (1, x)),
      q1 (H_lift_minus 2 (1, x))) = f x.1
    rw [show q1 (H_lift_minus 0 (1, x)) = H_cov_minus 0 (1, x) from hl0,
        show q1 (H_lift_minus 1 (1, x)) = H_cov_minus 1 (1, x) from hl1,
        show q1 (H_lift_minus 2 (1, x)) = H_cov_minus 2 (1, x) from hl2]
    change (projTorus 0 (f (h_minus 1 x.1)), projTorus 1 (f (h_minus 1 x.1)),
      projTorus 2 (f (h_minus 1 x.1))) = f x.1
    rw [hh_minus_one x.1 x.2]
    rcases f x.1 with ⟨a, b, c⟩
    rfl

  let e_minus_raw : R3 → R3 := fun x => if hx : x ∈ H_minus then g_minus_sub ⟨x, hx⟩ else 0
  have hCont_eminus_raw : ContinuousOn e_minus_raw H_minus := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : H_minus.domRestrict e_minus_raw = g_minus_sub := by
      funext ⟨x, hx⟩
      change (if hx' : x ∈ H_minus then g_minus_sub ⟨x, hx'⟩ else 0) = g_minus_sub ⟨x, hx⟩
      exact dif_pos hx
    rw [hEqDom]
    exact hCont_gminus_sub
  have heminus_raw_proj : ∀ x ∈ H_minus, torus3Proj (e_minus_raw x) = f x := by
    intro x hx
    dsimp [e_minus_raw]
    rw [dif_pos hx]
    exact hgminus_proj ⟨x, hx⟩

  let E_eq : Set R3 := H_plus ∩ H_minus
  let x_eq : R3 := BraidClosure.mkR3 1 0 0
  have hx_eq_sup : supNorm3 x_eq = 1 := by
    dsimp [supNorm3, x_eq]; rw [hmk0, hmk1, hmk2]; norm_num
  have hx_eq_mem : x_eq ∈ E_eq := by
    have hxC : x_eq ∈ C_54 :=
      (hC54_iff x_eq).mpr ⟨by linarith [hx_eq_sup], by linarith [hx_eq_sup]⟩
    refine ⟨⟨hxC, ?_⟩, ⟨hxC, ?_⟩⟩
    · dsimp [x_eq]; rw [hmk2]
    · dsimp [x_eq]; rw [hmk2]

  let Δ_eq : R3 := e_plus x_eq - e_minus_raw x_eq
  let e_minus : R3 → R3 := fun x => e_minus_raw x + Δ_eq
  have hCont_eminus : ContinuousOn e_minus H_minus :=
    hCont_eminus_raw.add continuousOn_const
  have heminus_proj : ∀ x ∈ H_minus, torus3Proj (e_minus x) = f x := by
    intro x hx
    dsimp [e_minus, Δ_eq]
    rw [hProj_add, hProj_sub, heplus_proj x_eq hx_eq_mem.1,
      heminus_raw_proj x_eq hx_eq_mem.2, sub_self, add_zero, heminus_raw_proj x hx]
  have heminus_xeq : e_minus x_eq = e_plus x_eq := by
    dsimp [e_minus, Δ_eq]; abel

  have hPre_Eeq : IsPreconnected E_eq := by
    let R_E : Set R3 := {x | (3 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 / 4 ∧ -(5 / 4) ≤ x 1 ∧ x 1 ≤ 5 / 4 ∧
      0 ≤ x 2 ∧ x 2 ≤ 0}
    let R_N : Set R3 := {x | -(5 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 / 4 ∧ 3 / 4 ≤ x 1 ∧ x 1 ≤ 5 / 4 ∧
      0 ≤ x 2 ∧ x 2 ≤ 0}
    let R_W : Set R3 := {x | -(5 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ -(3 / 4) ∧ -(5 / 4) ≤ x 1 ∧ x 1 ≤ 5 / 4 ∧
      0 ≤ x 2 ∧ x 2 ≤ 0}
    let R_S : Set R3 := {x | -(5 / 4 : ℝ) ≤ x 0 ∧ x 0 ≤ 5 / 4 ∧ -(5 / 4) ≤ x 1 ∧ x 1 ≤ -(3 / 4) ∧
      0 ≤ x 2 ∧ x 2 ≤ 0}
    have hPE : IsPreconnected R_E := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPN : IsPreconnected R_N := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPW : IsPreconnected R_W := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPS : IsPreconnected R_S := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hEN : IsPreconnected (R_E ∪ R_N) := by
      refine hPE.union (BraidClosure.mkR3 1 1 0) ?_ ?_ hPN
      · simp [R_E, BraidClosure.mkR3]; norm_num
      · simp [R_N, BraidClosure.mkR3]; norm_num
    have hENW : IsPreconnected ((R_E ∪ R_N) ∪ R_W) := by
      refine hEN.union (BraidClosure.mkR3 (-1) 1 0) ?_ ?_ hPW
      · right; simp [R_N, BraidClosure.mkR3]; norm_num
      · simp [R_W, BraidClosure.mkR3]; norm_num
    have hENWS : IsPreconnected (((R_E ∪ R_N) ∪ R_W) ∪ R_S) := by
      refine hENW.union (BraidClosure.mkR3 (-1) (-1) 0) ?_ ?_ hPS
      · right; simp [R_W, BraidClosure.mkR3]; norm_num
      · simp [R_S, BraidClosure.mkR3]; norm_num
    have hEqBoxes : E_eq = (((R_E ∪ R_N) ∪ R_W) ∪ R_S) := by
      ext x
      simp only [E_eq, H_plus, H_minus, Set.mem_inter_iff, Set.mem_setOf_eq, hC54_iff,
        supNorm3, R_E, R_N, R_W, R_S, Set.mem_union]
      constructor
      · rintro ⟨⟨⟨hlo, hhi⟩, h2_ge⟩, ⟨_, h2_le⟩⟩
        have hx2 : x 2 = 0 := le_antisymm h2_le h2_ge
        rw [hx2, abs_zero, max_eq_left (abs_nonneg (x 1))] at hlo hhi
        have h0_abs : |x 0| ≤ 5 / 4 := le_trans (le_max_left _ _) hhi
        have h1_abs : |x 1| ≤ 5 / 4 := le_trans (le_max_right _ _) hhi
        rcases abs_le.mp h0_abs with ⟨h0a, h0b⟩
        rcases abs_le.mp h1_abs with ⟨h1a, h1b⟩
        rcases le_max_iff.mp hlo with h0_big | h1_big
        · rcases le_abs.mp h0_big with hp | hm
          · left; left; left; exact ⟨hp, h0b, h1a, h1b, h2_ge, h2_le⟩
          · left; right; exact ⟨h0a, by linarith, h1a, h1b, h2_ge, h2_le⟩
        · rcases le_abs.mp h1_big with hp | hm
          · left; left; right; exact ⟨h0a, h0b, hp, h1b, h2_ge, h2_le⟩
          · right; exact ⟨h0a, h0b, h1a, by linarith, h2_ge, h2_le⟩
      · intro hx
        rcases hx with (((h | h) | h) | h)
        · rcases h with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          have hx2 : x 2 = 0 := le_antisymm h2b h2a
          have hbnd : 3 / 4 ≤ max (|x 0|) (max (|x 1|) (|x 2|)) ∧
              max (|x 0|) (max (|x 1|) (|x 2|)) ≤ 5 / 4 :=
            ⟨le_trans (by linarith [le_abs_self (x 0)]) (le_max_left _ _),
              max_le (abs_le.mpr ⟨by linarith, h0b⟩)
                (max_le (abs_le.mpr ⟨h1a, h1b⟩) (by rw [hx2, abs_zero]; norm_num))⟩
          exact ⟨⟨hbnd, h2a⟩, ⟨hbnd, h2b⟩⟩
        · rcases h with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          have hx2 : x 2 = 0 := le_antisymm h2b h2a
          have hbnd : 3 / 4 ≤ max (|x 0|) (max (|x 1|) (|x 2|)) ∧
              max (|x 0|) (max (|x 1|) (|x 2|)) ≤ 5 / 4 :=
            ⟨le_trans (by linarith [le_abs_self (x 1)])
              (le_trans (le_max_left _ _) (le_max_right _ _)),
              max_le (abs_le.mpr ⟨h0a, h0b⟩)
                (max_le (abs_le.mpr ⟨by linarith, h1b⟩) (by rw [hx2, abs_zero]; norm_num))⟩
          exact ⟨⟨hbnd, h2a⟩, ⟨hbnd, h2b⟩⟩
        · rcases h with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          have hx2 : x 2 = 0 := le_antisymm h2b h2a
          have hbnd : 3 / 4 ≤ max (|x 0|) (max (|x 1|) (|x 2|)) ∧
              max (|x 0|) (max (|x 1|) (|x 2|)) ≤ 5 / 4 :=
            ⟨le_trans (by linarith [neg_le_abs (x 0)]) (le_max_left _ _),
              max_le (abs_le.mpr ⟨h0a, by linarith⟩)
                (max_le (abs_le.mpr ⟨h1a, h1b⟩) (by rw [hx2, abs_zero]; norm_num))⟩
          exact ⟨⟨hbnd, h2a⟩, ⟨hbnd, h2b⟩⟩
        · rcases h with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
          have hx2 : x 2 = 0 := le_antisymm h2b h2a
          have hbnd : 3 / 4 ≤ max (|x 0|) (max (|x 1|) (|x 2|)) ∧
              max (|x 0|) (max (|x 1|) (|x 2|)) ≤ 5 / 4 :=
            ⟨le_trans (by linarith [neg_le_abs (x 1)])
              (le_trans (le_max_left _ _) (le_max_right _ _)),
              max_le (abs_le.mpr ⟨h0a, h0b⟩)
                (max_le (abs_le.mpr ⟨h1a, by linarith⟩) (by rw [hx2, abs_zero]; norm_num))⟩
          exact ⟨⟨hbnd, h2a⟩, ⟨hbnd, h2b⟩⟩
    rw [hEqBoxes]
    exact hENWS

  have hAgree_Eeq : ∀ x ∈ E_eq, e_plus x = e_minus x := by
    haveI : PreconnectedSpace ↥E_eq := isPreconnected_iff_preconnectedSpace.mp hPre_Eeq
    have hCont_ep_E : Continuous (fun u : ↥E_eq => e_plus u.1) :=
      hCont_of_univ
        (hCont_eplus.comp continuous_subtype_val.continuousOn (fun u _ => u.2.1))
    have hCont_em_E : Continuous (fun u : ↥E_eq => e_minus u.1) :=
      hCont_of_univ
        (hCont_eminus.comp continuous_subtype_val.continuousOn (fun u _ => u.2.2))
    have hCoord_eq : ∀ i : Fin 3,
        (fun u : ↥E_eq => (e_plus u.1) i) = (fun u : ↥E_eq => (e_minus u.1) i) := by
      intro i
      refine hc1.eq_of_comp_eq
        ((hCont_coord i).comp hCont_ep_E)
        ((hCont_coord i).comp hCont_em_E)
        ?_ ⟨x_eq, hx_eq_mem⟩ ?_
      · funext u
        have hp := heplus_proj u.1 u.2.1
        have hm := heminus_proj u.1 u.2.2
        fin_cases i
        · exact congrArg Prod.fst (hp.trans hm.symm)
        · exact congrArg (Prod.fst ∘ Prod.snd) (hp.trans hm.symm)
        · exact congrArg (Prod.snd ∘ Prod.snd) (hp.trans hm.symm)
      · exact congrArg (fun v : R3 => v i) heminus_xeq.symm
    intro x hx
    ext i
    exact congr_fun (hCoord_eq i) ⟨x, hx⟩

  let e : R3 → R3 := fun x => if 0 ≤ x 2 then e_plus x else e_minus x
  have he_on_Hplus : ∀ x ∈ H_plus, e x = e_plus x :=
    fun x hx => if_pos hx.2
  have he_on_Hminus : ∀ x ∈ H_minus, e x = e_minus x := by
    intro x hx
    dsimp [e]
    split_ifs with hge
    · exact hAgree_Eeq x ⟨⟨hx.1, hge⟩, hx⟩
    · rfl

  have hCont_e : ContinuousOn e C_54 := by
    rw [hUnion_H]
    exact ContinuousOn.union_of_isClosed
      (hCont_eplus.congr he_on_Hplus)
      (hCont_eminus.congr he_on_Hminus)
      hClosed_Hplus hClosed_Hminus

  have hProj_e : ∀ x ∈ C_54, torus3Proj (e x) = f x := by
    intro x hx
    rw [hUnion_H] at hx
    rcases hx with hxp | hxm
    · rw [he_on_Hplus x hxp, heplus_proj x hxp]
    · rw [he_on_Hminus x hxm, heminus_proj x hxm]

  have hInj_e : Set.InjOn e C_54 := by
    intro x₁ hx₁ x₂ hx₂ hEq
    apply hInj_f hx₁ hx₂
    rw [← hProj_e x₁ hx₁, ← hProj_e x₂ hx₂, hEq]

  let K_lift : Set R3 := e '' C_54
  have hComp_Klift : IsCompact K_lift := hComp_C54.image_of_continuousOn hCont_e
  have hClosed_Klift : IsClosed K_lift := hComp_Klift.isClosed
  have hNE_Klift : K_lift.Nonempty := ⟨e x_eq, Set.mem_image_of_mem e hx_eq_mem.1.1⟩
  obtain ⟨z_max, _, hz_max_on⟩ :=
    hComp_Klift.exists_isMaxOn hNE_Klift continuous_norm.continuousOn
  have hz_max : ∀ z ∈ K_lift, ‖z‖ ≤ ‖z_max‖ := isMaxOn_iff.mp hz_max_on
  let R_B : ℝ := ‖z_max‖
  have hRB_nonneg : 0 ≤ R_B := norm_nonneg z_max

  let ι_lat : Type := {k : ℤ × ℤ × ℤ // k ≠ (0, 0, 0)}
  let F_lat : ι_lat → Set R3 := fun k => (fun z : R3 => z + shift k.1) '' K_lift
  have hClosed_Flat : ∀ k : ι_lat, IsClosed (F_lat k) :=
    fun k => (hComp_Klift.image (continuous_id.add continuous_const)).isClosed

  have hLF_Flat : LocallyFinite F_lat := by
    intro y₀
    refine ⟨Metric.ball y₀ 1, Metric.ball_mem_nhds y₀ zero_lt_one, ?_⟩
    let M_nat : ℕ := Nat.ceil (1 + ‖y₀‖ + R_B)
    let I_int : Finset ℤ := Finset.Icc (-(M_nat : ℤ)) (M_nat : ℤ)
    let B_int : Finset (ℤ × ℤ × ℤ) := I_int ×ˢ (I_int ×ˢ I_int)
    refine (B_int.finite_toSet.preimage Subtype.val_injective.injOn).subset ?_
    rintro k ⟨y, ⟨z, hz_K, rfl⟩, hy_ball⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball
    dsimp only at hy_ball
    have hnorm_sh : ‖shift k.1‖ ≤ (M_nat : ℝ) := by
      have hrew : shift k.1 = ((z + shift k.1) - y₀) + y₀ - z := by abel
      calc ‖shift k.1‖
          = ‖((z + shift k.1) - y₀) + y₀ - z‖ := congrArg norm hrew
        _ ≤ ‖((z + shift k.1) - y₀) + y₀‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ (‖(z + shift k.1) - y₀‖ + ‖y₀‖) + ‖z‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (1 + ‖y₀‖) + R_B := by linarith [hy_ball, hz_max z hz_K]
        _ = 1 + ‖y₀‖ + R_B := by ring
        _ ≤ (M_nat : ℝ) := Nat.le_ceil _
    have hcoord_sh : ∀ i : Fin 3, |(shift k.1) i| ≤ (M_nat : ℝ) :=
      fun i => le_trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (shift k.1) i)
        hnorm_sh
    have hc0 : |(k.1.1 : ℝ)| ≤ (M_nat : ℝ) := by simpa [shift, BraidClosure.mkR3] using hcoord_sh 0
    have hc1' : |(k.1.2.1 : ℝ)| ≤ (M_nat : ℝ) := by simpa [shift, BraidClosure.mkR3] using hcoord_sh 1
    have hc2 : |(k.1.2.2 : ℝ)| ≤ (M_nat : ℝ) := by simpa [shift, BraidClosure.mkR3] using hcoord_sh 2
    rcases abs_le.mp hc0 with ⟨h0a, h0b⟩
    rcases abs_le.mp hc1' with ⟨h1a, h1b⟩
    rcases abs_le.mp hc2 with ⟨h2a, h2b⟩
    change k.1 ∈ (B_int : Set (ℤ × ℤ × ℤ))
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨by exact_mod_cast h0a, by exact_mod_cast h0b⟩,
      ⟨by exact_mod_cast h1a, by exact_mod_cast h1b⟩,
      ⟨by exact_mod_cast h2a, by exact_mod_cast h2b⟩⟩

  have hClosed_Fother : IsClosed (⋃ k : ι_lat, F_lat k) :=
    hLF_Flat.isClosed_iUnion hClosed_Flat

  have he_O54_eq : e '' O_54 = torus3Proj ⁻¹' (f '' O_54) \ (⋃ k : ι_lat, F_lat k) := by
    ext y
    constructor
    · rintro ⟨x, hx_O, rfl⟩
      have hx_C : x ∈ C_54 := hO54_sub_C54 hx_O
      refine ⟨?_, ?_⟩
      · change torus3Proj (e x) ∈ f '' O_54
        rw [hProj_e x hx_C]
        exact Set.mem_image_of_mem f hx_O
      · intro hy_union
        rcases Set.mem_iUnion.mp hy_union with ⟨k, _, ⟨x', hx'_C, rfl⟩, hEq_y⟩
        have hEq_f : f x = f x' := by
          rw [← hProj_e x hx_C, ← hProj_e x' hx'_C, ← hEq_y, hProj_add, hProj_shift, add_zero]
        have hx_eq' : x = x' := hInj_f hx_C hx'_C hEq_f
        subst hx_eq'
        have hsh_zero : shift k.1 = 0 := by
          have h0 : e x + shift k.1 = e x + 0 := by rw [add_zero]; exact hEq_y
          exact add_left_cancel h0
        exact k.2 ((hShift_eq_zero k.1).mp hsh_zero)
    · rintro ⟨⟨x, hx_O, hy_proj⟩, hy_not_other⟩
      have hx_C : x ∈ C_54 := hO54_sub_C54 hx_O
      have hdiff_proj : torus3Proj (y - e x) = 0 := by
        rw [hProj_sub, ← hy_proj, hProj_e x hx_C, sub_self]
      obtain ⟨k₀, hk₀⟩ := hProj_eq_zero_shift (y - e x) hdiff_proj
      have hy_eq : y = e x + shift k₀ := by
        calc y = e x + (y - e x) := (add_sub_cancel _ _).symm
          _ = e x + shift k₀ := by rw [hk₀]
      by_cases hk_zero : k₀ = (0, 0, 0)
      · rw [hy_eq, (hShift_eq_zero k₀).mpr hk_zero, add_zero]
        exact Set.mem_image_of_mem e hx_O
      · exfalso
        apply hy_not_other
        refine Set.mem_iUnion.mpr ⟨⟨k₀, hk_zero⟩, ?_⟩
        exact ⟨e x, Set.mem_image_of_mem e hx_C, hy_eq.symm⟩

  have hOpen_eO54 : IsOpen (e '' O_54) := by
    rw [he_O54_eq]
    exact (hOpen_f.preimage hCont_torus3Proj).sdiff hClosed_Fother

  
  
  
  let R₀ : ℝ := R_B + 1
  have hR0_pos : 0 < R₀ := by dsimp [R₀]; linarith
  have hKlift_sub_R0 : K_lift ⊆ openCube3 R₀ := by
    intro y hy i
    have hle : ‖y‖ ≤ R_B := hz_max y hy
    have hcoord : |y i| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    dsimp [R₀]
    linarith

  haveI : CompactSpace ↥C_54 := isCompact_iff_compactSpace.mp hComp_C54
  let equiv_e : ↥C_54 ≃ ↥K_lift :=
    Equiv.ofBijective
      (fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hInj_e x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, x, hx, hzx⟩ => ⟨⟨x, hx⟩, Subtype.ext hzx⟩⟩
  have hCont_equiv_e : Continuous ⇑equiv_e :=
    (hCont_of_univ
      (hCont_e.comp continuous_subtype_val.continuousOn (fun x _ => x.2))).subtype_mk _
  have hCont_equiv_e_symm : Continuous ⇑equiv_e.symm :=
    hCont_equiv_e.continuous_symm_of_equiv_compact_to_t2
  let e_inv : R3 → R3 := fun y =>
    if hy : y ∈ K_lift then (equiv_e.symm ⟨y, hy⟩).1 else 0
  have hCont_einv : ContinuousOn e_inv K_lift := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : K_lift.domRestrict e_inv = fun y : ↥K_lift => (equiv_e.symm y).1 := by
      funext ⟨y, hy⟩
      change (if hy' : y ∈ K_lift then (equiv_e.symm ⟨y, hy'⟩).1 else 0) = (equiv_e.symm ⟨y, hy⟩).1
      exact dif_pos hy
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_equiv_e_symm
  have hLeft_einv : ∀ x ∈ C_54, e_inv (e x) = x := by
    intro x hx
    have hy : e x ∈ K_lift := ⟨x, hx, rfl⟩
    dsimp [e_inv]
    rw [dif_pos hy]
    have hsymm : equiv_e.symm ⟨e x, hy⟩ = ⟨x, hx⟩ :=
      equiv_e.symm_apply_apply ⟨x, hx⟩
    exact congrArg Subtype.val hsymm

  let C_mid : Set R3 := {x : R3 | 7 / 8 ≤ supNorm3 x ∧ supNorm3 x ≤ 9 / 8}
  let O_mid : Set R3 := {x : R3 | 7 / 8 < supNorm3 x ∧ supNorm3 x < 9 / 8}
  have hCmid_sub_C54 : C_mid ⊆ C_54 := by
    intro x ⟨hlo, hhi⟩
    exact (hC54_iff x).mpr ⟨by linarith, by linarith⟩
  have hOmid_sub_Cmid : O_mid ⊆ C_mid :=
    fun _ ⟨hlo, hhi⟩ => ⟨le_of_lt hlo, le_of_lt hhi⟩
  have hOmid_sub_O54 : O_mid ⊆ O_54 := by
    intro x ⟨hlo, hhi⟩
    exact (hO54_iff x).mpr ⟨by linarith, by linarith⟩

  have hOpen_Omid : IsOpen O_mid :=
    (isOpen_lt continuous_const hCont_sup).inter (isOpen_lt hCont_sup continuous_const)
  have hClosed_Cmid : IsClosed C_mid :=
    (isClosed_le continuous_const hCont_sup).inter (isClosed_le hCont_sup continuous_const)
  have hComp_Cmid : IsCompact C_mid :=
    hComp_C54.of_isClosed_subset hClosed_Cmid hCmid_sub_C54

  let K_mid : Set R3 := e '' C_mid
  have hComp_Kmid : IsCompact K_mid :=
    hComp_Cmid.image_of_continuousOn (hCont_e.mono hCmid_sub_C54)
  have hClosed_Kmid : IsClosed K_mid := hComp_Kmid.isClosed
  have hKmid_sub_Klift : K_mid ⊆ K_lift := Set.image_mono hCmid_sub_C54

  have he_Omid_eq : e '' O_mid = (e '' O_54) \ (e '' (C_54 \ O_mid)) := by
    ext y
    constructor
    · rintro ⟨x, hx_Om, rfl⟩
      refine ⟨Set.mem_image_of_mem e (hOmid_sub_O54 hx_Om), ?_⟩
      rintro ⟨x', ⟨hx'_C, hx'_nOm⟩, hEq⟩
      have hxx' : x = x' := hInj_e (hCmid_sub_C54 (hOmid_sub_Cmid hx_Om)) hx'_C hEq.symm
      exact hx'_nOm (hxx' ▸ hx_Om)
    · rintro ⟨⟨x, hx_O54, rfl⟩, hy_not⟩
      have hx_C : x ∈ C_54 := hO54_sub_C54 hx_O54
      by_cases hx_Om : x ∈ O_mid
      · exact Set.mem_image_of_mem e hx_Om
      · exfalso
        exact hy_not ⟨x, ⟨hx_C, hx_Om⟩, rfl⟩

  have hOpen_eOmid : IsOpen (e '' O_mid) := by
    rw [he_Omid_eq]
    have hComp_rem : IsCompact (e '' (C_54 \ O_mid)) :=
      (hComp_C54.diff hOpen_Omid).image_of_continuousOn (hCont_e.mono Set.diff_subset)
    exact hOpen_eO54.sdiff hComp_rem.isClosed

  let μ : R3 → AddCircle (1 : ℝ) := fun y =>
    if y ∈ K_mid then q1 (4 * (supNorm3 (e_inv y) - 7 / 8)) else 0

  have hμ_outside : ∀ y : R3, y ∉ e '' O_mid → μ y = 0 := by
    intro y hy_not
    dsimp [μ]
    split_ifs with hy_Kmid
    · rcases hy_Kmid with ⟨x, hx_Cmid, rfl⟩
      rw [hLeft_einv x (hCmid_sub_C54 hx_Cmid)]
      have hx_not_Om : ¬ (7 / 8 < supNorm3 x ∧ supNorm3 x < 9 / 8) :=
        fun h => hy_not ⟨x, h, rfl⟩
      rcases lt_or_eq_of_le hx_Cmid.1 with hlt_lo | heq_lo
      · rcases lt_or_eq_of_le hx_Cmid.2 with hlt_hi | heq_hi
        · exact False.elim (hx_not_Om ⟨hlt_lo, hlt_hi⟩)
        · rw [heq_hi]
          have h1 : (4 : ℝ) * (9 / 8 - 7 / 8) = ((1 : ℤ) : ℝ) := by norm_num
          rw [h1]
          exact hq1_int 1
      · rw [← heq_lo]
        have h0 : (4 : ℝ) * (7 / 8 - 7 / 8) = ((0 : ℤ) : ℝ) := by norm_num
        rw [h0]
        exact hq1_int 0
    · rfl

  have hCont_μ : Continuous μ := by
    refine hCont_of_univ ?_
    have hUniv_eq : (Set.univ : Set R3) = K_mid ∪ (e '' O_mid)ᶜ := by
      ext y
      simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, true_iff]
      by_cases hy : y ∈ e '' O_mid
      · exact Or.inl (Set.image_mono hOmid_sub_Cmid hy)
      · exact Or.inr hy
    rw [hUniv_eq]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_Kmid hOpen_eOmid.isClosed_compl
    · have hCont_formula : ContinuousOn (fun y : R3 => q1 (4 * (supNorm3 (e_inv y) - 7 / 8)))
          K_mid :=
        hCont_q1.comp_continuousOn
          (continuousOn_const.mul
            ((hCont_sup.comp_continuousOn (hCont_einv.mono hKmid_sub_Klift)).sub
              continuousOn_const))
      exact hCont_formula.congr (fun y hy => if_pos hy)
    · exact continuousOn_const.congr (fun y hy => hμ_outside y hy)

  let y_inf : R3 := BraidClosure.mkR3 (R₀ + 1) 0 0
  have hy_inf_sup : supNorm3 y_inf = R₀ + 1 := by
    dsimp [supNorm3, y_inf]
    rw [hmk0, hmk1, hmk2, abs_zero, max_self, abs_of_pos (by linarith : 0 < R₀ + 1)]
    exact max_eq_left (by linarith)
  have hy_inf_not_R0 : y_inf ∉ openCube3 R₀ := by
    rw [hOpenCube_iff, hy_inf_sup]
    linarith
  have hy_inf_not_Omid : y_inf ∉ e '' O_mid :=
    fun h => hy_inf_not_R0 (hKlift_sub_R0 (Set.image_mono (hOmid_sub_O54.trans hO54_sub_C54) h))
  have hμ_yinf : μ y_inf = 0 := hμ_outside y_inf hy_inf_not_Omid

  let H_lima_map : C(↥unitInterval × R3, AddCircle (1 : ℝ)) :=
    ⟨fun p => μ ((1 - (p.1 : ℝ)) • y_inf + (p.1 : ℝ) • p.2),
     hCont_μ.comp (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
       continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul continuous_snd))⟩
  have hH_lima_zero : ∀ y : R3, H_lima_map (0, y) = q1 (ContinuousMap.const R3 (0 : ℝ) y) := by
    intro y
    change μ ((1 - (0 : ℝ)) • y_inf + (0 : ℝ) • y) = q1 0
    simp [hμ_yinf, q1]

  let H_lima_til : C(↥unitInterval × R3, ℝ) :=
    hc1.liftHomotopy H_lima_map (ContinuousMap.const R3 (0 : ℝ)) hH_lima_zero
  let μ_til : R3 → ℝ := fun y => H_lima_til (1, y)
  have hCont_μtil : Continuous μ_til :=
    H_lima_til.continuous.comp (continuous_const.prodMk continuous_id)
  have hμtil_lifts : ∀ y : R3, q1 (μ_til y) = μ y := by
    intro y
    have hl := congr_fun (hc1.liftHomotopy_lifts H_lima_map _ hH_lima_zero) (1, y)
    have h1 : H_lima_map (1, y) = μ y := by
      change μ ((1 - (1 : ℝ)) • y_inf + (1 : ℝ) • y) = μ y
      simp
    exact hl.trans h1

  have hμtil_yinf : μ_til y_inf = 0 := by
    let γ_inf : ↥unitInterval → ℝ := fun t => H_lima_til (t, y_inf)
    have hEq_path : γ_inf = fun _ => (0 : ℝ) := by
      refine hc1.eq_of_comp_eq
        (H_lima_til.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const ?_ 0 ?_
      · funext t
        have hl := congr_fun (hc1.liftHomotopy_lifts H_lima_map _ hH_lima_zero) (t, y_inf)
        have hcomb : (1 - (t : ℝ)) • y_inf + (t : ℝ) • y_inf = y_inf := by
          rw [← add_smul, sub_add_cancel, one_smul]
        change q1 (H_lima_til (t, y_inf)) = q1 0
        rw [show q1 (H_lima_til (t, y_inf)) = H_lima_map (t, y_inf) from hl]
        change μ ((1 - (t : ℝ)) • y_inf + (t : ℝ) • y_inf) = q1 0
        rw [hcomb, hμ_yinf]
        simp [q1]
      · exact hc1.liftHomotopy_zero H_lima_map (ContinuousMap.const R3 (0 : ℝ)) hH_lima_zero y_inf
    exact congr_fun hEq_path 1

  have hμtil_ext_R0 : ∀ y : R3, y ∉ openCube3 R₀ → μ_til y = 0 := by
    let Ext_R0 : Set R3 := {y : R3 | R₀ ≤ supNorm3 y}
    have hPre_Ext : IsPreconnected Ext_R0 :=
      hPre_shell (Set.Ici R₀)
        (fun r hr => lt_of_lt_of_le hR0_pos hr)
        (convex_Ici R₀).isPreconnected
    haveI : PreconnectedSpace ↥Ext_R0 := isPreconnected_iff_preconnectedSpace.mp hPre_Ext
    have hy_inf_Ext : y_inf ∈ Ext_R0 := by
      show R₀ ≤ supNorm3 y_inf
      rw [hy_inf_sup]; linarith
    have hEq_ext : (fun u : ↥Ext_R0 => μ_til u.1) = (fun _ : ↥Ext_R0 => (0 : ℝ)) := by
      refine hc1.eq_of_comp_eq (hCont_μtil.comp continuous_subtype_val) continuous_const
        ?_ ⟨y_inf, hy_inf_Ext⟩ hμtil_yinf
      funext u
      have hu_not_R0 : u.1 ∉ openCube3 R₀ := by
        rw [hOpenCube_iff]; exact not_lt.mpr u.2
      have hu_not_Omid : u.1 ∉ e '' O_mid :=
        fun h => hu_not_R0 (hKlift_sub_R0 (Set.image_mono (hOmid_sub_O54.trans hO54_sub_C54) h))
      change q1 (μ_til u.1) = q1 0
      rw [hμtil_lifts u.1, hμ_outside u.1 hu_not_Omid]
      simp [q1]
    intro y hy_not
    have hy_Ext : y ∈ Ext_R0 := by
      show R₀ ≤ supNorm3 y
      rw [hOpenCube_iff, not_lt] at hy_not
      exact hy_not
    exact congr_fun hEq_ext ⟨y, hy_Ext⟩

  let x_in : R3 := BraidClosure.mkR3 (7 / 8) 0 0
  have hx_in_sup : supNorm3 x_in = 7 / 8 := by
    dsimp [supNorm3, x_in]; rw [hmk0, hmk1, hmk2]; norm_num
  have hx_in_Cmid : x_in ∈ C_mid := by
    show 7 / 8 ≤ supNorm3 x_in ∧ supNorm3 x_in ≤ 9 / 8
    rw [hx_in_sup]; exact ⟨le_rfl, by norm_num⟩
  have hex_in_not_Omid : e x_in ∉ e '' O_mid := by
    rintro ⟨x', hx'_Om, hEq⟩
    have hxx' : x' = x_in :=
      hInj_e (hCmid_sub_C54 (hOmid_sub_Cmid hx'_Om)) (hCmid_sub_C54 hx_in_Cmid) hEq
    have hlt : 7 / 8 < supNorm3 x' := hx'_Om.1
    rw [hxx', hx_in_sup] at hlt
    linarith

  obtain ⟨k, hk_xin⟩ : ∃ k : ℤ, μ_til (e x_in) = (k : ℝ) := by
    apply hq1_eq_zero
    rw [hμtil_lifts, hμ_outside _ hex_in_not_Omid]

  have hμtil_Cmid : ∀ x : R3, 7 / 8 ≤ supNorm3 x → supNorm3 x ≤ 9 / 8 →
      μ_til (e x) = (k : ℝ) + 4 * (supNorm3 x - 7 / 8) := by
    have hPre_Cmid : IsPreconnected C_mid :=
      hPre_shell (Set.Icc (7 / 8 : ℝ) (9 / 8))
        (fun r hr => show (0 : ℝ) < r by linarith [hr.1])
        (convex_Icc _ _).isPreconnected
    haveI : PreconnectedSpace ↥C_mid := isPreconnected_iff_preconnectedSpace.mp hPre_Cmid
    have hCont_lhs : Continuous (fun u : ↥C_mid => μ_til (e u.1)) :=
      hCont_μtil.comp (hCont_of_univ
        (hCont_e.comp continuous_subtype_val.continuousOn (fun u _ => hCmid_sub_C54 u.2)))
    have hCont_rhs : Continuous (fun u : ↥C_mid => (k : ℝ) + 4 * (supNorm3 u.1 - 7 / 8)) :=
      continuous_const.add (continuous_const.mul
        ((hCont_sup.comp continuous_subtype_val).sub continuous_const))
    have hEq_mid : (fun u : ↥C_mid => μ_til (e u.1)) =
        (fun u : ↥C_mid => (k : ℝ) + 4 * (supNorm3 u.1 - 7 / 8)) := by
      refine hc1.eq_of_comp_eq hCont_lhs hCont_rhs ?_ ⟨x_in, hx_in_Cmid⟩ ?_
      · funext u
        change q1 (μ_til (e u.1)) = q1 ((k : ℝ) + 4 * (supNorm3 u.1 - 7 / 8))
        have heu_Kmid : e u.1 ∈ K_mid := ⟨u.1, u.2, rfl⟩
        rw [hμtil_lifts]
        dsimp [μ]
        rw [if_pos heu_Kmid, hLeft_einv u.1 (hCmid_sub_C54 u.2)]
        change q1 (4 * (supNorm3 u.1 - 7 / 8)) =
          QuotientAddGroup.mk ((k : ℝ) + 4 * (supNorm3 u.1 - 7 / 8))
        rw [QuotientAddGroup.mk_add]
        change q1 (4 * (supNorm3 u.1 - 7 / 8)) = q1 (k : ℝ) + q1 (4 * (supNorm3 u.1 - 7 / 8))
        rw [hq1_int k, zero_add]
      · dsimp only
        rw [hx_in_sup, hk_xin]
        ring
    intro x hlo hhi
    exact congr_fun hEq_mid ⟨x, ⟨hlo, hhi⟩⟩

  have hμtil_Cminus : ∀ x : R3, 3 / 4 ≤ supNorm3 x → supNorm3 x ≤ 7 / 8 →
      μ_til (e x) = (k : ℝ) := by
    let C_minus : Set R3 := {x : R3 | 3 / 4 ≤ supNorm3 x ∧ supNorm3 x ≤ 7 / 8}
    have hCminus_sub : C_minus ⊆ C_54 :=
      fun x ⟨hlo, hhi⟩ => (hC54_iff x).mpr ⟨hlo, by linarith⟩
    have hPre_Cm : IsPreconnected C_minus :=
      hPre_shell (Set.Icc (3 / 4 : ℝ) (7 / 8))
        (fun r hr => show (0 : ℝ) < r by linarith [hr.1])
        (convex_Icc _ _).isPreconnected
    haveI : PreconnectedSpace ↥C_minus := isPreconnected_iff_preconnectedSpace.mp hPre_Cm
    have hCont_lhs : Continuous (fun u : ↥C_minus => μ_til (e u.1)) :=
      hCont_μtil.comp (hCont_of_univ
        (hCont_e.comp continuous_subtype_val.continuousOn (fun u _ => hCminus_sub u.2)))
    have hx_in_Cm : x_in ∈ C_minus := by
      show 3 / 4 ≤ supNorm3 x_in ∧ supNorm3 x_in ≤ 7 / 8
      rw [hx_in_sup]; exact ⟨by norm_num, le_rfl⟩
    have hEq_cm : (fun u : ↥C_minus => μ_til (e u.1)) = (fun _ : ↥C_minus => (k : ℝ)) := by
      refine hc1.eq_of_comp_eq hCont_lhs continuous_const ?_ ⟨x_in, hx_in_Cm⟩ hk_xin
      funext u
      have hu_not_Om : e u.1 ∉ e '' O_mid := by
        rintro ⟨x', hx'_Om, hEq⟩
        have hxx' : x' = u.1 :=
          hInj_e (hCmid_sub_C54 (hOmid_sub_Cmid hx'_Om)) (hCminus_sub u.2) hEq
        linarith [hx'_Om.1, hxx' ▸ u.2.2]
      change q1 (μ_til (e u.1)) = q1 (k : ℝ)
      rw [hμtil_lifts, hμ_outside _ hu_not_Om, hq1_int k]
    intro x hlo hhi
    exact congr_fun hEq_cm ⟨x, ⟨hlo, hhi⟩⟩

  have hμtil_Cplus : ∀ x : R3, 9 / 8 ≤ supNorm3 x → supNorm3 x ≤ 5 / 4 →
      μ_til (e x) = (k : ℝ) + 1 := by
    let C_plus : Set R3 := {x : R3 | 9 / 8 ≤ supNorm3 x ∧ supNorm3 x ≤ 5 / 4}
    have hCplus_sub : C_plus ⊆ C_54 :=
      fun x ⟨hlo, hhi⟩ => (hC54_iff x).mpr ⟨by linarith, hhi⟩
    have hPre_Cp : IsPreconnected C_plus :=
      hPre_shell (Set.Icc (9 / 8 : ℝ) (5 / 4))
        (fun r hr => show (0 : ℝ) < r by linarith [hr.1])
        (convex_Icc _ _).isPreconnected
    haveI : PreconnectedSpace ↥C_plus := isPreconnected_iff_preconnectedSpace.mp hPre_Cp
    have hCont_lhs : Continuous (fun u : ↥C_plus => μ_til (e u.1)) :=
      hCont_μtil.comp (hCont_of_univ
        (hCont_e.comp continuous_subtype_val.continuousOn (fun u _ => hCplus_sub u.2)))
    let x_out : R3 := BraidClosure.mkR3 (9 / 8) 0 0
    have hx_out_sup : supNorm3 x_out = 9 / 8 := by
      dsimp [supNorm3, x_out]; rw [hmk0, hmk1, hmk2]; norm_num
    have hx_out_Cp : x_out ∈ C_plus := by
      show 9 / 8 ≤ supNorm3 x_out ∧ supNorm3 x_out ≤ 5 / 4
      rw [hx_out_sup]; exact ⟨le_rfl, by norm_num⟩
    have hx_out_val : μ_til (e x_out) = (k : ℝ) + 1 := by
      rw [hμtil_Cmid x_out (by rw [hx_out_sup]; norm_num) (by rw [hx_out_sup]), hx_out_sup]
      ring
    have hEq_cp : (fun u : ↥C_plus => μ_til (e u.1)) = (fun _ : ↥C_plus => (k : ℝ) + 1) := by
      refine hc1.eq_of_comp_eq hCont_lhs continuous_const ?_ ⟨x_out, hx_out_Cp⟩ hx_out_val
      funext u
      have hu_not_Om : e u.1 ∉ e '' O_mid := by
        rintro ⟨x', hx'_Om, hEq⟩
        have hxx' : x' = u.1 :=
          hInj_e (hCmid_sub_C54 (hOmid_sub_Cmid hx'_Om)) (hCplus_sub u.2) hEq
        linarith [hx'_Om.2, hxx' ▸ u.2.1]
      change q1 (μ_til (e u.1)) = q1 ((k : ℝ) + 1)
      rw [hμtil_lifts, hμ_outside _ hu_not_Om]
      have hcast : ((k : ℝ) + 1) = (((k + 1 : ℤ)) : ℝ) := by push_cast; rfl
      rw [hcast, hq1_int (k + 1)]
    intro x hlo hhi
    exact congr_fun hEq_cp ⟨x, ⟨hlo, hhi⟩⟩

  have hμtil_int_outside : ∀ y : R3, y ∉ e '' O_mid → ∃ m : ℤ, μ_til y = (m : ℝ) := by
    intro y hy
    apply hq1_eq_zero
    rw [hμtil_lifts, hμ_outside y hy]

  have hμtil_gt_low : ∀ y : R3, (k : ℝ) - 1 / 2 < μ_til y := by
    let A_low : Set R3 := {y : R3 | μ_til y < (k : ℝ) - 1 / 2}
    let B_low : Set R3 := {y : R3 | (k : ℝ) - 1 / 2 < μ_til y}
    have hOpen_A : IsOpen A_low := isOpen_lt hCont_μtil continuous_const
    have hOpen_B : IsOpen B_low := isOpen_lt continuous_const hCont_μtil
    have hDisj : Disjoint A_low B_low :=
      Set.disjoint_left.mpr (fun _ ha hb => by dsimp [A_low, B_low] at ha hb; linarith)
    have hSub : (Set.univ : Set R3) ⊆ A_low ∪ B_low := by
      intro y _
      rcases lt_trichotomy (μ_til y) ((k : ℝ) - 1 / 2) with hlt | heq | hgt
      · exact Or.inl hlt
      · exfalso
        by_cases hy_Om : y ∈ e '' O_mid
        · rcases hy_Om with ⟨x, ⟨hlo, hhi⟩, rfl⟩
          have hval := hμtil_Cmid x (le_of_lt hlo) (le_of_lt hhi)
          linarith
        · obtain ⟨m, hm⟩ := hμtil_int_outside y hy_Om
          have h2 : ((2 * m : ℤ) : ℝ) = ((2 * k - 1 : ℤ) : ℝ) := by
            push_cast
            linarith
          have h2' : 2 * m = 2 * k - 1 := Int.cast_injective h2
          omega
      · exact Or.inr hgt
    have hNE : ((Set.univ : Set R3) ∩ B_low).Nonempty :=
      ⟨e x_in, Set.mem_univ _, show (k : ℝ) - 1 / 2 < μ_til (e x_in) by linarith [hk_xin]⟩
    have hAll := isPreconnected_univ.subset_right_of_subset_union hOpen_A hOpen_B hDisj hSub hNE
    intro y
    exact hAll (Set.mem_univ y)

  have hμtil_lt_high : ∀ y : R3, μ_til y < (k : ℝ) + 3 / 2 := by
    let A_high : Set R3 := {y : R3 | μ_til y < (k : ℝ) + 3 / 2}
    let B_high : Set R3 := {y : R3 | (k : ℝ) + 3 / 2 < μ_til y}
    have hOpen_A : IsOpen A_high := isOpen_lt hCont_μtil continuous_const
    have hOpen_B : IsOpen B_high := isOpen_lt continuous_const hCont_μtil
    have hDisj : Disjoint A_high B_high :=
      Set.disjoint_left.mpr (fun _ ha hb => by dsimp [A_high, B_high] at ha hb; linarith)
    have hSub : (Set.univ : Set R3) ⊆ A_high ∪ B_high := by
      intro y _
      rcases lt_trichotomy (μ_til y) ((k : ℝ) + 3 / 2) with hlt | heq | hgt
      · exact Or.inl hlt
      · exfalso
        by_cases hy_Om : y ∈ e '' O_mid
        · rcases hy_Om with ⟨x, ⟨hlo, hhi⟩, rfl⟩
          have hval := hμtil_Cmid x (le_of_lt hlo) (le_of_lt hhi)
          linarith
        · obtain ⟨m, hm⟩ := hμtil_int_outside y hy_Om
          have h2 : ((2 * m : ℤ) : ℝ) = ((2 * k + 3 : ℤ) : ℝ) := by
            push_cast
            linarith
          have h2' : 2 * m = 2 * k + 3 := Int.cast_injective h2
          omega
      · exact Or.inr hgt
    have hNE : ((Set.univ : Set R3) ∩ A_high).Nonempty :=
      ⟨e x_in, Set.mem_univ _, show μ_til (e x_in) < (k : ℝ) + 3 / 2 by linarith [hk_xin]⟩
    have hAll := isPreconnected_univ.subset_left_of_subset_union hOpen_A hOpen_B hDisj hSub hNE
    intro y
    exact hAll (Set.mem_univ y)

  have hμtil_dichot : ∀ y : R3, y ∉ e '' O_mid → μ_til y = (k : ℝ) ∨ μ_til y = (k : ℝ) + 1 := by
    intro y hy_not
    obtain ⟨m, hm⟩ := hμtil_int_outside y hy_not
    have hlo : ((2 * k - 1 : ℤ) : ℝ) < ((2 * m : ℤ) : ℝ) := by
      push_cast; linarith [hμtil_gt_low y, hm]
    have hhi : ((2 * m : ℤ) : ℝ) < ((2 * k + 3 : ℤ) : ℝ) := by
      push_cast; linarith [hμtil_lt_high y, hm]
    have hlo' : 2 * k - 1 < 2 * m := by exact_mod_cast hlo
    have hhi' : 2 * m < 2 * k + 3 := by exact_mod_cast hhi
    have hmk : m = k ∨ m = k + 1 := by omega
    rcases hmk with rfl | rfl
    · exact Or.inl hm
    · right; rw [hm]; push_cast; rfl

  have hk_cases : k = -1 ∨ k = 0 := by
    rcases hμtil_dichot y_inf hy_inf_not_Omid with h0 | h1
    · right
      have h : ((k : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith [hμtil_yinf, h0]
      exact Int.cast_injective h
    · left
      have h : ((k : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith [hμtil_yinf, h1]
      exact Int.cast_injective h

  
  
  
  let ρ_flip : R3 → R3 := fun x => ((2 - supNorm3 x) / supNorm3 x) • x
  have hCont_ρflip : ContinuousOn ρ_flip C_54 := by
    refine ((continuousOn_const.sub hCont_sup.continuousOn).div
      hCont_sup.continuousOn ?_).smul continuousOn_id
    intro x hx
    rcases (hC54_iff x).mp hx with ⟨hlo, _⟩
    linarith
  have hSup_ρflip : ∀ x ∈ C_54, supNorm3 (ρ_flip x) = 2 - supNorm3 x := by
    intro x hx
    rcases (hC54_iff x).mp hx with ⟨hlo, hhi⟩
    have hr_pos : 0 < supNorm3 x := by linarith
    have hc_nonneg : 0 ≤ (2 - supNorm3 x) / supNorm3 x :=
      div_nonneg (by linarith) (le_of_lt hr_pos)
    dsimp [ρ_flip]
    rw [hSup_smul _ _ hc_nonneg, div_mul_cancel₀ _ (ne_of_gt hr_pos)]
  have hMaps_ρflip_C54 : Set.MapsTo ρ_flip C_54 C_54 := by
    intro x hx
    rcases (hC54_iff x).mp hx with ⟨hlo, hhi⟩
    rw [hC54_iff, hSup_ρflip x hx]
    exact ⟨by linarith, by linarith⟩
  have hInvol_ρflip : ∀ x ∈ C_54, ρ_flip (ρ_flip x) = x := by
    intro x hx
    rcases (hC54_iff x).mp hx with ⟨hlo, hhi⟩
    have hr_ne : supNorm3 x ≠ 0 := by linarith
    have h2r_ne : 2 - supNorm3 x ≠ 0 := by linarith
    dsimp only [ρ_flip]
    change (((2 - supNorm3 (((2 - supNorm3 x) / supNorm3 x) • x)) /
        supNorm3 (((2 - supNorm3 x) / supNorm3 x) • x)) •
      (((2 - supNorm3 x) / supNorm3 x) • x)) = x
    have hr' : supNorm3 (((2 - supNorm3 x) / supNorm3 x) • x) = 2 - supNorm3 x :=
      hSup_ρflip x hx
    rw [hr', smul_smul]
    have hprod : ((2 - (2 - supNorm3 x)) / (2 - supNorm3 x)) *
        ((2 - supNorm3 x) / supNorm3 x) = 1 := by
      field_simp [hr_ne, h2r_ne]
      ring
    rw [hprod, one_smul]
  have hInj_ρflip : Set.InjOn ρ_flip C_54 := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = ρ_flip (ρ_flip x₁) := (hInvol_ρflip x₁ hx₁).symm
      _ = ρ_flip (ρ_flip x₂) := by rw [hEq]
      _ = x₂ := hInvol_ρflip x₂ hx₂

  let e₁ : R3 → R3 := if k = -1 then e else fun x => e (ρ_flip x)
  let μ₁ : R3 → ℝ := if k = -1 then (fun y => -μ_til y) else μ_til
  let r_cap : ℝ := if k = -1 then 5 / 4 else 3 / 4

  have hrcap_or : r_cap = 3 / 4 ∨ r_cap = 5 / 4 := by
    rcases hk_cases with rfl | rfl <;> simp [r_cap]

  have hCont_e1 : ContinuousOn e₁ C_54 := by
    dsimp [e₁]
    split_ifs
    · exact hCont_e
    · exact hCont_e.comp hCont_ρflip hMaps_ρflip_C54

  have hInj_e1 : Set.InjOn e₁ C_54 := by
    dsimp [e₁]
    split_ifs
    · exact hInj_e
    · exact hInj_e.comp hInj_ρflip hMaps_ρflip_C54

  have he1_C54 : e₁ '' C_54 = e '' C_54 := by
    dsimp [e₁]
    split_ifs
    · rfl
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact Set.mem_image_of_mem e (hMaps_ρflip_C54 hx)
      · rintro ⟨x, hx, rfl⟩
        exact ⟨ρ_flip x, hMaps_ρflip_C54 hx, by dsimp only; rw [hInvol_ρflip x hx]⟩

  have he1_O54 : e₁ '' O_54 = e '' O_54 := by
    dsimp [e₁]
    split_ifs
    · rfl
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx_C : x ∈ C_54 := hO54_sub_C54 hx
        rcases (hO54_iff x).mp hx with ⟨hlo, hhi⟩
        refine ⟨ρ_flip x, (hO54_iff _).mpr ?_, rfl⟩
        rw [hSup_ρflip x hx_C]
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨x, hx, rfl⟩
        have hx_C : x ∈ C_54 := hO54_sub_C54 hx
        rcases (hO54_iff x).mp hx with ⟨hlo, hhi⟩
        refine ⟨ρ_flip x, (hO54_iff _).mpr ?_, by dsimp only; rw [hInvol_ρflip x hx_C]⟩
        rw [hSup_ρflip x hx_C]
        exact ⟨by linarith, by linarith⟩

  have he1_Omid : e₁ '' O_mid = e '' O_mid := by
    dsimp [e₁]
    split_ifs
    · rfl
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx_C : x ∈ C_54 := hCmid_sub_C54 (hOmid_sub_Cmid hx)
        refine ⟨ρ_flip x, ?_, rfl⟩
        show 7 / 8 < supNorm3 (ρ_flip x) ∧ supNorm3 (ρ_flip x) < 9 / 8
        rw [hSup_ρflip x hx_C]
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      · rintro ⟨x, hx, rfl⟩
        have hx_C : x ∈ C_54 := hCmid_sub_C54 (hOmid_sub_Cmid hx)
        refine ⟨ρ_flip x, ?_, by dsimp only; rw [hInvol_ρflip x hx_C]⟩
        show 7 / 8 < supNorm3 (ρ_flip x) ∧ supNorm3 (ρ_flip x) < 9 / 8
        rw [hSup_ρflip x hx_C]
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

  have he1_S54 : e₁ '' (closedCube3 (5 / 4) \ openCube3 (5 / 4)) =
      e '' (closedCube3 r_cap \ openCube3 r_cap) := by
    rcases hk_cases with rfl | rfl
    · simp [e₁, r_cap]
    · have hk_ne : (0 : ℤ) ≠ -1 := by decide
      simp only [e₁, r_cap, if_neg hk_ne]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx_sup : supNorm3 x = 5 / 4 := (hSphere_iff (5 / 4) x).mp hx
        have hx_C : x ∈ C_54 := (hC54_iff x).mpr ⟨by linarith, by linarith⟩
        refine ⟨ρ_flip x, (hSphere_iff (3 / 4) _).mpr ?_, rfl⟩
        rw [hSup_ρflip x hx_C, hx_sup]
        norm_num
      · rintro ⟨x, hx, rfl⟩
        have hx_sup : supNorm3 x = 3 / 4 := (hSphere_iff (3 / 4) x).mp hx
        have hx_C : x ∈ C_54 := (hC54_iff x).mpr ⟨by linarith, by linarith⟩
        refine ⟨ρ_flip x, (hSphere_iff (5 / 4) _).mpr ?_, by dsimp only; rw [hInvol_ρflip x hx_C]⟩
        rw [hSup_ρflip x hx_C, hx_sup]
        norm_num

  have hCont_μ1 : Continuous μ₁ := by
    dsimp [μ₁]
    split_ifs
    · exact hCont_μtil.neg
    · exact hCont_μtil

  have hμ1_ext_R0 : ∀ y : R3, y ∉ openCube3 R₀ → μ₁ y = 0 := by
    intro y hy
    dsimp [μ₁]
    split_ifs
    · simp [hμtil_ext_R0 y hy]
    · exact hμtil_ext_R0 y hy

  have hμ1_lo : ∀ x : R3, 3 / 4 ≤ supNorm3 x → supNorm3 x ≤ 7 / 8 → μ₁ (e₁ x) = 1 := by
    intro x hlo hhi
    rcases hk_cases with rfl | rfl
    · dsimp [e₁, μ₁]
      rw [hμtil_Cminus x hlo hhi]
      norm_num
    · have hk_ne : (0 : ℤ) ≠ -1 := by decide
      simp only [e₁, μ₁, if_neg hk_ne]
      have hx_C : x ∈ C_54 := (hC54_iff x).mpr ⟨hlo, by linarith⟩
      have hr' : supNorm3 (ρ_flip x) = 2 - supNorm3 x := hSup_ρflip x hx_C
      rw [hμtil_Cplus (ρ_flip x) (by linarith) (by linarith)]
      norm_num

  have hμ1_mid : ∀ x : R3, 7 / 8 ≤ supNorm3 x → supNorm3 x ≤ 9 / 8 →
      μ₁ (e₁ x) = 9 / 2 - 4 * supNorm3 x := by
    intro x hlo hhi
    rcases hk_cases with rfl | rfl
    · dsimp [e₁, μ₁]
      rw [hμtil_Cmid x hlo hhi]
      push_cast
      ring
    · have hk_ne : (0 : ℤ) ≠ -1 := by decide
      simp only [e₁, μ₁, if_neg hk_ne]
      have hx_C : x ∈ C_54 := (hC54_iff x).mpr ⟨by linarith, by linarith⟩
      have hr' : supNorm3 (ρ_flip x) = 2 - supNorm3 x := hSup_ρflip x hx_C
      rw [hμtil_Cmid (ρ_flip x) (by linarith) (by linarith), hr']
      push_cast
      ring

  have hμ1_hi : ∀ x : R3, 9 / 8 ≤ supNorm3 x → supNorm3 x ≤ 5 / 4 → μ₁ (e₁ x) = 0 := by
    intro x hlo hhi
    rcases hk_cases with rfl | rfl
    · dsimp [e₁, μ₁]
      rw [hμtil_Cplus x hlo hhi]
      norm_num
    · have hk_ne : (0 : ℤ) ≠ -1 := by decide
      simp only [e₁, μ₁, if_neg hk_ne]
      have hx_C : x ∈ C_54 := (hC54_iff x).mpr ⟨by linarith, hhi⟩
      have hr' : supNorm3 (ρ_flip x) = 2 - supNorm3 x := hSup_ρflip x hx_C
      rw [hμtil_Cminus (ρ_flip x) (by linarith) (by linarith)]
      norm_num

  have hμ1_dichot : ∀ y : R3, y ∉ e₁ '' O_mid → μ₁ y = 0 ∨ μ₁ y = 1 := by
    intro y hy_not
    rw [he1_Omid] at hy_not
    rcases hk_cases with rfl | rfl
    · dsimp [μ₁]
      rcases hμtil_dichot y hy_not with h0 | h1
      · right; rw [h0]; norm_num
      · left; rw [h1]; norm_num
    · have hk_ne : (0 : ℤ) ≠ -1 := by decide
      simp only [μ₁, if_neg hk_ne]
      rcases hμtil_dichot y hy_not with h0 | h1
      · left; rw [h0]; norm_num
      · right; rw [h1]; norm_num

  let τ_plus : R3 → R3 := fun x => ((supNorm3 x + 1) / (2 * supNorm3 x)) • x
  let τ_plus_inv : R3 → R3 := fun z => ((2 * supNorm3 z - 1) / supNorm3 z) • z
  have hCont_τplus : ContinuousOn τ_plus C_54 := by
    refine ((hCont_sup.continuousOn.add continuousOn_const).div
      (continuousOn_const.mul hCont_sup.continuousOn) ?_).smul continuousOn_id
    intro x hx
    rcases (hC54_iff x).mp hx with ⟨hlo, _⟩
    change 2 * supNorm3 x ≠ 0
    linarith
  have hSup_τplus : ∀ x ∈ C_54, supNorm3 (τ_plus x) = (supNorm3 x + 1) / 2 := by
    intro x hx
    rcases (hC54_iff x).mp hx with ⟨hlo, _⟩
    have hr_pos : 0 < supNorm3 x := by linarith
    have hc_nonneg : 0 ≤ (supNorm3 x + 1) / (2 * supNorm3 x) :=
      div_nonneg (by linarith) (by linarith)
    dsimp [τ_plus]
    rw [hSup_smul _ _ hc_nonneg]
    field_simp [ne_of_gt hr_pos]
  have hMaps_τplus : Set.MapsTo τ_plus C_54 C_mid := by
    intro x hx
    rcases (hC54_iff x).mp hx with ⟨hlo, hhi⟩
    show 7 / 8 ≤ supNorm3 (τ_plus x) ∧ supNorm3 (τ_plus x) ≤ 9 / 8
    rw [hSup_τplus x hx]
    exact ⟨by linarith, by linarith⟩
  have hLeft_τplus : ∀ x ∈ C_54, τ_plus_inv (τ_plus x) = x := by
    intro x hx
    rcases (hC54_iff x).mp hx with ⟨hlo, _⟩
    have hr_ne : supNorm3 x ≠ 0 := by linarith
    have hr1_ne : supNorm3 x + 1 ≠ 0 := by linarith
    have hsup : supNorm3 (τ_plus x) = (supNorm3 x + 1) / 2 := hSup_τplus x hx
    dsimp only [τ_plus_inv]
    rw [hsup]
    dsimp only [τ_plus]
    rw [smul_smul]
    have hprod : ((2 * ((supNorm3 x + 1) / 2) - 1) / ((supNorm3 x + 1) / 2)) *
        ((supNorm3 x + 1) / (2 * supNorm3 x)) = 1 := by
      field_simp [hr_ne, hr1_ne]
      ring
    rw [hprod, one_smul]
  have hRight_τplus : ∀ z ∈ C_mid, τ_plus_inv z ∈ C_54 ∧ τ_plus (τ_plus_inv z) = z := by
    rintro z ⟨hlo, hhi⟩
    have hz_pos : 0 < supNorm3 z := by linarith
    have hz_ne : supNorm3 z ≠ 0 := ne_of_gt hz_pos
    have hc_nonneg : 0 ≤ (2 * supNorm3 z - 1) / supNorm3 z :=
      div_nonneg (by linarith) (le_of_lt hz_pos)
    have hsup_inv : supNorm3 (τ_plus_inv z) = 2 * supNorm3 z - 1 := by
      dsimp [τ_plus_inv]
      rw [hSup_smul _ _ hc_nonneg, div_mul_cancel₀ _ hz_ne]
    have hmem : τ_plus_inv z ∈ C_54 := by
      rw [hC54_iff, hsup_inv]
      exact ⟨by linarith, by linarith⟩
    refine ⟨hmem, ?_⟩
    have h2z_ne : 2 * supNorm3 z - 1 ≠ 0 := by linarith
    dsimp only [τ_plus]
    rw [hsup_inv]
    dsimp only [τ_plus_inv]
    rw [smul_smul]
    have hprod : (((2 * supNorm3 z - 1) + 1) / (2 * (2 * supNorm3 z - 1))) *
        ((2 * supNorm3 z - 1) / supNorm3 z) = 1 := by
      field_simp [hz_ne, h2z_ne]
      ring
    rw [hprod, one_smul]
  have hInj_τplus : Set.InjOn τ_plus C_54 := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = τ_plus_inv (τ_plus x₁) := (hLeft_τplus x₁ hx₁).symm
      _ = τ_plus_inv (τ_plus x₂) := by rw [hEq]
      _ = x₂ := hLeft_τplus x₂ hx₂
  have hτplus_S1 : ∀ x ∈ S_1, τ_plus x = x := by
    intro x hx
    have hx_sup : supNorm3 x = 1 := (hSphere_iff 1 x).mp hx
    dsimp [τ_plus]
    rw [hx_sup]
    norm_num

  let e_norm : R3 → R3 := fun x => e₁ (τ_plus x)
  have hMaps_τplus_C54 : Set.MapsTo τ_plus C_54 C_54 :=
    fun x hx => hCmid_sub_C54 (hMaps_τplus hx)
  have hCont_enorm : ContinuousOn e_norm C_54 :=
    hCont_e1.comp hCont_τplus hMaps_τplus_C54
  have hInj_enorm : Set.InjOn e_norm C_54 :=
    hInj_e1.comp hInj_τplus hMaps_τplus_C54
  have henorm_S1 : ∀ x ∈ S_1, e_norm x = e₁ x := by
    intro x hx
    dsimp [e_norm]
    rw [hτplus_S1 x hx]
  have henorm_C54_eq : e_norm '' C_54 = e₁ '' C_mid := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨τ_plus x, hMaps_τplus hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hmem, hright⟩ := hRight_τplus z hz
      exact ⟨τ_plus_inv z, hmem, congrArg e₁ hright⟩
  have hClosed_enormC54 : IsClosed (e_norm '' C_54) :=
    (hComp_C54.image_of_continuousOn hCont_enorm).isClosed
  have hμ1_enorm : ∀ x ∈ C_54, μ₁ (e_norm x) = 5 / 2 - 2 * supNorm3 x := by
    intro x hx
    have hτ := hMaps_τplus hx
    dsimp [e_norm]
    rw [hμ1_mid (τ_plus x) hτ.1 hτ.2, hSup_τplus x hx]
    ring
  have hμ1_not_enorm : ∀ y : R3, y ∉ e_norm '' C_54 → μ₁ y = 0 ∨ μ₁ y = 1 := by
    intro y hy_not
    apply hμ1_dichot
    intro hy_Om
    apply hy_not
    rw [henorm_C54_eq]
    exact Set.image_mono hOmid_sub_Cmid hy_Om

  let U_in : Set R3 := (e_norm '' C_54)ᶜ ∩ {y : R3 | 1 / 2 < μ₁ y}
  let U_out : Set R3 := (e_norm '' C_54)ᶜ ∩ {y : R3 | μ₁ y < 1 / 2}
  have hOpen_Uin : IsOpen U_in :=
    hClosed_enormC54.isOpen_compl.inter (isOpen_lt continuous_const hCont_μ1)
  have hOpen_Uout : IsOpen U_out :=
    hClosed_enormC54.isOpen_compl.inter (isOpen_lt hCont_μ1 continuous_const)

  have hNE_Uin : U_in.Nonempty := by
    let x_wit : R3 := BraidClosure.mkR3 (13 / 16) 0 0
    have hx_wit_sup : supNorm3 x_wit = 13 / 16 := by
      dsimp [supNorm3, x_wit]; rw [hmk0, hmk1, hmk2]; norm_num
    have hx_wit_C : x_wit ∈ C_54 :=
      (hC54_iff x_wit).mpr ⟨by linarith [hx_wit_sup], by linarith [hx_wit_sup]⟩
    refine ⟨e₁ x_wit, ⟨?_, ?_⟩⟩
    · rw [Set.mem_compl_iff, henorm_C54_eq]
      rintro ⟨z, hz_mid, hEq⟩
      have hxz : z = x_wit := hInj_e1 (hCmid_sub_C54 hz_mid) hx_wit_C hEq
      linarith [hz_mid.1, hxz ▸ hx_wit_sup]
    · show 1 / 2 < μ₁ (e₁ x_wit)
      rw [hμ1_lo x_wit (by linarith [hx_wit_sup]) (by linarith [hx_wit_sup])]
      norm_num

  have hNE_Uout : U_out.Nonempty := by
    refine ⟨y_inf, ⟨?_, ?_⟩⟩
    · rw [Set.mem_compl_iff, henorm_C54_eq]
      intro hy_mem
      have hy_K : y_inf ∈ K_lift := by
        dsimp [K_lift]
        rw [← he1_C54]
        exact Set.image_mono hCmid_sub_C54 hy_mem
      exact hy_inf_not_R0 (hKlift_sub_R0 hy_K)
    · show μ₁ y_inf < 1 / 2
      rw [hμ1_ext_R0 y_inf hy_inf_not_R0]
      norm_num

  have hBounded_Uin : Bornology.IsBounded U_in := by
    refine (hCompactCube R₀).isBounded.subset ?_
    intro y hy
    have h_in_open : y ∈ openCube3 R₀ := by
      by_contra hnot
      have h0 := hμ1_ext_R0 y hnot
      have hgt : 1 / 2 < μ₁ y := hy.2
      linarith
    exact fun i => le_of_lt (h_in_open i)

  have hDisj_Uin_Uout : Disjoint U_in U_out := by
    refine Set.disjoint_left.mpr ?_
    intro y hin hout
    have h1 : 1 / 2 < μ₁ y := hin.2
    have h2 : μ₁ y < 1 / 2 := hout.2
    linarith

  have hCompl_enorm : (e_norm '' C_54)ᶜ = U_in ∪ U_out := by
    ext y
    simp only [U_in, U_out, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_setOf_eq]
    constructor
    · intro hy_not
      rcases hμ1_not_enorm y hy_not with h0 | h1
      · exact Or.inr ⟨hy_not, by linarith⟩
      · exact Or.inl ⟨hy_not, by linarith⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

  have hFrontier_Uin : closure U_in \ U_in ⊆
      e_norm '' (closedCube3 (3 / 4) \ openCube3 (3 / 4)) := by
    have hSub1 : U_in ⊆ {y : R3 | 1 ≤ μ₁ y} := by
      intro y ⟨hy_not, hy_gt⟩
      change 1 / 2 < μ₁ y at hy_gt
      show 1 ≤ μ₁ y
      rcases hμ1_not_enorm y hy_not with h0 | h1
      · linarith
      · exact ge_of_eq h1
    have hCl1 : closure U_in ⊆ {y : R3 | 1 ≤ μ₁ y} :=
      closure_minimal hSub1 (isClosed_le continuous_const hCont_μ1)
    rintro y ⟨hy_cl, hy_not_Uin⟩
    have hμ_ge : 1 ≤ μ₁ y := hCl1 hy_cl
    have hy_in_enorm : y ∈ e_norm '' C_54 := by
      by_contra hnot
      exact hy_not_Uin ⟨hnot, show 1 / 2 < μ₁ y by linarith⟩
    rcases hy_in_enorm with ⟨x, hx_C, rfl⟩
    rcases (hC54_iff x).mp hx_C with ⟨hlo, _⟩
    have hval := hμ1_enorm x hx_C
    have hx_eq : supNorm3 x = 3 / 4 := by linarith
    exact ⟨x, (hSphere_iff (3 / 4) x).mpr hx_eq, rfl⟩

  have hFrontier_Uout : closure U_out \ U_out ⊆
      e_norm '' (closedCube3 (5 / 4) \ openCube3 (5 / 4)) := by
    have hSub0 : U_out ⊆ {y : R3 | μ₁ y ≤ 0} := by
      intro y ⟨hy_not, hy_lt⟩
      change μ₁ y < 1 / 2 at hy_lt
      show μ₁ y ≤ 0
      rcases hμ1_not_enorm y hy_not with h0 | h1
      · exact le_of_eq h0
      · linarith
    have hCl0 : closure U_out ⊆ {y : R3 | μ₁ y ≤ 0} :=
      closure_minimal hSub0 (isClosed_le hCont_μ1 continuous_const)
    rintro y ⟨hy_cl, hy_not_Uout⟩
    have hμ_le : μ₁ y ≤ 0 := hCl0 hy_cl
    have hy_in_enorm : y ∈ e_norm '' C_54 := by
      by_contra hnot
      exact hy_not_Uout ⟨hnot, show μ₁ y < 1 / 2 by linarith⟩
    rcases hy_in_enorm with ⟨x, hx_C, rfl⟩
    rcases (hC54_iff x).mp hx_C with ⟨_, hhi⟩
    have hval := hμ1_enorm x hx_C
    have hx_eq : supNorm3 x = 5 / 4 := by linarith
    exact ⟨x, (hSphere_iff (5 / 4) x).mpr hx_eq, rfl⟩

  obtain ⟨B_homeo, B_homeo_inv, hCont_Bh, hCont_Bhi, hMaps_Bh, hMaps_Bhi,
      hLeft_Bh, hRight_Bh, hBdry_Bh⟩ :=
    hBrown e_norm U_in U_out hCont_enorm hInj_enorm hOpen_Uin hOpen_Uout
      hNE_Uin hNE_Uout hBounded_Uin hDisj_Uin_Uout hCompl_enorm hFrontier_Uin hFrontier_Uout

  let E_in : Set R3 := U_in ∪ e_norm '' (closedCube3 1 \ openCube3 (3 / 4))
  have hBdry_Bh_e1 : ∀ x ∈ S_1, B_homeo x = e₁ x :=
    fun x hx => (hBdry_Bh x hx).trans (henorm_S1 x hx)
  have hInj_Bh : Set.InjOn B_homeo (closedCube3 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    calc x₁ = B_homeo_inv (B_homeo x₁) := (hLeft_Bh x₁ hx₁).symm
      _ = B_homeo_inv (B_homeo x₂) := by rw [hEq]
      _ = x₂ := hLeft_Bh x₂ hx₂
  have hImg_Bh_C1 : B_homeo '' closedCube3 1 = E_in := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hMaps_Bh hx
    · intro hy
      exact ⟨B_homeo_inv y, hMaps_Bhi hy, hRight_Bh y hy⟩

  have hEin_eq : E_in = {y : R3 | 1 / 2 ≤ μ₁ y} := by
    ext y
    constructor
    · rintro (⟨_, hgt⟩ | ⟨x, hx, rfl⟩)
      · change 1 / 2 < μ₁ y at hgt
        exact le_of_lt hgt
      · rw [Set.mem_diff, hClosedCube_iff, hOpenCube_iff, not_lt] at hx
        have hx_C : x ∈ C_54 := (hC54_iff x).mpr ⟨hx.2, by linarith [hx.1]⟩
        show 1 / 2 ≤ μ₁ (e_norm x)
        rw [hμ1_enorm x hx_C]
        linarith [hx.1]
    · intro hge
      change 1 / 2 ≤ μ₁ y at hge
      by_cases hy_en : y ∈ e_norm '' C_54
      · rcases hy_en with ⟨x, hx_C, rfl⟩
        have hval := hμ1_enorm x hx_C
        rcases (hC54_iff x).mp hx_C with ⟨hlo, _⟩
        have hx_le1 : supNorm3 x ≤ 1 := by linarith
        refine Or.inr ⟨x, ?_, rfl⟩
        rw [Set.mem_diff, hClosedCube_iff, hOpenCube_iff, not_lt]
        exact ⟨hx_le1, hlo⟩
      · rcases hμ1_not_enorm y hy_en with h0 | h1
        · linarith
        · exact Or.inl ⟨hy_en, show 1 / 2 < μ₁ y by linarith⟩

  have hHalf_eq_S1 : {y : R3 | μ₁ y = 1 / 2} = e₁ '' S_1 := by
    ext y
    constructor
    · intro hy_half
      change μ₁ y = 1 / 2 at hy_half
      have hy_en : y ∈ e_norm '' C_54 := by
        by_contra hnot
        rcases hμ1_not_enorm y hnot with h0 | h1 <;> linarith
      rcases hy_en with ⟨x, hx_C, rfl⟩
      have hval := hμ1_enorm x hx_C
      have hx_sup : supNorm3 x = 1 := by linarith
      have hx_S1 : x ∈ S_1 := (hSphere_iff 1 x).mpr hx_sup
      rw [henorm_S1 x hx_S1]
      exact Set.mem_image_of_mem e₁ hx_S1
    · rintro ⟨x, hx_S1, rfl⟩
      have hx_sup : supNorm3 x = 1 := (hSphere_iff 1 x).mp hx_S1
      show μ₁ (e₁ x) = 1 / 2
      rw [hμ1_mid x (by linarith) (by linarith), hx_sup]
      norm_num

  let U_ball : Set R3 := {y : R3 | 1 / 2 < μ₁ y}
  have hOpen_Uball : IsOpen U_ball := isOpen_lt continuous_const hCont_μ1
  have hImg_Bh_open1 : B_homeo '' openCube3 1 = U_ball := by
    ext y
    constructor
    · rintro ⟨x, hx_open, rfl⟩
      have hx_cl : x ∈ closedCube3 1 := fun i => le_of_lt (hx_open i)
      have hy_Ein : B_homeo x ∈ E_in := hMaps_Bh hx_cl
      rw [hEin_eq] at hy_Ein
      change 1 / 2 ≤ μ₁ (B_homeo x) at hy_Ein
      rcases lt_or_eq_of_le hy_Ein with hlt | heq
      · exact hlt
      · exfalso
        have hy_S1 : B_homeo x ∈ e₁ '' S_1 := by
          rw [← hHalf_eq_S1]; exact heq.symm
        rcases hy_S1 with ⟨x', hx'_S1, hEq_e⟩
        rw [← hBdry_Bh_e1 x' hx'_S1] at hEq_e
        have hxx' : x' = x := hInj_Bh hx'_S1.1 hx_cl hEq_e
        exact hx'_S1.2 (hxx' ▸ hx_open)
    · intro hy_gt
      change 1 / 2 < μ₁ y at hy_gt
      have hy_Ein : y ∈ E_in := by
        rw [hEin_eq]
        show 1 / 2 ≤ μ₁ y
        exact le_of_lt hy_gt
      rw [← hImg_Bh_C1] at hy_Ein
      rcases hy_Ein with ⟨x, hx_cl, rfl⟩
      by_cases hx_open : x ∈ openCube3 1
      · exact Set.mem_image_of_mem B_homeo hx_open
      · exfalso
        have hx_S1 : x ∈ S_1 := ⟨hx_cl, hx_open⟩
        have hy_half : μ₁ (B_homeo x) = 1 / 2 := by
          change B_homeo x ∈ {z : R3 | μ₁ z = 1 / 2}
          rw [hHalf_eq_S1, hBdry_Bh_e1 x hx_S1]
          exact Set.mem_image_of_mem e₁ hx_S1
        change 1 / 2 < μ₁ (B_homeo x) at hy_gt
        linarith

  let C_outer : Set R3 := closedCube3 (5 / 4) \ openCube3 1
  have hCouter_iff : ∀ y : R3, y ∈ C_outer ↔ 1 ≤ supNorm3 y ∧ supNorm3 y ≤ 5 / 4 := by
    intro y
    change y ∈ closedCube3 (5 / 4) \ openCube3 1 ↔ _
    rw [Set.mem_diff, hClosedCube_iff, hOpenCube_iff, not_lt]
    exact and_comm
  have hCouter_sub_C54 : C_outer ⊆ C_54 := by
    intro y hy
    rcases (hCouter_iff y).mp hy with ⟨hlo, hhi⟩
    exact (hC54_iff y).mpr ⟨by linarith, hhi⟩
  have hClosed_Couter : IsClosed C_outer :=
    (hClosedCube (5 / 4)).sdiff (hOpenCube 1)
  have hUnion_C54_full : closedCube3 (5 / 4) = closedCube3 1 ∪ C_outer := by
    ext y
    simp only [C_outer, Set.mem_union, Set.mem_diff, hClosedCube_iff, hOpenCube_iff, not_lt]
    constructor
    · intro hy
      rcases le_or_gt (supNorm3 y) 1 with hle | hgt
      · exact Or.inl hle
      · exact Or.inr ⟨hy, le_of_lt hgt⟩
    · rintro (hle | ⟨hy, _⟩)
      · linarith
      · exact hy

  have hμ1_lt_outer : ∀ y : R3, 1 < supNorm3 y → supNorm3 y ≤ 5 / 4 → μ₁ (e₁ y) < 1 / 2 := by
    intro y hlo hhi
    by_cases h98 : supNorm3 y ≤ 9 / 8
    · rw [hμ1_mid y (by linarith) h98]
      linarith
    · rw [hμ1_hi y (by linarith) hhi]
      norm_num

  have hμ1_gt_inner : ∀ y : R3, 3 / 4 ≤ supNorm3 y → supNorm3 y < 1 → 1 / 2 < μ₁ (e₁ y) := by
    intro y hlo hhi
    by_cases h78 : supNorm3 y ≤ 7 / 8
    · rw [hμ1_lo y hlo h78]
      norm_num
    · rw [hμ1_mid y (by linarith) (by linarith)]
      linarith

  let B_raw : R3 → R3 := fun y => if y ∈ closedCube3 1 then B_homeo y else e₁ y
  let E_cap : Set R3 := E_in ∪ e₁ '' C_outer
  let U_cap : Set R3 := U_ball ∪ e₁ '' O_54

  have hOpen_Ucap : IsOpen U_cap := by
    dsimp [U_cap]
    rw [he1_O54]
    exact hOpen_Uball.union hOpen_eO54

  have hBraw_on_C1 : ∀ y ∈ closedCube3 1, B_raw y = B_homeo y :=
    fun y hy => if_pos hy
  have hBraw_on_Couter : ∀ y ∈ C_outer, B_raw y = e₁ y := by
    intro y hy
    dsimp [B_raw]
    split_ifs with hy_cl
    · have hy_S1 : y ∈ S_1 := ⟨hy_cl, hy.2⟩
      exact hBdry_Bh_e1 y hy_S1
    · rfl

  have hCont_Braw : ContinuousOn B_raw (closedCube3 (5 / 4)) := by
    rw [hUnion_C54_full]
    exact ContinuousOn.union_of_isClosed
      (hCont_Bh.congr hBraw_on_C1)
      ((hCont_e1.mono hCouter_sub_C54).congr hBraw_on_Couter)
      (hClosedCube 1) hClosed_Couter

  have hImg_Braw_C54 : B_raw '' closedCube3 (5 / 4) = E_cap := by
    rw [hUnion_C54_full, Set.image_union]
    have h1 : B_raw '' closedCube3 1 = E_in := by
      rw [Set.image_congr hBraw_on_C1, hImg_Bh_C1]
    have h2 : B_raw '' C_outer = e₁ '' C_outer :=
      Set.image_congr hBraw_on_Couter
    rw [h1, h2]

  have hComp_Ecap : IsCompact E_cap := by
    rw [← hImg_Braw_C54]
    exact (hCompactCube (5 / 4)).image_of_continuousOn hCont_Braw

  have hInj_Braw : Set.InjOn B_raw (closedCube3 (5 / 4)) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hr₁_hi : supNorm3 y₁ ≤ 5 / 4 := (hClosedCube_iff (5 / 4) y₁).mp hy₁
    have hr₂_hi : supNorm3 y₂ ≤ 5 / 4 := (hClosedCube_iff (5 / 4) y₂).mp hy₂
    by_cases h1 : y₁ ∈ closedCube3 1 <;> by_cases h2 : y₂ ∈ closedCube3 1
    · rw [hBraw_on_C1 y₁ h1, hBraw_on_C1 y₂ h2] at hEq
      exact hInj_Bh h1 h2 hEq
    · exfalso
      have hr₂_gt : 1 < supNorm3 y₂ := by
        rw [hClosedCube_iff, not_le] at h2; exact h2
      have hge : 1 / 2 ≤ μ₁ (B_raw y₁) := by
        rw [hBraw_on_C1 y₁ h1]
        have hmem : B_homeo y₁ ∈ E_in := hMaps_Bh h1
        rwa [hEin_eq] at hmem
      have hlt : μ₁ (B_raw y₂) < 1 / 2 := by
        dsimp [B_raw]
        rw [if_neg h2]
        exact hμ1_lt_outer y₂ hr₂_gt hr₂_hi
      rw [hEq] at hge
      linarith
    · exfalso
      have hr₁_gt : 1 < supNorm3 y₁ := by
        rw [hClosedCube_iff, not_le] at h1; exact h1
      have hlt : μ₁ (B_raw y₁) < 1 / 2 := by
        dsimp [B_raw]
        rw [if_neg h1]
        exact hμ1_lt_outer y₁ hr₁_gt hr₁_hi
      have hge : 1 / 2 ≤ μ₁ (B_raw y₂) := by
        rw [hBraw_on_C1 y₂ h2]
        have hmem : B_homeo y₂ ∈ E_in := hMaps_Bh h2
        rwa [hEin_eq] at hmem
      rw [hEq] at hlt
      linarith
    · have hr₁_gt : 1 < supNorm3 y₁ := by rw [hClosedCube_iff, not_le] at h1; exact h1
      have hr₂_gt : 1 < supNorm3 y₂ := by rw [hClosedCube_iff, not_le] at h2; exact h2
      dsimp [B_raw] at hEq
      rw [if_neg h1, if_neg h2] at hEq
      exact hInj_e1
        ((hC54_iff y₁).mpr ⟨by linarith, hr₁_hi⟩)
        ((hC54_iff y₂).mpr ⟨by linarith, hr₂_hi⟩)
        hEq

  have hImg_Braw_open54 : B_raw '' openCube3 (5 / 4) = U_cap := by
    ext z
    constructor
    · rintro ⟨y, hy_op, rfl⟩
      have hr_lt : supNorm3 y < 5 / 4 := (hOpenCube_iff (5 / 4) y).mp hy_op
      by_cases hy_op1 : y ∈ openCube3 1
      · have hy_cl1 : y ∈ closedCube3 1 := fun i => le_of_lt (hy_op1 i)
        rw [hBraw_on_C1 y hy_cl1]
        refine Or.inl ?_
        rw [← hImg_Bh_open1]
        exact Set.mem_image_of_mem B_homeo hy_op1
      · have hr_ge1 : 1 ≤ supNorm3 y := by
          rw [hOpenCube_iff, not_lt] at hy_op1; exact hy_op1
        have hy_Cout : y ∈ C_outer := (hCouter_iff y).mpr ⟨hr_ge1, le_of_lt hr_lt⟩
        rw [hBraw_on_Couter y hy_Cout]
        refine Or.inr (Set.mem_image_of_mem e₁ ?_)
        exact (hO54_iff y).mpr ⟨by linarith, hr_lt⟩
    · rintro (hz_Uball | ⟨y, hy_O54, rfl⟩)
      · rw [← hImg_Bh_open1] at hz_Uball
        rcases hz_Uball with ⟨y, hy_op1, rfl⟩
        have hy_cl1 : y ∈ closedCube3 1 := fun i => le_of_lt (hy_op1 i)
        have hy_op54 : y ∈ openCube3 (5 / 4) := by
          rw [hOpenCube_iff]
          linarith [(hOpenCube_iff 1 y).mp hy_op1]
        exact ⟨y, hy_op54, hBraw_on_C1 y hy_cl1⟩
      · rcases (hO54_iff y).mp hy_O54 with ⟨hr_lo, hr_hi⟩
        rcases lt_or_ge (supNorm3 y) 1 with hr_lt1 | hr_ge1
        · have hz_Uball : e₁ y ∈ U_ball :=
            hμ1_gt_inner y (le_of_lt hr_lo) hr_lt1
          rw [← hImg_Bh_open1] at hz_Uball
          rcases hz_Uball with ⟨w, hw_op1, hw_eq⟩
          have hw_cl1 : w ∈ closedCube3 1 := fun i => le_of_lt (hw_op1 i)
          have hw_op54 : w ∈ openCube3 (5 / 4) := by
            rw [hOpenCube_iff]
            linarith [(hOpenCube_iff 1 w).mp hw_op1]
          exact ⟨w, hw_op54, (hBraw_on_C1 w hw_cl1).trans hw_eq⟩
        · have hy_Cout : y ∈ C_outer := (hCouter_iff y).mpr ⟨hr_ge1, le_of_lt hr_hi⟩
          have hy_op54 : y ∈ openCube3 (5 / 4) := (hOpenCube_iff (5 / 4) y).mpr hr_hi
          exact ⟨y, hy_op54, hBraw_on_Couter y hy_Cout⟩

  have hImg_Braw_S54 : B_raw '' (closedCube3 (5 / 4) \ openCube3 (5 / 4)) = E_cap \ U_cap := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy_cl, hy_not_op⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hImg_Braw_C54]
        exact Set.mem_image_of_mem B_raw hy_cl
      · rw [← hImg_Braw_open54]
        rintro ⟨y', hy'_op, hEq⟩
        have hy'_cl : y' ∈ closedCube3 (5 / 4) := fun i => le_of_lt (hy'_op i)
        have hyy' : y' = y := hInj_Braw hy'_cl hy_cl hEq
        exact hy_not_op (hyy' ▸ hy'_op)
    · rintro ⟨hz_E, hz_not_U⟩
      rw [← hImg_Braw_C54] at hz_E
      rcases hz_E with ⟨y, hy_cl, rfl⟩
      by_cases hy_op : y ∈ openCube3 (5 / 4)
      · exfalso
        apply hz_not_U
        rw [← hImg_Braw_open54]
        exact Set.mem_image_of_mem B_raw hy_op
      · exact ⟨y, ⟨hy_cl, hy_op⟩, rfl⟩

  have hBdry_Ecap_eq_e : E_cap \ U_cap = e '' (closedCube3 r_cap \ openCube3 r_cap) := by
    rw [← hImg_Braw_S54, ← he1_S54]
    refine Set.image_congr ?_
    intro y hy
    have hy_Cout : y ∈ C_outer := by
      rw [hCouter_iff, (hSphere_iff (5 / 4) y).mp hy]
      exact ⟨by norm_num, le_rfl⟩
    exact hBraw_on_Couter y hy_Cout

  let B_cap : R3 → R3 := fun x => B_raw ((5 / 4 : ℝ) • x)
  have h54_45 : ∀ y : R3, (5 / 4 : ℝ) • ((4 / 5 : ℝ) • y) = y := by
    intro y
    have hmul : (5 / 4 : ℝ) * (4 / 5 : ℝ) = 1 := by norm_num
    rw [smul_smul, hmul, one_smul]
  have h45_54 : ∀ x : R3, (4 / 5 : ℝ) • ((5 / 4 : ℝ) • x) = x := by
    intro x
    have hmul : (4 / 5 : ℝ) * (5 / 4 : ℝ) = 1 := by norm_num
    rw [smul_smul, hmul, one_smul]

  have hScale_C1 : ((fun x : R3 => (5 / 4 : ℝ) • x) '' closedCube3 1) = closedCube3 (5 / 4) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hClosedCube_iff, hSup_smul _ _ (by norm_num)]
      linarith [(hClosedCube_iff 1 x).mp hx]
    · intro hy
      refine ⟨(4 / 5 : ℝ) • y, ?_, h54_45 y⟩
      rw [hClosedCube_iff, hSup_smul _ _ (by norm_num)]
      linarith [(hClosedCube_iff (5 / 4) y).mp hy]

  have hScale_open1 : ((fun x : R3 => (5 / 4 : ℝ) • x) '' openCube3 1) = openCube3 (5 / 4) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hOpenCube_iff, hSup_smul _ _ (by norm_num)]
      linarith [(hOpenCube_iff 1 x).mp hx]
    · intro hy
      refine ⟨(4 / 5 : ℝ) • y, ?_, h54_45 y⟩
      rw [hOpenCube_iff, hSup_smul _ _ (by norm_num)]
      linarith [(hOpenCube_iff (5 / 4) y).mp hy]

  have hScale_S1 : ((fun x : R3 => (5 / 4 : ℝ) • x) '' S_1) =
      closedCube3 (5 / 4) \ openCube3 (5 / 4) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hSphere_iff, hSup_smul _ _ (by norm_num), (hSphere_iff 1 x).mp hx]
      norm_num
    · intro hy
      refine ⟨(4 / 5 : ℝ) • y, ?_, h54_45 y⟩
      rw [hSphere_iff, hSup_smul _ _ (by norm_num), (hSphere_iff (5 / 4) y).mp hy]
      norm_num

  have hCont_scale54 : Continuous (fun x : R3 => (5 / 4 : ℝ) • x) :=
    (continuous_const : Continuous fun _ : R3 => (5 / 4 : ℝ)).smul continuous_id

  have hCont_Bcap : ContinuousOn B_cap (closedCube3 1) :=
    show ContinuousOn (B_raw ∘ fun x : R3 => (5 / 4 : ℝ) • x) (closedCube3 1) from
      hCont_Braw.comp hCont_scale54.continuousOn
        (fun x hx => by rw [← hScale_C1]; exact Set.mem_image_of_mem _ hx)

  have hInj_Bcap : Set.InjOn B_cap (closedCube3 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hy₁ : (5 / 4 : ℝ) • x₁ ∈ closedCube3 (5 / 4) := by
      rw [← hScale_C1]; exact Set.mem_image_of_mem _ hx₁
    have hy₂ : (5 / 4 : ℝ) • x₂ ∈ closedCube3 (5 / 4) := by
      rw [← hScale_C1]; exact Set.mem_image_of_mem _ hx₂
    have hsm_eq : (5 / 4 : ℝ) • x₁ = (5 / 4 : ℝ) • x₂ := hInj_Braw hy₁ hy₂ hEq
    calc x₁ = (4 / 5 : ℝ) • ((5 / 4 : ℝ) • x₁) := (h45_54 x₁).symm
      _ = (4 / 5 : ℝ) • ((5 / 4 : ℝ) • x₂) := by rw [hsm_eq]
      _ = x₂ := h45_54 x₂

  have hImg_Bcap_C1 : B_cap '' closedCube3 1 = E_cap := by
    dsimp [B_cap]
    rw [← Set.image_image, hScale_C1, hImg_Braw_C54]

  have hMaps_Bcap : Set.MapsTo B_cap (closedCube3 1) E_cap := by
    intro x hx
    rw [← hImg_Bcap_C1]
    exact Set.mem_image_of_mem B_cap hx

  have hImg_Bcap_open1 : B_cap '' openCube3 1 = U_cap := by
    dsimp [B_cap]
    rw [← Set.image_image, hScale_open1, hImg_Braw_open54]

  have hImg_Bcap_S1 : B_cap '' S_1 = E_cap \ U_cap := by
    dsimp [B_cap]
    rw [← Set.image_image, hScale_S1, hImg_Braw_S54]

  haveI : CompactSpace ↥(closedCube3 1) := isCompact_iff_compactSpace.mp (hCompactCube 1)
  let equiv_Bcap : ↥(closedCube3 1) ≃ ↥E_cap :=
    Equiv.ofBijective
      (fun x => ⟨B_cap x.1, hMaps_Bcap x.2⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hInj_Bcap x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨y, hy⟩ => by
         rw [← hImg_Bcap_C1] at hy
         rcases hy with ⟨x, hx, rfl⟩
         exact ⟨⟨x, hx⟩, rfl⟩⟩
  have hCont_equiv_Bcap : Continuous ⇑equiv_Bcap :=
    (hCont_of_univ
      (hCont_Bcap.comp continuous_subtype_val.continuousOn (fun x _ => x.2))).subtype_mk _
  have hCont_equiv_Bcap_symm : Continuous ⇑equiv_Bcap.symm :=
    hCont_equiv_Bcap.continuous_symm_of_equiv_compact_to_t2
  let B_cap_inv : R3 → R3 := fun y =>
    if hy : y ∈ E_cap then (equiv_Bcap.symm ⟨y, hy⟩).1 else 0
  have hCont_Bcap_inv : ContinuousOn B_cap_inv E_cap := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : E_cap.domRestrict B_cap_inv = fun y : ↥E_cap => (equiv_Bcap.symm y).1 := by
      funext ⟨y, hy⟩
      change (if hy' : y ∈ E_cap then (equiv_Bcap.symm ⟨y, hy'⟩).1 else 0) =
        (equiv_Bcap.symm ⟨y, hy⟩).1
      exact dif_pos hy
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_equiv_Bcap_symm
  have hMaps_Bcap_inv : Set.MapsTo B_cap_inv E_cap (closedCube3 1) := by
    intro y hy
    dsimp [B_cap_inv]
    rw [dif_pos hy]
    exact (equiv_Bcap.symm ⟨y, hy⟩).2
  have hLeft_Bcap : ∀ x ∈ closedCube3 1, B_cap_inv (B_cap x) = x := by
    intro x hx
    have hy : B_cap x ∈ E_cap := hMaps_Bcap hx
    dsimp [B_cap_inv]
    rw [dif_pos hy]
    have hsymm : equiv_Bcap.symm ⟨B_cap x, hy⟩ = ⟨x, hx⟩ :=
      equiv_Bcap.symm_apply_apply ⟨x, hx⟩
    exact congrArg Subtype.val hsymm
  have hRight_Bcap : ∀ y ∈ E_cap, B_cap (B_cap_inv y) = y := by
    intro y hy
    dsimp [B_cap_inv]
    rw [dif_pos hy]
    exact Subtype.ext_iff.mp (equiv_Bcap.apply_symm_apply ⟨y, hy⟩)

  
  
  
  have hOpen_proj_Ucap : IsOpen (torus3Proj '' U_cap) :=
    hOpenMap_torus3Proj U_cap hOpen_Ucap

  have hSrcap_sub_C54 : closedCube3 r_cap \ openCube3 r_cap ⊆ C_54 := by
    intro x hx
    have hx_sup : supNorm3 x = r_cap := (hSphere_iff r_cap x).mp hx
    rw [hC54_iff, hx_sup]
    rcases hrcap_or with h34 | h54
    · rw [h34]; exact ⟨le_rfl, by norm_num⟩
    · rw [h54]; exact ⟨by norm_num, le_rfl⟩

  have hProj_bdry_eq : torus3Proj '' (E_cap \ U_cap) =
      f '' (closedCube3 r_cap \ openCube3 r_cap) := by
    rw [hBdry_Ecap_eq_e, Set.image_image]
    exact Set.image_congr (fun x hx => hProj_e x (hSrcap_sub_C54 hx))

  have hf_O54_sub_proj_Ucap : f '' O_54 ⊆ torus3Proj '' U_cap := by
    have hf_eq : f '' O_54 = torus3Proj '' (e '' O_54) := by
      rw [Set.image_image]
      exact Set.image_congr (fun x hx => (hProj_e x (hO54_sub_C54 hx)).symm)
    rw [hf_eq]
    refine Set.image_mono ?_
    dsimp [U_cap]
    rw [he1_O54]
    exact Set.subset_union_right

  let Sig_cap : Set R3 := E_cap \ U_cap
  have hInj_proj_Sig : Set.InjOn torus3Proj Sig_cap := by
    intro y₁ hy₁ y₂ hy₂ hEq
    change y₁ ∈ E_cap \ U_cap at hy₁
    change y₂ ∈ E_cap \ U_cap at hy₂
    rw [hBdry_Ecap_eq_e] at hy₁ hy₂
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    have hx₁_C : x₁ ∈ C_54 := hSrcap_sub_C54 hx₁
    have hx₂_C : x₂ ∈ C_54 := hSrcap_sub_C54 hx₂
    rw [hProj_e x₁ hx₁_C, hProj_e x₂ hx₂_C] at hEq
    exact congrArg e (hInj_f hx₁_C hx₂_C hEq)

  have hPre_C1 : IsPreconnected (closedCube3 1) := by
    have hEqBox : closedCube3 1 =
        {x : R3 | -(1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1} := by
      ext x
      simp only [closedCube3, Set.mem_setOf_eq]
      constructor
      · intro hx
        rcases abs_le.mp (hx 0) with ⟨h0a, h0b⟩
        rcases abs_le.mp (hx 1) with ⟨h1a, h1b⟩
        rcases abs_le.mp (hx 2) with ⟨h2a, h2b⟩
        exact ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
      · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ i
        fin_cases i
        · exact abs_le.mpr ⟨h0a, h0b⟩
        · exact abs_le.mpr ⟨h1a, h1b⟩
        · exact abs_le.mpr ⟨h2a, h2b⟩
    rw [hEqBox]
    exact (hBoxConv _ _ _ _ _ _).isPreconnected

  have hPre_Ecap : IsPreconnected E_cap := by
    rw [← hImg_Bcap_C1]
    exact hPre_C1.image B_cap hCont_Bcap

  have hPre_Sig : IsPreconnected Sig_cap := by
    change IsPreconnected (E_cap \ U_cap)
    rw [← hImg_Bcap_S1]
    exact hPre_S1.image B_cap (hCont_Bcap.mono Set.diff_subset)

  have hUcap_sub_Ecap : U_cap ⊆ E_cap := by
    rw [← hImg_Bcap_open1, ← hImg_Bcap_C1]
    exact Set.image_mono (fun _ hx i => le_of_lt (hx i))

  have hOpen_Ecap_compl : IsOpen E_capᶜ := hComp_Ecap.isClosed.isOpen_compl
  have hDisj_Ucap_compl : Disjoint U_cap E_capᶜ :=
    Set.disjoint_left.mpr (fun _ hy hny => hny (hUcap_sub_Ecap hy))

  have hNot_Sig_sub : ∀ y : R3, y ∉ Sig_cap → y ∈ U_cap ∪ E_capᶜ := by
    intro y hy_not
    by_cases hy_E : y ∈ E_cap
    · left
      by_contra hy_not_U
      exact hy_not ⟨hy_E, hy_not_U⟩
    · exact Or.inr hy_E

  have hInj_proj_Ecap : Set.InjOn torus3Proj E_cap := by
    intro x₁ hx₁ x₂ hx₂ hEq
    by_contra hne
    let v : R3 := x₂ - x₁
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_norm_pos
    have hvv : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    have hProj_v : torus3Proj v = 0 := by
      dsimp [v]
      rw [hProj_sub, hEq.symm, sub_self]
    have hProj_add_v : ∀ y : R3, torus3Proj (y + v) = torus3Proj y := by
      intro y
      rw [hProj_add, hProj_v, add_zero]

    let Sig_shift : Set R3 := (fun y : R3 => y + v) '' Sig_cap
    have hCont_add_v : Continuous (fun y : R3 => y + v) := continuous_id.add continuous_const
    have hPre_Sig_shift : IsPreconnected Sig_shift :=
      hPre_Sig.image _ hCont_add_v.continuousOn
    have hSig_shift_sub : Sig_shift ⊆ U_cap ∪ E_capᶜ := by
      rintro _ ⟨y, hy_Sig, rfl⟩
      apply hNot_Sig_sub
      intro hyv_Sig
      have hy_eq : y + v = y := hInj_proj_Sig hyv_Sig hy_Sig (hProj_add_v y)
      have hv_zero : v = 0 := by
        have h0 : y + v = y + 0 := by rw [add_zero]; exact hy_eq
        exact add_left_cancel h0
      exact hv_ne hv_zero

    have hCont_φ : Continuous (fun y : R3 => inner ℝ v y) :=
      continuous_const.inner continuous_id
    obtain ⟨x_max, hx_max_E, hMax⟩ :=
      hComp_Ecap.exists_isMaxOn ⟨x₁, hx₁⟩ hCont_φ.continuousOn
    have hMax' : ∀ y ∈ E_cap, inner ℝ v y ≤ inner ℝ v x_max := isMaxOn_iff.mp hMax

    have hx_max_not_U : x_max ∉ U_cap := by
      intro hx_max_U
      obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp hOpen_Ucap x_max hx_max_U
      let t_step : ℝ := ε / (2 * ‖v‖)
      have ht_pos : 0 < t_step := div_pos hε_pos (mul_pos zero_lt_two hv_norm_pos)
      let x' : R3 := x_max + t_step • v
      have hx'_ball : x' ∈ Metric.ball x_max ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        dsimp [x']
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hhalf : t_step * ‖v‖ = ε / 2 := by
          dsimp [t_step]
          field_simp [ne_of_gt hv_norm_pos]
        linarith
      have hx'_E : x' ∈ E_cap := hUcap_sub_Ecap (hBall hx'_ball)
      have hle_max : inner ℝ v x' ≤ inner ℝ v x_max := hMax' x' hx'_E
      have hgt_max : inner ℝ v x_max < inner ℝ v x' := by
        dsimp [x']
        rw [inner_add_right, inner_smul_right, hvv]
        have hpos : 0 < t_step * ‖v‖ ^ 2 := mul_pos ht_pos hv_sq_pos
        linarith
      linarith

    have hx_max_Sig : x_max ∈ Sig_cap := ⟨hx_max_E, hx_max_not_U⟩
    have hxmax_v_out : x_max + v ∈ E_capᶜ := by
      intro hmem
      have hle := hMax' (x_max + v) hmem
      rw [inner_add_right, hvv] at hle
      linarith
    have hNE_Sig_shift : (Sig_shift ∩ E_capᶜ).Nonempty :=
      ⟨x_max + v, ⟨x_max, hx_max_Sig, rfl⟩, hxmax_v_out⟩
    have hSig_shift_compl : Sig_shift ⊆ E_capᶜ :=
      hPre_Sig_shift.subset_right_of_subset_union
        hOpen_Ucap hOpen_Ecap_compl hDisj_Ucap_compl hSig_shift_sub hNE_Sig_shift

    let E_shift : Set R3 := (fun y : R3 => y - v) '' E_cap
    have hCont_sub_v : Continuous (fun y : R3 => y - v) := continuous_id.sub continuous_const
    have hPre_E_shift : IsPreconnected E_shift :=
      hPre_Ecap.image _ hCont_sub_v.continuousOn
    have hE_shift_sub : E_shift ⊆ U_cap ∪ E_capᶜ := by
      rintro _ ⟨y, hy_E, rfl⟩
      apply hNot_Sig_sub
      intro hyv_Sig
      have hy_out : (y - v) + v ∈ E_capᶜ := hSig_shift_compl ⟨y - v, hyv_Sig, rfl⟩
      rw [sub_add_cancel] at hy_out
      exact hy_out hy_E

    obtain ⟨x_min, hx_min_E, hMin⟩ :=
      hComp_Ecap.exists_isMinOn ⟨x₁, hx₁⟩ hCont_φ.continuousOn
    have hMin' : ∀ y ∈ E_cap, inner ℝ v x_min ≤ inner ℝ v y := isMinOn_iff.mp hMin
    have hxmin_v_out : x_min - v ∈ E_capᶜ := by
      intro hmem
      have hle := hMin' (x_min - v) hmem
      rw [inner_sub_right, hvv] at hle
      linarith
    have hNE_E_shift : (E_shift ∩ E_capᶜ).Nonempty :=
      ⟨x_min - v, ⟨x_min, hx_min_E, rfl⟩, hxmin_v_out⟩
    have hE_shift_compl : E_shift ⊆ E_capᶜ :=
      hPre_E_shift.subset_right_of_subset_union
        hOpen_Ucap hOpen_Ecap_compl hDisj_Ucap_compl hE_shift_sub hNE_E_shift

    have hx1_in_Eshift : x₁ ∈ E_shift :=
      ⟨x₂, hx₂, show x₂ - v = x₁ from sub_sub_cancel x₂ x₁⟩
    exact hE_shift_compl hx1_in_Eshift hx₁

  exact ⟨E_cap, U_cap, r_cap, B_cap, B_cap_inv,
    hrcap_or,
    hComp_Ecap,
    hOpen_Ucap,
    hOpen_proj_Ucap,
    hInj_proj_Ecap,
    hCont_Bcap,
    hCont_Bcap_inv,
    hMaps_Bcap,
    hMaps_Bcap_inv,
    hLeft_Bcap,
    hRight_Bcap,
    hImg_Bcap_open1,
    hImg_Bcap_S1,
    hProj_bdry_eq,
    hf_O54_sub_proj_Ucap⟩


theorem cut2_laminar_balls_capping_homotopy_and_z2_lift : ∀ (W₁₁ M₁_ext M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ X₂ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (g₂_skel : (Fin W₁₁.n → ℝ) → Torus3)
      (g₂_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ₁₁' : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁'_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (H₁ : ℝ × (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ δ : ℝ)
      (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (m_sph : ℕ)
      (e_sph : Fin m_sph → R3 → (Fin M₂_ext.n → ℝ))
      (E_cap U_cap : Fin m_sph → Set R3)
      (r_cap : Fin m_sph → ℝ)
      (B_cap B_cap_inv : Fin m_sph → R3 → R3),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      3 / 8 < r₂ →
      r₂ < r₃ →
      r₃ < 1 / 2 →
      3 / 8 < c₁ →
      c₁ < 7 / 16 →
      0 < δ →
      δ < 1 / 32 →
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      T'_minus ⊆ M₁_ext.carrier →
      Set.InjOn ι₂_ext M₂_ext.carrier →
      X₁ ⊆ X₂ →
      IsCompact X₂ →
      Disjoint X₂ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) →
      Disjoint (ι₂_ext '' M₂_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₂ ∪ (ι₂_ext '' M₂_ext.carrier) ∪
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) = W₁₁.carrier →
      X₂ ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer →
      (ι₂_ext '' M₂_ext.carrier) ⊆ (ι₁_ext '' M₁_ext.carrier) →
      M₂_ext.bdryCarrier = T_mer ∪ S_mid₂ →
      wtHasOuterShell12 W₁₁ M₂_ext t₀ ι₂_ext S_mid₂ r₂ r₃ v_r2₂ v_r3₂ →
      ContinuousOn g'₁_slab X₁ →
      ContinuousOn g'₁_slab_inv P₁ →
      Set.MapsTo g'₁_slab X₁ P₁ →
      Set.MapsTo g'₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      (∀ w ∈ T'_minus,
        (φ₁ w).1 = -(1 / 8 : ℝ) ∧
        (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w)) →
      ContinuousOn g₂_skel_inv wtCutP12 →
      Set.MapsTo g₂_skel X₂ wtCutP12 →
      Set.MapsTo g₂_skel_inv wtCutP12 X₂ →
      (∀ w ∈ X₂, g₂_skel_inv (g₂_skel w) = w) →
      ContinuousOn Φ₁₁' W₁₁.carrier →
      Continuous Φ₁₁'_inv →
      Set.MapsTo Φ₁₁'_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁'_inv (Φ₁₁' w) = w) →
      (∀ p : Torus3, Φ₁₁' (Φ₁₁'_inv p) = p) →
      ContinuousOn φ₁ M₁_ext.carrier →
      ContinuousOn H₁ (Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier) →
      (∀ w ∈ M₁_ext.carrier,
        (QuotientAddGroup.mk (H₁ (0, w)).1, (H₁ (0, w)).2) = Φ₁₁' (ι₁_ext w) ∧
        H₁ (1, w) = φ₁ w) →
      ContinuousOn ψ_ext M₂_ext.carrier →
      (∃ G_ext : ℝ × (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ),
        ContinuousOn G_ext (Set.Icc (0 : ℝ) 1 ×ˢ M₂_ext.carrier) ∧
        (∀ w ∈ M₂_ext.carrier, ∀ w₁ ∈ M₁_ext.carrier,
          ι₂_ext w = ι₁_ext w₁ → G_ext (0, w) = (φ₁ w₁).2.1) ∧
        (∀ w ∈ M₂_ext.carrier, G_ext (1, w) = ψ_ext w)) →
      (∀ w ∈ S_mid₂, ψ_ext w = 0) →
      (∀ j : Fin m_sph,
        ContinuousOn (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
        Set.InjOn (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
        Set.MapsTo (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4))
          (M₂_ext.carrier \ M₂_ext.bdryCarrier) ∧
        (∀ x ∈ closedCube3 (3 / 4) \ openCube3 (3 / 4),
          ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ - δ)) ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1,
          ψ_ext (e_sph j x) = QuotientAddGroup.mk c₁) ∧
        (∀ x ∈ closedCube3 (5 / 4) \ openCube3 (5 / 4),
          ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ + δ))) →
      (∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ →
        Disjoint (e_sph j₁ '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))
                 (e_sph j₂ '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))) →
      (∀ w ∈ M₂_ext.carrier, ψ_ext w = QuotientAddGroup.mk c₁ →
        ∃ j : Fin m_sph, ∃ x ∈ closedCube3 1 \ openCube3 1, e_sph j x = w) →
      (∀ j : Fin m_sph,
        let f_j := fun x : R3 => Φ₁₁' (ι₂_ext (e_sph j x))
        (r_cap j = 3 / 4 ∨ r_cap j = 5 / 4) ∧
        IsCompact (E_cap j) ∧
        IsOpen (U_cap j) ∧
        IsOpen (torus3Proj '' U_cap j) ∧
        Set.InjOn torus3Proj (E_cap j) ∧
        ContinuousOn (B_cap j) (closedCube3 1) ∧
        ContinuousOn (B_cap_inv j) (E_cap j) ∧
        Set.MapsTo (B_cap j) (closedCube3 1) (E_cap j) ∧
        Set.MapsTo (B_cap_inv j) (E_cap j) (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, B_cap_inv j (B_cap j x) = x) ∧
        (∀ y ∈ E_cap j, B_cap j (B_cap_inv j y) = y) ∧
        B_cap j '' openCube3 1 = U_cap j ∧
        B_cap j '' (closedCube3 1 \ openCube3 1) = E_cap j \ U_cap j ∧
        torus3Proj '' (E_cap j \ U_cap j) = f_j '' (closedCube3 (r_cap j) \ openCube3 (r_cap j)) ∧
        f_j '' (openCube3 (5 / 4) \ closedCube3 (3 / 4)) ⊆ torus3Proj '' U_cap j) →
      ∃ Φ_hat₂ : (Fin M₂_ext.n → ℝ) → ℝ × ℝ × AddCircle (1 : ℝ),
        ContinuousOn Φ_hat₂ M₂_ext.carrier ∧
        (∀ w ∈ M₂_ext.carrier,
          (QuotientAddGroup.mk (Φ_hat₂ w).1,
            QuotientAddGroup.mk (Φ_hat₂ w).2.1, (Φ_hat₂ w).2.2) = Φ₁₁' (ι₂_ext w)) :=
by
  classical
  intro W₁₁ M₁_ext M₂_ext t₀ ι₁_ext ι₂_ext X₁ X₂ T'_minus T'_plus T_mer S_mid₂
    g'₁_slab g'₁_slab_inv g₂_skel g₂_skel_inv Φ₁₁' Φ₁₁'_inv φ₁ H₁
    r₂ r₃ c₁ δ v_r2₂ v_r3₂ ψ_ext m_sph e_sph E_cap U_cap r_cap B_cap B_cap_inv
    P₁
    _hr2_lo _hr2_r3 _hr3_hi hc1_lo hc1_hi hδ_pos hδ_lt
    _hMan_W11 _ht0
    hInj_ι1 hInter_X1_M1 hT'm_sub
    hInj_ι2 hX1_sub_X2 _hComp_X2 _hDisj_X2_r3 hDisj_M2_r2
    hUnion_W11 hInter_X2_M2 hM2_sub_M1 hBdry_M2 hShell_M2
    _hCont_g1 hCont_g1inv _hMaps_g1 _hMaps_g1inv hLeft_g1 hRight_g1
    hImg_T'm hφ1_T'm
    hCont_g2inv hMaps_g2 hMaps_g2inv hLeft_g2
    hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
    _hCont_φ1 hCont_H1 hH1_ends
    hCont_ψext hG_ext hψext_Smid2
    he_sph he_sph_disj he_sph_cov hCap

  
  
  
  have hFin3 : ∀ (P : Fin 3 → Prop), P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i; fin_cases i; exact h0; exact h1; exact h2

  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_mk : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    continuous_quot_mk
  have hCont_proj : Continuous torus3Proj :=
    (hCont_mk.comp (hCont_coord 0)).prodMk
      ((hCont_mk.comp (hCont_coord 1)).prodMk (hCont_mk.comp (hCont_coord 2)))
  have hp_cov : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)

  have hProj_coord : ∀ (x y : R3), torus3Proj x = torus3Proj y →
      ∀ i : Fin 3, (QuotientAddGroup.mk (x i) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (y i) := by
    intro x y hEq
    refine hFin3 _ ?_ ?_ ?_
    · exact congrArg Prod.fst hEq
    · exact congrArg (fun p : Torus3 => p.2.1) hEq
    · exact congrArg (fun p : Torus3 => p.2.2) hEq

  have hMkIntZero : ∀ m : ℤ, (QuotientAddGroup.mk (m : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    intro m
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨m, by simp⟩

  have hMkZeroOfAbsLt1 : ∀ r : ℝ, |r| < 1 →
      (QuotientAddGroup.mk r : AddCircle (1 : ℝ)) = 0 → r = 0 := by
    intro r hr hmk
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hmk
    rcases hmk with ⟨n, hn⟩
    have hn' : (n : ℝ) = r := by simpa using hn
    by_cases h0 : n = 0
    · subst h0; simpa using hn'.symm
    · have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs h0
      have h1r : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h1
      rw [hn'] at h1r
      linarith

  have hCompactInv : ∀ {α β : Type} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
      (dflt : α) (K : Set α) (f : α → β),
      IsCompact K → ContinuousOn f K → Set.InjOn f K →
      ∃ g : β → α,
        ContinuousOn g (f '' K) ∧
        Set.MapsTo g (f '' K) K ∧
        (∀ x ∈ K, g (f x) = x) ∧
        (∀ y ∈ f '' K, f (g y) = y) := by
    intro α β _ _ _ dflt K f hComp hCont hInj
    let Img : Set β := f '' K
    have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hComp
    let e : ↥K ≃ ↥Img :=
      Equiv.ofBijective
        (fun x => ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun x₁ x₂ h => Subtype.ext (hInj x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨_, x, hx, hfx⟩ => ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
    have hCont_e : Continuous ⇑e :=
      (continuousOn_iff_continuous_domRestrict.mp hCont).subtype_mk (fun x => ⟨x.1, x.2, rfl⟩)
    have hCont_esymm : Continuous ⇑e.symm :=
      hCont_e.continuous_symm_of_equiv_compact_to_t2
    let g : β → α := fun y => if hy : y ∈ Img then (e.symm ⟨y, hy⟩).1 else dflt
    have hCont_g : ContinuousOn g Img := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : Img.domRestrict g = fun y : ↥Img => (e.symm y).1 := by
        funext ⟨y, hy⟩
        change (if hy' : y ∈ Img then (e.symm ⟨y, hy'⟩).1 else dflt) = (e.symm ⟨y, hy⟩).1
        exact dite_cond_eq_true (eq_true hy)
      rw [hEqDom]
      exact continuous_subtype_val.comp hCont_esymm
    have hMaps_g : Set.MapsTo g Img K := by
      intro y hy
      dsimp [g]
      rw [dite_cond_eq_true (eq_true hy)]
      exact (e.symm ⟨y, hy⟩).2
    have hRight_g : ∀ y ∈ Img, f (g y) = y := by
      intro y hy
      dsimp [g]
      rw [dite_cond_eq_true (eq_true hy)]
      exact Subtype.ext_iff.mp (e.apply_symm_apply ⟨y, hy⟩)
    have hLeft_g : ∀ x ∈ K, g (f x) = x := by
      intro x hx
      have hy : f x ∈ Img := ⟨x, hx, rfl⟩
      exact hInj (hMaps_g hy) hx (hRight_g (f x) hy)
    exact ⟨g, hCont_g, hMaps_g, hLeft_g, hRight_g⟩

  have hBdrySub : ∀ (M : ZHCombMan3), M.bdryCarrier ⊆ M.carrier := by
    intro M w hw
    rcases hw with ⟨f, ⟨_, hlen⟩, hw_f⟩
    cases hfl : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
      exact ⟨t, ht_tets, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_sub hf))⟩

  have hCompCarrier : ∀ (M : ZHCombMan3), IsCompact M.carrier := by
    intro M
    have hComp_simp : ∀ s : Finset (Fin M.n), IsCompact (zhSimplexCarrier M.n s) := by
      intro s
      have hBox : IsCompact (Set.univ.pi fun _ : Fin M.n => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosed_s : IsClosed (zhSimplexCarrier M.n s) := by
        have hEq_s : zhSimplexCarrier M.n s =
            (⋂ i : Fin M.n, {w : Fin M.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin M.n → ℝ | (∑ i : Fin M.n, w i) = 1} ∩
            (⋂ i : Fin M.n, {w : Fin M.n → ℝ | i ∉ s → w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
          tauto
        rw [hEq_s]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have hEq_i : {w : Fin M.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [hEq_i]; exact isClosed_univ
        · have hEq_i : {w : Fin M.n → ℝ | i ∉ s → w i = 0} = {w : Fin M.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hEq_i]; exact isClosed_eq (continuous_apply i) continuous_const
      refine hBox.of_isClosed_subset hClosed_s ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin M.n, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1
    have hEq_carr : M.carrier =
        ⋃ t ∈ M.tets.toFinset, zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq_carr]
    exact M.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const

  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M_b : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M_b))
      (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M_b := le_max_right B 0
    have hBM : B ≤ M_b := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M_b ^ 2 := by
      intro i
      have hi : |x i| ≤ M_b := le_trans (hx i) hBM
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

  have hBoxConv : ∀ (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ),
      Convex ℝ {x : R3 | a₀ ≤ x 0 ∧ x 0 ≤ b₀ ∧ a₁ ≤ x 1 ∧ x 1 ≤ b₁ ∧ a₂ ≤ x 2 ∧ x 2 ≤ b₂} := by
    have hConvLo : ∀ {α β a c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → a ≤ c → a ≤ d →
        a ≤ α * c + β * d := by
      intro α β a c d hα hβ hαβ hc hd
      calc a = (α + β) * a := by rw [hαβ, one_mul]
        _ = α * a + β * a := by ring
        _ ≤ α * c + β * d :=
          add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
    have hConvHi : ∀ {α β b c d : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → c ≤ b → d ≤ b →
        α * c + β * d ≤ b := by
      intro α β b c d hα hβ hαβ hc hd
      calc α * c + β * d
          ≤ α * b + β * b :=
            add_le_add (mul_le_mul_of_nonneg_left hc hα) (mul_le_mul_of_nonneg_left hd hβ)
        _ = (α + β) * b := by ring
        _ = b := by rw [hαβ, one_mul]
    intro a₀ b₀ a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
    rcases hx with ⟨hx0a, hx0b, hx1a, hx1b, hx2a, hx2b⟩
    rcases hy with ⟨hy0a, hy0b, hy1a, hy1b, hy2a, hy2b⟩
    exact ⟨hConvLo hα hβ hαβ hx0a hy0a, hConvHi hα hβ hαβ hx0b hy0b,
      hConvLo hα hβ hαβ hx1a hy1a, hConvHi hα hβ hαβ hx1b hy1b,
      hConvLo hα hβ hαβ hx2a hy2a, hConvHi hα hβ hαβ hx2b hy2b⟩

  
  
  
  have hCont_ι1 : Continuous ι₁_ext := LinearMap.continuous_of_finiteDimensional ι₁_ext
  have hCont_ι2 : Continuous ι₂_ext := LinearMap.continuous_of_finiteDimensional ι₂_ext
  have hComp_M1 : IsCompact M₁_ext.carrier := hCompCarrier M₁_ext
  have hComp_M2 : IsCompact M₂_ext.carrier := hCompCarrier M₂_ext

  let A₁ : Set (Fin W₁₁.n → ℝ) := ι₁_ext '' M₁_ext.carrier
  let A₂ : Set (Fin W₁₁.n → ℝ) := ι₂_ext '' M₂_ext.carrier
  let U_r2 : Set (Fin W₁₁.n → ℝ) := zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂
  let Z₂ : Set (Fin W₁₁.n → ℝ) := A₂ ∪ U_r2

  have hComp_A2 : IsCompact A₂ := hComp_M2.image hCont_ι2

  have hComp_stdTet : IsCompact stdTetSet3 := by
    have hCl : IsClosed stdTetSet3 := by
      have hEq : stdTetSet3 =
          {u : R3 | 0 ≤ u 0} ∩ ({u : R3 | 0 ≤ u 1} ∩
          ({u : R3 | 0 ≤ u 2} ∩ {u : R3 | u 0 + u 1 + u 2 ≤ 1})) := by
        ext u; simp only [stdTetSet3, Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [hEq]
      exact (isClosed_le continuous_const (hCont_coord 0)).inter
        ((isClosed_le continuous_const (hCont_coord 1)).inter
          ((isClosed_le continuous_const (hCont_coord 2)).inter
            (isClosed_le (((hCont_coord 0).add (hCont_coord 1)).add (hCont_coord 2))
              continuous_const)))
    refine (hCompactCube 1).of_isClosed_subset hCl ?_
    intro u hu
    rcases hu with ⟨h0, h1, h2, hsum⟩
    refine hFin3 (fun i => |u i| ≤ 1) ?_ ?_ ?_
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩

  have hCont_tetEmb : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
    have hEq : zhStdTetEmbed W₁₁.n t₀ = fun u : R3 =>
        (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
        u 0 • Pi.single t₀.2.1 (1 : ℝ) +
        u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
        u 2 • Pi.single t₀.2.2.2 (1 : ℝ) := by
      funext u; rfl
    rw [hEq]
    exact ((((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
      (hCont_coord 2)).smul continuous_const).add
      ((hCont_coord 0).smul continuous_const)).add
      ((hCont_coord 1).smul continuous_const)).add
      ((hCont_coord 2).smul continuous_const)

  have hComp_Ur2 : IsCompact U_r2 := by
    have hEq_hom : wtClosedHomTet r₂ =
        (fun v : R3 => (1 - r₂) • wtBary3 + r₂ • v) '' stdTetSet3 := by
      ext u; simp [wtClosedHomTet, eq_comm]
    have hComp_hom : IsCompact (wtClosedHomTet r₂) := by
      rw [hEq_hom]
      exact hComp_stdTet.image
        ((continuous_const : Continuous fun _ : R3 => (1 - r₂) • wtBary3).add
          ((continuous_const : Continuous fun _ : R3 => r₂).smul continuous_id))
    exact hComp_hom.image hCont_tetEmb

  have hComp_Z2 : IsCompact Z₂ := hComp_A2.union hComp_Ur2

  obtain ⟨_, _, _, hShell_vr2_img, _, hSmid2_eq, hShell_pats, _⟩ := hShell_M2

  have hSmid2_sub_M2 : S_mid₂ ⊆ M₂_ext.carrier := by
    rw [hSmid2_eq]
    intro w hw
    rcases Set.mem_iUnion.mp hw with ⟨i, hw_i⟩
    have hExTet : ∃ t ∈ M₂_ext.tets, (Finset.univ.erase i).image v_r2₂ ⊆ zhTetFinset t := by
      fin_cases i
      · refine ⟨(v_r3₂ 1, v_r2₂ 1, v_r2₂ 3, v_r2₂ 2),
          hShell_pats (1, 1, 3, 2, false, true, true, true) (by decide), ?_⟩
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        fin_cases k
        · simp at hk
        · simp [zhTetFinset]
        · simp [zhTetFinset]
        · simp [zhTetFinset]
      · refine ⟨(v_r3₂ 0, v_r2₂ 0, v_r2₂ 2, v_r2₂ 3),
          hShell_pats (0, 0, 2, 3, false, true, true, true) (by decide), ?_⟩
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        fin_cases k
        · simp [zhTetFinset]
        · simp at hk
        · simp [zhTetFinset]
        · simp [zhTetFinset]
      · refine ⟨(v_r3₂ 0, v_r2₂ 0, v_r2₂ 3, v_r2₂ 1),
          hShell_pats (0, 0, 3, 1, false, true, true, true) (by decide), ?_⟩
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        fin_cases k
        · simp [zhTetFinset]
        · simp [zhTetFinset]
        · simp at hk
        · simp [zhTetFinset]
      · refine ⟨(v_r3₂ 0, v_r2₂ 0, v_r2₂ 1, v_r2₂ 2),
          hShell_pats (0, 0, 1, 2, false, true, true, true) (by decide), ?_⟩
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        fin_cases k
        · simp [zhTetFinset]
        · simp [zhTetFinset]
        · simp [zhTetFinset]
        · simp at hk
    obtain ⟨t, ht, hsub⟩ := hExTet
    exact ⟨t, ht, hw_i.1, hw_i.2.1, fun m hm => hw_i.2.2 m (fun hs => hm (hsub hs))⟩

  have hOverlap_Smid2 : A₂ ∩ U_r2 ⊆ ι₂_ext '' S_mid₂ := by
    rintro z ⟨hz_A2, u, ⟨v, hv_std, rfl⟩, rfl⟩
    have hv_not_open : v ∉ wtOpenTet3 := by
      intro hv_open
      have hz_open : zhStdTetEmbed W₁₁.n t₀ ((1 - r₂) • wtBary3 + r₂ • v) ∈
          zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂ :=
        ⟨(1 - r₂) • wtBary3 + r₂ • v, ⟨v, hv_open, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hDisj_M2_r2 hz_A2 hz_open
    rcases hv_std with ⟨hv0, hv1, hv2, hv_sum⟩
    let μ : Fin 4 → ℝ := ![1 - v 0 - v 1 - v 2, v 0, v 1, v 2]
    have hμ_nonneg : ∀ j : Fin 4, 0 ≤ μ j := by
      intro j; fin_cases j <;> dsimp [μ] <;> linarith
    have hμ_sum : ∑ j : Fin 4, μ j = 1 := by
      rw [Fin.sum_univ_four]; dsimp [μ]; ring
    have hμ_zero : ∃ i₀ : Fin 4, μ i₀ = 0 := by
      by_cases h0 : v 0 = 0
      · exact ⟨1, h0⟩
      · by_cases h1 : v 1 = 0
        · exact ⟨2, h1⟩
        · by_cases h2 : v 2 = 0
          · exact ⟨3, h2⟩
          · have hv0_pos : 0 < v 0 := lt_of_le_of_ne hv0 (Ne.symm h0)
            have hv1_pos : 0 < v 1 := lt_of_le_of_ne hv1 (Ne.symm h1)
            have hv2_pos : 0 < v 2 := lt_of_le_of_ne hv2 (Ne.symm h2)
            have hnot_lt : ¬ (v 0 + v 1 + v 2 < 1) :=
              fun hlt => hv_not_open ⟨hv0_pos, hv1_pos, hv2_pos, hlt⟩
            exact ⟨0, by dsimp [μ]; linarith⟩
    obtain ⟨i₀, hi₀⟩ := hμ_zero
    let u₀ : R3 := (1 - r₂) • wtBary3 + r₂ • v
    have hu₀_eq : ∑ j : Fin 4, μ j • wtHomTetVert r₂ j = u₀ := by
      ext k
      refine @hFin3 (fun k => (∑ j : Fin 4, μ j • wtHomTetVert r₂ j) k = u₀ k) ?_ ?_ ?_ k
      · rw [Fin.sum_univ_four]
        simp only [u₀, μ, wtHomTetVert, wtBary3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hmk0]
        ring
      · rw [Fin.sum_univ_four]
        simp only [u₀, μ, wtHomTetVert, wtHomTetVert, wtBary3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hmk1]
        ring
      · rw [Fin.sum_univ_four]
        simp only [u₀, μ, wtHomTetVert, wtBary3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hmk2]
        ring
    have hEmb_eq : ∑ j : Fin 4, μ j • zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j) =
        zhStdTetEmbed W₁₁.n t₀ u₀ := by
      rw [← hu₀_eq]
      ext m
      let e0m : ℝ := (Pi.single t₀.1 (1 : ℝ) : Fin W₁₁.n → ℝ) m
      have hμ_sum' : μ 0 + μ 1 + μ 2 + μ 3 = 1 := by
        simpa [Fin.sum_univ_four] using hμ_sum
      simp only [zhStdTetEmbed, zhTetBaryComb, Fin.sum_univ_four,
        Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change μ 0 * ((1 - (wtHomTetVert r₂ 0) 0 - (wtHomTetVert r₂ 0) 1 - (wtHomTetVert r₂ 0) 2) * e0m +
            (wtHomTetVert r₂ 0) 0 * (Pi.single t₀.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) m +
            (wtHomTetVert r₂ 0) 1 * (Pi.single t₀.2.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) m +
            (wtHomTetVert r₂ 0) 2 * (Pi.single t₀.2.2.2 (1 : ℝ) : Fin W₁₁.n → ℝ) m) +
          μ 1 * ((1 - (wtHomTetVert r₂ 1) 0 - (wtHomTetVert r₂ 1) 1 - (wtHomTetVert r₂ 1) 2) * e0m +
            (wtHomTetVert r₂ 1) 0 * (Pi.single t₀.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) m +
            (wtHomTetVert r₂ 1) 1 * (Pi.single t₀.2.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) m +
            (wtHomTetVert r₂ 1) 2 * (Pi.single t₀.2.2.2 (1 : ℝ) : Fin W₁₁.n → ℝ) m) +
          μ 2 * ((1 - (wtHomTetVert r₂ 2) 0 - (wtHomTetVert r₂ 2) 1 - (wtHomTetVert r₂ 2) 2) * e0m +
            (wtHomTetVert r₂ 2) 0 * (Pi.single t₀.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) m +
            (wtHomTetVert r₂ 2) 1 * (Pi.single t₀.2.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) m +
            (wtHomTetVert r₂ 2) 2 * (Pi.single t₀.2.2.2 (1 : ℝ) : Fin W₁₁.n → ℝ) m) +
          μ 3 * ((1 - (wtHomTetVert r₂ 3) 0 - (wtHomTetVert r₂ 3) 1 - (wtHomTetVert r₂ 3) 2) * e0m +
            (wtHomTetVert r₂ 3) 0 * (Pi.single t₀.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) m +
            (wtHomTetVert r₂ 3) 1 * (Pi.single t₀.2.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) m +
            (wtHomTetVert r₂ 3) 2 * (Pi.single t₀.2.2.2 (1 : ℝ) : Fin W₁₁.n → ℝ) m) = _
      linear_combination e0m * hμ_sum'
    let w_cand : Fin M₂_ext.n → ℝ := ∑ j : Fin 4, μ j • Pi.single (v_r2₂ j) (1 : ℝ)
    have hw_mem_Smid2 : w_cand ∈ S_mid₂ := by
      rw [hSmid2_eq, Set.mem_iUnion]
      refine ⟨i₀, ?_, ?_, ?_⟩
      · intro m
        dsimp [w_cand]
        rw [Finset.sum_apply]
        refine Finset.sum_nonneg fun j _ => mul_nonneg (hμ_nonneg j) ?_
        by_cases hjm : m = v_r2₂ j <;> simp [hjm]
      · dsimp [w_cand]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        have hSingleSum : ∀ j : Fin 4, (∑ x : Fin M₂_ext.n, Pi.single (v_r2₂ j) (1 : ℝ) x) = 1 := by
          intro j
          rw [Finset.sum_eq_single (v_r2₂ j)]
          · simp
          · intro b _ hb; exact Pi.single_eq_of_ne hb 1
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [← Finset.mul_sum, hSingleSum, mul_one]
        exact hμ_sum
      · intro m hm
        dsimp [w_cand]
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j = i₀
        · subst hj; simp [hi₀]
        · have hmem : v_r2₂ j ∈ (Finset.univ.erase i₀).image v_r2₂ :=
            Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩
          have hne : m ≠ v_r2₂ j := fun heq => hm (heq ▸ hmem)
          simp [Pi.single_eq_of_ne hne]
    refine ⟨w_cand, hw_mem_Smid2, ?_⟩
    dsimp [w_cand]
    rw [map_sum]
    simp_rw [map_smul, hShell_vr2_img]
    exact hEmb_eq

  obtain ⟨j₂_inv, hCont_j2inv, hMaps_j2inv, hLeft_j2inv, _hRight_j2inv⟩ :=
    hCompactInv (0 : Fin M₂_ext.n → ℝ) M₂_ext.carrier ι₂_ext hComp_M2 hCont_ι2.continuousOn hInj_ι2

  let ψ_Z2 : (Fin W₁₁.n → ℝ) → AddCircle (1 : ℝ) :=
    fun z => if z ∈ A₂ then ψ_ext (j₂_inv z) else 0

  have hψZ2_M2 : ∀ w ∈ M₂_ext.carrier, ψ_Z2 (ι₂_ext w) = ψ_ext w := by
    intro w hw
    have hz : ι₂_ext w ∈ A₂ := ⟨w, hw, rfl⟩
    dsimp [ψ_Z2]
    rw [if_pos hz, hLeft_j2inv w hw]

  have hψZ2_Ur2 : ∀ z ∈ U_r2, ψ_Z2 z = 0 := by
    intro z hz
    dsimp [ψ_Z2]
    by_cases hzA : z ∈ A₂
    · rw [if_pos hzA]
      obtain ⟨w_s, hw_s, hEq_ws⟩ := hOverlap_Smid2 ⟨hzA, hz⟩
      have hw_M2 : w_s ∈ M₂_ext.carrier := hSmid2_sub_M2 hw_s
      have hj_eq : j₂_inv z = w_s := by
        rw [← hEq_ws]
        exact hLeft_j2inv w_s hw_M2
      rw [hj_eq]
      exact hψext_Smid2 w_s hw_s
    · exact if_neg hzA

  have hCont_ψZ2 : ContinuousOn ψ_Z2 Z₂ := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hComp_A2.isClosed hComp_Ur2.isClosed
    · refine (hCont_ψext.comp hCont_j2inv hMaps_j2inv).congr ?_
      intro z hz; exact if_pos hz
    · exact (continuousOn_const : ContinuousOn (fun _ => (0 : AddCircle (1 : ℝ))) U_r2).congr
        (fun z hz => hψZ2_Ur2 z hz)

  
  
  
  have hX2_sub_W11 : X₂ ⊆ W₁₁.carrier := by
    intro w hw; rw [← hUnion_W11]; exact Or.inl (Or.inl hw)
  have hZ2_sub_W11 : Z₂ ⊆ W₁₁.carrier := by
    rintro w (hw | hw) <;> rw [← hUnion_W11]
    · exact Or.inl (Or.inr hw)
    · exact Or.inr hw
  have hW11_eq_X2_Z2 : W₁₁.carrier = X₂ ∪ Z₂ := by
    ext w
    rw [← hUnion_W11]
    simp only [Z₂, Set.mem_union]
    tauto
  have hInj_Φ11 : Set.InjOn Φ₁₁' W₁₁.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    calc w₁ = Φ₁₁'_inv (Φ₁₁' w₁) := (hLeft_Φ11 w₁ hw₁).symm
      _ = Φ₁₁'_inv (Φ₁₁' w₂) := by rw [hEq]
      _ = w₂ := hLeft_Φ11 w₂ hw₂

  let Z : Set Torus3 := Φ₁₁' '' Z₂
  have hComp_Z : IsCompact Z := hComp_Z2.image_of_continuousOn (hCont_Φ11.mono hZ2_sub_W11)
  let ψ : Torus3 → AddCircle (1 : ℝ) := fun p => ψ_Z2 (Φ₁₁'_inv p)
  have hMaps_Φ11inv_Z : Set.MapsTo Φ₁₁'_inv Z Z₂ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hLeft_Φ11 z (hZ2_sub_W11 hz)]
    exact hz
  have hCont_ψ : ContinuousOn ψ Z :=
    hCont_ψZ2.comp hCont_Φ11inv.continuousOn hMaps_Φ11inv_Z
  have hψ_eval : ∀ z ∈ Z₂, ψ (Φ₁₁' z) = ψ_Z2 z := by
    intro z hz
    dsimp [ψ]
    rw [hLeft_Φ11 z (hZ2_sub_W11 hz)]

  let X₂_T : Set Torus3 := Φ₁₁' '' X₂
  have hPre_X2T : IsPreconnected X₂_T := by
    let B_E : Set R3 := {x | (1 / 8 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2 ∧
      -(1 / 2) ≤ x 1 ∧ x 1 ≤ 1 / 2 ∧ -(1 / 2) ≤ x 2 ∧ x 2 ≤ 1 / 2}
    let B_N : Set R3 := {x | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2 ∧
      1 / 8 ≤ x 1 ∧ x 1 ≤ 1 / 2 ∧ -(1 / 2) ≤ x 2 ∧ x 2 ≤ 1 / 2}
    let B_W : Set R3 := {x | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ -(1 / 8) ∧
      -(1 / 2) ≤ x 1 ∧ x 1 ≤ 1 / 2 ∧ -(1 / 2) ≤ x 2 ∧ x 2 ≤ 1 / 2}
    let B_S : Set R3 := {x | -(1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 1 / 2 ∧
      -(1 / 2) ≤ x 1 ∧ x 1 ≤ -(1 / 8) ∧ -(1 / 2) ≤ x 2 ∧ x 2 ≤ 1 / 2}
    have hPE : IsPreconnected B_E := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPN : IsPreconnected B_N := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPW : IsPreconnected B_W := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hPS : IsPreconnected B_S := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hEN : IsPreconnected (B_E ∪ B_N) := by
      refine hPE.union (BraidClosure.mkR3 (1 / 4) (1 / 4) 0) ?_ ?_ hPN
      · simp [B_E, hmk0, hmk1, hmk2]; norm_num
      · simp [B_N, hmk0, hmk1, hmk2]; norm_num
    have hENW : IsPreconnected ((B_E ∪ B_N) ∪ B_W) := by
      refine hEN.union (BraidClosure.mkR3 (-(1 / 4)) (1 / 4) 0) ?_ ?_ hPW
      · right; simp [B_N, hmk0, hmk1, hmk2]; norm_num
      · simp [B_W, hmk0, hmk1, hmk2]; norm_num
    have hENWS : IsPreconnected (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      refine hENW.union (BraidClosure.mkR3 (-(1 / 4)) (-(1 / 4)) 0) ?_ ?_ hPS
      · right; simp [B_W, hmk0, hmk1, hmk2]; norm_num
      · simp [B_S, hmk0, hmk1, hmk2]; norm_num
    have hDomEq : {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ max (|x 0|) (|x 1|)} =
        (((B_E ∪ B_N) ∪ B_W) ∪ B_S) := by
      ext x
      simp only [B_E, B_N, B_W, B_S, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨hc, hm⟩
        rcases abs_le.mp (hc 0) with ⟨h0a, h0b⟩
        rcases abs_le.mp (hc 1) with ⟨h1a, h1b⟩
        rcases abs_le.mp (hc 2) with ⟨h2a, h2b⟩
        rcases le_max_iff.mp hm with h0m | h1m
        · rcases le_abs.mp h0m with h0p | h0n
          · left; left; left; exact ⟨h0p, h0b, h1a, h1b, h2a, h2b⟩
          · left; right; exact ⟨h0a, by linarith, h1a, h1b, h2a, h2b⟩
        · rcases le_abs.mp h1m with h1p | h1n
          · left; left; right; exact ⟨h0a, h0b, h1p, h1b, h2a, h2b⟩
          · right; exact ⟨h0a, h0b, h1a, by linarith, h2a, h2b⟩
      · intro hx
        have hAll : |x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2 ∧ |x 2| ≤ 1 / 2 ∧
            1 / 8 ≤ max (|x 0|) (|x 1|) := by
          rcases hx with ((hE | hN) | hW) | hS
          · rcases hE with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨by linarith, h0b⟩, abs_le.mpr ⟨h1a, h1b⟩, abs_le.mpr ⟨h2a, h2b⟩,
              le_trans (by linarith [le_abs_self (x 0)]) (le_max_left _ _)⟩
          · rcases hN with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨h0a, h0b⟩, abs_le.mpr ⟨by linarith, h1b⟩, abs_le.mpr ⟨h2a, h2b⟩,
              le_trans (by linarith [le_abs_self (x 1)]) (le_max_right _ _)⟩
          · rcases hW with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨h0a, by linarith⟩, abs_le.mpr ⟨h1a, h1b⟩, abs_le.mpr ⟨h2a, h2b⟩,
              le_trans (by linarith [neg_le_abs (x 0)]) (le_max_left _ _)⟩
          · rcases hS with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨h0a, h0b⟩, abs_le.mpr ⟨h1a, by linarith⟩, abs_le.mpr ⟨h2a, h2b⟩,
              le_trans (by linarith [neg_le_abs (x 1)]) (le_max_right _ _)⟩
        exact ⟨hFin3 (fun i => |x i| ≤ 1 / 2) hAll.1 hAll.2.1 hAll.2.2.1, hAll.2.2.2⟩
    have hPre_P12 : IsPreconnected wtCutP12 := by
      dsimp [wtCutP12]
      rw [hDomEq]
      exact hENWS.image torus3Proj hCont_proj.continuousOn
    have hX2_eq_img : X₂ = g₂_skel_inv '' wtCutP12 := by
      ext w
      constructor
      · intro hw; exact ⟨g₂_skel w, hMaps_g2 hw, hLeft_g2 w hw⟩
      · rintro ⟨q, hq, rfl⟩; exact hMaps_g2inv hq
    have hPre_X2 : IsPreconnected X₂ := by
      rw [hX2_eq_img]
      exact hPre_P12.image g₂_skel_inv hCont_g2inv
    exact hPre_X2.image Φ₁₁' (hCont_Φ11.mono hX2_sub_W11)

  obtain ⟨j₁_inv, hCont_j1inv, hMaps_j1inv, hLeft_j1inv, hRight_j1inv⟩ :=
    hCompactInv (0 : Fin M₁_ext.n → ℝ) M₁_ext.carrier ι₁_ext hComp_M1 hCont_ι1.continuousOn hInj_ι1

  have hNotSubBall : ∀ (E : Set R3), IsCompact E → Set.InjOn torus3Proj E →
      ¬ (X₂_T ⊆ torus3Proj '' E) := by
    intro E hComp_E hInj_E hSub
    let x_m : ℝ → R3 := fun t =>
      BraidClosure.mkR3 (-(1 / 8)) 0 0 + (t - 1 / 2) • BraidClosure.mkR3 0 0 1
    have hxm_0 : ∀ t : ℝ, (x_m t) 0 = -(1 / 8 : ℝ) := by
      intro t; simp [x_m, hmk0]
    have hxm_1 : ∀ t : ℝ, (x_m t) 1 = 0 := by
      intro t; simp [x_m, hmk1]
    have hxm_2 : ∀ t : ℝ, (x_m t) 2 = t - 1 / 2 := by
      intro t; simp [x_m, hmk2]
    have hCont_xm : Continuous x_m :=
      continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
    let q_m : ℝ → Torus3 := fun t => torus3Proj (x_m t)
    have hCont_qm : Continuous q_m := hCont_proj.comp hCont_xm
    have hqm_per : q_m 0 = q_m 1 := by
      dsimp [q_m, torus3Proj]
      rw [hxm_0, hxm_0, hxm_1, hxm_1, hxm_2, hxm_2]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      have hdiff : (0 : ℝ) - 1 / 2 + ((1 : ℤ) : ℝ) = 1 - 1 / 2 := by norm_num
      rw [← hdiff, QuotientAddGroup.mk_add, hMkIntZero 1, add_zero]
    have hxm_cube : ∀ t ∈ Set.Icc (0 : ℝ) 1, x_m t ∈ closedCube3 (1 / 2) := by
      intro t ht
      refine hFin3 (fun i => |(x_m t) i| ≤ 1 / 2) ?_ ?_ ?_
      · rw [hxm_0]; norm_num
      · rw [hxm_1]; norm_num
      · rw [hxm_2]; exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hMaps_qm_P1 : Set.MapsTo q_m (Set.Icc (0 : ℝ) 1) P₁ := by
      intro t ht
      refine ⟨x_m t, ⟨hxm_cube t ht, ?_⟩, rfl⟩
      rw [hxm_0]; norm_num
    let lam_m : ℝ → (Fin W₁₁.n → ℝ) := fun t => g'₁_slab_inv (q_m t)
    have hCont_lamm : ContinuousOn lam_m (Set.Icc (0 : ℝ) 1) :=
      hCont_g1inv.comp hCont_qm.continuousOn hMaps_qm_P1
    have hlamm_per : lam_m 0 = lam_m 1 := congrArg g'₁_slab_inv hqm_per
    have hlamm_in_T'm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ T'_minus, lam_m t = ι₁_ext w := by
      intro t ht
      have hqm_mem : q_m t ∈ g'₁_slab '' (ι₁_ext '' T'_minus) := by
        rw [hImg_T'm]
        exact ⟨x_m t, ⟨hxm_cube t ht, hxm_0 t⟩, rfl⟩
      rcases hqm_mem with ⟨_, ⟨w, hw, rfl⟩, hgw⟩
      have hz_X1 : ι₁_ext w ∈ X₁ := by
        have hz_inter : ι₁_ext w ∈ X₁ ∩ A₁ := by
          rw [hInter_X1_M1]
          exact ⟨w, Or.inl hw, rfl⟩
        exact hz_inter.1
      refine ⟨w, hw, ?_⟩
      dsimp [lam_m]
      rw [← hgw, hLeft_g1 (ι₁_ext w) hz_X1]
    have hMaps_lamm_X2 : Set.MapsTo lam_m (Set.Icc (0 : ℝ) 1) X₂ := by
      intro t ht
      obtain ⟨w, hw, hEq⟩ := hlamm_in_T'm t ht
      rw [hEq]
      apply hX1_sub_X2
      have hz_inter : ι₁_ext w ∈ X₁ ∩ A₁ := by
        rw [hInter_X1_M1]; exact ⟨w, Or.inl hw, rfl⟩
      exact hz_inter.1
    have hMaps_lamm_A1 : Set.MapsTo lam_m (Set.Icc (0 : ℝ) 1) A₁ := by
      intro t ht
      obtain ⟨w, hw, hEq⟩ := hlamm_in_T'm t ht
      exact ⟨w, hT'm_sub hw, hEq.symm⟩
    let w₁ : ℝ → (Fin M₁_ext.n → ℝ) := fun t => j₁_inv (lam_m t)
    have hCont_w1 : ContinuousOn w₁ (Set.Icc (0 : ℝ) 1) :=
      hCont_j1inv.comp hCont_lamm hMaps_lamm_A1
    have hw1_per : w₁ 0 = w₁ 1 := congrArg j₁_inv hlamm_per
    have hw1_T'm : ∀ t ∈ Set.Icc (0 : ℝ) 1, w₁ t ∈ T'_minus := by
      intro t ht
      obtain ⟨w, hw, hEq⟩ := hlamm_in_T'm t ht
      dsimp [w₁]
      rw [hEq, hLeft_j1inv w (hT'm_sub hw)]
      exact hw
    have hw1_M1 : Set.MapsTo w₁ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier :=
      fun t ht => hT'm_sub (hw1_T'm t ht)
    have hι1_w1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ι₁_ext (w₁ t) = lam_m t :=
      fun t ht => hRight_j1inv (lam_m t) (hMaps_lamm_A1 ht)
    have hφ1_w1_22 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (φ₁ (w₁ t)).2.2 = QuotientAddGroup.mk (t - 1 / 2) := by
      intro t ht
      have hEq := (hφ1_T'm (w₁ t) (hw1_T'm t ht)).2
      rw [hι1_w1 t ht] at hEq
      have hEq' : (QuotientAddGroup.mk (φ₁ (w₁ t)).1, (φ₁ (w₁ t)).2) = q_m t :=
        hEq.trans (hRight_g1 (q_m t) (hMaps_qm_P1 ht))
      have h22 := congrArg (fun p : Torus3 => p.2.2) hEq'
      dsimp [q_m, torus3Proj] at h22
      rwa [hxm_2] at h22

    let A_Icc := ↥(Set.Icc (0 : ℝ) 1)
    have : PreconnectedSpace A_Icc := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    let t₀_I : A_Icc := ⟨0, by norm_num⟩
    let t₁_I : A_Icc := ⟨1, by norm_num⟩
    let K_arg : ↑unitInterval × A_Icc → ℝ × (Fin M₁_ext.n → ℝ) :=
      fun st => (1 - st.1.1, w₁ st.2.1)
    have hCont_Karg : Continuous K_arg :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuousOn_iff_continuous_domRestrict.mp hCont_w1).comp continuous_snd)
    have hMaps_Karg : ∀ st : ↑unitInterval × A_Icc,
        K_arg st ∈ Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier := by
      intro st
      exact ⟨⟨by linarith [st.1.2.2], by linarith [st.1.2.1]⟩, hw1_M1 st.2.2⟩
    let K_map : C(↑unitInterval × A_Icc, AddCircle (1 : ℝ)) :=
      ⟨fun st => (H₁ (K_arg st)).2.2,
       continuous_snd.comp (continuous_snd.comp
         ((continuousOn_iff_continuous_domRestrict.mp hCont_H1).comp
           (hCont_Karg.codRestrict hMaps_Karg)))⟩
    let f₀_lon : C(A_Icc, ℝ) := ⟨fun t => t.1 - 1 / 2, continuous_subtype_val.sub continuous_const⟩
    have hK0 : ∀ t : A_Icc, K_map (0, t) = QuotientAddGroup.mk (f₀_lon t) := by
      intro t
      change (H₁ (1 - (0 : ℝ), w₁ t.1)).2.2 = QuotientAddGroup.mk (t.1 - 1 / 2)
      rw [sub_zero, (hH1_ends (w₁ t.1) (hw1_M1 t.2)).2]
      exact hφ1_w1_22 t.1 t.2
    let K_tilde := hp_cov.liftHomotopy K_map f₀_lon hK0
    have hK_lifts : ∀ st : ↑unitInterval × A_Icc,
        QuotientAddGroup.mk (K_tilde st) = K_map st :=
      fun st => congrFun (hp_cov.liftHomotopy_lifts K_map f₀_lon hK0) st
    have hK_zero : ∀ t : A_Icc, K_tilde (0, t) = f₀_lon t :=
      hp_cov.liftHomotopy_zero K_map f₀_lon hK0

    let α₁ : ↑unitInterval → ℝ := fun s => K_tilde (s, t₁_I)
    let α₀ : ↑unitInterval → ℝ := fun s => K_tilde (s, t₀_I) + 1
    have hCont_α1 : Continuous α₁ := K_tilde.continuous.comp (continuous_id.prodMk continuous_const)
    have hCont_α0 : Continuous α₀ :=
      (K_tilde.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const
    have hComp_α : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ α₁ =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ α₀ := by
      have hMk1 : (QuotientAddGroup.mk (1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by simp
      funext s
      simp only [Function.comp_apply, α₁, α₀, QuotientAddGroup.mk_add, hMk1, add_zero, hK_lifts]
      change (H₁ (1 - s.1, w₁ 1)).2.2 = (H₁ (1 - s.1, w₁ 0)).2.2
      rw [hw1_per]
    have hα_at_0 : α₁ 0 = α₀ 0 := by
      dsimp [α₁, α₀]
      rw [hK_zero t₁_I, hK_zero t₀_I]
      change (1 : ℝ) - 1 / 2 = (0 - 1 / 2) + 1
      norm_num
    have hα_eq : α₁ = α₀ := hp_cov.eq_of_comp_eq hCont_α1 hCont_α0 hComp_α 0 hα_at_0
    have hWind1 : K_tilde (1, t₁_I) = K_tilde (1, t₀_I) + 1 := congrFun hα_eq 1

    obtain ⟨s_E, hCont_sE, _, _, hRight_sE⟩ :=
      hCompactInv (0 : R3) E torus3Proj hComp_E hCont_proj.continuousOn hInj_E
    let γ_lon : A_Icc → Torus3 := fun t => Φ₁₁' (lam_m t.1)
    have hMaps_lamm_W11 : ∀ t : A_Icc, lam_m t.1 ∈ W₁₁.carrier :=
      fun t => hX2_sub_W11 (hMaps_lamm_X2 t.2)
    have hCont_γlon : Continuous γ_lon :=
      (continuousOn_iff_continuous_domRestrict.mp hCont_Φ11).comp
        (((continuousOn_iff_continuous_domRestrict.mp hCont_lamm)).codRestrict hMaps_lamm_W11)
    have hMaps_γlon_D : ∀ t : A_Icc, γ_lon t ∈ torus3Proj '' E :=
      fun t => hSub ⟨lam_m t.1, hMaps_lamm_X2 t.2, rfl⟩
    let g_lon : A_Icc → ℝ := fun t => (s_E (γ_lon t)) 2
    have hCont_glon : Continuous g_lon :=
      (hCont_coord 2).comp
        ((continuousOn_iff_continuous_domRestrict.mp hCont_sE).comp
          (hCont_γlon.codRestrict hMaps_γlon_D))
    have hglon_per : g_lon t₀_I = g_lon t₁_I := by
      dsimp [g_lon, γ_lon, t₀_I, t₁_I]
      rw [hlamm_per]
    have hglon_proj : ∀ t : A_Icc,
        (QuotientAddGroup.mk (g_lon t) : AddCircle (1 : ℝ)) = K_map (1, t) := by
      intro t
      have hsE_proj : torus3Proj (s_E (γ_lon t)) = γ_lon t := hRight_sE (γ_lon t) (hMaps_γlon_D t)
      have h22 := congrArg (fun p : Torus3 => p.2.2) hsE_proj
      dsimp [torus3Proj, g_lon, γ_lon] at h22 ⊢
      rw [h22]
      change (Φ₁₁' (lam_m t.1)).2.2 = (H₁ (1 - (1 : ℝ), w₁ t.1)).2.2
      rw [sub_self]
      have h0_end := congrArg (fun p : Torus3 => p.2.2) (hH1_ends (w₁ t.1) (hw1_M1 t.2)).1
      dsimp at h0_end
      rw [hι1_w1 t.1 t.2] at h0_end
      exact h0_end.symm

    let β₁ : A_Icc → ℝ := fun t => g_lon t + (K_tilde (1, t₀_I) - g_lon t₀_I)
    let β₂ : A_Icc → ℝ := fun t => K_tilde (1, t)
    have hCont_β1 : Continuous β₁ := hCont_glon.add continuous_const
    have hCont_β2 : Continuous β₂ := K_tilde.continuous.comp (continuous_const.prodMk continuous_id)
    have hComp_β : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ β₁ =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ β₂ := by
      funext t
      simp only [Function.comp_apply, β₁, β₂, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub,
        hK_lifts, hglon_proj]
      abel
    have hβ_at_0 : β₁ t₀_I = β₂ t₀_I := by dsimp [β₁, β₂]; ring
    have hβ_eq : β₁ = β₂ := hp_cov.eq_of_comp_eq hCont_β1 hCont_β2 hComp_β t₀_I hβ_at_0
    have hWind0 : K_tilde (1, t₁_I) = K_tilde (1, t₀_I) := by
      have h1 := (congrFun hβ_eq t₁_I).symm
      dsimp [β₁, β₂] at h1
      linarith [hglon_per]
    linarith [hWind1, hWind0]

  
  let C_54 : Set R3 := closedCube3 (5 / 4) \ openCube3 (3 / 4)
  let O_54 : Set R3 := openCube3 (5 / 4) \ closedCube3 (3 / 4)
  let S_1 : Set R3 := closedCube3 1 \ openCube3 1
  let D : Fin m_sph → Set Torus3 := fun j => torus3Proj '' E_cap j
  let V : Fin m_sph → Set Torus3 := fun j => torus3Proj '' U_cap j
  let Bdry_sph : Fin m_sph → Set R3 := fun j => E_cap j \ U_cap j

  have hSrcap_sub_C54 : ∀ j : Fin m_sph,
      closedCube3 (r_cap j) \ openCube3 (r_cap j) ⊆ C_54 := by
    intro j x hx
    rcases (hCap j).1 with hr | hr
    · rw [hr] at hx
      exact ⟨fun i => le_trans (hx.1 i) (by norm_num), hx.2⟩
    · rw [hr] at hx
      exact ⟨hx.1, fun h34 => hx.2 (fun i => lt_trans (h34 i) (by norm_num))⟩

  have hS1_sub_O54 : S_1 ⊆ O_54 := by
    intro x hx
    exact ⟨fun i => lt_of_le_of_lt (hx.1 i) (by norm_num),
      fun h34 => hx.2 (fun i => lt_of_le_of_lt (h34 i) (by norm_num))⟩

  have hU_sub_E : ∀ j : Fin m_sph, U_cap j ⊆ E_cap j := by
    intro j
    rw [← (hCap j).2.2.2.2.2.2.2.2.2.2.2.1]
    rintro _ ⟨x, hx, rfl⟩
    exact (hCap j).2.2.2.2.2.2.2.1 (fun i => le_of_lt (hx i))

  have hDiffProj : ∀ j : Fin m_sph, D j \ V j = torus3Proj '' Bdry_sph j := by
    intro j
    ext p
    constructor
    · rintro ⟨⟨y, hyE, rfl⟩, hpV⟩
      exact ⟨y, ⟨hyE, fun hyU => hpV ⟨y, hyU, rfl⟩⟩, rfl⟩
    · rintro ⟨y, ⟨hyE, hynotU⟩, rfl⟩
      refine ⟨⟨y, hyE, rfl⟩, ?_⟩
      rintro ⟨u, huU, hEq⟩
      have hyu : y = u := (hCap j).2.2.2.2.1 hyE (hU_sub_E j huU) hEq.symm
      exact hynotU (hyu ▸ huU)

  have hTmer_sub_M2 : T_mer ⊆ M₂_ext.carrier := by
    intro w hw
    apply hBdrySub M₂_ext
    rw [hBdry_M2]
    exact Or.inl hw

  have hBallSubZ : ∀ j : Fin m_sph, D j ⊆ Z := by
    intro j
    have hDisjBdry : Disjoint (torus3Proj '' Bdry_sph j) X₂_T := by
      rw [Set.disjoint_left]
      intro p hpBdry hpX2
      have hp_fj : p ∈ (fun x : R3 => Φ₁₁' (ι₂_ext (e_sph j x))) ''
          (closedCube3 (r_cap j) \ openCube3 (r_cap j)) := by
        rwa [← (hCap j).2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      rcases hp_fj with ⟨x, hx_r, hfx_eq⟩
      rcases hpX2 with ⟨z_x2, hz_x2, hz_eq⟩
      have hx_54 : x ∈ C_54 := hSrcap_sub_C54 j hx_r
      have he_mem : e_sph j x ∈ M₂_ext.carrier \ M₂_ext.bdryCarrier :=
        (he_sph j).2.2.1 hx_54
      have hz_e_W11 : ι₂_ext (e_sph j x) ∈ W₁₁.carrier :=
        hZ2_sub_W11 (Or.inl ⟨e_sph j x, he_mem.1, rfl⟩)
      have hz_eq_ι : z_x2 = ι₂_ext (e_sph j x) :=
        hInj_Φ11 (hX2_sub_W11 hz_x2) hz_e_W11 (hz_eq.trans hfx_eq.symm)
      have h_in_inter : ι₂_ext (e_sph j x) ∈ X₂ ∩ A₂ :=
        ⟨hz_eq_ι ▸ hz_x2, e_sph j x, he_mem.1, rfl⟩
      rw [hInter_X2_M2] at h_in_inter
      rcases h_in_inter with ⟨w_m, hw_m, hw_eq⟩
      have hwm_eq : w_m = e_sph j x :=
        hInj_ι2 (hTmer_sub_M2 hw_m) he_mem.1 hw_eq
      have he_bdry : e_sph j x ∈ M₂_ext.bdryCarrier := by
        rw [hBdry_M2]; exact Or.inl (hwm_eq ▸ hw_m)
      exact he_mem.2 he_bdry
    have hSubUnion : X₂_T ⊆ V j ∪ (D j)ᶜ := by
      intro p hpX2
      by_cases hpD : p ∈ D j
      · by_cases hpV : p ∈ V j
        · exact Or.inl hpV
        · have hpDV : p ∈ D j \ V j := ⟨hpD, hpV⟩
          rw [hDiffProj j] at hpDV
          exact absurd hpX2 (Set.disjoint_left.mp hDisjBdry hpDV)
      · exact Or.inr hpD
    have hOpen_complD : IsOpen (D j)ᶜ :=
      ((hCap j).2.1.image hCont_proj).isClosed.isOpen_compl
    have hDisj_V_complD : Disjoint (V j) (D j)ᶜ :=
      Set.disjoint_left.mpr fun _ hpV hp_not => hp_not (Set.image_mono (hU_sub_E j) hpV)
    have hDisj_X2T_Dj : Disjoint X₂_T (D j) := by
      rcases hPre_X2T.subset_or_subset (hCap j).2.2.2.1 hOpen_complD
          hDisj_V_complD hSubUnion with hL | hR
      · exfalso
        exact hNotSubBall (E_cap j) (hCap j).2.1 (hCap j).2.2.2.2.1
          (Set.Subset.trans hL (Set.image_mono (hU_sub_E j)))
      · exact Set.disjoint_left.mpr fun p hpX hpD => hR hpX hpD
    intro p hpD
    let w := Φ₁₁'_inv p
    have hw_W11 : w ∈ W₁₁.carrier := hMaps_Φ11inv (Set.mem_univ p)
    have hΦw : Φ₁₁' w = p := hRight_Φ11 p
    rw [hW11_eq_X2_Z2] at hw_W11
    rcases hw_W11 with hwX2 | hwZ2
    · exfalso
      exact Set.disjoint_left.mp hDisj_X2T_Dj ⟨w, hwX2, hΦw⟩ hpD
    · exact ⟨w, hwZ2, hΦw⟩

  
  
  
  have hConv_cube1 : Convex ℝ (closedCube3 1) := by
    have hEq : closedCube3 1 =
        {x : R3 | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hx
        exact ⟨(abs_le.mp (hx 0)).1, (abs_le.mp (hx 0)).2,
          (abs_le.mp (hx 1)).1, (abs_le.mp (hx 1)).2,
          (abs_le.mp (hx 2)).1, (abs_le.mp (hx 2)).2⟩
      · rintro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
        exact hFin3 (fun i => |x i| ≤ 1)
          (abs_le.mpr ⟨h0a, h0b⟩) (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨h2a, h2b⟩)
    rw [hEq]
    exact hBoxConv _ _ _ _ _ _
  have hPre_cube1 : IsPreconnected (closedCube3 1) := hConv_cube1.isPreconnected

  let x_base : R3 := BraidClosure.mkR3 1 0 0
  have hx_base_S1 : x_base ∈ S_1 := by
    refine ⟨hFin3 (fun i => |x_base i| ≤ 1) ?_ ?_ ?_, ?_⟩
    · simp [x_base, hmk0]
    · simp [x_base, hmk1]
    · simp [x_base, hmk2]
    · intro hopen
      have h0 := hopen 0
      simp [x_base, hmk0] at h0

  have hPre_S1 : IsPreconnected S_1 := by
    let F_zp : Set R3 := {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 2 ∧ x 2 ≤ 1}
    let F_xp : Set R3 := {x | 1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1}
    let F_xn : Set R3 := {x | -1 ≤ x 0 ∧ x 0 ≤ -1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1}
    let F_yp : Set R3 := {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ 1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1}
    let F_yn : Set R3 := {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ -1 ∧ -1 ≤ x 2 ∧ x 2 ≤ 1}
    let F_zn : Set R3 := {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ -1 ≤ x 2 ∧ x 2 ≤ -1}
    have hP1 : IsPreconnected F_zp := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP2 : IsPreconnected F_xp := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP3 : IsPreconnected F_xn := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP4 : IsPreconnected F_yp := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP5 : IsPreconnected F_yn := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hP6 : IsPreconnected F_zn := (hBoxConv _ _ _ _ _ _).isPreconnected
    have hU2 : IsPreconnected (F_zp ∪ F_xp) := by
      refine hP1.union (BraidClosure.mkR3 1 0 1) ?_ ?_ hP2 <;>
        simp [F_zp, F_xp, hmk0, hmk1, hmk2]
    have hU3 : IsPreconnected ((F_zp ∪ F_xp) ∪ F_xn) := by
      refine hU2.union (BraidClosure.mkR3 (-1) 0 1) ?_ ?_ hP3
      · left; simp [F_zp, hmk0, hmk1, hmk2]
      · simp [F_xn, hmk0, hmk1, hmk2]
    have hU4 : IsPreconnected (((F_zp ∪ F_xp) ∪ F_xn) ∪ F_yp) := by
      refine hU3.union (BraidClosure.mkR3 0 1 1) ?_ ?_ hP4
      · left; left; simp [F_zp, hmk0, hmk1, hmk2]
      · simp [F_yp, hmk0, hmk1, hmk2]
    have hU5 : IsPreconnected ((((F_zp ∪ F_xp) ∪ F_xn) ∪ F_yp) ∪ F_yn) := by
      refine hU4.union (BraidClosure.mkR3 0 (-1) 1) ?_ ?_ hP5
      · left; left; left; simp [F_zp, hmk0, hmk1, hmk2]
      · simp [F_yn, hmk0, hmk1, hmk2]
    have hU6 : IsPreconnected (((((F_zp ∪ F_xp) ∪ F_xn) ∪ F_yp) ∪ F_yn) ∪ F_zn) := by
      refine hU5.union (BraidClosure.mkR3 1 0 (-1)) ?_ ?_ hP6
      · left; left; left; right; simp [F_xp, hmk0, hmk1, hmk2]
      · simp [F_zn, hmk0, hmk1, hmk2]
    have hEqS1 : S_1 = (((((F_zp ∪ F_xp) ∪ F_xn) ∪ F_yp) ∪ F_yn) ∪ F_zn) := by
      ext x
      simp only [S_1, F_zp, F_xp, F_xn, F_yp, F_yn, F_zn, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_union]
      constructor
      · rintro ⟨hc, hnot⟩
        rcases abs_le.mp (hc 0) with ⟨h0a, h0b⟩
        rcases abs_le.mp (hc 1) with ⟨h1a, h1b⟩
        rcases abs_le.mp (hc 2) with ⟨h2a, h2b⟩
        by_cases h0lt : |x 0| < 1
        · by_cases h1lt : |x 1| < 1
          · by_cases h2lt : |x 2| < 1
            · exfalso; exact hnot (hFin3 (fun i => |x i| < 1) h0lt h1lt h2lt)
            · have h2eq : |x 2| = 1 := le_antisymm (hc 2) (not_lt.mp h2lt)
              rcases eq_or_eq_neg_of_abs_eq h2eq with h2p | h2n
              · left; left; left; left; left; exact ⟨h0a, h0b, h1a, h1b, by linarith, by linarith⟩
              · right; exact ⟨h0a, h0b, h1a, h1b, by linarith, by linarith⟩
          · have h1eq : |x 1| = 1 := le_antisymm (hc 1) (not_lt.mp h1lt)
            rcases eq_or_eq_neg_of_abs_eq h1eq with h1p | h1n
            · left; left; right; exact ⟨h0a, h0b, by linarith, by linarith, h2a, h2b⟩
            · left; right; exact ⟨h0a, h0b, by linarith, by linarith, h2a, h2b⟩
        · have h0eq : |x 0| = 1 := le_antisymm (hc 0) (not_lt.mp h0lt)
          rcases eq_or_eq_neg_of_abs_eq h0eq with h0p | h0n
          · left; left; left; left; right; exact ⟨by linarith, by linarith, h1a, h1b, h2a, h2b⟩
          · left; left; left; right; exact ⟨by linarith, by linarith, h1a, h1b, h2a, h2b⟩
      · intro hx
        have hB : |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 ∧ ¬ (∀ i : Fin 3, |x i| < 1) := by
          rcases hx with ((((hzp | hxp) | hxn) | hyp) | hyn) | hzn
          · rcases hzp with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨h0a, h0b⟩, abs_le.mpr ⟨h1a, h1b⟩, abs_le.mpr ⟨by linarith, h2b⟩,
              fun ho => by linarith [(abs_lt.mp (ho 2)).2]⟩
          · rcases hxp with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨by linarith, h0b⟩, abs_le.mpr ⟨h1a, h1b⟩, abs_le.mpr ⟨h2a, h2b⟩,
              fun ho => by linarith [(abs_lt.mp (ho 0)).2]⟩
          · rcases hxn with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨h0a, by linarith⟩, abs_le.mpr ⟨h1a, h1b⟩, abs_le.mpr ⟨h2a, h2b⟩,
              fun ho => by linarith [(abs_lt.mp (ho 0)).1]⟩
          · rcases hyp with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨h0a, h0b⟩, abs_le.mpr ⟨by linarith, h1b⟩, abs_le.mpr ⟨h2a, h2b⟩,
              fun ho => by linarith [(abs_lt.mp (ho 1)).2]⟩
          · rcases hyn with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨h0a, h0b⟩, abs_le.mpr ⟨h1a, by linarith⟩, abs_le.mpr ⟨h2a, h2b⟩,
              fun ho => by linarith [(abs_lt.mp (ho 1)).1]⟩
          · rcases hzn with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
            exact ⟨abs_le.mpr ⟨h0a, h0b⟩, abs_le.mpr ⟨h1a, h1b⟩, abs_le.mpr ⟨h2a, by linarith⟩,
              fun ho => by linarith [(abs_lt.mp (ho 2)).1]⟩
        exact ⟨hFin3 (fun i => |x i| ≤ 1) hB.1 hB.2.1 hB.2.2.1, hB.2.2.2⟩
    rw [hEqS1]
    exact hU6

  have hB_img_E : ∀ j : Fin m_sph, B_cap j '' closedCube3 1 = E_cap j := by
    intro j
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hCap j).2.2.2.2.2.2.2.1 hx
    · intro hy
      exact ⟨B_cap_inv j y, (hCap j).2.2.2.2.2.2.2.2.1 hy,
        (hCap j).2.2.2.2.2.2.2.2.2.2.1 y hy⟩

  have hPre_E : ∀ j : Fin m_sph, IsPreconnected (E_cap j) := by
    intro j; rw [← hB_img_E j]; exact hPre_cube1.image (B_cap j) (hCap j).2.2.2.2.2.1
  have hPre_Bdry : ∀ j : Fin m_sph, IsPreconnected (Bdry_sph j) := by
    intro j
    dsimp only [Bdry_sph]
    rw [← (hCap j).2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact hPre_S1.image (B_cap j) ((hCap j).2.2.2.2.2.1.mono Set.sdiff_subset)
  have hPre_D : ∀ j : Fin m_sph, IsPreconnected (D j) :=
    fun j => (hPre_E j).image torus3Proj hCont_proj.continuousOn
  have hPre_DV : ∀ j : Fin m_sph, IsPreconnected (D j \ V j) := by
    intro j; rw [hDiffProj j]; exact (hPre_Bdry j).image torus3Proj hCont_proj.continuousOn
  have hClosed_D : ∀ j : Fin m_sph, IsClosed (D j) :=
    fun j => ((hCap j).2.1.image hCont_proj).isClosed

  let y_base : Fin m_sph → R3 := fun j => B_cap j x_base
  have hy_base_Bdry : ∀ j : Fin m_sph, y_base j ∈ Bdry_sph j := by
    intro j
    dsimp only [Bdry_sph]
    rw [← (hCap j).2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact ⟨x_base, hx_base_S1, rfl⟩
  let p_base : Fin m_sph → Torus3 := fun j => torus3Proj (y_base j)
  have hp_base_DV : ∀ j : Fin m_sph, p_base j ∈ D j \ V j := by
    intro j; rw [hDiffProj j]; exact ⟨y_base j, hy_base_Bdry j, rfl⟩

  have hs_cap_ex : ∀ j : Fin m_sph, ∃ s : Torus3 → R3,
      ContinuousOn s (D j) ∧
      Set.MapsTo s (D j) (E_cap j) ∧
      (∀ y ∈ E_cap j, s (torus3Proj y) = y) ∧
      (∀ p ∈ D j, torus3Proj (s p) = p) :=
    fun j => hCompactInv (0 : R3) (E_cap j) torus3Proj
      (hCap j).2.1 hCont_proj.continuousOn (hCap j).2.2.2.2.1
  let s_cap : Fin m_sph → Torus3 → R3 := fun j => Classical.choose (hs_cap_ex j)
  have hs_cap : ∀ j : Fin m_sph,
      ContinuousOn (s_cap j) (D j) ∧
      Set.MapsTo (s_cap j) (D j) (E_cap j) ∧
      (∀ y ∈ E_cap j, s_cap j (torus3Proj y) = y) ∧
      (∀ p ∈ D j, torus3Proj (s_cap j p) = p) :=
    fun j => Classical.choose_spec (hs_cap_ex j)

  have hBallStep : ∀ (x : R3) (ε : ℝ), 0 < ε →
      x + BraidClosure.mkR3 (ε / 2) 0 0 ∈ Metric.ball x ε ∧
      x 0 < (x + BraidClosure.mkR3 (ε / 2) 0 0) 0 := by
    intro x ε hε
    let δ_v : R3 := BraidClosure.mkR3 (ε / 2) 0 0
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_self_add_left]
      have hnsq : ‖δ_v‖ ^ 2 = ∑ i : Fin 3, ‖δ_v.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) δ_v
      rw [Fin.sum_univ_three] at hnsq
      have hd0 : ‖δ_v.ofLp 0‖ ^ 2 = (ε / 2) ^ 2 := by
        rw [hmk0, Real.norm_eq_abs, sq_abs]
      have hd1 : ‖δ_v.ofLp 1‖ ^ 2 = 0 := by
        rw [hmk1]; norm_num
      have hd2 : ‖δ_v.ofLp 2‖ ^ 2 = 0 := by
        rw [hmk2]; norm_num
      have hn0 : 0 ≤ ‖δ_v‖ := norm_nonneg δ_v
      nlinarith
    · change x 0 < x 0 + δ_v 0
      rw [hmk0]; linarith

  
  have hLamHelper : ∀ j₁ j₂ : Fin m_sph, D j₁ \ V j₁ ⊆ V j₂ → D j₁ ⊆ V j₂ := by
    intro j₁ j₂ hSubBdry
    have hMaps_s2_V : Set.MapsTo (s_cap j₂) (V j₂) (U_cap j₂) := by
      rintro _ ⟨u, huU, rfl⟩
      rw [(hs_cap j₂).2.2.1 u (hU_sub_E j₂ huU)]
      exact huU
    have hProj_Bdry1_V2 : ∀ y ∈ Bdry_sph j₁, torus3Proj y ∈ V j₂ := by
      intro y hy
      apply hSubBdry
      rw [hDiffProj j₁]
      exact ⟨y, hy, rfl⟩
    have hProj_Bdry1_D2 : Set.MapsTo torus3Proj (Bdry_sph j₁) (D j₂) :=
      fun y hy => Set.image_mono (hU_sub_E j₂) (hProj_Bdry1_V2 y hy)
    let g_sh : R3 → R3 := fun y => s_cap j₂ (torus3Proj y)
    have hCont_gsh : ContinuousOn g_sh (Bdry_sph j₁) :=
      (hs_cap j₂).1.comp hCont_proj.continuousOn hProj_Bdry1_D2
    have hgsh_in_U2 : ∀ y ∈ Bdry_sph j₁, g_sh y ∈ U_cap j₂ :=
      fun y hy => hMaps_s2_V (hProj_Bdry1_V2 y hy)
    have hgsh_proj : ∀ y ∈ Bdry_sph j₁, torus3Proj (g_sh y) = torus3Proj y :=
      fun y hy => (hs_cap j₂).2.2.2 (torus3Proj y) (hProj_Bdry1_D2 hy)

    let y₀ := y_base j₁
    have hy₀ : y₀ ∈ Bdry_sph j₁ := hy_base_Bdry j₁
    let v : R3 := g_sh y₀ - y₀
    have hv_mk_zero : ∀ i : Fin 3, (QuotientAddGroup.mk (v i) : AddCircle (1 : ℝ)) = 0 := by
      intro i
      change QuotientAddGroup.mk ((g_sh y₀) i - y₀ i) = 0
      rw [QuotientAddGroup.mk_sub, hProj_coord (g_sh y₀) y₀ (hgsh_proj y₀ hy₀) i, sub_self]
    have : PreconnectedSpace ↥(Bdry_sph j₁) :=
      isPreconnected_iff_preconnectedSpace.mp (hPre_Bdry j₁)
    have hgsh_eq_shift : ∀ y ∈ Bdry_sph j₁, g_sh y = y + v := by
      have hCoordEq : ∀ i : Fin 3,
          (fun y : ↥(Bdry_sph j₁) => (g_sh y.1) i) = (fun y : ↥(Bdry_sph j₁) => y.1 i + v i) := by
        intro i
        have hCL : Continuous (fun y : ↥(Bdry_sph j₁) => (g_sh y.1) i) :=
          (hCont_coord i).comp (continuousOn_iff_continuous_domRestrict.mp hCont_gsh)
        have hCR : Continuous (fun y : ↥(Bdry_sph j₁) => y.1 i + v i) :=
          ((hCont_coord i).comp continuous_subtype_val).add continuous_const
        have hComp : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘
            (fun y : ↥(Bdry_sph j₁) => (g_sh y.1) i) =
            (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘
            (fun y : ↥(Bdry_sph j₁) => y.1 i + v i) := by
          funext y
          simp only [Function.comp_apply, QuotientAddGroup.mk_add, hv_mk_zero i, add_zero]
          exact hProj_coord (g_sh y.1) y.1 (hgsh_proj y.1 y.2) i
        have hAt0 : (g_sh y₀) i = y₀ i + v i := by
          change (g_sh y₀) i = y₀ i + ((g_sh y₀) i - y₀ i)
          ring
        exact hp_cov.eq_of_comp_eq hCL hCR hComp ⟨y₀, hy₀⟩ hAt0
      intro y hy
      ext i
      exact congrFun (hCoordEq i) ⟨y, hy⟩

    have hProj_shift : ∀ x : R3, torus3Proj (x + v) = torus3Proj x := by
      intro x
      dsimp [torus3Proj]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change QuotientAddGroup.mk (x 0 + v 0) = QuotientAddGroup.mk (x 0)
        rw [QuotientAddGroup.mk_add, hv_mk_zero 0, add_zero]
      · change QuotientAddGroup.mk (x 1 + v 1) = QuotientAddGroup.mk (x 1)
        rw [QuotientAddGroup.mk_add, hv_mk_zero 1, add_zero]
      · change QuotientAddGroup.mk (x 2 + v 2) = QuotientAddGroup.mk (x 2)
        rw [QuotientAddGroup.mk_add, hv_mk_zero 2, add_zero]

    let K₁ : Set R3 := (· + v) '' E_cap j₁
    let W₁ : Set R3 := (· + v) '' U_cap j₁
    let B₁ : Set R3 := (· + v) '' Bdry_sph j₁
    have hCont_addv : Continuous (fun x : R3 => x + v) := continuous_id.add continuous_const
    have hComp_K1 : IsCompact K₁ := (hCap j₁).2.1.image hCont_addv
    have hClosed_K1 : IsClosed K₁ := hComp_K1.isClosed
    have hPre_K1 : IsPreconnected K₁ := (hPre_E j₁).image _ hCont_addv.continuousOn
    have hOpen_W1 : IsOpen W₁ := (Homeomorph.addRight v).isOpenMap _ (hCap j₁).2.2.1
    have hNe_K1 : K₁.Nonempty := ⟨y₀ + v, y₀, hy₀.1, rfl⟩
    have hB1_sub_U2 : B₁ ⊆ U_cap j₂ := by
      rintro _ ⟨y, hy, rfl⟩
      change y + v ∈ U_cap j₂
      rw [← hgsh_eq_shift y hy]
      exact hgsh_in_U2 y hy
    have hK1_diff_W1 : K₁ \ W₁ = B₁ := by
      ext z
      constructor
      · rintro ⟨⟨y, hyE, rfl⟩, hzW⟩
        exact ⟨y, ⟨hyE, fun hyU => hzW ⟨y, hyU, rfl⟩⟩, rfl⟩
      · rintro ⟨y, ⟨hyE, hynotU⟩, rfl⟩
        refine ⟨⟨y, hyE, rfl⟩, ?_⟩
        rintro ⟨u, huU, hEq⟩
        have hyu : y = u := add_right_cancel hEq.symm
        exact hynotU (hyu ▸ huU)

    obtain ⟨x₁, hx₁_K1, hMax_x1⟩ :=
      hComp_K1.exists_isMaxOn hNe_K1 (hCont_coord 0).continuousOn
    have hMax_x1' : ∀ z ∈ K₁, z 0 ≤ x₁ 0 := isMaxOn_iff.mp hMax_x1
    have hx₁_not_W1 : x₁ ∉ W₁ := by
      intro hx₁_W1
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen_W1 x₁ hx₁_W1
      obtain ⟨h_in_ball, h_lt⟩ := hBallStep x₁ ε hε
      have h_in_K1 : x₁ + BraidClosure.mkR3 (ε / 2) 0 0 ∈ K₁ :=
        Set.image_mono (hU_sub_E j₁) (hBall h_in_ball)
      linarith [hMax_x1' _ h_in_K1]
    have hx₁_U2 : x₁ ∈ U_cap j₂ := by
      apply hB1_sub_U2
      rw [← hK1_diff_W1]
      exact ⟨hx₁_K1, hx₁_not_W1⟩

    obtain ⟨x₂, hx₂_E2, hMax_x2⟩ :=
      (hCap j₂).2.1.exists_isMaxOn ⟨y_base j₂, (hy_base_Bdry j₂).1⟩ (hCont_coord 0).continuousOn
    have hMax_x2' : ∀ z ∈ E_cap j₂, z 0 ≤ x₂ 0 := isMaxOn_iff.mp hMax_x2
    have hx₂_not_U2 : x₂ ∉ U_cap j₂ := by
      intro hx₂_U2
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (hCap j₂).2.2.1 x₂ hx₂_U2
      obtain ⟨h_in_ball, h_lt⟩ := hBallStep x₂ ε hε
      linarith [hMax_x2' _ (hU_sub_E j₂ (hBall h_in_ball))]
    have hx₂_Bdry2 : x₂ ∈ Bdry_sph j₂ := ⟨hx₂_E2, hx₂_not_U2⟩
    have hx1_lt_x2 : x₁ 0 < x₂ 0 := by
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (hCap j₂).2.2.1 x₁ hx₁_U2
      obtain ⟨h_in_ball, h_lt⟩ := hBallStep x₁ ε hε
      exact lt_of_lt_of_le h_lt (hMax_x2' _ (hU_sub_E j₂ (hBall h_in_ball)))
    have hx₂_not_K1 : x₂ ∈ K₁ᶜ := fun hx₂_K1 => not_lt_of_ge (hMax_x1' x₂ hx₂_K1) hx1_lt_x2

    have hBdry2_sub : Bdry_sph j₂ ⊆ W₁ ∪ K₁ᶜ := by
      intro y hyBdry2
      by_cases hyK1 : y ∈ K₁
      · by_cases hyW1 : y ∈ W₁
        · exact Or.inl hyW1
        · exfalso
          have hyB1 : y ∈ B₁ := by rw [← hK1_diff_W1]; exact ⟨hyK1, hyW1⟩
          exact hyBdry2.2 (hB1_sub_U2 hyB1)
      · exact Or.inr hyK1
    have hDisj_W1_complK1 : Disjoint W₁ K₁ᶜ :=
      Set.disjoint_left.mpr fun _ hyW hy_not => hy_not (Set.image_mono (hU_sub_E j₁) hyW)
    have hBdry2_in_complK1 : Bdry_sph j₂ ⊆ K₁ᶜ :=
      (hPre_Bdry j₂).subset_right_of_subset_union hOpen_W1 hClosed_K1.isOpen_compl
        hDisj_W1_complK1 hBdry2_sub ⟨x₂, hx₂_Bdry2, hx₂_not_K1⟩

    have hK1_sub : K₁ ⊆ U_cap j₂ ∪ (E_cap j₂)ᶜ := by
      intro z hzK1
      by_cases hzE2 : z ∈ E_cap j₂
      · by_cases hzU2 : z ∈ U_cap j₂
        · exact Or.inl hzU2
        · exfalso
          exact hBdry2_in_complK1 ⟨hzE2, hzU2⟩ hzK1
      · exact Or.inr hzE2
    have hDisj_U2_complE2 : Disjoint (U_cap j₂) (E_cap j₂)ᶜ :=
      Set.disjoint_left.mpr fun _ hzU hz_not => hz_not (hU_sub_E j₂ hzU)
    have hK1_in_U2 : K₁ ⊆ U_cap j₂ :=
      hPre_K1.subset_left_of_subset_union (hCap j₂).2.2.1 (hCap j₂).2.1.isClosed.isOpen_compl
        hDisj_U2_complE2 hK1_sub ⟨x₁, hx₁_K1, hx₁_U2⟩

    rintro _ ⟨y, hyE1, rfl⟩
    rw [← hProj_shift y]
    exact ⟨y + v, hK1_in_U2 ⟨y, hyE1, rfl⟩, rfl⟩

  
  have hDisj_DV : ∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ → Disjoint (D j₁ \ V j₁) (D j₂ \ V j₂) := by
    intro j₁ j₂ hne
    rw [hDiffProj j₁, hDiffProj j₂, Set.disjoint_left]
    intro p hp1 hp2
    rw [(hCap j₁).2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hp1
    rw [(hCap j₂).2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hp2
    rcases hp1 with ⟨x₁, hx₁, hfx1⟩
    rcases hp2 with ⟨x₂, hx₂, hfx2⟩
    have hx₁_54 : x₁ ∈ C_54 := hSrcap_sub_C54 j₁ hx₁
    have hx₂_54 : x₂ ∈ C_54 := hSrcap_sub_C54 j₂ hx₂
    have he1_M2 : e_sph j₁ x₁ ∈ M₂_ext.carrier := ((he_sph j₁).2.2.1 hx₁_54).1
    have he2_M2 : e_sph j₂ x₂ ∈ M₂_ext.carrier := ((he_sph j₂).2.2.1 hx₂_54).1
    have hι1_W11 : ι₂_ext (e_sph j₁ x₁) ∈ W₁₁.carrier :=
      hZ2_sub_W11 (Or.inl ⟨e_sph j₁ x₁, he1_M2, rfl⟩)
    have hι2_W11 : ι₂_ext (e_sph j₂ x₂) ∈ W₁₁.carrier :=
      hZ2_sub_W11 (Or.inl ⟨e_sph j₂ x₂, he2_M2, rfl⟩)
    have hEq_ι : ι₂_ext (e_sph j₁ x₁) = ι₂_ext (e_sph j₂ x₂) :=
      hInj_Φ11 hι1_W11 hι2_W11 (hfx1.trans hfx2.symm)
    have hEq_e : e_sph j₁ x₁ = e_sph j₂ x₂ := hInj_ι2 he1_M2 he2_M2 hEq_ι
    exact Set.disjoint_left.mp (he_sph_disj j₁ j₂ hne)
      ⟨x₁, hx₁_54, rfl⟩ ⟨x₂, hx₂_54, hEq_e.symm⟩

  have hTrichotomy : ∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ →
      D j₁ ⊆ V j₂ ∨ D j₂ ⊆ V j₁ ∨ Disjoint (D j₁) (D j₂) := by
    intro j₁ j₂ hne
    have hDisj12 := hDisj_DV j₁ j₂ hne
    have hSub12 : D j₁ \ V j₁ ⊆ V j₂ ∪ (D j₂)ᶜ := by
      intro p hp1
      by_cases hpD2 : p ∈ D j₂
      · by_cases hpV2 : p ∈ V j₂
        · exact Or.inl hpV2
        · exfalso; exact Set.disjoint_left.mp hDisj12 hp1 ⟨hpD2, hpV2⟩
      · exact Or.inr hpD2
    have hSub21 : D j₂ \ V j₂ ⊆ V j₁ ∪ (D j₁)ᶜ := by
      intro p hp2
      by_cases hpD1 : p ∈ D j₁
      · by_cases hpV1 : p ∈ V j₁
        · exact Or.inl hpV1
        · exfalso; exact Set.disjoint_left.mp hDisj12 ⟨hpD1, hpV1⟩ hp2
      · exact Or.inr hpD1
    have hDisjV2 : Disjoint (V j₂) (D j₂)ᶜ :=
      Set.disjoint_left.mpr fun _ hpV hp_not => hp_not (Set.image_mono (hU_sub_E j₂) hpV)
    have hDisjV1 : Disjoint (V j₁) (D j₁)ᶜ :=
      Set.disjoint_left.mpr fun _ hpV hp_not => hp_not (Set.image_mono (hU_sub_E j₁) hpV)
    rcases (hPre_DV j₁).subset_or_subset (hCap j₂).2.2.2.1 (hClosed_D j₂).isOpen_compl
        hDisjV2 hSub12 with h1_in_V2 | h1_out_D2
    · exact Or.inl (hLamHelper j₁ j₂ h1_in_V2)
    · rcases (hPre_DV j₂).subset_or_subset (hCap j₁).2.2.2.1 (hClosed_D j₁).isOpen_compl
          hDisjV1 hSub21 with h2_in_V1 | h2_out_D1
      · exact Or.inr (Or.inl (hLamHelper j₂ j₁ h2_in_V1))
      · right; right
        have hD1_sub : D j₁ ⊆ V j₂ ∪ (D j₂)ᶜ := by
          intro p hpD1
          by_cases hpD2 : p ∈ D j₂
          · by_cases hpV2 : p ∈ V j₂
            · exact Or.inl hpV2
            · exfalso; exact h2_out_D1 ⟨hpD2, hpV2⟩ hpD1
          · exact Or.inr hpD2
        have hD1_in_compl : D j₁ ⊆ (D j₂)ᶜ :=
          (hPre_D j₁).subset_right_of_subset_union (hCap j₂).2.2.2.1 (hClosed_D j₂).isOpen_compl
            hDisjV2 hD1_sub ⟨p_base j₁, (hp_base_DV j₁).1, h1_out_D2 (hp_base_DV j₁)⟩
        exact Set.disjoint_left.mpr fun p hp1 hp2 => hD1_in_compl hp1 hp2

  have hD_inj : ∀ j₁ j₂ : Fin m_sph, D j₁ = D j₂ → j₁ = j₂ := by
    intro j₁ j₂ hEq
    by_contra hne
    rcases hTrichotomy j₁ j₂ hne with h12 | h21 | hDisj
    · have hp := hp_base_DV j₂
      rw [← hEq] at hp
      exact hp.2 (h12 hp.1)
    · have hp := hp_base_DV j₁
      rw [hEq] at hp
      exact hp.2 (h21 hp.1)
    · have hp := (hp_base_DV j₁).1
      exact Set.disjoint_left.mp hDisj hp (hEq ▸ hp)

  let J_max : Finset (Fin m_sph) :=
    Finset.univ.filter (fun j : Fin m_sph => ∀ k : Fin m_sph, D j ⊆ D k → j = k)

  have hJmax_disj : ∀ j₁ ∈ J_max, ∀ j₂ ∈ J_max, j₁ ≠ j₂ → Disjoint (D j₁) (D j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rcases hTrichotomy j₁ j₂ hne with h12 | h21 | hDisj
    · exfalso
      exact hne ((Finset.mem_filter.mp hj₁).2 j₂
        (Set.Subset.trans h12 (Set.image_mono (hU_sub_E j₂))))
    · exfalso
      exact hne ((Finset.mem_filter.mp hj₂).2 j₁
        (Set.Subset.trans h21 (Set.image_mono (hU_sub_E j₁)))).symm
    · exact hDisj

  have hJmax_absorb : ∀ j : Fin m_sph, ∃ j_star ∈ J_max, D j ⊆ D j_star := by
    intro j
    let S_up : Fin m_sph → Finset (Fin m_sph) :=
      fun k => Finset.univ.filter (fun i : Fin m_sph => D k ⊆ D i)
    have hNe_Sup : (S_up j).Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Set.Subset.rfl⟩⟩
    obtain ⟨j_star, hj_mem, hMin⟩ :=
      Finset.exists_min_image (S_up j) (fun k => (S_up k).card) hNe_Sup
    have hj_sub : D j ⊆ D j_star := (Finset.mem_filter.mp hj_mem).2
    refine ⟨j_star, Finset.mem_filter.mpr ⟨Finset.mem_univ j_star, ?_⟩, hj_sub⟩
    intro k hsub_k
    by_contra hne_k
    have hk_in_Sup : k ∈ S_up j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, Set.Subset.trans hj_sub hsub_k⟩
    have hSubFin : S_up k ⊆ S_up j_star := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        Set.Subset.trans hsub_k (Finset.mem_filter.mp hi).2⟩
    have hNotMem : j_star ∉ S_up k := by
      intro hmem
      have hEqD : D j_star = D k :=
        Set.Subset.antisymm hsub_k (Finset.mem_filter.mp hmem).2
      exact hne_k (hD_inj j_star k hEqD)
    have hMemSelf : j_star ∈ S_up j_star :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j_star, Set.Subset.rfl⟩
    have hNeFin : S_up k ≠ S_up j_star := fun hEqF => hNotMem (hEqF ▸ hMemSelf)
    have hCardLt : (S_up k).card < (S_up j_star).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSubFin, hNeFin⟩)
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (hMin k hk_in_Sup) hCardLt)

  
  let c_bdry : Fin m_sph → ℝ := fun j => if r_cap j = 3 / 4 then c₁ - δ else c₁ + δ
  have hψ_on_DV : ∀ j : Fin m_sph, ∀ p ∈ D j \ V j,
      ψ p = QuotientAddGroup.mk (c_bdry j) := by
    intro j p hpDV
    rw [hDiffProj j, (hCap j).2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hpDV
    rcases hpDV with ⟨x, hx_r, rfl⟩
    have hx_54 : x ∈ C_54 := hSrcap_sub_C54 j hx_r
    have he_M2 : e_sph j x ∈ M₂_ext.carrier := ((he_sph j).2.2.1 hx_54).1
    rw [hψ_eval (ι₂_ext (e_sph j x)) (Or.inl ⟨e_sph j x, he_M2, rfl⟩),
      hψZ2_M2 (e_sph j x) he_M2]
    rcases (hCap j).1 with hr | hr
    · dsimp [c_bdry]
      rw [if_pos hr]
      rw [hr] at hx_r
      exact (he_sph j).2.2.2.1 x hx_r
    · dsimp [c_bdry]
      have hne34 : r_cap j ≠ 3 / 4 := by linarith
      rw [if_neg hne34]
      rw [hr] at hx_r
      exact (he_sph j).2.2.2.2.2 x hx_r

  let h_ball : Fin m_sph → R3 → Torus3 := fun j x => torus3Proj (B_cap j x)
  let h_ball_inv : Fin m_sph → Torus3 → R3 := fun j p => B_cap_inv j (s_cap j p)

  have hh_ball_cont : ∀ j : Fin m_sph, ContinuousOn (h_ball j) (closedCube3 1) :=
    fun j => hCont_proj.comp_continuousOn (hCap j).2.2.2.2.2.1
  have hh_ball_maps_D : ∀ j : Fin m_sph, Set.MapsTo (h_ball j) (closedCube3 1) (D j) :=
    fun j _ hx => ⟨B_cap j _, (hCap j).2.2.2.2.2.2.2.1 hx, rfl⟩
  have hh_ball_maps_Z : ∀ j : Fin m_sph, Set.MapsTo (h_ball j) (closedCube3 1) Z :=
    fun j _ hx => hBallSubZ j (hh_ball_maps_D j hx)
  have hh_ball_inv_cont : ∀ j : Fin m_sph, ContinuousOn (h_ball_inv j) (D j) :=
    fun j => (hCap j).2.2.2.2.2.2.1.comp (hs_cap j).1 (hs_cap j).2.1
  have hh_ball_inv_maps : ∀ j : Fin m_sph, Set.MapsTo (h_ball_inv j) (D j) (closedCube3 1) :=
    fun j _ hp => (hCap j).2.2.2.2.2.2.2.2.1 ((hs_cap j).2.1 hp)
  have hh_ball_right : ∀ j : Fin m_sph, ∀ p ∈ D j, h_ball j (h_ball_inv j p) = p := by
    intro j p hp
    dsimp [h_ball, h_ball_inv]
    rw [(hCap j).2.2.2.2.2.2.2.2.2.2.1 (s_cap j p) ((hs_cap j).2.1 hp)]
    exact (hs_cap j).2.2.2 p hp

  have hu_til_ex : ∀ j : Fin m_sph, ∃ u_j : R3 → ℝ,
      ContinuousOn u_j (closedCube3 1) ∧
      (∀ x ∈ closedCube3 1,
        (QuotientAddGroup.mk (u_j x) : AddCircle (1 : ℝ)) = ψ (h_ball j x)) := by
    intro j
    have h0_cube : (0 : R3) ∈ closedCube3 1 := fun i => by simp
    obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (ψ (h_ball j 0))
    let scale_fn : ↑unitInterval × ↥(closedCube3 1) → R3 := fun sx => sx.1.1 • sx.2.1
    have hCont_sc : Continuous scale_fn :=
      (continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)
    have hMaps_sc : ∀ sx : ↑unitInterval × ↥(closedCube3 1), scale_fn sx ∈ closedCube3 1 := by
      intro sx i
      change |(sx.1.1 • sx.2.1) i| ≤ 1
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg sx.1.2.1]
      calc sx.1.1 * |sx.2.1 i| ≤ 1 * 1 :=
          mul_le_mul sx.1.2.2 (sx.2.2 i) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    let ψ_ball : R3 → AddCircle (1 : ℝ) := fun x => ψ (h_ball j x)
    have hCont_ψball : ContinuousOn ψ_ball (closedCube3 1) :=
      hCont_ψ.comp (hh_ball_cont j) (hh_ball_maps_Z j)
    let F_j : C(↑unitInterval × ↥(closedCube3 1), AddCircle (1 : ℝ)) :=
      ⟨fun sx => ψ_ball (scale_fn sx),
       (continuousOn_iff_continuous_domRestrict.mp hCont_ψball).comp
         (hCont_sc.codRestrict hMaps_sc)⟩
    let f₀_c : C(↥(closedCube3 1), ℝ) := ContinuousMap.const _ r₀
    have hFj0 : ∀ x : ↥(closedCube3 1), F_j (0, x) = QuotientAddGroup.mk (f₀_c x) := by
      intro x
      change ψ (h_ball j ((0 : ℝ) • x.1)) = QuotientAddGroup.mk r₀
      rw [zero_smul]
      exact hr₀.symm
    let F_til := hp_cov.liftHomotopy F_j f₀_c hFj0
    let u_j : R3 → ℝ := fun x => if hx : x ∈ closedCube3 1 then F_til (1, ⟨x, hx⟩) else 0
    have hCont_uj : ContinuousOn u_j (closedCube3 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEqDom : (closedCube3 1).domRestrict u_j =
          fun x : ↥(closedCube3 1) => F_til (1, x) := by
        funext ⟨x, hx⟩
        change (if hx' : x ∈ closedCube3 1 then F_til (1, ⟨x, hx'⟩) else 0) = F_til (1, ⟨x, hx⟩)
        exact dite_cond_eq_true (eq_true hx)
      rw [hEqDom]
      exact F_til.continuous.comp (continuous_const.prodMk continuous_id)
    refine ⟨u_j, hCont_uj, ?_⟩
    intro x hx
    dsimp [u_j]
    rw [dite_cond_eq_true (eq_true hx)]
    have hL := congrFun (hp_cov.liftHomotopy_lifts F_j f₀_c hFj0) (1, ⟨x, hx⟩)
    change (QuotientAddGroup.mk (F_til (1, ⟨x, hx⟩)) : AddCircle (1 : ℝ)) =
      ψ (h_ball j ((1 : ℝ) • x)) at hL
    rwa [one_smul] at hL

  let u_til : Fin m_sph → R3 → ℝ := fun j => Classical.choose (hu_til_ex j)
  have hu_til : ∀ j : Fin m_sph,
      ContinuousOn (u_til j) (closedCube3 1) ∧
      (∀ x ∈ closedCube3 1,
        (QuotientAddGroup.mk (u_til j x) : AddCircle (1 : ℝ)) = ψ (h_ball j x)) :=
    fun j => Classical.choose_spec (hu_til_ex j)
  let c_til : Fin m_sph → ℝ := fun j => u_til j x_base

  have : PreconnectedSpace ↥S_1 := isPreconnected_iff_preconnectedSpace.mp hPre_S1
  have hu_til_S1 : ∀ j : Fin m_sph, ∀ x ∈ S_1, u_til j x = c_til j := by
    intro j
    have hball_S1 : ∀ x ∈ S_1, h_ball j x ∈ D j \ V j := by
      intro x hx
      rw [hDiffProj j]
      refine ⟨B_cap j x, ?_, rfl⟩
      dsimp only [Bdry_sph]
      rw [← (hCap j).2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact ⟨x, hx, rfl⟩
    have hCL : Continuous (fun x : ↥S_1 => u_til j x.1) :=
      continuousOn_iff_continuous_domRestrict.mp ((hu_til j).1.mono Set.sdiff_subset)
    have hCR : Continuous (fun _ : ↥S_1 => c_til j) := continuous_const
    have hComp : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ (fun x : ↥S_1 => u_til j x.1) =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ (fun _ : ↥S_1 => c_til j) := by
      funext x
      simp only [Function.comp_apply, c_til]
      rw [(hu_til j).2 x.1 x.2.1, hψ_on_DV j (h_ball j x.1) (hball_S1 x.1 x.2),
        (hu_til j).2 x_base hx_base_S1.1, hψ_on_DV j (h_ball j x_base) (hball_S1 x_base hx_base_S1)]
    have hEqFn := hp_cov.eq_of_comp_eq hCL hCR hComp ⟨x_base, hx_base_S1⟩ rfl
    intro x hx
    exact congrFun hEqFn ⟨x, hx⟩

  have hc_til_miss : ∀ j : Fin m_sph,
      (QuotientAddGroup.mk (c_til j) : AddCircle (1 : ℝ)) ≠ QuotientAddGroup.mk c₁ := by
    intro j hEq
    have hbx_DV : h_ball j x_base ∈ D j \ V j := by
      rw [hDiffProj j]
      refine ⟨B_cap j x_base, ?_, rfl⟩
      dsimp only [Bdry_sph]
      rw [← (hCap j).2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact ⟨x_base, hx_base_S1, rfl⟩
    have hmk_eq : (QuotientAddGroup.mk (c_bdry j) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk c₁ := by
      rw [← hψ_on_DV j (h_ball j x_base) hbx_DV, ← (hu_til j).2 x_base hx_base_S1.1]
      exact hEq
    have hsub0 : (QuotientAddGroup.mk (c_bdry j - c₁) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, hmk_eq, sub_self]
    have habs_lt : |c_bdry j - c₁| < 1 := by
      dsimp [c_bdry]
      split_ifs
      · rw [show c₁ - δ - c₁ = -δ by ring, abs_neg, abs_of_pos hδ_pos]; linarith
      · rw [show c₁ + δ - c₁ = δ by ring, abs_of_pos hδ_pos]; linarith
    have hzero := hMkZeroOfAbsLt1 (c_bdry j - c₁) habs_lt hsub0
    dsimp [c_bdry] at hzero
    split_ifs at hzero <;> linarith

  let H_ball : Fin m_sph → ℝ × Torus3 → AddCircle (1 : ℝ) :=
    fun j tp => QuotientAddGroup.mk ((1 - tp.1) * u_til j (h_ball_inv j tp.2) + tp.1 * c_til j)
  let H_T : ℝ × Torus3 → AddCircle (1 : ℝ) :=
    fun tp => if h : ∃ j ∈ J_max, tp.2 ∈ D j then H_ball (Classical.choose h) tp else ψ tp.2

  have hCont_Hball : ∀ j : Fin m_sph, ContinuousOn (H_ball j) (Set.Icc (0 : ℝ) 1 ×ˢ D j) := by
    intro j
    have hCont_u_comp : ContinuousOn (fun tp : ℝ × Torus3 => u_til j (h_ball_inv j tp.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ D j) :=
      ((hu_til j).1.comp (hh_ball_inv_cont j) (hh_ball_inv_maps j)).comp
        continuous_snd.continuousOn (fun _ htp => htp.2)
    exact hCont_mk.comp_continuousOn
      (((continuousOn_const.sub continuous_fst.continuousOn).mul hCont_u_comp).add
        (continuous_fst.continuousOn.mul continuousOn_const))

  have hHT_on_D : ∀ j ∈ J_max, ∀ tp ∈ Set.Icc (0 : ℝ) 1 ×ˢ D j, H_T tp = H_ball j tp := by
    intro j hj tp htp
    have hex : ∃ k ∈ J_max, tp.2 ∈ D k := ⟨j, hj, htp.2⟩
    dsimp [H_T]
    rw [dite_cond_eq_true (eq_true hex)]
    obtain ⟨hj', hp'⟩ := Classical.choose_spec hex
    have hjeq : Classical.choose hex = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hJmax_disj _ hj' j hj hne) hp' htp.2
    rw [hjeq]

  let Z_ext : Set Torus3 := Z \ (⋃ j ∈ J_max, V j)
  have hClosed_Zext : IsClosed Z_ext :=
    (hComp_Z.diff (isOpen_biUnion fun j _ => (hCap j).2.2.2.1)).isClosed

  have hHT_on_Zext : ∀ tp ∈ Set.Icc (0 : ℝ) 1 ×ˢ Z_ext, H_T tp = ψ tp.2 := by
    intro tp htp
    dsimp [H_T]
    by_cases hex : ∃ j ∈ J_max, tp.2 ∈ D j
    · rw [dite_cond_eq_true (eq_true hex)]
      obtain ⟨hj', hpD⟩ := Classical.choose_spec hex
      let j' := Classical.choose hex
      have hpnotV : tp.2 ∉ V j' := fun hpV =>
        htp.2.2 (Set.mem_biUnion hj' hpV)
      have hinv_S1 : h_ball_inv j' tp.2 ∈ S_1 := by
        refine ⟨hh_ball_inv_maps j' hpD, ?_⟩
        intro hopen
        have hB_in_U : B_cap j' (h_ball_inv j' tp.2) ∈ U_cap j' := by
          rw [← (hCap j').2.2.2.2.2.2.2.2.2.2.2.1]
          exact ⟨h_ball_inv j' tp.2, hopen, rfl⟩
        have hp_in_V : tp.2 ∈ V j' := by
          rw [← hh_ball_right j' tp.2 hpD]
          exact ⟨B_cap j' (h_ball_inv j' tp.2), hB_in_U, rfl⟩
        exact hpnotV hp_in_V
      change QuotientAddGroup.mk ((1 - tp.1) * u_til j' (h_ball_inv j' tp.2) + tp.1 * c_til j') =
        ψ tp.2
      rw [hu_til_S1 j' (h_ball_inv j' tp.2) hinv_S1]
      have hlin : (1 - tp.1) * c_til j' + tp.1 * c_til j' = c_til j' := by ring
      rw [hlin, ← hu_til_S1 j' (h_ball_inv j' tp.2) hinv_S1,
        (hu_til j').2 (h_ball_inv j' tp.2) hinv_S1.1, hh_ball_right j' tp.2 hpD]
    · exact dite_cond_eq_false (eq_false hex)

  have hCont_HT : ContinuousOn H_T (Set.Icc (0 : ℝ) 1 ×ˢ Z) := by
    have hGlue : ∀ S : Finset (Fin m_sph), S ⊆ J_max →
        IsClosed ((Set.Icc (0 : ℝ) 1 ×ˢ Z_ext) ∪ ⋃ j ∈ S, Set.Icc (0 : ℝ) 1 ×ˢ D j) ∧
        ContinuousOn H_T ((Set.Icc (0 : ℝ) 1 ×ˢ Z_ext) ∪ ⋃ j ∈ S, Set.Icc (0 : ℝ) 1 ×ˢ D j) := by
      intro S
      refine Finset.induction_on S ?_ ?_
      · intro _
        simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty]
        refine ⟨isClosed_Icc.prod hClosed_Zext, ?_⟩
        refine (hCont_ψ.comp continuous_snd.continuousOn (fun _ htp => htp.2.1)).congr ?_
        intro tp htp; exact hHT_on_Zext tp htp
      · intro a s ha_not ih hs_sub
        have ha_max : a ∈ J_max := hs_sub (Finset.mem_insert_self a s)
        have hs_max : s ⊆ J_max := fun x hx => hs_sub (Finset.mem_insert_of_mem hx)
        obtain ⟨hCl_s, hCont_s⟩ := ih hs_max
        have hEqU : ((Set.Icc (0 : ℝ) 1 ×ˢ Z_ext) ∪
            ⋃ j ∈ insert a s, Set.Icc (0 : ℝ) 1 ×ˢ D j) =
            ((Set.Icc (0 : ℝ) 1 ×ˢ Z_ext) ∪ ⋃ j ∈ s, Set.Icc (0 : ℝ) 1 ×ˢ D j) ∪
            (Set.Icc (0 : ℝ) 1 ×ˢ D a) := by
          ext tp
          simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Set.mem_union]
          tauto
        rw [hEqU]
        have hCl_a : IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ D a) :=
          isClosed_Icc.prod (hClosed_D a)
        refine ⟨hCl_s.union hCl_a, ContinuousOn.union_of_isClosed hCont_s ?_ hCl_s hCl_a⟩
        exact (hCont_Hball a).congr (fun tp htp => hHT_on_D a ha_max tp htp)
    have hZ_union : Set.Icc (0 : ℝ) 1 ×ˢ Z =
        (Set.Icc (0 : ℝ) 1 ×ˢ Z_ext) ∪ ⋃ j ∈ J_max, Set.Icc (0 : ℝ) 1 ×ˢ D j := by
      ext ⟨t, p⟩
      simp only [Set.mem_prod, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro ⟨ht, hpZ⟩
        by_cases hpU : p ∈ ⋃ j ∈ J_max, V j
        · rcases Set.mem_iUnion₂.mp hpU with ⟨j, hj, hpV⟩
          exact Or.inr ⟨j, hj, ht, Set.image_mono (hU_sub_E j) hpV⟩
        · exact Or.inl ⟨ht, hpZ, hpU⟩
      · rintro (⟨ht, hpZ, _⟩ | ⟨j, _, ht, hpD⟩)
        · exact ⟨ht, hpZ⟩
        · exact ⟨ht, hBallSubZ j hpD⟩
    rw [hZ_union]
    exact (hGlue J_max Finset.Subset.rfl).2

  have hHT_zero : ∀ p ∈ Z, H_T (0, p) = ψ p := by
    intro p hpZ
    by_cases hex : ∃ j ∈ J_max, p ∈ D j
    · rcases hex with ⟨j, hj, hpD⟩
      rw [hHT_on_D j hj (0, p) ⟨⟨le_refl 0, zero_le_one⟩, hpD⟩]
      dsimp only [H_ball]
      rw [sub_zero, one_mul, zero_mul, add_zero,
        (hu_til j).2 (h_ball_inv j p) (hh_ball_inv_maps j hpD), hh_ball_right j p hpD]
    · dsimp [H_T]
      exact dite_cond_eq_false (eq_false hex)

  have hHT_one_miss : ∀ p ∈ Z, H_T (1, p) ≠ QuotientAddGroup.mk c₁ := by
    intro p hpZ
    by_cases hex : ∃ j ∈ J_max, p ∈ D j
    · rcases hex with ⟨j, hj, hpD⟩
      rw [hHT_on_D j hj (1, p) ⟨⟨zero_le_one, le_refl 1⟩, hpD⟩]
      dsimp only [H_ball]
      rw [sub_self, zero_mul, one_mul, zero_add]
      exact hc_til_miss j
    · have hHT_eq : H_T (1, p) = ψ p := by
        dsimp [H_T]; exact dite_cond_eq_false (eq_false hex)
      rw [hHT_eq]
      intro hψ_eq
      rcases hpZ with ⟨z, hzZ2, rfl⟩
      rw [hψ_eval z hzZ2] at hψ_eq
      rcases hzZ2 with ⟨w, hwM2, rfl⟩ | hzUr2
      · rw [hψZ2_M2 w hwM2] at hψ_eq
        obtain ⟨j₀, x, hxS1, rfl⟩ := he_sph_cov w hwM2 hψ_eq
        have hp_in_V0 : Φ₁₁' (ι₂_ext (e_sph j₀ x)) ∈ V j₀ :=
          (hCap j₀).2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨x, hS1_sub_O54 hxS1, rfl⟩
        obtain ⟨j_star, hj_star, hD_sub⟩ := hJmax_absorb j₀
        exact hex ⟨j_star, hj_star, hD_sub (Set.image_mono (hU_sub_E j₀) hp_in_V0)⟩
      · rw [hψZ2_Ur2 z hzUr2] at hψ_eq
        have hc1_abs : |c₁| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hc1_zero := hMkZeroOfAbsLt1 c₁ hc1_abs hψ_eq.symm
        linarith

  
  
  
  let I_miss : Set ℝ := Set.Ioo (c₁ - 1) c₁
  let U_miss : Set (AddCircle (1 : ℝ)) := {q | q ≠ QuotientAddGroup.mk c₁}

  have hInj_Imiss : Set.InjOn (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) I_miss := by
    intro x hx y hy hEq
    have hsub0 : (QuotientAddGroup.mk (x - y) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, hEq, sub_self]
    have habs : |x - y| < 1 := abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    linarith [hMkZeroOfAbsLt1 (x - y) habs hsub0]

  have hMaps_Imiss : ∀ x ∈ I_miss, (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) ∈ U_miss := by
    intro x hx hEq
    have hsub0 : (QuotientAddGroup.mk (x - c₁) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, hEq, sub_self]
    have habs : |x - c₁| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hz := hMkZeroOfAbsLt1 (x - c₁) habs hsub0
    linarith [hx.2]

  let e_miss_fn : ↥I_miss → ↥U_miss := fun x => ⟨QuotientAddGroup.mk x.1, hMaps_Imiss x.1 x.2⟩
  have hBij_emiss : Function.Bijective e_miss_fn := by
    refine ⟨fun x y h => Subtype.ext (hInj_Imiss x.2 y.2 (Subtype.ext_iff.mp h)), ?_⟩
    rintro ⟨q, hq⟩
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
    let m : ℤ := Int.floor (c₁ - r)
    let x : ℝ := r + (m : ℝ)
    have hmk_x : (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = QuotientAddGroup.mk r := by
      dsimp only [x]
      rw [QuotientAddGroup.mk_add, hMkIntZero m, add_zero]
    have hx_lo : c₁ - 1 < x := by
      dsimp [x, m]
      linarith [Int.lt_floor_add_one (c₁ - r)]
    have hx_le : x ≤ c₁ := by
      dsimp [x, m]
      linarith [Int.floor_le (c₁ - r)]
    have hx_ne : x ≠ c₁ := by
      intro hEq
      apply hq
      rw [← hmk_x, hEq]
    exact ⟨⟨x, hx_lo, lt_of_le_of_ne hx_le hx_ne⟩, Subtype.ext hmk_x⟩

  let e_miss : ↥I_miss ≃ ↥U_miss := Equiv.ofBijective e_miss_fn hBij_emiss
  have hCont_emiss_symm : Continuous ⇑e_miss.symm := by
    rw [continuous_def]
    intro W hW
    have hV1 : IsOpen ((Subtype.val : ↥I_miss → ℝ) '' W) :=
      isOpen_Ioo.isOpenMap_subtype_val W hW
    have hV2 : IsOpen ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ''
        ((Subtype.val : ↥I_miss → ℝ) '' W)) :=
      QuotientAddGroup.isOpenMap_coe _ hV1
    have hPreEq : ⇑e_miss.symm ⁻¹' W =
        (Subtype.val : ↥U_miss → AddCircle (1 : ℝ)) ⁻¹'
          ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ''
            ((Subtype.val : ↥I_miss → ℝ) '' W)) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hqW
        refine ⟨(e_miss.symm q).1, ⟨e_miss.symm q, hqW, rfl⟩, ?_⟩
        exact congrArg Subtype.val (e_miss.apply_symm_apply q)
      · rintro ⟨_, ⟨x, hxW, rfl⟩, hmk_eq⟩
        have hex : e_miss x = q := Subtype.ext hmk_eq
        rw [← hex, e_miss.symm_apply_apply]
        exact hxW
    rw [hPreEq]
    exact hV2.preimage continuous_subtype_val

  let s_miss : AddCircle (1 : ℝ) → ℝ :=
    fun q => if hq : q ∈ U_miss then (e_miss.symm ⟨q, hq⟩).1 else 0
  have hCont_smiss : ContinuousOn s_miss U_miss := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : U_miss.domRestrict s_miss = fun q : ↥U_miss => (e_miss.symm q).1 := by
      funext ⟨q, hq⟩
      change (if hq' : q ∈ U_miss then (e_miss.symm ⟨q, hq'⟩).1 else 0) = (e_miss.symm ⟨q, hq⟩).1
      exact dite_cond_eq_true (eq_true hq)
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_emiss_symm
  have hRight_smiss : ∀ q ∈ U_miss, (QuotientAddGroup.mk (s_miss q) : AddCircle (1 : ℝ)) = q := by
    intro q hq
    dsimp [s_miss]
    rw [dite_cond_eq_true (eq_true hq)]
    exact congrArg Subtype.val (e_miss.apply_symm_apply ⟨q, hq⟩)

  obtain ⟨G_ext, hCont_G, hG0, hG1⟩ := hG_ext

  have hCont_Φι2 : ContinuousOn (fun w : Fin M₂_ext.n → ℝ => Φ₁₁' (ι₂_ext w)) M₂_ext.carrier :=
    hCont_Φ11.comp hCont_ι2.continuousOn
      (fun w hw => hZ2_sub_W11 (Or.inl ⟨w, hw, rfl⟩))
  have hMaps_Φι2 : Set.MapsTo (fun w : Fin M₂_ext.n → ℝ => Φ₁₁' (ι₂_ext w)) M₂_ext.carrier Z :=
    fun w hw => ⟨ι₂_ext w, Or.inl ⟨w, hw, rfl⟩, rfl⟩

  let H_cap : ℝ × (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ) :=
    fun tw => H_T (tw.1, Φ₁₁' (ι₂_ext tw.2))
  have hCont_Hcap : ContinuousOn H_cap (Set.Icc (0 : ℝ) 1 ×ˢ M₂_ext.carrier) :=
    hCont_HT.comp
      (continuous_fst.continuousOn.prodMk
        (hCont_Φι2.comp continuous_snd.continuousOn (fun _ htw => htw.2)))
      (fun _ htw => ⟨htw.1, hMaps_Φι2 htw.2⟩)
  have hHcap_0 : ∀ w ∈ M₂_ext.carrier, H_cap (0, w) = ψ_ext w := by
    intro w hw
    dsimp [H_cap]
    rw [hHT_zero (Φ₁₁' (ι₂_ext w)) (hMaps_Φι2 hw),
      hψ_eval (ι₂_ext w) (Or.inl ⟨w, hw, rfl⟩), hψZ2_M2 w hw]
  have hHcap_1 : ∀ w ∈ M₂_ext.carrier, H_cap (1, w) ∈ U_miss :=
    fun w hw => hHT_one_miss (Φ₁₁' (ι₂_ext w)) (hMaps_Φι2 hw)

  let j₂₁ : (Fin M₂_ext.n → ℝ) → (Fin M₁_ext.n → ℝ) := fun w => j₁_inv (ι₂_ext w)
  have hMaps_ι2_A1 : Set.MapsTo ι₂_ext M₂_ext.carrier A₁ :=
    fun w hw => hM2_sub_M1 ⟨w, hw, rfl⟩
  have hCont_j21 : ContinuousOn j₂₁ M₂_ext.carrier :=
    hCont_j1inv.comp hCont_ι2.continuousOn hMaps_ι2_A1
  have hMaps_j21 : Set.MapsTo j₂₁ M₂_ext.carrier M₁_ext.carrier :=
    hMaps_j1inv.comp hMaps_ι2_A1
  have hEq_j21 : ∀ w ∈ M₂_ext.carrier, ι₁_ext (j₂₁ w) = ι₂_ext w :=
    fun w hw => hRight_j1inv (ι₂_ext w) (hMaps_ι2_A1 hw)

  let H_rev : ℝ × (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ) :=
    fun sw =>
      if sw.1 ≤ 1 / 3 then H_cap (1 - 3 * sw.1, sw.2)
      else if sw.1 ≤ 2 / 3 then G_ext (2 - 3 * sw.1, sw.2)
      else (H₁ (3 - 3 * sw.1, j₂₁ sw.2)).2.1

  have hClosed_M2 : IsClosed M₂_ext.carrier := hComp_M2.isClosed
  have hCont_Hrev : ContinuousOn H_rev (Set.Icc (0 : ℝ) 1 ×ˢ M₂_ext.carrier) := by
    let P₁_3 : Set (ℝ × (Fin M₂_ext.n → ℝ)) := Set.Icc (0 : ℝ) (1 / 3) ×ˢ M₂_ext.carrier
    let P₂_3 : Set (ℝ × (Fin M₂_ext.n → ℝ)) := Set.Icc (1 / 3 : ℝ) (2 / 3) ×ˢ M₂_ext.carrier
    let P₃_3 : Set (ℝ × (Fin M₂_ext.n → ℝ)) := Set.Icc (2 / 3 : ℝ) 1 ×ˢ M₂_ext.carrier
    have hCl1 : IsClosed P₁_3 := isClosed_Icc.prod hClosed_M2
    have hCl2 : IsClosed P₂_3 := isClosed_Icc.prod hClosed_M2
    have hCl3 : IsClosed P₃_3 := isClosed_Icc.prod hClosed_M2
    have hCont1 : ContinuousOn H_rev P₁_3 := by
      have hFn : ContinuousOn (fun sw : ℝ × (Fin M₂_ext.n → ℝ) => H_cap (1 - 3 * sw.1, sw.2))
          P₁_3 :=
        hCont_Hcap.comp
          ((continuousOn_const.sub (continuousOn_const.mul continuous_fst.continuousOn)).prodMk
            continuous_snd.continuousOn)
          (fun _ hsw => ⟨⟨by linarith [hsw.1.2], by linarith [hsw.1.1]⟩, hsw.2⟩)
      exact hFn.congr (fun sw hsw => if_pos hsw.1.2)
    have hCont2 : ContinuousOn H_rev P₂_3 := by
      have hFn : ContinuousOn (fun sw : ℝ × (Fin M₂_ext.n → ℝ) => G_ext (2 - 3 * sw.1, sw.2))
          P₂_3 :=
        hCont_G.comp
          ((continuousOn_const.sub (continuousOn_const.mul continuous_fst.continuousOn)).prodMk
            continuous_snd.continuousOn)
          (fun _ hsw => ⟨⟨by linarith [hsw.1.2], by linarith [hsw.1.1]⟩, hsw.2⟩)
      refine hFn.congr ?_
      rintro ⟨s, w⟩ ⟨⟨hs_lo, hs_hi⟩, hw⟩
      dsimp [H_rev]
      split_ifs with hle1
      · have hs_eq : s = 1 / 3 := le_antisymm hle1 hs_lo
        subst hs_eq
        have ha : (1 : ℝ) - 3 * (1 / 3 : ℝ) = 0 := by norm_num
        have hb : (2 : ℝ) - 3 * (1 / 3 : ℝ) = 1 := by norm_num
        rw [ha, hb, hHcap_0 w hw, hG1 w hw]
      · rfl
    have hCont3 : ContinuousOn H_rev P₃_3 := by
      have hFn : ContinuousOn
          (fun sw : ℝ × (Fin M₂_ext.n → ℝ) => (H₁ (3 - 3 * sw.1, j₂₁ sw.2)).2.1) P₃_3 :=
        continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn
          (hCont_H1.comp
            ((continuousOn_const.sub (continuousOn_const.mul continuous_fst.continuousOn)).prodMk
              (hCont_j21.comp continuous_snd.continuousOn (fun _ hsw => hsw.2)))
            (fun _ hsw => ⟨⟨by linarith [hsw.1.2], by linarith [hsw.1.1]⟩, hMaps_j21 hsw.2⟩)))
      refine hFn.congr ?_
      rintro ⟨s, w⟩ ⟨⟨hs_lo, _⟩, hw⟩
      dsimp [H_rev]
      rw [if_neg (by linarith : ¬ (s ≤ 1 / 3))]
      split_ifs with hle2
      · have hs_eq : s = 2 / 3 := le_antisymm hle2 hs_lo
        subst hs_eq
        have ha : (2 : ℝ) - 3 * (2 / 3 : ℝ) = 0 := by norm_num
        have hb : (3 : ℝ) - 3 * (2 / 3 : ℝ) = 1 := by norm_num
        rw [ha, hb, hG0 w hw (j₂₁ w) (hMaps_j21 hw) (hEq_j21 w hw).symm,
          (hH1_ends (j₂₁ w) (hMaps_j21 hw)).2]
      · rfl
    have hEqDom : Set.Icc (0 : ℝ) 1 ×ˢ M₂_ext.carrier = (P₁_3 ∪ P₂_3) ∪ P₃_3 := by
      ext ⟨s, w⟩
      simp only [P₁_3, P₂_3, P₃_3, Set.mem_prod, Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, hw⟩
        by_cases h1 : s ≤ 1 / 3
        · exact Or.inl (Or.inl ⟨⟨hs0, h1⟩, hw⟩)
        · by_cases h2 : s ≤ 2 / 3
          · exact Or.inl (Or.inr ⟨⟨by linarith, h2⟩, hw⟩)
          · exact Or.inr ⟨⟨by linarith, hs1⟩, hw⟩
      · rintro ((⟨⟨h0, h1⟩, hw⟩ | ⟨⟨h1, h2⟩, hw⟩) | ⟨⟨h2, h3⟩, hw⟩)
        · exact ⟨⟨h0, by linarith⟩, hw⟩
        · exact ⟨⟨by linarith, by linarith⟩, hw⟩
        · exact ⟨⟨by linarith, h3⟩, hw⟩
    rw [hEqDom]
    exact ContinuousOn.union_of_isClosed
      (ContinuousOn.union_of_isClosed hCont1 hCont2 hCl1 hCl2) hCont3 (hCl1.union hCl2) hCl3

  let rev_arg : ↑unitInterval × ↥M₂_ext.carrier → ℝ × (Fin M₂_ext.n → ℝ) :=
    fun sw => (sw.1.1, sw.2.1)
  have hCont_revarg : Continuous rev_arg :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hMaps_revarg : ∀ sw : ↑unitInterval × ↥M₂_ext.carrier,
      rev_arg sw ∈ Set.Icc (0 : ℝ) 1 ×ˢ M₂_ext.carrier :=
    fun sw => ⟨sw.1.2, sw.2.2⟩
  let H_map : C(↑unitInterval × ↥M₂_ext.carrier, AddCircle (1 : ℝ)) :=
    ⟨fun sw => H_rev (rev_arg sw),
     (continuousOn_iff_continuous_domRestrict.mp hCont_Hrev).comp
       (hCont_revarg.codRestrict hMaps_revarg)⟩

  have hCont_Hcap1 : Continuous (fun w : ↥M₂_ext.carrier => H_cap (1, w.1)) := by
    let arg_1 : ↥M₂_ext.carrier → ℝ × (Fin M₂_ext.n → ℝ) := fun w => (1, w.1)
    have hCont_a1 : Continuous arg_1 := continuous_const.prodMk continuous_subtype_val
    have hMaps_a1 : ∀ w : ↥M₂_ext.carrier, arg_1 w ∈ Set.Icc (0 : ℝ) 1 ×ˢ M₂_ext.carrier :=
      fun w => ⟨⟨zero_le_one, le_refl 1⟩, w.2⟩
    exact (continuousOn_iff_continuous_domRestrict.mp hCont_Hcap).comp
      (hCont_a1.codRestrict hMaps_a1)
  let f₀_map : C(↥M₂_ext.carrier, ℝ) :=
    ⟨fun w => s_miss (H_cap (1, w.1)),
     (continuousOn_iff_continuous_domRestrict.mp hCont_smiss).comp
       (hCont_Hcap1.codRestrict (fun w => hHcap_1 w.1 w.2))⟩
  have hHmap_0 : ∀ w : ↥M₂_ext.carrier, H_map (0, w) = QuotientAddGroup.mk (f₀_map w) := by
    intro w
    change H_rev (0, w.1) = QuotientAddGroup.mk (s_miss (H_cap (1, w.1)))
    dsimp only [H_rev]
    rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    have h0 : (1 : ℝ) - 3 * 0 = 1 := by norm_num
    rw [h0, hRight_smiss (H_cap (1, w.1)) (hHcap_1 w.1 w.2)]

  let H_til := hp_cov.liftHomotopy H_map f₀_map hHmap_0
  have hHtil_1 : ∀ w : ↥M₂_ext.carrier,
      (QuotientAddGroup.mk (H_til (1, w)) : AddCircle (1 : ℝ)) = (H₁ (0, j₂₁ w.1)).2.1 := by
    intro w
    have hL := congrFun (hp_cov.liftHomotopy_lifts H_map f₀_map hHmap_0) (1, w)
    change (QuotientAddGroup.mk (H_til (1, w)) : AddCircle (1 : ℝ)) = H_rev (1, w.1) at hL
    dsimp only [H_rev] at hL
    rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 3)),
      if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 2 / 3))] at hL
    have h1 : (3 : ℝ) - 3 * 1 = 0 := by norm_num
    rwa [h1] at hL

  let Φ_hat₂ : (Fin M₂_ext.n → ℝ) → ℝ × ℝ × AddCircle (1 : ℝ) :=
    fun w =>
      if hw : w ∈ M₂_ext.carrier then
        ((H₁ (0, j₂₁ w)).1, H_til (1, ⟨w, hw⟩), (H₁ (0, j₂₁ w)).2.2)
      else (0, 0, 0)

  have hCont_Φhat2 : ContinuousOn Φ_hat₂ M₂_ext.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : M₂_ext.carrier.domRestrict Φ_hat₂ =
        fun w : ↥M₂_ext.carrier =>
          ((H₁ (0, j₂₁ w.1)).1, H_til (1, w), (H₁ (0, j₂₁ w.1)).2.2) := by
      funext ⟨w, hw⟩
      change (if hw' : w ∈ M₂_ext.carrier then
          ((H₁ (0, j₂₁ w)).1, H_til (1, ⟨w, hw'⟩), (H₁ (0, j₂₁ w)).2.2)
        else (0, 0, 0)) = _
      exact dite_cond_eq_true (eq_true hw)
    rw [hEqDom]
    have hCont_H1_0 : Continuous (fun w : ↥M₂_ext.carrier => H₁ (0, j₂₁ w.1)) := by
      let arg_0 : ↥M₂_ext.carrier → ℝ × (Fin M₁_ext.n → ℝ) := fun w => (0, j₂₁ w.1)
      have hCont_a0 : Continuous arg_0 :=
        continuous_const.prodMk (continuousOn_iff_continuous_domRestrict.mp hCont_j21)
      have hMaps_a0 : ∀ w : ↥M₂_ext.carrier, arg_0 w ∈ Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier :=
        fun w => ⟨⟨le_refl 0, zero_le_one⟩, hMaps_j21 w.2⟩
      exact (continuousOn_iff_continuous_domRestrict.mp hCont_H1).comp
        (hCont_a0.codRestrict hMaps_a0)
    exact (continuous_fst.comp hCont_H1_0).prodMk
      ((H_til.continuous.comp (continuous_const.prodMk continuous_id)).prodMk
        (continuous_snd.comp (continuous_snd.comp hCont_H1_0)))

  refine ⟨Φ_hat₂, hCont_Φhat2, ?_⟩
  intro w hw
  dsimp [Φ_hat₂]
  rw [dite_cond_eq_true (eq_true hw), hHtil_1 ⟨w, hw⟩]
  have hPair : ((H₁ (0, j₂₁ w)).2.1, (H₁ (0, j₂₁ w)).2.2) = (H₁ (0, j₂₁ w)).2 := rfl
  rw [hPair, (hH1_ends (j₂₁ w) (hMaps_j21 hw)).1, hEq_j21 w hw]


theorem cut2_annulus_collar_outermost_disk_sweep : fc1sOutermostDiskProp →
    ∀ (W₁₁ M₁_ext M₂_ext : ZHCombMan3)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₂ : Set (Fin W₁₁.n → ℝ))
      (T_mer : Set (Fin M₂_ext.n → ℝ))
      (g₂_skel : (Fin W₁₁.n → ℝ) → Torus3)
      (g₂_skel_inv : Torus3 → (Fin W₁₁.n → ℝ)),
      let N_A2 := g₂_skel_inv '' (torus3Proj ''
        {x : R3 | x ∈ closedCube3 (1 / 2) ∧ |x 0| ≤ 1 / 8 ∧ 1 / 8 ≤ |x 1|})
      Set.InjOn ι₂_ext M₂_ext.carrier →
      IsCompact X₂ →
      X₂ ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer →
      (ι₁_ext '' M₁_ext.carrier) = (ι₂_ext '' M₂_ext.carrier) ∪ N_A2 →
      ContinuousOn g₂_skel X₂ →
      ContinuousOn g₂_skel_inv wtCutP12 →
      Set.MapsTo g₂_skel X₂ wtCutP12 →
      Set.MapsTo g₂_skel_inv wtCutP12 X₂ →
      (∀ w ∈ X₂, g₂_skel_inv (g₂_skel w) = w) →
      (∀ q ∈ wtCutP12, g₂_skel (g₂_skel_inv q) = q) →
      g₂_skel '' (ι₂_ext '' T_mer) = wtCutTmerModel →
      (∀ γ : ℝ → (Fin W₁₁.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) N_A2 →
        IsZHNullhomotopicLoopIn (ι₁_ext '' M₁_ext.carrier) γ →
        IsZHNullhomotopicLoopIn N_A2 γ) →
      ∀ γ : ℝ → (Fin M₂_ext.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₂_ext.carrier →
        IsZHNullhomotopicLoopIn (ι₁_ext '' M₁_ext.carrier) (ι₂_ext ∘ γ) →
        IsZHNullhomotopicLoopIn M₂_ext.carrier γ :=
by
  intro hOutermost W₁₁ M₁_ext M₂_ext ι₁_ext ι₂_ext X₂ T_mer g₂_skel g₂_skel_inv
    N_A2 hInj_ι2 _hComp_X2 hInter_X2_M2 hM1_eq hCont_g2 hCont_g2inv _hMaps_g2 hMaps_g2inv
    hLeft_g2 hRight_g2 hImg_Tmer hIncomp_NA2 γ _hCont_γ hLoop_γ hMaps_γ hNull_M1
  classical

  
  
  
  have hComp_M2 : IsCompact M₂_ext.carrier := by
    have hComp_simp : ∀ s : Finset (Fin M₂_ext.n), IsCompact (zhSimplexCarrier M₂_ext.n s) := by
      intro s
      have hBox : IsCompact (Set.univ.pi fun _ : Fin M₂_ext.n => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosed_s : IsClosed (zhSimplexCarrier M₂_ext.n s) := by
        have hEq_s : zhSimplexCarrier M₂_ext.n s =
            (⋂ i : Fin M₂_ext.n, {w : Fin M₂_ext.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin M₂_ext.n → ℝ | (∑ i : Fin M₂_ext.n, w i) = 1} ∩
            (⋂ i : Fin M₂_ext.n, {w : Fin M₂_ext.n → ℝ | i ∉ s → w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
          tauto
        rw [hEq_s]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have hEq_i : {w : Fin M₂_ext.n → ℝ | i ∉ s → w i = 0} = Set.univ := by
            ext w; simp [hi]
          rw [hEq_i]; exact isClosed_univ
        · have hEq_i : {w : Fin M₂_ext.n → ℝ | i ∉ s → w i = 0} =
              {w : Fin M₂_ext.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hEq_i]; exact isClosed_eq (continuous_apply i) continuous_const
      refine hBox.of_isClosed_subset hClosed_s ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin M₂_ext.n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1
    have hEq_carr : M₂_ext.carrier =
        ⋃ t ∈ M₂_ext.tets.toFinset, zhSimplexCarrier M₂_ext.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq_carr]
    exact M₂_ext.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  let A : Set (Fin W₁₁.n → ℝ) := ι₂_ext '' M₂_ext.carrier
  have hCont_ι2 : Continuous ι₂_ext := LinearMap.continuous_of_finiteDimensional ι₂_ext
  have hComp_A : IsCompact A := hComp_M2.image hCont_ι2
  have hClosed_A : IsClosed A := hComp_A.isClosed

  haveI : CompactSpace ↥M₂_ext.carrier := isCompact_iff_compactSpace.mp hComp_M2
  let e₂ : ↥M₂_ext.carrier ≃ ↥A :=
    Equiv.ofBijective
      (fun w => ⟨ι₂_ext w.1, ⟨w.1, w.2, rfl⟩⟩)
      ⟨fun w₁ w₂ h => Subtype.ext (hInj_ι2 w₁.2 w₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, w, hw, hzw⟩ => ⟨⟨w, hw⟩, Subtype.ext hzw⟩⟩
  have hCont_e2 : Continuous ⇑e₂ :=
    (hCont_ι2.comp continuous_subtype_val).subtype_mk (fun w => ⟨w.1, w.2, rfl⟩)
  have hCont_e2_symm : Continuous ⇑e₂.symm :=
    hCont_e2.continuous_symm_of_equiv_compact_to_t2
  let ι₂_inv : (Fin W₁₁.n → ℝ) → (Fin M₂_ext.n → ℝ) := fun z =>
    if hz : z ∈ A then (e₂.symm ⟨z, hz⟩).1 else 0
  have hCont_ι2inv : ContinuousOn ι₂_inv A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : A.domRestrict ι₂_inv = fun z : ↥A => (e₂.symm z).1 := by
      funext ⟨z, hz⟩
      change (if hz' : z ∈ A then (e₂.symm ⟨z, hz'⟩).1 else 0) = (e₂.symm ⟨z, hz⟩).1
      exact dif_pos hz
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_e2_symm
  have hMaps_ι2inv : Set.MapsTo ι₂_inv A M₂_ext.carrier := by
    intro z hz
    dsimp [ι₂_inv]
    rw [dif_pos hz]
    exact (e₂.symm ⟨z, hz⟩).2
  have hLeft_ι2inv : ∀ x ∈ M₂_ext.carrier, ι₂_inv (ι₂_ext x) = x := by
    intro x hx
    have hxA : ι₂_ext x ∈ A := ⟨x, hx, rfl⟩
    dsimp [ι₂_inv]
    rw [dif_pos hxA]
    exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, hx⟩)

  
  
  
  let B_A2 : Set R3 := {x : R3 | x ∈ closedCube3 (1 / 2) ∧ |x 0| ≤ 1 / 8 ∧ 1 / 8 ≤ |x 1|}
  let P_A2 : Set Torus3 := torus3Proj '' B_A2
  have hNA2_def : N_A2 = g₂_skel_inv '' P_A2 := rfl

  have hPA2_sub_P12 : P_A2 ⊆ wtCutP12 := by
    rintro _ ⟨x, ⟨hxCube, _, hx1⟩, rfl⟩
    exact ⟨x, ⟨hxCube, le_trans hx1 (le_max_right _ _)⟩, rfl⟩

  have hNA2_sub_X2 : N_A2 ⊆ X₂ := by
    rintro _ ⟨q, hq, rfl⟩
    exact hMaps_g2inv (hPA2_sub_P12 hq)

  have hMaps_g2_NA2 : Set.MapsTo g₂_skel N_A2 P_A2 := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hRight_g2 q (hPA2_sub_P12 hq)]
    exact hq

  have hMod1 : ∀ a b : ℝ,
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b ↔
        ∃ k : ℤ, (k : ℝ) = b - a := by
    intro a b
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, mul_one] at hk
      linarith
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [zsmul_eq_mul, mul_one]
      linarith

  have hLiftHalf : ∀ q₂ : AddCircle (1 : ℝ),
      ∃ x₂ : ℝ, |x₂| ≤ 1 / 2 ∧ (QuotientAddGroup.mk x₂ : AddCircle (1 : ℝ)) = q₂ := by
    intro q₂
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    let m : ℤ := Int.floor (z + 1 / 2)
    refine ⟨z - (m : ℝ), ?_, ?_⟩
    · rw [abs_le]
      have h1 : (m : ℝ) ≤ z + 1 / 2 := Int.floor_le (z + 1 / 2)
      have h2 : z + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (z + 1 / 2)
      exact ⟨by linarith, by linarith⟩
    · rw [hMod1]
      exact ⟨m, by ring⟩

  have hMkR3 : ∀ a b c : ℝ,
      (BraidClosure.mkR3 a b c) 0 = a ∧
      (BraidClosure.mkR3 a b c) 1 = b ∧
      (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c
    simp [BraidClosure.mkR3]

  let CollarFiber : Set (ℝ × AddCircle (1 : ℝ)) :=
    Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ×ˢ Set.univ
  let CollarDom : Set (ℝ × ℝ × AddCircle (1 : ℝ)) :=
    Set.Icc (1 / 8 : ℝ) (7 / 8) ×ˢ CollarFiber

  let α_col : ℝ × ℝ × AddCircle (1 : ℝ) → Torus3 := fun uf =>
    (QuotientAddGroup.mk uf.2.1, QuotientAddGroup.mk uf.1, uf.2.2)

  have hCont_quot : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    continuous_quot_mk

  have hCont_α : Continuous α_col :=
    (hCont_quot.comp (continuous_fst.comp continuous_snd)).prodMk
      ((hCont_quot.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))

  have hInj_α : Set.InjOn α_col CollarDom := by
    rintro ⟨u₁, u₀, q₂⟩ ⟨hu₁, hu₀, _⟩ ⟨v₁, v₀, q₂'⟩ ⟨hv₁, hv₀, _⟩ hEq
    dsimp [α_col] at hEq
    have h0 : (QuotientAddGroup.mk u₀ : AddCircle (1 : ℝ)) = QuotientAddGroup.mk v₀ :=
      congrArg Prod.fst hEq
    have h1 : (QuotientAddGroup.mk u₁ : AddCircle (1 : ℝ)) = QuotientAddGroup.mk v₁ :=
      congrArg (Prod.fst ∘ Prod.snd) hEq
    have h2 : q₂ = q₂' := congrArg (Prod.snd ∘ Prod.snd) hEq
    obtain ⟨k₀, hk₀⟩ := (hMod1 u₀ v₀).mp h0
    obtain ⟨k₁, hk₁⟩ := (hMod1 u₁ v₁).mp h1
    have hk₀_lo : ((-1 : ℤ) : ℝ) < (k₀ : ℝ) := by push_cast; linarith [hu₀.1, hu₀.2, hv₀.1, hv₀.2]
    have hk₀_hi : (k₀ : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hu₀.1, hu₀.2, hv₀.1, hv₀.2]
    have hk₀_zero : k₀ = 0 := by
      have hlo : -1 < k₀ := Int.cast_lt.mp hk₀_lo
      have hhi : k₀ < 1 := Int.cast_lt.mp hk₀_hi
      omega
    have hk₁_lo : ((-1 : ℤ) : ℝ) < (k₁ : ℝ) := by push_cast; linarith [hu₁.1, hu₁.2, hv₁.1, hv₁.2]
    have hk₁_hi : (k₁ : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hu₁.1, hu₁.2, hv₁.1, hv₁.2]
    have hk₁_zero : k₁ = 0 := by
      have hlo : -1 < k₁ := Int.cast_lt.mp hk₁_lo
      have hhi : k₁ < 1 := Int.cast_lt.mp hk₁_hi
      omega
    have hu₀_eq : u₀ = v₀ := by rw [hk₀_zero] at hk₀; push_cast at hk₀; linarith
    have hu₁_eq : u₁ = v₁ := by rw [hk₁_zero] at hk₁; push_cast at hk₁; linarith
    rw [hu₁_eq, hu₀_eq, h2]

  have hLift_α : ∀ uf ∈ CollarDom,
      ∃ x ∈ B_A2,
        x 0 = uf.2.1 ∧
        x 1 = (if uf.1 ≤ 1 / 2 then uf.1 else uf.1 - 1) ∧
        torus3Proj x = α_col uf := by
    rintro ⟨u₁, u₀, q₂⟩ ⟨⟨hu₁_lo, hu₁_hi⟩, ⟨hu₀_lo, hu₀_hi⟩, _⟩
    obtain ⟨x₂, hx₂_abs, hx₂_mk⟩ := hLiftHalf q₂
    let x₁ : ℝ := if u₁ ≤ 1 / 2 then u₁ else u₁ - 1
    let x : R3 := BraidClosure.mkR3 u₀ x₁ x₂
    obtain ⟨hx0, hx1, hx2⟩ := hMkR3 u₀ x₁ x₂
    have hu₀_abs : |u₀| ≤ 1 / 8 := abs_le.mpr ⟨hu₀_lo, hu₀_hi⟩
    have hx₁_bounds : 1 / 8 ≤ |x₁| ∧ |x₁| ≤ 1 / 2 ∧
        (QuotientAddGroup.mk x₁ : AddCircle (1 : ℝ)) = QuotientAddGroup.mk u₁ := by
      dsimp [x₁]
      split_ifs with hle
      · refine ⟨?_, ?_, rfl⟩
        · rw [abs_of_nonneg (by linarith)]; exact hu₁_lo
        · rw [abs_of_nonneg (by linarith)]; exact hle
      · have hneg : u₁ - 1 ≤ 0 := by linarith
        refine ⟨?_, ?_, ?_⟩
        · rw [abs_of_nonpos hneg]; linarith
        · rw [abs_of_nonpos hneg]; linarith
        · rw [hMod1]; exact ⟨1, by push_cast; ring⟩
    refine ⟨x, ⟨?_, ?_, ?_⟩, hx0, hx1, ?_⟩
    · intro i
      fin_cases i
      · change |x 0| ≤ 1 / 2; rw [hx0]; linarith
      · change |x 1| ≤ 1 / 2; rw [hx1]; exact hx₁_bounds.2.1
      · change |x 2| ≤ 1 / 2; rw [hx2]; exact hx₂_abs
    · rw [hx0]; exact hu₀_abs
    · rw [hx1]; exact hx₁_bounds.1
    · dsimp [torus3Proj, α_col]
      rw [hx0, hx1, hx2, hx₁_bounds.2.2, hx₂_mk]

  have hImg_α : α_col '' CollarDom = P_A2 := by
    ext q
    constructor
    · rintro ⟨uf, huf, rfl⟩
      obtain ⟨x, hx, _, _, hproj⟩ := hLift_α uf huf
      exact ⟨x, hx, hproj⟩
    · rintro ⟨x, ⟨hxCube, hx0_abs, hx1_abs⟩, rfl⟩
      let u₁ : ℝ := if 0 ≤ x 1 then x 1 else x 1 + 1
      let uf : ℝ × ℝ × AddCircle (1 : ℝ) := (u₁, x 0, QuotientAddGroup.mk (x 2))
      have hx1_cube : |x 1| ≤ 1 / 2 := hxCube 1
      have hu₁_props : u₁ ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) ∧
          (QuotientAddGroup.mk u₁ : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (x 1) := by
        dsimp [u₁]
        split_ifs with h0
        · rw [abs_of_nonneg h0] at hx1_abs hx1_cube
          exact ⟨⟨hx1_abs, by linarith⟩, rfl⟩
        · have hneg : x 1 < 0 := lt_of_not_ge h0
          rw [abs_of_neg hneg] at hx1_abs hx1_cube
          refine ⟨⟨by linarith, by linarith⟩, ?_⟩
          rw [hMod1]
          exact ⟨-1, by push_cast; ring⟩
      refine ⟨uf, ⟨hu₁_props.1, abs_le.mp hx0_abs, Set.mem_univ _⟩, ?_⟩
      dsimp [α_col, uf, torus3Proj]
      rw [hu₁_props.2]

  have hComp_Fiber : IsCompact CollarFiber := isCompact_Icc.prod isCompact_univ
  have hComp_Dom : IsCompact CollarDom := isCompact_Icc.prod hComp_Fiber
  haveI : CompactSpace ↥CollarDom := isCompact_iff_compactSpace.mp hComp_Dom

  let e_α : ↥CollarDom ≃ ↥P_A2 :=
    Equiv.ofBijective
      (fun uf => ⟨α_col uf.1, hImg_α ▸ ⟨uf.1, uf.2, rfl⟩⟩)
      ⟨fun uf₁ uf₂ h => Subtype.ext (hInj_α uf₁.2 uf₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨q, hq⟩ => by
         rw [← hImg_α] at hq
         obtain ⟨uf, huf, rfl⟩ := hq
         exact ⟨⟨uf, huf⟩, rfl⟩⟩
  have hCont_eα : Continuous ⇑e_α :=
    (hCont_α.comp continuous_subtype_val).subtype_mk _
  have hCont_eα_symm : Continuous ⇑e_α.symm :=
    hCont_eα.continuous_symm_of_equiv_compact_to_t2
  let α_inv : Torus3 → ℝ × ℝ × AddCircle (1 : ℝ) := fun q =>
    if hq : q ∈ P_A2 then (e_α.symm ⟨q, hq⟩).1 else (1 / 8, 0, 0)
  have hCont_αinv : ContinuousOn α_inv P_A2 := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : P_A2.domRestrict α_inv = fun q : ↥P_A2 => (e_α.symm q).1 := by
      funext ⟨q, hq⟩
      change (if hq' : q ∈ P_A2 then (e_α.symm ⟨q, hq'⟩).1 else (1 / 8, 0, 0)) =
        (e_α.symm ⟨q, hq⟩).1
      exact dif_pos hq
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eα_symm
  have hMaps_αinv : Set.MapsTo α_inv P_A2 CollarDom := by
    intro q hq
    dsimp [α_inv]
    rw [dif_pos hq]
    exact (e_α.symm ⟨q, hq⟩).2
  have hLeft_α : ∀ uf ∈ CollarDom, α_inv (α_col uf) = uf := by
    intro uf huf
    have hq : α_col uf ∈ P_A2 := hImg_α ▸ ⟨uf, huf, rfl⟩
    dsimp [α_inv]
    rw [dif_pos hq]
    exact congrArg Subtype.val (e_α.symm_apply_apply ⟨uf, huf⟩)
  have hRight_α : ∀ q ∈ P_A2, α_col (α_inv q) = q := by
    intro q hq
    dsimp [α_inv]
    rw [dif_pos hq]
    exact Subtype.ext_iff.mp (e_α.apply_symm_apply ⟨q, hq⟩)

  let collarCoord : (Fin W₁₁.n → ℝ) → ℝ × ℝ × AddCircle (1 : ℝ) :=
    fun w => α_inv (g₂_skel w)
  let collarInv : ℝ × ℝ × AddCircle (1 : ℝ) → (Fin W₁₁.n → ℝ) :=
    fun uf => g₂_skel_inv (α_col uf)

  have hMaps_α_P12 : Set.MapsTo α_col CollarDom wtCutP12 := by
    intro uf huf
    exact hPA2_sub_P12 (hImg_α ▸ ⟨uf, huf, rfl⟩)
  have hCont_collarCoord : ContinuousOn collarCoord N_A2 :=
    hCont_αinv.comp (hCont_g2.mono hNA2_sub_X2) hMaps_g2_NA2
  have hMaps_collarCoord : Set.MapsTo collarCoord N_A2 CollarDom :=
    hMaps_αinv.comp hMaps_g2_NA2
  have hCont_collarInv : ContinuousOn collarInv CollarDom :=
    hCont_g2inv.comp hCont_α.continuousOn hMaps_α_P12
  have hMaps_collarInv : Set.MapsTo collarInv CollarDom N_A2 := by
    intro uf huf
    have hα_P : α_col uf ∈ P_A2 := by
      rw [← hImg_α]
      exact ⟨uf, huf, rfl⟩
    exact ⟨α_col uf, hα_P, rfl⟩
  have hLeft_collar : ∀ w ∈ N_A2, collarInv (collarCoord w) = w := by
    intro w hw
    dsimp [collarCoord, collarInv]
    rw [hRight_α (g₂_skel w) (hMaps_g2_NA2 hw)]
    exact hLeft_g2 w (hNA2_sub_X2 hw)
  have hRight_collar : ∀ uf ∈ CollarDom, collarCoord (collarInv uf) = uf := by
    intro uf huf
    dsimp [collarCoord, collarInv]
    rw [hRight_g2 (α_col uf) (hMaps_α_P12 huf)]
    exact hLeft_α uf huf

  have hEq_NA2_img : collarInv '' CollarDom = N_A2 := by
    ext w
    constructor
    · rintro ⟨uf, huf, rfl⟩; exact hMaps_collarInv huf
    · intro hw; exact ⟨collarCoord w, hMaps_collarCoord hw, hLeft_collar w hw⟩
  have hClosed_NA2 : IsClosed N_A2 := by
    rw [← hEq_NA2_img]
    exact (hComp_Dom.image_of_continuousOn hCont_collarInv).isClosed

  have hCubeAbsEq : ∀ x ∈ closedCube3 (1 / 2), ∀ y ∈ closedCube3 (1 / 2),
      torus3Proj x = torus3Proj y → ∀ i : Fin 3, |x i| = |y i| := by
    intro x hx y hy hProj i
    have h_i : (QuotientAddGroup.mk (x i) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (y i) := by
      fin_cases i
      · exact congrArg Prod.fst hProj
      · exact congrArg (Prod.fst ∘ Prod.snd) hProj
      · exact congrArg (Prod.snd ∘ Prod.snd) hProj
    obtain ⟨k, hk⟩ := (hMod1 (x i) (y i)).mp h_i
    obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp (hx i)
    obtain ⟨hy_lo, hy_hi⟩ := abs_le.mp (hy i)
    have hk_lo : ((-1 : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
    have hk_hi : (k : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
      have hlo : -1 ≤ k := Int.cast_le.mp hk_lo
      have hhi : k ≤ 1 := Int.cast_le.mp hk_hi
      omega
    rcases hk_cases with rfl | rfl | rfl
    · push_cast at hk
      have hxv : x i = 1 / 2 := by linarith
      have hyv : y i = -(1 / 2) := by linarith
      rw [hxv, hyv]; norm_num
    · push_cast at hk
      have hxy : y i = x i := by linarith
      rw [hxy]
    · push_cast at hk
      have hxv : x i = -(1 / 2) := by linarith
      have hyv : y i = 1 / 2 := by linarith
      rw [hxv, hyv]; norm_num

  have hOverlap_NA2_A : ∀ w ∈ N_A2 ∩ A,
      (collarCoord w).1 = 1 / 8 ∨ (collarCoord w).1 = 7 / 8 := by
    rintro w ⟨hwN, hwA⟩
    have hw_Tmer : w ∈ ι₂_ext '' T_mer := by
      rw [← hInter_X2_M2]
      exact ⟨hNA2_sub_X2 hwN, hwA⟩
    have hg_Tmer : g₂_skel w ∈ wtCutTmerModel := by
      rw [← hImg_Tmer]
      exact ⟨w, hw_Tmer, rfl⟩
    obtain ⟨y, ⟨hyCube, hyMax⟩, hyProj⟩ := hg_Tmer
    let uf := collarCoord w
    have huf : uf ∈ CollarDom := hMaps_collarCoord hwN
    obtain ⟨x, ⟨hxCube, hx0_le, hx1_ge⟩, _, hx1_eq, hxProj⟩ := hLift_α uf huf
    have hα_uf : α_col uf = g₂_skel w := hRight_α (g₂_skel w) (hMaps_g2_NA2 hwN)
    have hProj_xy : torus3Proj x = torus3Proj y := by rw [hxProj, hα_uf, ← hyProj]
    have hAbs0 : |x 0| = |y 0| := hCubeAbsEq x hxCube y hyCube hProj_xy 0
    have hAbs1 : |x 1| = |y 1| := hCubeAbsEq x hxCube y hyCube hProj_xy 1
    have hxMax : max (|x 0|) (|x 1|) = 1 / 8 := by rw [hAbs0, hAbs1, hyMax]
    have hx1_le : |x 1| ≤ 1 / 8 := by rw [← hxMax]; exact le_max_right _ _
    have hx1_abs_eq : |x 1| = 1 / 8 := le_antisymm hx1_le hx1_ge
    rw [hx1_eq] at hx1_abs_eq
    split_ifs at hx1_abs_eq with hle
    · left
      rw [abs_of_nonneg (by linarith [huf.1.1])] at hx1_abs_eq
      exact hx1_abs_eq
    · right
      rw [abs_of_nonpos (by linarith [huf.1.2])] at hx1_abs_eq
      linarith

  have hBdryLand_A : ∀ f ∈ CollarFiber,
      collarInv (1 / 8, f) ∈ A ∧ collarInv (7 / 8, f) ∈ A := by
    rintro ⟨u₀, q₂⟩ ⟨hu₀, _⟩
    have hu₀_abs : |u₀| ≤ 1 / 8 := abs_le.mpr hu₀
    obtain ⟨x₂, hx₂_abs, hx₂_mk⟩ := hLiftHalf q₂
    constructor
    · let x_p : R3 := BraidClosure.mkR3 u₀ (1 / 8) x₂
      obtain ⟨h0, h1, h2⟩ := hMkR3 u₀ (1 / 8) x₂
      have hx_p_model : torus3Proj x_p ∈ wtCutTmerModel := by
        refine ⟨x_p, ⟨?_, ?_⟩, rfl⟩
        · intro i
          fin_cases i
          · change |x_p 0| ≤ 1 / 2; rw [h0]; linarith
          · change |x_p 1| ≤ 1 / 2; rw [h1]; norm_num
          · change |x_p 2| ≤ 1 / 2; rw [h2]; exact hx₂_abs
        · rw [h0, h1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
          exact max_eq_right hu₀_abs
      have hα_eq : α_col (1 / 8, (u₀, q₂)) = torus3Proj x_p := by
        dsimp [α_col, torus3Proj]
        rw [h0, h1, h2, hx₂_mk]
      rw [← hImg_Tmer, ← hα_eq] at hx_p_model
      obtain ⟨w', hw'_Tmer, hw'_eq⟩ := hx_p_model
      rw [← hInter_X2_M2] at hw'_Tmer
      have hInv_eq : collarInv (1 / 8, (u₀, q₂)) = w' := by
        dsimp [collarInv]
        rw [← hw'_eq]
        exact hLeft_g2 w' hw'_Tmer.1
      rw [hInv_eq]
      exact hw'_Tmer.2
    · let x_m : R3 := BraidClosure.mkR3 u₀ (-(1 / 8)) x₂
      obtain ⟨h0, h1, h2⟩ := hMkR3 u₀ (-(1 / 8)) x₂
      have hx_m_model : torus3Proj x_m ∈ wtCutTmerModel := by
        refine ⟨x_m, ⟨?_, ?_⟩, rfl⟩
        · intro i
          fin_cases i
          · change |x_m 0| ≤ 1 / 2; rw [h0]; linarith
          · change |x_m 1| ≤ 1 / 2; rw [h1]; norm_num
          · change |x_m 2| ≤ 1 / 2; rw [h2]; exact hx₂_abs
        · have habs_m : |(-(1 / 8 : ℝ))| = 1 / 8 := by norm_num
          rw [h0, h1, habs_m]
          exact max_eq_right hu₀_abs
      have h78_mk : (QuotientAddGroup.mk (7 / 8 : ℝ) : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk (-(1 / 8 : ℝ)) := by
        rw [hMod1]
        exact ⟨-1, by push_cast; ring⟩
      have hα_eq : α_col (7 / 8, (u₀, q₂)) = torus3Proj x_m := by
        dsimp [α_col, torus3Proj]
        rw [h0, h1, h2, h78_mk, hx₂_mk]
      rw [← hImg_Tmer, ← hα_eq] at hx_m_model
      obtain ⟨w', hw'_Tmer, hw'_eq⟩ := hx_m_model
      rw [← hInter_X2_M2] at hw'_Tmer
      have hInv_eq : collarInv (7 / 8, (u₀, q₂)) = w' := by
        dsimp [collarInv]
        rw [← hw'_eq]
        exact hLeft_g2 w' hw'_Tmer.1
      rw [hInv_eq]
      exact hw'_Tmer.2

  
  
  
  let sqRim4 : ℝ → ℝ × ℝ := fun t => (-7 + 8 * t, -1)
  let sqRim3 : ℝ → ℝ × ℝ := fun t => if t ≤ 3 / 4 then (-1, 5 - 8 * t) else sqRim4 t
  let sqRim2 : ℝ → ℝ × ℝ := fun t => if t ≤ 1 / 2 then (3 - 8 * t, 1) else sqRim3 t
  let sqRim : ℝ → ℝ × ℝ := fun t => if t ≤ 1 / 4 then (1, -1 + 8 * t) else sqRim2 t

  have hCont_rim4 : Continuous sqRim4 :=
    (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const
  have hCont_rim3 : Continuous sqRim3 := by
    refine Continuous.if_le
      (continuous_const.prodMk (continuous_const.sub (continuous_const.mul continuous_id)))
      hCont_rim4 continuous_id continuous_const ?_
    intro t ht; subst ht; dsimp [sqRim4]; ext <;> norm_num
  have hCont_rim2 : Continuous sqRim2 := by
    refine Continuous.if_le
      ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const)
      hCont_rim3 continuous_id continuous_const ?_
    intro t ht; subst ht; dsimp [sqRim3]; rw [if_pos (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
    ext <;> norm_num
  have hCont_rim : Continuous sqRim := by
    refine Continuous.if_le
      (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)))
      hCont_rim2 continuous_id continuous_const ?_
    intro t ht; subst ht; dsimp [sqRim2]; rw [if_pos (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
    ext <;> norm_num

  have hRim_01 : sqRim 0 = sqRim 1 := by
    dsimp [sqRim, sqRim2, sqRim3, sqRim4]
    norm_num

  let Rim : Set (ℝ × ℝ) := {p ∈ closedSquare2 1 | max (|p.1|) (|p.2|) = 1}
  let I₂ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

  have hRim_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, max (|(sqRim t).1|) (|(sqRim t).2|) = 1 := by
    rintro t ⟨ht0, ht1⟩
    dsimp [sqRim, sqRim2, sqRim3, sqRim4]
    split_ifs with h14 h12 h34
    · have h_abs1 : |(1 : ℝ)| = 1 := by norm_num
      have h_abs2 : |-1 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h_abs1]; exact max_eq_left h_abs2
    · have h_abs1 : |3 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h_abs2 : |(1 : ℝ)| = 1 := by norm_num
      rw [h_abs2]; exact max_eq_right h_abs1
    · have h_abs1 : |(-1 : ℝ)| = 1 := by norm_num
      have h_abs2 : |5 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [h_abs1]; exact max_eq_left h_abs2
    · have h_abs1 : |-7 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h_abs2 : |(-1 : ℝ)| = 1 := by norm_num
      rw [h_abs2]; exact max_eq_right h_abs1

  have hRim_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, sqRim t ∈ Rim := by
    intro t ht
    have hm := hRim_norm t ht
    exact ⟨⟨by rw [← hm]; exact le_max_left _ _, by rw [← hm]; exact le_max_right _ _⟩, hm⟩

  let φ_sq : ℝ × ℝ → ℝ × ℝ := fun st => (1 - st.1) • sqRim st.2
  have hCont_φsq : Continuous φ_sq :=
    (continuous_const.sub continuous_fst).smul (hCont_rim.comp continuous_snd)

  have hφ_norm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      φ_sq (s, t) ∈ closedSquare2 1 ∧
      max (|(φ_sq (s, t)).1|) (|(φ_sq (s, t)).2|) = 1 - s := by
    rintro s ⟨hs0, hs1⟩ t ht
    have h1s : 0 ≤ 1 - s := by linarith
    have hm : max (|(φ_sq (s, t)).1|) (|(φ_sq (s, t)).2|) = 1 - s := by
      dsimp [φ_sq]
      rw [abs_mul, abs_mul, abs_of_nonneg h1s, ← mul_max_of_nonneg _ _ h1s, hRim_norm t ht, mul_one]
    refine ⟨⟨?_, ?_⟩, hm⟩
    · calc |(φ_sq (s, t)).1| ≤ max (|(φ_sq (s, t)).1|) (|(φ_sq (s, t)).2|) := le_max_left _ _
        _ = 1 - s := hm
        _ ≤ 1 := by linarith
    · calc |(φ_sq (s, t)).2| ≤ max (|(φ_sq (s, t)).1|) (|(φ_sq (s, t)).2|) := le_max_right _ _
        _ = 1 - s := hm
        _ ≤ 1 := by linarith

  let r_of : ℝ × ℝ → ℝ := fun p => max (|p.1|) (|p.2|)
  let t_of : ℝ × ℝ → ℝ := fun p =>
    let r := r_of p
    if r = 0 then 0
    else if p.1 = r then (r + p.2) / (8 * r)
    else if p.2 = r then (3 * r - p.1) / (8 * r)
    else if p.1 = -r then (5 * r - p.2) / (8 * r)
    else (7 * r + p.1) / (8 * r)
  let u_of : ℝ × ℝ → ℝ × ℝ := fun p => (1 - r_of p, t_of p)

  have hu_of_spec : ∀ p ∈ closedSquare2 1,
      u_of p ∈ I₂ ∧ t_of p < 1 ∧ φ_sq (u_of p) = p := by
    rintro ⟨x, y⟩ ⟨hx1, hy1⟩
    let r := max (|x|) (|y|)
    have hr_nonneg : 0 ≤ r := le_trans (abs_nonneg x) (le_max_left _ _)
    have hr_le1 : r ≤ 1 := max_le hx1 hy1
    obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp (le_max_left (|x|) (|y|))
    obtain ⟨hy_lo, hy_hi⟩ := abs_le.mp (le_max_right (|x|) (|y|))
    have hs_mem : 1 - r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    change (1 - r, t_of (x, y)) ∈ I₂ ∧ t_of (x, y) < 1 ∧
      (1 - (1 - r)) • sqRim (t_of (x, y)) = (x, y)
    have h1r : 1 - (1 - r) = r := by ring
    rw [h1r]
    dsimp [t_of, r_of]
    have hr_def : max (|x|) (|y|) = r := rfl
    rw [hr_def]
    by_cases hr0 : r = 0
    · rw [if_pos hr0]
      have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      refine ⟨⟨hs_mem, by norm_num, by norm_num⟩, by norm_num, ?_⟩
      rw [hr0, zero_smul, hx0, hy0]
      rfl
    · rw [if_neg hr0]
      have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      have h8r_pos : 0 < 8 * r := by linarith
      by_cases hxr : x = r
      · rw [if_pos hxr]
        have ht0 : 0 ≤ (r + y) / (8 * r) := div_nonneg (by linarith) (le_of_lt h8r_pos)
        have ht14 : (r + y) / (8 * r) ≤ 1 / 4 := by
          rw [div_le_iff₀ h8r_pos]; linarith
        refine ⟨⟨hs_mem, ht0, by linarith⟩, by linarith, ?_⟩
        dsimp [sqRim]
        rw [if_pos ht14]
        ext
        · dsimp; rw [mul_one, hxr]
        · dsimp; field_simp [hr0]; ring
      · rw [if_neg hxr]
        have hx_lt : x < r := lt_of_le_of_ne hx_hi hxr
        by_cases hyr : y = r
        · rw [if_pos hyr]
          have ht14 : 1 / 4 < (3 * r - x) / (8 * r) := by
            rw [lt_div_iff₀ h8r_pos]; linarith
          have ht12 : (3 * r - x) / (8 * r) ≤ 1 / 2 := by
            rw [div_le_iff₀ h8r_pos]; linarith
          refine ⟨⟨hs_mem, by linarith, by linarith⟩, by linarith, ?_⟩
          dsimp [sqRim, sqRim2]
          rw [if_neg (not_le.mpr ht14), if_pos ht12]
          ext
          · dsimp; field_simp [hr0]; ring
          · dsimp; rw [mul_one, hyr]
        · rw [if_neg hyr]
          have hy_lt : y < r := lt_of_le_of_ne hy_hi hyr
          by_cases hxnr : x = -r
          · rw [if_pos hxnr]
            have ht12 : 1 / 2 < (5 * r - y) / (8 * r) := by
              rw [lt_div_iff₀ h8r_pos]; linarith
            have ht34 : (5 * r - y) / (8 * r) ≤ 3 / 4 := by
              rw [div_le_iff₀ h8r_pos]; linarith
            refine ⟨⟨hs_mem, by linarith, by linarith⟩, by linarith, ?_⟩
            dsimp [sqRim, sqRim2, sqRim3]
            rw [if_neg (by linarith : ¬ ((5 * r - y) / (8 * r) ≤ 1 / 4)),
                if_neg (not_le.mpr ht12), if_pos ht34]
            ext
            · dsimp; rw [hxnr]; ring
            · dsimp; field_simp [hr0]; ring
          · rw [if_neg hxnr]
            have hynr : y = -r := by
              rcases max_choice (|x|) (|y|) with hmx | hmy
              · exfalso
                have hx_abs : |x| = r := hmx.symm
                rcases abs_cases x with ⟨hxeq, _⟩ | ⟨hxeq, _⟩
                · exact hxr (by linarith)
                · exact hxnr (by linarith)
              · have hy_abs : |y| = r := hmy.symm
                rcases abs_cases y with ⟨hyeq, _⟩ | ⟨hyeq, _⟩
                · exfalso; exact hyr (by linarith)
                · linarith
            have hx_gt : -r < x := lt_of_le_of_ne hx_lo (Ne.symm hxnr)
            have ht34 : 3 / 4 < (7 * r + x) / (8 * r) := by
              rw [lt_div_iff₀ h8r_pos]; linarith
            have ht1 : (7 * r + x) / (8 * r) < 1 := by
              rw [div_lt_iff₀ h8r_pos]; linarith
            refine ⟨⟨hs_mem, by linarith, le_of_lt ht1⟩, ht1, ?_⟩
            dsimp [sqRim, sqRim2, sqRim3, sqRim4]
            rw [if_neg (by linarith : ¬ ((7 * r + x) / (8 * r) ≤ 1 / 4)),
                if_neg (by linarith : ¬ ((7 * r + x) / (8 * r) ≤ 1 / 2)),
                if_neg (not_le.mpr ht34)]
            ext
            · dsimp; field_simp [hr0]; ring
            · dsimp; rw [hynr]; ring

  have hRim_img : sqRim '' Set.Icc (0 : ℝ) 1 = Rim := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩; exact hRim_mem t ht
    · rintro ⟨hp_sq, hp_r⟩
      obtain ⟨hu_mem, _, hφ_eq⟩ := hu_of_spec p hp_sq
      refine ⟨t_of p, hu_mem.2, ?_⟩
      have hr1 : r_of p = 1 := hp_r
      have hφ_0 : φ_sq (u_of p) = sqRim (t_of p) := by
        dsimp [φ_sq, u_of]; rw [hr1, sub_self, sub_zero, one_smul]
      rw [← hφ_0, hφ_eq]

  have ht_of_rim : ∀ t ∈ Set.Ico (0 : ℝ) 1, t_of (sqRim t) = t := by
    rintro t ⟨ht0, ht1⟩
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, le_of_lt ht1⟩
    have hr1 : r_of (sqRim t) = 1 := hRim_norm t ht_Icc
    by_cases h14 : t ≤ 1 / 4
    · have hsq : sqRim t = (1, -1 + 8 * t) := if_pos h14
      dsimp only [t_of]
      rw [hr1, hsq]
      dsimp only
      rw [if_neg (by norm_num : (1 : ℝ) ≠ 0), if_pos rfl]
      ring
    · by_cases h12 : t ≤ 1 / 2
      · have hsq : sqRim t = (3 - 8 * t, 1) := by
          dsimp [sqRim, sqRim2]; rw [if_neg h14, if_pos h12]
        dsimp only [t_of]
        rw [hr1, hsq]
        dsimp only
        rw [if_neg (by norm_num : (1 : ℝ) ≠ 0),
            if_neg (by linarith : 3 - 8 * t ≠ 1),
            if_pos rfl]
        ring
      · by_cases h34 : t ≤ 3 / 4
        · have hsq : sqRim t = (-1, 5 - 8 * t) := by
            dsimp [sqRim, sqRim2, sqRim3]; rw [if_neg h14, if_neg h12, if_pos h34]
          dsimp only [t_of]
          rw [hr1, hsq]
          dsimp only
          rw [if_neg (by norm_num : (1 : ℝ) ≠ 0),
              if_neg (by norm_num : (-1 : ℝ) ≠ 1),
              if_neg (by linarith : 5 - 8 * t ≠ 1),
              if_pos (by norm_num : (-1 : ℝ) = -(1 : ℝ))]
          ring
        · have hsq : sqRim t = (-7 + 8 * t, -1) := by
            dsimp [sqRim, sqRim2, sqRim3, sqRim4]
            rw [if_neg h14, if_neg h12, if_neg h34]
          dsimp only [t_of]
          rw [hr1, hsq]
          dsimp only
          rw [if_neg (by norm_num : (1 : ℝ) ≠ 0),
              if_neg (by linarith : -7 + 8 * t ≠ 1),
              if_neg (by norm_num : (-1 : ℝ) ≠ 1),
              if_neg (by linarith : -7 + 8 * t ≠ -(1 : ℝ))]
          ring

  have hComp_I2 : IsCompact I₂ := isCompact_Icc.prod isCompact_Icc
  haveI : CompactSpace ↥I₂ := isCompact_iff_compactSpace.mp hComp_I2
  let φ_sub : ↥I₂ → ↥(closedSquare2 1) :=
    fun u => ⟨φ_sq u.1, (hφ_norm u.1.1 u.2.1 u.1.2 u.2.2).1⟩
  have hCont_φsub : Continuous φ_sub :=
    (hCont_φsq.comp continuous_subtype_val).subtype_mk _
  have hSurj_φsub : Function.Surjective φ_sub := by
    rintro ⟨p, hp⟩
    obtain ⟨hu_mem, _, hφ_eq⟩ := hu_of_spec p hp
    exact ⟨⟨u_of p, hu_mem⟩, Subtype.ext hφ_eq⟩

  have hSqPolar : ∀ (S : Set (Fin W₁₁.n → ℝ)) (α : ℝ → (Fin W₁₁.n → ℝ)),
      IsZHNullhomotopicLoopIn S α →
      ∃ G : ℝ × ℝ → (Fin W₁₁.n → ℝ),
        ContinuousOn G (closedSquare2 1) ∧
        Set.MapsTo G (closedSquare2 1) S ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, G (sqRim t) = α t) := by
    intro S α ⟨H, p₀, _, hCont_H, hMaps_H, hPer_H, hEnds_H⟩
    let G : ℝ × ℝ → (Fin W₁₁.n → ℝ) := fun p => H (u_of p)
    have hFib : ∀ u ∈ I₂, G (φ_sq u) = H u := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      obtain ⟨hφ_in, hφ_max⟩ := hφ_norm s hs t ht
      obtain ⟨hu'_mem, ht'_lt1, hφ_u'⟩ := hu_of_spec (φ_sq (s, t)) hφ_in
      have hs'_eq : (u_of (φ_sq (s, t))).1 = s := by
        dsimp [u_of, r_of]; rw [hφ_max]; ring
      let t' := t_of (φ_sq (s, t))
      have hu'_pair : u_of (φ_sq (s, t)) = (s, t') := Prod.ext hs'_eq rfl
      dsimp [G]
      rw [hu'_pair]
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt1
      · rw [(hEnds_H t' hu'_mem.2).2, (hEnds_H t ht).2]
      · have h1s_ne : (1 : ℝ) - s ≠ 0 := by linarith
        have hRim_eq : sqRim t' = sqRim t := by
          rw [hu'_pair] at hφ_u'
          dsimp [φ_sq] at hφ_u'
          exact (smul_right_inj h1s_ne).mp hφ_u'
        have ht'_Ico : t' ∈ Set.Ico (0 : ℝ) 1 := ⟨hu'_mem.2.1, ht'_lt1⟩
        rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
        · rw [← hRim_01] at hRim_eq
          have ht'0 : t' = 0 := by
            calc t' = t_of (sqRim t') := (ht_of_rim t' ht'_Ico).symm
              _ = t_of (sqRim 0) := by rw [hRim_eq]
              _ = 0 := ht_of_rim 0 ⟨by norm_num, by norm_num⟩
          rw [ht'0, hPer_H s hs]
        · have htt' : t' = t := by
            calc t' = t_of (sqRim t') := (ht_of_rim t' ht'_Ico).symm
              _ = t_of (sqRim t) := by rw [hRim_eq]
              _ = t := ht_of_rim t ⟨ht.1, ht_lt1⟩
          rw [htt']
    refine ⟨G, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
      intro C hC
      have hCont_Hsub : Continuous (I₂.domRestrict H) :=
        continuousOn_iff_continuous_domRestrict.mp hCont_H
      have hPre_eq : φ_sub ⁻¹' (((closedSquare2 1).domRestrict G) ⁻¹' C) =
          (I₂.domRestrict H) ⁻¹' C := by
        ext ⟨u, hu⟩
        simp only [Set.mem_preimage, Set.domRestrict_apply]
        change G (φ_sq u) ∈ C ↔ H u ∈ C
        rw [hFib u hu]
      rw [← hSurj_φsub.image_preimage (((closedSquare2 1).domRestrict G) ⁻¹' C), hPre_eq]
      exact ((hC.preimage hCont_Hsub).isCompact.image hCont_φsub).isClosed
    · intro p hp
      obtain ⟨hu_mem, _, _⟩ := hu_of_spec p hp
      exact hMaps_H (u_of p).1 hu_mem.1 (u_of p).2 hu_mem.2
    · intro t ht
      have h0t : φ_sq (0, t) = sqRim t := by dsimp [φ_sq]; rw [sub_zero, one_smul]
      rw [← h0t, hFib (0, t) ⟨⟨by norm_num, by norm_num⟩, ht⟩, (hEnds_H t ht).1]

  
  
  
  let A_core : Set (Fin W₁₁.n → ℝ) := {w ∈ N_A2 | (collarCoord w).1 = 1 / 2}
  let Y : Set (Fin W₁₁.n → ℝ) := (A ∪ N_A2) \ A_core

  have hA_sub_Y : A ⊆ Y := by
    intro w hwA
    refine ⟨Or.inl hwA, ?_⟩
    rintro ⟨hwN, h12⟩
    rcases hOverlap_NA2_A w ⟨hwN, hwA⟩ with h18 | h78 <;> linarith

  let δ_core : (Fin W₁₁.n → ℝ) → ℝ := fun w =>
    if w ∈ N_A2 then (3 / 8 : ℝ) - |(collarCoord w).1 - 1 / 2| else 0

  have hδ_zero_A : ∀ w ∈ A, δ_core w = 0 := by
    intro w hwA
    dsimp [δ_core]
    split_ifs with hwN
    · rcases hOverlap_NA2_A w ⟨hwN, hwA⟩ with h18 | h78
      · rw [h18]; norm_num
      · rw [h78]; norm_num
    · rfl

  have hCont_δ : ContinuousOn δ_core (A ∪ N_A2) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_A hClosed_NA2
    · exact continuousOn_const.congr (fun w hw => hδ_zero_A w hw)
    · have hCont_N : ContinuousOn (fun w => (3 / 8 : ℝ) - |(collarCoord w).1 - 1 / 2|) N_A2 :=
        continuousOn_const.sub
          (((continuous_fst.comp_continuousOn hCont_collarCoord).sub continuousOn_const).abs)
      exact hCont_N.congr (fun w hw => if_pos hw)

  have hδ_lt14_Y : ∀ w ∈ A ∪ N_A2, δ_core w < 1 / 4 → w ∈ Y := by
    intro w hw hlt
    refine ⟨hw, ?_⟩
    rintro ⟨hwN, h12⟩
    have hval : δ_core w = 3 / 8 := by
      dsimp [δ_core]; rw [if_pos hwN, h12]; norm_num
    linarith

  let clamp_lo : (Fin W₁₁.n → ℝ) → (Fin W₁₁.n → ℝ) := fun w =>
    collarInv (min ((collarCoord w).1) (3 / 8), (collarCoord w).2)
  let clamp_hi : (Fin W₁₁.n → ℝ) → (Fin W₁₁.n → ℝ) := fun w =>
    collarInv (max ((collarCoord w).1) (5 / 8), (collarCoord w).2)

  have hMaps_lo_arg : Set.MapsTo
      (fun w => (min ((collarCoord w).1) (3 / 8), (collarCoord w).2)) N_A2 CollarDom := by
    intro w hw
    obtain ⟨⟨hlo, _⟩, hfib⟩ := hMaps_collarCoord hw
    exact ⟨⟨le_min hlo (by norm_num), le_trans (min_le_right _ _) (by norm_num)⟩, hfib⟩

  have hCont_clamp_lo : ContinuousOn clamp_lo N_A2 :=
    hCont_collarInv.comp
      (((continuous_fst.min continuous_const).comp_continuousOn hCont_collarCoord).prodMk
        (continuous_snd.comp_continuousOn hCont_collarCoord))
      hMaps_lo_arg

  have hMaps_clamp_lo : Set.MapsTo clamp_lo N_A2 Y := by
    intro w hw
    have harg := hMaps_lo_arg hw
    refine ⟨Or.inr (hMaps_collarInv harg), ?_⟩
    rintro ⟨_, h12⟩
    dsimp [clamp_lo] at h12
    rw [hRight_collar _ harg] at h12
    have hle : min ((collarCoord w).1) (3 / 8) ≤ 3 / 8 := min_le_right _ _
    linarith

  have hMaps_hi_arg : Set.MapsTo
      (fun w => (max ((collarCoord w).1) (5 / 8), (collarCoord w).2)) N_A2 CollarDom := by
    intro w hw
    obtain ⟨⟨_, hhi⟩, hfib⟩ := hMaps_collarCoord hw
    exact ⟨⟨le_trans (by norm_num) (le_max_right _ _), max_le hhi (by norm_num)⟩, hfib⟩

  have hCont_clamp_hi : ContinuousOn clamp_hi N_A2 :=
    hCont_collarInv.comp
      (((continuous_fst.max continuous_const).comp_continuousOn hCont_collarCoord).prodMk
        (continuous_snd.comp_continuousOn hCont_collarCoord))
      hMaps_hi_arg

  have hMaps_clamp_hi : Set.MapsTo clamp_hi N_A2 Y := by
    intro w hw
    have harg := hMaps_hi_arg hw
    refine ⟨Or.inr (hMaps_collarInv harg), ?_⟩
    rintro ⟨_, h12⟩
    dsimp [clamp_hi] at h12
    rw [hRight_collar _ harg] at h12
    have hge : (5 / 8 : ℝ) ≤ max ((collarCoord w).1) (5 / 8) := le_max_right _ _
    linarith

  have hPreconn_Rim : IsPreconnected Rim := by
    rw [← hRim_img]
    exact (convex_Icc (0 : ℝ) 1).isPreconnected.image sqRim hCont_rim.continuousOn

  have hRim_dichotomy : ∀ h : ℝ × ℝ → (Fin W₁₁.n → ℝ),
      ContinuousOn h Rim →
      (∀ q ∈ Rim, 1 / 8 < δ_core (h q) ∧ δ_core (h q) < 1 / 4) →
      (∀ q ∈ Rim, h q ∈ N_A2) ∧
      ((∀ q ∈ Rim, clamp_lo (h q) = h q) ∨ (∀ q ∈ Rim, clamp_hi (h q) = h q)) := by
    intro h hCont_h hBounds
    have hMaps_N : ∀ q ∈ Rim, h q ∈ N_A2 := by
      intro q hq
      by_contra hnot
      have h0 : δ_core (h q) = 0 := by dsimp [δ_core]; exact if_neg hnot
      linarith [(hBounds q hq).1]
    refine ⟨hMaps_N, ?_⟩
    let u₁_fn : ℝ × ℝ → ℝ := fun q => (collarCoord (h q)).1
    have hCont_u1 : ContinuousOn u₁_fn Rim :=
      continuous_fst.comp_continuousOn (hCont_collarCoord.comp hCont_h hMaps_N)
    have hPreconn_img : IsPreconnected (u₁_fn '' Rim) :=
      hPreconn_Rim.image u₁_fn hCont_u1
    have hSub_rays : u₁_fn '' Rim ⊆ Set.Iio (3 / 8 : ℝ) ∪ Set.Ioi (5 / 8 : ℝ) := by
      rintro _ ⟨q, hq, rfl⟩
      have hlt14 : δ_core (h q) < 1 / 4 := (hBounds q hq).2
      dsimp [δ_core] at hlt14
      rw [if_pos (hMaps_N q hq)] at hlt14
      have habs_gt : (1 / 8 : ℝ) < |u₁_fn q - 1 / 2| := by
        dsimp [u₁_fn]; linarith
      rcases lt_abs.mp habs_gt with hpos | hneg
      · exact Or.inr (show (5 / 8 : ℝ) < u₁_fn q by linarith)
      · exact Or.inl (show u₁_fn q < 3 / 8 by linarith)
    have hDisj_rays : Disjoint (Set.Iio (3 / 8 : ℝ)) (Set.Ioi (5 / 8 : ℝ)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_Iio, Set.mem_Ioi] at hx1 hx2
      linarith
    rcases hPreconn_img.subset_or_subset isOpen_Iio isOpen_Ioi hDisj_rays hSub_rays with hLo | hHi
    · left
      intro q hq
      have hlt : (collarCoord (h q)).1 < 3 / 8 := hLo ⟨q, hq, rfl⟩
      dsimp [clamp_lo]
      rw [min_eq_left (le_of_lt hlt)]
      exact hLeft_collar (h q) (hMaps_N q hq)
    · right
      intro q hq
      have hgt : (5 / 8 : ℝ) < (collarCoord (h q)).1 := hHi ⟨q, hq, rfl⟩
      dsimp [clamp_hi]
      rw [max_eq_left (le_of_lt hgt)]
      exact hLeft_collar (h q) (hMaps_N q hq)

  let r_A : (Fin W₁₁.n → ℝ) → (Fin W₁₁.n → ℝ) := fun w =>
    if w ∈ N_A2 then
      if (collarCoord w).1 ≤ 1 / 2 then collarInv (1 / 8, (collarCoord w).2)
      else collarInv (7 / 8, (collarCoord w).2)
    else w

  have hr_A_id : ∀ w ∈ A, r_A w = w := by
    intro w hwA
    dsimp [r_A]
    split_ifs with hwN hle
    · rcases hOverlap_NA2_A w ⟨hwN, hwA⟩ with h18 | h78
      · rw [← h18]; exact hLeft_collar w hwN
      · linarith
    · rcases hOverlap_NA2_A w ⟨hwN, hwA⟩ with h18 | h78
      · linarith
      · rw [← h78]; exact hLeft_collar w hwN
    · rfl

  have hMaps_rA : Set.MapsTo r_A Y A := by
    rintro w ⟨hwAU, _⟩
    dsimp [r_A]
    split_ifs with hwN hle
    · exact (hBdryLand_A (collarCoord w).2 (hMaps_collarCoord hwN).2).1
    · exact (hBdryLand_A (collarCoord w).2 (hMaps_collarCoord hwN).2).2
    · rcases hwAU with hwA | hwN'
      · exact hwA
      · exact False.elim (hwN hwN')

  have hCont_rA : ContinuousOn r_A Y := by
    let Dom_lo : Set (ℝ × ℝ × AddCircle (1 : ℝ)) := Set.Icc (1 / 8 : ℝ) (1 / 2) ×ˢ CollarFiber
    let Dom_hi : Set (ℝ × ℝ × AddCircle (1 : ℝ)) := Set.Icc (1 / 2 : ℝ) (7 / 8) ×ˢ CollarFiber
    have hSub_lo : Dom_lo ⊆ CollarDom :=
      fun _ ⟨⟨h1, h2⟩, hf⟩ => ⟨⟨h1, by linarith⟩, hf⟩
    have hSub_hi : Dom_hi ⊆ CollarDom :=
      fun _ ⟨⟨h1, h2⟩, hf⟩ => ⟨⟨by linarith, h2⟩, hf⟩
    let F_lo : Set (Fin W₁₁.n → ℝ) := collarInv '' Dom_lo
    let F_hi : Set (Fin W₁₁.n → ℝ) := collarInv '' Dom_hi
    have hClosed_Flo : IsClosed F_lo :=
      ((isCompact_Icc.prod hComp_Fiber).image_of_continuousOn (hCont_collarInv.mono hSub_lo)).isClosed
    have hClosed_Fhi : IsClosed F_hi :=
      ((isCompact_Icc.prod hComp_Fiber).image_of_continuousOn (hCont_collarInv.mono hSub_hi)).isClosed
    let S₁ : Set ↥Y := {y : ↥Y | y.1 ∈ A}
    let S₂ : Set ↥Y := {y : ↥Y | y.1 ∈ F_lo}
    let S₃ : Set ↥Y := {y : ↥Y | y.1 ∈ F_hi}
    have hClosed_S1 : IsClosed S₁ := hClosed_A.preimage continuous_subtype_val
    have hClosed_S2 : IsClosed S₂ := hClosed_Flo.preimage continuous_subtype_val
    have hClosed_S3 : IsClosed S₃ := hClosed_Fhi.preimage continuous_subtype_val
    have hCover_Y : (S₁ ∪ S₂) ∪ S₃ = Set.univ := by
      ext ⟨w, ⟨hwAU, _⟩⟩
      simp only [Set.mem_union, Set.mem_univ, iff_true, S₁, S₂, S₃, Set.mem_setOf_eq]
      rcases hwAU with hwA | hwN
      · exact Or.inl (Or.inl hwA)
      · obtain ⟨⟨hu1_lo, hu1_hi⟩, hfib⟩ := hMaps_collarCoord hwN
        rcases le_total ((collarCoord w).1) (1 / 2) with hle | hge
        · exact Or.inl (Or.inr ⟨collarCoord w, ⟨⟨hu1_lo, hle⟩, hfib⟩, hLeft_collar w hwN⟩)
        · exact Or.inr ⟨collarCoord w, ⟨⟨hge, hu1_hi⟩, hfib⟩, hLeft_collar w hwN⟩
    have hCont_S1 : ContinuousOn (Y.domRestrict r_A) S₁ :=
      continuous_subtype_val.continuousOn.congr (fun y hy => hr_A_id y.1 hy)
    have hMaps_S2_N : Set.MapsTo Subtype.val S₂ N_A2 := by
      rintro y ⟨uf, huf, hy_eq⟩
      rw [← hy_eq]; exact hMaps_collarInv (hSub_lo huf)
    have hMaps_18 : Set.MapsTo (fun y : ↥Y => ((1 / 8 : ℝ), (collarCoord y.1).2)) S₂ CollarDom := by
      intro y hy
      exact ⟨⟨by norm_num, by norm_num⟩, (hMaps_collarCoord (hMaps_S2_N hy)).2⟩
    have hCont_S2 : ContinuousOn (Y.domRestrict r_A) S₂ := by
      have hfn : ContinuousOn (fun y : ↥Y => collarInv (1 / 8, (collarCoord y.1).2)) S₂ :=
        hCont_collarInv.comp
          (continuousOn_const.prodMk
            (continuous_snd.comp_continuousOn
              (hCont_collarCoord.comp continuous_subtype_val.continuousOn hMaps_S2_N)))
          hMaps_18
      refine hfn.congr ?_
      rintro y ⟨uf, huf, hy_eq⟩
      have hyN : y.1 ∈ N_A2 := by rw [← hy_eq]; exact hMaps_collarInv (hSub_lo huf)
      have hcoord : collarCoord y.1 = uf := by
        rw [← hy_eq]; exact hRight_collar uf (hSub_lo huf)
      have hle : (collarCoord y.1).1 ≤ 1 / 2 := by rw [hcoord]; exact huf.1.2
      change r_A y.1 = collarInv (1 / 8, (collarCoord y.1).2)
      dsimp [r_A]; rw [if_pos hyN, if_pos hle]
    have hMaps_S3_N : Set.MapsTo Subtype.val S₃ N_A2 := by
      rintro y ⟨uf, huf, hy_eq⟩
      rw [← hy_eq]; exact hMaps_collarInv (hSub_hi huf)
    have hMaps_78 : Set.MapsTo (fun y : ↥Y => ((7 / 8 : ℝ), (collarCoord y.1).2)) S₃ CollarDom := by
      intro y hy
      exact ⟨⟨by norm_num, by norm_num⟩, (hMaps_collarCoord (hMaps_S3_N hy)).2⟩
    have hCont_S3 : ContinuousOn (Y.domRestrict r_A) S₃ := by
      have hfn : ContinuousOn (fun y : ↥Y => collarInv (7 / 8, (collarCoord y.1).2)) S₃ :=
        hCont_collarInv.comp
          (continuousOn_const.prodMk
            (continuous_snd.comp_continuousOn
              (hCont_collarCoord.comp continuous_subtype_val.continuousOn hMaps_S3_N)))
          hMaps_78
      refine hfn.congr ?_
      rintro ⟨w, ⟨_, hw_not_core⟩⟩ ⟨uf, huf, hw_eq⟩
      dsimp only at hw_eq
      have hwN : w ∈ N_A2 := by rw [← hw_eq]; exact hMaps_collarInv (hSub_hi huf)
      have hcoord : collarCoord w = uf := by
        rw [← hw_eq]; exact hRight_collar uf (hSub_hi huf)
      have hge : 1 / 2 ≤ (collarCoord w).1 := by rw [hcoord]; exact huf.1.1
      have hne : (collarCoord w).1 ≠ 1 / 2 := fun h12 => hw_not_core ⟨hwN, h12⟩
      have hnle : ¬ ((collarCoord w).1 ≤ 1 / 2) := not_le.mpr (lt_of_le_of_ne hge hne.symm)
      change r_A w = collarInv (7 / 8, (collarCoord w).2)
      dsimp [r_A]; rw [if_pos hwN, if_neg hnle]
    have hCont_S12 : ContinuousOn (Y.domRestrict r_A) (S₁ ∪ S₂) :=
      ContinuousOn.union_of_isClosed hCont_S1 hCont_S2 hClosed_S1 hClosed_S2
    have hCont_all : ContinuousOn (Y.domRestrict r_A) ((S₁ ∪ S₂) ∪ S₃) :=
      ContinuousOn.union_of_isClosed hCont_S12 hCont_S3 (hClosed_S1.union hClosed_S2) hClosed_S3
    rw [hCover_Y, continuousOn_univ] at hCont_all
    exact continuousOn_iff_continuous_domRestrict.mpr hCont_all

  
  
  
  have hNull_AU : IsZHNullhomotopicLoopIn (A ∪ N_A2) (ι₂_ext ∘ γ) := by
    rwa [hM1_eq] at hNull_M1

  obtain ⟨G, hCont_G, hMaps_G, hG_rim⟩ := hSqPolar (A ∪ N_A2) (ι₂_ext ∘ γ) hNull_AU

  have hδG_rim : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 → δ_core (G p) = 0 := by
    intro p hp hmax
    have hp_rim : p ∈ Rim := ⟨hp, hmax⟩
    rw [← hRim_img] at hp_rim
    obtain ⟨t, ht, rfl⟩ := hp_rim
    rw [hG_rim t ht]
    exact hδ_zero_A (ι₂_ext (γ t)) ⟨γ t, hMaps_γ ht, rfl⟩

  obtain ⟨E_ext, disks, hClosed_E, hE_sub, hRim_sub_E, hE_lt14, hDisks_disj, hDisks_spec,
      hSq_cover⟩ :=
    hOutermost (fun p => δ_core (G p)) (hCont_δ.comp hCont_G hMaps_G) hδG_rim

  have hComp_sq : IsCompact (closedSquare2 1) := by
    have hEq_sq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨x, y⟩
      simp only [closedSquare2, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    rw [hEq_sq]
    exact isCompact_Icc.prod isCompact_Icc

  have hReplace_subdisk : ∀ Φ : ℝ × ℝ → ℝ × ℝ,
      ContinuousOn Φ (closedSquare2 1) →
      Φ '' closedSquare2 1 ⊆ closedSquare2 1 →
      (∀ q ∈ closedSquare2 1, max (|q.1|) (|q.2|) = 1 →
        1 / 8 < δ_core (G (Φ q)) ∧ δ_core (G (Φ q)) < 1 / 4) →
      ∃ G_hat : ℝ × ℝ → (Fin W₁₁.n → ℝ),
        ContinuousOn G_hat (closedSquare2 1) ∧
        Set.MapsTo G_hat (closedSquare2 1) Y ∧
        (∀ q ∈ Rim, G_hat q = G (Φ q)) := by
    intro Φ hCont_Φ hImg_Φ hRim_Φ
    have hMaps_Φ : Set.MapsTo Φ (closedSquare2 1) (closedSquare2 1) :=
      Set.mapsTo_iff_image_subset.mpr hImg_Φ
    have hCont_GΦ : ContinuousOn (fun q => G (Φ q)) (closedSquare2 1) :=
      hCont_G.comp hCont_Φ hMaps_Φ
    have hRim_sub_sq : Rim ⊆ closedSquare2 1 := fun _ hq => hq.1
    obtain ⟨hGΦ_in_N, hClamp_cases⟩ :=
      hRim_dichotomy (fun q => G (Φ q)) (hCont_GΦ.mono hRim_sub_sq)
        (fun q hq => hRim_Φ q hq.1 hq.2)
    let β_Φ : ℝ → (Fin W₁₁.n → ℝ) := fun t => G (Φ (sqRim t))
    have hMaps_rim_sq : Set.MapsTo sqRim (Set.Icc (0 : ℝ) 1) (closedSquare2 1) :=
      fun t ht => (hRim_mem t ht).1
    have hCont_β : ContinuousOn β_Φ (Set.Icc (0 : ℝ) 1) :=
      hCont_GΦ.comp hCont_rim.continuousOn hMaps_rim_sq
    have hLoop_β : β_Φ 0 = β_Φ 1 := by dsimp [β_Φ]; rw [hRim_01]
    have hMaps_β : Set.MapsTo β_Φ (Set.Icc (0 : ℝ) 1) N_A2 :=
      fun t ht => hGΦ_in_N (sqRim t) (hRim_mem t ht)
    have h00_sq : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := by
      simp [closedSquare2]
    have hNull_β_M1 : IsZHNullhomotopicLoopIn (ι₁_ext '' M₁_ext.carrier) β_Φ := by
      rw [hM1_eq]
      refine ⟨fun st => G (Φ (φ_sq st)), G (Φ (0, 0)),
        hMaps_G (hMaps_Φ h00_sq), ?_, ?_, ?_, ?_⟩
      · exact hCont_GΦ.comp hCont_φsq.continuousOn
          (fun st hst => (hφ_norm st.1 hst.1 st.2 hst.2).1)
      · intro s hs t ht
        exact hMaps_G (hMaps_Φ (hφ_norm s hs t ht).1)
      · intro s _
        dsimp [φ_sq]; rw [hRim_01]
      · intro t _
        constructor
        · dsimp [φ_sq, β_Φ]; rw [sub_zero, one_smul]
        · dsimp [φ_sq]; rw [sub_self, zero_smul]; rfl
    have hNull_β_NA2 : IsZHNullhomotopicLoopIn N_A2 β_Φ :=
      hIncomp_NA2 β_Φ hCont_β hLoop_β hMaps_β hNull_β_M1
    obtain ⟨G_Φ, hCont_GΦ_N, hMaps_GΦ_N, hGΦ_rim⟩ := hSqPolar N_A2 β_Φ hNull_β_NA2
    have hGΦ_agree : ∀ q ∈ Rim, G_Φ q = G (Φ q) := by
      intro q hq
      rw [← hRim_img] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      exact hGΦ_rim t ht
    rcases hClamp_cases with hLo_fix | hHi_fix
    · refine ⟨fun q => clamp_lo (G_Φ q),
        hCont_clamp_lo.comp hCont_GΦ_N hMaps_GΦ_N,
        hMaps_clamp_lo.comp hMaps_GΦ_N, ?_⟩
      intro q hq
      dsimp only
      rw [hGΦ_agree q hq, hLo_fix q hq]
    · refine ⟨fun q => clamp_hi (G_Φ q),
        hCont_clamp_hi.comp hCont_GΦ_N hMaps_GΦ_N,
        hMaps_clamp_hi.comp hMaps_GΦ_N, ?_⟩
      intro q hq
      dsimp only
      rw [hGΦ_agree q hq, hHi_fix q hq]

  let Φ_fn : Fin disks.length → (ℝ × ℝ → ℝ × ℝ) := fun k => (disks[k.val]'k.isLt).1
  let Ψ_fn : Fin disks.length → (ℝ × ℝ → ℝ × ℝ) := fun k => (disks[k.val]'k.isLt).2
  let D_set : Fin disks.length → Set (ℝ × ℝ) := fun k => Φ_fn k '' closedSquare2 1

  have hDisk_k : ∀ k : Fin disks.length,
      IsClosed (D_set k) ∧
      D_set k ⊆ closedSquare2 1 ∧
      ∃ f_k : ℝ × ℝ → (Fin W₁₁.n → ℝ),
        ContinuousOn f_k (D_set k) ∧
        Set.MapsTo f_k (D_set k) Y ∧
        (∀ p ∈ D_set k ∩ E_ext, f_k p = G p) := by
    intro k
    have hk_mem : disks[k.val]'k.isLt ∈ disks := List.getElem_mem k.isLt
    obtain ⟨hCont_1, hCont_2, hLeft_d, _, hSub_d, hInter_d, hRim_d⟩ :=
      hDisks_spec (disks[k.val]'k.isLt) hk_mem
    have hClosed_Dk : IsClosed (D_set k) :=
      (hComp_sq.image_of_continuousOn hCont_1).isClosed
    obtain ⟨G_hat, hCont_hat, hMaps_hat, hAgree_hat⟩ :=
      hReplace_subdisk (Φ_fn k) hCont_1 hSub_d hRim_d
    have hMaps_Ψ : Set.MapsTo (Ψ_fn k) (D_set k) (closedSquare2 1) := by
      rintro _ ⟨q, hq, rfl⟩
      dsimp only [Φ_fn, Ψ_fn]
      rw [hLeft_d q hq]; exact hq
    refine ⟨hClosed_Dk, hSub_d, fun p => G_hat (Ψ_fn k p),
      hCont_hat.comp hCont_2 hMaps_Ψ, hMaps_hat.comp hMaps_Ψ, ?_⟩
    intro p hp
    change p ∈ (Φ_fn k '' closedSquare2 1) ∩ E_ext at hp
    dsimp only [Φ_fn] at hp
    rw [hInter_d] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    dsimp only [Ψ_fn]
    rw [hLeft_d q hq.1]
    exact hAgree_hat q hq

  let f_fn : Fin disks.length → ℝ × ℝ → (Fin W₁₁.n → ℝ) :=
    fun k => Classical.choose (hDisk_k k).2.2
  have hf_spec : ∀ k : Fin disks.length,
      ContinuousOn (f_fn k) (D_set k) ∧
      Set.MapsTo (f_fn k) (D_set k) Y ∧
      (∀ p ∈ D_set k ∩ E_ext, f_fn k p = G p) :=
    fun k => Classical.choose_spec (hDisk_k k).2.2

  let pasteStep : ℕ → (ℝ × ℝ → (Fin W₁₁.n → ℝ)) → (ℝ × ℝ → (Fin W₁₁.n → ℝ)) :=
    fun m prev p =>
      if hm : m < disks.length then
        if p ∈ D_set ⟨m, hm⟩ then f_fn ⟨m, hm⟩ p else prev p
      else prev p
  let pasteAux : ℕ → (ℝ × ℝ → (Fin W₁₁.n → ℝ)) := fun m => Nat.rec G pasteStep m
  let K_set : ℕ → Set (ℝ × ℝ) := fun m =>
    E_ext ∪ {p : ℝ × ℝ | ∃ i : Fin disks.length, i.val < m ∧ p ∈ D_set i}

  have hPaste_ind : ∀ m : ℕ, m ≤ disks.length →
      IsClosed (K_set m) ∧
      ContinuousOn (pasteAux m) (K_set m) ∧
      Set.MapsTo (pasteAux m) (K_set m) Y ∧
      (∀ p ∈ E_ext, pasteAux m p = G p) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hK0 : K_set 0 = E_ext := by
        ext p; simp [K_set]
      rw [hK0]
      refine ⟨hClosed_E, hCont_G.mono hE_sub, ?_, fun _ _ => rfl⟩
      intro p hp
      exact hδ_lt14_Y (G p) (hMaps_G (hE_sub hp)) (hE_lt14 p hp)
    | succ m ih =>
      intro hm1
      have hm : m < disks.length := hm1
      let k : Fin disks.length := ⟨m, hm⟩
      obtain ⟨hCl_m, hCont_m, hMaps_m, hEq_E_m⟩ := ih (Nat.le_of_succ_le hm1)
      have hK_succ : K_set (m + 1) = K_set m ∪ D_set k := by
        ext p
        simp only [K_set, Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro (hpE | ⟨i, hi_lt, hpi⟩)
          · exact Or.inl (Or.inl hpE)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hi_m | hi_eq
            · exact Or.inl (Or.inr ⟨i, hi_m, hpi⟩)
            · have hik : i = k := Fin.ext hi_eq
              rw [hik] at hpi
              exact Or.inr hpi
        · rintro ((hpE | ⟨i, hi_m, hpi⟩) | hpk)
          · exact Or.inl hpE
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi_m, hpi⟩
          · exact Or.inr ⟨k, Nat.lt_succ_self m, hpk⟩
      have hEqOn_Dk : ∀ p ∈ D_set k, pasteAux (m + 1) p = f_fn k p := by
        intro p hp
        change pasteStep m (pasteAux m) p = f_fn k p
        dsimp [pasteStep]
        rw [dif_pos hm, if_pos hp]
      have hEqOn_Km : ∀ p ∈ K_set m, pasteAux (m + 1) p = pasteAux m p := by
        intro p hp
        change pasteStep m (pasteAux m) p = pasteAux m p
        dsimp [pasteStep]
        rw [dif_pos hm]
        split_ifs with hpD
        · rcases hp with hpE | ⟨i, hi_m, hpi⟩
          · rw [(hf_spec k).2.2 p ⟨hpD, hpE⟩, hEq_E_m p hpE]
          · exfalso
            have hik : i ≠ k := fun h => by
              have hv : i.val = m := congrArg Fin.val h
              omega
            exact Set.disjoint_left.mp (hDisks_disj i k hik) hpi hpD
        · rfl
      rw [hK_succ]
      refine ⟨hCl_m.union (hDisk_k k).1, ?_, ?_, ?_⟩
      · exact ContinuousOn.union_of_isClosed
          (hCont_m.congr hEqOn_Km)
          ((hf_spec k).1.congr hEqOn_Dk)
          hCl_m (hDisk_k k).1
      · rintro p (hpK | hpD)
        · rw [hEqOn_Km p hpK]; exact hMaps_m hpK
        · rw [hEqOn_Dk p hpD]; exact (hf_spec k).2.1 hpD
      · intro p hpE
        have hpK : p ∈ K_set m := Or.inl hpE
        rw [hEqOn_Km p hpK, hEq_E_m p hpE]

  obtain ⟨_, hCont_clean_K, hMaps_clean_K, hClean_E⟩ := hPaste_ind disks.length le_rfl
  have hK_full : K_set disks.length = closedSquare2 1 := by
    ext p
    constructor
    · rintro (hpE | ⟨i, _, hpi⟩)
      · exact hE_sub hpE
      · exact (hDisk_k i).2.1 hpi
    · intro hp
      rw [hSq_cover] at hp
      rcases hp with hpE | ⟨d, hd_mem, hpd⟩
      · exact Or.inl hpE
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd_mem
        exact Or.inr ⟨⟨i, hi⟩, hi, hpd⟩
  rw [hK_full] at hCont_clean_K hMaps_clean_K
  let G_clean : ℝ × ℝ → (Fin W₁₁.n → ℝ) := pasteAux disks.length

  let H_final : ℝ × ℝ → (Fin M₂_ext.n → ℝ) :=
    fun st => ι₂_inv (r_A (G_clean (φ_sq st)))
  have h00_sq : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := by simp [closedSquare2]
  let z_base : Fin M₂_ext.n → ℝ := ι₂_inv (r_A (G_clean (0, 0)))

  have hz_base : z_base ∈ M₂_ext.carrier :=
    hMaps_ι2inv (hMaps_rA (hMaps_clean_K h00_sq))

  have hMaps_φ_I2 : Set.MapsTo φ_sq I₂ (closedSquare2 1) :=
    fun st hst => (hφ_norm st.1 hst.1 st.2 hst.2).1

  refine ⟨H_final, z_base, hz_base, ?_, ?_, ?_, ?_⟩
  · exact hCont_ι2inv.comp
      (hCont_rA.comp (hCont_clean_K.comp hCont_φsq.continuousOn hMaps_φ_I2)
        (hMaps_clean_K.comp hMaps_φ_I2))
      (hMaps_rA.comp (hMaps_clean_K.comp hMaps_φ_I2))
  · intro s hs t ht
    exact hMaps_ι2inv (hMaps_rA (hMaps_clean_K (hφ_norm s hs t ht).1))
  · intro s _
    dsimp [H_final, φ_sq]
    rw [hRim_01]
  · intro t ht
    constructor
    · dsimp [H_final, φ_sq, G_clean]
      rw [sub_zero, one_smul, hClean_E (sqRim t) (hRim_sub_E (hRim_mem t ht)),
          hG_rim t ht, Function.comp_apply, hr_A_id (ι₂_ext (γ t)) ⟨γ t, hMaps_γ ht, rfl⟩,
          hLeft_ι2inv (γ t) (hMaps_γ ht)]
    · dsimp [H_final, φ_sq, z_base]
      rw [sub_self, zero_smul]
      rfl


theorem cut2_schoenflies_sphere_cap_and_z2_lift : BrownSchoenflies3DProp →
    ∀ (W₁₁ M₁_ext M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ X₂ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (g₂_skel : (Fin W₁₁.n → ℝ) → Torus3)
      (g₂_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ₁₁' : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁'_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (H₁ : ℝ × (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ δ : ℝ)
      (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
      (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
      (m_sph : ℕ)
      (e_sph : Fin m_sph → R3 → (Fin M₂_ext.n → ℝ))
      (γ_mer : ℝ → (Fin M₂_ext.n → ℝ)),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      let N_A2 := g₂_skel_inv '' (torus3Proj ''
        {x : R3 | x ∈ closedCube3 (1 / 2) ∧ |x 0| ≤ 1 / 8 ∧ 1 / 8 ≤ |x 1|})
      3 / 8 < r₂ →
      r₂ < r₃ →
      r₃ < 1 / 2 →
      3 / 8 < c₁ →
      c₁ < 7 / 16 →
      0 < δ →
      δ < 1 / 32 →
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₁_ext →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      T'_minus ⊆ M₁_ext.carrier →
      IsZHOrientablePLMan3 M₂_ext →
      IsPreconnected M₂_ext.carrier →
      Set.InjOn ι₂_ext M₂_ext.carrier →
      IsCompact X₁ →
      X₂ = X₁ ∪ N_A2 →
      IsCompact X₂ →
      Disjoint X₂ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) →
      Disjoint (ι₂_ext '' M₂_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₂ ∪ (ι₂_ext '' M₂_ext.carrier) ∪
        (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) = W₁₁.carrier →
      X₂ ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer →
      (ι₂_ext '' M₂_ext.carrier) ⊆ (ι₁_ext '' M₁_ext.carrier) →
      N_A2 ⊆ (ι₁_ext '' M₁_ext.carrier) →
      (ι₁_ext '' M₁_ext.carrier) = (ι₂_ext '' M₂_ext.carrier) ∪ N_A2 →
      IsClosed T_mer →
      IsClosed S_mid₂ →
      Disjoint T_mer S_mid₂ →
      M₂_ext.bdryCarrier = T_mer ∪ S_mid₂ →
      wtHasOuterShell12 W₁₁ M₂_ext t₀ ι₂_ext S_mid₂ r₂ r₃ v_r2₂ v_r3₂ →
      ContinuousOn g'₁_slab X₁ →
      ContinuousOn g'₁_slab_inv P₁ →
      Set.MapsTo g'₁_slab X₁ P₁ →
      Set.MapsTo g'₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      (∀ w ∈ T'_minus,
        (φ₁ w).1 = -(1 / 8 : ℝ) ∧
        (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w)) →
      ContinuousOn g₂_skel X₂ →
      ContinuousOn g₂_skel_inv wtCutP12 →
      Set.MapsTo g₂_skel X₂ wtCutP12 →
      Set.MapsTo g₂_skel_inv wtCutP12 X₂ →
      (∀ w ∈ X₂, g₂_skel_inv (g₂_skel w) = w) →
      (∀ q ∈ wtCutP12, g₂_skel (g₂_skel_inv q) = q) →
      g₂_skel '' (ι₂_ext '' T_mer) = wtCutTmerModel →
      IsZHChartPAOn (wtColBox 2) (g₂_skel_inv ∘ torus3Proj) →
      ContinuousOn Φ₁₁' W₁₁.carrier →
      Continuous Φ₁₁'_inv →
      Set.MapsTo Φ₁₁'_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁'_inv (Φ₁₁' w) = w) →
      (∀ p : Torus3, Φ₁₁' (Φ₁₁'_inv p) = p) →
      ContinuousOn φ₁ M₁_ext.carrier →
      ContinuousOn H₁ (Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier) →
      (∀ w ∈ M₁_ext.carrier,
        (QuotientAddGroup.mk (H₁ (0, w)).1, (H₁ (0, w)).2) = Φ₁₁' (ι₁_ext w) ∧
        H₁ (1, w) = φ₁ w) →
      (∀ γ : ℝ → (Fin M₁_ext.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier →
        IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (γ t)).2) →
        IsZHNullhomotopicLoopIn M₁_ext.carrier γ) →
      (∀ γ : ℝ → (Fin W₁₁.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) N_A2 →
        IsZHNullhomotopicLoopIn (ι₁_ext '' M₁_ext.carrier) γ →
        IsZHNullhomotopicLoopIn N_A2 γ) →
      ContinuousOn ψ_ext M₂_ext.carrier →
      (∃ G_ext : ℝ × (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ),
        ContinuousOn G_ext (Set.Icc (0 : ℝ) 1 ×ˢ M₂_ext.carrier) ∧
        (∀ w ∈ M₂_ext.carrier, ∀ w₁ ∈ M₁_ext.carrier,
          ι₂_ext w = ι₁_ext w₁ → G_ext (0, w) = (φ₁ w₁).2.1) ∧
        (∀ w ∈ M₂_ext.carrier, G_ext (1, w) = ψ_ext w)) →
      (∀ w ∈ S_mid₂, ψ_ext w = 0) →
      (∀ j : Fin m_sph,
        ContinuousOn (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
        Set.InjOn (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
        Set.MapsTo (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4))
          (M₂_ext.carrier \ M₂_ext.bdryCarrier) ∧
        Disjoint (ι₂_ext '' (e_sph j '' (closedCube3 (5 / 4) \ openCube3 (3 / 4))))
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
        (∃ O_j : Set (Fin W₁₁.n → ℝ),
          IsOpen O_j ∧
          O_j ∩ W₁₁.carrier =
            ι₂_ext '' (e_sph j '' (openCube3 (5 / 4) \ closedCube3 (3 / 4)))) ∧
        (∀ x ∈ closedCube3 (3 / 4) \ openCube3 (3 / 4),
          ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ - δ)) ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1,
          ψ_ext (e_sph j x) = QuotientAddGroup.mk c₁) ∧
        (∀ x ∈ closedCube3 (5 / 4) \ openCube3 (5 / 4),
          ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ + δ))) →
      (∀ j₁ j₂ : Fin m_sph, j₁ ≠ j₂ →
        Disjoint (e_sph j₁ '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))
                 (e_sph j₂ '' (closedCube3 (5 / 4) \ openCube3 (3 / 4)))) →
      (∀ w ∈ M₂_ext.carrier, ψ_ext w = QuotientAddGroup.mk c₁ →
        ∃ j : Fin m_sph, ∃ x ∈ closedCube3 1 \ openCube3 1, e_sph j x = w) →
      ContinuousOn γ_mer (Set.Icc (0 : ℝ) 1) →
      γ_mer 0 = γ_mer 1 →
      Set.MapsTo γ_mer (Set.Icc (0 : ℝ) 1) T_mer →
      ¬ IsZHNullhomotopicLoopIn T_mer γ_mer →
      (∀ w₁ : ℝ → (Fin M₁_ext.n → ℝ),
        ContinuousOn w₁ (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ι₁_ext (w₁ t) = ι₂_ext (γ_mer t)) →
        IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (w₁ t)).2)) →
      ∃ Φ_hat₂ : (Fin M₂_ext.n → ℝ) → ℝ × ℝ × AddCircle (1 : ℝ),
        ContinuousOn Φ_hat₂ M₂_ext.carrier ∧
        (∀ w ∈ M₂_ext.carrier,
          (QuotientAddGroup.mk (Φ_hat₂ w).1,
            QuotientAddGroup.mk (Φ_hat₂ w).2.1, (Φ_hat₂ w).2.2) = Φ₁₁' (ι₂_ext w)) ∧
        (∀ γ : ℝ → (Fin M₂_ext.n → ℝ),
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₂_ext.carrier →
          IsZHNullhomotopicLoopIn Set.univ (fun t => (Φ_hat₂ (γ t)).2.2) →
          IsZHNullhomotopicLoopIn M₂_ext.carrier γ) ∧
        IsZHNullhomotopicLoopIn M₂_ext.carrier γ_mer :=
by
  classical
  intro hBrown W₁₁ M₁_ext M₂_ext t₀ ι₁_ext ι₂_ext X₁ X₂ T'_minus T'_plus T_mer S_mid₂
    g'₁_slab g'₁_slab_inv g₂_skel g₂_skel_inv Φ₁₁' Φ₁₁'_inv φ₁ H₁
    r₂ r₃ c₁ δ v_r2₂ v_r3₂ ψ_ext m_sph e_sph γ_mer
    P₁ N_A2
    hr2_lo hr2_r3 hr3_hi hc1_lo hc1_hi hδ_pos hδ_lt
    hMan_W11 _hBdry_W11 _hPre_W11 ht0
    _hMan_M1 hInj_ι1 hInter_X1_M1 hT'm_sub
    _hMan_M2 _hPre_M2 hInj_ι2
    _hComp_X1 hX2_eq hComp_X2 hDisj_X2_r3 hDisj_M2_r2
    hUnion_W11 hInter_X2_M2 hM2_sub_M1 _hNA2_sub_M1 hM1_eq_union
    _hCl_Tmer _hCl_Smid2 _hDisj_Tmer_Smid2 hBdry_M2 hShell_M2
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
    hImg_T'm hφ1_T'm
    hCont_g2 hCont_g2inv hMaps_g2 hMaps_g2inv hLeft_g2 hRight_g2
    hImg_Tmer _hPA_colBox
    hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
    hCont_φ1 hCont_H1 hH1_ends hφ1_refl
    hIncomp_NA2 hCont_ψext hG_ext hψext_Smid2
    he_sph_props he_sph_disj he_sph_cov
    hCont_γmer hClosed_γmer hMaps_γmer _hNotNull_γmer hγmer_φ1_null

  have hOutermost : fc1sOutermostDiskProp :=
    fc1s_brickwork_outermost_disks comb_disk2_square_pl_param

  have hX1_sub_X2 : X₁ ⊆ X₂ := by
    rw [hX2_eq]
    exact Set.subset_union_left

  have hBdry_sub_M2 : M₂_ext.bdryCarrier ⊆ M₂_ext.carrier := by
    intro w hw
    rcases hw with ⟨f, ⟨_, hlen⟩, hw_f⟩
    cases hfl : M₂_ext.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ M₂_ext.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
      exact ⟨t, ht_tets, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_sub hf))⟩

  have hTmer_sub_M2 : T_mer ⊆ M₂_ext.carrier := by
    intro w hw
    apply hBdry_sub_M2
    rw [hBdry_M2]
    exact Or.inl hw

  have hM2_sub_W11 : ι₂_ext '' M₂_ext.carrier ⊆ W₁₁.carrier := by
    intro z hz
    rw [← hUnion_W11]
    exact Or.inl (Or.inr hz)

  have hInj_Φ11 : Set.InjOn Φ₁₁' W₁₁.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    calc w₁ = Φ₁₁'_inv (Φ₁₁' w₁) := (hLeft_Φ11 w₁ hw₁).symm
      _ = Φ₁₁'_inv (Φ₁₁' w₂) := by rw [hEq]
      _ = w₂ := hLeft_Φ11 w₂ hw₂

  have hCont_ι1 : Continuous ι₁_ext := LinearMap.continuous_of_finiteDimensional ι₁_ext
  have hCont_ι2 : Continuous ι₂_ext := LinearMap.continuous_of_finiteDimensional ι₂_ext

  let C_54 : Set R3 := closedCube3 (5 / 4) \ openCube3 (3 / 4)
  let O_54 : Set R3 := openCube3 (5 / 4) \ closedCube3 (3 / 4)

  have hCap_pack_ex : ∀ j : Fin m_sph,
      let f_j := fun x : R3 => Φ₁₁' (ι₂_ext (e_sph j x))
      ∃ pack : Set R3 × Set R3 × ℝ × (R3 → R3) × (R3 → R3),
        (pack.2.2.1 = 3 / 4 ∨ pack.2.2.1 = 5 / 4) ∧
        IsCompact pack.1 ∧
        IsOpen pack.2.1 ∧
        IsOpen (torus3Proj '' pack.2.1) ∧
        Set.InjOn torus3Proj pack.1 ∧
        ContinuousOn pack.2.2.2.1 (closedCube3 1) ∧
        ContinuousOn pack.2.2.2.2 pack.1 ∧
        Set.MapsTo pack.2.2.2.1 (closedCube3 1) pack.1 ∧
        Set.MapsTo pack.2.2.2.2 pack.1 (closedCube3 1) ∧
        (∀ x ∈ closedCube3 1, pack.2.2.2.2 (pack.2.2.2.1 x) = x) ∧
        (∀ y ∈ pack.1, pack.2.2.2.1 (pack.2.2.2.2 y) = y) ∧
        pack.2.2.2.1 '' openCube3 1 = pack.2.1 ∧
        pack.2.2.2.1 '' (closedCube3 1 \ openCube3 1) = pack.1 \ pack.2.1 ∧
        torus3Proj '' (pack.1 \ pack.2.1) =
          f_j '' (closedCube3 pack.2.2.1 \ openCube3 pack.2.2.1) ∧
        f_j '' O_54 ⊆ torus3Proj '' pack.2.1 := by
    intro j
    let f_j : R3 → Torus3 := fun x => Φ₁₁' (ι₂_ext (e_sph j x))
    obtain ⟨hCont_ej, hInj_ej, hMaps_ej, _, ⟨O_j, hOpen_Oj, hInter_Oj⟩, _, _, _⟩ := he_sph_props j
    have hMaps_ej_M2 : Set.MapsTo (e_sph j) C_54 M₂_ext.carrier :=
      fun x hx => (hMaps_ej hx).1
    have hMaps_ιej_W11 : Set.MapsTo (fun x => ι₂_ext (e_sph j x)) C_54 W₁₁.carrier :=
      fun x hx => hM2_sub_W11 ⟨e_sph j x, hMaps_ej_M2 hx, rfl⟩
    have hCont_fj : ContinuousOn f_j C_54 :=
      hCont_Φ11.comp (hCont_ι2.comp_continuousOn hCont_ej) hMaps_ιej_W11
    have hInj_fj : Set.InjOn f_j C_54 := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have hEq_ι : ι₂_ext (e_sph j x₁) = ι₂_ext (e_sph j x₂) :=
        hInj_Φ11 (hMaps_ιej_W11 hx₁) (hMaps_ιej_W11 hx₂) hEq
      have hEq_e : e_sph j x₁ = e_sph j x₂ :=
        hInj_ι2 (hMaps_ej_M2 hx₁) (hMaps_ej_M2 hx₂) hEq_ι
      exact hInj_ej hx₁ hx₂ hEq_e
    have hOpen_fj_O54 : IsOpen (f_j '' O_54) := by
      have hEq_pre : f_j '' O_54 = Φ₁₁'_inv ⁻¹' O_j := by
        ext p
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hz_mem : ι₂_ext (e_sph j x) ∈ O_j ∩ W₁₁.carrier := by
            rw [hInter_Oj]
            exact ⟨e_sph j x, ⟨x, hx, rfl⟩, rfl⟩
          show Φ₁₁'_inv (Φ₁₁' (ι₂_ext (e_sph j x))) ∈ O_j
          rw [hLeft_Φ11 _ hz_mem.2]
          exact hz_mem.1
        · intro hp_pre
          have hz_inter : Φ₁₁'_inv p ∈ O_j ∩ W₁₁.carrier :=
            ⟨hp_pre, hMaps_Φ11inv (Set.mem_univ p)⟩
          rw [hInter_Oj] at hz_inter
          rcases hz_inter with ⟨_, ⟨x, hx, rfl⟩, hEq_z⟩
          refine ⟨x, hx, ?_⟩
          show Φ₁₁' (ι₂_ext (e_sph j x)) = p
          rw [hEq_z]
          exact hRight_Φ11 p
      rw [hEq_pre]
      exact hOpen_Oj.preimage hCont_Φ11inv
    obtain ⟨E_j, U_j, r_j, Bc_j, Bci_j, hSpec_j⟩ :=
      torus3_bicollared_sphere_extended_schoenflies_cap hBrown f_j hCont_fj hInj_fj hOpen_fj_O54
    exact ⟨(E_j, U_j, r_j, Bc_j, Bci_j), hSpec_j⟩

  let E_cap : Fin m_sph → Set R3 := fun j => (Classical.choose (hCap_pack_ex j)).1
  let U_cap : Fin m_sph → Set R3 := fun j => (Classical.choose (hCap_pack_ex j)).2.1
  let r_cap : Fin m_sph → ℝ := fun j => (Classical.choose (hCap_pack_ex j)).2.2.1
  let B_cap : Fin m_sph → R3 → R3 := fun j => (Classical.choose (hCap_pack_ex j)).2.2.2.1
  let B_cap_inv : Fin m_sph → R3 → R3 := fun j => (Classical.choose (hCap_pack_ex j)).2.2.2.2
  have hCap_spec := fun j : Fin m_sph => Classical.choose_spec (hCap_pack_ex j)

  have he_sph_s4 : ∀ j : Fin m_sph,
      ContinuousOn (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
      Set.InjOn (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4)) ∧
      Set.MapsTo (e_sph j) (closedCube3 (5 / 4) \ openCube3 (3 / 4))
        (M₂_ext.carrier \ M₂_ext.bdryCarrier) ∧
      (∀ x ∈ closedCube3 (3 / 4) \ openCube3 (3 / 4),
        ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ - δ)) ∧
      (∀ x ∈ closedCube3 1 \ openCube3 1,
        ψ_ext (e_sph j x) = QuotientAddGroup.mk c₁) ∧
      (∀ x ∈ closedCube3 (5 / 4) \ openCube3 (5 / 4),
        ψ_ext (e_sph j x) = QuotientAddGroup.mk (c₁ + δ)) := by
    intro j
    obtain ⟨h1, h2, h3, _, _, h6, h7, h8⟩ := he_sph_props j
    exact ⟨h1, h2, h3, h6, h7, h8⟩

  obtain ⟨Φ_hat₂, hCont_Φhat2, hLift_Φhat2⟩ :=
    cut2_laminar_balls_capping_homotopy_and_z2_lift
      W₁₁ M₁_ext M₂_ext t₀ ι₁_ext ι₂_ext X₁ X₂ T'_minus T'_plus T_mer S_mid₂
      g'₁_slab g'₁_slab_inv g₂_skel g₂_skel_inv Φ₁₁' Φ₁₁'_inv φ₁ H₁
      r₂ r₃ c₁ δ v_r2₂ v_r3₂ ψ_ext m_sph e_sph
      E_cap U_cap r_cap B_cap B_cap_inv
      hr2_lo hr2_r3 hr3_hi hc1_lo hc1_hi hδ_pos hδ_lt
      hMan_W11 ht0 hInj_ι1 hInter_X1_M1 hT'm_sub hInj_ι2
      hX1_sub_X2 hComp_X2 hDisj_X2_r3 hDisj_M2_r2 hUnion_W11 hInter_X2_M2 hM2_sub_M1
      hBdry_M2 hShell_M2
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
      hImg_T'm hφ1_T'm
      hCont_g2inv hMaps_g2 hMaps_g2inv hLeft_g2
      hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
      hCont_φ1 hCont_H1 hH1_ends
      hCont_ψext hG_ext hψext_Smid2
      he_sph_s4 he_sph_disj he_sph_cov hCap_spec

  have hComp_M1 : IsCompact M₁_ext.carrier := by
    have hComp_simp : ∀ s : Finset (Fin M₁_ext.n), IsCompact (zhSimplexCarrier M₁_ext.n s) := by
      intro s
      have hBox : IsCompact (Set.univ.pi fun _ : Fin M₁_ext.n => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosed_s : IsClosed (zhSimplexCarrier M₁_ext.n s) := by
        have hEq_s : zhSimplexCarrier M₁_ext.n s =
            (⋂ i : Fin M₁_ext.n, {w : Fin M₁_ext.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin M₁_ext.n → ℝ | (∑ i : Fin M₁_ext.n, w i) = 1} ∩
            (⋂ i : Fin M₁_ext.n, {w : Fin M₁_ext.n → ℝ | i ∉ s → w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
          tauto
        rw [hEq_s]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have hEq_i : {w : Fin M₁_ext.n → ℝ | i ∉ s → w i = 0} = Set.univ := by
            ext w
            simp [hi]
          rw [hEq_i]
          exact isClosed_univ
        · have hEq_i : {w : Fin M₁_ext.n → ℝ | i ∉ s → w i = 0} =
              {w : Fin M₁_ext.n → ℝ | w i = 0} := by
            ext w
            simp [hi]
          rw [hEq_i]
          exact isClosed_eq (continuous_apply i) continuous_const
      refine hBox.of_isClosed_subset hClosed_s ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin M₁_ext.n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1
    have hEq_carr : M₁_ext.carrier =
        ⋃ t ∈ M₁_ext.tets.toFinset, zhSimplexCarrier M₁_ext.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq_carr]
    exact M₁_ext.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  let Img₁ : Set (Fin W₁₁.n → ℝ) := ι₁_ext '' M₁_ext.carrier
  haveI : CompactSpace ↥M₁_ext.carrier := isCompact_iff_compactSpace.mp hComp_M1
  let e₁ : ↥M₁_ext.carrier ≃ ↥Img₁ :=
    Equiv.ofBijective
      (fun w => ⟨ι₁_ext w.1, ⟨w.1, w.2, rfl⟩⟩)
      ⟨fun w₁ w₂ h => Subtype.ext (hInj_ι1 w₁.2 w₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, w, hw, hzw⟩ => ⟨⟨w, hw⟩, Subtype.ext hzw⟩⟩
  have hCont_e1 : Continuous ⇑e₁ :=
    (hCont_ι1.comp continuous_subtype_val).subtype_mk (fun w => ⟨w.1, w.2, rfl⟩)
  have hCont_e1_symm : Continuous ⇑e₁.symm :=
    hCont_e1.continuous_symm_of_equiv_compact_to_t2
  let j₁_inv : (Fin W₁₁.n → ℝ) → (Fin M₁_ext.n → ℝ) := fun z =>
    if hz : z ∈ Img₁ then (e₁.symm ⟨z, hz⟩).1 else 0
  have hCont_j1inv : ContinuousOn j₁_inv Img₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : Img₁.domRestrict j₁_inv = fun z : ↥Img₁ => (e₁.symm z).1 := by
      funext ⟨z, hz⟩
      change (if hz' : z ∈ Img₁ then (e₁.symm ⟨z, hz'⟩).1 else 0) = (e₁.symm ⟨z, hz⟩).1
      exact dif_pos hz
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_e1_symm
  have hMaps_j1inv : Set.MapsTo j₁_inv Img₁ M₁_ext.carrier := by
    intro z hz
    dsimp [j₁_inv]
    rw [dif_pos hz]
    exact (e₁.symm ⟨z, hz⟩).2
  have hRight_j1inv : ∀ z ∈ Img₁, ι₁_ext (j₁_inv z) = z := by
    intro z hz
    dsimp [j₁_inv]
    rw [dif_pos hz]
    exact Subtype.ext_iff.mp (e₁.apply_symm_apply ⟨z, hz⟩)

  let j₂₁ : (Fin M₂_ext.n → ℝ) → (Fin M₁_ext.n → ℝ) := fun w => j₁_inv (ι₂_ext w)
  have hMaps_ι2_Img1 : Set.MapsTo ι₂_ext M₂_ext.carrier Img₁ :=
    fun w hw => hM2_sub_M1 ⟨w, hw, rfl⟩
  have hCont_j21 : ContinuousOn j₂₁ M₂_ext.carrier :=
    hCont_j1inv.comp hCont_ι2.continuousOn hMaps_ι2_Img1
  have hMaps_j21 : Set.MapsTo j₂₁ M₂_ext.carrier M₁_ext.carrier :=
    hMaps_j1inv.comp hMaps_ι2_Img1
  have hEq_j21 : ∀ w ∈ M₂_ext.carrier, ι₁_ext (j₂₁ w) = ι₂_ext w :=
    fun w hw => hRight_j1inv (ι₂_ext w) (hMaps_ι2_Img1 hw)

  let I₂ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

  have hReflect_via_φ1 : ∀ γ : ℝ → (Fin M₂_ext.n → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₂_ext.carrier →
      IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (j₂₁ (γ t))).2) →
      IsZHNullhomotopicLoopIn M₂_ext.carrier γ := by
    intro γ hCont_γ hLoop_γ hMaps_γ hNull_φ1
    let γ₁ : ℝ → (Fin M₁_ext.n → ℝ) := fun t => j₂₁ (γ t)
    have hCont_γ1 : ContinuousOn γ₁ (Set.Icc (0 : ℝ) 1) :=
      hCont_j21.comp hCont_γ hMaps_γ
    have hLoop_γ1 : γ₁ 0 = γ₁ 1 := congrArg j₂₁ hLoop_γ
    have hMaps_γ1 : Set.MapsTo γ₁ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier :=
      hMaps_j21.comp hMaps_γ
    obtain ⟨H_M1, w₀_M1, hw₀_M1, hCont_HM1, hMaps_HM1, hPer_HM1, hEnds_HM1⟩ :=
      hφ1_refl γ₁ hCont_γ1 hLoop_γ1 hMaps_γ1 hNull_φ1
    have hNull_Img1 : IsZHNullhomotopicLoopIn Img₁ (ι₂_ext ∘ γ) := by
      refine ⟨fun st => ι₁_ext (H_M1 st), ι₁_ext w₀_M1, ⟨w₀_M1, hw₀_M1, rfl⟩,
        hCont_ι1.comp_continuousOn hCont_HM1, ?_, ?_, ?_⟩
      · intro s hs t ht
        exact ⟨H_M1 (s, t), hMaps_HM1 s hs t ht, rfl⟩
      · intro s hs
        exact congrArg ι₁_ext (hPer_HM1 s hs)
      · intro t ht
        obtain ⟨h0, h1⟩ := hEnds_HM1 t ht
        refine ⟨?_, congrArg ι₁_ext h1⟩
        show ι₁_ext (H_M1 (0, t)) = ι₂_ext (γ t)
        rw [h0]
        exact hEq_j21 (γ t) (hMaps_γ ht)
    exact cut2_annulus_collar_outermost_disk_sweep hOutermost
      W₁₁ M₁_ext M₂_ext ι₁_ext ι₂_ext X₂ T_mer g₂_skel g₂_skel_inv
      hInj_ι2 hComp_X2 hInter_X2_M2 hM1_eq_union
      hCont_g2 hCont_g2inv hMaps_g2 hMaps_g2inv hLeft_g2 hRight_g2 hImg_Tmer
      hIncomp_NA2 γ hCont_γ hLoop_γ hMaps_γ hNull_Img1

  refine ⟨Φ_hat₂, hCont_Φhat2, hLift_Φhat2, ?_, ?_⟩
  · intro γ hCont_γ hLoop_γ hMaps_γ hNull_z
    obtain ⟨H_z, q₀, _, hCont_Hz, _, hPer_Hz, hEnds_Hz⟩ := hNull_z
    let A_lo : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let A_hi : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    let K₁_fn : ℝ × ℝ → wtTorus2 := fun st => (H₁ (1 - 2 * st.1, j₂₁ (γ st.2))).2
    let K₂_fn : ℝ × ℝ → wtTorus2 := fun st =>
      (QuotientAddGroup.mk ((2 - 2 * st.1) * (Φ_hat₂ (γ st.2)).2.1),
       H_z (2 * st.1 - 1, st.2))
    let K_wt : ℝ × ℝ → wtTorus2 := fun st => if st.1 ≤ 1 / 2 then K₁_fn st else K₂_fn st
    have hMatch_mid : ∀ t ∈ Set.Icc (0 : ℝ) 1, K₁_fn (1 / 2, t) = K₂_fn (1 / 2, t) := by
      intro t ht
      have hw_M2 : γ t ∈ M₂_ext.carrier := hMaps_γ ht
      have hw_M1 : j₂₁ (γ t) ∈ M₁_ext.carrier := hMaps_j21 hw_M2
      have hH1_0 : (H₁ (0, j₂₁ (γ t))).2 = (Φ₁₁' (ι₂_ext (γ t))).2 := by
        have h := congrArg Prod.snd (hH1_ends (j₂₁ (γ t)) hw_M1).1
        dsimp at h
        rw [hEq_j21 (γ t) hw_M2] at h
        exact h
      have hLift_2 : (QuotientAddGroup.mk (Φ_hat₂ (γ t)).2.1, (Φ_hat₂ (γ t)).2.2) =
          (Φ₁₁' (ι₂_ext (γ t))).2 :=
        congrArg Prod.snd (hLift_Φhat2 (γ t) hw_M2)
      dsimp [K₁_fn, K₂_fn]
      have h12_a : (1 : ℝ) - 2 * (1 / 2 : ℝ) = 0 := by norm_num
      have h12_b : ((2 : ℝ) - 2 * (1 / 2 : ℝ)) * (Φ_hat₂ (γ t)).2.1 = (Φ_hat₂ (γ t)).2.1 := by
        ring
      have h12_c : (2 : ℝ) * (1 / 2 : ℝ) - 1 = 0 := by norm_num
      rw [h12_a, hH1_0, h12_b, h12_c, (hEnds_Hz t ht).1, hLift_2]
    have hNull_φ1 : IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (j₂₁ (γ t))).2) := by
      refine ⟨K_wt, (0, q₀), Set.mem_univ _, ?_, fun _ _ _ _ => Set.mem_univ _, ?_, ?_⟩
      · have hUnion_I2 : I₂ = A_lo ∪ A_hi := by
          ext ⟨s, t⟩
          simp only [I₂, A_lo, A_hi, Set.mem_prod, Set.mem_Icc, Set.mem_union]
          constructor
          · rintro ⟨⟨hs0, hs1⟩, ht⟩
            by_cases hs : s ≤ 1 / 2
            · exact Or.inl ⟨⟨hs0, hs⟩, ht⟩
            · exact Or.inr ⟨⟨le_of_not_ge hs, hs1⟩, ht⟩
          · rintro (⟨⟨hs0, hs12⟩, ht⟩ | ⟨⟨hs12, hs1⟩, ht⟩)
            · exact ⟨⟨hs0, by linarith⟩, ht⟩
            · exact ⟨⟨by linarith, hs1⟩, ht⟩
        change ContinuousOn K_wt I₂
        rw [hUnion_I2]
        refine ContinuousOn.union_of_isClosed ?_ ?_
          (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
        · have hCont_arg1 : ContinuousOn (fun st : ℝ × ℝ => (1 - 2 * st.1, j₂₁ (γ st.2))) A_lo :=
            (continuousOn_const.sub (continuousOn_const.mul continuous_fst.continuousOn)).prodMk
              ((hCont_j21.comp hCont_γ hMaps_γ).comp continuous_snd.continuousOn
                (fun _ hst => hst.2))
          have hMaps_arg1 : Set.MapsTo (fun st : ℝ × ℝ => (1 - 2 * st.1, j₂₁ (γ st.2)))
              A_lo (Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier) := by
            rintro ⟨s, t⟩ ⟨⟨hs0, hs12⟩, ht⟩
            exact ⟨⟨by linarith, by linarith⟩, hMaps_j21 (hMaps_γ ht)⟩
          have hCont_K1 : ContinuousOn K₁_fn A_lo :=
            continuous_snd.comp_continuousOn (hCont_H1.comp hCont_arg1 hMaps_arg1)
          refine hCont_K1.congr ?_
          rintro ⟨s, t⟩ ⟨⟨_, hs12⟩, _⟩
          exact if_pos hs12
        · have hCont_hat_snd : ContinuousOn (fun st : ℝ × ℝ => Φ_hat₂ (γ st.2)) A_hi :=
            (hCont_Φhat2.comp hCont_γ hMaps_γ).comp continuous_snd.continuousOn
              (fun _ hst => hst.2)
          have hCont_r : ContinuousOn
              (fun st : ℝ × ℝ => (2 - 2 * st.1) * (Φ_hat₂ (γ st.2)).2.1) A_hi :=
            (continuousOn_const.sub (continuousOn_const.mul continuous_fst.continuousOn)).mul
              (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hCont_hat_snd))
          have hCont_q1 : ContinuousOn
              (fun st : ℝ × ℝ =>
                (QuotientAddGroup.mk ((2 - 2 * st.1) * (Φ_hat₂ (γ st.2)).2.1) : AddCircle (1 : ℝ)))
              A_hi :=
            (continuous_quot_mk : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))).comp_continuousOn
              hCont_r
          have hCont_arg2 : ContinuousOn (fun st : ℝ × ℝ => (2 * st.1 - 1, st.2)) A_hi :=
            ((continuousOn_const.mul continuous_fst.continuousOn).sub continuousOn_const).prodMk
              continuous_snd.continuousOn
          have hMaps_arg2 : Set.MapsTo (fun st : ℝ × ℝ => (2 * st.1 - 1, st.2)) A_hi I₂ := by
            rintro ⟨s, t⟩ ⟨⟨hs12, hs1⟩, ht⟩
            exact ⟨⟨by linarith, by linarith⟩, ht⟩
          have hCont_K2 : ContinuousOn K₂_fn A_hi :=
            hCont_q1.prodMk (hCont_Hz.comp hCont_arg2 hMaps_arg2)
          refine hCont_K2.congr ?_
          rintro ⟨s, t⟩ ⟨⟨hs12, _⟩, ht⟩
          dsimp [K_wt]
          split_ifs with hle
          · have hs_eq : s = 1 / 2 := le_antisymm hle hs12
            subst hs_eq
            exact hMatch_mid t ht
          · rfl
      · intro s hs
        dsimp [K_wt, K₁_fn, K₂_fn]
        split_ifs with hle
        · rw [hLoop_γ]
        · have hs' : 2 * s - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          rw [hLoop_γ, hPer_Hz (2 * s - 1) hs']
      · intro t ht
        constructor
        · dsimp [K_wt, K₁_fn]
          rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have h0 : (1 : ℝ) - 2 * 0 = 1 := by norm_num
          rw [h0, (hH1_ends (j₂₁ (γ t)) (hMaps_j21 (hMaps_γ ht))).2]
        · dsimp [K_wt, K₂_fn]
          rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
          have h1a : ((2 : ℝ) - 2 * 1) * (Φ_hat₂ (γ t)).2.1 = 0 := by ring
          have h1b : (2 : ℝ) * 1 - 1 = 1 := by norm_num
          rw [h1a, QuotientAddGroup.mk_zero, h1b, (hEnds_Hz t ht).2]
    exact hReflect_via_φ1 γ hCont_γ hLoop_γ hMaps_γ hNull_φ1
  · have hMaps_γmer_M2 : Set.MapsTo γ_mer (Set.Icc (0 : ℝ) 1) M₂_ext.carrier :=
      fun t ht => hTmer_sub_M2 (hMaps_γmer ht)
    have hNull_mer_φ1 : IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (j₂₁ (γ_mer t))).2) :=
      hγmer_φ1_null (fun t => j₂₁ (γ_mer t))
        (hCont_j21.comp hCont_γmer hMaps_γmer_M2)
        (fun t ht => hEq_j21 (γ_mer t) (hMaps_γmer_M2 ht))
    exact hReflect_via_φ1 γ_mer hCont_γmer hClosed_γmer hMaps_γmer_M2 hNull_mer_φ1


theorem comb_proper_annulus_cut_and_meridian_nullhomotopy : ∀ (W₁₁ M₁_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus S_mid₁ : Set (Fin M₁_ext.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (g'₁_slab_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (Φ₁₁' : (Fin W₁₁.n → ℝ) → Torus3)
      (Φ₁₁'_inv : Torus3 → (Fin W₁₁.n → ℝ))
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (H₁ : ℝ × (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ : ℝ)
      (v_r2₁ v_r3₁ : Fin 4 → Fin M₁_ext.n),
      let P₁ := torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ 1 / 8 ≤ |x 0|}
      let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
      let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
      3 / 8 < r₂ →
      r₂ < r₃ →
      r₃ < 1 / 2 →
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₁_ext →
      IsPreconnected M₁_ext.carrier →
      Set.InjOn ι₁_ext M₁_ext.carrier →
      IsCompact X₁ →
      Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) →
      ι₁_ext '' M₁_ext.carrier =
        W₁₁.carrier \ (X₁ \ (ι₁_ext '' (T'_minus ∪ T'_plus)) ∪
          zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      Disjoint (ι₁_ext '' M₁_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      X₁ ∩ (ι₁_ext '' M₁_ext.carrier) = ι₁_ext '' (T'_minus ∪ T'_plus) →
      IsClosed T'_minus →
      IsClosed T'_plus →
      IsClosed S_mid₁ →
      Disjoint T'_minus T'_plus →
      Disjoint T'_minus S_mid₁ →
      Disjoint T'_plus S_mid₁ →
      M₁_ext.bdryCarrier = T'_minus ∪ T'_plus ∪ S_mid₁ →
      wtHasOuterShell12 W₁₁ M₁_ext t₀ ι₁_ext S_mid₁ r₂ r₃ v_r2₁ v_r3₁ →
      ContinuousOn g'₁_slab X₁ →
      ContinuousOn g'₁_slab_inv P₁ →
      Set.MapsTo g'₁_slab X₁ P₁ →
      Set.MapsTo g'₁_slab_inv P₁ X₁ →
      (∀ w ∈ X₁, g'₁_slab_inv (g'₁_slab w) = w) →
      (∀ q ∈ P₁, g'₁_slab (g'₁_slab_inv q) = q) →
      g'₁_slab '' (ι₁_ext '' T'_minus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = -(1 / 8 : ℝ)} →
      g'₁_slab '' (ι₁_ext '' T'_plus) =
        torus3Proj '' {x : R3 | x ∈ closedCube3 (1 / 2) ∧ x 0 = (1 / 8 : ℝ)} →
      IsZHChartPAOn B_slab_neg (g'₁_slab_inv ∘ torus3Proj) →
      IsZHChartPAOn B_slab_pos (g'₁_slab_inv ∘ torus3Proj) →
      ContinuousOn Φ₁₁' W₁₁.carrier →
      Continuous Φ₁₁'_inv →
      Set.MapsTo Φ₁₁'_inv Set.univ W₁₁.carrier →
      (∀ w ∈ W₁₁.carrier, Φ₁₁'_inv (Φ₁₁' w) = w) →
      (∀ p : Torus3, Φ₁₁' (Φ₁₁'_inv p) = p) →
      ContinuousOn φ₁ M₁_ext.carrier →
      ContinuousOn H₁ (Set.Icc (0 : ℝ) 1 ×ˢ M₁_ext.carrier) →
      (∀ w ∈ M₁_ext.carrier,
        (QuotientAddGroup.mk (H₁ (0, w)).1, (H₁ (0, w)).2) = Φ₁₁' (ι₁_ext w) ∧
        H₁ (1, w) = φ₁ w) →
      (∀ w ∈ T'_minus,
        (φ₁ w).1 = -(1 / 8 : ℝ) ∧
        (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w)) →
      (∀ w ∈ T'_plus,
        (φ₁ w).1 = (1 / 8 : ℝ) ∧
        (QuotientAddGroup.mk (φ₁ w).1, (φ₁ w).2) = g'₁_slab (ι₁_ext w)) →
      (∀ w ∈ M₁_ext.carrier,
        ι₁_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃ → φ₁ w = (0, 0)) →
      (∀ t ∈ M₁_ext.tets,
        ∃ A_t : R3 →ᵃ[ℝ] R3,
          (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, ‖A_t u - A_t v‖ < 1 / 16) ∧
          ∀ u ∈ stdTetSet3,
            let y := A_t u
            φ₁ (zhStdTetEmbed M₁_ext.n t u) =
              (y 0, (QuotientAddGroup.mk (y 1), QuotientAddGroup.mk (y 2)))) →
      (∀ γ : ℝ → (Fin M₁_ext.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier →
        IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (γ t)).2) →
        IsZHNullhomotopicLoopIn M₁_ext.carrier γ) →
      BrownSchoenflies3DProp →
      ZHCombLoopDiskProp →
      ∃ (M₂_ext : ZHCombMan3)
        (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (X₂ : Set (Fin W₁₁.n → ℝ))
        (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
        (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
        (g₂_skel : (Fin W₁₁.n → ℝ) → Torus3)
        (g₂_skel_inv : Torus3 → (Fin W₁₁.n → ℝ))
        (Φ_hat₂ : (Fin M₂_ext.n → ℝ) → ℝ × ℝ × AddCircle (1 : ℝ))
        (γ_mer : ℝ → (Fin M₂_ext.n → ℝ)),
        IsZHOrientablePLMan3 M₂_ext ∧
        IsPreconnected M₂_ext.carrier ∧
        Set.InjOn ι₂_ext M₂_ext.carrier ∧
        IsCompact X₂ ∧
        Disjoint X₂ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) ∧
        Disjoint (ι₂_ext '' M₂_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) ∧
        X₂ ∪ (ι₂_ext '' M₂_ext.carrier) ∪
          (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₂) = W₁₁.carrier ∧
        X₂ ∩ (ι₂_ext '' M₂_ext.carrier) = ι₂_ext '' T_mer ∧
        IsClosed T_mer ∧
        IsClosed S_mid₂ ∧
        Disjoint T_mer S_mid₂ ∧
        M₂_ext.bdryCarrier = T_mer ∪ S_mid₂ ∧
        wtHasOuterShell12 W₁₁ M₂_ext t₀ ι₂_ext S_mid₂ r₂ r₃ v_r2₂ v_r3₂ ∧
        ContinuousOn g₂_skel X₂ ∧
        ContinuousOn g₂_skel_inv wtCutP12 ∧
        Set.MapsTo g₂_skel X₂ wtCutP12 ∧
        Set.MapsTo g₂_skel_inv wtCutP12 X₂ ∧
        (∀ w ∈ X₂, g₂_skel_inv (g₂_skel w) = w) ∧
        (∀ q ∈ wtCutP12, g₂_skel (g₂_skel_inv q) = q) ∧
        g₂_skel '' (ι₂_ext '' T_mer) = wtCutTmerModel ∧
        (∀ k : Fin 4, IsZHChartPAOn (wtColBox k) (g₂_skel_inv ∘ torus3Proj)) ∧
        ContinuousOn Φ_hat₂ M₂_ext.carrier ∧
        (∀ w ∈ M₂_ext.carrier,
          (QuotientAddGroup.mk (Φ_hat₂ w).1,
            QuotientAddGroup.mk (Φ_hat₂ w).2.1, (Φ_hat₂ w).2.2) = Φ₁₁' (ι₂_ext w)) ∧
        (∀ γ : ℝ → (Fin M₂_ext.n → ℝ),
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₂_ext.carrier →
          IsZHNullhomotopicLoopIn Set.univ (fun t => (Φ_hat₂ (γ t)).2.2) →
          IsZHNullhomotopicLoopIn M₂_ext.carrier γ) ∧
        ContinuousOn γ_mer (Set.Icc (0 : ℝ) 1) ∧
        γ_mer 0 = γ_mer 1 ∧
        Set.MapsTo γ_mer (Set.Icc (0 : ℝ) 1) T_mer ∧
        IsZHNullhomotopicLoopIn M₂_ext.carrier γ_mer ∧
        ¬ IsZHNullhomotopicLoopIn T_mer γ_mer :=
by
  classical
  intro W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus S_mid₁
    g'₁_slab g'₁_slab_inv Φ₁₁' Φ₁₁'_inv φ₁ H₁ r₂ r₃ v_r2₁ v_r3₁
    P₁ B_slab_neg B_slab_pos
    hr2_lo hr2_r3 hr3_hi
    hMan_W11 hBdry_W11 hPre_W11 ht0
    hMan_M1 hPre_M1 hInj_ι1
    hComp_X1 hDisj_X1_r3 hImg_M1 hDisj_M1_r2 hInter_X1_M1
    hCl_T'm hCl_T'p hCl_Smid1 hDisj_T'm_T'p hDisj_T'm_Smid1 hDisj_T'p_Smid1
    hBdry_M1 hShell_M1
    hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
    hImg_T'm hImg_T'p hPA_neg hPA_pos
    hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
    hCont_φ1 hCont_H1 hH1_ends hφ1_T'm hφ1_T'p hφ1_r3 hφ1_aff hφ1_refl
    hBrown hLoop

  have hDiskParam : CombDisk2SquareParamProp := comb_disk2_square_pl_param
  have hArr := arrangement_face_poset_barycenters_and_carrier_bij
  have hPoly := poly_cell_partition_restriction_and_pullback
  have hEquiv : ∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K :=
    fc1_comb_links_iff_orientable_pl_man3 hDiskParam

  have hBdry_sub_M1 : M₁_ext.bdryCarrier ⊆ M₁_ext.carrier := by
    intro w hw
    rcases hw with ⟨f, ⟨_, hlen⟩, hw_f⟩
    cases hfl : M₁_ext.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ M₁_ext.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
      exact ⟨t, ht_tets, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_sub hf))⟩

  have hT'm_sub : T'_minus ⊆ M₁_ext.carrier := by
    intro w hw
    apply hBdry_sub_M1
    rw [hBdry_M1]
    exact Or.inl (Or.inl hw)

  obtain ⟨K₀, ι_K₀, T_K0_m, T_K0_p, S_mid_0, v_r2_0, v_r3_0, c₁,
      X₀_init, ψ_init, y₂_init, hX1_sub, hSlice_0⟩ :=
    cut2_pa_ray_clopen_and_initial_proper_slice hEquiv hArr
      W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus S_mid₁
      g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ v_r2₁ v_r3₁
      hr2_lo hr2_r3 hr3_hi
      hMan_W11 hBdry_W11 hPre_W11 ht0
      hMan_M1 hPre_M1 hInj_ι1
      hComp_X1 hDisj_X1_r3 hImg_M1 hDisj_M1_r2 hInter_X1_M1
      hCl_T'm hCl_T'p hCl_Smid1 hDisj_T'm_T'p hDisj_T'm_Smid1 hDisj_T'p_Smid1
      hBdry_M1 hShell_M1
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
      hImg_T'm hImg_T'p hPA_neg hPA_pos
      hCont_φ1 hφ1_T'm hφ1_T'p hφ1_r3 hφ1_aff hφ1_refl

  have hc1_lo : 3 / 8 < c₁ := hSlice_0.2.2.2.1
  have hc1_hi : c₁ < 7 / 16 := hSlice_0.2.2.2.2.1

  have hDescent : ∀ m : ℕ,
      ∀ (K : ZHCombMan3)
        (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_K_m T_K_p S_mid_K : Set (Fin K.n → ℝ))
        (v_r2_K v_r3_K : Fin 4 → Fin K.n)
        (X₀ : Finset (Fin K.n))
        (ψ_K y₂_K : (Fin K.n → ℝ) → AddCircle (1 : ℝ)),
        IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
          K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K →
        cut2CompMeasure K X₀ = m →
        ∃ (K_t : ZHCombMan3)
          (ι_Kt : (Fin K_t.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (T_Kt_m T_Kt_p S_mid_t : Set (Fin K_t.n → ℝ))
          (v_r2_t v_r3_t : Fin 4 → Fin K_t.n)
          (X₀_t : Finset (Fin K_t.n))
          (ψ_t y₂_t : (Fin K_t.n → ℝ) → AddCircle (1 : ℝ)),
          IsCut2ProperSlice W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
            K_t ι_Kt T_Kt_m T_Kt_p S_mid_t v_r2_t v_r3_t X₀_t ψ_t y₂_t ∧
          cut2CompMeasure K_t X₀_t = 0 := by
    intro m
    refine Nat.strongRecOn m ?_
    intro n ih K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice_K hMeas
    by_cases hPos : 0 < cut2CompMeasure K X₀
    · obtain ⟨C_star, σ_attach, α_mid, E_box, hHandle⟩ :=
        cut2_safe_2handle_extraction_via_prism_push hLoop hDiskParam hEquiv hArr hPoly
          W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁
          hMan_W11 hBdry_W11 ht0 hMan_M1 hInj_ι1 hImg_M1 hDisj_M1_r2 hInter_X1_M1 hDisj_T'm_T'p
          hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1 hImg_T'm hImg_T'p
          K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K hSlice_K hPos
      obtain ⟨K', ι_K', T_K'_m, T_K'_p, S_mid_K', v_r2_K', v_r3_K',
          X₀', ψ_K', y₂_K', hSlice_K', hLt⟩ :=
        cut2_arrangement_2handle_compression_descent hDiskParam hEquiv hArr
          W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁
          hMan_W11 hBdry_W11 ht0 hMan_M1 hInj_ι1 hInter_X1_M1 hDisj_T'm_T'p
          hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1 hImg_T'm hImg_T'p
          K ι_K T_K_m T_K_p S_mid_K v_r2_K v_r3_K X₀ ψ_K y₂_K C_star σ_attach α_mid E_box
          hSlice_K hHandle
      have hLt_n : cut2CompMeasure K' X₀' < n := by
        rwa [← hMeas]
      exact ih (cut2CompMeasure K' X₀') hLt_n
        K' ι_K' T_K'_m T_K'_p S_mid_K' v_r2_K' v_r3_K' X₀' ψ_K' y₂_K' hSlice_K' rfl
    · exact ⟨K, ι_K, T_K_m, T_K_p, S_mid_K, v_r2_K, v_r3_K, X₀, ψ_K, y₂_K,
        hSlice_K, Nat.eq_zero_of_not_pos hPos⟩

  obtain ⟨K_t, ι_Kt, T_Kt_m, T_Kt_p, S_mid_t, v_r2_t, v_r3_t,
      X₀_t, ψ_t, y₂_t, hSlice_t, hZero_t⟩ :=
    hDescent (cut2CompMeasure K₀ X₀_init)
      K₀ ι_K₀ T_K0_m T_K0_p S_mid_0 v_r2_0 v_r3_0 X₀_init ψ_init y₂_init hSlice_0 rfl

  obtain ⟨M₂_ext, ι₂_ext, X₂, T_mer, S_mid₂, v_r2₂, v_r3₂, g₂_skel, g₂_skel_inv,
      δ, ψ_ext, m_sph, e_sph, γ_mer,
      hδ_pos, hδ_lt, hFC1_M2, hPre_M2, hInj_ι2,
      hComp_X2, hDisj_X2_r3, hDisj_M2_r2, hUnion_W11, hInter_X2_M2,
      hX2_eq, hM2_sub_M1, hNA2_sub_M1, hM1_eq_union,
      hCl_Tmer, hCl_Smid2, hDisj_Tmer_Smid2, hBdry_M2, hShell_M2,
      hCont_g2, hCont_g2inv, hMaps_g2, hMaps_g2inv, hLeft_g2, hRight_g2,
      hImg_Tmer, hPA_colBox, hIncomp_NA2,
      hCont_ψext, hG_ext, hψext_Smid2,
      hCont_γmer, hClosed_γmer, hMaps_γmer, hNotNull_γmer, hγmer_φ1_null,
      he_sph_props, he_sph_disj, he_sph_cov⟩ :=
    cut2_annulus_excision_and_collar_charts_maps_to hDiskParam hEquiv hArr hPoly
      W₁₁ M₁_ext K_t t₀ ι₁_ext ι_Kt X₁ T'_minus T'_plus T_Kt_m T_Kt_p S_mid_t
      g'₁_slab g'₁_slab_inv φ₁ r₂ r₃ c₁ v_r2_t v_r3_t X₀_t ψ_t y₂_t
      hMan_W11 hBdry_W11 ht0 hMan_M1 hInj_ι1 hComp_X1 hX1_sub
      hImg_M1 hDisj_M1_r2 hInter_X1_M1 hDisj_T'm_T'p
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
      hImg_T'm hImg_T'p hPA_neg hPA_pos
      hCont_φ1 hφ1_r3 hφ1_aff
      hSlice_t hZero_t

  have hMan_M2 : IsZHOrientablePLMan3 M₂_ext := (hEquiv M₂_ext).mpr hFC1_M2

  have hBdry_sub_M2 : M₂_ext.bdryCarrier ⊆ M₂_ext.carrier := by
    intro w hw
    rcases hw with ⟨f, ⟨_, hlen⟩, hw_f⟩
    cases hfl : M₂_ext.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil =>
      rw [hfl] at hlen
      contradiction
    | cons t rest =>
      have ht_mem : t ∈ M₂_ext.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
        rw [hfl]
        exact List.mem_cons_self
      obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
      have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
      exact ⟨t, ht_tets, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_sub hf))⟩

  have hTmer_sub_M2 : T_mer ⊆ M₂_ext.carrier := by
    intro w hw
    apply hBdry_sub_M2
    rw [hBdry_M2]
    exact Or.inl hw

  have hComp_M1 : IsCompact M₁_ext.carrier := by
    have hComp_simp : ∀ s : Finset (Fin M₁_ext.n), IsCompact (zhSimplexCarrier M₁_ext.n s) := by
      intro s
      have hBox : IsCompact (Set.univ.pi fun _ : Fin M₁_ext.n => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosed_s : IsClosed (zhSimplexCarrier M₁_ext.n s) := by
        have hEq_s : zhSimplexCarrier M₁_ext.n s =
            (⋂ i : Fin M₁_ext.n, {w : Fin M₁_ext.n → ℝ | 0 ≤ w i}) ∩
            {w : Fin M₁_ext.n → ℝ | (∑ i : Fin M₁_ext.n, w i) = 1} ∩
            (⋂ i : Fin M₁_ext.n, {w : Fin M₁_ext.n → ℝ | i ∉ s → w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
          tauto
        rw [hEq_s]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ s
        · have hEq_i : {w : Fin M₁_ext.n → ℝ | i ∉ s → w i = 0} = Set.univ := by
            ext w
            simp [hi]
          rw [hEq_i]
          exact isClosed_univ
        · have hEq_i : {w : Fin M₁_ext.n → ℝ | i ∉ s → w i = 0} =
              {w : Fin M₁_ext.n → ℝ | w i = 0} := by
            ext w
            simp [hi]
          rw [hEq_i]
          exact isClosed_eq (continuous_apply i) continuous_const
      refine hBox.of_isClosed_subset hClosed_s ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin M₁_ext.n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2.1
    have hEq_carr : M₁_ext.carrier =
        ⋃ t ∈ M₁_ext.tets.toFinset, zhSimplexCarrier M₁_ext.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq_carr]
    exact M₁_ext.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  have hCont_ι1 : Continuous ι₁_ext := LinearMap.continuous_of_finiteDimensional ι₁_ext
  have hCont_ι2 : Continuous ι₂_ext := LinearMap.continuous_of_finiteDimensional ι₂_ext

  let Img₁ : Set (Fin W₁₁.n → ℝ) := ι₁_ext '' M₁_ext.carrier
  haveI : CompactSpace ↥M₁_ext.carrier := isCompact_iff_compactSpace.mp hComp_M1
  let e₁ : ↥M₁_ext.carrier ≃ ↥Img₁ :=
    Equiv.ofBijective
      (fun w => ⟨ι₁_ext w.1, ⟨w.1, w.2, rfl⟩⟩)
      ⟨fun w₁ w₂ h => Subtype.ext (hInj_ι1 w₁.2 w₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, w, hw, hzw⟩ => ⟨⟨w, hw⟩, Subtype.ext hzw⟩⟩
  have hCont_e1 : Continuous ⇑e₁ :=
    (hCont_ι1.comp continuous_subtype_val).subtype_mk (fun w => ⟨w.1, w.2, rfl⟩)
  have hCont_e1_symm : Continuous ⇑e₁.symm :=
    hCont_e1.continuous_symm_of_equiv_compact_to_t2
  let j₁_inv : (Fin W₁₁.n → ℝ) → (Fin M₁_ext.n → ℝ) := fun z =>
    if hz : z ∈ Img₁ then (e₁.symm ⟨z, hz⟩).1 else 0
  have hCont_j1inv : ContinuousOn j₁_inv Img₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : Img₁.domRestrict j₁_inv = fun z : ↥Img₁ => (e₁.symm z).1 := by
      funext ⟨z, hz⟩
      change (if hz' : z ∈ Img₁ then (e₁.symm ⟨z, hz'⟩).1 else 0) = (e₁.symm ⟨z, hz⟩).1
      exact dif_pos hz
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_e1_symm
  have hMaps_j1inv : Set.MapsTo j₁_inv Img₁ M₁_ext.carrier := by
    intro z hz
    dsimp [j₁_inv]
    rw [dif_pos hz]
    exact (e₁.symm ⟨z, hz⟩).2
  have hRight_j1inv : ∀ z ∈ Img₁, ι₁_ext (j₁_inv z) = z := by
    intro z hz
    dsimp [j₁_inv]
    rw [dif_pos hz]
    exact Subtype.ext_iff.mp (e₁.apply_symm_apply ⟨z, hz⟩)
  have hLeft_j1inv : ∀ w ∈ M₁_ext.carrier, j₁_inv (ι₁_ext w) = w := by
    intro w hw
    have hz : ι₁_ext w ∈ Img₁ := ⟨w, hw, rfl⟩
    exact hInj_ι1 (hMaps_j1inv hz) hw (hRight_j1inv (ι₁_ext w) hz)

  let φ₁_norm : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2 := fun w => φ₁ (j₁_inv (ι₁_ext w))
  have hφ1norm_eq : ∀ w ∈ M₁_ext.carrier, φ₁_norm w = φ₁ w :=
    fun w hw => congrArg φ₁ (hLeft_j1inv w hw)

  have hφ1norm_T'm : ∀ w ∈ T'_minus,
      (φ₁_norm w).1 = -(1 / 8 : ℝ) ∧
      (QuotientAddGroup.mk (φ₁_norm w).1, (φ₁_norm w).2) = g'₁_slab (ι₁_ext w) := by
    intro w hw
    rw [hφ1norm_eq w (hT'm_sub hw)]
    exact hφ1_T'm w hw

  have hCont_φ1norm : ContinuousOn φ₁_norm M₁_ext.carrier :=
    hCont_φ1.congr hφ1norm_eq

  have hH1_ends_norm : ∀ w ∈ M₁_ext.carrier,
      (QuotientAddGroup.mk (H₁ (0, w)).1, (H₁ (0, w)).2) = Φ₁₁' (ι₁_ext w) ∧
      H₁ (1, w) = φ₁_norm w := by
    intro w hw
    rw [hφ1norm_eq w hw]
    exact hH1_ends w hw

  have hφ1norm_refl : ∀ γ : ℝ → (Fin M₁_ext.n → ℝ),
      ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
      γ 0 = γ 1 →
      Set.MapsTo γ (Set.Icc (0 : ℝ) 1) M₁_ext.carrier →
      IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁_norm (γ t)).2) →
      IsZHNullhomotopicLoopIn M₁_ext.carrier γ := by
    intro γ hCont_γ hClosed_γ hMaps_γ hNull_norm
    rcases hNull_norm with ⟨H_u, p₀, hp₀, hCont_Hu, hMaps_Hu, hPer_Hu, hEnds_Hu⟩
    have hNull_orig : IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁ (γ t)).2) := by
      refine ⟨H_u, p₀, hp₀, hCont_Hu, hMaps_Hu, hPer_Hu, fun t ht => ?_⟩
      obtain ⟨h0, h1⟩ := hEnds_Hu t ht
      refine ⟨?_, h1⟩
      rw [h0]
      dsimp only
      rw [hφ1norm_eq (γ t) (hMaps_γ ht)]
    exact hφ1_refl γ hCont_γ hClosed_γ hMaps_γ hNull_orig

  have hG_ext_norm : ∃ G_ext : ℝ × (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ),
      ContinuousOn G_ext (Set.Icc (0 : ℝ) 1 ×ˢ M₂_ext.carrier) ∧
      (∀ w ∈ M₂_ext.carrier, ∀ w₁ ∈ M₁_ext.carrier,
        ι₂_ext w = ι₁_ext w₁ → G_ext (0, w) = (φ₁_norm w₁).2.1) ∧
      (∀ w ∈ M₂_ext.carrier, G_ext (1, w) = ψ_ext w) := by
    rcases hG_ext with ⟨G_ext, hCont_G, hG0, hG1⟩
    refine ⟨G_ext, hCont_G, ?_, hG1⟩
    intro w hw w₁ hw₁ hEq_w
    rw [hφ1norm_eq w₁ hw₁]
    exact hG0 w hw w₁ hw₁ hEq_w

  have hγmer_φ1norm_null : ∀ w₁ : ℝ → (Fin M₁_ext.n → ℝ),
      ContinuousOn w₁ (Set.Icc (0 : ℝ) 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ι₁_ext (w₁ t) = ι₂_ext (γ_mer t)) →
      IsZHNullhomotopicLoopIn Set.univ (fun t => (φ₁_norm (w₁ t)).2) := by
    have hMaps_γmer_Img1 : Set.MapsTo (fun t => ι₂_ext (γ_mer t)) (Set.Icc (0 : ℝ) 1) Img₁ :=
      fun t ht => hM2_sub_M1 ⟨γ_mer t, hTmer_sub_M2 (hMaps_γmer ht), rfl⟩
    let w₁_0 : ℝ → (Fin M₁_ext.n → ℝ) := fun t => j₁_inv (ι₂_ext (γ_mer t))
    have hCont_w10 : ContinuousOn w₁_0 (Set.Icc (0 : ℝ) 1) :=
      hCont_j1inv.comp (hCont_ι2.comp_continuousOn hCont_γmer) hMaps_γmer_Img1
    have hMaps_w10 : Set.MapsTo w₁_0 (Set.Icc (0 : ℝ) 1) M₁_ext.carrier :=
      hMaps_j1inv.comp hMaps_γmer_Img1
    have hLift_w10 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ι₁_ext (w₁_0 t) = ι₂_ext (γ_mer t) :=
      fun t ht => hRight_j1inv (ι₂_ext (γ_mer t)) (hMaps_γmer_Img1 ht)
    obtain ⟨H_m, q_m, hq_m, hCont_Hm, hMaps_Hm, hPer_Hm, hEnds_Hm⟩ :=
      hγmer_φ1_null w₁_0 hCont_w10 hMaps_w10 hLift_w10
    intro w₁ _hCont_w1 hLift_w1
    refine ⟨H_m, q_m, hq_m, hCont_Hm, hMaps_Hm, hPer_Hm, fun t ht => ?_⟩
    obtain ⟨h0, h1⟩ := hEnds_Hm t ht
    refine ⟨?_, h1⟩
    rw [h0]
    dsimp [φ₁_norm, w₁_0]
    rw [hLift_w1 t ht]

  obtain ⟨Φ_hat₂, hCont_Φhat2, hLift_Φhat2, hRefl_Φhat2, hNull_γmer⟩ :=
    cut2_schoenflies_sphere_cap_and_z2_lift hBrown
      W₁₁ M₁_ext M₂_ext t₀ ι₁_ext ι₂_ext X₁ X₂ T'_minus T'_plus T_mer S_mid₂
      g'₁_slab g'₁_slab_inv g₂_skel g₂_skel_inv Φ₁₁' Φ₁₁'_inv φ₁_norm H₁
      r₂ r₃ c₁ δ v_r2₂ v_r3₂ ψ_ext m_sph e_sph γ_mer
      hr2_lo hr2_r3 hr3_hi hc1_lo hc1_hi hδ_pos hδ_lt
      hMan_W11 hBdry_W11 hPre_W11 ht0
      hMan_M1 hInj_ι1 hInter_X1_M1 hT'm_sub
      hMan_M2 hPre_M2 hInj_ι2
      hComp_X1 hX2_eq hComp_X2 hDisj_X2_r3 hDisj_M2_r2
      hUnion_W11 hInter_X2_M2 hM2_sub_M1 hNA2_sub_M1 hM1_eq_union
      hCl_Tmer hCl_Smid2 hDisj_Tmer_Smid2 hBdry_M2 hShell_M2
      hCont_g1 hCont_g1inv hMaps_g1 hMaps_g1inv hLeft_g1 hRight_g1
      hImg_T'm hφ1norm_T'm
      hCont_g2 hCont_g2inv hMaps_g2 hMaps_g2inv hLeft_g2 hRight_g2
      hImg_Tmer (hPA_colBox 2)
      hCont_Φ11 hCont_Φ11inv hMaps_Φ11inv hLeft_Φ11 hRight_Φ11
      hCont_φ1norm hCont_H1 hH1_ends_norm hφ1norm_refl
      hIncomp_NA2 hCont_ψext hG_ext_norm hψext_Smid2
      he_sph_props he_sph_disj he_sph_cov
      hCont_γmer hClosed_γmer hMaps_γmer hNotNull_γmer hγmer_φ1norm_null

  exact ⟨M₂_ext, ι₂_ext, X₂, T_mer, S_mid₂, v_r2₂, v_r3₂, g₂_skel, g₂_skel_inv, Φ_hat₂, γ_mer,
    hMan_M2, hPre_M2, hInj_ι2, hComp_X2, hDisj_X2_r3, hDisj_M2_r2,
    hUnion_W11, hInter_X2_M2, hCl_Tmer, hCl_Smid2, hDisj_Tmer_Smid2,
    hBdry_M2, hShell_M2,
    hCont_g2, hCont_g2inv, hMaps_g2, hMaps_g2inv, hLeft_g2, hRight_g2,
    hImg_Tmer, hPA_colBox,
    hCont_Φhat2, hLift_Φhat2, hRefl_Φhat2,
    hCont_γmer, hClosed_γmer, hMaps_γmer, hNull_γmer, hNotNull_γmer⟩

