import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem model_torus_polar_coords_and_core_noncontractible : Continuous (Function.uncurry modelTorusParam) ∧
    ContinuousOn modelLonProj (plSolidTorus (1 / 2)) ∧
    ContinuousOn modelTorusProj (plSolidTorus (1 / 2) \ plCoreSquare) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ z : Torus2, plTorusDist (modelTorusParam r z) = r) ∧
    (∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : Torus2, modelTorusProj (modelTorusParam r z) = z) ∧
    (∀ u ∈ plSolidTorus (1 / 2) \ plCoreSquare,
      0 < plTorusDist u ∧ modelTorusParam (plTorusDist u) (modelTorusProj u) = u) ∧
    (∀ z₁ z₂ : AddCircle (1 : ℝ),
      modelTorusParam 0 (z₁, z₂) = modelTorusParam 0 (z₁, 0) ∧
      modelTorusParam 0 (z₁, 0) ∈ plCoreSquare) ∧
    (∀ B : Set R3, ContractibleSpace B → B ⊆ plSolidTorus (1 / 2) → ¬ (plCoreSquare ⊆ B)) :=
by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let S_sq : Set (ℝ × ℝ) := {w | max (|w.1|) (|w.2|) = 1}
  let φ : ℝ → ℝ × ℝ := fun s => sqPerimParam 1 (8 * s)

  
  have hφ0 : φ 0 = (1, -1) := by
    simp [φ, sqPerimParam]
  have hφ1 : φ 1 = (1, -1) := by
    simp [φ, sqPerimParam]
  have hφ_Ico : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      φ s =
        if 8 * s < 2 then (1, -1 + 8 * s)
        else if 8 * s < 4 then (3 - 8 * s, 1)
        else if 8 * s < 6 then (-1, 5 - 8 * s)
        else (-7 + 8 * s, -1) := by
    intro s hs
    have hn : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hdiv : 8 * s / 8 = s := by ring
    have hfl : Int.floor s = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using hs.1, by simpa using hs.2⟩
    dsimp only [φ, sqPerimParam]
    rw [if_neg hn]
    simp only [mul_one, hdiv, hfl, Int.cast_zero, mul_zero, sub_zero]

  have hCont_sq : Continuous sqCircleMap := by
    let I₁ : Set ℝ := Set.Icc 0 (1 / 4)
    let I₂ : Set ℝ := Set.Icc (1 / 4) (1 / 2)
    let I₃ : Set ℝ := Set.Icc (1 / 2) (3 / 4)
    let I₄ : Set ℝ := Set.Icc (3 / 4) 1
    have hEq₁ : Set.EqOn φ (fun s : ℝ => (1, -1 + 8 * s)) I₁ := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [hφ_Ico s ⟨hs.1, by linarith⟩, if_pos (by linarith)]
      · rw [hφ_Ico (1 / 4) ⟨by norm_num, by norm_num⟩]; norm_num
    have hEq₂ : Set.EqOn φ (fun s : ℝ => (3 - 8 * s, 1)) I₂ := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [hφ_Ico s ⟨by linarith [hs.1], by linarith⟩,
            if_neg (by linarith [hs.1]), if_pos (by linarith)]
      · rw [hφ_Ico (1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num
    have hEq₃ : Set.EqOn φ (fun s : ℝ => (-1, 5 - 8 * s)) I₃ := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [hφ_Ico s ⟨by linarith [hs.1], by linarith⟩,
            if_neg (by linarith [hs.1]), if_neg (by linarith [hs.1]), if_pos (by linarith)]
      · rw [hφ_Ico (3 / 4) ⟨by norm_num, by norm_num⟩]; norm_num
    have hEq₄ : Set.EqOn φ (fun s : ℝ => (-7 + 8 * s, -1)) I₄ := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [hφ_Ico s ⟨by linarith [hs.1], hlt⟩,
            if_neg (by linarith [hs.1]), if_neg (by linarith [hs.1]), if_neg (by linarith [hs.1])]
      · rw [hφ1]; norm_num
    have hC₁ : ContinuousOn φ I₁ :=
      (continuous_const.prodMk
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn.congr hEq₁
    have hC₂ : ContinuousOn φ I₂ :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
        continuous_const).continuousOn.congr hEq₂
    have hC₃ : ContinuousOn φ I₃ :=
      (continuous_const.prodMk
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn.congr hEq₃
    have hC₄ : ContinuousOn φ I₄ :=
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
        continuous_const).continuousOn.congr hEq₄
    have hUnion : Set.Icc (0 : ℝ) 1 = ((I₁ ∪ I₂) ∪ I₃) ∪ I₄ := by
      ext s
      simp only [Set.mem_Icc, Set.mem_union, I₁, I₂, I₃, I₄]
      constructor
      · intro ⟨h0, h1⟩
        rcases le_total s (1 / 4) with h14 | h14
        · exact Or.inl (Or.inl (Or.inl ⟨h0, h14⟩))
        · rcases le_total s (1 / 2) with h12 | h12
          · exact Or.inl (Or.inl (Or.inr ⟨h14, h12⟩))
          · rcases le_total s (3 / 4) with h34 | h34
            · exact Or.inl (Or.inr ⟨h12, h34⟩)
            · exact Or.inr ⟨h34, h1⟩
      · rintro (((h | h) | h) | h) <;> constructor <;> linarith [h.1, h.2]
    have hContOn_φ : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
      rw [hUnion]
      exact ((hC₁.union_of_isClosed hC₂ isClosed_Icc isClosed_Icc).union_of_isClosed
        hC₃ (isClosed_Icc.union isClosed_Icc) isClosed_Icc).union_of_isClosed
        hC₄ ((isClosed_Icc.union isClosed_Icc).union isClosed_Icc) isClosed_Icc
    change Continuous (AddCircle.liftIco (1 : ℝ) 0 φ)
    exact AddCircle.liftIco_zero_continuous (hφ0.trans hφ1.symm) hContOn_φ

  have hφ_props : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      φ s ∈ S_sq ∧ (sqPerimCoord (φ s).1 (φ s).2).2 = 8 * s := by
    intro s hs
    rw [hφ_Ico s hs]
    by_cases h1 : 8 * s < 2
    · rw [if_pos h1]
      have habs : |-1 + 8 * s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith⟩
      have hmax : max (|(1 : ℝ)|) (|-1 + 8 * s|) = 1 := by
        rw [abs_one]; exact max_eq_left habs
      refine ⟨hmax, ?_⟩
      dsimp only [sqPerimCoord]
      rw [hmax, if_neg (by norm_num : (1 : ℝ) ≠ 0), if_pos ⟨rfl, by linarith⟩]
      ring
    · rw [if_neg h1]
      by_cases h2 : 8 * s < 4
      · rw [if_pos h2]
        have habs : |3 - 8 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hmax : max (|3 - 8 * s|) (|(1 : ℝ)|) = 1 := by
          rw [abs_one]; exact max_eq_right habs
        refine ⟨hmax, ?_⟩
        dsimp only [sqPerimCoord]
        rw [hmax, if_neg (by norm_num : (1 : ℝ) ≠ 0),
            if_neg (by intro h; linarith [h.2]),
            if_pos ⟨rfl, by linarith⟩]
        ring
      · rw [if_neg h2]
        by_cases h3 : 8 * s < 6
        · rw [if_pos h3]
          have habs : |5 - 8 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hmax : max (|(-1 : ℝ)|) (|5 - 8 * s|) = 1 := by
            rw [abs_neg, abs_one]; exact max_eq_left habs
          refine ⟨hmax, ?_⟩
          dsimp only [sqPerimCoord]
          rw [hmax, if_neg (by norm_num : (1 : ℝ) ≠ 0),
              if_neg (by intro h; linarith [h.1]),
              if_neg (by intro h; linarith [h.2]),
              if_pos ⟨rfl, by linarith⟩]
          ring
        · rw [if_neg h3]
          have habs : |-7 + 8 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [hs.2]⟩
          have hmax : max (|-7 + 8 * s|) (|(-1 : ℝ)|) = 1 := by
            rw [abs_neg, abs_one]; exact max_eq_right habs
          refine ⟨hmax, ?_⟩
          dsimp only [sqPerimCoord]
          rw [hmax, if_neg (by norm_num : (1 : ℝ) ≠ 0),
              if_neg (by intro h; linarith [h.1, hs.2]),
              if_neg (by intro h; linarith [h.1]),
              if_neg (by intro h; linarith [h.2])]
          ring

  have hSq_mem_and_left : ∀ z : AddCircle (1 : ℝ),
      sqCircleMap z ∈ S_sq ∧ sqCircleInv (sqCircleMap z) = z := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    let n : ℤ := Int.floor x
    let s : ℝ := x - (n : ℝ)
    have hs : s ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
    have hmk : (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = (s : AddCircle (1 : ℝ)) := by
      change (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = QuotientAddGroup.mk s
      refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, ?_⟩)
      simp only [s, zsmul_eq_mul, Int.cast_neg]
      ring
    have hmap : sqCircleMap (QuotientAddGroup.mk x) = φ s := by
      rw [hmk]
      exact AddCircle.liftIco_zero_coe_apply hs
    obtain ⟨hmem, hcoord⟩ := hφ_props s hs
    refine ⟨hmap ▸ hmem, ?_⟩
    rw [hmap]
    unfold sqCircleInv
    rw [hcoord, show 8 * s / 8 = s by ring, hmk]

  have hSq_mem : ∀ z : AddCircle (1 : ℝ), sqCircleMap z ∈ S_sq :=
    fun z => (hSq_mem_and_left z).1
  have hSq_left : ∀ z : AddCircle (1 : ℝ), sqCircleInv (sqCircleMap z) = z :=
    fun z => (hSq_mem_and_left z).2

  have hSq_right : ∀ w : ℝ × ℝ, w ∈ S_sq → sqCircleMap (sqCircleInv w) = w := by
    rintro ⟨w₁, w₂⟩ hw
    have hw_max : max (|w₁|) (|w₂|) = 1 := hw
    have hw₁_abs : |w₁| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hw_max)
    have hw₂_abs : |w₂| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hw_max)
    rcases abs_le.mp hw₁_abs with ⟨hw₁_lo, hw₁_hi⟩
    rcases abs_le.mp hw₂_abs with ⟨hw₂_lo, hw₂_hi⟩
    have hcoe : ∀ t : ℝ, (QuotientAddGroup.mk t : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) :=
      fun _ => rfl
    unfold sqCircleInv
    dsimp only [sqPerimCoord]
    rw [hw_max, if_neg (by norm_num : (1 : ℝ) ≠ 0)]
    by_cases hB₁ : w₁ = 1 ∧ w₂ < 1
    · rw [if_pos hB₁]
      dsimp only
      let s : ℝ := (1 + w₂) / 8
      have hs : s ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
      change AddCircle.liftIco (1 : ℝ) 0 φ (QuotientAddGroup.mk s) = (w₁, w₂)
      rw [hcoe s, AddCircle.liftIco_zero_coe_apply hs, hφ_Ico s hs,
          if_pos (by dsimp [s]; linarith)]
      ext <;> dsimp [s] <;> linarith [hB₁.1]
    · rw [if_neg hB₁]
      by_cases hB₂ : w₂ = 1 ∧ -1 < w₁
      · rw [if_pos hB₂]
        dsimp only
        let s : ℝ := (3 * 1 - w₁) / 8
        have hs : s ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
        change AddCircle.liftIco (1 : ℝ) 0 φ (QuotientAddGroup.mk s) = (w₁, w₂)
        rw [hcoe s, AddCircle.liftIco_zero_coe_apply hs, hφ_Ico s hs,
            if_neg (by dsimp [s]; linarith), if_pos (by dsimp [s]; linarith [hB₂.2])]
        ext <;> dsimp [s] <;> linarith [hB₂.1]
      · rw [if_neg hB₂]
        by_cases hB₃ : w₁ = -1 ∧ -1 < w₂
        · rw [if_pos hB₃]
          dsimp only
          let s : ℝ := (5 * 1 - w₂) / 8
          have hs : s ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
          change AddCircle.liftIco (1 : ℝ) 0 φ (QuotientAddGroup.mk s) = (w₁, w₂)
          rw [hcoe s, AddCircle.liftIco_zero_coe_apply hs, hφ_Ico s hs,
              if_neg (by dsimp [s]; linarith), if_neg (by dsimp [s]; linarith),
              if_pos (by dsimp [s]; linarith [hB₃.2])]
          ext <;> dsimp [s] <;> linarith [hB₃.1]
        · rw [if_neg hB₃]
          dsimp only
          have hw₁_lt : w₁ < 1 := by
            rcases lt_or_eq_of_le hw₁_hi with hlt | heq
            · exact hlt
            · exfalso
              rcases lt_or_eq_of_le hw₂_hi with hlt2 | heq2
              · exact hB₁ ⟨heq, hlt2⟩
              · exact hB₂ ⟨heq2, by linarith⟩
          have hw₂_eq : w₂ = -1 := by
            rcases lt_or_eq_of_le hw₂_lo with hgt | heq
            · exfalso
              rcases max_eq_iff.mp hw_max with ⟨h1, _⟩ | ⟨h2, _⟩
              · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h1 with hpos | hneg
                · linarith
                · exact hB₃ ⟨hneg, hgt⟩
              · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h2 with hpos | hneg
                · rcases lt_or_eq_of_le hw₁_lo with hgt1 | heq1
                  · exact hB₂ ⟨hpos, hgt1⟩
                  · exact hB₃ ⟨heq1.symm, hgt⟩
                · linarith
            · exact heq.symm
          let s : ℝ := (7 * 1 + w₁) / 8
          have hs : s ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
          change AddCircle.liftIco (1 : ℝ) 0 φ (QuotientAddGroup.mk s) = (w₁, w₂)
          rw [hcoe s, AddCircle.liftIco_zero_coe_apply hs, hφ_Ico s hs,
              if_neg (by dsimp [s]; linarith), if_neg (by dsimp [s]; linarith),
              if_neg (by dsimp [s]; linarith)]
          ext <;> dsimp [s] <;> linarith [hw₂_eq]

  let e_sq : AddCircle (1 : ℝ) ≃ S_sq := {
    toFun := fun z => ⟨sqCircleMap z, hSq_mem z⟩
    invFun := fun w => sqCircleInv w.1
    left_inv := hSq_left
    right_inv := fun w => Subtype.ext (hSq_right w.1 w.2)
  }
  have : CompactSpace (AddCircle (1 : ℝ)) := AddCircle.compactSpace (1 : ℝ)
  have hCont_e : Continuous e_sq := Continuous.subtype_mk hCont_sq hSq_mem
  have hCont_symm : Continuous e_sq.symm := hCont_e.continuous_symm_of_equiv_compact_to_t2
  have hCont_inv : ContinuousOn sqCircleInv S_sq :=
    continuousOn_iff_continuous_domRestrict.mpr hCont_symm

  
  have hCoord : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_M : Continuous (fun u : R3 => max (|u 0|) (|u 1|)) :=
    (hCoord 0).abs.max (hCoord 1).abs
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (hCont_M.sub continuous_const).abs.max (hCoord 2).abs

  have hMax_scale : ∀ {c : ℝ} (hc : 0 ≤ c) (a b : ℝ),
      max (|c * a|) (|c * b|) = c * max (|a|) (|b|) := by
    intro c hc a b
    rw [abs_mul, abs_mul, abs_of_nonneg hc, ← mul_max_of_nonneg _ _ hc]

  have hMax_div : ∀ {c : ℝ} (hc : 0 < c) (a b : ℝ),
      max (|a / c|) (|b / c|) = max (|a|) (|b|) / c := by
    intro c hc a b
    have hinv : 0 ≤ c⁻¹ := inv_nonneg.mpr (le_of_lt hc)
    rw [div_eq_inv_mul a c, div_eq_inv_mul b c, hMax_scale hinv a b, ← div_eq_inv_mul]

  have hFwd : ∀ (r : ℝ), r ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (p q : ℝ × ℝ), p ∈ S_sq → q ∈ S_sq →
      let u := BraidClosure.mkR3 ((2 + r * q.1) * p.1) ((2 + r * q.1) * p.2) (r * q.2)
      plTorusDist u = r ∧
      (u 0 / max (|u 0|) (|u 1|), u 1 / max (|u 0|) (|u 1|)) = p ∧
      (0 < r → ((max (|u 0|) (|u 1|) - 2) / r, u 2 / r) = q) := by
    intro r ⟨hr0, hr1⟩ p q hp hq
    have hp_max : max (|p.1|) (|p.2|) = 1 := hp
    have hq_max : max (|q.1|) (|q.2|) = 1 := hq
    have hq1_abs : |q.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hq_max)
    have hq1_lo : -1 ≤ q.1 := (abs_le.mp hq1_abs).1
    let c : ℝ := 2 + r * q.1
    have hc_pos : 0 < c := by dsimp [c]; nlinarith
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    let u : R3 := BraidClosure.mkR3 (c * p.1) (c * p.2) (r * q.2)
    have hu0 : u 0 = c * p.1 := rfl
    have hu1 : u 1 = c * p.2 := rfl
    have hu2 : u 2 = r * q.2 := rfl
    have hMu : max (|u 0|) (|u 1|) = c := by
      rw [hu0, hu1, hMax_scale (le_of_lt hc_pos), hp_max, mul_one]
    have hdu : plTorusDist u = r := by
      unfold plTorusDist
      rw [hMu, hu2, show c - 2 = r * q.1 by dsimp [c]; ring,
          hMax_scale hr0, hq_max, mul_one]
    refine ⟨hdu, ?_, ?_⟩
    · rw [hMu, hu0, hu1, mul_div_cancel_left₀ _ hc_ne, mul_div_cancel_left₀ _ hc_ne]
    · intro hr_pos
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      rw [hMu, hu2, show c - 2 = r * q.1 by dsimp [c]; ring,
          mul_div_cancel_left₀ _ hr_ne, mul_div_cancel_left₀ _ hr_ne]

  have hM_pos_torus : ∀ u ∈ plSolidTorus (1 / 2), 0 < max (|u 0|) (|u 1|) := by
    intro u hu
    have h1 : |max (|u 0|) (|u 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu
    linarith [(abs_le.mp h1).1]

  have hCore_iff : ∀ u : R3, u ∈ plCoreSquare ↔ plTorusDist u = 0 := by
    intro u
    unfold plCoreSquare plTorusDist
    change (max (|u 0|) (|u 1|) = 2 ∧ u 2 = 0) ↔
      max (|max (|u 0|) (|u 1|) - 2|) (|u 2|) = 0
    constructor
    · rintro ⟨hm, h2⟩; simp [hm, h2]
    · intro hd
      have hle1 : |max (|u 0|) (|u 1|) - 2| ≤ 0 := by
        linarith [le_max_left (|max (|u 0|) (|u 1|) - 2|) (|u 2|)]
      have hle2 : |u 2| ≤ 0 := by
        linarith [le_max_right (|max (|u 0|) (|u 1|) - 2|) (|u 2|)]
      have heq1 : |max (|u 0|) (|u 1|) - 2| = 0 := le_antisymm hle1 (abs_nonneg _)
      have heq2 : |u 2| = 0 := le_antisymm hle2 (abs_nonneg _)
      exact ⟨by linarith [abs_eq_zero.mp heq1], abs_eq_zero.mp heq2⟩

  have hDist_pos_punc : ∀ u ∈ plSolidTorus (1 / 2) \ plCoreSquare, 0 < plTorusDist u := by
    intro u hu
    have hnonneg : 0 ≤ plTorusDist u := le_trans (abs_nonneg _) (le_max_left _ _)
    rcases lt_or_eq_of_le hnonneg with hpos | hzero
    · exact hpos
    · exact absurd ((hCore_iff u).mpr hzero.symm) hu.2

  
  have hConj1 : Continuous (Function.uncurry modelTorusParam) := by
    have hp_cont : Continuous (fun x : ℝ × Torus2 => sqCircleMap x.2.1) :=
      hCont_sq.comp (continuous_fst.comp continuous_snd)
    have hq_cont : Continuous (fun x : ℝ × Torus2 => sqCircleMap x.2.2) :=
      hCont_sq.comp (continuous_snd.comp continuous_snd)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [Function.uncurry, modelTorusParam, BraidClosure.mkR3]
    · exact (continuous_const.add (continuous_fst.mul (continuous_fst.comp hq_cont))).mul
        (continuous_fst.comp hp_cont)
    · exact (continuous_const.add (continuous_fst.mul (continuous_fst.comp hq_cont))).mul
        (continuous_snd.comp hp_cont)
    · exact continuous_fst.mul (continuous_snd.comp hq_cont)

  
  have hLon_norm_cont : ContinuousOn
      (fun u : R3 => (u 0 / max (|u 0|) (|u 1|), u 1 / max (|u 0|) (|u 1|)))
      (plSolidTorus (1 / 2)) :=
    ((hCoord 0).continuousOn.div hCont_M.continuousOn
      (fun u hu => ne_of_gt (hM_pos_torus u hu))).prodMk
    ((hCoord 1).continuousOn.div hCont_M.continuousOn
      (fun u hu => ne_of_gt (hM_pos_torus u hu)))

  have hLon_norm_mem : Set.MapsTo
      (fun u : R3 => (u 0 / max (|u 0|) (|u 1|), u 1 / max (|u 0|) (|u 1|)))
      (plSolidTorus (1 / 2)) S_sq := by
    intro u hu
    change max (|u 0 / max (|u 0|) (|u 1|)|) (|u 1 / max (|u 0|) (|u 1|)|) = 1
    have hpos := hM_pos_torus u hu
    rw [hMax_div hpos, div_self (ne_of_gt hpos)]

  have hConj2 : ContinuousOn modelLonProj (plSolidTorus (1 / 2)) :=
    hCont_inv.comp hLon_norm_cont hLon_norm_mem

  
  have hMer_norm_cont : ContinuousOn
      (fun u : R3 => ((max (|u 0|) (|u 1|) - 2) / plTorusDist u, u 2 / plTorusDist u))
      (plSolidTorus (1 / 2) \ plCoreSquare) :=
    (((hCont_M.sub continuous_const).continuousOn.div hCont_dist.continuousOn
      (fun u hu => ne_of_gt (hDist_pos_punc u hu))).prodMk
     ((hCoord 2).continuousOn.div hCont_dist.continuousOn
      (fun u hu => ne_of_gt (hDist_pos_punc u hu))))

  have hMer_norm_mem : Set.MapsTo
      (fun u : R3 => ((max (|u 0|) (|u 1|) - 2) / plTorusDist u, u 2 / plTorusDist u))
      (plSolidTorus (1 / 2) \ plCoreSquare) S_sq := by
    intro u hu
    change max (|(max (|u 0|) (|u 1|) - 2) / plTorusDist u|) (|u 2 / plTorusDist u|) = 1
    have hpos := hDist_pos_punc u hu
    rw [hMax_div hpos]
    exact div_self (ne_of_gt hpos)

  have hConj3 : ContinuousOn modelTorusProj (plSolidTorus (1 / 2) \ plCoreSquare) :=
    (hConj2.mono Set.sdiff_subset).prodMk (hCont_inv.comp hMer_norm_cont hMer_norm_mem)

  
  have hConj4 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ z : Torus2, plTorusDist (modelTorusParam r z) = r :=
    fun r hr z => (hFwd r hr (sqCircleMap z.1) (sqCircleMap z.2) (hSq_mem z.1) (hSq_mem z.2)).1

  
  have hConj5 : ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : Torus2, modelTorusProj (modelTorusParam r z) = z := by
    intro r hr z
    obtain ⟨hd, hlon, hmer⟩ :=
      hFwd r ⟨le_of_lt hr.1, hr.2⟩ (sqCircleMap z.1) (sqCircleMap z.2) (hSq_mem z.1) (hSq_mem z.2)
    unfold modelTorusProj modelLonProj
    dsimp only [modelTorusParam] at hd hlon hmer ⊢
    rw [hlon, hd, hmer hr.1, hSq_left z.1, hSq_left z.2, Prod.mk.eta]

  
  have hConj6 : ∀ u ∈ plSolidTorus (1 / 2) \ plCoreSquare,
      0 < plTorusDist u ∧ modelTorusParam (plTorusDist u) (modelTorusProj u) = u := by
    intro u hu
    have hr_pos : 0 < plTorusDist u := hDist_pos_punc u hu
    have hr_ne : plTorusDist u ≠ 0 := ne_of_gt hr_pos
    have hM_pos : 0 < max (|u 0|) (|u 1|) := hM_pos_torus u hu.1
    have hM_ne : max (|u 0|) (|u 1|) ≠ 0 := ne_of_gt hM_pos
    refine ⟨hr_pos, ?_⟩
    have hp_eq : sqCircleMap (modelTorusProj u).1 =
        (u 0 / max (|u 0|) (|u 1|), u 1 / max (|u 0|) (|u 1|)) :=
      hSq_right _ (hLon_norm_mem hu.1)
    have hq_eq : sqCircleMap (modelTorusProj u).2 =
        ((max (|u 0|) (|u 1|) - 2) / plTorusDist u, u 2 / plTorusDist u) :=
      hSq_right _ (hMer_norm_mem hu)
    unfold modelTorusParam
    dsimp only
    rw [hp_eq, hq_eq]
    have hc_eq : 2 + plTorusDist u * ((max (|u 0|) (|u 1|) - 2) / plTorusDist u) =
        max (|u 0|) (|u 1|) := by
      rw [mul_div_cancel₀ _ hr_ne]; ring
    ext i
    fin_cases i
    · change (2 + plTorusDist u * ((max (|u 0|) (|u 1|) - 2) / plTorusDist u)) *
        (u 0 / max (|u 0|) (|u 1|)) = u 0
      rw [hc_eq, mul_div_cancel₀ _ hM_ne]
    · change (2 + plTorusDist u * ((max (|u 0|) (|u 1|) - 2) / plTorusDist u)) *
        (u 1 / max (|u 0|) (|u 1|)) = u 1
      rw [hc_eq, mul_div_cancel₀ _ hM_ne]
    · change plTorusDist u * (u 2 / plTorusDist u) = u 2
      exact mul_div_cancel₀ _ hr_ne

  
  have hConj7 : ∀ z₁ z₂ : AddCircle (1 : ℝ),
      modelTorusParam 0 (z₁, z₂) = modelTorusParam 0 (z₁, 0) ∧
      modelTorusParam 0 (z₁, 0) ∈ plCoreSquare := by
    intro z₁ z₂
    refine ⟨?_, ?_⟩
    · unfold modelTorusParam
      simp only [zero_mul, add_zero]
    · rw [hCore_iff]
      exact hConj4 0 ⟨le_rfl, zero_le_one⟩ (z₁, 0)

  
  have hNotContrCircle : ¬ ContractibleSpace (AddCircle (1 : ℝ)) := by
    intro hContr
    obtain ⟨z₀, hHom⟩ := (contractible_iff_id_nullhomotopic (AddCircle (1 : ℝ))).mp hContr
    obtain ⟨H⟩ := hHom.symm
    obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective z₀
    have cov : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
      AddCircle.isCoveringMap_coe (1 : ℝ)
    let f₀ : C(AddCircle (1 : ℝ), ℝ) := ContinuousMap.const (AddCircle (1 : ℝ)) y₀
    have H_0 : ∀ z : AddCircle (1 : ℝ), H.toContinuousMap (0, z) = QuotientAddGroup.mk (f₀ z) := by
      intro z
      change H (0, z) = QuotientAddGroup.mk y₀
      rw [H.apply_zero, hy₀]
      rfl
    let H_tilde : C(↑unitInterval × AddCircle (1 : ℝ), ℝ) :=
      cov.liftHomotopy H.toContinuousMap f₀ H_0
    let q_tilde : AddCircle (1 : ℝ) → ℝ := fun z => H_tilde (1, z)
    have hCont_q : Continuous q_tilde :=
      H_tilde.continuous.comp (continuous_const.prodMk continuous_id)
    have hLift_q : ∀ z : AddCircle (1 : ℝ),
        (QuotientAddGroup.mk (q_tilde z) : AddCircle (1 : ℝ)) = z := by
      intro z
      have h := congr_fun (cov.liftHomotopy_lifts H.toContinuousMap f₀ H_0) (1, z)
      change QuotientAddGroup.mk (q_tilde z) = H (1, z) at h
      rw [H.apply_one] at h
      exact h
    let g₁ : ℝ → ℝ := fun x => q_tilde (QuotientAddGroup.mk x)
    let g₂ : ℝ → ℝ := fun x => x + q_tilde 0
    have hCont_g₁ : Continuous g₁ := hCont_q.comp (AddCircle.continuous_mk' (1 : ℝ))
    have hCont_g₂ : Continuous g₂ := continuous_id.add continuous_const
    have hCompEq : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₁ =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₂ := by
      funext x
      simp only [Function.comp_apply, g₁, g₂, hLift_q]
      rw [QuotientAddGroup.mk_add, hLift_q 0, add_zero]
    have hEq0 : g₁ 0 = g₂ 0 := by
      simp only [g₁, g₂, QuotientAddGroup.mk_zero, zero_add]
    have hEq_g : g₁ = g₂ := cov.eq_of_comp_eq hCont_g₁ hCont_g₂ hCompEq 0 hEq0
    have h1 := congr_fun hEq_g 1
    have hper : (QuotientAddGroup.mk (1 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      AddCircle.coe_period (1 : ℝ)
    dsimp only [g₁, g₂] at h1
    rw [hper] at h1
    linarith

  have hConj8 : ∀ B : Set R3,
      ContractibleSpace B → B ⊆ plSolidTorus (1 / 2) → ¬ (plCoreSquare ⊆ B) := by
    intro B hContrB hB_sub hCore_sub
    let sec : C(AddCircle (1 : ℝ), B) :=
      ⟨fun z₁ => ⟨modelTorusParam 0 (z₁, 0), hCore_sub (hConj7 z₁ 0).2⟩,
       Continuous.subtype_mk
         (hConj1.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))) _⟩
    let ret : C(B, AddCircle (1 : ℝ)) :=
      ⟨fun b => modelLonProj b.1,
       (hConj2.mono hB_sub).comp_continuous continuous_subtype_val (fun b => b.2)⟩
    have hRetSec : ∀ z₁ : AddCircle (1 : ℝ), ret (sec z₁) = z₁ := by
      intro z₁
      have hlon := (hFwd 0 ⟨le_rfl, zero_le_one⟩
        (sqCircleMap z₁) (sqCircleMap 0) (hSq_mem z₁) (hSq_mem 0)).2.1
      change modelLonProj (modelTorusParam 0 (z₁, 0)) = z₁
      unfold modelLonProj
      dsimp only [modelTorusParam] at hlon ⊢
      rw [hlon, hSq_left z₁]
    have hCompId : ret.comp ((ContinuousMap.id B).comp sec) =
        ContinuousMap.id (AddCircle (1 : ℝ)) := by
      ext z₁
      exact hRetSec z₁
    have hNull : (ContinuousMap.id (AddCircle (1 : ℝ))).Nullhomotopic :=
      hCompId ▸ (((id_nullhomotopic B).comp_left sec).comp_right ret)
    exact hNotContrCircle ((contractible_iff_id_nullhomotopic (AddCircle (1 : ℝ))).mpr hNull)

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7, hConj8⟩


theorem rim_band_universal_cover_lift_and_essential_shift : ContinuousOn modelLonProj (plSolidTorus (1 / 2)) →
    (∀ u ∈ plSolidTorus (1 / 2) \ plCoreSquare,
      0 < plTorusDist u ∧ modelTorusParam (plTorusDist u) (modelTorusProj u) = u) →
    ∀ (η_rim : ℝ) (α_rim : R3 → R3),
      η_rim ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ContinuousOn α_rim (cubeRimShell η_rim) →
      Set.InjOn α_rim (cubeRimShell η_rim) →
      Set.MapsTo α_rim cubeRim cylStrip116 →
      ¬ IsNullhomotopicLoopIn cylStrip116 (cubeRimLoop α_rim) →
      (∀ θ : ℝ,
        let p := sqPerimParam 1 (8 * θ)
        (-p.1, p.2) = sqPerimParam 1 (8 * (3 / 4 - θ))) ∧
      (∀ s₁ s₂ : ℝ,
        s₁ ∈ Set.Ico (0 : ℝ) 8 → s₂ ∈ Set.Ico (0 : ℝ) 8 →
        sqPerimParam 1 s₁ = sqPerimParam 1 s₂ → s₁ = s₂) ∧
      ∃ (k : ℤ) (g_tilde : ℝ × ℝ → ℝ × ℝ),
        k ≠ 0 ∧
        Continuous g_tilde ∧
        (∀ θ ζ : ℝ,
          g_tilde (θ + 1, ζ) = ((g_tilde (θ, ζ)).1 + (k : ℝ), (g_tilde (θ, ζ)).2)) ∧
        (∀ θ ζ : ℝ, |(g_tilde (θ, ζ)).2| < 1 / 16) ∧
        Set.InjOn g_tilde {q : ℝ × ℝ | |q.2| ≤ 1} ∧
        (∀ θ ζ : ℝ, |ζ| ≤ 1 →
          let p_in := sqPerimParam 1 (8 * θ)
          let q_out := sqPerimParam 1 (8 * (g_tilde (θ, ζ)).1)
          α_rim (BraidClosure.mkR3 p_in.1 p_in.2 ζ) =
            BraidClosure.mkR3 q_out.1 q_out.2 (g_tilde (θ, ζ)).2) :=
by
  intro hCont_lon hParam_proj η_rim α_rim hη hCont_α hInj_α hMaps_α hEss_α

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mkR3 : ∀ {X : Type} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro X _ f₀ f₁ f₂ hf₀ hf₁ hf₂
    change Continuous ((WithLp.toLp 2 : (Fin 3 → ℝ) → R3) ∘
      fun a (i : Fin 3) => if i.val = 0 then f₀ a else if i.val = 1 then f₁ a else f₂ a)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hf₀
    · exact hf₁
    · exact hf₂

  have hPerimUnfold : ∀ s : ℝ,
      let u := s - 8 * (Int.floor (s / 8) : ℝ)
      sqPerimParam 1 s =
        if u < 2 then (1, -1 + u)
        else if u < 4 then (3 - u, 1)
        else if u < 6 then (-1, 5 - u)
        else (-7 + u, -1) := by
    intro s
    unfold sqPerimParam
    rw [ite_eq_right (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
    dsimp only
    simp only [mul_one]

  have hPeriod : ∀ (s : ℝ) (m : ℤ), sqPerimParam 1 (s + 8 * (m : ℝ)) = sqPerimParam 1 s := by
    intro s m
    have hdiv : (s + 8 * (m : ℝ)) / 8 = s / 8 + (m : ℝ) := by ring
    have hfl : Int.floor ((s + 8 * (m : ℝ)) / 8) = Int.floor (s / 8) + m := by
      rw [hdiv]
      exact Int.floor_add_intCast (s / 8) m
    have hu : (s + 8 * (m : ℝ)) - 8 * (Int.floor ((s + 8 * (m : ℝ)) / 8) : ℝ) =
        s - 8 * (Int.floor (s / 8) : ℝ) := by
      rw [hfl]
      push_cast
      ring
    have h1 := hPerimUnfold (s + 8 * (m : ℝ))
    have h2 := hPerimUnfold s
    dsimp only at h1 h2
    rw [h1, h2, hu]

  have hEval : ∀ s : ℝ, s ∈ Set.Ico (0 : ℝ) 8 →
      sqPerimParam 1 s =
        if s < 2 then (1, -1 + s)
        else if s < 4 then (3 - s, 1)
        else if s < 6 then (-1, 5 - s)
        else (-7 + s, -1) := by
    intro s ⟨hs0, hs8⟩
    have hfl : Int.floor (s / 8) = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨by linarith, by linarith⟩
    have hu : s - 8 * (Int.floor (s / 8) : ℝ) = s := by
      rw [hfl]
      norm_num
    have h1 := hPerimUnfold s
    dsimp only at h1
    rw [h1, hu]

  have hNorm : ∀ s : ℝ, max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    let u : ℝ := s - 8 * (Int.floor (s / 8) : ℝ)
    have hfl_le : (Int.floor (s / 8) : ℝ) ≤ s / 8 := Int.floor_le (s / 8)
    have hlt_fl : s / 8 < (Int.floor (s / 8) : ℝ) + 1 := Int.lt_floor_add_one (s / 8)
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu8 : u < 8 := by dsimp only [u]; linarith
    have h1 := hPerimUnfold s
    change sqPerimParam 1 s =
      if u < 2 then (1, -1 + u)
      else if u < 4 then (3 - u, 1)
      else if u < 6 then (-1, 5 - u)
      else (-7 + u, -1) at h1
    rw [h1]
    split_ifs with h2 h4 h6 <;> dsimp only <;> simp only [abs_one, abs_neg]
    · exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  have hRefl : ∀ θ : ℝ,
      let p := sqPerimParam 1 (8 * θ)
      (-p.1, p.2) = sqPerimParam 1 (8 * (3 / 4 - θ)) := by
    intro θ
    dsimp only
    let m : ℤ := Int.floor θ
    let t : ℝ := θ - (m : ℝ)
    have ht0 : 0 ≤ t := by dsimp only [t, m]; linarith [Int.floor_le θ]
    have ht1 : t < 1 := by dsimp only [t, m]; linarith [Int.lt_floor_add_one θ]
    let s : ℝ := 8 * t
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith
    have hs8 : s < 8 := by dsimp only [s]; linarith
    have h8θ : 8 * θ = s + 8 * (m : ℝ) := by dsimp only [s, t]; ring
    have h8refl : 8 * (3 / 4 - θ) = (6 - s) + 8 * ((-m : ℤ) : ℝ) := by
      dsimp only [s, t]; push_cast; ring
    rw [h8θ, hPeriod s m, h8refl, hPeriod (6 - s) (-m)]
    rcases eq_or_lt_of_le hs0 with hs0_eq | hs_pos
    · rw [← hs0_eq, hEval 0 ⟨by norm_num, by norm_num⟩, show (6 : ℝ) - 0 = 6 by ring,
        hEval 6 ⟨by norm_num, by norm_num⟩]
      norm_num
    · by_cases hs2 : s < 2
      · rw [hEval s ⟨le_of_lt hs_pos, hs8⟩, ite_eq_left hs2,
          hEval (6 - s) ⟨by linarith, by linarith⟩,
          ite_eq_right (by linarith : ¬ (6 - s < 2)),
          ite_eq_right (by linarith : ¬ (6 - s < 4)),
          ite_eq_left (by linarith : 6 - s < 6)]
        ext <;> dsimp only <;> ring
      · rcases eq_or_lt_of_le (not_lt.mp hs2) with hs2_eq | hs2_gt
        · rw [← hs2_eq, hEval 2 ⟨by norm_num, by norm_num⟩, show (6 : ℝ) - 2 = 4 by ring,
            hEval 4 ⟨by norm_num, by norm_num⟩]
          norm_num
        · by_cases hs4 : s < 4
          · rw [hEval s ⟨by linarith, hs8⟩, ite_eq_right hs2, ite_eq_left hs4,
              hEval (6 - s) ⟨by linarith, by linarith⟩,
              ite_eq_right (by linarith : ¬ (6 - s < 2)),
              ite_eq_left (by linarith : 6 - s < 4)]
            ext <;> dsimp only <;> ring
          · rcases eq_or_lt_of_le (not_lt.mp hs4) with hs4_eq | hs4_gt
            · rw [← hs4_eq, hEval 4 ⟨by norm_num, by norm_num⟩, show (6 : ℝ) - 4 = 2 by ring,
                hEval 2 ⟨by norm_num, by norm_num⟩]
              norm_num
            · by_cases hs6 : s < 6
              · rw [hEval s ⟨by linarith, hs8⟩, ite_eq_right hs2, ite_eq_right hs4,
                  ite_eq_left hs6,
                  hEval (6 - s) ⟨by linarith, by linarith⟩,
                  ite_eq_left (by linarith : 6 - s < 2)]
                ext <;> dsimp only <;> ring
              · rcases eq_or_lt_of_le (not_lt.mp hs6) with hs6_eq | hs6_gt
                · rw [← hs6_eq, hEval 6 ⟨by norm_num, by norm_num⟩, show (6 : ℝ) - 6 = 0 by ring,
                    hEval 0 ⟨by norm_num, by norm_num⟩]
                  norm_num
                · have hwrap : sqPerimParam 1 (6 - s) = sqPerimParam 1 (14 - s) := by
                    have hP := hPeriod (6 - s) 1
                    push_cast at hP
                    rw [show (6 - s) + 8 * 1 = 14 - s by ring] at hP
                    exact hP.symm
                  rw [hwrap, hEval s ⟨by linarith, hs8⟩, ite_eq_right hs2, ite_eq_right hs4,
                    ite_eq_right hs6,
                    hEval (14 - s) ⟨by linarith, by linarith⟩,
                    ite_eq_right (by linarith : ¬ (14 - s < 2)),
                    ite_eq_right (by linarith : ¬ (14 - s < 4)),
                    ite_eq_right (by linarith : ¬ (14 - s < 6))]
                  ext <;> dsimp only <;> ring

  have hInj_perim : ∀ s₁ s₂ : ℝ,
      s₁ ∈ Set.Ico (0 : ℝ) 8 → s₂ ∈ Set.Ico (0 : ℝ) 8 →
      sqPerimParam 1 s₁ = sqPerimParam 1 s₂ → s₁ = s₂ := by
    intro s₁ s₂ ⟨hs₁0, hs₁8⟩ ⟨hs₂0, hs₂8⟩ hEq
    rw [hEval s₁ ⟨hs₁0, hs₁8⟩, hEval s₂ ⟨hs₂0, hs₂8⟩] at hEq
    split_ifs at hEq <;> rcases Prod.mk.inj hEq with ⟨_, _⟩ <;> linarith

  let cov : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)

  have hCont_sqCircle : Continuous sqCircleMap := by
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let tent : ℝ → ℝ × ℝ := fun s =>
      (max (-1) (min 1 (|8 * s - 5| - 2)), max (-1) (min 1 (2 - |8 * s - 3|)))
    have hCont_tent : Continuous tent :=
      (continuous_const.max (continuous_const.min
        ((((continuous_const.mul continuous_id).sub continuous_const).abs).sub continuous_const))).prodMk
      (continuous_const.max (continuous_const.min
        (continuous_const.sub (((continuous_const.mul continuous_id).sub continuous_const).abs))))
    have hEq_Icc : ∀ s ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * s) = tent s := by
      intro s ⟨hs0, hs1⟩
      rcases lt_or_eq_of_le hs1 with hs_lt1 | rfl
      · have h8s : 8 * s ∈ Set.Ico (0 : ℝ) 8 := ⟨by linarith, by linarith⟩
        rw [hEval (8 * s) h8s]
        dsimp only [tent]
        split_ifs with h2 h4 h6
        · have ha1 : |8 * s - 5| = 5 - 8 * s := by rw [abs_of_neg (by linarith)]; ring
          have ha2 : |8 * s - 3| = 3 - 8 * s := by rw [abs_of_neg (by linarith)]; ring
          rw [ha1, ha2, min_eq_left (by linarith : (1 : ℝ) ≤ (5 - 8 * s) - 2),
            max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
            min_eq_right (by linarith : 2 - (3 - 8 * s) ≤ 1),
            max_eq_right (by linarith : (-1 : ℝ) ≤ 2 - (3 - 8 * s))]
          ext <;> dsimp only <;> ring
        · have ha1 : |8 * s - 5| = 5 - 8 * s := by rw [abs_of_neg (by linarith)]; ring
          have ha2 : |8 * s - 3| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [ha1, min_eq_right (by linarith : (5 - 8 * s) - 2 ≤ 1),
            max_eq_right (by linarith : (-1 : ℝ) ≤ (5 - 8 * s) - 2),
            min_eq_left (by linarith : (1 : ℝ) ≤ 2 - |8 * s - 3|),
            max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
          ext <;> dsimp only <;> ring
        · have ha1 : |8 * s - 5| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have ha2 : |8 * s - 3| = 8 * s - 3 := abs_of_pos (by linarith)
          rw [ha2, min_eq_right (by linarith : |8 * s - 5| - 2 ≤ 1),
            max_eq_left (by linarith : |8 * s - 5| - 2 ≤ -1),
            min_eq_right (by linarith : 2 - (8 * s - 3) ≤ 1),
            max_eq_right (by linarith : (-1 : ℝ) ≤ 2 - (8 * s - 3))]
          ext <;> dsimp only <;> ring
        · have ha1 : |8 * s - 5| = 8 * s - 5 := abs_of_pos (by linarith)
          have ha2 : |8 * s - 3| = 8 * s - 3 := abs_of_pos (by linarith)
          rw [ha1, ha2, min_eq_right (by linarith : (8 * s - 5) - 2 ≤ 1),
            max_eq_right (by linarith : (-1 : ℝ) ≤ (8 * s - 5) - 2),
            min_eq_right (by linarith : 2 - (8 * s - 3) ≤ 1),
            max_eq_left (by linarith : 2 - (8 * s - 3) ≤ -1)]
          ext <;> dsimp only <;> ring
      · have h8_eq : sqPerimParam 1 (8 * 1) = sqPerimParam 1 0 := by
          have hP := hPeriod 0 1
          push_cast at hP
          simpa using hP
        rw [h8_eq, hEval 0 ⟨by norm_num, by norm_num⟩]
        dsimp only [tent]
        norm_num
    have h01 : sqPerimParam 1 (8 * (0 : ℝ)) = sqPerimParam 1 (8 * (1 : ℝ)) := by
      rw [hEq_Icc 0 ⟨by norm_num, by norm_num⟩, hEq_Icc 1 ⟨by norm_num, by norm_num⟩]
      dsimp only [tent]
      norm_num
    have hContOn : ContinuousOn (fun s : ℝ => sqPerimParam 1 (8 * s)) (Set.Icc 0 1) :=
      hCont_tent.continuousOn.congr (fun s hs => hEq_Icc s hs)
    exact AddCircle.liftIco_zero_continuous h01 hContOn

  have hBridge : ∀ x : ℝ,
      sqCircleMap (QuotientAddGroup.mk x) = sqPerimParam 1 (8 * x) := by
    intro x
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let m : ℤ := Int.floor x
    let t : ℝ := x - (m : ℝ)
    have ht : t ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by dsimp only [t, m]; linarith [Int.floor_le x],
       by dsimp only [t, m]; linarith [Int.lt_floor_add_one x]⟩
    have hmk_eq : (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = QuotientAddGroup.mk t := by
      change (x : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ))
      apply sub_eq_zero.mp
      rw [← AddCircle.coe_sub (1 : ℝ) x t]
      have hxt : x - t = (m : ℝ) := by dsimp only [t]; ring
      rw [hxt]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp [zsmul_eq_mul]⟩
    rw [hmk_eq]
    have hlift : sqCircleMap (QuotientAddGroup.mk t) = sqPerimParam 1 (8 * t) := by
      change AddCircle.liftIco (1 : ℝ) 0 (fun s : ℝ => sqPerimParam 1 (8 * s))
          (t : AddCircle (1 : ℝ)) = sqPerimParam 1 (8 * t)
      exact AddCircle.liftIco_zero_coe_apply ht
    rw [hlift]
    have h8x : 8 * x = 8 * t + 8 * (m : ℝ) := by dsimp only [t]; ring
    rw [h8x, hPeriod (8 * t) m]

  have hCont_perim : Continuous (sqPerimParam 1) := by
    have hEq : sqPerimParam 1 = fun s : ℝ => sqCircleMap (QuotientAddGroup.mk (s / 8)) := by
      funext s
      rw [hBridge (s / 8)]
      congr 1
      ring
    rw [hEq]
    exact hCont_sqCircle.comp (cov.continuous.comp (continuous_id.div_const 8))

  let ι_tor : R3 → R3 := fun q => BraidClosure.mkR3 (2 * q 0) (2 * q 1) (1 / 4)
  have hCont_ι : Continuous ι_tor := by
    refine hCont_mkR3 ?_ ?_ ?_
    · exact continuous_const.mul (hCont_coord 0)
    · exact continuous_const.mul (hCont_coord 1)
    · exact continuous_const
  have hι_props : ∀ q ∈ cylStrip116,
      max (|(ι_tor q) 0|) (|(ι_tor q) 1|) = 2 ∧
      plTorusDist (ι_tor q) = 1 / 4 ∧
      ι_tor q ∈ plSolidTorus (1 / 2) \ plCoreSquare := by
    intro q hq
    have h0 : (ι_tor q) 0 = 2 * q 0 := rfl
    have h1 : (ι_tor q) 1 = 2 * q 1 := rfl
    have h2 : (ι_tor q) 2 = 1 / 4 := rfl
    have hM : max (|(ι_tor q) 0|) (|(ι_tor q) 1|) = 2 := by
      rw [h0, h1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        ← mul_max_of_nonneg (|q 0|) (|q 1|) (by norm_num : (0 : ℝ) ≤ 2), hq.1]
      norm_num
    have hDist : plTorusDist (ι_tor q) = 1 / 4 := by
      unfold plTorusDist
      rw [hM, h2]
      norm_num
    refine ⟨hM, hDist, ⟨?_, ?_⟩⟩
    · change plTorusDist (ι_tor q) ≤ 1 / 2
      rw [hDist]
      norm_num
    · intro hCore
      have hc2 : (ι_tor q) 2 = 0 := hCore.2
      rw [h2] at hc2
      norm_num at hc2

  let lon_cyl : R3 → AddCircle (1 : ℝ) := fun q => modelLonProj (ι_tor q)
  have hCont_lon_cyl : ContinuousOn lon_cyl cylStrip116 :=
    hCont_lon.comp hCont_ι.continuousOn (fun q hq => (hι_props q hq).2.2.1)
  have hRoundtrip_cyl : ∀ q ∈ cylStrip116, sqCircleMap (lon_cyl q) = (q 0, q 1) := by
    intro q hq
    obtain ⟨hM, hDist, hMem⟩ := hι_props q hq
    have hParam := (hParam_proj (ι_tor q) hMem).2
    have hCoord01 : (sqPerimCoord 0 1).2 = 3 := by
      unfold sqPerimCoord
      norm_num
    have hProj2 : (modelTorusProj (ι_tor q)).2 = QuotientAddGroup.mk (3 / 8 : ℝ) := by
      unfold modelTorusProj sqCircleInv
      dsimp only
      have h2 : (ι_tor q) 2 = 1 / 4 := rfl
      rw [hM, hDist, h2]
      have h0 : ((2 : ℝ) - 2) / (1 / 4) = 0 := by norm_num
      have h1 : ((1 / 4 : ℝ) / (1 / 4)) = 1 := by norm_num
      rw [h0, h1, hCoord01]
    have hMerid : sqCircleMap (modelTorusProj (ι_tor q)).2 = (0, 1) := by
      rw [hProj2, hBridge (3 / 8), show (8 : ℝ) * (3 / 8) = 3 by norm_num,
        hEval 3 ⟨by norm_num, by norm_num⟩]
      norm_num
    have hProj1 : (modelTorusProj (ι_tor q)).1 = lon_cyl q := rfl
    have hEq0 : ((modelTorusParam (plTorusDist (ι_tor q)) (modelTorusProj (ι_tor q))) 0) =
        (ι_tor q) 0 := congrArg (fun v : R3 => v 0) hParam
    have hEq1 : ((modelTorusParam (plTorusDist (ι_tor q)) (modelTorusProj (ι_tor q))) 1) =
        (ι_tor q) 1 := congrArg (fun v : R3 => v 1) hParam
    change (2 + plTorusDist (ι_tor q) * (sqCircleMap (modelTorusProj (ι_tor q)).2).1) *
        (sqCircleMap (modelTorusProj (ι_tor q)).1).1 = 2 * q 0 at hEq0
    change (2 + plTorusDist (ι_tor q) * (sqCircleMap (modelTorusProj (ι_tor q)).2).1) *
        (sqCircleMap (modelTorusProj (ι_tor q)).1).2 = 2 * q 1 at hEq1
    rw [hMerid, hProj1, hDist] at hEq0 hEq1
    dsimp only at hEq0 hEq1
    ext <;> dsimp only <;> linarith

  let clamp1 : ℝ → ℝ := fun ζ => max (-1) (min 1 ζ)
  have hCont_clamp1 : Continuous clamp1 :=
    continuous_const.max (continuous_const.min continuous_id)
  have hClamp_abs : ∀ ζ : ℝ, |clamp1 ζ| ≤ 1 := by
    intro ζ
    exact abs_le.mpr ⟨le_max_left (-1) (min 1 ζ), max_le (by norm_num) (min_le_left 1 ζ)⟩
  have hClamp_id : ∀ ζ : ℝ, |ζ| ≤ 1 → clamp1 ζ = ζ := by
    intro ζ hζ
    rcases abs_le.mp hζ with ⟨hlo, hhi⟩
    dsimp only [clamp1]
    rw [min_eq_right hhi, max_eq_right hlo]

  let π_cyl : ℝ × ℝ → R3 := fun q =>
    let p := sqPerimParam 1 (8 * q.1)
    BraidClosure.mkR3 p.1 p.2 (clamp1 q.2)
  have hCont_p : Continuous (fun q : ℝ × ℝ => sqPerimParam 1 (8 * q.1)) :=
    hCont_perim.comp (continuous_const.mul continuous_fst)
  have hCont_π : Continuous π_cyl :=
    hCont_mkR3 (continuous_fst.comp hCont_p) (continuous_snd.comp hCont_p)
      (hCont_clamp1.comp continuous_snd)
  have hPeriod_π : ∀ θ ζ : ℝ, π_cyl (θ + 1, ζ) = π_cyl (θ, ζ) := by
    intro θ ζ
    dsimp only [π_cyl]
    have h8 : 8 * (θ + 1) = 8 * θ + 8 * ((1 : ℤ) : ℝ) := by push_cast; ring
    rw [h8, hPeriod (8 * θ) 1]
  have hMem_rim : ∀ q : ℝ × ℝ, π_cyl q ∈ cubeRim := by
    intro q
    have hmax : max (|(π_cyl q) 0|) (|(π_cyl q) 1|) = 1 := hNorm (8 * q.1)
    refine ⟨?_, hmax⟩
    intro i
    fin_cases i
    · change |(π_cyl q) 0| ≤ 1; exact le_trans (le_max_left _ _) (le_of_eq hmax)
    · change |(π_cyl q) 1| ≤ 1; exact le_trans (le_max_right _ _) (le_of_eq hmax)
    · change |clamp1 q.2| ≤ 1; exact hClamp_abs q.2
  have hMem_shell : ∀ q : ℝ × ℝ, π_cyl q ∈ cubeRimShell η_rim := by
    intro q
    have h := hMem_rim q
    exact ⟨h.1, by linarith [h.2, hη.1]⟩

  let g₀ : ℝ × ℝ → R3 := fun q => α_rim (π_cyl q)
  have hCont_g₀ : Continuous g₀ := hCont_α.comp_continuous hCont_π hMem_shell
  have hMaps_g₀ : ∀ q : ℝ × ℝ, g₀ q ∈ cylStrip116 := fun q => hMaps_α (hMem_rim q)
  have hPeriod_g₀ : ∀ θ ζ : ℝ, g₀ (θ + 1, ζ) = g₀ (θ, ζ) := by
    intro θ ζ
    dsimp only [g₀]
    rw [hPeriod_π θ ζ]

  let Φ : ℝ × ℝ → AddCircle (1 : ℝ) := fun q => lon_cyl (g₀ q)
  have hCont_Φ : Continuous Φ := hCont_lon_cyl.comp_continuous hCont_g₀ hMaps_g₀
  have hPeriod_Φ : ∀ θ ζ : ℝ, Φ (θ + 1, ζ) = Φ (θ, ζ) := by
    intro θ ζ
    dsimp only [Φ]
    rw [hPeriod_g₀ θ ζ]

  obtain ⟨e₀, he₀⟩ :=
    (QuotientAddGroup.mk_surjective :
      Function.Surjective (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))) (Φ (0, 0))
  let f₀ : C(ℝ × ℝ, ℝ) := ContinuousMap.const (ℝ × ℝ) e₀
  let H_rad : C(↑unitInterval × (ℝ × ℝ), AddCircle (1 : ℝ)) :=
    ⟨fun tq => Φ (tq.1.1 * tq.2.1, tq.1.1 * tq.2.2),
     hCont_Φ.comp
       (((continuous_subtype_val.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_subtype_val.comp continuous_fst).mul (continuous_snd.comp continuous_snd)))⟩
  have hH_0 : ∀ q : ℝ × ℝ, H_rad (0, q) = QuotientAddGroup.mk (f₀ q) := by
    intro q
    change Φ ((0 : unitInterval).1 * q.1, (0 : unitInterval).1 * q.2) = QuotientAddGroup.mk e₀
    have hz : (0 : unitInterval).1 = 0 := rfl
    rw [hz, zero_mul, zero_mul, he₀]
  let H_lift : C(↑unitInterval × (ℝ × ℝ), ℝ) := cov.liftHomotopy H_rad f₀ hH_0
  let Θ_tilde : ℝ × ℝ → ℝ := fun q => H_lift ((1 : unitInterval), q)
  have hCont_Θ : Continuous Θ_tilde :=
    H_lift.continuous.comp (continuous_const.prodMk continuous_id)
  have hProj_Θ : ∀ θ ζ : ℝ,
      (QuotientAddGroup.mk (Θ_tilde (θ, ζ)) : AddCircle (1 : ℝ)) = Φ (θ, ζ) := by
    intro θ ζ
    have hL := congr_fun (cov.liftHomotopy_lifts H_rad f₀ hH_0) ((1 : unitInterval), (θ, ζ))
    change (QuotientAddGroup.mk (Θ_tilde (θ, ζ)) : AddCircle (1 : ℝ)) =
      Φ ((1 : unitInterval).1 * θ, (1 : unitInterval).1 * ζ) at hL
    have h1 : (1 : unitInterval).1 = 1 := rfl
    rw [h1, one_mul, one_mul] at hL
    exact hL

  have hDiff_zero : ((Θ_tilde (1, 0) - Θ_tilde (0, 0) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub (1 : ℝ)]
    change (QuotientAddGroup.mk (Θ_tilde (1, 0)) : AddCircle (1 : ℝ)) -
        QuotientAddGroup.mk (Θ_tilde (0, 0)) = 0
    have hΦ10 : Φ (1, 0) = Φ (0, 0) := by simpa only [zero_add] using hPeriod_Φ 0 0
    rw [hProj_Θ 1 0, hProj_Θ 0 0, hΦ10, sub_self]
  obtain ⟨k, hk_smul⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hDiff_zero
  have hk_base : Θ_tilde (1, 0) = Θ_tilde (0, 0) + (k : ℝ) := by
    have hk1 : k • (1 : ℝ) = (k : ℝ) := by simp [zsmul_eq_mul]
    linarith
  have hShift_Θ1 : ∀ θ ζ : ℝ, Θ_tilde (θ + 1, ζ) = Θ_tilde (θ, ζ) + (k : ℝ) := by
    let g₁ : ℝ × ℝ → ℝ := fun q => Θ_tilde (q.1 + 1, q.2)
    let g₂ : ℝ × ℝ → ℝ := fun q => Θ_tilde q + (k : ℝ)
    have hg₁_cont : Continuous g₁ :=
      hCont_Θ.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
    have hg₂_cont : Continuous g₂ := hCont_Θ.add continuous_const
    have hCompEq : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₁ =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ g₂ := by
      funext ⟨θ, ζ⟩
      change (QuotientAddGroup.mk (Θ_tilde (θ + 1, ζ)) : AddCircle (1 : ℝ)) =
        ((Θ_tilde (θ, ζ) + (k : ℝ) : ℝ) : AddCircle (1 : ℝ))
      rw [hProj_Θ (θ + 1) ζ, hPeriod_Φ θ ζ, AddCircle.coe_add (1 : ℝ)]
      have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp [zsmul_eq_mul]⟩
      rw [hk0, add_zero]
      exact (hProj_Θ θ ζ).symm
    have hBase : g₁ (0, 0) = g₂ (0, 0) := by
      dsimp only [g₁, g₂]
      rw [zero_add]
      exact hk_base
    have hEqFun := cov.eq_of_comp_eq hg₁_cont hg₂_cont hCompEq (0, 0) hBase
    intro θ ζ
    exact congr_fun hEqFun (θ, ζ)

  have hShift_Θ_int : ∀ (m : ℤ) (θ ζ : ℝ),
      Θ_tilde (θ + (m : ℝ), ζ) = Θ_tilde (θ, ζ) + (m : ℝ) * (k : ℝ) := by
    intro m
    refine Int.induction_on m ?_ ?_ ?_
    · intro θ ζ
      simp
    · intro i ih θ ζ
      push_cast at ih ⊢
      have hstep : θ + ((i : ℝ) + 1) = (θ + (i : ℝ)) + 1 := by ring
      rw [hstep, hShift_Θ1 (θ + (i : ℝ)) ζ, ih θ ζ]
      ring
    · intro i ih θ ζ
      push_cast at ih ⊢
      have hprev := hShift_Θ1 (θ + (-(i : ℝ) - 1)) ζ
      have hstep : (θ + (-(i : ℝ) - 1)) + 1 = θ + -(i : ℝ) := by ring
      rw [hstep, ih θ ζ] at hprev
      linarith

  let g_tilde : ℝ × ℝ → ℝ × ℝ := fun q => (Θ_tilde q, (g₀ q) 2)
  have hCont_gtilde : Continuous g_tilde :=
    hCont_Θ.prodMk ((hCont_coord 2).comp hCont_g₀)
  have hShift_gtilde : ∀ θ ζ : ℝ,
      g_tilde (θ + 1, ζ) = ((g_tilde (θ, ζ)).1 + (k : ℝ), (g_tilde (θ, ζ)).2) := by
    intro θ ζ
    dsimp only [g_tilde]
    rw [hShift_Θ1 θ ζ, hPeriod_g₀ θ ζ]
  have hBound_gtilde : ∀ θ ζ : ℝ, |(g_tilde (θ, ζ)).2| < 1 / 16 :=
    fun θ ζ => (hMaps_g₀ (θ, ζ)).2
  have hReconstruct_g₀ : ∀ θ ζ : ℝ,
      let q_out := sqPerimParam 1 (8 * (g_tilde (θ, ζ)).1)
      g₀ (θ, ζ) = BraidClosure.mkR3 q_out.1 q_out.2 (g_tilde (θ, ζ)).2 := by
    intro θ ζ
    dsimp only [g_tilde]
    have hxy : sqPerimParam 1 (8 * Θ_tilde (θ, ζ)) = ((g₀ (θ, ζ)) 0, (g₀ (θ, ζ)) 1) := by
      rw [← hBridge (Θ_tilde (θ, ζ)), hProj_Θ θ ζ]
      exact hRoundtrip_cyl (g₀ (θ, ζ)) (hMaps_g₀ (θ, ζ))
    apply hR3_ext
    · change (g₀ (θ, ζ)) 0 = (sqPerimParam 1 (8 * Θ_tilde (θ, ζ))).1
      rw [hxy]
    · change (g₀ (θ, ζ)) 1 = (sqPerimParam 1 (8 * Θ_tilde (θ, ζ))).2
      rw [hxy]
    · rfl
  have hLift_gtilde : ∀ θ ζ : ℝ, |ζ| ≤ 1 →
      let p_in := sqPerimParam 1 (8 * θ)
      let q_out := sqPerimParam 1 (8 * (g_tilde (θ, ζ)).1)
      α_rim (BraidClosure.mkR3 p_in.1 p_in.2 ζ) =
        BraidClosure.mkR3 q_out.1 q_out.2 (g_tilde (θ, ζ)).2 := by
    intro θ ζ hζ
    dsimp only
    have hπ : BraidClosure.mkR3 (sqPerimParam 1 (8 * θ)).1 (sqPerimParam 1 (8 * θ)).2 ζ =
        π_cyl (θ, ζ) := by
      dsimp only [π_cyl]
      rw [hClamp_id ζ hζ]
    rw [hπ]
    exact hReconstruct_g₀ θ ζ

  have hk_ne : k ≠ 0 := by
    intro hk0
    have hΘ10 : Θ_tilde (1, 0) = Θ_tilde (0, 0) := by
      have h := hShift_Θ1 0 0
      rw [zero_add, hk0] at h
      simpa using h
    have hz10 : (g₀ (1, 0)) 2 = (g₀ (0, 0)) 2 := by
      have h := hPeriod_g₀ 0 0
      rw [zero_add] at h
      exact congrArg (fun v : R3 => v 2) h
    let θ_null : ℝ × ℝ → ℝ := fun x =>
      (1 - x.1) * Θ_tilde (x.2, 0) + x.1 * Θ_tilde (0, 0)
    let z_null : ℝ × ℝ → ℝ := fun x =>
      (1 - x.1) * (g₀ (x.2, 0)) 2 + x.1 * (g₀ (0, 0)) 2
    let H_null : ℝ × ℝ → R3 := fun x =>
      let q := sqPerimParam 1 (8 * θ_null x)
      BraidClosure.mkR3 q.1 q.2 (z_null x)
    have hCont_θn : Continuous θ_null :=
      ((continuous_const.sub continuous_fst).mul
        (hCont_Θ.comp (continuous_snd.prodMk continuous_const))).add
        (continuous_fst.mul continuous_const)
    have hCont_zn : Continuous z_null :=
      ((continuous_const.sub continuous_fst).mul
        (((hCont_coord 2).comp hCont_g₀).comp (continuous_snd.prodMk continuous_const))).add
        (continuous_fst.mul continuous_const)
    have hCont_qn : Continuous (fun x : ℝ × ℝ => sqPerimParam 1 (8 * θ_null x)) :=
      hCont_perim.comp (continuous_const.mul hCont_θn)
    have hCont_Hn : Continuous H_null :=
      hCont_mkR3 (continuous_fst.comp hCont_qn) (continuous_snd.comp hCont_qn) hCont_zn
    have hLoop_eq : ∀ t : ℝ, cubeRimLoop α_rim t = g₀ (t, 0) := by
      intro t
      unfold cubeRimLoop
      dsimp only [g₀, π_cyl]
      rw [hClamp_id 0 (by norm_num)]
    apply hEss_α
    refine ⟨H_null, hCont_Hn.continuousOn, ?_, ?_, ?_⟩
    · intro s ⟨hs0, hs1⟩ t _
      have h1s : 0 ≤ 1 - s := by linarith
      refine ⟨hNorm (8 * θ_null (s, t)), ?_⟩
      change |z_null (s, t)| < 1 / 16
      let a := (g₀ (t, 0)) 2
      let b := (g₀ (0, 0)) 2
      let M := max (|a|) (|b|)
      have ha : |a| < 1 / 16 := (hMaps_g₀ (t, 0)).2
      have hb : |b| < 1 / 16 := (hMaps_g₀ (0, 0)).2
      have hM_lt : M < 1 / 16 := max_lt ha hb
      have htri : |(1 - s) * a + s * b| ≤ M := by
        calc |(1 - s) * a + s * b|
            ≤ |(1 - s) * a| + |s * b| := abs_add_le _ _
          _ = |(1 - s)| * |a| + |s| * |b| := by rw [abs_mul, abs_mul]
          _ = (1 - s) * |a| + s * |b| := by rw [abs_of_nonneg h1s, abs_of_nonneg hs0]
          _ ≤ (1 - s) * M + s * M :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1s)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hs0)
          _ = M := by ring
      exact lt_of_le_of_lt htri hM_lt
    · intro t _
      rw [hLoop_eq t, hLoop_eq 0]
      constructor
      · have hθ0 : θ_null (0, t) = Θ_tilde (t, 0) := by dsimp only [θ_null]; ring
        have hz0 : z_null (0, t) = (g₀ (t, 0)) 2 := by dsimp only [z_null]; ring
        dsimp only [H_null]
        rw [hθ0, hz0]
        exact (hReconstruct_g₀ t 0).symm
      · have hθ1 : θ_null (1, t) = Θ_tilde (0, 0) := by dsimp only [θ_null]; ring
        have hz1 : z_null (1, t) = (g₀ (0, 0)) 2 := by dsimp only [z_null]; ring
        dsimp only [H_null]
        rw [hθ1, hz1]
        exact (hReconstruct_g₀ 0 0).symm
    · intro s _
      have hθs : θ_null (s, 0) = θ_null (s, 1) := by
        dsimp only [θ_null]
        rw [hΘ10]
      have hzs : z_null (s, 0) = z_null (s, 1) := by
        dsimp only [z_null]
        rw [hz10]
      dsimp only [H_null]
      rw [hθs, hzs]

  have hInj_gtilde : Set.InjOn g_tilde {q : ℝ × ℝ | |q.2| ≤ 1} := by
    rintro ⟨θ₁, ζ₁⟩ hζ₁ ⟨θ₂, ζ₂⟩ hζ₂ hEq
    rcases Prod.mk.inj hEq with ⟨hΘ_eq, hz_eq⟩
    have hg₀_eq : g₀ (θ₁, ζ₁) = g₀ (θ₂, ζ₂) := by
      have h1 := hReconstruct_g₀ θ₁ ζ₁
      have h2 := hReconstruct_g₀ θ₂ ζ₂
      dsimp only [g_tilde] at h1 h2
      rw [h1, h2, hΘ_eq, hz_eq]
    have hπ_eq : π_cyl (θ₁, ζ₁) = π_cyl (θ₂, ζ₂) :=
      hInj_α (hMem_shell (θ₁, ζ₁)) (hMem_shell (θ₂, ζ₂)) hg₀_eq
    have hζ_eq : ζ₁ = ζ₂ := by
      have hc := congrArg (fun v : R3 => v 2) hπ_eq
      change clamp1 ζ₁ = clamp1 ζ₂ at hc
      rw [hClamp_id ζ₁ hζ₁, hClamp_id ζ₂ hζ₂] at hc
      exact hc
    have hp_eq : sqPerimParam 1 (8 * θ₁) = sqPerimParam 1 (8 * θ₂) :=
      Prod.ext (congrArg (fun v : R3 => v 0) hπ_eq) (congrArg (fun v : R3 => v 1) hπ_eq)
    let m₁ : ℤ := Int.floor θ₁
    let m₂ : ℤ := Int.floor θ₂
    let t₁ : ℝ := θ₁ - (m₁ : ℝ)
    let t₂ : ℝ := θ₂ - (m₂ : ℝ)
    have ht₁ : 8 * t₁ ∈ Set.Ico (0 : ℝ) 8 :=
      ⟨by dsimp only [t₁, m₁]; linarith [Int.floor_le θ₁],
       by dsimp only [t₁, m₁]; linarith [Int.lt_floor_add_one θ₁]⟩
    have ht₂ : 8 * t₂ ∈ Set.Ico (0 : ℝ) 8 :=
      ⟨by dsimp only [t₂, m₂]; linarith [Int.floor_le θ₂],
       by dsimp only [t₂, m₂]; linarith [Int.lt_floor_add_one θ₂]⟩
    have h8₁ : 8 * θ₁ = 8 * t₁ + 8 * (m₁ : ℝ) := by dsimp only [t₁]; ring
    have h8₂ : 8 * θ₂ = 8 * t₂ + 8 * (m₂ : ℝ) := by dsimp only [t₂]; ring
    rw [h8₁, hPeriod (8 * t₁) m₁, h8₂, hPeriod (8 * t₂) m₂] at hp_eq
    have h8t_eq : 8 * t₁ = 8 * t₂ := hInj_perim (8 * t₁) (8 * t₂) ht₁ ht₂ hp_eq
    have ht_eq : t₁ = t₂ := by linarith
    let m : ℤ := m₁ - m₂
    have hθ_diff : θ₁ = θ₂ + (m : ℝ) := by
      dsimp only [m]
      push_cast
      dsimp only [t₁, t₂] at ht_eq
      linarith
    have hsh := hShift_Θ_int m θ₂ ζ₁
    have hΘ_eq' : Θ_tilde (θ₁, ζ₁) = Θ_tilde (θ₂, ζ₁) := by rw [hΘ_eq, hζ_eq]
    rw [← hθ_diff, hΘ_eq'] at hsh
    have hmk0 : (m : ℝ) * (k : ℝ) = 0 := by linarith
    have hmk_int : m * k = 0 := by exact_mod_cast hmk0
    have hm0 : m = 0 := (mul_eq_zero.mp hmk_int).resolve_right hk_ne
    have hθ_eq : θ₁ = θ₂ := by
      rw [hθ_diff, hm0]
      simp
    exact Prod.ext hθ_eq hζ_eq

  exact ⟨hRefl, hInj_perim, k, g_tilde, hk_ne, hCont_gtilde, hShift_gtilde,
    hBound_gtilde, hInj_gtilde, hLift_gtilde⟩


theorem fat_shell_chamber_slice_lifted_pa : ∀ (η_rim : ℝ) (α_rim : R3 → R3),
      η_rim ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      IsPiecewiseAffineMapOn (cubeRimShell η_rim) α_rim →
      Set.MapsTo α_rim cubeRim cylStrip116 →
      ∀ g_tilde : ℝ × ℝ → ℝ × ℝ,
        Continuous g_tilde →
        (∀ θ ζ : ℝ, |ζ| ≤ 1 →
          let p_in := sqPerimParam 1 (8 * θ)
          let q_out := sqPerimParam 1 (8 * (g_tilde (θ, ζ)).1)
          α_rim (BraidClosure.mkR3 p_in.1 p_in.2 ζ) =
            BraidClosure.mkR3 q_out.1 q_out.2 (g_tilde (θ, ζ)).2) →
        IsPiecewiseAffineMapOn
          {p : R3 | -1 ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
          (liftStrip2D g_tilde) :=
by
  classical
  intro η_rim α_rim hη hPA_α hMaps_α g_tilde hCont_g hLift_g

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  
  
  
  let W_wide : Set R3 := {p : R3 | -1 ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
  let H_wide : PolyCell3 :=
    [(BraidClosure.mkR3 1 0 0, 1),
     (BraidClosure.mkR3 (-1) 0 0, 1),
     (BraidClosure.mkR3 0 1 0, 1),
     (BraidClosure.mkR3 0 (-1) 0, 1),
     (BraidClosure.mkR3 0 0 1, 1),
     (BraidClosure.mkR3 0 0 (-1), 0)]

  have hi_e0 : ∀ p : R3, inner ℝ (BraidClosure.mkR3 1 0 0) p = p 0 := by
    intro p
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]

  have hCellEq_wide : polyCellSet H_wide = W_wide := by
    ext p
    have hi2 : inner ℝ (BraidClosure.mkR3 (-1) 0 0) p = -p 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
    have hi3 : inner ℝ (BraidClosure.mkR3 0 1 0) p = p 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
    have hi4 : inner ℝ (BraidClosure.mkR3 0 (-1) 0) p = -p 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
    have hi5 : inner ℝ (BraidClosure.mkR3 0 0 1) p = p 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
    have hi6 : inner ℝ (BraidClosure.mkR3 0 0 (-1)) p = -p 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
    simp only [polyCellSet, H_wide, W_wide, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, hi_e0, hi2, hi3, hi4, hi5, hi6, abs_le]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by linarith, h1, ⟨by linarith, h3⟩, by linarith, h5⟩
    · rintro ⟨h1, h2, ⟨h3a, h3b⟩, h4, h5⟩
      exact ⟨h2, by linarith, h3b, by linarith, h5, by linarith⟩

  have hPart_wide : IsPolyCellPartition W_wide [H_wide] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H' hH'
      rcases List.mem_singleton.mp hH' with rfl
      rw [hCellEq_wide]
      let m_box : R3 := BraidClosure.mkR3 0 0 (1 / 2)
      refine ⟨m_box, mem_interior.mpr ⟨Metric.ball m_box (1 / 4), ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (by norm_num)⟩⟩
      intro p hp
      rw [Metric.mem_ball, dist_eq_norm] at hp
      have hc0 : |(p - m_box) 0| ≤ ‖p - m_box‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p - m_box) 0
      have hc1 : |(p - m_box) 1| ≤ ‖p - m_box‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p - m_box) 1
      have hc2 : |(p - m_box) 2| ≤ ‖p - m_box‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p - m_box) 2
      have hd0 : |p 0 - 0| < 1 / 4 := lt_of_le_of_lt hc0 hp
      have hd1 : |p 1 - 0| < 1 / 4 := lt_of_le_of_lt hc1 hp
      have hd2 : |p 2 - 1 / 2| < 1 / 4 := lt_of_le_of_lt hc2 hp
      rcases abs_lt.mp hd0 with ⟨hd0a, hd0b⟩
      rcases abs_lt.mp hd1 with ⟨hd1a, hd1b⟩
      rcases abs_lt.mp hd2 with ⟨hd2a, hd2b⟩
      exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩
    · intro i j hij
      exfalso
      apply hij
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact Fin.ext (by omega)
    · ext p
      simp only [List.mem_singleton, exists_eq_left, Set.mem_ofPred_eq, hCellEq_wide]

  have hCont_lift : ContinuousOn (liftStrip2D g_tilde) W_wide := by
    have hCont_pair : Continuous (fun p : R3 => g_tilde (p 0, p 1)) :=
      hCont_g.comp ((hCont_coord 0).prodMk (hCont_coord 1))
    have hCont_glob : Continuous (liftStrip2D g_tilde) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [liftStrip2D, BraidClosure.mkR3]
      · exact continuous_fst.comp hCont_pair
      · exact continuous_snd.comp hCont_pair
      · exact hCont_coord 2
    exact hCont_glob.continuousOn

  
  
  
  have hAffPullback : ∀ (B : R3 →ᵃ[ℝ] R3) (n p : R3) (c : ℝ),
      inner ℝ n (B p) ≤ c ↔
        inner ℝ (LinearMap.adjoint B.linear n) p ≤ c - inner ℝ n (B 0) := by
    intro B n p c
    have hBp : B p = B.linear p + B 0 := by
      simpa [vadd_eq_add, add_comm] using B.map_vadd 0 p
    rw [hBp, inner_add_right, ← LinearMap.adjoint_inner_left]
    constructor <;> intro h <;> linarith

  
  
  
  have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    simp only [inner_add_right, inner_smul_right]
    have h1 : a * inner ℝ p.1 x ≤ a * p.2 := mul_le_mul_of_nonneg_left (hx p hp) ha
    have h2 : b * inner ℝ p.1 y ≤ b * p.2 := mul_le_mul_of_nonneg_left (hy p hp) hb
    have h3 : a * p.2 + b * p.2 = p.2 := by rw [← add_mul, hab, one_mul]
    linarith

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x
      simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const

  have hClosIntCell : ∀ H : PolyCell3, (interior (polyCellSet H)).Nonempty →
      closure (interior (polyCellSet H)) = polyCellSet H := by
    intro H hNe
    exact ((hConvCell H).closure_interior_eq_closure_of_nonempty_interior hNe).trans
      (hClosedCell H).closure_eq

  let DisjInt : PolyCell3 → PolyCell3 → Prop :=
    fun H₁ H₂ => Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))

  have hPairwise_iff_fin : ∀ cells : List PolyCell3,
      List.Pairwise DisjInt cells ↔
        (∀ i j : Fin cells.length, i ≠ j → DisjInt cells[i] cells[j]) := by
    intro cells
    rw [List.pairwise_iff_getElem]
    constructor
    · intro h i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact h i.val j.val i.isLt j.isLt hlt
      · exact absurd (Fin.ext heq) hij
      · exact (h j.val i.val j.isLt i.isLt hgt).symm
    · intro h i j hi hj hlt
      exact h ⟨i, hi⟩ ⟨j, hj⟩ (fun heq => Nat.ne_of_lt hlt (Fin.mk.inj heq))

  let stepCell : R3 → ℝ → PolyCell3 → List PolyCell3 := fun w d H =>
    if (∃ z ∈ interior (polyCellSet H), inner ℝ w z < d) ∧
       (∃ z ∈ interior (polyCellSet H), d < inner ℝ w z)
    then [(w, d) :: H, (-w, -d) :: H]
    else [H]

  have hStepCellProps : ∀ (w : R3) (d : ℝ) (H : PolyCell3),
      (interior (polyCellSet H)).Nonempty →
      (∀ H' ∈ stepCell w d H, (interior (polyCellSet H')).Nonempty) ∧
      List.Pairwise DisjInt (stepCell w d H) ∧
      (∀ H' ∈ stepCell w d H, polyCellSet H' ⊆ polyCellSet H) ∧
      (∀ x ∈ polyCellSet H, ∃ H' ∈ stepCell w d H, x ∈ polyCellSet H') ∧
      (∀ H' ∈ stepCell w d H,
        (∀ x ∈ polyCellSet H', inner ℝ w x ≤ d) ∨
        (∀ x ∈ polyCellSet H', d ≤ inner ℝ w x)) := by
    intro w d H hNe
    dsimp only [stepCell]
    split_ifs with hBoth
    · rcases hBoth with ⟨⟨z_neg, hz_neg_int, hz_neg_lt⟩, ⟨z_pos, hz_pos_int, hz_pos_gt⟩⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro H' hH'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hH'
        rcases hH' with rfl | rfl
        · have hOpen_neg : IsOpen (interior (polyCellSet H) ∩ {z : R3 | inner ℝ w z < d}) :=
            isOpen_interior.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
          refine ⟨z_neg, interior_maximal ?_ hOpen_neg ⟨hz_neg_int, hz_neg_lt⟩⟩
          intro z ⟨hz_int, hz_lt⟩ p hp
          rcases List.mem_cons.mp hp with rfl | hp_tail
          · exact le_of_lt hz_lt
          · exact interior_subset hz_int p hp_tail
        · have hOpen_pos : IsOpen (interior (polyCellSet H) ∩ {z : R3 | d < inner ℝ w z}) :=
            isOpen_interior.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
          refine ⟨z_pos, interior_maximal ?_ hOpen_pos ⟨hz_pos_int, hz_pos_gt⟩⟩
          intro z ⟨hz_int, hz_gt⟩ p hp
          change d < inner ℝ w z at hz_gt
          rcases List.mem_cons.mp hp with rfl | hp_tail
          · dsimp only
            rw [inner_neg_left]
            linarith
          · exact interior_subset hz_int p hp_tail
      · rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_singleton _ _⟩
        intro H₂ hH₂
        rcases List.mem_singleton.mp hH₂ with rfl
        dsimp only [DisjInt]
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have hw_ne : w ≠ 0 := by
          intro hw0
          subst hw0
          simp only [inner_zero_left] at hz_neg_lt hz_pos_gt
          linarith
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        have hx_ge : d ≤ inner ℝ w x := by
          have h := interior_subset hx₂ (-w, -d) List.mem_cons_self
          dsimp only at h
          rw [inner_neg_left] at h
          linarith
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx₁
        let t : ℝ := ε / (2 * ‖w‖)
        have ht_pos : 0 < t := div_pos hε (by linarith)
        let y : R3 := x + t • w
        have hy_ball : y ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_eq_norm, show y - x = t • w by dsimp [y]; abel,
            norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have htw : t * ‖w‖ = ε / 2 := by
            dsimp [t]
            field_simp [ne_of_gt hw_pos]
          linarith
        have hy_le : inner ℝ w y ≤ d :=
          (interior_subset (hBall hy_ball)) (w, d) List.mem_cons_self
        dsimp only [y] at hy_le
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hy_le
        have hpos_step : 0 < t * ‖w‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hw_pos)
        linarith
      · intro H' hH' x hx p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hH'
        rcases hH' with rfl | rfl
        · exact hx p (List.mem_cons_of_mem _ hp)
        · exact hx p (List.mem_cons_of_mem _ hp)
      · intro x hx
        rcases le_total (inner ℝ w x) d with hle | hge
        · refine ⟨(w, d) :: H, List.mem_cons_self, ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp_tail
          · exact hle
          · exact hx p hp_tail
        · refine ⟨(-w, -d) :: H, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp_tail
          · dsimp only
            rw [inner_neg_left]
            linarith
          · exact hx p hp_tail
      · intro H' hH'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hH'
        rcases hH' with rfl | rfl
        · left
          intro x hx
          exact hx (w, d) List.mem_cons_self
        · right
          intro x hx
          have h := hx (-w, -d) List.mem_cons_self
          dsimp only at h
          rw [inner_neg_left] at h
          linarith
    · refine ⟨?_, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
      · intro H' hH'
        rw [List.mem_singleton.mp hH']
        exact hNe
      · intro H' hH'
        rw [List.mem_singleton.mp hH']
      · intro x hx
        exact ⟨H, List.mem_cons_self, hx⟩
      · intro H' hH'
        rw [List.mem_singleton.mp hH']
        rw [not_and_or] at hBoth
        rcases hBoth with hNoNeg | hNoPos
        · right
          have hSubInt : interior (polyCellSet H) ⊆ {x : R3 | d ≤ inner ℝ w x} := by
            intro z hz
            by_contra hlt
            exact hNoNeg ⟨z, hz, not_le.mp hlt⟩
          have hSubClos := closure_minimal hSubInt
            (isClosed_le continuous_const (continuous_const.inner continuous_id))
          rw [hClosIntCell H hNe] at hSubClos
          exact fun x hx => hSubClos hx
        · left
          have hSubInt : interior (polyCellSet H) ⊆ {x : R3 | inner ℝ w x ≤ d} := by
            intro z hz
            by_contra hgt
            exact hNoPos ⟨z, hz, not_le.mp hgt⟩
          have hSubClos := closure_minimal hSubInt
            (isClosed_le (continuous_const.inner continuous_id) continuous_const)
          rw [hClosIntCell H hNe] at hSubClos
          exact fun x hx => hSubClos hx

  have hFlatMapProps : ∀ (w : R3) (d : ℝ) (cells : List PolyCell3),
      (∀ H ∈ cells, (interior (polyCellSet H)).Nonempty) →
      List.Pairwise DisjInt cells →
      let cells' := cells.flatMap (stepCell w d)
      (∀ H' ∈ cells', (interior (polyCellSet H')).Nonempty) ∧
      List.Pairwise DisjInt cells' ∧
      (∀ H' ∈ cells', ∃ H ∈ cells, polyCellSet H' ⊆ polyCellSet H) ∧
      (∀ x : R3, (∃ H ∈ cells, x ∈ polyCellSet H) ↔ (∃ H' ∈ cells', x ∈ polyCellSet H')) ∧
      (∀ H' ∈ cells',
        (∀ x ∈ polyCellSet H', inner ℝ w x ≤ d) ∨
        (∀ x ∈ polyCellSet H', d ≤ inner ℝ w x)) := by
    intro w d cells
    induction cells with
    | nil =>
      intro _ _
      simp
    | cons H rest ih =>
      intro hNe hPW
      rw [List.pairwise_cons] at hPW
      rcases hPW with ⟨hHeadDisj, hTailPW⟩
      have hH_ne : (interior (polyCellSet H)).Nonempty := hNe H List.mem_cons_self
      have hRest_ne : ∀ H₂ ∈ rest, (interior (polyCellSet H₂)).Nonempty :=
        fun H₂ hH₂ => hNe H₂ (List.mem_cons_of_mem _ hH₂)
      obtain ⟨hS_ne, hS_pw, hS_sub, hS_cov, hS_sgn⟩ := hStepCellProps w d H hH_ne
      obtain ⟨hR_ne, hR_pw, hR_sub, hR_cov, hR_sgn⟩ := ih hRest_ne hTailPW
      dsimp only
      rw [List.flatMap_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro H' hH'
        rcases List.mem_append.mp hH' with h1 | h2
        · exact hS_ne H' h1
        · exact hR_ne H' h2
      · rw [List.pairwise_append]
        refine ⟨hS_pw, hR_pw, ?_⟩
        intro a ha b hb
        obtain ⟨H₂, hH₂, hSub_b⟩ := hR_sub b hb
        exact (hHeadDisj H₂ hH₂).mono (interior_mono (hS_sub a ha)) (interior_mono hSub_b)
      · intro H' hH'
        rcases List.mem_append.mp hH' with h1 | h2
        · exact ⟨H, List.mem_cons_self, hS_sub H' h1⟩
        · obtain ⟨H₂, hH₂, hSub₂⟩ := hR_sub H' h2
          exact ⟨H₂, List.mem_cons_of_mem _ hH₂, hSub₂⟩
      · intro x
        constructor
        · rintro ⟨H₀, hH₀, hx⟩
          rcases List.mem_cons.mp hH₀ with rfl | hH₀_rest
          · obtain ⟨H', hH', hx'⟩ := hS_cov x hx
            exact ⟨H', List.mem_append.mpr (Or.inl hH'), hx'⟩
          · obtain ⟨H', hH', hx'⟩ := (hR_cov x).mp ⟨H₀, hH₀_rest, hx⟩
            exact ⟨H', List.mem_append.mpr (Or.inr hH'), hx'⟩
        · rintro ⟨H', hH', hx'⟩
          rcases List.mem_append.mp hH' with h1 | h2
          · exact ⟨H, List.mem_cons_self, hS_sub H' h1 hx'⟩
          · obtain ⟨H₀, hH₀, hx₀⟩ := (hR_cov x).mpr ⟨H', h2, hx'⟩
            exact ⟨H₀, List.mem_cons_of_mem _ hH₀, hx₀⟩
      · intro H' hH'
        rcases List.mem_append.mp hH' with h1 | h2
        · exact hS_sgn H' h1
        · exact hR_sgn H' h2

  have polycell_bisect_by_planes : ∀ (X : Set R3) (cells₀ : List PolyCell3)
      (planes : List (R3 × ℝ)),
      IsPolyCellPartition X cells₀ →
      ∃ cells : List PolyCell3,
        IsPolyCellPartition X cells ∧
        (∀ H' ∈ cells, ∃ H ∈ cells₀, polyCellSet H' ⊆ polyCellSet H) ∧
        (∀ H' ∈ cells, ∀ pl ∈ planes,
          (∀ x ∈ polyCellSet H', inner ℝ pl.1 x ≤ pl.2) ∨
          (∀ x ∈ polyCellSet H', pl.2 ≤ inner ℝ pl.1 x)) := by
    intro X cells₀ planes hPart₀
    induction planes with
    | nil =>
      exact ⟨cells₀, hPart₀, fun H hH => ⟨H, hH, Set.Subset.rfl⟩,
        fun _ _ pl hpl => absurd hpl List.not_mem_nil⟩
    | cons pl rest ih =>
      obtain ⟨cells₁, hPart₁, hSub₁, hSign₁⟩ := ih
      have hPW₁ : List.Pairwise DisjInt cells₁ :=
        (hPairwise_iff_fin cells₁).mpr hPart₁.2.1
      obtain ⟨hNe₂, hPW₂, hSub₂, hCov₂, hSign_pl⟩ :=
        hFlatMapProps pl.1 pl.2 cells₁ hPart₁.1 hPW₁
      let cells₂ := cells₁.flatMap (stepCell pl.1 pl.2)
      refine ⟨cells₂, ⟨hNe₂, (hPairwise_iff_fin cells₂).mp hPW₂, ?_⟩, ?_, ?_⟩
      · ext x
        rw [hPart₁.2.2]
        exact hCov₂ x
      · intro H'' hH''
        obtain ⟨H₁, hH₁, hSub_21⟩ := hSub₂ H'' hH''
        obtain ⟨H₀, hH₀, hSub_10⟩ := hSub₁ H₁ hH₁
        exact ⟨H₀, hH₀, Set.Subset.trans hSub_21 hSub_10⟩
      · intro H'' hH'' p hp
        rcases List.mem_cons.mp hp with rfl | hp_rest
        · exact hSign_pl H'' hH''
        · obtain ⟨H₁, hH₁, hSub_21⟩ := hSub₂ H'' hH''
          rcases hSign₁ H₁ hH₁ p hp_rest with hle | hge
          · exact Or.inl fun x hx => hle x (hSub_21 hx)
          · exact Or.inr fun x hx => hge x (hSub_21 hx)

  
  
  
  have hPerimPeriod8 : ∀ (s : ℝ) (m : ℤ),
      sqPerimParam 1 (s + 8 * (m : ℝ)) = sqPerimParam 1 s := by
    intro s m
    have hdiv : (s + 8 * (m : ℝ)) / (8 * (1 : ℝ)) = s / (8 * (1 : ℝ)) + (m : ℝ) := by ring
    have hfl : Int.floor ((s + 8 * (m : ℝ)) / (8 * (1 : ℝ))) =
        Int.floor (s / (8 * (1 : ℝ))) + m := by
      rw [hdiv, Int.floor_add_intCast]
    have hu : (s + 8 * (m : ℝ)) - (8 * (1 : ℝ)) *
        (Int.floor ((s + 8 * (m : ℝ)) / (8 * (1 : ℝ))) : ℝ) =
        s - (8 * (1 : ℝ)) * (Int.floor (s / (8 * (1 : ℝ))) : ℝ) := by
      rw [hfl]
      push_cast
      ring
    unfold sqPerimParam
    dsimp only
    rw [hu]

  have hPerim08 : ∀ s : ℝ, 0 ≤ s → s < 8 →
      sqPerimParam 1 s =
        if s < 2 then (1, -1 + s)
        else if s < 4 then (3 - s, 1)
        else if s < 6 then (-1, 5 - s)
        else (-7 + s, -1) := by
    intro s hs0 hs8
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hfl : Int.floor (s / (8 * (1 : ℝ))) = 0 := by
      rw [Int.floor_eq_iff]
      constructor <;> norm_num <;> linarith
    have hu : s - (8 * (1 : ℝ)) * (Int.floor (s / (8 * (1 : ℝ))) : ℝ) = s := by
      rw [hfl]
      ring
    unfold sqPerimParam
    rw [ite_eq_right hr]
    dsimp only
    rw [hu]
    norm_num

  have hQ0 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 4 →
      sqPerimParam 1 (8 * θ) = (1, 8 * θ - 1) := by
    intro θ hlo hhi
    rcases lt_or_eq_of_le hhi with hlt | rfl
    · rw [hPerim08 (8 * θ) (by linarith) (by linarith), ite_eq_left (by linarith)]
      exact Prod.ext rfl (by ring)
    · rw [hPerim08 (8 * (1 / 4)) (by norm_num) (by norm_num)]
      norm_num

  have hQ1 : ∀ θ : ℝ, 1 / 4 ≤ θ → θ ≤ 1 / 2 →
      sqPerimParam 1 (8 * θ) = (-8 * θ + 3, 1) := by
    intro θ hlo hhi
    rcases lt_or_eq_of_le hhi with hlt | rfl
    · rw [hPerim08 (8 * θ) (by linarith) (by linarith),
        ite_eq_right (by linarith), ite_eq_left (by linarith)]
      exact Prod.ext (by ring) rfl
    · rw [hPerim08 (8 * (1 / 2)) (by norm_num) (by norm_num)]
      norm_num

  have hQ2 : ∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 3 / 4 →
      sqPerimParam 1 (8 * θ) = (-1, -8 * θ + 5) := by
    intro θ hlo hhi
    rcases lt_or_eq_of_le hhi with hlt | rfl
    · rw [hPerim08 (8 * θ) (by linarith) (by linarith),
        ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
      exact Prod.ext rfl (by ring)
    · rw [hPerim08 (8 * (3 / 4)) (by norm_num) (by norm_num)]
      norm_num

  have hQ3 : ∀ θ : ℝ, 3 / 4 ≤ θ → θ ≤ 1 →
      sqPerimParam 1 (8 * θ) = (8 * θ - 7, -1) := by
    intro θ hlo hhi
    rcases lt_or_eq_of_le hhi with hlt | rfl
    · rw [hPerim08 (8 * θ) (by linarith) (by linarith),
        ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
      exact Prod.ext (by ring) rfl
    · have h8 : (8 : ℝ) * 1 = 0 + 8 * ((1 : ℤ) : ℝ) := by norm_num
      rw [h8, hPerimPeriod8 0 1, hPerim08 0 (by norm_num) (by norm_num)]
      norm_num

  let mkRimAff : ℝ → ℝ → ℝ → ℝ → (R3 →ᵃ[ℝ] R3) := fun a₀ d₀ a₁ d₁ =>
    let lin : R3 →ₗ[ℝ] R3 :=
      { toFun := fun p => BraidClosure.mkR3 (a₀ * p 0) (a₁ * p 0) (p 1)
        map_add' := fun x y => by
          apply hR3_ext
          · change a₀ * (x 0 + y 0) = a₀ * x 0 + a₀ * y 0; ring
          · change a₁ * (x 0 + y 0) = a₁ * x 0 + a₁ * y 0; ring
          · rfl
        map_smul' := fun r x => by
          apply hR3_ext
          · change a₀ * (r * x 0) = r * (a₀ * x 0); ring
          · change a₁ * (r * x 0) = r * (a₁ * x 0); ring
          · rfl }
    lin.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 d₀ d₁ 0)

  have hMkRimAff_eval : ∀ (a₀ d₀ a₁ d₁ : ℝ) (p : R3),
      mkRimAff a₀ d₀ a₁ d₁ p = BraidClosure.mkR3 (a₀ * p 0 + d₀) (a₁ * p 0 + d₁) (p 1) := by
    intro a₀ d₀ a₁ d₁ p
    apply hR3_ext
    · rfl
    · rfl
    · change p 1 + 0 = p 1; ring

  have hRimHelper : ∀ x y z : ℝ,
      ((|x| = 1 ∧ |y| ≤ 1) ∨ (|y| = 1 ∧ |x| ≤ 1)) → |z| ≤ 1 →
      BraidClosure.mkR3 x y z ∈ cubeRim := by
    intro x y z hxy hz
    have hmax : max (|x|) (|y|) = 1 := by
      rcases hxy with ⟨hx1, hy1⟩ | ⟨hy1, hx1⟩
      · rw [hx1]; exact max_eq_left hy1
      · rw [hy1]; exact max_eq_right hx1
    refine ⟨?_, hmax⟩
    intro i
    fin_cases i
    · change |x| ≤ 1; exact le_trans (le_max_left _ _) (le_of_eq hmax)
    · change |y| ≤ 1; exact le_trans (le_max_right _ _) (le_of_eq hmax)
    · exact hz

  have hMkCongr : ∀ {x₁ y₁ x₂ y₂ z : ℝ}, x₁ = x₂ → y₁ = y₂ →
      BraidClosure.mkR3 x₁ y₁ z = BraidClosure.mkR3 x₂ y₂ z := by
    rintro _ _ _ _ _ rfl rfl
    rfl

  have sq_perim_quarter_affine_charts : ∀ j : Fin 8,
      ∃ L : R3 →ᵃ[ℝ] R3, ∀ p : R3,
        ((j.val : ℝ) - 4) / 4 ≤ p 0 →
        p 0 ≤ ((j.val : ℝ) - 3) / 4 →
        |p 1| ≤ 1 →
        let p_in := sqPerimParam 1 (8 * p 0)
        L p = BraidClosure.mkR3 p_in.1 p_in.2 (p 1) ∧ L p ∈ cubeRim := by
    intro j
    fin_cases j
    · refine ⟨mkRimAff 0 1 8 7, fun p hlo hhi hp1 => ?_⟩
      dsimp only at hlo hhi ⊢
      have hsh : 8 * p 0 = 8 * (p 0 + 1) + 8 * ((-1 : ℤ) : ℝ) := by push_cast; ring
      have hsq : sqPerimParam 1 (8 * p 0) = (1, 8 * p 0 + 7) := by
        rw [hsh, hPerimPeriod8 _ (-1), hQ0 (p 0 + 1) (by linarith) (by linarith)]
        exact Prod.ext rfl (by ring)
      rw [hMkRimAff_eval, hsq]
      refine ⟨hMkCongr (by ring) (by ring), ?_⟩
      exact hRimHelper _ _ _ (Or.inl ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩) hp1
    · refine ⟨mkRimAff (-8) (-5) 0 1, fun p hlo hhi hp1 => ?_⟩
      dsimp only at hlo hhi ⊢
      have hsh : 8 * p 0 = 8 * (p 0 + 1) + 8 * ((-1 : ℤ) : ℝ) := by push_cast; ring
      have hsq : sqPerimParam 1 (8 * p 0) = (-8 * p 0 - 5, 1) := by
        rw [hsh, hPerimPeriod8 _ (-1), hQ1 (p 0 + 1) (by linarith) (by linarith)]
        exact Prod.ext (by ring) rfl
      rw [hMkRimAff_eval, hsq]
      refine ⟨hMkCongr (by ring) (by ring), ?_⟩
      exact hRimHelper _ _ _ (Or.inr ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩) hp1
    · refine ⟨mkRimAff 0 (-1) (-8) (-3), fun p hlo hhi hp1 => ?_⟩
      dsimp only at hlo hhi ⊢
      have hsh : 8 * p 0 = 8 * (p 0 + 1) + 8 * ((-1 : ℤ) : ℝ) := by push_cast; ring
      have hsq : sqPerimParam 1 (8 * p 0) = (-1, -8 * p 0 - 3) := by
        rw [hsh, hPerimPeriod8 _ (-1), hQ2 (p 0 + 1) (by linarith) (by linarith)]
        exact Prod.ext rfl (by ring)
      rw [hMkRimAff_eval, hsq]
      refine ⟨hMkCongr (by ring) (by ring), ?_⟩
      exact hRimHelper _ _ _ (Or.inl ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩) hp1
    · refine ⟨mkRimAff 8 1 0 (-1), fun p hlo hhi hp1 => ?_⟩
      dsimp only at hlo hhi ⊢
      have hsh : 8 * p 0 = 8 * (p 0 + 1) + 8 * ((-1 : ℤ) : ℝ) := by push_cast; ring
      have hsq : sqPerimParam 1 (8 * p 0) = (8 * p 0 + 1, -1) := by
        rw [hsh, hPerimPeriod8 _ (-1), hQ3 (p 0 + 1) (by linarith) (by linarith)]
        exact Prod.ext (by ring) rfl
      rw [hMkRimAff_eval, hsq]
      refine ⟨hMkCongr (by ring) (by ring), ?_⟩
      exact hRimHelper _ _ _ (Or.inr ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩) hp1
    · refine ⟨mkRimAff 0 1 8 (-1), fun p hlo hhi hp1 => ?_⟩
      dsimp only at hlo hhi ⊢
      have hsq : sqPerimParam 1 (8 * p 0) = (1, 8 * p 0 - 1) :=
        hQ0 (p 0) (by linarith) (by linarith)
      rw [hMkRimAff_eval, hsq]
      refine ⟨hMkCongr (by ring) (by ring), ?_⟩
      exact hRimHelper _ _ _ (Or.inl ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩) hp1
    · refine ⟨mkRimAff (-8) 3 0 1, fun p hlo hhi hp1 => ?_⟩
      dsimp only at hlo hhi ⊢
      have hsq : sqPerimParam 1 (8 * p 0) = (-8 * p 0 + 3, 1) :=
        hQ1 (p 0) (by linarith) (by linarith)
      rw [hMkRimAff_eval, hsq]
      refine ⟨hMkCongr (by ring) (by ring), ?_⟩
      exact hRimHelper _ _ _ (Or.inr ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩) hp1
    · refine ⟨mkRimAff 0 (-1) (-8) 5, fun p hlo hhi hp1 => ?_⟩
      dsimp only at hlo hhi ⊢
      have hsq : sqPerimParam 1 (8 * p 0) = (-1, -8 * p 0 + 5) :=
        hQ2 (p 0) (by linarith) (by linarith)
      rw [hMkRimAff_eval, hsq]
      refine ⟨hMkCongr (by ring) (by ring), ?_⟩
      exact hRimHelper _ _ _ (Or.inl ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩) hp1
    · refine ⟨mkRimAff 8 (-7) 0 (-1), fun p hlo hhi hp1 => ?_⟩
      dsimp only at hlo hhi ⊢
      have hsq : sqPerimParam 1 (8 * p 0) = (8 * p 0 - 7, -1) :=
        hQ3 (p 0) (by linarith) (by linarith)
      rw [hMkRimAff_eval, hsq]
      refine ⟨hMkCongr (by ring) (by ring), ?_⟩
      exact hRimHelper _ _ _ (Or.inr ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩) hp1

  
  
  
  have hPreimEast : ∀ s : ℝ, (sqPerimParam 1 s).1 = 1 →
      ∃ m : ℤ, 8 * (m : ℝ) ≤ s ∧ s ≤ 8 * (m : ℝ) + 2 := by
    intro s hs
    let k : ℤ := Int.floor (s / 8)
    let u : ℝ := s - 8 * (k : ℝ)
    have hu0 : 0 ≤ u := by dsimp [u, k]; linarith [Int.floor_le (s / 8)]
    have hu8 : u < 8 := by dsimp [u, k]; linarith [Int.lt_floor_add_one (s / 8)]
    have hsu : s = u + 8 * (k : ℝ) := by dsimp [u]; ring
    rw [hsu, hPerimPeriod8 u k, hPerim08 u hu0 hu8] at hs
    split_ifs at hs with h2 h4 h6
    · exact ⟨k, by dsimp [u] at hu0; linarith, by dsimp [u] at h2; linarith⟩
    · dsimp only at hs
      exact ⟨k, by dsimp [u] at hu0; linarith, by dsimp [u] at hs; linarith⟩
    · dsimp only at hs; norm_num at hs
    · dsimp only at hs; linarith

  have hPreimNorth : ∀ s : ℝ, (sqPerimParam 1 s).2 = 1 →
      ∃ m : ℤ, 8 * (m : ℝ) + 2 ≤ s ∧ s ≤ 8 * (m : ℝ) + 4 := by
    intro s hs
    let k : ℤ := Int.floor (s / 8)
    let u : ℝ := s - 8 * (k : ℝ)
    have hu0 : 0 ≤ u := by dsimp [u, k]; linarith [Int.floor_le (s / 8)]
    have hu8 : u < 8 := by dsimp [u, k]; linarith [Int.lt_floor_add_one (s / 8)]
    have hsu : s = u + 8 * (k : ℝ) := by dsimp [u]; ring
    rw [hsu, hPerimPeriod8 u k, hPerim08 u hu0 hu8] at hs
    split_ifs at hs with h2 h4 h6
    · dsimp only at hs; linarith
    · exact ⟨k, by dsimp [u] at h2; linarith, by dsimp [u] at h4; linarith⟩
    · dsimp only at hs
      exact ⟨k, by dsimp [u] at h2; linarith, by dsimp [u] at hs; linarith⟩
    · dsimp only at hs; norm_num at hs

  have hPreimWest : ∀ s : ℝ, (sqPerimParam 1 s).1 = -1 →
      ∃ m : ℤ, 8 * (m : ℝ) + 4 ≤ s ∧ s ≤ 8 * (m : ℝ) + 6 := by
    intro s hs
    let k : ℤ := Int.floor (s / 8)
    let u : ℝ := s - 8 * (k : ℝ)
    have hu0 : 0 ≤ u := by dsimp [u, k]; linarith [Int.floor_le (s / 8)]
    have hu8 : u < 8 := by dsimp [u, k]; linarith [Int.lt_floor_add_one (s / 8)]
    have hsu : s = u + 8 * (k : ℝ) := by dsimp [u]; ring
    rw [hsu, hPerimPeriod8 u k, hPerim08 u hu0 hu8] at hs
    split_ifs at hs with h2 h4 h6
    · dsimp only at hs; norm_num at hs
    · dsimp only at hs; linarith
    · exact ⟨k, by dsimp [u] at h4; linarith, by dsimp [u] at h6; linarith⟩
    · dsimp only at hs
      exact ⟨k, by dsimp [u] at h4; linarith, by dsimp [u] at hs; linarith⟩

  have hPreimSouth : ∀ s : ℝ, (sqPerimParam 1 s).2 = -1 →
      ∃ m : ℤ, 8 * (m : ℝ) + 6 ≤ s ∧ s ≤ 8 * (m : ℝ) + 8 := by
    intro s hs
    let k : ℤ := Int.floor (s / 8)
    let u : ℝ := s - 8 * (k : ℝ)
    have hu0 : 0 ≤ u := by dsimp [u, k]; linarith [Int.floor_le (s / 8)]
    have hu8 : u < 8 := by dsimp [u, k]; linarith [Int.lt_floor_add_one (s / 8)]
    have hsu : s = u + 8 * (k : ℝ) := by dsimp [u]; ring
    rw [hsu, hPerimPeriod8 u k, hPerim08 u hu0 hu8] at hs
    split_ifs at hs with h2 h4 h6
    · dsimp only at hs
      refine ⟨k - 1, ?_, ?_⟩
      · push_cast; dsimp [u] at hs; linarith
      · push_cast; dsimp [u] at hs; linarith
    · dsimp only at hs; norm_num at hs
    · dsimp only at hs; linarith
    · exact ⟨k, by dsimp [u] at h6; linarith, by dsimp [u] at hu8; linarith⟩

  have hInvEast : ∀ (s : ℝ) (m : ℤ),
      8 * (m : ℝ) ≤ s → s ≤ 8 * (m : ℝ) + 2 →
      s = 8 * (m : ℝ) + 1 + (sqPerimParam 1 s).2 := by
    intro s m hlo hhi
    let θ : ℝ := (s - 8 * (m : ℝ)) / 8
    have hs_eq : s = 8 * θ + 8 * (m : ℝ) := by dsimp [θ]; ring
    have hq := hQ0 θ (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
    rw [hs_eq, hPerimPeriod8 (8 * θ) m, hq]
    dsimp [θ]; ring

  have hInvNorth : ∀ (s : ℝ) (m : ℤ),
      8 * (m : ℝ) + 2 ≤ s → s ≤ 8 * (m : ℝ) + 4 →
      s = 8 * (m : ℝ) + 3 - (sqPerimParam 1 s).1 := by
    intro s m hlo hhi
    let θ : ℝ := (s - 8 * (m : ℝ)) / 8
    have hs_eq : s = 8 * θ + 8 * (m : ℝ) := by dsimp [θ]; ring
    have hq := hQ1 θ (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
    rw [hs_eq, hPerimPeriod8 (8 * θ) m, hq]
    dsimp [θ]; ring

  have hInvWest : ∀ (s : ℝ) (m : ℤ),
      8 * (m : ℝ) + 4 ≤ s → s ≤ 8 * (m : ℝ) + 6 →
      s = 8 * (m : ℝ) + 5 - (sqPerimParam 1 s).2 := by
    intro s m hlo hhi
    let θ : ℝ := (s - 8 * (m : ℝ)) / 8
    have hs_eq : s = 8 * θ + 8 * (m : ℝ) := by dsimp [θ]; ring
    have hq := hQ2 θ (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
    rw [hs_eq, hPerimPeriod8 (8 * θ) m, hq]
    dsimp [θ]; ring

  have hInvSouth : ∀ (s : ℝ) (m : ℤ),
      8 * (m : ℝ) + 6 ≤ s → s ≤ 8 * (m : ℝ) + 8 →
      s = 8 * (m : ℝ) + 7 + (sqPerimParam 1 s).1 := by
    intro s m hlo hhi
    let θ : ℝ := (s - 8 * (m : ℝ)) / 8
    have hs_eq : s = 8 * θ + 8 * (m : ℝ) := by dsimp [θ]; ring
    have hq := hQ3 θ (by dsimp [θ]; linarith) (by dsimp [θ]; linarith)
    rw [hs_eq, hPerimPeriod8 (8 * θ) m, hq]
    dsimp [θ]; ring

  have hGap6Lock : ∀ (P : Set R3) (σ : R3 → ℝ) (a : ℝ),
      Convex ℝ P → P.Nonempty → ContinuousOn σ P →
      (∀ p ∈ P, ∃ m : ℤ, 8 * (m : ℝ) + a ≤ σ p ∧ σ p ≤ 8 * (m : ℝ) + a + 2) →
      ∃ m₀ : ℤ, ∀ p ∈ P, 8 * (m₀ : ℝ) + a ≤ σ p ∧ σ p ≤ 8 * (m₀ : ℝ) + a + 2 := by
    intro P σ a hConv hNe hCont hPre
    obtain ⟨p₀, hp₀⟩ := hNe
    obtain ⟨m₀, hm₀_lo, hm₀_hi⟩ := hPre p₀ hp₀
    refine ⟨m₀, fun p hp => ?_⟩
    let seg : ℝ → R3 := fun t => (1 - t) • p₀ + t • p
    have hSegMaps : Set.MapsTo seg (Set.Icc (0 : ℝ) 1) P := by
      intro t ht
      exact hConv hp₀ hp (by linarith [ht.2]) ht.1 (by ring)
    have hSegCont : Continuous seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let γ : ℝ → ℝ := fun t => σ (seg t)
    have hCont_γ : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
      hCont.comp hSegCont.continuousOn hSegMaps
    have hγ0 : γ 0 = σ p₀ := by dsimp [γ, seg]; simp
    have hγ1 : γ 1 = σ p := by dsimp [γ, seg]; simp
    constructor
    · by_contra hlt_raw
      have hlt : σ p < 8 * (m₀ : ℝ) + a := not_le.mp hlt_raw
      obtain ⟨m₁, hm₁_lo, hm₁_hi⟩ := hPre p hp
      have hm₁_lt_r : ((m₁ : ℤ) : ℝ) < ((m₀ : ℤ) : ℝ) := by linarith
      have hm₁_lt : m₁ < m₀ := Int.cast_lt.mp hm₁_lt_r
      have hm₁_le : m₁ ≤ m₀ - 1 := by omega
      have hm₁_le_r : (m₁ : ℝ) ≤ (m₀ : ℝ) - 1 := by exact_mod_cast hm₁_le
      have hTarget_mem : 8 * (m₀ : ℝ) + a - 1 ∈ Set.Icc (γ 1) (γ 0) := by
        rw [hγ0, hγ1]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨t_s, ht_s, hγ_s⟩ :=
        intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hCont_γ hTarget_mem
      obtain ⟨m_s, hms_lo, hms_hi⟩ := hPre (seg t_s) (hSegMaps ht_s)
      change σ (seg t_s) = 8 * (m₀ : ℝ) + a - 1 at hγ_s
      rw [hγ_s] at hms_lo hms_hi
      have hz1 : ((8 * m_s : ℤ) : ℝ) ≤ ((8 * m₀ - 1 : ℤ) : ℝ) := by push_cast; linarith
      have hz2 : ((8 * m₀ - 3 : ℤ) : ℝ) ≤ ((8 * m_s : ℤ) : ℝ) := by push_cast; linarith
      have hi1 : 8 * m_s ≤ 8 * m₀ - 1 := Int.cast_le.mp hz1
      have hi2 : 8 * m₀ - 3 ≤ 8 * m_s := Int.cast_le.mp hz2
      omega
    · by_contra hgt_raw
      have hgt : 8 * (m₀ : ℝ) + a + 2 < σ p := not_le.mp hgt_raw
      obtain ⟨m₁, hm₁_lo, hm₁_hi⟩ := hPre p hp
      have hm₀_lt_r : ((m₀ : ℤ) : ℝ) < ((m₁ : ℤ) : ℝ) := by linarith
      have hm₀_lt : m₀ < m₁ := Int.cast_lt.mp hm₀_lt_r
      have hm₀_le : m₀ + 1 ≤ m₁ := by omega
      have hm₀_le_r : (m₀ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hm₀_le
      have hTarget_mem : 8 * (m₀ : ℝ) + a + 3 ∈ Set.Icc (γ 0) (γ 1) := by
        rw [hγ0, hγ1]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨t_s, ht_s, hγ_s⟩ :=
        intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hCont_γ hTarget_mem
      obtain ⟨m_s, hms_lo, hms_hi⟩ := hPre (seg t_s) (hSegMaps ht_s)
      change σ (seg t_s) = 8 * (m₀ : ℝ) + a + 3 at hγ_s
      rw [hγ_s] at hms_lo hms_hi
      have hz1 : ((8 * m_s : ℤ) : ℝ) ≤ ((8 * m₀ + 3 : ℤ) : ℝ) := by push_cast; linarith
      have hz2 : ((8 * m₀ + 1 : ℤ) : ℝ) ≤ ((8 * m_s : ℤ) : ℝ) := by push_cast; linarith
      have hi1 : 8 * m_s ≤ 8 * m₀ + 3 := Int.cast_le.mp hz1
      have hi2 : 8 * m₀ + 1 ≤ 8 * m_s := Int.cast_le.mp hz2
      omega

  have convex_sq_perim_face_and_gap6_lift :
      ∀ (P : Set R3) (M : R3 →ᵃ[ℝ] R3) (θ_lift : R3 → ℝ),
        Convex ℝ P → P.Nonempty → ContinuousOn θ_lift P →
        (∀ p ∈ P, max (|(M p) 0|) (|(M p) 1|) = 1) →
        (∀ p ∈ P, sqPerimParam 1 (8 * θ_lift p) = ((M p) 0, (M p) 1)) →
        ∃ A_out : R3 →ᵃ[ℝ] R3,
          ∀ p ∈ P, BraidClosure.mkR3 (θ_lift p) ((M p) 2) (p 2) = A_out p := by
    intro P M θ_lift hConv hNe hCont_θ hMax hSqEq
    have hFaceDichotomy :
        (∀ p ∈ P, (M p) 0 = 1) ∨
        (∀ p ∈ P, (M p) 1 = 1) ∨
        (∀ p ∈ P, (M p) 0 = -1) ∨
        (∀ p ∈ P, (M p) 1 = -1) := by
      by_contra hNot
      push Not at hNot
      rcases hNot with ⟨⟨p₁, hp₁, hne₁⟩, ⟨p₂, hp₂, hne₂⟩, ⟨p₃, hp₃, hne₃⟩, ⟨p₄, hp₄, hne₄⟩⟩
      have hBnd : ∀ p ∈ P, -1 ≤ (M p) 0 ∧ (M p) 0 ≤ 1 ∧ -1 ≤ (M p) 1 ∧ (M p) 1 ≤ 1 := by
        intro p hp
        have hm := hMax p hp
        have h0 : |(M p) 0| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hm)
        have h1 : |(M p) 1| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hm)
        exact ⟨(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp h1).1, (abs_le.mp h1).2⟩
      have hlt₁ : (M p₁) 0 < 1 := lt_of_le_of_ne (hBnd p₁ hp₁).2.1 hne₁
      have hlt₂ : (M p₂) 1 < 1 := lt_of_le_of_ne (hBnd p₂ hp₂).2.2.2 hne₂
      have hgt₃ : -1 < (M p₃) 0 := lt_of_le_of_ne (hBnd p₃ hp₃).1 (Ne.symm hne₃)
      have hgt₄ : -1 < (M p₄) 1 := lt_of_le_of_ne (hBnd p₄ hp₄).2.2.1 (Ne.symm hne₄)
      let q₁ : R3 := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₃
      let q₂ : R3 := (1 / 2 : ℝ) • p₂ + (1 / 2 : ℝ) • p₄
      let m_pt : R3 := (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂
      have hq₁ : q₁ ∈ P := hConv hp₁ hp₃ (by norm_num) (by norm_num) (by norm_num)
      have hq₂ : q₂ ∈ P := hConv hp₂ hp₄ (by norm_num) (by norm_num) (by norm_num)
      have hm_pt : m_pt ∈ P := hConv hq₁ hq₂ (by norm_num) (by norm_num) (by norm_num)
      have hAffMid : ∀ u v : R3,
          M ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • M u + (1 / 2 : ℝ) • M v := by
        intro u v
        have hMx : ∀ x : R3, M x = M.linear x + M 0 := fun x => by
          simpa [vadd_eq_add, add_comm] using M.map_vadd 0 x
        calc M ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)
            = M.linear ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) + M 0 := hMx _
          _ = (1 / 2 : ℝ) • M.linear u + (1 / 2 : ℝ) • M.linear v +
                ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • M 0 := by
              rw [map_add, map_smul, map_smul]
              norm_num
          _ = (1 / 2 : ℝ) • (M.linear u + M 0) + (1 / 2 : ℝ) • (M.linear v + M 0) := by
              rw [add_smul, smul_add, smul_add]
              abel
          _ = (1 / 2 : ℝ) • M u + (1 / 2 : ℝ) • M v := by rw [← hMx u, ← hMx v]
      have hMm : M m_pt =
          (1 / 2 : ℝ) • ((1 / 2 : ℝ) • M p₁ + (1 / 2 : ℝ) • M p₃) +
          (1 / 2 : ℝ) • ((1 / 2 : ℝ) • M p₂ + (1 / 2 : ℝ) • M p₄) := by
        dsimp only [m_pt, q₁, q₂]
        rw [hAffMid, hAffMid, hAffMid]
      have hMm0 : (M m_pt) 0 =
          (1 / 2) * ((1 / 2) * (M p₁) 0 + (1 / 2) * (M p₃) 0) +
          (1 / 2) * ((1 / 2) * (M p₂) 0 + (1 / 2) * (M p₄) 0) :=
        congrArg (fun x : R3 => x 0) hMm
      have hMm1 : (M m_pt) 1 =
          (1 / 2) * ((1 / 2) * (M p₁) 1 + (1 / 2) * (M p₃) 1) +
          (1 / 2) * ((1 / 2) * (M p₂) 1 + (1 / 2) * (M p₄) 1) :=
        congrArg (fun x : R3 => x 1) hMm
      have hb₁ := hBnd p₁ hp₁
      have hb₂ := hBnd p₂ hp₂
      have hb₃ := hBnd p₃ hp₃
      have hb₄ := hBnd p₄ hp₄
      have habs0 : |(M m_pt) 0| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have habs1 : |(M m_pt) 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hmax_lt : max (|(M m_pt) 0|) (|(M m_pt) 1|) < 1 := max_lt habs0 habs1
      linarith [hMax m_pt hm_pt]
    have hCont_σ : ContinuousOn (fun p : R3 => 8 * θ_lift p) P :=
      continuous_const.continuousOn.mul hCont_θ
    have hLinForm : ∃ (c₀ s₀ : ℝ) (i₀ : Fin 3),
        ∀ p ∈ P, θ_lift p = c₀ + s₀ * (M p) i₀ := by
      rcases hFaceDichotomy with hE | hN | hW | hS
      · obtain ⟨m₀, hm₀⟩ := hGap6Lock P (fun p => 8 * θ_lift p) 0 hConv hNe hCont_σ (by
          intro p hp
          obtain ⟨m, h1, h2⟩ := hPreimEast (8 * θ_lift p)
            ((congrArg Prod.fst (hSqEq p hp)).trans (hE p hp))
          exact ⟨m, by linarith, by linarith⟩)
        refine ⟨(m₀ : ℝ) + 1 / 8, 1 / 8, 1, fun p hp => ?_⟩
        obtain ⟨h1, h2⟩ := hm₀ p hp
        have hinv := hInvEast (8 * θ_lift p) m₀ (by linarith) (by linarith)
        rw [congrArg Prod.snd (hSqEq p hp)] at hinv
        linarith
      · obtain ⟨m₀, hm₀⟩ := hGap6Lock P (fun p => 8 * θ_lift p) 2 hConv hNe hCont_σ (by
          intro p hp
          obtain ⟨m, h1, h2⟩ := hPreimNorth (8 * θ_lift p)
            ((congrArg Prod.snd (hSqEq p hp)).trans (hN p hp))
          exact ⟨m, h1, by linarith⟩)
        refine ⟨(m₀ : ℝ) + 3 / 8, -(1 / 8), 0, fun p hp => ?_⟩
        obtain ⟨h1, h2⟩ := hm₀ p hp
        have hinv := hInvNorth (8 * θ_lift p) m₀ h1 (by linarith)
        rw [congrArg Prod.fst (hSqEq p hp)] at hinv
        linarith
      · obtain ⟨m₀, hm₀⟩ := hGap6Lock P (fun p => 8 * θ_lift p) 4 hConv hNe hCont_σ (by
          intro p hp
          obtain ⟨m, h1, h2⟩ := hPreimWest (8 * θ_lift p)
            ((congrArg Prod.fst (hSqEq p hp)).trans (hW p hp))
          exact ⟨m, h1, by linarith⟩)
        refine ⟨(m₀ : ℝ) + 5 / 8, -(1 / 8), 1, fun p hp => ?_⟩
        obtain ⟨h1, h2⟩ := hm₀ p hp
        have hinv := hInvWest (8 * θ_lift p) m₀ h1 (by linarith)
        rw [congrArg Prod.snd (hSqEq p hp)] at hinv
        linarith
      · obtain ⟨m₀, hm₀⟩ := hGap6Lock P (fun p => 8 * θ_lift p) 6 hConv hNe hCont_σ (by
          intro p hp
          obtain ⟨m, h1, h2⟩ := hPreimSouth (8 * θ_lift p)
            ((congrArg Prod.snd (hSqEq p hp)).trans (hS p hp))
          exact ⟨m, h1, by linarith⟩)
        refine ⟨(m₀ : ℝ) + 7 / 8, 1 / 8, 0, fun p hp => ?_⟩
        obtain ⟨h1, h2⟩ := hm₀ p hp
        have hinv := hInvSouth (8 * θ_lift p) m₀ h1 (by linarith)
        rw [congrArg Prod.fst (hSqEq p hp)] at hinv
        linarith
    obtain ⟨c₀, s₀, i₀, hθ_eq⟩ := hLinForm
    let linP₁ : R3 →ₗ[ℝ] R3 :=
      { toFun := fun y => BraidClosure.mkR3 (s₀ * y i₀) (y 2) 0
        map_add' := fun x y => by
          apply hR3_ext
          · change s₀ * (x i₀ + y i₀) = s₀ * x i₀ + s₀ * y i₀; ring
          · rfl
          · change (0 : ℝ) = 0 + 0; ring
        map_smul' := fun r x => by
          apply hR3_ext
          · change s₀ * (r * x i₀) = r * (s₀ * x i₀); ring
          · rfl
          · change (0 : ℝ) = r * 0; ring }
    let linP₂ : R3 →ₗ[ℝ] R3 :=
      { toFun := fun p => BraidClosure.mkR3 0 0 (p 2)
        map_add' := fun x y => by
          apply hR3_ext
          · change (0 : ℝ) = 0 + 0; ring
          · change (0 : ℝ) = 0 + 0; ring
          · rfl
        map_smul' := fun r x => by
          apply hR3_ext
          · change (0 : ℝ) = r * 0; ring
          · change (0 : ℝ) = r * 0; ring
          · rfl }
    let A_out : R3 →ᵃ[ℝ] R3 :=
      (linP₁.toAffineMap).comp M + linP₂.toAffineMap +
        AffineMap.const ℝ R3 (BraidClosure.mkR3 c₀ 0 0)
    refine ⟨A_out, fun p hp => ?_⟩
    apply hR3_ext
    · change θ_lift p = s₀ * (M p) i₀ + 0 + c₀
      linarith [hθ_eq p hp]
    · change (M p) 2 = (M p) 2 + 0 + 0; ring
    · change p 2 = 0 + p 2 + 0; ring

  
  
  
  obtain ⟨_, cells_α, hPart_α, hAff_α⟩ := hPA_α
  choose L_j hLj using sq_perim_quarter_affine_charts

  let quarterPlanes : List (R3 × ℝ) :=
    [(-3 : ℝ), -2, -1, 0, 1, 2, 3].map (fun r => (BraidClosure.mkR3 1 0 0, r / 4))
  let pullbackPlanes : List (R3 × ℝ) :=
    (List.finRange 8).flatMap (fun j =>
      cells_α.flatMap (fun H =>
        H.map (fun nc =>
          (LinearMap.adjoint (L_j j).linear nc.1, nc.2 - inner ℝ nc.1 (L_j j 0)))))

  obtain ⟨cells, hPart, hSub_raw, hSign⟩ :=
    polycell_bisect_by_planes W_wide [H_wide] (quarterPlanes ++ pullbackPlanes) hPart_wide

  have hSub_wide : ∀ Q ∈ cells, polyCellSet Q ⊆ W_wide := by
    intro Q hQ p hp
    obtain ⟨H, hH, hSub⟩ := hSub_raw Q hQ
    rcases List.mem_singleton.mp hH with rfl
    rw [← hCellEq_wide]
    exact hSub hp

  have hCont_θ : Continuous (fun p : R3 => (g_tilde (p 0, p 1)).1) :=
    continuous_fst.comp (hCont_g.comp ((hCont_coord 0).prodMk (hCont_coord 1)))

  refine ⟨hCont_lift, cells, hPart, ?_⟩
  intro Q hQ
  let P : Set R3 := polyCellSet Q
  obtain ⟨x_int, hx_int⟩ := hPart.1 Q hQ
  have hx_mem : x_int ∈ P := interior_subset hx_int
  have hConv_P : Convex ℝ P := hConvCell Q
  have hNe_P : P.Nonempty := ⟨x_int, hx_mem⟩

  have hQSign : ∀ r ∈ ([(-3 : ℝ), -2, -1, 0, 1, 2, 3] : List ℝ),
      (∀ p ∈ P, p 0 ≤ r / 4) ∨ (∀ p ∈ P, r / 4 ≤ p 0) := by
    intro r hr
    have hpl : (BraidClosure.mkR3 1 0 0, r / 4) ∈ quarterPlanes ++ pullbackPlanes :=
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩))
    rcases hSign Q hQ _ hpl with hle | hge
    · exact Or.inl fun p hp => (hi_e0 p) ▸ hle p hp
    · exact Or.inr fun p hp => (hi_e0 p) ▸ hge p hp

  have hQuarterSelect : ∃ j : Fin 8, ∀ p ∈ P,
      ((j.val : ℝ) - 4) / 4 ≤ p 0 ∧ p 0 ≤ ((j.val : ℝ) - 3) / 4 := by
    have hP0 : ∀ p ∈ P, -1 ≤ p 0 ∧ p 0 ≤ 1 :=
      fun p hp => ⟨(hSub_wide Q hQ hp).1, (hSub_wide Q hQ hp).2.1⟩
    rcases hQSign (-3) (by simp) with h_m3 | h_m3
    · exact ⟨⟨0, by decide⟩, fun p hp => ⟨by dsimp; linarith [(hP0 p hp).1], by dsimp; linarith [h_m3 p hp]⟩⟩
    · rcases hQSign (-2) (by simp) with h_m2 | h_m2
      · exact ⟨⟨1, by decide⟩, fun p hp => ⟨by dsimp; linarith [h_m3 p hp], by dsimp; linarith [h_m2 p hp]⟩⟩
      · rcases hQSign (-1) (by simp) with h_m1 | h_m1
        · exact ⟨⟨2, by decide⟩, fun p hp => ⟨by dsimp; linarith [h_m2 p hp], by dsimp; linarith [h_m1 p hp]⟩⟩
        · rcases hQSign 0 (by simp) with h_0 | h_0
          · exact ⟨⟨3, by decide⟩, fun p hp => ⟨by dsimp; linarith [h_m1 p hp], by dsimp; linarith [h_0 p hp]⟩⟩
          · rcases hQSign 1 (by simp) with h_1 | h_1
            · exact ⟨⟨4, by decide⟩, fun p hp => ⟨by dsimp; linarith [h_0 p hp], by dsimp; linarith [h_1 p hp]⟩⟩
            · rcases hQSign 2 (by simp) with h_2 | h_2
              · exact ⟨⟨5, by decide⟩, fun p hp => ⟨by dsimp; linarith [h_1 p hp], by dsimp; linarith [h_2 p hp]⟩⟩
              · rcases hQSign 3 (by simp) with h_3 | h_3
                · exact ⟨⟨6, by decide⟩, fun p hp => ⟨by dsimp; linarith [h_2 p hp], by dsimp; linarith [h_3 p hp]⟩⟩
                · exact ⟨⟨7, by decide⟩, fun p hp => ⟨by dsimp; linarith [h_3 p hp], by dsimp; linarith [(hP0 p hp).2]⟩⟩

  obtain ⟨j, hj⟩ := hQuarterSelect
  have hL_props : ∀ p ∈ P,
      let p_in := sqPerimParam 1 (8 * p 0)
      L_j j p = BraidClosure.mkR3 p_in.1 p_in.2 (p 1) ∧ L_j j p ∈ cubeRim := by
    intro p hp
    exact hLj j p (hj p hp).1 (hj p hp).2 (hSub_wide Q hQ hp).2.2.1

  have hRim_sub_shell : cubeRim ⊆ cubeRimShell η_rim :=
    fun x hx => ⟨hx.1, by linarith [hx.2, hη.1]⟩

  have hx_shell : L_j j x_int ∈ {x : R3 | ∃ H ∈ cells_α, x ∈ polyCellSet H} := by
    rw [← hPart_α.2.2]
    exact hRim_sub_shell (hL_props x_int hx_mem).2
  obtain ⟨H₀, hH₀, hx_H₀⟩ := hx_shell

  have hL_in_H₀ : ∀ p ∈ P, L_j j p ∈ polyCellSet H₀ := by
    intro p hp nc hnc
    let w : R3 := LinearMap.adjoint (L_j j).linear nc.1
    let d : ℝ := nc.2 - inner ℝ nc.1 (L_j j 0)
    have hmem_pb : (w, d) ∈ quarterPlanes ++ pullbackPlanes := by
      refine List.mem_append.mpr (Or.inr ?_)
      refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
      refine List.mem_flatMap.mpr ⟨H₀, hH₀, ?_⟩
      exact List.mem_map.mpr ⟨nc, hnc, rfl⟩
    have hx_le : inner ℝ w x_int ≤ d :=
      (hAffPullback (L_j j) nc.1 x_int nc.2).mp (hx_H₀ nc hnc)
    rw [hAffPullback (L_j j) nc.1 p nc.2]
    change inner ℝ w p ≤ d
    rcases hSign Q hQ (w, d) hmem_pb with hAllLe | hAllGe
    · exact hAllLe p hp
    · by_cases hw0 : w = 0
      · rw [hw0, inner_zero_left] at hx_le ⊢
        exact hx_le
      · exfalso
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x_int hx_int
        let t : ℝ := ε / (2 * ‖w‖)
        have ht_pos : 0 < t := div_pos hε (by linarith)
        let y : R3 := x_int - t • w
        have hy_ball : y ∈ Metric.ball x_int ε := by
          rw [Metric.mem_ball, dist_eq_norm, show y - x_int = -(t • w) by dsimp [y]; abel,
            norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have htw : t * ‖w‖ = ε / 2 := by
            dsimp [t]
            field_simp [ne_of_gt hw_pos]
          linarith
        have hy_ge : d ≤ inner ℝ w y := hAllGe y (interior_subset (hBall hy_ball))
        dsimp only [y] at hy_ge
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hy_ge
        have hpos_step : 0 < t * ‖w‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hw_pos)
        linarith

  obtain ⟨A_H₀, hA_H₀⟩ := hAff_α H₀ hH₀
  let M : R3 →ᵃ[ℝ] R3 := A_H₀.comp (L_j j)
  let θ_lift : R3 → ℝ := fun p => (g_tilde (p 0, p 1)).1

  have hM_eq_α : ∀ p ∈ P, M p = α_rim (L_j j p) :=
    fun p hp => (hA_H₀ (hL_in_H₀ p hp)).symm

  have hM_max : ∀ p ∈ P, max (|(M p) 0|) (|(M p) 1|) = 1 := by
    intro p hp
    rw [hM_eq_α p hp]
    exact (hMaps_α (hL_props p hp).2).1

  have hM_lift : ∀ p ∈ P,
      let q_out := sqPerimParam 1 (8 * θ_lift p)
      M p = BraidClosure.mkR3 q_out.1 q_out.2 (g_tilde (p 0, p 1)).2 := by
    intro p hp
    dsimp only [θ_lift]
    rw [hM_eq_α p hp, (hL_props p hp).1]
    exact hLift_g (p 0) (p 1) (hSub_wide Q hQ hp).2.2.1

  have hM_sq : ∀ p ∈ P, sqPerimParam 1 (8 * θ_lift p) = ((M p) 0, (M p) 1) := by
    intro p hp
    have hEq := hM_lift p hp
    dsimp only at hEq
    ext
    · exact (congrArg (fun v : R3 => v 0) hEq).symm
    · exact (congrArg (fun v : R3 => v 1) hEq).symm

  obtain ⟨A_out, hA_out⟩ :=
    convex_sq_perim_face_and_gap6_lift P M θ_lift hConv_P hNe_P hCont_θ.continuousOn hM_max hM_sq

  refine ⟨A_out, fun p hp => ?_⟩
  have hEq2 : (g_tilde (p 0, p 1)).2 = (M p) 2 :=
    (congrArg (fun v : R3 => v 2) (hM_lift p hp)).symm
  dsimp only [liftStrip2D]
  rw [hEq2]
  exact hA_out p hp


theorem omega2d_pa_loop_polygon_and_winding : ∀ (F : ℝ × ℝ → ℝ × ℝ) (k : ℤ) (z₁ z₂ : ℝ),
      |z₁| ≤ 1 →
      |z₂| ≤ 1 →
      IsPiecewiseAffineMapOn
        {p : R3 | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
        (liftStrip2D F) →
      (∀ θ z : ℝ, F (θ + 1, z) = ((F (θ, z)).1 + (k : ℝ), (F (θ, z)).2)) →
      (∀ θ z : ℝ, |z| ≤ 1 → |(F (θ, z)).2| < 1 / 16) →
      Set.InjOn (fun q : ℝ × ℝ => (sqPerimParam 1 (8 * (F q).1), (F q).2))
        (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) →
      ContinuousOn omega2D {qz : ℝ × ℝ | |qz.2| < 1 / 16} ∧
      (∀ q₁ q₂ : ℝ × ℝ,
        |q₁.2| < 1 / 16 → |q₂.2| < 1 / 16 →
        omega2D q₁ = omega2D q₂ →
        q₁.2 = q₂.2 ∧ ∃ m : ℤ, q₁.1 = q₂.1 + (m : ℝ)) ∧
      ∃ ts : List ℝ,
        3 ≤ ts.length ∧
        (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
        (∀ i : ℕ, ∀ hi : i + 1 < ts.length,
          ts[i]'(Nat.lt_of_succ_lt hi) < ts[i + 1]'hi) ∧
        (∀ t ∈ ts, t < 1) ∧
        let P₁ : List (ℝ × ℝ) := ts.map (fun t => omega2D (F (t, z₁)))
        let P₂ : List (ℝ × ℝ) := ts.map (fun t => omega2D (F (t, z₂)))
        IsSimplePoly2D P₁ ∧
        IsSimplePoly2D P₂ ∧
        polyEdgeSet2D P₁ = Set.range (fun θ : ℝ => omega2D (F (θ, z₁))) ∧
        polyEdgeSet2D P₂ = Set.range (fun θ : ℝ => omega2D (F (θ, z₂))) ∧
        (0, 0) ∉ polyEdgeSet2D P₁ ∧
        (0, 0) ∉ polyEdgeSet2D P₂ ∧
        (∀ i : Fin ts.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let t₀ := ts[i.val]'i.isLt
          let t₁ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
          let a₁ := omega2D (F (t₀, z₁))
          let b₁ := omega2D (F (t₁, z₁))
          let a₂ := omega2D (F (t₀, z₂))
          let b₂ := omega2D (F (t₁, z₂))
          omega2D (F ((1 - α) * t₀ + α * t₁, z₁)) = (1 - α) • a₁ + α • b₁ ∧
          omega2D (F ((1 - α) * t₀ + α * t₁, z₂)) = (1 - α) • a₂ + α • b₂) ∧
        wRay P₁ (0, 0) = k ∧
        wRay P₂ (0, 0) = k :=
by
  
  
  
  have hFractBounds : ∀ x : ℝ, 0 ≤ x - (Int.floor x : ℝ) ∧ x - (Int.floor x : ℝ) < 1 := by
    intro x
    exact ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
  have hTrapCases : ∀ (u ρ : ℝ), 1 < ρ →
      (u ≤ -(ρ - 1) →
        trapCoord u (ρ / 2) = u / 2 - (ρ / 2 - 1 / 2) ∧
        2 * trapCoord u (ρ / 2) = u - (ρ - 1)) ∧
      (-(ρ - 1) ≤ u → u ≤ ρ - 1 →
        trapCoord u (ρ / 2) = u ∧
        2 * trapCoord u (ρ / 2) = 2 * u) ∧
      (ρ - 1 ≤ u →
        trapCoord u (ρ / 2) = u / 2 + (ρ / 2 - 1 / 2) ∧
        2 * trapCoord u (ρ / 2) = u + (ρ - 1)) := by
    intro u ρ hρ1
    refine ⟨?_, ?_, ?_⟩
    · intro hu
      have htc : trapCoord u (ρ / 2) = u / 2 - (ρ / 2 - 1 / 2) := by
        unfold trapCoord; dsimp only
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      exact ⟨htc, by rw [htc]; ring⟩
    · intro hlo hhi
      have htc : trapCoord u (ρ / 2) = u := by
        unfold trapCoord; dsimp only
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨htc, by rw [htc]⟩
    · intro hu
      have htc : trapCoord u (ρ / 2) = u / 2 + (ρ / 2 - 1 / 2) := by
        unfold trapCoord; dsimp only
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      exact ⟨htc, by rw [htc]; ring⟩
  have hTrapEnd : ∀ ρ : ℝ, 1 < ρ → ρ < 2 →
      2 * trapCoord 1 (ρ / 2) = ρ ∧ 2 * trapCoord (-1) (ρ / 2) = -ρ := by
    intro ρ hρ1 hρ2
    refine ⟨?_, ?_⟩
    · rw [((hTrapCases 1 ρ hρ1).2.2 (by linarith)).2]; ring
    · rw [((hTrapCases (-1) ρ hρ1).1 (by linarith)).2]; ring
  have hTrapBounds : ∀ (u ρ : ℝ), 1 < ρ → ρ < 2 → -1 ≤ u → u ≤ 1 →
      -ρ ≤ 2 * trapCoord u (ρ / 2) ∧
      2 * trapCoord u (ρ / 2) ≤ ρ ∧
      (u < 1 → 2 * trapCoord u (ρ / 2) < ρ) ∧
      (-1 < u → -ρ < 2 * trapCoord u (ρ / 2)) := by
    intro u ρ hρ1 hρ2 hu_lo hu_hi
    rcases le_total u (-(ρ - 1)) with hA | hA
    · rw [((hTrapCases u ρ hρ1).1 hA).2]
      exact ⟨by linarith, by linarith, fun _ => by linarith, fun h => by linarith⟩
    · rcases le_total u (ρ - 1) with hB | hC
      · rw [((hTrapCases u ρ hρ1).2.1 hA hB).2]
        exact ⟨by linarith, by linarith, fun _ => by linarith, fun _ => by linarith⟩
      · rw [((hTrapCases u ρ hρ1).2.2 hC).2]
        exact ⟨by linarith, by linarith, fun h => by linarith, fun _ => by linarith⟩
  have hTrapInv : ∀ (u ρ : ℝ), 1 < ρ →
      trapCoordInv (trapCoord u (ρ / 2)) (ρ / 2) = u := by
    intro u ρ hρ1
    unfold trapCoordInv; dsimp only
    rcases le_total u (-(ρ - 1)) with hA | hA
    · rw [((hTrapCases u ρ hρ1).1 hA).1, max_eq_left (by linarith), min_eq_left (by linarith)]
      ring
    · rcases le_total u (ρ - 1) with hB | hC
      · rw [((hTrapCases u ρ hρ1).2.1 hA hB).1, max_eq_left (by linarith), min_eq_right (by linarith)]
      · rw [((hTrapCases u ρ hρ1).2.2 hC).1, max_eq_right (by linarith), min_eq_right (by linarith)]
        ring
  have hRhoBounds : ∀ z : ℝ, |z| < 1 / 16 →
      4 / 3 < 3 / 2 + (8 / 3) * z ∧ 3 / 2 + (8 / 3) * z < 5 / 3 := by
    intro z hz
    rcases abs_lt.mp hz with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have hPer : ∀ (qz : ℝ × ℝ) (m : ℤ),
      omega2D (qz.1 + (m : ℝ), qz.2) = omega2D qz ∧
      sqPerimParam 1 (8 * (qz.1 + (m : ℝ))) = sqPerimParam 1 (8 * qz.1) := by
    intro qz m
    refine ⟨?_, ?_⟩
    · have ht_eq : (qz.1 + (m : ℝ)) - (Int.floor (qz.1 + (m : ℝ)) : ℝ) =
          qz.1 - (Int.floor qz.1 : ℝ) := by
        rw [Int.floor_add_intCast]; push_cast; ring
      unfold omega2D; dsimp only; rw [ht_eq]
    · have hdiv : (8 * (qz.1 + (m : ℝ))) / (8 * 1) = (8 * qz.1) / (8 * 1) + (m : ℝ) := by ring
      have hu_eq : 8 * (qz.1 + (m : ℝ)) - (8 * 1) * (Int.floor ((8 * (qz.1 + (m : ℝ))) / (8 * 1)) : ℝ) =
          8 * qz.1 - (8 * 1) * (Int.floor ((8 * qz.1) / (8 * 1)) : ℝ) := by
        rw [hdiv, Int.floor_add_intCast]; push_cast; ring
      unfold sqPerimParam; dsimp only; rw [hu_eq]
  have hNorm : ∀ qz : ℝ × ℝ, |qz.2| < 1 / 16 →
      max (|(omega2D qz).1|) (|(omega2D qz).2|) = 3 / 2 + (8 / 3) * qz.2 := by
    intro qz hqz
    obtain ⟨hρ_lo, hρ_hi⟩ := hRhoBounds qz.2 hqz
    let ρ : ℝ := 3 / 2 + (8 / 3) * qz.2
    have hρ1 : 1 < ρ := by dsimp [ρ]; linarith
    have hρ2 : ρ < 2 := by dsimp [ρ]; linarith
    have hρ_pos : 0 ≤ ρ := by linarith
    let t : ℝ := qz.1 - (Int.floor qz.1 : ℝ)
    obtain ⟨ht0, ht1⟩ := hFractBounds qz.1
    change 0 ≤ t at ht0
    change t < 1 at ht1
    unfold omega2D
    change max (|(if t < 1 / 4 then (ρ, 2 * trapCoord (-1 + 8 * t) (ρ / 2))
      else if t < 1 / 2 then (2 * trapCoord (3 - 8 * t) (ρ / 2), ρ)
      else if t < 3 / 4 then (-ρ, 2 * trapCoord (5 - 8 * t) (ρ / 2))
      else (2 * trapCoord (-7 + 8 * t) (ρ / 2), -ρ)).1|)
      (|(if t < 1 / 4 then (ρ, 2 * trapCoord (-1 + 8 * t) (ρ / 2))
      else if t < 1 / 2 then (2 * trapCoord (3 - 8 * t) (ρ / 2), ρ)
      else if t < 3 / 4 then (-ρ, 2 * trapCoord (5 - 8 * t) (ρ / 2))
      else (2 * trapCoord (-7 + 8 * t) (ρ / 2), -ρ)).2|) = ρ
    split_ifs with h1 h2 h3 <;> dsimp only <;> simp only [abs_neg, abs_of_nonneg hρ_pos]
    · obtain ⟨hb1, hb2, _, _⟩ := hTrapBounds (-1 + 8 * t) ρ hρ1 hρ2 (by linarith) (by linarith)
      exact max_eq_left (abs_le.mpr ⟨hb1, hb2⟩)
    · obtain ⟨hb1, hb2, _, _⟩ := hTrapBounds (3 - 8 * t) ρ hρ1 hρ2 (by linarith) (by linarith)
      exact max_eq_right (abs_le.mpr ⟨hb1, hb2⟩)
    · obtain ⟨hb1, hb2, _, _⟩ := hTrapBounds (5 - 8 * t) ρ hρ1 hρ2 (by linarith) (by linarith)
      exact max_eq_left (abs_le.mpr ⟨hb1, hb2⟩)
    · obtain ⟨hb1, hb2, _, _⟩ := hTrapBounds (-7 + 8 * t) ρ hρ1 hρ2 (by linarith) (by linarith)
      exact max_eq_right (abs_le.mpr ⟨hb1, hb2⟩)
  have hFloor0 : ∀ x : ℝ, 0 ≤ x → x < 1 → Int.floor x = 0 := by
    intro x hx0 hx1
    rw [Int.floor_eq_iff]
    exact ⟨by norm_num; exact hx0, by norm_num; exact hx1⟩
  have hQtr : ∀ (m : ℤ) (qz : ℝ × ℝ),
      |qz.2| < 1 / 16 → (m : ℝ) / 4 ≤ qz.1 → qz.1 ≤ ((m : ℝ) + 1) / 4 →
      let ρ : ℝ := 3 / 2 + (8 / 3) * qz.2
      let q : ℤ := m / 4
      let r : ℤ := m % 4
      let τ : ℝ := qz.1 - (q : ℝ)
      omega2D qz =
        if r = 0 then (ρ, 2 * trapCoord (-1 + 8 * τ) (ρ / 2))
        else if r = 1 then (2 * trapCoord (3 - 8 * τ) (ρ / 2), ρ)
        else if r = 2 then (-ρ, 2 * trapCoord (5 - 8 * τ) (ρ / 2))
        else (2 * trapCoord (-7 + 8 * τ) (ρ / 2), -ρ) := by
    intro m qz hqz hm_lo hm_hi
    dsimp only
    obtain ⟨hρ_lo, hρ_hi⟩ := hRhoBounds qz.2 hqz
    let ρ : ℝ := 3 / 2 + (8 / 3) * qz.2
    have hρ1 : 1 < ρ := by dsimp [ρ]; linarith
    have hρ2 : ρ < 2 := by dsimp [ρ]; linarith
    obtain ⟨hEnd1, hEndNeg1⟩ := hTrapEnd ρ hρ1 hρ2
    let τ : ℝ := qz.1 - ((m / 4 : ℤ) : ℝ)
    have hm_decomp : 4 * (m / 4) + m % 4 = m := Int.mul_ediv_add_emod m 4
    have hm_real : (m : ℝ) = 4 * ((m / 4 : ℤ) : ℝ) + ((m % 4 : ℤ) : ℝ) := by
      exact_mod_cast hm_decomp.symm
    have hr0 : 0 ≤ m % 4 := Int.emod_nonneg m (by norm_num)
    have hr4 : m % 4 < 4 := Int.emod_lt_of_pos m (by norm_num)
    have hqz_eq : qz = (τ + ((m / 4 : ℤ) : ℝ), qz.2) := Prod.ext (by dsimp [τ]; ring) rfl
    have hω_shift : omega2D qz = omega2D (τ, qz.2) := by
      rw [hqz_eq]
      exact (hPer (τ, qz.2) (m / 4)).1
    rw [hω_shift]
    have hτ_lo : ((m % 4 : ℤ) : ℝ) / 4 ≤ τ := by dsimp [τ]; linarith
    have hτ_hi : τ ≤ (((m % 4 : ℤ) : ℝ) + 1) / 4 := by dsimp [τ]; linarith
    have hr_cases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hr_cases with hr | hr | hr | hr
    · rw [if_pos hr]
      change omega2D (τ, qz.2) = (ρ, 2 * trapCoord (-1 + 8 * τ) (ρ / 2))
      have h0 : (0 : ℝ) ≤ τ := by rw [hr] at hτ_lo; norm_num at hτ_lo; exact hτ_lo
      have h1 : τ ≤ 1 / 4 := by rw [hr] at hτ_hi; norm_num at hτ_hi; exact hτ_hi
      rcases lt_or_eq_of_le h1 with hlt | heq
      · unfold omega2D; dsimp only
        rw [hFloor0 τ h0 (by linarith), Int.cast_zero, sub_zero, if_pos hlt]
      · rw [heq]
        unfold omega2D; dsimp only
        rw [hFloor0 (1 / 4) (by norm_num) (by norm_num), Int.cast_zero, sub_zero]
        norm_num
        rw [hEnd1]
        exact ⟨rfl, rfl⟩
    · rw [if_neg (by omega), if_pos hr]
      change omega2D (τ, qz.2) = (2 * trapCoord (3 - 8 * τ) (ρ / 2), ρ)
      have h0 : (1 / 4 : ℝ) ≤ τ := by rw [hr] at hτ_lo; norm_num at hτ_lo; exact hτ_lo
      have h1 : τ ≤ 1 / 2 := by rw [hr] at hτ_hi; norm_num at hτ_hi; exact hτ_hi
      rcases lt_or_eq_of_le h1 with hlt | heq
      · unfold omega2D; dsimp only
        rw [hFloor0 τ (by linarith) (by linarith), Int.cast_zero, sub_zero,
          if_neg (by linarith), if_pos hlt]
      · rw [heq]
        unfold omega2D; dsimp only
        rw [hFloor0 (1 / 2) (by norm_num) (by norm_num), Int.cast_zero, sub_zero]
        norm_num
        rw [hEnd1, hEndNeg1]
        exact ⟨by dsimp [ρ]; ring, rfl⟩
    · rw [if_neg (by omega), if_neg (by omega), if_pos hr]
      change omega2D (τ, qz.2) = (-ρ, 2 * trapCoord (5 - 8 * τ) (ρ / 2))
      have h0 : (1 / 2 : ℝ) ≤ τ := by rw [hr] at hτ_lo; norm_num at hτ_lo; exact hτ_lo
      have h1 : τ ≤ 3 / 4 := by rw [hr] at hτ_hi; norm_num at hτ_hi; exact hτ_hi
      rcases lt_or_eq_of_le h1 with hlt | heq
      · unfold omega2D; dsimp only
        rw [hFloor0 τ (by linarith) (by linarith), Int.cast_zero, sub_zero,
          if_neg (by linarith), if_neg (by linarith), if_pos hlt]
      · rw [heq]
        unfold omega2D; dsimp only
        rw [hFloor0 (3 / 4) (by norm_num) (by norm_num), Int.cast_zero, sub_zero]
        norm_num
        rw [hEndNeg1]
        exact ⟨rfl, by dsimp [ρ]; ring⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      change omega2D (τ, qz.2) = (2 * trapCoord (-7 + 8 * τ) (ρ / 2), -ρ)
      have h0 : (3 / 4 : ℝ) ≤ τ := by rw [hr] at hτ_lo; norm_num at hτ_lo; exact hτ_lo
      have h1 : τ ≤ 1 := by rw [hr] at hτ_hi; norm_num at hτ_hi; exact hτ_hi
      rcases lt_or_eq_of_le h1 with hlt | heq
      · unfold omega2D; dsimp only
        rw [hFloor0 τ (by linarith) hlt, Int.cast_zero, sub_zero,
          if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
      · rw [heq]
        unfold omega2D; dsimp only
        norm_num
        rw [hEndNeg1, hEnd1]
        exact ⟨rfl, rfl⟩
  have hCont : ContinuousOn omega2D {qz : ℝ × ℝ | |qz.2| < 1 / 16} := by
    have hContTrap : Continuous (fun p : ℝ × ℝ => trapCoord p.1 p.2) := by
      unfold trapCoord; dsimp only
      exact ((continuous_fst.div_const 2).sub (continuous_snd.sub continuous_const)).max
        (continuous_fst.min ((continuous_fst.div_const 2).add (continuous_snd.sub continuous_const)))
    have hContQtr : ∀ m : ℤ, Continuous (fun qz : ℝ × ℝ =>
        let ρ : ℝ := 3 / 2 + (8 / 3) * qz.2
        let q : ℤ := m / 4
        let r : ℤ := m % 4
        let τ : ℝ := qz.1 - (q : ℝ)
        if r = 0 then (ρ, 2 * trapCoord (-1 + 8 * τ) (ρ / 2))
        else if r = 1 then (2 * trapCoord (3 - 8 * τ) (ρ / 2), ρ)
        else if r = 2 then (-ρ, 2 * trapCoord (5 - 8 * τ) (ρ / 2))
        else (2 * trapCoord (-7 + 8 * τ) (ρ / 2), -ρ)) := by
      intro m
      dsimp only
      have hρ : Continuous (fun qz : ℝ × ℝ => (3 / 2 : ℝ) + (8 / 3) * qz.2) :=
        continuous_const.add (continuous_const.mul continuous_snd)
      have hτ : Continuous (fun qz : ℝ × ℝ => qz.1 - ((m / 4 : ℤ) : ℝ)) :=
        continuous_fst.sub continuous_const
      split_ifs
      · exact hρ.prodMk (continuous_const.mul (hContTrap.comp
          ((continuous_const.add (continuous_const.mul hτ)).prodMk (hρ.div_const 2))))
      · exact (continuous_const.mul (hContTrap.comp
          ((continuous_const.sub (continuous_const.mul hτ)).prodMk (hρ.div_const 2)))).prodMk hρ
      · exact hρ.neg.prodMk (continuous_const.mul (hContTrap.comp
          ((continuous_const.sub (continuous_const.mul hτ)).prodMk (hρ.div_const 2))))
      · exact (continuous_const.mul (hContTrap.comp
          ((continuous_const.add (continuous_const.mul hτ)).prodMk (hρ.div_const 2)))).prodMk hρ.neg
    intro qz₀ hqz₀
    have hqz₀' : |qz₀.2| < 1 / 16 := hqz₀
    let m : ℤ := Int.floor (4 * qz₀.1)
    let c : ℝ := (|qz₀.2| + 1 / 16) / 2
    have hc_gt : |qz₀.2| < c := by dsimp [c]; linarith
    have hc_lt : c < 1 / 16 := by dsimp [c]; linarith
    let B_L : Set (ℝ × ℝ) := Set.Icc (((m - 1 : ℤ) : ℝ) / 4) ((m : ℝ) / 4) ×ˢ Set.Icc (-c) c
    let B_R : Set (ℝ × ℝ) := Set.Icc ((m : ℝ) / 4) (((m + 1 : ℤ) : ℝ) / 4) ×ˢ Set.Icc (-c) c
    have hCl_L : IsClosed B_L := isClosed_Icc.prod isClosed_Icc
    have hCl_R : IsClosed B_R := isClosed_Icc.prod isClosed_Icc
    have hOn_L : ContinuousOn omega2D B_L := by
      refine (hContQtr (m - 1)).continuousOn.congr ?_
      intro p hp
      have hp2 : |p.2| < 1 / 16 := lt_of_le_of_lt (abs_le.mpr hp.2) hc_lt
      have hp_hi : p.1 ≤ (((m - 1 : ℤ) : ℝ) + 1) / 4 := by
        push_cast; linarith [hp.1.2]
      exact hQtr (m - 1) p hp2 hp.1.1 hp_hi
    have hOn_R : ContinuousOn omega2D B_R := by
      refine (hContQtr m).continuousOn.congr ?_
      intro p hp
      have hp2 : |p.2| < 1 / 16 := lt_of_le_of_lt (abs_le.mpr hp.2) hc_lt
      have hp_hi : p.1 ≤ ((m : ℝ) + 1) / 4 := by
        have hcast : (((m + 1 : ℤ) : ℝ) / 4) = ((m : ℝ) + 1) / 4 := by push_cast; ring
        linarith [hp.1.2, hcast]
      exact hQtr m p hp2 hp.1.1 hp_hi
    have hOn_U : ContinuousOn omega2D (B_L ∪ B_R) := hOn_L.union_of_isClosed hOn_R hCl_L hCl_R
    have hNhds : B_L ∪ B_R ∈ nhds qz₀ := by
      have hm_le : (m : ℝ) ≤ 4 * qz₀.1 := Int.floor_le (4 * qz₀.1)
      have hm_lt : 4 * qz₀.1 < (m : ℝ) + 1 := Int.lt_floor_add_one (4 * qz₀.1)
      rcases abs_lt.mp hc_gt with ⟨hz_lo, hz_hi⟩
      have hBox_nhds : Set.Icc (((m - 1 : ℤ) : ℝ) / 4) (((m + 1 : ℤ) : ℝ) / 4) ×ˢ
          Set.Icc (-c) c ∈ nhds qz₀ := by
        refine prod_mem_nhds (Icc_mem_nhds ?_ ?_) (Icc_mem_nhds hz_lo hz_hi)
        · push_cast; linarith
        · push_cast; linarith
      refine Filter.mem_of_superset hBox_nhds ?_
      intro p hp
      rcases le_total p.1 ((m : ℝ) / 4) with hle | hge
      · exact Or.inl ⟨⟨hp.1.1, hle⟩, hp.2⟩
      · exact Or.inr ⟨⟨hge, hp.1.2⟩, hp.2⟩
    exact (hOn_U.continuousAt hNhds).continuousWithinAt
  have hInj : ∀ q₁ q₂ : ℝ × ℝ,
      |q₁.2| < 1 / 16 → |q₂.2| < 1 / 16 → omega2D q₁ = omega2D q₂ →
      q₁.2 = q₂.2 ∧ ∃ m : ℤ, q₁.1 = q₂.1 + (m : ℝ) := by
    intro q₁ q₂ hq₁ hq₂ hEq
    have hN1 := hNorm q₁ hq₁
    have hN2 := hNorm q₂ hq₂
    rw [hEq] at hN1
    have hz_eq : q₁.2 = q₂.2 := by linarith
    refine ⟨hz_eq, ?_⟩
    let ρ : ℝ := 3 / 2 + (8 / 3) * q₂.2
    obtain ⟨hρ_lo, hρ_hi⟩ := hRhoBounds q₂.2 hq₂
    have hρ1 : 1 < ρ := by dsimp [ρ]; linarith
    have hρ2 : ρ < 2 := by dsimp [ρ]; linarith
    let t₁ : ℝ := q₁.1 - (Int.floor q₁.1 : ℝ)
    let t₂ : ℝ := q₂.1 - (Int.floor q₂.1 : ℝ)
    obtain ⟨ht₁0, ht₁1⟩ := hFractBounds q₁.1
    obtain ⟨ht₂0, ht₂1⟩ := hFractBounds q₂.1
    change 0 ≤ t₁ at ht₁0; change t₁ < 1 at ht₁1
    change 0 ≤ t₂ at ht₂0; change t₂ < 1 at ht₂1
    let branchFn : ℝ → ℝ × ℝ := fun t =>
      if t < 1 / 4 then (ρ, 2 * trapCoord (-1 + 8 * t) (ρ / 2))
      else if t < 1 / 2 then (2 * trapCoord (3 - 8 * t) (ρ / 2), ρ)
      else if t < 3 / 4 then (-ρ, 2 * trapCoord (5 - 8 * t) (ρ / 2))
      else (2 * trapCoord (-7 + 8 * t) (ρ / 2), -ρ)
    have hBranchBounds : ∀ t : ℝ, 0 ≤ t → t < 1 →
        (t < 1 / 4 → (branchFn t).1 = ρ ∧ (branchFn t).2 < ρ) ∧
        (¬ (t < 1 / 4) → t < 1 / 2 → -ρ < (branchFn t).1 ∧ (branchFn t).2 = ρ) ∧
        (¬ (t < 1 / 2) → t < 3 / 4 → (branchFn t).1 = -ρ ∧ -ρ < (branchFn t).2) ∧
        (¬ (t < 3 / 4) → (branchFn t).1 < ρ ∧ (branchFn t).2 = -ρ) := by
      intro t ht0 ht1
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h1; dsimp [branchFn]; rw [if_pos h1]
        exact ⟨rfl, (hTrapBounds (-1 + 8 * t) ρ hρ1 hρ2 (by linarith) (by linarith)).2.2.1 (by linarith)⟩
      · intro hn1 h2; dsimp [branchFn]; rw [if_neg hn1, if_pos h2]
        exact ⟨(hTrapBounds (3 - 8 * t) ρ hρ1 hρ2 (by linarith) (by linarith)).2.2.2 (by linarith), rfl⟩
      · intro hn2 h3
        have hn1 : ¬ (t < 1 / 4) := by linarith
        dsimp [branchFn]; rw [if_neg hn1, if_neg hn2, if_pos h3]
        exact ⟨rfl, (hTrapBounds (5 - 8 * t) ρ hρ1 hρ2 (by linarith) (by linarith)).2.2.2 (by linarith)⟩
      · intro hn3
        have hn1 : ¬ (t < 1 / 4) := by linarith
        have hn2 : ¬ (t < 1 / 2) := by linarith
        dsimp [branchFn]; rw [if_neg hn1, if_neg hn2, if_neg hn3]
        exact ⟨(hTrapBounds (-7 + 8 * t) ρ hρ1 hρ2 (by linarith) (by linarith)).2.2.1 (by linarith), rfl⟩
    have hB1 := hBranchBounds t₁ ht₁0 ht₁1
    have hB2 := hBranchBounds t₂ ht₂0 ht₂1
    have hEq' : branchFn t₁ = branchFn t₂ := by
      unfold omega2D at hEq
      rw [hz_eq] at hEq
      exact hEq
    rw [hEq'] at hB1
    have ht_eq : t₁ = t₂ := by
      by_cases c1 : t₁ < 1 / 4 <;> by_cases d1 : t₂ < 1 / 4
      · dsimp [branchFn] at hEq'
        simp only [c1, d1, ↓reduceIte] at hEq'
        have htc : trapCoord (-1 + 8 * t₁) (ρ / 2) = trapCoord (-1 + 8 * t₂) (ρ / 2) := by
          linarith [congrArg Prod.snd hEq']
        have hu := congrArg (fun y => trapCoordInv y (ρ / 2)) htc
        rw [hTrapInv _ ρ hρ1, hTrapInv _ ρ hρ1] at hu
        linarith
      · exfalso
        obtain ⟨hx1, hy1⟩ := hB1.1 c1
        by_cases d2 : t₂ < 1 / 2
        · obtain ⟨_, hy2⟩ := hB2.2.1 d1 d2; linarith
        · by_cases d3 : t₂ < 3 / 4
          · obtain ⟨hx2, _⟩ := hB2.2.2.1 d2 d3; linarith
          · obtain ⟨hx2, _⟩ := hB2.2.2.2 d3; linarith
      · exfalso
        obtain ⟨hx2, hy2⟩ := hB2.1 d1
        by_cases c2 : t₁ < 1 / 2
        · obtain ⟨_, hy1⟩ := hB1.2.1 c1 c2; linarith
        · by_cases c3 : t₁ < 3 / 4
          · obtain ⟨hx1, _⟩ := hB1.2.2.1 c2 c3; linarith
          · obtain ⟨hx1, _⟩ := hB1.2.2.2 c3; linarith
      · by_cases c2 : t₁ < 1 / 2 <;> by_cases d2 : t₂ < 1 / 2
        · dsimp [branchFn] at hEq'
          simp only [c1, c2, d1, d2, ↓reduceIte] at hEq'
          have htc : trapCoord (3 - 8 * t₁) (ρ / 2) = trapCoord (3 - 8 * t₂) (ρ / 2) := by
            linarith [congrArg Prod.fst hEq']
          have hu := congrArg (fun y => trapCoordInv y (ρ / 2)) htc
          rw [hTrapInv _ ρ hρ1, hTrapInv _ ρ hρ1] at hu
          linarith
        · exfalso
          obtain ⟨hx1, hy1⟩ := hB1.2.1 c1 c2
          by_cases d3 : t₂ < 3 / 4
          · obtain ⟨hx2, _⟩ := hB2.2.2.1 d2 d3; linarith
          · obtain ⟨_, hy2⟩ := hB2.2.2.2 d3; linarith
        · exfalso
          obtain ⟨hx2, hy2⟩ := hB2.2.1 d1 d2
          by_cases c3 : t₁ < 3 / 4
          · obtain ⟨hx1, _⟩ := hB1.2.2.1 c2 c3; linarith
          · obtain ⟨_, hy1⟩ := hB1.2.2.2 c3; linarith
        · by_cases c3 : t₁ < 3 / 4 <;> by_cases d3 : t₂ < 3 / 4
          · dsimp [branchFn] at hEq'
            simp only [c1, c2, c3, d1, d2, d3, ↓reduceIte] at hEq'
            have htc : trapCoord (5 - 8 * t₁) (ρ / 2) = trapCoord (5 - 8 * t₂) (ρ / 2) := by
              linarith [congrArg Prod.snd hEq']
            have hu := congrArg (fun y => trapCoordInv y (ρ / 2)) htc
            rw [hTrapInv _ ρ hρ1, hTrapInv _ ρ hρ1] at hu
            linarith
          · exfalso
            obtain ⟨_, hy1⟩ := hB1.2.2.1 c2 c3
            obtain ⟨_, hy2⟩ := hB2.2.2.2 d3; linarith
          · exfalso
            obtain ⟨_, hy2⟩ := hB2.2.2.1 d2 d3
            obtain ⟨_, hy1⟩ := hB1.2.2.2 c3; linarith
          · dsimp [branchFn] at hEq'
            simp only [c1, c2, c3, d1, d2, d3, ↓reduceIte] at hEq'
            have htc : trapCoord (-7 + 8 * t₁) (ρ / 2) = trapCoord (-7 + 8 * t₂) (ρ / 2) := by
              linarith [congrArg Prod.fst hEq']
            have hu := congrArg (fun y => trapCoordInv y (ρ / 2)) htc
            rw [hTrapInv _ ρ hρ1, hTrapInv _ ρ hρ1] at hu
            linarith
    refine ⟨Int.floor q₁.1 - Int.floor q₂.1, ?_⟩
    push_cast
    have ht_eq_raw : q₁.1 - (Int.floor q₁.1 : ℝ) = q₂.1 - (Int.floor q₂.1 : ℝ) := ht_eq
    linarith

  
  
  
  have hS2 : ∀ (F : ℝ × ℝ → ℝ × ℝ) (z₁ z₂ : ℝ),
      |z₁| ≤ 1 → |z₂| ≤ 1 →
      IsPiecewiseAffineMapOn
        {p : R3 | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
        (liftStrip2D F) →
      (∀ θ z : ℝ, |z| ≤ 1 → |(F (θ, z)).2| < 1 / 16) →
      ∃ ts : List ℝ,
        3 ≤ ts.length ∧
        (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) ∧
        (∀ i : ℕ, ∀ hi : i + 1 < ts.length,
          ts[i]'(Nat.lt_of_succ_lt hi) < ts[i + 1]'hi) ∧
        (∀ t ∈ ts, t < 1) ∧
        (∀ i : Fin ts.length,
          let t₀ := ts[i.val]'i.isLt
          let t₁ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
          (∃ m₁ : ℤ,
            (m₁ : ℝ) / 4 ≤ (F (t₀, z₁)).1 ∧ (F (t₀, z₁)).1 ≤ ((m₁ : ℝ) + 1) / 4 ∧
            (m₁ : ℝ) / 4 ≤ (F (t₁, z₁)).1 ∧ (F (t₁, z₁)).1 ≤ ((m₁ : ℝ) + 1) / 4) ∧
          (∃ m₂ : ℤ,
            (m₂ : ℝ) / 4 ≤ (F (t₀, z₂)).1 ∧ (F (t₀, z₂)).1 ≤ ((m₂ : ℝ) + 1) / 4 ∧
            (m₂ : ℝ) / 4 ≤ (F (t₁, z₂)).1 ∧ (F (t₁, z₂)).1 ≤ ((m₂ : ℝ) + 1) / 4) ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            let a₁ := omega2D (F (t₀, z₁))
            let b₁ := omega2D (F (t₁, z₁))
            let a₂ := omega2D (F (t₀, z₂))
            let b₂ := omega2D (F (t₁, z₂))
            omega2D (F ((1 - α) * t₀ + α * t₁, z₁)) = (1 - α) • a₁ + α • b₁ ∧
            omega2D (F ((1 - α) * t₀ + α * t₁, z₂)) = (1 - α) • a₂ + α • b₂)) := by
    classical
    have hAffSign : ∀ {t₀ t₁ a b : ℝ}, t₀ < t₁ →
        a * ((t₀ + t₁) / 2) + b ≤ 0 →
        (a ≠ 0 → (-b / a) ∉ Set.Ioo t₀ t₁) →
        ∀ t ∈ Set.Icc t₀ t₁, a * t + b ≤ 0 := by
      intro t₀ t₁ a b ht₀₁ hmid hno t ⟨ht0, ht1⟩
      rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
      · have hnot : ¬ (t₀ < -b / a) := by
          intro hgt
          have hge : t₁ ≤ -b / a := by
            by_contra hlt
            exact hno (ne_of_lt ha_neg) ⟨hgt, not_le.mp hlt⟩
          have h1 : a * (-b / a) = -b := mul_div_cancel₀ (-b) (ne_of_lt ha_neg)
          nlinarith
        have hle : -b / a ≤ t₀ := not_lt.mp hnot
        have h1 : a * (-b / a) = -b := mul_div_cancel₀ (-b) (ne_of_lt ha_neg)
        nlinarith
      · simpa using hmid
      · have hnot : ¬ (-b / a < t₁) := by
          intro hlt
          have hle : -b / a ≤ t₀ := by
            by_contra hgt
            exact hno (ne_of_gt ha_pos) ⟨not_le.mp hgt, hlt⟩
          have h1 : a * (-b / a) = -b := mul_div_cancel₀ (-b) (ne_of_gt ha_pos)
          nlinarith
        have hge : t₁ ≤ -b / a := not_lt.mp hnot
        have h1 : a * (-b / a) = -b := mul_div_cancel₀ (-b) (ne_of_gt ha_pos)
        nlinarith
    have hAffGeZero : ∀ {t₀ t₁ a b : ℝ}, t₀ < t₁ →
        0 ≤ a * ((t₀ + t₁) / 2) + b →
        (a ≠ 0 → (-b / a) ∉ Set.Ioo t₀ t₁) →
        ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ a * t + b := by
      intro t₀ t₁ a b ht₀₁ hmid hno t ht
      have hle := @hAffSign t₀ t₁ (-a) (-b) ht₀₁ (by linarith)
        (fun hna => by
          have ha : a ≠ 0 := fun h0 => hna (by simp [h0])
          have hr : -(-b) / (-a) = -b / a := by ring
          rw [hr]
          exact hno ha) t ht
      linarith
    let ι : ℝ → ℝ → R3 := fun z t => BraidClosure.mkR3 t z 0
    have hIotaLine : ∀ z t : ℝ, ι z t = (AffineMap.lineMap (ι z 0) (ι z 1)) t := by
      intro z t
      rw [AffineMap.lineMap_apply_module]
      ext j
      fin_cases j <;> simp [ι, BraidClosure.mkR3] <;> ring
    have hAffIota : ∀ (A : R3 →ᵃ[ℝ] R3) (z t : ℝ) (j : Fin 3),
        A (ι z t) j = (A (ι z 1) j - A (ι z 0) j) * t + A (ι z 0) j := by
      intro A z t j
      rw [hIotaLine z t, A.apply_lineMap, AffineMap.lineMap_apply_module]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hInnerIota : ∀ (n : R3) (z t : ℝ),
        inner ℝ n (ι z t) = n 0 * t + n 1 * z := by
      intro n z t
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [ι, BraidClosure.mkR3]
      ring
    intro F z₁ z₂ hz₁ hz₂ hPA hBound
    obtain ⟨_, cells, hPart, hAffCells⟩ := hPA
    let chooseA : PolyCell3 → (R3 →ᵃ[ℝ] R3) := fun H =>
      if h : H ∈ cells then Classical.choose (hAffCells H h) else AffineMap.const ℝ R3 0
    have hChooseA : ∀ H ∈ cells, Set.EqOn (liftStrip2D F) (chooseA H) (polyCellSet H) := by
      intro H hH
      dsimp only [chooseA]
      rw [dif_pos hH]
      exact Classical.choose_spec (hAffCells H hH)
    let b0 : PolyCell3 → ℝ → ℝ := fun H z => chooseA H (ι z 0) 0
    let a0 : PolyCell3 → ℝ → ℝ := fun H z => chooseA H (ι z 1) 0 - b0 H z
    let b1 : PolyCell3 → ℝ → ℝ := fun H z => chooseA H (ι z 0) 1
    let a1 : PolyCell3 → ℝ → ℝ := fun H z => chooseA H (ι z 1) 1 - b1 H z
    let mLo : PolyCell3 → ℝ → ℤ := fun H z =>
      Int.floor (4 * min (b0 H z) (a0 H z + b0 H z)) - 1
    let mHi : PolyCell3 → ℝ → ℤ := fun H z =>
      Int.floor (4 * max (b0 H z) (a0 H z + b0 H z)) + 2
    let su : PolyCell3 → ℝ → ℤ → ℝ := fun H z m =>
      let r := m % 4
      if r = 0 then 8 * a0 H z
      else if r = 1 then -8 * a0 H z
      else if r = 2 then -8 * a0 H z
      else 8 * a0 H z
    let cu : PolyCell3 → ℝ → ℤ → ℝ := fun H z m =>
      let q := m / 4
      let r := m % 4
      if r = 0 then -1 + 8 * (b0 H z - (q : ℝ))
      else if r = 1 then 3 - 8 * (b0 H z - (q : ℝ))
      else if r = 2 then 5 - 8 * (b0 H z - (q : ℝ))
      else -7 + 8 * (b0 H z - (q : ℝ))
    let sDel : PolyCell3 → ℝ → ℝ := fun H z => (8 / 3) * a1 H z
    let cDel : PolyCell3 → ℝ → ℝ := fun H z => 1 / 2 + (8 / 3) * b1 H z
    let cellSliceRoots : PolyCell3 → ℝ → Finset ℝ := fun H z =>
      (H.toFinset.image (fun p => -(p.1 1 * z - p.2) / (p.1 0))) ∪
      ((Finset.Icc (mLo H z) (mHi H z)).biUnion (fun m =>
        {-(b0 H z - (m : ℝ) / 4) / (a0 H z),
         -(cu H z m - cDel H z) / (su H z m - sDel H z),
         -(cu H z m + cDel H z) / (su H z m + sDel H z)}))
    let zsFin : Finset ℝ := {z₁, z₂}
    let S_1D : Finset ℝ :=
      ({0, 1 / 3, 2 / 3} : Finset ℝ) ∪
      cells.toFinset.biUnion (fun H => zsFin.biUnion (fun z => cellSliceRoots H z))
    let S'_1D : Finset ℝ := S_1D.filter (fun t => 0 ≤ t ∧ t < 1)
    let ts : List ℝ := S'_1D.sort (· ≤ ·)
    have h0_mem : (0 : ℝ) ∈ S'_1D := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_union_left _ (by simp), by norm_num, by norm_num⟩
    have h13_mem : (1 / 3 : ℝ) ∈ S'_1D := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_union_left _ (by simp), by norm_num, by norm_num⟩
    have h23_mem : (2 / 3 : ℝ) ∈ S'_1D := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_union_left _ (by simp), by norm_num, by norm_num⟩
    have hSub3 : ({0, 1 / 3, 2 / 3} : Finset ℝ) ⊆ S'_1D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h0_mem
      · exact h13_mem
      · exact h23_mem
    have hCard3 : ({0, 1 / 3, 2 / 3} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by norm_num),
          Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
    have hlen3 : 3 ≤ ts.length := by
      dsimp only [ts]
      rw [Finset.length_sort]
      calc 3 = ({0, 1 / 3, 2 / 3} : Finset ℝ).card := hCard3.symm
        _ ≤ S'_1D.card := Finset.card_le_card hSub3
    have hPairLE : List.Pairwise (· ≤ ·) ts := Finset.pairwise_sort S'_1D (· ≤ ·)
    have hNodup : ts.Nodup := Finset.sort_nodup S'_1D (· ≤ ·)
    have hts_lt : ∀ (i j : ℕ) (hi : i < ts.length) (hj : j < ts.length),
        i < j → ts[i]'hi < ts[j]'hj := by
      intro i j hi hj hij
      exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hPairLE i j hi hj hij)
        (List.pairwise_iff_getElem.mp hNodup i j hi hj hij)
    have hts_step : ∀ i : ℕ, ∀ hi : i + 1 < ts.length,
        ts[i]'(Nat.lt_of_succ_lt hi) < ts[i + 1]'hi :=
      fun i hi => hts_lt i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
    have hts_bounds : ∀ t ∈ ts, 0 ≤ t ∧ t < 1 := by
      intro t ht
      have ht' : t ∈ S'_1D := (Finset.mem_sort (· ≤ ·)).mp ht
      exact (Finset.mem_filter.mp ht').2
    have hts_lt1 : ∀ t ∈ ts, t < 1 := fun t ht => (hts_bounds t ht).2
    have hts0 : ∀ h0 : 0 < ts.length, ts[0]'h0 = 0 := by
      intro h0
      have h0_in_ts : (0 : ℝ) ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr h0_mem
      obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem h0_in_ts
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hk_eq
      · exfalso
        have hlt : ts[0]'h0 < ts[k]'hk := hts_lt 0 k h0 hk hk_pos
        have hge : (0 : ℝ) ≤ ts[0]'h0 := (hts_bounds _ (List.getElem_mem h0)).1
        linarith
    have hNoRoot : ∀ i : Fin ts.length,
        let t₀ := ts[i.val]'i.isLt
        let t₁ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
        0 ≤ t₀ ∧ t₀ < t₁ ∧ t₁ ≤ 1 ∧ ∀ s ∈ S_1D, s ∉ Set.Ioo t₀ t₁ := by
      intro i
      dsimp only
      let t₀ := ts[i.val]'i.isLt
      let t₁ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
      have ht₀_b := hts_bounds t₀ (List.getElem_mem i.isLt)
      have ht₀₁ : t₀ < t₁ := by
        dsimp only [t₁]
        split_ifs with h
        · exact hts_step i.val h
        · exact ht₀_b.2
      have ht₁_le1 : t₁ ≤ 1 := by
        dsimp only [t₁]
        split_ifs with h
        · exact le_of_lt (hts_lt1 _ (List.getElem_mem h))
        · exact le_rfl
      refine ⟨ht₀_b.1, ht₀₁, ht₁_le1, ?_⟩
      intro s hs ⟨hs_gt, hs_lt⟩
      have hs_in_S' : s ∈ S'_1D := Finset.mem_filter.mpr ⟨hs, by linarith, by linarith⟩
      have hs_in_ts : s ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr hs_in_S'
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hs_in_ts
      rcases lt_or_ge i.val j with hij | hji
      · have hi1 : i.val + 1 < ts.length := by omega
        have ht₁_eq : t₁ = ts[i.val + 1]'hi1 := dif_pos hi1
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with heq | hlt
        · have : ts[i.val + 1]'hi1 = ts[j]'hj := by congr 1
          linarith
        · have : ts[i.val + 1]'hi1 < ts[j]'hj := hts_lt (i.val + 1) j hi1 hj hlt
          linarith
      · rcases eq_or_lt_of_le hji with h_eq | hlt
        · have : t₀ = ts[j]'hj := getElem_congr_idx h_eq.symm
          linarith
        · have : ts[j]'hj < ts[i.val]'i.isLt := hts_lt j i.val hj i.isLt hlt
          linarith
    have hSliceSeg : ∀ (z₀ : ℝ), z₀ ∈ zsFin → |z₀| ≤ 1 → ∀ i : Fin ts.length,
        let t₀ := ts[i.val]'i.isLt
        let t₁ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
        (∃ m : ℤ,
          (m : ℝ) / 4 ≤ (F (t₀, z₀)).1 ∧ (F (t₀, z₀)).1 ≤ ((m : ℝ) + 1) / 4 ∧
          (m : ℝ) / 4 ≤ (F (t₁, z₀)).1 ∧ (F (t₁, z₀)).1 ≤ ((m : ℝ) + 1) / 4) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          omega2D (F ((1 - α) * t₀ + α * t₁, z₀)) =
            (1 - α) • omega2D (F (t₀, z₀)) + α • omega2D (F (t₁, z₀))) := by
      intro z₀ hz₀_mem hz₀_abs i
      dsimp only
      obtain ⟨ht₀_0, ht₀₁, ht₁_1, hGap⟩ := hNoRoot i
      let t₀ := ts[i.val]'i.isLt
      let t₁ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
      let t_mid : ℝ := (t₀ + t₁) / 2
      have hmid_mem_dom : ι z₀ t_mid ∈
          {p : R3 | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} := by
        change 0 ≤ t_mid ∧ t_mid ≤ 1 ∧ |z₀| ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1
        exact ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith,
          hz₀_abs, le_rfl, by norm_num⟩
      rw [hPart.2.2] at hmid_mem_dom
      obtain ⟨H₀, hH₀_mem, hmid_H₀⟩ := hmid_mem_dom
      have hRootInS : ∀ r ∈ cellSliceRoots H₀ z₀, r ∈ S_1D := by
        intro r hr
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨H₀, List.mem_toFinset.mpr hH₀_mem,
            Finset.mem_biUnion.mpr ⟨z₀, hz₀_mem, hr⟩⟩)
      have hInCell : ∀ t ∈ Set.Icc t₀ t₁, ι z₀ t ∈ polyCellSet H₀ := by
        intro t ht p hp
        have hp_mid : inner ℝ p.1 (ι z₀ t_mid) ≤ p.2 := hmid_H₀ p hp
        rw [hInnerIota] at hp_mid ⊢
        have hle := @hAffSign t₀ t₁ (p.1 0) (p.1 1 * z₀ - p.2) ht₀₁
          (by dsimp [t_mid] at hp_mid; linarith)
          (fun _ => hGap _ (hRootInS _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp))))) t ht
        linarith
      have hFAff : ∀ t ∈ Set.Icc t₀ t₁,
          (F (t, z₀)).1 = a0 H₀ z₀ * t + b0 H₀ z₀ ∧
          (F (t, z₀)).2 = a1 H₀ z₀ * t + b1 H₀ z₀ := by
        intro t ht
        have hEq := hChooseA H₀ hH₀_mem (hInCell t ht)
        have hc0 : (liftStrip2D F (ι z₀ t)) 0 = (F (t, z₀)).1 := rfl
        have hc1 : (liftStrip2D F (ι z₀ t)) 1 = (F (t, z₀)).2 := rfl
        rw [← hc0, ← hc1, hEq, hAffIota (chooseA H₀) z₀ t 0, hAffIota (chooseA H₀) z₀ t 1]
        exact ⟨rfl, rfl⟩
      let m : ℤ := Int.floor (4 * (a0 H₀ z₀ * t_mid + b0 H₀ z₀))
      have hm_in : m ∈ Finset.Icc (mLo H₀ z₀) (mHi H₀ z₀) ∧
          m + 1 ∈ Finset.Icc (mLo H₀ z₀) (mHi H₀ z₀) := by
        have ht_mid0 : 0 ≤ t_mid := by dsimp [t_mid]; linarith
        have ht_mid1 : t_mid ≤ 1 := by dsimp [t_mid]; linarith
        have hval_eq : a0 H₀ z₀ * t_mid + b0 H₀ z₀ =
            (1 - t_mid) * b0 H₀ z₀ + t_mid * (a0 H₀ z₀ + b0 H₀ z₀) := by ring
        have hmin_le : min (b0 H₀ z₀) (a0 H₀ z₀ + b0 H₀ z₀) ≤ a0 H₀ z₀ * t_mid + b0 H₀ z₀ := by
          have hm1 := min_le_left (b0 H₀ z₀) (a0 H₀ z₀ + b0 H₀ z₀)
          have hm2 := min_le_right (b0 H₀ z₀) (a0 H₀ z₀ + b0 H₀ z₀)
          nlinarith
        have hmax_ge : a0 H₀ z₀ * t_mid + b0 H₀ z₀ ≤ max (b0 H₀ z₀) (a0 H₀ z₀ + b0 H₀ z₀) := by
          have hm1 := le_max_left (b0 H₀ z₀) (a0 H₀ z₀ + b0 H₀ z₀)
          have hm2 := le_max_right (b0 H₀ z₀) (a0 H₀ z₀ + b0 H₀ z₀)
          nlinarith
        have hfl_lo : Int.floor (4 * min (b0 H₀ z₀) (a0 H₀ z₀ + b0 H₀ z₀)) ≤ m := by
          rw [Int.le_floor]
          exact le_trans (Int.floor_le _) (by linarith)
        have hfl_hi : m ≤ Int.floor (4 * max (b0 H₀ z₀) (a0 H₀ z₀ + b0 H₀ z₀)) := by
          have hlt : (m : ℝ) < (Int.floor (4 * max (b0 H₀ z₀) (a0 H₀ z₀ + b0 H₀ z₀)) : ℝ) + 1 := by
            linarith [Int.floor_le (4 * (a0 H₀ z₀ * t_mid + b0 H₀ z₀)),
              Int.lt_floor_add_one (4 * max (b0 H₀ z₀) (a0 H₀ z₀ + b0 H₀ z₀))]
          have hlt_int : m < Int.floor (4 * max (b0 H₀ z₀) (a0 H₀ z₀ + b0 H₀ z₀)) + 1 := by
            exact_mod_cast hlt
          omega
        dsimp only [mLo, mHi]
        rw [Finset.mem_Icc, Finset.mem_Icc]
        omega
      have hQtrOn : ∀ t ∈ Set.Icc t₀ t₁,
          (m : ℝ) / 4 ≤ (F (t, z₀)).1 ∧ (F (t, z₀)).1 ≤ ((m : ℝ) + 1) / 4 := by
        intro t ht
        rw [(hFAff t ht).1]
        have hm_le_mid : (m : ℝ) ≤ 4 * (a0 H₀ z₀ * t_mid + b0 H₀ z₀) := Int.floor_le _
        have hm_lt_mid : 4 * (a0 H₀ z₀ * t_mid + b0 H₀ z₀) < (m : ℝ) + 1 := Int.lt_floor_add_one _
        have hlo := @hAffGeZero t₀ t₁ (a0 H₀ z₀) (b0 H₀ z₀ - (m : ℝ) / 4) ht₀₁
          (by dsimp [t_mid] at hm_le_mid; linarith)
          (fun _ => hGap _ (hRootInS _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨m, hm_in.1, by simp⟩)))) t ht
        have hcast1 : (((m + 1 : ℤ) : ℝ) / 4) = ((m : ℝ) + 1) / 4 := by push_cast; ring
        have hhi := @hAffSign t₀ t₁ (a0 H₀ z₀) (b0 H₀ z₀ - ((m + 1 : ℤ) : ℝ) / 4) ht₀₁
          (by dsimp [t_mid] at hm_lt_mid; linarith)
          (fun _ => hGap _ (hRootInS _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨m + 1, hm_in.2, by simp⟩)))) t ht
        exact ⟨by linarith, by linarith⟩
      have ht₀_mem : t₀ ∈ Set.Icc t₀ t₁ := ⟨le_rfl, le_of_lt ht₀₁⟩
      have ht₁_mem : t₁ ∈ Set.Icc t₀ t₁ := ⟨le_of_lt ht₀₁, le_rfl⟩
      refine ⟨⟨m, (hQtrOn t₀ ht₀_mem).1, (hQtrOn t₀ ht₀_mem).2,
        (hQtrOn t₁ ht₁_mem).1, (hQtrOn t₁ ht₁_mem).2⟩, ?_⟩
      have hHinge1_not : -(cu H₀ z₀ m - cDel H₀ z₀) / (su H₀ z₀ m - sDel H₀ z₀) ∉
          Set.Ioo t₀ t₁ :=
        hGap _ (hRootInS _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨m, hm_in.1, by simp⟩)))
      have hHinge2_not : -(cu H₀ z₀ m + cDel H₀ z₀) / (su H₀ z₀ m + sDel H₀ z₀) ∉
          Set.Ioo t₀ t₁ :=
        hGap _ (hRootInS _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨m, hm_in.1, by simp⟩)))
      have hValAff : ∃ cv dv : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
          2 * trapCoord (su H₀ z₀ m * t + cu H₀ z₀ m)
            ((3 / 2 + (8 / 3) * (a1 H₀ z₀ * t + b1 H₀ z₀)) / 2) = cv * t + dv := by
        have hρ1_on : ∀ t ∈ Set.Icc t₀ t₁,
            1 < 3 / 2 + (8 / 3) * (a1 H₀ z₀ * t + b1 H₀ z₀) := by
          intro t ht
          have hb := hBound t z₀ hz₀_abs
          rw [(hFAff t ht).2] at hb
          linarith [(abs_lt.mp hb).1]
        have hDel_eq : ∀ t : ℝ,
            (3 / 2 + (8 / 3) * (a1 H₀ z₀ * t + b1 H₀ z₀)) - 1 =
            sDel H₀ z₀ * t + cDel H₀ z₀ := by
          intro t; dsimp [sDel, cDel]; ring
        rcases le_total ((su H₀ z₀ m + sDel H₀ z₀) * t_mid + (cu H₀ z₀ m + cDel H₀ z₀)) 0 with hL2 | hL2
        · refine ⟨su H₀ z₀ m - sDel H₀ z₀, cu H₀ z₀ m - cDel H₀ z₀, ?_⟩
          intro t ht
          have hle := @hAffSign t₀ t₁ (su H₀ z₀ m + sDel H₀ z₀) (cu H₀ z₀ m + cDel H₀ z₀)
            ht₀₁ hL2 (fun _ => hHinge2_not) t ht
          have hu_le : su H₀ z₀ m * t + cu H₀ z₀ m ≤
              -((3 / 2 + (8 / 3) * (a1 H₀ z₀ * t + b1 H₀ z₀)) - 1) := by
            rw [hDel_eq t]; linarith
          rw [((hTrapCases _ _ (hρ1_on t ht)).1 hu_le).2, hDel_eq t]
          ring
        · have hge_all : ∀ t ∈ Set.Icc t₀ t₁,
              0 ≤ (su H₀ z₀ m + sDel H₀ z₀) * t + (cu H₀ z₀ m + cDel H₀ z₀) :=
            @hAffGeZero t₀ t₁ (su H₀ z₀ m + sDel H₀ z₀) (cu H₀ z₀ m + cDel H₀ z₀)
              ht₀₁ hL2 (fun _ => hHinge2_not)
          rcases le_total ((su H₀ z₀ m - sDel H₀ z₀) * t_mid + (cu H₀ z₀ m - cDel H₀ z₀)) 0 with hL1 | hL1
          · refine ⟨2 * su H₀ z₀ m, 2 * cu H₀ z₀ m, ?_⟩
            intro t ht
            have hle := @hAffSign t₀ t₁ (su H₀ z₀ m - sDel H₀ z₀) (cu H₀ z₀ m - cDel H₀ z₀)
              ht₀₁ hL1 (fun _ => hHinge1_not) t ht
            have hge := hge_all t ht
            rw [((hTrapCases _ _ (hρ1_on t ht)).2.1
              (by rw [hDel_eq t]; linarith) (by rw [hDel_eq t]; linarith)).2]
            ring
          · refine ⟨su H₀ z₀ m + sDel H₀ z₀, cu H₀ z₀ m + cDel H₀ z₀, ?_⟩
            intro t ht
            have hge := @hAffGeZero t₀ t₁ (su H₀ z₀ m - sDel H₀ z₀) (cu H₀ z₀ m - cDel H₀ z₀)
              ht₀₁ hL1 (fun _ => hHinge1_not) t ht
            rw [((hTrapCases _ _ (hρ1_on t ht)).2.2 (by rw [hDel_eq t]; linarith)).2, hDel_eq t]
            ring
      obtain ⟨cv, dv, hValAff'⟩ := hValAff
      have hOmegaAff : ∃ cx dx cy dy : ℝ, ∀ t ∈ Set.Icc t₀ t₁,
          omega2D (F (t, z₀)) = (cx * t + dx, cy * t + dy) := by
        let r := m % 4
        let q := m / 4
        by_cases hr0 : r = 0
        · refine ⟨(8 / 3) * a1 H₀ z₀, 3 / 2 + (8 / 3) * b1 H₀ z₀, cv, dv, ?_⟩
          intro t ht
          have hqtr := hQtr m (F (t, z₀)) (hBound t z₀ hz₀_abs) (hQtrOn t ht).1 (hQtrOn t ht).2
          dsimp only at hqtr
          rw [hqtr, if_pos hr0]
          obtain ⟨hf1, hf2⟩ := hFAff t ht
          have hu_eq : -1 + 8 * ((F (t, z₀)).1 - (q : ℝ)) = su H₀ z₀ m * t + cu H₀ z₀ m := by
            dsimp [su, cu]; rw [if_pos hr0, if_pos hr0, hf1]; ring
          rw [hu_eq, hf2, hValAff' t ht]
          exact Prod.ext (by ring) rfl
        · by_cases hr1 : r = 1
          · refine ⟨cv, dv, (8 / 3) * a1 H₀ z₀, 3 / 2 + (8 / 3) * b1 H₀ z₀, ?_⟩
            intro t ht
            have hqtr := hQtr m (F (t, z₀)) (hBound t z₀ hz₀_abs) (hQtrOn t ht).1 (hQtrOn t ht).2
            dsimp only at hqtr
            rw [hqtr, if_neg hr0, if_pos hr1]
            obtain ⟨hf1, hf2⟩ := hFAff t ht
            have hu_eq : 3 - 8 * ((F (t, z₀)).1 - (q : ℝ)) = su H₀ z₀ m * t + cu H₀ z₀ m := by
              dsimp [su, cu]; rw [if_neg hr0, if_pos hr1, if_neg hr0, if_pos hr1, hf1]; ring
            rw [hu_eq, hf2, hValAff' t ht]
            exact Prod.ext rfl (by ring)
          · by_cases hr2 : r = 2
            · refine ⟨-(8 / 3) * a1 H₀ z₀, -(3 / 2 + (8 / 3) * b1 H₀ z₀), cv, dv, ?_⟩
              intro t ht
              have hqtr := hQtr m (F (t, z₀)) (hBound t z₀ hz₀_abs) (hQtrOn t ht).1 (hQtrOn t ht).2
              dsimp only at hqtr
              rw [hqtr, if_neg hr0, if_neg hr1, if_pos hr2]
              obtain ⟨hf1, hf2⟩ := hFAff t ht
              have hu_eq : 5 - 8 * ((F (t, z₀)).1 - (q : ℝ)) = su H₀ z₀ m * t + cu H₀ z₀ m := by
                dsimp [su, cu]
                rw [if_neg hr0, if_neg hr1, if_pos hr2, if_neg hr0, if_neg hr1, if_pos hr2, hf1]
                ring
              rw [hu_eq, hf2, hValAff' t ht]
              exact Prod.ext (by ring) rfl
            · refine ⟨cv, dv, -(8 / 3) * a1 H₀ z₀, -(3 / 2 + (8 / 3) * b1 H₀ z₀), ?_⟩
              intro t ht
              have hqtr := hQtr m (F (t, z₀)) (hBound t z₀ hz₀_abs) (hQtrOn t ht).1 (hQtrOn t ht).2
              dsimp only at hqtr
              rw [hqtr, if_neg hr0, if_neg hr1, if_neg hr2]
              obtain ⟨hf1, hf2⟩ := hFAff t ht
              have hu_eq : -7 + 8 * ((F (t, z₀)).1 - (q : ℝ)) = su H₀ z₀ m * t + cu H₀ z₀ m := by
                dsimp [su, cu]
                rw [if_neg hr0, if_neg hr1, if_neg hr2, if_neg hr0, if_neg hr1, if_neg hr2, hf1]
                ring
              rw [hu_eq, hf2, hValAff' t ht]
              exact Prod.ext rfl (by ring)
      obtain ⟨cx, dx, cy, dy, hOmegaAff'⟩ := hOmegaAff
      intro α ⟨hα0, hα1⟩
      have htα_mem : (1 - α) * t₀ + α * t₁ ∈ Set.Icc t₀ t₁ :=
        ⟨by nlinarith, by nlinarith⟩
      rw [hOmegaAff' _ htα_mem, hOmegaAff' t₀ ht₀_mem, hOmegaAff' t₁ ht₁_mem]
      exact Prod.ext (by dsimp; ring) (by dsimp; ring)
    refine ⟨ts, hlen3, hts0, hts_step, hts_lt1, ?_⟩
    intro i
    obtain ⟨hm1, hAff1⟩ := hSliceSeg z₁ (by simp [zsFin]) hz₁ i
    obtain ⟨hm2, hAff2⟩ := hSliceSeg z₂ (by simp [zsFin]) hz₂ i
    exact ⟨hm1, hm2, fun α hα => ⟨hAff1 α hα, hAff2 α hα⟩⟩

  
  
  
  have hS3 : ∀ (γ : ℝ → ℝ × ℝ) (ts : List ℝ),
      (∀ θ : ℝ, γ (θ + 1) = γ θ) →
      Set.InjOn γ (Set.Ico (0 : ℝ) 1) →
      3 ≤ ts.length →
      (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) →
      (∀ i : ℕ, ∀ hi : i + 1 < ts.length,
        ts[i]'(Nat.lt_of_succ_lt hi) < ts[i + 1]'hi) →
      (∀ t ∈ ts, t < 1) →
      (∀ i : Fin ts.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let t₀ := ts[i.val]'i.isLt
        let t₁ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
        γ ((1 - α) * t₀ + α * t₁) = (1 - α) • γ t₀ + α • γ t₁) →
      IsSimplePoly2D (ts.map γ) ∧ polyEdgeSet2D (ts.map γ) = Set.range γ := by
    classical
    intro γ ts hPer1 hInj hlen3 hts0 hts_step hts_lt1 hAff
    have hN_pos : 0 < ts.length := by omega
    have hts_lt : ∀ (i j : ℕ) (hj : j < ts.length) (hij : i < j),
        ts[i]'(Nat.lt_trans hij hj) < ts[j]'hj := by
      intro i j
      induction j with
      | zero => intro _ hij; omega
      | succ k ih =>
        intro hj hij
        rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
        · exact lt_trans (ih (Nat.lt_of_succ_lt hj) hlt) (hts_step k hj)
        · exact hts_step i hj
    have hts_le : ∀ (i j : ℕ) (hj : j < ts.length) (hij : i ≤ j),
        ts[i]'(Nat.lt_of_le_of_lt hij hj) ≤ ts[j]'hj := by
      intro i j hj hij
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact le_of_lt (hts_lt i j hj hlt)
      · exact le_rfl
    let P : List (ℝ × ℝ) := ts.map γ
    have hPlen : P.length = ts.length := List.length_map _
    have hPlen_ge3 : 3 ≤ P.length := by rw [hPlen]; exact hlen3
    let t0 : Fin ts.length → ℝ := fun i => ts[i.val]'i.isLt
    let t1 : Fin ts.length → ℝ := fun i =>
      if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
    have ht_props : ∀ i : Fin ts.length,
        0 ≤ t0 i ∧ t0 i < t1 i ∧ t1 i ≤ 1 ∧
        (t0 i = 0 ↔ i.val = 0) ∧
        (t1 i = 1 ↔ i.val = ts.length - 1) := by
      intro i
      have h0_le : 0 ≤ t0 i := by
        have hle := hts_le 0 i.val i.isLt (Nat.zero_le _)
        rw [hts0 hN_pos] at hle
        exact hle
      have h01 : t0 i < t1 i := by
        dsimp [t0, t1]
        split_ifs with h
        · exact hts_step i.val h
        · exact hts_lt1 _ (List.getElem_mem i.isLt)
      have h1_le : t1 i ≤ 1 := by
        dsimp [t1]
        split_ifs with h
        · exact le_of_lt (hts_lt1 _ (List.getElem_mem h))
        · exact le_rfl
      have h_eq0 : t0 i = 0 ↔ i.val = 0 := by
        constructor
        · intro heq
          rcases Nat.eq_zero_or_pos i.val with h0 | hpos
          · exact h0
          · exfalso
            have hlt := hts_lt 0 i.val i.isLt hpos
            rw [hts0 hN_pos] at hlt
            dsimp [t0] at heq
            linarith
        · intro h0
          dsimp [t0]
          have : ts[i.val]'i.isLt = ts[0]'hN_pos := by congr 1
          rw [this, hts0 hN_pos]
      have h_eq1 : t1 i = 1 ↔ i.val = ts.length - 1 := by
        constructor
        · intro heq
          dsimp [t1] at heq
          split_ifs at heq with h
          · exfalso
            linarith [hts_lt1 _ (List.getElem_mem h)]
          · omega
        · intro hlast
          dsimp [t1]
          exact dif_neg (by omega)
      exact ⟨h0_le, h01, h1_le, h_eq0, h_eq1⟩
    have hγ10 : γ 1 = γ 0 := by simpa using hPer1 0
    have hFinCast : ∀ i : Fin P.length, i.val < ts.length := fun i => hPlen ▸ i.isLt
    have hP_get : ∀ i : Fin P.length,
        P[i.val]'i.isLt = γ (t0 ⟨i.val, hFinCast i⟩) ∧
        P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          γ (t1 ⟨i.val, hFinCast i⟩) := by
      intro i
      refine ⟨by simp [P, t0], ?_⟩
      dsimp only [P, t1]
      rw [List.getElem_map]
      simp only [List.length_map]
      by_cases h : i.val + 1 < ts.length
      · have hmod : (i.val + 1) % ts.length = i.val + 1 := Nat.mod_eq_of_lt h
        rw [dif_pos h]
        congr 1
        exact getElem_congr_idx hmod
      · have heq : i.val + 1 = ts.length := by have := hFinCast i; omega
        have hmod : (i.val + 1) % ts.length = 0 := by rw [heq, Nat.mod_self]
        rw [dif_neg h, hγ10]
        congr 1
        rw [getElem_congr_idx hmod]
        exact hts0 hN_pos
    have hEdgeImg : ∀ i : Fin P.length,
        segment ℝ (P[i.val]'i.isLt)
          (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        γ '' Set.Icc (t0 ⟨i.val, hFinCast i⟩) (t1 ⟨i.val, hFinCast i⟩) := by
      intro i
      let i' : Fin ts.length := ⟨i.val, hFinCast i⟩
      obtain ⟨hPi, hPnext⟩ := hP_get i
      obtain ⟨_, ht01, _, _, _⟩ := ht_props i'
      rw [hPi, hPnext, segment_eq_image ℝ]
      ext x
      constructor
      · rintro ⟨α, ⟨hα0, hα1⟩, rfl⟩
        exact ⟨(1 - α) * t0 i' + α * t1 i',
          ⟨by nlinarith, by nlinarith⟩, hAff i' α ⟨hα0, hα1⟩⟩
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        let α : ℝ := (s - t0 i') / (t1 i' - t0 i')
        have hpos : 0 < t1 i' - t0 i' := by linarith
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hpos)
        have hα1 : α ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have hcomb : (1 - α) * t0 i' + α * t1 i' = s := by
          dsimp [α]; field_simp; ring
        refine ⟨α, ⟨hα0, hα1⟩, ?_⟩
        dsimp only
        rw [← hAff i' α ⟨hα0, hα1⟩, hcomb]
    have hRangeEq : polyEdgeSet2D P = Set.range γ := by
      ext x
      constructor
      · intro hx
        rw [polyEdgeSet2D, Set.mem_iUnion] at hx
        rcases hx with ⟨i, hi⟩
        rw [hEdgeImg i] at hi
        rcases hi with ⟨s, _, rfl⟩
        exact ⟨s, rfl⟩
      · rintro ⟨θ, rfl⟩
        have hPerZ : ∀ (x : ℝ) (m : ℤ), γ (x + (m : ℝ)) = γ x := by
          intro x m
          induction m using Int.induction_on with
          | zero => simp
          | succ k ih =>
            push_cast at ih ⊢
            rw [← add_assoc, hPer1, ih]
          | pred k ih =>
            have h1 := hPer1 (x + (-(k : ℝ) - 1))
            have h2 : x + (-(k : ℝ) - 1) + 1 = x + (-(k : ℝ) : ℝ) := by ring
            rw [h2] at h1
            push_cast at ih ⊢
            rw [← h1, ih]
        let s : ℝ := θ - (Int.floor θ : ℝ)
        have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le θ)
        have hs1 : s < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one θ)
        have hθ_eq : γ θ = γ s := by
          have hdecomp : θ = s + (Int.floor θ : ℝ) := (sub_add_cancel θ (Int.floor θ : ℝ)).symm
          conv_lhs => rw [hdecomp]
          exact hPerZ s (Int.floor θ)
        let cand : Finset (Fin ts.length) :=
          Finset.univ.filter (fun k : Fin ts.length => t0 k ≤ s)
        have hCandNe : cand.Nonempty := by
          refine ⟨⟨0, hN_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          dsimp [t0]
          rw [hts0 hN_pos]
          exact hs0
        let i_star : Fin ts.length := cand.max' hCandNe
        have hi_lo : t0 i_star ≤ s :=
          (Finset.mem_filter.mp (Finset.max'_mem cand hCandNe)).2
        have hi_hi : s ≤ t1 i_star := by
          dsimp [t1]
          split_ifs with h
          · by_contra hgt
            have hle : t0 ⟨i_star.val + 1, h⟩ ≤ s := le_of_lt (not_le.mp hgt)
            have hmem : (⟨i_star.val + 1, h⟩ : Fin ts.length) ∈ cand :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
            have hmax := Finset.le_max' cand ⟨i_star.val + 1, h⟩ hmem
            change i_star.val + 1 ≤ i_star.val at hmax
            omega
          · exact le_of_lt hs1
        rw [hθ_eq, polyEdgeSet2D, Set.mem_iUnion]
        let ip : Fin P.length := ⟨i_star.val, hPlen.symm ▸ i_star.isLt⟩
        refine ⟨ip, ?_⟩
        rw [hEdgeImg ip]
        exact ⟨s, ⟨hi_lo, hi_hi⟩, rfl⟩
    have hEdgeInter : ∀ (i j : Fin P.length), i.val ≠ j.val →
        ∀ x : ℝ × ℝ,
          x ∈ segment ℝ (P[i.val]'i.isLt)
            (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) →
          x ∈ segment ℝ (P[j.val]'j.isLt)
            (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) →
          ((i.val + 1) % P.length = j.val ∧ x = P[j.val]'j.isLt) ∨
          ((j.val + 1) % P.length = i.val ∧ x = P[i.val]'i.isLt) := by
      intro i j hij x hxi hxj
      have hiN : i.val < ts.length := hFinCast i
      have hjN : j.val < ts.length := hFinCast j
      let i' : Fin ts.length := ⟨i.val, hiN⟩
      let j' : Fin ts.length := ⟨j.val, hjN⟩
      rw [hEdgeImg i] at hxi
      rw [hEdgeImg j] at hxj
      rcases hxi with ⟨si, ⟨hsi0, hsi1⟩, rfl⟩
      rcases hxj with ⟨sj, ⟨hsj0, hsj1⟩, hsj_eq⟩
      obtain ⟨ht0i_0, ht01_i, ht1i_1, hi_eq0, hi_eq1⟩ := ht_props i'
      obtain ⟨ht0j_0, ht01_j, ht1j_1, hj_eq0, hj_eq1⟩ := ht_props j'
      let rep : ℝ → ℝ := fun s => if s = 1 then 0 else s
      have hRepProps : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          rep s ∈ Set.Ico (0 : ℝ) 1 ∧ γ (rep s) = γ s := by
        intro s hs0 hs1
        dsimp [rep]
        split_ifs with hs
        · exact ⟨⟨le_rfl, zero_lt_one⟩, hs ▸ hγ10.symm⟩
        · exact ⟨⟨hs0, lt_of_le_of_ne hs1 hs⟩, rfl⟩
      obtain ⟨hri_mem, hri_γ⟩ := hRepProps si (by linarith) (by linarith)
      obtain ⟨hrj_mem, hrj_γ⟩ := hRepProps sj (by linarith) (by linarith)
      have hrep_eq : rep si = rep sj :=
        hInj hri_mem hrj_mem (by rw [hri_γ, hrj_γ, hsj_eq])
      rcases eq_or_lt_of_le hri_mem.1 with hu0 | hu_pos
      · have hri0 : rep si = 0 := hu0.symm
        have hrj0 : rep sj = 0 := hrep_eq ▸ hri0
        have hsi_cases : i.val = 0 ∨ i.val = ts.length - 1 := by
          dsimp [rep] at hri0
          split_ifs at hri0 with h1
          · exact Or.inr (hi_eq1.mp (by linarith))
          · exact Or.inl (hi_eq0.mp (by linarith))
        have hsj_cases : j.val = 0 ∨ j.val = ts.length - 1 := by
          dsimp [rep] at hrj0
          split_ifs at hrj0 with h1
          · exact Or.inr (hj_eq1.mp (by linarith))
          · exact Or.inl (hj_eq0.mp (by linarith))
        have hγsi_eq_P0 : γ si = P[0]'(hPlen.symm ▸ hN_pos) := by
          rw [← hri_γ, hri0]
          simp [P, hts0 hN_pos]
        rcases hsi_cases with hi0 | hiN1 <;> rcases hsj_cases with hj0 | hjN1
        · exact absurd (hi0.trans hj0.symm) hij
        · right
          have hmod_j : (j.val + 1) % P.length = i.val := by
            have hj1_eq : j.val + 1 = P.length := by omega
            rw [hj1_eq, Nat.mod_self, hi0]
          refine ⟨hmod_j, ?_⟩
          rw [hγsi_eq_P0]
          exact getElem_congr_idx hi0.symm
        · left
          have hmod_i : (i.val + 1) % P.length = j.val := by
            have hi1_eq : i.val + 1 = P.length := by omega
            rw [hi1_eq, Nat.mod_self, hj0]
          refine ⟨hmod_i, ?_⟩
          rw [hγsi_eq_P0]
          exact getElem_congr_idx hj0.symm
        · exact absurd (hiN1.trans hjN1.symm) hij
      · have hsi_ne1 : si ≠ 1 := by
          intro h1; dsimp [rep] at hu_pos; rw [if_pos h1] at hu_pos; linarith
        have hsj_ne1 : sj ≠ 1 := by
          intro h1; dsimp [rep] at hrep_eq hu_pos
          rw [if_pos h1] at hrep_eq; linarith
        have hsi_eq_sj : si = sj := by
          dsimp [rep] at hrep_eq
          rwa [if_neg hsi_ne1, if_neg hsj_ne1] at hrep_eq
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · left
          have hi1_lt : i.val + 1 < ts.length := by omega
          have ht1i_eq : t1 i' = ts[i.val + 1]'hi1_lt := dif_pos hi1_lt
          have hle_ts : ts[i.val + 1]'hi1_lt ≤ ts[j.val]'hjN :=
            hts_le (i.val + 1) j.val hjN (Nat.succ_le_of_lt hlt)
          have hts_eq : ts[i.val + 1]'hi1_lt = ts[j.val]'hjN := by
            dsimp [t0] at hsj0
            linarith
          have hidx_eq : i.val + 1 = j.val := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
            · exact heq
            · exfalso
              linarith [hts_lt (i.val + 1) j.val hjN hlt']
          have hsi_val : si = ts[j.val]'hjN := by
            dsimp [t0] at hsj0
            linarith
          have hmod_i : (i.val + 1) % P.length = j.val := by
            have hi1_P : i.val + 1 < P.length := by omega
            rw [Nat.mod_eq_of_lt hi1_P, hidx_eq]
          refine ⟨hmod_i, ?_⟩
          simp [P, hsi_val]
        · right
          have hj1_lt : j.val + 1 < ts.length := by omega
          have ht1j_eq : t1 j' = ts[j.val + 1]'hj1_lt := dif_pos hj1_lt
          have hle_ts : ts[j.val + 1]'hj1_lt ≤ ts[i.val]'hiN :=
            hts_le (j.val + 1) i.val hiN (Nat.succ_le_of_lt hgt)
          have hts_eq : ts[j.val + 1]'hj1_lt = ts[i.val]'hiN := by
            dsimp [t0] at hsi0
            linarith
          have hidx_eq : j.val + 1 = i.val := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
            · exact heq
            · exfalso
              linarith [hts_lt (j.val + 1) i.val hiN hlt']
          have hsi_val : si = ts[i.val]'hiN := by
            dsimp [t0] at hsi0
            linarith
          have hmod_j : (j.val + 1) % P.length = i.val := by
            have hj1_P : j.val + 1 < P.length := by omega
            rw [Nat.mod_eq_of_lt hj1_P, hidx_eq]
          refine ⟨hmod_j, ?_⟩
          simp [P, hsi_val]
    change IsSimplePoly2D P ∧ polyEdgeSet2D P = Set.range γ
    refine ⟨⟨hPlen_ge3, ?_, ?_, ?_⟩, hRangeEq⟩
    · intro i hEqP
      let j_val : ℕ := (i.val + 1) % P.length
      have hiN : i.val < ts.length := hFinCast i
      have hjN : j_val < ts.length := by
        have hjP : j_val < P.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        exact hPlen ▸ hjP
      have hij_ne : i.val ≠ j_val := by
        have hi_lt : i.val < P.length := i.isLt
        dsimp [j_val]
        by_cases h1 : i.val + 1 < P.length
        · rw [Nat.mod_eq_of_lt h1]; omega
        · have heq : i.val + 1 = P.length := by omega
          rw [heq, Nat.mod_self]; omega
      have hts_i_mem : ts[i.val]'hiN ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨(ht_props ⟨i.val, hiN⟩).1, hts_lt1 _ (List.getElem_mem _)⟩
      have hts_j_mem : ts[j_val]'hjN ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨(ht_props ⟨j_val, hjN⟩).1, hts_lt1 _ (List.getElem_mem _)⟩
      simp only [P, List.getElem_map] at hEqP
      have hts_eq : ts[i.val]'hiN = ts[j_val]'hjN := hInj hts_i_mem hts_j_mem hEqP
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · linarith [hts_lt i.val j_val hjN hlt]
      · linarith [hts_lt j_val i.val hiN hgt]
    · intro i x ⟨hxi, hxj⟩
      have hi_lt : i.val < P.length := i.isLt
      let j : Fin P.length := ⟨(i.val + 1) % P.length, Nat.mod_lt _ (Nat.zero_lt_of_lt hi_lt)⟩
      have hij_ne : i.val ≠ j.val := by
        change i.val ≠ (i.val + 1) % P.length
        by_cases h1 : i.val + 1 < P.length
        · rw [Nat.mod_eq_of_lt h1]; omega
        · have heq : i.val + 1 = P.length := by omega
          rw [heq, Nat.mod_self]; omega
      have hj1_mod : (j.val + 1) % P.length = (i.val + 2) % P.length := by
        dsimp [j]
        rw [Nat.mod_add_mod]
      have hj1_ne_i : (j.val + 1) % P.length ≠ i.val := by
        rw [hj1_mod]
        by_cases h2 : i.val + 2 < P.length
        · rw [Nat.mod_eq_of_lt h2]; omega
        · by_cases heq2 : i.val + 2 = P.length
          · rw [heq2, Nat.mod_self]; omega
          · have heq3 : i.val + 2 = 1 + P.length := by omega
            rw [heq3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hxj' : x ∈ segment ℝ (P[j.val]'j.isLt)
          (P[(j.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
        convert hxj using 2
        exact getElem_congr_idx hj1_mod
      rcases hEdgeInter i j hij_ne x hxi hxj' with ⟨_, hx_eq⟩ | ⟨hbad, _⟩
      · exact Set.mem_singleton_iff.mpr hx_eq
      · exact absurd hbad hj1_ne_i
    · intro i j hij hi1 hj1
      rw [Set.disjoint_left]
      intro x hxi hxj
      rcases hEdgeInter i j hij x hxi hxj with ⟨hc1, _⟩ | ⟨hc2, _⟩
      · exact hi1 hc1
      · exact hj1 hc2

  
  
  
  have hS4 : ∀ (f : ℝ → ℝ × ℝ) (k : ℤ) (ts : List ℝ),
      1 ≤ ts.length →
      (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) →
      (∀ t : ℝ, |(f t).2| < 1 / 16) →
      f 1 = ((f 0).1 + (k : ℝ), (f 0).2) →
      (∀ i : Fin ts.length,
        let t₀ := ts[i.val]'i.isLt
        let t₁ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
        ∃ m : ℤ,
          (m : ℝ) / 4 ≤ (f t₀).1 ∧ (f t₀).1 ≤ ((m : ℝ) + 1) / 4 ∧
          (m : ℝ) / 4 ≤ (f t₁).1 ∧ (f t₁).1 ≤ ((m : ℝ) + 1) / 4) →
      wRay (ts.map (fun t => omega2D (f t))) (0, 0) = k := by
    let ψ₀ : ℝ → ℤ := fun θ => -Int.floor (1 / 8 - θ)
    have hψ_shift : ∀ (θ : ℝ) (c : ℤ), ψ₀ (θ + (c : ℝ)) = ψ₀ θ + c := by
      intro θ c
      dsimp only [ψ₀]
      have hsub : (1 / 8 : ℝ) - (θ + (c : ℝ)) = (1 / 8 - θ) - (c : ℝ) := by ring
      rw [hsub, Int.floor_sub_intCast]
      omega
    have hψ_neg1 : ∀ τ : ℝ, 1 / 8 < τ → τ ≤ 1 → ψ₀ τ = 1 := by
      intro τ hlo hhi
      dsimp only [ψ₀]
      have hfl : Int.floor (1 / 8 - τ) = -1 := by
        rw [Int.floor_eq_iff]
        exact ⟨by norm_num; linarith, by norm_num; linarith⟩
      omega
    have hψ_zero : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 / 8 → ψ₀ τ = 0 := by
      intro τ hlo hhi
      dsimp only [ψ₀]
      have hfl : Int.floor (1 / 8 - τ) = 0 := by
        rw [Int.floor_eq_iff]
        exact ⟨by norm_num; linarith, by norm_num; linarith⟩
      omega
    have hQtrCross : ∀ (m : ℤ) (qa qb : ℝ × ℝ),
        |qa.2| < 1 / 16 → |qb.2| < 1 / 16 →
        (m : ℝ) / 4 ≤ qa.1 → qa.1 ≤ ((m : ℝ) + 1) / 4 →
        (m : ℝ) / 4 ≤ qb.1 → qb.1 ≤ ((m : ℝ) + 1) / 4 →
        edgeCrossInt (omega2D qa) (omega2D qb) (0, 0) = ψ₀ qb.1 - ψ₀ qa.1 := by
      intro m qa qb hqa2 hqb2 ha_lo ha_hi hb_lo hb_hi
      have hωa := hQtr m qa hqa2 ha_lo ha_hi
      have hωb := hQtr m qb hqb2 hb_lo hb_hi
      dsimp only at hωa hωb
      let τa : ℝ := qa.1 - ((m / 4 : ℤ) : ℝ)
      let τb : ℝ := qb.1 - ((m / 4 : ℤ) : ℝ)
      let ρa : ℝ := 3 / 2 + (8 / 3) * qa.2
      let ρb : ℝ := 3 / 2 + (8 / 3) * qb.2
      have hρa_pos : 4 / 3 < ρa := (hRhoBounds qa.2 hqa2).1
      have hρb_pos : 4 / 3 < ρb := (hRhoBounds qb.2 hqb2).1
      have hρa_1 : 1 < ρa := by linarith
      have hρb_1 : 1 < ρb := by linarith
      have hm_decomp : 4 * (m / 4) + m % 4 = m := Int.mul_ediv_add_emod m 4
      have hm_real : (m : ℝ) = 4 * ((m / 4 : ℤ) : ℝ) + ((m % 4 : ℤ) : ℝ) := by
        exact_mod_cast hm_decomp.symm
      have hr0 : 0 ≤ m % 4 := Int.emod_nonneg m (by norm_num)
      have hr4 : m % 4 < 4 := Int.emod_lt_of_pos m (by norm_num)
      have hτa_lo : ((m % 4 : ℤ) : ℝ) / 4 ≤ τa := by dsimp [τa]; linarith
      have hτa_hi : τa ≤ (((m % 4 : ℤ) : ℝ) + 1) / 4 := by dsimp [τa]; linarith
      have hτb_lo : ((m % 4 : ℤ) : ℝ) / 4 ≤ τb := by dsimp [τb]; linarith
      have hτb_hi : τb ≤ (((m % 4 : ℤ) : ℝ) + 1) / 4 := by dsimp [τb]; linarith
      have hψ_diff : ψ₀ qb.1 - ψ₀ qa.1 = ψ₀ τb - ψ₀ τa := by
        have hqa_eq : qa.1 = τa + ((m / 4 : ℤ) : ℝ) := by dsimp [τa]; ring
        have hqb_eq : qb.1 = τb + ((m / 4 : ℤ) : ℝ) := by dsimp [τb]; ring
        rw [hqa_eq, hqb_eq, hψ_shift, hψ_shift]
        omega
      rw [hψ_diff, hωa, hωb]
      have hr_cases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hr_cases with hr | hr | hr | hr
      · simp only [hr, ↓reduceIte]
        have ha0 : (0 : ℝ) ≤ τa := by rw [hr] at hτa_lo; norm_num at hτa_lo; exact hτa_lo
        have ha1 : τa ≤ 1 / 4 := by rw [hr] at hτa_hi; norm_num at hτa_hi; exact hτa_hi
        have hb0 : (0 : ℝ) ≤ τb := by rw [hr] at hτb_lo; norm_num at hτb_lo; exact hτb_lo
        have hb1 : τb ≤ 1 / 4 := by rw [hr] at hτb_hi; norm_num at hτb_hi; exact hτb_hi
        have hSignY : ∀ (τ ρ : ℝ), 1 < ρ → 0 ≤ τ → τ ≤ 1 / 4 →
            (τ ≤ 1 / 8 → 2 * trapCoord (-1 + 8 * τ) (ρ / 2) ≤ 0) ∧
            (1 / 8 < τ → 0 < 2 * trapCoord (-1 + 8 * τ) (ρ / 2)) := by
          intro τ ρ hρ1 h0 h1
          let u : ℝ := -1 + 8 * τ
          refine ⟨?_, ?_⟩
          · intro hle
            have hu0 : u ≤ 0 := by dsimp [u]; linarith
            rcases le_total u (-(ρ - 1)) with hA | hA
            · rw [((hTrapCases u ρ hρ1).1 hA).2]; linarith
            · rw [((hTrapCases u ρ hρ1).2.1 hA (by linarith)).2]; linarith
          · intro hgt
            have hu0 : 0 < u := by dsimp [u]; linarith
            rcases le_total u (ρ - 1) with hB | hC
            · rw [((hTrapCases u ρ hρ1).2.1 (by linarith) hB).2]; linarith
            · rw [((hTrapCases u ρ hρ1).2.2 hC).2]; linarith
        let ya : ℝ := 2 * trapCoord (-1 + 8 * τa) (ρa / 2)
        let yb : ℝ := 2 * trapCoord (-1 + 8 * τb) (ρb / 2)
        change edgeCrossInt (ρa, ya) (ρb, yb) (0, 0) = ψ₀ τb - ψ₀ τa
        by_cases ca : τa ≤ 1 / 8 <;> by_cases cb : τb ≤ 1 / 8
        · have hya : ya ≤ 0 := (hSignY τa ρa hρa_1 ha0 ha1).1 ca
          have hyb : yb ≤ 0 := (hSignY τb ρb hρb_1 hb0 hb1).1 cb
          rw [hψ_zero τa ha0 ca, hψ_zero τb hb0 cb]
          unfold edgeCrossInt; dsimp only
          rw [if_neg (fun ⟨_, h⟩ => by linarith), if_neg (fun ⟨_, h⟩ => by linarith)]; norm_num
        · have hya : ya ≤ 0 := (hSignY τa ρa hρa_1 ha0 ha1).1 ca
          have hyb : 0 < yb := (hSignY τb ρb hρb_1 hb0 hb1).2 (not_le.mp cb)
          rw [hψ_zero τa ha0 ca, hψ_neg1 τb (not_le.mp cb) (by linarith)]
          unfold edgeCrossInt; dsimp only
          rw [if_pos ⟨hya, hyb⟩, if_pos (by nlinarith)]; norm_num
        · have hya : 0 < ya := (hSignY τa ρa hρa_1 ha0 ha1).2 (not_le.mp ca)
          have hyb : yb ≤ 0 := (hSignY τb ρb hρb_1 hb0 hb1).1 cb
          rw [hψ_neg1 τa (not_le.mp ca) (by linarith), hψ_zero τb hb0 cb]
          unfold edgeCrossInt; dsimp only
          rw [if_neg (fun ⟨h, _⟩ => by linarith), if_pos ⟨hyb, hya⟩, if_pos (by nlinarith)]; norm_num
        · have hya : 0 < ya := (hSignY τa ρa hρa_1 ha0 ha1).2 (not_le.mp ca)
          have hyb : 0 < yb := (hSignY τb ρb hρb_1 hb0 hb1).2 (not_le.mp cb)
          rw [hψ_neg1 τa (not_le.mp ca) (by linarith), hψ_neg1 τb (not_le.mp cb) (by linarith)]
          unfold edgeCrossInt; dsimp only
          rw [if_neg (fun ⟨h, _⟩ => by linarith), if_neg (fun ⟨h, _⟩ => by linarith)]; norm_num
      · rw [if_neg (by omega), if_pos hr, if_neg (by omega), if_pos hr]
        have ha0 : (1 / 4 : ℝ) ≤ τa := by rw [hr] at hτa_lo; norm_num at hτa_lo; exact hτa_lo
        have ha1 : τa ≤ 1 / 2 := by rw [hr] at hτa_hi; norm_num at hτa_hi; exact hτa_hi
        have hb0 : (1 / 4 : ℝ) ≤ τb := by rw [hr] at hτb_lo; norm_num at hτb_lo; exact hτb_lo
        have hb1 : τb ≤ 1 / 2 := by rw [hr] at hτb_hi; norm_num at hτb_hi; exact hτb_hi
        rw [hψ_neg1 τa (by linarith) (by linarith), hψ_neg1 τb (by linarith) (by linarith)]
        dsimp [ρa, ρb] at hρa_pos hρb_pos
        unfold edgeCrossInt; dsimp only
        rw [if_neg (fun ⟨h, _⟩ => by linarith), if_neg (fun ⟨h, _⟩ => by linarith)]; norm_num
      · rw [if_neg (by omega), if_neg (by omega), if_pos hr,
            if_neg (by omega), if_neg (by omega), if_pos hr]
        have ha0 : (1 / 2 : ℝ) ≤ τa := by rw [hr] at hτa_lo; norm_num at hτa_lo; exact hτa_lo
        have ha1 : τa ≤ 3 / 4 := by rw [hr] at hτa_hi; norm_num at hτa_hi; exact hτa_hi
        have hb0 : (1 / 2 : ℝ) ≤ τb := by rw [hr] at hτb_lo; norm_num at hτb_lo; exact hτb_lo
        have hb1 : τb ≤ 3 / 4 := by rw [hr] at hτb_hi; norm_num at hτb_hi; exact hτb_hi
        rw [hψ_neg1 τa (by linarith) (by linarith), hψ_neg1 τb (by linarith) (by linarith)]
        let ya : ℝ := 2 * trapCoord (5 - 8 * τa) (ρa / 2)
        let yb : ℝ := 2 * trapCoord (5 - 8 * τb) (ρb / 2)
        change edgeCrossInt (-ρa, ya) (-ρb, yb) (0, 0) = 1 - 1
        unfold edgeCrossInt; dsimp only
        split_ifs with c1 c2 c3 c4 <;> try omega
        · exfalso; nlinarith [c1.1, c1.2]
        · exfalso; nlinarith [c3.1, c3.2]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have ha0 : (3 / 4 : ℝ) ≤ τa := by rw [hr] at hτa_lo; norm_num at hτa_lo; exact hτa_lo
        have ha1 : τa ≤ 1 := by rw [hr] at hτa_hi; norm_num at hτa_hi; exact hτa_hi
        have hb0 : (3 / 4 : ℝ) ≤ τb := by rw [hr] at hτb_lo; norm_num at hτb_lo; exact hτb_lo
        have hb1 : τb ≤ 1 := by rw [hr] at hτb_hi; norm_num at hτb_hi; exact hτb_hi
        rw [hψ_neg1 τa (by linarith) ha1, hψ_neg1 τb (by linarith) hb1]
        dsimp [ρa, ρb] at hρa_pos hρb_pos
        unfold edgeCrossInt; dsimp only
        rw [if_neg (fun ⟨_, h⟩ => by linarith), if_neg (fun ⟨_, h⟩ => by linarith)]; norm_num
    intro f k ts hlen1 hts0 hBound_f hShift_f hQtr_ts
    let N : ℕ := ts.length
    have hN_pos : 0 < N := by dsimp [N]; omega
    let P : List (ℝ × ℝ) := ts.map (fun t => omega2D (f t))
    have hPlen : P.length = N := List.length_map _
    let T : ℕ → ℝ := fun j => if h : j < N then ts[j]'h else 1
    let Φ : ℕ → ℤ := fun j => ψ₀ (f (T j)).1
    have hTerm : ∀ i : Fin P.length,
        edgeCrossInt (P[i.val]'i.isLt)
          (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (0, 0) =
        Φ (i.val + 1) - Φ i.val := by
      intro i
      have hiN : i.val < N := hPlen ▸ i.isLt
      obtain ⟨m, hm0_lo, hm0_hi, hm1_lo, hm1_hi⟩ := hQtr_ts ⟨i.val, hiN⟩
      have hPi : P[i.val]'i.isLt = omega2D (f (T i.val)) := by
        dsimp only [P, T]
        rw [List.getElem_map, dif_pos hiN]
      have hPnext : P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          omega2D (f (T (i.val + 1))) := by
        dsimp only [P, T]
        rw [List.getElem_map]
        simp only [List.length_map]
        by_cases h1 : i.val + 1 < N
        · have hmod : (i.val + 1) % ts.length = i.val + 1 := Nat.mod_eq_of_lt h1
          rw [dif_pos h1]
          congr 2
          exact getElem_congr_idx hmod
        · have heqN : i.val + 1 = ts.length := by dsimp [N] at hiN h1; omega
          have hmod : (i.val + 1) % ts.length = 0 := by rw [heqN, Nat.mod_self]
          rw [dif_neg h1, hShift_f]
          have hget0 : ts[(i.val + 1) % ts.length]'(Nat.mod_lt _ hN_pos) = 0 := by
            rw [getElem_congr_idx hmod]
            exact hts0 hN_pos
          rw [hget0]
          exact ((hPer (f 0) k).1).symm
      have hTi : T i.val = ts[i.val]'hiN := dif_pos hiN
      have hTi1 : T (i.val + 1) = if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1 := rfl
      rw [hPi, hPnext]
      dsimp only [Φ]
      rw [hTi, hTi1]
      exact hQtrCross m _ _ (hBound_f _) (hBound_f _) hm0_lo hm0_hi hm1_lo hm1_hi
    unfold wRay
    change ((List.finRange P.length).map (fun i =>
      edgeCrossInt (P[i.val]'i.isLt)
        (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (0, 0))).sum = k
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    have hSumEq : (∑ i : Fin P.length,
        edgeCrossInt (P[i.val]'i.isLt)
          (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (0, 0)) =
        ∑ i : Fin P.length, (Φ (i.val + 1) - Φ i.val) :=
      Finset.sum_congr rfl (fun i _ => hTerm i)
    rw [hSumEq, Fin.sum_univ_eq_sum_range (fun j => Φ (j + 1) - Φ j) P.length,
      Finset.sum_range_sub Φ P.length, hPlen]
    have hT0 : T 0 = 0 := by dsimp [T]; rw [dif_pos hN_pos]; exact hts0 hN_pos
    have hTN : T N = 1 := by dsimp [T]; exact dif_neg (lt_irrefl N)
    dsimp only [Φ]
    rw [hTN, hT0, hShift_f, hψ_shift (f 0).1 k]
    omega

  
  
  
  intro F k z₁ z₂ hz₁ hz₂ hPA hShift hBound hProjInj
  obtain ⟨ts, hts_len, hts_0, hts_lt, hts_lt1, hSegs⟩ :=
    hS2 F z₁ z₂ hz₁ hz₂ hPA hBound
  have hSliceProps : ∀ z₀ : ℝ, |z₀| ≤ 1 →
      (∀ θ : ℝ, omega2D (F (θ + 1, z₀)) = omega2D (F (θ, z₀))) ∧
      Set.InjOn (fun θ : ℝ => omega2D (F (θ, z₀))) (Set.Ico (0 : ℝ) 1) ∧
      (0, 0) ∉ Set.range (fun θ : ℝ => omega2D (F (θ, z₀))) := by
    intro z₀ hz₀
    refine ⟨?_, ?_, ?_⟩
    · intro θ
      rw [hShift θ z₀]
      exact (hPer (F (θ, z₀)) k).1
    · intro s₁ hs₁ s₂ hs₂ hEq
      obtain ⟨hz_eq, m, hm_eq⟩ :=
        hInj (F (s₁, z₀)) (F (s₂, z₀)) (hBound s₁ z₀ hz₀) (hBound s₂ z₀ hz₀) hEq
      have hSqEq : sqPerimParam 1 (8 * (F (s₁, z₀)).1) = sqPerimParam 1 (8 * (F (s₂, z₀)).1) := by
        rw [hm_eq]
        exact (hPer (F (s₂, z₀)) m).2
      have hPairEq : (sqPerimParam 1 (8 * (F (s₁, z₀)).1), (F (s₁, z₀)).2) =
          (sqPerimParam 1 (8 * (F (s₂, z₀)).1), (F (s₂, z₀)).2) :=
        Prod.ext hSqEq hz_eq
      have hq1 : (s₁, z₀) ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := ⟨hs₁, abs_le.mp hz₀⟩
      have hq2 : (s₂, z₀) ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := ⟨hs₂, abs_le.mp hz₀⟩
      exact congrArg Prod.fst (hProjInj hq1 hq2 hPairEq)
    · rintro ⟨θ, h00⟩
      dsimp only at h00
      have hN := hNorm (F (θ, z₀)) (hBound θ z₀ hz₀)
      rw [h00] at hN
      dsimp only at hN
      simp only [abs_zero, max_self] at hN
      have hb := (abs_lt.mp (hBound θ z₀ hz₀)).1
      linarith
  obtain ⟨hPer1, hInj1, hNot0_1⟩ := hSliceProps z₁ hz₁
  obtain ⟨hPer2, hInj2, hNot0_2⟩ := hSliceProps z₂ hz₂
  obtain ⟨hSimp1, hEdge1⟩ := hS3 (fun θ => omega2D (F (θ, z₁))) ts
    hPer1 hInj1 hts_len hts_0 hts_lt hts_lt1 (fun i α hα => ((hSegs i).2.2 α hα).1)
  obtain ⟨hSimp2, hEdge2⟩ := hS3 (fun θ => omega2D (F (θ, z₂))) ts
    hPer2 hInj2 hts_len hts_0 hts_lt hts_lt1 (fun i α hα => ((hSegs i).2.2 α hα).2)
  have hw1 : wRay (ts.map (fun t => omega2D (F (t, z₁)))) (0, 0) = k :=
    hS4 (fun t => F (t, z₁)) k ts (by omega) hts_0
      (fun t => hBound t z₁ hz₁) (by simpa using hShift 0 z₁) (fun i => (hSegs i).1)
  have hw2 : wRay (ts.map (fun t => omega2D (F (t, z₂)))) (0, 0) = k :=
    hS4 (fun t => F (t, z₂)) k ts (by omega) hts_0
      (fun t => hBound t z₂ hz₂) (by simpa using hShift 0 z₂) (fun i => (hSegs i).2.1)
  refine ⟨hCont, hInj, ts, hts_len, hts_0, hts_lt, hts_lt1,
    hSimp1, hSimp2, hEdge1, hEdge2,
    by rw [hEdge1]; exact hNot0_1,
    by rw [hEdge2]; exact hNot0_2,
    fun i α hα => (hSegs i).2.2 α hα, hw1, hw2⟩


theorem waist_band_lex_max_jordan_separation : WindingEngineSpec →
    MeistersParabolaProp →
    ∀ (G : ℝ × ℝ → ℝ × ℝ) (P_neg P_pos : List (ℝ × ℝ)),
      ContinuousOn G (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) →
      (∀ θ₁ θ₂ : ℝ, ∀ ζ₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ ζ₂ ∈ Set.Icc (-1 : ℝ) 1,
        G (θ₁, ζ₁) = G (θ₂, ζ₂) → ζ₁ = ζ₂) →
      IsSimplePoly2D P_neg →
      IsSimplePoly2D P_pos →
      polyEdgeSet2D P_neg = Set.range (fun θ : ℝ => G (θ, -1)) →
      polyEdgeSet2D P_pos = Set.range (fun θ : ℝ => G (θ, 1)) →
      (0, 0) ∉ polyEdgeSet2D P_neg →
      (0, 0) ∉ polyEdgeSet2D P_pos →
      wRay P_neg (0, 0) = 1 →
      wRay P_pos (0, 0) = 1 →
      ∃ ε₂ : ℝ,
        (ε₂ = 1 ∨ ε₂ = -1) ∧
        let P_lo := if ε₂ = 1 then P_neg else P_pos
        let P_hi := if ε₂ = 1 then P_pos else P_neg
        (∀ x ∈ polyEdgeSet2D P_lo, wRay P_hi x = 1) ∧
        (∀ x ∈ polyEdgeSet2D P_hi, wRay P_lo x = 0) ∧
        (∀ θ : ℝ, ∀ ζ ∈ Set.Ioo (-1 : ℝ) 1,
          G (θ, ζ) ∉ polyEdgeSet2D P_lo ∧
          G (θ, ζ) ∉ polyEdgeSet2D P_hi ∧
          wRay P_lo (G (θ, ζ)) = 0 ∧
          wRay P_hi (G (θ, ζ)) = 1) :=
by
  intro hWind hMeisters G P_neg P_pos hCont_G hSep_G hSimp_neg hSimp_pos
    hEdge_neg hEdge_pos h0_not_neg h0_not_pos hwRay_neg hwRay_pos

  
  have hVertMem : ∀ {Q : List (ℝ × ℝ)} {b : ℝ × ℝ}, b ∈ Q → b ∈ polyEdgeSet2D Q := by
    intro Q b hb
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hb
    rw [← hEq]
    let idx : Fin Q.length := ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨idx, left_mem_segment ℝ (Q[idx.val]'idx.isLt)
      (Q[(idx.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)))⟩

  have hMaxFst : ∀ (L : List (ℝ × ℝ)), L ≠ [] → ∃ b ∈ L, ∀ p ∈ L, p.1 ≤ b.1 := by
    intro L
    induction L with
    | nil =>
      intro hL
      exact absurd rfl hL
    | cons a tl ih =>
      intro _
      by_cases htl : tl = []
      · refine ⟨a, List.mem_cons.mpr (Or.inl rfl), ?_⟩
        intro p hp
        rw [htl] at hp
        rcases List.mem_cons.mp hp with rfl | hnil
        · exact le_rfl
        · exact absurd hnil List.not_mem_nil
      · obtain ⟨b₀, hb₀_mem, hb₀_le⟩ := ih htl
        rcases le_total b₀.1 a.1 with hba | hab
        · refine ⟨a, List.mem_cons.mpr (Or.inl rfl), ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hptl
          · exact le_rfl
          · exact le_trans (hb₀_le p hptl) hba
        · refine ⟨b₀, List.mem_cons.mpr (Or.inr hb₀_mem), ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hptl
          · exact hab
          · exact hb₀_le p hptl

  have hEdgeCrossZero : ∀ (a c x : ℝ × ℝ), a.1 ≤ x.1 → c.1 ≤ x.1 → edgeCrossInt a c x = 0 := by
    intro a c x hax hcx
    unfold edgeCrossInt
    split_ifs with h1 h2 h3 h4
    · exfalso
      have hid : (x.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (x.2 - a.2) =
          (x.1 - a.1) * (c.2 - x.2) + (x.1 - c.1) * (x.2 - a.2) := by ring
      have hnn1 : 0 ≤ (x.1 - a.1) * (c.2 - x.2) :=
        mul_nonneg (by linarith) (by linarith [h1.2])
      have hnn2 : 0 ≤ (x.1 - c.1) * (x.2 - a.2) :=
        mul_nonneg (by linarith) (by linarith [h1.1])
      linarith
    · rfl
    · exfalso
      have hid : (x.1 - c.1) * (a.2 - c.2) - (a.1 - c.1) * (x.2 - c.2) =
          (x.1 - c.1) * (a.2 - x.2) + (x.1 - a.1) * (x.2 - c.2) := by ring
      have hnn1 : 0 ≤ (x.1 - c.1) * (a.2 - x.2) :=
        mul_nonneg (by linarith) (by linarith [h3.2])
      have hnn2 : 0 ≤ (x.1 - a.1) * (x.2 - c.2) :=
        mul_nonneg (by linarith) (by linarith [h3.1])
      linarith
    · rfl
    · rfl

  have hWRayZero : ∀ (Q : List (ℝ × ℝ)) (b : ℝ × ℝ),
      (∀ p ∈ Q, p.1 ≤ b.1) → wRay Q b = 0 := by
    intro Q b hBound
    unfold wRay
    apply List.sum_eq_zero
    intro z hz
    rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
    exact hEdgeCrossZero _ _ b
      (hBound _ (List.getElem_mem _))
      (hBound _ (List.getElem_mem _))

  
  have hClosedTri : ∀ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsClosed (triHull2D u) := by
    intro u
    unfold triHull2D
    exact ((((Set.finite_singleton u.2.2).insert u.2.1).insert u.1).isCompact_convexHull ℝ).isClosed

  have hPreconnPara : ∀ (Q : List (ℝ × ℝ))
      (tris uTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → ℝ × ℝ),
      ParabolaHomeoData Q tris uTris Φ →
      IsPreconnected (⋃ t ∈ tris, triHull2D t) := by
    intro Q tris uTris Φ hPara
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ parabolaPoly Q.length}
    let D : Set (ℝ × ℝ) := ⋃ t ∈ tris, triHull2D t
    have huLen : uTris.length = tris.length := hPara.1
    have huUnion : (⋃ u ∈ uTris, triHull2D u) = convC := hPara.2.1
    have hBij : Set.BijOn Φ convC D := hPara.2.2.2.2.1
    have hTriAff := hPara.2.2.2.2.2.2.1
    have hContTri : ∀ u ∈ uTris, ContinuousOn Φ (triHull2D u) := by
      intro u hu
      obtain ⟨k_val, hk_u, hEq_u⟩ := List.mem_iff_getElem.mp hu
      have hk_t : k_val < tris.length := huLen ▸ hk_u
      let k : Fin tris.length := ⟨k_val, hk_t⟩
      obtain ⟨_, m00, m01, m10, m11, b0, b1, _, hAffEq⟩ := hTriAff k hk_u
      change ∀ p ∈ triHull2D (uTris[k_val]'hk_u),
        Φ p = (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1) at hAffEq
      rw [hEq_u] at hAffEq
      let aff : ℝ × ℝ → ℝ × ℝ :=
        fun p => (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)
      have hContAff : Continuous aff :=
        (((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).add continuous_const).prodMk
        (((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).add continuous_const)
      exact hContAff.continuousOn.congr (fun p hp => hAffEq p hp)
    have hUnionCont : ∀ (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        (∀ u ∈ L, ContinuousOn Φ (triHull2D u)) →
        IsClosed (⋃ u ∈ L, triHull2D u) ∧ ContinuousOn Φ (⋃ u ∈ L, triHull2D u) := by
      intro L
      induction L with
      | nil =>
        intro _
        have hEmpty : (⋃ u ∈ ([] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))), triHull2D u) = ∅ := by
          simp
        rw [hEmpty]
        exact ⟨isClosed_empty, continuousOn_empty Φ⟩
      | cons u₀ tl ih =>
        intro hL
        have hCons : (⋃ u ∈ u₀ :: tl, triHull2D u) =
            triHull2D u₀ ∪ (⋃ u ∈ tl, triHull2D u) := by
          ext p
          simp [List.mem_cons]
        rw [hCons]
        obtain ⟨hCl_tl, hCont_tl⟩ := ih (fun u hu => hL u (List.mem_cons.mpr (Or.inr hu)))
        have hCl_u0 : IsClosed (triHull2D u₀) := hClosedTri u₀
        have hCont_u0 : ContinuousOn Φ (triHull2D u₀) :=
          hL u₀ (List.mem_cons.mpr (Or.inl rfl))
        exact ⟨hCl_u0.union hCl_tl,
          hCont_u0.union_of_isClosed hCont_tl hCl_u0 hCl_tl⟩
    have hContConvC : ContinuousOn Φ convC := by
      rw [← huUnion]
      exact (hUnionCont uTris hContTri).2
    have hPreConvC : IsPreconnected convC :=
      (convex_convexHull ℝ {p | p ∈ parabolaPoly Q.length}).isPreconnected
    have hPreImg : IsPreconnected (Φ '' convC) :=
      hPreConvC.image Φ hContConvC
    rwa [hBij.image_eq] at hPreImg

  
  have hSegPos : ∀ ζ t : ℝ, ζ ∈ Set.Ioo (-1 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      (1 - t) * ζ + t * 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ (1 - t) * ζ + t * 1 ≠ -1 := by
    intro ζ t hζ ht
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have hlo : -1 ≤ (1 - t) * ζ + t * 1 := by
      have : (1 - t) * (-1) ≤ (1 - t) * ζ := mul_le_mul_of_nonneg_left (le_of_lt hζ.1) h1t
      linarith [ht.1]
    have hhi : (1 - t) * ζ + t * 1 ≤ 1 := by
      have : (1 - t) * ζ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left (le_of_lt hζ.2) h1t
      linarith
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hpos : 0 < (1 - t) * (ζ + 1) := mul_pos (by linarith) (by linarith [hζ.1])
      linarith [ht.1]
    · linarith

  have hSegNeg : ∀ ζ t : ℝ, ζ ∈ Set.Ioo (-1 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      (1 - t) * ζ + t * (-1) ∈ Set.Icc (-1 : ℝ) 1 ∧ (1 - t) * ζ + t * (-1) ≠ 1 := by
    intro ζ t hζ ht
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have hlo : -1 ≤ (1 - t) * ζ + t * (-1) := by
      have : (1 - t) * (-1) ≤ (1 - t) * ζ := mul_le_mul_of_nonneg_left (le_of_lt hζ.1) h1t
      linarith
    have hhi : (1 - t) * ζ + t * (-1) ≤ 1 := by
      have : (1 - t) * ζ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left (le_of_lt hζ.2) h1t
      linarith [ht.1]
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hneg : (1 - t) * (ζ - 1) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith [hζ.2])
      linarith [ht.1]
    · linarith

  have hNe_neg : P_neg ≠ [] := by
    intro h
    have h3 : 3 ≤ P_neg.length := hSimp_neg.1
    rw [h] at h3
    norm_num at h3
  have hNe_pos : P_pos ≠ [] := by
    intro h
    have h3 : 3 ≤ P_pos.length := hSimp_pos.1
    rw [h] at h3
    norm_num at h3

  obtain ⟨b_neg, hb_neg_mem, hb_neg_max⟩ := hMaxFst P_neg hNe_neg
  obtain ⟨b_pos, hb_pos_mem, hb_pos_max⟩ := hMaxFst P_pos hNe_pos

  let ε₂ : ℝ := if b_neg.1 ≤ b_pos.1 then 1 else -1
  let P_lo : List (ℝ × ℝ) := if ε₂ = 1 then P_neg else P_pos
  let P_hi : List (ℝ × ℝ) := if ε₂ = 1 then P_pos else P_neg
  let ζ_lo : ℝ := -ε₂
  let ζ_hi : ℝ := ε₂
  let b_hi : ℝ × ℝ := if ε₂ = 1 then b_pos else b_neg

  have hInv :
      (ε₂ = 1 ∨ ε₂ = -1) ∧
      ζ_lo ∈ Set.Icc (-1 : ℝ) 1 ∧
      ζ_hi ∈ Set.Icc (-1 : ℝ) 1 ∧
      ζ_lo ≠ ζ_hi ∧
      (∀ ζ ∈ Set.Ioo (-1 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) * ζ + t * ζ_hi ∈ Set.Icc (-1 : ℝ) 1 ∧ (1 - t) * ζ + t * ζ_hi ≠ ζ_lo) ∧
        ((1 - t) * ζ + t * ζ_lo ∈ Set.Icc (-1 : ℝ) 1 ∧ (1 - t) * ζ + t * ζ_lo ≠ ζ_hi)) ∧
      IsSimplePoly2D P_lo ∧
      IsSimplePoly2D P_hi ∧
      polyEdgeSet2D P_lo = Set.range (fun θ : ℝ => G (θ, ζ_lo)) ∧
      polyEdgeSet2D P_hi = Set.range (fun θ : ℝ => G (θ, ζ_hi)) ∧
      (0, 0) ∉ polyEdgeSet2D P_lo ∧
      (0, 0) ∉ polyEdgeSet2D P_hi ∧
      wRay P_lo (0, 0) = 1 ∧
      wRay P_hi (0, 0) = 1 ∧
      b_hi ∈ P_hi ∧
      (∀ p ∈ P_lo, p.1 ≤ b_hi.1) := by
    by_cases hle : b_neg.1 ≤ b_pos.1
    · have hε1 : ε₂ = 1 := ite_eq_left hle
      have hPlo : P_lo = P_neg := ite_eq_left hε1
      have hPhi : P_hi = P_pos := ite_eq_left hε1
      have hζlo : ζ_lo = -1 := by dsimp only [ζ_lo]; rw [hε1]
      have hζhi : ζ_hi = 1 := hε1
      have hbhi : b_hi = b_pos := ite_eq_left hε1
      rw [hPlo, hPhi, hζlo, hζhi, hbhi]
      refine ⟨Or.inl hε1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
        fun ζ hζ t ht => ⟨hSegPos ζ t hζ ht, hSegNeg ζ t hζ ht⟩,
        hSimp_neg, hSimp_pos, hEdge_neg, hEdge_pos, h0_not_neg, h0_not_pos,
        hwRay_neg, hwRay_pos, hb_pos_mem, ?_⟩
      intro p hp
      exact le_trans (hb_neg_max p hp) hle
    · have hε_neg1 : ε₂ = -1 := ite_eq_right hle
      have hne1 : ε₂ ≠ 1 := by rw [hε_neg1]; norm_num
      have hPlo : P_lo = P_pos := ite_eq_right hne1
      have hPhi : P_hi = P_neg := ite_eq_right hne1
      have hζlo : ζ_lo = 1 := by dsimp only [ζ_lo]; rw [hε_neg1]; ring
      have hζhi : ζ_hi = -1 := hε_neg1
      have hbhi : b_hi = b_neg := ite_eq_right hne1
      rw [hPlo, hPhi, hζlo, hζhi, hbhi]
      refine ⟨Or.inr hε_neg1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
        fun ζ hζ t ht => ⟨hSegNeg ζ t hζ ht, hSegPos ζ t hζ ht⟩,
        hSimp_pos, hSimp_neg, hEdge_pos, hEdge_neg, h0_not_pos, h0_not_neg,
        hwRay_pos, hwRay_neg, hb_neg_mem, ?_⟩
      intro p hp
      exact le_trans (hb_pos_max p hp) (le_of_lt (not_le.mp hle))

  obtain ⟨hε₂, hζ_lo_mem, hζ_hi_mem, hζ_ne, hRaySeg, hSimp_lo, hSimp_hi,
    hEdge_lo, hEdge_hi, h0_not_lo, h0_not_hi, hwRay_lo0, hwRay_hi0,
    hb_hi_mem, hb_hi_bound⟩ := hInv

  have hDisj_edges : Disjoint (polyEdgeSet2D P_lo) (polyEdgeSet2D P_hi) := by
    rw [Set.disjoint_left]
    intro x hx_lo hx_hi
    rw [hEdge_lo] at hx_lo
    rw [hEdge_hi] at hx_hi
    rcases hx_lo with ⟨θ₁, rfl⟩
    rcases hx_hi with ⟨θ₂, hEq⟩
    exact hζ_ne (hSep_G θ₁ θ₂ ζ_lo hζ_lo_mem ζ_hi hζ_hi_mem hEq.symm)

  have hPre_level : ∀ ζ₀ ∈ Set.Icc (-1 : ℝ) 1,
      IsPreconnected (Set.range (fun θ : ℝ => G (θ, ζ₀))) := by
    intro ζ₀ hζ₀
    rw [← Set.image_univ]
    have hContSlice : ContinuousOn (fun θ : ℝ => G (θ, ζ₀)) Set.univ :=
      hCont_G.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ => ⟨trivial, hζ₀⟩)
    exact isPreconnected_univ.image _ hContSlice

  have hPre_lo : IsPreconnected (polyEdgeSet2D P_lo) := by
    rw [hEdge_lo]
    exact hPre_level ζ_lo hζ_lo_mem

  have hPre_hi : IsPreconnected (polyEdgeSet2D P_hi) := by
    rw [hEdge_hi]
    exact hPre_level ζ_hi hζ_hi_mem

  have hb_hi_edge : b_hi ∈ polyEdgeSet2D P_hi := hVertMem hb_hi_mem
  have hwRay_lo_bhi : wRay P_lo b_hi = 0 := hWRayZero P_lo b_hi hb_hi_bound

  have hSep_hi_lo : ∀ x ∈ polyEdgeSet2D P_hi, wRay P_lo x = 0 := by
    intro x hx
    have hEq := hWind.2.2.1 P_lo hSimp_lo.1 (polyEdgeSet2D P_hi) hPre_hi hDisj_edges.symm
      x hx b_hi hb_hi_edge
    rw [hEq, hwRay_lo_bhi]

  obtain ⟨ε_hi, tris_hi, hTri_hi, hPara_hi⟩ := hMeisters P_hi hSimp_hi
  let D_hi : Set (ℝ × ℝ) := ⋃ t ∈ tris_hi, triHull2D t
  have hOriginTri := hTri_hi.2.2.2.2.1 (0, 0) h0_not_hi
  have hε_hi_eq : ε_hi = 1 := by
    have hor := hOriginTri.2
    rw [hwRay_hi0] at hor
    omega
  have h0_in_Dhi : (0, 0) ∈ D_hi := by
    exact hOriginTri.1.mpr (hwRay_hi0.trans hε_hi_eq.symm)
  have hb_hi_in_Dhi : b_hi ∈ D_hi := hTri_hi.2.2.2.1 hb_hi_edge

  obtain ⟨uTris_hi, Φ_hi, hHomeo_hi⟩ := hPara_hi hε_hi_eq
  have hPre_Dhi : IsPreconnected D_hi := hPreconnPara P_hi tris_hi uTris_hi Φ_hi hHomeo_hi

  have hNotDisj_D : ¬ Disjoint D_hi (polyEdgeSet2D P_lo) := by
    intro hDisj_D
    have hEq := hWind.2.2.1 P_lo hSimp_lo.1 D_hi hPre_Dhi hDisj_D
      (0, 0) h0_in_Dhi b_hi hb_hi_in_Dhi
    rw [hwRay_lo0, hwRay_lo_bhi] at hEq
    omega

  obtain ⟨x₀, hx₀_Dhi, hx₀_lo⟩ := Set.not_disjoint_iff.mp hNotDisj_D
  have hx₀_not_hi : x₀ ∉ polyEdgeSet2D P_hi := Set.disjoint_left.mp hDisj_edges hx₀_lo
  have hwRay_hi_x0 : wRay P_hi x₀ = 1 := by
    have hx0_tri := (hTri_hi.2.2.2.2.1 x₀ hx₀_not_hi).1.mp hx₀_Dhi
    rwa [hε_hi_eq] at hx0_tri

  have hSep_lo_hi : ∀ x ∈ polyEdgeSet2D P_lo, wRay P_hi x = 1 := by
    intro x hx
    have hEq := hWind.2.2.1 P_hi hSimp_hi.1 (polyEdgeSet2D P_lo) hPre_lo hDisj_edges
      x hx x₀ hx₀_lo
    rw [hEq, hwRay_hi_x0]

  
  refine ⟨ε₂, hε₂, ?_⟩
  change (∀ x ∈ polyEdgeSet2D P_lo, wRay P_hi x = 1) ∧
    (∀ x ∈ polyEdgeSet2D P_hi, wRay P_lo x = 0) ∧
    (∀ θ : ℝ, ∀ ζ ∈ Set.Ioo (-1 : ℝ) 1,
      G (θ, ζ) ∉ polyEdgeSet2D P_lo ∧
      G (θ, ζ) ∉ polyEdgeSet2D P_hi ∧
      wRay P_lo (G (θ, ζ)) = 0 ∧
      wRay P_hi (G (θ, ζ)) = 1)
  refine ⟨hSep_lo_hi, hSep_hi_lo, ?_⟩
  intro θ ζ hζ
  have hζ_Icc : ζ ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hζ.1, le_of_lt hζ.2⟩
  have hRay0 := hRaySeg ζ hζ 0 ⟨le_rfl, zero_le_one⟩
  have h0_simp1 : (1 - (0 : ℝ)) * ζ + (0 : ℝ) * ζ_hi = ζ := by ring
  have h0_simp2 : (1 - (0 : ℝ)) * ζ + (0 : ℝ) * ζ_lo = ζ := by ring
  have hζ_ne_lo : ζ ≠ ζ_lo := by
    have h := hRay0.1.2
    rwa [h0_simp1] at h
  have hζ_ne_hi : ζ ≠ ζ_hi := by
    have h := hRay0.2.2
    rwa [h0_simp2] at h

  have hNot_lo : G (θ, ζ) ∉ polyEdgeSet2D P_lo := by
    intro hIn
    rw [hEdge_lo] at hIn
    rcases hIn with ⟨θ', hEq⟩
    exact hζ_ne_lo (hSep_G θ θ' ζ hζ_Icc ζ_lo hζ_lo_mem hEq.symm)

  have hNot_hi : G (θ, ζ) ∉ polyEdgeSet2D P_hi := by
    intro hIn
    rw [hEdge_hi] at hIn
    rcases hIn with ⟨θ', hEq⟩
    exact hζ_ne_hi (hSep_G θ θ' ζ hζ_Icc ζ_hi hζ_hi_mem hEq.symm)

  let γ_hi : ℝ → ℝ × ℝ := fun t => G (θ, (1 - t) * ζ + t * ζ_hi)
  let S_hi : Set (ℝ × ℝ) := γ_hi '' Set.Icc (0 : ℝ) 1
  have hCont_γhi : ContinuousOn γ_hi (Set.Icc (0 : ℝ) 1) :=
    hCont_G.comp
      (continuous_const.prodMk
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))).continuousOn
      (fun t ht => ⟨trivial, (hRaySeg ζ hζ t ht).1.1⟩)
  have hPre_Shi : IsPreconnected S_hi := isPreconnected_Icc.image γ_hi hCont_γhi
  have hDisj_Shi : Disjoint S_hi (polyEdgeSet2D P_lo) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hy_lo
    rw [hEdge_lo] at hy_lo
    rcases hy_lo with ⟨θ', hEq⟩
    exact (hRaySeg ζ hζ t ht).1.2
      (hSep_G θ θ' ((1 - t) * ζ + t * ζ_hi) (hRaySeg ζ hζ t ht).1.1 ζ_lo hζ_lo_mem hEq.symm)
  have hγhi_0 : γ_hi 0 = G (θ, ζ) := by
    dsimp only [γ_hi]
    rw [h0_simp1]
  have hγhi_1 : γ_hi 1 = G (θ, ζ_hi) := by
    dsimp only [γ_hi]
    have h1 : (1 - (1 : ℝ)) * ζ + (1 : ℝ) * ζ_hi = ζ_hi := by ring
    rw [h1]
  have hG_ζhi_mem : G (θ, ζ_hi) ∈ polyEdgeSet2D P_hi := by
    rw [hEdge_hi]
    exact ⟨θ, rfl⟩
  have hwRay_lo_int : wRay P_lo (G (θ, ζ)) = 0 := by
    have h0_mem : G (θ, ζ) ∈ S_hi := ⟨0, ⟨le_rfl, zero_le_one⟩, hγhi_0⟩
    have h1_mem : G (θ, ζ_hi) ∈ S_hi := ⟨1, ⟨zero_le_one, le_rfl⟩, hγhi_1⟩
    have hEq := hWind.2.2.1 P_lo hSimp_lo.1 S_hi hPre_Shi hDisj_Shi
      (G (θ, ζ)) h0_mem (G (θ, ζ_hi)) h1_mem
    rw [hEq, hSep_hi_lo (G (θ, ζ_hi)) hG_ζhi_mem]

  let γ_lo : ℝ → ℝ × ℝ := fun t => G (θ, (1 - t) * ζ + t * ζ_lo)
  let S_lo : Set (ℝ × ℝ) := γ_lo '' Set.Icc (0 : ℝ) 1
  have hCont_γlo : ContinuousOn γ_lo (Set.Icc (0 : ℝ) 1) :=
    hCont_G.comp
      (continuous_const.prodMk
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))).continuousOn
      (fun t ht => ⟨trivial, (hRaySeg ζ hζ t ht).2.1⟩)
  have hPre_Slo : IsPreconnected S_lo := isPreconnected_Icc.image γ_lo hCont_γlo
  have hDisj_Slo : Disjoint S_lo (polyEdgeSet2D P_hi) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hy_hi
    rw [hEdge_hi] at hy_hi
    rcases hy_hi with ⟨θ', hEq⟩
    exact (hRaySeg ζ hζ t ht).2.2
      (hSep_G θ θ' ((1 - t) * ζ + t * ζ_lo) (hRaySeg ζ hζ t ht).2.1 ζ_hi hζ_hi_mem hEq.symm)
  have hγlo_0 : γ_lo 0 = G (θ, ζ) := by
    dsimp only [γ_lo]
    rw [h0_simp2]
  have hγlo_1 : γ_lo 1 = G (θ, ζ_lo) := by
    dsimp only [γ_lo]
    have h1 : (1 - (1 : ℝ)) * ζ + (1 : ℝ) * ζ_lo = ζ_lo := by ring
    rw [h1]
  have hG_ζlo_mem : G (θ, ζ_lo) ∈ polyEdgeSet2D P_lo := by
    rw [hEdge_lo]
    exact ⟨θ, rfl⟩
  have hwRay_hi_int : wRay P_hi (G (θ, ζ)) = 1 := by
    have h0_mem : G (θ, ζ) ∈ S_lo := ⟨0, ⟨le_rfl, zero_le_one⟩, hγlo_0⟩
    have h1_mem : G (θ, ζ_lo) ∈ S_lo := ⟨1, ⟨zero_le_one, le_rfl⟩, hγlo_1⟩
    have hEq := hWind.2.2.1 P_hi hSimp_hi.1 S_lo hPre_Slo hDisj_Slo
      (G (θ, ζ)) h0_mem (G (θ, ζ_lo)) h1_mem
    rw [hEq, hSep_lo_hi (G (θ, ζ_lo)) hG_ζlo_mem]

  exact ⟨hNot_lo, hNot_hi, hwRay_lo_int, hwRay_hi_int⟩


theorem band_fat_shell_lift_and_sign_alignment : PAOpenAndSubPartitionProp →
    WindingEngineSpec →
    MeistersParabolaProp →
    ContinuousOn modelLonProj (plSolidTorus (1 / 2)) →
    (∀ u ∈ plSolidTorus (1 / 2) \ plCoreSquare,
      0 < plTorusDist u ∧ modelTorusParam (plTorusDist u) (modelTorusProj u) = u) →
    ∀ (η_rim : ℝ) (α_rim : R3 → R3),
      η_rim ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      IsPiecewiseAffineMapOn (cubeRimShell η_rim) α_rim →
      Set.InjOn α_rim (cubeRimShell η_rim) →
      Set.MapsTo α_rim cubeRim cylStrip116 →
      ¬ IsNullhomotopicLoopIn cylStrip116 (cubeRimLoop α_rim) →
      ∃ (ε₀ ε₂ : ℝ) (f_band : ℝ × ℝ → ℝ × ℝ),
        (ε₀ = 1 ∨ ε₀ = -1) ∧
        (ε₂ = 1 ∨ ε₂ = -1) ∧
        IsAlignedWaistBand f_band ∧
        (∀ θ z : ℝ, |z| ≤ 5 / 32 →
          let p_in := sqPerimParam 1 (8 * θ)
          let q_out := sqPerimParam 1 (8 * (f_band (θ, z)).1)
          α_rim (BraidClosure.mkR3 (ε₀ * p_in.1) p_in.2 (ε₂ * (32 / 5) * z)) =
            BraidClosure.mkR3 q_out.1 q_out.2 (f_band (θ, z)).2) :=
by
  intro hPAOpen hWind hMeisters hCont_lon hParam_proj η_rim α_rim hη hPA_α hInj_α hMaps_α hEss_α

  have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
    intro x y h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hBoxProps : ∀ (a₀ b₀ c₁ : ℝ),
      -1 ≤ a₀ → a₀ < b₀ → b₀ ≤ 1 → 0 < c₁ → c₁ ≤ 1 →
      let B : Set R3 := {p : R3 | a₀ ≤ p 0 ∧ p 0 ≤ b₀ ∧ |p 1| ≤ c₁ ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
      IsCompact B ∧ ∃ H : PolyCell3, IsPolyCellPartition B [H] := by
    intro a₀ b₀ c₁ ha₀ hab hb₀ hc₁_pos hc₁_le
    let B : Set R3 := {p : R3 | a₀ ≤ p 0 ∧ p 0 ≤ b₀ ∧ |p 1| ≤ c₁ ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
    have hClosed : IsClosed B :=
      (isClosed_le continuous_const (hCont_coord 0)).inter
        ((isClosed_le (hCont_coord 0) continuous_const).inter
          ((isClosed_le (hCont_coord 1).abs continuous_const).inter
            ((isClosed_le continuous_const (hCont_coord 2)).inter
              (isClosed_le (hCont_coord 2) continuous_const))))
    have hComp : IsCompact B := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed ?_
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right]
      rcases hp with ⟨hp0a, hp0b, hp1, hp2a, hp2b⟩
      have hp0_abs : |p 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hp1_abs : |p 1| ≤ 1 := le_trans hp1 hc₁_le
      have hp2_abs : |p 2| ≤ 1 := abs_le.mpr ⟨by linarith, hp2b⟩
      have hsq0 : |p 0| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 0)]
      have hsq1 : |p 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 1)]
      have hsq2 : |p 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 2)]
      have hnorm_sq : ‖p‖ ^ 2 = ∑ i : Fin 3, ‖p.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) p
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖p.ofLp 0‖ ^ 2 = |p 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖p.ofLp 1‖ ^ 2 = |p 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖p.ofLp 2‖ ^ 2 = |p 2| ^ 2 := by simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg p]
    let H : PolyCell3 :=
      [(BraidClosure.mkR3 1 0 0, b₀),
       (BraidClosure.mkR3 (-1) 0 0, -a₀),
       (BraidClosure.mkR3 0 1 0, c₁),
       (BraidClosure.mkR3 0 (-1) 0, c₁),
       (BraidClosure.mkR3 0 0 1, 1),
       (BraidClosure.mkR3 0 0 (-1), 0)]
    have hCellEq : polyCellSet H = B := by
      ext p
      have hi1 : inner ℝ (BraidClosure.mkR3 1 0 0) p = p 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
      have hi2 : inner ℝ (BraidClosure.mkR3 (-1) 0 0) p = -p 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
      have hi3 : inner ℝ (BraidClosure.mkR3 0 1 0) p = p 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
      have hi4 : inner ℝ (BraidClosure.mkR3 0 (-1) 0) p = -p 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
      have hi5 : inner ℝ (BraidClosure.mkR3 0 0 1) p = p 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
      have hi6 : inner ℝ (BraidClosure.mkR3 0 0 (-1)) p = -p 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [BraidClosure.mkR3]
      simp only [polyCellSet, H, B, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, hi1, hi2, hi3, hi4, hi5, hi6, abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨by linarith, h1, ⟨by linarith, h3⟩, by linarith, h5⟩
      · rintro ⟨h1, h2, ⟨h3a, h3b⟩, h4, h5⟩
        exact ⟨h2, by linarith, h3b, by linarith, h5, by linarith⟩
    refine ⟨hComp, H, ?_, ?_, ?_⟩
    · intro H' hH'
      rcases List.mem_singleton.mp hH' with rfl
      rw [hCellEq]
      let m : R3 := BraidClosure.mkR3 ((a₀ + b₀) / 2) 0 (1 / 2)
      let r₀ : ℝ := min (min ((b₀ - a₀) / 4) (c₁ / 2)) (1 / 4)
      have hr₀ : 0 < r₀ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
      have hr₀_1 : r₀ ≤ (b₀ - a₀) / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hr₀_2 : r₀ ≤ c₁ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hr₀_3 : r₀ ≤ 1 / 4 := min_le_right _ _
      refine ⟨m, mem_interior.mpr ⟨Metric.ball m r₀, ?_, Metric.isOpen_ball,
        Metric.mem_ball_self hr₀⟩⟩
      intro p hp
      rw [Metric.mem_ball, dist_eq_norm] at hp
      have hc0 : |(p - m) 0| ≤ ‖p - m‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p - m) 0
      have hc1 : |(p - m) 1| ≤ ‖p - m‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p - m) 1
      have hc2 : |(p - m) 2| ≤ ‖p - m‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p - m) 2
      have hd0 : |p 0 - (a₀ + b₀) / 2| < r₀ := lt_of_le_of_lt hc0 hp
      have hd1 : |p 1 - 0| < r₀ := lt_of_le_of_lt hc1 hp
      have hd2 : |p 2 - 1 / 2| < r₀ := lt_of_le_of_lt hc2 hp
      rcases abs_lt.mp hd0 with ⟨hd0a, hd0b⟩
      rcases abs_lt.mp hd1 with ⟨hd1a, hd1b⟩
      rcases abs_lt.mp hd2 with ⟨hd2a, hd2b⟩
      exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩
    · intro i j hij
      exfalso
      apply hij
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact Fin.ext (by omega)
    · ext p
      simp only [List.mem_singleton, exists_eq_left, Set.mem_ofPred_eq]
      rw [hCellEq]
      rfl

  let W_wide : Set R3 := {p : R3 | -1 ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
  let W_unit : Set R3 := {p : R3 | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}
  let W_dom : Set R3 := {p : R3 | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 5 / 32 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}

  obtain ⟨hComp_wide, H_wide, hPart_wide⟩ :=
    hBoxProps (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hComp_unit, H_unit, hPart_unit⟩ :=
    hBoxProps 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hComp_dom, H_dom, hPart_dom⟩ :=
    hBoxProps 0 1 (5 / 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  let mkAff12 : ℝ → ℝ → ℝ → (R3 →ᵃ[ℝ] R3) := fun a₀ d₀ a₁ =>
    let lin : R3 →ₗ[ℝ] R3 :=
      { toFun := fun x => BraidClosure.mkR3 (a₀ * x 0) (a₁ * x 1) (x 2)
        map_add' := fun x y => by
          apply hR3_ext
          · change a₀ * (x 0 + y 0) = a₀ * x 0 + a₀ * y 0; ring
          · change a₁ * (x 1 + y 1) = a₁ * x 1 + a₁ * y 1; ring
          · rfl
        map_smul' := fun r x => by
          apply hR3_ext
          · change a₀ * (r * x 0) = r * (a₀ * x 0); ring
          · change a₁ * (r * x 1) = r * (a₁ * x 1); ring
          · rfl }
    lin.toAffineMap + AffineMap.const ℝ R3 (BraidClosure.mkR3 d₀ 0 0)

  have hSingleAffPA : ∀ {X : Set R3} {H_X : PolyCell3} (L : R3 →ᵃ[ℝ] R3),
      IsPolyCellPartition X [H_X] → IsPiecewiseAffineMapOn X L := by
    intro X H_X L hPart
    refine ⟨L.continuous_of_finiteDimensional.continuousOn, [H_X], hPart, ?_⟩
    intro H hH
    rcases List.mem_singleton.mp hH with rfl
    exact ⟨L, Set.eqOn_refl L _⟩

  have hSqPerim1 : ∀ s : ℝ,
      max (|(sqPerimParam 1 s).1|) (|(sqPerimParam 1 s).2|) = 1 := by
    intro s
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    let u : ℝ := s - (8 * 1) * (Int.floor (s / (8 * 1)) : ℝ)
    have hfl_le : (Int.floor (s / 8) : ℝ) ≤ s / 8 := Int.floor_le (s / 8)
    have hlt_fl : s / 8 < (Int.floor (s / 8) : ℝ) + 1 := Int.lt_floor_add_one (s / 8)
    have hu_eq : u = s - 8 * (Int.floor (s / 8) : ℝ) := by dsimp only [u]; norm_num
    have hu0 : 0 ≤ u := by rw [hu_eq]; linarith
    have hu8 : u < 8 := by rw [hu_eq]; linarith
    have hdef : sqPerimParam 1 s =
        if u < 2 * 1 then (1, -1 + u)
        else if u < 4 * 1 then (3 * 1 - u, 1)
        else if u < 6 * 1 then (-1, 5 * 1 - u)
        else (-7 * 1 + u, -1) := by
      unfold sqPerimParam
      rw [ite_eq_right hr]
    rw [hdef]
    split_ifs with h2 h4 h6 <;> dsimp only <;> simp only [abs_one, abs_neg]
    · exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  have hSub_rim_shell : cubeRim ⊆ cubeRimShell η_rim := by
    intro x hx
    exact ⟨hx.1, by linarith [hx.2, hη.1]⟩

  have hMkRim_mem : ∀ (ε : ℝ) (s ζ : ℝ), (ε = 1 ∨ ε = -1) → |ζ| ≤ 1 →
      let p := sqPerimParam 1 s
      BraidClosure.mkR3 (ε * p.1) p.2 ζ ∈ cubeRim := by
    intro ε s ζ hε hζ
    dsimp only
    let p := sqPerimParam 1 s
    have hAbsε : |ε| = 1 := by rcases hε with h1 | h1 <;> rw [h1] <;> norm_num
    have hmax : max (|ε * p.1|) (|p.2|) = 1 := by
      rw [abs_mul, hAbsε, one_mul]
      exact hSqPerim1 s
    refine ⟨?_, hmax⟩
    intro i
    fin_cases i
    · change |ε * p.1| ≤ 1; exact le_trans (le_max_left _ _) (le_of_eq hmax)
    · change |p.2| ≤ 1; exact le_trans (le_max_right _ _) (le_of_eq hmax)
    · exact hζ

  obtain ⟨hRefl, hInj_perim, k, g_tilde, hk_ne, hCont_g, hShift_g, hBound_g, hInj_g, hLift_g⟩ :=
    rim_band_universal_cover_lift_and_essential_shift hCont_lon hParam_proj
      η_rim α_rim hη hPA_α.1 hInj_α hMaps_α hEss_α

  have hPA_g_wide : IsPiecewiseAffineMapOn W_wide (liftStrip2D g_tilde) :=
    fat_shell_chamber_slice_lifted_pa η_rim α_rim hη hPA_α hMaps_α g_tilde hCont_g hLift_g

  have hPA_g_unit : IsPiecewiseAffineMapOn W_unit (liftStrip2D g_tilde) :=
    hPAOpen.2.2.1 W_wide W_unit [H_unit] (liftStrip2D g_tilde) hPA_g_wide
      (fun p hp => ⟨by linarith [hp.1], hp.2⟩) hPart_unit

  have hProjInj_g : Set.InjOn (fun q : ℝ × ℝ => (sqPerimParam 1 (8 * (g_tilde q).1), (g_tilde q).2))
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
    rintro ⟨θ₁, ζ₁⟩ ⟨hθ₁, hζ₁⟩ ⟨θ₂, ζ₂⟩ ⟨hθ₂, hζ₂⟩ hEq
    have hEq_q : sqPerimParam 1 (8 * (g_tilde (θ₁, ζ₁)).1) =
        sqPerimParam 1 (8 * (g_tilde (θ₂, ζ₂)).1) :=
      congrArg (fun x : (ℝ × ℝ) × ℝ => x.1) hEq
    have hEq_z : (g_tilde (θ₁, ζ₁)).2 = (g_tilde (θ₂, ζ₂)).2 :=
      congrArg (fun x : (ℝ × ℝ) × ℝ => x.2) hEq
    have hζ₁_abs : |ζ₁| ≤ 1 := abs_le.mpr hζ₁
    have hζ₂_abs : |ζ₂| ≤ 1 := abs_le.mpr hζ₂
    have hα_eq :
        α_rim (BraidClosure.mkR3 (sqPerimParam 1 (8 * θ₁)).1 (sqPerimParam 1 (8 * θ₁)).2 ζ₁) =
        α_rim (BraidClosure.mkR3 (sqPerimParam 1 (8 * θ₂)).1 (sqPerimParam 1 (8 * θ₂)).2 ζ₂) := by
      have hL1 := hLift_g θ₁ ζ₁ hζ₁_abs
      have hL2 := hLift_g θ₂ ζ₂ hζ₂_abs
      dsimp only at hL1 hL2
      rw [hL1, hL2, hEq_q, hEq_z]
    have hx₁ : BraidClosure.mkR3 (sqPerimParam 1 (8 * θ₁)).1 (sqPerimParam 1 (8 * θ₁)).2 ζ₁ ∈
        cubeRimShell η_rim := by
      have h := hMkRim_mem 1 (8 * θ₁) ζ₁ (Or.inl rfl) hζ₁_abs
      dsimp only at h
      rw [one_mul] at h
      exact hSub_rim_shell h
    have hx₂ : BraidClosure.mkR3 (sqPerimParam 1 (8 * θ₂)).1 (sqPerimParam 1 (8 * θ₂)).2 ζ₂ ∈
        cubeRimShell η_rim := by
      have h := hMkRim_mem 1 (8 * θ₂) ζ₂ (Or.inl rfl) hζ₂_abs
      dsimp only at h
      rw [one_mul] at h
      exact hSub_rim_shell h
    have hIn_eq := hInj_α hx₁ hx₂ hα_eq
    have hp_eq : sqPerimParam 1 (8 * θ₁) = sqPerimParam 1 (8 * θ₂) :=
      Prod.ext (congrArg (fun v : R3 => v 0) hIn_eq) (congrArg (fun v : R3 => v 1) hIn_eq)
    have hζ_eq : ζ₁ = ζ₂ := congrArg (fun v : R3 => v 2) hIn_eq
    have hs₁ : 8 * θ₁ ∈ Set.Ico (0 : ℝ) 8 := ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
    have hs₂ : 8 * θ₂ ∈ Set.Ico (0 : ℝ) 8 := ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
    have h8θ_eq : 8 * θ₁ = 8 * θ₂ := hInj_perim (8 * θ₁) (8 * θ₂) hs₁ hs₂ hp_eq
    exact Prod.ext (by linarith) hζ_eq

  obtain ⟨hCont_ω, hInj_ω, ts₀, _, _, _, _, hSimp_P0, _, _, _, h0_not_P0, _, _, hwRay_P0, _⟩ :=
    omega2d_pa_loop_polygon_and_winding g_tilde k 0 0
      (by norm_num) (by norm_num) hPA_g_unit hShift_g
      (fun θ z _ => hBound_g θ z) hProjInj_g

  obtain ⟨ε_c, tris_c, hTri_c, _⟩ := hMeisters _ hSimp_P0
  have hk_pm : k = 1 ∨ k = -1 := by
    have hε_c : ε_c = 1 ∨ ε_c = -1 := hTri_c.1
    have hw_or : wRay (ts₀.map (fun t => omega2D (g_tilde (t, 0)))) (0, 0) = 0 ∨
        wRay (ts₀.map (fun t => omega2D (g_tilde (t, 0)))) (0, 0) = ε_c :=
      (hTri_c.2.2.2.2.1 (0, 0) h0_not_P0).2
    rw [hwRay_P0] at hw_or
    rcases hw_or with hk0 | rfl
    · exact absurd hk0 hk_ne
    · exact hε_c

  let ε₀ : ℝ := (k : ℝ)
  have hε₀ : ε₀ = 1 ∨ ε₀ = -1 := by
    dsimp only [ε₀]
    rcases hk_pm with rfl | rfl
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)

  let σ_θ : ℝ → ℝ := fun θ => if k = 1 then θ else 3 / 4 - θ
  let g₁ : ℝ × ℝ → ℝ × ℝ := fun q => g_tilde (σ_θ q.1, q.2)

  have hShift_g1 : ∀ θ ζ : ℝ, g₁ (θ + 1, ζ) = ((g₁ (θ, ζ)).1 + 1, (g₁ (θ, ζ)).2) := by
    intro θ ζ
    dsimp only [g₁, σ_θ]
    rcases hk_pm with rfl | rfl
    · simp only [↓reduceIte]
      simpa using hShift_g θ ζ
    · have hk_not : ¬ ((-1 : ℤ) = 1) := by decide
      simp only [hk_not, ↓reduceIte]
      have harg : 3 / 4 - (θ + 1) = (3 / 4 - θ - 1) := by ring
      rw [harg]
      have hsh := hShift_g (3 / 4 - θ - 1) ζ
      have hplus : 3 / 4 - θ - 1 + 1 = 3 / 4 - θ := by ring
      rw [hplus] at hsh
      have h1 := congrArg Prod.fst hsh
      have h2 := congrArg Prod.snd hsh
      dsimp only at h1 h2
      ext
      · dsimp only
        push_cast at h1
        linarith
      · dsimp only
        exact h2.symm

  have hShift_g1_int : ∀ (m : ℤ) (θ ζ : ℝ),
      g₁ (θ + (m : ℝ), ζ) = ((g₁ (θ, ζ)).1 + (m : ℝ), (g₁ (θ, ζ)).2) := by
    intro m
    refine Int.induction_on m ?_ ?_ ?_
    · intro θ ζ
      simp
    · intro i ih θ ζ
      push_cast at ih ⊢
      have hstep : θ + ((i : ℝ) + 1) = (θ + (i : ℝ)) + 1 := by ring
      rw [hstep, hShift_g1 (θ + (i : ℝ)) ζ, ih θ ζ]
      ext
      · dsimp only; ring
      · rfl
    · intro i ih θ ζ
      push_cast at ih ⊢
      have hprev := hShift_g1 (θ + (-(i : ℝ) - 1)) ζ
      have hstep : θ + (-(i : ℝ) - 1) + 1 = θ + -(i : ℝ) := by ring
      rw [hstep, ih θ ζ] at hprev
      have h1 := congrArg Prod.fst hprev
      have h2 := congrArg Prod.snd hprev
      dsimp only at h1 h2
      ext
      · dsimp only
        linarith
      · dsimp only
        exact h2.symm

  have hInj_g1 : Set.InjOn g₁ {q : ℝ × ℝ | |q.2| ≤ 1} := by
    rintro ⟨θ₁, ζ₁⟩ hζ₁ ⟨θ₂, ζ₂⟩ hζ₂ hEq
    have hEq' : (σ_θ θ₁, ζ₁) = (σ_θ θ₂, ζ₂) :=
      @hInj_g (σ_θ θ₁, ζ₁) hζ₁ (σ_θ θ₂, ζ₂) hζ₂ hEq
    have hσ_eq : σ_θ θ₁ = σ_θ θ₂ := congrArg (fun x : ℝ × ℝ => x.1) hEq'
    have hζ_eq : ζ₁ = ζ₂ := congrArg (fun x : ℝ × ℝ => x.2) hEq'
    dsimp only [σ_θ] at hσ_eq
    rcases hk_pm with rfl | rfl
    · simp only [↓reduceIte] at hσ_eq
      exact Prod.ext hσ_eq hζ_eq
    · have hk_not : ¬ ((-1 : ℤ) = 1) := by decide
      simp only [hk_not, ↓reduceIte] at hσ_eq
      exact Prod.ext (by linarith) hζ_eq

  have hLift_g1 : ∀ θ ζ : ℝ, |ζ| ≤ 1 →
      let p_in := sqPerimParam 1 (8 * θ)
      let q_out := sqPerimParam 1 (8 * (g₁ (θ, ζ)).1)
      α_rim (BraidClosure.mkR3 (ε₀ * p_in.1) p_in.2 ζ) =
        BraidClosure.mkR3 q_out.1 q_out.2 (g₁ (θ, ζ)).2 := by
    intro θ ζ hζ
    dsimp only [g₁, σ_θ, ε₀]
    rcases hk_pm with rfl | rfl
    · simp only [↓reduceIte, Int.cast_one, one_mul]
      exact hLift_g θ ζ hζ
    · have hk_not : ¬ ((-1 : ℤ) = 1) := by decide
      simp only [hk_not, ↓reduceIte, Int.cast_neg, Int.cast_one]
      have href := hRefl θ
      have h1 := congrArg Prod.fst href
      have h2 := congrArg Prod.snd href
      dsimp only at h1 h2
      have hmk : BraidClosure.mkR3 (-1 * (sqPerimParam 1 (8 * θ)).1) (sqPerimParam 1 (8 * θ)).2 ζ =
          BraidClosure.mkR3 (sqPerimParam 1 (8 * (3 / 4 - θ))).1
            (sqPerimParam 1 (8 * (3 / 4 - θ))).2 ζ := by
        apply hR3_ext
        · change -1 * (sqPerimParam 1 (8 * θ)).1 = (sqPerimParam 1 (8 * (3 / 4 - θ))).1
          linarith
        · exact h2
        · rfl
      rw [hmk]
      exact hLift_g (3 / 4 - θ) ζ hζ

  let L₁ : R3 →ᵃ[ℝ] R3 :=
    mkAff12 (if k = 1 then 1 else -1) (if k = 1 then 0 else 3 / 4) 1
  have hL₁_coords : ∀ p : R3,
      (L₁ p) 0 = σ_θ (p 0) ∧ (L₁ p) 1 = p 1 ∧ (L₁ p) 2 = p 2 := by
    intro p
    refine ⟨?_, ?_, ?_⟩
    · change (if k = 1 then (1 : ℝ) else -1) * p 0 + (if k = 1 then (0 : ℝ) else 3 / 4) = σ_θ (p 0)
      dsimp only [σ_θ]
      split_ifs <;> ring
    · change (1 : ℝ) * p 1 + 0 = p 1; ring
    · change p 2 + 0 = p 2; ring

  have hMaps_L₁ : Set.MapsTo L₁ W_unit W_wide := by
    intro p hp
    obtain ⟨hc0, hc1, hc2⟩ := hL₁_coords p
    change -1 ≤ (L₁ p) 0 ∧ (L₁ p) 0 ≤ 1 ∧ |(L₁ p) 1| ≤ 1 ∧ 0 ≤ (L₁ p) 2 ∧ (L₁ p) 2 ≤ 1
    rw [hc0, hc1, hc2]
    rcases hp with ⟨hp0a, hp0b, hp1, hp2a, hp2b⟩
    dsimp only [σ_θ]
    split_ifs
    · exact ⟨by linarith, hp0b, hp1, hp2a, hp2b⟩
    · exact ⟨by linarith, by linarith, hp1, hp2a, hp2b⟩

  have hPA_g1 : IsPiecewiseAffineMapOn W_unit (liftStrip2D g₁) := by
    have hPA_comp : IsPiecewiseAffineMapOn W_unit (fun p => liftStrip2D g_tilde (L₁ p)) :=
      hPAOpen.2.1 W_unit W_wide L₁ (liftStrip2D g_tilde) hComp_unit hComp_wide
        hMaps_L₁ (hSingleAffPA L₁ hPart_unit) hPA_g_wide
    have hFunEq : (fun p => liftStrip2D g_tilde (L₁ p)) = liftStrip2D g₁ := by
      funext p
      obtain ⟨hc0, hc1, hc2⟩ := hL₁_coords p
      dsimp only [liftStrip2D, g₁]
      rw [hc0, hc1, hc2]
    rwa [← hFunEq]

  have hProjInj_g1 : Set.InjOn (fun q : ℝ × ℝ => (sqPerimParam 1 (8 * (g₁ q).1), (g₁ q).2))
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
    rintro ⟨θ₁, ζ₁⟩ ⟨hθ₁, hζ₁⟩ ⟨θ₂, ζ₂⟩ ⟨hθ₂, hζ₂⟩ hEq
    have hEq_q : sqPerimParam 1 (8 * (g₁ (θ₁, ζ₁)).1) =
        sqPerimParam 1 (8 * (g₁ (θ₂, ζ₂)).1) :=
      congrArg (fun x : (ℝ × ℝ) × ℝ => x.1) hEq
    have hEq_z : (g₁ (θ₁, ζ₁)).2 = (g₁ (θ₂, ζ₂)).2 :=
      congrArg (fun x : (ℝ × ℝ) × ℝ => x.2) hEq
    have hζ₁_abs : |ζ₁| ≤ 1 := abs_le.mpr hζ₁
    have hζ₂_abs : |ζ₂| ≤ 1 := abs_le.mpr hζ₂
    have hα_eq :
        α_rim (BraidClosure.mkR3 (ε₀ * (sqPerimParam 1 (8 * θ₁)).1)
          (sqPerimParam 1 (8 * θ₁)).2 ζ₁) =
        α_rim (BraidClosure.mkR3 (ε₀ * (sqPerimParam 1 (8 * θ₂)).1)
          (sqPerimParam 1 (8 * θ₂)).2 ζ₂) := by
      have hL1 := hLift_g1 θ₁ ζ₁ hζ₁_abs
      have hL2 := hLift_g1 θ₂ ζ₂ hζ₂_abs
      dsimp only at hL1 hL2
      rw [hL1, hL2, hEq_q, hEq_z]
    have hx₁ : BraidClosure.mkR3 (ε₀ * (sqPerimParam 1 (8 * θ₁)).1)
        (sqPerimParam 1 (8 * θ₁)).2 ζ₁ ∈ cubeRimShell η_rim :=
      hSub_rim_shell (hMkRim_mem ε₀ (8 * θ₁) ζ₁ hε₀ hζ₁_abs)
    have hx₂ : BraidClosure.mkR3 (ε₀ * (sqPerimParam 1 (8 * θ₂)).1)
        (sqPerimParam 1 (8 * θ₂)).2 ζ₂ ∈ cubeRimShell η_rim :=
      hSub_rim_shell (hMkRim_mem ε₀ (8 * θ₂) ζ₂ hε₀ hζ₂_abs)
    have hIn_eq := hInj_α hx₁ hx₂ hα_eq
    have hεp1 : ε₀ * (sqPerimParam 1 (8 * θ₁)).1 = ε₀ * (sqPerimParam 1 (8 * θ₂)).1 :=
      congrArg (fun v : R3 => v 0) hIn_eq
    have hε₀_ne : ε₀ ≠ 0 := by rcases hε₀ with h1 | h1 <;> linarith
    have hp_eq : sqPerimParam 1 (8 * θ₁) = sqPerimParam 1 (8 * θ₂) :=
      Prod.ext (mul_left_cancel₀ hε₀_ne hεp1) (congrArg (fun v : R3 => v 1) hIn_eq)
    have hζ_eq : ζ₁ = ζ₂ := congrArg (fun v : R3 => v 2) hIn_eq
    have hs₁ : 8 * θ₁ ∈ Set.Ico (0 : ℝ) 8 := ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
    have hs₂ : 8 * θ₂ ∈ Set.Ico (0 : ℝ) 8 := ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
    have h8θ_eq : 8 * θ₁ = 8 * θ₂ := hInj_perim (8 * θ₁) (8 * θ₂) hs₁ hs₂ hp_eq
    exact Prod.ext (by linarith) hζ_eq

  have hShift_g1' : ∀ θ z : ℝ, g₁ (θ + 1, z) = ((g₁ (θ, z)).1 + ((1 : ℤ) : ℝ), (g₁ (θ, z)).2) := by
    intro θ z
    simpa using hShift_g1 θ z

  obtain ⟨_, _, ts, hts_len, hts_0, hts_lt, hts_lt1,
      hSimp_neg, hSimp_pos, hEdge_neg, hEdge_pos,
      h0_not_neg, h0_not_pos, hAff_ts, hwRay_neg, hwRay_pos⟩ :=
    omega2d_pa_loop_polygon_and_winding g₁ 1 (-1) 1
      (by norm_num) (by norm_num) hPA_g1 hShift_g1'
      (fun θ z _ => hBound_g (σ_θ θ) z) hProjInj_g1

  let G : ℝ × ℝ → ℝ × ℝ := fun q => omega2D (g₁ q)
  have hCont_g1 : Continuous g₁ := by
    refine hCont_g.comp (Continuous.prodMk ?_ continuous_snd)
    dsimp only [σ_θ]
    split_ifs
    · exact continuous_fst
    · exact continuous_const.sub continuous_fst

  have hCont_G : ContinuousOn G (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) :=
    hCont_ω.comp hCont_g1.continuousOn (fun q _ => hBound_g (σ_θ q.1) q.2)

  have hSep_G : ∀ θ₁ θ₂ : ℝ, ∀ ζ₁ ∈ Set.Icc (-1 : ℝ) 1, ∀ ζ₂ ∈ Set.Icc (-1 : ℝ) 1,
      G (θ₁, ζ₁) = G (θ₂, ζ₂) → ζ₁ = ζ₂ := by
    intro θ₁ θ₂ ζ₁ hζ₁ ζ₂ hζ₂ hGeq
    obtain ⟨hz_eq, m, hm_eq⟩ :=
      hInj_ω (g₁ (θ₁, ζ₁)) (g₁ (θ₂, ζ₂)) (hBound_g (σ_θ θ₁) ζ₁) (hBound_g (σ_θ θ₂) ζ₂) hGeq
    have hg1_eq : g₁ (θ₁, ζ₁) = g₁ (θ₂ + (m : ℝ), ζ₂) := by
      rw [hShift_g1_int m θ₂ ζ₂]
      exact Prod.ext hm_eq hz_eq
    have hpair_eq := @hInj_g1 (θ₁, ζ₁) (abs_le.mpr hζ₁) (θ₂ + (m : ℝ), ζ₂) (abs_le.mpr hζ₂) hg1_eq
    exact congrArg (fun x : ℝ × ℝ => x.2) hpair_eq

  let P_neg : List (ℝ × ℝ) := ts.map (fun t => omega2D (g₁ (t, -1)))
  let P_pos : List (ℝ × ℝ) := ts.map (fun t => omega2D (g₁ (t, 1)))

  obtain ⟨ε₂, hε₂, hSep_lo_hi, hSep_hi_lo, hSep_int⟩ :=
    waist_band_lex_max_jordan_separation hWind hMeisters G P_neg P_pos
      hCont_G hSep_G hSimp_neg hSimp_pos hEdge_neg hEdge_pos
      h0_not_neg h0_not_pos hwRay_neg hwRay_pos

  let f_band : ℝ × ℝ → ℝ × ℝ := fun q => g₁ (q.1, ε₂ * (32 / 5) * q.2)

  have hAbs_ε₂ : |ε₂| = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
  have hScale_z_le : ∀ z : ℝ, |z| ≤ 5 / 32 → |ε₂ * (32 / 5) * z| ≤ 1 := by
    intro z hz
    rw [mul_assoc, abs_mul, hAbs_ε₂, one_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 32 / 5)]
    linarith

  let L₂ : R3 →ᵃ[ℝ] R3 := mkAff12 1 0 (ε₂ * (32 / 5))
  have hL₂_coords : ∀ p : R3,
      (L₂ p) 0 = p 0 ∧ (L₂ p) 1 = ε₂ * (32 / 5) * p 1 ∧ (L₂ p) 2 = p 2 := by
    intro p
    refine ⟨?_, ?_, ?_⟩
    · change (1 : ℝ) * p 0 + 0 = p 0; ring
    · change (ε₂ * (32 / 5)) * p 1 + 0 = ε₂ * (32 / 5) * p 1; ring
    · change p 2 + 0 = p 2; ring

  have hMaps_L₂ : Set.MapsTo L₂ W_dom W_unit := by
    intro p hp
    obtain ⟨hc0, hc1, hc2⟩ := hL₂_coords p
    change 0 ≤ (L₂ p) 0 ∧ (L₂ p) 0 ≤ 1 ∧ |(L₂ p) 1| ≤ 1 ∧ 0 ≤ (L₂ p) 2 ∧ (L₂ p) 2 ≤ 1
    rw [hc0, hc1, hc2]
    rcases hp with ⟨hp0a, hp0b, hp1, hp2a, hp2b⟩
    exact ⟨hp0a, hp0b, hScale_z_le (p 1) hp1, hp2a, hp2b⟩

  have hPA_fband : IsPiecewiseAffineMapOn W_dom (liftStrip2D f_band) := by
    have hPA_comp : IsPiecewiseAffineMapOn W_dom (fun p => liftStrip2D g₁ (L₂ p)) :=
      hPAOpen.2.1 W_dom W_unit L₂ (liftStrip2D g₁) hComp_dom hComp_unit
        hMaps_L₂ (hSingleAffPA L₂ hPart_dom) hPA_g1
    have hFunEq : (fun p => liftStrip2D g₁ (L₂ p)) = liftStrip2D f_band := by
      funext p
      obtain ⟨hc0, hc1, hc2⟩ := hL₂_coords p
      dsimp only [liftStrip2D, f_band]
      rw [hc0, hc1, hc2]
    rwa [← hFunEq]

  refine ⟨ε₀, ε₂, f_band, hε₀, hε₂, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, hPA_fband, ts, hts_len, hts_0, hts_lt, hts_lt1, ?_⟩
    · rintro ⟨θ₁, z₁⟩ hz₁ ⟨θ₂, z₂⟩ hz₂ hfeq
      have hpair := @hInj_g1 (θ₁, ε₂ * (32 / 5) * z₁) (hScale_z_le z₁ hz₁)
        (θ₂, ε₂ * (32 / 5) * z₂) (hScale_z_le z₂ hz₂) hfeq
      have hθ_eq : θ₁ = θ₂ := congrArg (fun x : ℝ × ℝ => x.1) hpair
      have hz_sc : ε₂ * (32 / 5) * z₁ = ε₂ * (32 / 5) * z₂ :=
        congrArg (fun x : ℝ × ℝ => x.2) hpair
      have hsc_ne : ε₂ * (32 / 5) ≠ 0 := by rcases hε₂ with rfl | rfl <;> norm_num
      exact Prod.ext hθ_eq (mul_left_cancel₀ hsc_ne hz_sc)
    · intro θ z _
      exact hBound_g (σ_θ θ) (ε₂ * (32 / 5) * z)
    · intro θ z
      exact hShift_g1 θ (ε₂ * (32 / 5) * z)
    · rcases hε₂ with rfl | rfl
      · have hlo_val : ∀ t : ℝ, f_band (t, -(5 / 32)) = g₁ (t, -1) := by
          intro t; dsimp only [f_band]; congr 1; norm_num
        have hhi_val : ∀ t : ℝ, f_band (t, 5 / 32) = g₁ (t, 1) := by
          intro t; dsimp only [f_band]; congr 1; norm_num
        have hPlo_eq : ts.map (fun t => omega2D (f_band (t, -(5 / 32)))) = P_neg := by
          dsimp only [P_neg]; congr 1; funext t; rw [hlo_val]
        have hPhi_eq : ts.map (fun t => omega2D (f_band (t, 5 / 32))) = P_pos := by
          dsimp only [P_pos]; congr 1; funext t; rw [hhi_val]
        simp only [↓reduceIte] at hSep_lo_hi hSep_hi_lo hSep_int
        dsimp only
        rw [hPlo_eq, hPhi_eq]
        refine ⟨hSimp_neg, hSimp_pos, ?_, hwRay_neg, hwRay_pos, hSep_lo_hi, hSep_hi_lo, ?_⟩
        · intro i α hα
          simp only [hlo_val, hhi_val]
          exact hAff_ts i α hα
        · intro θ z hz
          have hζ : (1 : ℝ) * (32 / 5) * z ∈ Set.Ioo (-1 : ℝ) 1 :=
            ⟨by linarith [hz.1], by linarith [hz.2]⟩
          exact hSep_int θ ((1 : ℝ) * (32 / 5) * z) hζ
      · have hnot1 : ¬ ((-1 : ℝ) = 1) := by norm_num
        have hlo_val : ∀ t : ℝ, f_band (t, -(5 / 32)) = g₁ (t, 1) := by
          intro t; dsimp only [f_band]; congr 1; norm_num
        have hhi_val : ∀ t : ℝ, f_band (t, 5 / 32) = g₁ (t, -1) := by
          intro t; dsimp only [f_band]; congr 1; norm_num
        have hPlo_eq : ts.map (fun t => omega2D (f_band (t, -(5 / 32)))) = P_pos := by
          dsimp only [P_pos]; congr 1; funext t; rw [hlo_val]
        have hPhi_eq : ts.map (fun t => omega2D (f_band (t, 5 / 32))) = P_neg := by
          dsimp only [P_neg]; congr 1; funext t; rw [hhi_val]
        simp only [hnot1, ↓reduceIte] at hSep_lo_hi hSep_hi_lo hSep_int
        dsimp only
        rw [hPlo_eq, hPhi_eq]
        refine ⟨hSimp_pos, hSimp_neg, ?_, hwRay_pos, hwRay_neg, hSep_lo_hi, hSep_hi_lo, ?_⟩
        · intro i α hα
          simp only [hlo_val, hhi_val]
          exact ⟨(hAff_ts i α hα).2, (hAff_ts i α hα).1⟩
        · intro θ z hz
          have hζ : (-1 : ℝ) * (32 / 5) * z ∈ Set.Ioo (-1 : ℝ) 1 :=
            ⟨by linarith [hz.2], by linarith [hz.1]⟩
          exact hSep_int θ ((-1 : ℝ) * (32 / 5) * z) hζ
  · intro θ z hz
    exact hLift_g1 θ (ε₂ * (32 / 5) * z) (hScale_z_le z hz)


theorem omega2D_chart_and_pa_sector_pullback : (∀ (w : R3) (c : ℝ), IsGlobalPA (fun x => inner ℝ w x + c)) →
    (∀ (a : ℝ) (f : R3 → ℝ), IsGlobalPA f → IsGlobalPA (fun x => a * f x)) →
    (∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => f x + g x) ∧
      IsGlobalPA (fun x => f x - g x) ∧
      IsGlobalPA (fun x => max (f x) (g x)) ∧
      IsGlobalPA (fun x => min (f x) (g x))) →
    (∀ (X : Set R3) (cells_X : List PolyCell3) (f₀ f₁ f₂ : R3 → ℝ),
      IsPolyCellPartition X cells_X →
      IsGlobalPA f₀ → IsGlobalPA f₁ → IsGlobalPA f₂ →
      IsPiecewiseAffineMapOn X (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x))) →
    Omega2DChartSpec :=
by
  classical
  intro hAffPA hSmulPA hLatPA hMkPA

  
  
  
  have hTrapFwd : ∀ u r : ℝ, r ∈ Set.Icc (1 / 2 : ℝ) 1 → u ∈ Set.Icc (-1 : ℝ) 1 →
      trapCoord u r ∈ Set.Icc (-r) r ∧ trapCoordInv (trapCoord u r) r = u := by
    intro u r ⟨hr_lo, hr_hi⟩ ⟨hu_lo, hu_hi⟩
    let d : ℝ := r - 1 / 2
    have hd0 : 0 ≤ d := by dsimp [d]; linarith
    have hd1 : d ≤ 1 / 2 := by dsimp [d]; linarith
    rcases le_total u (-2 * d) with h1 | h1
    · have hmin : min u (u / 2 + d) = u := min_eq_left (by linarith)
      have htc : trapCoord u r = u / 2 - d := by
        change max (u / 2 - d) (min u (u / 2 + d)) = u / 2 - d
        rw [hmin]
        exact max_eq_left (by linarith)
      rw [htc]
      refine ⟨⟨by dsimp [d]; linarith, by linarith⟩, ?_⟩
      change min (2 * ((u / 2 - d) + d)) (max (u / 2 - d) (2 * ((u / 2 - d) - d))) = u
      rw [max_eq_left (by linarith), show 2 * ((u / 2 - d) + d) = u by ring]
      exact min_eq_left (by linarith)
    · rcases le_total u (2 * d) with h2 | h2
      · have hmin : min u (u / 2 + d) = u := min_eq_left (by linarith)
        have htc : trapCoord u r = u := by
          change max (u / 2 - d) (min u (u / 2 + d)) = u
          rw [hmin]
          exact max_eq_right (by linarith)
        rw [htc]
        refine ⟨⟨by dsimp [d] at h1; linarith, by dsimp [d] at h2; linarith⟩, ?_⟩
        change min (2 * (u + d)) (max u (2 * (u - d))) = u
        rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      · have hmin : min u (u / 2 + d) = u / 2 + d := min_eq_right (by linarith)
        have htc : trapCoord u r = u / 2 + d := by
          change max (u / 2 - d) (min u (u / 2 + d)) = u / 2 + d
          rw [hmin]
          exact max_eq_right (by linarith)
        rw [htc]
        refine ⟨⟨by linarith, by dsimp [d]; linarith⟩, ?_⟩
        change min (2 * ((u / 2 + d) + d)) (max (u / 2 + d) (2 * ((u / 2 + d) - d))) = u
        rw [show 2 * ((u / 2 + d) - d) = u by ring, max_eq_right (by linarith),
          min_eq_right (by linarith)]

  have hTrapInv : ∀ y r : ℝ, r ∈ Set.Icc (1 / 2 : ℝ) 1 → y ∈ Set.Icc (-r) r →
      trapCoordInv y r ∈ Set.Icc (-1 : ℝ) 1 ∧ trapCoord (trapCoordInv y r) r = y := by
    intro y r ⟨hr_lo, hr_hi⟩ ⟨hy_lo, hy_hi⟩
    let d : ℝ := r - 1 / 2
    have hd0 : 0 ≤ d := by dsimp [d]; linarith
    have hd1 : d ≤ 1 / 2 := by dsimp [d]; linarith
    rcases le_total y (-2 * d) with h1 | h1
    · have hti : trapCoordInv y r = 2 * (y + d) := by
        change min (2 * (y + d)) (max y (2 * (y - d))) = 2 * (y + d)
        rw [max_eq_left (by linarith)]
        exact min_eq_left (by linarith)
      rw [hti]
      refine ⟨⟨by dsimp [d]; linarith, by linarith⟩, ?_⟩
      change max ((2 * (y + d)) / 2 - d) (min (2 * (y + d)) ((2 * (y + d)) / 2 + d)) = y
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rcases le_total y (2 * d) with h2 | h2
      · have hti : trapCoordInv y r = y := by
          change min (2 * (y + d)) (max y (2 * (y - d))) = y
          rw [max_eq_left (by linarith), min_eq_right (by linarith)]
        rw [hti]
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        change max (y / 2 - d) (min y (y / 2 + d)) = y
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      · have hti : trapCoordInv y r = 2 * (y - d) := by
          change min (2 * (y + d)) (max y (2 * (y - d))) = 2 * (y - d)
          rw [max_eq_right (by linarith), min_eq_right (by linarith)]
        rw [hti]
        refine ⟨⟨by linarith, by dsimp [d]; linarith⟩, ?_⟩
        change max ((2 * (y - d)) / 2 - d) (min (2 * (y - d)) ((2 * (y - d)) / 2 + d)) = y
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        ring

  have hTrapEnds : ∀ r : ℝ, r ∈ Set.Icc (1 / 2 : ℝ) 1 →
      trapCoord 1 r = r ∧ trapCoord (-1) r = -r ∧
      trapCoordInv r r = 1 ∧ trapCoordInv (-r) r = -1 := by
    intro r hr
    rcases hr with ⟨hr_lo, hr_hi⟩
    have hc1 : trapCoord 1 r = r := by
      change max (1 / 2 - (r - 1 / 2)) (min 1 (1 / 2 + (r - 1 / 2))) = r
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    have hcm1 : trapCoord (-1) r = -r := by
      change max (-1 / 2 - (r - 1 / 2)) (min (-1) (-1 / 2 + (r - 1 / 2))) = -r
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    have hi1 : trapCoordInv r r = 1 := by
      have h := (hTrapFwd 1 r ⟨hr_lo, hr_hi⟩ ⟨by norm_num, le_rfl⟩).2
      rwa [hc1] at h
    have him1 : trapCoordInv (-r) r = -1 := by
      have h := (hTrapFwd (-1) r ⟨hr_lo, hr_hi⟩ ⟨le_rfl, by norm_num⟩).2
      rwa [hcm1] at h
    exact ⟨hc1, hcm1, hi1, him1⟩

  have hTrapHalf : ∀ u : ℝ, trapCoord u (1 / 2) = u / 2 := by
    intro u
    change max (u / 2 - (1 / 2 - 1 / 2)) (min u (u / 2 + (1 / 2 - 1 / 2))) = u / 2
    rcases le_total u 0 with hu | hu
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring

  have hTrapAtOne : ∀ u ∈ Set.Icc (-1 : ℝ) 1, trapCoord u 1 = u := by
    intro u ⟨hu_lo, hu_hi⟩
    change max (u / 2 - (1 - 1 / 2)) (min u (u / 2 + (1 - 1 / 2))) = u
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]

  have hCont_trap : Continuous (fun p : ℝ × ℝ => trapCoord p.1 p.2) := by
    unfold trapCoord
    exact ((continuous_fst.div_const 2).sub (continuous_snd.sub continuous_const)).max
      (continuous_fst.min ((continuous_fst.div_const 2).add (continuous_snd.sub continuous_const)))

  have hCont_trapInv : Continuous (fun p : ℝ × ℝ => trapCoordInv p.1 p.2) := by
    unfold trapCoordInv
    exact (continuous_const.mul (continuous_fst.add (continuous_snd.sub continuous_const))).min
      (continuous_fst.max
        (continuous_const.mul (continuous_fst.sub (continuous_snd.sub continuous_const))))

  
  
  
  have hOmgPer : ∀ θ z : ℝ, ∀ k : ℤ, omega2D (θ + (k : ℝ), z) = omega2D (θ, z) := by
    intro θ z k
    have ht : (θ + (k : ℝ)) - (Int.floor (θ + (k : ℝ)) : ℝ) = θ - (Int.floor θ : ℝ) := by
      rw [Int.floor_add_intCast]
      push_cast
      ring
    unfold omega2D
    dsimp only
    rw [ht]

  have hOmgNorm : ∀ θ z : ℝ, z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) →
      max (|(omega2D (θ, z)).1|) (|(omega2D (θ, z)).2|) = 3 / 2 + (8 / 3) * z ∧
      omega2D (θ, z) ∈ annulusSq12 := by
    intro θ z ⟨hz_lo, hz_hi⟩
    let ρ : ℝ := 3 / 2 + (8 / 3) * z
    have hρ1 : 1 ≤ ρ := by dsimp [ρ]; linarith
    have hρ2 : ρ ≤ 2 := by dsimp [ρ]; linarith
    have hr_mem : ρ / 2 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hρ_pos : 0 ≤ ρ := by linarith
    let t : ℝ := θ - (Int.floor θ : ℝ)
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith [Int.floor_le θ]
    have ht1 : t < 1 := by dsimp only [t]; linarith [Int.lt_floor_add_one θ]
    have hmax_eq : max (|(omega2D (θ, z)).1|) (|(omega2D (θ, z)).2|) = ρ := by
      unfold omega2D
      dsimp only
      change max (|(if t < 1 / 4 then (ρ, 2 * trapCoord (-1 + 8 * t) (ρ / 2))
          else if t < 1 / 2 then (2 * trapCoord (3 - 8 * t) (ρ / 2), ρ)
          else if t < 3 / 4 then (-ρ, 2 * trapCoord (5 - 8 * t) (ρ / 2))
          else (2 * trapCoord (-7 + 8 * t) (ρ / 2), -ρ)).1|)
        (|(if t < 1 / 4 then (ρ, 2 * trapCoord (-1 + 8 * t) (ρ / 2))
          else if t < 1 / 2 then (2 * trapCoord (3 - 8 * t) (ρ / 2), ρ)
          else if t < 3 / 4 then (-ρ, 2 * trapCoord (5 - 8 * t) (ρ / 2))
          else (2 * trapCoord (-7 + 8 * t) (ρ / 2), -ρ)).2|) = ρ
      split_ifs with h1 h2 h3
      · have hb := (hTrapFwd (-1 + 8 * t) (ρ / 2) hr_mem ⟨by linarith, by linarith⟩).1
        dsimp only
        rw [abs_of_nonneg hρ_pos]
        exact max_eq_left (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)
      · have hb := (hTrapFwd (3 - 8 * t) (ρ / 2) hr_mem ⟨by linarith, by linarith⟩).1
        dsimp only
        rw [abs_of_nonneg hρ_pos]
        exact max_eq_right (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)
      · have hb := (hTrapFwd (5 - 8 * t) (ρ / 2) hr_mem ⟨by linarith, by linarith⟩).1
        dsimp only
        rw [abs_neg, abs_of_nonneg hρ_pos]
        exact max_eq_left (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)
      · have hb := (hTrapFwd (-7 + 8 * t) (ρ / 2) hr_mem ⟨by linarith, by linarith⟩).1
        dsimp only
        rw [abs_neg, abs_of_nonneg hρ_pos]
        exact max_eq_right (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    exact ⟨hmax_eq, ⟨by rw [hmax_eq]; exact hρ1, by rw [hmax_eq]; exact hρ2⟩⟩

  let F_quarter : ℤ → ℝ × ℝ → ℝ × ℝ := fun m q =>
    let ρ : ℝ := 3 / 2 + (8 / 3) * q.2
    let k : ℤ := m / 4
    let j : ℤ := m % 4
    let u : ℝ := q.1 - (k : ℝ)
    if j = 0 then (ρ, 2 * trapCoord (-1 + 8 * u) (ρ / 2))
    else if j = 1 then (2 * trapCoord (3 - 8 * u) (ρ / 2), ρ)
    else if j = 2 then (-ρ, 2 * trapCoord (5 - 8 * u) (ρ / 2))
    else (2 * trapCoord (-7 + 8 * u) (ρ / 2), -ρ)

  let Q_strip : ℤ → Set (ℝ × ℝ) := fun m =>
    {q : ℝ × ℝ | (m : ℝ) / 4 ≤ q.1 ∧ q.1 ≤ ((m + 1 : ℤ) : ℝ) / 4 ∧
      q.2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16)}

  have hCont_Fquarter : ∀ m : ℤ, Continuous (F_quarter m) := by
    intro m
    have hρ : Continuous (fun q : ℝ × ℝ => (3 / 2 : ℝ) + (8 / 3) * q.2) :=
      continuous_const.add (continuous_const.mul continuous_snd)
    have hu : Continuous (fun q : ℝ × ℝ => q.1 - ((m / 4 : ℤ) : ℝ)) :=
      continuous_fst.sub continuous_const
    dsimp only [F_quarter]
    split_ifs
    · exact hρ.prodMk (continuous_const.mul
        (hCont_trap.comp ((continuous_const.add (continuous_const.mul hu)).prodMk (hρ.div_const 2))))
    · exact (continuous_const.mul
        (hCont_trap.comp ((continuous_const.sub (continuous_const.mul hu)).prodMk (hρ.div_const 2)))).prodMk hρ
    · exact hρ.neg.prodMk (continuous_const.mul
        (hCont_trap.comp ((continuous_const.sub (continuous_const.mul hu)).prodMk (hρ.div_const 2))))
    · exact (continuous_const.mul
        (hCont_trap.comp ((continuous_const.add (continuous_const.mul hu)).prodMk (hρ.div_const 2)))).prodMk hρ.neg

  have hClosed_Qstrip : ∀ m : ℤ, IsClosed (Q_strip m) := by
    intro m
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))

  have hEq_Qstrip : ∀ m : ℤ, Set.EqOn omega2D (F_quarter m) (Q_strip m) := by
    intro m q ⟨hq_lo, hq_hi, hq_z⟩
    let k : ℤ := m / 4
    let j : ℤ := m % 4
    have hdiv : 4 * k + j = m := by dsimp [k, j]; omega
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by dsimp [j]; omega
    have hm_real : (m : ℝ) = 4 * (k : ℝ) + (j : ℝ) := by exact_mod_cast hdiv.symm
    have hlo' : (k : ℝ) + (j : ℝ) / 4 ≤ q.1 := by linarith
    have hhi' : q.1 ≤ (k : ℝ) + ((j : ℝ) + 1) / 4 := by
      have hm1 : ((m + 1 : ℤ) : ℝ) = 4 * (k : ℝ) + (j : ℝ) + 1 := by
        push_cast; linarith
      linarith
    let ρ : ℝ := 3 / 2 + (8 / 3) * q.2
    have hr_mem : ρ / 2 ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by dsimp [ρ]; linarith [hq_z.1], by dsimp [ρ]; linarith [hq_z.2]⟩
    obtain ⟨htc1, htcm1, _, _⟩ := hTrapEnds (ρ / 2) hr_mem
    rcases lt_or_eq_of_le hhi' with hlt | heq
    · have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := by
        rcases hj_cases with hj | hj | hj | hj <;> rw [hj] <;> norm_num
      have hj_le3 : (j : ℝ) ≤ 3 := by
        rcases hj_cases with hj | hj | hj | hj <;> rw [hj] <;> norm_num
      have hfl : Int.floor q.1 = k :=
        Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      unfold omega2D
      dsimp only [F_quarter]
      rw [hfl]
      change (let t := q.1 - (k : ℝ)
        if t < 1 / 4 then (ρ, 2 * trapCoord (-1 + 8 * t) (ρ / 2))
        else if t < 1 / 2 then (2 * trapCoord (3 - 8 * t) (ρ / 2), ρ)
        else if t < 3 / 4 then (-ρ, 2 * trapCoord (5 - 8 * t) (ρ / 2))
        else (2 * trapCoord (-7 + 8 * t) (ρ / 2), -ρ)) =
        (if j = 0 then (ρ, 2 * trapCoord (-1 + 8 * (q.1 - (k : ℝ))) (ρ / 2))
        else if j = 1 then (2 * trapCoord (3 - 8 * (q.1 - (k : ℝ))) (ρ / 2), ρ)
        else if j = 2 then (-ρ, 2 * trapCoord (5 - 8 * (q.1 - (k : ℝ))) (ρ / 2))
        else (2 * trapCoord (-7 + 8 * (q.1 - (k : ℝ))) (ρ / 2), -ρ))
      dsimp only
      rcases hj_cases with hj | hj | hj | hj
      · rw [hj] at hlo' hlt ⊢
        norm_num at hlo' hlt
        rw [ite_eq_left rfl, ite_eq_left (by linarith : q.1 - (k : ℝ) < 1 / 4)]
      · rw [hj] at hlo' hlt ⊢
        norm_num at hlo' hlt
        rw [ite_eq_right (by norm_num : ¬ ((1 : ℤ) = 0)), ite_eq_left rfl,
          ite_eq_right (by linarith : ¬ (q.1 - (k : ℝ) < 1 / 4)),
          ite_eq_left (by linarith : q.1 - (k : ℝ) < 1 / 2)]
      · rw [hj] at hlo' hlt ⊢
        norm_num at hlo' hlt
        rw [ite_eq_right (by norm_num : ¬ ((2 : ℤ) = 0)), ite_eq_right (by norm_num : ¬ ((2 : ℤ) = 1)),
          ite_eq_left rfl,
          ite_eq_right (by linarith : ¬ (q.1 - (k : ℝ) < 1 / 4)),
          ite_eq_right (by linarith : ¬ (q.1 - (k : ℝ) < 1 / 2)),
          ite_eq_left (by linarith : q.1 - (k : ℝ) < 3 / 4)]
      · rw [hj] at hlo' hlt ⊢
        norm_num at hlo' hlt
        rw [ite_eq_right (by norm_num : ¬ ((3 : ℤ) = 0)), ite_eq_right (by norm_num : ¬ ((3 : ℤ) = 1)),
          ite_eq_right (by norm_num : ¬ ((3 : ℤ) = 2)),
          ite_eq_right (by linarith : ¬ (q.1 - (k : ℝ) < 1 / 4)),
          ite_eq_right (by linarith : ¬ (q.1 - (k : ℝ) < 1 / 2)),
          ite_eq_right (by linarith : ¬ (q.1 - (k : ℝ) < 3 / 4))]
    · rcases hj_cases with hj | hj | hj | hj
      · have hq1 : q.1 = (k : ℝ) + 1 / 4 := by rw [hj] at heq; norm_num at heq; linarith
        have hfl : Int.floor q.1 = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        unfold omega2D
        dsimp only [F_quarter]
        change (let t := q.1 - (Int.floor q.1 : ℝ)
          if t < 1 / 4 then (ρ, 2 * trapCoord (-1 + 8 * t) (ρ / 2))
          else if t < 1 / 2 then (2 * trapCoord (3 - 8 * t) (ρ / 2), ρ)
          else if t < 3 / 4 then (-ρ, 2 * trapCoord (5 - 8 * t) (ρ / 2))
          else (2 * trapCoord (-7 + 8 * t) (ρ / 2), -ρ)) =
          (if j = 0 then (ρ, 2 * trapCoord (-1 + 8 * (q.1 - (k : ℝ))) (ρ / 2))
          else if j = 1 then (2 * trapCoord (3 - 8 * (q.1 - (k : ℝ))) (ρ / 2), ρ)
          else if j = 2 then (-ρ, 2 * trapCoord (5 - 8 * (q.1 - (k : ℝ))) (ρ / 2))
          else (2 * trapCoord (-7 + 8 * (q.1 - (k : ℝ))) (ρ / 2), -ρ))
        rw [hfl, hj, hq1]
        norm_num
        rw [htc1]
        exact ⟨by ring, by ring⟩
      · have hq1 : q.1 = (k : ℝ) + 1 / 2 := by rw [hj] at heq; norm_num at heq; linarith
        have hfl : Int.floor q.1 = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        unfold omega2D
        dsimp only [F_quarter]
        change (let t := q.1 - (Int.floor q.1 : ℝ)
          if t < 1 / 4 then (ρ, 2 * trapCoord (-1 + 8 * t) (ρ / 2))
          else if t < 1 / 2 then (2 * trapCoord (3 - 8 * t) (ρ / 2), ρ)
          else if t < 3 / 4 then (-ρ, 2 * trapCoord (5 - 8 * t) (ρ / 2))
          else (2 * trapCoord (-7 + 8 * t) (ρ / 2), -ρ)) =
          (if j = 0 then (ρ, 2 * trapCoord (-1 + 8 * (q.1 - (k : ℝ))) (ρ / 2))
          else if j = 1 then (2 * trapCoord (3 - 8 * (q.1 - (k : ℝ))) (ρ / 2), ρ)
          else if j = 2 then (-ρ, 2 * trapCoord (5 - 8 * (q.1 - (k : ℝ))) (ρ / 2))
          else (2 * trapCoord (-7 + 8 * (q.1 - (k : ℝ))) (ρ / 2), -ρ))
        rw [hfl, hj, hq1]
        norm_num
        rw [htc1, htcm1]
        exact ⟨by ring, by ring⟩
      · have hq1 : q.1 = (k : ℝ) + 3 / 4 := by rw [hj] at heq; norm_num at heq; linarith
        have hfl : Int.floor q.1 = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        unfold omega2D
        dsimp only [F_quarter]
        change (let t := q.1 - (Int.floor q.1 : ℝ)
          if t < 1 / 4 then (ρ, 2 * trapCoord (-1 + 8 * t) (ρ / 2))
          else if t < 1 / 2 then (2 * trapCoord (3 - 8 * t) (ρ / 2), ρ)
          else if t < 3 / 4 then (-ρ, 2 * trapCoord (5 - 8 * t) (ρ / 2))
          else (2 * trapCoord (-7 + 8 * t) (ρ / 2), -ρ)) =
          (if j = 0 then (ρ, 2 * trapCoord (-1 + 8 * (q.1 - (k : ℝ))) (ρ / 2))
          else if j = 1 then (2 * trapCoord (3 - 8 * (q.1 - (k : ℝ))) (ρ / 2), ρ)
          else if j = 2 then (-ρ, 2 * trapCoord (5 - 8 * (q.1 - (k : ℝ))) (ρ / 2))
          else (2 * trapCoord (-7 + 8 * (q.1 - (k : ℝ))) (ρ / 2), -ρ))
        rw [hfl, hj, hq1]
        norm_num
        rw [htcm1]
        exact ⟨by ring, by ring⟩
      · have hq1 : q.1 = ((k + 1 : ℤ) : ℝ) := by
          rw [hj] at heq; push_cast; linarith
        have hfl : Int.floor q.1 = k + 1 := by
          rw [hq1]; exact Int.floor_intCast (k + 1)
        unfold omega2D
        dsimp only [F_quarter]
        change (let t := q.1 - (Int.floor q.1 : ℝ)
          if t < 1 / 4 then (ρ, 2 * trapCoord (-1 + 8 * t) (ρ / 2))
          else if t < 1 / 2 then (2 * trapCoord (3 - 8 * t) (ρ / 2), ρ)
          else if t < 3 / 4 then (-ρ, 2 * trapCoord (5 - 8 * t) (ρ / 2))
          else (2 * trapCoord (-7 + 8 * t) (ρ / 2), -ρ)) =
          (if j = 0 then (ρ, 2 * trapCoord (-1 + 8 * (q.1 - (k : ℝ))) (ρ / 2))
          else if j = 1 then (2 * trapCoord (3 - 8 * (q.1 - (k : ℝ))) (ρ / 2), ρ)
          else if j = 2 then (-ρ, 2 * trapCoord (5 - 8 * (q.1 - (k : ℝ))) (ρ / 2))
          else (2 * trapCoord (-7 + 8 * (q.1 - (k : ℝ))) (ρ / 2), -ρ))
        rw [hfl, hj, hq1]
        push_cast
        norm_num
        rw [htc1, htcm1]
        exact ⟨by ring, by ring⟩

  have hOmgCont : ContinuousOn omega2D {q : ℝ × ℝ | q.2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16)} := by
    let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16)}
    intro q₀ hq₀
    let m : ℤ := Int.floor (4 * q₀.1)
    have hm_lo : (m : ℝ) ≤ 4 * q₀.1 := Int.floor_le (4 * q₀.1)
    have hm_hi : 4 * q₀.1 < (m : ℝ) + 1 := Int.lt_floor_add_one (4 * q₀.1)
    have hCont_union : ContinuousOn omega2D (Q_strip (m - 1) ∪ Q_strip m) :=
      ((hCont_Fquarter (m - 1)).continuousOn.congr (hEq_Qstrip (m - 1))).union_of_isClosed
        ((hCont_Fquarter m).continuousOn.congr (hEq_Qstrip m))
        (hClosed_Qstrip (m - 1)) (hClosed_Qstrip m)
    have hq₀_in : q₀ ∈ Q_strip (m - 1) ∪ Q_strip m :=
      Or.inr ⟨by linarith, by push_cast; linarith, hq₀⟩
    let U : Set (ℝ × ℝ) :=
      {q : ℝ × ℝ | ((m - 1 : ℤ) : ℝ) / 4 < q.1 ∧ q.1 < ((m + 1 : ℤ) : ℝ) / 4}
    have hOpenU : IsOpen U :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)
    have hq₀U : q₀ ∈ U := ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hSub : S ∩ U ⊆ Q_strip (m - 1) ∪ Q_strip m := by
      rintro q ⟨hqS, hqU1, hqU2⟩
      rcases le_total q.1 ((m : ℝ) / 4) with hle | hge
      · refine Or.inl ⟨le_of_lt hqU1, ?_, hqS⟩
        have hm_eq : ((m - 1 + 1 : ℤ) : ℝ) / 4 = (m : ℝ) / 4 := by push_cast; ring
        rwa [hm_eq]
      · exact Or.inr ⟨hge, le_of_lt hqU2, hqS⟩
    exact ((hCont_union q₀ hq₀_in).mono hSub).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin S (hOpenU.mem_nhds hq₀U))

  have hBdryQ0 : ∀ θ ∈ Set.Icc (0 : ℝ) (1 / 4),
      omega2D (θ, -(3 / 16)) = (1, -1 + 8 * θ) ∧
      omega2D (θ, 3 / 16) = (2, -2 + 16 * θ) := by
    intro θ ⟨h0, h1⟩
    have hlo : omega2D (θ, -(3 / 16)) = F_quarter 0 (θ, -(3 / 16)) :=
      @hEq_Qstrip 0 (θ, -(3 / 16))
        ⟨by dsimp; norm_num; linarith, by dsimp; norm_num; linarith, ⟨le_rfl, by norm_num⟩⟩
    have hhi : omega2D (θ, 3 / 16) = F_quarter 0 (θ, 3 / 16) :=
      @hEq_Qstrip 0 (θ, 3 / 16)
        ⟨by dsimp; norm_num; linarith, by dsimp; norm_num; linarith, ⟨by norm_num, le_rfl⟩⟩
    rw [hlo, hhi]
    dsimp only [F_quarter]
    norm_num
    rw [hTrapHalf, hTrapAtOne _ ⟨by linarith, by linarith⟩]
    exact ⟨by ring, by ring⟩

  have hBdryQ1 : ∀ θ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
      omega2D (θ, -(3 / 16)) = (3 - 8 * θ, 1) ∧
      omega2D (θ, 3 / 16) = (6 - 16 * θ, 2) := by
    intro θ ⟨h0, h1⟩
    have hlo : omega2D (θ, -(3 / 16)) = F_quarter 1 (θ, -(3 / 16)) :=
      @hEq_Qstrip 1 (θ, -(3 / 16))
        ⟨by dsimp; norm_num; linarith, by dsimp; norm_num; linarith, ⟨le_rfl, by norm_num⟩⟩
    have hhi : omega2D (θ, 3 / 16) = F_quarter 1 (θ, 3 / 16) :=
      @hEq_Qstrip 1 (θ, 3 / 16)
        ⟨by dsimp; norm_num; linarith, by dsimp; norm_num; linarith, ⟨by norm_num, le_rfl⟩⟩
    rw [hlo, hhi]
    dsimp only [F_quarter]
    norm_num
    rw [hTrapHalf, hTrapAtOne _ ⟨by linarith, by linarith⟩]
    exact ⟨by ring, by ring⟩

  have hBdryQ2 : ∀ θ ∈ Set.Icc (1 / 2 : ℝ) (3 / 4),
      omega2D (θ, -(3 / 16)) = (-1, 5 - 8 * θ) ∧
      omega2D (θ, 3 / 16) = (-2, 10 - 16 * θ) := by
    intro θ ⟨h0, h1⟩
    have hlo : omega2D (θ, -(3 / 16)) = F_quarter 2 (θ, -(3 / 16)) :=
      @hEq_Qstrip 2 (θ, -(3 / 16))
        ⟨by dsimp; norm_num; linarith, by dsimp; norm_num; linarith, ⟨le_rfl, by norm_num⟩⟩
    have hhi : omega2D (θ, 3 / 16) = F_quarter 2 (θ, 3 / 16) :=
      @hEq_Qstrip 2 (θ, 3 / 16)
        ⟨by dsimp; norm_num; linarith, by dsimp; norm_num; linarith, ⟨by norm_num, le_rfl⟩⟩
    rw [hlo, hhi]
    dsimp only [F_quarter]
    norm_num
    rw [hTrapHalf, hTrapAtOne _ ⟨by linarith, by linarith⟩]
    exact ⟨by ring, by ring⟩

  have hBdryQ3 : ∀ θ ∈ Set.Icc (3 / 4 : ℝ) 1,
      omega2D (θ, -(3 / 16)) = (-7 + 8 * θ, -1) ∧
      omega2D (θ, 3 / 16) = (-14 + 16 * θ, -2) := by
    intro θ ⟨h0, h1⟩
    have hlo : omega2D (θ, -(3 / 16)) = F_quarter 3 (θ, -(3 / 16)) :=
      @hEq_Qstrip 3 (θ, -(3 / 16))
        ⟨by dsimp; norm_num; linarith, by dsimp; norm_num; linarith, ⟨le_rfl, by norm_num⟩⟩
    have hhi : omega2D (θ, 3 / 16) = F_quarter 3 (θ, 3 / 16) :=
      @hEq_Qstrip 3 (θ, 3 / 16)
        ⟨by dsimp; norm_num; linarith, by dsimp; norm_num; linarith, ⟨by norm_num, le_rfl⟩⟩
    rw [hlo, hhi]
    dsimp only [F_quarter]
    norm_num
    rw [hTrapHalf, hTrapAtOne _ ⟨by linarith, by linarith⟩]
    exact ⟨by ring, by ring⟩

  have hBdryQ4 : ∀ θ ∈ Set.Icc (1 : ℝ) (5 / 4),
      omega2D (θ, -(3 / 16)) = (1, -9 + 8 * θ) ∧
      omega2D (θ, 3 / 16) = (2, -18 + 16 * θ) := by
    intro θ ⟨h0, h1⟩
    have hsh_lo : omega2D (θ, -(3 / 16)) = omega2D (θ - 1, -(3 / 16)) := by
      simpa using hOmgPer (θ - 1) (-(3 / 16)) 1
    have hsh_hi : omega2D (θ, 3 / 16) = omega2D (θ - 1, 3 / 16) := by
      simpa using hOmgPer (θ - 1) (3 / 16) 1
    rw [hsh_lo, hsh_hi]
    obtain ⟨hq0_lo, hq0_hi⟩ := hBdryQ0 (θ - 1) ⟨by linarith, by linarith⟩
    rw [hq0_lo, hq0_hi]
    exact ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring)⟩

  have hSegAff : ∀ (γ : ℝ → ℝ × ℝ) (lo hi c₀ d₀ c₁ d₁ a b α : ℝ),
      (∀ θ ∈ Set.Icc lo hi, γ θ = (c₀ + d₀ * θ, c₁ + d₁ * θ)) →
      a ∈ Set.Icc lo hi → b ∈ Set.Icc lo hi → α ∈ Set.Icc (0 : ℝ) 1 →
      γ ((1 - α) * a + α * b) = (1 - α) • γ a + α • γ b := by
    intro γ lo hi c₀ d₀ c₁ d₁ a b α hEq ha hb hα
    have hcomb : (1 - α) * a + α * b ∈ Set.Icc lo hi := by
      refine ⟨?_, ?_⟩
      · calc lo = (1 - α) * lo + α * lo := by ring
          _ ≤ (1 - α) * a + α * b :=
            add_le_add (mul_le_mul_of_nonneg_left ha.1 (by linarith [hα.2]))
              (mul_le_mul_of_nonneg_left hb.1 hα.1)
      · calc (1 - α) * a + α * b
          ≤ (1 - α) * hi + α * hi :=
            add_le_add (mul_le_mul_of_nonneg_left ha.2 (by linarith [hα.2]))
              (mul_le_mul_of_nonneg_left hb.2 hα.1)
          _ = hi := by ring
    rw [hEq _ hcomb, hEq a ha, hEq b hb]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)

  have hAffSq1N : IsAffineOnListSegs [5 / 8, 1 / 2, 1 / 4, 1 / 8]
      (fun θ => omega2D (θ, -(3 / 16))) := by
    intro i hi α hα
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi3 with rfl | rfl | rfl <;>
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
    · exact hSegAff (fun θ => omega2D (θ, -(3 / 16))) (1 / 2) (3 / 4) (-1) 0 5 (-8) (5 / 8) (1 / 2) α
        (fun θ hθ => by rw [(hBdryQ2 θ hθ).1]; exact Prod.ext (by ring) (by ring))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hα
    · exact hSegAff (fun θ => omega2D (θ, -(3 / 16))) (1 / 4) (1 / 2) 3 (-8) 1 0 (1 / 2) (1 / 4) α
        (fun θ hθ => by rw [(hBdryQ1 θ hθ).1]; exact Prod.ext (by ring) (by ring))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hα
    · exact hSegAff (fun θ => omega2D (θ, -(3 / 16))) 0 (1 / 4) 1 0 (-1) 8 (1 / 4) (1 / 8) α
        (fun θ hθ => by rw [(hBdryQ0 θ hθ).1]; exact Prod.ext (by ring) (by ring))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hα

  have hAffSq1S : IsAffineOnListSegs [9 / 8, 1, 3 / 4, 5 / 8]
      (fun θ => omega2D (θ, -(3 / 16))) := by
    intro i hi α hα
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi3 with rfl | rfl | rfl <;>
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
    · exact hSegAff (fun θ => omega2D (θ, -(3 / 16))) 1 (5 / 4) 1 0 (-9) 8 (9 / 8) 1 α
        (fun θ hθ => by rw [(hBdryQ4 θ hθ).1]; exact Prod.ext (by ring) (by ring))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hα
    · exact hSegAff (fun θ => omega2D (θ, -(3 / 16))) (3 / 4) 1 (-7) 8 (-1) 0 1 (3 / 4) α
        (fun θ hθ => by rw [(hBdryQ3 θ hθ).1]; exact Prod.ext (by ring) (by ring))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hα
    · exact hSegAff (fun θ => omega2D (θ, -(3 / 16))) (1 / 2) (3 / 4) (-1) 0 5 (-8) (3 / 4) (5 / 8) α
        (fun θ hθ => by rw [(hBdryQ2 θ hθ).1]; exact Prod.ext (by ring) (by ring))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hα

  have hAffSq2N : IsAffineOnListSegs [1 / 8, 1 / 4, 1 / 2, 5 / 8]
      (fun θ => omega2D (θ, 3 / 16)) := by
    intro i hi α hα
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi3 with rfl | rfl | rfl <;>
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
    · exact hSegAff (fun θ => omega2D (θ, 3 / 16)) 0 (1 / 4) 2 0 (-2) 16 (1 / 8) (1 / 4) α
        (fun θ hθ => by rw [(hBdryQ0 θ hθ).2]; exact Prod.ext (by ring) (by ring))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hα
    · exact hSegAff (fun θ => omega2D (θ, 3 / 16)) (1 / 4) (1 / 2) 6 (-16) 2 0 (1 / 4) (1 / 2) α
        (fun θ hθ => by rw [(hBdryQ1 θ hθ).2]; exact Prod.ext (by ring) (by ring))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hα
    · exact hSegAff (fun θ => omega2D (θ, 3 / 16)) (1 / 2) (3 / 4) (-2) 0 10 (-16) (1 / 2) (5 / 8) α
        (fun θ hθ => by rw [(hBdryQ2 θ hθ).2]; exact Prod.ext (by ring) (by ring))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hα

  have hAffSq2S : IsAffineOnListSegs [5 / 8, 3 / 4, 1, 9 / 8]
      (fun θ => omega2D (θ, 3 / 16)) := by
    intro i hi α hα
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi3 with rfl | rfl | rfl <;>
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
    · exact hSegAff (fun θ => omega2D (θ, 3 / 16)) (1 / 2) (3 / 4) (-2) 0 10 (-16) (5 / 8) (3 / 4) α
        (fun θ hθ => by rw [(hBdryQ2 θ hθ).2]; exact Prod.ext (by ring) (by ring))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hα
    · exact hSegAff (fun θ => omega2D (θ, 3 / 16)) (3 / 4) 1 (-14) 16 (-2) 0 (3 / 4) 1 α
        (fun θ hθ => by rw [(hBdryQ3 θ hθ).2]; exact Prod.ext (by ring) (by ring))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hα
    · exact hSegAff (fun θ => omega2D (θ, 3 / 16)) 1 (5 / 4) 2 0 (-18) 16 1 (9 / 8) α
        (fun θ hθ => by rw [(hBdryQ4 θ hθ).2]; exact Prod.ext (by ring) (by ring))
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hα

  have hMapSq1N : [5 / 8, 1 / 2, 1 / 4, 1 / 8].map (fun θ => omega2D (θ, -(3 / 16))) =
      [(-1, 0), (-1, 1), (1, 1), (1, 0)] := by
    simp only [List.map_cons, List.map_nil,
      (hBdryQ2 (5 / 8) ⟨by norm_num, by norm_num⟩).1,
      (hBdryQ1 (1 / 2) ⟨by norm_num, by norm_num⟩).1,
      (hBdryQ0 (1 / 4) ⟨by norm_num, by norm_num⟩).1,
      (hBdryQ0 (1 / 8) ⟨by norm_num, by norm_num⟩).1]
    norm_num

  have hMapSq1S : [9 / 8, 1, 3 / 4, 5 / 8].map (fun θ => omega2D (θ, -(3 / 16))) =
      [(1, 0), (1, -1), (-1, -1), (-1, 0)] := by
    simp only [List.map_cons, List.map_nil,
      (hBdryQ4 (9 / 8) ⟨by norm_num, by norm_num⟩).1,
      (hBdryQ3 1 ⟨by norm_num, by norm_num⟩).1,
      (hBdryQ3 (3 / 4) ⟨by norm_num, by norm_num⟩).1,
      (hBdryQ2 (5 / 8) ⟨by norm_num, by norm_num⟩).1]
    norm_num

  have hMapSq2N : [1 / 8, 1 / 4, 1 / 2, 5 / 8].map (fun θ => omega2D (θ, 3 / 16)) =
      [(2, 0), (2, 2), (-2, 2), (-2, 0)] := by
    simp only [List.map_cons, List.map_nil,
      (hBdryQ0 (1 / 8) ⟨by norm_num, by norm_num⟩).2,
      (hBdryQ0 (1 / 4) ⟨by norm_num, by norm_num⟩).2,
      (hBdryQ1 (1 / 2) ⟨by norm_num, by norm_num⟩).2,
      (hBdryQ2 (5 / 8) ⟨by norm_num, by norm_num⟩).2]
    norm_num

  have hMapSq2S : [5 / 8, 3 / 4, 1, 9 / 8].map (fun θ => omega2D (θ, 3 / 16)) =
      [(-2, 0), (-2, -2), (2, -2), (2, 0)] := by
    simp only [List.map_cons, List.map_nil,
      (hBdryQ2 (5 / 8) ⟨by norm_num, by norm_num⟩).2,
      (hBdryQ3 (3 / 4) ⟨by norm_num, by norm_num⟩).2,
      (hBdryQ3 1 ⟨by norm_num, by norm_num⟩).2,
      (hBdryQ4 (9 / 8) ⟨by norm_num, by norm_num⟩).2]
    norm_num

  
  
  
  let annSectorE : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ annulusSq12 ∧ 0 ≤ p.1 - p.2 ∧ 0 ≤ p.1 + p.2}
  let annSectorN : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ annulusSq12 ∧ p.1 - p.2 ≤ 0 ∧ 0 ≤ p.1 + p.2}
  let annSectorW : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ annulusSq12 ∧ p.1 - p.2 ≤ 0 ∧ p.1 + p.2 ≤ 0}
  let annSectorS : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p ∈ annulusSq12 ∧ 0 ≤ p.1 - p.2 ∧ p.1 + p.2 ≤ 0}

  let omegaSectorAngleE : ℝ × ℝ → ℝ := fun p =>
    (1 + trapCoordInv (p.2 / 2) (p.1 / 2)) / 8
  let omegaSectorAngleN : ℝ × ℝ → ℝ := fun p =>
    (3 - trapCoordInv (p.1 / 2) (p.2 / 2)) / 8
  let omegaSectorAngleW : ℝ × ℝ → ℝ := fun p =>
    (5 - trapCoordInv (p.2 / 2) (-p.1 / 2)) / 8
  let omegaSectorAngleS : ℝ × ℝ → ℝ := fun p =>
    (7 + trapCoordInv (p.1 / 2) (-p.2 / 2)) / 8
  let omegaRadInv : ℝ × ℝ → ℝ := fun p =>
    (3 / 8 : ℝ) * (max (|p.1|) (|p.2|) - 3 / 2)

  let omegaThetaCir : ℝ × ℝ → AddCircle (1 : ℝ) := fun p =>
    if 0 ≤ p.1 - p.2 ∧ 0 ≤ p.1 + p.2 then
      QuotientAddGroup.mk (omegaSectorAngleE p)
    else if p.1 - p.2 ≤ 0 ∧ 0 ≤ p.1 + p.2 then
      QuotientAddGroup.mk (omegaSectorAngleN p)
    else if p.1 - p.2 ≤ 0 ∧ p.1 + p.2 ≤ 0 then
      QuotientAddGroup.mk (omegaSectorAngleW p)
    else
      QuotientAddGroup.mk (omegaSectorAngleS p)

  have hCirDiffInt : ∀ a b : ℝ,
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b →
      ∃ k : ℤ, a - b = (k : ℝ) := by
    intro a b h
    have hcoe : ((a : ℝ) : AddCircle (1 : ℝ)) = ((b : ℝ) : AddCircle (1 : ℝ)) := h
    have hsub : (((a - b : ℝ) : AddCircle (1 : ℝ))) = 0 := by
      rw [AddCircle.coe_sub, hcoe, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub
    refine ⟨k, ?_⟩
    simpa using hk.symm

  have hCirEqOfInt : ∀ (a b : ℝ) (k : ℤ), a - b = (k : ℝ) →
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b := by
    intro a b k hk
    have hsub : (((a - b : ℝ) : AddCircle (1 : ℝ))) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simpa using hk.symm⟩
    have hdiff : ((a : ℝ) : AddCircle (1 : ℝ)) - ((b : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rwa [← AddCircle.coe_sub]
    exact sub_eq_zero.mp hdiff

  have hAnnNotZero : ∀ p ∈ annulusSq12, ¬ (p.1 = 0 ∧ p.2 = 0) := by
    rintro p ⟨hp1, _⟩ ⟨hx0, hy0⟩
    rw [hx0, hy0, abs_zero, max_self] at hp1
    linarith

  have hRadInvMem : ∀ p ∈ annulusSq12,
      omegaRadInv p ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) ∧
      3 / 2 + (8 / 3) * omegaRadInv p = max (|p.1|) (|p.2|) := by
    rintro p ⟨hp1, hp2⟩
    dsimp only [omegaRadInv]
    exact ⟨⟨by linarith, by linarith⟩, by ring⟩

  have hSectorCover : ∀ p ∈ annulusSq12,
      p ∈ annSectorE ∨ p ∈ annSectorN ∨ p ∈ annSectorW ∨ p ∈ annSectorS := by
    intro p hp
    rcases le_total 0 (p.1 - p.2) with h1 | h1 <;> rcases le_total 0 (p.1 + p.2) with h2 | h2
    · exact Or.inl ⟨hp, h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hp, h1, h2⟩))
    · exact Or.inr (Or.inl ⟨hp, h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hp, h1, h2⟩))

  have hSectorE_props : ∀ p ∈ annSectorE,
      omega2D (omegaSectorAngleE p, omegaRadInv p) = p ∧
      omegaThetaCir p = QuotientAddGroup.mk (omegaSectorAngleE p) := by
    rintro p ⟨hp, h1, h2⟩
    have hp1_nonneg : 0 ≤ p.1 := by linarith
    have hp2_abs : |p.2| ≤ p.1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmax : max (|p.1|) (|p.2|) = p.1 := by
      rw [abs_of_nonneg hp1_nonneg]
      exact max_eq_left hp2_abs
    have hp1_lo : 1 ≤ p.1 := by linarith [hp.1]
    have hp1_hi : p.1 ≤ 2 := by linarith [hp.2]
    obtain ⟨hz_mem, hρ_eq⟩ := hRadInvMem p hp
    rw [hmax] at hρ_eq
    obtain ⟨hu_mem, htc_u⟩ := hTrapInv (p.2 / 2) (p.1 / 2) ⟨by linarith, by linarith⟩
      ⟨by linarith [(abs_le.mp hp2_abs).1], by linarith [(abs_le.mp hp2_abs).2]⟩
    have hτ_lo : 0 ≤ omegaSectorAngleE p := by dsimp [omegaSectorAngleE]; linarith [hu_mem.1]
    have hτ_hi : omegaSectorAngleE p ≤ 1 / 4 := by dsimp [omegaSectorAngleE]; linarith [hu_mem.2]
    have hEqQ0 := @hEq_Qstrip 0 (omegaSectorAngleE p, omegaRadInv p)
      ⟨by dsimp; norm_num; exact hτ_lo, by dsimp; norm_num; exact hτ_hi, hz_mem⟩
    refine ⟨?_, by dsimp only [omegaThetaCir]; rw [ite_eq_left ⟨h1, h2⟩]⟩
    rw [hEqQ0]
    dsimp only [F_quarter]
    rw [ite_eq_left (by norm_num), show ((0 / 4 : ℤ) : ℝ) = 0 by norm_num, sub_zero, hρ_eq,
      show -1 + 8 * omegaSectorAngleE p = trapCoordInv (p.2 / 2) (p.1 / 2) by
        dsimp [omegaSectorAngleE]; ring, htc_u]
    exact Prod.ext (by ring) (by ring)

  have hSectorN_props : ∀ p ∈ annSectorN,
      omega2D (omegaSectorAngleN p, omegaRadInv p) = p ∧
      omegaThetaCir p = QuotientAddGroup.mk (omegaSectorAngleN p) := by
    rintro p ⟨hp, h1, h2⟩
    have hp2_nonneg : 0 ≤ p.2 := by linarith
    have hp1_abs : |p.1| ≤ p.2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmax : max (|p.1|) (|p.2|) = p.2 := by
      rw [abs_of_nonneg hp2_nonneg]
      exact max_eq_right hp1_abs
    have hp2_lo : 1 ≤ p.2 := by linarith [hp.1]
    have hp2_hi : p.2 ≤ 2 := by linarith [hp.2]
    obtain ⟨hz_mem, hρ_eq⟩ := hRadInvMem p hp
    rw [hmax] at hρ_eq
    obtain ⟨hu_mem, htc_u⟩ := hTrapInv (p.1 / 2) (p.2 / 2) ⟨by linarith, by linarith⟩
      ⟨by linarith [(abs_le.mp hp1_abs).1], by linarith [(abs_le.mp hp1_abs).2]⟩
    have hτ_lo : 1 / 4 ≤ omegaSectorAngleN p := by dsimp [omegaSectorAngleN]; linarith [hu_mem.2]
    have hτ_hi : omegaSectorAngleN p ≤ 1 / 2 := by dsimp [omegaSectorAngleN]; linarith [hu_mem.1]
    have hEqQ1 := @hEq_Qstrip 1 (omegaSectorAngleN p, omegaRadInv p)
      ⟨by dsimp; norm_num; exact hτ_lo, by dsimp; norm_num; exact hτ_hi, hz_mem⟩
    refine ⟨?_, ?_⟩
    · rw [hEqQ1]
      dsimp only [F_quarter]
      rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num), show ((1 / 4 : ℤ) : ℝ) = 0 by norm_num,
        sub_zero, hρ_eq, show 3 - 8 * omegaSectorAngleN p = trapCoordInv (p.1 / 2) (p.2 / 2) by
          dsimp [omegaSectorAngleN]; ring, htc_u]
      exact Prod.ext (by ring) (by ring)
    · dsimp only [omegaThetaCir]
      by_cases hb1 : 0 ≤ p.1 - p.2 ∧ 0 ≤ p.1 + p.2
      · rw [ite_eq_left hb1]
        have hp_eq : p.1 = p.2 := by linarith [hb1.1]
        have hti1 := (hTrapEnds (p.2 / 2) ⟨by linarith, by linarith⟩).2.2.1
        congr 1
        dsimp only [omegaSectorAngleE, omegaSectorAngleN]
        rw [hp_eq, hti1]
        ring
      · rw [ite_eq_right hb1, ite_eq_left ⟨h1, h2⟩]

  have hSectorW_props : ∀ p ∈ annSectorW,
      omega2D (omegaSectorAngleW p, omegaRadInv p) = p ∧
      omegaThetaCir p = QuotientAddGroup.mk (omegaSectorAngleW p) := by
    rintro p ⟨hp, h1, h2⟩
    have hnp1_nonneg : 0 ≤ -p.1 := by linarith
    have hp2_abs : |p.2| ≤ -p.1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmax : max (|p.1|) (|p.2|) = -p.1 := by
      have hp1_abs : |p.1| = -p.1 := abs_of_nonpos (by linarith)
      rw [hp1_abs]
      exact max_eq_left hp2_abs
    have hnp1_lo : 1 ≤ -p.1 := by linarith [hp.1]
    have hnp1_hi : -p.1 ≤ 2 := by linarith [hp.2]
    obtain ⟨hz_mem, hρ_eq⟩ := hRadInvMem p hp
    rw [hmax] at hρ_eq
    obtain ⟨hu_mem, htc_u⟩ := hTrapInv (p.2 / 2) (-p.1 / 2) ⟨by linarith, by linarith⟩
      ⟨by linarith [(abs_le.mp hp2_abs).1], by linarith [(abs_le.mp hp2_abs).2]⟩
    have hτ_lo : 1 / 2 ≤ omegaSectorAngleW p := by dsimp [omegaSectorAngleW]; linarith [hu_mem.2]
    have hτ_hi : omegaSectorAngleW p ≤ 3 / 4 := by dsimp [omegaSectorAngleW]; linarith [hu_mem.1]
    have hEqQ2 := @hEq_Qstrip 2 (omegaSectorAngleW p, omegaRadInv p)
      ⟨by dsimp; norm_num; exact hτ_lo, by dsimp; norm_num; exact hτ_hi, hz_mem⟩
    refine ⟨?_, ?_⟩
    · rw [hEqQ2]
      dsimp only [F_quarter]
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left (by norm_num),
        show ((2 / 4 : ℤ) : ℝ) = 0 by norm_num, sub_zero, hρ_eq,
        show 5 - 8 * omegaSectorAngleW p = trapCoordInv (p.2 / 2) (-p.1 / 2) by
          dsimp [omegaSectorAngleW]; ring, htc_u]
      exact Prod.ext (by ring) (by ring)
    · have hnb1 : ¬ (0 ≤ p.1 - p.2 ∧ 0 ≤ p.1 + p.2) := by
        intro hb1
        exact hAnnNotZero p hp ⟨by linarith [hb1.1, hb1.2], by linarith [hb1.1, hb1.2]⟩
      dsimp only [omegaThetaCir]
      rw [ite_eq_right hnb1]
      by_cases hb2 : p.1 - p.2 ≤ 0 ∧ 0 ≤ p.1 + p.2
      · rw [ite_eq_left hb2]
        have hp_eq : p.2 = -p.1 := by linarith [hb2.2]
        obtain ⟨_, _, hti1, htim1⟩ := hTrapEnds (-p.1 / 2) ⟨by linarith, by linarith⟩
        congr 1
        dsimp only [omegaSectorAngleN, omegaSectorAngleW]
        rw [hp_eq, show p.1 / 2 = -(-p.1 / 2) by ring, htim1, hti1]
        ring
      · rw [ite_eq_right hb2, ite_eq_left ⟨h1, h2⟩]

  have hSectorS_props : ∀ p ∈ annSectorS,
      omega2D (omegaSectorAngleS p, omegaRadInv p) = p ∧
      omegaThetaCir p = QuotientAddGroup.mk (omegaSectorAngleS p) := by
    rintro p ⟨hp, h1, h2⟩
    have hnp2_nonneg : 0 ≤ -p.2 := by linarith
    have hp1_abs : |p.1| ≤ -p.2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmax : max (|p.1|) (|p.2|) = -p.2 := by
      have hp2_abs : |p.2| = -p.2 := abs_of_nonpos (by linarith)
      rw [hp2_abs]
      exact max_eq_right hp1_abs
    have hnp2_lo : 1 ≤ -p.2 := by linarith [hp.1]
    have hnp2_hi : -p.2 ≤ 2 := by linarith [hp.2]
    obtain ⟨hz_mem, hρ_eq⟩ := hRadInvMem p hp
    rw [hmax] at hρ_eq
    obtain ⟨hu_mem, htc_u⟩ := hTrapInv (p.1 / 2) (-p.2 / 2) ⟨by linarith, by linarith⟩
      ⟨by linarith [(abs_le.mp hp1_abs).1], by linarith [(abs_le.mp hp1_abs).2]⟩
    have hτ_lo : 3 / 4 ≤ omegaSectorAngleS p := by dsimp [omegaSectorAngleS]; linarith [hu_mem.1]
    have hτ_hi : omegaSectorAngleS p ≤ 1 := by dsimp [omegaSectorAngleS]; linarith [hu_mem.2]
    have hEqQ3 := @hEq_Qstrip 3 (omegaSectorAngleS p, omegaRadInv p)
      ⟨by dsimp; norm_num; exact hτ_lo, by dsimp; norm_num; exact hτ_hi, hz_mem⟩
    refine ⟨?_, ?_⟩
    · rw [hEqQ3]
      dsimp only [F_quarter]
      rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
        show ((3 / 4 : ℤ) : ℝ) = 0 by norm_num, sub_zero, hρ_eq,
        show -7 + 8 * omegaSectorAngleS p = trapCoordInv (p.1 / 2) (-p.2 / 2) by
          dsimp [omegaSectorAngleS]; ring, htc_u]
      exact Prod.ext (by dsimp; ring) (by dsimp; ring)
    · dsimp only [omegaThetaCir]
      by_cases hb1 : 0 ≤ p.1 - p.2 ∧ 0 ≤ p.1 + p.2
      · rw [ite_eq_left hb1]
        have hp_eq : p.1 = -p.2 := by linarith [hb1.2]
        obtain ⟨_, _, hti1, htim1⟩ := hTrapEnds (-p.2 / 2) ⟨by linarith, by linarith⟩
        refine hCirEqOfInt _ _ (-1) ?_
        dsimp only [omegaSectorAngleE, omegaSectorAngleS]
        rw [hp_eq, show p.2 / 2 = -(-p.2 / 2) by ring, htim1, hti1]
        push_cast
        ring
      · rw [ite_eq_right hb1]
        have hnb2 : ¬ (p.1 - p.2 ≤ 0 ∧ 0 ≤ p.1 + p.2) := by
          intro hb2
          exact hAnnNotZero p hp ⟨by linarith [hb2.1, hb2.2], by linarith [hb2.1, hb2.2]⟩
        rw [ite_eq_right hnb2]
        by_cases hb3 : p.1 - p.2 ≤ 0 ∧ p.1 + p.2 ≤ 0
        · rw [ite_eq_left hb3]
          have hp_eq : p.1 = p.2 := by linarith [hb3.1]
          obtain ⟨_, _, _, htim1⟩ := hTrapEnds (-p.2 / 2) ⟨by linarith, by linarith⟩
          congr 1
          dsimp only [omegaSectorAngleW, omegaSectorAngleS]
          rw [hp_eq, show p.2 / 2 = -(-p.2 / 2) by ring, htim1]
          ring
        · rw [ite_eq_right hb3]

  have hCont_Θcir : ContinuousOn omegaThetaCir annulusSq12 := by
    have hCont_max2D : Continuous (fun p : ℝ × ℝ => max (|p.1|) (|p.2|)) :=
      continuous_fst.abs.max continuous_snd.abs
    have hCl_ann : IsClosed annulusSq12 :=
      (isClosed_le continuous_const hCont_max2D).inter
        (isClosed_le hCont_max2D continuous_const)
    have hCl_E : IsClosed annSectorE := hCl_ann.inter
      ((isClosed_le continuous_const (continuous_fst.sub continuous_snd)).inter
        (isClosed_le continuous_const (continuous_fst.add continuous_snd)))
    have hCl_N : IsClosed annSectorN := hCl_ann.inter
      ((isClosed_le (continuous_fst.sub continuous_snd) continuous_const).inter
        (isClosed_le continuous_const (continuous_fst.add continuous_snd)))
    have hCl_W : IsClosed annSectorW := hCl_ann.inter
      ((isClosed_le (continuous_fst.sub continuous_snd) continuous_const).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    have hCl_S : IsClosed annSectorS := hCl_ann.inter
      ((isClosed_le continuous_const (continuous_fst.sub continuous_snd)).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    have hContE : Continuous (fun p : ℝ × ℝ =>
        (QuotientAddGroup.mk (omegaSectorAngleE p) : AddCircle (1 : ℝ))) :=
      QuotientAddGroup.continuous_mk.comp
        ((continuous_const.add (hCont_trapInv.comp
          ((continuous_snd.div_const 2).prodMk (continuous_fst.div_const 2)))).div_const 8)
    have hContN : Continuous (fun p : ℝ × ℝ =>
        (QuotientAddGroup.mk (omegaSectorAngleN p) : AddCircle (1 : ℝ))) :=
      QuotientAddGroup.continuous_mk.comp
        ((continuous_const.sub (hCont_trapInv.comp
          ((continuous_fst.div_const 2).prodMk (continuous_snd.div_const 2)))).div_const 8)
    have hContW : Continuous (fun p : ℝ × ℝ =>
        (QuotientAddGroup.mk (omegaSectorAngleW p) : AddCircle (1 : ℝ))) :=
      QuotientAddGroup.continuous_mk.comp
        ((continuous_const.sub (hCont_trapInv.comp
          ((continuous_snd.div_const 2).prodMk (continuous_fst.neg.div_const 2)))).div_const 8)
    have hContS : Continuous (fun p : ℝ × ℝ =>
        (QuotientAddGroup.mk (omegaSectorAngleS p) : AddCircle (1 : ℝ))) :=
      QuotientAddGroup.continuous_mk.comp
        ((continuous_const.add (hCont_trapInv.comp
          ((continuous_fst.div_const 2).prodMk (continuous_snd.neg.div_const 2)))).div_const 8)
    have hEN : ContinuousOn omegaThetaCir (annSectorE ∪ annSectorN) :=
      (hContE.continuousOn.congr (fun p hp => (hSectorE_props p hp).2)).union_of_isClosed
        (hContN.continuousOn.congr (fun p hp => (hSectorN_props p hp).2)) hCl_E hCl_N
    have hWS : ContinuousOn omegaThetaCir (annSectorW ∪ annSectorS) :=
      (hContW.continuousOn.congr (fun p hp => (hSectorW_props p hp).2)).union_of_isClosed
        (hContS.continuousOn.congr (fun p hp => (hSectorS_props p hp).2)) hCl_W hCl_S
    have hUnion : (annSectorE ∪ annSectorN) ∪ (annSectorW ∪ annSectorS) = annulusSq12 := by
      ext p
      constructor
      · rintro ((h | h) | (h | h)) <;> exact h.1
      · intro hp
        rcases hSectorCover p hp with h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    rw [← hUnion]
    exact hEN.union_of_isClosed hWS (hCl_E.union hCl_N) (hCl_W.union hCl_S)

  have hΘcir_fwd : ∀ θ : ℝ, ∀ z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
      omegaThetaCir (omega2D (θ, z)) = QuotientAddGroup.mk θ := by
    intro θ z hz
    let k : ℤ := Int.floor θ
    let t : ℝ := θ - (k : ℝ)
    have ht0 : 0 ≤ t := by dsimp only [t, k]; linarith [Int.floor_le θ]
    have ht1 : t < 1 := by dsimp only [t, k]; linarith [Int.lt_floor_add_one θ]
    let ρ : ℝ := 3 / 2 + (8 / 3) * z
    have hr_mem : ρ / 2 ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by dsimp [ρ]; linarith [hz.1], by dsimp [ρ]; linarith [hz.2]⟩
    have hp_ann : omega2D (θ, z) ∈ annulusSq12 := (hOmgNorm θ z hz).2
    have hCir_t : (QuotientAddGroup.mk t : AddCircle (1 : ℝ)) = QuotientAddGroup.mk θ :=
      hCirEqOfInt t θ (-k) (by dsimp [t]; push_cast; ring)
    rw [← hCir_t]
    by_cases h1 : t < 1 / 4
    · have hp_eq : omega2D (θ, z) = (ρ, 2 * trapCoord (-1 + 8 * t) (ρ / 2)) := by
        unfold omega2D; dsimp only; exact ite_eq_left h1
      obtain ⟨hb, hinv⟩ := hTrapFwd (-1 + 8 * t) (ρ / 2) hr_mem ⟨by linarith, by linarith⟩
      have hpE : omega2D (θ, z) ∈ annSectorE := by
        refine ⟨hp_ann, ?_, ?_⟩ <;> rw [hp_eq] <;> dsimp only <;> linarith [hb.1, hb.2]
      rw [(hSectorE_props _ hpE).2]
      congr 1
      dsimp only [omegaSectorAngleE]
      rw [hp_eq]
      dsimp only
      rw [show 2 * trapCoord (-1 + 8 * t) (ρ / 2) / 2 = trapCoord (-1 + 8 * t) (ρ / 2) by ring,
        hinv]
      ring
    · by_cases h2 : t < 1 / 2
      · have hp_eq : omega2D (θ, z) = (2 * trapCoord (3 - 8 * t) (ρ / 2), ρ) := by
          unfold omega2D; dsimp only; rw [ite_eq_right h1, ite_eq_left h2]
        obtain ⟨hb, hinv⟩ := hTrapFwd (3 - 8 * t) (ρ / 2) hr_mem ⟨by linarith, by linarith⟩
        have hpN : omega2D (θ, z) ∈ annSectorN := by
          refine ⟨hp_ann, ?_, ?_⟩ <;> rw [hp_eq] <;> dsimp only <;> linarith [hb.1, hb.2]
        rw [(hSectorN_props _ hpN).2]
        congr 1
        dsimp only [omegaSectorAngleN]
        rw [hp_eq]
        dsimp only
        rw [show 2 * trapCoord (3 - 8 * t) (ρ / 2) / 2 = trapCoord (3 - 8 * t) (ρ / 2) by ring,
          hinv]
        ring
      · by_cases h3 : t < 3 / 4
        · have hp_eq : omega2D (θ, z) = (-ρ, 2 * trapCoord (5 - 8 * t) (ρ / 2)) := by
            unfold omega2D; dsimp only; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          obtain ⟨hb, hinv⟩ := hTrapFwd (5 - 8 * t) (ρ / 2) hr_mem ⟨by linarith, by linarith⟩
          have hpW : omega2D (θ, z) ∈ annSectorW := by
            refine ⟨hp_ann, ?_, ?_⟩ <;> rw [hp_eq] <;> dsimp only <;> linarith [hb.1, hb.2]
          rw [(hSectorW_props _ hpW).2]
          congr 1
          dsimp only [omegaSectorAngleW]
          rw [hp_eq]
          dsimp only
          rw [show 2 * trapCoord (5 - 8 * t) (ρ / 2) / 2 = trapCoord (5 - 8 * t) (ρ / 2) by ring,
            show -(-ρ) / 2 = ρ / 2 by ring, hinv]
          ring
        · have hp_eq : omega2D (θ, z) = (2 * trapCoord (-7 + 8 * t) (ρ / 2), -ρ) := by
            unfold omega2D; dsimp only; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          obtain ⟨hb, hinv⟩ := hTrapFwd (-7 + 8 * t) (ρ / 2) hr_mem ⟨by linarith, by linarith⟩
          have hpS : omega2D (θ, z) ∈ annSectorS := by
            refine ⟨hp_ann, ?_, ?_⟩ <;> rw [hp_eq] <;> dsimp only <;> linarith [hb.1, hb.2]
          rw [(hSectorS_props _ hpS).2]
          congr 1
          dsimp only [omegaSectorAngleS]
          rw [hp_eq]
          dsimp only
          rw [show 2 * trapCoord (-7 + 8 * t) (ρ / 2) / 2 = trapCoord (-7 + 8 * t) (ρ / 2) by ring,
            show -(-ρ) / 2 = ρ / 2 by ring, hinv]
          ring

  have hOmgInj : ∀ θ₁ z₁ θ₂ z₂ : ℝ,
      z₁ ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) →
      z₂ ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) →
      omega2D (θ₁, z₁) = omega2D (θ₂, z₂) →
      z₁ = z₂ ∧ ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) := by
    intro θ₁ z₁ θ₂ z₂ hz₁ hz₂ hEq
    have hn₁ := (hOmgNorm θ₁ z₁ hz₁).1
    have hn₂ := (hOmgNorm θ₂ z₂ hz₂).1
    rw [hEq] at hn₁
    have hz_eq : z₁ = z₂ := by linarith
    have hCir : (QuotientAddGroup.mk θ₁ : AddCircle (1 : ℝ)) = QuotientAddGroup.mk θ₂ := by
      rw [← hΘcir_fwd θ₁ z₁ hz₁, ← hΘcir_fwd θ₂ z₂ hz₂, hEq]
    exact ⟨hz_eq, hCirDiffInt θ₁ θ₂ hCir⟩

  have hOmgSurj : ∀ p ∈ annulusSq12, ∃ θ : ℝ, ∃ z ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16),
      omega2D (θ, z) = p := by
    intro p hp
    have hz_mem := (hRadInvMem p hp).1
    rcases hSectorCover p hp with hE | hN | hW | hS
    · exact ⟨omegaSectorAngleE p, omegaRadInv p, hz_mem, (hSectorE_props p hE).1⟩
    · exact ⟨omegaSectorAngleN p, omegaRadInv p, hz_mem, (hSectorN_props p hN).1⟩
    · exact ⟨omegaSectorAngleW p, omegaRadInv p, hz_mem, (hSectorW_props p hW).1⟩
    · exact ⟨omegaSectorAngleS p, omegaRadInv p, hz_mem, (hSectorS_props p hS).1⟩

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mkR3 : Continuous (fun q : ℝ × ℝ × ℝ => BraidClosure.mkR3 q.1 q.2.1 q.2.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd

  have hAffCoord : ∀ (A : R3 →ᵃ[ℝ] R3) (i : Fin 3),
      ∃ (w : R3) (c : ℝ), ∀ p : R3, (A p) i = inner ℝ w p + c := by
    intro A i
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    let w : R3 := BraidClosure.mkR3 ((A.linear e₀) i) ((A.linear e₁) i) ((A.linear e₂) i)
    refine ⟨w, (A 0) i, fun p => ?_⟩
    have hp : p = p 0 • e₀ + p 1 • e₁ + p 2 • e₂ := by
      ext j
      fin_cases j <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
    have hAp : A p = A.linear p + A 0 := congrFun A.decomp p
    have hlin : (A.linear p) i =
        p 0 * (A.linear e₀) i + p 1 * (A.linear e₁) i + p 2 * (A.linear e₂) i := by
      conv_lhs => rw [hp]
      simp [map_add, map_smul]
    have hinn : inner ℝ w p =
        p 0 * (A.linear e₀) i + p 1 * (A.linear e₁) i + p 2 * (A.linear e₂) i := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [w, BraidClosure.mkR3]
    have hadd : (A p) i = (A.linear p) i + (A 0) i := by
      rw [hAp]
      rfl
    rw [hadd, hlin, hinn]

  have hConstPA : ∀ c : ℝ, IsGlobalPA (fun _ : R3 => c) := by
    intro c
    simpa only [inner_zero_left, zero_add] using hAffPA 0 c

  have hAbsPA : ∀ f : R3 → ℝ, IsGlobalPA f → IsGlobalPA (fun x => |f x|) := by
    intro f hf
    have hEq : (fun x : R3 => |f x|) = (fun x : R3 => max (f x) ((-1 : ℝ) * f x)) := by
      funext x
      rw [neg_one_mul, abs_eq_max_neg]
    rw [hEq]
    exact (hLatPA f (fun x => (-1 : ℝ) * f x) hf (hSmulPA (-1) f hf)).2.2.1

  have hTrapInvPA : ∀ f g : R3 → ℝ, IsGlobalPA f → IsGlobalPA g →
      IsGlobalPA (fun x => trapCoordInv (f x) (g x)) := by
    intro f g hf hg
    unfold trapCoordInv
    have hd : IsGlobalPA (fun x => g x - 1 / 2) := (hLatPA g _ hg (hConstPA (1 / 2))).2.1
    have h1 : IsGlobalPA (fun x => 2 * (f x + (g x - 1 / 2))) :=
      hSmulPA 2 _ (hLatPA f _ hf hd).1
    have h2 : IsGlobalPA (fun x => 2 * (f x - (g x - 1 / 2))) :=
      hSmulPA 2 _ (hLatPA f _ hf hd).2.1
    exact (hLatPA _ _ h1 (hLatPA f _ hf h2).2.2.1).2.2.2

  have hCoord2PA : IsGlobalPA (fun p : R3 => p 2) := by
    have h := hAffPA (BraidClosure.mkR3 0 0 1) 0
    have hEq : (fun x : R3 => inner ℝ (BraidClosure.mkR3 0 0 1) x + 0) = (fun p : R3 => p 2) := by
      funext x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3]
    rwa [hEq] at h

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
        have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
        rw [hEq]
        exact isClosed_univ
    | cons p rest ih =>
        have hEq : polyCellSet (p :: rest) =
            {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet rest := by
          ext x
          simp [polyCellSet]
        rw [hEq]
        exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hConvexCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    change inner ℝ p.1 (a • x + b • y) ≤ p.2
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hSingPart : ∀ C : PolyCell3, (interior (polyCellSet C)).Nonempty →
      IsPolyCellPartition (polyCellSet C) [C] := by
    intro C hInt
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH
      rwa [hH]
    · intro i j hij
      have hi1 : i.val < 1 := i.isLt
      have hj1 : j.val < 1 := j.isLt
      exact absurd (Fin.ext (by omega)) hij
    · ext x
      simp

  have hSplit1 : ∀ (H : PolyCell3) (w : R3) (c : ℝ),
      (interior (polyCellSet H)).Nonempty →
      ∃ L : List PolyCell3,
        IsPolyCellPartition (polyCellSet H) L ∧
        ∀ C ∈ L, (∀ x ∈ polyCellSet C, inner ℝ w x ≤ c) ∨
          (∀ x ∈ polyCellSet C, c ≤ inner ℝ w x) := by
    intro H w c hIntH
    let P : Set R3 := polyCellSet H
    have hClP : IsClosed P := hClosedCell H
    have hConvP : Convex ℝ P := hConvexCell H
    have hClosEq : closure (interior P) = P :=
      (hConvP.closure_interior_eq_closure_of_nonempty_interior hIntH).trans hClP.closure_eq
    by_cases hPos : ∃ z ∈ interior P, c < inner ℝ w z
    · by_cases hNeg : ∃ z ∈ interior P, inner ℝ w z < c
      · rcases hPos with ⟨z_pos, hz_pos_int, hz_pos_gt⟩
        rcases hNeg with ⟨z_neg, hz_neg_int, hz_neg_lt⟩
        have hw_ne : w ≠ 0 := by
          intro hw0
          rw [hw0, inner_zero_left] at hz_pos_gt hz_neg_lt
          linarith
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        let H_le : PolyCell3 := (w, c) :: H
        let H_ge : PolyCell3 := (-w, -c) :: H
        have hSet_le : polyCellSet H_le = {x : R3 | inner ℝ w x ≤ c} ∩ P := by
          ext x
          simp [H_le, P, polyCellSet]
        have hSet_ge : polyCellSet H_ge = {x : R3 | c ≤ inner ℝ w x} ∩ P := by
          ext x
          simp only [H_ge, P, polyCellSet, List.mem_cons, forall_eq_or_imp, inner_neg_left,
            Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
        have hOpen_neg : IsOpen {x : R3 | inner ℝ w x < c} :=
          isOpen_lt (continuous_const.inner continuous_id) continuous_const
        have hInt_le : (interior (polyCellSet H_le)).Nonempty := by
          refine ⟨z_neg, interior_maximal ?_ (hOpen_neg.inter isOpen_interior)
            ⟨hz_neg_lt, hz_neg_int⟩⟩
          rw [hSet_le]
          rintro x ⟨hx1, hx2⟩
          exact ⟨le_of_lt (show inner ℝ w x < c from hx1), interior_subset hx2⟩
        have hOpen_pos : IsOpen {x : R3 | c < inner ℝ w x} :=
          isOpen_lt continuous_const (continuous_const.inner continuous_id)
        have hInt_ge : (interior (polyCellSet H_ge)).Nonempty := by
          refine ⟨z_pos, interior_maximal ?_ (hOpen_pos.inter isOpen_interior)
            ⟨hz_pos_gt, hz_pos_int⟩⟩
          rw [hSet_ge]
          rintro x ⟨hx1, hx2⟩
          exact ⟨le_of_lt (show c < inner ℝ w x from hx1), interior_subset hx2⟩
        have hDisj_lg : Disjoint (interior (polyCellSet H_le)) (interior (polyCellSet H_ge)) := by
          rw [Set.disjoint_left]
          intro x hx_le hx_ge
          have hx_le' : inner ℝ w x ≤ c := by
            have h := interior_subset hx_le; rw [hSet_le] at h; exact h.1
          have hx_ge' : c ≤ inner ℝ w x := by
            have h := interior_subset hx_ge; rw [hSet_ge] at h; exact h.1
          have hx_eq : inner ℝ w x = c := le_antisymm hx_le' hx_ge'
          obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx_le)
          let t : ℝ := ε / (2 * ‖w‖)
          have ht_pos : 0 < t := div_pos hε (mul_pos (by norm_num) hw_pos)
          let y : R3 := x + t • w
          have hy_ball : y ∈ Metric.ball x ε := by
            rw [Metric.mem_ball, dist_eq_norm, show y - x = t • w by dsimp [y]; abel,
              norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
            have hcalc : t * ‖w‖ = ε / 2 := by
              dsimp [t]
              field_simp [ne_of_gt hw_pos]
            linarith
          have hy_le : inner ℝ w y ≤ c := by
            have h := interior_subset (hBall hy_ball)
            rw [hSet_le] at h
            exact h.1
          have hy_val : inner ℝ w y = c + t * ‖w‖ ^ 2 := by
            dsimp [y]
            rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hx_eq]
          have hpos_term : 0 < t * ‖w‖ ^ 2 := mul_pos ht_pos (pow_pos hw_pos 2)
          linarith
        refine ⟨[H_le, H_ge], ⟨?_, ?_, ?_⟩, ?_⟩
        · intro C hC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl
          · exact hInt_le
          · exact hInt_ge
        · intro i j hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hDisj_lg
          · exact hDisj_lg.symm
          · exact absurd rfl hij
        · ext x
          simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq,
            exists_eq_or_imp, exists_eq_left, hSet_le, hSet_ge, Set.mem_inter_iff]
          constructor
          · intro hxP
            rcases le_total (inner ℝ w x) c with hle | hge
            · exact Or.inl ⟨hle, hxP⟩
            · exact Or.inr ⟨hge, hxP⟩
          · rintro (⟨_, hxP⟩ | ⟨_, hxP⟩) <;> exact hxP
        · intro C hC
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
          rcases hC with rfl | rfl
          · left; intro x hx; rw [hSet_le] at hx; exact hx.1
          · right; intro x hx; rw [hSet_ge] at hx; exact hx.1
      · refine ⟨[H], hSingPart H hIntH, ?_⟩
        intro C hC
        simp only [List.mem_singleton] at hC
        rw [hC]
        right
        have hSubInt : interior P ⊆ {x : R3 | c ≤ inner ℝ w x} := by
          intro z hz
          by_contra hlt
          exact hNeg ⟨z, hz, not_le.mp hlt⟩
        have hSubP : P ⊆ {x : R3 | c ≤ inner ℝ w x} := by
          rw [← hClosEq]
          exact closure_minimal hSubInt
            (isClosed_le continuous_const (continuous_const.inner continuous_id))
        exact fun x hx => hSubP hx
    · refine ⟨[H], hSingPart H hIntH, ?_⟩
      intro C hC
      simp only [List.mem_singleton] at hC
      rw [hC]
      left
      have hSubInt : interior P ⊆ {x : R3 | inner ℝ w x ≤ c} := by
        intro z hz
        by_contra hgt
        exact hPos ⟨z, hz, not_le.mp hgt⟩
      have hSubP : P ⊆ {x : R3 | inner ℝ w x ≤ c} := by
        rw [← hClosEq]
        exact closure_minimal hSubInt
          (isClosed_le (continuous_const.inner continuous_id) continuous_const)
      exact fun x hx => hSubP hx

  let IntDisjRel : PolyCell3 → PolyCell3 → Prop := fun H₁ H₂ =>
    Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))

  have hPairwiseIff : ∀ cells : List PolyCell3,
      (∀ i j : Fin cells.length, i ≠ j →
        Disjoint (interior (polyCellSet cells[i])) (interior (polyCellSet cells[j]))) ↔
      List.Pairwise IntDisjRel cells := by
    intro cells
    rw [List.pairwise_iff_getElem]
    constructor
    · intro h i j hi hj hlt
      exact h ⟨i, hi⟩ ⟨j, hj⟩ (fun heq => by have := Fin.mk.inj heq; omega)
    · intro h i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact h i.val j.val i.isLt j.isLt hlt
      · exact absurd (Fin.ext heq) hij
      · exact (h j.val i.val j.isLt i.isLt hgt).symm

  let HasAffineCellPart : Set R3 → (R3 → R3) → Prop := fun Y F =>
    ∃ L : List PolyCell3, IsPolyCellPartition Y L ∧
      ∀ D ∈ L, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet D)

  have hFlattenList : ∀ (L : List PolyCell3) (F : R3 → R3),
      (∀ H ∈ L, (interior (polyCellSet H)).Nonempty) →
      List.Pairwise IntDisjRel L →
      (∀ H ∈ L, HasAffineCellPart (polyCellSet H) F) →
      ∃ outL : List PolyCell3,
        IsPolyCellPartition {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} outL ∧
        ∀ D ∈ outL, (∃ H ∈ L, polyCellSet D ⊆ polyCellSet H) ∧
          ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn F A (polyCellSet D) := by
    intro L F
    induction L with
    | nil =>
        intro _ _ _
        refine ⟨[], ⟨?_, ?_, ?_⟩, ?_⟩
        · intro H hH; cases hH
        · intro i; exact Fin.elim0 i
        · ext x; simp
        · intro D hD; cases hD
    | cons H rest ih =>
        intro hIntL hPairL hSubL
        rw [List.pairwise_cons] at hPairL
        obtain ⟨hDisjH, hPairRest⟩ := hPairL
        obtain ⟨subH, ⟨hInt_subH, hDisj_subH, hUnion_subH⟩, hAff_subH⟩ :=
          hSubL H List.mem_cons_self
        obtain ⟨subRest, ⟨hInt_subR, hDisj_subR, hUnion_subR⟩, hProps_subR⟩ :=
          ih (fun H' hH' => hIntL H' (List.mem_cons_of_mem _ hH'))
            hPairRest (fun H' hH' => hSubL H' (List.mem_cons_of_mem _ hH'))
        have hSub_in_H : ∀ C ∈ subH, polyCellSet C ⊆ polyCellSet H := by
          intro C hC x hx
          rw [hUnion_subH]
          exact ⟨C, hC, hx⟩
        have hPair_app : List.Pairwise IntDisjRel (subH ++ subRest) := by
          rw [List.pairwise_append]
          refine ⟨(hPairwiseIff subH).mp hDisj_subH, (hPairwiseIff subRest).mp hDisj_subR, ?_⟩
          intro C hC D hD
          obtain ⟨⟨H', hH'_mem, hD_sub⟩, _⟩ := hProps_subR D hD
          exact (hDisjH H' hH'_mem).mono (interior_mono (hSub_in_H C hC)) (interior_mono hD_sub)
        refine ⟨subH ++ subRest, ⟨?_, (hPairwiseIff _).mpr hPair_app, ?_⟩, ?_⟩
        · intro D hD
          rcases List.mem_append.mp hD with h1 | h2
          · exact hInt_subH D h1
          · exact hInt_subR D h2
        · ext x
          simp only [List.mem_cons, List.mem_append, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨H₀, rfl | hH₀, hx⟩
            · rw [hUnion_subH] at hx
              rcases hx with ⟨C, hC, hxC⟩
              exact ⟨C, Or.inl hC, hxC⟩
            · have hxR : x ∈ {y : R3 | ∃ H' ∈ rest, y ∈ polyCellSet H'} := ⟨H₀, hH₀, hx⟩
              rw [hUnion_subR] at hxR
              rcases hxR with ⟨D, hD, hxD⟩
              exact ⟨D, Or.inr hD, hxD⟩
          · rintro ⟨D, h1 | h2, hxD⟩
            · exact ⟨H, Or.inl rfl, hSub_in_H D h1 hxD⟩
            · have hxR : x ∈ {y : R3 | ∃ D' ∈ subRest, y ∈ polyCellSet D'} := ⟨D, h2, hxD⟩
              rw [← hUnion_subR] at hxR
              rcases hxR with ⟨H', hH', hxH'⟩
              exact ⟨H', Or.inr hH', hxH'⟩
        · intro D hD
          rcases List.mem_append.mp hD with h1 | h2
          · exact ⟨⟨H, List.mem_cons_self, hSub_in_H D h1⟩, hAff_subH D h1⟩
          · obtain ⟨⟨H', hH', hSubD⟩, hAffD⟩ := hProps_subR D h2
            exact ⟨⟨H', List.mem_cons_of_mem _ hH', hSubD⟩, hAffD⟩

  have hFlattenPart : ∀ {Y : Set R3} {L : List PolyCell3} {F : R3 → R3},
      IsPolyCellPartition Y L →
      (∀ H ∈ L, HasAffineCellPart (polyCellSet H) F) →
      HasAffineCellPart Y F := by
    intro Y L F ⟨hInt, hDisj, hUnion⟩ hSub
    obtain ⟨outL, hPartOut, hPropsOut⟩ :=
      hFlattenList L F hInt ((hPairwiseIff L).mp hDisj) hSub
    rw [← hUnion] at hPartOut
    exact ⟨outL, hPartOut, fun D hD => (hPropsOut D hD).2⟩

  have hIntConstOnCell : ∀ (C : PolyCell3) (g : R3 → ℝ),
      (interior (polyCellSet C)).Nonempty →
      ContinuousOn g (polyCellSet C) →
      (∀ p ∈ polyCellSet C, ∃ k : ℤ, g p = (k : ℝ)) →
      ∃ n : ℤ, ∀ p ∈ polyCellSet C, g p = (n : ℝ) := by
    intro C g ⟨p₀, hp₀_int⟩ hCont_g hInt_g
    have hp₀ : p₀ ∈ polyCellSet C := interior_subset hp₀_int
    obtain ⟨n, hn⟩ := hInt_g p₀ hp₀
    have hPreImg : IsPreconnected (g '' polyCellSet C) :=
      (hConvexCell C).isPreconnected.image g hCont_g
    refine ⟨n, fun p hp => ?_⟩
    obtain ⟨k, hk⟩ := hInt_g p hp
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · exfalso
      have hkp1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
      have hmid : (k : ℝ) + 1 / 2 ∈ Set.Icc (g p) (g p₀) := by
        rw [hk, hn]
        exact ⟨by linarith, by linarith⟩
      have hmem := hPreImg.Icc_subset
        (Set.mem_image_of_mem g hp) (Set.mem_image_of_mem g hp₀) hmid
      rcases hmem with ⟨q, hq, hgq⟩
      obtain ⟨m, hm⟩ := hInt_g q hq
      have h2m : ((2 * m : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have h2m_int : 2 * m = 2 * k + 1 := by exact_mod_cast h2m
      omega
    · exact hk
    · exfalso
      have hnp1 : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ k)
      have hmid : (n : ℝ) + 1 / 2 ∈ Set.Icc (g p₀) (g p) := by
        rw [hk, hn]
        exact ⟨by linarith, by linarith⟩
      have hmem := hPreImg.Icc_subset
        (Set.mem_image_of_mem g hp₀) (Set.mem_image_of_mem g hp) hmid
      rcases hmem with ⟨q, hq, hgq⟩
      obtain ⟨m, hm⟩ := hInt_g q hq
      have h2m : ((2 * m : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have h2m_int : 2 * m = 2 * n + 1 := by exact_mod_cast h2m
      omega

  
  
  
  refine ⟨hOmgPer, hOmgNorm, hOmgCont, hOmgInj, hOmgSurj,
    hAffSq1N, hAffSq1S, hAffSq2N, hAffSq2S,
    hMapSq1N, hMapSq1S, hMapSq2N, hMapSq2S,
    omegaThetaCir, hCont_Θcir, hΘcir_fwd, ?_⟩
  intro z_a z_b Ψ_2D θ_lift _ _ _ hPA_Ψ hMapsLift hCont_θ
  let Φ_lift : ℝ × ℝ → ℝ × ℝ := fun q =>
    (θ_lift q, (3 / 8 : ℝ) * (max (|(Ψ_2D q).1|) (|(Ψ_2D q).2|) - 3 / 2))
  refine ⟨?_, ?_⟩
  · intro θ hθ z hz
    obtain ⟨hp_ann, hCir_lift⟩ := hMapsLift θ hθ z hz
    have hz_out : (Φ_lift (θ, z)).2 ∈ Set.Icc (-(3 / 16) : ℝ) (3 / 16) :=
      (hRadInvMem (Ψ_2D (θ, z)) hp_ann).1
    refine ⟨hz_out, ?_⟩
    rcases hSectorCover (Ψ_2D (θ, z)) hp_ann with hE | hN | hW | hS
    · obtain ⟨hRound, hCirSec⟩ := hSectorE_props _ hE
      rw [hCirSec] at hCir_lift
      obtain ⟨k, hk⟩ := hCirDiffInt _ _ hCir_lift
      have hθ_eq : θ_lift (θ, z) = omegaSectorAngleE (Ψ_2D (θ, z)) + (k : ℝ) := by linarith
      change omega2D (θ_lift (θ, z), omegaRadInv (Ψ_2D (θ, z))) = Ψ_2D (θ, z)
      rw [hθ_eq, hOmgPer, hRound]
    · obtain ⟨hRound, hCirSec⟩ := hSectorN_props _ hN
      rw [hCirSec] at hCir_lift
      obtain ⟨k, hk⟩ := hCirDiffInt _ _ hCir_lift
      have hθ_eq : θ_lift (θ, z) = omegaSectorAngleN (Ψ_2D (θ, z)) + (k : ℝ) := by linarith
      change omega2D (θ_lift (θ, z), omegaRadInv (Ψ_2D (θ, z))) = Ψ_2D (θ, z)
      rw [hθ_eq, hOmgPer, hRound]
    · obtain ⟨hRound, hCirSec⟩ := hSectorW_props _ hW
      rw [hCirSec] at hCir_lift
      obtain ⟨k, hk⟩ := hCirDiffInt _ _ hCir_lift
      have hθ_eq : θ_lift (θ, z) = omegaSectorAngleW (Ψ_2D (θ, z)) + (k : ℝ) := by linarith
      change omega2D (θ_lift (θ, z), omegaRadInv (Ψ_2D (θ, z))) = Ψ_2D (θ, z)
      rw [hθ_eq, hOmgPer, hRound]
    · obtain ⟨hRound, hCirSec⟩ := hSectorS_props _ hS
      rw [hCirSec] at hCir_lift
      obtain ⟨k, hk⟩ := hCirDiffInt _ _ hCir_lift
      have hθ_eq : θ_lift (θ, z) = omegaSectorAngleS (Ψ_2D (θ, z)) + (k : ℝ) := by linarith
      change omega2D (θ_lift (θ, z), omegaRadInv (Ψ_2D (θ, z))) = Ψ_2D (θ, z)
      rw [hθ_eq, hOmgPer, hRound]
  · let X_box : Set R3 := stripBandBox3 z_a z_b
    have hProj_mkR3 : ∀ (x y z : ℝ),
        (BraidClosure.mkR3 x y z) 0 = x ∧
        (BraidClosure.mkR3 x y z) 1 = y ∧
        (BraidClosure.mkR3 x y z) 2 = z := by
      intro x y z
      simp [BraidClosure.mkR3]
    have hCont_Ψ0 : ContinuousOn (fun p : R3 => (Ψ_2D (p 0, p 1)).1) X_box := by
      have h := (hCont_coord 0).comp_continuousOn hPA_Ψ.1
      refine h.congr (fun p _ => ?_)
      exact (hProj_mkR3 (Ψ_2D (p 0, p 1)).1 (Ψ_2D (p 0, p 1)).2 (p 2)).1.symm
    have hCont_Ψ1 : ContinuousOn (fun p : R3 => (Ψ_2D (p 0, p 1)).2) X_box := by
      have h := (hCont_coord 1).comp_continuousOn hPA_Ψ.1
      refine h.congr (fun p _ => ?_)
      exact (hProj_mkR3 (Ψ_2D (p 0, p 1)).1 (Ψ_2D (p 0, p 1)).2 (p 2)).2.1.symm
    have hCont_θp : ContinuousOn (fun p : R3 => θ_lift (p 0, p 1)) X_box :=
      hCont_θ.comp ((hCont_coord 0).prodMk (hCont_coord 1)).continuousOn
        (fun p hp => ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩)
    have hCont_radp : ContinuousOn
        (fun p : R3 => (3 / 8 : ℝ) * (max (|(Ψ_2D (p 0, p 1)).1|) (|(Ψ_2D (p 0, p 1)).2|) - 3 / 2))
        X_box :=
      continuousOn_const.mul
        ((continuous_max.comp_continuousOn (hCont_Ψ0.abs.prodMk hCont_Ψ1.abs)).sub continuousOn_const)
    have hCont_lift : ContinuousOn (liftStrip2D Φ_lift) X_box :=
      hCont_mkR3.comp_continuousOn
        (hCont_θp.prodMk (hCont_radp.prodMk (hCont_coord 2).continuousOn))
    obtain ⟨cells, hPart_X, hAff_X⟩ := hPA_Ψ.2
    refine ⟨hCont_lift, hFlattenPart hPart_X (fun H hH => ?_)⟩
    obtain ⟨A_H, hEq_AH⟩ := hAff_X H hH
    have hH_sub_X : polyCellSet H ⊆ X_box := by
      intro p hp
      dsimp only [X_box]
      rw [hPart_X.2.2]
      exact ⟨H, hH, hp⟩
    obtain ⟨w₀, c₀, hA0⟩ := hAffCoord A_H 0
    obtain ⟨w₁, c₁, hA1⟩ := hAffCoord A_H 1
    let X_A : R3 → ℝ := fun p => inner ℝ w₀ p + c₀
    let Y_A : R3 → ℝ := fun p => inner ℝ w₁ p + c₁
    have hPA_XA : IsGlobalPA X_A := hAffPA w₀ c₀
    have hPA_YA : IsGlobalPA Y_A := hAffPA w₁ c₁
    have hΨ_eq_XY : ∀ p ∈ polyCellSet H, Ψ_2D (p 0, p 1) = (X_A p, Y_A p) := by
      intro p hp
      have hlp := hEq_AH hp
      have hp0 := congrArg (fun v : R3 => v 0) hlp
      have hp1 := congrArg (fun v : R3 => v 1) hlp
      dsimp only [liftStrip2D] at hp0 hp1
      rw [(hProj_mkR3 _ _ _).1, hA0 p] at hp0
      rw [(hProj_mkR3 _ _ _).2.1, hA1 p] at hp1
      exact Prod.ext hp0 hp1
    have hPA_radA : IsGlobalPA (fun p : R3 => omegaRadInv (X_A p, Y_A p)) :=
      hSmulPA (3 / 8) _
        (hLatPA _ _ (hLatPA _ _ (hAbsPA X_A hPA_XA) (hAbsPA Y_A hPA_YA)).2.2.1
          (hConstPA (3 / 2))).2.1
    have hPA_angE : ∀ n : ℤ,
        IsGlobalPA (fun p : R3 => omegaSectorAngleE (X_A p, Y_A p) + (n : ℝ)) := by
      intro n
      have hEq : (fun p : R3 => omegaSectorAngleE (X_A p, Y_A p) + (n : ℝ)) =
          (fun p : R3 => (1 / 8 : ℝ) *
            (1 + trapCoordInv ((1 / 2 : ℝ) * Y_A p) ((1 / 2 : ℝ) * X_A p)) + (n : ℝ)) := by
        funext p
        dsimp only [omegaSectorAngleE]
        rw [show Y_A p / 2 = (1 / 2 : ℝ) * Y_A p by ring,
          show X_A p / 2 = (1 / 2 : ℝ) * X_A p by ring]
        ring
      rw [hEq]
      exact (hLatPA _ _
        (hSmulPA (1 / 8) _ (hLatPA _ _ (hConstPA 1)
          (hTrapInvPA _ _ (hSmulPA (1 / 2) Y_A hPA_YA) (hSmulPA (1 / 2) X_A hPA_XA))).1)
        (hConstPA (n : ℝ))).1
    have hPA_angN : ∀ n : ℤ,
        IsGlobalPA (fun p : R3 => omegaSectorAngleN (X_A p, Y_A p) + (n : ℝ)) := by
      intro n
      have hEq : (fun p : R3 => omegaSectorAngleN (X_A p, Y_A p) + (n : ℝ)) =
          (fun p : R3 => (1 / 8 : ℝ) *
            (3 - trapCoordInv ((1 / 2 : ℝ) * X_A p) ((1 / 2 : ℝ) * Y_A p)) + (n : ℝ)) := by
        funext p
        dsimp only [omegaSectorAngleN]
        rw [show X_A p / 2 = (1 / 2 : ℝ) * X_A p by ring,
          show Y_A p / 2 = (1 / 2 : ℝ) * Y_A p by ring]
        ring
      rw [hEq]
      exact (hLatPA _ _
        (hSmulPA (1 / 8) _ (hLatPA _ _ (hConstPA 3)
          (hTrapInvPA _ _ (hSmulPA (1 / 2) X_A hPA_XA) (hSmulPA (1 / 2) Y_A hPA_YA))).2.1)
        (hConstPA (n : ℝ))).1
    have hPA_angW : ∀ n : ℤ,
        IsGlobalPA (fun p : R3 => omegaSectorAngleW (X_A p, Y_A p) + (n : ℝ)) := by
      intro n
      have hEq : (fun p : R3 => omegaSectorAngleW (X_A p, Y_A p) + (n : ℝ)) =
          (fun p : R3 => (1 / 8 : ℝ) *
            (5 - trapCoordInv ((1 / 2 : ℝ) * Y_A p) ((-(1 / 2) : ℝ) * X_A p)) + (n : ℝ)) := by
        funext p
        dsimp only [omegaSectorAngleW]
        rw [show Y_A p / 2 = (1 / 2 : ℝ) * Y_A p by ring,
          show -X_A p / 2 = (-(1 / 2) : ℝ) * X_A p by ring]
        ring
      rw [hEq]
      exact (hLatPA _ _
        (hSmulPA (1 / 8) _ (hLatPA _ _ (hConstPA 5)
          (hTrapInvPA _ _ (hSmulPA (1 / 2) Y_A hPA_YA) (hSmulPA (-(1 / 2)) X_A hPA_XA))).2.1)
        (hConstPA (n : ℝ))).1
    have hPA_angS : ∀ n : ℤ,
        IsGlobalPA (fun p : R3 => omegaSectorAngleS (X_A p, Y_A p) + (n : ℝ)) := by
      intro n
      have hEq : (fun p : R3 => omegaSectorAngleS (X_A p, Y_A p) + (n : ℝ)) =
          (fun p : R3 => (1 / 8 : ℝ) *
            (7 + trapCoordInv ((1 / 2 : ℝ) * X_A p) ((-(1 / 2) : ℝ) * Y_A p)) + (n : ℝ)) := by
        funext p
        dsimp only [omegaSectorAngleS]
        rw [show X_A p / 2 = (1 / 2 : ℝ) * X_A p by ring,
          show -Y_A p / 2 = (-(1 / 2) : ℝ) * Y_A p by ring]
        ring
      rw [hEq]
      exact (hLatPA _ _
        (hSmulPA (1 / 8) _ (hLatPA _ _ (hConstPA 7)
          (hTrapInvPA _ _ (hSmulPA (1 / 2) X_A hPA_XA) (hSmulPA (-(1 / 2)) Y_A hPA_YA))).1)
        (hConstPA (n : ℝ))).1
    obtain ⟨sub1, hPart1, hSign1⟩ :=
      hSplit1 H (w₀ - w₁) (-(c₀ - c₁)) (hPart_X.1 H hH)
    refine hFlattenPart hPart1 (fun H₁ hH₁ => ?_)
    have hH₁_sub_H : polyCellSet H₁ ⊆ polyCellSet H := by
      intro p hp; rw [hPart1.2.2]; exact ⟨H₁, hH₁, hp⟩
    obtain ⟨sub2, hPart2, hSign2⟩ :=
      hSplit1 H₁ (w₀ + w₁) (-(c₀ + c₁)) (hPart1.1 H₁ hH₁)
    refine hFlattenPart hPart2 (fun C hC => ?_)
    have hC_sub_H₁ : polyCellSet C ⊆ polyCellSet H₁ := by
      intro p hp; rw [hPart2.2.2]; exact ⟨C, hC, hp⟩
    have hC_sub_H : polyCellSet C ⊆ polyCellSet H := Set.Subset.trans hC_sub_H₁ hH₁_sub_H
    have hC_sub_X : polyCellSet C ⊆ X_box := Set.Subset.trans hC_sub_H hH_sub_X
    have hIntC : (interior (polyCellSet C)).Nonempty := hPart2.1 C hC
    have hDiff_XY : ∀ p : R3, inner ℝ (w₀ - w₁) p = X_A p - Y_A p - (c₀ - c₁) := by
      intro p
      dsimp [X_A, Y_A]
      rw [inner_sub_left]
      ring
    have hSum_XY : ∀ p : R3, inner ℝ (w₀ + w₁) p = X_A p + Y_A p - (c₀ + c₁) := by
      intro p
      dsimp [X_A, Y_A]
      rw [inner_add_left]
      ring
    have hUniformSec : ∃ τ_sec : ℝ × ℝ → ℝ,
        (∀ n : ℤ, IsGlobalPA (fun p : R3 => τ_sec (X_A p, Y_A p) + (n : ℝ))) ∧
        (∀ p ∈ polyCellSet C,
          omegaThetaCir (X_A p, Y_A p) = QuotientAddGroup.mk (τ_sec (X_A p, Y_A p))) := by
      rcases hSign1 H₁ hH₁ with hs1_le | hs1_ge <;> rcases hSign2 C hC with hs2_le | hs2_ge
      · refine ⟨omegaSectorAngleW, hPA_angW, fun p hp => ?_⟩
        have hpX := hC_sub_X hp
        have hp_ann : (X_A p, Y_A p) ∈ annulusSq12 := by
          rw [← hΨ_eq_XY p (hC_sub_H hp)]
          exact (hMapsLift (p 0) ⟨hpX.1, hpX.2.1⟩ (p 1) ⟨hpX.2.2.1, hpX.2.2.2.1⟩).1
        have h1 := hs1_le p (hC_sub_H₁ hp)
        have h2 := hs2_le p hp
        rw [hDiff_XY p] at h1
        rw [hSum_XY p] at h2
        exact (hSectorW_props (X_A p, Y_A p) ⟨hp_ann, by linarith, by linarith⟩).2
      · refine ⟨omegaSectorAngleN, hPA_angN, fun p hp => ?_⟩
        have hpX := hC_sub_X hp
        have hp_ann : (X_A p, Y_A p) ∈ annulusSq12 := by
          rw [← hΨ_eq_XY p (hC_sub_H hp)]
          exact (hMapsLift (p 0) ⟨hpX.1, hpX.2.1⟩ (p 1) ⟨hpX.2.2.1, hpX.2.2.2.1⟩).1
        have h1 := hs1_le p (hC_sub_H₁ hp)
        have h2 := hs2_ge p hp
        rw [hDiff_XY p] at h1
        rw [hSum_XY p] at h2
        exact (hSectorN_props (X_A p, Y_A p) ⟨hp_ann, by linarith, by linarith⟩).2
      · refine ⟨omegaSectorAngleS, hPA_angS, fun p hp => ?_⟩
        have hpX := hC_sub_X hp
        have hp_ann : (X_A p, Y_A p) ∈ annulusSq12 := by
          rw [← hΨ_eq_XY p (hC_sub_H hp)]
          exact (hMapsLift (p 0) ⟨hpX.1, hpX.2.1⟩ (p 1) ⟨hpX.2.2.1, hpX.2.2.2.1⟩).1
        have h1 := hs1_ge p (hC_sub_H₁ hp)
        have h2 := hs2_le p hp
        rw [hDiff_XY p] at h1
        rw [hSum_XY p] at h2
        exact (hSectorS_props (X_A p, Y_A p) ⟨hp_ann, by linarith, by linarith⟩).2
      · refine ⟨omegaSectorAngleE, hPA_angE, fun p hp => ?_⟩
        have hpX := hC_sub_X hp
        have hp_ann : (X_A p, Y_A p) ∈ annulusSq12 := by
          rw [← hΨ_eq_XY p (hC_sub_H hp)]
          exact (hMapsLift (p 0) ⟨hpX.1, hpX.2.1⟩ (p 1) ⟨hpX.2.2.1, hpX.2.2.2.1⟩).1
        have h1 := hs1_ge p (hC_sub_H₁ hp)
        have h2 := hs2_ge p hp
        rw [hDiff_XY p] at h1
        rw [hSum_XY p] at h2
        exact (hSectorE_props (X_A p, Y_A p) ⟨hp_ann, by linarith, by linarith⟩).2
    obtain ⟨τ_sec, hPA_τ, hCir_τ⟩ := hUniformSec
    have hCont_τ0 : Continuous (fun p : R3 => τ_sec (X_A p, Y_A p)) := by
      simpa only [Int.cast_zero, add_zero] using (hPA_τ 0).1
    let g_diff : R3 → ℝ := fun p => θ_lift (p 0, p 1) - τ_sec (X_A p, Y_A p)
    have hCont_g : ContinuousOn g_diff (polyCellSet C) :=
      (hCont_θp.mono hC_sub_X).sub hCont_τ0.continuousOn
    have hInt_g : ∀ p ∈ polyCellSet C, ∃ k : ℤ, g_diff p = (k : ℝ) := by
      intro p hp
      have hpX := hC_sub_X hp
      have hCir := (hMapsLift (p 0) ⟨hpX.1, hpX.2.1⟩ (p 1) ⟨hpX.2.2.1, hpX.2.2.2.1⟩).2
      rw [hΨ_eq_XY p (hC_sub_H hp), hCir_τ p hp] at hCir
      exact hCirDiffInt _ _ hCir
    obtain ⟨n_C, hn_C⟩ := hIntConstOnCell C g_diff hIntC hCont_g hInt_g
    have hPA_C := hMkPA (polyCellSet C) [C]
      (fun p => τ_sec (X_A p, Y_A p) + (n_C : ℝ))
      (fun p => omegaRadInv (X_A p, Y_A p))
      (fun p => p 2)
      (hSingPart C hIntC) (hPA_τ n_C) hPA_radA hCoord2PA
    obtain ⟨D_C, hPart_DC, hAff_DC⟩ := hPA_C.2
    refine ⟨D_C, hPart_DC, fun D hD => ?_⟩
    obtain ⟨A_D, hEq_AD⟩ := hAff_DC D hD
    refine ⟨A_D, fun p hpD => ?_⟩
    have hpC : p ∈ polyCellSet C := by
      rw [hPart_DC.2.2]
      exact ⟨D, hD, hpD⟩
    have hθ_eq : θ_lift (p 0, p 1) = τ_sec (X_A p, Y_A p) + (n_C : ℝ) := by
      have hg := hn_C p hpC
      dsimp [g_diff] at hg
      linarith
    have hrad_eq : (Φ_lift (p 0, p 1)).2 = omegaRadInv (X_A p, Y_A p) := by
      dsimp only [Φ_lift, omegaRadInv]
      rw [hΨ_eq_XY p (hC_sub_H hpC)]
    calc liftStrip2D Φ_lift p
        = BraidClosure.mkR3 (θ_lift (p 0, p 1)) (Φ_lift (p 0, p 1)).2 (p 2) := rfl
      _ = BraidClosure.mkR3 (τ_sec (X_A p, Y_A p) + (n_C : ℝ))
            (omegaRadInv (X_A p, Y_A p)) (p 2) := by rw [hθ_eq, hrad_eq]
      _ = A_D p := hEq_AD hpD

